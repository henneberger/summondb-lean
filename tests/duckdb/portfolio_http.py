"""Loopback HTTP transport for immutable Iceberg TPC-H fixtures.

Install cache_httpfs via INSTALL cache_httpfs FROM community on DuckDB 2.0.1.
Only the small metadata JSON pins are staged on disk. Their manifests and
data files use the HTTP filesystem. Run this module with a fixture directory
to smoke-test DuckDB's in-memory HTTP cache across two cursors.
"""
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from io import BytesIO
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory
from threading import Lock, Thread
from urllib.parse import urlsplit, unquote
from uuid import uuid4

import fastavro

from portfolio import TABLES, bind, connect


class _Handler(BaseHTTPRequestHandler):
    protocol_version = 'HTTP/1.1'

    def log_message(self, *args):
        pass

    def do_GET(self):
        self._send(True)

    def do_HEAD(self):
        self._send(False)

    def _send(self, body):
        entry = self.server.fixture
        obj = entry.objects.get(self.path)
        if obj is None:
            self.send_error(404)
            return
        data = isinstance(obj, Path)
        size = obj.stat().st_size if data else len(obj)
        start, end = 0, size - 1
        requested = self.headers.get('Range') if body else None
        if requested:
            match = re.fullmatch(r'bytes=(\d+)-(\d*)', requested)
            if match:
                start = int(match[1])
                end = min(end, int(match[2] or end))
            if not match or start > end:
                self.send_response(416)
                self.send_header('Content-Range', f'bytes */{size}')
                self.send_header('Content-Length', '0')
                self.end_headers()
                return
        length = end - start + 1
        with entry.lock:
            entry.counts['requests'] += 1
            if body:
                entry.counts['bytes'] += length
                if data:
                    entry.counts['data_bytes'] += length
            else:
                entry.counts['heads'] += 1
        self.send_response(206 if requested else 200)
        self.send_header('Content-Length', str(length))
        self.send_header('Accept-Ranges', 'bytes')
        self.send_header('Content-Type', 'application/octet-stream')
        if requested:
            self.send_header('Content-Range', f'bytes {start}-{end}/{size}')
        self.end_headers()
        if body:
            try:
                if data:
                    with obj.open('rb') as f:
                        self.connection.sendfile(f, offset=start, count=length)
                else:
                    self.wfile.write(obj[start:end + 1])
            except (BrokenPipeError, ConnectionResetError):
                self.close_connection = True


class HttpFixture:
    def __init__(self, root):
        self.root = Path(root).resolve()
        self.catalog = json.loads((self.root / 'catalog_evidence.json').read_text())
        self.counts = dict(bytes=0, data_bytes=0, requests=0, heads=0)
        self.lock = Lock()
        self.objects = {}
        self.metrics = {}

    def __enter__(self):
        self.stage = TemporaryDirectory()
        self.server = ThreadingHTTPServer(('127.0.0.1', 0), _Handler)
        self.server.fixture = self
        self.base = f'http://127.0.0.1:{self.server.server_port}'
        self.thread = Thread(target=self.server.serve_forever, daemon=True)
        self.thread.start()
        try:
            for name in TABLES:
                self._stage(name)
        except BaseException:
            self.__exit__()
            raise
        return self

    def __exit__(self, *args):
        self.server.shutdown()
        self.server.server_close()
        self.thread.join()
        self.stage.cleanup()

    def _path(self, uri, suffix):
        url = urlsplit(uri)
        if url.scheme not in ('file', '') or url.netloc:
            raise ValueError(f'not a local file: {uri}')
        path = Path(unquote(url.path)).resolve(strict=True)
        if not path.is_relative_to(self.root) or not path.name.endswith(suffix):
            raise ValueError(f'unexpected fixture path: {path}')
        return path

    def _serve(self, obj, suffix):
        key = '/' + uuid4().hex + suffix
        self.objects[key] = obj
        return self.base + key

    def _avro(self, uri, is_list):
        with self._path(uri, '.avro').open('rb') as f:
            reader = fastavro.reader(f)
            rows = list(reader)
        for row in rows:
            if is_list:
                if row['content'] != 0:
                    raise ValueError('HTTP fixture requires delete-free input')
                raw = self._avro(row['manifest_path'], False)
                row['manifest_length'] = len(raw)
                row['manifest_path'] = self._serve(raw, '.avro')
            else:
                file = row['data_file']
                path = self._path(file['file_path'], '.parquet')
                file['file_path'] = self._serve(path, '.parquet')
                self.metrics[file['file_path']] = file
        buf = BytesIO()
        metadata = {k: v for k, v in reader.metadata.items() if not k.startswith('avro.')}
        fastavro.writer(buf, reader.writer_schema, rows, metadata=metadata)
        return buf.getvalue()

    def _stage(self, name):
        path = self.root / self.catalog[name]['metadata_file']
        meta = json.loads(self._path(str(path), '.metadata.json').read_bytes())
        for snap in meta['snapshots']:
            raw = self._avro(snap['manifest-list'], True)
            snap['manifest-list'] = self._serve(raw, '.avro')
        meta['location'] = self.base
        (Path(self.stage.name) / (name + '.metadata.json')).write_text(json.dumps(meta))

    def configure(self, db, cache_mib=128):
        if not isinstance(cache_mib, int) or cache_mib < 1:
            raise ValueError('positive cache MiB required')
        db.execute(f"""
          LOAD cache_httpfs;
          SET enable_external_file_cache=false;
          SET cache_httpfs_type='in_mem';
          SET cache_httpfs_profile_type='temp';
          SET cache_httpfs_cache_block_size=524288;
          SET cache_httpfs_max_in_mem_cache_block_count={cache_mib * 2};
        """)

    def bind(self, db):
        return [bind(db, name, Path(self.stage.name) / (name + '.metadata.json'),
                     self.catalog[name]['columns'], self.metrics) for name in TABLES]

    def stats(self, db=None):
        """Cumulative HTTP request bytes, excluding headers, counting retries.
        Hits/misses and logical byte counts belong to the specified cursor.
        Coverage is shared by all cursors on this database.
        """
        with self.lock:
            out = self.counts.copy()
        if db is not None:
            row = db.execute("""SELECT * FROM cache_httpfs_cache_access_info_query()
                                WHERE cache_type='data'""").fetchone()
            out.update(cache_hits=row[1], cache_misses=row[2],
                       hit_bytes=row[6], miss_bytes=row[7])
            blocks, size, data = db.execute("""
                SELECT count(*), coalesce(sum(end_offset-start_offset), 0),
                    coalesce(sum(end_offset-start_offset) FILTER
                        (WHERE ends_with(original_remote_path, '.parquet')), 0)
                FROM cache_httpfs_cache_status_query() WHERE starts_with(original_remote_path, ?)
                """, [self.base + '/']).fetchone()
            out.update(cached_blocks=blocks, cached_bytes=size, cached_data_bytes=data)
        return out


if __name__ == '__main__':
    import sys
    with HttpFixture(sys.argv[1]) as http, connect() as db:
        http.configure(db)
        pins = http.bind(db)
        query = 'SELECT sum(l_quantity) FROM lineitem'
        expected = db.execute(query).fetchone()
        first = http.stats(db)
        with db.cursor() as other:
            assert other.execute(query).fetchone() == expected
            second = http.stats(other)
        print(json.dumps([first, second]))
        assert first['data_bytes'] > 0 and first['data_bytes'] == second['data_bytes']
        assert second['cache_hits'] > 0 and second['cache_misses'] == 0
