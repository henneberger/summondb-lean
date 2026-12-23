"""Publish dbgen slices in one immutable Iceberg v3 snapshot per table."""
import json
from pathlib import Path
import sys
import fastavro
from portfolio import TABLES, connect, quote, bind

expected = dict(region=5,nation=25,supplier=1000000,customer=15000000,part=20000000,
                partsupp=80000000,orders=150000000,lineitem=600037902)


def read(path):
    with path.open('rb') as src:
        reader=fastavro.reader(src)
        return reader.writer_schema,{k:v for k,v in reader.metadata.items() if not k.startswith('avro.')},list(reader)


def publish(root,table,folders):
    target=root/table/'metadata'
    target.mkdir(exist_ok=True,parents=True)
    entries=[]
    meta=None
    for folder in folders:
        path=folder/table/'metadata'
        m=json.loads(next(path.glob('*.metadata.json')).read_text())
        if meta is None:
            meta=m
        assert m['schemas']==meta['schemas']
        for f in path.glob('*.avro'):
            schema,attrs,records=read(f)
            if schema['name']=='manifest_entry':
                entries.extend(records)
                entry,metadata=schema,attrs
            else:
                listing=schema
                manifest=records[0]
    data=next(f for f in entry['fields'] if f['name']=='data_file')['type']
    for spec,key,i in [(data,'first_row_id',142),(listing,'first_row_id',520)]:
        spec['fields'].append({'name':key,'field-id':i,'type':['null','long'],'default':None})
    snapshot=meta['snapshots'][0]
    sid=snapshot['snapshot-id']
    rows=size=0
    for row in entries:
        row.update(snapshot_id=sid,sequence_number=1,file_sequence_number=1)
        item=row['data_file']
        item['first_row_id']=rows
        rows+=item['record_count']
        size+=item['file_size_in_bytes']
    assert len(set(r['data_file']['file_path'] for r in entries))==len(entries)
    file=target/'data.avro'
    with file.open('wb') as dest:
        fastavro.writer(dest,entry,entries,metadata={**metadata,'format-version':'3'})
    manifest.update(manifest_path=file.as_uri(),manifest_length=file.stat().st_size,
                    added_snapshot_id=sid,first_row_id=0,added_rows_count=rows,added_files_count=len(entries))
    file=target/'list.avro'
    with file.open('wb') as dest:
        fastavro.writer(dest,listing,[manifest],metadata={'format-version':'3','snapshot-id':str(sid),
                                                          'sequence-number':'1','parent-snapshot-id':'null'})
    snapshot.update({'first-row-id':0,'added-rows':rows,'manifest-list':file.as_uri()})
    for key,val in [('records',rows),('data-files',len(entries)),('files-size',size)]:
        for prefix in ['added','total']:
            snapshot['summary'][prefix+'-'+key]=str(val)
    meta.update({'format-version':3,'next-row-id':rows,'location':target.parent.as_uri()})
    path=target/'sf100.metadata.json'
    path.write_text(json.dumps(meta))
    return dict(metadata_file=str(path.relative_to(root)),total_records=rows,files=len(entries),
                compressed_bytes=size,columns=[])


def main(root):
    chunks=[root/f'slice-{i}' for i in range(50)]
    assert all((d/'done').is_file() for d in chunks)
    with connect() as db:
        # Nation and region are invariant under scaling.
        db.execute("call dbgen(sf=0.01,suffix='_fixed')")
        catalog={}
        for table in TABLES:
            small=table in ('region','nation')
            if small and not (root/'fixed'/table).exists():
                (root/'fixed').mkdir(exist_ok=True)
                db.execute(f"copy {table}_fixed to {quote(root/'fixed'/table)} (format iceberg)")
            item=publish(root,table,[root/'fixed'] if small else chunks)
            pin=bind(db,table,root/item['metadata_file'])
            n=db.execute(f'select count(*) from {table}').fetchone()[0]
            print(table,n,item['files'],item['compressed_bytes'],flush=True)
            assert n==pin['records']==item['total_records']==expected[table]
            # Low-cardinality planning statistics are collected before either arm.
            keys={'region':['r_name'],'nation':['n_name'],'part':['p_type'],
                  'orders':['o_orderdate','o_orderpriority'],
                  'lineitem':['l_quantity','l_discount','l_shipdate','l_receiptdate',
                              'l_shipmode','l_returnflag','l_linestatus']}.get(table,[])
            if keys:
                stats=','.join(f'count(distinct {k})' for k in keys)
                counts=db.execute(f'select {stats} from {table}').fetchone()
                item['columns']=[dict(name=k,distinct=c) for k,c in zip(keys,counts)]
            catalog[table]=item
        (root/'catalog_evidence.json').write_text(json.dumps(catalog,indent=2))


if __name__=='__main__':
    main(Path(sys.argv[1]).resolve())
