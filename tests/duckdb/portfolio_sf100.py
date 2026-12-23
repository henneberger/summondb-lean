"""Write all SF100 columns in bounded dbgen slices without a staging DB."""
from pathlib import Path
import sys
import shutil
from portfolio import connect, TABLES, quote

CHUNKS=50
root=Path(sys.argv[1]).resolve()
root.mkdir(parents=True,exist_ok=True)
for step in range(CHUNKS):
    out=root/f'slice-{step}'
    if (out/'done').exists():
        continue
    if shutil.disk_usage(root).free < 8<<30:
        raise RuntimeError('insufficient free space')
    out.mkdir()
    with connect() as db:
        db.execute(f'call dbgen(sf=100,children={CHUNKS},step={step})')
        for name in TABLES:
            if name in ('region','nation'):
                continue
            db.execute(f"copy {name} to {quote(out/name)} (format iceberg)")
        (out/'done').touch()
        print(step,flush=True)
