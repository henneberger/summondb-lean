"""Offline scheduling diagnostic. Only bind SQL, never run queries or build states."""
import json
from pathlib import Path
import subprocess
import sys

from portfolio import TABLES, bind, encoded, connect
from portfolio_online import EXE, stream, parsed


def replay(root, trace):
    evidence = json.loads((root / 'catalog_evidence.json').read_text())
    with connect() as db:
        pins = [bind(db,n,root/evidence[n]['metadata_file'],evidence[n]['columns']) for n in TABLES]
        workload = stream(db, trace['seed'], trace['epochs'])
        history, tags = [], {}
        for (epoch,tag,sql), obs in zip(workload,trace['adaptive']['trace'],strict=True):
            assert (epoch,tag) == (obs['epoch'],obs['tag'])
            query = parsed(db,sql)
            tags[query['canonical']] = tag
            number = len(history)+1
            busy = any(j['observed'] < number <= j['published'] and j['builds']
                       for j in trace['adaptive']['jobs'])
            history.append(dict(query=query,producer=obs['hit'],busy=busy,micros=round(obs['ms']*1000)))
    # Keep historical measurements fixed. Simulate immediate publication
    # using estimated sizes and full cache residency, without using a
    # future observation to decide which producer to admit.
    request = dict(pins=pins,previous=[],sizes=[],budget=trace['budget'],priors=[],
                   cached=[path for p in pins for path,_ in p['files']],excluded=[])
    last = 0
    for job in trace['adaptive']['jobs']:
        at = job['observed']
        request.update(history=history[max(0,at-trace['window']):at],recent=at-last)
        plan = json.loads(subprocess.check_output([EXE,'learn'],input=encoded(request).encode()))
        builds = [a for a in plan['actions'] if a['build']]
        assert len(builds) <= (1 if plan['pressure'] else 2)
        def tag(i):
            return tags[plan['examples'][i]['canonical']]
        labels = [tag(i) for a in builds for i,_ in a['readers']]
        print(at, 'pressure' if plan['pressure'] else 'normal', ','.join(labels) or '-',
              len(plan['deferred']), 'deferred', len(plan['actions']), 'active')
        request.update(previous=[a['target'] for a in plan['actions']],
                       sizes=[[a['target']['id'],a['estimate']] for a in plan['actions']],
                       priors=plan['priors'])
        last = at
    print('Last routes', ', '.join(tag(i) for i,r in enumerate(plan['routes']) if r!='direct'))


if __name__ == '__main__':
    replay(Path(sys.argv[1]).resolve(),json.loads(Path(sys.argv[2]).read_text()))
