"""Summarize the paired workload, charging every pass its own setup cost."""
import json
from pathlib import Path
from statistics import median
import sys


def timing(row):
    trials = row['trials']
    assert len(trials) == len(row['passes']) == len(row['bindings']) == len(row['validation_ms'])
    for history in zip(*row['bindings'], strict=True):
        assert len({json.dumps(params, sort_keys=True) for params in history}) == len(trials)
    for t, plan in zip(trials, row['passes'], strict=True):
        assert len(t) == len(plan['routes']) == 22
        assert sum(s['bytes'] for s in plan['states']) == plan['bytes'] <= row['budget']
        assert plan['cost'] >= plan['lowerBound']
    direct, executed = zip(*[(sum(a),sum(b)) for a,b in (zip(*t) for t in trials)])
    setup = [p['planning_ms'] + p['publication_ms'] for p in row['passes']]
    portfolio = [a+b+c for a,b,c in zip(executed, row['validation_ms'],setup,strict=True)]
    return direct, executed, setup, portfolio


def report(path):
    row = json.loads(path.read_text())
    direct, executed, setup, portfolio = timing(row)
    common = row['binding_ms']
    total = common + sum(portfolio)
    baseline = common + sum(direct)
    covered = min(sum(r != 'direct' for r in p['routes']) for p in row['passes'])
    be = next((n for n in range(1,len(direct)+1)
               if sum(portfolio[:n]) <= sum(direct[:n])), '–')
    print(f'| [{path.stem}]({path.name}) | {covered} | {row["bytes"]:,} | '
          f'{sum(setup):,.0f} | {median(direct):,.0f} | {median(executed):,.0f} | '
          f'{baseline:,.0f} | {total:,.0f} | {baseline/total:.2f}× | {be} |')
    return row['pins'],row['bindings'],row['budget']


if __name__ == '__main__':
    folder = Path(sys.argv[1])
    print('| Run | Min roots using state | Peak published B | Setup ms | Direct ms | Residual ms | '
          'Direct total ms | Portfolio total ms | Total speedup | Break-even pass |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
    for sf in (1,10):
        pair = [report(folder/f'sf{sf}-{mode}.json') for mode in ('joint','independent')]
        assert pair[0] == pair[1]
