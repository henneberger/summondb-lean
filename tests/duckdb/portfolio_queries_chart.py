"""Render the per-query SF10 paired medians with librsvg."""
import json
from pathlib import Path
from statistics import median
import subprocess
from portfolio_report import timing

root = Path(__file__).resolve().parents[2] / "benchmark-results" / "portfolio" / "varying"
result = json.loads((root / "sf10-joint.json").read_text())
direct, executed, setup, portfolio = timing(result)
runs = result["trials"]
assert len(runs) == 4 and all(len(t) == 22 for t in runs)
pairs = [tuple(map(median, zip(*t))) for t in zip(*runs)]
totals = [median(sum(row[k] for row in t) for t in runs) for k in (0, 1)]
white, gray, grid = "#f0f6ff", "#aec6d9", "#243c50"
colors = ("#ffc160", "#50e3bd")
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1600" height="2000">',
       '<title>SF10 TPC-H median query times on Iceberg v3 with reusable state ready</title>',
       '<rect width="1600" height="2000" fill="#091828"/>']
add = svg.append


def label(x, y, text, size, color=white, anchor="start", bold=True):
    add(f'<text x="{x}" y="{y}" fill="{color}" font-family="Arial, sans-serif" font-size="{size}" font-weight="{700 if bold else 400}" text-anchor="{anchor}">{text}</text>')


def rect(x, y, w, h, color, radius=0):
    add(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{radius}" fill="{color}"/>')


for i in range(3):
    rect(56+i*17, 72-20-i*10, 12, 20+i*10, colors[1], 3)
label(118, 72, "SummonDB", 42)
label(1544, 70, "TPC-H  /  SF10  /  ICEBERG V3", 29, gray, "end")
label(52, 169, "Execution time by query", 76)
label(1544, 166, "Milliseconds • Lower is better", 32, gray, "end", False)
for i, name in enumerate(("DuckDB", "SummonDB")):
    x = 56 + i*766
    rect(x, 216, 40, 19, colors[i], 3)
    label(x+56, 238, name, 36)
    label(x+56, 289, f"{totals[i]/1000:.2f} s per pass", 34, colors[i])
rect(56, 319, 1488, 2, grid)
for col in range(2):
    left = 56 + col*766
    origin = left + 94
    scale = 530 / max(750, max(max(p) for p in pairs))
    for tick in range(0, 751, 150):
        x = origin + tick*scale
        label(x, 373, tick, 26, gray, "middle", False)
        rect(x, 391, 1.5, 1397, grid if tick else "#638097")
    for r in range(11):
        q = r + col*11
        center = 452 + 127*r
        label(left+75, center+11, f"Q{q+1:02}", 32, white, "end")
        if r:
            rect(left, center-64, 721, 1.5, grid)
        for k,v in enumerate(pairs[q]):
            y = center + (23 if k else -23)
            w = v*scale
            rect(origin, y-13, w, 26, colors[k], min(3,w/2))
            label(origin+w+12, y+10, f"{v:.2f}" if v < 10 else f"{v:.1f}", 29, colors[k])
rect(56, 1812, 1488, 2, grid)
label(56, 1869, "22 queries • Four distinct parameter sets per query • Median execution times", 32)
setup = (result["planning_ms"]+result["publication_ms"])/1000
label(56, 1920, f"Including {setup:.2f} s of setup, all four passes took {sum(portfolio)/1000+result['binding_ms']/1000:.2f} s with SummonDB vs {sum(direct)/1000+result['binding_ms']/1000:.2f} s with DuckDB.", 30, gray, bold=False)
label(56, 1969, "DuckDB 2.0.1 • Four threads • 128 MiB state budget • All results verified • Unofficial benchmark", 27, gray, bold=False)
add("</svg>")
path = root / "tpch-sf10-queries.svg"
path.write_text("\n".join(svg))
subprocess.run(["rsvg-convert", "-w", "2400", "-o", str(path.with_suffix(".png")), str(path)], check=True)
