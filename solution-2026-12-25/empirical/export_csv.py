"""Regenerate the four tabular exports from the two archived JSON runs."""
import argparse
import csv
import json
import math
from pathlib import Path

base = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("output", type=Path, help="directory for regenerated CSVs")
args = parser.parse_args()
args.output.mkdir(parents=True, exist_ok=True)
original = json.loads((base / "results.json").read_text())
sweep = json.loads((base / "noise-sweep-results.json").read_text())


def write(name, fields, rows):
    with (args.output / name).open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=fields)
        writer.writeheader()
        writer.writerows(rows)


def fit(rows, metric):
    points = [(math.log(r["value"]), math.log(r[metric])) for r in rows
              if r["value"] > 0 and r[metric] > 0]
    n = len(points)
    xs, ys = zip(*points)
    xm, ym = sum(xs) / n, sum(ys) / n
    cov = sum((x - xm) * (y - ym) for x, y in points)
    vx = sum((x - xm)**2 for x in xs)
    vy = sum((y - ym)**2 for y in ys)
    return {"log_log_slope": cov / vx, "r2": cov**2 / (vx * vy) if vy else None, "n": n}


for name, result in [("curves.csv", original), ("noise-sweep-curves.csv", sweep)]:
    write(name, list(result["rows"][0]), result["rows"])
budget = [
    {**{k: f[k] for k in ("family", "value", "noise", "metric")},
     **{f"{group}_{k}": v for group in ("all", "last5") for k, v in f[group].items()}}
    for f in original["fits"]
]
write("budget-exponents.csv", list(budget[0]), budget)
parameter = []
for family in ("adversarial", "Boltzmann"):
    for noise in original["noises"]:
        for N in original["budgets"]:
            rows = [r for r in original["rows"] if (r["family"], r["noise"], r["N"]) == (family, noise, N)]
            for metric in ("median", "p95"):
                parameter.append({"family": family, "noise": noise, "N": N,
                                  "metric": metric, **fit(rows, metric)})
write("parameter-exponents.csv", list(parameter[0]), parameter)
print("Wrote 330 + 2860 curve rows, 60 budget fits, and 132 parameter fits.")
