"""Replay portable 12509 controls. With --depth N, cross-check both constructions."""
import argparse
import json
from collections import Counter
from pathlib import Path

from cover import analyze, raw_path_count


def controls():
    fixtures = Path(__file__).with_name("12509-controls.json")
    rows = json.loads(fixtures.read_text(encoding="utf-8"))
    assert len(rows) == len({tuple(r["chain"]) for r in rows}) == 28
    for row in rows:
        v = row["chain"]
        p = row["parents"]
        assert v[0] == 1 and v[-1] == 12509 and len(v) == 18
        h, k, b, W, A, B, delta, coarse, termwise, cap = analyze(v, p)
        assert k == row["k"] and coarse == row["coarse"]
        assert termwise and cap == row["cap"] and raw_path_count(p) == row["raw"]
    print("12509 controls verified", len(rows), flush=True)


def cross(depth, quick):
    from check_spines import best, generated
    totals = Counter()
    for values, ops in generated(depth):
        data = analyze(values, [(j, i) for i, j in ops[1:]], check=False)
        covered, cap = data[8:]
        if quick and covered:
            totals["mandatory-cover"] += 1
            continue
        (cost, _, _), _ = best(ops)
        if cost > depth:
            (cost, _, _), _ = best(ops, all_subpaths=True)
        totals[(cost <= depth, covered)] += 1
        if cost > depth and not covered and totals[(False, False)] <= 4:
            print("both failed", values, ops, "spine cost", cost, "mandatory cover", cap,
                  "budget", 1 << (depth + 1 - values[-1].bit_length()), flush=True)
    print("depth", depth, "total", sum(totals.values()), dict(totals), flush=True)
    samples = {8: (33135, 28638), 9: (459567, 414387)}
    if depth in samples:
        graphs, by_cover = samples[depth]
        assert sum(totals.values()) == graphs and totals[False, False] == 0
        if quick:
            assert totals["mandatory-cover"] == by_cover
            assert totals[True, False] == graphs - by_cover


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled (omit -O).")
    argp = argparse.ArgumentParser()
    argp.add_argument("--depth", type=int)
    argp.add_argument("--quick", action="store_true",
                      help="Skip spine construction for chains already covered by mandatory sites.")
    args = argp.parse_args()
    controls()
    if args.depth:
        cross(args.depth, args.quick)
