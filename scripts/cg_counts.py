#!/usr/bin/env python3
"""Instructions executed per rep of each benchmark row, under callgrind.

Timing on a shared runner cannot carry a threshold: row medians drift 5-30%
between runs, so any threshold small enough to catch a real regression
invents several a week.  Counting instructions removes the drift rather than
averaging it away.  What is left is a fixed step per process, not a share of
the work, so a row only has to do enough work to drown it (`MIN_WORK`).

The count is not a pure function of the code under test, though: a commit
that changes codegen shifts layout, and untouched rows move by a fraction of
a percent.  Nor is it time -- a change trading instructions for locality
moves the two in opposite directions, so a row over the threshold is a
question for the wall-clock job, not by itself a verdict.

A row is the difference between two runs of the same binary that differ only
in their rep count (`bench --reps=N <key>`), divided by the extra reps.
Process start, module initialisation and the row's own fixture are in both
runs and cancel, up to that step.  One run per row could not do that: the fixture is
several times the work on some rows (a `bytes[]` decode input built by the
specification encoder), and a row of a few thousand instructions sat below
what process start fails to cancel between two builds.

Usage:
    ./cg_counts.py --snapshot ./bench out.json
    ./cg_counts.py --diff before.json after.json [--threshold 0.02]
"""

import argparse
import json
import math
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

BENCH_RE = re.compile(r"^BENCH (\S+) (\d+) (\d+)$")
REFS_RE = re.compile(r"I\s+refs:\s+([\d,]+)")

# What a row's extra reps should execute.  On CI's x86 runner two counts of the
# same code differ by up to 200,000 instructions, in steps of 64 Ki and
# whatever the row: half a percent of this.
MIN_WORK = 40_000_000
# A row's reps are sized from its time in a plain run of this many reps, taking
# a nanosecond for this many instructions (measured: 16 to 26).
SIZING_REPS = 32
INSTR_PER_NS = 15
# Ceiling on the extra reps a cheap row is given.
MAX_REPS = 100_000


def callgrind(binary: Path, args: list) -> int:
    """Instructions executed by one run of `binary`."""
    p = subprocess.run(
        ["valgrind", "--tool=callgrind", "--callgrind-out-file=/dev/null",
         str(binary)] + args,
        capture_output=True, text=True)
    if p.returncode != 0:
        sys.stderr.write(p.stdout + p.stderr)
        sys.exit(f"callgrind failed on {binary} {' '.join(args)} ({p.returncode})")
    m = REFS_RE.search(p.stderr)
    if not m:
        sys.stderr.write(p.stderr)
        sys.exit("callgrind printed no instruction count")
    return int(m.group(1).replace(",", ""))


def rows_of(binary: Path) -> dict:
    """Every row the binary knows, with its time per rep in nanoseconds."""
    p = subprocess.run([str(binary), f"--reps={SIZING_REPS}"], capture_output=True, text=True)
    if p.returncode != 0:
        sys.stderr.write(p.stdout + p.stderr)
        sys.exit(f"{binary} failed ({p.returncode})")
    rows = {m[1]: int(m[2]) for m in map(BENCH_RE.match, p.stdout.splitlines()) if m}
    if not rows:
        sys.exit(f"no BENCH lines from {binary}: is this the bench?")
    return rows


def per_rep(binary: Path, key: str, ns: int, count=callgrind) -> int:
    """Instructions one rep of `key` executes."""
    one = count(binary, ["--reps=1", key])
    extra = min(MAX_REPS, math.ceil(MIN_WORK / (max(ns, 1) * INSTR_PER_NS)))
    work = count(binary, [f"--reps={1 + extra}", key]) - one
    if work < MIN_WORK / 2:
        # The plain run was slow and undersized the row: size it from the count.
        extra = min(MAX_REPS, math.ceil(MIN_WORK / max(work / extra, 1)))
        work = count(binary, [f"--reps={1 + extra}", key]) - one
    # A row below the noise would come out non-positive; clamp so the diff
    # never divides by zero.
    return max(round(work / extra), 1)


def snapshot(binary: Path, jobs: int, count=callgrind) -> dict:
    """Every row's count, `jobs` rows at a time.

    Nearly all of a run is process start under valgrind, whatever the reps, so
    the cost is the number of processes.  Sharing the machine is safe for a
    count, as it would not be for a time.
    """
    rows, out = rows_of(binary), {}
    with ThreadPoolExecutor(jobs) as pool:
        counts = pool.map(lambda key: per_rep(binary, key, rows[key], count), rows)
        for key, n in zip(rows, counts):
            out[key] = n
            print(f"{key:<36} {n:>12,}", file=sys.stderr, flush=True)
    return out


def diff(before: dict, after: dict, threshold: float) -> int:
    rows, new = [], []
    for key, now in after.items():
        was = before.get(key)
        if was is None:
            new.append(key)
            continue
        rows.append(((now - was) / was, key, was, now))
    gone = [k for k in before if k not in after]

    rows.sort(reverse=True)
    worse = [r for r in rows if r[0] > threshold]

    print(f"{'delta':>8}  {'before':>13}  {'after':>13}  row (instructions per rep)")
    for d, key, was, now in rows:
        mark = "  <-- over threshold" if d > threshold else ""
        print(f"{d:>+7.2%}  {was:>13,}  {now:>13,}  {key}{mark}")
    if new:
        print(f"\nnew rows, nothing to compare against: {', '.join(sorted(new))}")
    if gone:
        print(f"\nrows that disappeared: {', '.join(sorted(gone))}")

    if worse:
        print(f"\n{len(worse)} row(s) execute more than {threshold:.0%} more "
              f"instructions per rep than the base.")
        return 1
    print(f"\nNo row gained more than {threshold:.0%}.")
    return 0


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--snapshot", nargs=2, metavar=("BIN", "OUT"))
    ap.add_argument("--diff", nargs=2, metavar=("BEFORE", "AFTER"))
    ap.add_argument("--jobs", type=int, default=os.cpu_count(),
                    help="rows counted at once (default: one per CPU)")
    ap.add_argument("--threshold", type=float, default=0.01,
                    help="fractional increase that counts (default: %(default)s)")
    args = ap.parse_args()

    if args.snapshot:
        binary, out = Path(args.snapshot[0]).resolve(), Path(args.snapshot[1])
        out.write_text(json.dumps(snapshot(binary, args.jobs), indent=1, sort_keys=True))
    elif args.diff:
        before, after = (json.loads(Path(p).read_text()) for p in args.diff)
        sys.exit(diff(before, after, args.threshold))
    else:
        ap.error("give --snapshot BIN OUT or --diff BEFORE AFTER")


if __name__ == "__main__":
    main()
