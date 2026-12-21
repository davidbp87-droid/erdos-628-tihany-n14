#!/usr/bin/env python3
"""Regenerate all n=14..17 cases (delta>=8 encoding) from scratch.

Usage:
  python3 reproduce.py [--only n14|n15|n16|n17] [--jobs 4] [--drat-trim PATH]

Writes CNF/DRAT/JSON under results/. Skips cases already UNSAT.
Requires: python-sat (see requirements.txt). DRAT checking needs a
drat-trim binary: pass --drat-trim or set DRAT_TRIM; if absent, solving
still runs and checking is reported as skipped.
NOTE: these encodings assume minimum degree >= 8. See README section
"delta>=8 status" -- a degree-7 rerun is in progress separately.
"""
import argparse, concurrent.futures, json, os, subprocess, sys

CASES = []
for d in (8, 9, 10, 11):
    CASES.append(("n14", f"alpha3r_deg{d}",
                  [sys.executable, "solve_alpha3_v2.py", "--deg3", str(d),
                   "--no-degree-order-rest", "--proof",
                   "--out", f"results/alpha3r_deg{d}.json"]))
for a in (4, 5):
    for d in (8, 9, 10, 11):
        CASES.append(("n14", f"alpha{a}cegis_deg{d}",
                      [sys.executable, "cegis_kpt.py", "--alpha", str(a),
                       "--deg3", str(d),
                       "--out", f"results/alpha{a}cegis_deg{d}.json"]))
for n, alphas, degs in [(15, range(3, 8), range(8, 13)),
                        (16, range(3, 9), range(8, 14)),
                        (17, range(3, 10), range(8, 15))]:
    for a in alphas:
        for d in degs:
            CASES.append((f"n{n}", f"n{n}_alpha{a}_deg{d}",
                          [sys.executable, f"solve_n{n}.py", "--alpha", str(a),
                           "--deg3", str(d),
                           "--out", f"results/n{n}_alpha{a}_deg{d}.json"]))

def run(case):
    tag, name, cmd = case
    out = f"results/{name}.json"
    if os.path.exists(out):
        try:
            if json.load(open(out)).get("status") == "UNSAT":
                return name, "skip-unsat"
        except Exception:
            pass
    with open(f"results/{name}.log", "w") as log:
        rc = subprocess.run(cmd, stdout=log, stderr=subprocess.STDOUT).returncode
    status = "?"
    if os.path.exists(out):
        status = json.load(open(out)).get("status", "?")
    return name, f"rc={rc} status={status}"

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--only", choices=["n14", "n15", "n16", "n17"])
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--drat-trim", default=os.environ.get("DRAT_TRIM"))
    args = ap.parse_args()
    os.makedirs("results", exist_ok=True)
    cases = [c for c in CASES if not args.only or c[0] == args.only]
    print(f"{len(cases)} cases", flush=True)
    bad = []
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as ex:
        for name, res in ex.map(run, cases):
            print(name, res, flush=True)
            if "UNSAT" not in res and "skip" not in res:
                bad.append(name)
    if bad:
        print("NOT UNSAT:", bad); return 1
    if args.drat_trim:
        for tag, name, _ in cases:
            cnf, drat = f"results/{name}.cnf", f"results/{name}.drat"
            if not (os.path.exists(cnf) and os.path.exists(drat)):
                print(name, "missing cnf/drat"); return 1
            r = subprocess.run([args.drat_trim, cnf, drat],
                               capture_output=True, text=True)
            ok = "s VERIFIED" in r.stdout
            print(name, "drat-trim", "VERIFIED" if ok else "FAILED")
            if not ok:
                return 1
    else:
        print("drat-trim not given: proof checking skipped")
    print("ALL CASES UNSAT")
    return 0

if __name__ == "__main__":
    sys.exit(main())
