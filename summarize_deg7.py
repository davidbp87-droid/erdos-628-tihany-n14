"""Summarise delta>=7 results: table per n/alpha/deg3 with solve
seconds, DRAT lines, drat-trim status/seconds/core size, CNF/DRAT
sha256.  Writes results/deg7/summary_deg7.md and
results/deg7_sha256.txt.  Run after run_deg7.sh + run_drat_deg7.sh."""
import hashlib, json, os, re, sys
sys.path.insert(0, '.')
from solve_deg7 import CASES

def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()

drat_times = {}
if os.path.exists('results/deg7/drat_times.txt'):
    for line in open('results/deg7/drat_times.txt'):
        parts = line.split()
        if len(parts) == 2:
            drat_times[parts[0]] = int(parts[1])  # last wins

rows, hash_lines = [], []
for n, (amin, amax, dmin, dmax) in sorted(CASES.items()):
    for a in range(amin, amax + 1):
        for d in range(dmin, dmax + 1):
            base = f'results/deg7/n{n}_alpha{a}_deg{d}'
            row = dict(n=n, alpha=a, deg3=d, status='MISSING')
            if os.path.exists(base + '.json'):
                row.update(json.load(open(base + '.json')))
            row['drat_trim'] = 'MISSING'
            row['core_clauses'] = None
            if os.path.exists(base + '_drat_trim.log'):
                log = open(base + '_drat_trim.log').read()
                if 's VERIFIED' in log:
                    row['drat_trim'] = 'VERIFIED'
                elif 's NOT VERIFIED' in log:
                    row['drat_trim'] = 'NOT VERIFIED'
                m = re.search(r'c (\d+) of (\d+) clauses in core', log)
                if m:
                    row['core_clauses'] = int(m.group(1))
                mv = re.search(r'verification time: ([0-9.]+) seconds', log)
                if mv:
                    row['drat_trim_seconds'] = float(mv.group(1))
            row['drat_seconds'] = row.get('drat_trim_seconds')
            for ext in ('cnf', 'drat'):
                if os.path.exists(f'{base}.{ext}'):
                    h = sha256(f'{base}.{ext}')
                    row[f'{ext}_sha256'] = h
                    hash_lines.append(f'{h}  deg7/n{n}_alpha{a}_deg{d}.{ext}')
            rows.append(row)

with open('results/deg7_sha256.txt', 'w') as f:
    f.write('\n'.join(hash_lines) + '\n')
json.dump(rows, open('results/deg7/summary_deg7.json', 'w'), indent=1)

out = []
for n in sorted(CASES):
    sub = [r for r in rows if r['n'] == n]
    unsat = sum(r['status'] == 'UNSAT' for r in sub)
    ver = sum(r['drat_trim'] == 'VERIFIED' for r in sub)
    out.append(f"## n={n}: {unsat}/{len(sub)} UNSAT, "
               f"{ver}/{len(sub)} drat-trim VERIFIED, "
               f"solve total {sum(r.get('seconds') or 0 for r in sub):.0f}s "
               f"(wall per case, parallel, shared CPU), "
               f"drat-trim total "
               f"{sum(r['drat_seconds'] or 0 for r in sub)}s")
    out.append('')
    out.append('| alpha | deg3 | status | solve s | clauses | DRAT lines '
               '| drat-trim | drat s | core | cnf sha256[:12] | drat sha256[:12] |')
    out.append('|---|---|---|---|---|---|---|---|---|---|---|')
    for r in sub:
        out.append(
            f"| {r['alpha']} | {r['deg3']} | {r['status']} | "
            f"{r.get('seconds', '')} | {r.get('cnf_clauses', '')} | "
            f"{r.get('proof_lines', '')} | {r['drat_trim']} | "
            f"{r['drat_seconds'] if r['drat_seconds'] is not None else ''} | "
            f"{r['core_clauses'] if r['core_clauses'] is not None else ''} | "
            f"{r.get('cnf_sha256', '')[:12]} | "
            f"{r.get('drat_sha256', '')[:12]} |")
    out.append('')
text = '\n'.join(out)
open('results/deg7/summary_deg7.md', 'w').write(text)
print(text)
tot_u = sum(r['status'] == 'UNSAT' for r in rows)
tot_v = sum(r['drat_trim'] == 'VERIFIED' for r in rows)
print(f'TOTAL {tot_u}/{len(rows)} UNSAT, {tot_v}/{len(rows)} VERIFIED, '
      f'{len(hash_lines)} hashes in results/deg7_sha256.txt')
