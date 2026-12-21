#!/bin/bash
cd ~/workspace/erdos-research/p628
PY=~/workspace/erdos-research/.venv/bin/python
for d in 8 9; do
  echo "=== repaired deg$d start $(date -u +%FT%TZ) ===" >> results/alpha3r.log
  timeout 7200 $PY solve_alpha3_v2.py --deg3 $d --no-degree-order-rest --proof --out results/alpha3r_deg$d.json >> results/alpha3r.log 2>&1
  echo "=== repaired deg$d exit=$? $(date -u +%FT%TZ) ===" >> results/alpha3r.log
done
for d in 11 10 8 9; do
  if [ -f results/alpha3r_deg$d.drat ]; then
    echo "=== drat repaired deg$d start $(date -u +%FT%TZ) ===" >> results/alpha3r.log
    ./drat-trim-bin results/alpha3r_deg$d.cnf results/alpha3r_deg$d.drat >> results/alpha3r.log 2>&1
    echo "=== drat repaired deg$d exit=$? $(date -u +%FT%TZ) ===" >> results/alpha3r.log
  fi
done
sha256sum results/alpha3r_deg*.cnf results/alpha3r_deg*.drat > results/alpha3r_sha256.txt 2>/dev/null
echo ALL_DONE >> results/alpha3r.log
