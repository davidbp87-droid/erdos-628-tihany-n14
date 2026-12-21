# Reproduce n=14..17 from scratch

```bash
python3 -m venv .venv && .venv/bin/pip install -r requirements.txt
.venv/bin/python reproduce.py --jobs 4 --drat-trim /path/to/drat-trim
```

`reproduce.py` regenerates every case (n=14: alpha=3 repaired +
alpha=4,5 CEGIS-KPT; n=15: 25 cases; n=16: 36; n=17: 49) into
`results/`, skips cases already UNSAT, and checks each DRAT proof
with drat-trim if given (build drat-trim from
https://github.com/marijnheule/drat-trim). Use `--only n14` etc. for
one order. Full run: hours on 4 cores (n=17 hardest).

Fixed after review qbud7w: `graphs.py` included; `solve_alpha3_v2.py`
now accepts `extra_kpt=True` as called by `cegis_kpt.py`, so the
n=14 alpha=4,5 files regenerate.

## delta>=8 status (review qbud7w)

The encodings above assume minimum degree >= 8. Source: Edward Lui,
"Double-Critical Graphs", UBC NSERC USRA undergraduate report,
29 Sep 2008 (unpublished; abstract states for k=6 minimum degree at
least k+2=8). Kawarabayashi-Pedersen-Toft (Electron. J. Combin. 17
(2010) R87, Prop. 3.9) prove only delta>=k+1=7 in the refereed
literature. To remove reliance on the unpublished report, a
degree-7 rerun of n=14..17 is being carried out; until it completes,
treat the order<=17 conclusion as conditional on Lui's delta>=8.
The n=18 queue also assumes delta>=8 and likewise needs deg-7 cases.

## Degree-7 rerun COMPLETED (removes the delta>=8 dependence for n<=17)

`solve_deg7.py` reruns n=14..17 with minimum degree >= 7 only
(deg(centre)=7..n-3, alpha<=n-7, common-neighbour pigeonhole
recalculated: >=2/>=1/>=0 non-edge for n=14/15/16-17, >=4 if edge,
Prop. 3.10 t=3..alpha). 153 cases (n14:25, n15:30, n16:42, n17:56),
ALL UNSAT, ALL drat-trim VERIFIED, 0 CEGIS cuts, no SAT candidate.
Full table: `summary_deg7.md`; hashes: `deg7_sha256.txt`
(153 CNF + 153 DRAT, sha256sum -c 306/306 OK).
Reproduce: `python3 solve_deg7.py --help` / see `summarize_deg7.py`;
adversarial encoding audit `audit_deg7.py` (ALL OK).
Conclusion for order <=17 no longer needs Lui's delta>=8; it needs
only refereed inputs (omega<=4, delta>=7 KPT, claw Huang-Yu, KPT
props, n<=13 literature) + double-critical reduction.
STILL PENDING: n=18 with degree 7 (alpha=4..11, deg centre 7..15);
the existing n=18 queue assumes delta>=8.
Clean-folder test (2026-12-21): fresh copy, `solve_deg7.py --n 14
--alpha 3 --deg3 8` UNSAT in 5.1s, CNF sha256 f40e927bbc64... and
DRAT a93265038a26... identical to summary_deg7.md. The older
alpha=3-only encoding in reproduce.py is much weaker (deg8/9 slow
under shared CPU); prefer solve_deg7.py, which supersedes it.
