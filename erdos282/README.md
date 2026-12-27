# Erdős Problem #282 Breakthrough Lab

SPDX-License-Identifier: `LicenseRef-AllRightsReserved-NoClaude`  
Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

Independent research workspace dedicated to resolving Erdős Problem #282 (`Erdos282.erdos_282` odd greedy and `Erdos282.erdos_282.variants.sq` square greedy).

Archived reference repositories (read-only):
- Odd Greedy: `$HOME/.gemini/antigravity/scratch/math-sprint-20261215/sync-erdos282-odd-greedy-notes`
- Square Greedy: `$HOME/.gemini/antigravity/scratch/math-sprint-20261215/sync-erdos282-square-greedy-notes`

Status: **[OPEN]**. Neither `Erdos282.erdos_282` nor `Erdos282.erdos_282.variants.sq` is resolved; no long-chain disproof is claimed. All Phase 1–3 theorems below are self-contained paper proofs (`[PROVED]`) accompanied by exact `Fraction` LP certificates and finite audits (`[EXACT COMPUTATION]`), not Lean 4 kernel-verified.

## Certified Progression (Square Greedy Terminal Triples `#T_3`)

Bound form: `#T_3 <<_eps N^{1+eps} U_1 U_2 / (V_1 V_2)^{sigma_3}`.

| Stage | Full cone `sigma_3` | `j = 0` slice | Notes / scripts |
|---|---:|---:|---|
| Baseline audit | `15/22` (≈ `0.681818`) | — | `notes/03-double-transfer-bound.md` |
| Phase 1 | `10/11` (≈ `0.909091`) | — | `notes/03-double-transfer-bound.md`, `scripts/lp_double_transfer.py` |
| Phase 2 | `239/262` (≈ `0.912214`) | `52/55` (≈ `0.945455`) | `notes/04-phase2-breakthrough.md`, `scripts/lp_phase2.py` |
| Phase 3 | **`5020/5397`** (≈ `0.930146`) | **`4541408/4782587`** (≈ `0.949571`) | `notes/05-phase3-lattice-inverse.md`, `scripts/lp_phase3.py` |

Sharp small-`M_1` threshold (`[PROVED]` / `[EXACT COMPUTATION]`, Phase 3): for `M_1 <= N^theta` (`M_1 ~ M`), `#T_3 <<_{theta,eps} M N^{-eta+eps}` for every fixed `theta < theta_* = 1245913/3641466` (≈ `0.342146`), with `eta = 2/353` at `theta = 1/3` and `eta = 7/14120` at `theta = 41/120`.

## Notes Index

- `notes/01-profinite-rigidity.md` — `[PROVED]` factorial-anchor + 4-square + mixed-CRT rigidity closing `adelic-residue-postmortem.md`; `[PROVED]` decay-only counterexample.
- `notes/02-sublinear-families-and-a2-audit.md` — `[PROVED]` double-Chebyshev 4-term sublinear family (`B ~ N^{8/9}`), quintic asymmetric family (corrected mod-59 residue), and two failures of coupled-`t` A2.
- `notes/03-double-transfer-bound.md` — `[PROVED]` coprime triangularization, paired-lattice `(L+)`, resultant products `(R+)`, short-arc line determinant `(D+)`, and `sigma_3 = 10/11`; `[EXACT COMPUTATION]` exact optimum faces A and B.
- `notes/04-phase2-breakthrough.md` — `[PROVED]` `R^2`-congruence rows, conic determinant (`conic_wtv`), elementary Gaussian HB `(1,1)` bound, simultaneous inverse determinant (`inv6`), and `sigma_3 = 239/262`; `[OPEN]` R-ray mixed component and smooth cubics.
- `notes/05-phase3-lattice-inverse.md` — `[PROVED]` `conic_wtv_modJ`, lattice-inverse bounds (`L_JV`/`L_WV` resolving ambient nonprimitivity via the third square divisibility), projective two-determinant bounds (`P_JV7_10_2`/`P_WV7_10_2`), Gaussian HB-limit (`Gaus0`/`Gaus1`), `sigma_3 = 5020/5397`, and small-`M_1` threshold `theta_* = 1245913/3641466`; `[OPEN]` unique optimum ray `(5149,12173,15060,0,0,0,5774,0,0,16072,0,2262)`.

## Verification Suite

Run from the repository root (standard library only, assertions enabled):

```bash
python3 -B scripts/verify_profinite.py && \
python3 -B scripts/verify_families.py && \
python3 -B scripts/verify_triangularization.py && \
python3 -B scripts/lp_double_transfer.py && \
python3 -B scripts/verify_phase2.py && \
python3 -B scripts/lp_phase2.py && \
python3 -B scripts/verify_phase3.py && \
python3 -B scripts/lp_phase3.py
```
