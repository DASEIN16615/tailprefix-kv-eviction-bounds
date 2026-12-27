# Changelog

## v1.0.2 (2026-12-27) — R3 Release-Candidate Polish
- **Multi-seed & 95% Bootstrap CI (`sim.py`, `make_tables.py`)**: Expanded synthetic Zipfian fast-slow stress test to 7 independent seeds (`20261226..20270101`) with 2,000-resample 95% percentile bootstrap CIs reported in Table 3.
- **Non-proportional $\pm 30\%$ sensitivity scan (`sim.py`)**: Replaced uniform scaling with 15 non-proportional perturbations of $(\alpha, \beta, \gamma)$ covering all 4 policies including `capped_lru(B=4672)` (ranking 100% invariant).
- **Theorem 3(2) Lean 4 glue layer (`lean/TailPrefix/Bounds.lean`, `lean/Audit.lean`)**: Added `cold_under_cap_exists`, `findColdUnderCap`, `cappedEvictMany`, and `capped_lru_hot_zero_invariant` proving hot agents maintain exact 0 deficit whenever $B \ge \lceil \Delta / (n-h)\rceil$ (12 audited theorems/witnesses, zero warnings, standard axioms only).
- **Typography, authorship & wording (`paper.tex`, `README.md`, `VERIFICATION_AUDIT.md`)**: Added `\usepackage[T1]{fontenc}` and `\usepackage{lmodern}`, unified public academic authorship (`Chengyuan Liu`, `Capital Normal University, Beijing, China`), and harmonized synthetic analytical stress-test wording throughout.

## v1.0.1 (2026-12-26) — R2 Remediation
- Added Lean 4 FIFO round-robin queue glue layer (`rrEvictPass_chips_slow_agent`, `rrEvictRounds_collapses_to_L`).
- Tightened §3.2 to Synthetic Analytical Stress Test; fixed independent `lru_cr` reporting in `verify.py`/`make_tables.py`; eliminated `Overfull \hbox` and completed `Premix`/`RLT` author lists.

## v1.0.0 (2026-12-26)
- Initial release of `tailprefix_cr` (Track T).
