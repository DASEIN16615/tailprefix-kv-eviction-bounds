# Verification Audit Report (`tailprefix_cr`, v1.0.2 / R3)

- **Author**: Chengyuan Liu (Capital Normal University, Beijing, China)
- **Date**: 2026-12-27
- **Track**: Track T (Formal Competitive Analysis & Exact Verification, 0 GPU minutes required)

## 1. Lean 4.14.0 Kernel Audit (`[PROOF-LEAN]`)
- **Toolchain**: `leanprover/lean4:v4.14.0` (pure Lean 4 core, zero external packages).
- **Commands executed**:
  - `lake clean && lake build -- -DwarningAsError=true` -> **PASSED (0 warnings, 0 errors)**
  - `lake env lean -DwarningAsError=true Audit.lean` -> **PASSED (12 audited theorems/witnesses)**
- **Forbidden token scan** (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`): **0 matches** in `lean/TailPrefix/`.
- **Axiom check (`#print axioms`)**:
  - `TailPrefix.deficit_wf_step_preserves_cap`: `[propext, Classical.choice, Quot.sound]`
  - `TailPrefix.deficit_wf_evict_preserves_cap`: `[propext, Classical.choice, Quot.sound]`
  - `TailPrefix.offline_oracle_linf_lower_bound`: `[propext, Classical.choice, Quot.sound]`
  - `TailPrefix.stateless_rr_and_lru_theta_n_collapse`: `[propext, Quot.sound]`
  - `TailPrefix.pareto_l1_linf_impossibility`: `[propext, Quot.sound]`
  - `TailPrefix.pareto_capped_lru_feasibility`: `[propext, Quot.sound]`
  - `TailPrefix.non_vacuous_witness_T1`: `[]`
  - `TailPrefix.non_vacuous_witness_T3`: `[]`
  - `TailPrefix.rrEvictPass_chips_slow_agent`: `[propext, Quot.sound]`
  - `TailPrefix.rrEvictRounds_collapses_to_L`: `[propext, Classical.choice, Quot.sound]`
  - `TailPrefix.cold_under_cap_exists`: `[propext, Classical.choice, Quot.sound]`
  - `TailPrefix.capped_lru_hot_zero_invariant`: `[propext, Classical.choice, Quot.sound]`

## 2. Exact Rational & MILP Oracle Verification (`[CERT-EXACT]` + `[ORACLE:opt]`)
- `python3 verify.py` passed with exit code 0, writing `records/verify_results.json`.
- **Baseline reproduction gate**: Reproduced `RR-Evict` (`arXiv:2609.32278v2`) Eq. (2) with **0.00% error** ($\le 15\%$ threshold).
- **Oracle status**: All HiGHS MILP instances returned `OPTIMAL` (0% MIP gap).

## 3. Multi-Seed Synthetic Analytical Stress Test & Negative Controls (`[TRACE-SIM:uncalibrated]`)
- `python3 sim.py` passed with exit code 0 across **7 independent random seeds** with **95% percentile bootstrap CIs** (2,000 resamples).
- **15-config non-proportional $\pm 30\%$ sensitivity scan** (independently perturbing $\alpha, \beta, \gamma$) across **all 4 policies** including `capped_lru(B=4672)`: policy P99 TTFT ranking is **100% invariant** (`deficit_wf < capped_lru(B=4672) < rr_stateless < lru`).
- **3 Negative Controls passed**: Capacity collapse ($C=L_{\max}$), Hot-2 Ping-Pong $L_1$ regression, and Low-Pressure ($q=5\%$) quantile caveat.
- **Explicit limitation**: Analytical latency parameters are scaled from `[LIT: arXiv:2609.20957v1]` without GPU calibration or real cluster trace replay and remain explicitly tagged `[TRACE-SIM:uncalibrated]`.
