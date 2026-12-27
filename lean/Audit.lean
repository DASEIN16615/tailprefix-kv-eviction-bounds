import TailPrefix.Bounds

/-!
  Audit.lean — Axiom & Signature Audit for TailPrefix-CR.
  Every main theorem referenced in the paper is checked via `#print axioms`.
-/

#print axioms TailPrefix.deficit_wf_step_preserves_cap
#print axioms TailPrefix.deficit_wf_evict_preserves_cap
#print axioms TailPrefix.offline_oracle_linf_lower_bound
#print axioms TailPrefix.stateless_rr_and_lru_theta_n_collapse
#print axioms TailPrefix.pareto_l1_linf_impossibility
#print axioms TailPrefix.pareto_capped_lru_feasibility
#print axioms TailPrefix.non_vacuous_witness_T1
#print axioms TailPrefix.non_vacuous_witness_T3
#print axioms TailPrefix.rrEvictPass_chips_slow_agent
#print axioms TailPrefix.rrEvictRounds_collapses_to_L
#print axioms TailPrefix.cold_under_cap_exists
#print axioms TailPrefix.capped_lru_hot_zero_invariant
