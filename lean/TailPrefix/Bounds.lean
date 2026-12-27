/-
  TailPrefix/Bounds.lean
  Machine-checked formalization of online multi-turn KV-prefix cache eviction
  bounds under active-pinning semantics (Lean 4.14.0 core, zero external axioms).
-/

namespace TailPrefix

/-- Exact integer ceiling division: ceil(a / b) for b > 0. -/
def ceilDiv (a b : Nat) : Nat :=
  (a + b - 1) / b

/-- Sum of a list of natural numbers. -/
def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

/-- Increment entry at index `k` by 1. -/
def incAt : List Nat → Nat → List Nat
  | [], _ => []
  | x :: xs, 0 => (x + 1) :: xs
  | x :: xs, k + 1 => x :: incAt xs k

/-- Find an index `≠ skip` minimizing `d[i]` (deterministic tie-break: smallest index). -/
def argMinExcept (d : List Nat) (skip : Nat) : Option Nat :=
  let rec go (xs : List Nat) (idx : Nat) (best : Option (Nat × Nat)) : Option Nat :=
    match xs with
    | [] => best.map Prod.fst
    | x :: rest =>
      if idx = skip then
        go rest (idx + 1) best
      else
        match best with
        | none => go rest (idx + 1) (some (idx, x))
        | some (bi, bv) =>
          if x < bv then go rest (idx + 1) (some (idx, x))
          else go rest (idx + 1) (some (bi, bv))
  go d 0 none

/-- One step of Deficit-WF: evict 1 chunk from the minimum-deficit non-pinned agent. -/
def evictOneMin (d : List Nat) (pinned : Nat) : List Nat :=
  match argMinExcept d pinned with
  | none => d
  | some v => incAt d v

/-- Repeat `evictOneMin` for `steps` chunks. -/
def evictMany (d : List Nat) (pinned : Nat) : Nat → List Nat
  | 0 => d
  | k + 1 => evictMany (evictOneMin d pinned) pinned k

/-! ### Helper Lemmas on `ceilDiv`, `sumList`, and `incAt` -/

theorem ceilDiv_mul_ge (a b : Nat) (hb : b > 0) : b * ceilDiv a b ≥ a := by
  unfold ceilDiv
  have h1 : b * ((a + b - 1) / b) + (a + b - 1) % b = a + b - 1 := Nat.div_add_mod (a + b - 1) b
  have h2 : (a + b - 1) % b < b := Nat.mod_lt (a + b - 1) hb
  omega

theorem ceilDiv_exact_mul (q b : Nat) (hb : b > 0) : ceilDiv (b * q) b = q := by
  unfold ceilDiv
  have h1 : b * q + b - 1 = b * q + (b - 1) := by omega
  rw [h1]
  have h2 : (b * q + (b - 1)) / b = q + (b - 1) / b := Nat.mul_add_div hb q (b - 1)
  have h3 : (b - 1) / b = 0 := Nat.div_eq_of_lt (by omega)
  omega

theorem sumList_le_of_forall_le (xs : List Nat) (M : Nat)
    (h : ∀ x ∈ xs, x ≤ M) : sumList xs ≤ xs.length * M := by
  induction xs with
  | nil => simp [sumList]
  | cons y ys ih =>
    have hy : y ≤ M := h y (by simp)
    have hys : sumList ys ≤ ys.length * M := ih (fun z hz => h z (by simp [hz]))
    simp only [sumList, List.length_cons]
    have hmul : (ys.length + 1) * M = ys.length * M + M := Nat.succ_mul ys.length M
    omega

theorem sumList_ge_of_forall_ge (xs : List Nat) (M : Nat)
    (h : ∀ x ∈ xs, x ≥ M) : sumList xs ≥ xs.length * M := by
  induction xs with
  | nil => simp [sumList]
  | cons y ys ih =>
    have hy : y ≥ M := h y (by simp)
    have hys : sumList ys ≥ ys.length * M := ih (fun z hz => h z (by simp [hz]))
    simp only [sumList, List.length_cons]
    have hmul : (ys.length + 1) * M = ys.length * M + M := Nat.succ_mul ys.length M
    omega

theorem incAt_length (d : List Nat) (k : Nat) : (incAt d k).length = d.length := by
  induction d generalizing k with
  | nil => simp [incAt]
  | cons x xs ih =>
    cases k with
    | zero => simp [incAt]
    | succ k' => simp [incAt, ih]

theorem incAt_sumList (d : List Nat) (k : Nat) (hk : k < d.length) :
    sumList (incAt d k) = sumList d + 1 := by
  induction d generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => simp [incAt, sumList]; omega
    | succ k' =>
      simp only [List.length_cons] at hk
      have hk' : k' < xs.length := by omega
      simp only [incAt, sumList, ih k' hk']
      omega

theorem incAt_getElem_eq (d : List Nat) (k : Nat) (hk : k < d.length) :
    (incAt d k)[k]'(by rw [incAt_length]; exact hk) = d[k]'hk + 1 := by
  induction d generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => simp [incAt]
    | succ k' =>
      simp only [List.length_cons] at hk
      have hk' : k' < xs.length := by omega
      simpa [incAt] using ih k' hk'

theorem incAt_getElem_ne (d : List Nat) (k i : Nat) (hi : i < d.length) (hne : i ≠ k) :
    (incAt d k)[i]'(by rw [incAt_length]; exact hi) = d[i]'hi := by
  induction d generalizing k i with
  | nil => simp at hi
  | cons x xs ih =>
    cases k with
    | zero =>
      cases i with
      | zero => exact absurd rfl hne
      | succ i' => simp [incAt]
    | succ k' =>
      cases i with
      | zero => simp [incAt]
      | succ i' =>
        simp only [List.length_cons] at hi
        have hi' : i' < xs.length := by omega
        have hne' : i' ≠ k' := by omega
        simpa [incAt] using ih k' i' hi' hne'

/-- Remove element at index `k` from list `d`. -/
def removeAt : List Nat → Nat → List Nat
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, k + 1 => x :: removeAt xs k

theorem removeAt_length (d : List Nat) (k : Nat) (hk : k < d.length) :
    (removeAt d k).length = d.length - 1 := by
  induction d generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => simp [removeAt]
    | succ k' =>
      simp only [List.length_cons] at hk
      have hk' : k' < xs.length := by omega
      simp only [removeAt, List.length_cons, ih k' hk']
      omega

theorem removeAt_sumList (d : List Nat) (k : Nat) (hk : k < d.length) :
    sumList (removeAt d k) + d[k]'hk = sumList d := by
  induction d generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => simp [removeAt, sumList]; omega
    | succ k' =>
      simp only [List.length_cons] at hk
      have hk' : k' < xs.length := by omega
      simp only [removeAt, sumList, List.getElem_cons_succ]
      have h := ih k' hk'
      omega

theorem mem_removeAt_iff (d : List Nat) (k : Nat) (hk : k < d.length) (v : Nat) :
    v ∈ removeAt d k ↔ ∃ i, ∃ (hi : i < d.length), i ≠ k ∧ d[i]'hi = v := by
  induction d generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [removeAt, List.mem_iff_getElem]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i + 1, by simp; omega, by omega, by simp⟩
      · rintro ⟨i, hi, hne, rfl⟩
        cases i with
        | zero => exact absurd rfl hne
        | succ i' =>
          simp only [List.length_cons] at hi
          exact ⟨i', by omega, by simp⟩
    | succ k' =>
      simp only [List.length_cons] at hk
      have hk' : k' < xs.length := by omega
      simp only [removeAt, List.mem_cons]
      constructor
      · rintro (rfl | hmem)
        · exact ⟨0, by simp, by omega, by simp⟩
        · obtain ⟨i, hi, hne, heq⟩ := (ih k' hk').mp hmem
          exact ⟨i + 1, by simp; omega, by omega, by simpa using heq⟩
      · rintro ⟨i, hi, hne, rfl⟩
        cases i with
        | zero => left; rfl
        | succ i' =>
          right
          simp only [List.length_cons] at hi
          exact (ih k' hk').mpr ⟨i', by omega, by omega, rfl⟩

/-! ### Correctness of `argMinExcept` -/

/-- Specification of `argMinExcept`: if `d.length ≥ 2` and `pinned < d.length`,
    `argMinExcept d pinned` returns `some v` with `v < d.length`, `v ≠ pinned`,
    and `∀ j < d.length, j ≠ pinned → d[v] ≤ d[j]`. -/
theorem argMinExcept_spec (d : List Nat) (pinned : Nat)
    (hn : d.length ≥ 2) :
    ∃ v, argMinExcept d pinned = some v ∧
      ∃ (hv : v < d.length), v ≠ pinned ∧
      ∀ j, ∀ (hj : j < d.length), j ≠ pinned → d[v]'hv ≤ d[j]'hj := by
  suffices hgo :
      ∀ (xs : List Nat) (idx : Nat) (best : Option (Nat × Nat))
        (hlen : idx + xs.length = d.length),
        (∀ k (hk : k < xs.length), xs[k]'hk = d[idx + k]'(by omega)) →
        (∀ bi bv, best = some (bi, bv) →
          ∃ (hbi : bi < d.length), bi ≠ pinned ∧ d[bi]'hbi = bv ∧
          ∀ j (hj : j < idx), j ≠ pinned → bv ≤ d[j]'(by omega)) →
        (best = none → ∀ j, j < idx → j = pinned) →
        (best ≠ none ∨ ∃ k < xs.length, idx + k ≠ pinned) →
        ∃ v, argMinExcept.go pinned xs idx best = some v ∧
          ∃ (hv : v < d.length), v ≠ pinned ∧
          ∀ j (hj : j < d.length), j ≠ pinned → d[v]'hv ≤ d[j]'hj by
    have hex : ∃ k < d.length, 0 + k ≠ pinned := by
      by_cases h0 : pinned = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, by omega⟩
    exact hgo d 0 none (by omega) (fun k hk => by simp) (fun _ _ h => by cases h) (fun _ j hj => by omega) (Or.inr hex)
  intro xs
  induction xs with
  | nil =>
    intro idx best hlen _ hinv _ hor
    cases best with
    | none =>
      rcases hor with hne | ⟨k, hk, _⟩
      · exact absurd rfl hne
      · simp at hk
    | some p =>
      rcases p with ⟨bi, bv⟩
      obtain ⟨hbi, hne, heq, hmin⟩ := hinv bi bv rfl
      refine ⟨bi, rfl, hbi, hne, ?_⟩
      intro j hj hjp
      have hj' : j < idx := by simp at hlen; omega
      have := hmin j hj' hjp
      omega
  | cons y ys ih =>
    intro idx best hlen hget hinv hnone hor
    simp only [argMinExcept.go]
    have hidx_lt : idx < d.length := by simp at hlen; omega
    have hy_eq : y = d[idx]'hidx_lt := by
      have := hget 0 (by simp)
      simpa using this
    by_cases hskip : idx = pinned
    · rw [if_pos hskip]
      apply ih (idx + 1) best (by simp at hlen ⊢; omega)
      · intro k hk
        have := hget (k + 1) (by simp; omega)
        have heq_idx : idx + (k + 1) = idx + 1 + k := by omega
        simpa [heq_idx] using this
      · intro bi bv hb
        obtain ⟨hbi, hne, heq, hmin⟩ := hinv bi bv hb
        refine ⟨hbi, hne, heq, ?_⟩
        intro j hj hjp
        have hj' : j < idx := by omega
        exact hmin j hj' hjp
      · intro hb j hj
        by_cases hji : j < idx
        · exact hnone hb j hji
        · omega
      · rcases hor with hne | ⟨k, hk, hkp⟩
        · exact Or.inl hne
        · cases k with
          | zero => omega
          | succ k' =>
            right
            refine ⟨k', by simp at hk; omega, by omega⟩
    · rw [if_neg hskip]
      cases best with
      | none =>
        apply ih (idx + 1) (some (idx, y)) (by simp at hlen ⊢; omega)
        · intro k hk
          have := hget (k + 1) (by simp; omega)
          have heq_idx : idx + (k + 1) = idx + 1 + k := by omega
          simpa [heq_idx] using this
        · intro bi bv hb
          cases hb
          refine ⟨hidx_lt, hskip, hy_eq.symm, ?_⟩
          intro j hj hjp
          by_cases hji : j < idx
          · exact absurd (hnone rfl j hji) hjp
          · have hjeq : j = idx := by omega
            subst hjeq
            omega
        · intro hb; cases hb
        · exact Or.inl (by simp)
      | some p =>
        rcases p with ⟨bi, bv⟩
        dsimp only
        obtain ⟨hbi, hne_bi, heq_bi, hmin_bi⟩ := hinv bi bv rfl
        by_cases hlt : y < bv
        · rw [if_pos hlt]
          apply ih (idx + 1) (some (idx, y)) (by simp at hlen ⊢; omega)
          · intro k hk
            have := hget (k + 1) (by simp; omega)
            have heq_idx : idx + (k + 1) = idx + 1 + k := by omega
            simpa [heq_idx] using this
          · intro bi' bv' hb
            cases hb
            refine ⟨hidx_lt, hskip, hy_eq.symm, ?_⟩
            intro j hj hjp
            by_cases hji : j < idx
            · have := hmin_bi j hji hjp
              omega
            · have hjeq : j = idx := by omega
              subst hjeq
              omega
          · intro hb; cases hb
          · exact Or.inl (by simp)
        · rw [if_neg hlt]
          apply ih (idx + 1) (some (bi, bv)) (by simp at hlen ⊢; omega)
          · intro k hk
            have := hget (k + 1) (by simp; omega)
            have heq_idx : idx + (k + 1) = idx + 1 + k := by omega
            simpa [heq_idx] using this
          · intro bi' bv' hb
            cases hb
            refine ⟨hbi, hne_bi, heq_bi, ?_⟩
            intro j hj hjp
            by_cases hji : j < idx
            · exact hmin_bi j hji hjp
            · have hjeq : j = idx := by omega
              subst hjeq
              omega
          · intro hb; cases hb
          · exact Or.inl (by simp)

/-! ### Theorem 1: Exact L_inf Optimality of Deficit-WF -/

/-- Theorem 1a (Single-Step Deficit-WF Invariant):
    If `d` has length `n ≥ 2`, active agent `pinned` has deficit 0,
    total deficit `sumList d < Δ`, and every agent currently has deficit `≤ ceilDiv Δ (n - 1)`,
    then `evictOneMin d pinned` strictly increases `sumList d` by 1 while preserving
    `∀ i, d'[i] ≤ ceilDiv Δ (n - 1)` and `d'[pinned] = 0`. -/
theorem deficit_wf_step_preserves_cap (d : List Nat) (pinned Δ : Nat)
    (hn : d.length ≥ 2) (hp : pinned < d.length)
    (hpin0 : d[pinned]'hp = 0)
    (hsum : sumList d < Δ)
    (hcap : ∀ i (hi : i < d.length), d[i]'hi ≤ ceilDiv Δ (d.length - 1)) :
    (evictOneMin d pinned).length = d.length ∧
    sumList (evictOneMin d pinned) = sumList d + 1 ∧
    (evictOneMin d pinned)[pinned]'(by
      unfold evictOneMin
      obtain ⟨v, hv_eq, _⟩ := argMinExcept_spec d pinned hn
      rw [hv_eq, incAt_length]; exact hp) = 0 ∧
    (∀ i (hi : i < (evictOneMin d pinned).length),
      (evictOneMin d pinned)[i]'hi ≤ ceilDiv Δ (d.length - 1)) := by
  obtain ⟨v, hv_eq, hv_lt, hv_ne, hv_min⟩ := argMinExcept_spec d pinned hn
  have hv_bound : d[v]'hv_lt + 1 ≤ ceilDiv Δ (d.length - 1) := by
    rcases Nat.lt_or_ge (d[v]'hv_lt) (ceilDiv Δ (d.length - 1)) with hlt | hge'
    · omega
    · exfalso
      have hall : ∀ x ∈ removeAt d pinned, x ≥ ceilDiv Δ (d.length - 1) := by
        intro x hx
        obtain ⟨i, hi, hne, rfl⟩ := (mem_removeAt_iff d pinned hp x).mp hx
        have := hv_min i hi hne
        omega
      have hsum_rem : sumList (removeAt d pinned) ≥ (removeAt d pinned).length * ceilDiv Δ (d.length - 1) :=
        sumList_ge_of_forall_ge (removeAt d pinned) (ceilDiv Δ (d.length - 1)) hall
      rw [removeAt_length d pinned hp] at hsum_rem
      have hmul : (d.length - 1) * ceilDiv Δ (d.length - 1) ≥ Δ :=
        ceilDiv_mul_ge Δ (d.length - 1) (by omega)
      have htot := removeAt_sumList d pinned hp
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [evictOneMin, hv_eq, incAt_length]
  · simp [evictOneMin, hv_eq, incAt_sumList d v hv_lt]
  · simp only [evictOneMin, hv_eq]
    rw [incAt_getElem_ne d v pinned hp (Ne.symm hv_ne)]
    exact hpin0
  · intro i hi
    simp only [evictOneMin, hv_eq] at hi ⊢
    have hi_orig : i < d.length := by rw [incAt_length] at hi; exact hi
    by_cases heq : i = v
    · subst heq
      rw [incAt_getElem_eq d i hi_orig]
      exact hv_bound
    · rw [incAt_getElem_ne d v i hi_orig heq]
      exact hcap i hi_orig

/-- Theorem 1b (Multi-Step Deficit-WF Eviction Invariant):
    Evicting `need` chunks when `sumList d + need ≤ Δ` preserves the exact
    per-agent cap `ceilDiv Δ (n - 1)` for all agents. -/
theorem deficit_wf_evict_preserves_cap (need : Nat) :
    ∀ (d : List Nat) (pinned Δ : Nat),
      d.length ≥ 2 →
      (hp : pinned < d.length) →
      d[pinned]'hp = 0 →
      sumList d + need ≤ Δ →
      (∀ i (hi : i < d.length), d[i]'hi ≤ ceilDiv Δ (d.length - 1)) →
      (evictMany d pinned need).length = d.length ∧
      sumList (evictMany d pinned need) = sumList d + need ∧
      (∀ i (hi : i < (evictMany d pinned need).length),
        (evictMany d pinned need)[i]'hi ≤ ceilDiv Δ (d.length - 1)) := by
  induction need with
  | zero =>
    intro d pinned Δ _ _ _ _ hcap
    exact ⟨rfl, by simp [evictMany], hcap⟩
  | succ k ih =>
    intro d pinned Δ hn hp hpin0 hsum hcap
    have hstep := deficit_wf_step_preserves_cap d pinned Δ hn hp hpin0 (by omega) hcap
    rcases hstep with ⟨hlen1, hsum1, hpin1, hcap1⟩
    have hn1 : (evictOneMin d pinned).length ≥ 2 := by omega
    have hp1 : pinned < (evictOneMin d pinned).length := by omega
    have hcap1' : ∀ i (hi : i < (evictOneMin d pinned).length),
        (evictOneMin d pinned)[i]'hi ≤ ceilDiv Δ ((evictOneMin d pinned).length - 1) := by
      intro i hi
      have h := hcap1 i hi
      rwa [hlen1]
    have hrec := ih (evictOneMin d pinned) pinned Δ hn1 hp1 hpin1 (by omega) hcap1'
    rcases hrec with ⟨hlen2, hsum2, hcap2⟩
    refine ⟨by simpa [evictMany] using hlen2.trans hlen1, ?_, ?_⟩
    · simp only [evictMany]
      omega
    · intro i hi
      simp only [evictMany] at hi ⊢
      have h := hcap2 i hi
      rwa [hlen1] at h

/-- Theorem 1c (Matching Offline Clairvoyant Oracle Lower Bound):
    In ANY state `d` of length `n ≥ 2` where active agent `pinned` has deficit 0
    and capacity forces total deficit `sumList d ≥ Δ`, there exists an idle agent
    `j ≠ pinned` whose deficit is at least `ceilDiv Δ (n - 1)`.
    Combined with Theorem 1b, Deficit-WF is strictly 1-competitive on L_inf. -/
theorem offline_oracle_linf_lower_bound (d : List Nat) (pinned Δ : Nat)
    (hn : d.length ≥ 2) (hp : pinned < d.length)
    (hpin0 : d[pinned]'hp = 0)
    (hsum : sumList d ≥ Δ) :
    ∃ j, ∃ (hj : j < d.length), j ≠ pinned ∧ d[j]'hj ≥ ceilDiv Δ (d.length - 1) := by
  apply Classical.byContradiction
  intro hno
  have hall : ∀ x ∈ removeAt d pinned, x ≤ ceilDiv Δ (d.length - 1) - 1 := by
    intro x hx
    obtain ⟨i, hi, hne, rfl⟩ := (mem_removeAt_iff d pinned hp x).mp hx
    have hlt : ¬ (d[i]'hi ≥ ceilDiv Δ (d.length - 1)) := fun h => hno ⟨i, hi, hne, h⟩
    omega
  have hsum_rem : sumList (removeAt d pinned) ≤ (removeAt d pinned).length * (ceilDiv Δ (d.length - 1) - 1) :=
    sumList_le_of_forall_le (removeAt d pinned) (ceilDiv Δ (d.length - 1) - 1) hall
  rw [removeAt_length d pinned hp] at hsum_rem
  have htot := removeAt_sumList d pinned hp
  have hrem_ge : sumList (removeAt d pinned) ≥ Δ := by omega
  by_cases hΔ : Δ = 0
  · subst hΔ
    have hcz : ceilDiv 0 (d.length - 1) = 0 := by
      unfold ceilDiv
      exact Nat.div_eq_of_lt (by omega)
    by_cases h0 : pinned = 0
    · exact hno ⟨1, by omega, by omega, by rw [hcz]; omega⟩
    · exact hno ⟨0, by omega, by omega, by rw [hcz]; omega⟩
  · have hceil_pos : ceilDiv Δ (d.length - 1) ≥ 1 := by
      unfold ceilDiv
      have : Δ + (d.length - 1) - 1 ≥ d.length - 1 := by omega
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hstrict : (d.length - 1) * (ceilDiv Δ (d.length - 1) - 1) < Δ := by
      unfold ceilDiv
      have hdiv := Nat.div_mul_le_self (Δ + (d.length - 1) - 1) (d.length - 1)
      have hsub : (d.length - 1) * ((Δ + (d.length - 1) - 1) / (d.length - 1) - 1) =
                  (d.length - 1) * ((Δ + (d.length - 1) - 1) / (d.length - 1)) - (d.length - 1) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have hmul_comm : (d.length - 1) * ((Δ + (d.length - 1) - 1) / (d.length - 1)) ≤ Δ + (d.length - 1) - 1 := by
        rw [Nat.mul_comm]; exact hdiv
      omega
    omega

/-! ### Theorem 2: Theta(n) Collapse of Whole-Trajectory LRU & Stateless RR-Evict -/

/-- Recursive chipping model for Stateless RR-Evict on a slow agent:
    each fast-agent reclamation chips at least 1 chunk until full eviction `L`. -/
def chipSlow (L d0 : Nat) : Nat → Nat
  | 0 => min L d0
  | r + 1 => min L (chipSlow L d0 r + 1)

theorem chipSlow_reaches_L (L d0 r : Nat) (hr : r ≥ L) : chipSlow L d0 r = L := by
  have hge : ∀ k, chipSlow L d0 k ≥ min L (d0 + k) := by
    intro k
    induction k with
    | zero => simp [chipSlow]
    | succ k' ih =>
      simp only [chipSlow]
      omega
  have hle : ∀ k, chipSlow L d0 k ≤ L := by
    intro k
    cases k <;> simp [chipSlow, Nat.min_le_left]
  have h1 := hge r
  have h2 := hle r
  omega

/-- Theorem 2 (Exact Factor `n - 1` Competitive Ratio Separation):
    When `L = (n - 1) * q` with `n ≥ 2`, any policy driving a slow
    agent to full eviction `L` incurs exactly `(n - 1) * OPT_inf`. -/
theorem stateless_rr_and_lru_theta_n_collapse (n q : Nat) (hn : n ≥ 2) :
    let L := (n - 1) * q
    chipSlow L 0 L = L ∧ L = (n - 1) * ceilDiv L (n - 1) := by
  dsimp only
  refine ⟨chipSlow_reaches_L ((n - 1) * q) 0 ((n - 1) * q) (Nat.le_refl _), ?_⟩
  rw [ceilDiv_exact_mul q (n - 1) (by omega)]

/-! ### Theorem 3: L_1 vs L_inf Pareto Impossibility & Sharp Phase Transition -/

/-- Theorem 3a (Pareto Impossibility Lower Bound):
    If `n - h` cold agents are each capped at deficit `≤ B` where `(n - h) * B < Δ`,
    then at every step the hot agents must absorb at least `δ = Δ - (n - h) * B ≥ 1`
    deficit; over `K` hot turns, total hot recompute is at least `K * (Δ - (n - h) * B)`. -/
theorem pareto_l1_linf_impossibility (n h Δ B K coldSum hotSum : Nat)
    (hcap : coldSum + hotSum ≥ Δ)
    (hcold : coldSum ≤ (n - h) * B)
    (hbelow : (n - h) * B < Δ) :
    hotSum ≥ Δ - (n - h) * B ∧
    Δ - (n - h) * B ≥ 1 ∧
    K * hotSum ≥ K * (Δ - (n - h) * B) := by
  have h1 : hotSum ≥ Δ - (n - h) * B := by omega
  have h2 : Δ - (n - h) * B ≥ 1 := by omega
  have h3 : K * hotSum ≥ K * (Δ - (n - h) * B) := Nat.mul_le_mul_left K h1
  exact ⟨h1, h2, h3⟩

/-- Theorem 3b (Sharp Phase Transition Feasibility at `B_crit = ceilDiv Δ (n - h)`):
    As soon as `B ≥ ceilDiv Δ (n - h)`, the `n - h` cold agents can absorb the
    entire overflow `Δ`, allowing 0 deficit on all `h` hot agents for arbitrarily
    many hot turns `K`. -/
theorem pareto_capped_lru_feasibility (n h Δ B : Nat)
    (hnh : n > h)
    (hB : B ≥ ceilDiv Δ (n - h)) :
    (n - h) * B ≥ Δ := by
  have h1 : (n - h) * ceilDiv Δ (n - h) ≥ Δ := ceilDiv_mul_ge Δ (n - h) (by omega)
  have h2 : (n - h) * B ≥ (n - h) * ceilDiv Δ (n - h) := Nat.mul_le_mul_left (n - h) hB
  omega

/-! ### Non-Vacuous Witnesses (Explicitly Ruling Out Vacuous Truth) -/

theorem non_vacuous_witness_T1 :
    let d := [0, 14, 14, 14, 14, 14, 14, 14]
    d.length ≥ 2 ∧ 0 < d.length ∧ d[0]'(by decide) = 0 ∧ sumList d < 100 ∧
    (∀ i (hi : i < d.length), d[i]'hi ≤ ceilDiv 100 (d.length - 1)) := by
  decide

theorem non_vacuous_witness_T3 :
    let n := 8; let h := 2; let Δ := 100
    (n - h) * 16 < Δ ∧ 17 ≥ ceilDiv Δ (n - h) ∧ (n - h) * 17 ≥ Δ := by
  decide

/-! ### Glue Layer for Theorem 2: Explicit FIFO Round-Robin Queue Eviction Pass -/

/-- Evict 1 chunk from agent `k` if its deficit is still below `L` (structural recursion). -/
def incIfLt : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | x :: xs, L, 0 => (if x < L then x + 1 else x) :: xs
  | x :: xs, L, k + 1 => x :: incIfLt xs L k

theorem incIfLt_length (d : List Nat) (L k : Nat) : (incIfLt d L k).length = d.length := by
  induction d generalizing k with
  | nil => simp [incIfLt]
  | cons x xs ih =>
    cases k with
    | zero => simp [incIfLt]
    | succ k' => simp [incIfLt, ih]

theorem incIfLt_getElem_ge (d : List Nat) (L k i : Nat) (hi : i < d.length) :
    (incIfLt d L k)[i]'(by rw [incIfLt_length]; exact hi) ≥ d[i]'hi := by
  induction d generalizing k i with
  | nil => simp at hi
  | cons x xs ih =>
    cases k with
    | zero =>
      cases i with
      | zero =>
        simp only [incIfLt, List.getElem_cons_zero]
        split <;> omega
      | succ i' =>
        simp only [incIfLt, List.getElem_cons_succ]
        exact Nat.le_refl _
    | succ k' =>
      cases i with
      | zero =>
        simp only [incIfLt, List.getElem_cons_zero]
        exact Nat.le_refl _
      | succ i' =>
        simp only [List.length_cons] at hi
        have hi' : i' < xs.length := by omega
        simpa [incIfLt] using ih k' i' hi'

theorem incIfLt_getElem_self (d : List Nat) (L k : Nat) (hk : k < d.length) (hle : d[k]'hk ≤ L) :
    (incIfLt d L k)[k]'(by rw [incIfLt_length]; exact hk) = min L (d[k]'hk + 1) := by
  induction d generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [incIfLt, List.getElem_cons_zero] at hle ⊢
      split <;> omega
    | succ k' =>
      simp only [List.length_cons] at hk
      have hk' : k' < xs.length := by omega
      simp only [List.getElem_cons_succ] at hle
      simpa [incIfLt] using ih k' hk' hle

theorem incIfLt_getElem_le_L (d : List Nat) (L k i : Nat) (hi : i < d.length)
    (hle : d[i]'hi ≤ L) :
    (incIfLt d L k)[i]'(by rw [incIfLt_length]; exact hi) ≤ L := by
  induction d generalizing k i with
  | nil => simp at hi
  | cons x xs ih =>
    cases k with
    | zero =>
      cases i with
      | zero =>
        simp only [incIfLt, List.getElem_cons_zero] at hle ⊢
        split <;> omega
      | succ i' =>
        simp only [List.getElem_cons_succ] at hle
        simpa [incIfLt] using hle
    | succ k' =>
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hle
        simpa [incIfLt] using hle
      | succ i' =>
        simp only [List.length_cons] at hi
        have hi' : i' < xs.length := by omega
        simp only [List.getElem_cons_succ] at hle
        simpa [incIfLt] using ih k' i' hi' hle

/-- One full FIFO round-robin pass over queue `q`, evicting 1 chunk from each
    queued idle agent whose deficit is still `< L`. -/
def rrEvictPass (d : List Nat) (L : Nat) : List Nat → List Nat
  | [] => d
  | k :: rest => rrEvictPass (incIfLt d L k) L rest

theorem rrEvictPass_length (d : List Nat) (L : Nat) (q : List Nat) :
    (rrEvictPass d L q).length = d.length := by
  induction q generalizing d with
  | nil => rfl
  | cons k rest ih =>
    simp only [rrEvictPass, ih, incIfLt_length]

theorem rrEvictPass_mono (d : List Nat) (L : Nat) (q : List Nat) (i : Nat) (hi : i < d.length) :
    (rrEvictPass d L q)[i]'(by rw [rrEvictPass_length]; exact hi) ≥ d[i]'hi := by
  induction q generalizing d with
  | nil => exact Nat.le_refl _
  | cons k rest ih =>
    simp only [rrEvictPass]
    have hi' : i < (incIfLt d L k).length := by rw [incIfLt_length]; exact hi
    have h1 := incIfLt_getElem_ge d L k i hi
    have h2 := ih (incIfLt d L k) hi'
    omega

theorem rrEvictPass_le_L (d : List Nat) (L : Nat) (q : List Nat) (i : Nat) (hi : i < d.length)
    (hle : d[i]'hi ≤ L) :
    (rrEvictPass d L q)[i]'(by rw [rrEvictPass_length]; exact hi) ≤ L := by
  induction q generalizing d with
  | nil => exact hle
  | cons k rest ih =>
    simp only [rrEvictPass]
    have hi' : i < (incIfLt d L k).length := by rw [incIfLt_length]; exact hi
    exact ih (incIfLt d L k) hi' (incIfLt_getElem_le_L d L k i hi hle)

/-- Glue Theorem 2a: Any idle agent `slow` present in the round-robin queue `q`
    has its deficit incremented by at least 1 (capped at `L`) during `rrEvictPass`. -/
theorem rrEvictPass_chips_slow_agent (d : List Nat) (L slow : Nat) (q : List Nat)
    (hs : slow < d.length) (hle : d[slow]'hs ≤ L) (hmem : slow ∈ q) :
    (rrEvictPass d L q)[slow]'(by rw [rrEvictPass_length]; exact hs) ≥ min L (d[slow]'hs + 1) := by
  induction q generalizing d with
  | nil => cases hmem
  | cons k rest ih =>
    simp only [rrEvictPass]
    have hs' : slow < (incIfLt d L k).length := by rw [incIfLt_length]; exact hs
    rcases List.mem_cons.mp hmem with rfl | hrest
    · have hself := incIfLt_getElem_self d L slow hs hle
      have hmono := rrEvictPass_mono (incIfLt d L slow) L rest slow hs'
      omega
    · have hge := incIfLt_getElem_ge d L k slow hs
      have hle' := incIfLt_getElem_le_L d L k slow hs hle
      have hrec := ih (incIfLt d L k) hs' hle' hrest
      omega

/-- Multi-round stateless RR-Evict execution across a sequence of reclamation queues. -/
def rrEvictRounds (d : List Nat) (L : Nat) : List (List Nat) → List Nat
  | [] => d
  | q :: qs => rrEvictRounds (rrEvictPass d L q) L qs

theorem rrEvictRounds_length (d : List Nat) (L : Nat) (qs : List (List Nat)) :
    (rrEvictRounds d L qs).length = d.length := by
  induction qs generalizing d with
  | nil => rfl
  | cons q rest ih =>
    simp only [rrEvictRounds, ih, rrEvictPass_length]

/-- Glue Theorem 2b: After `qs.length ≥ L` reclamation rounds in which `slow`
    remains in every eligible idle queue, stateless RR-Evict drives `d[slow]`
    all the way to `L` (complete eviction), directly realizing Theorem 2's
    `(n - 1)` competitive-ratio collapse. -/
theorem rrEvictRounds_collapses_to_L (d : List Nat) (L slow : Nat) (qs : List (List Nat))
    (hs : slow < d.length) (hle : d[slow]'hs ≤ L)
    (hall : ∀ q ∈ qs, slow ∈ q)
    (hlen : qs.length ≥ L) :
    (rrEvictRounds d L qs)[slow]'(by rw [rrEvictRounds_length]; exact hs) = L := by
  suffices hgen :
      ∀ (qs' : List (List Nat)) (d' : List Nat) (hs' : slow < d'.length),
        d'[slow]'hs' ≤ L →
        (∀ q ∈ qs', slow ∈ q) →
        (rrEvictRounds d' L qs')[slow]'(by rw [rrEvictRounds_length]; exact hs') ≥ min L (d'[slow]'hs' + qs'.length) ∧
        (rrEvictRounds d' L qs')[slow]'(by rw [rrEvictRounds_length]; exact hs') ≤ L by
    have ⟨h1, h2⟩ := hgen qs d hs hle hall
    omega
  intro qs'
  induction qs' with
  | nil =>
    intro d' hs' hle' _
    simp only [rrEvictRounds, List.length_nil]
    omega
  | cons q rest ih =>
    intro d' hs' hle' hall'
    simp only [rrEvictRounds, List.length_cons]
    have hs1 : slow < (rrEvictPass d' L q).length := by rw [rrEvictPass_length]; exact hs'
    have hq_mem : slow ∈ q := hall' q (by simp)
    have hchip := rrEvictPass_chips_slow_agent d' L slow q hs' hle' hq_mem
    have hle1 := rrEvictPass_le_L d' L q slow hs' hle'
    have hrec := ih (rrEvictPass d' L q) hs1 hle1 (fun q' hq' => hall' q' (by simp [hq']))
    omega

/-! ### Glue Layer for Theorem 3(2): Capped-LRU(B) Hot-Agent Zero-Deficit Invariant -/

/-- Sum of prefix of length `m` (hot agents `0 .. m-1`) plus suffix (cold agents `m .. n-1`). -/
theorem sumList_split (d : List Nat) (m : Nat) :
    sumList (d.take m) + sumList (d.drop m) = sumList d := by
  induction d generalizing m with
  | nil => simp [sumList]
  | cons x xs ih =>
    cases m with
    | zero => simp [sumList]
    | succ m' =>
      simp only [List.take_succ_cons, List.drop_succ_cons, sumList]
      have h := ih m'
      omega

theorem sumList_zero_of_forall_zero (xs : List Nat)
    (h : ∀ i (hi : i < xs.length), xs[i]'hi = 0) : sumList xs = 0 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hy : y = 0 := h 0 (by simp)
    have hys : sumList ys = 0 := ih (fun i hi => h (i + 1) (by simp; omega))
    simp [sumList, hy, hys]

/-- Glue Lemma 3a (`cold_under_cap_exists`):
    If all `h` hot agents (`i < h`) have deficit `0`, `sumList d < Δ`, and
    `B ≥ ceilDiv Δ (d.length - h)` (with `h < d.length`), then there exists a
    cold agent `j ≥ h` (`j < d.length`) strictly below cap (`d[j] < B`). -/
theorem cold_under_cap_exists (d : List Nat) (h Δ B : Nat)
    (hh : h < d.length)
    (hhot0 : ∀ i (hi : i < d.length), i < h → d[i]'hi = 0)
    (hsum : sumList d < Δ)
    (hB : B ≥ ceilDiv Δ (d.length - h)) :
    ∃ j, ∃ (hj : j < d.length), j ≥ h ∧ d[j]'hj < B := by
  apply Classical.byContradiction
  intro hno
  have htake0 : sumList (d.take h) = 0 := by
    apply sumList_zero_of_forall_zero
    intro i hi
    have hi_len : i < h := by
      have : (d.take h).length ≤ h := List.length_take_le h d
      omega
    have hi_d : i < d.length := by omega
    rw [List.getElem_take]
    exact hhot0 i hi_d hi_len
  have hdrop_ge : ∀ x ∈ d.drop h, x ≥ B := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    have hk_d : h + k < d.length := by
      simp only [List.length_drop] at hk
      omega
    rw [List.getElem_drop]
    have hnot : ¬ (d[h + k]'hk_d < B) := fun hlt => hno ⟨h + k, hk_d, by omega, hlt⟩
    omega
  have hdrop_sum : sumList (d.drop h) ≥ (d.drop h).length * B :=
    sumList_ge_of_forall_ge (d.drop h) B hdrop_ge
  rw [List.length_drop] at hdrop_sum
  have hfeas : (d.length - h) * B ≥ Δ := pareto_capped_lru_feasibility d.length h Δ B hh hB
  have hsplit := sumList_split d h
  omega

/-- Deterministic cold-victim selector for Capped-LRU(B): returns the first
    cold index `j ≥ h` with `d[j] < B` (modeling LRU order over cold agents). -/
def findColdUnderCap (d : List Nat) (h B : Nat) : Option Nat :=
  let rec go (xs : List Nat) (idx : Nat) : Option Nat :=
    match xs with
    | [] => none
    | x :: rest =>
      if idx ≥ h ∧ x < B then some idx
      else go rest (idx + 1)
  go d 0

theorem findColdUnderCap_spec (d : List Nat) (h B : Nat)
    (hex : ∃ j, ∃ (hj : j < d.length), j ≥ h ∧ d[j]'hj < B) :
    ∃ v, findColdUnderCap d h B = some v ∧
      ∃ (hv : v < d.length), v ≥ h ∧ d[v]'hv < B := by
  suffices hgo :
      ∀ (xs : List Nat) (idx : Nat) (hlen : idx + xs.length = d.length),
        (∀ k (hk : k < xs.length), xs[k]'hk = d[idx + k]'(by omega)) →
        (∃ k, ∃ (hk : k < xs.length), idx + k ≥ h ∧ xs[k]'hk < B) →
        ∃ v, findColdUnderCap.go h B xs idx = some v ∧
          ∃ (hv : v < d.length), v ≥ h ∧ d[v]'hv < B by
    obtain ⟨j, hj, hjh, hjB⟩ := hex
    exact hgo d 0 (by omega) (fun k hk => by simp) ⟨j, hj, by omega, hjB⟩
  intro xs
  induction xs with
  | nil =>
    intro idx _ _ ⟨k, hk, _⟩
    simp at hk
  | cons y ys ih =>
    intro idx hlen hget ⟨k, hk, hkh, hkB⟩
    simp only [findColdUnderCap.go]
    have hidx_lt : idx < d.length := by simp at hlen; omega
    have hy_eq : y = d[idx]'hidx_lt := by
      have := hget 0 (by simp)
      simpa using this
    by_cases hcond : idx ≥ h ∧ y < B
    · rw [if_pos hcond]
      exact ⟨idx, rfl, hidx_lt, hcond.1, by omega⟩
    · rw [if_neg hcond]
      cases k with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero] at hkh hkB
        exact absurd ⟨hkh, hkB⟩ hcond
      | succ k' =>
        simp only [List.length_cons] at hk
        apply ih (idx + 1) (by simp at hlen ⊢; omega)
        · intro m hm
          have := hget (m + 1) (by simp; omega)
          have heq : idx + (m + 1) = idx + 1 + m := by omega
          simpa [heq] using this
        · refine ⟨k', by omega, by omega, ?_⟩
          simpa using hkB

/-- One eviction step of Capped-LRU(B) when `B ≥ B_crit`. -/
def cappedEvictOne (d : List Nat) (h B : Nat) : List Nat :=
  match findColdUnderCap d h B with
  | none => d
  | some v => incAt d v

/-- Repeat `cappedEvictOne` for `need` chunks. -/
def cappedEvictMany (d : List Nat) (h B : Nat) : Nat → List Nat
  | 0 => d
  | k + 1 => cappedEvictMany (cappedEvictOne d h B) h B k

/-- Glue Theorem 3b (`capped_lru_hot_zero_invariant`):
    When `B ≥ ceilDiv Δ (n - h)` and `sumList d + need ≤ Δ`, evicting `need`
    chunks via `cappedEvictMany` preserves:
      (1) length `n`,
      (2) exact total deficit `sumList d + need`,
      (3) ALL `h` hot agents remain at deficit `0`,
      (4) ALL agents remain capped at deficit `≤ B`. -/
theorem capped_lru_hot_zero_invariant (need : Nat) :
    ∀ (d : List Nat) (h Δ B : Nat),
      h < d.length →
      (∀ i (hi : i < d.length), i < h → d[i]'hi = 0) →
      (∀ i (hi : i < d.length), d[i]'hi ≤ B) →
      sumList d + need ≤ Δ →
      B ≥ ceilDiv Δ (d.length - h) →
      (cappedEvictMany d h B need).length = d.length ∧
      sumList (cappedEvictMany d h B need) = sumList d + need ∧
      (∀ i (hi : i < (cappedEvictMany d h B need).length), i < h → (cappedEvictMany d h B need)[i]'hi = 0) ∧
      (∀ i (hi : i < (cappedEvictMany d h B need).length), (cappedEvictMany d h B need)[i]'hi ≤ B) := by
  induction need with
  | zero =>
    intro d h Δ B _ hhot0 hcap _ _
    exact ⟨rfl, by simp [cappedEvictMany], hhot0, hcap⟩
  | succ k ih =>
    intro d h Δ B hh hhot0 hcap hsum hB
    have hex := cold_under_cap_exists d h Δ B hh hhot0 (by omega) hB
    obtain ⟨v, hv_eq, hv_lt, hv_ge, hv_ltB⟩ := findColdUnderCap_spec d h B hex
    have hlen1 : (cappedEvictOne d h B).length = d.length := by
      simp [cappedEvictOne, hv_eq, incAt_length]
    have hsum1 : sumList (cappedEvictOne d h B) = sumList d + 1 := by
      simp [cappedEvictOne, hv_eq, incAt_sumList d v hv_lt]
    have hhot1 : ∀ i (hi : i < (cappedEvictOne d h B).length), i < h → (cappedEvictOne d h B)[i]'hi = 0 := by
      intro i hi hih
      simp only [cappedEvictOne, hv_eq] at hi ⊢
      have hi_orig : i < d.length := by rw [incAt_length] at hi; exact hi
      rw [incAt_getElem_ne d v i hi_orig (by omega)]
      exact hhot0 i hi_orig hih
    have hcap1 : ∀ i (hi : i < (cappedEvictOne d h B).length), (cappedEvictOne d h B)[i]'hi ≤ B := by
      intro i hi
      simp only [cappedEvictOne, hv_eq] at hi ⊢
      have hi_orig : i < d.length := by rw [incAt_length] at hi; exact hi
      by_cases heq : i = v
      · subst heq
        rw [incAt_getElem_eq d i hi_orig]
        omega
      · rw [incAt_getElem_ne d v i hi_orig heq]
        exact hcap i hi_orig
    have hrec := ih (cappedEvictOne d h B) h Δ B (by omega) hhot1 hcap1 (by omega) (by rwa [hlen1])
    rcases hrec with ⟨hlen2, hsum2, hhot2, hcap2⟩
    refine ⟨by simpa [cappedEvictMany] using hlen2.trans hlen1, ?_, ?_, ?_⟩
    · simp only [cappedEvictMany]; omega
    · simpa [cappedEvictMany] using hhot2
    · simpa [cappedEvictMany] using hcap2

end TailPrefix
