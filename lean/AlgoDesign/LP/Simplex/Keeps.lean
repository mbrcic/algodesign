/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.LP.Simplex.Pivot
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# The simplex method: the start is valid and every pivot keeps it valid

The starting tableau has the slack columns as unit columns and the right-hand sides non-negative, so
its basic solution, the origin, is feasible; every row is itself, so the tableau is equivalent to
the problem (`start_valid`). A pivot keeps the three invariants (`pivot_valid`):

1. the entering column becomes the unit column of the pivot row, the other basic columns stay
   unit columns, and the minimum-ratio test keeps every right-hand side non-negative;
2. every new row is a combination of two old rows, so it is still the starting constraint rows
   weighted by its entries under the slack columns;
3. the objective row gains the pivot row times minus its negative entry in the entering column,
   so its right-hand side does not decrease.
-/

@[expose] public section

namespace AlgoDesign.LP.Simplex

/-! ## Sums over the constraints -/

/-- A sum over the constraints that picks out constraint `j - 1`. -/
theorem sum_range_pick (m j : ℕ) (f : ℕ → ℚ) :
    ((List.range m).map fun i => (if j = i + 1 then (1 : ℚ) else 0) * f i).sum =
      if 1 ≤ j ∧ j ≤ m then f (j - 1) else 0 := by
  induction m with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.sum_nil]
    split_ifs with h
    · omega
    · rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    by_cases hj : j = m + 1
    · subst hj
      simp
    · have : 1 ≤ j ∧ j ≤ m + 1 ↔ 1 ≤ j ∧ j ≤ m := by omega
      simp [hj, this]

/-- A sum over the constraints is linear in the weights. -/
theorem sum_range_lin (m : ℕ) (f g S : ℕ → ℚ) (α β : ℚ) :
    ((List.range m).map fun i => (α * f i + β * g i) * S i).sum =
      α * ((List.range m).map fun i => f i * S i).sum +
        β * ((List.range m).map fun i => g i * S i).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    ring

/-! ## The starting tableau -/

namespace Problem

variable (P : Duality.Problem)

/-- The starting tableau's slack column of constraint `i` is the unit column of row `i + 1`. -/
theorem start_slack {r i : ℕ} (hi : i < P.m) :
    start P r (P.n + i) = if r = i + 1 then 1 else 0 := by
  unfold start
  split_ifs <;> first | rfl | omega

/-- The starting tableau's right-hand side of constraint `i`. -/
theorem start_rhs {i : ℕ} (hi : i < P.m) : start P (i + 1) (P.n + P.m) = P.b.getD i 0 := by
  unfold start
  split_ifs <;> first | contradiction | omega | simp

/-- The starting objective row's right-hand side is 0. -/
theorem start_zero_rhs : start P 0 (P.n + P.m) = 0 := by
  unfold start
  split_ifs <;> first | rfl | omega

end Problem

/-- The start, when it succeeds, is the starting tableau with the slack variables basic. -/
theorem start_eq_ok {P : Duality.Problem} {s : State} (h : start P = .ok s) :
    Problem.negativeRows P = [] ∧
      s = ⟨P, (List.range P.m).map (P.n + ·), Problem.startTableau P, 0⟩ := by
  unfold start at h
  split_ifs at h with h0
  cases h
  exact ⟨h0, rfl⟩

/-- An entry of the starting tableau. -/
theorem entry_startTableau (P : Duality.Problem) {r k : ℕ} (hr : r ≤ P.m) (hk : k ≤ P.n + P.m) :
    State.entry ⟨P, (List.range P.m).map (P.n + ·), Problem.startTableau P, 0⟩ r k =
      Problem.start P r k := by
  simp only [State.entry, Problem.startTableau]
  rw [getD_tableau]
  simp only [show r < P.m + 1 by omega, show k < P.n + P.m + 1 by omega, and_self, ↓reduceIte]

/-- **The start is valid and well formed** on every shaped problem: the slack variables are basic
at the origin, and every row is its own starting row. -/
theorem start_valid (P : Duality.Problem) (s : State) (hP : Problem.Shaped P)
    (h : start P = .ok s) : Valid s ∧ WellFormed s := by
  obtain ⟨h0, rfl⟩ := start_eq_ok h
  have hW : State.width ⟨P, (List.range P.m).map (P.n + ·), Problem.startTableau P, 0⟩ =
      P.n + P.m := rfl
  have hent := fun {r k : ℕ} (hr : r ≤ P.m) (hk : k ≤ P.n + P.m) => entry_startTableau P hr hk
  have hbasis : ∀ i < P.m, ((List.range P.m).map (P.n + ·)).getD i 0 = P.n + i := by
    intro i hi
    simp [List.getD_eq_getElem?_getD, hi]
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, hP, by simp, by simp [Problem.startTableau], ?_⟩
  · exact List.Nodup.map (fun a b h => Nat.add_left_cancel h) List.nodup_range
  · simp only [List.mem_map, List.mem_range, hW]
    rintro v ⟨i, hi, rfl⟩
    omega
  · intro i hi r hr
    change i < P.m at hi
    change r ≤ P.m at hr
    rw [hbasis i hi, hent hr (by omega), Problem.start_slack P hi]
  · intro i hi
    simp only [State.rhs, hW] at hi ⊢
    rw [hent (by omega) le_rfl, Problem.start_rhs P hi]
    have := List.filter_eq_nil_iff.mp h0 i (List.mem_range.mpr hi)
    simpa using this
  · intro r hr k hk
    simp only [hW] at hr hk ⊢
    have hsum : ((List.range P.m).map fun i =>
        State.entry ⟨P, (List.range P.m).map (P.n + ·), Problem.startTableau P, 0⟩ r (P.n + i) *
          Problem.start P (i + 1) k) =
        (List.range P.m).map fun i =>
          (if r = i + 1 then (1 : ℚ) else 0) * Problem.start P (i + 1) k := by
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      rw [hent hr (by omega), Problem.start_slack P hi]
    rw [hsum, sum_range_pick, hent hr hk]
    by_cases hr0 : r = 0
    · subst hr0
      simp
    · simp only [hr0, ↓reduceIte, zero_add]
      rw [Nat.sub_add_cancel (by omega)]
      simp [show 1 ≤ r by omega, hr]
  · change (0 : ℚ) ≤ State.entry _ 0 _
    rw [hW, hent (Nat.zero_le _) le_rfl, Problem.start_zero_rhs]
  · intro row hrow
    simp only [Problem.startTableau, List.mem_map, List.mem_range] at hrow
    obtain ⟨r, -, rfl⟩ := hrow
    simp [hW]

/-! ## A pivot keeps the invariants -/

/-- A place of a list of variables inside it, read with default 0. -/
theorem getD_of_lt (L : List ℕ) {i : ℕ} (h : i < L.length) : L.getD i 0 = L[i] := by
  simp [List.getD_eq_getElem?_getD, h]

/-- Changing one place of a list of variables, read with default 0. -/
theorem getD_set_of_lt (L : List ℕ) {l : ℕ} (hl : l < L.length) (x i : ℕ) :
    (L.set l x).getD i 0 = if i = l then x else L.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : l = i
  · subst h
    simp [hl]
  · simp [h, Ne.symm h]

namespace State

variable (s : State)

/-- A variable with a negative objective-row entry is not basic: basic columns are zero in the
objective row. -/
theorem not_mem_basis (hB : BasicFeasible s) (hw : s.basis.length = s.prob.m) {e : ℕ}
    (he : s.entry 0 e < 0) : e ∉ s.basis := by
  intro hmem
  have hi := List.idxOf_lt_length_of_mem hmem
  have h := hB.2.2.1 (s.basis.idxOf e) (hw ▸ hi) 0 (Nat.zero_le _)
  rw [getD_of_lt _ hi, List.getElem_idxOf] at h
  simp only [Nat.zero_ne_add_one, ↓reduceIte] at h
  linarith

/-- **A pivot keeps the tableau equivalent to the problem**: each new row is a combination of the
old row and the pivot row. -/
theorem pivot_equivalent (hE : EquivalentToProblem s) {l e : ℕ} (hl : l < s.prob.m) :
    EquivalentToProblem (s.pivot l e) := by
  intro r hr k hk
  simp only [pivot_prob, pivot_width] at hr hk ⊢
  obtain ⟨α, β, hαβ, hoff⟩ : ∃ α β : ℚ, (∀ k ≤ s.width, (s.pivot l e).entry r k =
      α * s.entry r k + β * s.entry (l + 1) k) ∧
      α * (if r = 0 then Problem.start s.prob 0 k else 0) =
        (if r = 0 then Problem.start s.prob 0 k else 0) := by
    by_cases hrl : r = l + 1
    · refine ⟨0, 1 / s.entry (l + 1) e, fun k hk => ?_, by simp [hrl]⟩
      rw [pivot_entry s l e hr hk]
      simp only [hrl, ↓reduceIte]
      ring
    · refine ⟨1, -(s.entry r e / s.entry (l + 1) e), fun k hk => ?_, one_mul _⟩
      rw [pivot_entry s l e hr hk]
      simp only [hrl, ↓reduceIte]
      ring
  have hsum : ((List.range s.prob.m).map fun i =>
      (s.pivot l e).entry r (s.prob.n + i) * Problem.start s.prob (i + 1) k) =
      (List.range s.prob.m).map fun i =>
        (α * s.entry r (s.prob.n + i) + β * s.entry (l + 1) (s.prob.n + i)) *
          Problem.start s.prob (i + 1) k := by
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [hαβ _ (by unfold width; omega)]
  rw [hsum, sum_range_lin, hαβ k hk, hE r hr k hk, hE (l + 1) (by omega) k hk]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, zero_add]
  linear_combination hoff

/-- **A Bland pivot keeps the state valid and well formed.** -/
theorem pivot_valid (hv : Valid s) (hw : WellFormed s) {e l : ℕ} (he : s.entering = some e)
    (hl : s.leaving e = some l) : Valid (s.pivot l e) ∧ WellFormed (s.pivot l e) := by
  obtain ⟨hB, hE, -⟩ := hv
  obtain ⟨hshape, hlen, htableau, hrows⟩ := hw
  obtain ⟨heW, he0, -⟩ := (s.entering_eq_some).mp he
  obtain ⟨hlm, ha, hmin⟩ := s.leaving_eq_some hl
  have hlb : l < s.basis.length := hlen ▸ hlm
  have hW : s.width = s.prob.n + s.prob.m := rfl
  have heB := s.not_mem_basis hB hlen he0
  have hrhsl : 0 ≤ s.rhs (l + 1) / s.entry (l + 1) e := div_nonneg (hB.2.2.2 l hlm) ha.le
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, s.pivot_equivalent hE hlm, ?_⟩, hshape, by simp [hlen], ?_, ?_⟩
  · exact hB.1.set heB
  · intro v hv
    rcases List.mem_or_eq_of_mem_set hv with hv | rfl
    · exact hB.2.1 v hv
    · exact heW
  · intro i hi r hr
    simp only [pivot_prob, pivot_basis] at hi hr ⊢
    rw [getD_set_of_lt _ hlb]
    by_cases hil : i = l
    · subst hil
      simp only [↓reduceIte]
      rw [pivot_entry s i e hr heW.le]
      by_cases hri : r = i + 1
      · simp [hri, ha.ne']
      · simp only [hri, ↓reduceIte]
        rw [div_self ha.ne']
        ring
    · simp only [hil, ↓reduceIte]
      have hvW : s.basis.getD i 0 < s.width :=
        hB.2.1 _ (by rw [getD_of_lt _ (hlen ▸ hi)]; exact List.getElem_mem _)
      rw [pivot_entry s l e hr hvW.le, hB.2.2.1 i hi (l + 1) (by omega),
        hB.2.2.1 i hi r hr]
      have hli : ¬ l = i := fun h => hil h.symm
      by_cases hrl : r = l + 1
      · subst hrl
        simp [hli]
      · simp [hrl, hli]
  · intro i hi
    simp only [pivot_prob] at hi
    simp only [State.rhs, pivot_width]
    rw [pivot_entry s l e (by omega) le_rfl]
    by_cases hil : i + 1 = l + 1
    · simp only [hil, ↓reduceIte]
      exact hrhsl
    · simp only [hil, ↓reduceIte]
      change 0 ≤ s.rhs (i + 1) - s.entry (i + 1) e * (s.rhs (l + 1) / s.entry (l + 1) e)
      have hi0 := hB.2.2.2 i hi
      rcases le_or_gt (s.entry (i + 1) e) 0 with hneg | hpos
      · nlinarith
      · have hr := (hmin i hi hpos).1
        simp only [ratio] at hr
        have := mul_le_mul_of_nonneg_left hr hpos.le
        rw [mul_div_cancel₀ _ hpos.ne'] at this
        linarith
  · change s.value ≤ (s.pivot l e).entry 0 s.width
    rw [pivot_entry s l e (Nat.zero_le _) le_rfl]
    simp only [Nat.zero_ne_add_one, ↓reduceIte]
    change s.entry 0 s.width ≤ _
    have : s.rhs (l + 1) = s.entry (l + 1) s.width := rfl
    rw [← this]
    nlinarith
  · simp [pivot, pivotTableau]
  · intro row hrow
    simp only [pivot, pivotTableau, List.mem_map, List.mem_range] at hrow
    obtain ⟨r, -, rfl⟩ := hrow
    simp

end State

end AlgoDesign.LP.Simplex
