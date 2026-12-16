/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.LP.Simplex.Decide
public import Mathlib.Tactic.Linarith

/-!
# The simplex method: the start and Bland's step

`start` builds the starting tableau of `Problem.start`, with the slack variables `n, …, n + m - 1`
basic, or reports the rows with a negative right-hand side. `step` runs Bland's rule once
(Matoušek and Gärtner, p. 72; Vanderbei, Theorem 3.3, p. 34):

* the entering variable is the lowest-index variable with a negative objective-row entry
  (`State.entering`); with none, the tableau is optimal;
* a row limits it when its entry in the entering column is positive, and the leaving row has the
  smallest ratio of right-hand side to that entry, a tie going to the row whose basic variable has
  the lowest index (`State.leaving`); with none, the problem is unbounded;
* the pivot is two row operations (`State.pivotTableau`): the pivot row is divided by the pivot
  entry, and every other row loses its entry in the entering column times the new pivot row.

Everything is structurally recursive, so `decide` and `#eval` run the method on a given problem.
-/

@[expose] public section

namespace AlgoDesign.LP.Simplex

namespace Problem

/-- The starting tableau as rows: `m + 1` rows of `n + m + 1` entries of `Problem.start`. -/
def startTableau (P : Duality.Problem) : List (List ℚ) :=
  (List.range (P.m + 1)).map fun r => (List.range (P.n + P.m + 1)).map fun k => start P r k

end Problem

/-- **The start**: the starting tableau with the slack variables basic, at the origin, or the rows
whose right-hand side is negative. -/
def start (P : Duality.Problem) : Except (List ℕ) State :=
  if Problem.negativeRows P = [] then
    .ok ⟨P, (List.range P.m).map (P.n + ·), Problem.startTableau P, 0⟩
  else .error (Problem.negativeRows P)

namespace State

variable (s : State)

/-- **Bland's entering rule**: the lowest-index variable with a negative objective-row entry. -/
def entering : Option ℕ := (List.range s.width).find? fun k => decide (s.entry 0 k < 0)

/-- The ratio of constraint row `i` for entering variable `e`: its right-hand side divided by its
entry in column `e`. -/
def ratio (e i : ℕ) : ℚ := s.rhs (i + 1) / s.entry (i + 1) e

/-- Constraint row `i` comes before row `j` in the minimum-ratio test: a smaller ratio, or the same
ratio and a basic variable of lower index. -/
def before (e i j : ℕ) : Bool :=
  decide (s.ratio e i < s.ratio e j) ||
    (decide (s.ratio e i = s.ratio e j) && decide (s.basis.getD i 0 < s.basis.getD j 0))

/-- One row of the minimum-ratio test: a row whose entry in column `e` is positive replaces the
best row so far when it comes before it. -/
def leavingStep (e : ℕ) (acc : Option ℕ) (i : ℕ) : Option ℕ :=
  if 0 < s.entry (i + 1) e then
    match acc with
    | none => some i
    | some j => if s.before e i j then some i else some j
  else acc

/-- **Bland's leaving rule**, the minimum-ratio test: among the constraint rows whose entry in
column `e` is positive, the one with the smallest ratio, a tie going to the lowest-index basic
variable; `none` when no row limits `e`. -/
def leaving (e : ℕ) : Option ℕ := (List.range s.prob.m).foldl (s.leavingStep e) none

/-- **The pivot's row operations** on constraint row `l` and column `e`: row `l + 1` divided by
its entry in column `e`, every other row less its entry in column `e` times the new row `l + 1`.
Each entry of the tableau is written once. -/
def pivotTableau (l e : ℕ) : List (List ℚ) :=
  (List.range (s.prob.m + 1)).map fun r => (List.range (s.width + 1)).map fun k =>
    if r = l + 1 then s.entry (l + 1) k / s.entry (l + 1) e
    else s.entry r k - s.entry r e * (s.entry (l + 1) k / s.entry (l + 1) e)

/-- **The pivot**: variable `e` enters in place of constraint row `l`'s basic variable, and the
value before the pivot is kept. -/
def pivot (l e : ℕ) : State :=
  { s with basis := s.basis.set l e, tableau := s.pivotTableau l e, prev := s.value }

end State

/-- **Bland's step**: optimal when no objective-row entry is negative, unbounded when no row limits
the entering variable, otherwise the pivot and how many tableau entries it wrote. -/
def step (s : State) : Step :=
  match s.entering with
  | none => .optimal
  | some e =>
    match s.leaving e with
    | none => .unbounded e
    | some l => .pivot (s.pivot l e) ((s.pivotTableau l e).map List.length).sum

/-! ## What the step computes -/

/-- An entry of a tableau built row by row from `List.range`. -/
theorem getD_tableau (R K : ℕ) (f : ℕ → ℕ → ℚ) (r k : ℕ) :
    (((List.range R).map fun r => (List.range K).map fun k => f r k).getD r []).getD k 0 =
      if r < R ∧ k < K then f r k else 0 := by
  by_cases hr : r < R <;> by_cases hk : k < K <;> simp [List.getD_eq_getElem?_getD, hr, hk]

/-- A tableau built row by row from `List.range` has `R * K` entries. -/
theorem sum_length_tableau (R K : ℕ) (f : ℕ → ℕ → ℚ) :
    (((List.range R).map fun r => (List.range K).map fun k => f r k).map List.length).sum =
      R * K := by
  simp [Function.comp_def, List.map_const']

namespace State

variable (s : State)

@[simp] theorem pivot_prob (l e : ℕ) : (s.pivot l e).prob = s.prob := rfl

@[simp] theorem pivot_basis (l e : ℕ) : (s.pivot l e).basis = s.basis.set l e := rfl

@[simp] theorem pivot_prev (l e : ℕ) : (s.pivot l e).prev = s.value := rfl

@[simp] theorem pivot_width (l e : ℕ) : (s.pivot l e).width = s.width := rfl

/-- The pivot's tableau, entry by entry. -/
theorem pivot_entry (l e : ℕ) {r k : ℕ} (hr : r ≤ s.prob.m) (hk : k ≤ s.width) :
    (s.pivot l e).entry r k =
      if r = l + 1 then s.entry (l + 1) k / s.entry (l + 1) e
      else s.entry r k - s.entry r e * (s.entry (l + 1) k / s.entry (l + 1) e) := by
  simp only [entry, pivot, pivotTableau]
  rw [getD_tableau]
  simp only [show r < s.prob.m + 1 by omega, show k < s.width + 1 by omega, and_self,
    ↓reduceIte]

/-- The entering variable is the lowest-index variable with a negative objective-row entry. -/
theorem entering_eq_some {e : ℕ} :
    s.entering = some e ↔ e < s.width ∧ s.entry 0 e < 0 ∧ ∀ k < e, 0 ≤ s.entry 0 k := by
  simp [entering]
  tauto

/-- No variable enters exactly when no objective-row entry is negative. -/
theorem entering_eq_none : s.entering = none ↔ ∀ k < s.width, 0 ≤ s.entry 0 k := by
  simp [entering]

/-- Constraint row `l` wins the minimum-ratio test for variable `e` over the first `k` rows: it
limits `e`, and every row that limits `e` has a ratio at least as large, the same ratio only with
a basic variable of index at least as large. -/
def Wins (e k l : ℕ) : Prop :=
  l < k ∧ 0 < s.entry (l + 1) e ∧ ∀ i < k, 0 < s.entry (i + 1) e →
    s.ratio e l ≤ s.ratio e i ∧ (s.ratio e i = s.ratio e l → s.basis.getD l 0 ≤ s.basis.getD i 0)

/-- The minimum-ratio test over the first `k` rows: no row when none limits `e`, else the row
that wins. -/
theorem leaving_foldl (e k : ℕ) :
    ((List.range k).foldl (s.leavingStep e) none = none → ∀ i < k, s.entry (i + 1) e ≤ 0) ∧
      ∀ l, (List.range k).foldl (s.leavingStep e) none = some l → s.Wins e k l := by
  induction k with
  | zero => simp [Wins]
  | succ k ih =>
    obtain ⟨ih0, ih1⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hacc : (List.range k).foldl (s.leavingStep e) none = acc at ih0 ih1
    unfold leavingStep
    by_cases hk : 0 < s.entry (k + 1) e
    · simp only [hk, ↓reduceIte]
      cases acc with
      | none =>
        have h0 := ih0 rfl
        refine ⟨by simp, fun l hl => ?_⟩
        obtain rfl : k = l := by simpa using hl
        refine ⟨by omega, hk, fun i hi hpos => ?_⟩
        obtain rfl : i = k := by
          by_contra hne
          exact absurd (h0 i (by omega)) (not_le.mpr hpos)
        exact ⟨le_rfl, fun _ => le_rfl⟩
      | some j =>
        obtain ⟨hj, hjpos, hjmin⟩ := ih1 j rfl
        dsimp only
        refine ⟨by split <;> simp, fun l hl => ?_⟩
        by_cases hb : s.before e k j = true
        · simp only [hb, ↓reduceIte, Option.some.injEq] at hl
          subst hl
          simp only [before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
          refine ⟨by omega, hk, fun i hi hpos => ?_⟩
          by_cases hik : i = k
          · subst hik
            exact ⟨le_rfl, fun _ => le_rfl⟩
          obtain ⟨h1, h2⟩ := hjmin i (by omega) hpos
          rcases hb with hb | ⟨hb1, hb2⟩
          · refine ⟨by linarith, fun h => ?_⟩
            linarith
          · refine ⟨by linarith, fun h => ?_⟩
            have := h2 (by linarith)
            omega
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hl
          subst hl
          simp only [before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or,
            not_and, not_lt] at hb
          refine ⟨by omega, hjpos, fun i hi hpos => ?_⟩
          by_cases hik : i = k
          · subst hik
            exact ⟨hb.1, fun h => hb.2 h⟩
          · exact hjmin i (by omega) hpos
    · simp only [hk, ↓reduceIte]
      refine ⟨fun h i hi => ?_, fun l hl => ?_⟩
      · by_cases hik : i = k
        · subst hik
          exact le_of_not_gt hk
        · exact ih0 h i (by omega)
      · obtain ⟨hl1, hl2, hl3⟩ := ih1 l hl
        refine ⟨by omega, hl2, fun i hi hpos => ?_⟩
        by_cases hik : i = k
        · subst hik
          exact absurd hpos hk
        · exact hl3 i (by omega) hpos

/-- No row leaves exactly when no constraint row limits the entering variable. -/
theorem leaving_eq_none {e : ℕ} : s.leaving e = none ↔ ∀ i < s.prob.m, s.entry (i + 1) e ≤ 0 := by
  refine ⟨(s.leaving_foldl e s.prob.m).1, fun h => ?_⟩
  cases hl : s.leaving e with
  | none => rfl
  | some l =>
    obtain ⟨hl1, hl2, -⟩ := (s.leaving_foldl e s.prob.m).2 l hl
    exact absurd (h l hl1) (not_le.mpr hl2)

/-- The leaving row wins the minimum-ratio test over all constraint rows. -/
theorem leaving_eq_some {e l : ℕ} (h : s.leaving e = some l) : s.Wins e s.prob.m l :=
  (s.leaving_foldl e s.prob.m).2 l h

end State

/-- The step is optimal exactly when no variable enters. -/
theorem step_eq_optimal {s : State} (h : step s = .optimal) : s.entering = none := by
  unfold step at h
  split at h
  · assumption
  · split at h <;> cases h

/-- The step is unbounded when variable `e` enters and no row leaves. -/
theorem step_eq_unbounded {s : State} {e : ℕ} (h : step s = .unbounded e) :
    s.entering = some e ∧ s.leaving e = none := by
  unfold step at h
  split at h
  · cases h
  · next e' he =>
    split at h
    · next hl =>
      cases h
      exact ⟨he, hl⟩
    · cases h

/-- The step pivots when variable `e` enters and constraint row `l` leaves. -/
theorem step_eq_pivot {s s' : State} {w : ℕ} (h : step s = .pivot s' w) :
    ∃ e l, s.entering = some e ∧ s.leaving e = some l ∧ s' = s.pivot l e ∧
      w = ((s.pivotTableau l e).map List.length).sum := by
  unfold step at h
  split at h
  · cases h
  · next e he =>
    split at h
    · cases h
    · next l hl =>
      cases h
      exact ⟨e, l, he, hl, rfl, rfl⟩

end AlgoDesign.LP.Simplex
