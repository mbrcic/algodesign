/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.Approx.MultiplicativeWeights.Step
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Multiplicative weights in exact arithmetic

When `e^(-η)` is a positive rational `b` and every cost is an integer, every weight is a power of
`b` and every number of the method is a rational. `exactStart` and `exactStep` run the method in
`ℚ` on such rounds: a weight times `b ^ cost`, then normalized. `exactStart_toReal` and
`exactStep_toReal` show they are `start` and `step` with η = -ln b, read in `ℝ`; so a test can
compute, in exact arithmetic, what the method over `ℝ` does on these rounds.
-/

@[expose] public section

namespace AlgoDesign.Approx.MultiplicativeWeights

open Finset

/-- A state of the method in exact arithmetic: `base` is `e^(-η)`, and the past costs are
integers. -/
structure ExactState where
  /-- The number of options, N. -/
  n : ℕ
  /-- `e^(-η)`, a positive rational. -/
  base : ℚ
  /-- Each option's total past cost. -/
  past : ℕ → ℤ
  /-- Each option's weight. -/
  weight : ℕ → ℚ
  /-- Your distribution over the options for the next round. -/
  dist : ℕ → ℚ

/-- The start in exact arithmetic: every weight 1, the uniform distribution. -/
def exactStart (n : ℕ) (b : ℚ) : ExactState := ⟨n, b, 0, fun _ => 1, fun _ => 1 / n⟩

/-- One round in exact arithmetic: refuse a cost outside [−1, 1]; otherwise multiply each weight
by `b ^ cost`, normalize, and add the costs to the past costs. -/
def exactStep (s : ExactState) (c : ℕ → ℤ) : Option (ExactState × ℕ) :=
  if ∀ i < s.n, -1 ≤ c i ∧ c i ≤ 1 then
    let w : ℕ → ℚ := fun i => s.weight i * s.base ^ (c i)
    some (⟨s.n, s.base, s.past + c, w, fun i => w i / ∑ j ∈ range s.n, w j⟩, s.n)
  else none

/-- An exact state read in `ℝ`, with η = -ln b. -/
noncomputable def ExactState.toReal (s : ExactState) : State :=
  ⟨s.n, -Real.log s.base, fun i => s.past i, fun i => s.weight i, fun i => s.dist i⟩

/-- The exact start is the start with η = -ln b. -/
theorem exactStart_toReal (n : ℕ) (b : ℚ) : (exactStart n b).toReal = start n (-Real.log b) := by
  simp [exactStart, ExactState.toReal, start]
  rfl

/-- `b ^ c = e^(-(-ln b) · c)` for a positive rational `b` and an integer `c`. -/
lemma zpow_eq_exp {b : ℚ} (hb : 0 < b) (c : ℤ) :
    ((b ^ c : ℚ) : ℝ) = Real.exp (-(-Real.log b) * c) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [Rat.cast_zpow, ← Real.rpow_intCast, Real.rpow_def_of_pos hb']
  ring_nf

/-- **One exact round is one round of the method**, with η = -ln b, read in `ℝ`. -/
theorem exactStep_toReal (s : ExactState) (hb : 0 < s.base) (c : ℕ → ℤ) :
    (exactStep s c).map (fun p => (p.1.toReal, p.2)) = step s.toReal (fun i => (c i : ℝ)) := by
  have hrange : (∀ i < s.n, -1 ≤ c i ∧ c i ≤ 1) ↔ InRange s.toReal.n (fun i => (c i : ℝ)) := by
    simp only [InRange, ExactState.toReal, Set.mem_Icc]
    refine forall_congr' fun i => imp_congr_right fun _ => ?_
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  unfold exactStep step
  by_cases h : ∀ i < s.n, -1 ≤ c i ∧ c i ≤ 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
      ite_eq_left_of_eq_true _ _ (eq_true (hrange.mp h))]
    simp only [Option.map_some, ExactState.toReal]
    have hw : ∀ i, ((s.weight i * s.base ^ c i : ℚ) : ℝ) =
        (s.weight i : ℝ) * Real.exp (-(-Real.log s.base) * c i) := by
      intro i
      rw [Rat.cast_mul, zpow_eq_exp hb]
    refine congrArg (Option.some) ?_
    refine Prod.ext ?_ rfl
    simp only
    congr 1
    · funext i; simp
    · funext i; exact hw i
    · funext i
      rw [Rat.cast_div, Rat.cast_sum, hw i]
      simp only [hw]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (hrange.mpr h')))]
    rfl

end AlgoDesign.Approx.MultiplicativeWeights
