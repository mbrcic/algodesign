/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.Approx.SetCover.Basic

/-!
# LP rounding for set cover

Sources: the chapter on approximation, the LP rounding section; Vazirani, *Approximation
Algorithms* (2001), Algorithm 14.1 and Theorem 14.2, pp. 119–120; Williamson and Shmoys, *The
Design of Approximation Algorithms* (2011), §1.3, pp. 19–20 (Lemma 1.5 and Theorem 1.6).

The instance is greedy set cover's (`SetCover.Instance`): elements `0, …, n - 1`, sets
`0, …, m - 1`, each with a rational cost. An element's **frequency** (`freq`) is the number of sets
that contain it, and `maxFreq` is the largest frequency, `f`. A fractional solution `x` gives each
set a value; it is **LP feasible** (`LPFeasible`) when no value is negative and the values of the
sets containing each element add up to at least 1, and its cost is `lpCost`, `∑ cᵢ xᵢ`. Solving
the LP is not done here: an optimal `x` is a hypothesis, either in the form the proof uses (its
cost is at most every cover's) or as `LPOptimal` (its cost is at most every LP feasible
solution's).

`lpRounding I f x` is the procedure: keep every set `i`, in index order, with `xᵢ ≥ 1/f`; the
code runs it with `f = max 1 (maxFreq I)`, the largest frequency, or 1 when there is no element.
`lpRounding_covers` shows the kept sets cover every element
(an element lies in at most `f` sets whose values add up to at least 1, so one value is at least
`1/f`); `lpRounding_le_f_lp` that they cost at most `f · ∑ cᵢ xᵢ` (each kept set has
`1 ≤ f xᵢ`, and every `cᵢ xᵢ ≥ 0`); `lpRounding_le_f_opt` that, with `x` optimal, they cost at
most `f` times every cover. The LP value is at most every cover's cost because a cover's 0/1
indicator vector is LP feasible (`indicator_feasible`, `lpCost_le_cover`), and dual feasible
prices add up to at most the LP value (`dual_le_lpCost`, weak duality).
-/

@[expose] public section

namespace AlgoDesign.Approx.LPRounding

open Finset AlgoDesign.Approx.SetCover

variable (I : Instance)

/-- The sets that contain element `e`. -/
def containing (e : Fin I.n) : Finset (Fin I.m) := univ.filter fun i => e ∈ I.sets i

/-- **Frequency**: the number of sets that contain element `e`. -/
def freq (e : Fin I.n) : ℕ := (containing I e).card

/-- **The largest frequency**, `f`. -/
def maxFreq : ℕ := univ.sup (freq I)

/-- **An LP feasible solution** of the covering LP relaxation: no value is negative, and the
values of the sets containing each element add up to at least 1. -/
def LPFeasible (x : Fin I.m → ℚ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ e, 1 ≤ ∑ i ∈ containing I e, x i

/-- The cost of a fractional solution, `∑ cᵢ xᵢ`. -/
def lpCost (x : Fin I.m → ℚ) : ℚ := ∑ i, I.cost i * x i

/-- **An LP optimal solution**: LP feasible, and its cost is at most every LP feasible
solution's. -/
def LPOptimal (x : Fin I.m → ℚ) : Prop :=
  LPFeasible I x ∧ ∀ x', LPFeasible I x' → lpCost I x ≤ lpCost I x'

/-- The 0/1 indicator vector of the sets `A`. -/
def indicator (A : Finset (Fin I.m)) (i : Fin I.m) : ℚ := if i ∈ A then 1 else 0

/-- **LP rounding**: keep every set `i`, in index order, with `xᵢ ≥ 1/f`. -/
def lpRounding (f : ℕ) (x : Fin I.m → ℚ) : List (Fin I.m) :=
  (List.finRange I.m).filter fun i => decide ((1 : ℚ) / f ≤ x i)

instance (x : Fin I.m → ℚ) : Decidable (LPFeasible I x) := by
  unfold LPFeasible; infer_instance

variable {I}

lemma mem_containing {e : Fin I.n} {i : Fin I.m} : i ∈ containing I e ↔ e ∈ I.sets i := by
  simp [containing]

lemma freq_le_maxFreq (e : Fin I.n) : freq I e ≤ maxFreq I :=
  Finset.le_sup (f := freq I) (Finset.mem_univ e)

/-- On an instance with an element, an LP feasible solution makes the largest frequency at least
1: the values of the sets containing the element add up to at least 1, so there is such a set. -/
lemma one_le_maxFreq {x : Fin I.m → ℚ} (hx : LPFeasible I x) (e : Fin I.n) : 1 ≤ maxFreq I := by
  refine le_trans ?_ (freq_le_maxFreq e)
  rcases Nat.eq_zero_or_pos (freq I e) with h | h
  · have hemp : containing I e = ∅ := Finset.card_eq_zero.mp h
    have := hx.2 e
    rw [hemp, Finset.sum_empty] at this
    norm_num at this
  · exact h

lemma mem_lpRounding {f : ℕ} {x : Fin I.m → ℚ} {i : Fin I.m} :
    i ∈ (lpRounding I f x).toFinset ↔ (1 : ℚ) / f ≤ x i := by
  simp [lpRounding]

/-- **The kept sets cover every element**: an element lies in at most `f` sets whose values add
up to at least 1, so at least one value is at least `1/f`. -/
theorem lpRounding_covers {f : ℕ} {x : Fin I.m → ℚ} (hx : LPFeasible I x)
    (hfreq : ∀ e, freq I e ≤ f) : IsCover I.sets (lpRounding I f x).toFinset := by
  intro e
  by_contra hno
  push Not at hno
  have hlt : ∀ i ∈ containing I e, x i < 1 / f := fun i hi => by
    have := hno i
    by_contra hge
    push Not at hge
    exact this (mem_lpRounding.mpr hge) (mem_containing.mp hi)
  have hsum := hx.2 e
  have hne : (containing I e).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.sum_empty] at hsum
    norm_num at hsum
  have hcard : 0 < (containing I e).card := hne.card_pos
  have hfpos : (0 : ℚ) < f := by exact_mod_cast lt_of_lt_of_le hcard (hfreq e)
  have hcf : ((containing I e).card : ℚ) ≤ f := by exact_mod_cast hfreq e
  have := Finset.sum_lt_sum_of_nonempty hne hlt
  rw [Finset.sum_const, nsmul_eq_mul] at this
  have h1 : ((containing I e).card : ℚ) * (1 / f) ≤ 1 := by
    rw [mul_one_div, div_le_one hfpos]; exact hcf
  linarith

/-- **The kept sets cost at most `f · ∑ cᵢ xᵢ`**: each kept set has `1 ≤ f xᵢ`, so its cost is at
most `f cᵢ xᵢ`, and adding the sets not kept adds `f cᵢ xᵢ ≥ 0`. -/
theorem lpRounding_le_f_lp {f : ℕ} {x : Fin I.m → ℚ} (hc : I.CostsNonNegative)
    (hx : ∀ i, 0 ≤ x i) (hf : 0 < f) :
    setCost I.cost (lpRounding I f x).toFinset ≤ f * lpCost I x := by
  have hfpos : (0 : ℚ) < f := by exact_mod_cast hf
  unfold setCost lpCost
  rw [Finset.mul_sum]
  calc ∑ i ∈ (lpRounding I f x).toFinset, I.cost i
      ≤ ∑ i ∈ (lpRounding I f x).toFinset, (f : ℚ) * (I.cost i * x i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 : 1 ≤ (f : ℚ) * x i := by
          have := mem_lpRounding.mp hi
          rwa [div_le_iff₀ hfpos, mul_comm] at this
        nlinarith [hc i]
    _ ≤ ∑ i, (f : ℚ) * (I.cost i * x i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun i _ _ => mul_nonneg hfpos.le (mul_nonneg (hc i) (hx i))

/-- A cover's 0/1 indicator vector costs what the cover costs. -/
lemma lpCost_indicator (A : Finset (Fin I.m)) : lpCost I (indicator I A) = setCost I.cost A := by
  simp [lpCost, indicator, setCost, Finset.sum_ite_mem]

/-- **A cover's 0/1 indicator vector is LP feasible**: the integer program's covers lie in the
relaxation. -/
lemma indicator_feasible {A : Finset (Fin I.m)} (hA : IsCover I.sets A) :
    LPFeasible I (indicator I A) := by
  refine ⟨fun i => by unfold indicator; split_ifs <;> norm_num, fun e => ?_⟩
  obtain ⟨j, hjA, hej⟩ := hA e
  calc (1 : ℚ) = indicator I A j := by simp [indicator, hjA]
    _ ≤ ∑ i ∈ containing I e, indicator I A i :=
        Finset.single_le_sum (fun i _ => by unfold indicator; split_ifs <;> norm_num)
          (mem_containing.mpr hej)

/-- **The LP optimum is at most every cover's cost**: dropping integrality only enlarges the
feasible region. -/
theorem lpCost_le_cover {x : Fin I.m → ℚ} (hx : LPOptimal I x) {A : Finset (Fin I.m)}
    (hA : IsCover I.sets A) : lpCost I x ≤ setCost I.cost A := by
  rw [← lpCost_indicator]
  exact hx.2 _ (indicator_feasible hA)

/-- **Weak duality for the covering LP**: dual feasible prices add up to at most the cost of every
LP feasible solution. -/
theorem dual_le_lpCost {y : Fin I.n → ℚ} (hy : DualFeasible I.sets I.cost y)
    {x : Fin I.m → ℚ} (hx : LPFeasible I x) : ∑ e, y e ≤ lpCost I x := by
  calc ∑ e, y e ≤ ∑ e, ∑ i ∈ containing I e, y e * x i := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [← Finset.mul_sum]
        have := hx.2 e
        nlinarith [hy.1 e]
    _ = ∑ i, x i * ∑ e ∈ I.sets i, y e := by
        simp only [containing, Finset.sum_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact Finset.sum_congr rfl fun e _ => mul_comm _ _
    _ ≤ lpCost I x := by
        unfold lpCost
        refine Finset.sum_le_sum fun i _ => ?_
        rw [mul_comm (I.cost i)]
        exact mul_le_mul_of_nonneg_left (hy.2 i) (hx.1 i)

/-- **LP rounding stays within `f` times every cover**, when `x`'s cost is at most every cover's
(as an LP optimum's is): the kept sets cost at most `f · ∑ cᵢ xᵢ ≤ f · OPT`. -/
theorem lpRounding_le_f_opt {f : ℕ} {x : Fin I.m → ℚ} (hc : I.CostsNonNegative)
    (hx : ∀ i, 0 ≤ x i) (hopt : ∀ A, IsCover I.sets A → lpCost I x ≤ setCost I.cost A)
    (hf : 0 < f) {A : Finset (Fin I.m)} (hA : IsCover I.sets A) :
    setCost I.cost (lpRounding I f x).toFinset ≤ f * setCost I.cost A := by
  have h1 := lpRounding_le_f_lp hc hx hf (I := I)
  have h2 := hopt A hA
  have hfpos : (0 : ℚ) ≤ f := Nat.cast_nonneg f
  nlinarith

/-- **LP rounding of an LP optimum, as the code runs it**: with `f` the largest frequency, or 1
when there is no element, the kept sets cover every element and cost at most `f` times every
cover. -/
theorem lpRounding_maxFreq {x : Fin I.m → ℚ} (hc : I.CostsNonNegative) (hx : LPOptimal I x) :
    IsCover I.sets (lpRounding I (max 1 (maxFreq I)) x).toFinset ∧
      ∀ A, IsCover I.sets A → setCost I.cost (lpRounding I (max 1 (maxFreq I)) x).toFinset ≤
        (max 1 (maxFreq I) : ℕ) * setCost I.cost A :=
  ⟨lpRounding_covers hx.1 fun e => (freq_le_maxFreq e).trans (le_max_right _ _), fun _ hA =>
    lpRounding_le_f_opt hc hx.1.1 (fun _ hB => lpCost_le_cover hx hB)
      (lt_of_lt_of_le Nat.one_pos (le_max_left _ _)) hA⟩

end AlgoDesign.Approx.LPRounding
