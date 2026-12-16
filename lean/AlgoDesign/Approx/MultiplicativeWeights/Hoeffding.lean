/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import Mathlib.Probability.Moments.SubGaussian

/-!
# Multiplicative weights: Hoeffding's lemma for a finite distribution

For a distribution `p` on a finite set and values `c i ∈ [-1, 1]`,
`ln Σ p i e^(-η c i) ≤ -η Σ p i c i + η²/2` for every real `η` (Vershynin, *High-Dimensional
Probability*, 2nd ed. (2026), Exercise 2.9, p. 51). It is derived from Mathlib's measure-theoretic
Hoeffding lemma, `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`, on the measure `Σ_i p i • δ_i`;
the measure lives inside the proof only, so the statements here and the regret bound built on them
mention no probability.
-/

@[expose] public section

namespace AlgoDesign.Approx.MultiplicativeWeights

open MeasureTheory ProbabilityTheory Finset

/-- **Hoeffding's lemma, finite form.** For a distribution `p` on a finite set and values
`c i ∈ [-1, 1]`, `Σ p i e^(s c i) ≤ e^(s Σ p i c i + s²/2)` for every real `s`. Derived from
Mathlib's measure-theoretic Hoeffding lemma `hasSubgaussianMGF_of_mem_Icc` on the measure
`Σ_i p i • δ_i`. -/
theorem hoeffding_finite {ι : Type*} [Fintype ι] (p c : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i = 1) (hc : ∀ i, c i ∈ Set.Icc (-1 : ℝ) 1) (s : ℝ) :
    ∑ i, p i * Real.exp (s * c i) ≤ Real.exp (s * ∑ i, p i * c i + s ^ 2 / 2) := by
  classical
  let _ : MeasurableSpace ι := ⊤
  have : DiscreteMeasurableSpace ι := ⟨fun _ => trivial⟩
  let μ : Measure ι := ∑ i, ENNReal.ofReal (p i) • Measure.dirac i
  have hμx : ∀ x, μ {x} = ENNReal.ofReal (p x) := by
    intro x
    simp only [μ, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
    simp [Set.indicator, Set.mem_singleton_iff]
  have hμr : ∀ x, μ.real {x} = p x := by
    intro x
    rw [Measure.real, hμx, ENNReal.toReal_ofReal (hp x)]
  have : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i), h1, ENNReal.ofReal_one]
  have hint : ∀ f : ι → ℝ, ∫ x, f x ∂μ = ∑ x, p x * f x := by
    intro f
    rw [integral_fintype Integrable.of_finite]
    simp [hμr]
  have hm : ∫ x, c x ∂μ = ∑ i, p i * c i := hint c
  have H := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := c) (a := -1) (b := 1)
    (Measurable.of_discrete.aemeasurable) (Filter.Eventually.of_forall hc)
  have H2 := H.mgf_le s
  have hcoef : ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : NNReal) = 1 := by norm_num
  rw [hcoef, hm] at H2
  rw [mgf, hint] at H2
  have hsplit : ∑ i, p i * Real.exp (s * c i) =
      Real.exp (s * ∑ i, p i * c i) * ∑ x, p x * Real.exp (s * (c x - ∑ i, p i * c i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  rw [hsplit, Real.exp_add]
  gcongr
  simpa using H2

/-- **Hoeffding's lemma, finite log form** (as the design states it): for a distribution `p` and
`c i ∈ [-1, 1]`, `ln Σ p i e^(-η c i) ≤ -η Σ p i c i + η²/2`, for every real `η`. -/
theorem hoeffding_finite_log {ι : Type*} [Fintype ι] (p c : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i = 1) (hc : ∀ i, c i ∈ Set.Icc (-1 : ℝ) 1) (η : ℝ) :
    Real.log (∑ i, p i * Real.exp (-η * c i)) ≤ -η * ∑ i, p i * c i + η ^ 2 / 2 := by
  have hpos : 0 < ∑ i, p i * Real.exp (-η * c i) := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < p i := by
      by_contra h
      push Not at h
      have : ∑ i, p i ≤ 0 := Finset.sum_nonpos fun i _ => h i
      linarith
    exact lt_of_lt_of_le (mul_pos hi (Real.exp_pos _))
      (Finset.single_le_sum (fun j _ => mul_nonneg (hp j) (Real.exp_pos _).le) (Finset.mem_univ i))
  have := hoeffding_finite p c hp h1 hc (-η)
  rw [← Real.log_exp (-η * ∑ i, p i * c i + η ^ 2 / 2)]
  exact Real.log_le_log hpos (by simpa [neg_sq] using this)

end AlgoDesign.Approx.MultiplicativeWeights
