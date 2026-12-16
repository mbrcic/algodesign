/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.Approx.MultiplicativeWeights.Hoeffding

/-!
# Multiplicative weights: the regret bound

The method as a function of the costs: in round `t`, option `i`'s weight is
`e^(-η · Σ_{s<t} c s i)` (`weightAt`), the distribution is the normalized weights (`distAt`), and
your total cost over `T` rounds is `Σ_{t<T} Σ_i distAt · c t i` (`algCost`). The potential
argument (Arora, Hazan and Kale, Theorem 2.3, p. 129): the total weight shrinks each round by at
least `e^(-η ⟨p_t, c_t⟩ + η²/2)` (Hoeffding's lemma), and it is at least any one option's weight,
so `algCost ≤ pastCost c T i + ln N/η + ηT/2` (`regret_le_half`), hence the box's `+ ln N/η + ηT`
(`regret_le`) and, with η = √(ln N/T), `+ 2√(T ln N)` (`regret_le_tuned`).
-/

@[expose] public section

namespace AlgoDesign.Approx.MultiplicativeWeights

open Finset

section Model

variable {ι : Type*} [Fintype ι]

/-- Total past cost of option `i` before round `t`: `Σ_{s<t} c s i`. -/
def pastCost (c : ℕ → ι → ℝ) (t : ℕ) (i : ι) : ℝ := ∑ s ∈ range t, c s i

/-- Option `i`'s weight in round `t`: `e^(-η · its total past cost)`. -/
noncomputable def weightAt (η : ℝ) (c : ℕ → ι → ℝ) (t : ℕ) (i : ι) : ℝ :=
  Real.exp (-η * pastCost c t i)

/-- The total weight in round `t`. -/
noncomputable def totalWeightAt (η : ℝ) (c : ℕ → ι → ℝ) (t : ℕ) : ℝ := ∑ i, weightAt η c t i

/-- The distribution in round `t`: the normalized weights. -/
noncomputable def distAt (η : ℝ) (c : ℕ → ι → ℝ) (t : ℕ) (i : ι) : ℝ :=
  weightAt η c t i / totalWeightAt η c t

/-- Your (distribution-weighted) total cost over the first `T` rounds:
`Σ_{t<T} ⟨p_t, c_t⟩`. Deterministic: no probability space. -/
noncomputable def algCost (η : ℝ) (c : ℕ → ι → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, ∑ i, distAt η c t i * c t i

omit [Fintype ι] in
lemma weightAt_pos (η : ℝ) (c : ℕ → ι → ℝ) (t : ℕ) (i : ι) : 0 < weightAt η c t i :=
  Real.exp_pos _

lemma totalWeightAt_pos [Nonempty ι] (η : ℝ) (c : ℕ → ι → ℝ) (t : ℕ) : 0 < totalWeightAt η c t :=
  Finset.sum_pos (fun i _ => weightAt_pos η c t i) Finset.univ_nonempty

lemma totalWeightAt_zero (η : ℝ) (c : ℕ → ι → ℝ) : totalWeightAt η c 0 = Fintype.card ι := by
  simp [totalWeightAt, weightAt, pastCost]

lemma distAt_nonneg (η : ℝ) (c : ℕ → ι → ℝ) (t : ℕ) (i : ι) : 0 ≤ distAt η c t i :=
  div_nonneg (weightAt_pos η c t i).le (Finset.sum_nonneg fun j _ => (weightAt_pos η c t j).le)

lemma distAt_sum [Nonempty ι] (η : ℝ) (c : ℕ → ι → ℝ) (t : ℕ) : ∑ i, distAt η c t i = 1 := by
  simp only [distAt, ← Finset.sum_div]
  exact div_self (totalWeightAt_pos η c t).ne'

omit [Fintype ι] in
lemma weightAt_succ (η : ℝ) (c : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    weightAt η c (t + 1) i = weightAt η c t i * Real.exp (-η * c t i) := by
  simp only [weightAt, pastCost, Finset.sum_range_succ, ← Real.exp_add]
  ring_nf

/-- One round of the potential argument: the total weight shrinks by at least the factor
`e^(-η ⟨p_t, c_t⟩ + η²/2)`. -/
lemma totalWeightAt_succ_le [Nonempty ι] (η : ℝ) (c : ℕ → ι → ℝ) (t : ℕ)
    (hc : ∀ i, c t i ∈ Set.Icc (-1 : ℝ) 1) :
    totalWeightAt η c (t + 1) ≤
      totalWeightAt η c t * Real.exp (-η * ∑ i, distAt η c t i * c t i + η ^ 2 / 2) := by
  have hW := totalWeightAt_pos η c t
  have hsplit : totalWeightAt η c (t + 1) =
      totalWeightAt η c t * ∑ i, distAt η c t i * Real.exp (-η * c t i) := by
    rw [Finset.mul_sum]
    simp only [totalWeightAt] at hW ⊢
    simp only [weightAt_succ]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [distAt, totalWeightAt]
    field_simp
  rw [hsplit]
  gcongr
  have := hoeffding_finite (distAt η c t) (c t) (distAt_nonneg η c t) (distAt_sum η c t) hc (-η)
  simpa [neg_sq] using this

lemma totalWeightAt_le [Nonempty ι] (η : ℝ) (c : ℕ → ι → ℝ) (T : ℕ)
    (hc : ∀ t < T, ∀ i, c t i ∈ Set.Icc (-1 : ℝ) 1) :
    totalWeightAt η c T ≤ Fintype.card ι * Real.exp (-η * algCost η c T + T * (η ^ 2 / 2)) := by
  induction T with
  | zero => simp [totalWeightAt_zero, algCost]
  | succ T ih =>
    have ih' := ih (fun t ht => hc t (by omega))
    calc totalWeightAt η c (T + 1)
        ≤ totalWeightAt η c T * Real.exp (-η * ∑ i, distAt η c T i * c T i + η ^ 2 / 2) :=
          totalWeightAt_succ_le η c T (hc T (by omega))
      _ ≤ (Fintype.card ι * Real.exp (-η * algCost η c T + T * (η ^ 2 / 2))) *
            Real.exp (-η * ∑ i, distAt η c T i * c T i + η ^ 2 / 2) := by
          gcongr
      _ = Fintype.card ι * Real.exp (-η * algCost η c (T + 1) + (T + 1 : ℕ) * (η ^ 2 / 2)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          simp only [algCost, Finset.sum_range_succ]
          push_cast
          ring

/-- **Regret bound of multiplicative weights (sharp form).** For costs in `[-1, 1]` and every
learning rate `η > 0`, your total cost over `T` rounds is at most any option's total cost plus
`ln N / η + η T / 2`. -/
theorem regret_le_half (η : ℝ) (hη : 0 < η) (c : ℕ → ι → ℝ) (T : ℕ)
    (hc : ∀ t < T, ∀ i, c t i ∈ Set.Icc (-1 : ℝ) 1) (i₀ : ι) :
    algCost η c T ≤ pastCost c T i₀ + Real.log (Fintype.card ι) / η + η * T / 2 := by
  have : Nonempty ι := ⟨i₀⟩
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 : weightAt η c T i₀ ≤ totalWeightAt η c T :=
    Finset.single_le_sum (fun i _ => (weightAt_pos η c T i).le) (Finset.mem_univ i₀)
  have h2 := h1.trans (totalWeightAt_le η c T hc)
  rw [weightAt, ← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp,
    Real.log_mul hN.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
  have h3 : algCost η c T - pastCost c T i₀ - η * T / 2 ≤ Real.log (Fintype.card ι) / η := by
    rw [le_div_iff₀ hη]
    nlinarith [h2]
  linarith

/-- **Regret bound of multiplicative weights (the box's form).** For costs in `[-1, 1]` and
every learning rate `η > 0`, your total cost exceeds any option's total cost by at most
`ln N / η + η T`. -/
theorem regret_le (η : ℝ) (hη : 0 < η) (c : ℕ → ι → ℝ) (T : ℕ)
    (hc : ∀ t < T, ∀ i, c t i ∈ Set.Icc (-1 : ℝ) 1) (i₀ : ι) :
    algCost η c T ≤ pastCost c T i₀ + Real.log (Fintype.card ι) / η + η * T := by
  have := regret_le_half η hη c T hc i₀
  have : 0 ≤ η * T := by positivity
  linarith

/-- With one option the distribution is that option, for every `η` (no sign needed). -/
lemma algCost_of_card_one (η : ℝ) (c : ℕ → ι → ℝ) (T : ℕ) (hN : Fintype.card ι = 1) (i₀ : ι) :
    algCost η c T = pastCost c T i₀ := by
  have hsub : ∀ i : ι, i = i₀ := fun i => Fintype.card_le_one_iff.mp hN.le i i₀
  have : Nonempty ι := ⟨i₀⟩
  have hd : ∀ t, distAt η c t i₀ = 1 := by
    intro t
    have := distAt_sum η c t
    rwa [Fintype.sum_eq_single i₀ (fun i hi => absurd (hsub i) hi)] at this
  simp only [algCost, pastCost]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_eq_single i₀ (fun i hi => absurd (hsub i) hi), hd, one_mul]

/-- **Tuned learning rate.** With `η = √(ln N / T)`, your total cost exceeds any option's total
cost by at most `2 √(T ln N)`. Holds for every `T` and `N ≥ 1` (the degenerate cases `T = 0` and
`N = 1`, where `η = 0`, are handled directly). -/
theorem regret_le_tuned (c : ℕ → ι → ℝ) (T : ℕ)
    (hc : ∀ t < T, ∀ i, c t i ∈ Set.Icc (-1 : ℝ) 1) (i₀ : ι) :
    algCost (Real.sqrt (Real.log (Fintype.card ι) / T)) c T ≤
      pastCost c T i₀ + 2 * Real.sqrt (T * Real.log (Fintype.card ι)) := by
  have : Nonempty ι := ⟨i₀⟩
  set a := Real.log (Fintype.card ι) with ha
  have hN1 : 1 ≤ Fintype.card ι := Fintype.card_pos
  have ha0 : 0 ≤ a := Real.log_nonneg (by exact_mod_cast hN1)
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT; simp [algCost, pastCost]
  rcases eq_or_lt_of_le hN1 with hN | hN
  · rw [algCost_of_card_one _ c T hN.symm i₀]
    have : 0 ≤ Real.sqrt (T * a) := Real.sqrt_nonneg _
    linarith
  have hapos : 0 < a := Real.log_pos (by exact_mod_cast hN)
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  set η := Real.sqrt (a / T) with hηdef
  have hη : 0 < η := Real.sqrt_pos.mpr (div_pos hapos hTpos)
  set r := Real.sqrt (T * a) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (mul_pos hTpos hapos)
  have hηT : η * T = r := by
    have h1 : η ^ 2 = a / T := Real.sq_sqrt (div_pos hapos hTpos).le
    have h2 : r ^ 2 = T * a := Real.sq_sqrt (mul_pos hTpos hapos).le
    refine (pow_left_inj₀ (by positivity) hr0.le two_ne_zero).mp ?_
    rw [mul_pow, h1, h2]
    field_simp
  have haη : a / η = r := by
    rw [div_eq_iff hη.ne']
    have : r * η * T = r * r := by rw [mul_assoc, hηT]
    have hrr : r * r = T * a := Real.mul_self_sqrt (mul_pos hTpos hapos).le
    have : (r * η) * T = a * T := by rw [this, hrr]; ring
    exact (mul_right_cancel₀ hTpos.ne' this).symm
  have := regret_le η hη c T hc i₀
  rw [haη, hηT] at this
  linarith

/-- **Tuned learning rate, sharp form.** With `η = √(2 ln N / T)`, your total cost exceeds any
option's total cost by at most `√(2 T ln N)`. -/
theorem regret_le_tuned_sharp (c : ℕ → ι → ℝ) (T : ℕ)
    (hc : ∀ t < T, ∀ i, c t i ∈ Set.Icc (-1 : ℝ) 1) (i₀ : ι) :
    algCost (Real.sqrt (2 * Real.log (Fintype.card ι) / T)) c T ≤
      pastCost c T i₀ + Real.sqrt (2 * T * Real.log (Fintype.card ι)) := by
  have : Nonempty ι := ⟨i₀⟩
  set a := Real.log (Fintype.card ι) with ha
  have hN1 : 1 ≤ Fintype.card ι := Fintype.card_pos
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT; simp [algCost, pastCost]
  rcases eq_or_lt_of_le hN1 with hN | hN
  · rw [algCost_of_card_one _ c T hN.symm i₀]
    have : 0 ≤ Real.sqrt (2 * T * a) := Real.sqrt_nonneg _
    linarith
  have hapos : 0 < a := Real.log_pos (by exact_mod_cast hN)
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  set η := Real.sqrt (2 * a / T) with hηdef
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  set r := Real.sqrt (2 * T * a) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have h1 : η ^ 2 = 2 * a / T := Real.sq_sqrt (by positivity)
  have h2 : r ^ 2 = 2 * T * a := Real.sq_sqrt (by positivity)
  have hηT : η * T = r := by
    refine (pow_left_inj₀ (by positivity) hr0.le two_ne_zero).mp ?_
    rw [mul_pow, h1, h2]
    field_simp
  have haη : a / η = r / 2 := by
    rw [div_eq_div_iff hη.ne' two_ne_zero]
    have : r * η * T = r * r := by rw [mul_assoc, hηT]
    have : (r * η) * T = (a * 2) * T := by rw [this, ← sq, h2]; ring
    exact (mul_right_cancel₀ hTpos.ne' this).symm
  have := regret_le_half η hη c T hc i₀
  rw [haη, hηT] at this
  linarith

end Model

end AlgoDesign.Approx.MultiplicativeWeights
