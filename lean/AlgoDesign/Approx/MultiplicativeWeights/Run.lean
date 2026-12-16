/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.Approx.MultiplicativeWeights.Spec
public import AlgoDesign.Approx.MultiplicativeWeights.Regret

/-!
# Multiplicative weights: `Valid` gives the promise

For any procedures `o` whose `Valid` is the box's two invariants and whose rounds refuse only costs
outside [−1, 1], every state of a run over costs in [−1, 1] is valid, has the learning rate it was
started with and each option's total past cost, so its distribution is `distAt` (`played_spec`).
Your expected total cost is then `algCost` (`yourCost_eq`), and the regret bounds of
`MultiplicativeWeights/Regret.lean` give both parts of the promise (`regretWithinRate_of`,
`tunedRegret_of`). Nothing here reads how `o` computes a round.
-/

@[expose] public section

namespace AlgoDesign.Approx.MultiplicativeWeights

open Finset

variable (o : Ops)

/-- The costs of the rounds as the regret bound reads them: option `i : Fin n` of round `t`. -/
def onFin (n : ℕ) (c : ℕ → ℕ → ℝ) : ℕ → Fin n → ℝ := fun t i => c t i

/-- Every state of a run over costs in [−1, 1] is valid, has the `n` options and learning rate η
it was started with, and each option's total past cost. -/
theorem played_spec (href : o.RefusesOutOfRange) (n : ℕ) (η : ℝ) (c : ℕ → ℕ → ℝ) (T : ℕ)
    (hc : ∀ t < T, InRange n (c t)) :
    ∀ t ≤ T, ∃ s, o.played n η c t = some s ∧ o.Valid s ∧ s.n = n ∧ s.eta = η ∧
      s.past = fun i => totalCost c t i := by
  intro t
  induction t with
  | zero =>
    intro _
    obtain ⟨hn, he, hp⟩ := o.startStores n η
    refine ⟨o.start n η, rfl, o.startValid n η, hn, he, ?_⟩
    rw [hp]
    funext i
    simp [totalCost]
  | succ t ih =>
    intro ht
    obtain ⟨s, hs, hv, hn, he, hp⟩ := ih (by omega)
    have hin : InRange s.n (c t) := hn ▸ hc t (by omega)
    cases hstep : o.step s (c t) with
    | none => exact absurd ((href s (c t)).mp hstep) (not_not.mpr hin)
    | some r =>
      obtain ⟨s', k⟩ := r
      obtain ⟨hn', he', hp'⟩ := o.stepStores s (c t) s' k hstep
      refine ⟨s', ?_, o.stepKeeps s (c t) s' k hv hstep, hn'.trans hn, he'.trans he, ?_⟩
      · simp [Ops.played, hs, hstep]
      · rw [hp', hp]
        funext i
        simp [totalCost, Finset.sum_range_succ]

/-- On a valid state with `n` options, learning rate η and each option's total past cost, the
share of option `i < n` is `distAt`. -/
theorem dist_eq_distAt (hinv : ∀ s, o.Valid s ↔
      WeightsFromPastCost s ∧ DistributionIsNormalized s)
    {s : State} (hv : o.Valid s) {n : ℕ} {η : ℝ} {c : ℕ → ℕ → ℝ} {t : ℕ} (hn : s.n = n)
    (he : s.eta = η) (hp : s.past = fun i => totalCost c t i) (i : Fin n) :
    s.dist i = distAt η (onFin n c) t i := by
  obtain ⟨hw, hd⟩ := (hinv s).mp hv
  have hw' : ∀ j (hj : j < n), s.weight j = weightAt η (onFin n c) t ⟨j, hj⟩ := by
    intro j hj
    rw [hw j (hn ▸ hj), he, hp, weightAt]
    rfl
  rw [hd i (hn ▸ i.2), distAt, totalWeightAt, hn, hw' i i.2, ← Fin.sum_univ_eq_sum_range]
  congr 1
  exact Finset.sum_congr rfl fun j _ => hw' j j.2

/-- Your expected total cost over costs in [−1, 1] is `algCost`. -/
theorem yourCost_eq (hinv : ∀ s, o.Valid s ↔
      WeightsFromPastCost s ∧ DistributionIsNormalized s)
    (href : o.RefusesOutOfRange) (n : ℕ) (η : ℝ) (c : ℕ → ℕ → ℝ) (T : ℕ)
    (hc : ∀ t < T, InRange n (c t)) : o.yourCost n η c T = algCost η (onFin n c) T := by
  unfold Ops.yourCost algCost
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨s, hs, hv, hn, he, hp⟩ :=
    played_spec o href n η c T hc t (Finset.mem_range.mp ht).le
  simp only [Ops.roundCost, hs]
  rw [← Fin.sum_univ_eq_sum_range (fun i => s.dist i * c t i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dist_eq_distAt o hinv hv hn he hp i]
  rfl

/-- The regret bound's costs lie in [−1, 1] when the rounds' do. -/
lemma onFin_range {n : ℕ} {c : ℕ → ℕ → ℝ} {T : ℕ} (hc : ∀ t < T, InRange n (c t)) :
    ∀ t < T, ∀ i, onFin n c t i ∈ Set.Icc (-1 : ℝ) 1 :=
  fun t ht i => hc t ht i i.2

/-- **Your expected total cost exceeds the best option's by at most ln N/η + ηT**, for every
procedures whose `Valid` is the box's and whose rounds refuse only costs outside [−1, 1]. -/
theorem regretWithinRate_of (hinv : ∀ s, o.Valid s ↔
      WeightsFromPastCost s ∧ DistributionIsNormalized s)
    (href : o.RefusesOutOfRange) : o.RegretWithinRate := by
  intro n η c T hη hc i hi
  rw [yourCost_eq o hinv href n η c T hc]
  have := regret_le η hη (onFin n c) T (onFin_range hc) ⟨i, hi⟩
  simpa [Fintype.card_fin, totalCost, pastCost, onFin] using this

/-- **With η = √(ln N / T), your expected total cost exceeds the best option's by at most
2√(T ln N)**, for the same procedures. -/
theorem tunedRegret_of (hinv : ∀ s, o.Valid s ↔
      WeightsFromPastCost s ∧ DistributionIsNormalized s)
    (href : o.RefusesOutOfRange) : o.TunedRegret := by
  intro n c T hc i hi
  rw [yourCost_eq o hinv href n _ c T hc]
  have := regret_le_tuned (onFin n c) T (onFin_range hc) ⟨i, hi⟩
  simpa [Fintype.card_fin, totalCost, pastCost, tunedRate, onFin] using this

open Filter Topology in
/-- **So the average regret per round goes to zero**: `2√(T ln N) / T → 0` as `T` grows, for every
`N`. -/
theorem tunedRegret_average_tendsto (n : ℕ) :
    Tendsto (fun T : ℕ => 2 * Real.sqrt (T * Real.log n) / T) atTop (𝓝 0) := by
  set a := Real.log n
  have hlim : Tendsto (fun T : ℕ => 2 * Real.sqrt a / Real.sqrt T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT0
  rw [Real.sqrt_mul hT0.le, div_eq_div_iff hs.ne' hT0.ne']
  have : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT0.le
  calc 2 * Real.sqrt a * T = 2 * Real.sqrt a * (Real.sqrt T * Real.sqrt T) := by rw [this]
    _ = 2 * (Real.sqrt T * Real.sqrt a) * Real.sqrt T := by ring

end AlgoDesign.Approx.MultiplicativeWeights
