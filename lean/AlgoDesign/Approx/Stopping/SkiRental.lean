/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import AlgoDesign.Approx.Stopping.Randomized

/-!
# Ski rental

Renting skis costs 1 a day, buying costs `B`, and the season's length `n` is unknown. A
deterministic rule buys on day `i`, renting the `i − 1` days before (`cost`); knowing `n`, the best
is `min n B` (`opt`).

Each theorem follows a proof in the literature, step by step.

* **Deterministic** (Disser, *Online Optimization*, lecture notes, TU Darmstadt, 2025/26, §1.3).
  Buying on day `B` costs at most `2 − 1/B` times the best (Theorem 1.13, `breakEven_ratio`).
  Every other buying day `i` pays twice the best on the season that ends on day `i`
  (Theorem 1.14, `other_day_ratio`), and day `B` pays `2 − 1/B` times the best on a season of `B`
  days, so `2 − 1/B` is the competitive ratio (Corollary 1.15, `breakEven_tight`).
* **Randomized, upper** (Karlin, Manasse, McGeoch and Owicki, *Competitive randomized algorithms
  for nonuniform problems*, Algorithmica 11, 1994, Theorem 1, the spin-block problem with blocking
  cost `C = B`). Buying when the clock of `Randomized.lean` rings costs exactly `e / (e − 1)` times
  the best, in expectation (`randomized_upper`).
* **Randomized, lower** (Kesselheim, *Algorithms and Uncertainty*, lecture 5, Bonn, 2020,
  Theorem 5.4). The adversary's season law has `P(season ≥ t) = (1 − 1/B)^(t − 1)` (`survival_eq`).
  Every buying day costs exactly `B` against it (`adv_cost_eq`), the best costs
  `B (1 − (1 − 1/B)^B)` (`adv_opt_eq`), and averaging over the law gives every randomized rule a
  season where it pays at least `1 / (1 − (1 − 1/B)^B)` times the best (`randomized_lower`). That
  factor tends to `e / (e − 1)` (`factor_tendsto`, the limit Kesselheim states), so no randomized
  rule beats `e / (e − 1)` for every price (`no_rule_beats`).

Kesselheim's law runs over every season length. Here the seasons longer than `m` days are gathered
into one season of `m + 1` days, with `m` past every buying day the rule can draw; his tail sums
and his computation then hold word for word (`mean_eq_tail`). A randomized rule draws its buying
day from `1, …, K`; Disser's rule that never buys is left out, as it is not competitive
(his Theorem 1.14).
-/

@[expose] public section

namespace AlgoDesign.Approx.Stopping.SkiRental

open Finset Real Filter Topology

/-- Buying on day `i` (renting the `i − 1` days before), a season of `n` days costs `n` if it ends
before day `i`, and `i − 1 + B` otherwise (Disser, Theorem 1.13; Kesselheim's algorithm `a` buys on
day `a + 1`). -/
noncomputable def cost (B i n : ℕ) : ℝ := if n < i then (n : ℝ) else (i : ℝ) - 1 + B

/-- Knowing the season, the best is to rent throughout or buy at once: `min n B`. -/
noncomputable def opt (B n : ℕ) : ℝ := min (n : ℝ) B

theorem cost_of_lt {B i n : ℕ} (h : n < i) : cost B i n = n := by simp [cost, h]

theorem cost_of_le {B i n : ℕ} (h : i ≤ n) : cost B i n = (i : ℝ) - 1 + B := by
  simp [cost, not_lt.mpr h]

/-! ## Deterministic (Disser, §1.3) -/

/-- Disser, Theorem 1.13: buying on day `B` costs at most `2 − 1/B` times the best. -/
theorem breakEven_ratio {B : ℕ} (hB : 1 ≤ B) (n : ℕ) :
    cost B B n ≤ (2 - 1 / (B : ℝ)) * opt B n := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have h1 : 1 / (B : ℝ) ≤ 1 := by rw [div_le_one hBpos]; exact_mod_cast hB
  rcases Nat.lt_or_ge n B with h | h
  · have hn : (n : ℝ) ≤ B := by exact_mod_cast h.le
    rw [cost_of_lt h, opt, min_eq_left hn]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  · have hn : (B : ℝ) ≤ n := by exact_mod_cast h
    rw [cost_of_le h, opt, min_eq_right hn]
    field_simp
    linarith

/-- Disser, Theorem 1.14: any other buying day `i` pays at least twice the best on the season that
ends on day `i`. -/
theorem other_day_ratio {B i : ℕ} (hiB : i ≠ B) : 2 * opt B i ≤ cost B i i := by
  rw [cost_of_le le_rfl, opt]
  rcases Nat.lt_or_gt_of_ne hiB with h | h
  · have h' : (i : ℝ) + 1 ≤ B := by exact_mod_cast h
    rw [min_eq_left (by linarith)]
    linarith
  · have h' : (B : ℝ) + 1 ≤ i := by exact_mod_cast h
    rw [min_eq_right (by linarith)]
    linarith

/-- Disser, Corollary 1.15: on a season of `B` days, buying on day `B` pays exactly `2 − 1/B` times
the best, so no smaller factor holds for it. -/
theorem breakEven_tight {B : ℕ} (hB : 1 ≤ B) : cost B B B = (2 - 1 / (B : ℝ)) * opt B B := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  rw [cost_of_le le_rfl, opt, min_self]
  field_simp
  ring

/-! ## Randomized, upper (Karlin, Manasse, McGeoch and Owicki, Theorem 1) -/

/-- Karlin, Manasse, McGeoch and Owicki, Theorem 1, with blocking cost `B`: if the clock of
`Randomized.lean` rings at `x` before the season of length `y` ends you pay `x + B`; otherwise you
have paid the season's rent, and the clock never runs past `B`. The expected cost is exactly
`e / (e − 1) · min y B`. -/
theorem randomized_upper {B : ℝ} (hB : 0 < B) (y : ℝ) :
    (∫ x in (0 : ℝ)..min y B, (x + B) * clockDensity B x) +
        (1 - clockCdf B (min y B)) * min y B = exp 1 / (exp 1 - 1) * min y B :=
  segment_identity hB _

/-! ## Randomized, lower (Kesselheim, Theorem 5.4) -/

/-- The survival factor `1 − 1/B` of the adversary's law. -/
noncomputable def ρ (B : ℕ) : ℝ := 1 - 1 / (B : ℝ)

/-- The mean of `f` over the adversary's law: a season of `j + 1` days with weight `ρ^j / B` for
`j < m`, and the seasons from `m + 1` days on gathered into one of `m + 1` days, weight `ρ^m`. -/
noncomputable def advMean (B m : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range m, ρ B ^ j / B * f (j + 1) + ρ B ^ m * f (m + 1)

theorem ρ_nonneg {B : ℕ} (hB : 1 ≤ B) : 0 ≤ ρ B := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  unfold ρ; rw [sub_nonneg, div_le_one hBpos]; exact_mod_cast hB

theorem ρ_lt_one {B : ℕ} (hB : 1 ≤ B) : ρ B < 1 := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  unfold ρ; have : 0 < 1 / (B : ℝ) := by positivity
  linarith

/-- A season's weight is the drop of the survival factor: `ρ^j / B = ρ^j − ρ^(j + 1)`. -/
theorem weight_eq {B : ℕ} (hB : 1 ≤ B) (j : ℕ) : ρ B ^ j / B = ρ B ^ j - ρ B ^ (j + 1) := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  rw [pow_succ]; unfold ρ; field_simp; ring

/-- The law is Kesselheim's: the seasons of at least `k + 1` days weigh `ρ^k`, that is
`P(season ≥ t) = (1 − 1/B)^(t − 1)`, for every `t ≤ m + 1`. -/
theorem survival_eq {B : ℕ} (hB : 1 ≤ B) {k m : ℕ} (hk : k ≤ m) :
    ∑ j ∈ Ico k m, ρ B ^ j / B + ρ B ^ m = ρ B ^ k := by
  obtain ⟨d, rfl⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
  clear hk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), weight_eq hB]
    linarith

/-- Kesselheim's tail sums: the mean of `f` is `f 0` plus each step `f (t + 1) − f t` weighted by
`P(season ≥ t + 1) = ρ^t`. -/
theorem mean_eq_tail {B : ℕ} (hB : 1 ≤ B) (m : ℕ) (f : ℕ → ℝ) :
    advMean B m f = f 0 + ∑ t ∈ range (m + 1), (f (t + 1) - f t) * ρ B ^ t := by
  induction m with
  | zero => simp [advMean]
  | succ m ih =>
    have h : ∑ j ∈ range m, ρ B ^ j / B * f (j + 1) =
        f 0 + ∑ t ∈ range (m + 1), (f (t + 1) - f t) * ρ B ^ t - ρ B ^ m * f (m + 1) := by
      rw [← ih, advMean]; ring
    rw [advMean, Finset.sum_range_succ, h, Finset.sum_range_succ (n := m + 1), weight_eq hB]
    ring

/-- The geometric sum: `∑ t < a, ρ^t = B (1 − ρ^a)`. -/
theorem geom_eq {B : ℕ} (hB : 1 ≤ B) (a : ℕ) : ∑ t ∈ range a, ρ B ^ t = B * (1 - ρ B ^ a) := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  rw [geom_sum_eq (ρ_lt_one hB).ne]
  unfold ρ; field_simp; ring

/-- Kesselheim, proof of Theorem 5.4: against the law, buying on day `a + 1` costs
`∑ t < a, ρ^t + B ρ^a`, which is `B`. Every buying day costs the same. -/
theorem adv_cost_eq {B a m : ℕ} (hB : 1 ≤ B) (ha : a ≤ m) : advMean B m (cost B (a + 1)) = B := by
  rw [mean_eq_tail hB, cost_of_lt (Nat.succ_pos a),
    ← Finset.sum_range_add_sum_Ico _ (show a + 1 ≤ m + 1 by omega), Finset.sum_range_succ]
  have hlow : ∑ t ∈ range a, (cost B (a + 1) (t + 1) - cost B (a + 1) t) * ρ B ^ t =
      ∑ t ∈ range a, ρ B ^ t :=
    Finset.sum_congr rfl fun t ht => by
      rw [Finset.mem_range] at ht
      rw [cost_of_lt (by omega), cost_of_lt (by omega)]; push_cast; ring
  have hhigh : ∑ t ∈ Ico (a + 1) (m + 1), (cost B (a + 1) (t + 1) - cost B (a + 1) t) * ρ B ^ t
      = 0 :=
    Finset.sum_eq_zero fun t ht => by
      rw [Finset.mem_Ico] at ht
      rw [cost_of_le (by omega), cost_of_le (by omega)]; ring
  rw [hlow, hhigh, cost_of_le le_rfl, cost_of_lt (Nat.lt_succ_self a), geom_eq hB]
  push_cast; ring

/-- Kesselheim, proof of Theorem 5.4: against the law, the best costs `∑ t < B, ρ^t`, which is
`B (1 − ρ^B)`, once the gathered season is at least `B` days. -/
theorem adv_opt_eq {B m : ℕ} (hB : 1 ≤ B) (hm : B ≤ m + 1) :
    advMean B m (opt B) = B * (1 - ρ B ^ B) := by
  rw [mean_eq_tail hB, ← Finset.sum_range_add_sum_Ico _ hm]
  have hlow : ∑ t ∈ range B, (opt B (t + 1) - opt B t) * ρ B ^ t = ∑ t ∈ range B, ρ B ^ t :=
    Finset.sum_congr rfl fun t ht => by
      rw [Finset.mem_range] at ht
      have h1 : ((t + 1 : ℕ) : ℝ) ≤ B := by exact_mod_cast ht
      have h2 : (t : ℝ) ≤ B := by exact_mod_cast ht.le
      rw [opt, opt, min_eq_left h1, min_eq_left h2]; push_cast; ring
  have hhigh : ∑ t ∈ Ico B (m + 1), (opt B (t + 1) - opt B t) * ρ B ^ t = 0 :=
    Finset.sum_eq_zero fun t ht => by
      rw [Finset.mem_Ico] at ht
      have h1 : (B : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : B ≤ t + 1)
      have h2 : (B : ℝ) ≤ t := by exact_mod_cast ht.1
      rw [opt, opt, min_eq_right h1, min_eq_right h2]; ring
  rw [hlow, hhigh, geom_eq hB]
  simp [opt]

theorem advMean_mul (B m : ℕ) (r : ℝ) (f : ℕ → ℝ) :
    advMean B m (fun n => r * f n) = r * advMean B m f := by
  simp only [advMean, mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · ring

theorem advMean_sum {α : Type*} (B m : ℕ) (s : Finset α) (g : α → ℕ → ℝ) :
    advMean B m (fun n => ∑ a ∈ s, g a n) = ∑ a ∈ s, advMean B m (g a) := by
  simp only [advMean, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

/-- The law gives positive weight somewhere, so a strict gap on every season survives the
average. -/
theorem advMean_lt {B m : ℕ} (hB : 1 ≤ B) {u v : ℕ → ℝ} (h : ∀ n, 1 ≤ n → u n < v n) :
    advMean B m u < advMean B m v := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hρ := ρ_nonneg hB
  have hle : ∀ j ∈ range m, ρ B ^ j / B * u (j + 1) ≤ ρ B ^ j / B * v (j + 1) :=
    fun j _ => mul_le_mul_of_nonneg_left (h _ (by omega)).le (by positivity)
  have hlong : ρ B ^ m * u (m + 1) ≤ ρ B ^ m * v (m + 1) :=
    mul_le_mul_of_nonneg_left (h _ (by omega)).le (pow_nonneg hρ _)
  unfold advMean
  rcases m with _ | m
  · simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add]
    exact h 1 le_rfl
  · have hsum : ∑ j ∈ range (m + 1), ρ B ^ j / B * u (j + 1) <
        ∑ j ∈ range (m + 1), ρ B ^ j / B * v (j + 1) :=
      Finset.sum_lt_sum hle ⟨0, by simp, by
        simp only [pow_zero]
        exact mul_lt_mul_of_pos_left (h 1 le_rfl) (by positivity)⟩
    linarith

/-- A randomized rule that draws buying day `i ∈ {1, …, K}` with probability `q i`. -/
noncomputable def ruleCost (B K : ℕ) (q : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 K, q i * cost B i n

/-- Kesselheim, Theorem 5.4: every randomized rule has a season where it pays at least
`1 / (1 − (1 − 1/B)^B)` times the best. As in his proof: were it cheaper on every season, it would
be cheaper on average over the law; but on average every buying day costs `B`, and the best costs
`B (1 − ρ^B)`. -/
theorem randomized_lower {B K : ℕ} (hB : 1 ≤ B) (q : ℕ → ℝ) (hsum : ∑ i ∈ Icc 1 K, q i = 1) :
    ∃ n, 1 ≤ n ∧ 1 / (1 - ρ B ^ B) * opt B n ≤ ruleCost B K q n := by
  have hpow : ρ B ^ B < 1 := pow_lt_one₀ (ρ_nonneg hB) (ρ_lt_one hB) (by omega)
  have hden : (1 - ρ B ^ B) ≠ 0 := by linarith
  by_contra hno
  simp only [not_exists, not_and, not_le] at hno
  have hlt := advMean_lt (m := K + B) hB hno
  have hrule : advMean B (K + B) (ruleCost B K q) = B := by
    unfold ruleCost
    rw [advMean_sum]
    have : ∀ i ∈ Icc 1 K, advMean B (K + B) (fun n => q i * cost B i n) = q i * B := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
      rw [advMean_mul, adv_cost_eq hB (by omega)]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hsum, one_mul]
  rw [hrule, advMean_mul, adv_opt_eq hB (by omega)] at hlt
  rw [show 1 / (1 - ρ B ^ B) * (B * (1 - ρ B ^ B)) = B by field_simp] at hlt
  exact lt_irrefl _ hlt

/-- The factor `1 / (1 − (1 − 1/B)^B)` tends to `e / (e − 1)` (Kesselheim, after Theorem 5.4). -/
theorem factor_tendsto :
    Tendsto (fun B : ℕ => 1 / (1 - ρ B ^ B)) atTop (𝓝 (exp 1 / (exp 1 - 1))) := by
  have h' : Tendsto (fun B : ℕ => ρ B ^ B) atTop (𝓝 (exp (-1))) :=
    (tendsto_one_add_div_pow_exp (-1)).congr fun B => by rw [ρ, neg_div, ← sub_eq_add_neg]
  have hlt : exp (-1) < 1 := by
    rw [← exp_zero]; exact exp_lt_exp.mpr (by norm_num)
  have hne : 1 - exp (-1) ≠ 0 := by linarith
  have hlim : exp 1 / (exp 1 - 1) = 1 / (1 - exp (-1)) := by
    rw [exp_neg]
    have : exp 1 - 1 ≠ 0 := exp_one_sub_one_pos.ne'
    have : exp 1 ≠ 0 := (exp_pos 1).ne'
    field_simp
  rw [hlim]
  simpa only [one_div] using (tendsto_const_nhds.sub h').inv₀ hne

/-- No randomized rule beats `e / (e − 1)`: for every factor `r` below it there is a price `B` at
which every rule has a season costing more than `r` times the best. -/
theorem no_rule_beats {r : ℝ} (hr : r < exp 1 / (exp 1 - 1)) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ (K : ℕ) (q : ℕ → ℝ), ∑ i ∈ Icc 1 K, q i = 1 →
      ∃ n, 1 ≤ n ∧ r * opt B n < ruleCost B K q n := by
  obtain ⟨B, hrB, hB⟩ :=
    ((factor_tendsto.eventually (lt_mem_nhds hr)).and (eventually_ge_atTop 1)).exists
  refine ⟨B, hB, fun K q hsum => ?_⟩
  obtain ⟨n, hn, hle⟩ := randomized_lower hB q hsum
  refine ⟨n, hn, lt_of_lt_of_le ?_ hle⟩
  have hopt : 0 < opt B n := lt_min (by exact_mod_cast hn) (by exact_mod_cast hB)
  exact mul_lt_mul_of_pos_right hrB hopt

end AlgoDesign.Approx.Stopping.SkiRental
