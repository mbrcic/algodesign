/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import AlgoDesign.Approx.Stopping.Bracket

/-!
# How much is it worth to settle a buy-or-decline choice?

A purchase has net gain `Z` that the bounds place in `[−d, u]`, with `d, u > 0`. A test that tells
you `Z` before you choose lets you buy exactly when `Z > 0`, so it earns `E[Z₊]`; without it the
better fixed choice earns `(E Z)₊`. For every probability law on `[−d, u]`, the difference is at
most `d · u / (d + u)` (`test_value_le`), and a law with two points meets it (`test_value_tight`).

The proof draws the chord through `(−d, 0)` and `(u, u)` above `z ↦ z₊` (`pos_le_chord`); its mean
is `u (E Z + d) / (u + d)`, and that minus `(E Z)₊` peaks at mean zero.

The laws here have finite support: weights `p i ≥ 0` summing to 1 on values `z i`. A test that
settles only this one choice is worth no more, so a test priced above `d · u / (d + u)` fails in
expectation, whatever the odds. With `d = 2` and `u = 4` the bound is `4/3` (`test_value_example`).
The same number is the least worst expected regret of a choice made by a coin
(`randomized_choice`).

Sources. The chord is the upper envelope of the convex hull of the graph of `z ↦ z₊` on
`[−d, u]`, so `pos_le_chord` is the case of Klebanov, *Graph convex hull bounds as generalized
Jensen inequalities*, Bull. London Math. Soc. (2024), Theorem 3.4, and of the Edmundson–Madansky
bound on an interval (Birge and Louveaux, *Introduction to Stochastic Programming*, 2nd ed., §8.2,
pp. 350–351). The coin is Manski's minimax-regret allocation (*Diversified treatment under
ambiguity*, manuscript 2008, §2.3, equations (5), (6a), (6b)) with `M(a) = d` and `M(b) = u`: one
regret rises with the probability of buying and the other falls, and they meet at `u / (d + u)`,
where "maximum regret is M(a)M(b)/[M(a) + M(b)]". The last step of `test_value_le`, the maximum of
the chord's mean minus `(E Z)₊` over the mean, has no separate source.
-/

@[expose] public section

namespace AlgoDesign.Approx.Stopping

open Finset

/-- The chord through `(−d, 0)` and `(u, u)` lies above `z₊` on `[−d, u]` (Klebanov, Theorem 3.4;
the Edmundson–Madansky bound). -/
theorem pos_le_chord {d u z : ℚ} (hd : 0 < d) (hu : 0 < u) (h1 : -d ≤ z) (h2 : z ≤ u) :
    pos z * (u + d) ≤ u * (z + d) := by
  rcases le_total 0 z with hz | hz
  · rw [pos_of_nonneg hz]; nlinarith
  · rw [pos_of_nonpos hz]; nlinarith

/-- The value of learning `Z` before choosing, against the better fixed choice, is at most
`d · u / (d + u)` for every law on `[−d, u]` with finite support. -/
theorem test_value_le {ι : Type*} [Fintype ι] (p z : ι → ℚ) {d u : ℚ} (hd : 0 < d) (hu : 0 < u)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hz : ∀ i, -d ≤ z i ∧ z i ≤ u) :
    ∑ i, p i * pos (z i) - pos (∑ i, p i * z i) ≤ d * u / (d + u) := by
  set m := ∑ i, p i * z i with hm
  have hdu : 0 < d + u := by linarith
  have hchord : (∑ i, p i * pos (z i)) * (u + d) ≤ u * (m + d) := by
    calc (∑ i, p i * pos (z i)) * (u + d) = ∑ i, p i * (pos (z i) * (u + d)) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i, p i * (u * (z i + d)) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (pos_le_chord hd hu (hz i).1 (hz i).2) (hp i)
      _ = u * (m + d) := by
          have : ∑ i, p i * (u * (z i + d)) = u * ∑ i, p i * z i + u * d * ∑ i, p i := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [this, hsum, hm]; ring
  rw [le_div_iff₀ hdu]
  rcases le_total 0 m with h0 | h0
  · rw [pos_of_nonneg h0]; nlinarith
  · rw [pos_of_nonpos h0]; nlinarith

/-- Two points meet the bound: `u` with weight `d / (d + u)` and `−d` with weight
`u / (d + u)`. -/
theorem test_value_tight {d u : ℚ} (hd : 0 < d) (hu : 0 < u) :
    let p : Bool → ℚ := fun b => if b then d / (d + u) else u / (d + u)
    let z : Bool → ℚ := fun b => if b then u else -d
    (∑ i, p i = 1) ∧ ∑ i, p i * pos (z i) - pos (∑ i, p i * z i) = d * u / (d + u) := by
  intro p z
  have hdu : d + u ≠ 0 := by linarith
  have hmean : ∑ i, p i * z i = 0 := by
    simp only [Fintype.sum_bool, p, z, ite_true, Bool.false_eq_true, ite_false]
    field_simp; ring
  refine ⟨?_, ?_⟩
  · simp only [Fintype.sum_bool, p, ite_true, Bool.false_eq_true, ite_false]
    field_simp
  · rw [hmean, pos_of_nonneg le_rfl]
    simp only [Fintype.sum_bool, p, z, ite_true, Bool.false_eq_true, ite_false,
      pos_of_nonneg hu.le, pos_of_nonpos (show -d ≤ 0 by linarith)]
    ring

/-- Manski, (5) with (6a)–(6b): a coin can do the same for one choice. Buying with probability
`q` regrets `q · d` in expectation if the gain is `−d` and `(1 − q) · u` if it is `u`. Every `q`
leaves one of them at least `d · u / (d + u)`, and `q = u / (d + u)` makes both equal to it.
Deterministic choices (`q = 0` or `1`) promise only `min d u` (`Bracket.lean`). -/
theorem randomized_choice {d u q : ℚ} (hd : 0 < d) (hu : 0 < u) :
    d * u / (d + u) ≤ max (q * d) ((1 - q) * u) ∧
    (u / (d + u) * d = d * u / (d + u) ∧ (1 - u / (d + u)) * u = d * u / (d + u)) := by
  have hdu : 0 < d + u := by linarith
  refine ⟨?_, by field_simp, by field_simp; ring⟩
  rw [div_le_iff₀ hdu]
  rcases le_total (q * d) ((1 - q) * u) with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

/-- With `d = 2` and `u = 4` the bound is `4/3`. -/
theorem test_value_example : (2 : ℚ) * 4 / (2 + 4) = 4 / 3 := by norm_num

end AlgoDesign.Approx.Stopping
