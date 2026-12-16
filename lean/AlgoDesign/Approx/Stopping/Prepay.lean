/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# The prepayment rule: stop when the next charge reaches the gap

A run has checkpoints `0, 1, …, n`. At checkpoint `t` you hold a plan of cost `U t`, a valid floor
`L t`, the gap `G t = U t − L t`, and you have paid `C t` for computing so far, with `C 0 = 0`.
Charges only add up (`C` never falls), the gap never grows, and every floor lies below every plan,
because each lies below the optimum. Leaving at `t` costs the total cost `B t = U t + C t`.

The rule (`prepayStop`) reads only the next total charge: stop at the first checkpoint `t` with
`C (t + 1) ≥ G t`, or at the last one. Then, against every other checkpoint `s`:

* it keeps `max (C t) (G t)` at its least (`prepay_min_max`);
* the paid compute and the open gap together are at most twice the best such sum
  (`prepay_two_approx`), met by a three-checkpoint run (`prepayTightRun_tight`);
* its total cost exceeds the best total cost by at most the best such sum (`prepay_total_cost_le`);
* with costs and floors that are not negative, its total cost is at most twice the best total cost
  (`prepay_total_cost_two`).

The crossing rule with share `θ` (`crossStop`) stops at the first `t` with
`C (t + 1) ≥ θ · G t`; `θ = 1` is the prepayment rule (`crossStop_one`). Its compute plus gap is
at most `max (1 + θ) (1 + 1/θ)` times the best (`cross_ratio`): 3 for `θ = 1/2`
(`cross_half_ratio`), met by a three-checkpoint run (`crossTightRun_tight`). The factor is least,
2, exactly at `θ = 1` (`cross_factor_ge_two`).

The rule protects against both mistakes without a model of progress. It does not promise a total
cost that is close to the best one in absolute terms: an initial plan can already be optimal while
the proof of it is slow.

Sources. The rule is the deterministic ski-rental idea for a falling price, stated without proof
in Gergatsouli, *Data driven search with costly information* (PhD thesis, University of
Wisconsin–Madison, 2024), §2.2.1, p. 16: exploration cost rising, best price seen falling, "stop
whenever the two costs become equal, and this gives a 2-approximation". There the price is the
best plan, which is the case `L = 0` here. The statements and proofs in this file, with the gap as
the price, have no source in the literature. The share `θ` is the deterministic ski-rental rule
that buys after renting for `θ` times the purchase price; its factor `max (1 + θ) (1 + 1/θ)` is
the same case split as Disser, *Online Optimization*, lecture notes, TU Darmstadt 2025/26, §1.3,
Theorems 1.13 and 1.14, with a falling price.
-/

@[expose] public section

namespace AlgoDesign.Approx.Stopping

/-- A run of `n + 1` checkpoints: plan `U`, floor `L`, paid compute `C`. -/
structure Run where
  n : ℕ
  U : ℕ → ℚ
  L : ℕ → ℚ
  C : ℕ → ℚ

namespace Run

/-- The open gap at checkpoint `t`. -/
def G (r : Run) (t : ℕ) : ℚ := r.U t - r.L t

/-- The total cost for leaving at checkpoint `t`. -/
def B (r : Run) (t : ℕ) : ℚ := r.U t + r.C t

/-- What a run must satisfy: nothing paid at the start, charges never fall, the gap never grows,
plans never get worse, and every floor lies below every plan. -/
structure Sound (r : Run) : Prop where
  start_free : r.C 0 = 0
  charges_add : Monotone r.C
  gap_shrinks : Antitone r.G
  plan_improves : Antitone r.U
  floor_below : ∀ s t, r.L s ≤ r.U t

theorem Sound.C_nonneg {r : Run} (h : r.Sound) (t : ℕ) : 0 ≤ r.C t := by
  have := h.charges_add (Nat.zero_le t); rw [h.start_free] at this; exact this

theorem Sound.G_nonneg {r : Run} (h : r.Sound) (t : ℕ) : 0 ≤ r.G t := by
  have := h.floor_below t t; unfold G; linarith

end Run

open Run

/-- The checkpoints where the rule may stop: the last one, or one where the next total charge
reaches the gap. -/
def PrepayTrigger (r : Run) (t : ℕ) : Prop := t = r.n ∨ r.G t ≤ r.C (t + 1)

instance (r : Run) : DecidablePred (PrepayTrigger r) := fun _ => by
  unfold PrepayTrigger; infer_instance

/-- The prepayment rule: the first checkpoint `t` with `C (t + 1) ≥ G t`, or the last. -/
def prepayStop (r : Run) : ℕ := Nat.find (⟨r.n, Or.inl rfl⟩ : ∃ t, PrepayTrigger r t)

theorem prepayStop_le (r : Run) : prepayStop r ≤ r.n :=
  Nat.find_min' _ (Or.inl rfl)

/-- Before the stop, the next charge stays below the gap. -/
theorem prepay_before {r : Run} {s : ℕ} (hs : s < prepayStop r) : r.C (s + 1) < r.G s := by
  have h := Nat.find_min (⟨r.n, Or.inl rfl⟩ : ∃ t, PrepayTrigger r t) hs
  unfold PrepayTrigger at h; simp only [not_or, not_le] at h; exact h.2

theorem prepay_trigger (r : Run) : PrepayTrigger r (prepayStop r) :=
  Nat.find_spec (⟨r.n, Or.inl rfl⟩ : ∃ t, PrepayTrigger r t)

/-- At the stop, the paid compute is at most every earlier gap. -/
theorem prepay_C_le_earlier_G {r : Run} (h : r.Sound) {s : ℕ} (hs : s < prepayStop r) :
    r.C (prepayStop r) ≤ r.G s := by
  obtain ⟨k, hk⟩ : ∃ k, prepayStop r = k + 1 := ⟨prepayStop r - 1, by omega⟩
  have h1 := prepay_before (show k < prepayStop r by omega)
  rw [← hk] at h1
  have h2 := h.gap_shrinks (show s ≤ k by omega)
  linarith

/-- At the stop, the gap is at most every later charge. -/
theorem prepay_G_le_later_C {r : Run} (h : r.Sound) {s : ℕ} (hs : prepayStop r < s)
    (hsn : s ≤ r.n) : r.G (prepayStop r) ≤ r.C s := by
  rcases prepay_trigger r with he | ht
  · omega
  · exact ht.trans (h.charges_add (show prepayStop r + 1 ≤ s by omega))

/-- The rule keeps `max (C t) (G t)` at its least over the run's checkpoints. -/
theorem prepay_min_max {r : Run} (h : r.Sound) {s : ℕ} (hsn : s ≤ r.n) :
    max (r.C (prepayStop r)) (r.G (prepayStop r)) ≤ max (r.C s) (r.G s) := by
  rcases lt_trichotomy s (prepayStop r) with hs | hs | hs
  · exact le_max_of_le_right (max_le (prepay_C_le_earlier_G h hs) (h.gap_shrinks hs.le))
  · rw [hs]
  · exact le_max_of_le_left (max_le (h.charges_add hs.le) (prepay_G_le_later_C h hs hsn))

/-- Paid compute plus open gap at the stop is at most twice that sum at any checkpoint. -/
theorem prepay_two_approx {r : Run} (h : r.Sound) {s : ℕ} (hsn : s ≤ r.n) :
    r.C (prepayStop r) + r.G (prepayStop r) ≤ 2 * (r.C s + r.G s) := by
  have hm := prepay_min_max h hsn
  have h1 : r.C (prepayStop r) + r.G (prepayStop r) ≤
      2 * max (r.C (prepayStop r)) (r.G (prepayStop r)) := by
    linarith [le_max_left (r.C (prepayStop r)) (r.G (prepayStop r)),
      le_max_right (r.C (prepayStop r)) (r.G (prepayStop r))]
  have h2 : max (r.C s) (r.G s) ≤ r.C s + r.G s :=
    max_le (by linarith [h.G_nonneg s]) (by linarith [h.C_nonneg s])
  linarith

/-- The stop's total cost exceeds the total cost at any checkpoint by at most the larger of its paid
compute and its open gap. -/
theorem prepay_total_cost_le_max {r : Run} (h : r.Sound) (s : ℕ) :
    r.B (prepayStop r) - r.B s ≤ max (r.C (prepayStop r)) (r.G (prepayStop r)) := by
  unfold B
  rcases le_total s (prepayStop r) with hs | hs
  · have hU := h.plan_improves hs
    have hC := h.C_nonneg s
    exact le_max_of_le_left (by linarith)
  · have hU := h.floor_below (prepayStop r) s
    have hC := h.charges_add hs
    exact le_max_of_le_right (by unfold G; linarith)

/-- The stop's total cost exceeds the best total cost by at most the best sum of paid compute and
open gap: for every pair of checkpoints `s`, `s'`, `B t − B s ≤ C s' + G s'`. -/
theorem prepay_total_cost_le {r : Run} (h : r.Sound) (s : ℕ) {s' : ℕ} (hs'n : s' ≤ r.n) :
    r.B (prepayStop r) - r.B s ≤ r.C s' + r.G s' := by
  have h1 := prepay_total_cost_le_max h s
  have h2 := prepay_min_max h hs'n
  have h3 : max (r.C s') (r.G s') ≤ r.C s' + r.G s' :=
    max_le (by linarith [h.G_nonneg s']) (by linarith [h.C_nonneg s'])
  linarith

/-- With floors that are not negative, the stop's total cost is at most twice the total cost at any
checkpoint. -/
theorem prepay_total_cost_two {r : Run} (h : r.Sound) (hL : ∀ t, 0 ≤ r.L t) {s : ℕ}
    (hsn : s ≤ r.n) :
    r.B (prepayStop r) ≤ 2 * r.B s := by
  unfold B
  have hCs := h.C_nonneg s
  have hUs : 0 ≤ r.U s := (hL s).trans (h.floor_below s s)
  rcases lt_trichotomy s (prepayStop r) with hs | hs | hs
  · have h1 := prepay_C_le_earlier_G h hs
    have h2 := h.plan_improves hs.le
    have h3 : r.G s ≤ r.U s := by unfold G; linarith [hL s]
    linarith
  · rw [← hs]; linarith
  · have h1 := prepay_G_le_later_C h hs hsn
    have h2 := h.charges_add hs.le
    have h3 := h.floor_below (prepayStop r) s
    unfold G at h1
    linarith

/-! ## The crossing rule with a share `θ` of the gap -/

/-- The checkpoints where the crossing rule with share `θ` may stop: the last one, or one where
the next total charge reaches the share `θ` of the gap. `θ = 1` is the prepayment rule. -/
def CrossTrigger (r : Run) (θ : ℚ) (t : ℕ) : Prop := t = r.n ∨ θ * r.G t ≤ r.C (t + 1)

instance (r : Run) (θ : ℚ) : DecidablePred (CrossTrigger r θ) := fun _ => by
  unfold CrossTrigger; infer_instance

/-- The crossing rule: the first checkpoint `t` with `C (t + 1) ≥ θ · G t`, or the last. -/
def crossStop (r : Run) (θ : ℚ) : ℕ := Nat.find (⟨r.n, Or.inl rfl⟩ : ∃ t, CrossTrigger r θ t)

theorem crossStop_le (r : Run) (θ : ℚ) : crossStop r θ ≤ r.n :=
  Nat.find_min' _ (Or.inl rfl)

/-- With `θ = 1` the crossing rule is the prepayment rule. -/
theorem crossStop_one (r : Run) : crossStop r 1 = prepayStop r := by
  unfold crossStop prepayStop CrossTrigger PrepayTrigger
  simp only [one_mul]

theorem cross_before {r : Run} {θ : ℚ} {s : ℕ} (hs : s < crossStop r θ) :
    r.C (s + 1) < θ * r.G s := by
  have h := Nat.find_min (⟨r.n, Or.inl rfl⟩ : ∃ t, CrossTrigger r θ t) hs
  unfold CrossTrigger at h; simp only [not_or, not_le] at h; exact h.2

theorem cross_trigger (r : Run) (θ : ℚ) : CrossTrigger r θ (crossStop r θ) :=
  Nat.find_spec (⟨r.n, Or.inl rfl⟩ : ∃ t, CrossTrigger r θ t)

/-- At the stop, the paid compute is at most the share `θ` of every earlier gap. -/
theorem cross_C_le_earlier_G {r : Run} (h : r.Sound) {θ : ℚ} (hθ : 0 ≤ θ) {s : ℕ}
    (hs : s < crossStop r θ) : r.C (crossStop r θ) ≤ θ * r.G s := by
  obtain ⟨k, hk⟩ : ∃ k, crossStop r θ = k + 1 := ⟨crossStop r θ - 1, by omega⟩
  have h1 := cross_before (show k < crossStop r θ by omega)
  rw [← hk] at h1
  have h2 := mul_le_mul_of_nonneg_left (h.gap_shrinks (show s ≤ k by omega)) hθ
  linarith

/-- At the stop, the share `θ` of the gap is at most every later charge. -/
theorem cross_G_le_later_C {r : Run} (h : r.Sound) {θ : ℚ} {s : ℕ} (hs : crossStop r θ < s)
    (hsn : s ≤ r.n) : θ * r.G (crossStop r θ) ≤ r.C s := by
  rcases cross_trigger r θ with he | ht
  · have := crossStop_le r θ; omega
  · exact ht.trans (h.charges_add (show crossStop r θ + 1 ≤ s by omega))

/-- Paid compute plus open gap at the stop of the crossing rule is at most
`max (1 + θ) (1 + 1/θ)` times that sum at any checkpoint. -/
theorem cross_ratio {r : Run} (h : r.Sound) {θ : ℚ} (hθ : 0 < θ) {s : ℕ} (hsn : s ≤ r.n) :
    r.C (crossStop r θ) + r.G (crossStop r θ) ≤
      max (1 + θ) (1 + 1 / θ) * (r.C s + r.G s) := by
  have hCs := h.C_nonneg s
  have hGs := h.G_nonneg s
  have hsum : 0 ≤ r.C s + r.G s := by linarith
  rcases lt_trichotomy s (crossStop r θ) with hs | hs | hs
  · have h1 := cross_C_le_earlier_G h hθ.le hs
    have h2 := h.gap_shrinks hs.le
    have h3 : (1 + θ) * (r.C s + r.G s) ≤ max (1 + θ) (1 + 1 / θ) * (r.C s + r.G s) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hsum
    nlinarith
  · rw [← hs]
    have h1 : (1 : ℚ) ≤ max (1 + θ) (1 + 1 / θ) := le_max_of_le_left (by linarith)
    have hC := h.C_nonneg (crossStop r θ)
    have hG := h.G_nonneg (crossStop r θ)
    nlinarith
  · have h1 := cross_G_le_later_C h hs hsn
    have h2 := h.charges_add hs.le
    have h3 : r.G (crossStop r θ) ≤ r.C s / θ := by rw [le_div_iff₀ hθ]; linarith
    have h4 : (1 + 1 / θ) * (r.C s + r.G s) ≤ max (1 + θ) (1 + 1 / θ) * (r.C s + r.G s) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hsum
    have h5 : r.C s / θ = 1 / θ * r.C s := by ring
    have h6 : 0 ≤ 1 / θ := by positivity
    have h7 : (1 + 1 / θ) * r.C s ≤ (1 + 1 / θ) * (r.C s + r.G s) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h8 : r.G (crossStop r θ) ≤ 1 / θ * r.C s := h5 ▸ h3
    have h9 : (1 + 1 / θ) * r.C s = r.C s + 1 / θ * r.C s := by ring
    linarith

/-- With `θ = 1/2` (stop when the next total charge reaches half the gap) the factor is 3. -/
theorem cross_half_ratio {r : Run} (h : r.Sound) {s : ℕ} (hsn : s ≤ r.n) :
    r.C (crossStop r (1 / 2)) + r.G (crossStop r (1 / 2)) ≤ 3 * (r.C s + r.G s) := by
  have := cross_ratio h (show (0 : ℚ) < 1 / 2 by norm_num) hsn
  have hm : max (1 + (1 : ℚ) / 2) (1 + 1 / (1 / 2)) = 3 := by norm_num
  rwa [hm] at this

/-- The factor `max (1 + θ) (1 + 1/θ)` is at least 2, and equals 2 only at `θ = 1`: among the
crossing rules, the prepayment rule has the smallest worst case. -/
theorem cross_factor_ge_two {θ : ℚ} (hθ : 0 < θ) :
    2 ≤ max (1 + θ) (1 + 1 / θ) ∧ (max (1 + θ) (1 + 1 / θ) = 2 → θ = 1) := by
  constructor
  · rcases le_total 1 θ with h | h
    · exact le_max_of_le_left (by linarith)
    · have h1 : 1 ≤ 1 / θ := by rw [le_div_iff₀ hθ]; linarith
      exact le_max_of_le_right (by linarith)
  · intro h2
    have ha : 1 + θ ≤ 2 := h2 ▸ le_max_left _ _
    have hb : 1 + 1 / θ ≤ 2 := h2 ▸ le_max_right _ _
    have hb' : 1 ≤ θ := by
      have : 1 / θ ≤ 1 := by linarith
      rw [div_le_iff₀ hθ] at this
      linarith
    linarith

/-- The run that meets the factor 3 for `θ = 1/2`: charges `0, 1, 1`, gaps `3, 2, 0`. The rule
stops at checkpoint 1 with compute plus gap 3; checkpoint 2 has 1. -/
def crossTightRun : Run where
  n := 2
  U := fun t => if t = 0 then 3 else if t = 1 then 2 else 0
  L := fun _ => 0
  C := fun t => if t = 0 then 0 else 1

theorem crossTightRun_sound : crossTightRun.Sound where
  start_free := by simp [crossTightRun]
  charges_add := by
    intro a b hab
    simp only [crossTightRun]
    split_ifs <;> first | (exfalso; omega) | norm_num
  gap_shrinks := by
    intro a b hab
    simp only [G, crossTightRun]
    split_ifs <;> first | (exfalso; omega) | norm_num
  plan_improves := by
    intro a b hab
    simp only [crossTightRun]
    split_ifs <;> first | (exfalso; omega) | norm_num
  floor_below := by
    intro s t
    simp only [crossTightRun]
    split_ifs <;> norm_num

theorem crossTightRun_tight :
    crossStop crossTightRun (1 / 2) = 1 ∧
      crossTightRun.C 1 + crossTightRun.G 1 = 3 * (crossTightRun.C 2 + crossTightRun.G 2) := by
  refine ⟨?_, by simp [G, crossTightRun]; norm_num⟩
  have h1 : CrossTrigger crossTightRun (1 / 2) 1 := by
    right; simp [G, crossTightRun]
  have h0 : ¬ CrossTrigger crossTightRun (1 / 2) 0 := by
    simp [CrossTrigger, G, crossTightRun]; norm_num
  have hle : crossStop crossTightRun (1 / 2) ≤ 1 := Nat.find_min' _ h1
  have hne : crossStop crossTightRun (1 / 2) ≠ 0 := by
    intro hz
    have := cross_trigger crossTightRun (1 / 2)
    rw [hz] at this
    exact h0 this
  omega

/-- The run that meets the factor 2 of the prepayment rule: charges `0, 1, 1`, gaps `2, 1, 0`.
The rule stops at checkpoint 1 with compute plus gap 2; checkpoint 2 has 1. -/
def prepayTightRun : Run where
  n := 2
  U := fun t => if t = 0 then 2 else if t = 1 then 1 else 0
  L := fun _ => 0
  C := fun t => if t = 0 then 0 else 1

theorem prepayTightRun_sound : prepayTightRun.Sound where
  start_free := by simp [prepayTightRun]
  charges_add := by
    intro a b hab
    simp only [prepayTightRun]
    split_ifs <;> first | (exfalso; omega) | norm_num
  gap_shrinks := by
    intro a b hab
    simp only [G, prepayTightRun]
    split_ifs <;> first | (exfalso; omega) | norm_num
  plan_improves := by
    intro a b hab
    simp only [prepayTightRun]
    split_ifs <;> first | (exfalso; omega) | norm_num
  floor_below := by
    intro s t
    simp only [prepayTightRun]
    split_ifs <;> norm_num

/-- The factor 2 of `prepay_two_approx` is met: on `prepayTightRun` the rule stops at
checkpoint 1, where compute plus gap is twice that sum at checkpoint 2. -/
theorem prepayTightRun_tight :
    prepayStop prepayTightRun = 1 ∧
      prepayTightRun.C 1 + prepayTightRun.G 1 =
        2 * (prepayTightRun.C 2 + prepayTightRun.G 2) := by
  refine ⟨?_, by simp [G, prepayTightRun]; norm_num⟩
  have h1 : PrepayTrigger prepayTightRun 1 := by
    right; simp [G, prepayTightRun]
  have h0 : ¬ PrepayTrigger prepayTightRun 0 := by
    simp [PrepayTrigger, G, prepayTightRun]
  have hle : prepayStop prepayTightRun ≤ 1 := Nat.find_min' _ h1
  have hne : prepayStop prepayTightRun ≠ 0 := by
    intro hz
    have := prepay_trigger prepayTightRun
    rw [hz] at this
    exact h0 this
  omega

end AlgoDesign.Approx.Stopping
