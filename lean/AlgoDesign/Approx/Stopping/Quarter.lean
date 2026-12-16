/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# A booking made in advance: one quarter of the gap

You must book one uninterrupted amount `x` of computing before seeing any progress. Booking `s`
saves `F s` on the plan, with `F 0 = 0`; the saving never falls, never exceeds the gap `G`, and has
diminishing returns (`F` is concave). Booking `s` nets `F s − s`, and the regret of booking `x` is
what the best booking in hindsight nets more.

The minimax booking follows Perakis and Roels, *Regret in the newsvendor model with partial
information*, Operations Research 56 (2008), §4, Theorem 2 (the mean of demand known), and the
proof of Theorem 2 in its electronic companion. Their order `y` at cost ratio `β` is the booking
`x = β y`, their mean `µ` is the gap `G`, and their expected sales are the saving curve. As in their
proof:

* a booking `x` regrets at most `x` against smaller bookings and at most `(√G − √x)²` against
  larger ones (`regret_le_worst`, their cases (b) and (a.1));
* the flat curve and the ramp to `G` at `√(G x)` attain the two (`flat_attains`, `ramp_attains`);
* `max x (√G − √x)²` is least at `x = G / 4`, where it is `G / 4` (`quarter_minimizes`; their
  "minimum is attained at `y* = µ / (4β)`").

So booking `G / 4` loses at most `G / 4` (`quarter_regret`), and every other booking loses more on
the flat curve or on a ramp (`quarter_optimal`). Their curves come from a demand law; the bound for
every concave curve uses concavity once more (`chord_from_zero`).

The rule is for a booking that cannot be looked at. Applied again after the first quarter it books
another quarter of the new gap, and on a run that saves nothing it books `G / 4` every round
without end. What the first quarter showed already settles the matter under the same assumption,
by concavity: after a booking `x > 0` that saved nothing, the curve saves nothing at any larger
booking (`flat_forces_flat`), and continuing from `x` to `s` nets at most
`(s − x) · (F x / x − 1)` (`continue_bound`). These two have no source in the literature; the
consistent rule is the myopic rule of `LastSaving.lean`.
-/

@[expose] public section

namespace AlgoDesign.Approx.Stopping

open Set Real

/-- A saving curve: concave with diminishing returns, not falling, starting at 0, at most `G`. -/
structure SavingCurve (F : ℝ → ℝ) (G : ℝ) : Prop where
  concave : ConcaveOn ℝ (Ici 0) F
  grows : MonotoneOn F (Ici 0)
  start : F 0 = 0
  le_gap : ∀ s, 0 ≤ s → F s ≤ G

/-- Concavity and `F 0 = 0`: for `0 ≤ x ≤ s`, `F x` is at least the share `x / s` of `F s`. -/
theorem chord_from_zero {F : ℝ → ℝ} (hF : ConcaveOn ℝ (Ici 0) F) (h0 : F 0 = 0) {x s : ℝ}
    (hx : 0 ≤ x) (hxs : x ≤ s) (hs : 0 < s) : x / s * F s ≤ F x := by
  have h := hF.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs.le)
    (show 0 ≤ 1 - x / s by rw [sub_nonneg, div_le_one hs]; exact hxs)
    (div_nonneg hx hs.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, h0] at h
  rwa [div_mul_cancel₀ x hs.ne'] at h

/-- The worst regret of booking `x` (Perakis and Roels, proof of Theorem 2): `x` against smaller
bookings, `(√G − √x)²` against larger ones. -/
noncomputable def worstRegret (G x : ℝ) : ℝ := max x ((√G - √x) ^ 2)

/-- Perakis and Roels, proof of Theorem 2, cases (b) and (a.1): booking `x` regrets at most
`worstRegret G x` against any booking `s`. -/
theorem regret_le_worst {F : ℝ → ℝ} {G x s : ℝ} (hF : SavingCurve F G) (hG : 0 ≤ G)
    (hx : 0 ≤ x) (hs : 0 ≤ s) : (F s - s) - (F x - x) ≤ worstRegret G x := by
  unfold worstRegret
  rcases le_or_gt s x with h | h
  · -- A smaller booking saves no more and costs `x − s` less.
    have := hF.grows (mem_Ici.mpr hs) (mem_Ici.mpr hx) h
    exact le_max_of_le_left (by linarith)
  · -- A larger booking `s`: by concavity it saves at most `(1 − x / s) G` more, and
    -- `G (1 − x / s) − (s − x) ≤ (√G − √x)²` since `G x / s + s ≥ 2 √(G x)`.
    refine le_max_of_le_right ?_
    have hspos : 0 < s := lt_of_le_of_lt hx h
    have hc := chord_from_zero hF.concave hF.start hx h.le hspos
    have hFs := hF.le_gap s hs
    have hw : 0 ≤ 1 - x / s := by rw [sub_nonneg, div_le_one hspos]; exact h.le
    have h1 : F s - F x ≤ (1 - x / s) * G := by nlinarith
    have hG2 : √G ^ 2 = G := sq_sqrt hG
    have hx2 : √x ^ 2 = x := sq_sqrt hx
    have hamgm : 2 * (√G * √x) ≤ G * x / s + s := by
      rw [div_add' _ _ _ hspos.ne', le_div_iff₀ hspos]
      nlinarith [sq_nonneg (√G * √x - s)]
    have : (1 - x / s) * G - (s - x) = G - G * x / s - s + x := by ring
    nlinarith

/-- The flat curve saves nothing; against booking nothing, booking `x` regrets `x`. -/
theorem flat_attains {G : ℝ} (hG : 0 ≤ G) (x : ℝ) :
    SavingCurve (fun _ => 0) G ∧ ((0 : ℝ) - 0) - (0 - x) = x :=
  ⟨⟨concaveOn_const 0 (convex_Ici 0), fun _ _ _ _ _ => le_rfl, rfl, fun _ _ => hG⟩, by ring⟩

/-- The ramp that reaches the gap `G` at booking `r > 0`, then stays flat (the curve of Perakis and
Roels's two-point demand). -/
noncomputable def ramp (G r : ℝ) (s : ℝ) : ℝ := G * min (s / r) 1

theorem ramp_saving {G r : ℝ} (hG : 0 ≤ G) (hr : 0 < r) : SavingCurve (ramp G r) G := by
  refine ⟨⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩, fun x _ y _ hxy => ?_, ?_, ?_⟩
  · simp only [ramp, smul_eq_mul]
    have hmin : a * min (x / r) 1 + b * min (y / r) 1 ≤ min ((a * x + b * y) / r) 1 := by
      refine le_min ?_ ?_
      · rw [add_div, mul_div_assoc, mul_div_assoc]
        nlinarith [min_le_left (x / r) 1, min_le_left (y / r) 1]
      · nlinarith [min_le_right (x / r) 1, min_le_right (y / r) 1]
    nlinarith
  · exact mul_le_mul_of_nonneg_left (min_le_min (div_le_div_of_nonneg_right hxy hr.le) le_rfl) hG
  · simp [ramp]
  · intro s _
    have : min (s / r) 1 ≤ 1 := min_le_right _ _
    unfold ramp; nlinarith

/-- Perakis and Roels, proof of Theorem 2: for `0 < x ≤ G`, the ramp that reaches `G` at
`√(G x)` makes booking `x` regret exactly `(√G − √x)²` against booking `√(G x)`. -/
theorem ramp_attains {G x : ℝ} (hx : 0 < x) (hxG : x ≤ G) :
    (ramp G (√G * √x) (√G * √x) - √G * √x) - (ramp G (√G * √x) x - x) = (√G - √x) ^ 2 := by
  have hG : 0 < G := lt_of_lt_of_le hx hxG
  have hsG := sqrt_pos.mpr hG
  have hsx := sqrt_pos.mpr hx
  have hr : 0 < √G * √x := mul_pos hsG hsx
  have hG2 : √G ^ 2 = G := sq_sqrt hG.le
  have hx2 : √x ^ 2 = x := sq_sqrt hx.le
  have hle : x / (√G * √x) ≤ 1 := by
    rw [div_le_one hr]; nlinarith [sqrt_le_sqrt hxG]
  simp only [ramp, div_self hr.ne', min_self, min_eq_left hle]
  field_simp
  nlinarith

/-- Perakis and Roels, end of the proof of Theorem 2: the worst regret is least at `x = G / 4`,
where it is `G / 4`. -/
theorem quarter_minimizes {G : ℝ} (hG : 0 ≤ G) :
    worstRegret G (G / 4) = G / 4 ∧ ∀ x, 0 ≤ x → G / 4 ≤ worstRegret G x := by
  have hq : √(G / 4) = √G / 2 := by
    rw [show G / 4 = (√G / 2) ^ 2 by rw [div_pow, sq_sqrt hG]; norm_num]
    exact sqrt_sq (by positivity)
  have hG2 : √G ^ 2 = G := sq_sqrt hG
  refine ⟨?_, fun x hx => ?_⟩
  · unfold worstRegret
    rw [hq, show (√G - √G / 2) ^ 2 = G / 4 by nlinarith, max_self]
  · unfold worstRegret
    rcases le_or_gt (G / 4) x with h | h
    · exact le_max_of_le_left h
    · refine le_max_of_le_right ?_
      have hlt : √x < √G / 2 := by rw [← hq]; exact sqrt_lt_sqrt hx h
      nlinarith [sqrt_nonneg x, sqrt_nonneg G]

/-- Booking `G / 4` nets at most `G / 4` less than any other booking. -/
theorem quarter_regret {F : ℝ → ℝ} {G : ℝ} (hF : SavingCurve F G) (hG : 0 ≤ G) {s : ℝ}
    (hs : 0 ≤ s) : (F s - s) - (F (G / 4) - G / 4) ≤ G / 4 := by
  have h := regret_le_worst (x := G / 4) hF hG (by linarith) hs
  rwa [(quarter_minimizes hG).1] at h

/-- Every booking `x` other than `G / 4` loses more than `G / 4` on the flat curve or on a
ramp. -/
theorem quarter_optimal {G x : ℝ} (hG : 0 < G) (hne : x ≠ G / 4) :
    ∃ F : ℝ → ℝ, SavingCurve F G ∧ ∃ s, 0 ≤ s ∧ G / 4 < (F s - s) - (F x - x) := by
  rcases lt_or_gt_of_ne hne with h | h
  · -- The ramp that reaches `G` at `G / 2`: booking `x < G / 4` regrets `G / 2 − x`.
    refine ⟨ramp G (G / 2), ramp_saving hG.le (by linarith), G / 2, by linarith, ?_⟩
    have hle : x / (G / 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    simp only [ramp, div_self (show G / 2 ≠ 0 by linarith), min_self, min_eq_left hle]
    field_simp
    linarith
  · exact ⟨fun _ => 0, (flat_attains hG.le x).1, 0, le_rfl, by linarith⟩

/-- After a booking `x > 0` that saved nothing, a saving curve saves nothing at any larger
booking. -/
theorem flat_forces_flat {F : ℝ → ℝ} {G : ℝ} (hF : SavingCurve F G) {x : ℝ} (hx : 0 < x)
    (hFx : F x = 0) {s : ℝ} (hs : x ≤ s) : F s = 0 := by
  have hspos : 0 < s := lt_of_lt_of_le hx hs
  have hc := chord_from_zero hF.concave hF.start hx.le hs hspos
  have hge : F 0 ≤ F s := hF.grows (mem_Ici.mpr le_rfl) (mem_Ici.mpr hspos.le) hspos.le
  rw [hF.start] at hge
  rw [hFx] at hc
  have : 0 < x / s := div_pos hx hspos
  nlinarith

/-- Continuing from a booking `x > 0` to `s ≥ x` nets at most `(s − x) · (F x / x − 1)`. -/
theorem continue_bound {F : ℝ → ℝ} {G : ℝ} (hF : SavingCurve F G) {x : ℝ} (hx : 0 < x)
    {s : ℝ} (hs : x ≤ s) : (F s - s) - (F x - x) ≤ (s - x) * (F x / x - 1) := by
  have hspos : 0 < s := lt_of_lt_of_le hx hs
  have hc := chord_from_zero hF.concave hF.start hx.le hs hspos
  have h1 : F s ≤ s / x * F x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hx]
    rw [div_mul_eq_mul_div, div_le_iff₀ hspos] at hc
    linarith
  have h2 : s / x * F x - F x = (s - x) * (F x / x) := by field_simp
  nlinarith

end AlgoDesign.Approx.Stopping
