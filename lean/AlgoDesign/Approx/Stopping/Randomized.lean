/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# The randomized clock: `e / (e − 1)` instead of 2

Watch the sum `C + G` of paid compute and open gap. A **record** is a checkpoint where that sum
reaches a new low; the best possible stop `M*` is the last record's sum. At each record with gap
`g > 0`, draw a fresh clock `x` on `[0, g]` with distribution function
`(e^(x/g) − 1) / (e − 1)` (`clockCdf`) and density `e^(x/g) / (g (e − 1))` (`clockDensity`); stop
after spending `x` more unless a new record comes first.

The run is fixed in advance and the clocks are independent, so the rule's expected cost can be
written record by record (`expectedCost`). The segment from a record with gap `g` to the next
record, `d` compute away (`d ≤ g`; the last record takes `d = g`), is the list entry `(g, d)`:

* if the clock rings at `x < d`, the rule pays `x` and leaves with a gap of at most `g`;
* otherwise it pays the whole `d` and starts again at the next record.

Each segment then costs at most `e / (e − 1) · d` in expectation, whatever the gap
(`segment_identity`), and the whole run at most `e / (e − 1)` times the sum of the segment
lengths, which is `M*` (`randomized_ratio`). The deterministic rule's factor is 2
(`Prepay.lean`).

Sources. The clock and `segment_identity` are Karlin, Manasse, McGeoch and Owicki, *Competitive
randomized algorithms for nonuniform problems*, Algorithmica 11 (1994), Theorem 1 (the spin-block
problem; blocking cost `g`). The restart at each record and the induction over segments in
`randomized_ratio` follow Chawla, Gergatsouli, Teng, Tzamos and Zhang, *Pandora's Box with
Correlations* (arXiv 1911.01632, 2020), Lemma 3.1, Algorithm 4 and its proof in Appendix A: their
buy cost `a_t` at time `t` is the gap here, and a record is a new low of `t − 1 + a_t`. That no
randomized rule does better than `e / (e − 1)` is proved in `SkiRental.lean`. The cost after the
clock rings is bounded by the gap at the last record, an upper bound on the true cost.
-/

@[expose] public section

namespace AlgoDesign.Approx.Stopping

open Real intervalIntegral MeasureTheory

/-- The clock's distribution function at a record with gap `g`. -/
noncomputable def clockCdf (g x : ℝ) : ℝ := (exp (x / g) - 1) / (exp 1 - 1)

/-- The clock's density at a record with gap `g`. -/
noncomputable def clockDensity (g x : ℝ) : ℝ := exp (x / g) / (g * (exp 1 - 1))

theorem exp_one_sub_one_pos : 0 < exp 1 - 1 := by
  have := add_one_le_exp (1 : ℝ)
  linarith

/-- The clock rings in `[0, g]`: its distribution function is the integral of its density, and
reaches 1 at `g`. -/
theorem clockCdf_eq_integral {g : ℝ} (hg : 0 < g) (d : ℝ) :
    ∫ x in (0 : ℝ)..d, clockDensity g x = clockCdf g d := by
  have he := exp_one_sub_one_pos
  have hderiv : ∀ x ∈ Set.uIcc 0 d,
      HasDerivAt (fun x => clockCdf g x) (clockDensity g x) x := by
    intro x _
    have h1 : HasDerivAt (fun x => exp (x / g)) (exp (x / g) * (1 / g)) x :=
      ((hasDerivAt_id' x).div_const g).exp
    have h2 := (h1.sub_const 1).div_const (exp 1 - 1)
    refine h2.congr_deriv ?_
    unfold clockDensity; field_simp
  rw [integral_eq_sub_of_hasDerivAt hderiv]
  · simp [clockCdf]
  · apply Continuous.intervalIntegrable
    unfold clockDensity; fun_prop

theorem clockCdf_self {g : ℝ} (hg : 0 < g) : clockCdf g g = 1 := by
  have := exp_one_sub_one_pos
  simp [clockCdf, div_self hg.ne', div_self this.ne']

/-- One segment, `d` compute long, from a record with gap `g`: the expected cost when the clock
rings first plus the full length when it does not equals `e / (e − 1) · d`. -/
theorem segment_identity {g : ℝ} (hg : 0 < g) (d : ℝ) :
    (∫ x in (0 : ℝ)..d, (x + g) * clockDensity g x) + (1 - clockCdf g d) * d =
      exp 1 / (exp 1 - 1) * d := by
  have he := exp_one_sub_one_pos
  have hderiv : ∀ x ∈ Set.uIcc 0 d,
      HasDerivAt (fun x => x * exp (x / g) / (exp 1 - 1)) ((x + g) * clockDensity g x) x := by
    intro x _
    have h1 : HasDerivAt (fun x => exp (x / g)) (exp (x / g) * (1 / g)) x :=
      ((hasDerivAt_id' x).div_const g).exp
    have h2 := ((hasDerivAt_id' x).mul h1).div_const (exp 1 - 1)
    refine h2.congr_deriv ?_
    unfold clockDensity; field_simp; ring
  rw [integral_eq_sub_of_hasDerivAt hderiv]
  · simp only [zero_mul, zero_div, sub_zero, clockCdf]
    field_simp; ring
  · apply Continuous.intervalIntegrable
    unfold clockDensity; fun_prop

/-- The rule's expected cost on a run given as its segments `(g, d)`, one per record, conditioning
on each record's clock in turn. -/
noncomputable def expectedCost : List (ℝ × ℝ) → ℝ
  | [] => 0
  | (g, d) :: rest =>
      (∫ x in (0 : ℝ)..d, (x + g) * clockDensity g x) + (1 - clockCdf g d) * (d + expectedCost rest)

/-- A segment list is sound when every gap is positive and every segment is no longer than its
gap. -/
def SegmentsSound (segs : List (ℝ × ℝ)) : Prop := ∀ p ∈ segs, 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1

theorem clockCdf_mem {g d : ℝ} (hg : 0 < g) (hd : 0 ≤ d) (hdg : d ≤ g) :
    0 ≤ clockCdf g d ∧ clockCdf g d ≤ 1 := by
  have he := exp_one_sub_one_pos
  unfold clockCdf
  constructor
  · apply div_nonneg _ he.le
    have := one_le_exp (div_nonneg hd hg.le); linarith
  · rw [div_le_one he]
    have : exp (d / g) ≤ exp 1 := exp_le_exp.mpr (by rw [div_le_one hg]; exact hdg)
    linarith

theorem segment_nonneg {g d : ℝ} (hg : 0 < g) (hd : 0 ≤ d) :
    0 ≤ ∫ x in (0 : ℝ)..d, (x + g) * clockDensity g x := by
  have he := exp_one_sub_one_pos
  apply intervalIntegral.integral_nonneg hd
  intro x hx
  have : 0 ≤ x := hx.1
  unfold clockDensity
  positivity

theorem expectedCost_nonneg {segs : List (ℝ × ℝ)} (h : SegmentsSound segs) :
    0 ≤ expectedCost segs := by
  induction segs with
  | nil => simp [expectedCost]
  | cons p rest ih =>
    obtain ⟨g, d⟩ := p
    obtain ⟨hg, hd, hdg⟩ := h (g, d) (List.mem_cons_self ..)
    have ihr := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hc := clockCdf_mem hg hd hdg
    have hs := segment_nonneg hg hd
    simp only [expectedCost]
    have : 0 ≤ (1 - clockCdf g d) * (d + expectedCost rest) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

/-- The randomized clock's expected cost is at most `e / (e − 1)` times the sum of the segment
lengths, the best stop `M*`. -/
theorem randomized_ratio {segs : List (ℝ × ℝ)} (h : SegmentsSound segs) :
    expectedCost segs ≤ exp 1 / (exp 1 - 1) * (segs.map Prod.snd).sum := by
  induction segs with
  | nil => simp [expectedCost]
  | cons p rest ih =>
    obtain ⟨g, d⟩ := p
    obtain ⟨hg, hd, hdg⟩ := h (g, d) (List.mem_cons_self ..)
    have hrest : SegmentsSound rest := fun q hq => h q (List.mem_cons_of_mem _ hq)
    have ihr := ih hrest
    have hnn := expectedCost_nonneg hrest
    have hc := clockCdf_mem hg hd hdg
    have hid := segment_identity hg d
    simp only [expectedCost, List.map_cons, List.sum_cons]
    -- The continuation is reached with probability at most 1.
    have : (1 - clockCdf g d) * expectedCost rest ≤ expectedCost rest := by
      nlinarith
    nlinarith

end AlgoDesign.Approx.Stopping
