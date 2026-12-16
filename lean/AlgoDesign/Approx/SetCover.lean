/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.Approx.SetCover.Spec
public import AlgoDesign.Approx.SetCover.Decide
public import AlgoDesign.Approx.SetCover.Basic
public import AlgoDesign.Approx.SetCover.Greedy
public import AlgoDesign.Approx.SetCover.Bound

/-! Greedy set cover with dual fitting. The contract is in `SetCover/Spec.lean`; the charging bound
and the replay of the chosen sets in `SetCover/Basic.lean`; the start and the step, that the start
is valid and every step keeps it valid, and that the run covers every element, in
`SetCover/Greedy.lean`; the bound H(d) on a valid state that covers every element in
`SetCover/Bound.lean`. -/

@[expose] public section

namespace AlgoDesign.Approx.SetCover

open Finset

/-- The library's procedure: the start and the step of `SetCover/Greedy.lean`. -/
def ops : Ops := ⟨start, step, Valid, start_valid, step_keeps, start_stores, step_stores⟩

/-- When the method answers, the answer is a valid state that covers every element. -/
lemma solve_ok {I : Instance} {s : State} (h : ops.solve I = .ok s) :
    Valid s ∧ s.coveredNow = univ := by
  unfold Ops.solve at h
  split at h
  · cases h
  · rename_i s0 hs0
    cases h
    have hinst := start_stores I s0 hs0
    have hcov := start_ok_covers hs0
    subst hinst
    obtain ⟨-, hall⟩ := run_covers ops rfl s0 hcov
    exact ⟨run_valid ops _ s0 (start_valid _ s0 hs0), hall⟩

/-- **The chosen sets cover every element at cost at most H(d) × OPT**: the answer is a cover, and
by dual fitting it costs at most `H(d)` times every cover, an optimal one included. -/
theorem coversWithinRatio : ops.CoversWithinRatio := by
  intro I s h hcost
  obtain ⟨hv, hall⟩ := solve_ok h
  obtain ⟨hcover, -, -, -, -, hle⟩ := covered_bound s hv hall hcost
  exact ⟨hcover, fun A hA => hle A hA.1⟩

/-- **Each element gets a price; the prices sum to the cover's cost and, divided by H(d), are dual
feasible, so they bound OPT from below.** -/
theorem pricesBoundOpt : ops.PricesBoundOpt := by
  intro I s h hcost
  obtain ⟨hv, hall⟩ := solve_ok h
  obtain ⟨-, hsome, hsum, hdual, hlow, -⟩ := covered_bound s hv hall hcost
  exact ⟨hsome, hsum, hdual, fun A hA => hlow A hA.1⟩

/-- **One step per chosen set.** -/
theorem oneStepPerSet : ops.OneStepPerSet := step_length

/-- **Each comparing the remaining sets.** -/
theorem comparesRemaining : ops.ComparesRemaining := step_compared

/-- **Otherwise no cover exists (the method reports the element).** -/
theorem reportsUncovered : ops.ReportsUncovered := start_reports

/-- **The library's greedy set cover meets its contract.** -/
theorem contract : Contract ops :=
  ⟨⟨coversWithinRatio, pricesBoundOpt⟩, fun _ => Iff.rfl, ⟨oneStepPerSet, comparesRemaining⟩,
    reportsUncovered⟩

end AlgoDesign.Approx.SetCover
