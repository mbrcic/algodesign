/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.Approx.MultiplicativeWeights.Spec
public import AlgoDesign.Approx.MultiplicativeWeights.Hoeffding
public import AlgoDesign.Approx.MultiplicativeWeights.Regret
public import AlgoDesign.Approx.MultiplicativeWeights.Run
public import AlgoDesign.Approx.MultiplicativeWeights.Step
public import AlgoDesign.Approx.MultiplicativeWeights.Exact

/-! Multiplicative weights. The contract is in `MultiplicativeWeights/Spec.lean`; Hoeffding's lemma
for a finite distribution in `MultiplicativeWeights/Hoeffding.lean`; the regret bound of the method
as a function of the costs in `MultiplicativeWeights/Regret.lean`; that `Valid` and the refusal of
costs outside [−1, 1] give the promise in `MultiplicativeWeights/Run.lean`; the start and one round
in `MultiplicativeWeights/Step.lean`; the method in exact arithmetic, when `e^(-η)` is rational and
the costs are integers, in `MultiplicativeWeights/Exact.lean`. -/

@[expose] public section

namespace AlgoDesign.Approx.MultiplicativeWeights

/-- The library's procedure: the start and the round of `MultiplicativeWeights/Step.lean`. -/
noncomputable def ops : Ops where
  start := start
  step := step
  Valid := Valid
  startValid := start_valid
  stepKeeps := step_keeps
  startStores := start_stores
  stepStores := step_stores

/-- The library's rounds refuse exactly the costs outside [−1, 1]. -/
theorem refusesOutOfRange : ops.RefusesOutOfRange := step_refuses

/-- **Your expected total cost exceeds the best option's by at most ln N/η + ηT.** -/
theorem regretWithinRate : ops.RegretWithinRate :=
  regretWithinRate_of ops (fun _ => Iff.rfl) refusesOutOfRange

/-- **With η set from T and N, by at most 2√(T ln N).** -/
theorem tunedRegret : ops.TunedRegret :=
  tunedRegret_of ops (fun _ => Iff.rfl) refusesOutOfRange

/-- **Each round updates all N weights.** -/
theorem updatesAllWeights : ops.UpdatesAllWeights := step_updates

/-- **The library's multiplicative weights meets its contract.** -/
theorem contract : Contract ops :=
  ⟨⟨regretWithinRate, tunedRegret⟩, fun _ => Iff.rfl, updatesAllWeights, refusesOutOfRange⟩

end AlgoDesign.Approx.MultiplicativeWeights
