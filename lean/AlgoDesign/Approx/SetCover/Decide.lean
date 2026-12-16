/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.Approx.SetCover.Spec

/-! Deciding greedy set cover's invariants on a given state, so tests can judge every state of a
run with `decide`. -/

@[expose] public section

namespace AlgoDesign.Approx.SetCover

instance {U : Type*} [DecidableEq U] [Fintype U] {m : ℕ} (S : Fin m → Finset U)
    (A : Finset (Fin m)) : Decidable (IsCover S A) := by
  unfold IsCover; infer_instance

instance {U : Type*} [Fintype U] {m : ℕ} (S : Fin m → Finset U) (cost : Fin m → ℚ)
    (y : U → ℚ) : Decidable (DualFeasible S cost y) := by
  unfold DualFeasible; infer_instance

instance (s : State) : Decidable (PricesSumToCost s) := by
  unfold PricesSumToCost; infer_instance

instance (s : State) : Decidable (MostCostEffective s) := by
  unfold MostCostEffective; infer_instance

instance (s : State) : Decidable (Valid s) := by
  unfold Valid; infer_instance

end AlgoDesign.Approx.SetCover
