/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.LP.Simplex.Spec

/-! Deciding the simplex method's invariants on a given state, so tests can judge every state of
a run with `decide`. -/

@[expose] public section

namespace AlgoDesign.LP.Simplex

instance (s : State) : Decidable (BasicFeasible s) := by
  unfold BasicFeasible; infer_instance

instance (s : State) : Decidable (EquivalentToProblem s) := by
  unfold EquivalentToProblem; infer_instance

instance (s : State) : Decidable (ValueNeverDecreases s) := by
  unfold ValueNeverDecreases; infer_instance

instance (s : State) : Decidable (WellFormed s) := by
  unfold WellFormed Problem.Shaped; infer_instance

instance (s : State) : Decidable (Valid s) := by
  unfold Valid; infer_instance

end AlgoDesign.LP.Simplex
