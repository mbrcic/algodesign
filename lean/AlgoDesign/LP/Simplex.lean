/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.LP.Simplex.Spec
public import AlgoDesign.LP.Simplex.Decide
public import AlgoDesign.LP.Simplex.Pivot
public import AlgoDesign.LP.Simplex.Keeps
public import AlgoDesign.LP.Simplex.Answers
public import AlgoDesign.LP.Simplex.Terminates

/-! The simplex method with Bland's rule at every pivot. The contract is in `Simplex/Spec.lean`;
the start and the step in `Simplex/Pivot.lean`; that the start is valid and every pivot keeps it
valid in `Simplex/Keeps.lean`; that a valid tableau is equivalent to the problem's equations, and is
a valid dictionary of the model in `Simplex/Bland.lean`, in `Simplex/Tableau.lean`; that the
answers are right in `Simplex/Answers.lean`; that every tableau pivot is a Bland pivot of the
dictionaries, so the method terminates, in `Simplex/Terminates.lean`. -/

@[expose] public section

namespace AlgoDesign.LP.Simplex

/-- Every Bland pivot keeps the state valid and well formed, and records the value it started
from. -/
theorem step_keeps (s s' : State) (w : ℕ) (hv : Valid s) (hw : WellFormed s)
    (h : step s = .pivot s' w) : Valid s' ∧ WellFormed s' ∧ s'.prev = s.value := by
  obtain ⟨e, l, he, hl, rfl, -⟩ := step_eq_pivot h
  exact ⟨(s.pivot_valid hv hw he hl).1, (s.pivot_valid hv hw he hl).2, s.pivot_prev l e⟩

/-- The library's procedure: the start and Bland's step of `Simplex/Pivot.lean`. -/
def ops : Ops := ⟨start, step, Valid, start_valid, step_keeps⟩

/-- **One tableau update per pivot**: the pivot writes each entry of the tableau once. -/
theorem oneUpdatePerPivot : ops.OneUpdatePerPivot := by
  intro s s' w _ _ h
  obtain ⟨e, l, -, -, -, rfl⟩ := step_eq_pivot h
  exact sum_length_tableau _ _ _

/-- **Otherwise the method reports an infeasible origin**: the start refuses exactly when some
right-hand side is negative, and names those rows. -/
theorem reportsInfeasibleOrigin : ops.ReportsInfeasibleOrigin := by
  intro P _
  change match start P with
    | .error rows => rows = Problem.negativeRows P ∧ rows ≠ []
    | .ok _ => Problem.negativeRows P = []
  unfold start
  split_ifs with h
  · exact h
  · exact ⟨rfl, h⟩

/-- **An optimal solution with dual prices that pass the certificate check**: at an optimal tableau
the read-off point is feasible, the prices are non-negative and dual feasible, and both objective
values are the tableau's value. -/
theorem certifiedOptimum : ops.CertifiedOptimum := certifiedOptimum_of ops rfl rfl

/-- **Or an unbounded ray along which the objective value grows without limit, so no optimal
solution exists**: when no row limits the entering variable, every point along the ray is
feasible and the objective value grows by minus the entering variable's objective-row entry. -/
theorem rayUnbounded : ops.RayUnbounded := rayUnbounded_of ops rfl rfl

/-- **The library's simplex method meets its contract once it terminates**: every part but
termination is proved. -/
theorem contract_of_terminates (h : ops.Terminates) : Contract ops :=
  ⟨⟨certifiedOptimum, rayUnbounded, h⟩, fun _ => Iff.rfl, oneUpdatePerPivot,
    reportsInfeasibleOrigin⟩

/-- **With Bland's rule the method terminates**: every tableau pivot is a Bland pivot of the
dictionaries, and Bland's rule never revisits a basis (Matoušek and Gärtner, Theorem 5.8.1). -/
theorem terminates : ops.Terminates := terminates_of ops rfl rfl

/-- **The library's simplex method meets its contract.** -/
theorem contract : Contract ops := contract_of_terminates terminates

end AlgoDesign.LP.Simplex
