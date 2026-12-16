/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.LP.Duality.Spec
public import AlgoDesign.LP.Duality.Check
public import AlgoDesign.LP.Duality.RayFarkas
public import AlgoDesign.LP.Farkas

/-! The duality certificate: one pass over the constraint matrix, then four tests. The contract is
in `Duality/Spec.lean`; the check, what its pass adds up and the bridge to matrices in
`Duality/Check.lean`; weak duality, the Farkas lemma and strong duality in `LP/Farkas.lean`; the
certificates of the other two answers, a ray and Farkas weights, in `Duality/RayFarkas.lean`.
-/

@[expose] public section

namespace AlgoDesign.LP.Duality

open Matrix

/-- A passing verdict certifies the box's three invariants. -/
theorem check_certifies (t : Certificate) (_ : WellFormed t) (h : (check t).pass = true) :
    Valid t := by
  obtain ⟨hs, hp, hd, -⟩ := (check_pass_iff t).mp h
  exact ⟨hs, hp, hd⟩

/-- The library's procedure: the check of `Duality/Check.lean`. -/
def ops : Ops := ⟨check, Valid, check_certifies⟩

/-- **The certificate check passes exactly when the solution is feasible, the prices are dual
feasible, and the two objective values are equal.** -/
theorem passesExactly : ops.PassesExactly := fun t _ => check_pass_iff t

/-- **Then no feasible solution does better**: weighting the constraints by the prices and adding
them bounds every feasible objective value by the dual value (weak duality), and the solution
reaches it. -/
theorem noneBetter : ops.NoneBetter := by
  intro t hw hpass
  obtain ⟨⟨hrows, hx0⟩, hy0, hdual, heq⟩ := (check_pass_iff t).mp hpass
  refine ⟨⟨hw.1, hrows, hx0⟩, fun x' hx' => ?_⟩
  obtain ⟨-, hx'0, hAx'⟩ := (t.prob.feasible_iff x').mp hx'
  have hy0' : 0 ≤ toVec t.prob.m t.y := fun i => hy0 i i.isLt
  have hAy : t.prob.obj ≤ t.prob.matrixᵀ *ᵥ toVec t.prob.m t.y := fun j => by
    rw [t.prob.transpose_mulVec]
    exact hdual j j.isLt
  have h := weak_duality t.prob.matrix t.prob.rhs t.prob.obj _ hx'0 hAx' _ hy0' hAy
  rw [t.prob.obj_dotProduct, t.prob.rhs_dotProduct] at h
  rw [heq]
  exact h

/-- **A pass of the strict check proves the certificate well formed and the solution optimal.** -/
theorem checkStrict_optimal (t : Certificate) (h : (checkStrict t).pass = true) :
    WellFormed t ∧ t.prob.Optimal t.x := by
  obtain ⟨hw, hp⟩ := (checkStrict_pass_iff t).mp h
  exact ⟨hw, noneBetter t hw hp⟩

/-- **Whenever an optimal solution exists, such prices exist**: strong duality, from the Farkas
lemma, gives prices for the optimal solution, and the check passes on them. -/
theorem pricesExist : ops.PricesExist := by
  intro P hb hrows x ⟨hfeas, hopt⟩
  obtain ⟨hlen, hx0, hAx⟩ := (P.feasible_iff x).mp hfeas
  obtain ⟨y, hy0, hAy, heq⟩ := prices_exist_of_optimal P.matrix P.rhs P.obj _ hx0 hAx
    (fun x' hx'0 hAx' => by
      have hf : P.Feasible (List.ofFn x') :=
        (P.feasible_iff _).mpr ⟨by simp, by rwa [toVec_ofFn], by rwa [toVec_ofFn]⟩
      have h := hopt _ hf
      rwa [← P.obj_dotProduct, ← P.obj_dotProduct, toVec_ofFn] at h)
  have hy : ∀ i (hi : i < P.m), (List.ofFn y).getD i 0 = y ⟨i, hi⟩ :=
    fun i hi => congrFun (toVec_ofFn y) ⟨i, hi⟩
  refine ⟨List.ofFn y, by simp, (passesExactly _ ⟨hlen, by simp, hb, hrows⟩).mpr
    ⟨hfeas.2, fun i hi => ?_, fun j hj => ?_, ?_⟩⟩
  · rw [hy i hi]
    exact hy0 ⟨i, hi⟩
  · have h := hAy ⟨j, hj⟩
    rw [← toVec_ofFn y, P.transpose_mulVec] at h
    exact h
  · change P.value x = P.dualValue (List.ofFn y)
    rw [← P.obj_dotProduct, ← P.rhs_dotProduct, toVec_ofFn]
    exact heq

/-- **One pass over the constraint matrix**: the check reads each entry once. -/
theorem onePass : ops.OnePass := fun t _ => check_reads t

/-- **The library's duality certificate check meets its contract.** -/
theorem contract : Contract ops :=
  ⟨⟨passesExactly, noneBetter, pricesExist⟩, fun _ => Iff.rfl, onePass⟩

end AlgoDesign.LP.Duality
