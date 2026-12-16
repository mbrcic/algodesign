/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.LP.Simplex.Keeps
public import AlgoDesign.LP.Simplex.Bland
public import AlgoDesign.LP.Duality.Check
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The simplex method: a valid tableau is equivalent to the problem's equations

With the slack variables the constraints are the equations `[A | I] x = b` over the `n + m`
variables (`Problem.eqMatrix`, `Problem.eqRhs`), and the objective is `c` on the decision
variables and zero on the slack variables (`Problem.eqObj`).

On a valid, well-formed state, `EquivalentToProblem` says that the constraint rows are the
equations weighted by the matrix of their entries under the slack columns (`State.slackMatrix`),
and `BasicFeasible` that this matrix times the basic columns of the equations is the identity. A
square matrix with a right inverse is invertible, so the constraint rows have exactly the
solutions of the equations (`State.equations_iff_rows`). The objective row adds the starting
objective row to the equations weighted by the dual prices, so on every solution the objective is
the tableau's value less the objective row applied to the solution (`State.eqObj_dotProduct`).

So the state read as a dictionary (`State.toDict`: each basic variable equals its row's right-hand
side less the row's other entries, the objective the value less the objective row's entries) is a
valid, feasible dictionary of the model in `Simplex/Bland.lean` (`State.toDict_valid`,
`State.toDict_feasible`).
-/

@[expose] public section

namespace AlgoDesign.LP.Simplex

open Matrix

namespace Problem

variable (P : Duality.Problem)

/-- The equations with the slack variables, `[A | I] x = b`: constraint `i` is the starting
tableau's row `i + 1`. -/
def eqMatrix : Matrix (Fin P.m) (Fin (P.n + P.m)) ℚ := Matrix.of fun i k => start P (i + 1) k

/-- The right-hand sides as a vector. -/
def eqRhs : Fin P.m → ℚ := fun i => P.b.getD i 0

/-- The objective over all variables, zero on the slack variables: minus the starting objective
row. -/
def eqObj : Fin (P.n + P.m) → ℚ := fun k => -start P 0 k

end Problem

namespace State

variable (s : State)

/-- The constraint rows' entries under the slack columns. -/
def slackMatrix : Matrix (Fin s.prob.m) (Fin s.prob.m) ℚ :=
  Matrix.of fun r i => s.entry (r + 1) (s.prob.n + i)

/-- The constraint rows, without the right-hand side. -/
def rows : Matrix (Fin s.prob.m) (Fin (s.prob.n + s.prob.m)) ℚ :=
  Matrix.of fun r k => s.entry (r + 1) k

/-- The constraint rows' right-hand sides. -/
def rhsVec : Fin s.prob.m → ℚ := fun r => s.rhs (r + 1)

/-- The dual prices as a vector. -/
def priceVec : Fin s.prob.m → ℚ := fun i => s.entry 0 (s.prob.n + i)

/-- The basic columns: column `j` is the unit vector of constraint row `j`'s basic variable. -/
def basicCols : Matrix (Fin (s.prob.n + s.prob.m)) (Fin s.prob.m) ℚ :=
  Matrix.of fun k j => if k.val = s.basis.getD j 0 then 1 else 0

variable {s}

/-- The constraint rows are the equations weighted by the slack matrix. -/
theorem rows_eq (hE : EquivalentToProblem s) :
    s.rows = s.slackMatrix * Problem.eqMatrix s.prob := by
  ext r k
  have h := hE (r + 1) (by omega) k (by have := k.isLt; unfold width; omega)
  simp only [Nat.add_one_ne_zero, ↓reduceIte, zero_add] at h
  rw [rows, of_apply, h, Duality.sum_range_eq_sum_fin, mul_apply]
  rfl

/-- The right-hand sides are the problem's right-hand sides weighted by the slack matrix. -/
theorem rhsVec_eq (hE : EquivalentToProblem s) :
    s.rhsVec = s.slackMatrix *ᵥ Problem.eqRhs s.prob := by
  funext r
  have h := hE (r + 1) (by omega) s.width le_rfl
  simp only [Nat.add_one_ne_zero, ↓reduceIte, zero_add] at h
  rw [rhsVec, rhs, h, Duality.sum_range_eq_sum_fin, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [width, Problem.start_rhs _ i.isLt]
  rfl

/-- The objective row is minus the objective plus the equations weighted by the prices. -/
theorem objRow_eq (hE : EquivalentToProblem s) :
    (fun k : Fin (s.prob.n + s.prob.m) => s.entry 0 k) =
      -Problem.eqObj s.prob + s.priceVec ᵥ* Problem.eqMatrix s.prob := by
  funext k
  have h := hE 0 (Nat.zero_le _) k (by have := k.isLt; unfold width; omega)
  simp only [↓reduceIte] at h
  rw [h, Duality.sum_range_eq_sum_fin]
  simp [Problem.eqObj, vecMul, dotProduct, priceVec, Problem.eqMatrix]

/-- The value is the right-hand sides weighted by the prices. -/
theorem value_eq (hE : EquivalentToProblem s) :
    s.value = s.priceVec ⬝ᵥ Problem.eqRhs s.prob := by
  have h := hE 0 (Nat.zero_le _) s.width le_rfl
  simp only [↓reduceIte] at h
  rw [value, rhs, h, width, Problem.start_zero_rhs, zero_add, Duality.sum_range_eq_sum_fin,
    dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Problem.start_rhs _ i.isLt]
  rfl

/-- A variable named in the basis is one of the problem's variables. -/
theorem basis_getD_lt (hB : BasicFeasible s) (hlen : s.basis.length = s.prob.m) {j : ℕ}
    (hj : j < s.prob.m) : s.basis.getD j 0 < s.prob.n + s.prob.m :=
  hB.2.1 _ (by rw [getD_of_lt _ (hlen ▸ hj)]; exact List.getElem_mem _)

/-- The constraint rows times the basic columns are the identity. -/
theorem rows_mul_basicCols (hB : BasicFeasible s) (hlen : s.basis.length = s.prob.m) :
    s.rows * s.basicCols = 1 := by
  ext r j
  rw [mul_apply]
  simp only [rows, basicCols, of_apply, mul_ite, mul_one, mul_zero]
  have hj := basis_getD_lt hB hlen j.isLt
  rw [Finset.sum_eq_single (⟨_, hj⟩ : Fin (s.prob.n + s.prob.m))]
  · simp only [↓reduceIte]
    rw [hB.2.2.1 j j.isLt (r + 1) (by omega), one_apply]
    simp [Fin.ext_iff]
  · intro k _ hk
    rw [ite_eq_right_iff]
    exact fun h => absurd (Fin.ext h) hk
  · simp

/-- **The constraint rows have exactly the solutions of the equations.** -/
theorem equations_iff_rows (hv : Valid s) (hw : WellFormed s) (x : Fin (s.prob.n + s.prob.m) → ℚ) :
    Problem.eqMatrix s.prob *ᵥ x = Problem.eqRhs s.prob ↔ s.rows *ᵥ x = s.rhsVec := by
  have hT := rows_eq hv.2.1
  have hb := rhsVec_eq hv.2.1
  have hinv : (Problem.eqMatrix s.prob * s.basicCols) * s.slackMatrix = 1 := by
    apply mul_eq_one_comm.mp
    rw [← Matrix.mul_assoc, ← hT]
    exact rows_mul_basicCols hv.1 hw.2.1
  constructor
  · intro h
    rw [hT, ← mulVec_mulVec, h, hb]
  · intro h
    have : s.slackMatrix *ᵥ (Problem.eqMatrix s.prob *ᵥ x) =
        s.slackMatrix *ᵥ Problem.eqRhs s.prob := by
      rw [mulVec_mulVec, ← hT, h, hb]
    calc Problem.eqMatrix s.prob *ᵥ x
        = ((Problem.eqMatrix s.prob * s.basicCols) * s.slackMatrix) *ᵥ
            (Problem.eqMatrix s.prob *ᵥ x) := by rw [hinv, one_mulVec]
      _ = (Problem.eqMatrix s.prob * s.basicCols) *ᵥ
            (s.slackMatrix *ᵥ (Problem.eqMatrix s.prob *ᵥ x)) := (mulVec_mulVec _ _ _).symm
      _ = (Problem.eqMatrix s.prob * s.basicCols) *ᵥ
            (s.slackMatrix *ᵥ Problem.eqRhs s.prob) := by rw [this]
      _ = Problem.eqRhs s.prob := by rw [mulVec_mulVec, hinv, one_mulVec]

/-- **On every solution of the equations, the objective is the value less the objective row
applied to the solution.** -/
theorem eqObj_dotProduct (hE : EquivalentToProblem s) {x : Fin (s.prob.n + s.prob.m) → ℚ}
    (hx : Problem.eqMatrix s.prob *ᵥ x = Problem.eqRhs s.prob) :
    Problem.eqObj s.prob ⬝ᵥ x =
      s.value - ∑ k : Fin (s.prob.n + s.prob.m), s.entry 0 k * x k := by
  have h : ∑ k : Fin (s.prob.n + s.prob.m), s.entry 0 k * x k =
      (fun k : Fin (s.prob.n + s.prob.m) => s.entry 0 k) ⬝ᵥ x := rfl
  rw [h, objRow_eq hE, add_dotProduct, neg_dotProduct, ← dotProduct_mulVec, hx, value_eq hE]
  ring

/-! ## The state as a dictionary -/

variable (s) in
/-- **The state as a dictionary** over the variables of problem `P`: each basic variable equals
its row's right-hand side less the row's entries times the nonbasic variables, and the objective
is the value less the objective row's entries times the nonbasic variables. -/
def toDict (P : Duality.Problem) : Bland.Dict (P.n + P.m) where
  basis := Finset.univ.filter fun k => k.val ∈ s.basis
  p k := s.rhs (s.basis.idxOf k.val + 1)
  q i j := -s.entry (s.basis.idxOf i.val + 1) j
  z0 := s.value
  r j := -s.entry 0 j

@[simp] theorem mem_toDict {P : Duality.Problem} {k : Fin (P.n + P.m)} :
    k ∈ (s.toDict P).basis ↔ k.val ∈ s.basis := by
  simp [toDict]

/-- A basic variable's constraint row. -/
theorem idxOf_lt (hlen : s.basis.length = s.prob.m) {v : ℕ} (h : v ∈ s.basis) :
    s.basis.idxOf v < s.prob.m :=
  hlen ▸ List.idxOf_lt_length_of_mem h

/-- A basic variable is the basic variable of its constraint row. -/
theorem getD_idxOf {v : ℕ} (h : v ∈ s.basis) : s.basis.getD (s.basis.idxOf v) 0 = v := by
  rw [getD_of_lt _ (List.idxOf_lt_length_of_mem h), List.getElem_idxOf]

/-- Constraint row `j`'s basic variable has row `j`. -/
theorem idxOf_getD (hB : BasicFeasible s) (hlen : s.basis.length = s.prob.m) {j : ℕ}
    (hj : j < s.prob.m) : s.basis.idxOf (s.basis.getD j 0) = j := by
  rw [getD_of_lt _ (hlen ▸ hj), hB.1.idxOf_getElem]

/-- A basic column is the unit column of its row. -/
theorem entry_basic (hB : BasicFeasible s) (hlen : s.basis.length = s.prob.m) {v : ℕ}
    (h : v ∈ s.basis) {r : ℕ} (hr : r ≤ s.prob.m) :
    s.entry r v = if r = s.basis.idxOf v + 1 then 1 else 0 := by
  have := hB.2.2.1 _ (idxOf_lt hlen h) r hr
  rwa [getD_idxOf h] at this

/-- Constraint row `j`'s basic variable is in the basis. -/
theorem getD_mem (hlen : s.basis.length = s.prob.m) {j : ℕ} (hj : j < s.prob.m) :
    s.basis.getD j 0 ∈ s.basis := by
  rw [getD_of_lt _ (by omega)]
  exact List.getElem_mem _

/-- A dictionary row: the right-hand side less the row's entries times the nonbasic variables. -/
theorem toDict_row (P : Duality.Problem) (x : Fin (P.n + P.m) → ℚ) (i : Fin (P.n + P.m)) :
    (s.toDict P).row x i = s.rhs (s.basis.idxOf i.val + 1) -
      ∑ j ∈ (s.toDict P).basisᶜ, s.entry (s.basis.idxOf i.val + 1) j * x j := by
  change s.rhs _ + ∑ j ∈ (s.toDict P).basisᶜ, -s.entry (s.basis.idxOf i.val + 1) j * x j = _
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [neg_mul]

/-- The dictionary's objective: the value less the objective row's entries times the nonbasic
variables. -/
theorem toDict_obj (P : Duality.Problem) (x : Fin (P.n + P.m) → ℚ) :
    (s.toDict P).obj x = s.value - ∑ j ∈ (s.toDict P).basisᶜ, s.entry 0 j * x j := by
  change s.value + ∑ j ∈ (s.toDict P).basisᶜ, -s.entry 0 j * x j = _
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [neg_mul]

/-- A constraint row applied to `x`: its basic variable plus the row's entries times the nonbasic
variables. -/
theorem rows_mulVec (hB : BasicFeasible s) (hlen : s.basis.length = s.prob.m)
    (r : Fin s.prob.m) (x : Fin (s.prob.n + s.prob.m) → ℚ) :
    (s.rows *ᵥ x) r = x ⟨s.basis.getD r 0, basis_getD_lt hB hlen r.isLt⟩ +
      ∑ k ∈ (s.toDict s.prob).basisᶜ, s.entry (r + 1) k * x k := by
  rw [mulVec, dotProduct, ← Finset.sum_add_sum_compl (s.toDict s.prob).basis]
  congr 1
  rw [Finset.sum_eq_single (⟨s.basis.getD r 0, basis_getD_lt hB hlen r.isLt⟩ :
    Fin (s.prob.n + s.prob.m))]
  · simp only [rows, of_apply]
    rw [entry_basic hB hlen (getD_mem hlen r.isLt) (by omega), idxOf_getD hB hlen r.isLt]
    simp
  · intro k hk hne
    rw [mem_toDict] at hk
    simp only [rows, of_apply]
    rw [entry_basic hB hlen hk (by omega)]
    have : ¬ (r : ℕ) + 1 = s.basis.idxOf k.val + 1 := by
      intro h
      apply hne
      ext
      simp only
      rw [show (r : ℕ) = s.basis.idxOf k.val by omega, getD_idxOf hk]
    simp only [this, ↓reduceIte, zero_mul]
  · intro h
    exact absurd ((mem_toDict).mpr (getD_mem hlen r.isLt)) h

/-- **A valid, well-formed state is a valid dictionary** of the problem's equations. -/
theorem toDict_valid (hv : Valid s) (hw : WellFormed s) :
    (s.toDict s.prob).Valid (Problem.eqMatrix s.prob) (Problem.eqRhs s.prob)
      (Problem.eqObj s.prob) := by
  have hB := hv.1
  have hlen := hw.2.1
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · rw [equations_iff_rows hv hw]
    constructor
    · intro h i hi
      rw [mem_toDict] at hi
      have hr := congrFun h ⟨_, idxOf_lt hlen hi⟩
      rw [rows_mulVec hB hlen] at hr
      simp only [rhsVec] at hr
      have hxi : x ⟨s.basis.getD (s.basis.idxOf i.val) 0, basis_getD_lt hB hlen
          (idxOf_lt hlen hi)⟩ = x i := by
        congr 1
        ext
        exact getD_idxOf hi
      rw [hxi] at hr
      rw [toDict_row]
      linarith
    · intro h
      funext r
      rw [rows_mulVec hB hlen]
      have hi := h ⟨_, basis_getD_lt hB hlen r.isLt⟩ ((mem_toDict).mpr (getD_mem hlen r.isLt))
      rw [toDict_row] at hi
      simp only at hi
      rw [idxOf_getD hB hlen r.isLt] at hi
      simp only [rhsVec]
      linarith
  · rw [eqObj_dotProduct hv.2.1 hx, ← Finset.sum_add_sum_compl (s.toDict s.prob).basis]
    have h0 : ∑ k ∈ (s.toDict s.prob).basis, s.entry 0 k * x k = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [mem_toDict] at hk
      rw [entry_basic hB hlen hk (Nat.zero_le _)]
      simp
    rw [h0, zero_add, toDict_obj]

/-- **The dictionary of a valid state is feasible**: no right-hand side is negative. -/
theorem toDict_feasible (hv : Valid s) (hw : WellFormed s) : (s.toDict s.prob).Feasible := by
  intro i hi
  rw [mem_toDict] at hi
  exact hv.1.2.2.2 _ (idxOf_lt hw.2.1 hi)

end State

end AlgoDesign.LP.Simplex
