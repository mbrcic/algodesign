/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.LP.Duality.Check

/-!
# The other two certificates: a ray and Farkas weights

A linear program in standard form has an optimal solution, or no feasible solution, or feasible
solutions of every value. The duality certificate (`check`) proves the first; this file checks the
certificates of the other two, each with one pass over the constraint matrix and a few tests, and
proves that a pass means what it claims.

* **A ray** (`checkRay`): a feasible solution `x`, and a direction `d` with no value negative,
  every row's left-hand side at `d` at most 0, and a positive objective value at `d`. Every point
  `x + t · d` with `t ≥ 0` is then feasible, and its value grows by `cᵀd` per unit of `t`, so the
  values are unbounded and no solution is optimal (`checkRay_unbounded`, `checkRay_noOptimal`).
* **Farkas weights** (`checkFarkas`): one weight per constraint, none negative, every column
  weighted by them at least 0, and `bᵀy` negative. Adding the constraints with these weights gives
  `(Aᵀ y)ᵀ x ≤ bᵀy < 0` at any feasible `x`, whose left side is never negative, so no solution is
  feasible (`checkFarkas_infeasible`). This is the half of the Farkas lemma that says the two
  systems never both hold (`farkas_ii_not_both`).

Both checks test the lengths of the lists they read, as the strict duality check does; the
problem's own entries are read as `Problem.entry` reads them.
-/

@[expose] public section

namespace AlgoDesign.LP

open Matrix

/-- **A ray makes the objective value unbounded**: from a nonnegative solution of `A *ᵥ x ≤ b`
along `d ≥ 0` with `A *ᵥ d ≤ 0` and `c ⬝ᵥ d > 0`, some nonnegative solution exceeds every bound. -/
theorem unbounded_of_ray {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {ι κ : Type} [Fintype κ] (A : Matrix ι κ K) (b : ι → K) (c : κ → K)
    (x : κ → K) (hx0 : 0 ≤ x) (hAx : A *ᵥ x ≤ b) (d : κ → K) (hd0 : 0 ≤ d)
    (hAd : A *ᵥ d ≤ 0) (hcd : 0 < c ⬝ᵥ d) (M : K) :
    ∃ x', 0 ≤ x' ∧ A *ᵥ x' ≤ b ∧ M < c ⬝ᵥ x' := by
  set s : K := max 0 ((M - c ⬝ᵥ x + 1) / (c ⬝ᵥ d)) with hs
  have hs0 : 0 ≤ s := le_max_left _ _
  have hs1 : M - c ⬝ᵥ x + 1 ≤ s * (c ⬝ᵥ d) := (div_le_iff₀ hcd).mp (le_max_right _ _)
  refine ⟨x + s • d, fun k => ?_, fun i => ?_, ?_⟩
  · have h1 := hx0 k
    have h2 := hd0 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
    exact add_nonneg h1 (mul_nonneg hs0 h2)
  · rw [mulVec_add, mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hAx i
    have h2 : (A *ᵥ d) i ≤ 0 := hAd i
    nlinarith
  · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith

namespace Duality

namespace Problem

variable (P : Problem)

/-- **A ray of unboundedness from `x`**: one right-hand side per constraint, every row as long as
the objective, `x` is feasible, `d` has one value per variable, no value of `d` is negative, every
row's left-hand side at `d` is at most 0, and the objective value at `d` is positive. -/
def Ray (x d : List ℚ) : Prop :=
  P.b.length = P.m ∧ (∀ row ∈ P.A, row.length = P.n) ∧
    P.Feasible x ∧ d.length = P.n ∧ (∀ j < P.n, 0 ≤ d.getD j 0) ∧ (∀ i < P.m, P.lhs d i ≤ 0) ∧
    0 < P.value d

/-- **Farkas weights**: one right-hand side per constraint, every row as long as the objective,
one weight per constraint, no weight negative, every column weighted by them at least 0, and the
right-hand sides weighted by them negative. -/
def FarkasWeights (y : List ℚ) : Prop :=
  P.b.length = P.m ∧ (∀ row ∈ P.A, row.length = P.n) ∧
    y.length = P.m ∧ (∀ i < P.m, 0 ≤ y.getD i 0) ∧ (∀ j < P.n, 0 ≤ P.weighted y j) ∧
    P.dualValue y < 0

/-- **The objective value is unbounded**: for every bound some feasible solution exceeds it. -/
def Unbounded : Prop := ∀ M : ℚ, ∃ x, P.Feasible x ∧ M < P.value x

end Problem

/-- **The ray check**: the lengths, then `x` feasible, `d` nonnegative, every row's left-hand side
at `d` at most 0, and the objective value at `d` positive. -/
def checkRay (P : Problem) (x d : List ℚ) : Bool :=
  decide (P.b.length = P.m) && decide (∀ row ∈ P.A, row.length = P.n) &&
    decide (x.length = P.n) && decide (d.length = P.n) &&
    (List.range P.m).all (fun i => decide (P.lhs x i ≤ P.b.getD i 0)) &&
    (List.range P.n).all (fun j => decide (0 ≤ x.getD j 0)) &&
    (List.range P.n).all (fun j => decide (0 ≤ d.getD j 0)) &&
    (List.range P.m).all (fun i => decide (P.lhs d i ≤ 0)) &&
    decide (0 < P.value d)

/-- **The Farkas check**: the lengths, then no weight negative, every column weighted by the
weights at least 0, and the right-hand sides weighted by them negative. -/
def checkFarkas (P : Problem) (y : List ℚ) : Bool :=
  decide (P.b.length = P.m) && decide (∀ row ∈ P.A, row.length = P.n) &&
    decide (y.length = P.m) &&
    (List.range P.m).all (fun i => decide (0 ≤ y.getD i 0)) &&
    (List.range P.n).all (fun j => decide (0 ≤ P.weighted y j)) &&
    decide (P.dualValue y < 0)

/-- The ray check passes exactly on a ray of unboundedness. -/
theorem checkRay_iff (P : Problem) (x d : List ℚ) : checkRay P x d = true ↔ P.Ray x d := by
  simp only [checkRay, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Problem.Ray, Problem.Feasible]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨hb, hr⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨hb, hr, ⟨h1, h3, h4⟩, h2, h5, h6, h7⟩
  · rintro ⟨hb, hr, ⟨h1, h3, h4⟩, h2, h5, h6, h7⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hb, hr⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩

/-- The Farkas check passes exactly on Farkas weights. -/
theorem checkFarkas_iff (P : Problem) (y : List ℚ) :
    checkFarkas P y = true ↔ P.FarkasWeights y := by
  simp only [checkFarkas, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Problem.FarkasWeights, and_assoc]

/-- **A ray makes the objective value unbounded**: every point along it is feasible, and its value
grows past every bound. -/
theorem ray_unbounded {P : Problem} {x d : List ℚ} (h : P.Ray x d) : P.Unbounded := by
  obtain ⟨-, -, hfeas, -, hd0, hAd, hcd⟩ := h
  obtain ⟨-, hx0, hAx⟩ := (P.feasible_iff x).mp hfeas
  intro M
  obtain ⟨x', hx'0, hAx', hM⟩ := unbounded_of_ray P.matrix P.rhs P.obj _ hx0 hAx (toVec P.n d)
    (fun j => hd0 j j.isLt) (fun i => by rw [P.matrix_mulVec]; exact hAd i i.isLt)
    (by rwa [P.obj_dotProduct]) M
  refine ⟨List.ofFn x', (P.feasible_iff _).mpr ⟨by simp, by rwa [toVec_ofFn],
    by rwa [toVec_ofFn]⟩, ?_⟩
  rwa [← P.obj_dotProduct, toVec_ofFn]

/-- **A passing ray check proves the objective value unbounded.** -/
theorem checkRay_unbounded {P : Problem} {x d : List ℚ} (h : checkRay P x d = true) :
    P.Unbounded :=
  ray_unbounded ((checkRay_iff P x d).mp h)

/-- **Then no solution is optimal**: a feasible solution of higher value always exists. -/
theorem checkRay_noOptimal {P : Problem} {x d : List ℚ} (h : checkRay P x d = true) (x' : List ℚ) :
    ¬ P.Optimal x' := by
  rintro ⟨-, hbest⟩
  obtain ⟨x'', hfeas, hlt⟩ := checkRay_unbounded h (P.value x')
  exact absurd (hbest x'' hfeas) (not_le.mpr hlt)

/-- **Farkas weights prove that no solution is feasible**: weighting the constraints by them at a
feasible solution would give a nonnegative number at most a negative one. -/
theorem farkasWeights_infeasible {P : Problem} {y : List ℚ} (h : P.FarkasWeights y) (x : List ℚ) :
    ¬ P.Feasible x := by
  intro hfeas
  obtain ⟨-, -, -, hy0, hAy, hby⟩ := h
  obtain ⟨-, hx0, hAx⟩ := (P.feasible_iff x).mp hfeas
  have h0 := farkas_ii_not_both P.matrix P.rhs _ hx0 hAx (toVec P.m y) (fun i => hy0 i i.isLt)
    (fun j => by rw [P.transpose_mulVec]; exact hAy j j.isLt)
  rw [P.rhs_dotProduct] at h0
  exact absurd h0 (not_le.mpr hby)

/-- **A passing Farkas check proves that no solution is feasible.** -/
theorem checkFarkas_infeasible {P : Problem} {y : List ℚ} (h : checkFarkas P y = true)
    (x : List ℚ) : ¬ P.Feasible x :=
  farkasWeights_infeasible ((checkFarkas_iff P y).mp h) x

end Duality

end AlgoDesign.LP
