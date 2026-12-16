/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.LP.Duality.Spec
public import AlgoDesign.LP.Farkas

/-!
# The duality certificate: the check

The check reads the constraint matrix once, row by row and entry by entry. Each entry `a` in
row `i` and column `j` adds `a * x_j` to row `i`'s left-hand side and `a * y_i` to column `j`'s
weighted sum, and counts one read (`pass`). Then `check` tests the four things the box names:
every row at most its right-hand side and no value negative, no price negative, every column's
weighted sum at least its objective coefficient, and the two objective values equal. It passes
when all four hold. Vanderbei, *Linear Programming*, 5th ed. (2020), p. 69, gives the same test.

What the pass adds up is the specification's `Problem.lhs` and `Problem.weighted`
(`pass_lhs`, `pass_weighted`), and it reads `m * n` entries (`pass_reads`).

The bridge to the matrices of `AlgoDesign.LP.Farkas`: `Problem.matrix`, `Problem.rhs`,
`Problem.obj` and `toVec` read the lists as a matrix and vectors over `Fin`, with the missing
entries 0, as `Problem.entry` reads them. Feasibility, the left-hand sides, the weighted sums
and both objective values carry over (`Problem.feasible_iff`, `Problem.matrix_mulVec`,
`Problem.transpose_mulVec`, `Problem.obj_dotProduct`, `Problem.rhs_dotProduct`).
-/

@[expose] public section

namespace AlgoDesign.LP.Duality

open Matrix

/-- What the pass over the constraint matrix adds up. -/
structure Sums where
  /-- Each row's left-hand side, `A x`, one per constraint. -/
  lhs : List ℚ
  /-- Each column's weighted sum, `Aᵀ y`, one per variable. -/
  weighted : List ℚ
  /-- How many entries of the constraint matrix were read. -/
  reads : ℕ
deriving DecidableEq, Repr

/-- Read entry `a` in row `i` and column `j`: row `i`'s left-hand side gains `a * x_j`, column
`j`'s weighted sum gains `a * y_i`, and one more entry is read. -/
def Sums.read (t : Certificate) (s : Sums) (i j : ℕ) : Sums :=
  let a := t.prob.entry i j
  { lhs := s.lhs.modify i (· + a * t.x.getD j 0)
    weighted := s.weighted.modify j (· + a * t.y.getD i 0)
    reads := s.reads + 1 }

/-- **One pass over the constraint matrix**, row by row, entry by entry. -/
def pass (t : Certificate) : Sums :=
  (List.range t.prob.m).foldl (fun s i => (List.range t.prob.n).foldl (fun s j => s.read t i j) s)
    ⟨List.replicate t.prob.m 0, List.replicate t.prob.n 0, 0⟩

/-- **The check**: one pass over the constraint matrix, then the four tests. -/
def check (t : Certificate) : Verdict :=
  let P := t.prob
  let s := pass t
  let feasible := (List.range P.m).all (fun i => decide (s.lhs.getD i 0 ≤ P.b.getD i 0)) &&
    (List.range P.n).all (fun j => decide (0 ≤ t.x.getD j 0))
  let pricesNonNegative := (List.range P.m).all (fun i => decide (0 ≤ t.y.getD i 0))
  let dualFeasible := (List.range P.n).all (fun j => decide (P.c.getD j 0 ≤ s.weighted.getD j 0))
  let equalValues := decide (P.value t.x = P.dualValue t.y)
  ⟨feasible && pricesNonNegative && dualFeasible && equalValues, s.reads⟩

/-! ## What the pass adds up -/

/-- Changing one place of a list read off `List.range`. -/
theorem modify_map_range (k i : ℕ) (f : ℕ → ℚ) (g : ℚ → ℚ) :
    ((List.range k).map f).modify i g = (List.range k).map (fun p => if p = i then g (f p) else f p)
    := by
  apply List.ext_getElem (by simp)
  intro p h1 h2
  rw [List.getElem_modify]
  simp only [List.getElem_map, List.getElem_range]
  by_cases h : p = i
  · simp [h]
  · simp [h, Ne.symm h]

/-- Reading the first `k` entries of row `i`. -/
theorem read_row (t : Certificate) (i k : ℕ) (L W : ℕ → ℚ) (r : ℕ) :
    (List.range k).foldl (fun (s : Sums) j => s.read t i j)
        ⟨(List.range t.prob.m).map L, (List.range t.prob.n).map W, r⟩ =
      ⟨(List.range t.prob.m).map (fun p => L p +
          if p = i then ((List.range k).map fun j => t.prob.entry i j * t.x.getD j 0).sum
          else 0),
        (List.range t.prob.n).map (fun q => W q +
          if q < k then t.prob.entry i q * t.y.getD i 0 else 0),
        r + k⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, Sums.read, modify_map_range, Sums.mk.injEq]
    refine ⟨List.map_congr_left fun p _ => ?_, List.map_congr_left fun q _ => ?_, by omega⟩
    · by_cases h : p = i
      · simp [h, List.map_append, List.sum_append, add_assoc]
      · simp [h]
    · by_cases h : q = k
      · simp [h]
      · have : q < k + 1 ↔ q < k := by omega
        simp [h, this]

/-- Reading the first `k` rows. -/
theorem read_rows (t : Certificate) (k : ℕ) :
    (List.range k).foldl
        (fun s i => (List.range t.prob.n).foldl (fun (s : Sums) j => s.read t i j) s)
        (⟨List.replicate t.prob.m 0, List.replicate t.prob.n 0, 0⟩ : Sums) =
      ⟨(List.range t.prob.m).map (fun p => if p < k then t.prob.lhs t.x p else 0),
        (List.range t.prob.n).map (fun q =>
          ((List.range k).map fun i => t.prob.entry i q * t.y.getD i 0).sum),
        k * t.prob.n⟩ := by
  induction k with
  | zero =>
    simp [List.map_const']
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, read_row, Sums.mk.injEq]
    refine ⟨List.map_congr_left fun p _ => ?_, List.map_congr_left fun q hq => ?_, by ring⟩
    · by_cases h : p = k
      · simp [h, Problem.lhs]
      · have : p < k + 1 ↔ p < k := by omega
        simp [h, this]
    · have hq : q < t.prob.n := List.mem_range.mp hq
      simp [hq, List.map_append, List.sum_append]

/-- The pass adds up each row's left-hand side. -/
theorem pass_lhs (t : Certificate) {i : ℕ} (hi : i < t.prob.m) :
    (pass t).lhs.getD i 0 = t.prob.lhs t.x i := by
  rw [pass, read_rows]
  simp [hi]

/-- The pass adds up each column's weighted sum. -/
theorem pass_weighted (t : Certificate) {j : ℕ} (hj : j < t.prob.n) :
    (pass t).weighted.getD j 0 = t.prob.weighted t.y j := by
  rw [pass, read_rows]
  simp [hj, Problem.weighted]

/-- The pass reads `m * n` entries. -/
theorem pass_reads (t : Certificate) : (pass t).reads = t.prob.m * t.prob.n := by
  rw [pass, read_rows]

/-- **The check passes exactly when the four tests hold.** -/
theorem check_pass_iff (t : Certificate) :
    (check t).pass = true ↔
      SolutionFeasible t ∧ PricesNonNegative t ∧ DualConstraintsHold t ∧
        t.prob.value t.x = t.prob.dualValue t.y := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    SolutionFeasible, PricesNonNegative, DualConstraintsHold]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨⟨fun i hi => pass_lhs t hi ▸ h1 i hi, h2⟩, h3,
      fun j hj => pass_weighted t hj ▸ h4 j hj, h5⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4, h5⟩
    exact ⟨⟨⟨⟨fun i hi => (pass_lhs t hi).symm ▸ h1 i hi, h2⟩, h3⟩,
      fun j hj => (pass_weighted t hj).symm ▸ h4 j hj⟩, h5⟩

/-- The check reads `m * n` entries of the constraint matrix. -/
theorem check_reads (t : Certificate) : (check t).reads = t.prob.m * t.prob.n :=
  pass_reads t

/-! ## The strict check -/

instance (t : Certificate) : Decidable (WellFormed t) := by
  unfold WellFormed; infer_instance

/-- **The strict check**: the check, passing only on a well-formed certificate. The check reads a
missing value, price or entry as 0, so on a certificate with too few values it can pass although
the solution is not feasible; the strict check fails it. -/
def checkStrict (t : Certificate) : Verdict :=
  ⟨decide (WellFormed t) && (check t).pass, (check t).reads⟩

/-- The strict check passes exactly when the certificate is well formed and the check passes. -/
theorem checkStrict_pass_iff (t : Certificate) :
    (checkStrict t).pass = true ↔ WellFormed t ∧ (check t).pass = true := by
  simp [checkStrict]

/-- On a well-formed certificate the strict check is the check. -/
theorem checkStrict_eq_check {t : Certificate} (h : WellFormed t) : checkStrict t = check t := by
  simp [checkStrict, h]

/-! ## The bridge to matrices -/

/-- A list read as a vector of length `k`, a missing value 0. -/
def toVec (k : ℕ) (l : List ℚ) : Fin k → ℚ := fun j => l.getD j 0

/-- A vector read back from its list of values. -/
theorem toVec_ofFn {k : ℕ} (v : Fin k → ℚ) : toVec k (List.ofFn v) = v := by
  funext j
  simp [toVec]

/-- A sum over `List.range k` is the sum over `Fin k`. -/
theorem sum_range_eq_sum_fin (k : ℕ) (g : ℕ → ℚ) :
    ((List.range k).map g).sum = ∑ j : Fin k, g j := by
  rw [Fin.sum_univ_eq_sum_range g k]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

namespace Problem

variable (P : Problem)

/-- The constraint matrix as a matrix, a missing entry 0. -/
def matrix : Matrix (Fin P.m) (Fin P.n) ℚ := Matrix.of fun i j => P.entry i j

/-- The right-hand sides as a vector. -/
def rhs : Fin P.m → ℚ := toVec P.m P.b

/-- The objective coefficients as a vector. -/
def obj : Fin P.n → ℚ := toVec P.n P.c

/-- The matrix applied to the values is the left-hand sides. -/
theorem matrix_mulVec (x : List ℚ) (i : Fin P.m) : (P.matrix *ᵥ toVec P.n x) i = P.lhs x i := by
  simp only [mulVec, dotProduct, matrix, of_apply, toVec, Problem.lhs, sum_range_eq_sum_fin]

/-- The transposed matrix applied to the prices is the weighted sums. -/
theorem transpose_mulVec (y : List ℚ) (j : Fin P.n) :
    (P.matrixᵀ *ᵥ toVec P.m y) j = P.weighted y j := by
  simp only [mulVec, dotProduct, transpose_apply, matrix, of_apply, toVec, Problem.weighted,
    sum_range_eq_sum_fin]

/-- The objective value as a dot product. -/
theorem obj_dotProduct (x : List ℚ) : P.obj ⬝ᵥ toVec P.n x = P.value x := by
  simp only [dotProduct, obj, toVec, Problem.value, sum_range_eq_sum_fin]

/-- The dual objective value as a dot product. -/
theorem rhs_dotProduct (y : List ℚ) : P.rhs ⬝ᵥ toVec P.m y = P.dualValue y := by
  simp only [dotProduct, rhs, toVec, Problem.dualValue, sum_range_eq_sum_fin]

/-- A feasible solution, read as a vector: one value per variable, no value negative, and the
matrix applied to it at most the right-hand sides. -/
theorem feasible_iff (x : List ℚ) :
    P.Feasible x ↔ x.length = P.n ∧ 0 ≤ toVec P.n x ∧ P.matrix *ᵥ toVec P.n x ≤ P.rhs := by
  simp only [Problem.Feasible, Pi.le_def, Pi.zero_apply, matrix_mulVec, rhs, toVec]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun j => h3 j j.isLt, fun i => h2 i i.isLt⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun i hi => h3 ⟨i, hi⟩, fun j hj => h2 ⟨j, hj⟩⟩

end Problem

end AlgoDesign.LP.Duality
