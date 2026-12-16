/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The Farkas lemma and linear programming duality

Weak duality, the Farkas lemma and strong duality for a linear program in standard form, maximize
`c ⬝ᵥ x` subject to `A *ᵥ x ≤ b` and `0 ≤ x`, whose dual is minimize `b ⬝ᵥ y` subject to
`c ≤ Aᵀ *ᵥ y` and `0 ≤ y`. Vectors are ordered componentwise. Everything holds over any linearly
ordered field, with any finite types indexing the rows and the columns; the duality certificate
uses it over `ℚ` with `Fin m` and `Fin n`.

The route is Fourier–Motzkin elimination, with Matoušek and Gärtner, *Understanding and Using
Linear Programming* (2006), §6.4 and §6.7, as the blueprint:

- `farkas_iii`: either `A *ᵥ x ≤ b` has a solution, or a nonnegative combination of the rows reads
  `0 ≤ negative` (variant (iii) of their Proposition 6.4.3). By induction on the number of
  columns: one elimination step is the system `fmMult A * A` with `fmMult A ≥ 0`, so a certificate
  for the smaller system lifts as `y ᵥ* fmMult A`.
- `farkas_ii_or`, `farkas_ii_not_both`, `farkas`: the form with `0 ≤ x` (variant (ii)), from (iii)
  by stacking `-1` under `A` (their p. 91).
- `weak_duality`; `strong_duality_of_feasible` by one call of (ii) on the system that joins both
  programs and the gap between their values; `strong_duality_of_bounded` and
  `prices_exist_of_optimal`, where a dual infeasible program would give a ray along which the
  primal value grows past every bound.

Dvořák and Kolmogorov's Lean duality library (Farkas–Bartl by induction on the rows) and
`jmoy/farkas_lean` (also Fourier–Motzkin) were read as maps only; nothing was copied from either.
-/

@[expose] public section

namespace AlgoDesign.LP

open Matrix

/-- Between finitely many lower bounds and finitely many upper bounds, each lower bound below each
upper bound, there is a number. -/
theorem exists_between_families {K : Type*} [Field K] [LinearOrder K] {I J : Type*} [Finite I]
    [Finite J] (L : J → K) (U : I → K) (h : ∀ j i, L j ≤ U i) :
    ∃ t, (∀ j, L j ≤ t) ∧ ∀ i, t ≤ U i := by
  have := Fintype.ofFinite I
  have := Fintype.ofFinite J
  by_cases hJ : Nonempty J
  · exact ⟨Finset.univ.sup' Finset.univ_nonempty L,
      fun j => Finset.le_sup' L (Finset.mem_univ j),
      fun i => Finset.sup'_le _ _ (fun j _ => h j i)⟩
  · by_cases hI : Nonempty I
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty U, fun j => (hJ ⟨j⟩).elim,
        fun i => Finset.inf'_le U (Finset.mem_univ i)⟩
    · exact ⟨0, fun j => (hJ ⟨j⟩).elim, fun i => (hI ⟨i⟩).elim⟩

/-- Row `i` of a matrix, read as the combination of the rows with weight 1 on row `i`. -/
theorem single_one_vecMul {K : Type*} [Field K] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι κ K) (i : ι) :
    Pi.single i 1 ᵥ* A = A i := by
  funext k
  simp [vecMul]

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section Elim

variable {ι : Type*} [DecidableEq ι] {n : ℕ}

/-- The multipliers of one Fourier–Motzkin step: row `inl i` keeps row `i` when its last entry is
zero; row `inr (i, j)` combines a row with positive last entry and one with negative last entry so
that the last entry cancels. Every other row is the zero row. -/
def fmMult (A : Matrix ι (Fin (n + 1)) K) : Matrix (ι ⊕ (ι × ι)) ι K
  | Sum.inl i => if A i (Fin.last n) = 0 then Pi.single i 1 else 0
  | Sum.inr (i, j) =>
      if 0 < A i (Fin.last n) ∧ A j (Fin.last n) < 0 then
        (-A j (Fin.last n)) • Pi.single i 1 + A i (Fin.last n) • Pi.single j 1
      else 0

/-- The multipliers of an elimination step are nonnegative. -/
theorem fmMult_nonneg (A : Matrix ι (Fin (n + 1)) K) (k : ι ⊕ (ι × ι)) (i : ι) :
    0 ≤ fmMult A k i := by
  rcases k with i' | ⟨i', j'⟩
  · simp only [fmMult]
    split_ifs
    · by_cases h : i = i' <;> simp [h]
    · simp
  · simp only [fmMult]
    split_ifs with h
    · have h1 : 0 ≤ -A j' (Fin.last n) := by linarith [h.2]
      have h2 := h.1.le
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> nlinarith
    · simp

omit [IsStrictOrderedRing K] in
/-- The rows of the eliminated system: kept rows, combined pairs, and zero rows. -/
theorem fmMult_row [Fintype ι] (A : Matrix ι (Fin (n + 1)) K) (k : ι ⊕ (ι × ι)) :
    (fmMult A * A) k = match k with
      | Sum.inl i => if A i (Fin.last n) = 0 then A i else 0
      | Sum.inr (i, j) =>
          if 0 < A i (Fin.last n) ∧ A j (Fin.last n) < 0 then
            (-A j (Fin.last n)) • A i + A i (Fin.last n) • A j
          else 0 := by
  rw [mul_apply_eq_vecMul]
  rcases k with i | ⟨i, j⟩
  · simp only [fmMult]
    split_ifs
    · exact single_one_vecMul A i
    · simp
  · simp only [fmMult]
    split_ifs
    · rw [add_vecMul, smul_vecMul, smul_vecMul, single_one_vecMul, single_one_vecMul]
    · simp

omit [IsStrictOrderedRing K] in
/-- Every row of the eliminated system has last entry zero. -/
theorem fmMult_last [Fintype ι] (A : Matrix ι (Fin (n + 1)) K) (k : ι ⊕ (ι × ι)) :
    (fmMult A * A) k (Fin.last n) = 0 := by
  rw [fmMult_row]
  rcases k with i | ⟨i, j⟩
  · dsimp only
    split_ifs with h
    · exact h
    · rfl
  · dsimp only
    split_ifs
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rfl

end Elim

/-- **The Farkas lemma, variant (iii)**, for columns `Fin n` and any finite row type: either
`A *ᵥ x ≤ b` has a solution, or a nonnegative combination of the rows reads `0 ≤ negative`. -/
theorem farkas_iii_fin (n : ℕ) :
    ∀ {ι : Type} [Fintype ι] (A : Matrix ι (Fin n) K) (b : ι → K),
    (∃ x, A *ᵥ x ≤ b) ∨ ∃ y, 0 ≤ y ∧ y ᵥ* A = 0 ∧ y ⬝ᵥ b < 0 := by
  induction n with
  | zero =>
    intro ι _ A b
    classical
    by_cases hb : ∀ i, 0 ≤ b i
    · left
      refine ⟨0, fun i => ?_⟩
      simpa [mulVec, dotProduct] using hb i
    · right
      push Not at hb
      obtain ⟨i, hi⟩ := hb
      refine ⟨Pi.single i 1, fun j => ?_, funext fun k => k.elim0, ?_⟩
      · by_cases h : j = i <;> simp [h]
      · simpa [single_one_dotProduct] using hi
  | succ n ih =>
    intro ι _ A b
    classical
    set B := fmMult A * A with hB
    rcases ih (fun k l => B k l.castSucc) (fmMult A *ᵥ b) with ⟨x', hx'⟩ | ⟨y', hy0, hyA, hyb⟩
    · left
      have hzero : ∀ i, A i (Fin.last n) = 0 →
          ∑ l : Fin n, A i l.castSucc * x' l ≤ b i := by
        intro i hi
        have h := hx' (Sum.inl i)
        simp only [mulVec, dotProduct, hB, fmMult_row] at h
        simpa [fmMult, hi, Pi.single_apply] using h
      have hpair : ∀ i j, 0 < A i (Fin.last n) → A j (Fin.last n) < 0 →
          -A j (Fin.last n) * ∑ l : Fin n, A i l.castSucc * x' l
            + A i (Fin.last n) * ∑ l : Fin n, A j l.castSucc * x' l
            ≤ -A j (Fin.last n) * b i + A i (Fin.last n) * b j := by
        intro i j hi hj
        have h := hx' (Sum.inr (i, j))
        simp only [mulVec, dotProduct, hB, fmMult_row] at h
        simpa [fmMult, hi, hj, Finset.mul_sum, Finset.sum_add_distrib, add_mul, mul_assoc,
          Pi.single_apply] using h
      obtain ⟨t, htL, htU⟩ := exists_between_families
        (I := {i // 0 < A i (Fin.last n)}) (J := {j // A j (Fin.last n) < 0})
        (fun j => (b j - ∑ l : Fin n, A j l.castSucc * x' l) / A j (Fin.last n))
        (fun i => (b i - ∑ l : Fin n, A i l.castSucc * x' l) / A i (Fin.last n)) (by
          rintro ⟨j, hj⟩ ⟨i, hi⟩
          have h := hpair i j hi hj
          dsimp only
          generalize ∑ l : Fin n, A i l.castSucc * x' l = pi at h ⊢
          generalize ∑ l : Fin n, A j l.castSucc * x' l = pj at h ⊢
          generalize A i (Fin.last n) = si at h hi ⊢
          generalize A j (Fin.last n) = sj at h hj ⊢
          set u := (b i - pi) / si with hu
          set w := (b j - pj) / sj with hw
          have e1 : b i - pi = u * si := by rw [hu, div_mul_cancel₀ _ hi.ne']
          have e2 : b j - pj = w * sj := by rw [hw, div_mul_cancel₀ _ hj.ne]
          nlinarith [mul_pos hi (neg_pos.mpr hj)])
      refine ⟨Fin.snoc x' t, fun i => ?_⟩
      have hx : (A *ᵥ Fin.snoc x' t) i
          = ∑ l : Fin n, A i l.castSucc * x' l + A i (Fin.last n) * t := by
        simp [mulVec, dotProduct, Fin.sum_univ_castSucc]
      rw [hx]
      rcases lt_trichotomy (A i (Fin.last n)) 0 with h | h | h
      · have := htL ⟨i, h⟩
        dsimp only at this
        rw [div_le_iff_of_neg h] at this
        linarith
      · rw [h, zero_mul, add_zero]
        exact hzero i h
      · have := htU ⟨i, h⟩
        dsimp only at this
        rw [le_div_iff₀ h] at this
        linarith
    · right
      refine ⟨y' ᵥ* fmMult A, fun i => ?_, ?_, ?_⟩
      · exact Finset.sum_nonneg fun k _ => mul_nonneg (hy0 k) (fmMult_nonneg A k i)
      · rw [vecMul_vecMul, ← hB]
        funext l
        refine Fin.lastCases ?_ (fun l => ?_) l
        · simp [vecMul, dotProduct, hB, fmMult_last]
        · exact congrFun hyA l
      · rwa [dotProduct_mulVec] at hyb

/-- **The Farkas lemma, variant (iii)**, any finite column type: either `A *ᵥ x ≤ b` has a
solution, or a nonnegative combination of the rows reads `0 ≤ negative`. -/
theorem farkas_iii {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ K) (b : ι → K) :
    (∃ x, A *ᵥ x ≤ b) ∨ ∃ y, 0 ≤ y ∧ y ᵥ* A = 0 ∧ y ⬝ᵥ b < 0 := by
  set e := Fintype.equivFin κ
  rcases farkas_iii_fin _ (A.submatrix id e.symm) b with ⟨x', hx'⟩ | ⟨y, hy0, hyA, hyb⟩
  · left
    refine ⟨x' ∘ e, ?_⟩
    have h : A.submatrix id e.symm *ᵥ x' = A *ᵥ (x' ∘ e) := by
      funext i
      change ∑ k, A i (e.symm k) * x' k = ∑ k, A i k * x' (e k)
      rw [← e.symm.sum_comp (fun k => A i k * x' (e k))]
      simp
    rwa [h] at hx'
  · right
    refine ⟨y, hy0, funext fun k => ?_, hyb⟩
    have := congrFun hyA (e k)
    simpa [vecMul, dotProduct] using this

/-- The system for variant (ii): `A` stacked over `-1`. -/
def stackNeg {ι κ : Type} [DecidableEq κ] (A : Matrix ι κ K) : Matrix (ι ⊕ κ) κ K :=
  Matrix.of fun r k => match r with
    | Sum.inl i => A i k
    | Sum.inr k' => if k' = k then -1 else 0

/-- **The Farkas lemma, variant (ii)**, one of the two holds: `A *ᵥ x ≤ b` has a nonnegative
solution, or there is `y ≥ 0` with `Aᵀ *ᵥ y ≥ 0` and `b ⬝ᵥ y < 0`. -/
theorem farkas_ii_or {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ K) (b : ι → K) :
    (∃ x, 0 ≤ x ∧ A *ᵥ x ≤ b) ∨ ∃ y, 0 ≤ y ∧ 0 ≤ Aᵀ *ᵥ y ∧ b ⬝ᵥ y < 0 := by
  classical
  rcases farkas_iii (stackNeg A) (Sum.elim b 0) with ⟨x, hx⟩ | ⟨y, hy0, hyA, hyb⟩
  · left
    refine ⟨x, fun k => ?_, fun i => ?_⟩
    · have := hx (Sum.inr k)
      simpa [stackNeg, mulVec, dotProduct] using this
    · have := hx (Sum.inl i)
      simpa [stackNeg, mulVec, dotProduct] using this
  · right
    refine ⟨y ∘ Sum.inl, fun i => hy0 (Sum.inl i), fun k => ?_, ?_⟩
    · have h := congrFun hyA k
      simp only [vecMul, dotProduct, stackNeg, Fintype.sum_sum_type, of_apply, Pi.zero_apply,
        mul_ite, mul_neg, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
      rw [mulVec_transpose]
      have hk := hy0 (Sum.inr k)
      simp only [Pi.zero_apply] at hk ⊢
      simp only [vecMul, dotProduct, Function.comp_apply]
      linarith
    · simpa [dotProduct, Fintype.sum_sum_type, mul_comm] using hyb

/-- **The Farkas lemma, variant (ii)**, not both: a nonnegative solution of `A *ᵥ x ≤ b` and
`y ≥ 0` with `Aᵀ *ᵥ y ≥ 0` give `b ⬝ᵥ y ≥ 0`. -/
theorem farkas_ii_not_both {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ K) (b : ι → K)
    (x : κ → K) (hx0 : 0 ≤ x) (hAx : A *ᵥ x ≤ b) (y : ι → K) (hy0 : 0 ≤ y) (hAy : 0 ≤ Aᵀ *ᵥ y) :
    0 ≤ b ⬝ᵥ y := by
  rw [mulVec_transpose] at hAy
  calc 0 ≤ (y ᵥ* A) ⬝ᵥ x := dotProduct_nonneg_of_nonneg hAy hx0
    _ = y ⬝ᵥ (A *ᵥ x) := (dotProduct_mulVec y A x).symm
    _ ≤ y ⬝ᵥ b := dotProduct_le_dotProduct_of_nonneg_left hAx hy0
    _ = b ⬝ᵥ y := dotProduct_comm _ _

/-- **The Farkas lemma** (inequality form): exactly one of the two systems has a solution,
`A *ᵥ x ≤ b` with `x ≥ 0`, or `Aᵀ *ᵥ y ≥ 0` with `y ≥ 0` and `b ⬝ᵥ y < 0`. -/
theorem farkas {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ K) (b : ι → K) :
    Xor (∃ x, 0 ≤ x ∧ A *ᵥ x ≤ b) (∃ y, 0 ≤ y ∧ 0 ≤ Aᵀ *ᵥ y ∧ b ⬝ᵥ y < 0) := by
  have hnb : ¬((∃ x, 0 ≤ x ∧ A *ᵥ x ≤ b) ∧ ∃ y, 0 ≤ y ∧ 0 ≤ Aᵀ *ᵥ y ∧ b ⬝ᵥ y < 0) := by
    rintro ⟨⟨x, hx0, hAx⟩, ⟨y, hy0, hAy, hby⟩⟩
    exact absurd (farkas_ii_not_both A b x hx0 hAx y hy0 hAy) (not_le.mpr hby)
  rcases farkas_ii_or A b with h | h
  · exact Or.inl ⟨h, fun h' => hnb ⟨h, h'⟩⟩
  · exact Or.inr ⟨h, fun h' => hnb ⟨h', h⟩⟩

/-- **Weak duality** (Matoušek and Gärtner, Proposition 6.1.1): the value of a feasible solution
is at most the dual value of feasible prices. -/
theorem weak_duality {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ K) (b : ι → K)
    (c : κ → K) (x : κ → K) (hx0 : 0 ≤ x) (hAx : A *ᵥ x ≤ b) (y : ι → K) (hy0 : 0 ≤ y)
    (hAy : c ≤ Aᵀ *ᵥ y) : c ⬝ᵥ x ≤ b ⬝ᵥ y := by
  rw [mulVec_transpose] at hAy
  calc c ⬝ᵥ x ≤ (y ᵥ* A) ⬝ᵥ x := dotProduct_le_dotProduct_of_nonneg_right hAy hx0
    _ = y ⬝ᵥ (A *ᵥ x) := (dotProduct_mulVec y A x).symm
    _ ≤ y ⬝ᵥ b := dotProduct_le_dotProduct_of_nonneg_left hAx hy0
    _ = b ⬝ᵥ y := dotProduct_comm _ _

/-- The system behind strong duality: variables `(x, y)`, rows `A *ᵥ x ≤ b`, `-Aᵀ *ᵥ y ≤ -c` and
`-c ⬝ᵥ x + b ⬝ᵥ y ≤ 0`. -/
def dualitySystem {ι κ : Type} (A : Matrix ι κ K) (b : ι → K) (c : κ → K) :
    Matrix ((ι ⊕ κ) ⊕ Unit) (κ ⊕ ι) K :=
  Matrix.of fun r col => match r, col with
    | Sum.inl (Sum.inl i), Sum.inl k => A i k
    | Sum.inl (Sum.inl _), Sum.inr _ => 0
    | Sum.inl (Sum.inr _), Sum.inl _ => 0
    | Sum.inl (Sum.inr k), Sum.inr i => -A i k
    | Sum.inr _, Sum.inl k => -c k
    | Sum.inr _, Sum.inr i => b i

/-- The right-hand side of `dualitySystem`. -/
def dualityRhs {ι κ : Type} (b : ι → K) (c : κ → K) : (ι ⊕ κ) ⊕ Unit → K
  | Sum.inl (Sum.inl i) => b i
  | Sum.inl (Sum.inr k) => -c k
  | Sum.inr _ => 0

/-- **Strong duality**, when both programs are feasible: there are a feasible `x` and feasible
prices `y` with `c ⬝ᵥ x = b ⬝ᵥ y`. -/
theorem strong_duality_of_feasible {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ K)
    (b : ι → K) (c : κ → K) (hP : ∃ x, 0 ≤ x ∧ A *ᵥ x ≤ b) (hD : ∃ y, 0 ≤ y ∧ c ≤ Aᵀ *ᵥ y) :
    ∃ x y, 0 ≤ x ∧ A *ᵥ x ≤ b ∧ 0 ≤ y ∧ c ≤ Aᵀ *ᵥ y ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  rcases farkas_ii_or (dualitySystem A b c) (dualityRhs b c) with
    ⟨z, hz0, hz⟩ | ⟨w, hw0, hwG, hwh⟩
  · have hx : A *ᵥ (z ∘ Sum.inl) ≤ b := fun i => by
      have := hz (Sum.inl (Sum.inl i))
      simpa [dualitySystem, dualityRhs, mulVec, dotProduct, Fintype.sum_sum_type] using this
    have hy : c ≤ Aᵀ *ᵥ (z ∘ Sum.inr) := fun k => by
      have := hz (Sum.inl (Sum.inr k))
      simp only [dualitySystem, dualityRhs, mulVec, dotProduct, Fintype.sum_sum_type, of_apply,
        zero_mul, Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib,
        neg_le_neg_iff] at this
      simpa [mulVec_transpose, vecMul, dotProduct, mul_comm] using this
    have hgap : b ⬝ᵥ (z ∘ Sum.inr) ≤ c ⬝ᵥ (z ∘ Sum.inl) := by
      have := hz (Sum.inr ())
      simp only [dualitySystem, dualityRhs, mulVec, dotProduct, Fintype.sum_sum_type, of_apply,
        neg_mul, Finset.sum_neg_distrib, Function.comp_apply] at this ⊢
      linarith
    have hx0 : 0 ≤ z ∘ Sum.inl := fun k => hz0 (Sum.inl k)
    have hy0 : 0 ≤ z ∘ Sum.inr := fun i => hz0 (Sum.inr i)
    exact ⟨_, _, hx0, hx, hy0, hy,
      le_antisymm (weak_duality A b c _ hx0 hx _ hy0 hy) hgap⟩
  · exfalso
    set u : ι → K := fun i => w (Sum.inl (Sum.inl i)) with hu
    set v : κ → K := fun k => w (Sum.inl (Sum.inr k)) with hv
    set t : K := w (Sum.inr ()) with ht
    have hu0 : 0 ≤ u := fun i => hw0 _
    have hv0 : 0 ≤ v := fun k => hw0 _
    have ht0 : 0 ≤ t := hw0 _
    rw [mulVec_transpose] at hwG
    have hcolx : ∀ k, t * c k ≤ (u ᵥ* A) k := fun k => by
      have := hwG (Sum.inl k)
      simp only [dualitySystem, vecMul, dotProduct, Fintype.sum_sum_type, of_apply,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, mul_neg,
        Finset.univ_unique, Finset.sum_singleton] at this
      simp only [hu, ht, vecMul, dotProduct]
      linarith
    have hcoly : ∀ i, (A *ᵥ v) i ≤ t * b i := fun i => by
      have := hwG (Sum.inr i)
      simp only [dualitySystem, vecMul, dotProduct, Fintype.sum_sum_type, of_apply,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, mul_neg,
        Finset.univ_unique, Finset.sum_singleton, Finset.sum_neg_distrib] at this
      simp only [hv, ht, mulVec, dotProduct]
      simp only [mul_comm (A i _)]
      linarith
    have hgap : b ⬝ᵥ u < c ⬝ᵥ v := by
      simp only [dualityRhs, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
        Finset.sum_singleton, zero_mul, add_zero, neg_mul, Finset.sum_neg_distrib] at hwh
      simp only [hu, hv, dotProduct]
      linarith
    have h1 : t * (c ⬝ᵥ v) ≤ (u ᵥ* A) ⬝ᵥ v := by
      rw [← smul_eq_mul, ← smul_dotProduct]
      exact dotProduct_le_dotProduct_of_nonneg_right (fun k => by simpa using hcolx k) hv0
    have h2 : u ⬝ᵥ (A *ᵥ v) ≤ u ⬝ᵥ (t • b) :=
      dotProduct_le_dotProduct_of_nonneg_left (fun i => by simpa using hcoly i) hu0
    rw [← dotProduct_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm u b] at *
    rcases ht0.lt_or_eq with htpos | ht0'
    · have : c ⬝ᵥ v ≤ b ⬝ᵥ u := le_of_mul_le_mul_left (h1.trans h2) htpos
      linarith
    · obtain ⟨x0, hx00, hAx0⟩ := hP
      obtain ⟨y0, hy00, hAy0⟩ := hD
      rw [← ht0'] at hcolx hcoly
      have hbu : 0 ≤ b ⬝ᵥ u :=
        farkas_ii_not_both A b x0 hx00 hAx0 u hu0
          (by rw [mulVec_transpose]; exact fun k => by simpa using hcolx k)
      have hcv : c ⬝ᵥ v ≤ 0 := by
        rw [mulVec_transpose] at hAy0
        calc c ⬝ᵥ v ≤ (y0 ᵥ* A) ⬝ᵥ v := dotProduct_le_dotProduct_of_nonneg_right hAy0 hv0
          _ = y0 ⬝ᵥ (A *ᵥ v) := (dotProduct_mulVec y0 A v).symm
          _ ≤ y0 ⬝ᵥ 0 :=
            dotProduct_le_dotProduct_of_nonneg_left (fun i => by simpa using hcoly i) hy00
          _ = 0 := dotProduct_zero y0
      linarith

/-- A feasible program whose value is bounded above has feasible prices: otherwise the Farkas
lemma on the dual system gives a ray `d ≥ 0` with `A *ᵥ d ≤ 0` and `c ⬝ᵥ d > 0`, along which the
value grows past every bound. -/
theorem dual_feasible_of_bounded {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ K)
    (b : ι → K) (c : κ → K) (hP : ∃ x, 0 ≤ x ∧ A *ᵥ x ≤ b)
    (hB : ∃ M, ∀ x, 0 ≤ x → A *ᵥ x ≤ b → c ⬝ᵥ x ≤ M) : ∃ y, 0 ≤ y ∧ c ≤ Aᵀ *ᵥ y := by
  rcases farkas_ii_or (-Aᵀ) (-c) with ⟨y, hy0, hy⟩ | ⟨d, hd0, hAd, hcd⟩
  · refine ⟨y, hy0, fun k => ?_⟩
    have := hy k
    simp only [neg_mulVec, Pi.neg_apply, neg_le_neg_iff] at this
    exact this
  · exfalso
    obtain ⟨x0, hx00, hAx0⟩ := hP
    obtain ⟨M, hM⟩ := hB
    rw [transpose_neg, transpose_transpose, neg_mulVec] at hAd
    rw [neg_dotProduct, neg_neg_iff_pos] at hcd
    set s : K := max 0 ((M - c ⬝ᵥ x0 + 1) / (c ⬝ᵥ d)) with hs
    have hs0 : 0 ≤ s := le_max_left _ _
    have hs1 : M - c ⬝ᵥ x0 + 1 ≤ s * (c ⬝ᵥ d) :=
      (div_le_iff₀ hcd).mp (le_max_right _ _)
    have hfeas0 : 0 ≤ x0 + s • d := fun k => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have h1 := hx00 k
      have h2 := hd0 k
      simp only [Pi.zero_apply] at h1 h2
      exact add_nonneg h1 (mul_nonneg hs0 h2)
    have hfeas : A *ᵥ (x0 + s • d) ≤ b := fun i => by
      rw [mulVec_add, mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := hAx0 i
      have h2 : (A *ᵥ d) i ≤ 0 := by simpa using hAd i
      nlinarith
    have := hM _ hfeas0 hfeas
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at this
    linarith

/-- **Strong duality**, for a feasible program whose value is bounded above: there are a feasible
`x` and feasible prices `y` with `c ⬝ᵥ x = b ⬝ᵥ y`. -/
theorem strong_duality_of_bounded {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ K)
    (b : ι → K) (c : κ → K) (hP : ∃ x, 0 ≤ x ∧ A *ᵥ x ≤ b)
    (hB : ∃ M, ∀ x, 0 ≤ x → A *ᵥ x ≤ b → c ⬝ᵥ x ≤ M) :
    ∃ x y, 0 ≤ x ∧ A *ᵥ x ≤ b ∧ 0 ≤ y ∧ c ≤ Aᵀ *ᵥ y ∧ c ⬝ᵥ x = b ⬝ᵥ y :=
  strong_duality_of_feasible A b c hP (dual_feasible_of_bounded A b c hP hB)

/-- **Whenever an optimal solution exists, such prices exist**: for an optimal `xs` there are
prices `y ≥ 0` with `Aᵀ *ᵥ y ≥ c` and `c ⬝ᵥ xs = b ⬝ᵥ y`. -/
theorem prices_exist_of_optimal {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ K)
    (b : ι → K) (c : κ → K) (xs : κ → K) (hx0 : 0 ≤ xs) (hAx : A *ᵥ xs ≤ b)
    (hopt : ∀ x, 0 ≤ x → A *ᵥ x ≤ b → c ⬝ᵥ x ≤ c ⬝ᵥ xs) :
    ∃ y, 0 ≤ y ∧ c ≤ Aᵀ *ᵥ y ∧ c ⬝ᵥ xs = b ⬝ᵥ y := by
  obtain ⟨x, y, hx0', hAx', hy0, hAy, heq⟩ :=
    strong_duality_of_bounded A b c ⟨xs, hx0, hAx⟩ ⟨_, hopt⟩
  refine ⟨y, hy0, hAy, le_antisymm (weak_duality A b c xs hx0 hAx y hy0 hAy) ?_⟩
  rw [← heq]
  exact hopt x hx0' hAx'

end AlgoDesign.LP
