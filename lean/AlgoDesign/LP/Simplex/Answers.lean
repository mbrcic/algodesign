/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.LP.Simplex.Tableau

/-!
# The simplex method: the answers are right

Every state of a run is valid and well formed, and keeps the problem (`run_answer`). At the state
where the method stops:

* **optimal**: the dictionary's basic solution solves the equations, so the read-off point is
  feasible (its slack values are the basic solution's, never negative); the objective row has no
  negative entry, so the prices are non-negative and dual feasible; and both objective values are
  the tableau's value (`optimal_certified`);
* **unbounded**: the entering variable grows by `τ` and each basic variable moves by minus its
  row's entry times `τ`; no entry is positive, so every point along the ray is feasible, and the
  objective value grows by minus the objective row's entry per unit (`unbounded_ray`).
-/

@[expose] public section

namespace AlgoDesign.LP.Simplex

open Matrix

/-! ## Reading the equations on the decision variables -/

namespace Problem

variable (P : Duality.Problem)

/-- On a list `xs` that holds the decision values of `x`, constraint `i` of the equations is the
problem's left-hand side plus the slack value. -/
theorem eqMatrix_mulVec (xs : List ℚ) (x : Fin (P.n + P.m) → ℚ)
    (hx : ∀ j (hj : j < P.n), xs.getD j 0 = x ⟨j, by omega⟩) (i : Fin P.m) :
    (eqMatrix P *ᵥ x) i = P.lhs xs i + x ⟨P.n + i, by omega⟩ := by
  rw [mulVec, dotProduct, Fin.sum_univ_add, Duality.Problem.lhs, Duality.sum_range_eq_sum_fin]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [eqMatrix, of_apply, Fin.val_castAdd, start, Nat.add_one_ne_zero, ↓reduceIte,
      j.isLt, Nat.add_sub_cancel]
    rw [hx j j.isLt]
    rfl
  · rw [Finset.sum_eq_single i]
    · simp only [eqMatrix, of_apply, Fin.val_natAdd]
      rw [start_slack P i.isLt]
      simp only [↓reduceIte, one_mul]
      rfl
    · intro j _ hj
      simp only [eqMatrix, of_apply, Fin.val_natAdd]
      rw [start_slack P j.isLt]
      have : ¬ (i : ℕ) = j := fun h => hj (Fin.ext h).symm
      simp [this]
    · simp

/-- On a list `xs` that holds the decision values of `x`, the objective is the problem's
objective value. -/
theorem eqObj_dotProduct_eq (xs : List ℚ) (x : Fin (P.n + P.m) → ℚ)
    (hx : ∀ j (hj : j < P.n), xs.getD j 0 = x ⟨j, by omega⟩) :
    eqObj P ⬝ᵥ x = P.value xs := by
  rw [dotProduct, Fin.sum_univ_add, Duality.Problem.value, Duality.sum_range_eq_sum_fin]
  have h2 : ∑ i : Fin P.m, eqObj P (Fin.natAdd P.n i) * x (Fin.natAdd P.n i) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [eqObj, start]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [eqObj, Fin.val_castAdd, start, ↓reduceIte, j.isLt, neg_neg]
  rw [hx j j.isLt]
  rfl

end Problem

/-- The point `x + t · d` of two lists of `n` values, value by value. -/
theorem getD_along {x d : List ℚ} (t : ℚ) {j : ℕ} (hx : j < x.length) (hd : j < d.length) :
    (Problem.along x d t).getD j 0 = x.getD j 0 + t * d.getD j 0 := by
  simp [Problem.along, List.getD_eq_getElem?_getD, hx, hd]

/-- The objective value along a ray grows linearly. -/
theorem value_along (P : Duality.Problem) {x d : List ℚ} (hx : x.length = P.n)
    (hd : d.length = P.n) (t : ℚ) :
    P.value (Problem.along x d t) = P.value x + t * P.value d := by
  simp only [Duality.Problem.value, Duality.sum_range_eq_sum_fin]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [getD_along t (by omega) (by omega)]
  ring

/-- The point `x + 0 · d` is `x`. -/
theorem along_zero {x d : List ℚ} (h : x.length = d.length) : Problem.along x d 0 = x := by
  apply List.ext_getElem (by simp [Problem.along, h])
  intro j h1 h2
  simp [Problem.along]

/-! ## The run -/

/-- **Every answer of a run comes from a valid, well-formed state of the same problem** where the
step stops. -/
theorem run_answer (o : Ops) (ho : o.step = step) :
    ∀ (fuel : ℕ) (s : State) (out : Outcome), Valid s → WellFormed s →
      o.run fuel s = some out → ∃ t : State, t.prob = s.prob ∧ Valid t ∧ WellFormed t ∧
        ((step t = .optimal ∧ out = .optimal t.point t.prices) ∨
          ∃ e, step t = .unbounded e ∧ out = .unbounded t.point (t.ray e)) := by
  intro fuel
  induction fuel with
  | zero => intro s out _ _ h; cases h
  | succ fuel ih =>
    intro s out hv hw h
    simp only [Ops.run, ho] at h
    split at h
    · next hs =>
      cases h
      exact ⟨s, rfl, hv, hw, Or.inl ⟨hs, rfl⟩⟩
    · next e hs =>
      cases h
      exact ⟨s, rfl, hv, hw, Or.inr ⟨e, hs, rfl⟩⟩
    · next s' w hs =>
      obtain ⟨e, l, he, hl, rfl, -⟩ := step_eq_pivot hs
      obtain ⟨hv', hw'⟩ := s.pivot_valid hv hw he hl
      obtain ⟨t, ht, rest⟩ := ih _ out hv' hw' h
      exact ⟨t, ht, rest⟩

/-! ## The optimal answer -/

namespace State

variable (t : State)

@[simp] theorem point_length : t.point.length = t.prob.n := by simp [point]

@[simp] theorem prices_length : t.prices.length = t.prob.m := by simp [prices]

@[simp] theorem ray_length (e : ℕ) : (t.ray e).length = t.prob.n := by simp [ray]

/-- A price, read off the objective row. -/
theorem prices_getD {i : ℕ} (hi : i < t.prob.m) :
    t.prices.getD i 0 = t.entry 0 (t.prob.n + i) := by
  simp [prices, List.getD_eq_getElem?_getD, hi]

/-- The read-off point holds the dictionary's basic solution on the decision variables. -/
theorem point_getD {j : ℕ} (hj : j < t.prob.n) :
    t.point.getD j 0 = (t.toDict t.prob).bfs ⟨j, by omega⟩ := by
  simp [point, Bland.Dict.bfs, toDict, List.getD_eq_getElem?_getD, hj]

/-- **At an optimal tableau the read-off point and prices pass the duality certificate's check**:
the point is feasible, the prices are non-negative and dual feasible, and both objective values
are the tableau's value. -/
theorem optimal_certified (hv : Valid t) (hw : WellFormed t) (hopt : t.entering = none) :
    Duality.WellFormed ⟨t.prob, t.point, t.prices⟩ ∧ Duality.Valid ⟨t.prob, t.point, t.prices⟩ ∧
      t.prob.value t.point = t.prob.dualValue t.prices := by
  have hD := t.toDict_valid hv hw
  have hF := t.toDict_feasible hv hw
  have hsol := hD.bfs_sol
  have hobj := hD.obj_bfs
  have hX0 : ∀ k, 0 ≤ (t.toDict t.prob).bfs k := by
    intro k
    unfold Bland.Dict.bfs
    split_ifs with h
    · exact hF k h
    · exact le_rfl
  have h0 := (t.entering_eq_none).mp hopt
  refine ⟨⟨by simp, by simp, hw.1.1, hw.1.2⟩, ⟨⟨fun i hi => ?_, fun j hj => ?_⟩,
    fun i hi => ?_, fun j hj => ?_⟩, ?_⟩
  · change i < t.prob.m at hi
    change t.prob.lhs t.point i ≤ t.prob.b.getD i 0
    have h := congrFun hsol ⟨i, hi⟩
    rw [Problem.eqMatrix_mulVec _ t.point _ (fun j hj => t.point_getD hj)] at h
    have := hX0 ⟨t.prob.n + i, by omega⟩
    simp only [Problem.eqRhs] at h
    linarith
  · change j < t.prob.n at hj
    change 0 ≤ t.point.getD j 0
    rw [t.point_getD hj]
    exact hX0 _
  · change i < t.prob.m at hi
    change 0 ≤ t.prices.getD i 0
    rw [t.prices_getD hi]
    exact h0 _ (by unfold width; omega)
  · change j < t.prob.n at hj
    change t.prob.c.getD j 0 ≤ t.prob.weighted t.prices j
    have h := hv.2.1 0 (Nat.zero_le _) j (by unfold width; omega)
    simp only [↓reduceIte] at h
    have hwt : t.prob.weighted t.prices j = ((List.range t.prob.m).map fun i =>
        t.entry 0 (t.prob.n + i) * Problem.start t.prob (i + 1) j).sum := by
      unfold Duality.Problem.weighted
      congr 1
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      rw [t.prices_getD hi, mul_comm]
      simp [Problem.start, hj]
    have hs0 : Problem.start t.prob 0 j = -t.prob.c.getD j 0 := by simp [Problem.start, hj]
    have := h0 j (by unfold width; omega)
    rw [hwt]
    linarith
  · rw [← Problem.eqObj_dotProduct_eq _ _ _ (fun j hj => t.point_getD hj), hobj]
    change t.value = _
    rw [t.value_eq hv.2.1, Duality.Problem.dualValue, Duality.sum_range_eq_sum_fin, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [t.prices_getD i.isLt, mul_comm]
    rfl

/-! ## The unbounded answer -/

/-- **When no row limits the entering variable, the ray is unbounded**: the point is feasible,
every point along the ray is feasible, the objective value grows by a positive amount per unit,
and no solution is optimal. -/
theorem unbounded_ray (hv : Valid t) (hw : WellFormed t) {e : ℕ} (hs : step t = .unbounded e) :
    t.prob.Feasible t.point ∧ (t.ray e).length = t.prob.n ∧ 0 < t.prob.value (t.ray e) ∧
      (∀ τ : ℚ, 0 ≤ τ → t.prob.Feasible (Problem.along t.point (t.ray e) τ) ∧
        t.prob.value (Problem.along t.point (t.ray e) τ) =
          t.prob.value t.point + τ * t.prob.value (t.ray e)) ∧
      ∀ x', ¬ t.prob.Optimal x' := by
  obtain ⟨he, hl⟩ := step_eq_unbounded hs
  obtain ⟨heW, he0, -⟩ := (t.entering_eq_some).mp he
  have hcol := (t.leaving_eq_none).mp hl
  have heB := t.not_mem_basis hv.1 hw.2.1 he0
  have hD := t.toDict_valid hv hw
  let eF : Fin (t.prob.n + t.prob.m) := ⟨e, heW⟩
  have heD : eF ∉ (t.toDict t.prob).basis := by rw [mem_toDict]; exact heB
  -- the ray in all variables
  let X : ℚ → Fin (t.prob.n + t.prob.m) → ℚ := fun τ k =>
    if k.val ∈ t.basis then
      t.rhs (t.basis.idxOf k.val + 1) - t.entry (t.basis.idxOf k.val + 1) e * τ
    else if k.val = e then τ else 0
  have hx0 : ∀ τ, ∀ j ∉ (t.toDict t.prob).basis, j ≠ eF → X τ j = 0 := by
    intro τ j hj hje
    rw [mem_toDict] at hj
    have : ¬ j.val = e := fun h => hje (Fin.ext h)
    simp [X, hj, this]
  have hxe : ∀ τ, X τ eF = τ := by
    intro τ
    simp [X, eF, heB]
  have hsol : ∀ τ, Problem.eqMatrix t.prob *ᵥ X τ = Problem.eqRhs t.prob := by
    intro τ
    refine (hD.1 _).mpr fun i hi => ?_
    rw [Bland.Dict.row, Bland.Dict.sum_single _ _ heD (hx0 τ), hxe]
    rw [mem_toDict] at hi
    simp only [X, hi, ↓reduceIte, toDict]
    ring
  have hobj : ∀ τ, Problem.eqObj t.prob ⬝ᵥ X τ = t.value - t.entry 0 e * τ := by
    intro τ
    rw [hD.2 _ (hsol τ), Bland.Dict.obj, Bland.Dict.sum_single _ _ heD (hx0 τ), hxe]
    simp only [toDict]
    ring
  have hX0 : ∀ τ, 0 ≤ τ → ∀ k, 0 ≤ X τ k := by
    intro τ hτ k
    simp only [X]
    split_ifs with h1 h2
    · have h3 := hv.1.2.2.2 _ (idxOf_lt hw.2.1 h1)
      have h4 := hcol _ (idxOf_lt hw.2.1 h1)
      nlinarith
    · exact hτ
    · exact le_rfl
  have hpt : ∀ τ j (hj : j < t.prob.n),
      (Problem.along t.point (t.ray e) τ).getD j 0 = X τ ⟨j, by omega⟩ := by
    intro τ j hj
    rw [getD_along τ (by simp [hj]) (by simp [hj])]
    simp only [point, ray, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
      Option.map_some, Option.getD_some, X]
    by_cases hjB : j ∈ t.basis
    · have hje : j ≠ e := fun h => heB (h ▸ hjB)
      simp only [hjB, hje, ↓reduceIte]
      ring
    · by_cases hje : j = e
      · subst hje
        simp [hjB]
      · simp [hjB, hje]
  have hfeas : ∀ τ, 0 ≤ τ → t.prob.Feasible (Problem.along t.point (t.ray e) τ) := by
    intro τ hτ
    refine ⟨by simp [Problem.along], fun i hi => ?_, fun j hj => ?_⟩
    · have h := congrFun (hsol τ) ⟨i, hi⟩
      rw [Problem.eqMatrix_mulVec _ _ _ (hpt τ)] at h
      have := hX0 τ hτ ⟨t.prob.n + i, by omega⟩
      simp only [Problem.eqRhs] at h
      linarith
    · rw [hpt τ j hj]
      exact hX0 τ hτ _
  have hval : ∀ τ, t.prob.value (Problem.along t.point (t.ray e) τ) = t.value - t.entry 0 e * τ :=
    fun τ => by rw [← Problem.eqObj_dotProduct_eq _ _ _ (hpt τ), hobj τ]
  have h0 : Problem.along t.point (t.ray e) 0 = t.point := along_zero (by simp)
  have hlin := value_along t.prob (t.point_length) (t.ray_length e)
  have hx : t.prob.value t.point = t.value := by
    have := hval 0
    rwa [h0, mul_zero, sub_zero] at this
  have hd : t.prob.value (t.ray e) = -t.entry 0 e := by
    have := hval 1
    rw [hlin 1, hx] at this
    linarith
  refine ⟨h0 ▸ hfeas 0 le_rfl, by simp, by rw [hd]; linarith, fun τ hτ => ⟨hfeas τ hτ, hlin τ⟩,
    fun x' ⟨_, hmax⟩ => ?_⟩
  set τ : ℚ := max 0 ((t.prob.value x' - t.value + 1) / -t.entry 0 e) with hτ
  have hτ0 : 0 ≤ τ := le_max_left _ _
  have hτ1 : t.prob.value x' - t.value + 1 ≤ τ * -t.entry 0 e :=
    (div_le_iff₀ (by linarith)).mp (le_max_right _ _)
  have := hmax _ (hfeas τ hτ0)
  rw [hval τ] at this
  linarith

end State

/-! ## The promise, for every procedure with the library's start and step -/

/-- Every answer of `solve` on a shaped problem comes from a valid, well-formed state of that
problem where the step stops. -/
theorem solve_answer (o : Ops) (h1 : o.start = start) (h2 : o.step = step)
    {P : Duality.Problem} {fuel : ℕ} {out : Outcome} (hP : Problem.Shaped P)
    (h : o.solve fuel P = some out) (hout : ∀ rows, out ≠ .infeasibleOrigin rows) :
    ∃ t : State, t.prob = P ∧ Valid t ∧ WellFormed t ∧
      ((step t = .optimal ∧ out = .optimal t.point t.prices) ∨
        ∃ e, step t = .unbounded e ∧ out = .unbounded t.point (t.ray e)) := by
  unfold Ops.solve at h
  rw [h1] at h
  cases hs : start P with
  | error rows =>
    rw [hs] at h
    cases h
    exact absurd rfl (hout rows)
  | ok s =>
    rw [hs] at h
    obtain ⟨hv, hw⟩ := start_valid P s hP hs
    obtain ⟨t, ht, rest⟩ := run_answer o h2 fuel s out hv hw h
    obtain ⟨-, rfl⟩ := start_eq_ok hs
    exact ⟨t, ht, rest⟩

/-- **An optimal solution with dual prices that pass the certificate check**, for every procedure
with the library's start and step. -/
theorem certifiedOptimum_of (o : Ops) (h1 : o.start = start) (h2 : o.step = step) :
    o.CertifiedOptimum := by
  intro P fuel x y hP h
  obtain ⟨t, rfl, hv, hw, ⟨hst, hout⟩ | ⟨e, -, hout⟩⟩ :=
    solve_answer o h1 h2 hP h (fun _ h => by cases h)
  · cases hout
    exact t.optimal_certified hv hw (step_eq_optimal hst)
  · cases hout

/-- **Or an unbounded ray along which the objective value grows without limit**, for every
procedure with the library's start and step. -/
theorem rayUnbounded_of (o : Ops) (h1 : o.start = start) (h2 : o.step = step) :
    o.RayUnbounded := by
  intro P fuel x d hP h
  obtain ⟨t, rfl, hv, hw, ⟨-, hout⟩ | ⟨e, hst, hout⟩⟩ :=
    solve_answer o h1 h2 hP h (fun _ h => by cases h)
  · cases hout
  · cases hout
    exact t.unbounded_ray hv hw hst

end AlgoDesign.LP.Simplex
