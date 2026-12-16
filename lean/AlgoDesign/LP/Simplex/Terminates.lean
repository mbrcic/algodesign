/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.LP.Simplex.Answers

/-!
# The simplex method: with Bland's rule it terminates

Read as a dictionary (`State.toDict`), every tableau pivot of `step` is a pivot of Bland's rule in
the dictionary model of `Simplex/Bland.lean` (`State.pivot_blandStep`). The tableau's objective-row
entry is minus the dictionary's reduced cost, and its entry in the entering column is minus the
dictionary's coefficient, so

* the entering variable, the lowest-index variable with a negative objective-row entry, is the
  lowest-index nonbasic variable with a positive reduced cost (`BlandEnters`);
* the leaving row, the smallest ratio of right-hand side to a positive entry with ties to the
  lowest-index basic variable, gives the leaving variable of `BlandLeaves`;
* the new basis is the old one with the leaving variable replaced by the entering one.

A run that never stops would be an infinite run of Bland pivots through valid dictionaries from a
feasible start, which `Bland.bland_terminates` rules out (`terminates_of`).
-/

@[expose] public section

namespace AlgoDesign.LP.Simplex

/-- With no repeated variables, a variable is in the list with place `l` changed to `x` exactly
when it is `x`, or it was in the list and was not the variable at place `l`. -/
theorem mem_set_iff {L : List ℕ} (hnd : L.Nodup) {l : ℕ} (hl : l < L.length) (x k : ℕ) :
    k ∈ L.set l x ↔ k = x ∨ (k ≠ L[l] ∧ k ∈ L) := by
  constructor
  · intro h
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
    rw [List.getElem_set]
    by_cases hjl : l = j
    · simp [hjl]
    · simp only [hjl, ↓reduceIte]
      refine Or.inr ⟨fun h => hjl ?_, List.getElem_mem _⟩
      exact ((hnd.getElem_inj_iff).mp h).symm
  · rintro (rfl | ⟨hne, hk⟩)
    · exact List.mem_set hl k
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hk
      have hjl : l ≠ j := fun h => hne (by subst h; rfl)
      refine List.mem_iff_getElem.mpr ⟨j, by simpa using hj, ?_⟩
      rw [List.getElem_set]
      simp [hjl]

namespace State

variable (s : State)

/-- **A tableau pivot is a Bland pivot of the dictionaries**: the entering variable enters by
`BlandEnters`, constraint row `l`'s basic variable leaves by `BlandLeaves`, and the new basis is
the old one with that variable replaced. -/
theorem pivot_blandStep (hv : Valid s) (hw : WellFormed s) {P : Duality.Problem}
    (hP : s.prob = P) {e l : ℕ} (he : s.entering = some e) (hl : s.leaving e = some l) :
    ∃ eF lF, Bland.Step (s.toDict P) ((s.pivot l e).toDict P) eF lF := by
  subst hP
  have hB := hv.1
  have hlen := hw.2.1
  obtain ⟨heW, he0, hemin⟩ := (s.entering_eq_some).mp he
  obtain ⟨hlm, ha, hmin⟩ := s.leaving_eq_some hl
  have heB := s.not_mem_basis hB hlen he0
  have heW' : e < s.prob.n + s.prob.m := heW
  have hlB := getD_mem hlen hlm
  refine ⟨⟨e, heW'⟩, ⟨s.basis.getD l 0, basis_getD_lt hB hlen hlm⟩,
    ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩⟩
  · rw [mem_toDict]
    exact heB
  · change 0 < -s.entry 0 e
    linarith
  · intro j _ hj
    change 0 < -s.entry 0 j at hj
    change e ≤ j.val
    by_contra hlt
    have := hemin j (by omega)
    linarith
  · rw [mem_toDict]
    exact hlB
  · change -s.entry (s.basis.idxOf (s.basis.getD l 0) + 1) e < 0
    rw [idxOf_getD hB hlen hlm]
    linarith
  · intro i hi hq
    rw [mem_toDict] at hi
    have hr := idxOf_lt hlen hi
    change -s.entry (s.basis.idxOf i.val + 1) e < 0 at hq
    have hpos : 0 < s.entry (s.basis.idxOf i.val + 1) e := by linarith
    have hratio : ∀ (j : Fin (s.prob.n + s.prob.m)) (hj : j.val ∈ s.basis),
        (s.toDict s.prob).ratio ⟨e, heW'⟩ j = s.ratio e (s.basis.idxOf j.val) := by
      intro j _
      change -s.rhs (s.basis.idxOf j.val + 1) / -s.entry (s.basis.idxOf j.val + 1) e = _
      rw [neg_div_neg_eq]
      rfl
    rw [hratio _ hi, hratio _ hlB]
    simp only
    rw [idxOf_getD hB hlen hlm]
    obtain ⟨h1, h2⟩ := hmin _ hr hpos
    refine ⟨h1, fun h => ?_⟩
    have := h2 h
    rw [getD_idxOf hi] at this
    exact this
  · ext k
    simp only [mem_toDict, pivot_basis, Finset.mem_insert, Finset.mem_erase]
    rw [mem_set_iff hB.1 (by omega)]
    simp only [Fin.ext_iff, ne_eq]
    rw [getD_of_lt _ (by omega)]

end State

/-- A valid, well-formed state of problem `P` is a valid dictionary of `P`'s equations. -/
theorem toDict_valid_of {s : State} (hv : Valid s) (hw : WellFormed s) {P : Duality.Problem}
    (hP : s.prob = P) :
    (s.toDict P).Valid (Problem.eqMatrix P) (Problem.eqRhs P) (Problem.eqObj P) := by
  subst hP
  exact s.toDict_valid hv hw

/-- The states of a run from `s0`: each pivot leads to the next state. -/
def runStates (s0 : State) : ℕ → State
  | 0 => s0
  | t + 1 =>
    match step (runStates s0 t) with
    | .pivot s' _ => s'
    | _ => runStates s0 t

/-- A run that gives no answer within one step pivots. -/
theorem pivots_of_run_none (o : Ops) (h2 : o.step = step) {s : State}
    (h : o.run 1 s = none) : ∃ s' w, step s = .pivot s' w := by
  cases hs : step s with
  | optimal => simp [Ops.run, h2, hs] at h
  | unbounded e => simp [Ops.run, h2, hs] at h
  | pivot s' w => exact ⟨s', w, rfl⟩

/-- **With Bland's rule the method terminates**, for every procedure with the library's start and
step: a run that never stops would be an infinite run of Bland pivots through valid dictionaries
from a feasible start. -/
theorem terminates_of (o : Ops) (h1 : o.start = start) (h2 : o.step = step) : o.Terminates := by
  intro P hP hO
  have h0 : Problem.negativeRows P = [] := by
    unfold Problem.negativeRows
    rw [List.filter_eq_nil_iff]
    intro i hi
    simpa using hO i (List.mem_range.mp hi)
  let s0 : State := ⟨P, (List.range P.m).map (P.n + ·), Problem.startTableau P, 0⟩
  have hs0 : start P = .ok s0 := by simp [start, h0, s0]
  obtain ⟨hv0, hw0⟩ := start_valid P s0 hP hs0
  by_contra hno
  have hnone : ∀ fuel, o.run fuel s0 = none := by
    intro fuel
    have h := fun fuel => (not_exists.mp hno) fuel
    have := h fuel
    simp only [Ops.solve, h1, hs0, Option.isSome_iff_ne_none, ne_eq, not_not] at this
    exact this
  have key : ∀ t, (∀ fuel, o.run fuel (runStates s0 t) = none) ∧ Valid (runStates s0 t) ∧
      WellFormed (runStates s0 t) ∧ (runStates s0 t).prob = P := by
    intro t
    induction t with
    | zero => exact ⟨hnone, hv0, hw0, rfl⟩
    | succ t ih =>
      obtain ⟨hn, hv, hw, hp⟩ := ih
      obtain ⟨s', w, hs⟩ := pivots_of_run_none o h2 (hn 1)
      have hnext : runStates s0 (t + 1) = s' := by simp [runStates, hs]
      obtain ⟨e, l, he, hl, rfl, -⟩ := step_eq_pivot hs
      obtain ⟨hv', hw'⟩ := (runStates s0 t).pivot_valid hv hw he hl
      rw [hnext]
      refine ⟨fun fuel => ?_, hv', hw', hp⟩
      have := hn (fuel + 1)
      simpa [Ops.run, h2, hs] using this
  have hstep : ∀ t, ∃ eF lF,
      Bland.Step ((runStates s0 t).toDict P) ((runStates s0 (t + 1)).toDict P) eF lF := by
    intro t
    obtain ⟨hn, hv, hw, hp⟩ := key t
    obtain ⟨s', w, hs⟩ := pivots_of_run_none o h2 (hn 1)
    have hnext : runStates s0 (t + 1) = s' := by simp [runStates, hs]
    obtain ⟨e, l, he, hl, rfl, -⟩ := step_eq_pivot hs
    rw [hnext]
    exact (runStates s0 t).pivot_blandStep hv hw hp he hl
  exact Bland.bland_terminates (fun t => (runStates s0 t).toDict P)
    (fun t => toDict_valid_of (key t).2.1 (key t).2.2.1 (key t).2.2.2)
    (s0.toDict_feasible hv0 hw0) hstep

end AlgoDesign.LP.Simplex
