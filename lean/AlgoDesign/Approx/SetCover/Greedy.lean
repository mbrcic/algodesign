/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.Approx.SetCover.Basic

/-!
# Greedy set cover: the start and the step

`start` refuses an instance with an element that lies in no set, naming the lowest one, and
otherwise starts with nothing chosen and no price. `step` stops when every element is covered;
otherwise it compares the sets not yet chosen, takes the one with the lowest cost per newly
covered element, a tie going to the lowest set index (`State.best`), and gives each element it
newly covers that cost as its price (`State.add`). This is the plain loop of Williamson and
Shmoys, Algorithm 1.2, p. 25, and of Kleinberg and Tardos, p. 613; the tie rule is the
convention of Cormen et al., Exercise 35.3-1.

`start_valid` and `add_valid` show the start valid and every step keeping it valid; `run_covers`
that the run covers every element, and `pick_lowest` the tie rule.
-/

@[expose] public section

namespace AlgoDesign.Approx.SetCover

open Finset

namespace Instance

/-- An instance from lists: `n` elements, set `j` the elements of `sets[j]` below `n`, its cost
`cost[j]` (0 if missing). -/
def ofLists (n : ℕ) (sets : List (List ℕ)) (cost : List ℚ) : Instance where
  n := n
  m := sets.length
  sets j := ((sets[j]).filterMap fun e => if h : e < n then some ⟨e, h⟩ else none).toFinset
  cost j := cost.getD j 0

end Instance

/-- **The start**: an element that lies in no set, the lowest one, or the state with nothing
chosen and no price. -/
def start (I : Instance) : Except ℕ State :=
  match I.inNoSet with
  | e :: _ => .error e
  | [] => .ok ⟨I, [], fun _ => none⟩

namespace State

variable (s : State)

/-- The least cost per newly covered element among the sets that cover something new. -/
def bestRatio (h : (cand s.inst.sets s.chosen.toFinset).Nonempty) : ℚ :=
  (cand s.inst.sets s.chosen.toFinset).inf' h (ratio s.inst.sets s.inst.cost s.chosen.toFinset)

lemma bestRatio_nonempty (h : (cand s.inst.sets s.chosen.toFinset).Nonempty) :
    ((cand s.inst.sets s.chosen.toFinset).filter fun j =>
      ratio s.inst.sets s.inst.cost s.chosen.toFinset j = s.bestRatio h).Nonempty := by
  obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' h
    (ratio s.inst.sets s.inst.cost s.chosen.toFinset)
  exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjeq.symm⟩⟩

/-- **The step's set**: the lowest-index set among the most cost-effective ones. -/
def best (h : (cand s.inst.sets s.chosen.toFinset).Nonempty) : Fin s.inst.m :=
  ((cand s.inst.sets s.chosen.toFinset).filter fun j =>
    ratio s.inst.sets s.inst.cost s.chosen.toFinset j = s.bestRatio h).min'
    (s.bestRatio_nonempty h)

/-- **Taking set `j`**: it joins the chosen sets, and each element it newly covers gets its cost
per newly covered element as its price. -/
def add (j : Fin s.inst.m) : State where
  inst := s.inst
  chosen := s.chosen ++ [j]
  price e := if e ∈ newly s.inst.sets s.chosen.toFinset j
    then some (ratio s.inst.sets s.inst.cost s.chosen.toFinset j) else s.price e

end State

/-- **One step**: stop when every element is covered; otherwise compare the sets not yet chosen
and take the most cost-effective one, a tie going to the lowest index. -/
def step (s : State) : Step :=
  if s.coveredNow = univ then .done
  else if h : (cand s.inst.sets s.chosen.toFinset).Nonempty then
    .take (s.add (s.best h)) (univ \ s.chosen.toFinset).card
  else .done

/-! ### The tie rule -/

/-- The step's set covers something new and is a most cost-effective set ... -/
lemma best_spec (s : State) (h : (cand s.inst.sets s.chosen.toFinset).Nonempty) :
    s.best h ∈ cand s.inst.sets s.chosen.toFinset ∧
      ∀ k ∈ cand s.inst.sets s.chosen.toFinset,
        ratio s.inst.sets s.inst.cost s.chosen.toFinset (s.best h) ≤
          ratio s.inst.sets s.inst.cost s.chosen.toFinset k := by
  have hmem := Finset.min'_mem _ (s.bestRatio_nonempty h)
  rw [Finset.mem_filter] at hmem
  refine ⟨hmem.1, fun k hk => ?_⟩
  unfold State.best
  rw [hmem.2]
  exact Finset.inf'_le _ hk

/-- ... with ties broken to the lowest index. -/
theorem pick_lowest (s : State) (h : (cand s.inst.sets s.chosen.toFinset).Nonempty)
    (k : Fin s.inst.m) (hk : k ∈ cand s.inst.sets s.chosen.toFinset)
    (heq : ratio s.inst.sets s.inst.cost s.chosen.toFinset k =
      ratio s.inst.sets s.inst.cost s.chosen.toFinset (s.best h)) : s.best h ≤ k := by
  have hmem := Finset.min'_mem _ (s.bestRatio_nonempty h)
  rw [Finset.mem_filter] at hmem
  apply Finset.min'_le
  rw [Finset.mem_filter]
  exact ⟨hk, heq.trans hmem.2⟩

/-! ### The start is valid, and every step keeps it valid -/

/-- An element without a price, on a valid state: every element not yet covered. -/
lemma price_eq_none (s : State) (hv : Valid s) {e : Fin s.inst.n}
    (he : e ∉ s.coveredNow) : s.price e = none := by
  cases hp : s.price e with
  | none => rfl
  | some p =>
    exfalso
    obtain ⟨k, hk, hnew, -⟩ := hv.1.2.1 e p (by simp [hp])
    apply he
    simp only [State.coveredNow, covered, Finset.mem_biUnion, List.mem_toFinset]
    exact ⟨s.chosen[k], List.getElem_mem hk, (Finset.mem_sdiff.mp hnew).1⟩

/-- **The start is valid**: nothing is covered, nothing is chosen and nothing has a price. -/
theorem start_valid (I : Instance) (s : State) (h : start I = .ok s) : Valid s := by
  unfold start at h
  split at h
  · cases h
  · cases h
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro e he
      simp [State.coveredNow, covered] at he
    · intro e p hp
      simp at hp
    · simp [State.priceOf, State.chosenCost]
    · intro k hk
      simp at hk

/-- The start is a state of the instance it was given. -/
theorem start_stores (I : Instance) (s : State) (h : start I = .ok s) : s.inst = I := by
  unfold start at h
  split at h
  · cases h
  · cases h; rfl

lemma toFinset_append_singleton {k : ℕ} (L : List (Fin k)) (j : Fin k) :
    (L ++ [j]).toFinset = insert j L.toFinset := by
  ext i; simp

lemma take_append_singleton {k : ℕ} (L : List (Fin k)) (j : Fin k) {i : ℕ}
    (hi : i ≤ L.length) : ((L ++ [j]).take i).toFinset = (L.take i).toFinset := by
  rw [List.take_append_of_le_length hi]

/-- **Every step keeps the state valid**: taking a most cost-effective set that covers something
new. -/
theorem add_valid (s : State) (hv : Valid s) (j : Fin s.inst.m)
    (hj : j ∈ cand s.inst.sets s.chosen.toFinset)
    (hmin : ∀ k ∈ cand s.inst.sets s.chosen.toFinset,
      ratio s.inst.sets s.inst.cost s.chosen.toFinset j ≤
        ratio s.inst.sets s.inst.cost s.chosen.toFinset k) :
    Valid (s.add j) := by
  have hpw : ∀ e, e ∉ s.coveredNow → s.price e = none := fun _ he => price_eq_none s hv he
  obtain ⟨⟨hpriced, hw, hsum⟩, hmce⟩ := hv
  have hNne := (mem_cand _).mp hj
  have hNcov : ∀ e ∈ newly s.inst.sets s.chosen.toFinset j, e ∉ s.coveredNow := fun e he hc =>
    Finset.disjoint_left.mp (disjoint_covered_newly s.inst.sets _ j) hc he
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · -- every covered element has a price
    change ∀ e : Fin s.inst.n, e ∈ covered s.inst.sets (s.chosen ++ [j]).toFinset →
      (if e ∈ newly s.inst.sets s.chosen.toFinset j
        then some (ratio s.inst.sets s.inst.cost s.chosen.toFinset j) else s.price e).isSome
    intro e he
    rw [toFinset_append_singleton, covered_insert] at he
    split_ifs with heN
    · rfl
    · rcases Finset.mem_union.mp he with he | he
      · exact hpriced e he
      · exact absurd he heN
  · -- a priced element's price is its share of the set that covered it
    change ∀ e : Fin s.inst.n, ∀ p ∈ (if e ∈ newly s.inst.sets s.chosen.toFinset j
        then some (ratio s.inst.sets s.inst.cost s.chosen.toFinset j) else s.price e),
      ∃ k, ∃ h : k < (s.chosen ++ [j]).length,
        e ∈ newly s.inst.sets ((s.chosen ++ [j]).take k).toFinset (s.chosen ++ [j])[k] ∧
          p = ratio s.inst.sets s.inst.cost ((s.chosen ++ [j]).take k).toFinset
            (s.chosen ++ [j])[k]
    intro e p hp
    split_ifs at hp with heN
    · refine ⟨s.chosen.length, by simp, ?_⟩
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rw [take_append_singleton _ _ le_rfl, List.take_length]
      exact ⟨heN, (Option.mem_some_iff.mp hp).symm⟩
    · obtain ⟨k, hk, hnew, hpk⟩ := hw e p hp
      refine ⟨k, by simp; omega, ?_⟩
      rw [List.getElem_append_left hk, take_append_singleton _ _ hk.le]
      exact ⟨hnew, hpk⟩
  · -- the prices sum to the chosen sets' cost
    change ∑ e : Fin s.inst.n, (if e ∈ newly s.inst.sets s.chosen.toFinset j
        then some (ratio s.inst.sets s.inst.cost s.chosen.toFinset j) else s.price e).getD 0 =
      ((s.chosen ++ [j]).map s.inst.cost).sum
    have hcard : (((newly s.inst.sets s.chosen.toFinset j).card : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr hNne).ne'
    have hzero : ∀ e ∈ newly s.inst.sets s.chosen.toFinset j, (s.price e).getD 0 = 0 := by
      intro e he
      rw [hpw e (hNcov e he)]; rfl
    have hpOf : ∀ e, (if e ∈ newly s.inst.sets s.chosen.toFinset j
        then some (ratio s.inst.sets s.inst.cost s.chosen.toFinset j) else s.price e).getD 0 =
          if e ∈ newly s.inst.sets s.chosen.toFinset j
          then ratio s.inst.sets s.inst.cost s.chosen.toFinset j else (s.price e).getD 0 := by
      intro e; split_ifs <;> rfl
    rw [Finset.sum_congr rfl fun e _ => hpOf e, Finset.sum_ite]
    have hsplit := Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin s.inst.n))
      (· ∈ newly s.inst.sets s.chosen.toFinset j) fun e => (s.price e).getD 0
    rw [Finset.sum_congr rfl fun e he => hzero e (Finset.mem_filter.mp he).2,
      Finset.sum_const_zero, zero_add] at hsplit
    have hsum' : ∑ e, (s.price e).getD 0 = (s.chosen.map s.inst.cost).sum := hsum
    rw [hsum'] at hsplit
    have hfilt : (univ.filter fun e => e ∈ newly s.inst.sets s.chosen.toFinset j) =
        newly s.inst.sets s.chosen.toFinset j := by ext; simp
    rw [hsplit, hfilt, Finset.sum_const, nsmul_eq_mul, ratio, mul_div_cancel₀ _ hcard]
    simp [add_comm]
  · -- each chosen set was the most cost-effective when it was taken
    change ∀ k (h : k < (s.chosen ++ [j]).length),
      (s.chosen ++ [j])[k] ∈ cand s.inst.sets ((s.chosen ++ [j]).take k).toFinset ∧
        ∀ i ∈ cand s.inst.sets ((s.chosen ++ [j]).take k).toFinset,
          ratio s.inst.sets s.inst.cost ((s.chosen ++ [j]).take k).toFinset (s.chosen ++ [j])[k] ≤
            ratio s.inst.sets s.inst.cost ((s.chosen ++ [j]).take k).toFinset i
    intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_or_ge k s.chosen.length with hlt | hge
    · rw [List.getElem_append_left hlt, take_append_singleton _ _ hlt.le]
      exact hmce k hlt
    · have hk' : k = s.chosen.length := by omega
      subst hk'
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rw [take_append_singleton _ _ le_rfl, List.take_length]
      exact ⟨hj, hmin⟩

/-- What a step that takes a set did: it added the step's set, and compared the sets not yet
chosen. -/
lemma step_eq_take {s s' : State} {c : ℕ} (h : step s = .take s' c) :
    ∃ hc : (cand s.inst.sets s.chosen.toFinset).Nonempty,
      s' = s.add (s.best hc) ∧ c = (univ \ s.chosen.toFinset).card := by
  unfold step at h
  split_ifs at h with h1 h2
  · cases h
    exact ⟨h2, rfl, rfl⟩

/-- **Every step keeps the state valid.** -/
theorem step_keeps (s s' : State) (c : ℕ) (hv : Valid s) (h : step s = .take s' c) : Valid s' := by
  obtain ⟨hc, rfl, -⟩ := step_eq_take h
  exact add_valid s hv _ (best_spec s hc).1 (best_spec s hc).2

/-- A step keeps the instance. -/
theorem step_stores (s s' : State) (c : ℕ) (h : step s = .take s' c) : s'.inst = s.inst := by
  obtain ⟨hc, rfl, -⟩ := step_eq_take h
  rfl

/-! ### The cost of a step -/

/-- The chosen sets of a state whose sets were each the most cost-effective are all different. -/
lemma nodup_of_mostCostEffective {s : State} (h : MostCostEffective s) : s.chosen.Nodup := by
  rw [List.nodup_iff_getElem?_ne_getElem?]
  intro i k hik hk
  have hi : i < s.chosen.length := by omega
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hk]
  intro heq
  have hnot := not_mem_of_cand s.inst.sets (h k hk).1
  apply hnot
  simp only [State.before, List.mem_toFinset]
  rw [← Option.some_injective _ heq]
  exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩

/-- **One step per chosen set**: a step that does not stop takes one set more. -/
theorem step_length (s s' : State) (c : ℕ) (h : step s = .take s' c) :
    s'.chosen.length = s.chosen.length + 1 := by
  obtain ⟨hc, rfl, -⟩ := step_eq_take h
  simp [State.add]

/-- **Each comparing the remaining sets**: on a valid state a step compares every set not yet
chosen, once each. -/
theorem step_compared (s s' : State) (c : ℕ) (hv : Valid s) (h : step s = .take s' c) :
    c = s.inst.m - s.chosen.length := by
  obtain ⟨hc, -, rfl⟩ := step_eq_take h
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    List.toFinset_card_of_nodup (nodup_of_mostCostEffective hv.2)]

/-! ### The run covers every element -/

/-- A step that takes a set covers at least one element more. -/
lemma step_covers_more {s s' : State} {c : ℕ} (h : step s = .take s' c) :
    s'.inst = s.inst ∧ s.coveredNow.card < s'.coveredNow.card := by
  obtain ⟨hc, rfl, -⟩ := step_eq_take h
  refine ⟨rfl, ?_⟩
  change s.coveredNow.card < (covered s.inst.sets (s.chosen ++ [s.best hc]).toFinset).card
  rw [toFinset_append_singleton, covered_insert,
    Finset.card_union_of_disjoint (disjoint_covered_newly _ _ _)]
  have := Finset.card_pos.mpr ((mem_cand _).mp (best_spec s hc).1)
  unfold State.coveredNow
  omega

/-- A step that stops, when every element lies in some set, leaves every element covered. -/
lemma step_done_covered {s : State} (h : step s = .done) (hcov : ∀ e, ∃ j, e ∈ s.inst.sets j) :
    s.coveredNow = univ := by
  unfold step at h
  split_ifs at h with h1 h2
  · exact h1
  · rw [Finset.eq_univ_iff_forall]
    intro e
    by_contra he
    obtain ⟨j, hj⟩ := hcov e
    exact h2 ⟨j, (mem_cand _).mpr ⟨e, Finset.mem_sdiff.mpr ⟨hj, he⟩⟩⟩

/-- Each step of a run covers an element more, until every element is covered. -/
lemma run_progress (o : Ops) (ho : o.step = step) :
    ∀ (fuel : ℕ) (s : State), (∀ e, ∃ j, e ∈ s.inst.sets j) →
      (o.run fuel s).inst = s.inst ∧ ((o.run fuel s).coveredNow.card = s.inst.n ∨
        s.coveredNow.card + fuel ≤ (o.run fuel s).coveredNow.card) := by
  intro fuel
  induction fuel with
  | zero => intro s _; exact ⟨rfl, Or.inr (by simp [Ops.run])⟩
  | succ fuel ih =>
    intro s hcov
    cases hs : step s with
    | done =>
      have hrun : o.run (fuel + 1) s = s := by simp [Ops.run, ho, hs]
      rw [hrun]
      refine ⟨rfl, Or.inl ?_⟩
      rw [step_done_covered hs hcov, Finset.card_univ, Fintype.card_fin]
    | take s' c =>
      have hrun : o.run (fuel + 1) s = o.run fuel s' := by simp [Ops.run, ho, hs]
      rw [hrun]
      obtain ⟨hinst, hlt⟩ := step_covers_more hs
      have hcov' : ∀ e, ∃ j, e ∈ s'.inst.sets j := by rw [hinst]; exact hcov
      obtain ⟨h1, h2⟩ := ih s' hcov'
      refine ⟨h1.trans hinst, ?_⟩
      rcases h2 with h2 | h2
      · exact Or.inl (h2.trans (congrArg Instance.n hinst))
      · exact Or.inr (by omega)

/-- **The run covers every element**, when every element lies in some set: one step per element
is enough, since each step covers at least one element more. -/
theorem run_covers (o : Ops) (ho : o.step = step) (s : State)
    (hcov : ∀ e, ∃ j, e ∈ s.inst.sets j) :
    (o.run s.inst.n s).inst = s.inst ∧ (o.run s.inst.n s).coveredNow = univ := by
  obtain ⟨hinst, h⟩ := run_progress o ho s.inst.n s hcov
  have hn := congrArg Instance.n hinst
  refine ⟨hinst, Finset.eq_univ_of_card _ ?_⟩
  have hle := Finset.card_le_univ (o.run s.inst.n s).coveredNow
  rw [Fintype.card_fin] at hle ⊢
  omega

/-- A run keeps the state valid, for every procedure that meets its obligations. -/
theorem run_valid (o : Ops) :
    ∀ (fuel : ℕ) (s : State), o.Valid s → o.Valid (o.run fuel s) := by
  intro fuel
  induction fuel with
  | zero => intro s hv; exact hv
  | succ fuel ih =>
    intro s hv
    cases hs : o.step s with
    | done => simp only [Ops.run, hs]; exact hv
    | take s' c =>
      simp only [Ops.run, hs]
      exact ih s' (o.stepKeeps s s' c hv hs)

/-! ### The start refuses an element that lies in no set -/

/-- The start refuses exactly when some element lies in no set, and names the lowest one. -/
theorem start_reports (I : Instance) :
    match start I with
    | .error e => I.inNoSet.head? = some e
    | .ok _ => I.inNoSet = [] := by
  cases h : I.inNoSet with
  | nil => simp [start, h]
  | cons e t => simp [start, h]

/-- When the start answers, every element lies in some set. -/
lemma start_ok_covers {I : Instance} {s : State} (h : start I = .ok s) :
    ∀ e, ∃ j, e ∈ I.sets j := by
  unfold start at h
  split at h
  · cases h
  · rename_i hnil
    intro e
    by_contra hne
    simp only [not_exists] at hne
    have : e.val ∈ I.inNoSet := by
      simp only [Instance.inNoSet, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq]
      exact ⟨e, hne, rfl⟩
    rw [hnil] at this
    simp at this

end AlgoDesign.Approx.SetCover
