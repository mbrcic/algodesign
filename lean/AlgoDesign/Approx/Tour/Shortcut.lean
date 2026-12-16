/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.Approx.Tour.Basic

/-!
# Tours of a metric: the shortcut

`shortcut` keeps each point's first visit on a walk and closes the result at the walk's first
point. By the triangle inequality no walk gets longer when points are skipped and its ends are kept
(`walkCost_sublist`), so the shortcut of a closed walk costs at most the walk (`shortcut_cost_le`),
and the shortcut of a closed walk from the depot through every point is a tour (proved for the
double tree's walk inside `doubleTree_isTour`).
-/

@[expose] public section

namespace AlgoDesign.Approx.Tour

open List

/-- The points of a walk at their first visit, skipping those in `seen`. -/
def firstVisits : List ℕ → List ℕ → List ℕ
  | _, [] => []
  | seen, v :: w => if v ∈ seen then firstVisits seen w else v :: firstVisits (v :: seen) w

/-- **The shortcut**: each point's first visit, then the walk's first point again. -/
def shortcut (w : List ℕ) : List ℕ := firstVisits [] w ++ w.take 1

variable {D : DistanceTable}

lemma firstVisits_sublist : ∀ (seen w : List ℕ), firstVisits seen w <+ w
  | _, [] => List.Sublist.slnil
  | seen, v :: w => by
    unfold firstVisits
    split_ifs
    · exact (firstVisits_sublist seen w).cons v
    · exact (firstVisits_sublist (v :: seen) w).cons_cons v

lemma mem_firstVisits : ∀ (seen w : List ℕ) (x : ℕ), x ∈ firstVisits seen w ↔ x ∈ w ∧ x ∉ seen
  | _, [], x => by simp [firstVisits]
  | seen, v :: w, x => by
    unfold firstVisits
    split_ifs with h
    · rw [mem_firstVisits seen w x]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨List.mem_cons_of_mem _ h1, h2⟩
      · rintro ⟨h1, h2⟩
        rcases List.mem_cons.mp h1 with rfl | h1
        · exact absurd h h2
        · exact ⟨h1, h2⟩
    · rw [List.mem_cons, mem_firstVisits (v :: seen) w x]
      simp only [List.mem_cons, not_or]
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr h1, h3⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl h1
        · by_cases hx : x = v
          · exact Or.inl hx
          · exact Or.inr ⟨h1, hx, h2⟩

lemma nodup_firstVisits : ∀ (seen w : List ℕ), (firstVisits seen w).Nodup
  | _, [] => List.nodup_nil
  | seen, v :: w => by
    unfold firstVisits
    split_ifs
    · exact nodup_firstVisits seen w
    · refine List.Nodup.cons ?_ (nodup_firstVisits (v :: seen) w)
      rw [mem_firstVisits]
      simp

/-- A point already seen, or on the walk, adds no first visit at the walk's end. -/
lemma firstVisits_append_seen : ∀ (seen w : List ℕ) (x : ℕ), (x ∈ seen ∨ x ∈ w) →
    firstVisits seen (w ++ [x]) = firstVisits seen w
  | seen, [], x, h => by
    simp only [List.not_mem_nil, or_false] at h
    simp [firstVisits, h]
  | seen, v :: w, x, h => by
    simp only [List.cons_append, firstVisits]
    split_ifs with hv
    · refine firstVisits_append_seen seen w x ?_
      rcases h with h | h
      · exact Or.inl h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl hv
        · exact Or.inr h
    · congr 1
      refine firstVisits_append_seen (v :: seen) w x ?_
      rcases h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl (List.mem_cons_self)
        · exact Or.inr h

lemma walkCost_nonneg (hD : D.Metric) : ∀ (w : List ℕ), (∀ x ∈ w, x < D.n) → 0 ≤ walkCost D w
  | [], _ => le_rfl
  | [_], _ => le_rfl
  | a :: b :: rest, h => by
    simp only [walkCost]
    have h1 := (hD.1 a b (h a (by simp)) (h b (by simp))).1
    have h2 := walkCost_nonneg hD (b :: rest) fun x hx => h x (List.mem_cons_of_mem _ hx)
    linarith

lemma walkCost_cons_cons (a b : ℕ) (rest : List ℕ) :
    walkCost D (a :: b :: rest) = D.d a b + walkCost D (b :: rest) := rfl

/-- Skipping points between the first and the last, with the ends kept, adds nothing: from any
point `a`, the step to the first point and the walk cost at most as much on the shorter walk. -/
lemma walkCost_sublist_from (hD : D.Metric) : ∀ (w u : List ℕ) (a : ℕ), a < D.n →
    u <+ w → u ≠ [] → u.getLast? = w.getLast? → (∀ x ∈ w, x < D.n) →
    D.d a (u.headD 0) + walkCost D u ≤ D.d a (w.headD 0) + walkCost D w
  | [], u, _, _, hs, hu, _, _ => absurd (List.sublist_nil.mp hs) hu
  | c :: w', u, a, ha, hs, hu, hl, hw => by
    have hc : c < D.n := hw c (by simp)
    have hw' : ∀ x ∈ w', x < D.n := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    rcases List.sublist_cons_iff.mp hs with hs | ⟨r, rfl, hr⟩
    · -- the first point `c` is skipped
      obtain ⟨u0, ur, rfl⟩ := List.exists_cons_of_ne_nil hu
      have hw'ne : w' ≠ [] := fun h => by simp [h] at hs
      obtain ⟨w0, ws, rfl⟩ := List.exists_cons_of_ne_nil hw'ne
      have hl' : (u0 :: ur).getLast? = (w0 :: ws).getLast? := by
        rw [hl]; simp [List.getLast?_cons_cons]
      have ih := walkCost_sublist_from hD (w0 :: ws) (u0 :: ur) c hc hs (by simp) hl' hw'
      have hu0 : u0 < D.n := hw' u0 (hs.subset (by simp))
      have htri := hD.2.2 a u0 c ha hu0 hc
      simp only [List.headD_cons, walkCost_cons_cons] at ih ⊢
      linarith
    · -- the first point `c` is kept
      simp only [List.headD_cons]
      by_cases hrn : r = []
      · subst hrn
        have := walkCost_nonneg hD (c :: w') hw
        simp only [walkCost]
        linarith
      · obtain ⟨r0, rs, rfl⟩ := List.exists_cons_of_ne_nil hrn
        have hw'ne : w' ≠ [] := fun h => by simp [h] at hr
        obtain ⟨w0, ws, rfl⟩ := List.exists_cons_of_ne_nil hw'ne
        have hl' : (r0 :: rs).getLast? = (w0 :: ws).getLast? := by
          simpa [List.getLast?_cons_cons] using hl
        have ih := walkCost_sublist_from hD (w0 :: ws) (r0 :: rs) c hc hr (by simp) hl' hw'
        simp only [List.headD_cons] at ih
        simp only [walkCost_cons_cons]
        linarith

/-- **Skipping points never lengthens a walk** with the same ends, under the triangle
inequality. -/
theorem walkCost_sublist (hD : D.Metric) {u w : List ℕ} (hs : u <+ w) (hu : u ≠ [])
    (hh : u.head? = w.head?) (hl : u.getLast? = w.getLast?) (hw : ∀ x ∈ w, x < D.n) :
    walkCost D u ≤ walkCost D w := by
  obtain ⟨a, us, rfl⟩ := List.exists_cons_of_ne_nil hu
  have hwne : w ≠ [] := fun h => by simp [h] at hh
  obtain ⟨b, ws, rfl⟩ := List.exists_cons_of_ne_nil hwne
  simp only [List.head?_cons, Option.some.injEq] at hh
  subst hh
  have ha : a < D.n := hw a (by simp)
  have := walkCost_sublist_from hD (a :: ws) (a :: us) a ha hs (by simp) hl hw
  simp only [List.headD_cons, hD.2.1 a ha] at this
  linarith

/-- **The shortcut of a closed walk costs at most the walk**, under the triangle inequality. -/
theorem shortcut_cost_le (hD : D.Metric) {w : List ℕ} (hne : w ≠ [])
    (hclosed : w.head? = w.getLast?) (hw : ∀ x ∈ w, x < D.n) :
    walkCost D (shortcut w) ≤ walkCost D w := by
  obtain ⟨a, ws, rfl⟩ := List.exists_cons_of_ne_nil hne
  have ha : a < D.n := hw a (by simp)
  by_cases hws : ws = []
  · subst hws
    simp [shortcut, firstVisits, walkCost, hD.2.1 a ha]
  · -- the walk is its body and its last point, which is `a` again
    have hlast : (a :: ws).getLast? = some a := by simpa using hclosed.symm
    have hget : (a :: ws).getLast (List.cons_ne_nil a ws) = a := by
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a ws)] at hlast
      exact Option.some.inj hlast
    obtain ⟨body, hbody⟩ : ∃ body, a :: ws = body ++ [a] := by
      refine ⟨(a :: ws).dropLast, ?_⟩
      conv => lhs; rw [← List.dropLast_append_getLast (List.cons_ne_nil a ws)]
      rw [hget]
    have hbody_ne : body ≠ [] := by
      intro h
      rw [h, List.nil_append, List.cons.injEq] at hbody
      exact hws hbody.2
    have hfv : firstVisits [] (a :: ws) = firstVisits [] body := by
      rw [hbody]
      refine firstVisits_append_seen [] body a (Or.inr ?_)
      obtain ⟨b0, bs, rfl⟩ := List.exists_cons_of_ne_nil hbody_ne
      simp only [List.cons_append, List.cons.injEq] at hbody
      simp [hbody.1]
    have hs : shortcut (a :: ws) <+ a :: ws := by
      rw [shortcut, hfv, List.take_one, List.head?_cons, Option.toList_some]
      conv => rhs; rw [hbody]
      exact (firstVisits_sublist [] body).append_right [a] |>.trans (List.Sublist.refl _)
    refine walkCost_sublist hD hs ?_ ?_ ?_ hw
    · simp [shortcut]
    · rw [shortcut, hfv]
      obtain ⟨b0, bs, rfl⟩ := List.exists_cons_of_ne_nil hbody_ne
      simp only [List.cons_append, List.cons.injEq] at hbody
      rw [← hbody.1]
      simp [firstVisits]
    · rw [hlast]; simp [shortcut]

end AlgoDesign.Approx.Tour
