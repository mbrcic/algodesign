/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.Approx.Tour.Basic
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Finset.Card

/-!
# Tours of a metric: Hierholzer's walk

Hierholzer's method on a multigraph whose edge `k` is `E[k]` (Jungnickel, *Graphs, Networks and
Algorithms*, p. 42): walk from the start along unused edges until stuck, taking the lowest-numbered
unused edge at the current point (`walk`); then, while a point on the walk has an unused edge, take
the last such point, walk from it until stuck, and splice that walk in at it (`splice`).

On a multigraph without loops whose points all have even degree, every walk ends where it began
(the unused degrees keep their parity except at the two ends), so the result is a closed walk
(`hierholzer_closed`) that uses each edge at most once (`hierholzer_trail`) and visits every point
the edges join to the start (`hierholzer_covers`); its cost is the cost of the edges it uses
(`walkCost_of_trail`).
-/

@[expose] public section

namespace AlgoDesign.Approx.Tour

open Finset

variable (E : List (ℕ × ℕ))

/-- Edge `k`'s two ends, `(0, 0)` beyond the edges. -/
def edgeAt (k : ℕ) : ℕ × ℕ := E.getD k (0, 0)

/-- Edge `k` touches point `v`. -/
def Touches (k v : ℕ) : Prop := (edgeAt E k).1 = v ∨ (edgeAt E k).2 = v

instance (k v : ℕ) : Decidable (Touches E k v) := by unfold Touches; infer_instance

/-- Edge `k` joins `a` and `b`, either way round. -/
def JoinsEnds (k a b : ℕ) : Prop := edgeAt E k = (a, b) ∨ edgeAt E k = (b, a)

/-- **The lowest-numbered unused edge at `v`**, or none. -/
def pick (used : Finset ℕ) (v : ℕ) : Option ℕ :=
  (List.range E.length).find? fun k => decide (k ∉ used ∧ Touches E k v)

/-- The end of edge `k` other than `v`. -/
def other (k v : ℕ) : ℕ := if (edgeAt E k).1 = v then (edgeAt E k).2 else (edgeAt E k).1

/-- **Walk from `v` along unused edges until stuck**, at most `fuel` steps: the points after `v`,
the edges taken, and the edges used at the end. -/
def walk : ℕ → Finset ℕ → ℕ → List ℕ × List ℕ × Finset ℕ
  | 0, used, _ => ([], [], used)
  | fuel + 1, used, v =>
    match pick E used v with
    | none => ([], [], used)
    | some k =>
      let r := walk fuel (insert k used) (other E k v)
      (other E k v :: r.1, k :: r.2.1, r.2.2)

/-- The position of the last point of `P` with an unused edge, or none. -/
def lastFree (used : Finset ℕ) (P : List ℕ) : Option ℕ :=
  (List.range P.length).reverse.find? fun p => (pick E used (P.getD p 0)).isSome

/-- **Splice walks in** while a point of the walk has an unused edge, at most `fuel` times: from
the last such point, walk until stuck and splice the new walk in at it. -/
def splice : ℕ → List ℕ × List ℕ × Finset ℕ → List ℕ × List ℕ × Finset ℕ
  | 0, st => st
  | fuel + 1, (P, es, used) =>
    match lastFree E used P with
    | none => (P, es, used)
    | some p =>
      let v := P.getD p 0
      let r := walk E E.length used v
      splice fuel (P.take p ++ v :: r.1 ++ P.drop (p + 1), es.take p ++ r.2.1 ++ es.drop p, r.2.2)

/-- **Hierholzer's method** from `start`: the walk's points and the edges it takes, in order. -/
def hierholzer (start : ℕ) : List ℕ × List ℕ :=
  let r := walk E E.length ∅ start
  let s := splice E (E.length + 1) (start :: r.1, r.2.1, r.2.2)
  (s.1, s.2.1)

/-! ### The trail -/

/-- **A trail**: the points `P` and the edges `es` alternate, each edge joining the points beside
it. -/
def Trail : List ℕ → List ℕ → Prop
  | [_], [] => True
  | a :: b :: P, k :: es => JoinsEnds E k a b ∧ Trail (b :: P) es
  | _, _ => False

variable {E}

lemma pick_some {used : Finset ℕ} {v k : ℕ} (h : pick E used v = some k) :
    k < E.length ∧ k ∉ used ∧ Touches E k v := by
  unfold pick at h
  have hk := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [decide_eq_true_eq] at hp
  exact ⟨List.mem_range.mp hk, hp⟩

lemma pick_none {used : Finset ℕ} {v : ℕ} (h : pick E used v = none) :
    ∀ k < E.length, k ∉ used → ¬ Touches E k v := by
  intro k hk hu ht
  unfold pick at h
  have := List.find?_eq_none.mp h k (List.mem_range.mpr hk)
  simp only [decide_eq_true_eq, not_and] at this
  exact this hu ht

lemma joinsEnds_other {k v : ℕ} (h : Touches E k v) : JoinsEnds E k v (other E k v) := by
  unfold JoinsEnds other
  rcases h with h | h
  · simp only [h, ite_true]
    left; ext <;> simp [h]
  · by_cases h1 : (edgeAt E k).1 = v
    · simp only [h1, ite_true]; left; ext <;> simp [h1]
    · simp only [h1, ite_false]; right; ext <;> simp [h]

lemma touches_iff_of_joinsEnds {k a b : ℕ} (h : JoinsEnds E k a b) (x : ℕ) :
    Touches E k x ↔ x = a ∨ x = b := by
  unfold Touches
  rcases h with h | h <;> rw [h] <;> constructor <;> rintro (h | h) <;> simp_all [eq_comm]

variable (E) in
/-- No edge is a loop. -/
def NoLoops : Prop := ∀ k < E.length, (edgeAt E k).1 ≠ (edgeAt E k).2

variable (E) in
/-- The unused edges at `v`. -/
def unusedAt (used : Finset ℕ) (v : ℕ) : Finset ℕ :=
  (range E.length).filter fun k => k ∉ used ∧ Touches E k v

variable (E) in
/-- **Every point has even degree.** -/
def EvenDegrees : Prop := ∀ v, Even (unusedAt E ∅ v).card

variable (E) in
/-- How many edges are unused. -/
def unusedCount (used : Finset ℕ) : ℕ := (range E.length \ used).card

lemma card_unusedAt_insert {used : Finset ℕ} {k : ℕ} (hk : k < E.length) (hu : k ∉ used)
    (v : ℕ) :
    (unusedAt E (insert k used) v).card + (if Touches E k v then 1 else 0) =
      (unusedAt E used v).card := by
  have heq : unusedAt E (insert k used) v = (unusedAt E used v).erase k := by
    ext x
    simp only [unusedAt, mem_filter, mem_range, mem_insert, not_or, mem_erase]
    tauto
  rw [heq]
  split_ifs with ht
  · rw [card_erase_of_mem (by simp [unusedAt, hk, hu, ht])]
    have : 0 < (unusedAt E used v).card := card_pos.mpr ⟨k, by simp [unusedAt, hk, hu, ht]⟩
    omega
  · rw [erase_eq_of_notMem (by simp [unusedAt, ht])]
    rfl

lemma unusedCount_union {used S : Finset ℕ} (hS : ∀ k ∈ S, k < E.length ∧ k ∉ used) :
    unusedCount E (used ∪ S) + S.card = unusedCount E used := by
  unfold unusedCount
  have hsub : S ⊆ range E.length \ used := fun k hk => by
    simp only [mem_sdiff, mem_range]; exact hS k hk
  have : range E.length \ (used ∪ S) = (range E.length \ used) \ S := by
    ext x; simp only [mem_sdiff, mem_union, not_or]; tauto
  rw [this, card_sdiff_of_subset hsub]
  have := card_le_card hsub
  omega

lemma pick_none_of_card {used : Finset ℕ} {v : ℕ} (h : (unusedAt E used v).card = 0) :
    pick E used v = none := by
  unfold pick
  rw [List.find?_eq_none]
  intro k hk
  simp only [decide_eq_true_eq]
  intro hc
  rw [card_eq_zero] at h
  have : k ∈ unusedAt E used v := by simp [unusedAt, List.mem_range.mp hk, hc.1, hc.2]
  simp [h] at this

lemma card_of_pick_none {used : Finset ℕ} {v : ℕ} (h : pick E used v = none) :
    (unusedAt E used v).card = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro k hk
  simp only [unusedAt, mem_filter, mem_range] at hk
  exact pick_none h k hk.1 hk.2.1 hk.2.2

lemma touches_of_joinsEnds_left {k a b : ℕ} (h : JoinsEnds E k a b) : Touches E k a :=
  (touches_iff_of_joinsEnds h a).mpr (Or.inl rfl)

/-- **One walk**: from `v`, with the unused degrees odd exactly at `s` and `v` (or nowhere, when
they are the same point), and fuel for every unused edge, the walk is a trail of unused edges that
ends at `s`, stuck, leaving every unused degree even. -/
theorem walk_spec (hE : NoLoops E) (s : ℕ) : ∀ (f : ℕ) (used : Finset ℕ) (v : ℕ),
    unusedCount E used ≤ f →
    (∀ x, (unusedAt E used x).card % 2 =
      ((if x = s then 1 else 0) + (if x = v then 1 else 0)) % 2) →
    Trail E (v :: (walk E f used v).1) (walk E f used v).2.1 ∧ (walk E f used v).2.1.Nodup ∧
      (∀ k ∈ (walk E f used v).2.1, k < E.length ∧ k ∉ used) ∧
      (walk E f used v).2.2 = used ∪ (walk E f used v).2.1.toFinset ∧
      (v :: (walk E f used v).1).getLast? = some s ∧
      (∀ x, Even (unusedAt E (walk E f used v).2.2 x).card) ∧
      pick E (walk E f used v).2.2 s = none := by
  intro f
  induction f with
  | zero =>
    intro used v hf hpar
    have hnone : ∀ x, (unusedAt E used x).card = 0 := by
      intro x
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro k hk
      simp only [unusedAt, mem_filter, mem_range] at hk
      have : k ∈ range E.length \ used := by simp [hk.1, hk.2.1]
      have := card_pos.mpr ⟨k, this⟩
      unfold unusedCount at hf
      omega
    have hv := hpar v
    rw [hnone v] at hv
    have hvs : v = s := by by_contra h; simp [h] at hv
    subst hvs
    refine ⟨trivial, List.nodup_nil, by simp [walk], by simp [walk], by simp [walk], ?_, ?_⟩
    · intro x; simp [walk, hnone x]
    · exact pick_none_of_card (hnone v)
  | succ f ih =>
    intro used v hf hpar
    cases hp : pick E used v with
    | none =>
      have hc := card_of_pick_none hp
      have hv := hpar v
      rw [hc] at hv
      have hvs : v = s := by by_contra h; simp [h] at hv
      subst hvs
      simp only [walk, hp]
      refine ⟨trivial, List.nodup_nil, by simp, by simp, by simp, ?_, by simp⟩
      intro x
      have := hpar x
      rw [Nat.even_iff]
      split_ifs at this <;> omega
    | some k =>
      obtain ⟨hk, hku, hkt⟩ := pick_some hp
      set v' := other E k v with hv'
      have hj : JoinsEnds E k v v' := joinsEnds_other hkt
      have hne : v ≠ v' := by
        intro h
        apply hE k hk
        rcases hj with h' | h' <;> rw [h'] <;> simp [h]
      have hcount : unusedCount E (insert k used) ≤ f := by
        have := unusedCount_union (used := used) (S := {k}) (by simpa using ⟨hk, hku⟩)
        rw [union_comm, ← insert_eq] at this
        simp only [card_singleton] at this
        omega
      have hpar' : ∀ x, (unusedAt E (insert k used) x).card % 2 =
          ((if x = s then 1 else 0) + (if x = v' then 1 else 0)) % 2 := by
        intro x
        have h1 := card_unusedAt_insert hk hku x
        have h2 := hpar x
        have ht := touches_iff_of_joinsEnds hj x
        by_cases hxv : x = v
        · have hxv' : x ≠ v' := fun h => hne (hxv ▸ h)
          rw [ite_eq_left_of_eq_true _ _ (eq_true (ht.mpr (Or.inl hxv)))] at h1
          rw [ite_eq_left_of_eq_true _ _ (eq_true hxv)] at h2
          rw [ite_eq_right_of_eq_false _ _ (eq_false hxv')]
          split_ifs at h2 ⊢ <;> omega
        · by_cases hxv' : x = v'
          · rw [ite_eq_left_of_eq_true _ _ (eq_true (ht.mpr (Or.inr hxv')))] at h1
            rw [ite_eq_right_of_eq_false _ _ (eq_false hxv)] at h2
            rw [ite_eq_left_of_eq_true _ _ (eq_true hxv')]
            split_ifs at h2 ⊢ <;> omega
          · have hnt : ¬ Touches E k x := fun h => by rcases ht.mp h with h | h <;> contradiction
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnt)] at h1
            rw [ite_eq_right_of_eq_false _ _ (eq_false hxv)] at h2
            rw [ite_eq_right_of_eq_false _ _ (eq_false hxv')]
            omega
      obtain ⟨htr, hnd, hks, hused, hlast, heven, hstuck⟩ := ih (insert k used) v' hcount hpar'
      simp only [walk, hp]
      refine ⟨⟨hj, htr⟩, ?_, ?_, ?_, ?_, heven, hstuck⟩
      · refine List.Nodup.cons ?_ hnd
        intro hm
        exact (hks k hm).2 (mem_insert_self k used)
      · intro k' hk'
        rcases List.mem_cons.mp hk' with rfl | hk'
        · exact ⟨hk, hku⟩
        · exact ⟨(hks k' hk').1, fun h => (hks k' hk').2 (mem_insert_of_mem h)⟩
      · rw [hused]
        ext x
        simp only [mem_union, mem_insert, List.mem_toFinset, List.mem_cons]
        tauto
      · simpa [List.getLast?_cons_cons] using hlast

lemma trail_single_iff {v : ℕ} {es : List ℕ} : Trail E [v] es ↔ es = [] := by
  cases es <;> simp [Trail]

lemma trail_length : ∀ {P es : List ℕ}, Trail E P es → P.length = es.length + 1
  | [_], [], _ => rfl
  | _ :: _ :: _, _ :: _, h => by
    simp only [List.length_cons, trail_length h.2]
  | [], _, h => by simp [Trail] at h
  | [_], _ :: _, h => by simp [Trail] at h
  | _ :: _ :: _, [], h => by simp [Trail] at h

lemma trail_append : ∀ (X : List ℕ) (v : ℕ) (Y e1 e2 : List ℕ),
    Trail E (X ++ [v]) e1 → Trail E (v :: Y) e2 → Trail E (X ++ v :: Y) (e1 ++ e2)
  | [], v, Y, e1, e2, h1, h2 => by
    rw [List.nil_append, trail_single_iff] at h1
    subst h1
    simpa using h2
  | [a], v, Y, k :: e1, e2, h1, h2 => by
    obtain ⟨hj, h1⟩ := h1
    rw [trail_single_iff] at h1
    subst h1
    exact ⟨hj, h2⟩
  | a :: b :: X, v, Y, k :: e1, e2, h1, h2 => by
    obtain ⟨hj, h1⟩ := h1
    exact ⟨hj, trail_append (b :: X) v Y e1 e2 h1 h2⟩
  | [_], _, _, [], _, h1, _ => by simp [Trail] at h1
  | _ :: _ :: _, _, _, [], _, h1, _ => by simp [Trail] at h1

lemma trail_split : ∀ (X : List ℕ) (v : ℕ) (Y es : List ℕ), Trail E (X ++ v :: Y) es →
    Trail E (X ++ [v]) (es.take X.length) ∧ Trail E (v :: Y) (es.drop X.length)
  | [], v, Y, es, h => by simpa [Trail] using h
  | [a], v, Y, k :: es, h => by
    obtain ⟨hj, h⟩ := h
    exact ⟨⟨hj, trivial⟩, by simpa using h⟩
  | a :: b :: X, v, Y, k :: es, h => by
    obtain ⟨hj, h⟩ := h
    obtain ⟨h1, h2⟩ := trail_split (b :: X) v Y es h
    exact ⟨⟨hj, h1⟩, by simpa using h2⟩
  | [_], _, _, [], h => by simp [Trail] at h
  | _ :: _ :: _, _, _, [], h => by simp [Trail] at h

/-- Every edge of a trail joins two of its points. -/
lemma trail_mem : ∀ {P es : List ℕ}, Trail E P es → ∀ k ∈ es, ∃ a ∈ P, ∃ b ∈ P, JoinsEnds E k a b
  | [_], [], _, _, hk => by simp at hk
  | a :: b :: P, k' :: es, h, k, hk => by
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨a, by simp, b, by simp, h.1⟩
    · obtain ⟨x, hx, y, hy, hj⟩ := trail_mem h.2 k hk
      exact ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, hj⟩
  | [], _, h, _, _ => by simp [Trail] at h
  | [_], _ :: _, h, _, _ => by simp [Trail] at h
  | _ :: _ :: _, [], h, _, _ => by simp [Trail] at h

variable (E) in
/-- The state of the splicing, from `start`: a closed trail from `start`, the edges it uses, and
every unused degree even. -/
structure SpliceInv (start : ℕ) (st : List ℕ × List ℕ × Finset ℕ) : Prop where
  head : st.1.head? = some start
  last : st.1.getLast? = some start
  trail : Trail E st.1 st.2.1
  nodup : st.2.1.Nodup
  lt : ∀ k ∈ st.2.1, k < E.length
  used : st.2.2 = st.2.1.toFinset
  even : ∀ x, Even (unusedAt E st.2.2 x).card

lemma lastFree_some {used : Finset ℕ} {P : List ℕ} {p : ℕ} (h : lastFree E used P = some p) :
    p < P.length ∧ (pick E used (P.getD p 0)).isSome := by
  unfold lastFree at h
  have hp := List.mem_of_find?_eq_some h
  have := List.find?_some h
  simp only [List.mem_reverse, List.mem_range] at hp
  exact ⟨hp, this⟩

lemma lastFree_none {used : Finset ℕ} {P : List ℕ} (h : lastFree E used P = none) :
    ∀ x ∈ P, pick E used x = none := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hx
  unfold lastFree at h
  have := List.find?_eq_none.mp h p (by simp [hp])
  simpa [List.getD_eq_getElem?_getD, hp] using this

lemma walk_ne_nil {f : ℕ} {used : Finset ℕ} {v k : ℕ} (hp : pick E used v = some k) (hf : 0 < f) :
    (walk E f used v).2.1 ≠ [] := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_lt hf
  simp [walk, hp]

lemma head?_append_cons (A : List ℕ) (v : ℕ) (X Y : List ℕ) :
    (A ++ v :: X).head? = (A ++ v :: Y).head? := by
  cases A <;> rfl

lemma getLast?_splice (A W B : List ℕ) (v : ℕ) (h : (v :: W).getLast? = some v) :
    (A ++ v :: W ++ B).getLast? = (A ++ v :: B).getLast? := by
  have h1 : (A ++ v :: W).getLast? = some v := by
    rw [List.getLast?_append, h]; rfl
  have h2 : (A ++ v :: B).getLast? = B.getLast?.or (some v) := by
    rw [← List.singleton_append, ← List.append_assoc, List.getLast?_append,
      List.getLast?_append]
    simp
  rw [List.getLast?_append, h1, h2]

/-- **The splicing**: from a closed trail from `start` with every unused degree even, and fuel
beyond the unused edges, the splicing ends with a closed trail from `start`, every unused degree
even, and no point of the trail with an unused edge. -/
theorem splice_spec (hE : NoLoops E) (start : ℕ) : ∀ (f : ℕ) (st : List ℕ × List ℕ × Finset ℕ),
    SpliceInv E start st → unusedCount E st.2.2 < f →
    SpliceInv E start (splice E f st) ∧
      ∀ x ∈ (splice E f st).1, pick E (splice E f st).2.2 x = none := by
  intro f
  induction f with
  | zero => intro st _ hf; omega
  | succ f ih =>
    rintro ⟨P, es, used⟩ hI hf
    have hIhead : P.head? = some start := hI.head
    have hIlast : P.getLast? = some start := hI.last
    have hItrail : Trail E P es := hI.trail
    have hInodup : es.Nodup := hI.nodup
    have hIlt : ∀ k ∈ es, k < E.length := hI.lt
    have hIused : used = es.toFinset := hI.used
    have hIeven : ∀ x, Even (unusedAt E used x).card := hI.even
    have hf' : unusedCount E used < f + 1 := hf
    cases hl : lastFree E used P with
    | none =>
      simp only [splice, hl]
      exact ⟨hI, lastFree_none hl⟩
    | some p =>
      simp only [splice, hl]
      obtain ⟨hpP, hfree⟩ := lastFree_some hl
      obtain ⟨k0, hk0⟩ := Option.isSome_iff_exists.mp hfree
      set v := P.getD p 0 with hv
      have hk0E := (pick_some hk0).1
      have hcount : unusedCount E used ≤ E.length := by
        unfold unusedCount; exact (card_le_card sdiff_subset).trans (by simp)
      have hpar : ∀ x, (unusedAt E used x).card % 2 =
          ((if x = v then 1 else 0) + (if x = v then 1 else 0)) % 2 := by
        intro x
        have := hIeven x
        rw [Nat.even_iff] at this
        rw [this]; split_ifs <;> rfl
      obtain ⟨htr, hnd, hks, hused, hlast, heven, -⟩ :=
        walk_spec hE v E.length used v hcount hpar
      set r := walk E E.length used v with hr
      have hrne : r.2.1 ≠ [] := walk_ne_nil hk0 (by omega)
      have hsplit : P = P.take p ++ v :: P.drop (p + 1) := by
        rw [hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpP, Option.getD_some,
          ← List.drop_eq_getElem_cons hpP, List.take_append_drop]
      have hAlen : (P.take p).length = p := by simp; omega
      have htrP := hItrail
      rw [hsplit] at htrP
      obtain ⟨hAv, hvB⟩ := trail_split (P.take p) v (P.drop (p + 1)) es htrP
      rw [hAlen] at hAv hvB
      have hAw := trail_append (P.take p) v r.1 _ _ hAv htr
      obtain ⟨C', hC'⟩ := List.getLast?_eq_some_iff.mp hlast
      have hC : P.take p ++ v :: r.1 = (P.take p ++ C') ++ [v] := by
        rw [List.append_assoc, ← hC']
      rw [hC] at hAw
      have hall := trail_append (P.take p ++ C') v (P.drop (p + 1)) _ _ hAw hvB
      have hnew : (P.take p ++ C') ++ v :: P.drop (p + 1) =
          P.take p ++ v :: r.1 ++ P.drop (p + 1) := by
        rw [← List.singleton_append, ← List.append_assoc, ← hC]
      rw [hnew] at hall
      have hdisj : ∀ k ∈ r.2.1, k ∉ es := fun k hk hes =>
        (hks k hk).2 (by rw [hIused]; exact List.mem_toFinset.mpr hes)
      have hperm : (es.take p ++ r.2.1 ++ es.drop p).Perm (es ++ r.2.1) := by
        conv => rhs; rw [← List.take_append_drop p es]
        rw [List.append_assoc, List.append_assoc]
        exact List.Perm.append_left _ List.perm_append_comm
      have hI' : SpliceInv E start
          (P.take p ++ v :: r.1 ++ P.drop (p + 1), es.take p ++ r.2.1 ++ es.drop p, r.2.2) := by
        refine ⟨?_, ?_, hall, ?_, ?_, ?_, heven⟩
        · change (P.take p ++ v :: r.1 ++ P.drop (p + 1)).head? = some start
          rw [List.append_assoc, List.cons_append, head?_append_cons _ _ _ (P.drop (p + 1)),
            ← hsplit, hIhead]
        · change (P.take p ++ v :: r.1 ++ P.drop (p + 1)).getLast? = some start
          rw [getLast?_splice _ _ _ _ hlast, ← hsplit, hIlast]
        · refine (List.Perm.nodup_iff hperm).mpr (List.nodup_append.mpr ⟨hInodup, hnd, ?_⟩)
          intro a ha b hb hab
          subst hab
          exact hdisj a hb ha
        · intro k hk
          rcases List.mem_append.mp ((hperm.mem_iff).mp hk) with hk | hk
          · exact hIlt k hk
          · exact (hks k hk).1
        · change r.2.2 = (es.take p ++ r.2.1 ++ es.drop p).toFinset
          rw [hused, hIused]
          ext x
          simp only [mem_union, List.mem_toFinset]
          rw [hperm.mem_iff, List.mem_append]
      have hless : unusedCount E r.2.2 < f := by
        have hu := unusedCount_union (used := used) (S := r.2.1.toFinset) (by
          intro k hk; exact hks k (List.mem_toFinset.mp hk))
        rw [← hused] at hu
        have : 0 < r.2.1.toFinset.card := card_pos.mpr ⟨_, List.mem_toFinset.mpr
          (List.head_mem hrne)⟩
        omega
      exact ih _ hI' hless

/-- Hierholzer's method ends in a closed trail from `start` on whose points every edge is used. -/
theorem hierholzer_spec (hE : NoLoops E) (hev : EvenDegrees E) (start : ℕ) :
    SpliceInv E start (splice E (E.length + 1)
      (start :: (walk E E.length ∅ start).1, (walk E E.length ∅ start).2.1,
        (walk E E.length ∅ start).2.2)) ∧
    ∀ x ∈ (hierholzer E start).1, ∀ k < E.length, Touches E k x → k ∈ (hierholzer E start).2 := by
  have hcount : unusedCount E ∅ ≤ E.length := by simp [unusedCount]
  have hpar : ∀ x, (unusedAt E ∅ x).card % 2 =
      ((if x = start then 1 else 0) + (if x = start then 1 else 0)) % 2 := by
    intro x
    have := hev x
    rw [Nat.even_iff] at this
    rw [this]; split_ifs <;> rfl
  obtain ⟨htr, hnd, hks, hused, hlast, heven, -⟩ := walk_spec hE start E.length ∅ start hcount hpar
  have hI : SpliceInv E start (start :: (walk E E.length ∅ start).1,
      (walk E E.length ∅ start).2.1, (walk E E.length ∅ start).2.2) := by
    refine ⟨rfl, hlast, htr, hnd, fun k hk => (hks k hk).1, ?_, heven⟩
    simp only [hused, empty_union]
  have hless : unusedCount E (walk E E.length ∅ start).2.2 < E.length + 1 := by
    have : unusedCount E (walk E E.length ∅ start).2.2 ≤ E.length := by
      unfold unusedCount; exact (card_le_card sdiff_subset).trans (by simp)
    omega
  obtain ⟨hI', hstuck⟩ := splice_spec hE start _ _ hI hless
  refine ⟨hI', fun x hx k hk ht => ?_⟩
  have hp := hstuck x hx
  by_contra hkn
  exact pick_none hp k hk (fun h => hkn (List.mem_toFinset.mp (hI'.used ▸ h))) ht

/-- **The walk is a trail**: consecutive points are joined by its edges, each edge of the
multigraph at most once. -/
theorem hierholzer_trail (hE : NoLoops E) (hev : EvenDegrees E) (start : ℕ) :
    Trail E (hierholzer E start).1 (hierholzer E start).2 ∧ (hierholzer E start).2.Nodup ∧
      ∀ k ∈ (hierholzer E start).2, k < E.length :=
  let h := (hierholzer_spec hE hev start).1
  ⟨h.trail, h.nodup, h.lt⟩

/-- **The walk ends where it started.** -/
theorem hierholzer_closed (hE : NoLoops E) (hev : EvenDegrees E) (start : ℕ) :
    (hierholzer E start).1.head? = some start ∧ (hierholzer E start).1.getLast? = some start :=
  let h := (hierholzer_spec hE hev start).1
  ⟨h.head, h.last⟩

/-- **The walk visits every point the edges join to the start.** -/
theorem hierholzer_covers (hE : NoLoops E) (hev : EvenDegrees E) (start v : ℕ)
    (hv : Relation.EqvGen (fun a b => (a, b) ∈ E) start v) : v ∈ (hierholzer E start).1 := by
  obtain ⟨hI, hall⟩ := hierholzer_spec hE hev start
  set P := (hierholzer E start).1
  have htr : Trail E P (hierholzer E start).2 := hI.trail
  have hstart : start ∈ P := by
    have := hI.head
    exact List.mem_of_mem_head? this
  have key : ∀ a b, (a, b) ∈ E → a ∈ P → b ∈ P := by
    intro a b hab ha
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hab
    have hedge : edgeAt E k = (a, b) := by
      simp [edgeAt, List.getD_eq_getElem?_getD, hk, hke]
    have hku := hall a ha k hk (by simp [Touches, hedge])
    obtain ⟨x, hx, y, hy, hj⟩ := trail_mem htr k hku
    rcases hj with h | h <;> rw [hedge] at h <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> assumption
  have key' : ∀ a b, (a, b) ∈ E → b ∈ P → a ∈ P := by
    intro a b hab hb
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hab
    have hedge : edgeAt E k = (a, b) := by
      simp [edgeAt, List.getD_eq_getElem?_getD, hk, hke]
    have hku := hall b hb k hk (by simp [Touches, hedge])
    obtain ⟨x, hx, y, hy, hj⟩ := trail_mem htr k hku
    rcases hj with h | h <;> rw [hedge] at h <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> assumption
  have hiff : ∀ a b, Relation.EqvGen (fun a b => (a, b) ∈ E) a b → (a ∈ P ↔ b ∈ P) := by
    intro a b h
    induction h with
    | rel a b hab => exact ⟨key a b hab, key' a b hab⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact (hiff start v hv).mp hstart

end AlgoDesign.Approx.Tour
