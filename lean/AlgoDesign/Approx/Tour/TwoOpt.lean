/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/

module

public import AlgoDesign.Approx.Tour.DoubleTree
public import AlgoDesign.Approx.Tour.Christofides

/-!
# 2-opt

Source: the chapter on approximation, "Can a heuristic keep the guarantee?"; Moore and Mertens, *The
Nature of Computation* (2011), p. 415.

From a closed tour `t₀ … t₍ₙ₋₁₎ t₀`, a 2-change at positions `i < j` (not `0` and `n - 1`
together) removes the edges after positions `i` and `j` and reverses the points between; its gain
is the cost it saves (`gain`). 2-opt takes the best improving 2-change, the largest gain, a tie
going to the lowest `(i, j)` (`bestMove`), until none improves (`twoOpt`, with fuel: each move saves
at least 1 on integer distances). No ratio of its own is claimed. On a metric, a 2-change shortens
the tour by its gain (`walkCost_applyMove`), so a run from a tour ends at a tour no worse than the
start (`twoOpt_le`) and keeps the double tree's 2 (`doubleTree_twoOpt_le_twice`) and Christofides'
3/2 (`christofides_twoOpt_le_threeHalves`, given the argued 3/2). That it ends where no 2-change
improves is stated and tested, not proved (`TwoOptLocal`).
-/

@[expose] public section

namespace AlgoDesign.Approx.Tour

/-- The gain of the 2-change at positions `i`, `j` of the open tour `t`. -/
def gain (D : DistanceTable) (t : List ℕ) (i j : ℕ) : ℤ :=
  let n := t.length
  let a := t.getD i 0
  let b := t.getD (i + 1) 0
  let c := t.getD j 0
  let e := t.getD ((j + 1) % n) 0
  D.d a b + D.d c e - D.d a c - D.d b e

/-- The 2-changes of an open tour of `n` points, in lexicographic order of `(i, j)`. -/
def pairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i =>
    ((List.range n).filter fun j => i + 2 ≤ j ∧ ¬ (i = 0 ∧ j = n - 1)).map (i, ·)

/-- **The best improving 2-change**: the largest positive gain, the first among ties. -/
def bestMove (D : DistanceTable) (t : List ℕ) : Option (ℕ × ℕ × ℤ) :=
  (pairs t.length).foldl (fun best p =>
    let g := gain D t p.1 p.2
    match best with
    | none => if 0 < g then some (p.1, p.2, g) else none
    | some (_, _, h) => if h < g then some (p.1, p.2, g) else best) none

/-- The 2-change at `i`, `j`: the points after position `i` up to position `j`, reversed. -/
def applyMove (t : List ℕ) (i j : ℕ) : List ℕ :=
  t.take (i + 1) ++ ((t.drop (i + 1)).take (j - i)).reverse ++ t.drop (j + 1)

/-- **2-opt** on the open tour `t`, at most `fuel` moves: the open tour at the end and the moves
made. -/
def twoOpt (D : DistanceTable) : ℕ → List ℕ → List ℕ × List (ℕ × ℕ × ℤ)
  | 0, t => (t, [])
  | fuel + 1, t =>
    match bestMove D t with
    | none => (t, [])
    | some (i, j, g) =>
      let r := twoOpt D fuel (applyMove t i j)
      (r.1, (i, j, g) :: r.2)

/-- Tested, not proved: from a tour, 2-opt with fuel for every unit of the tour's cost ends at a
tour no worse than the start (that part proved, `twoOpt_le`) on which no 2-change improves. -/
def TwoOptLocal : Prop :=
  ∀ D : DistanceTable, D.Metric → ∀ t, IsTour D t →
    let r := twoOpt D (walkCost D t).toNat t.dropLast
    IsTour D (r.1 ++ [0]) ∧ walkCost D (r.1 ++ [0]) ≤ walkCost D t ∧ bestMove D r.1 = none

variable {D : DistanceTable}

/-- A walk's cost splits where two walks meet: the first walk, the step between them, the second
walk. -/
lemma walkCost_append : ∀ (l m : List ℕ) (hl : l ≠ []) (hm : m ≠ []),
    walkCost D (l ++ m) = walkCost D l + D.d (l.getLast hl) (m.head hm) + walkCost D m
  | [], _, h, _ => absurd rfl h
  | [_], [], _, h => absurd rfl h
  | [y], x :: m, _, _ => by simp [walkCost]
  | y :: z :: l, m, _, hm => by
    have := walkCost_append (z :: l) m (List.cons_ne_nil _ _) hm
    rw [List.cons_append, List.cons_append, walkCost_cons_cons, ← List.cons_append, this,
      walkCost_cons_cons, List.getLast_cons_cons]
    ring

/-- On symmetric distances, a walk backwards costs what it costs forwards. -/
lemma walkCost_reverse : ∀ (l : List ℕ), (∀ a ∈ l, ∀ b ∈ l, D.d a b = D.d b a) →
    walkCost D l.reverse = walkCost D l
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: l, hs => by
    have ih := walkCost_reverse (b :: l) fun x hx y hy =>
      hs x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    have hrev : (a :: b :: l).reverse = (b :: l).reverse ++ [a] := List.reverse_cons
    rw [hrev, walkCost_append _ _ (by simp) (List.cons_ne_nil _ _), ih, List.getLast_reverse,
      walkCost_cons_cons]
    simp only [List.head_cons, List.head_cons]
    rw [hs b (by simp) a (by simp)]
    simp [walkCost]
    ring

/-- A 2-change keeps the points: it only reverses a stretch of them. -/
theorem applyMove_perm (t : List ℕ) {i j : ℕ} (hij : i ≤ j) : (applyMove t i j).Perm t := by
  have h : t.take (i + 1) ++ (t.drop (i + 1)).take (j - i) = t.take (j + 1) := by
    rw [← List.take_add]; congr 1; omega
  have hp := ((List.reverse_perm ((t.drop (i + 1)).take (j - i))).append_left
    (t.take (i + 1))).append_right (t.drop (j + 1))
  unfold applyMove
  refine hp.trans ?_
  rw [h, List.take_append_drop]

/-- A 2-change keeps the first point. -/
lemma applyMove_getD_zero (t : List ℕ) (i j : ℕ) : (applyMove t i j).getD 0 0 = t.getD 0 0 := by
  cases t with
  | nil => simp [applyMove]
  | cons x t => simp [applyMove]

/-- **A 2-change shortens the closed tour by its gain**, on symmetric distances: of the tour
`t₀ … t₍ₙ₋₁₎ t₀`, it removes the edges `(tᵢ, tᵢ₊₁)` and `(tⱼ, tⱼ₊₁)`, adds `(tᵢ, tⱼ)` and
`(tᵢ₊₁, tⱼ₊₁)`, and walks the points between backwards at the same cost. -/
theorem walkCost_applyMove {t : List ℕ} {i j : ℕ} (hs : ∀ a ∈ t, ∀ b ∈ t, D.d a b = D.d b a)
    (h0 : t.getD 0 0 = 0) (hij : i < j) (hj : j < t.length) :
    walkCost D (applyMove t i j ++ [0]) = walkCost D (t ++ [0]) - gain D t i j := by
  set A := t.take (i + 1) with hA
  set S := (t.drop (i + 1)).take (j - i) with hS
  set R := t.drop (j + 1) ++ [0] with hR
  have hAlen : A.length = i + 1 := by simp [hA]; omega
  have hSlen : S.length = j - i := by simp [hS]; omega
  have hA0 : A ≠ [] := by intro h; simp [h] at hAlen
  have hS0 : S ≠ [] := by intro h; simp [h] at hSlen; omega
  have hR0 : R ≠ [] := by simp [hR]
  have hSr0 : S.reverse ≠ [] := by simpa using hS0
  have htake : A ++ S = t.take (j + 1) := by
    rw [hA, hS, ← List.take_add]; congr 1; omega
  have hold : t ++ [0] = A ++ (S ++ R) := by
    rw [← List.append_assoc, htake, hR, ← List.append_assoc, List.take_append_drop]
  have hnew : applyMove t i j ++ [0] = A ++ (S.reverse ++ R) := by
    simp [applyMove, hA, hS, hR]
  have hsS : ∀ a ∈ S, ∀ b ∈ S, D.d a b = D.d b a := fun a ha b hb =>
    hs a (List.mem_of_mem_drop (List.mem_of_mem_take ha)) b
      (List.mem_of_mem_drop (List.mem_of_mem_take hb))
  -- the four points of the gain
  have ha : A.getLast hA0 = t.getD i 0 := by
    rw [List.getLast_eq_getElem]
    simp [hA, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < t.length)]
    congr 1; omega
  have hb : S.head hS0 = t.getD (i + 1) 0 := by
    rw [List.head_eq_getElem]
    simp [hS, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i + 1 < t.length)]
  have hc : S.getLast hS0 = t.getD j 0 := by
    rw [List.getLast_eq_getElem]
    simp [hS, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    congr 1; omega
  have he : R.head hR0 = t.getD ((j + 1) % t.length) 0 := by
    rcases Nat.lt_or_ge (j + 1) t.length with h | h
    · rw [Nat.mod_eq_of_lt h]
      have hd : t.drop (j + 1) ≠ [] := by simp; omega
      simp only [hR, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
      rw [List.head_append_of_ne_nil hd, List.head_eq_getElem, List.getElem_drop]
    · have h1 : j + 1 = t.length := by omega
      rw [h1, Nat.mod_self, h0]
      simp [hR, h1]
  rw [hold, hnew, walkCost_append _ _ hA0 (List.append_ne_nil_of_left_ne_nil hS0 _),
    walkCost_append _ _ hA0 (List.append_ne_nil_of_left_ne_nil hSr0 _),
    walkCost_append _ _ hS0 hR0, walkCost_append _ _ hSr0 hR0,
    List.head_append_of_ne_nil hS0, List.head_append_of_ne_nil hSr0, List.head_reverse,
    List.getLast_reverse, walkCost_reverse S hsS, ha, hb, hc, he]
  unfold gain
  ring

lemma mem_pairs {n i j : ℕ} (h : (i, j) ∈ pairs n) : i + 2 ≤ j ∧ j < n := by
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq] at h
  obtain ⟨a, -, b, ⟨hb, hab, -⟩, rfl, rfl⟩ := h
  exact ⟨hab, hb⟩

/-- What the best-move scan keeps: nothing, or a 2-change of the list with its gain, positive. -/
lemma bestMove_foldl (D : DistanceTable) (t : List ℕ) : ∀ (L : List (ℕ × ℕ))
    (acc : Option (ℕ × ℕ × ℤ)), (∀ p ∈ L, p ∈ pairs t.length) →
    (∀ i j g, acc = some (i, j, g) → (i, j) ∈ pairs t.length ∧ g = gain D t i j ∧ 0 < g) →
    ∀ i j g, L.foldl (fun best p =>
      let g := gain D t p.1 p.2
      match best with
      | none => if 0 < g then some (p.1, p.2, g) else none
      | some (_, _, h) => if h < g then some (p.1, p.2, g) else best) acc = some (i, j, g) →
    (i, j) ∈ pairs t.length ∧ g = gain D t i j ∧ 0 < g
  | [], _, _, hacc => by simpa using hacc
  | ⟨pi, pj⟩ :: L, acc, hL, hacc => by
    have hp := hL (pi, pj) List.mem_cons_self
    refine bestMove_foldl D t L _ (fun q hq => hL q (List.mem_cons_of_mem _ hq)) ?_
    intro i j g hF
    rcases acc with _ | ⟨i0, j0, h⟩
    · dsimp only at hF
      split_ifs at hF with hg
      simp only [Option.some.injEq, Prod.mk.injEq] at hF
      obtain ⟨rfl, rfl, rfl⟩ := hF
      exact ⟨hp, rfl, hg⟩
    · dsimp only at hF
      split_ifs at hF with hg
      · obtain ⟨-, -, hh⟩ := hacc i0 j0 h rfl
        simp only [Option.some.injEq, Prod.mk.injEq] at hF
        obtain ⟨rfl, rfl, rfl⟩ := hF
        exact ⟨hp, rfl, lt_trans hh hg⟩
      · exact hacc i j g hF

/-- **The best move is an improving 2-change**: a 2-change of the list, with its gain, positive. -/
theorem bestMove_spec {t : List ℕ} {i j : ℕ} {g : ℤ} (h : bestMove D t = some (i, j, g)) :
    (i, j) ∈ pairs t.length ∧ g = gain D t i j ∧ 0 < g :=
  bestMove_foldl D t _ none (fun _ hp => hp) (by simp) i j g h

/-- 2-opt keeps the first point, the points, and never lengthens the closed tour, on a metric. -/
lemma twoOpt_run (hD : D.Metric) : ∀ (fuel : ℕ) (o : List ℕ), o.getD 0 0 = 0 →
    o.Perm (List.range D.n) →
    (twoOpt D fuel o).1.getD 0 0 = 0 ∧ (twoOpt D fuel o).1.Perm (List.range D.n) ∧
      walkCost D ((twoOpt D fuel o).1 ++ [0]) ≤ walkCost D (o ++ [0])
  | 0, o, h0, hp => ⟨h0, hp, le_rfl⟩
  | fuel + 1, o, h0, hp => by
    rcases hb : bestMove D o with _ | ⟨i, j, g⟩
    · simp only [twoOpt, hb]
      exact ⟨h0, hp, le_rfl⟩
    · obtain ⟨hij, rfl, hg⟩ := bestMove_spec hb
      obtain ⟨hij, hj⟩ := mem_pairs hij
      have hs : ∀ a ∈ o, ∀ b ∈ o, D.d a b = D.d b a := fun a ha b hb =>
        (hD.1 a b (List.mem_range.mp (hp.subset ha)) (List.mem_range.mp (hp.subset hb))).2
      have hc := walkCost_applyMove hs h0 (by omega : i < j) hj
      have hp' := (applyMove_perm o (by omega : i ≤ j)).trans hp
      have h0' : (applyMove o i j).getD 0 0 = 0 := (applyMove_getD_zero o i j).trans h0
      obtain ⟨r0, rp, rc⟩ := twoOpt_run hD fuel (applyMove o i j) h0' hp'
      simp only [twoOpt, hb]
      exact ⟨r0, rp, by linarith⟩

/-- A tour is its open tour, the points after the depot, with the depot appended. -/
lemma tour_eq_dropLast {t : List ℕ} (ht : IsTour D t) : t.dropLast ++ [0] = t :=
  List.dropLast_append_getLast? 0 ht.2.1

/-- **2-opt never lengthens the tour**, on a metric: from a tour, with any fuel, it ends at a tour
that costs at most the start. -/
theorem twoOpt_le (hD : D.Metric) {t : List ℕ} (ht : IsTour D t) (fuel : ℕ) :
    IsTour D ((twoOpt D fuel t.dropLast).1 ++ [0]) ∧
      walkCost D ((twoOpt D fuel t.dropLast).1 ++ [0]) ≤ walkCost D t := by
  have h0 : t.dropLast.getD 0 0 = 0 := by
    obtain ⟨hh, -, -⟩ := ht
    rcases t with _ | ⟨x, _ | ⟨y, t⟩⟩
    · simp at hh
    · simp
    · simp at hh; simp [hh]
  obtain ⟨r0, rp, rc⟩ := twoOpt_run hD fuel t.dropLast h0 ht.2.2
  refine ⟨⟨?_, List.getLast?_concat, by rw [List.dropLast_concat]; exact rp⟩, ?_⟩
  · rcases hr : (twoOpt D fuel t.dropLast).1 with _ | ⟨x, r⟩
    · rfl
    · rw [hr] at r0; simp at r0; simp [r0]
  · rwa [tour_eq_dropLast ht] at rc

/-- **2-opt keeps the double tree's factor 2**, on a metric with at least one point: from the
double tree, with any fuel, it ends at a tour that costs at most twice every tour. -/
theorem doubleTree_twoOpt_le_twice (hD : D.Metric) (hn : 0 < D.n) {t : List ℕ} (ht : IsTour D t)
    (fuel : ℕ) :
    IsTour D ((twoOpt D fuel (doubleTree D).dropLast).1 ++ [0]) ∧
      walkCost D ((twoOpt D fuel (doubleTree D).dropLast).1 ++ [0]) ≤ 2 * walkCost D t :=
  have h := twoOpt_le hD (doubleTree_isTour hn) fuel
  ⟨h.1, h.2.trans (doubleTree_le_twice hD ht)⟩

/-- **2-opt keeps Christofides' factor 3/2**, given that factor (`ChristofidesWithinThreeHalves`,
argued): from Christofides' tour, with any fuel, it ends at a tour that costs at most 3/2 of every
tour. -/
theorem christofides_twoOpt_le_threeHalves (h32 : ChristofidesWithinThreeHalves) (hD : D.Metric)
    (hn : 0 < D.n) {t : List ℕ} (ht : IsTour D t) (fuel : ℕ) :
    IsTour D ((twoOpt D fuel (christofides D).dropLast).1 ++ [0]) ∧
      2 * walkCost D ((twoOpt D fuel (christofides D).dropLast).1 ++ [0]) ≤ 3 * walkCost D t :=
  have hc := h32 D hD hn
  have h := twoOpt_le hD hc.1 fuel
  ⟨h.1, by linarith [hc.2 t ht]⟩

end AlgoDesign.Approx.Tour
