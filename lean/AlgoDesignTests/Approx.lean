import AlgoDesign.Approx.SetCover
import AlgoDesign.Approx.MultiplicativeWeights
import AlgoDesign.Approx.PrimalDual
import AlgoDesign.Approx.LPRounding
import AlgoDesign.Approx.PrimalDualSetCover
import AlgoDesign.Approx.Tour
import AlgoDesign.Approx.KnapsackFPTAS
import AlgoDesign.Approx.Stopping

/-! Regression checks for the approximation chapter: greedy set cover on a fresh instance of seven
elements and five sets, whose third step ties at cost 5 per newly covered element between set 0
(cost 10, two new elements) and set 4 (cost 5, one new element), the lowest index taking set 0;
on the vertex cover of a star with a centre of weight 61 and leaves of weights 60, 30, 20, 15, 12,
10 read as a set cover (greedy takes the six leaves, cost 147, against the centre alone, 61); on
an instance with an element in no set; on an instance with negative costs, where the bound fails;
and on a state whose prices sum to the right cost but are not each element's share, which `Valid`
refuses through box invariant 1 alone. Multiplicative weights, in exact arithmetic, on three
options over four rounds of costs in {−1, 0, 1} with `e^(-η) = 1/2`, so every weight is a power of
2: the distributions, your expected costs, and a round with a cost of 2 refused. Primal-dual
vertex cover on a fresh instance of six vertices and seven edges, where one raise makes both
endpoints tight and both enter; on one edge whose two endpoints weigh 5 (the cover weighs 10
against the optimum 5, the bound met with equality); on the star with its edges in ascending leaf
weight (cover 118, prices 61); and on a loop. Tours: the double tree on five points, where the walk
takes edge 1 before edge 4 at D; Christofides on six points, whose first walk returns to the depot
early and gets a detour spliced in; 2-opt on six points, which takes the larger of two gains and
needs a second step. The knapsack FPTAS on five items with ε = 1/2, which drops its heaviest
item first and keeps the lighter of two packings of equal rounded value. Stopping: the bracket of
one search step on a route of 60 against a floor of 52, the prepayment rule on three checkpoints,
the last-saving rule on savings 5, 3, 1, 0 at price 2, the value of settling a choice, and the
timing bound of 7. Run with
`lake env lean -DwarningAsError=true AlgoDesignTests/Approx.lean`. -/

namespace AlgoDesignTests.Approx
open AlgoDesign.Approx.SetCover

/-- The chosen sets of an answer, or the element refused. -/
def chosenOf : Except ℕ State → Except ℕ (List ℕ)
  | .ok s => .ok (s.chosen.map Fin.val)
  | .error e => .error e

/-- Each element's price in an answer, in element order. -/
def pricesOf : Except ℕ State → List (Option ℚ)
  | .ok s => (List.finRange s.inst.n).map s.price
  | .error _ => []

/-- The chosen sets' cost of an answer. -/
def costOf : Except ℕ State → ℚ
  | .ok s => s.chosenCost
  | .error _ => 0

/-- The sets of `I` whose index is in the list. -/
def ids (I : Instance) (l : List ℕ) : Finset (Fin I.m) := Finset.univ.filter fun j => j.val ∈ l

/-- Seven elements, five sets: {3, 6} for 10, {0, 1, 5} for 11, {0, 4, 5} for 4, {1, 2} for 8,
{4, 5, 6} for 5. -/
def fresh : Instance :=
  .ofLists 7 [[3, 6], [0, 1, 5], [0, 4, 5], [1, 2], [4, 5, 6]] [10, 11, 4, 8, 5]

-- set 2 (4/3 per element), set 3 (4), then the tie at 5: set 0 before set 4
example : chosenOf (ops.solve fresh) = .ok [2, 3, 0] := by decide +kernel
example : pricesOf (ops.solve fresh) =
    [some (4/3), some 4, some 4, some 5, some (4/3), some (4/3), some 5] := by decide +kernel
example : costOf (ops.solve fresh) = 22 := by decide +kernel
-- the step compares every set not yet chosen: 5, then 4, then 3
example : (match step ⟨fresh, [], fun _ => none⟩ with
    | .take _ c => c | .done => 0) = 5 := by decide +kernel
-- d = 3, H(3) = 11/6: the prices divided by 11/6 bound OPT from below by 12
example : maxSize fresh.sets = 3 ∧ harmonic 3 = 11 / 6 := by decide +kernel

/-- The star: elements are the six edges, sets the seven vertices (vertex 0 the centre, covering
every edge; vertex `e + 1` the leaf of edge `e`), each vertex's weight its cost. -/
def star : Instance :=
  .ofLists 6 [[0, 1, 2, 3, 4, 5], [0], [1], [2], [3], [4], [5]] [61, 60, 30, 20, 15, 12, 10]

-- greedy takes the leaves, cheapest first: each leaf's cost beats 61 per uncovered edge
example : chosenOf (ops.solve star) = .ok [6, 5, 4, 3, 2, 1] := by decide +kernel
example : costOf (ops.solve star) = 147 := by decide +kernel
example : maxSize star.sets = 6 ∧ harmonic 6 = 49 / 20 := by decide +kernel
-- the centre alone is a cover of cost 61, so the bound reads 147 ≤ 49/20 · 61 = 2989/20
example : IsCover star.sets (ids star [0]) ∧ setCost star.cost (ids star [0]) = 61 := by
  decide +kernel

/-- Element 2 lies in no set. -/
def lonely : Instance := .ofLists 4 [[0, 1], [3]] [1, 1]

example : chosenOf (ops.solve lonely) = .error 2 := by decide +kernel

/-- Two sets with negative costs, each covering both elements: greedy takes set 1 (-3/2 per
element) and stops at cost -3, while the cover of both sets costs -5 and H(2) · (-5) = -15/2. -/
def negative : Instance := .ofLists 2 [[0, 1], [0, 1]] [-2, -3]

example : chosenOf (ops.solve negative) = .ok [1] := by decide +kernel
example : IsCover negative.sets (ids negative [0, 1]) ∧
    ¬ costOf (ops.solve negative) ≤ harmonic 2 * setCost negative.cost (ids negative [0, 1]) := by
  decide +kernel

/-- Set 0 = {0, 1} for 2 and set 1 = {0} for 6/5: greedy takes set 0 (1 per element). The prices
2 and 0 sum to its cost, and set 0 was the most cost-effective; but element 0's price is not its
set's cost per newly covered element, so box invariant 1 fails, and 2 / H(2) = 4/3 exceeds set 1's
cost. -/
def skewed : State := ⟨.ofLists 2 [[0, 1], [0]] [2, 6/5], [⟨0, by decide⟩], ![some 2, some 0]⟩

example : ¬ PricesSumToCost skewed ∧ MostCostEffective skewed ∧ ¬ Valid skewed := by
  decide +kernel
example : ¬ DualFeasible skewed.inst.sets skewed.inst.cost
    (fun e => skewed.priceOf e / harmonic (maxSize skewed.inst.sets)) := by
  decide +kernel

namespace MultiplicativeWeights
open AlgoDesign.Approx.MultiplicativeWeights

/-- The exact run over the rounds `rounds` (each a list of the options' costs): the distribution
reported before each round and your expected cost in it, or nothing once a round is refused. -/
def run (s : ExactState) : List (List ℤ) → Option (List (List ℚ × ℚ))
  | [] => some []
  | r :: rest =>
    let c : ℕ → ℤ := fun i => r.getD i 0
    let here := ((List.range s.n).map s.dist,
      ((List.range s.n).map fun i => s.dist i * c i).sum)
    match exactStep s c with
    | none => none
    | some (s', _) => (run s' rest).map (here :: ·)

/-- Three options, four rounds of costs; `e^(-η) = 1/2`, that is η = ln 2. -/
def hedge : List (List ℤ) := [[0, 1, -1], [1, -1, 0], [-1, 0, 1], [1, 1, -1]]

example : run (exactStart 3 (1 / 2)) hedge = some
    [([1/3, 1/3, 1/3], 0), ([2/7, 1/7, 4/7], 1/7), ([1/7, 2/7, 4/7], 3/7),
     ([1/3, 1/3, 1/3], 1/3)] := by decide +kernel
-- your expected total cost 19/21, against the best option's total -1
example : ((run (exactStart 3 (1 / 2)) hedge).map fun l => (l.map Prod.snd).sum) = some (19/21) :=
  by decide +kernel
-- the weights after the third round are 1, 1, 1 again: every option's past cost is 0
example : ((exactStep (exactStart 3 (1 / 2)) fun i => [0, 1, -1].getD i 0).bind fun p =>
    (exactStep p.1 fun i => [1, -1, 0].getD i 0).bind fun p =>
    (exactStep p.1 fun i => [-1, 0, 1].getD i 0).map fun p =>
    (List.range 3).map p.1.weight) = some [1, 1, 1] := by decide +kernel
-- a cost of 2 is refused
example : run (exactStart 3 (1 / 2)) [[0, 2, 0]] = none := by decide +kernel

end MultiplicativeWeights

namespace PrimalDual
open AlgoDesign.Approx.PrimalDual

/-- Weights A 5, B 7, C 6, D 4, E 3, F 6 (vertices 0 to 5); edges AE, AB, CE, AF, CF, EF, AD. -/
def fresh : AlgoDesign.Approx.PrimalDual.Instance :=
  ⟨[5, 7, 6, 4, 3, 6], [(0, 4), (0, 1), (2, 4), (0, 5), (2, 5), (4, 5), (0, 3)]⟩

-- E enters, then A, then the raise on CF makes both C and F tight
example : (primalDual fresh).cover = [4, 0, 2, 5] := by decide +kernel
example : (primalDual fresh).prices = [3, 2, 0, 0, 6, 0, 0] := by decide +kernel
example : fresh.weightOf (primalDual fresh).cover.toFinset = 20 := by decide +kernel

/-- One edge u–v, both weighing 5. -/
def bothTight : AlgoDesign.Approx.PrimalDual.Instance := ⟨[5, 5], [(0, 1)]⟩

example : (primalDual bothTight).cover = [0, 1] ∧ (primalDual bothTight).prices = [5] := by
  decide +kernel
-- the cover weighs 10, twice the optimum 5 (vertex 0 alone)
example : bothTight.IsVertexCover {0} ∧ bothTight.weightOf {0} = 5 := by decide +kernel

/-- The star: centre 0 weighing 61, leaves 1 to 6 weighing 60, 30, 20, 15, 12, 10; the edges in
ascending leaf weight. -/
def star : AlgoDesign.Approx.PrimalDual.Instance :=
  ⟨[61, 60, 30, 20, 15, 12, 10], [(0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (0, 1)]⟩

example : (primalDual star).cover = [6, 5, 4, 3, 0] := by decide +kernel
example : star.weightOf (primalDual star).cover.toFinset = 118 := by decide +kernel
example : (primalDual star).prices = [10, 12, 15, 20, 4, 0] := by decide +kernel

/-- A loop at vertex 0, weighing 3: its price rises once, to 3. -/
def loop : AlgoDesign.Approx.PrimalDual.Instance := ⟨[3], [(0, 0)]⟩

example : (primalDual loop).cover = [0] ∧ (primalDual loop).prices = [3] := by decide +kernel

end PrimalDual

namespace Tour
open AlgoDesign.Approx.Tour

/-- Five points, A to E. -/
def five : DistanceTable := ⟨[[0, 28, 40, 23, 27], [28, 0, 36, 26, 38], [40, 36, 0, 20, 22],
  [23, 26, 20, 0, 25], [27, 38, 22, 25, 0]]⟩

example : tree five = [(2, 3), (2, 4), (0, 3), (1, 3)] := by decide +kernel
example : (doubleTreeWalk five).1 = [0, 3, 2, 4, 2, 3, 1, 3, 0] := by decide +kernel
-- the walk's edges, numbered from 1 as the text numbers them
example : (doubleTreeWalk five).2.map (· + 1) = [3, 1, 2, 6, 5, 4, 8, 7] := by decide +kernel
example : doubleTree five = [0, 3, 2, 4, 1, 0] ∧ walkCost five (doubleTree five) = 131 := by
  decide +kernel

/-- Six points, A to F. -/
def six : DistanceTable := ⟨[[0, 32, 37, 33, 29, 30], [32, 0, 23, 21, 20, 22],
  [37, 23, 0, 39, 24, 28], [33, 21, 39, 0, 38, 36], [29, 20, 24, 38, 0, 27],
  [30, 22, 28, 36, 27, 0]]⟩

example : oddPoints six = [0, 2, 3, 5] ∧ minMatching six [0, 2, 3, 5] = (61, [(0, 3), (2, 5)]) := by
  decide +kernel
example : (christofidesWalk six).1 = [0, 4, 1, 5, 2, 1, 3, 0] := by decide +kernel
example : christofides six = [0, 4, 1, 5, 2, 3, 0] ∧ walkCost six (christofides six) = 171 := by
  decide +kernel
-- the same tour from the matching given, and what a perfect matching is
example : christofidesWith six [(0, 3), (2, 5)] = christofides six := by decide +kernel
example : IsPerfectMatching [0, 2, 3, 5] [(0, 3), (5, 2)] ∧
    ¬ IsPerfectMatching [0, 2, 3, 5] [(0, 3)] ∧
    ¬ IsPerfectMatching [0, 2, 3, 5] [(0, 3), (3, 5)] := by
  decide
-- the reference matching is a minimum matching, total 61
example : IsMinMatching six [0, 2, 3, 5] [(0, 3), (2, 5)] := by
  have h := (minMatching_isMinMatching six [0, 2, 3, 5] (by decide) (by decide)).2
  rwa [show minMatching six [0, 2, 3, 5] = (61, [(0, 3), (2, 5)]) by decide +kernel] at h

/-- The 2-opt table, A to F. -/
def sixB : DistanceTable := ⟨[[0, 25, 33, 23, 28, 20], [25, 0, 35, 38, 39, 36],
  [33, 35, 0, 32, 22, 40], [23, 38, 32, 0, 29, 26], [28, 39, 22, 29, 0, 24],
  [20, 36, 40, 26, 24, 0]]⟩

example : twoOpt sixB 165 [0, 1, 2, 3, 4, 5] = ([0, 1, 2, 4, 5, 3], [(2, 4, 8), (3, 5, 2)]) := by
  decide +kernel

end Tour

namespace KnapsackFPTAS
open AlgoDesign.Approx.KnapsackFPTAS

/-- Five items, capacity 10, ε = 1/2. -/
def freezer : AlgoDesign.Approx.KnapsackFPTAS.Instance :=
  ⟨[11, 56, 14, 16, 77], [2, 3, 4, 5, 14], 10, 1 / 2⟩

-- item 4 is dropped; K = 1/2 · 56 / 4 = 7; rounded values 1, 8, 2, 2
example : freezer.kept = [0, 1, 2, 3] ∧ freezer.scale = 7 := by decide +kernel
example : freezer.kept.map freezer.rv = [1, 8, 2, 2] := by decide +kernel
-- entry 10 keeps items 1 and 2 (weight 7), not 1 and 3 (weight 8)
example : freezer.table 10 = some (7, [1, 2]) := by decide +kernel
example : freezer.best = 11 ∧ freezer.fptas = [0, 1, 2] := by decide +kernel

end KnapsackFPTAS

namespace Stopping
open AlgoDesign.Approx.Stopping

-- A route of 60 against a floor of 52: one search step at 1 is worth between −1 and 7, and a
-- single final offer is taken, since 2 · 1 < 8.
example (w : SearchWorld 60 52) : -1 ≤ w.gain 1 ∧ w.gain 1 ≤ 7 := by
  have := search_gain_mem w 1; norm_num at this; exact this
example : decide (2 * (1 : ℚ) < 60 - 52) = true := decide_eq_true (by norm_num)

/-- Three checkpoints: plans 10, 7, 7; floors 4, 5, 7; charges of 2 per block. -/
def threeRun : Run := ⟨2, fun t => [10, 7, 7].getD t 7, fun t => [4, 5, 7].getD t 7,
  fun t => 2 * t⟩

-- the gaps are 6, 2, 0; the next total charge 2 stays below 6, then 4 reaches 2: stop at 1
example : prepayStop threeRun = 1 := by
  unfold prepayStop
  rw [Nat.find_eq_iff]
  refine ⟨Or.inr (by norm_num [Run.G, threeRun]), fun m hm => ?_⟩
  obtain rfl : m = 0 := by omega
  norm_num [PrepayTrigger, Run.G, threeRun]

-- savings 5, 3, 1, 0 at price 2: the rule stops after the step that saved 1, and nets 3
-- against the best 4, one loss below the price
example : lastSavingStop 4 (fun i => [5, 3, 1, 0].getD i 0) 2 = 3 := by
  unfold lastSavingStop
  rw [Nat.find_eq_iff]
  refine ⟨Or.inr ⟨by norm_num, by norm_num⟩, fun m hm => ?_⟩
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl <;>
    norm_num [SavingTrigger]
example : netSaving (fun i => [5, 3, 1, 0].getD i 0) 2 3 = 3 ∧
    netSaving (fun i => [5, 3, 1, 0].getD i 0) 2 2 = 4 := by
  norm_num [netSaving, Finset.sum_range_succ]

-- the myopic rule sees the next saving and stops before the step that saves 1, one step earlier
example : myopicStop 4 (fun i => [5, 3, 1, 0].getD i 0) 2 = 2 := by
  unfold myopicStop
  rw [Nat.find_eq_iff]
  refine ⟨Or.inr (by norm_num), fun m hm => ?_⟩
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> norm_num [MyopicTrigger]

-- skis at 10: buying on day 10 pays 19 on a ten-day season, 1.9 times the best
example : SkiRental.cost 10 10 10 = 19 ∧ SkiRental.opt 10 10 = 10 := by
  norm_num [SkiRental.cost, SkiRental.opt]
example : SkiRental.cost 10 10 10 = (2 - 1 / (10 : ℕ)) * SkiRental.opt 10 10 :=
  SkiRental.breakEven_tight (by norm_num)

-- a purchase worth between −2 and 4: settling it is worth at most 4/3
example : (2 : ℚ) * 4 / (2 + 4) = 4 / 3 := test_value_example

-- an opening gap of 8, blocks of 1, ten blocks: no deterministic rule promises less than 7
example : min ((10 : ℕ) * (1 : ℚ)) (pos ((8 : ℚ) - 0 - 1)) = 7 := timing_example

end Stopping

/-! LP rounding for set cover on the plaza (six streets; set 0 the plaza zone covering all six for
61, sets 1 to 6 the solo zones of streets 0 to 5 for 10, 12, 15, 20, 30, 60), whose LP optimum
is integral, the plaza zone alone; and on the small square (three streets, three zones of cost 1
each covering two streets), whose LP optimum puts 1/2 on every zone, so rounding at 1/f = 1/2
keeps all three for 3. -/

namespace LPRounding
open AlgoDesign.Approx.SetCover AlgoDesign.Approx.LPRounding

/-- The plaza: set 0 the plaza zone, sets 1 to 6 the solo zones of streets 0 to 5. -/
def plaza : AlgoDesign.Approx.SetCover.Instance :=
  .ofLists 6 [[0, 1, 2, 3, 4, 5], [0], [1], [2], [3], [4], [5]] [61, 10, 12, 15, 20, 30, 60]

/-- The plaza's LP optimum: the plaza zone at 1, every solo zone at 0. -/
def plazaX : Fin plaza.m → ℚ := fun i => if i.val = 0 then 1 else 0

example : maxFreq plaza = 2 := by decide +kernel
example : LPFeasible plaza plazaX ∧ lpCost plaza plazaX = 61 := by decide +kernel
example : (lpRounding plaza (maxFreq plaza) plazaX).map Fin.val = [0] := by decide +kernel
example : setCost plaza.cost (lpRounding plaza (maxFreq plaza) plazaX).toFinset = 61 := by
  decide +kernel

/-- The small square: three streets, three zones of cost 1, each covering two streets. -/
def square : AlgoDesign.Approx.SetCover.Instance := .ofLists 3 [[0, 1], [1, 2], [0, 2]] [1, 1, 1]

/-- The small square's LP optimum: 1/2 on every zone. -/
def squareX : Fin square.m → ℚ := fun _ => 1 / 2

example : maxFreq square = 2 ∧ LPFeasible square squareX ∧ lpCost square squareX = 3 / 2 := by
  decide +kernel
example : (lpRounding square (maxFreq square) squareX).map Fin.val = [0, 1, 2] := by
  decide +kernel
-- the kept zones cost 3 = f · OPT_LP = 2 · 3/2, the bound met with equality
example : setCost square.cost (lpRounding square (maxFreq square) squareX).toFinset = 3 := by
  decide +kernel

/-- No element, two sets: the LP optimum puts 0 on both, and with `f` taken as 1 nothing is
kept. -/
def noElements : AlgoDesign.Approx.SetCover.Instance := .ofLists 0 [[], []] [1, 2]

example : maxFreq noElements = 0 ∧ LPFeasible noElements (fun _ => 0) := by decide +kernel
example : lpRounding noElements (max 1 (maxFreq noElements)) (fun _ => 0) = [] := by decide +kernel

end LPRounding

/-! Primal-dual set cover on the plaza, streets scanned in ascending order: streets 0 to 3 make
their solo zones tight one by one (prices 10, 12, 15, 20), leaving the plaza zone a slack of 4;
street 4's raise of 4 makes the plaza zone tight, and it covers street 5, which is skipped. The
cover costs 118 against prices adding up to 61, within f = 2 times them. -/

namespace PrimalDualSetCover
open AlgoDesign.Approx.SetCover AlgoDesign.Approx.LPRounding
open AlgoDesign.Approx.PrimalDualSetCover

example : (primalDualSetCover LPRounding.plaza).chosen.map Fin.val = [1, 2, 3, 4, 0] := by
  decide +kernel
example : (List.finRange LPRounding.plaza.n).map (primalDualSetCover LPRounding.plaza).price =
    [10, 12, 15, 20, 4, 0] := by decide +kernel
example : setCost LPRounding.plaza.cost
    (primalDualSetCover LPRounding.plaza).chosen.toFinset = 118 := by decide +kernel
-- the prices are dual feasible and add up to 61, so 118 ≤ 2 · 61 = 122
example : DualFeasible LPRounding.plaza.sets LPRounding.plaza.cost
    (primalDualSetCover LPRounding.plaza).price ∧
    ∑ e, (primalDualSetCover LPRounding.plaza).price e = 61 := by decide +kernel

end PrimalDualSetCover

end AlgoDesignTests.Approx
