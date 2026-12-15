import SafeAgents.Core.Eval

/-!
# Aggregation can overstate a count: an acyclic example (task 1.6)

The trajectory-power note's Remark 19 shows on a cyclic model that the aggregated system can
overstate the cell averages of a count when part of a cell cannot be aimed at.  The model here
is acyclic and has the same effect.  Counts, with per-event factor `1/2` and constant `1`:

* `x0` moves to `a1` only; `a1` moves to `e`; `b1` moves to `d1` or to `d2`; `e`, `d1`, `d2` end;
* cells `{x0}`, `{a1, b1}` (weights `1/2`, `1/2`) and the singletons `{e}`, `{d1}`, `{d2}`.

The count from `x0` is `7/4`.  The aggregated system spreads the landing of `x0` over the cell
`{a1, b1}`, so that `x0` shares in the two options of `b1`: its value at `{x0}` is `15/8`.  The
kernel is not unresolvable (`x0` reaches `a1` but not `b1`), so neither `aggregation` nor the
one-sided bound `aggregation_le` with `kl = k` applies.
-/

namespace SafeAgents.LumpingExample

open SafeAgents

/-- **The states** of the example (see the module docstring).  The result is a type with six
elements. -/
inductive St
  /-- the start; it moves to `a1` only -/
  | x0
  /-- the state of the cell `{a1, b1}` that `x0` reaches; it moves to `e` -/
  | a1
  /-- the state of the cell `{a1, b1}` that `x0` does not reach; it moves to `d1` or `d2` -/
  | b1
  /-- an end state, after `a1` -/
  | e
  /-- an end state, after `b1` -/
  | d1
  /-- the other end state after `b1` -/
  | d2
  deriving DecidableEq, Repr

/-- **The cells** of the aggregation.  The result is a type with five elements. -/
inductive Cell
  /-- the cell `{x0}` -/
  | c0
  /-- the cell `{a1, b1}`, with the weights 1/2 and 1/2 -/
  | c1
  /-- the cell `{e}` -/
  | ce
  /-- the cell `{d1}` -/
  | cd1
  /-- the cell `{d2}` -/
  | cd2
  deriving DecidableEq, Repr

/-- The rank of the states: 2 at `x0`, 1 at `a1` and `b1`, 0 at the end states; every move of `k`
lowers it.  The result is a function from states to `ℕ`. -/
def rank : St → ℕ
  | .x0 => 2
  | .a1 => 1
  | .b1 => 1
  | _ => 0

/-- The rank of the cells: 2 at `{x0}`, 1 at `{a1, b1}`, 0 at the end cells.  The result is a
function from cells to `ℕ`. -/
def cellRank : Cell → ℕ
  | .c0 => 2
  | .c1 => 1
  | _ => 0

/-- The cell of each state.  The result is a function from states to cells. -/
def cell : St → Cell
  | .x0 => .c0
  | .a1 => .c1
  | .b1 => .c1
  | .e => .ce
  | .d1 => .cd1
  | .d2 => .cd2

/-- The count kernel, with per-event factor `1/2`: each listed move has the weight 1/2, the end
states have none.  It has no parameters; the result is a finite kernel from `St` to `St` over
`ℚ`. -/
def k : FinKernel ℚ St St
  | .x0 => ⟨[(.a1, 1 / 2)]⟩
  | .a1 => ⟨[(.e, 1 / 2)]⟩
  | .b1 => ⟨[(.d1, 1 / 2), (.d2, 1 / 2)]⟩
  | _ => FinDist.zero

/-- The cell weights: the point mass in each singleton cell, `1/2 · a1 + 1/2 · b1` in
`{a1, b1}`.  The result is a function from cells to weighted lists of states. -/
def wt : Cell → FinDist ℚ St
  | .c0 => FinDist.pure .x0
  | .c1 => ⟨[(.a1, 1 / 2), (.b1, 1 / 2)]⟩
  | .ce => FinDist.pure .e
  | .cd1 => FinDist.pure .d1
  | .cd2 => FinDist.pure .d2

/-- The aggregated kernel, as a list: from a cell, draw a state by the cell weight, take a move of
`k` and record the cell of its landing state.  It has no parameters; the result is a finite
kernel from cells to cells. -/
def kAgg : FinKernel ℚ Cell Cell := fun s => (wt s).bind fun x => (k x).map cell

/-- The list `kAgg` denotes the aggregated kernel `aggKernel` of the core, for the cell map `cell`,
the weights `wt` and the kernel `k`. -/
theorem kAgg_toKern : kAgg.toKern = aggKernel cell (fun s => (wt s).toFinsupp) k.toKern := by
  funext s
  simp only [kAgg, FinKernel.toKern, aggKernel, FinDist.toFinsupp_bind, FinDist.toFinsupp_map]

/-- The states, successors after their predecessors, for the table evaluator.  It has no
parameters. -/
def states : List St := [.x0, .a1, .b1, .e, .d1, .d2]

/-- The cells, successors after their predecessors, for the table evaluator.  It has no
parameters. -/
def cells : List Cell := [.c0, .c1, .ce, .cd1, .cd2]

/-- The check of the table evaluator on `k`: every move lands later in `states` and lowers `rank`,
decided in the kernel. -/
theorem k_closed : linClosedB rank k states = true := by decide +kernel

/-- The same check for `kAgg` on `cells` with `cellRank`. -/
theorem kAgg_closed : linClosedB cellRank kAgg cells = true := by decide +kernel

/-- the count from `x0`: `1 + 1/2 · (1 + 1/2) = 7/4` -/
theorem count_x0 : linSolve rank (fun _ => (1 : ℚ)) k.toKern .x0 = 7 / 4 := by
  rw [← linTable_eq _ states k_closed .x0 (by decide)]
  decide +kernel

/-- the cell average at `{x0}` is that count -/
theorem avg_c0 :
    Meas.expect (wt .c0).toFinsupp (linSolve rank (fun _ => (1 : ℚ)) k.toKern) = 7 / 4 := by
  rw [wt, FinDist.toFinsupp_pure, Meas.expect_pure, count_x0]

/-- the aggregated constant is `1` -/
theorem aggConst_one : aggConst (fun s => (wt s).toFinsupp) (fun _ => (1 : ℚ)) = fun _ => 1 := by
  funext s
  cases s
  all_goals
    simp only [aggConst, wt, FinDist.toFinsupp_pure, Meas.expect_pure, FinDist.expect_toFinsupp]
  -- the cell `{a1, b1}`: `1/2 + 1/2`
  decide +kernel

/-- the aggregated system at `{x0}`: `1 + 1/2 · (1 + 3/4) = 15/8` -/
theorem aggregated_c0 :
    linSolve cellRank (aggConst (fun s => (wt s).toFinsupp) fun _ => (1 : ℚ))
      (aggKernel cell (fun s => (wt s).toFinsupp) k.toKern) .c0 = 15 / 8 := by
  rw [← kAgg_toKern, aggConst_one, ← linTable_eq _ cells kAgg_closed .c0 (by decide)]
  decide +kernel

/-- **aggregation overstates the count** -/
theorem overstates :
    Meas.expect (wt .c0).toFinsupp (linSolve rank (fun _ => (1 : ℚ)) k.toKern)
      < linSolve cellRank (aggConst (fun s => (wt s).toFinsupp) fun _ => (1 : ℚ))
          (aggKernel cell (fun s => (wt s).toFinsupp) k.toKern) .c0 := by
  rw [avg_c0, aggregated_c0]
  norm_num

/-- the kernel is not unresolvable: from `x0` the cell `{a1, b1}` is entered at `a1` only -/
theorem not_unresolvable : ¬ Unresolvable cell (fun s => (wt s).toFinsupp) k.toKern := by
  intro h
  have h1 : (k .x0).toFinsupp = (((k .x0).map cell).bind wt).toFinsupp := by
    rw [FinDist.toFinsupp_bind, FinDist.toFinsupp_map]
    exact h .x0
  have h2 := congrArg (fun d => d St.b1) h1
  simp only [FinDist.toFinsupp_apply] at h2
  revert h2
  decide +kernel

end SafeAgents.LumpingExample
