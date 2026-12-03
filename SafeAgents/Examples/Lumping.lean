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

inductive St | x0 | a1 | b1 | e | d1 | d2
  deriving DecidableEq, Repr

inductive Cell | c0 | c1 | ce | cd1 | cd2
  deriving DecidableEq, Repr

def rank : St → ℕ
  | .x0 => 2
  | .a1 => 1
  | .b1 => 1
  | _ => 0

def cellRank : Cell → ℕ
  | .c0 => 2
  | .c1 => 1
  | _ => 0

def cell : St → Cell
  | .x0 => .c0
  | .a1 => .c1
  | .b1 => .c1
  | .e => .ce
  | .d1 => .cd1
  | .d2 => .cd2

/-- the count kernel, with per-event factor `1/2` -/
def k : FinKernel ℚ St St
  | .x0 => ⟨[(.a1, 1 / 2)]⟩
  | .a1 => ⟨[(.e, 1 / 2)]⟩
  | .b1 => ⟨[(.d1, 1 / 2), (.d2, 1 / 2)]⟩
  | _ => FinDist.zero

/-- the cell weights -/
def wt : Cell → FinDist ℚ St
  | .c0 => FinDist.pure .x0
  | .c1 => ⟨[(.a1, 1 / 2), (.b1, 1 / 2)]⟩
  | .ce => FinDist.pure .e
  | .cd1 => FinDist.pure .d1
  | .cd2 => FinDist.pure .d2

/-- the aggregated kernel, as a list -/
def kAgg : FinKernel ℚ Cell Cell := fun s => (wt s).bind fun x => (k x).map cell

theorem kAgg_toKern : kAgg.toKern = aggKernel cell (fun s => (wt s).toFinsupp) k.toKern := by
  funext s
  simp only [kAgg, FinKernel.toKern, aggKernel, FinDist.toFinsupp_bind, FinDist.toFinsupp_map]

def states : List St := [.x0, .a1, .b1, .e, .d1, .d2]

def cells : List Cell := [.c0, .c1, .ce, .cd1, .cd2]

theorem k_closed : linClosedB rank k states = true := by decide +kernel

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
