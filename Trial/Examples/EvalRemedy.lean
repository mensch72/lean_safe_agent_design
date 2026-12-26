import Trial.Examples.Grid

/-!
# Trial: Test: Lean computes the reachable states and a capability on a grid with 2,440 states

On the grid of `Trial/Examples/Grid.lean` (2,440 states) the test of L15 applied on both counts:
`reachableStates` did not evaluate in the kernel (its sort `List.mergeSort` was defined by
well-founded recursion), and the lookups dominated the table.  This file tried the remedy; by
ruling 76 the remedy is now in the core (`notes/model-design.md`, Section 2.15): the trie, the
table `tableValueT` with `tableValueT_eq` and the listing `rankSearch` with its lemmas in
`SafeAgents/Core/Eval.lean`, and `reachableStates G x₀ key d := rankSearch …` in
`SafeAgents/Core/Fin.lean`.  What stays here are the checks on the grid, against the core's
names, and the measurements of the trial.  No `sorry`; the axioms are `propext`,
`Classical.choice`, `Quot.sound`.

**The checks.**  `grid_reach_eq_states`: the listing with 12 bits of the key `code 40` is the
generated list `Grid.states` itself, by the kernel; `grid_closed`: the check `closedB` on it, by
`closedB_reachableStates`; `grid_gac_start`: GAC at the start state by the table on a trie
(`gac_eq_table`, then `tableValueT_eq`); `grid_small_gac`: on the grid with 185 states, listing
and table in one kernel evaluation, with no check to evaluate.

**Measurements** (14 December 2026, before ruling 76, on the trial's own copies: the listing was
`reachByRank G key d x₀`, now `reachableStates G x₀ key d`, and the table of GAC on a trie
`gacTableT`, now `tableValueT_eq` applied to `gacTable`; the column "before" is the search with a
sort and `tableValue`; wall clock of `lake env lean` with the options of `scripts/check.sh` and
two threads, one process at a time, on variants of the file kept aside with one statement each,
net of the imports (5 to 7 s); two or three runs, whose spread is large because the speed of the
machine drifted; memory is the peak resident size, with about 6.4 GB of mapped imports; the grid
10 × 20 has 185 states, 40 × 70 has 2,440, 100 × 200 has 17,600; the key is `code W` with 8, 12,
15 bits):

| what | before | remedy |
|---|---|---|
| kernel, 185: list | `reachableStates` fails after 11 s | 1.1 s |
| kernel, 185: table of GAC | 1.8 to 2.1 s | 2.1 s; listing and table 3.7 to 3.8 s |
| kernel, 2,440: list | not evaluable | 26 to 50 s, 9.1 GB |
| kernel, 2,440: check `closedB` | 63 to 65 s | a theorem |
| kernel, 2,440: table of GAC | 85 to 118 s, 12.2 to 12.8 GB | 50 to 73 s, 10.3 GB; layers 71 s |
| kernel, 2,440: lookups only (`Bool`) | 61 to 73 s | 23 to 37 s; layers 53 s |
| kernel, 2,440: listing and table | check and table 148 to 159 s | 79 to 119 s, 12.2 GB |
| `#eval`, 2,440: list; table | 1.5 to 2.6 s; 94 to 155 ms | 49 to 87 ms; 91 to 155 ms |
| `#eval`, 17,600: list; table | 87 to 102 s; 1.1 to 1.8 s | 0.40 to 0.51 s; 0.77 to 0.94 s |

Measured in the same run, the table on the trie takes 0.59 to 0.69 of the time of the earlier
table, and its lookups 0.37 to 0.51 of theirs; the earlier search without its sort (`reach`) took
10 s on 185 states.  The trial's file took 90 to 110 s, nearly all of it the kernel evaluations
on the large grid.  A level of the trie costs the kernel about 0.2 ms (2,440 insertions of 12
levels in about 5 s).

**Verdict: the test of L15 is passed by the listing and the search tree, not by the rank layers.**
The list is produced at acceptable cost: in the kernel, where it was not at all, and by `#eval`
30 to 45 times faster on 2,440 states and 200 to 250 times on 17,600, since a successor is tested
against one bucket and not against every state seen.  With the search tree the lookups take about
half of the table of GAC, the steps over ℚ the other half, so they no longer dominate, and a lookup
costs `d` levels rather than a scan of about one row.  The rank layers gain little on this grid,
whose layers are as wide as those scans.  The kernel stays slow per step: the route on 2,440
states takes over a minute.
-/

namespace SafeAgents

namespace EvalRemedy

open Grid EventGameForm

/-- a key for the trie: one number for each state of a grid of width `W`

* `W`: the width of the grid (a bound above the columns)
* `x`: the state, a pair of a row and a column

The result is `x.1 * W + x.2`. -/
def code (W : ℕ) (x : ℕ × ℕ) : ℕ := x.1 * W + x.2

/-- **the listing evaluates in the kernel**; on the grid with 2,440 states it is the generated
list itself (12 bits of the key `code 40`, whose values are below 2,840)

The result is `(grid 40 70).reachableStates (0, 20) (code 40) 12 = states 40 70`, by the kernel. -/
theorem grid_reach_eq_states :
    (grid 40 70).reachableStates (0, 20) (code 40) 12 = states 40 70 := by
  decide +kernel

/-- the check of the table on the generated list, by the theorem of the listing

The result is `(grid 40 70).closedB (states 40 70) = true`. -/
theorem grid_closed : (grid 40 70).closedB (states 40 70) = true := by
  rw [← grid_reach_eq_states]
  exact closedB_reachableStates (rankLaw 40 70) _

/-- **GAC at the start state by the table on a trie** (the value of `Grid.gac_start`)

The result is the equation of GAC of the last row at `(0, 20)`, with the weight 9/10 of every
move, with `(9/10)^70`, by the kernel. -/
theorem grid_gac_start :
    (grid 40 70).gac (fun _ => 9 / 10) pol (lastRow 70) (fun _ => 0) (0, 20) = (9 / 10) ^ 70 := by
  rw [(grid 40 70).gac_eq_table _ pol (pol_onMenu 40 70) _ _ (states 40 70) grid_closed (0, 20)
    (by rw [← grid_reach_eq_states]; exact (mem_reachableStates (rankLaw 40 70) _ _).2 .refl),
    gacTable, ← tableValueT_eq _ _ (code 40) 12]
  decide +kernel

/-- **the route of the remedy in one kernel evaluation** (listing and table, no check), on the
grid with 185 states

The result is the equation of GAC of the last row at `(0, 5)` on the grid 10 × 20 with
`(9/10)^20`, by the kernel. -/
theorem grid_small_gac :
    (grid 10 20).gac (fun _ => 9 / 10) pol (lastRow 20) (fun _ => 0) (0, 5) = (9 / 10) ^ 20 := by
  rw [(grid 10 20).gac_eq_table _ pol (pol_onMenu 10 20) _ _
    ((grid 10 20).reachableStates (0, 5) (code 10) 8) (closedB_reachableStates (rankLaw 10 20) _)
    (0, 5) ((mem_reachableStates (rankLaw 10 20) _ _).2 .refl),
    gacTable, ← tableValueT_eq _ _ (code 10) 8]
  decide +kernel

end EvalRemedy

end SafeAgents
