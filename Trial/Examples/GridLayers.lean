import Trial.Examples.Grid
import Trial.Eval.Layers

/-!
# Trial: the remedy of task 2.17 on the grid (table by layers, check by a mask, listing by layers)

The specification is `notes/design-examples.md`, Section 9; the general definitions are in
`Trial/Eval/Layers.lean`, the grid `grid 40 70` (2,440 states) in `Trial/Examples/Grid.lean`.
All statements are proved; no `sorry`, no change to the core.

* `key_injective`: the key `Nat.pair` of the states is injective.
* `closedK`: the check with a mask of keys passes on the generated list, by kernel evaluation;
  `closed'` is the check `closedB`, from it by `closedKB_eq_closedB`.
* `layers_eq`: the listing by layers from `(0, 20)` evaluates in the kernel and equals the
  generated list, so it has 2,440 states (`layers_length`).
* `table_start`: the table by layers of GAC of the last row, with the factor 9/10 per step, is
  `(9/10)^70` at the start state `(0, 20)`, by kernel evaluation; with it `gac_start` (through
  `gac_eq_table`, the check `closed'` and `layerValue_eq_tableValue`) and `gac_start_layers`
  (through the listing, which passes the check by `closedB_reachableLayers`, with no check by the
  kernel).  The table over the listing is evaluated once, over the equal generated list: the
  direct evaluation of the table over the listing in one kernel check needs about 4.6 GB, and the
  file stays under 4 GB.

The measured times are in Section 9.7 of the note (variants of this file kept aside).
-/

namespace SafeAgents

namespace GridLayers

open Grid EventGameForm

/-- the key of a state: the pairing of its two coordinates -/
def key (x : ℕ × ℕ) : ℕ := Nat.pair x.1 x.2

theorem key_injective : Function.Injective key := fun a b h => by
  simp only [key, Nat.pair_eq_pair] at h
  exact Prod.ext h.1 h.2

/-- **the check with a mask of keys passes on the generated list** -/
theorem closedK : (grid 40 70).closedKB key (states 40 70) = true := by decide +kernel

/-- the check of the table, from the check with the mask -/
theorem closed' : (grid 40 70).closedB (states 40 70) = true :=
  (closedKB_eq_closedB _ key_injective _).symm.trans closedK

/-- **the listing by layers evaluates in the kernel**, and lists the generated states in the same
order -/
theorem layers_eq : (grid 40 70).reachableLayers key (0, 20) = states 40 70 := by
  decide +kernel

/-- the listing by layers from `(0, 20)`: 2,440 states -/
theorem layers_length : ((grid 40 70).reachableLayers key (0, 20)).length = 2440 := by
  rw [layers_eq]; exact states_length

/-- **the table by layers** of GAC of the last row, with the factor 9/10 per step, at the start
state, by kernel evaluation -/
theorem table_start :
    layerValue (grid 40 70).rank key 6
      ((grid 40 70).gacStaged (fun _ => 9 / 10) pol (lastRow 70) (fun _ => 0)).step 0
      (states 40 70) (0, 20) = (9 / 10) ^ 70 := by
  decide +kernel

/-- **a linear value at the start state through the table by layers**, after the check with the
mask -/
theorem gac_start :
    (grid 40 70).gac (fun _ => 9 / 10) pol (lastRow 70) (fun _ => 0) (0, 20) = (9 / 10) ^ 70 := by
  rw [(grid 40 70).gac_eq_table _ pol (pol_onMenu 40 70) _ _ (states 40 70) closed' (0, 20)
    (by decide +kernel), gacTable, ← layerValue_eq_tableValue (grid 40 70).rank key 6,
    table_start]
  rfl

/-- **the same value through the listing and the table by layers, with no check by the kernel**:
the listing passes the check by `closedB_reachableLayers`; its table is the table of the generated
list by `layers_eq` -/
theorem gac_start_layers :
    (grid 40 70).gac (fun _ => 9 / 10) pol (lastRow 70) (fun _ => 0) (0, 20) = (9 / 10) ^ 70 := by
  rw [(grid 40 70).gac_eq_table _ pol (pol_onMenu 40 70) _ _ _
    (closedB_reachableLayers (rankLaw 40 70) key_injective (0, 20)) (0, 20)
    (start_mem_reachLayers key (0, 20)), gacTable,
    ← layerValue_eq_tableValue (grid 40 70).rank key 6, layers_eq, table_start]
  rfl

end GridLayers

end SafeAgents
