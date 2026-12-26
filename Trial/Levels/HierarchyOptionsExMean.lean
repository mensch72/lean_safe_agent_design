import SafeAgents.Levels.HierarchyOptionsEx
import SafeAgents.Levels.HierarchyOptionsMean

/-!
# Exact on average, not at each state: the discounted building example (task 6.2, Stage 6)

With discounting, the value on `BldgExample` depends on the position in the room, which the coarse
state forgets: chance's move takes the time 1 from position 0 and the time 2 from position 1.  For
the discounted reward minus effort and the policy over options `mixed`:

* `disc_kept`: the options keep the uniform cell weights (`CellsKept`), so the coarse value is the
  mean of the two fine values (`mixed_disc_mean`);
* `mixed_disc_value`: the fine values are −57/512 and −121/1024, the coarse value is −235/2048
  (`mixed_disc_coarse`);
* `disc_not_inputsAgree`: the inputs are not the fine data (`InputsAgree` fails), as it must be
  where the two values differ.
-/

namespace SafeAgents.BldgExample

open SafeAgents

set_option maxRecDepth 100000

/-- the discount factor of a fine move, written out for the kernel evaluations: chance's move has
the factor 1/2 from position 0 and 1/4 from position 1, the human's sub-move 1 (`wDisc_eq`).

* `m`: the fine move

The result is a rational number. -/
def wDisc (m : Move sig St) : ℚ := match m.e, m.y with
  | .move, .mid _ _ s _ => if s = 0 then 1 / 2 else 1 / 4
  | _, _ => 1

/-- `wDisc` is the standard weight of the laws of waiting times of the form, with the factors
`chi 1 = 1/2` and `chi 2 = 1/4`.  It has no parameters. -/
theorem wDisc_eq : form.weight (WaitLaw.discount 1 chi) = wDisc := by
  have h0 : WaitLaw.discount 1 chi (WaitLaw.none : WaitLaw ℚ) = 1 := by decide +kernel
  have h1 : WaitLaw.discount 1 chi (WaitLaw.fixed (1 : ℚ)) = 1 / 2 := by decide +kernel
  have h2 : WaitLaw.discount 1 chi (WaitLaw.fixed (2 : ℚ)) = 1 / 4 := by decide +kernel
  funext ⟨x, e, y, a, x'⟩
  cases e with
  | choose => exact h0
  | move =>
    cases y with
    | round t r s => exact h0
    | mid t r s b =>
      by_cases hs : s = 0
      · simp only [EventGameForm.weight, form, wDisc, hs, ↓reduceIte]
        exact h1
      · simp only [EventGameForm.weight, form, wDisc, hs, ↓reduceIte]
        exact h2

/-- the weighted exit law of an option from a fine state, for the discounted metric (list copy).

* `o`: the option

The result is a kernel given by data on the fine states. -/
def exitDisc (o : Opt) : FinKernel ℚ St St :=
  exitKernelL rank (form.linKernel (refine o) fun m => wDisc m * 1) room term

/-- the check that an option keeps the uniform cell weights at a coarse state.

* `o`: the option
* `xc`: the coarse state

The result is `true` iff the law of the exit state from the cell weight of `xc` is the mixture of
the cell weights over the coarse images of the exits. -/
def keptB (o : Opt) (xc : Fin 3 × Fin 3) : Bool :=
  FinDist.equivB ((wt xc).bind (exitDisc o))
    (((wt xc).bind fun y => (exitDisc o y).map cell).bind wt)

/-- the check `keptB` passes for `left` at every coarse state that is not terminal, by kernel
evaluation.

* `t`: the number of rounds left, minus one
* `r`: the room

The result is `keptB .left (t.succ, r) = true`. -/
theorem keptB_left (t : Fin 2) (r : Fin 3) : keptB .left (t.succ, r) = true := by
  fin_cases t <;> fin_cases r <;> decide +kernel

/-- the check `keptB` passes for `right` at every coarse state that is not terminal, by kernel
evaluation.

* `t`: the number of rounds left, minus one
* `r`: the room

The result is `keptB .right (t.succ, r) = true`. -/
theorem keptB_right (t : Fin 2) (r : Fin 3) : keptB .right (t.succ, r) = true := by
  fin_cases t <;> fin_cases r <;> decide +kernel

/-- the check `keptB` passes for `stay` at every coarse state that is not terminal, by kernel
evaluation.

* `t`: the number of rounds left, minus one
* `r`: the room

The result is `keptB .stay (t.succ, r) = true`. -/
theorem keptB_stay (t : Fin 2) (r : Fin 3) : keptB .stay (t.succ, r) = true := by
  fin_cases t <;> fin_cases r <;> decide +kernel

/-- the check that `right0`, which lists `stay` with the weight 0, has the discounted one-step
kernel of `right`, by kernel evaluation.  It has no parameters. -/
theorem right0_eqB : (states.all fun x =>
    FinDist.equivB (form.linKernel (refine .right0) (fun m => wDisc m * 1) x)
      (form.linKernel (refine .right) (fun m => wDisc m * 1) x)) = true := by decide +kernel

/-- `right0` has the discounted one-step kernel of `right`, as measures.  It has no parameters. -/
theorem right0_eq : (form.linKernel (refine .right0) fun m => wDisc m * 1).toKern
    = (form.linKernel (refine .right) fun m => wDisc m * 1).toKern := by
  have h := right0_eqB
  simp only [List.all_eq_true, FinDist.equivB_iff] at h
  exact funext fun x => h x (Enum.complete x)

/-- **the options keep the cell weights** for the discounted metric: from the uniform law on the
two positions of a room, every option ends in the uniform law on the positions of the rooms that it
reaches.  It has no parameters. -/
theorem disc_kept : CellsKept form spec wDisc (fun _ => 1) := by
  have hwt : ∀ xc y, (wt xc).Charges y → ∃ s, y = .round xc.1 xc.2 s := by
    rintro xc y ⟨v, hv, -⟩
    simp only [wt, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hv
    rcases hv with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨_, rfl⟩
  have hB : ∀ o t r, keptB o (Fin.succ t, r) = true →
      Meas.bind (wt (Fin.succ t, r)).toFinsupp (exitKernel rank
        (form.linKernel (refine o) fun m => wDisc m * 1).toKern room term)
      = Meas.bind (Meas.bind (wt (Fin.succ t, r)).toFinsupp fun y => Meas.map cell (exitKernel rank
          (form.linKernel (refine o) fun m => wDisc m * 1).toKern room term y))
        fun xc' => (wt xc').toFinsupp := by
    intro o t r h
    rw [keptB, FinDist.equivB_iff] at h
    simpa only [exitDisc, FinDist.toFinsupp_bind, FinDist.toFinsupp_map, exitKernelL_toFinsupp]
      using h
  refine ⟨fun xc y hy => ?_, fun xc y hy => ?_, fun xc hxc o _ => ?_⟩
  · obtain ⟨s, rfl⟩ := hwt xc y hy
    rfl
  · obtain ⟨s, rfl⟩ := hwt xc y hy
    obtain ⟨t, r⟩ := xc
    clear hy
    revert t r s
    decide
  · obtain ⟨t, r⟩ := xc
    have ht : t ≠ 0 := by simpa [spec] using hxc
    obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.2 ht
    cases o with
    | left => exact hB _ t r (keptB_left t r)
    | right => exact hB _ t r (keptB_right t r)
    | stay => exact hB _ t r (keptB_stay t r)
    | right0 =>
      have h := hB _ t r (keptB_right t r)
      rw [← right0_eq] at h
      exact h

/-- the discounted value of the reward minus the effort under the behaviour that `mixed` induces,
from two rounds left in room 0, before the first option is chosen.

* `s`: the position in room 0

The result is a rational number. -/
noncomputable def discValue (s : Fin 2) : ℚ :=
  (form.optionForm spec told).linValue (fun m => m.fineOf.elim 1 wDisc) (spec.behaviour mixed)
    (fun m => m.fineOf.elim 0 effort) (fun m => m.fineOf.elim 1 fun _ => 1) (fun z => goal z.1)
    (.round 2 0 s, none)

/-- the coarse value of the same metric under `mixed` at two rounds left in room 0, with the inputs
computed from the fine form.  It has no parameters; the result is a rational number. -/
noncomputable def discCoarse : ℚ :=
  (form.macroForm spec).linValueRepl (fun _ => 1)
    (macroInputs form spec wDisc effort (fun _ => 1) goal) mixed (fun _ => 0) (fun _ => 1) (2, 0)

/-- **the coarse value is the mean of the two fine values** (the theorem `linValueRepl_macro_mean`
on the example).  It has no parameters. -/
theorem mixed_disc_mean : discCoarse = 1 / 2 * discValue 0 + 1 / 2 * discValue 1 := by
  refine (linValueRepl_macro_mean form spec told _ _ _ _ mixed form_wf.rank_lt coarse_wf.rank_lt
    refine_onMenu mixed_onMenu disc_kept (2, 0)).trans ?_
  simp only [spec, wt, FinDist.expect, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, smul_eq_mul]
  rfl

/-- **the fine values differ between the positions**: −57/512 from position 0 and −121/1024 from
position 1, by kernel evaluation on the reached states.  It has no parameters. -/
theorem mixed_disc_value : discValue 0 = -57 / 512 ∧ discValue 1 = -121 / 1024 := by
  unfold discValue EventGameForm.linValue
  rw [← linTable_eq (rank := (form.optionForm spec told).rank) _ (reached 0)
      (by decide +kernel) _ (by decide +kernel),
    ← linTable_eq (rank := (form.optionForm spec told).rank) _ (reached 1)
      (by decide +kernel) _ (by decide +kernel)]
  decide +kernel

/-- **the coarse value is −235/2048**, the mean of −57/512 and −121/1024.
It has no parameters. -/
theorem mixed_disc_coarse : discCoarse = -235 / 2048 := by
  rw [mixed_disc_mean, mixed_disc_value.1, mixed_disc_value.2]
  norm_num

/-- **the inputs are not the fine data for the discounted metric**: `InputsAgree` fails for every
set of retained states that contains the two positions of room 0 at two rounds left, since the
exactness theorem would give both the same value.  So the hypothesis of
`linValueRepl_macro_options` is not met by every metric, and `linValueRepl_macro_mean` applies to
a metric to which it does not.

* `ret`: the retained fine states
* `h0`, `h1`: the two positions of room 0 at two rounds left are retained

The result is that `InputsAgree` fails for the discounted reward minus effort. -/
theorem disc_not_inputsAgree (ret : St → Prop) (h0 : ret (.round 2 0 0)) (h1 : ret (.round 2 0 1)) :
    ¬ InputsAgree form spec wDisc effort (fun _ => 1) goal ret := by
  intro hI
  have h : ∀ s, ret (.round 2 0 s) → discCoarse = discValue s := fun s hs =>
    linValueRepl_macro_options form spec told _ _ _ _ mixed form_wf.rank_lt coarse_wf.rank_lt
      refine_onMenu mixed_onMenu ret hI (.round 2 0 s) hs
  have h2 := (h 0 h0).symm.trans (h 1 h1)
  rw [mixed_disc_value.1, mixed_disc_value.2] at h2
  norm_num at h2

end SafeAgents.BldgExample
