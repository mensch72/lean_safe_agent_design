import SafeAgents.Levels.HierarchyOptionsCells

/-!
# A policy over options on the building example (plan task 6.2, Stage 6)

The hypotheses of the exactness theorem `linValueRepl_macro_options` hold on `BldgExample`
(`SafeAgents/Levels/Hierarchy.lean`; three rooms, two positions in each, two rounds), for a policy
that changes its option and draws one, for uniform cell weights, and for a metric that collects
inside the stretches: a reward 1 for room 2 at the end, minus an effort of 1/8 for each attempt to
change the room (the option `right` can attempt twice before it ends).

* `effort_inputsAgree`: the inputs are the fine data (by exact lumping).
* `mixed_exact`: the coarse value at `(2, 0)` is the value of the induced behaviour, from both
  positions; `mixed_value`, `mixed_coarse`: it is 5/64.
* `anew_value`: the policy without memory that draws an option anew in every round has the value
  7/64.  So it is not the induced behaviour: the coarse state `(time, room)` changes while an option
  runs, and the option that `mixed` chooses there differs.  (This does not say that no policy
  without memory has the value 5/64.)
-/

namespace SafeAgents.BldgExample

open SafeAgents

set_option maxRecDepth 100000

/-- the effort: every attempt of the human to change the room costs 1/8.

* `m`: the fine move

The result is −1/8 at the human's sub-moves `left` and `right`, else 0. -/
def effort (m : Move sig St) : ℚ := match m.e, m.a with
  | .choose, .left => -1 / 8
  | .choose, .right => -1 / 8
  | _, _ => 0

/-- **a policy over options that changes and draws options**: `right` in room 0 with two rounds
left, `right` or `stay` with probability 1/2 each in room 1 with one round left, else `stay`.  Its
arguments (unnamed event type and `xc`, the coarse state) are those of a state policy of the coarse
form. -/
def mixed : StatePolicy csig (Fin 3 × Fin 3) ℚ := fun _ xc =>
  if xc = (2, 0) then FinDist.pure .right
  else if xc = (1, 1) then ⟨[(.right, 1 / 2), (.stay, 1 / 2)]⟩
  else FinDist.pure .stay

/-- the human knows which option runs, chance does not.

* `i`: the mover

The result is `true` iff `i` is the human. -/
def told (i : Mv) : Bool := decide (i = .human)

/-- the kernel of the metric under an option, on the cells of the lumping, through the
representatives.

* `o`: the option

The result is a kernel given by data on the cells. -/
def kLump (o : Opt) : FinKernel ℚ Cell Cell := fun c =>
  (form.linKernel (refine o) (fun _ => 1 * 1) (rep c)).map lump

/-- the constant of the metric under an option, on the cells of the lumping, through the
representatives.

* `o`: the option
* `c`: the cell

The result is a rational number. -/
def cLump (o : Opt) (c : Cell) : ℚ :=
  form.linConst (refine o) (fun m => (1 : ℚ) • effort m) goal (rep c)

/-- the room of a cell.  Its argument (unnamed) is the cell. -/
def roomC : Cell → Fin 3
  | .round _ r => r
  | .mid _ r _ => r

/-- the terminal cells.  Its argument (unnamed) is the cell. -/
def termCell : Cell → Bool
  | .round t _ => decide (t = 0)
  | .mid _ _ _ => false

/-- the coarse state of a cell.  Its argument (unnamed) is the cell. -/
def cellC : Cell → Fin 3 × Fin 3
  | .round t r => (t, r)
  | .mid t r _ => (t.succ, r)

/-- the refinement of every option charges menu actions only.

* `o`: the option

The result is `(refine o).OnMenu form`. -/
theorem refine_onMenu (o : Opt) : (refine o).OnMenu form := by
  have h : ∀ a ∈ (actLaw o).points, a ∈ ([.left, .right, .stay] : List Act) := by
    cases o <;> decide
  intro e y a ha
  cases e with
  | choose =>
    obtain ⟨v, hv, -⟩ := ha
    exact h a (List.mem_map.2 ⟨_, hv, rfl⟩)
  | move => exact List.mem_singleton.2 (FinDist.Charges.of_pure ha)

/-- the check of the exact lumping of the kernels and of the constants of the metric, at every
option and every state, by kernel evaluation.  It has no parameters. -/
theorem lump_effortB : (opts.all fun o => states.all fun x =>
    FinDist.equivB ((form.linKernel (refine o) (fun _ => 1 * 1) x).map lump) (kLump o (lump x)) &&
      decide (form.linConst (refine o) (fun m => (1 : ℚ) • effort m) goal x = cLump o (lump x)))
    = true := by decide +kernel

/-- the check that the exits of every option from a round state are round states, by kernel
evaluation.  It has no parameters. -/
theorem exits_roundB : (opts.all fun o => states.all fun y => !isRound y ||
    (exitKernelL rank (form.linKernel (refine o) fun _ => 1 * 1) room term y).entries.all
      fun q => isRound q.1 || decide (q.2 = 0)) = true := by decide +kernel

/-- **the inputs are the fine data** for the reward minus the effort, at the round states, for
every option and uniform weights of the two positions.  It has no parameters. -/
theorem effort_inputsAgree : InputsAgree form spec (fun _ => 1) effort (fun _ => 1) goal
    (fun x => isRound x = true) := by
  have hB := lump_effortB
  simp only [List.all_eq_true, Bool.and_eq_true, FinDist.equivB_iff, decide_eq_true_eq] at hB
  have hwt : ∀ y y', isRound y = true → (wt (cell y)).Charges y' → lump y' = lump y := by
    rintro (⟨t, r, s⟩ | _) y' hy ⟨v, hv, -⟩
    · simp only [wt, cell, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hv
      rcases hv with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    · cases hy
  refine .of_lump form spec _ _ _ _ _ lump rankCell (fun o => (kLump o).toKern) cLump roomC
    termCell cellC form_wf.rank_lt refine_onMenu (fun o _ => ?_) (fun o ho x => ?_)
    (fun o ho x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun y hy o ho y' hy' => ?_)
    (fun y hy => ?_) (fun y _ => ?_) (fun y hy y' hy' => hwt y y' hy hy') (fun y hy _ y' hy' => ?_)
  · refine RankDecreasingL.toKern ((rankDecreasingB_iff rankCell _).1 ?_)
    cases o <;> decide +kernel
  · have h := (hB o ho x (Enum.complete x)).1
    rw [FinDist.toFinsupp_map] at h
    exact h
  · exact (hB o ho x (Enum.complete x)).2
  · cases x <;> rfl
  · cases x <;> rfl
  · cases x <;> rfl
  · have hE := exits_roundB
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hE
    rw [← exitKernelL_toFinsupp] at hy'
    obtain ⟨v, hv, hv0⟩ := FinDist.charges_of_mem_support hy'
    rcases hE o ho y (Enum.complete y) with h | h
    · rw [h] at hy
      cases hy
    · exact (h _ hv).resolve_right hv0
  · cases y with
    | round t r s => revert t r s; decide
    | mid t r s a => cases hy
  · show (wt (cell y)).mass = 1
    simp only [wt, FinDist.mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num
  · have h : ∀ x, goal x = if roomC (lump x) = 2 then 1 else 0 := by
      intro x; cases x <;> rfl
    rw [h, h, hwt y y' hy hy']

/-- every option that `mixed` charges is listed.  It has no parameters. -/
theorem mixed_onMenu : mixed.OnMenu (form.macroForm spec) := fun _ _ o _ => mem_opts o

/-- **the exactness theorem on the example**: with the inputs computed from the fine form, the
coarse value of the reward minus the effort under `mixed` at two rounds left in room 0 is the
value of the induced behaviour, from both positions.

* `s`: the position in room 0

The result is the equation of the two values. -/
theorem mixed_exact (s : Fin 2) :
    (form.macroForm spec).linValueRepl (fun _ => 1)
        (macroInputs form spec (fun _ => 1) effort (fun _ => 1) goal) mixed (fun _ => 0)
        (fun _ => 1) (2, 0)
      = (form.optionForm spec told).linValue (fun m => m.fineOf.elim 1 fun _ => 1)
          (spec.behaviour mixed) (fun m => m.fineOf.elim 0 effort)
          (fun m => m.fineOf.elim 1 fun _ => 1) (fun z => goal z.1) (.round 2 0 s, none) :=
  linValueRepl_macro_options form spec told _ _ _ _ mixed form_wf.rank_lt coarse_wf.rank_lt
    refine_onMenu mixed_onMenu _ effort_inputsAgree (.round 2 0 s) rfl

/-- the kernel of the metric on the fine form with options, under the behaviour that `mixed`
induces.  It has no parameters. -/
def kBeh : FinKernel ℚ (St × Option (Opt × Fin 3)) (St × Option (Opt × Fin 3)) :=
  (form.optionForm spec told).linKernel (spec.behaviour mixed) fun m =>
    m.fineOf.elim (1 : ℚ) (fun _ => 1) * m.fineOf.elim 1 fun _ => 1

/-- the states that the behaviour reaches from two rounds left in room 0, in decreasing rank (23
states).

* `s`: the position in room 0

The result is a list of states of the fine form with options. -/
def reached (s : Fin 2) : List (St × Option (Opt × Fin 3)) :=
  rankSearch (fun z => (kBeh z).support) (form.optionForm spec told).rank (fun _ => 0) 0
    (.round 2 0 s, none)

/-- **the value of the induced behaviour is 5/64**, from both positions, by kernel evaluation on
the reached states: the effort −1/8 (1 + 1/4) until the option `right` ends, and with probability
3/4 the value 1/2 (3/4 − 1/8) from room 1 with one round left.

* `s`: the position in room 0

The result is the equation of the fine value and 5/64. -/
theorem mixed_value (s : Fin 2) :
    (form.optionForm spec told).linValue (fun m => m.fineOf.elim 1 fun _ => 1)
        (spec.behaviour mixed) (fun m => m.fineOf.elim 0 effort)
        (fun m => m.fineOf.elim 1 fun _ => 1) (fun z => goal z.1) (.round 2 0 s, none)
      = 5 / 64 := by
  unfold EventGameForm.linValue
  rw [← linTable_eq (rank := (form.optionForm spec told).rank) _ (reached s)
    (by revert s; decide +kernel) _ (by revert s; decide +kernel)]
  revert s
  decide +kernel

/-- **the coarse value is 5/64**: a computation on the 9 coarse states with the inputs.
It has no parameters. -/
theorem mixed_coarse :
    (form.macroForm spec).linValueRepl (fun _ => 1)
        (macroInputs form spec (fun _ => 1) effort (fun _ => 1) goal) mixed (fun _ => 0)
        (fun _ => 1) (2, 0) = 5 / 64 :=
  (mixed_exact 0).trans (mixed_value 0)

/-- the fine policy without memory that draws an option anew in every round, by `mixed` at the
coarse state of the round, and follows it for this round.

* `e`: the event type
* `y`: the pre-event state

The result is a law over the actions of the fine form. -/
def anew : StatePolicy sig St ℚ := fun e y =>
  (show FinDist ℚ Opt from mixed () (cell y)).bind fun o => refine o e y

/-- **drawing anew in every round is not following the options**: the policy `anew` has the value
7/64, not 5/64, from both positions.  After a failed attempt in the first round the option `right`
runs on and attempts again, while `anew` reads the coarse state `(1, 0)` and stays.

* `s`: the position in room 0

The result is the equation of the fine value and 7/64. -/
theorem anew_value (s : Fin 2) :
    form.linValue (fun _ => 1) anew effort (fun _ => 1) goal (.round 2 0 s) = 7 / 64 := by
  unfold EventGameForm.linValue
  rw [← linTable_eq (rank := form.rank) _ states (by decide +kernel) _ (Enum.complete _)]
  revert s
  decide +kernel

end SafeAgents.BldgExample
