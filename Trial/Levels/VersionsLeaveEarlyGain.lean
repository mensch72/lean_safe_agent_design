import Trial.Levels.VersionsLeaveEarlyEx

/-!
# An example where it pays to break an option off

The person of `VersionsLeaveEarlyEx.lean` chooses between two doors and sees only on the way whether
the first one is blocked.

* `HallDoors.coarse_le`: in the coarse model every policy over the two options, also one that draws
  lots, has at most the value 3/4 at the hall: the option “first door” is worth 1/2 there, “second
  door” 3/4.
* `HallDoors.leaveEarly_hall`: if the person goes on with the first door when it is clear and with
  the second one otherwise, the hall is worth 7/8, whatever the option at the start.
* `HallDoors.leaveEarly_gain`: so the gain is strict, and no policy of the coarse model has it.
* `HallDoors.follow_le_followBetter`: no state loses value, by the general theorem
  `optionValue_le_leaveEarly`.
-/

namespace SafeAgents

namespace HallDoors

/-! ### The coarse model -/

/-- The coarse model is exact at the hall and at the ends: its inputs are those of the option from
the hall. -/
theorem inputs_agree : InputsAgree game spec (fun _ => (1 : ℚ)) (fun _ => (0 : ℚ)) (fun _ => 1)
    prize (fun y => room y = y) where
  exits := fun y hy o _ y' hy' => by
    have hk := (game.linKernel_rankDecreasing game_wf.rank_lt (spec.refine o) (refine_onMenu o)
      fun _ => (1 : ℚ) * 1).toKern
    obtain ⟨h1, h2⟩ := elimKernel_support (Z := exitSet spec.cellOf spec.term y) hk y y' hy'
    cases y <;> cases y' <;>
      first
        | rfl
        | exact absurd hy (by decide)
        | exact absurd h2 (by decide)
        | exact absurd (show _ ∈ exitSet room isEnd St.hall from ⟨rfl, rfl⟩) h1
  const := fun y hy _ o _ => by
    change (FinDist.pure (room y)).expect _ = _
    rw [FinDist.expect_pure, hy]
  kern := fun y hy _ o _ => by
    change Meas.bind (FinDist.pure (room y)).toFinsupp _ = _
    rw [FinDist.toFinsupp_pure, Meas.pure_bind, hy]
  term := fun y _ => by cases y <;> rfl
  bound := fun y hy _ => by
    change (FinDist.pure (room y)).expect prize = _
    rw [FinDist.expect_pure, hy]

/-- the value that the coarse model gives to each coarse state under a policy over options.

* `σc`: the policy over options -/
noncomputable def coarseValue (σc : StatePolicy (macroSig sig () Unit Opt [.goA, .goB]) St ℚ) :
    St → ℚ :=
  (game.macroForm spec).linValueRepl (fun _ => 1)
    (macroInputs game spec (fun _ => 1) (fun _ => 0) (fun _ => 1) prize) σc (fun _ => 0) fun _ => 1

/-- **No policy of the coarse model is worth more than 3/4 at the hall**, also if it draws lots.

* `σc`: the policy over options
* `hσc`: the hypothesis that it is a probability at each coarse state

The result is `coarseValue σc .hall ≤ 3 / 4`. -/
theorem coarse_le (σc : StatePolicy (macroSig sig () Unit Opt [.goA, .goB]) St ℚ)
    (hσc : ∀ xc, (σc () xc).IsProb) : coarseValue σc .hall ≤ 3 / 4 := by
  have hon : σc.OnMenu (game.macroForm spec) := fun _ _ o _ => by
    change o ∈ [Opt.goA, Opt.goB]
    cases o
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  have h : coarseValue σc .hall = (σc () St.hall).expect fun o =>
      follow (σc ()) (.hall, (o, .hall)) :=
    linValueRepl_macro_optionMemory game spec (fun _ => 1) (fun _ => 0) (fun _ => 1) prize σc
      game_wf.rank_lt coarse_wf.rank_lt refine_onMenu hon (fun xc => (hσc xc).2) _ inputs_agree
      .hall rfl
  obtain ⟨-, -, -, -, h5, h6⟩ := follow_values (law := σc ()) fun xc => (hσc xc).2
  rw [h, ← optionLaw_expect_const (σc () St.hall) (3 / 4 : ℚ) (hσc _).2]
  refine FinDist.expect_mono_charges (hσc _).1 fun o _ => ?_
  cases o
  · rw [h5]
    norm_num
  · rw [h6]

/-! ### The values with changes -/

/-- the value if the person may change the option on the way.

* `law`: the policy over options
* `z`: the state with the running option and its cell -/
noncomputable def followBetter (law : St → FinDist ℚ Opt) (z : St × (Opt × St)) : ℚ :=
  (game.leaveEarly spec law better).linValue (fun _ => 1) spec.followOption (fun _ => 0)
    (fun _ => 1) (fun z => prize z.1) z

/-- One move ahead, with changes on the way.

* `law`: the policy over options
* `x`: the state
* `r`: the running option and its cell

The result is the equation of `EventGameForm.updValue_eq` for this example with changes. -/
theorem followBetter_eq (law : St → FinDist ℚ Opt) (x : St) (r : Opt × St) :
    followBetter law (x, r) = (if game.isTerminal x then prize x else 0) +
      (game.pre x).expect fun p => (refine r.1 p.1 p.2).expect fun a =>
        (game.land p.1 p.2 a).expect fun x' => ((spec.nextOption law r x').map fun r' =>
          (better x' r'.1, spec.cellOf x')).expect fun r' =>
            (1 : ℚ) * (0 + 1 * followBetter law (x', r')) := by
  have h : followBetter law = game.updValue (fun r _ _ _ x' => (spec.nextOption law r x').map
      fun r' => (better x' r'.1, spec.cellOf x')) spec.followOption (fun _ => 1) (fun _ => 0)
      (fun _ => 1) prize := rfl
  rw [h]
  exact game.updValue_eq game_wf.rank_lt _ spec.followOption
    (fun e z a ha => refine_onMenu z.2.1 e z.1 a ha) (fun _ => 1) (fun _ => 0) (fun _ => 1) prize x
    r

/-- **With changes on the way the hall is worth 7/8**, whatever the option at the start.

* `law`: the policy over options
* `hlaw`: the hypothesis that it draws one option with total probability 1
* `o`: the option at the start

The result is `followBetter law (.hall, (o, .hall)) = 7 / 8`. -/
theorem leaveEarly_hall {law : St → FinDist ℚ Opt} (hlaw : ∀ xc, (law xc).mass = 1) (o : Opt) :
    followBetter law (.hall, (o, .hall)) = 7 / 8 := by
  have eqn := followBetter_eq law
  have ends : ∀ {x : St}, isEnd x = true → ∀ r, followBetter law (x, r) = prize x := by
    intro x hx r
    rw [eqn]
    cases x <;> simp [isEnd] at hx <;> simp [game, EventGameForm.isTerminal, FinDist.expect]
  have door : ∀ (x : St) (o : Opt) (a : Ac) (x' : St), game.pre x = ⟨[(((), x), 1)]⟩ →
      refine o () x = FinDist.pure a → game.land () x a = ⟨[(x', 1)]⟩ → isEnd x' = true →
      followBetter law (x, (o, .hall)) = prize x' := by
    intro x o a x' h1 h2 h3 h4
    rw [eqn, h1, expect_one]
    simp only [EventGameForm.isTerminal, h1, h2, FinDist.expect_pure, h3, expect_one,
      ends h4, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, zero_add, one_mul,
      FinDist.expect_map, next_end hlaw _ h4]
  have h1 : game.pre .hall = ⟨[(((), .hall), 1)]⟩ := rfl
  have h2 : refine o () .hall = FinDist.pure .walk := by simp [refine]
  have h3 : game.land () .hall .walk = ⟨[(.clear, 1 / 2), (.blocked, 1 / 2)]⟩ := rfl
  have c1 : followBetter law (.clear, (better .clear o, spec.cellOf .clear)) = 1 :=
    door .clear .goA .doorA .first rfl (by simp [refine]) rfl rfl
  have c2 : followBetter law (.blocked, (better .blocked o, spec.cellOf .blocked)) = 3 / 4 :=
    door .blocked .goB .doorB .second rfl (by simp [refine]) rfl rfl
  rw [eqn, h1, expect_one]
  simp only [EventGameForm.isTerminal, h1, h2, FinDist.expect_pure, h3, expect_two,
    List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, zero_add, one_mul, FinDist.expect_map,
    next_way law o (x := .clear) ⟨rfl, rfl⟩, next_way law o (x := .blocked) ⟨rfl, rfl⟩, c1, c2]
  norm_num

/-- **No state loses value by the changes**, whatever option runs there: this is the general theorem
`optionValue_le_leaveEarly` for this example.

* `law`: the policy over options
* `hlaw`: the hypothesis that it is a probability at each coarse state
* `x`: the state
* `r`: the running option and its cell

The result is the inequality of the values without and with changes. -/
theorem follow_le_followBetter {law : St → FinDist ℚ Opt} (hlaw : ∀ xc, (law xc).IsProb) (x : St)
    (r : Opt × St) : follow law (x, r) ≤ followBetter law (x, r) :=
  optionValue_le_leaveEarly game_wf spec refine_onMenu refine_nonNeg law (fun xc => (hlaw xc).1)
    (w := fun _ => 1) (cm := fun _ => 0) (κ := fun _ => 1) (fun _ _ => by norm_num) (cont := prize)
    better (better_ok fun xc => (hlaw xc).2) x r

/-- **The gain is strict, and no policy of the coarse model has it.**  For every policy over options
the value with changes on the way is greater at the hall, for either option at the start, than the
value that the coarse model gives to the hall under any policy over options.

* `σc`: a policy over options of the coarse model
* `hσc`: the hypothesis that it is a probability at each coarse state
* `law`: the policy over options with which the changes are made
* `hlaw`: the hypothesis that it draws one option with total probability 1
* `o`: the option at the start

The result is the strict inequality, 3/4 at most against 7/8. -/
theorem leaveEarly_gain (σc : StatePolicy (macroSig sig () Unit Opt [.goA, .goB]) St ℚ)
    (hσc : ∀ xc, (σc () xc).IsProb) {law : St → FinDist ℚ Opt} (hlaw : ∀ xc, (law xc).mass = 1)
    (o : Opt) : coarseValue σc .hall < followBetter law (.hall, (o, .hall)) := by
  rw [leaveEarly_hall hlaw o]
  exact lt_of_le_of_lt (coarse_le σc hσc) (by norm_num)

end HallDoors

end SafeAgents
