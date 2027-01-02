import Trial.Rules.FleetWhole

/-!
# A listed harm that happens only after the model's terminal horizon

**Statement.** There is a finite one-robot fleet satisfying every hypothesis of
`WholeFleet.Delivered`, with empty accounts, zero prices, zero model error, zero checker slips and
no causes, whose checker admits the proposed action.  The situation has a terminal-horizon flag:
after one turn it is true and stays true, which is the model's terminal horizon.  The counted
listed harm is always zero.  In hidden memory, one turn after the terminal-horizon flag has become
true, a second, post-horizon harm becomes true with probability one.

The fleet models the boundary of condition C2 of the fleet report: `WholeFleet.count` reads only
the situation `S`, while the model's terminal horizon ends the situations before the delayed harm
appears in the background `Ω`.  The listed inequality `WholeFleet.Delivered.harm_le` is therefore
attained at zero after two turns, but it cannot bound the post-horizon harm.  Unlike
`SafeAgents.FleetMissingHarms.missing_harm_counterexample`, the delayed harm is zero before and at the
terminal horizon and occurs only after it; this isolates the end-of-model-time omission rather
than an incomplete list read in the same situation.
-/

namespace SafeAgents.FleetPostHorizon

open Fleet

/-- The memory records whether the harm that comes after the model's horizon has occurred. -/
abbrev Memory := Bool

/-- The situation records whether the model's terminal horizon has been reached. -/
abbrev Phase := Bool

/-- The memory and the situation after one turn.

The situation flag becomes true on the first turn and stays true; the late harm in the memory
becomes true only on a turn that starts after the terminal-horizon flag is already true. -/
def nextState (mem phase : Bool) : Bool × Bool :=
  (if phase then true else mem, true)

/-- The situation law of the exact model: it agrees with `nextState` on its situation
component. -/
def modelPhase (phase : Bool) : Bool :=
  (nextState false phase).2

/-- The memory after one turn. -/
theorem nextState_mem (mem phase : Bool) :
    (nextState mem phase).1 = if phase then true else mem := rfl

/-- The situation flag after one turn. -/
theorem nextState_phase (mem phase : Bool) :
    (nextState mem phase).2 = true := rfl

/-- The model's horizon is one turn: from `false` the next situation flag is `true`. -/
theorem modelPhase_false : modelPhase false = true := rfl

/-- The model's horizon flag stays true after it has been reached. -/
theorem modelPhase_true : modelPhase true = true := rfl

/-- All actions are known and have price zero; the fallback plan is `false`. -/
def zeroPrices : Prices Bool Unit Bool Unit where
  plan _ _ := false
  known _ _ _ := true
  price _ _ _ _ := 0

/-- The black box proposes `true`, with no gift, no slip and no account transfer. -/
def turn : WholeFleet.Turn Bool Unit Bool Unit where
  mem := false
  gift _ _ := 0
  wish _ := true
  fails _ := false
  steps := []

/-- A finite fleet whose single counted limit is identically zero, with a one-turn model horizon
and a delayed harm in the background memory. -/
noncomputable def horizonFleet :
    WholeFleet Bool Unit Bool Unit Bool Unit Empty where
  prices _ := zeroPrices
  version _ := ()
  table _ _ _ := 0
  count _ _ := 0
  top _ := 1
  propose _ _ _ := Meas.pure turn
  world mem phase _ := Meas.pure (nextState mem phase)
  model _ phase _ := Meas.pure (modelPhase phase)
  alone _ phase _ := Meas.pure (modelPhase phase)
  cause c _ := c.elim
  δ _ := 0
  σ _ := 0
  b _ := 0
  ε := 0

/-- The empty accounts, with nothing in transit. -/
def emptyBooks : Books Unit Unit := ⟨fun _ _ => 0, []⟩

/-- The empty accounts satisfy the bookkeeping invariant. -/
theorem emptyBooks_fine : emptyBooks.Fine where
  held _ _ := le_rfl
  sent p hp := by simp [emptyBooks] at hp

/-- The total empty allowance is zero. -/
theorem emptyBooks_total : (emptyBooks.total () : ℝ) = 0 := by
  simp [emptyBooks, Books.total]

/-- Every hypothesis of the whole-fleet theorem holds for the horizon fleet. -/
theorem horizonFleet_delivered : horizonFleet.Delivered where
  propose_isProb _ _ _ := Meas.isProb_pure _
  world_isProb _ _ _ := Meas.isProb_pure _
  δ_nonneg _ := le_rfl
  σ_nonneg _ := le_rfl
  b_nonneg _ := le_rfl
  ε_nonneg := le_rfl
  plan_free _ _ _ _ := by simp [horizonFleet, zeroPrices]
  count_nonneg _ _ := le_rfl
  count_le_top _ _ := by
    change (0 : ℝ) ≤ 1
    norm_num
  count_le_table _ _ _ := le_rfl
  tested _ _ _ _ _ _ := by
    simp only [horizonFleet, WholeFleet.now, zeroPrices, Meas.expect_pure]
    norm_num
  near _ _ _ _ _ _ := by
    simp [horizonFleet, Meas.expect_pure]
  beside _ _ _ _ _ _ := by
    simp [horizonFleet, WholeFleet.Fit, Meas.expect_pure]
  slips _ _ _ _ := by
    simp [horizonFleet, turn, Meas.expect_pure]
  reach _ _ _ _ _ _ := by
    simp [horizonFleet, zeroPrices]
  gift_nonneg _ _ _ t ht _ _ := by
    have hs : t ∈ (Meas.pure turn : Meas ℝ
      (WholeFleet.Turn Bool Unit Bool Unit)).support := by
        simpa only [horizonFleet] using ht
    have ht' : t = turn :=
      Finset.mem_singleton.1 (Finsupp.support_single_subset hs)
    subst t
    simp [turn]
  keeps _ _ _ _ _ _ := rfl
  stays_propose c := c.elim
  stays_world c := c.elim

/-- The indicator of the harm that occurs only after the model's terminal horizon. -/
def postHorizonHarm (z : (Bool × Books Unit Unit) × Bool) : ℝ :=
  if z.1.1 then 1 else 0

/-- After one turn the situation flag has reached the model's terminal horizon. -/
theorem one_turn_at_horizon :
    Meas.expect (horizonFleet.fleet.play 1 (false, emptyBooks) false)
      (fun z => if z.2 = true then (1 : ℝ) else 0) = 1 := by
  simp [Fleet.play, WholeFleet.fleet, horizonFleet, turn, zeroPrices, emptyBooks,
    WholeFleet.passes, WholeFleet.after, Prices.check, nextState, modelPhase,
    Meas.expect_bind, Meas.expect_map]

/-- Before the horizon is crossed the post-horizon harm is absent: after one turn it has
expectation zero. -/
theorem one_turn_postHorizonHarm_eq_zero :
    Meas.expect (horizonFleet.fleet.play 1 (false, emptyBooks) false)
      postHorizonHarm = 0 := by
  simp [Fleet.play, WholeFleet.fleet, horizonFleet, turn, zeroPrices, emptyBooks,
    WholeFleet.passes, WholeFleet.after, Prices.check, nextState, modelPhase,
    postHorizonHarm, Meas.expect_bind, Meas.expect_map]

/-- After the horizon turn has ended, the background harm occurs on the next turn with
expectation one. -/
theorem two_turns_postHorizonHarm_eq_one :
    Meas.expect (horizonFleet.fleet.play 2 (false, emptyBooks) false)
      postHorizonHarm = 1 := by
  simp [Fleet.play, WholeFleet.fleet, horizonFleet, turn, zeroPrices, emptyBooks,
    WholeFleet.passes, WholeFleet.after, Prices.check, nextState, modelPhase,
    postHorizonHarm, Meas.expect_bind, Meas.expect_map]

/-- The counted listed harm is zero after two turns. -/
theorem two_turns_count_eq_zero :
    Meas.expect (horizonFleet.fleet.play 2 (false, emptyBooks) false)
      (fun z => horizonFleet.count () z.2) = 0 := by
  simp [Fleet.play, WholeFleet.fleet, horizonFleet, turn, zeroPrices, emptyBooks,
    WholeFleet.passes, WholeFleet.after, Prices.check, nextState, modelPhase,
    Meas.expect_bind, Meas.expect_map]

/-- The mean of later gifts is zero in the two-turn play. -/
theorem two_turns_gifts_eq_zero :
    horizonFleet.fleet.meanSum (horizonFleet.gifts ()) 2 (false, emptyBooks) false = 0 := by
  simp [Fleet.meanSum, Fleet.turn, WholeFleet.gifts, WholeFleet.fleet, horizonFleet, turn,
    zeroPrices, emptyBooks, WholeFleet.passes, WholeFleet.after, Prices.check,
    nextState, modelPhase, Meas.expect_map]

/-- The mean table jump is zero in the two-turn play. -/
theorem two_turns_jumps_eq_zero :
    horizonFleet.fleet.meanSum (horizonFleet.jumps ()) 2 (false, emptyBooks) false = 0 := by
  simp [Fleet.meanSum, Fleet.turn, WholeFleet.jumps, WholeFleet.fleet, horizonFleet, turn,
    zeroPrices, emptyBooks, WholeFleet.passes, WholeFleet.after, WholeFleet.Fit,
    Prices.check, nextState, modelPhase, Meas.expect_map]

/-- The complete right-hand side of `WholeFleet.Delivered.harm_le` for the two-turn play. -/
noncomputable def twoTurnBoundRHS : ℝ :=
  horizonFleet.table () (horizonFleet.version false) false +
    (emptyBooks.total () : ℝ) +
    horizonFleet.fleet.meanSum (horizonFleet.gifts ()) 2 (false, emptyBooks) false +
    horizonFleet.fleet.meanSum (horizonFleet.jumps ()) 2 (false, emptyBooks) false +
    (2 : ℕ) * (horizonFleet.δ () + horizonFleet.σ () +
      Fintype.card Unit * (horizonFleet.ε * horizonFleet.b ())) +
    horizonFleet.top () * ∑ c : Empty,
      horizonFleet.chance c 2 false emptyBooks false

/-- Every term on the complete right-hand side is zero. -/
theorem twoTurnBoundRHS_eq_zero : twoTurnBoundRHS = 0 := by
  unfold twoTurnBoundRHS
  rw [two_turns_gifts_eq_zero, two_turns_jumps_eq_zero]
  simp [horizonFleet, emptyBooks_total]

/-- The counted listed side attains the complete bound at zero. -/
theorem two_turns_count_bound_attained :
    Meas.expect (horizonFleet.fleet.play 2 (false, emptyBooks) false)
      (fun z => horizonFleet.count () z.2) = twoTurnBoundRHS := by
  rw [two_turns_count_eq_zero, twoTurnBoundRHS_eq_zero]

/-- The claim that the complete listed zero bound also bounds the harm after the model's
terminal horizon. -/
def listedPromiseCoversPostHorizon : Prop :=
  Meas.expect (horizonFleet.fleet.play 2 (false, emptyBooks) false) postHorizonHarm ≤
    twoTurnBoundRHS

/-- The listed bound does not cover the post-horizon harm: the inequality is `1 ≤ 0`. -/
theorem not_listedPromiseCoversPostHorizon : ¬ listedPromiseCoversPostHorizon := by
  rw [listedPromiseCoversPostHorizon, two_turns_postHorizonHarm_eq_one,
    twoTurnBoundRHS_eq_zero]
  norm_num

/-- **The finite post-horizon counterexample.** All delivered hypotheses and the empty-account
invariant hold; after one turn the model's horizon flag is reached with probability one and the
post-horizon harm is still zero; after two turns the counted listed harm and its complete bound
are both zero, while the harm that appears after the terminal horizon has expectation one. -/
theorem post_horizon_harm_counterexample :
    horizonFleet.Delivered ∧ emptyBooks.Fine ∧
      Meas.expect (horizonFleet.fleet.play 1 (false, emptyBooks) false)
        (fun z => if z.2 = true then (1 : ℝ) else 0) = 1 ∧
      Meas.expect (horizonFleet.fleet.play 1 (false, emptyBooks) false)
        postHorizonHarm = 0 ∧
      Meas.expect (horizonFleet.fleet.play 2 (false, emptyBooks) false)
        (fun z => horizonFleet.count () z.2) = twoTurnBoundRHS ∧
      twoTurnBoundRHS = 0 ∧
      Meas.expect (horizonFleet.fleet.play 2 (false, emptyBooks) false)
        postHorizonHarm = 1 ∧
      ¬ listedPromiseCoversPostHorizon :=
  ⟨horizonFleet_delivered, emptyBooks_fine, one_turn_at_horizon,
    one_turn_postHorizonHarm_eq_zero, two_turns_count_bound_attained,
    twoTurnBoundRHS_eq_zero, two_turns_postHorizonHarm_eq_one,
    not_listedPromiseCoversPostHorizon⟩

end SafeAgents.FleetPostHorizon
