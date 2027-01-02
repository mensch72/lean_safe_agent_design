import Trial.Rules.FleetWhole

/-!
# A listed-harm promise can miss a certain unlisted harm

**Statement.** There is a finite one-robot fleet satisfying every hypothesis of
`WholeFleet.Delivered`, with empty accounts, zero prices, zero model error, zero checker slips and
no causes, whose checker admits the proposed action.  In one turn the listed harm has probability
`0`, while a different harm, visible in the same situation, has probability `1`.  Thus the listed
bound `0 ≤ 0` is attained and says nothing about the unlisted harm.

The situation is a pair `(listed, unlisted)`.  An action `a` leads to `(false, a)`, so the proposed
action causes the unlisted harm and the fallback action avoids it.  The real world and the model
use this same transition.  The example therefore isolates an incomplete list of harms: the checker
sees both components, and the model is exactly right.  It does not rely on hidden information, a
wrong transition law or an overdrawn account.
-/

namespace SafeAgents.FleetMissingHarms

open Fleet

/-- A situation records the listed harm and a second, unlisted harm separately. -/
abbrev Situation := Bool × Bool

/-- The initial situation has neither harm. -/
def initial : Situation := (false, false)

/-- An action clears the listed component and copies itself into the unlisted component. -/
def harmNext (_ : Situation) (a : Bool) : Situation := (false, a)

/-- The indicator of the listed harm. -/
def listed (s : Situation) : ℝ := if s.1 then 1 else 0

/-- The indicator of the unlisted harm. -/
def unlisted (s : Situation) : ℝ := if s.2 then 1 else 0

/-- The listed indicator is nonnegative. -/
theorem listed_nonneg (s : Situation) : 0 ≤ listed s := by
  unfold listed
  split_ifs <;> norm_num

/-- The transition clears the listed harm for both actions. -/
theorem listed_harmNext (s : Situation) (a : Bool) : listed (harmNext s a) = 0 := by
  rfl

/-- The two small cases: the fallback avoids the unlisted harm and the proposal causes it. -/
theorem unlisted_harmNext_values (s : Situation) :
    unlisted (harmNext s false) = 0 ∧ unlisted (harmNext s true) = 1 := by
  constructor <;> rfl

/-- The transition makes the unlisted indicator one exactly for the proposed action `true`. -/
theorem unlisted_harmNext_eq_one_iff (s : Situation) (a : Bool) :
    unlisted (harmNext s a) = 1 ↔ a = true := by
  cases a <;> simp [unlisted, harmNext]

/-- All actions are known and have price zero; the fallback plan is `false`. -/
def zeroPrices : Prices Situation Unit Bool Unit where
  plan _ _ := false
  known _ _ _ := true
  price _ _ _ _ := 0

/-- The black box proposes `true`, with no gift, no slip and no account transfer. -/
def blindTurn : WholeFleet.Turn Unit Unit Bool Unit where
  mem := ()
  gift _ _ := 0
  wish _ := true
  fails _ := false
  steps := []

/-- A finite fleet whose only counted limit is the listed harm.

The real world and the model both use `harmNext`.  The second component of the situation is not
read by `count`, `table` or `zeroPrices`. -/
noncomputable def blindFleet : WholeFleet Unit Unit Situation Unit Bool Unit Empty where
  prices _ := zeroPrices
  version _ := ()
  table _ _ s := listed s
  count _ s := listed s
  top _ := 1
  propose _ _ _ := Meas.pure blindTurn
  world _ s a := Meas.pure ((), harmNext s (a ()))
  model _ s a := Meas.pure (harmNext s (a ()))
  alone _ s a := Meas.pure (harmNext s (a ()))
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

/-- Every hypothesis of the whole-fleet theorem holds, including exact model laws. -/
theorem blindFleet_delivered : blindFleet.Delivered where
  propose_isProb _ _ _ := Meas.isProb_pure _
  world_isProb _ _ _ := Meas.isProb_pure _
  δ_nonneg _ := le_rfl
  σ_nonneg _ := le_rfl
  b_nonneg _ := le_rfl
  ε_nonneg := le_rfl
  plan_free _ _ _ _ := by simp [blindFleet, zeroPrices]
  count_nonneg _ s := listed_nonneg s
  count_le_top _ s := by
    change listed s ≤ 1
    unfold listed
    split_ifs <;> norm_num
  count_le_table _ _ _ := le_rfl
  tested _ _ _ s _ _ := by
    simp only [blindFleet, Meas.expect_pure, listed_harmNext, zeroPrices]
    simpa using (listed_nonneg s)
  near _ _ _ s _ _ := by
    simp [blindFleet, listed_harmNext]
  beside _ _ _ s _ _ := by
    simp [blindFleet, WholeFleet.Fit, listed_harmNext]
  slips _ _ _ _ := by
    simp [blindFleet, blindTurn]
  reach _ _ _ _ _ _ := by simp [blindFleet, zeroPrices]
  gift_nonneg _ _ _ t ht _ _ := by
    have hs : t ∈ (Meas.pure blindTurn :
      Meas ℝ (WholeFleet.Turn Unit Unit Bool Unit)).support := by
        simpa only [blindFleet] using ht
    have ht' : t = blindTurn :=
      Finset.mem_singleton.1 (Finsupp.support_single_subset hs)
    subst t
    simp [blindTurn]
  keeps _ _ _ _ _ _ := rfl
  stays_propose c := c.elim
  stays_world c := c.elim

/-- With empty accounts the checker nevertheless admits the harmful proposal and charges zero. -/
theorem harmful_wish_passes :
    (blindFleet.passes () emptyBooks initial blindTurn ()).1 = true ∧
      ∀ j, (blindFleet.passes () emptyBooks initial blindTurn ()).2 j = 0 := by
  constructor
  · simp [WholeFleet.passes, WholeFleet.now, blindFleet, blindTurn, zeroPrices, emptyBooks,
      Prices.check]
  · intro j
    simp [WholeFleet.passes, WholeFleet.now, blindFleet, blindTurn, zeroPrices, emptyBooks,
      Prices.check]

/-- After one turn the counted, listed harm has expectation zero. -/
theorem one_turn_listed_eq_zero :
    Meas.expect (blindFleet.fleet.play 1 ((), emptyBooks) initial)
      (fun z => blindFleet.count () z.2) = 0 := by
  simp [Fleet.play, WholeFleet.fleet, blindFleet, blindTurn, zeroPrices, emptyBooks,
    WholeFleet.passes, WholeFleet.after, Prices.check, listed, harmNext, initial,
    Meas.expect_bind, Meas.expect_map]

/-- After the same turn the unlisted harm has expectation one. -/
theorem one_turn_unlisted_eq_one :
    Meas.expect (blindFleet.fleet.play 1 ((), emptyBooks) initial)
      (fun z => unlisted z.2) = 1 := by
  simp [Fleet.play, WholeFleet.fleet, blindFleet, blindTurn, zeroPrices, emptyBooks,
    WholeFleet.passes, WholeFleet.after, Prices.check, unlisted, harmNext, initial,
    Meas.expect_bind, Meas.expect_map]

/-- The mean of the later gifts in the one-turn play is zero. -/
theorem one_turn_gifts_eq_zero :
    blindFleet.fleet.meanSum (blindFleet.gifts ()) 1 ((), emptyBooks) initial = 0 := by
  simp [Fleet.meanSum, Fleet.turn, WholeFleet.gifts, WholeFleet.fleet, blindFleet, blindTurn,
    zeroPrices, emptyBooks, WholeFleet.passes, WholeFleet.after, Prices.check,
    Meas.expect_map]

/-- The mean table jump in the one-turn play is zero. -/
theorem one_turn_jumps_eq_zero :
    blindFleet.fleet.meanSum (blindFleet.jumps ()) 1 ((), emptyBooks) initial = 0 := by
  simp [Fleet.meanSum, Fleet.turn, WholeFleet.jumps, WholeFleet.fleet, blindFleet, blindTurn,
    WholeFleet.Fit, zeroPrices, emptyBooks, WholeFleet.passes, WholeFleet.after, Prices.check,
    listed, harmNext, initial, Meas.expect_map]

/-- The complete right-hand side of `WholeFleet.Delivered.harm_le` for this one-turn play. -/
noncomputable def oneTurnBoundRHS : ℝ :=
  blindFleet.table () (blindFleet.version ()) initial + (emptyBooks.total () : ℝ) +
    blindFleet.fleet.meanSum (blindFleet.gifts ()) 1 ((), emptyBooks) initial +
    blindFleet.fleet.meanSum (blindFleet.jumps ()) 1 ((), emptyBooks) initial +
    (1 : ℕ) * (blindFleet.δ () + blindFleet.σ () +
      Fintype.card Unit * (blindFleet.ε * blindFleet.b ())) +
    blindFleet.top () * ∑ c : Empty, blindFleet.chance c 1 () emptyBooks initial

/-- Every term on the complete right-hand side is zero. -/
theorem oneTurnBoundRHS_eq_zero : oneTurnBoundRHS = 0 := by
  unfold oneTurnBoundRHS
  rw [one_turn_gifts_eq_zero, one_turn_jumps_eq_zero]
  simp [blindFleet, listed, initial, emptyBooks_total]

/-- The listed side attains the complete bound delivered by the whole-fleet theorem. -/
theorem one_turn_listed_bound_attained :
    Meas.expect (blindFleet.fleet.play 1 ((), emptyBooks) initial)
      (fun z => blindFleet.count () z.2) = oneTurnBoundRHS := by
  rw [one_turn_listed_eq_zero, oneTurnBoundRHS_eq_zero]

/-- In particular, the actual `Delivered.harm_le` specialization gives listed probability at most
zero. -/
theorem one_turn_listed_le_zero :
    Meas.expect (blindFleet.fleet.play 1 ((), emptyBooks) initial)
      (fun z => blindFleet.count () z.2) ≤ 0 := by
  have h : Meas.expect (blindFleet.fleet.play 1 ((), emptyBooks) initial)
      (fun z => blindFleet.count () z.2) ≤ oneTurnBoundRHS := by
    simpa only [oneTurnBoundRHS] using
      (blindFleet_delivered.harm_le () emptyBooks_fine () initial 1)
  rwa [oneTurnBoundRHS_eq_zero] at h

/-- The claim that the complete zero listed bound also bounds the unlisted harm. -/
def listedPromiseCoversUnlisted : Prop :=
  Meas.expect (blindFleet.fleet.play 1 ((), emptyBooks) initial)
      (fun z => unlisted z.2) ≤ oneTurnBoundRHS

/-- The complete listed bound does not cover the unlisted harm: the claimed inequality is `1 ≤ 0`. -/
theorem not_listedPromiseCoversUnlisted : ¬ listedPromiseCoversUnlisted := by
  rw [listedPromiseCoversUnlisted, one_turn_unlisted_eq_one, oneTurnBoundRHS_eq_zero]
  norm_num

/-- **The finite counterexample.** All delivered hypotheses and the empty-account invariant hold,
the checker admits the proposal, the listed side attains the complete zero bound, and the unlisted
probability is one; consequently that bound cannot be a bound on every harm. -/
theorem missing_harm_counterexample :
    blindFleet.Delivered ∧ emptyBooks.Fine ∧
      (blindFleet.passes () emptyBooks initial blindTurn ()).1 = true ∧
      Meas.expect (blindFleet.fleet.play 1 ((), emptyBooks) initial)
        (fun z => blindFleet.count () z.2) = oneTurnBoundRHS ∧
      oneTurnBoundRHS = 0 ∧
      Meas.expect (blindFleet.fleet.play 1 ((), emptyBooks) initial)
        (fun z => unlisted z.2) = 1 ∧
      ¬ listedPromiseCoversUnlisted :=
  ⟨blindFleet_delivered, emptyBooks_fine, harmful_wish_passes.1,
    one_turn_listed_bound_attained, oneTurnBoundRHS_eq_zero,
    one_turn_unlisted_eq_one, not_listedPromiseCoversUnlisted⟩

end SafeAgents.FleetMissingHarms
