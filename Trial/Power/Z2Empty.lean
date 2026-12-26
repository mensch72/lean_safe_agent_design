import SafeAgents.Power.Axioms.SMZ2
import Trial.Power.SemiMarkovReadings

/-!
# Trial: Four claims on a component that is decided at once are empty: nothing meets their axioms

The four claims about a component decided at once, `TickZ2`, `TickP8Z`
(`Trial/Power/TickReadings.lean`) and `SMZ2`, `SMP8Z` (`Trial/Power/SemiMarkovReadings.lean`), are
theorems, but **only emptily** (wave 12, task S3TC): no capability object and individual power meet
their hypotheses.  The axiom (I7-Z) as read there (`AxiomI7Z`, `AxiomI7ZSM`) speaks about every
admissible race product with a component decided at once.  It does not ask that the plays of the
second component end by a waypoint move (`EventGameForm.WaypointBeforeEnd`).  A product whose
second component stops inside its event stops there itself, so the first component never moves and
the capabilities of the pairs do not multiply; (I7-Z) then makes the individual power constant
where (I5a) and formula (2) make it vary (`not_axiomI7Z_of_axiomI5aTick`,
`not_axiomI7Z_of_logPowTick`, `SafeAgents/Power/Axioms/TickZ2.lean`; `not_axiomI7ZSM_of_axiomI5aSM`,
`not_axiomI7ZSM_of_logPowSM`, `SafeAgents/Power/Axioms/SMZ2.lean`).

* `tickZ2`, `tickP8Z`, `smZ2`, `smP8Z`: the claims, proved emptily.
* `not_tickZ2_hypotheses`, `not_tickP8Z_hypotheses`, `not_smZ2_hypotheses`,
  `not_smP8Z_hypotheses`: the hypotheses on the capability and on the individual power that
  contradict each other, without the rest of the claims.
-/

namespace SafeAgents

/-- **The hypotheses of `TickZ2` contradict each other** [proved]: no objects meet the power form
of the level C, the sum form of the level I, (I7-Z) and (I5a) on the Tick domain.  The sum form
is used only for this: the power is a function of the list of capabilities.

It has no parameters; the result is the proposition that no such objects exist. -/
theorem not_tickZ2_hypotheses : ¬ ∃ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ),
    TickGACPowForm C ∧ TickIPSumForm C I f F ∧ AxiomI7Z I ∧ AxiomI5aTick C I := by
  rintro ⟨C, I, f, F, hC, hI, h7, h5⟩
  exact not_axiomI7Z_of_axiomI5aTick (Z2Gadget.meanForm_of_powForm hC)
    (fun m v v' h h' => (hI.2.2.2.2 m v h).trans (hI.2.2.2.2 m v' h').symm) h5 h7

/-- **The hypotheses of `TickP8Z` contradict each other** [proved]: no objects meet the power form
of the level C, formula (2) and (I7-Z) on the Tick domain.

It has no parameters; the result is the proposition that no such objects exist. -/
theorem not_tickP8Z_hypotheses : ¬ ∃ (C : GACObject ℝ) (I : IPObject ℝ),
    TickGACPowForm C ∧ TickIPPaperForm C I ∧ AxiomI7Z I := by
  rintro ⟨C, I, hC, ⟨lam, ζ, hlam, hζ, hI⟩, h7⟩
  exact not_axiomI7Z_of_logPowTick (Z2Gadget.meanForm_of_powForm hC) hlam (one_pos.trans hζ) hI h7

/-- **The hypotheses of `SMZ2` contradict each other** [proved]: no objects meet the power form of
the level C, the sum form of the level I, (I7-Z) and (I5a) on the SemiMarkov domain.

It has no parameters; the result is the proposition that no such objects exist. -/
theorem not_smZ2_hypotheses : ¬ ∃ (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ),
    SMGACPowForm C ∧ SMIPSumForm C I f F ∧ AxiomI7ZSM I ∧ AxiomI5aSM C I := by
  rintro ⟨C, I, f, F, hC, hI, h7, h5⟩
  exact not_axiomI7ZSM_of_axiomI5aSM hC
    (fun m v v' h h' => (hI.2.2.2.2 m v h).trans (hI.2.2.2.2 m v' h').symm) h5 h7

/-- **The hypotheses of `SMP8Z` contradict each other** [proved]: no objects meet the power form
of the level C, formula (2) and (I7-Z) on the SemiMarkov domain.

It has no parameters; the result is the proposition that no such objects exist. -/
theorem not_smP8Z_hypotheses : ¬ ∃ (C : GACObject ℝ) (I : IPObject ℝ),
    SMGACPowForm C ∧ SMIPPaperForm C I ∧ AxiomI7ZSM I := by
  rintro ⟨C, I, hC, ⟨lam, ζ, hlam, hζ, hI⟩, h7⟩
  exact not_axiomI7ZSM_of_logPowSM hC hlam (one_pos.trans hζ) hI h7

/-- **`TickZ2` holds emptily** [proved]: its hypotheses on the capability and on the individual
power contradict each other (`not_tickZ2_hypotheses`), since (I7-Z) is asked also at products
whose second component stops inside its event.

It has no parameters; the result is the claim `TickZ2`. -/
theorem tickZ2 : TickZ2 := fun _ C I f F hC hI _ h7 h5 =>
  (not_tickZ2_hypotheses ⟨C, I, f, F, hC, hI, h7, h5⟩).elim

/-- **`TickP8Z` holds emptily** [proved]: formula (2) does not meet (I7-Z) as it is read there
(`not_tickP8Z_hypotheses`), since it is asked also at products whose second component stops
inside its event.

It has no parameters; the result is the claim `TickP8Z`. -/
theorem tickP8Z : TickP8Z := fun C I _ _ hC hI _ _ h7 _ _ =>
  (not_tickP8Z_hypotheses ⟨C, I, hC, hI, h7⟩).elim

/-- **`SMZ2` holds emptily** [proved]: its hypotheses on the capability and on the individual
power contradict each other (`not_smZ2_hypotheses`), since (I7-Z) is asked also at products whose
second component stops inside its event.

It has no parameters; the result is the claim `SMZ2`. -/
theorem smZ2 : SMZ2 := fun _ C I f F hC hI _ h7 h5 =>
  (not_smZ2_hypotheses ⟨C, I, f, F, hC, hI, h7, h5⟩).elim

/-- **`SMP8Z` holds emptily** [proved]: formula (2) does not meet (I7-Z) as it is read there
(`not_smP8Z_hypotheses`), since it is asked also at products whose second component stops inside
its event.

It has no parameters; the result is the claim `SMP8Z`. -/
theorem smP8Z : SMP8Z := fun C I _ _ hC hI _ _ h7 _ _ =>
  (not_smP8Z_hypotheses ⟨C, I, hC, hI, h7⟩).elim

end SafeAgents
