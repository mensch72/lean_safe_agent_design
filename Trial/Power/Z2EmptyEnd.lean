import Trial.Power.Z2Empty
import Trial.Power.LevelCEnd

/-!
# Trial: Eight more claims on a component that is decided at once are empty

The eight claims of `Trial/Power/LevelCEnd.lean` about a component decided at once that ask the
axioms of the level C, with the steps read at the end of the event, in place of its power form.
Each of them holds, and only emptily, as the four claims on the form (`Trial/Power/Z2Empty.lean`):
the readings `AxiomI7Z` and `AxiomI7ZSM` of (I7-Z) contradict (I5a) and formula (2) (wave 12, task
S3TC).

* From the claims on the form, by the relations of `Trial/Power/LevelCEnd.lean`: `smZ2CDtEnd`,
  `smP8ZCDtEnd`, `smZ2CFtEnd`, `smP8ZCFtEnd`, `tickZ2CDtrEnd`, `tickP8ZCDtrEnd`.
* Directly: `tickZ2CDtEnd`, `tickP8ZCDtEnd`, whose hypotheses do not give the power form
  (`not_tickFirstTheoremGACPowEnd`), but the capability as a function of the mean discount of the
  hitting time (`Z2Gadget.meanForm_of_axioms`), which is enough.
-/

namespace SafeAgents

/-- **`SMZ2CDtEnd` holds emptily** [proved]: from `smZ2` by `smZ2CDtEnd_of_form`.

It has no parameters; the result is the claim `SMZ2CDtEnd`. -/
theorem smZ2CDtEnd : SMZ2CDtEnd := smZ2CDtEnd_of_form smZ2

/-- **`SMP8ZCDtEnd` holds emptily** [proved]: from `smP8Z` by `smP8ZCDtEnd_of_form`.

It has no parameters; the result is the claim `SMP8ZCDtEnd`. -/
theorem smP8ZCDtEnd : SMP8ZCDtEnd := smP8ZCDtEnd_of_form smP8Z

/-- **`SMZ2CFtEnd` holds emptily** [proved]: from `smZ2` by `smZ2CFtEnd_of_form`.

It has no parameters; the result is the claim `SMZ2CFtEnd`. -/
theorem smZ2CFtEnd : SMZ2CFtEnd := smZ2CFtEnd_of_form smZ2

/-- **`SMP8ZCFtEnd` holds emptily** [proved]: from `smP8Z` by `smP8ZCFtEnd_of_form`.

It has no parameters; the result is the claim `SMP8ZCFtEnd`. -/
theorem smP8ZCFtEnd : SMP8ZCFtEnd := smP8ZCFtEnd_of_form smP8Z

/-- **`TickZ2CDtrEnd` holds emptily** [proved]: from `tickZ2` by `tickZ2CDtrEnd_of_form`.

It has no parameters; the result is the claim `TickZ2CDtrEnd`. -/
theorem tickZ2CDtrEnd : TickZ2CDtrEnd := tickZ2CDtrEnd_of_form tickZ2

/-- **`TickP8ZCDtrEnd` holds emptily** [proved]: from `tickP8Z` by `tickP8ZCDtrEnd_of_form`.

It has no parameters; the result is the claim `TickP8ZCDtrEnd`. -/
theorem tickP8ZCDtrEnd : TickP8ZCDtrEnd := tickP8ZCDtrEnd_of_form tickP8Z

/-- **`TickZ2CDtEnd` holds emptily** [proved]: under (C1c), (C2a), (C3-t), (C4-t) and (C5a) with
the steps read at the end of the event the capability is a function of the mean discount of the
hitting time (`Z2Gadget.meanForm_of_axioms`), and then (I7-Z) as read there contradicts (I5a)
(`not_axiomI7Z_of_axiomI5aTick`).  The capability need not have the power form, as the sketched
expectation that the claim fails supposed; (CD-t) is not used.

It has no parameters; the result is the claim `TickZ2CDtEnd`. -/
theorem tickZ2CDtEnd : TickZ2CDtEnd := fun _ _ _ _ _ _ h1 h2 h3 h4 h5 _ hI _ h7 h5a =>
  (not_axiomI7Z_of_axiomI5aTick (Z2Gadget.meanForm_of_axioms h1 h2 h3 h4 h5)
    (fun m v v' h h' => (hI.2.2.2.2 m v h).trans (hI.2.2.2.2 m v' h').symm) h5a h7).elim

/-- **`TickP8ZCDtEnd` holds emptily** [proved]: as `tickZ2CDtEnd`, with formula (2) in the place
of (I5a) (`not_axiomI7Z_of_logPowTick`).

It has no parameters; the result is the claim `TickP8ZCDtEnd`. -/
theorem tickP8ZCDtEnd : TickP8ZCDtEnd := by
  rintro - C I P Ψ h1 h2 h3 h4 h5 - ⟨lam, ζ, hlam, hζ, hI⟩ - - h7 - -
  exact (not_axiomI7Z_of_logPowTick (Z2Gadget.meanForm_of_axioms h1 h2 h3 h4 h5) hlam
    (one_pos.trans hζ) hI h7).elim

end SafeAgents
