import Trial.GoalFree.PeopleMetrics
import Trial.GoalFree.ProspectsNeededPeople

/-!
# Trial: No axiom on several persons can be left out, for each of three lists for one human

The four axioms on groups (`People.lean`) stand beside a list of axioms for one human alone. There
are three such lists (`PeopleMetrics.lean`): `GoalFreeAxioms`, the list of `power ζ r`, the
individual power of the published note; `RegAxioms`, the list of `regKlyubin ζ r`; and the list of
`family_iff`, whose metrics are `familyPower β ζ r` with `0 ≤ β ≤ 1`. With each of them none of the
four axioms follows from the others.

The examples are those of `ProspectsNeededPeople.lean`. They work for every metric for one human
under which the powers of two unrelated outlooks add up and every number from 0 on is a power.
A metric with one of the two lists is one (`OptionAxioms.exists_value`, `RegAxioms.exists_value`).

* `people_needed`: the four examples in one statement, for such a metric.
* **`people_power_needed`**: for each `ζ ≥ 1` and `r ≥ 0`, and for each of the four axioms on
  groups, a value of groups that is `power ζ r` for one human alone and so meets the list
  `GoalFreeAxioms` there, meets the other three axioms on groups, and does not meet this one.
* **`people_reg_needed`**: for each `ζ ≥ 1` and `r ≥ 0`, and for each of the four axioms on groups,
  a value of groups that is `regKlyubin ζ r` for one human alone and so meets the list `RegAxioms`
  there, meets the other three axioms on groups, and does not meet this one.
* **`people_family_needed`**: the same for `familyPower β ζ r` with `0 ≤ β ≤ 1`.

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents

namespace GoalFree

variable {X : Situation → ℝ}

/-- **None of the four axioms on groups can be left out**, for one metric for one human.

* `[GoalFree.Outlook σ]`: what a sound situation is, and one situation after another
* `ho`: `GoalFree.Outlook.AxiomOneAfterOther X`
* `σ`: the kind of outlook (implicit)
* `X`: the metric for one human (implicit), with `ho`: the powers of two unrelated outlooks add up
* `hv`: every number from 0 on is the power of a sound outlook

The result: for each of the four axioms a value of groups that is `X` for one human alone, meets
the other three and does not meet this one. The first misses `AxiomPeopleSplit`, the second
`AxiomPeopleSeparable`, the third `AxiomPeopleAlike`, the fourth `AxiomPeopleNoComp`. -/
theorem people_needed {σ : Type*} [Outlook σ] {X : σ → ℝ} (ho : Outlook.AxiomOneAfterOther X)
    (hv : ∀ x, 0 ≤ x → ∃ T : σ, Outlook.Ok T ∧ X T = x) :
    (∃ Φ : Multiset (ℝ × σ) → ℝ, alone Φ = X ∧ ¬ AxiomPeopleSplit Φ ∧ AxiomPeopleSeparable Φ ∧
        AxiomPeopleAlike Φ ∧ AxiomPeopleNoComp Φ) ∧
      (∃ Φ : Multiset (ℝ × σ) → ℝ, alone Φ = X ∧ AxiomPeopleSplit Φ ∧ ¬ AxiomPeopleSeparable Φ ∧
        AxiomPeopleAlike Φ ∧ AxiomPeopleNoComp Φ) ∧
      (∃ Φ : Multiset (ℝ × σ) → ℝ, alone Φ = X ∧ AxiomPeopleSplit Φ ∧ AxiomPeopleSeparable Φ ∧
        ¬ AxiomPeopleAlike Φ ∧ AxiomPeopleNoComp Φ) ∧
      ∃ Φ : Multiset (ℝ × σ) → ℝ, alone Φ = X ∧ AxiomPeopleSplit Φ ∧ AxiomPeopleSeparable Φ ∧
        AxiomPeopleAlike Φ ∧ ¬ AxiomPeopleNoComp Φ :=
  ⟨people_split_needed ho hv, people_separable_needed ho hv, people_alike_needed ho hv,
    people_noComp_needed ho hv⟩

/-- with the list of `regKlyubin` every number from 0 on is the power of some situation.

* `hX`, `hx`: `GoalFree.RegAxioms X`; `0 ≤ x`
* `X`: the metric (implicit), with `hX`: the list
* `x`: the number (implicit), with `hx`: not negative

The result is a situation with this power. -/
theorem RegAxioms.exists_value (hX : RegAxioms X) {x : ℝ} (hx : 0 ≤ x) :
    ∃ T : Situation, T.Ok ∧ X T = x := by
  have h1 : X (freeChoice Bool) = 1 := freeChoice_bool hX.shared hX.optionsAdd
  exact GoalFree.exists_value hX.shared (Or.inl hX.seenLotBits) (ok_freeChoice Bool)
    (h1 ▸ one_pos) hx

/-- **None of the four axioms on groups can be left out if the list for one human is
`GoalFreeAxioms`.**

* `hζ`, `hr`: `1 ≤ ζ`; `0 ≤ r`
* `ζ`, `r`: the numbers of the metric for one human (implicit), with `hζ`: at least 1, `hr`: at
  least 0

The result: for each of the four axioms a value of groups that is `power ζ r`, the individual power
of the published note, for one human alone, with the list `GoalFreeAxioms`, meets the other three
and does not meet this one. The axioms come in the order `AxiomPeopleSplit`,
`AxiomPeopleSeparable`, `AxiomPeopleAlike`, `AxiomPeopleNoComp`. -/
theorem people_power_needed {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    GoalFreeAxioms (power ζ r) ∧
      (∃ Φ : Multiset (ℝ × Situation) → ℝ, alone Φ = power ζ r ∧ ¬ AxiomPeopleSplit Φ ∧
        AxiomPeopleSeparable Φ ∧ AxiomPeopleAlike Φ ∧ AxiomPeopleNoComp Φ) ∧
      (∃ Φ : Multiset (ℝ × Situation) → ℝ, alone Φ = power ζ r ∧ AxiomPeopleSplit Φ ∧
        ¬ AxiomPeopleSeparable Φ ∧ AxiomPeopleAlike Φ ∧ AxiomPeopleNoComp Φ) ∧
      (∃ Φ : Multiset (ℝ × Situation) → ℝ, alone Φ = power ζ r ∧ AxiomPeopleSplit Φ ∧
        AxiomPeopleSeparable Φ ∧ ¬ AxiomPeopleAlike Φ ∧ AxiomPeopleNoComp Φ) ∧
      ∃ Φ : Multiset (ℝ × Situation) → ℝ, alone Φ = power ζ r ∧ AxiomPeopleSplit Φ ∧
        AxiomPeopleSeparable Φ ∧ AxiomPeopleAlike Φ ∧ ¬ AxiomPeopleNoComp Φ :=
  have h := power_axioms hζ hr
  ⟨h, people_needed h.oneAfterOther fun _ hx => h.exists_value hx⟩

/-- **None of the four axioms on groups can be left out if the list for one human is that of
`regKlyubin`.**

* `hζ`, `hr`: `1 ≤ ζ`; `0 ≤ r`
* `ζ`, `r`: the numbers of the metric for one human (implicit), with `hζ`: at least 1, `hr`: at
  least 0

The result: for each of the four axioms a value of groups that is `regKlyubin ζ r` for one human
alone, with the list `RegAxioms`, meets the other three and does not meet this one. The axioms come
in the order `AxiomPeopleSplit`, `AxiomPeopleSeparable`, `AxiomPeopleAlike`, `AxiomPeopleNoComp`. -/
theorem people_reg_needed {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    RegAxioms (regKlyubin ζ r) ∧
      (∃ Φ : Multiset (ℝ × Situation) → ℝ, alone Φ = regKlyubin ζ r ∧ ¬ AxiomPeopleSplit Φ ∧
        AxiomPeopleSeparable Φ ∧ AxiomPeopleAlike Φ ∧ AxiomPeopleNoComp Φ) ∧
      (∃ Φ : Multiset (ℝ × Situation) → ℝ, alone Φ = regKlyubin ζ r ∧ AxiomPeopleSplit Φ ∧
        ¬ AxiomPeopleSeparable Φ ∧ AxiomPeopleAlike Φ ∧ AxiomPeopleNoComp Φ) ∧
      (∃ Φ : Multiset (ℝ × Situation) → ℝ, alone Φ = regKlyubin ζ r ∧ AxiomPeopleSplit Φ ∧
        AxiomPeopleSeparable Φ ∧ ¬ AxiomPeopleAlike Φ ∧ AxiomPeopleNoComp Φ) ∧
      ∃ Φ : Multiset (ℝ × Situation) → ℝ, alone Φ = regKlyubin ζ r ∧ AxiomPeopleSplit Φ ∧
        AxiomPeopleSeparable Φ ∧ AxiomPeopleAlike Φ ∧ ¬ AxiomPeopleNoComp Φ :=
  have h := regAxioms_regKlyubin hζ hr
  ⟨h, people_needed h.oneAfterOther fun _ hx => h.exists_value hx⟩

/-- **None of the four axioms on groups can be left out if the list for one human is that of the
family between the two metrics.**

* `h0`, `h1`, `hζ`, `hr`: `0 ≤ β`; `β ≤ 1`; `1 ≤ ζ`; `0 ≤ r`
* `β`: the order of the mean after a lot that is seen (implicit), with `h0`, `h1`: between 0 and 1
* `ζ`, `r`: the other numbers of the metric for one human (implicit), with `hζ`: at least 1, `hr`:
  at least 0

The result: for each of the four axioms a value of groups that is `familyPower β ζ r` for one human
alone, with the list of `family_iff`, meets the other three and does not meet this one. The axioms
come in the order `AxiomPeopleSplit`, `AxiomPeopleSeparable`, `AxiomPeopleAlike`,
`AxiomPeopleNoComp`. -/
theorem people_family_needed {β ζ r : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    (OptionAxioms (familyPower β ζ r) ∧ AxiomSeenLot (familyPower β ζ r) ∧
        AxiomLotNoGain (familyPower β ζ r)) ∧
      (∃ Φ : Multiset (ℝ × Situation) → ℝ, alone Φ = familyPower β ζ r ∧ ¬ AxiomPeopleSplit Φ ∧
        AxiomPeopleSeparable Φ ∧ AxiomPeopleAlike Φ ∧ AxiomPeopleNoComp Φ) ∧
      (∃ Φ : Multiset (ℝ × Situation) → ℝ, alone Φ = familyPower β ζ r ∧ AxiomPeopleSplit Φ ∧
        ¬ AxiomPeopleSeparable Φ ∧ AxiomPeopleAlike Φ ∧ AxiomPeopleNoComp Φ) ∧
      (∃ Φ : Multiset (ℝ × Situation) → ℝ, alone Φ = familyPower β ζ r ∧ AxiomPeopleSplit Φ ∧
        AxiomPeopleSeparable Φ ∧ ¬ AxiomPeopleAlike Φ ∧ AxiomPeopleNoComp Φ) ∧
      ∃ Φ : Multiset (ℝ × Situation) → ℝ, alone Φ = familyPower β ζ r ∧ AxiomPeopleSplit Φ ∧
        AxiomPeopleSeparable Φ ∧ AxiomPeopleAlike Φ ∧ ¬ AxiomPeopleNoComp Φ :=
  have h := familyPower_axioms h0 h1 hζ hr
  ⟨h, people_needed h.1.oneAfterOther fun _ hx => h.1.exists_value h.2.1 h.2.2 hx⟩

end GoalFree

end SafeAgents
