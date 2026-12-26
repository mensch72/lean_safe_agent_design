import Trial.GoalFree.ProspectsFamilyIff
import Trial.GoalFree.ProspectsNeededPeople

/-!
# Several persons and the long run, with the family of metrics on prospects (trial, for review)

`ProspectsPeople.lean` characterises the value of a group of persons, and of its long-term power,
with the five axioms on prospects for one human alone. This file has the same with the list
`ProspectOptionAxioms` in their place, which holds exactly for the metrics `prospectFamily β ζ r`
with `0 < β ≤ 1` (`prospectOptionAxioms_iff`).

* **`prospect_people_family_iff`**: the axioms on several persons, "no compensation", and that list
  for one human alone hold exactly for `−(1/ξ) log₂ ∑ w 2^(−ξ X)` with `ξ > 0` and
  `X = prospectFamily β ζ r`.
* **`prospect_complete_family_iff`**: the same with the axioms on the rule for one move, for the
  complete metric of the published note with `X` in the place of the individual power.
* `prospect_people_family_numbers`: the four numbers `ξ`, `β`, `ζ` and `r` are determined.
* `prospect_people_family_needed`: with this list, too, none of the four axioms on groups can be
  left out.

**Status**: proved with the standard axioms only; no `sorry`. No new definition.
-/

namespace SafeAgents

namespace GoalFree

open WholeAgg WholeLow

/-- every number from 0 on is the value of some prospect.

* `hX`, `hx`: `GoalFree.ProspectOptionAxioms X`; `0 ≤ x`
* `X`: the metric (implicit), with `hX`: the list on prospects
* `x`: the number (implicit), with `hx`: not negative

The result is a prospect with this value. -/
theorem ProspectOptionAxioms.exists_value {X : Prospect → ℝ} (hX : ProspectOptionAxioms X) {x : ℝ}
    (hx : 0 ≤ x) : ∃ T : Prospect, T.Ok ∧ X T = x := by
  obtain ⟨β, ζ, r, h0, h1, hζ, hr, e⟩ := hX.exists_numbers
  obtain ⟨a, b, c⟩ := familyPower_axioms h0.le h1 hζ hr
  obtain ⟨T, hT, e'⟩ := a.exists_value b c hx
  exact ⟨T.toProspect, hT.toProspect, (e T hT).trans e'⟩

/-- **The power of all with random times, for the whole family.**

* `Φ`: the value of a group

The result is the equivalence: the axioms on several persons, "no compensation", and the list for
one human alone hold together exactly if `Φ` is the power of all with an exponent `ξ > 0` and a
metric of the family for each person. -/
theorem prospect_people_family_iff (Φ : Multiset (ℝ × Prospect) → ℝ) :
    (PeopleAxioms Φ ∧ AxiomPeopleNoComp Φ ∧ ProspectOptionAxioms (alone Φ)) ↔
      ∃ ξ β ζ r : ℝ, 0 < ξ ∧ 0 < β ∧ β ≤ 1 ∧ 1 ≤ ζ ∧ 0 ≤ r ∧
        ∀ m, IsPeople m → Φ m = peoplePower ξ (prospectFamily β ζ r) m := by
  refine (people_iff_of (fun X hX => hX.oneAfterOther) (fun X hX x hx => hX.exists_value hx)
    (fun X Y h hY => hY.congr h) Φ).trans ⟨?_, ?_⟩
  · rintro ⟨ξ, X, hξ, hX, e⟩
    obtain ⟨β, ζ, r, h0, h1, hζ, hr, e'⟩ := (prospectOptionAxioms_iff X).1 hX
    exact ⟨ξ, β, ζ, r, hξ, h0, h1, hζ, hr, fun m hm =>
      (e m hm).trans (peoplePower_congr fun q hq => e' _ (hm.member q hq).2)⟩
  · rintro ⟨ξ, β, ζ, r, hξ, h0, h1, hζ, hr, e⟩
    exact ⟨ξ, prospectFamily β ζ r, hξ, (prospectFamily_axioms h0 h1 hζ hr).1, e⟩

/-- **The complete metric with random times, for the whole family.**

* `Φ`: the value of a group
* `R`: the rule for one move

The result is the equivalence: the axioms hold exactly if there are numbers `ξ > 0`, `0 < β ≤ 1`,
`ζ ≥ 1`, `r ≥ 0`, `η > 0`, `ω > 0` and `κ > 0` such that `Φ` is the power of all with the metric
`prospectFamily β ζ r` for each person, and `R` the rule of the published note for long-term power
with the unit `κ`. -/
theorem prospect_complete_family_iff (Φ : Multiset (ℝ × Prospect) → ℝ) (R : MoveRule ℝ) :
    CompleteAxioms ProspectOptionAxioms Φ R ↔ ∃ ξ β ζ r η ω κ : ℝ,
      (0 < ξ ∧ 0 < β ∧ β ≤ 1 ∧ 1 ≤ ζ ∧ 0 ≤ r) ∧ (0 < η ∧ 0 < ω ∧ 0 < κ) ∧
      (∀ m, IsPeople m → Φ m = peoplePower ξ (prospectFamily β ζ r) m) ∧
      ∀ (p : ℝ) (lam : Meas ℝ (ℝ × ℝ)), IsMoveLaw lam →
        R p lam = lowRuleUnit η κ (discExp ω) p lam := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨ξ, β, ζ, r, hξ, b0, b1, hζ, hr, e⟩ := (prospect_people_family_iff Φ).1 ⟨h2, h3, h1⟩
    obtain ⟨η, ω, κ, h, e'⟩ := (lowAxiomsUnit_real_iff R).1 h4
    exact ⟨ξ, β, ζ, r, η, ω, κ, ⟨hξ, b0, b1, hζ, hr⟩, h, e, e'⟩
  · rintro ⟨ξ, β, ζ, r, η, ω, κ, ⟨hξ, b0, b1, hζ, hr⟩, h, e, e'⟩
    obtain ⟨h2, h3, h1⟩ :=
      (prospect_people_family_iff Φ).2 ⟨ξ, β, ζ, r, hξ, b0, b1, hζ, hr, e⟩
    exact ⟨h1, h2, h3, (lowAxiomsUnit_real_iff R).2 ⟨η, ω, κ, h, e'⟩⟩

/-- **The power of all determines its four numbers.**

* `hξ`, `h0`, `h1`, `hζ`: `0 < ξ`; `0 < β`; `β ≤ 1`; `1 ≤ ζ`
* `hr`, `hξ'`, `h0'`, `h1'`: `0 ≤ r`; `0 < ξ'`; `0 < β'`; `β' ≤ 1`
* `hζ'`, `hr'`: `1 ≤ ζ'`; `0 ≤ r'`
* `ξ`, `β`, `ζ`, `r` and `ξ'`, `β'`, `ζ'`, `r'`: the numbers (implicit), each with its condition
* `h`: the two values agree on all groups

The result is the equality of the numbers. -/
theorem prospect_people_family_numbers {ξ β ζ r ξ' β' ζ' r' : ℝ} (hξ : 0 < ξ) (h0 : 0 < β)
    (h1 : β ≤ 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) (hξ' : 0 < ξ') (h0' : 0 < β') (h1' : β' ≤ 1)
    (hζ' : 1 ≤ ζ') (hr' : 0 ≤ r') (h : ∀ m, IsPeople m →
      peoplePower ξ (prospectFamily β ζ r) m = peoplePower ξ' (prospectFamily β' ζ' r') m) :
    ξ = ξ' ∧ β = β' ∧ ζ = ζ' ∧ r = r' := by
  refine people_family_numbers hξ h0.le h1 hζ hr hξ' h0'.le h1' hζ' hr' fun m hm => ?_
  have hm' : IsPeople (m.map fun q : ℝ × Situation => (q.1, q.2.toProspect)) :=
    ⟨fun e => hm.ne_zero (Multiset.map_eq_zero.1 e), fun q hq => by
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
      exact ⟨(hm.member p hp).1, (hm.member p hp).2.toProspect⟩⟩
  have key : ∀ {ξ β ζ r : ℝ}, 0 < β → β ≤ 1 → 1 ≤ ζ → 0 ≤ r →
      peoplePower ξ (prospectFamily β ζ r) (m.map fun q : ℝ × Situation => (q.1, q.2.toProspect))
        = peoplePower ξ (familyPower β ζ r) m := fun {ξ β ζ r} b0 b1 hζ hr => by
    rw [peoplePower, Multiset.map_map]
    refine congrArg (aggOf ξ) (Multiset.map_congr rfl fun q hq => ?_)
    exact congrArg (Prod.mk q.1) (prospectFamily_toProspect b0 b1 hζ hr (hm.member q hq).2)
  rw [← key h0 h1 hζ hr, ← key h0' h1' hζ' hr']
  exact h _ hm'

/-- **None of the four axioms on groups can be left out if the list for one human alone is
`ProspectOptionAxioms`.**

* `β`: a number (implicit)
* `h0`, `h1`, `hζ`, `hr`: `0 < β`; `β ≤ 1`; `1 ≤ ζ`; `0 ≤ r`
* `β` (implicit), with `h0`, `h1`: positive and at most 1
* `ζ`, `r`: the other numbers of the metric for one human (implicit), with `hζ`: at least 1, `hr`:
  at least 0

The result: for each of the four axioms a value of groups that is `prospectFamily β ζ r` for one
human alone, with this list, meets the other three and does not meet this one. The axioms come in
the order `AxiomPeopleSplit`, `AxiomPeopleSeparable`, `AxiomPeopleAlike`, `AxiomPeopleNoComp`. -/
theorem prospect_people_family_needed {β ζ r : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) (hζ : 1 ≤ ζ)
    (hr : 0 ≤ r) : ProspectOptionAxioms (prospectFamily β ζ r) ∧
      (∃ Φ : Multiset (ℝ × Prospect) → ℝ, alone Φ = prospectFamily β ζ r ∧
        ¬ AxiomPeopleSplit Φ ∧ AxiomPeopleSeparable Φ ∧ AxiomPeopleAlike Φ ∧
          AxiomPeopleNoComp Φ) ∧
      (∃ Φ : Multiset (ℝ × Prospect) → ℝ, alone Φ = prospectFamily β ζ r ∧
        AxiomPeopleSplit Φ ∧ ¬ AxiomPeopleSeparable Φ ∧ AxiomPeopleAlike Φ ∧
          AxiomPeopleNoComp Φ) ∧
      (∃ Φ : Multiset (ℝ × Prospect) → ℝ, alone Φ = prospectFamily β ζ r ∧
        AxiomPeopleSplit Φ ∧ AxiomPeopleSeparable Φ ∧ ¬ AxiomPeopleAlike Φ ∧
          AxiomPeopleNoComp Φ) ∧
      ∃ Φ : Multiset (ℝ × Prospect) → ℝ, alone Φ = prospectFamily β ζ r ∧
        AxiomPeopleSplit Φ ∧ AxiomPeopleSeparable Φ ∧ AxiomPeopleAlike Φ ∧
          ¬ AxiomPeopleNoComp Φ :=
  have h := (prospectFamily_axioms h0 h1 hζ hr).1
  have hv := fun x (hx : (0 : ℝ) ≤ x) => h.exists_value hx
  ⟨h, people_split_needed h.oneAfterOther hv, people_separable_needed h.oneAfterOther hv,
    people_alike_needed h.oneAfterOther hv, people_noComp_needed h.oneAfterOther hv⟩

end GoalFree

end SafeAgents
