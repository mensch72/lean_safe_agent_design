import Trial.GoalFree.Complete
import Trial.GoalFree.ProspectsUnique

/-!
# Trial: several persons and the long run, with random times

The theorems on several persons and on long-term power (`PeopleMetrics.lean`, `Complete.lean`) for
prospects: the time to an outcome is random with any law, a plan may come to nothing, and there may
be any number of plans.

* **`prospect_people_iff`**: the axioms on several persons, "no compensation", and the five axioms
  on prospects for one human alone hold exactly for `−(1/ξ) log₂ ∑ w 2^(−ξ I)` with `ξ > 0` and
  `I = prospectPower ζ r`.
* **`prospect_complete_iff`**: with the axioms on the rule for one move they hold exactly for the
  complete metric of the published note with `ζ ≥ 1` and a free unit `κ` (the note has `κ = 1/ω`).
  The wait is random at both places: for the outcome of a plan with any law, for the next state
  with finitely many values.
* `prospect_long`: on a whole future such a metric is the note's recursion for long-term power.
* `prospect_people_numbers`, `prospect_complete_numbers`: the numbers are determined.

**Status**: proved with the standard axioms only; no `sorry`; the only new definition is the
instance that makes prospects outlooks.
-/

namespace SafeAgents

namespace GoalFree

open WholeAgg WholeLow

/-- prospects are outlooks -/
noncomputable instance : Outlook Prospect where
  Ok := Prospect.Ok
  andThen := Prospect.andThen
  ok_andThen := fun hS hT => hS.andThen hT

/-- every number from 0 on is the power of some prospect, even of one with fixed times and finitely
many plans that never fail.

* `hX`, `hx`: `GoalFree.ProspectAxioms X`; `0 ≤ x`
* `X`: the metric (implicit), with `hX`: the five axioms
* `x`: the number (implicit), with `hx`: not negative

The result is a prospect with this power. -/
theorem ProspectAxioms.exists_value {X : Prospect → ℝ} (hX : ProspectAxioms X) {x : ℝ}
    (hx : 0 ≤ x) : ∃ T : Prospect, T.Ok ∧ X T = x := by
  obtain ⟨T, hT, e⟩ := hX.fixed.exists_value hx
  exact ⟨T.toProspect, hT.toProspect, e⟩

/-- **The power of all with random times.**

* `Φ`: the value of a group

The result is the equivalence: the axioms on several persons, "no compensation", and the five axioms
for one human alone hold together exactly if `Φ` is the power of all of the published note with
exponents `ξ > 0`, `ζ ≥ 1` and a rate `r ≥ 0`. -/
theorem prospect_people_iff (Φ : Multiset (ℝ × Prospect) → ℝ) :
    (PeopleAxioms Φ ∧ AxiomPeopleNoComp Φ ∧ ProspectAxioms (alone Φ)) ↔
      ∃ ξ ζ r : ℝ, 0 < ξ ∧ 1 ≤ ζ ∧ 0 ≤ r ∧
        ∀ m, IsPeople m → Φ m = peoplePower ξ (prospectPower ζ r) m := by
  refine (people_iff_of (fun X hX => hX.oneAfterOther) (fun X hX x hx => hX.exists_value hx)
    (fun X Y h hY => hY.congr h) Φ).trans ⟨?_, ?_⟩
  · rintro ⟨ξ, X, hξ, hX, e⟩
    obtain ⟨ζ, r, hζ, hr, e'⟩ := (prospectAxioms_iff X).1 hX
    exact ⟨ξ, ζ, r, hξ, hζ, hr, fun m hm =>
      (e m hm).trans (peoplePower_congr fun q hq => e' _ (hm.member q hq).2)⟩
  · rintro ⟨ξ, ζ, r, hξ, hζ, hr, e⟩
    exact ⟨ξ, prospectPower ζ r, hξ, prospect_axioms hζ hr, e⟩

/-- **The complete metric of the published note with random times, characterised without goals.**

* `Φ`: the value of a group
* `R`: the rule for one move

The result is the equivalence: the axioms hold exactly if there are numbers `ξ > 0`, `ζ ≥ 1`,
`r ≥ 0`, `η > 0`, `ω > 0` and `κ > 0` such that `Φ` is the power of all of the note and `R` its rule
for long-term power with the unit `κ`. -/
theorem prospect_complete_iff (Φ : Multiset (ℝ × Prospect) → ℝ) (R : MoveRule ℝ) :
    CompleteAxioms ProspectAxioms Φ R ↔ ∃ ξ ζ r η ω κ : ℝ, (0 < ξ ∧ 1 ≤ ζ ∧ 0 ≤ r) ∧
      (0 < η ∧ 0 < ω ∧ 0 < κ) ∧
      (∀ m, IsPeople m → Φ m = peoplePower ξ (prospectPower ζ r) m) ∧
      ∀ (p : ℝ) (lam : Meas ℝ (ℝ × ℝ)), IsMoveLaw lam →
        R p lam = lowRuleUnit η κ (discExp ω) p lam := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨ξ, ζ, r, hξ, hζ, hr, e⟩ := (prospect_people_iff Φ).1 ⟨h2, h3, h1⟩
    obtain ⟨η, ω, κ, h, e'⟩ := (lowAxiomsUnit_real_iff R).1 h4
    exact ⟨ξ, ζ, r, η, ω, κ, ⟨hξ, hζ, hr⟩, h, e, e'⟩
  · rintro ⟨ξ, ζ, r, η, ω, κ, ⟨hξ, hζ, hr⟩, h, e, e'⟩
    obtain ⟨h2, h3, h1⟩ := (prospect_people_iff Φ).2 ⟨ξ, ζ, r, hξ, hζ, hr, e⟩
    exact ⟨h1, h2, h3, (lowAxiomsUnit_real_iff R).2 ⟨η, ω, κ, h, e'⟩⟩

/-- **On a whole future with random times** a metric that meets the axioms is the complete metric of
the published note: long-term power is `−(1/η) log₂` of the solution of its recursion.

* `h`: `GoalFree.CompleteAxioms GoalFree.ProspectAxioms Φ R`
* `Φ`, `R`: the value of a group and the rule for one move (implicit), with `h`: the axioms

The result is the existence of the six numbers. -/
theorem prospect_long {Φ : Multiset (ℝ × Prospect) → ℝ} {R : MoveRule ℝ}
    (h : CompleteAxioms ProspectAxioms Φ R) :
    ∃ ξ ζ r η ω κ : ℝ, (0 < ξ ∧ 1 ≤ ζ ∧ 0 ≤ r) ∧ (0 < η ∧ 0 < ω ∧ 0 < κ) ∧
      ∀ F : Future Prospect, F.Ok → F.long Φ R =
        levelL η (F.lack η ω κ (peoplePower ξ (prospectPower ζ r))) := by
  obtain ⟨ξ, ζ, r, η, ω, κ, h1, h2, e, e'⟩ := (prospect_complete_iff Φ R).1 h
  exact ⟨ξ, ζ, r, η, ω, κ, h1, h2,
    fun F hF => (Future.long_eq e h2.1 h2.2.1 h2.2.2 e' F hF).2⟩

/-- **The power of all determines its three numbers.**

* `hξ`, `hζ`, `hr`, `hξ'`: `0 < ξ`; `1 ≤ ζ`; `0 ≤ r`; `0 < ξ'`
* `hζ'`, `hr'`: `1 ≤ ζ'`; `0 ≤ r'`
* `ξ`, `ζ`, `r` and `ξ'`, `ζ'`, `r'`: the numbers (implicit), each with its condition
* `h`: the two values agree on all groups

The result is the equality of the numbers. -/
theorem prospect_people_numbers {ξ ζ r ξ' ζ' r' : ℝ} (hξ : 0 < ξ) (hζ : 1 ≤ ζ) (hr : 0 ≤ r)
    (hξ' : 0 < ξ') (hζ' : 1 ≤ ζ') (hr' : 0 ≤ r')
    (h : ∀ m, IsPeople m →
      peoplePower ξ (prospectPower ζ r) m = peoplePower ξ' (prospectPower ζ' r') m) :
    ξ = ξ' ∧ ζ = ζ' ∧ r = r' := by
  refine people_numbers hξ hζ hr hξ' hζ' hr' fun m hm => ?_
  have hm' : IsPeople (m.map fun q : ℝ × Situation => (q.1, q.2.toProspect)) :=
    ⟨fun e => hm.ne_zero (Multiset.map_eq_zero.1 e), fun q hq => by
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
      exact ⟨(hm.member p hp).1, (hm.member p hp).2.toProspect⟩⟩
  have key : ∀ {ξ ζ r : ℝ}, 0 < ζ → peoplePower ξ (prospectPower ζ r)
      (m.map fun q : ℝ × Situation => (q.1, q.2.toProspect)) = peoplePower ξ (power ζ r) m :=
    fun {ξ ζ r} hz => by
      rw [peoplePower, Multiset.map_map]
      refine congrArg (aggOf ξ) (Multiset.map_congr rfl fun q hq => ?_)
      exact congrArg (Prod.mk q.1) (prospectPower_toProspect _ _ (hm.member q hq).2)
  rw [← key (one_pos.trans_le hζ), ← key (one_pos.trans_le hζ')]
  exact h _ hm'

/-- **The values determine the six numbers of the complete metric.**

* `hξ`, `hζ`, `hr`, `hη`: `0 < ξ`; `1 ≤ ζ`; `0 ≤ r`; `0 < η`
* `hω`, `hκ`, `hξ'`, `hζ'`: `0 < ω`; `0 < κ`; `0 < ξ'`; `1 ≤ ζ'`
* `hr'`, `hη'`, `hω'`, `hκ'`: `0 ≤ r'`; `0 < η'`; `0 < ω'`; `0 < κ'`
* `ξ`, `ζ`, `r`, `η`, `ω`, `κ` and `ξ'`, `ζ'`, `r'`, `η'`, `ω'`, `κ'`: the numbers (implicit), each
  with its condition
* `h`: the two powers of all agree on all groups
* `h'`: the two rules agree on all laws of a move

The result is the equality of the numbers. -/
theorem prospect_complete_numbers {ξ ζ r η ω κ ξ' ζ' r' η' ω' κ' : ℝ} (hξ : 0 < ξ) (hζ : 1 ≤ ζ)
    (hr : 0 ≤ r) (hη : 0 < η) (hω : 0 < ω) (hκ : 0 < κ) (hξ' : 0 < ξ') (hζ' : 1 ≤ ζ')
    (hr' : 0 ≤ r') (hη' : 0 < η') (hω' : 0 < ω') (hκ' : 0 < κ')
    (h : ∀ m, IsPeople m →
      peoplePower ξ (prospectPower ζ r) m = peoplePower ξ' (prospectPower ζ' r') m)
    (h' : ∀ (p : ℝ) (lam : Meas ℝ (ℝ × ℝ)), IsMoveLaw lam →
      lowRuleUnit η κ (discExp ω) p lam = lowRuleUnit η' κ' (discExp ω') p lam) :
    (ξ = ξ' ∧ ζ = ζ' ∧ r = r') ∧ η = η' ∧ ω = ω' ∧ κ = κ' :=
  ⟨prospect_people_numbers hξ hζ hr hξ' hζ' hr' h,
    lowRuleUnit_numbers hη hω hκ hη' hω' hκ' (h' 0)⟩

end GoalFree

end SafeAgents
