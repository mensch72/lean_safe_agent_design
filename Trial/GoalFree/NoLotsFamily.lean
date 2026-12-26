import Trial.GoalFree.NoLotsAgree
import Trial.GoalFree.ProspectsFamilyNeeded

/-!
# On prospects the axiom on seen lots follows from the other axioms

A prospect is a situation in which times are random and plans may come to nothing. The list
`ProspectOptionAxioms` has six axioms on metrics of prospects: what nobody steers does not raise
power, further plans do not lower it, the powers of unrelated prospects add up, power after a seen
lot is a mean on one scale, what is out of reach does not matter, and over a choice the numbers of
options `2^X` add up.

* **`noLotAxioms_iff`**: the axiom on seen lots follows from the other five.
* **`noLotAxioms_existsUnique`**: so these five leave exactly the metrics `prospectFamily β ζ r`
  with `0 < β ≤ 1`, `ζ ≥ 1` and `r ≥ 0`, each for exactly one choice of the three numbers.
* `noLotAxioms_needed`: none of the five follows from the other four.

The proof is in the files `NoLotsBasics.lean` to `NoLotsAgree.lean`. It uses that plans may come to
nothing. In the list `ProspectAxioms`, with `AxiomLotForChoice` in place of the last two axioms, the
axiom on seen lots cannot be left out (`seenLot_needed` in `ProspectsNeeded.lean`).
-/

namespace SafeAgents

open Pool MeasureTheory Set Filter

open scoped ENNReal Topology

namespace GoalFree

open Prospect

variable {X : Prospect → ℝ} {β ζ r : ℝ}

/-- **A metric that meets the five axioms is a member of the family.**

* `X`: the metric, in bits (implicit)
* `hX`: `X` meets the five axioms

The result has the three numbers and the equation for all prospects. -/
theorem NoLotAxioms.exists_family (hX : NoLotAxioms X) : ∃ β ζ r : ℝ, 0 < β ∧ β ≤ 1 ∧ 1 ≤ ζ ∧
    0 ≤ r ∧ ∀ S : Prospect, S.Ok → X S = prospectFamily β ζ r S := by
  obtain ⟨c, χ, ρ, h⟩ := hX.exists_pointForm
  have g0 : 1 ≤ χ - c := by linarith [h.chance]
  have ζ0 : 0 < 1 + c := by linarith [h.vol]
  have l2 := Real.log_pos one_lt_two
  have e1 : 1 + c - 1 = c := by ring
  have e2 : c + 1 / (1 / (χ - c)) = χ := by
    rw [one_div_one_div]
    ring
  have e3 : (1 + c) * (ρ * Real.log 2 / (1 + c)) / Real.log 2 = ρ := by
    rw [mul_div_cancel₀ _ ζ0.ne', mul_div_cancel_right₀ _ l2.ne']
  have b0 : 0 < 1 / (χ - c) := one_div_pos.2 (by linarith)
  have b1 : 1 / (χ - c) ≤ 1 := (div_le_one (by linarith)).2 g0
  have z1 : 1 ≤ 1 + c := by linarith [h.vol]
  have r0 : 0 ≤ ρ * Real.log 2 / (1 + c) := div_nonneg (mul_nonneg h.rate l2.le) ζ0.le
  refine ⟨1 / (χ - c), 1 + c, ρ * Real.log 2 / (1 + c), b0, b1, z1, r0, fun S hS => ?_⟩
  refine PointForm.eq_family b0 b1 z1 r0 ?_ hS
  rw [e1, e2, e3]
  exact h

/-- **On prospects the axiom on seen lots follows from the other five axioms.**

* `X`: the metric, in bits

The result is the equivalence. -/
theorem noLotAxioms_iff (X : Prospect → ℝ) : NoLotAxioms X ↔ ProspectOptionAxioms X :=
  ⟨fun h => (prospectOptionAxioms_iff X).2 h.exists_family, fun h => h.noLot⟩

/-- the same as a statement on the axiom alone.

* `X`: the metric, in bits (implicit)
* `hX`: `X` meets the five axioms

The result is the axiom. -/
theorem NoLotAxioms.seenLot (hX : NoLotAxioms X) : Prospect.AxiomSeenLot X :=
  ((noLotAxioms_iff X).1 hX).seenLot

/-- **The five axioms leave exactly the metrics of the family.**

* `X`: the metric, in bits

The result is the equivalence. -/
theorem noLotAxioms_iff_family (X : Prospect → ℝ) : NoLotAxioms X ↔
    ∃ β ζ r : ℝ, 0 < β ∧ β ≤ 1 ∧ 1 ≤ ζ ∧ 0 ≤ r ∧
      ∀ S : Prospect, S.Ok → X S = prospectFamily β ζ r S :=
  (noLotAxioms_iff X).trans (prospectOptionAxioms_iff X)

/-- **The five axioms leave exactly the metrics of the family, each for exactly one choice of the
three numbers.**

* `X`: the metric, in bits

The result is the equivalence. The triple `p` has the entries `β`, `ζ`, `r`. -/
theorem noLotAxioms_existsUnique (X : Prospect → ℝ) : NoLotAxioms X ↔
    ∃! p : ℝ × ℝ × ℝ, (0 < p.1 ∧ p.1 ≤ 1 ∧ 1 ≤ p.2.1 ∧ 0 ≤ p.2.2) ∧
      ∀ S : Prospect, S.Ok → X S = prospectFamily p.1 p.2.1 p.2.2 S :=
  (noLotAxioms_iff X).trans (prospectOptionAxioms_existsUnique X)

/-- **None of the five axioms follows from the other four.**

The result is a conjunction of five existences: for each axiom a metric that meets the other four
and not this one. The metrics are those of `ProspectsFamilyNeeded.lean`. -/
theorem noLotAxioms_needed :
    (∃ X, ¬ Prospect.AxiomUnsteered X ∧ Prospect.AxiomMorePlans X ∧ Prospect.AxiomOneAfterOther X ∧
        Prospect.AxiomOutOfReach X ∧ Prospect.AxiomOptionsAdd X) ∧
      (∃ X, Prospect.AxiomUnsteered X ∧ ¬ Prospect.AxiomMorePlans X ∧
        Prospect.AxiomOneAfterOther X ∧ Prospect.AxiomOutOfReach X ∧
        Prospect.AxiomOptionsAdd X) ∧
      (∃ X, Prospect.AxiomUnsteered X ∧ Prospect.AxiomMorePlans X ∧
        ¬ Prospect.AxiomOneAfterOther X ∧ Prospect.AxiomOutOfReach X ∧
        Prospect.AxiomOptionsAdd X) ∧
      (∃ X, Prospect.AxiomUnsteered X ∧ Prospect.AxiomMorePlans X ∧ Prospect.AxiomOneAfterOther X ∧
        ¬ Prospect.AxiomOutOfReach X ∧ Prospect.AxiomOptionsAdd X) ∧
      ∃ X, Prospect.AxiomUnsteered X ∧ Prospect.AxiomMorePlans X ∧ Prospect.AxiomOneAfterOther X ∧
        Prospect.AxiomOutOfReach X ∧ ¬ Prospect.AxiomOptionsAdd X := by
  have hF := (prospectFamily_axioms one_pos le_rfl (le_refl (1 : ℝ)) (le_refl (0 : ℝ))).1
  obtain ⟨a1, a2, a3, -, a5, a6⟩ := optionUnsteered_needed (one_half_pos (α := ℝ))
    one_half_lt_one (le_refl (0 : ℝ))
  obtain ⟨b1, b2, b3, -, b5, b6⟩ := optionMorePlans_needed (le_refl (1 : ℝ)) (zero_lt_one' ℝ)
  obtain ⟨c1, c2, c3, -, c5, c6⟩ := Prospect.optionOneAfterOther_needed hF
  obtain ⟨d1, d2, d3⟩ := Prospect.outOfReach_needed
  obtain ⟨e1, e2, e3⟩ := Prospect.optionsAdd_needed hF
  exact ⟨⟨_, a1, a2, a3, a5, a6⟩, ⟨_, b2, b1, b3, b5, b6⟩, ⟨_, c2, c3, c1, c5, c6⟩,
    ⟨_, d2.unsteered, d2.morePlans, d2.oneAfterOther, d1, d3⟩,
    ⟨_, e2.unsteered, e2.morePlans, e2.oneAfterOther, e3, e1⟩⟩

end GoalFree

end SafeAgents
