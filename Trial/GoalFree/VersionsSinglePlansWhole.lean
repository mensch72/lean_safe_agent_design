import SafeAgents.GoalFree.HierComplete
import Trial.GoalFree.VersionsSinglePlansRandom

/-!
# The whole metric, with a comparison of single plans

The metric of the published note on hierarchies of models is characterised by axioms that name no
goal (`hier_iff_unique`). One of them says that more plans do not lower power, where any lot among
plans is allowed. Here this axiom looks at single plans only (`Prospect.AxiomSinglePlans`), and so
asks for less. The same metrics are left, again with exactly one choice of the six numbers
(`hier_single_iff_unique`).
-/

namespace SafeAgents

open MeasureTheory WholeAgg WholeLow WholeMetric GoalFree

variable {A Ar : Type}

/-- **The axioms on the complete metric, with single plans.**

* `Φ`: the value of a group, a multiset of numbers of humans with their prospects
* `R`: the rule for one move, which gives long-term power

The result is a proposition, the conjunction of the fields. -/
structure GoalFree.HierSingleAxioms (Φ : Multiset (ℝ × Prospect) → ℝ) (R : MoveRule RandTime) :
    Prop where
  /-- for one human alone: the four shared axioms, where plans are compared one by one -/
  one : ProspectSingleShared (alone Φ)
  /-- for one human alone: a fair lot instead of a choice costs one bit -/
  lotForChoice : Prospect.AxiomLotForChoice (alone Φ)
  /-- several persons -/
  people : PeopleAxioms Φ
  /-- no compensation between persons -/
  noComp : AxiomPeopleNoComp Φ
  /-- power over time -/
  time : LowAxiomsUnit R
  /-- only the joint law of the time and of the later value counts -/
  lawOnly : AxiomLawOnly R

/-- **The two lists of axioms for the whole metric say the same.**

* `Φ`: the value of a group
* `R`: the rule for one move

The result is the equivalence. -/
theorem GoalFree.hierAxioms_iff_single (Φ : Multiset (ℝ × Prospect) → ℝ) (R : MoveRule RandTime) :
    HierAxioms Φ R ↔ HierSingleAxioms Φ R :=
  ⟨fun h => ⟨(prospectShared_iff_single _).1 h.one.toProspectShared, h.one.lotForChoice, h.people,
    h.noComp, h.time, h.lawOnly⟩, fun h => ⟨⟨(prospectShared_iff_single _).2 h.one,
    h.lotForChoice⟩, h.people, h.noComp, h.time, h.lawOnly⟩⟩

/-- **The whole metric, with single plans.** A power metric on hierarchies reads the outlooks of the
players and follows a rule for one move that meet the axioms with single plans, if and only if it is
the metric of the published note for exactly one choice of its six numbers, with `ζ ≥ 1`.

* `[Nonempty Ar]`: the robot has an action
* `A`, `Ar`: the actions (implicit)
* `p₀`: the yardstick (implicit), with `hp`: it is positive
* `M`: a power metric on hierarchies whose edge is given by prospects

The result is the equivalence. -/
theorem hier_single_iff_unique [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) (M : OutlookMetric A Ar) :
    (∃ Φ R, HierSingleAxioms Φ R ∧ M.Follows p₀ Φ R) ↔
      ∃! n : Numbers, (n.Ok ∧ 1 ≤ n.ζ) ∧ M.Same (noteOutlook n p₀) := by
  rw [← hier_iff_unique hp M]
  simp only [hierAxioms_iff_single]

end SafeAgents
