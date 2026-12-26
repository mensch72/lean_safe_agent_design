import Trial.GoalFree.HierComplete
import Trial.GoalFree.ProspectsNeeded
import Trial.GoalFree.ProspectsNeededPlans
import Trial.GoalFree.ProspectsNeededPeople
import Trial.Power.RandNeededChance
import Trial.Power.RandNeededCuts

/-!
# Trial: a list without redundant axioms, for groups with prospects and for moves with random times

`HierAxioms Φ R` (`HierComplete.lean`) has seventeen axioms: five on prospects for one human alone,
four on groups, eight on the rule for one move. The axiom (L2) on cuts has four clauses
(`WholeLow.axiomCut_iff`), so these are twenty conditions. Three of them follow from the others:

* that the powers of two unrelated prospects add up (`Prospect.AxiomOneAfterOther`), from the axiom
  that a common further prospect for everybody adds its value (`oneAfterOther_of_alike`);
* the steady state up to a constant (`AxiomSteadyUnit`), from the other axioms on a move, because
  waits may have any law (`WholeLow.LowAxiomsShort.steady`);
* the clause of (L2) that two chance moves without a wait are one, for the same reason
  (`WholeLow.twoChances_of_rest`).

`HierClause` lists the other seventeen. **`hierAxioms_iff_short`**: they say the same as
`HierAxioms`. **`hierClause_needed`**: each of the seventeen is independent of the other sixteen.
The examples:

| Left out | Example |
|---|---|
| `unsteered` | the note's metric with `ζ = 1/2` (`ProspectsNeeded.lean`) |
| `morePlans` | a plan counts with `q · E[e^(−D) ∣ it comes]²` (`ProspectsNeededPlans.lean`) |
| `seenLot` | the mean of the note's metrics with `ζ = 1` and `ζ = 2` (`ProspectsNeeded.lean`) |
| `lotForChoice` | twice the note's metric (`ProspectsNeeded.lean`) |
| `split`, `separable`, `alike`, `noComp` | `ProspectsNeededPeople.lean` |
| `cutWait`, `monoLater`, `monoPower` | `Trial/Power/RandNeeded.lean` |
| `noTime`, `shift`, `noCompTime`, `lawOnly` | `Trial/Power/RandNeededRules.lean` |
| `chanceBefore`, `chanceAfter` | `Trial/Power/RandNeededChance.lean` |

`HierNeeded.lean` carries this over to metrics on hierarchies.

**Status**: every theorem is proved in Lean, with the standard axioms only. Definitions for review:
`HierClause`, `HierClause.Holds`.
-/

namespace SafeAgents

open MeasureTheory WholeAgg WholeLow WholeMetric GoalFree

/-! ### The shorter list -/

/-- **The conditions of the shorter list** for a value `Φ` of groups and a rule `R` for one move, by
name (for review). They are the axioms of `HierAxioms` without the two that follow from the others;
the axiom (L2) on cuts is there by its clauses, without the one that follows. `HierClause.Holds`
says what each name means. -/
inductive GoalFree.HierClause
  /-- for one human alone: what nobody steers does not raise power -/
  | unsteered
  /-- for one human alone: further plans do not lower power, and what is no sooner and no surer adds
  nothing -/
  | morePlans
  /-- for one human alone: after a seen lot power is a mean of the powers, on one scale -/
  | seenLot
  /-- for one human alone: a fair lot instead of a choice costs one bit -/
  | lotForChoice
  /-- groups: a player for several humans can be split -/
  | split
  /-- groups: a further player does not change a comparison of groups -/
  | separable
  /-- groups: the same further prospect for everybody adds its value for one human -/
  | alike
  /-- groups: for some group and some further player no prospect makes up for the rest -/
  | noComp
  /-- moves, (L1): without a wait the present power plays no role -/
  | noTime
  /-- moves, (L2): a wait at constant present power may be cut in two -/
  | cutWait
  /-- moves, (L2): chance may be resolved before a wait -/
  | chanceBefore
  /-- moves, (L2): chance may be resolved after a wait -/
  | chanceAfter
  /-- moves, (L3): a common shift of the present power and of all later values shifts the value -/
  | shift
  /-- moves, (L4): strictly increasing in each later value -/
  | monoLater
  /-- moves, (L4): strictly increasing in the present power, for a positive wait -/
  | monoPower
  /-- moves, (L6): no present power makes up for everything that comes later -/
  | noCompTime
  /-- moves, (L7): only the joint law of the time and of the later value counts -/
  | lawOnly

/-- **A condition of the shorter list holds** (for review).

* `Φ`: the value of a group
* `R`: the rule for one move
* the last argument: the condition

The result is the axiom or clause with that name, read for `Φ` or for `R`. -/
def GoalFree.HierClause.Holds (Φ : Multiset (ℝ × Prospect) → ℝ) (R : MoveRule RandTime) :
    HierClause → Prop
  | .unsteered => Prospect.AxiomUnsteered (alone Φ)
  | .morePlans => Prospect.AxiomMorePlans (alone Φ)
  | .seenLot => Prospect.AxiomSeenLot (alone Φ)
  | .lotForChoice => Prospect.AxiomLotForChoice (alone Φ)
  | .split => AxiomPeopleSplit Φ
  | .separable => AxiomPeopleSeparable Φ
  | .alike => AxiomPeopleAlike Φ
  | .noComp => AxiomPeopleNoComp Φ
  | .noTime => AxiomNoTime R
  | .cutWait => AxiomCutWait R
  | .chanceBefore => AxiomChanceBefore R
  | .chanceAfter => AxiomChanceAfter R
  | .shift => AxiomShift R
  | .monoLater => AxiomMonoLater R
  | .monoPower => AxiomMonoPower R
  | .noCompTime => WholeLow.AxiomNoComp R
  | .lawOnly => AxiomLawOnly R

/-- **The shorter list says the same**: the seventeen axioms of `HierAxioms` hold if and only if the
seventeen conditions of the shorter list hold.

* `Φ`: the value of a group
* `R`: the rule for one move

The result is the equivalence. -/
theorem GoalFree.hierAxioms_iff_short (Φ : Multiset (ℝ × Prospect) → ℝ) (R : MoveRule RandTime) :
    HierAxioms Φ R ↔ ∀ c : HierClause, c.Holds Φ R := by
  constructor
  · intro h c
    cases c
    exacts [h.one.unsteered, h.one.morePlans, h.one.seenLot, h.one.lotForChoice, h.people.split,
      h.people.separable, h.people.alike, h.noComp, h.time.noTime, h.time.cut.cutWait,
      h.time.cut.chanceBefore, h.time.cut.chanceAfter, h.time.shift, h.time.monoLater,
      h.time.monoPower, h.time.noComp, h.lawOnly]
  · intro h
    have ha : AxiomPeopleAlike Φ := h .alike
    obtain ⟨hs, h7⟩ := (lowAxiomsShort_iff_clauses R).2 ⟨h .noTime, h .cutWait, h .chanceBefore,
      h .chanceAfter, h .shift, h .monoLater, h .monoPower, h .noCompTime, h .lawOnly⟩
    exact ⟨⟨⟨h .unsteered, h .morePlans, oneAfterOther_of_alike ha, h .seenLot⟩, h .lotForChoice⟩,
      ⟨h .split, h .separable, ha⟩, h .noComp, (lowAxiomsUnit_iff_short R h7).2 hs, h7⟩

/-! ### Nothing can be left out -/

/-- **Each condition of the shorter list is independent of the others.**

* `c`: the condition

The result is a value `Φ` of groups and a rule `R` for one move that meet exactly the conditions
other than `c`. -/
theorem GoalFree.hierClause_needed (c : HierClause) :
    ∃ (Φ : Multiset (ℝ × Prospect) → ℝ) (R : MoveRule RandTime),
      ∀ c' : HierClause, c'.Holds Φ R ↔ c' ≠ c := by
  have only : ∀ {Φ : Multiset (ℝ × Prospect) → ℝ} {R : MoveRule RandTime} {c : HierClause},
      ¬ c.Holds Φ R → (∀ c' : HierClause, c' ≠ c → c'.Holds Φ R) →
        ∀ c' : HierClause, c'.Holds Φ R ↔ c' ≠ c := fun hn h c' =>
    ⟨fun hc' e => hn (e ▸ hc'), h c'⟩
  -- a rule that meets all axioms on moves
  obtain ⟨R, m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ : ∃ R : MoveRule RandTime,
      AxiomNoTime R ∧ AxiomCutWait R ∧ AxiomChanceBefore R ∧ AxiomChanceAfter R ∧ AxiomShift R ∧
        AxiomMonoLater R ∧ AxiomMonoPower R ∧ WholeLow.AxiomNoComp R ∧ AxiomLawOnly R :=
    ⟨_, (lowAxiomsShort_iff_clauses _).1 ((lowRand_iff_short (lowRuleUnit 1 1 (RandTime.disc 1))).2
      ⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ _ _ => rfl⟩)⟩
  -- a metric for one human that meets all axioms on prospects
  obtain ⟨X, hX⟩ : ∃ X, ProspectAxioms X := ⟨_, prospect_axioms (le_refl (1 : ℝ)) zero_le_one⟩
  have ho : Outlook.AxiomOneAfterOther X := hX.oneAfterOther
  have hv : ∀ x, 0 ≤ x → ∃ T : Prospect, Outlook.Ok T ∧ X T = x := fun x hx => hX.exists_value hx
  -- a metric for one human gives a value of groups that meets all axioms on groups
  have grp : ∀ X : Prospect → ℝ, Prospect.AxiomOneAfterOther X → ∃ Φ : Multiset (ℝ × Prospect) → ℝ,
      alone Φ = X ∧ AxiomPeopleSplit Φ ∧ AxiomPeopleSeparable Φ ∧ AxiomPeopleAlike Φ ∧
        AxiomPeopleNoComp Φ := fun X h => by
    obtain ⟨g1, g2, g3⟩ := peoplePower_axioms (ξ := 1) one_ne_zero h
    exact ⟨peoplePower 1 X, funext (alone_peoplePower one_ne_zero X), g1, g2, g3,
      peoplePower_noComp one_pos X (S₀ := Prospect.point 1 1 0) ok_point_one⟩
  obtain ⟨Φ, e, g1, g2, g3, g4⟩ := grp X ho
  obtain ⟨o1, o2, o3, o4⟩ : Prospect.AxiomUnsteered (alone Φ) ∧ Prospect.AxiomMorePlans (alone Φ) ∧
      Prospect.AxiomSeenLot (alone Φ) ∧ Prospect.AxiomLotForChoice (alone Φ) := by
    rw [e]
    exact ⟨hX.unsteered, hX.morePlans, hX.seenLot, hX.lotForChoice⟩
  cases c with
  | unsteered =>
    obtain ⟨h1, h2, h3, h4, h5⟩ :=
      Prospect.unsteered_needed (ζ := 1 / 2) (by norm_num) (by norm_num) (le_refl (0 : ℝ))
    obtain ⟨Φ, e, g1, g2, g3, g4⟩ := grp _ h3
    rw [← e] at h1 h2 h4 h5
    refine ⟨Φ, R, only h1 fun c' hc' => ?_⟩
    cases c'
    exacts [absurd rfl hc', h2, h4, h5, g1, g2, g3, g4, m1, m2, m3, m4, m5, m6, m7, m8, m9]
  | morePlans =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := Prospect.morePlans_needed (le_refl (1 : ℝ)) one_pos
    obtain ⟨Φ, e, g1, g2, g3, g4⟩ := grp _ h3
    rw [← e] at h1 h2 h4 h5
    refine ⟨Φ, R, only h1 fun c' hc' => ?_⟩
    cases c'
    exacts [h2, absurd rfl hc', h4, h5, g1, g2, g3, g4, m1, m2, m3, m4, m5, m6, m7, m8, m9]
  | seenLot =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := Prospect.seenLot_needed (le_refl (0 : ℝ))
    obtain ⟨Φ, e, g1, g2, g3, g4⟩ := grp _ h4
    rw [← e] at h1 h2 h3 h5
    refine ⟨Φ, R, only h1 fun c' hc' => ?_⟩
    cases c'
    exacts [h2, h3, absurd rfl hc', h5, g1, g2, g3, g4, m1, m2, m3, m4, m5, m6, m7, m8, m9]
  | lotForChoice =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := Prospect.lotForChoice_needed (le_refl (1 : ℝ)) (le_refl (0 : ℝ))
    obtain ⟨Φ, e, g1, g2, g3, g4⟩ := grp _ h4
    rw [← e] at h1 h2 h3 h5
    refine ⟨Φ, R, only h1 fun c' hc' => ?_⟩
    cases c'
    exacts [h2, h3, h5, absurd rfl hc', g1, g2, g3, g4, m1, m2, m3, m4, m5, m6, m7, m8, m9]
  | split =>
    obtain ⟨Φ', e', h1, h2, h3, h4⟩ := people_split_needed ho hv
    rw [e, ← e'] at o1 o2 o3 o4
    refine ⟨Φ', R, only h1 fun c' hc' => ?_⟩
    cases c'
    exacts [o1, o2, o3, o4, absurd rfl hc', h2, h3, h4, m1, m2, m3, m4, m5, m6, m7, m8, m9]
  | separable =>
    obtain ⟨Φ', e', h1, h2, h3, h4⟩ := people_separable_needed ho hv
    rw [e, ← e'] at o1 o2 o3 o4
    refine ⟨Φ', R, only h2 fun c' hc' => ?_⟩
    cases c'
    exacts [o1, o2, o3, o4, h1, absurd rfl hc', h3, h4, m1, m2, m3, m4, m5, m6, m7, m8, m9]
  | alike =>
    obtain ⟨Φ', e', h1, h2, h3, h4⟩ := people_alike_needed ho hv
    rw [e, ← e'] at o1 o2 o3 o4
    refine ⟨Φ', R, only h3 fun c' hc' => ?_⟩
    cases c'
    exacts [o1, o2, o3, o4, h1, h2, absurd rfl hc', h4, m1, m2, m3, m4, m5, m6, m7, m8, m9]
  | noComp =>
    obtain ⟨Φ', e', h1, h2, h3, h4⟩ := people_noComp_needed ho hv
    rw [e, ← e'] at o1 o2 o3 o4
    refine ⟨Φ', R, only h4 fun c' hc' => ?_⟩
    cases c'
    exacts [o1, o2, o3, o4, h1, h2, h3, absurd rfl hc', m1, m2, m3, m4, m5, m6, m7, m8, m9]
  | noTime =>
    obtain ⟨R', h, h7⟩ := rand_noTime_needed
    refine ⟨Φ, R', only (fun k => (h .noTime).1 k rfl) fun c' hc' => ?_⟩
    cases c'
    exacts [o1, o2, o3, o4, g1, g2, g3, g4, absurd rfl hc', (h .cutWait).2 nofun,
      (h .chanceBefore).2 nofun, (h .chanceAfter).2 nofun, (h .shift).2 nofun,
      (h .monoLater).2 nofun, (h .monoPower).2 nofun, (h .noComp).2 nofun, h7]
  | cutWait =>
    obtain ⟨R', h, h7⟩ := rand_cutWait_needed
    refine ⟨Φ, R', only (fun k => (h .cutWait).1 k rfl) fun c' hc' => ?_⟩
    cases c'
    exacts [o1, o2, o3, o4, g1, g2, g3, g4, (h .noTime).2 nofun, absurd rfl hc',
      (h .chanceBefore).2 nofun, (h .chanceAfter).2 nofun, (h .shift).2 nofun,
      (h .monoLater).2 nofun, (h .monoPower).2 nofun, (h .noComp).2 nofun, h7]
  | chanceBefore =>
    obtain ⟨R', h, h7⟩ := rand_chanceBefore_needed
    refine ⟨Φ, R', only (fun k => (h .chanceBefore).1 k rfl) fun c' hc' => ?_⟩
    cases c'
    exacts [o1, o2, o3, o4, g1, g2, g3, g4, (h .noTime).2 nofun, (h .cutWait).2 nofun,
      absurd rfl hc', (h .chanceAfter).2 nofun, (h .shift).2 nofun, (h .monoLater).2 nofun,
      (h .monoPower).2 nofun, (h .noComp).2 nofun, h7]
  | chanceAfter =>
    obtain ⟨R', h, h7⟩ := rand_chanceAfter_needed
    refine ⟨Φ, R', only (fun k => (h .chanceAfter).1 k rfl) fun c' hc' => ?_⟩
    cases c'
    exacts [o1, o2, o3, o4, g1, g2, g3, g4, (h .noTime).2 nofun, (h .cutWait).2 nofun,
      (h .chanceBefore).2 nofun, absurd rfl hc', (h .shift).2 nofun, (h .monoLater).2 nofun,
      (h .monoPower).2 nofun, (h .noComp).2 nofun, h7]
  | shift =>
    obtain ⟨R', h, h7⟩ := rand_shift_needed
    refine ⟨Φ, R', only (fun k => (h .shift).1 k rfl) fun c' hc' => ?_⟩
    cases c'
    exacts [o1, o2, o3, o4, g1, g2, g3, g4, (h .noTime).2 nofun, (h .cutWait).2 nofun,
      (h .chanceBefore).2 nofun, (h .chanceAfter).2 nofun, absurd rfl hc', (h .monoLater).2 nofun,
      (h .monoPower).2 nofun, (h .noComp).2 nofun, h7]
  | monoLater =>
    obtain ⟨R', h, h7⟩ := rand_monoLater_needed
    refine ⟨Φ, R', only (fun k => (h .monoLater).1 k rfl) fun c' hc' => ?_⟩
    cases c'
    exacts [o1, o2, o3, o4, g1, g2, g3, g4, (h .noTime).2 nofun, (h .cutWait).2 nofun,
      (h .chanceBefore).2 nofun, (h .chanceAfter).2 nofun, (h .shift).2 nofun, absurd rfl hc',
      (h .monoPower).2 nofun, (h .noComp).2 nofun, h7]
  | monoPower =>
    obtain ⟨R', h, h7⟩ := rand_monoPower_needed
    refine ⟨Φ, R', only (fun k => (h .monoPower).1 k rfl) fun c' hc' => ?_⟩
    cases c'
    exacts [o1, o2, o3, o4, g1, g2, g3, g4, (h .noTime).2 nofun, (h .cutWait).2 nofun,
      (h .chanceBefore).2 nofun, (h .chanceAfter).2 nofun, (h .shift).2 nofun,
      (h .monoLater).2 nofun, absurd rfl hc', (h .noComp).2 nofun, h7]
  | noCompTime =>
    obtain ⟨R', h, h7⟩ := rand_noComp_needed
    refine ⟨Φ, R', only (fun k => (h .noComp).1 k rfl) fun c' hc' => ?_⟩
    cases c'
    exacts [o1, o2, o3, o4, g1, g2, g3, g4, (h .noTime).2 nofun, (h .cutWait).2 nofun,
      (h .chanceBefore).2 nofun, (h .chanceAfter).2 nofun, (h .shift).2 nofun,
      (h .monoLater).2 nofun, (h .monoPower).2 nofun, absurd rfl hc', h7]
  | lawOnly =>
    obtain ⟨R', h, h7⟩ := rand_lawOnly_needed
    refine ⟨Φ, R', only h7 fun c' hc' => ?_⟩
    cases c'
    exacts [o1, o2, o3, o4, g1, g2, g3, g4, h.noTime, h.cut.cutWait, h.cut.chanceBefore,
      h.cut.chanceAfter, h.shift, h.monoLater, h.monoPower, h.noComp, absurd rfl hc']

end SafeAgents
