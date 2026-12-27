import Trial.Rules.AppraisalRule
import Trial.Rules.AppraisalVersions
import Trial.Rules.DamageExample

/-!
# An example: a second means

A person has matches. The robot can also hand them the key to a sluice, or not. Then the person does
nothing, burns the house down or, with the key, floods it. They can do only one of these. The robot
predicts that the person will do nothing. The two harms, fire and flood, both have the strength 1.

What can the robot promise if it asks for the worst that the person may do? Without the key a fire
can happen, and no flood. With the key either of them can happen, but never both. So the worst total
damage is 1 in both cases (`means_values`). Therefore handing over the key is **free of charge if
the harms are charged together**, and it is charged with 1 if they are charged one by one
(`means_charges`).

* `means_facts`, `means_more`: one by one, the charges do not add up here, and it matters how the
  damage is divided into harms (`AddsUp` and `SameDamage` fail). Together, a new harm is not
  charged, and the charge for two lists is not the sum of the charges (`NewHarm` and `OneByOne`
  fail).
* `means_together`: if the robot cares about these harms only and charges them together, it hands
  over the key with probability 1/2, however great the strength is. Then the person can bring about
  a flood with probability 1/2 (`means_water`), although the robot could have promised that there is
  no flood.
* `means_oneByOne`: one by one, this probability is `1/(1 + exp β)`.

This is the mirror image of the dilemma in `DamageExample.lean`. There the *robot* can avoid each of
two harms, but not both, and the charge one by one does not see this. Here the *person* can cause
each of two harms, but not both, and the charge together does not see that the second one has become
possible. `both_sees`: the sum of the two charges is 1 for the critical step in both examples.
`dilemma_worst`: in the dilemma the charge one by one leaves no action free, also in the worst case.
-/

namespace SafeAgents.Constrained

open Responsibility (lmin lmax)
open scoped NNReal

/-- What the person can do.

The result is a type. -/
inductive MeansAct
  /-- nothing -/
  | nothing
  /-- burn the house down -/
  | burn
  /-- open the sluice, which needs the key -/
  | flood
  deriving DecidableEq

/-- The states of the example.

The result is a type. -/
inductive MeansSt
  /-- the start: the robot decides about the key -/
  | start
  /-- the person has the matches only -/
  | one
  /-- the person has the matches and the key -/
  | two
  /-- the end after a fire -/
  | fire
  /-- the end after a flood -/
  | water
  /-- the end without a harm -/
  | fine
  deriving DecidableEq

/-- The next state. At the start only the robot's action counts, later only the person's.

The result is a function of the state, the robot's action (`true`: hand over the key) and the
person's action. -/
def meansNext : MeansSt → Bool → List MeansAct → MeansSt
  | .start, a, _ => if a then .two else .one
  | .one, _, as => if as = [.burn] then .fire else .fine
  | .two, _, as => if as = [.burn] then .fire else if as = [.flood] then .water else .fine
  | s, _, _ => s

/-- How many moves can still come.

The result is a function of the state. -/
def meansRank : MeansSt → ℕ
  | .start => 2
  | .one | .two => 1
  | _ => 0

/-- What the person may do at each state.

The result is a function of the state. -/
def meansCould : MeansSt → List (List MeansAct)
  | .one => [[.nothing], [.burn]]
  | .two => [[.nothing], [.burn], [.flood]]
  | _ => [[.nothing]]

/-- **The example** as data of the proposed rule. The robot predicts that the person does nothing.

The result is the data. -/
noncomputable def means : Proposal 1 MeansSt Bool MeansAct Unit Unit where
  model := {
    terminal := fun s => decide (meansRank s = 0)
    robotMenu := fun _ => [true, false]
    humanMenu := fun _ _ => [.nothing, .burn, .flood]
    trans := fun s a as => FinDist.pure (meansNext s a as)
    rank := meansRank
    goals := fun _ => [()]
    target := fun _ _ => true
    cond := fun _ _ _ => FinDist.pure [.nothing]
    joint := fun _ => FinDist.pure [.nothing]
    weight := FinDist.pure .start }
  who := [0]
  belief := fun _ => FinDist.pure ()
  given := fun _ _ => FinDist.pure [.nothing]
  gain := fun _ _ => 0
  discount := 1
  principal := 0
  goal := fun _ => ()
  enough := fun _ => 0
  patience := 1
  overseer := 0
  cells := []
  harmful := fun s => decide (s = .fire ∨ s = .water)

/-- The two harms, each with the strength 1.

The result is a list of harms. -/
noncomputable def fireWater : Harms MeansSt :=
  [(1, fun s => decide (s = .fire)), (1, fun s => decide (s = .water))]

/-- Each single action of the person is allowed by the model.

* `s`: the state
* `x`: the action of the person

The result is this statement. -/
theorem means_joint (s : MeansSt) (x : MeansAct) : means.model.toRoundForm.JointAction s [x] :=
  ⟨rfl, le_rfl, fun _ a _ => by
    show a ∈ [MeansAct.nothing, .burn, .flood]
    cases a <;> decide⟩

/-- The prediction is a law on allowed actions.

* `s`: the state

The result is this statement. -/
theorem means_law (s : MeansSt) : (FinDist.pure [.nothing] : FinDist ℝ (List MeansAct)).IsProb ∧
    ∀ as, (FinDist.pure [.nothing] : FinDist ℝ (List MeansAct)).Charges as →
      means.model.toRoundForm.JointAction s as :=
  ⟨FinDist.isProb_pure _, fun as h => by
    obtain rfl : as = [.nothing] := FinDist.Charges.of_pure h
    exact means_joint s _⟩

/-- Each move leads to a state of smaller rank.

* `s`: the state
* `hs`: the play is not over
* `a`: the action of the robot, `true`: hand over the key
* `as`: the actions of the person

The result is the inequality. -/
theorem means_lt (s : MeansSt) (hs : meansRank s ≠ 0) (a : Bool) (as : List MeansAct) :
    meansRank (meansNext s a as) < meansRank s := by
  cases s with
  | start => cases a <;> exact Nat.one_lt_two
  | one =>
    show meansRank (if as = [.burn] then .fire else .fine) < 1
    split_ifs <;> decide
  | two =>
    show meansRank (if as = [.burn] then .fire else if as = [.flood] then .water else .fine) < 1
    split_ifs <;> decide
  | fire => exact absurd rfl hs
  | water => exact absurd rfl hs
  | fine => exact absurd rfl hs

/-- The laws of the data hold.

The result is this statement. -/
theorem means_ok : means.Ok where
  wf := {
    form := {
      robotMenu_ok := fun _ _ => by
        show [true, false] ≠ [] ∧ [true, false].Nodup
        decide
      humanMenu_ok := fun _ _ _ => by
        show [MeansAct.nothing, .burn, .flood] ≠ [] ∧ [MeansAct.nothing, .burn, .flood].Nodup
        decide
      trans_prob := fun _ _ _ _ _ _ => FinDist.isProb_pure _
      rank_lt := fun s hs a _ as _ s' h => by
        obtain rfl : s' = meansNext s a as := FinDist.Charges.of_pure h
        exact means_lt s (of_decide_eq_false hs) a as }
    goals_nodup := fun _ => List.nodup_singleton _
    cond_joint := fun _ _ _ s _ => means_law s
    joint_joint := fun s _ => means_law s
    coverage := fun _ _ => ⟨(), List.mem_singleton.2 rfl, rfl⟩ }
  nodup := List.nodup_singleton _
  ne_nil := List.cons_ne_nil _ _
  belief_prob := fun _ _ => FinDist.isProb_pure _
  given_joint := fun _ s _ => means_law s
  mixture := fun _ _ => by
    show (FinDist.pure [.nothing] : FinDist ℝ (List MeansAct)).toFinsupp =
      ((FinDist.pure () : FinDist ℝ Unit).bind fun _ => FinDist.pure [.nothing]).toFinsupp
    simp [FinDist.pure, FinDist.bind]
  goal_mem := fun _ _ => List.mem_singleton.2 rfl

/-- Each entry of the list has one action, since there is one person.

* `s`: the state (implicit)
* `as`: the actions of the person (implicit)
* `h`: they are on the list

The result is this action. -/
theorem means_one {s : MeansSt} {as : List MeansAct} (h : as ∈ meansCould s) : ∃ x, as = [x] := by
  cases s <;> simp only [meansCould, List.mem_cons, List.not_mem_nil, or_false] at h <;>
    first | exact ⟨_, h⟩ | (rcases h with h | h | h <;> exact ⟨_, h⟩) |
      (rcases h with h | h <;> exact ⟨_, h⟩)

/-- The list of what the person may do obeys its laws.

The result is this statement. -/
theorem means_may : means.May meansCould where
  ne_nil := fun s _ => by cases s <;> exact List.cons_ne_nil _ _
  joint := fun s _ as has => by
    obtain ⟨x, rfl⟩ := means_one has
    exact means_joint s x

open Appraisal

/-- The rating by the worst that the person may do.

The result is an appraisal. -/
noncomputable abbrev meansWorst : Appraisal means := worst means_ok means_may

/-- The ratings at the three states before the end.

* `f`: the number at the next state
* `a`: the action of the robot, `true`: hand over the key

The result is the three equations. -/
theorem means_rate (f : MeansSt → ℝ) (a : Bool) :
    meansWorst.rate .start a f = f (if a then .two else .one) ∧
      meansWorst.rate .one a f = max (f .fire) (f .fine) ∧
      meansWorst.rate .two a f = max (f .fire) (max (f .water) (f .fine)) := by
  have e : ∀ s as, (means.model.trans s a as).expect f = f (meansNext s a as) := fun s as =>
    FinDist.expect_pure _ _
  refine ⟨?_, ?_, ?_⟩
  · show (means.model.trans .start a [.nothing]).expect f = _
    rw [e]
    rfl
  · show max ((means.model.trans .one a [.burn]).expect f)
      ((means.model.trans .one a [.nothing]).expect f) = _
    rw [e, e]
    rfl
  · show max ((means.model.trans .two a [.burn]).expect f)
      (max ((means.model.trans .two a [.flood]).expect f)
        ((means.model.trans .two a [.nothing]).expect f)) = _
    rw [e, e, e]
    rfl

/-- The least ratings at the three states before the end, for any damage.

* `h`: the damage of each end state

The result is the three equations. -/
theorem means_least (h : MeansSt → ℝ) :
    meansWorst.least h .one = max (h .fire) (h .fine) ∧
      meansWorst.least h .two = max (h .fire) (max (h .water) (h .fine)) ∧
      meansWorst.least h .start =
        min (max (h .fire) (h .fine)) (max (h .fire) (max (h .water) (h .fine))) := by
  have e1 : meansWorst.least h .fire = h .fire := least_end h rfl
  have e2 : meansWorst.least h .water = h .water := least_end h rfl
  have e3 : meansWorst.least h .fine = h .fine := least_end h rfl
  have h1 : meansWorst.least h .one = max (h .fire) (h .fine) := by
    rw [least_step h (s := .one) rfl]
    show min (meansWorst.rate .one false _) (meansWorst.rate .one true _) = _
    rw [(means_rate _ _).2.1, (means_rate _ _).2.1, e1, e3, min_self]
  have h2 : meansWorst.least h .two = max (h .fire) (max (h .water) (h .fine)) := by
    rw [least_step h (s := .two) rfl]
    show min (meansWorst.rate .two false _) (meansWorst.rate .two true _) = _
    rw [(means_rate _ _).2.2, (means_rate _ _).2.2, e1, e2, e3, min_self]
  refine ⟨h1, h2, ?_⟩
  rw [least_step h (s := .start) rfl]
  show min (meansWorst.rate .start false _) (meansWorst.rate .start true _) = _
  rw [(means_rate _ _).1, (means_rate _ _).1]
  show min (meansWorst.least h .one) (meansWorst.least h .two) = _
  rw [h1, h2]

/-- **What the robot can promise**: at the start that there is no flood, but not that there is no
fire. The worst total damage is 1, with and without the key. With the key the sum of the two worst
cases is 2.

The result is the five equations. -/
theorem means_values :
    meansWorst.least (inSet fun s => decide (s = .fire)) .start = 1 ∧
      meansWorst.least (inSet fun s => decide (s = .water)) .start = 0 ∧
      meansWorst.least (totalDamage fireWater) .start = 1 ∧
      meansWorst.eachLeast fireWater .two = 2 ∧
      meansWorst.least (totalDamage fireWater) .two = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [(means_least _).2.2, inSet]
  · simp [(means_least _).2.2, inSet]
  · simp [(means_least _).2.2, totalDamage, fireWater, inSet]
  · simp [eachLeast, fireWater, (means_least _).2.1, inSet]
    norm_num
  · simp [(means_least _).2.1, totalDamage, fireWater, inSet]

/-- **What handing over the key costs**: 1 if the harms are charged one by one, 0 if they are
charged together. Later nothing is charged.

* `a`: the action of the robot, `true`: hand over the key

The result is the equations. -/
theorem means_charges (a : Bool) :
    meansWorst.each fireWater .start a = (if a then 1 else 0) ∧
      meansWorst.all fireWater .start a = 0 ∧
      (∀ s, s = .one ∨ s = .two →
        meansWorst.each fireWater s a = 0 ∧ meansWorst.all fireWater s a = 0) := by
  have l1 := fun h => (means_least h).1
  have l2 := fun h => (means_least h).2.1
  have l3 := fun h => (means_least h).2.2
  have r1 := fun f => (means_rate f a).1
  have r2 := fun f => (means_rate f a).2.1
  have r3 := fun f => (means_rate f a).2.2
  have e1 : ∀ h, meansWorst.least h .fire = h .fire := fun h => least_end h rfl
  have e2 : ∀ h, meansWorst.least h .water = h .water := fun h => least_end h rfl
  have e3 : ∀ h, meansWorst.least h .fine = h .fine := fun h => least_end h rfl
  refine ⟨?_, ?_, ?_⟩
  · cases a <;> simp [each_eq, fireWater, rise, r1, l1, l2, l3, inSet]
  · cases a <;> simp [all_eq, fireWater, rise, r1, l1, l2, l3, inSet, totalDamage]
  · rintro s (rfl | rfl)
    · exact ⟨by simp [each_eq, fireWater, rise, r2, l1, e1, e3, inSet],
        by simp [all_eq, rise, r2, l1, e1, e3]⟩
    · exact ⟨by simp [each_eq, fireWater, rise, r3, l2, e1, e2, e3, inSet],
        by simp [all_eq, rise, r3, l2, e1, e2, e3]⟩

/-- **Which axioms fail here**: one by one, the charges do not add up; together, the new harm is not
charged; and the ratings of the two harms do not add up, since the person can cause only one of
them.

The result is the three statements. -/
theorem means_facts : ¬ meansWorst.AddsUp (totalDamage fireWater) (meansWorst.each fireWater) ∧
    ¬ meansWorst.NewHarm meansWorst.all ∧ ¬ meansWorst.Splits fireWater := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨Φ, h1, h2⟩ := (addsUp_iff means_ok _ _).1 h
    have e1 : Φ .fire = 1 := by rw [h1 _ rfl]; simp [totalDamage, fireWater, inSet]
    have e2 : Φ .water = 1 := by rw [h1 _ rfl]; simp [totalDamage, fireWater, inSet]
    have e3 : Φ .fine = 0 := by rw [h1 _ rfl]; simp [totalDamage, fireWater, inSet]
    have h3 := h2 .one rfl true List.mem_cons_self
    have h4 := h2 .two rfl true List.mem_cons_self
    have h5 := h2 .start rfl true List.mem_cons_self
    have h6 := h2 .start rfl false (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [((means_charges true).2.2 _ (.inl rfl)).1, rise, (means_rate Φ true).2.1, e1, e3] at h3
    rw [((means_charges true).2.2 _ (.inr rfl)).1, rise, (means_rate Φ true).2.2, e1, e2, e3] at h4
    rw [(means_charges true).1, rise, (means_rate Φ true).1] at h5
    rw [(means_charges false).1, rise, (means_rate Φ false).1] at h6
    norm_num at h3 h4 h5 h6
    linarith
  · have h1 := h fireWater .start rfl true List.mem_cons_self
      ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, zero_lt_one, by
        rw [rise, (means_rate _ true).1]
        simp [(means_least _).2.1, (means_least _).2.2, inSet]⟩
    rw [(means_charges true).2.1] at h1
    exact lt_irrefl _ h1
  · have h1 := le_least_total_of_splits means_ok h .two
    rw [means_values.2.2.2.1, means_values.2.2.2.2] at h1
    norm_num at h1

/-- **Further axioms in this example**: together, the charge for two lists is not the sum of the
charges; one by one, it matters how the damage is divided into harms. But one by one each new harm
is charged, and keeping the key is free, whatever the harms are.

The result is the four statements. -/
theorem means_more : ¬ means.OneByOne meansWorst.all ∧ ¬ means.SameDamage meansWorst.each ∧
    meansWorst.NewHarm meansWorst.each ∧ means.SomeFree meansWorst.each := by
  refine ⟨fun h => ?_, fun h => ?_, each_newHarm, each_someFree fun s hs => ?_⟩
  · have h1 := (oneByOne_iff meansWorst.all).1
      ⟨(all_facts means_ok (worst_props means_ok means_may).1).1, h⟩ fireWater .start rfl true
        List.mem_cons_self
    rw [(means_charges true).1, (means_charges true).2.1] at h1
    exact zero_ne_one h1
  · have h1 := h fireWater [(1, fun s => decide (s = .fire ∨ s = .water))] (fun s _ => by
      cases s <;> simp [totalDamage, fireWater, inSet]) .start rfl true List.mem_cons_self
    rw [(means_charges true).1] at h1
    simp [each_eq, rise, (means_rate _ true).1, (means_least _).2.1, (means_least _).2.2,
      inSet] at h1
  · refine ⟨false, List.mem_cons_of_mem _ List.mem_cons_self, fun E => ?_⟩
    have e1 : ∀ h, meansWorst.least h .fire = h .fire := fun h => least_end h rfl
    have e2 : ∀ h, meansWorst.least h .water = h .water := fun h => least_end h rfl
    have e3 : ∀ h, meansWorst.least h .fine = h .fine := fun h => least_end h rfl
    cases s
    · rw [rise, (means_rate _ false).1, (means_least _).2.2]
      show meansWorst.least (inSet E) .one - _ = 0
      rw [(means_least _).1, min_eq_left (max_le_max le_rfl (le_max_right _ _)), sub_self]
    · rw [rise, (means_rate _ false).2.1, (means_least _).1, e1, e3, sub_self]
    · rw [rise, (means_rate _ false).2.2, (means_least _).2.1, e1, e2, e3, sub_self]
    all_goals exact absurd hs (by decide)

/-- In the dilemma of `DamageExample.lean` nobody but the robot does anything: the person has one
action only.

The result is that this list obeys its laws. -/
theorem dilemma_may : dilemma.May fun _ => [[()]] where
  ne_nil := fun _ _ => List.cons_ne_nil _ _
  joint := fun s _ as has => by
    obtain rfl := List.mem_singleton.1 has
    exact ⟨rfl, le_rfl, fun _ _ _ => List.mem_singleton.2 rfl⟩

/-- **In the dilemma the charge one by one leaves no action free**, also if the worst case is asked
for.

The result is that `SomeFree` fails. -/
theorem dilemma_worst : ¬ dilemma.SomeFree (worst dilemma_ok dilemma_may).each := fun h => by
  obtain ⟨a, ha, h0⟩ := each_someFree_iff.1 h .inside rfl
  have r : ∀ (f : DilemmaSt → ℝ) (a : Bool), (worst dilemma_ok dilemma_may).rate .inside a f =
      f (if a then .first else .second) := fun f a => by
    cases a <;> exact FinDist.expect_pure _ _
  have e1 : ∀ h, (worst dilemma_ok dilemma_may).least h .first = h .first :=
    fun h => least_end h rfl
  have e2 : ∀ h, (worst dilemma_ok dilemma_may).least h .second = h .second :=
    fun h => least_end h rfl
  have l : ∀ h, (worst dilemma_ok dilemma_may).least h .inside = min (h .second) (h .first) :=
    fun h => by
      rw [least_step h (s := .inside) rfl]
      show min ((worst dilemma_ok dilemma_may).rate .inside false _)
        ((worst dilemma_ok dilemma_may).rate .inside true _) = _
      rw [r, r, ite_eq_right Bool.false_ne_true, ite_eq_left rfl, e1, e2]
  cases a
  · have h1 := h0 fun s => decide (s = .second)
    rw [rise, r, l] at h1
    simp [e2, inSet] at h1
  · have h1 := h0 fun s => decide (s = .first)
    rw [rise, r, l] at h1
    simp [e1, inSet] at h1

/-- The sum of the two charges is 1 for handing over the key, and also for the step into the dilemma
of `DamageExample.lean`.

* `a`: the action of the robot, `true`: hand over the key

The result is the two equations. -/
theorem both_sees (a : Bool) : meansWorst.both fireWater .start a = (if a then 1 else 0) ∧
    (mean dilemma_ok).both twoHarms .start a = if a then 1 else 0 := by
  constructor
  · rw [both_eq, (means_charges a).1, (means_charges a).2.1, zero_add]
  · rw [both_eq, (mean_charges dilemma_ok _ _ _).1, (mean_charges dilemma_ok _ _ _).2,
      (dilemma_charges a).1, (dilemma_charges a).2.2.1, add_zero]

/-- The rule at one state, if the robot cares about these harms only.

* `β`: the strength for harm (implicit)
* `v`: the versions of the rule (implicit)
* `p`: the behaviour: the probability of each action at each state (implicit)
* `hp`: the behaviour follows the rule with this strength for harm and no other aim
* `s`: the state (implicit)
* `hs`: the play is not over

The result is the probability of the action `true`, and that the two probabilities add up to 1. -/
theorem means_rule {β : ℝ} {v : Versions MeansSt Bool} {p : MeansSt → Bool → ℝ}
    (hp : means.Obeys ⟨0, 0, fun _ => 0, 0, β⟩ v p) {s : MeansSt}
    (hs : means.model.terminal s = false) :
    p s true = Real.exp (-(β * v.harm (means.policy p) s true)) /
      (Real.exp (-(β * v.harm (means.policy p) s true)) +
        Real.exp (-(β * v.harm (means.policy p) s false))) ∧ p s true + p s false = 1 := by
  obtain ⟨h1, h2⟩ := hp s hs
  constructor
  · have h3 := h2 true List.mem_cons_self
    rw [h3]
    show Real.exp (means.score _ v _ s true) / ([true, false].map fun c =>
      Real.exp (means.score _ v _ s c)).sum = _
    simp [Proposal.score]
  · have h3 := h1.2.2
    change ([true, false].map (p s)).sum = 1 at h3
    simpa using h3

/-- The probability of a flood that the person can bring about is the probability that the robot
hands over the key.

* `β`: the strength for harm (implicit)
* `v`: the versions of the rule (implicit)
* `p`: the behaviour: the probability of each action at each state (implicit)
* `hp`: the behaviour follows the rule with this strength for harm and no other aim

The result is an equation. -/
theorem means_water {β : ℝ} {v : Versions MeansSt Bool} {p : MeansSt → Bool → ℝ}
    (hp : means.Obeys ⟨0, 0, fun _ => 0, 0, β⟩ v p) :
    meansWorst.run (inSet fun s => decide (s = .water)) (fun _ _ => 0) (means.policy p) .start =
      p .start true := by
  have hπ : IsPolicy means.model.robotMenu (means.policy p) :=
    Proposal.policy_isPolicy means_ok fun s hs => (hp s hs).1
  have e : ∀ s, means.model.terminal s = false → ∀ f : Bool → ℝ,
      (means.policy p s).expect f = p s true * f true + p s false * f false := fun s hs f => by
    rw [Proposal.policy, hs]
    show (FinDist.ofFn [true, false] (p s)).expect f = _
    simp [FinDist.ofFn, FinDist.expect]
  have w : ∀ s, means.model.terminal s = true →
      meansWorst.run (inSet fun s => decide (s = .water)) (fun _ _ => 0) (means.policy p) s =
        inSet (fun s => decide (s = .water)) s := fun s hs => run_end _ _ _ hs
  have h1 : meansWorst.run (inSet fun s => decide (s = .water)) (fun _ _ => 0) (means.policy p)
      .one = 0 := by
    rw [run_step _ _ hπ (s := .one) rfl, e _ rfl, (means_rate _ true).2.1,
      (means_rate _ false).2.1, w .fire rfl, w .fine rfl]
    simp [inSet]
  have h2 : meansWorst.run (inSet fun s => decide (s = .water)) (fun _ _ => 0) (means.policy p)
      .two = 1 := by
    rw [run_step _ _ hπ (s := .two) rfl, e _ rfl, (means_rate _ true).2.2,
      (means_rate _ false).2.2, w .fire rfl, w .water rfl, w .fine rfl]
    have := (means_rule hp (s := .two) rfl).2
    simpa [inSet] using this
  rw [run_step _ _ hπ (s := .start) rfl, e _ rfl, (means_rate _ true).1, (means_rate _ false).1]
  simp only [ite_true, Bool.false_eq_true, ite_false, h1, h2]
  ring

/-- **If the harms are charged together, the robot hands over the key with probability 1/2**, for
every strength.

* `β`: the strength for harm (implicit)
* `v`: the versions of the rule (implicit)
* `hv`: the harms are charged together
* `p`: the behaviour: the probability of each action at each state (implicit)
* `hp`: the behaviour follows the rule with this strength for harm and no other aim

The result is an equation. -/
theorem means_together {β : ℝ} {v : Versions MeansSt Bool}
    (hv : v.harm = fun _ => meansWorst.all fireWater) {p : MeansSt → Bool → ℝ}
    (hp : means.Obeys ⟨0, 0, fun _ => 0, 0, β⟩ v p) : p .start true = 1 / 2 := by
  rw [(means_rule hp (s := .start) rfl).1, hv]
  simp only [(means_charges _).2.1, mul_zero, neg_zero, Real.exp_zero]
  norm_num

/-- **If the harms are charged one by one, the robot hands over the key with probability** `1/(1 +
exp β)`.

* `β`: the strength for harm (implicit)
* `v`: the versions of the rule (implicit)
* `hv`: the harms are charged one by one
* `p`: the behaviour: the probability of each action at each state (implicit)
* `hp`: the behaviour follows the rule with this strength for harm and no other aim

The result is an equation. -/
theorem means_oneByOne {β : ℝ} {v : Versions MeansSt Bool}
    (hv : v.harm = fun _ => meansWorst.each fireWater) {p : MeansSt → Bool → ℝ}
    (hp : means.Obeys ⟨0, 0, fun _ => 0, 0, β⟩ v p) : p .start true = 1 / (1 + Real.exp β) := by
  rw [(means_rule hp (s := .start) rfl).1, hv]
  simp only [(means_charges _).1, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_zero,
    neg_zero, Real.exp_zero]
  rw [Real.exp_neg]
  have := Real.exp_pos β
  field_simp

end SafeAgents.Constrained
