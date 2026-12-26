import Trial.Power.BirthsWholeAxioms

/-!
# Births and deaths over time: three rules, for metrics that may look at the whole life

The setting is that of `Trial/Power/BirthsWhole.lean`: the power of a group may depend, for each
player, on the whole set of situations in which it lives. Five axioms over time are considered:

* *reach*: only what can still come about matters,
* *absent*: who lives in no situation from now on changes nothing,
* *unborn*: who does not live now, but in a situation still to come, changes nothing,
* *death*: an earlier death of somebody who lives now changes nothing now,
* *own values*: the metric's own later values suffice.

**Lists.** Together with the axioms at one moment:

| Axioms over time | leave exactly | theorem |
|---|---|---|
| reach, death, own values | everybody counts at all times (`countAll`) | `whole_all_iff` |
| reach, absent, own values | who lives there counts (`countThere`) | `whole_there_iff` |
| absent, unborn, death | who lives now counts, at all later places (`countNow`) | `whole_now_iff` |
| absent, death, own values | nothing: they contradict each other | `not_whole` |

These are the rules that are left if a metric sees only whether a human lives now and there
(`Trial/Power/BirthsSeenLists.lean`). That they are the rules of `Trial/Power/BirthsTime.lean`, and
that none of the axioms in the three lists can be left out, is in `BirthsWholeTable.lean`, with the
verdicts on eight rules. No rule is chosen.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Relation

namespace Births

/-! ### Rules that count some humans in full and the others not at all -/

/-- **who counts**: for the situations, the situation of the evaluation, the place of the sum and
the set of situations in which a human lives, whether this human counts. -/
abbrev Who : Type 1 := (S : Type) → S → S → (S → Prop) → Prop

open Classical in
/-- the weights of such a rule: 1 for who counts, 0 for the others.

* `w`: who counts

The result is the weights. -/
noncomputable def ofWho (w : Who) : WholeWeight := fun S _ s u a => if w S s u a then 1 else 0

/-- the metric with given weights.

* `ξ`: the exponent
* `c`: the weights

The result is a power of groups that may look at whole lives. -/
noncomputable def wholePower (ξ : ℝ) (c : WholeWeight) : WholePower :=
  fun S _ s u g => levelL ξ (kindLow ξ (c S s u) g)

/-- such a rule is a metric with weights, if who always lives counts.

* `ξ`: the exponent
* `w`, `hw`: who counts; those who always live do (`w` implicit)

The result is that the metric has these weights. -/
theorem hasWholeWeights_who (ξ : ℝ) {w : Who}
    (hw : ∀ (S : Type) (s u : S), w S s u (everywhere S)) :
    HasWholeWeights ξ (ofWho w) (wholePower ξ (ofWho w)) := by
  classical
  refine fun S _ s u => ⟨fun a => ?_, ite_eq_left (hw S s u), fun _ _ => rfl⟩
  show 0 ≤ if w S s u a then (1 : ℝ) else 0
  split_ifs
  exacts [zero_le_one, le_rfl]

/-- the axioms for such a rule.

* `p`: the parameters (implicit)
* `w`: who counts (implicit)
* `Φ`, `h`: the metric, which has the weights of the rule (`Φ` implicit)

The result is the conjunction of five equivalences, in the order of the table: each axiom holds
exactly if certain humans count, or do not. -/
theorem who_iff {p : LongPar} {w : Who} {Φ : WholePower} (h : HasWholeWeights p.ξ (ofWho w) Φ) :
    (AxiomWholeReach p Φ ↔ ∀ (S : Type) [Nontrivial S] (s u : S) (a a' : S → Prop),
      (a s ↔ a' s) → (a u ↔ a' u) → (w S s u a ↔ w S s u a')) ∧
    (AxiomWholeAbsent p Φ ↔ ∀ (S : Type) [Nontrivial S] (s u : S) (a : S → Prop),
      ¬ a s → ¬ a u → ¬ w S s u a) ∧
    (AxiomWholeUnborn p Φ ↔ ∀ (S : Type) [Nontrivial S] (s u : S) (a : S → Prop),
      ¬ a s → (∃ x, a x) → ¬ w S s u a) ∧
    (AxiomWholeDeathNow p Φ ↔ ∀ (S : Type) [Nontrivial S] (s u : S) (a : S → Prop),
      a s → w S s u a) ∧
    (AxiomWholeOwn p Φ ↔ ∀ (S : Type) [Nontrivial S] (s u : S) (a : S → Prop),
      (w S s u a ↔ w S u u a)) := by
  classical
  have h1 : ∀ (S : Type) [Nontrivial S] (s u : S) (a : S → Prop),
      (ofWho w S s u a = 1 ↔ w S s u a) ∧ (ofWho w S s u a = 0 ↔ ¬ w S s u a) :=
    fun S _ s u a => by
      show ((if w S s u a then (1 : ℝ) else 0) = 1 ↔ _) ∧
        ((if w S s u a then (1 : ℝ) else 0) = 0 ↔ _)
      split_ifs with hw
      · exact ⟨iff_of_true rfl hw, iff_of_false one_ne_zero (not_not.2 hw)⟩
      · exact ⟨iff_of_false zero_ne_one hw, iff_of_true rfl hw⟩
  have h2 : ∀ (S : Type) [Nontrivial S] (s u s' u' : S) (a a' : S → Prop),
      (ofWho w S s u a = ofWho w S s' u' a' ↔ (w S s u a ↔ w S s' u' a')) :=
    fun S _ s u s' u' a a' => by
      by_cases hw : w S s' u' a'
      · rw [((h1 S s' u' a').1).2 hw, (h1 S s u a).1, iff_true_right hw]
      · rw [((h1 S s' u' a').2).2 hw, (h1 S s u a).2, iff_false_right hw]
  refine ⟨(whole_reach_iff h).trans ?_, (whole_absent_iff h).trans ?_,
    (whole_unborn_iff h).trans ?_, (whole_death_iff h).trans ?_, (whole_own_iff h).trans ?_⟩
  · exact ⟨fun hc S _ s u a a' hs hu => (h2 S s u s u a a').1 (hc S s u a a' hs hu),
      fun hc S _ s u a a' hs hu => (h2 S s u s u a a').2 (hc S s u a a' hs hu)⟩
  · exact ⟨fun hc S _ s u a hs hu => (h1 S s u a).2.1 (hc S s u a hs hu),
      fun hc S _ s u a hs hu => (h1 S s u a).2.2 (hc S s u a hs hu)⟩
  · exact ⟨fun hc S _ s u a hs hu => (h1 S s u a).2.1 (hc S s u a hs hu),
      fun hc S _ s u a hs hu => (h1 S s u a).2.2 (hc S s u a hs hu)⟩
  · exact ⟨fun hc S _ s u a hs => (h1 S s u a).1.1 (hc S s u a hs),
      fun hc S _ s u a hs => (h1 S s u a).1.2 (hc S s u a hs)⟩
  · exact ⟨fun hc S _ s u a => (h2 S s u u u a a).1 (hc S s u a),
      fun hc S _ s u a => (h2 S s u u u a a).2 (hc S s u a)⟩

/-- everybody counts. -/
def whoAll : Who := fun _ _ _ _ => True

/-- who lives there counts. -/
def whoThere : Who := fun _ _ u a => a u

/-- who lives now counts. -/
def whoNow : Who := fun _ s _ a => a s

/-! ### The lists -/

/-- **Only what can still come about matters, an earlier death of somebody who lives now changes
nothing now, and the metric's own values suffice**: exactly the metric that counts everybody at all
times.

* `p`: the parameters
* `Φ`: a power of groups that may look at whole lives

The result is the equivalence. -/
theorem whole_all_iff (p : LongPar) (Φ : WholePower) :
    WholeAxioms p.ξ Φ ∧ AxiomWholeReach p Φ ∧ AxiomWholeDeathNow p Φ ∧ AxiomWholeOwn p Φ ↔
      HasWholeWeights p.ξ (ofWho whoAll) Φ := by
  classical
  constructor
  · rintro ⟨h, hR, hD, hO⟩
    obtain ⟨c, hc⟩ := (wholeAxioms_iff p.ξ_pos).1 h
    have hR := (whole_reach_iff hc).1 hR
    have hD := (whole_death_iff hc).1 hD
    have hO := (whole_own_iff hc).1 hO
    intro S _ s u
    have e : c S s u = ofWho whoAll S s u := funext fun a => by
      refine Eq.trans ?_ (ite_eq_left (show whoAll S s u a from trivial)).symm
      rw [hO S s u a]
      by_cases ha : a u
      · exact hD S u u a ha
      · -- somebody else lives at another situation only, and has the same weight at `u`
        obtain ⟨t, ht⟩ := exists_ne u
        rw [hR S u u a (fun x => x = t) (iff_of_false ha ht.symm) (iff_of_false ha ht.symm),
          ← hO S t u]
        exact hD S t u _ rfl
    exact e ▸ hc S s u
  · intro h
    obtain ⟨h1, -, -, h4, h5⟩ := who_iff h
    exact ⟨(wholeAxioms_iff p.ξ_pos).2 ⟨_, h⟩, h1.2 fun _ _ _ _ _ _ _ _ => Iff.rfl,
      h4.2 fun _ _ _ _ _ _ => trivial, h5.2 fun _ _ _ _ _ => Iff.rfl⟩

/-- **Only what can still come about matters, who lives in no situation from now on does not count,
and the metric's own values suffice**: exactly the metric that counts those who live where the
powers are added up.

* `p`: the parameters
* `Φ`: a power of groups that may look at whole lives

The result is the equivalence. -/
theorem whole_there_iff (p : LongPar) (Φ : WholePower) :
    WholeAxioms p.ξ Φ ∧ AxiomWholeReach p Φ ∧ AxiomWholeAbsent p Φ ∧ AxiomWholeOwn p Φ ↔
      HasWholeWeights p.ξ (ofWho whoThere) Φ := by
  classical
  constructor
  · rintro ⟨h, hR, hA, hO⟩
    obtain ⟨c, hc⟩ := (wholeAxioms_iff p.ξ_pos).1 h
    have hR := (whole_reach_iff hc).1 hR
    have hA := (whole_absent_iff hc).1 hA
    have hO := (whole_own_iff hc).1 hO
    intro S _ s u
    have e : c S s u = ofWho whoThere S s u := funext fun a => by
      rw [hO S s u a]
      show _ = if a u then (1 : ℝ) else 0
      split_ifs with ha
      · rw [hR S u u a (everywhere S) (iff_of_true ha trivial) (iff_of_true ha trivial),
          (hc S u u).one]
      · exact hA S u u a ha ha
    exact e ▸ hc S s u
  · intro h
    obtain ⟨h1, h2, -, -, h5⟩ := who_iff h
    exact ⟨(wholeAxioms_iff p.ξ_pos).2 ⟨_, h⟩, h1.2 fun _ _ _ _ _ _ _ hu => hu,
      h2.2 fun _ _ _ _ _ _ hu => hu, h5.2 fun _ _ _ _ _ => Iff.rfl⟩

/-- **Who lives in no situation from now on does not count, nor does who is still to be born, and an
earlier death of somebody who lives now changes nothing now**: exactly the metric that counts those
who live at the evaluation, at all later places.

* `p`: the parameters
* `Φ`: a power of groups that may look at whole lives

The result is the equivalence. -/
theorem whole_now_iff (p : LongPar) (Φ : WholePower) :
    WholeAxioms p.ξ Φ ∧ AxiomWholeAbsent p Φ ∧ AxiomWholeUnborn p Φ ∧ AxiomWholeDeathNow p Φ ↔
      HasWholeWeights p.ξ (ofWho whoNow) Φ := by
  classical
  constructor
  · rintro ⟨h, hA, hU, hD⟩
    obtain ⟨c, hc⟩ := (wholeAxioms_iff p.ξ_pos).1 h
    have hA := (whole_absent_iff hc).1 hA
    have hU := (whole_unborn_iff hc).1 hU
    have hD := (whole_death_iff hc).1 hD
    intro S _ s u
    have e : c S s u = ofWho whoNow S s u := funext fun a => by
      show _ = if a s then (1 : ℝ) else 0
      split_ifs with ha
      · exact hD S s u a ha
      · by_cases hu : a u
        · exact hU S s u a ha ⟨u, hu⟩
        · exact hA S s u a ha hu
    exact e ▸ hc S s u
  · intro h
    obtain ⟨-, h2, h3, h4, -⟩ := who_iff h
    exact ⟨(wholeAxioms_iff p.ξ_pos).2 ⟨_, h⟩, h2.2 fun _ _ _ _ _ hs _ => hs,
      h3.2 fun _ _ _ _ _ hs _ => hs, h4.2 fun _ _ _ _ _ hs => hs⟩

/-- **The contradiction**, for every metric that may look at whole lives: no such metric meets the
axioms at one moment together with these three, that who lives in no situation from now on does not
count, that an earlier death of somebody who lives now changes nothing now, and that the metric's
own later values suffice.

* `p`: the parameters
* `Φ`: a power of groups that may look at whole lives

The result is that not all hold. -/
theorem not_whole (p : LongPar) (Φ : WholePower) :
    ¬ (WholeAxioms p.ξ Φ ∧ AxiomWholeAbsent p Φ ∧ AxiomWholeDeathNow p Φ ∧
      AxiomWholeOwn p Φ) := by
  rintro ⟨h, hA, hD, hO⟩
  obtain ⟨c, hc⟩ := (wholeAxioms_iff p.ξ_pos).1 h
  -- somebody who lives at the first of two situations only
  have h1 := (whole_death_iff hc).1 hD Bool true false (fun x => x = true) rfl
  have h0 := (whole_absent_iff hc).1 hA Bool false false (fun x => x = true) Bool.false_ne_true
    Bool.false_ne_true
  exact one_ne_zero (h1.symm.trans (((whole_own_iff hc).1 hO Bool true false _).trans h0))

end Births

end SafeAgents
