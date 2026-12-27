import Trial.Rules.AppraisalLaws

/-!
# Which way to look at the next move follows from which axiom

The readings of the robot's contribution to a harm differ in how they look at the next move: by the
mean over a prediction, by the worst, or by the best that the humans may do (`Appraisal.lean`). This
file says which axioms single out each of them. The numbers that are rated are damages, so "higher"
means worse.

**By sums**, for finitely many states:

* `adds_iff`: the rating of every sum is the sum of the ratings if and only if the appraisal is a
  mean under one law of the next state, for each state and action. So the robot has one belief.
* `subAdds_iff`: factors can be taken out, and the rating of a sum is at most the sum of the
  ratings, if and only if the appraisal is the greatest mean over some set of laws of the next
  state. `superAdds_iff`: "at least", and the least mean.

**By possibilities.** Let there be a rating for every list of what the humans may do (`Reading`).
Let it always lie between the least and the greatest of the means that they can bring about
(`Between`). In particular, if they can do only one thing, the rating is its mean.

* `worst_iff_fewer`: fewer possibilities are never rated higher (`FewerLower`) if and only if the
  reading is the worst case.
* `help_iff_more`: fewer possibilities are never rated lower (`FewerHigher`) if and only if it is
  the best case.
* `fewer_exclusion`: the two exclude each other as soon as two possibilities have different means.

So a robot that is never charged for leaving the humans more possibilities has to look at the best
case (`help_more_charge`), and a robot that is never charged for leaving them fewer possibilities
has to look at the worst case (`fewer_charge` in `AppraisalVersions.lean`). `promise_fewer`: with
fewer possibilities of the humans, the robot can promise more in the worst case, and less in the
best case.
-/

namespace SafeAgents.Constrained

open Responsibility (lmin lmin_le exists_lmin_eq le_lmin lmax lmax_le le_lmax exists_lmax_eq)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

namespace Appraisal

variable {D : Proposal n St Ar Ah Γ Θ}

section laws

variable [Fintype St] (O : Appraisal D)

omit [Fintype St] in
/-- At each state and action, an appraisal is a sound rating.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal
* `s`: the state (implicit)
* `hs`: the play is not over
* `a`: the action of the robot (implicit)
* `ha`: the action is on the menu

The result is `Rating.Sound`. -/
theorem sound {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ D.model.robotMenu s) : Rating.Sound (O.rate s a) :=
  ⟨fun _ _ h => O.mono hs ha fun s' _ => h s', fun f c => O.shift f c hs ha⟩

/-- A law on the next states, that is, on states of smaller rank.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[Fintype St]`: finitely many states
* `D`: the data of the rule
* `s`: the state
* `p`: the probability of each state

The result is a proposition. -/
def Down (D : Proposal n St Ar Ah Γ Θ) (s : St) (p : St → ℝ) : Prop :=
  IsLaw p ∧ ∀ s', D.model.rank s ≤ D.model.rank s' → p s' = 0

/-- The mean of a number that is 0 except at one state.

* `St`: the states (implicit)
* `[Fintype St]`: finitely many states
* `[DecidableEq St]`: it can be decided whether two states are the same
* `p`: the probability of each state
* `s'`: the state
* `c`: the value there

The result is an equation. -/
theorem meanBy_single [DecidableEq St] (p : St → ℝ) (s' : St) (c : ℝ) :
    Rating.meanBy p (fun t => if t = s' then c else 0) = p s' * c := by
  simp [Rating.meanBy]

/-- **The appraisals for which the rating of a sum is the sum of the ratings are the means under one
law** of the next state, for each state and action.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `[Fintype St]`: finitely many states
* `O`: the appraisal

The result is the equivalence. -/
theorem adds_iff : (∀ (f g : St → ℝ) (s : St), D.model.terminal s = false →
      ∀ a ∈ D.model.robotMenu s,
        O.rate s a (fun s' => f s' + g s') = O.rate s a f + O.rate s a g) ↔
    ∃ p : St → Ar → St → ℝ, ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
      Down D s (p s a) ∧ ∀ f, O.rate s a f = Rating.meanBy (p s a) f := by
  classical
  constructor
  · intro h
    have h1 : ∀ s a, ∃ p : St → ℝ, D.model.terminal s = false → a ∈ D.model.robotMenu s →
        Down D s p ∧ ∀ f, O.rate s a f = Rating.meanBy p f := fun s a => by
      by_cases hs : D.model.terminal s = false ∧ a ∈ D.model.robotMenu s
      · obtain ⟨p, hp, e⟩ := (Rating.adds_iff (O.sound hs.1 hs.2)).1
          fun f g => h f g s hs.1 a hs.2
        refine ⟨p, fun _ _ => ⟨⟨hp, fun s' h' => ?_⟩, e⟩⟩
        have e1 := O.reads (f := fun t => if t = s' then 1 else 0) (g := fun _ => 0) hs.1 hs.2
          fun t ht => ite_eq_right fun (h : t = s') => absurd ht (not_lt.2 (h ▸ h'))
        rw [e, e, meanBy_single] at e1
        simpa [Rating.meanBy] using e1
      · exact ⟨fun _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ hs⟩
    choose p hp using h1
    exact ⟨p, fun s hs a ha => hp s a hs ha⟩
  · rintro ⟨p, hp⟩ f g s hs a ha
    exact (Rating.adds_iff (O.sound hs ha)).2 ⟨p s a, (hp s hs a ha).1.1, (hp s hs a ha).2⟩ f g

/-- **The appraisals by the worst of several laws**: factors can be taken out, and the rating of a
sum is at most the sum of the ratings.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `[Fintype St]`: finitely many states
* `O`: the appraisal

The result is the equivalence. -/
theorem subAdds_iff : (O.Scales ∧ O.SubAdds) ↔
    ∃ P : St → Ar → Set (St → ℝ), ∀ s, D.model.terminal s = false →
      ∀ a ∈ D.model.robotMenu s, (∀ p ∈ P s a, Down D s p) ∧
        ∀ f, IsGreatest ((fun p => Rating.meanBy p f) '' P s a) (O.rate s a f) := by
  classical
  constructor
  · rintro ⟨hS, hA⟩
    have h1 : ∀ s a, ∃ P : Set (St → ℝ), D.model.terminal s = false →
        a ∈ D.model.robotMenu s → (∀ p ∈ P, Down D s p) ∧
          ∀ f, IsGreatest ((fun p => Rating.meanBy p f) '' P) (O.rate s a f) := fun s a => by
      by_cases hs : D.model.terminal s = false ∧ a ∈ D.model.robotMenu s
      · obtain ⟨P, hP, e⟩ := (Rating.subAdds_iff (O.sound hs.1 hs.2)).1
          ⟨fun b f => hS b f s hs.1 a hs.2, fun f g => hA f g s hs.1 a hs.2⟩
        refine ⟨P, fun _ _ => ⟨fun p hp => ⟨hP p hp, fun s' h' => ?_⟩, e⟩⟩
        have e1 := O.reads (f := fun t => if t = s' then 1 else 0) (g := fun _ => 0) hs.1 hs.2
          fun t ht => ite_eq_right fun (h : t = s') => absurd ht (not_lt.2 (h ▸ h'))
        obtain ⟨q, -, e2⟩ := (e fun _ => 0).1
        have h3 : Rating.meanBy p (fun t => if t = s' then 1 else 0) ≤ O.rate s a _ :=
          (e _).2 ⟨p, hp, rfl⟩
        rw [e1, ← e2, meanBy_single, mul_one] at h3
        exact le_antisymm (by simpa [Rating.meanBy] using h3) ((hP p hp).1 s')
      · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ hs⟩
    choose P hP using h1
    exact ⟨P, fun s hs a ha => hP s a hs ha⟩
  · rintro ⟨P, hP⟩
    have h1 := fun s hs a ha => (Rating.subAdds_iff (O.sound (s := s) hs (a := a) ha)).2
      ⟨P s a, fun p hp => ((hP s hs a ha).1 p hp).1, (hP s hs a ha).2⟩
    exact ⟨fun b f s hs a ha => (h1 s hs a ha).1 b f, fun f g s hs a ha => (h1 s hs a ha).2 f g⟩

/-- **The appraisals by the best of several laws**: factors can be taken out, and the rating of a
sum is at least the sum of the ratings.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `[Fintype St]`: finitely many states
* `O`: the appraisal

The result is the equivalence. -/
theorem superAdds_iff : (O.Scales ∧ O.SuperAdds) ↔
    ∃ P : St → Ar → Set (St → ℝ), ∀ s, D.model.terminal s = false →
      ∀ a ∈ D.model.robotMenu s, (∀ p ∈ P s a, Down D s p) ∧
        ∀ f, IsLeast ((fun p => Rating.meanBy p f) '' P s a) (O.rate s a f) := by
  classical
  constructor
  · rintro ⟨hS, hA⟩
    have h1 : ∀ s a, ∃ P : Set (St → ℝ), D.model.terminal s = false →
        a ∈ D.model.robotMenu s → (∀ p ∈ P, Down D s p) ∧
          ∀ f, IsLeast ((fun p => Rating.meanBy p f) '' P) (O.rate s a f) := fun s a => by
      by_cases hs : D.model.terminal s = false ∧ a ∈ D.model.robotMenu s
      · obtain ⟨P, hP, e⟩ := (Rating.superAdds_iff (O.sound hs.1 hs.2)).1
          ⟨fun b f => hS b f s hs.1 a hs.2, fun f g => hA f g s hs.1 a hs.2⟩
        refine ⟨P, fun _ _ => ⟨fun p hp => ⟨hP p hp, fun s' h' => ?_⟩, e⟩⟩
        have e1 := O.reads (f := fun t => if t = s' then -1 else 0) (g := fun _ => 0) hs.1 hs.2
          fun t ht => ite_eq_right fun (h : t = s') => absurd ht (not_lt.2 (h ▸ h'))
        obtain ⟨q, -, e2⟩ := (e fun _ => 0).1
        have h3 : O.rate s a _ ≤ Rating.meanBy p (fun t => if t = s' then -1 else 0) :=
          (e _).2 ⟨p, hp, rfl⟩
        rw [e1, ← e2, meanBy_single] at h3
        have h4 : 0 ≤ p s' * -1 := by simpa [Rating.meanBy] using h3
        exact le_antisymm (by linarith) ((hP p hp).1 s')
      · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ hs⟩
    choose P hP using h1
    exact ⟨P, fun s hs a ha => hP s a hs ha⟩
  · rintro ⟨P, hP⟩
    have h1 := fun s hs a ha => (Rating.superAdds_iff (O.sound (s := s) hs (a := a) ha)).2
      ⟨P s a, fun p hp => ((hP s hs a ha).1 p hp).1, (hP s hs a ha).2⟩
    exact ⟨fun b f s hs a ha => (h1 s hs a ha).1 b f, fun f g s hs a ha => (h1 s hs a ha).2 f g⟩

end laws

/-! ### What the humans may do -/

/-- A rating for every list of what the humans may do, every state, every action and every number at
the next state.

* `St`, `Ar`, `Ah`: the states, the robot's actions, the humans' actions

The result is a type. -/
abbrev Reading (St Ar Ah : Type) := (St → List (List Ah)) → St → Ar → (St → ℝ) → ℝ

section readings

variable (D) (R : Reading St Ar Ah)

/-- The rating lies between the least and the greatest mean that the humans can bring about.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule
* `R`: the reading

The result is a proposition. -/
def Between : Prop :=
  ∀ could, D.May could → ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
    ∀ (f : St → ℝ) (c : ℝ),
      ((∀ as ∈ could s, (D.model.trans s a as).expect f ≤ c) → R could s a f ≤ c) ∧
        ((∀ as ∈ could s, c ≤ (D.model.trans s a as).expect f) → c ≤ R could s a f)

/-- **Fewer possibilities of the humans are never rated higher**, so they never cost the robot more.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule
* `R`: the reading

The result is a proposition. -/
def FewerLower : Prop :=
  ∀ could could', D.May could → D.May could' → ∀ s, D.model.terminal s = false →
    ∀ a ∈ D.model.robotMenu s, could s ⊆ could' s → ∀ f, R could s a f ≤ R could' s a f

/-- **Fewer possibilities of the humans are never rated lower**, so more possibilities never cost
the robot more.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule
* `R`: the reading

The result is a proposition. -/
def FewerHigher : Prop :=
  ∀ could could', D.May could → D.May could' → ∀ s, D.model.terminal s = false →
    ∀ a ∈ D.model.robotMenu s, could s ⊆ could' s → ∀ f, R could' s a f ≤ R could s a f

end readings

variable {R : Reading St Ar Ah} {could : St → List (List Ah)}

/-- At one state the list can be cut down to one of its entries.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state (implicit)
* `[DecidableEq St]`: it can be decided whether two states are the same
* `hC`: the laws of this list (`Proposal.May`)
* `s`: the state (implicit)
* `as`: a possible joint action of the humans (implicit)
* `has`: it is on the list

The result is that the new list obeys the laws. -/
theorem may_one [DecidableEq St] (hC : D.May could) {s : St} {as : List Ah}
    (has : as ∈ could s) : D.May (Function.update could s [as]) where
  ne_nil := fun t ht => by
    by_cases h : t = s
    · subst h
      rw [Function.update_self]
      exact List.cons_ne_nil _ _
    · rw [Function.update_of_ne h]
      exact hC.ne_nil t ht
  joint := fun t ht bs hbs => by
    by_cases h : t = s
    · subst h
      rw [Function.update_self] at hbs
      obtain rfl := List.mem_singleton.1 hbs
      exact hC.joint t ht bs has
    · rw [Function.update_of_ne h] at hbs
      exact hC.joint t ht bs hbs

/-- If the humans can do only one thing, the rating is its mean.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `R`: the reading (implicit)
* `could`: what the humans may do at each state (implicit)
* `h`: the rating lies between the least and the greatest mean
* `hC`: the laws of this list (`Proposal.May`)
* `s`: the state (implicit)
* `hs`: the play is not over
* `a`: the action of the robot (implicit)
* `ha`: the action is on the menu
* `as`: a possible joint action of the humans (implicit)
* `e`: the humans can do only one thing
* `f`: the number at the next state

The result is an equation. -/
theorem Between.one (h : Between D R) (hC : D.May could) {s : St}
    (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s) {as : List Ah}
    (e : could s = [as]) (f : St → ℝ) : R could s a f = (D.model.trans s a as).expect f := by
  have h1 := h could hC s hs a ha f ((D.model.trans s a as).expect f)
  rw [e] at h1
  exact le_antisymm (h1.1 fun bs hbs => by rw [List.mem_singleton.1 hbs])
    (h1.2 fun bs hbs => by rw [List.mem_singleton.1 hbs])

/-- **What singles out the worst case**: the rating lies between the least and the greatest mean,
and fewer possibilities are never rated higher.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `R`: the reading (implicit)

The result is the equivalence. -/
theorem worst_iff_fewer : (Between D R ∧ FewerLower D R) ↔
    ∀ could, D.May could → ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
      ∀ f, R could s a f = D.afterWorst could f s a := by
  classical
  constructor
  · rintro ⟨h2, h3⟩ could hC s hs a ha f
    refine le_antisymm ((h2 could hC s hs a ha f _).1 fun as has =>
      le_lmax (fun as => (D.model.trans s a as).expect f) has) ?_
    obtain ⟨as, has, e⟩ := exists_lmax_eq
      (f := fun as => (D.model.trans s a as).expect f) (hC.ne_nil s hs)
    have hC' := may_one hC has
    have e' : Function.update could s [as] s = [as] := Function.update_self _ _ _
    have h4 := h3 _ could hC' hC s hs a ha (by
      rw [e']
      exact List.cons_subset.2 ⟨has, List.nil_subset _⟩) f
    rw [h2.one hC' hs ha e' f] at h4
    exact (show D.afterWorst could f s a = _ from e).trans_le h4
  · intro h
    refine ⟨fun could hC s hs a ha f c => ⟨fun hc => ?_, fun hc => ?_⟩,
      fun could could' hC hC' s hs a ha hsub f => ?_⟩
    · rw [h could hC s hs a ha]
      exact lmax_le _ (hC.ne_nil s hs) hc
    · rw [h could hC s hs a ha]
      obtain ⟨as, has⟩ := List.exists_mem_of_ne_nil _ (hC.ne_nil s hs)
      exact (hc as has).trans (le_lmax (fun as => (D.model.trans s a as).expect f) has)
    · rw [h could hC s hs a ha, h could' hC' s hs a ha]
      exact lmax_le _ (hC.ne_nil s hs) fun as has =>
        le_lmax (fun as => (D.model.trans s a as).expect f) (hsub has)

/-- **What singles out the best case**: the rating lies between the least and the greatest mean, and
fewer possibilities are never rated lower.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `R`: the reading (implicit)

The result is the equivalence. -/
theorem help_iff_more : (Between D R ∧ FewerHigher D R) ↔
    ∀ could, D.May could → ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
      ∀ f, R could s a f = D.afterHelp could f s a := by
  classical
  constructor
  · rintro ⟨h2, h3⟩ could hC s hs a ha f
    refine le_antisymm ?_ ((h2 could hC s hs a ha f _).2 fun as has =>
      lmin_le (fun as => (D.model.trans s a as).expect f) has)
    obtain ⟨as, has, e⟩ := exists_lmin_eq
      (f := fun as => (D.model.trans s a as).expect f) (hC.ne_nil s hs)
    have hC' := may_one hC has
    have e' : Function.update could s [as] s = [as] := Function.update_self _ _ _
    have h4 := h3 _ could hC' hC s hs a ha (by
      rw [e']
      exact List.cons_subset.2 ⟨has, List.nil_subset _⟩) f
    rw [h2.one hC' hs ha e' f] at h4
    exact h4.trans_eq (show D.afterHelp could f s a = _ from e).symm
  · intro h
    refine ⟨fun could hC s hs a ha f c => ⟨fun hc => ?_, fun hc => ?_⟩,
      fun could could' hC hC' s hs a ha hsub f => ?_⟩
    · rw [h could hC s hs a ha]
      obtain ⟨as, has⟩ := List.exists_mem_of_ne_nil _ (hC.ne_nil s hs)
      exact (lmin_le (fun as => (D.model.trans s a as).expect f) has).trans (hc as has)
    · rw [h could hC s hs a ha]
      exact le_lmin _ (hC.ne_nil s hs) hc
    · rw [h could hC s hs a ha, h could' hC' s hs a ha]
      exact le_lmin _ (hC.ne_nil s hs) fun as has =>
        lmin_le (fun as => (D.model.trans s a as).expect f) (hsub has)

/-- **The two axioms on possibilities exclude each other** as soon as two possibilities have
different means.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `R`: the reading (implicit)
* `could`: what the humans may do at each state (implicit)
* `h1`: the rating lies between the least and the greatest mean
* `h2`: fewer possibilities are never rated higher
* `h3`: fewer possibilities are never rated lower
* `hC`: the laws of this list (`Proposal.May`)
* `s`: the state (implicit)
* `hs`: the play is not over
* `a`: the action of the robot (implicit)
* `ha`: the action is on the menu
* `as`: a possible joint action of the humans (implicit)
* `bs`: another possible joint action of the humans (implicit)
* `has`: it is on the list
* `hbs`: it is on the list
* `f`: the number at the next state

The result is that any two possibilities have the same mean. -/
theorem fewer_exclusion (h1 : Between D R) (h2 : FewerLower D R) (h3 : FewerHigher D R)
    (hC : D.May could) {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ D.model.robotMenu s) {as bs : List Ah} (has : as ∈ could s) (hbs : bs ∈ could s)
    (f : St → ℝ) : (D.model.trans s a as).expect f = (D.model.trans s a bs).expect f := by
  classical
  have key : ∀ {as}, as ∈ could s → (D.model.trans s a as).expect f = R could s a f :=
    fun {as} has => by
      have hC' := may_one hC has
      have e' : Function.update could s [as] s = [as] := Function.update_self _ _ _
      have hsub : Function.update could s [as] s ⊆ could s := by
        rw [e']
        exact List.cons_subset.2 ⟨has, List.nil_subset _⟩
      rw [← h1.one hC' hs ha e' f]
      exact le_antisymm (h2 _ could hC' hC s hs a ha hsub f) (h3 _ could hC' hC s hs a ha hsub f)
  rw [key has, key hbs]

/-! ### What follows for the charges and for the promises -/

/-- In the best case an action that leaves the humans more possibilities is charged at most as much,
for every list of damages.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state (implicit)
* `hD`: the laws of the data
* `hC`: the laws of this list (`Proposal.May`)
* `s`: the state (implicit)
* `hs`: the play is not over
* `a`: the action of the robot (implicit)
* `b`: another action of the robot (implicit)
* `h`: whatever the humans can bring about after `a`, they can bring about after `b`
* `l`: the damages with their strengths

The result is the inequality. -/
theorem help_more_charge (hD : D.Ok) (hC : D.May could) {s : St}
    (hs : D.model.terminal s = false) {a b : Ar}
    (h : ∀ as ∈ could s, ∃ as' ∈ could s, ∀ f : St → ℝ,
      (D.model.trans s a as).expect f = (D.model.trans s b as').expect f) (l : Damages St) :
    (help hD hC).charge l s b ≤ (help hD hC).charge l s a := by
  refine List.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) x.1.2
  refine le_lmin _ (hC.ne_nil s hs) fun as has => ?_
  obtain ⟨as', has', e⟩ := h as has
  rw [e]
  exact lmin_le (fun as => (D.model.trans s b as).expect _) has'

/-- If one appraisal never rates higher than another one, its least ratings are not higher.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `O'`: another appraisal (implicit)
* `h`: the first one never rates higher than the second one
* `hD`: the laws of the data
* `g`: the damage of each end state
* `s`: the state

The result is the inequality. -/
theorem least_mono_rate {O O' : Appraisal D} (h : ∀ s, D.model.terminal s = false →
    ∀ a ∈ D.model.robotMenu s, ∀ f, O.rate s a f ≤ O'.rate s a f) (hD : D.Ok) (g : St → ℝ)
    (s : St) : O.least g s ≤ O'.least g s := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true => rw [least_end g hs, least_end g hs]
    | false =>
      rw [least_step g hs, least_step g hs]
      refine le_lmin _ (hD.wf.form.robotMenu_ok s hs).1 fun a ha => ?_
      exact (lmin_le (fun a => O.rate s a (O.least g)) ha).trans ((h s hs a ha _).trans
        (O'.mono hs ha fun s' hs' => ih _ hs' s' rfl))

/-- **What the robot can promise if the humans have fewer possibilities**: more in the worst case,
and less in the best case.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `hD`: the laws of the data
* `could`: what the humans may do at each state (implicit)
* `could'`: what the humans may do at each state in a second case (implicit)
* `hC`: the laws of this list (`Proposal.May`)
* `hC'`: the laws of the second list
* `hsub`: the first list has only possibilities of the second one
* `g`: the damage of each end state
* `s`: the state

The result is the two inequalities. -/
theorem promise_fewer (hD : D.Ok) {could could' : St → List (List Ah)} (hC : D.May could)
    (hC' : D.May could') (hsub : ∀ s, D.model.terminal s = false → could s ⊆ could' s)
    (g : St → ℝ) (s : St) : (worst hD hC).least g s ≤ (worst hD hC').least g s ∧
      (help hD hC').least g s ≤ (help hD hC).least g s :=
  ⟨least_mono_rate (fun s hs _ _ f => lmax_le _ (hC.ne_nil s hs) fun _ has =>
      le_lmax (fun as => (D.model.trans s _ as).expect f) (hsub s hs has)) hD g s,
    least_mono_rate (fun s hs _ _ f => le_lmin _ (hC.ne_nil s hs) fun _ has =>
      lmin_le (fun as => (D.model.trans s _ as).expect f) (hsub s hs has)) hD g s⟩

end Appraisal

end SafeAgents.Constrained
