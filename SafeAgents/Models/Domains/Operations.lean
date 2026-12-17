import SafeAgents.Models.Round

/-!
# The operations on models that the axioms speak about

Adding a goal or a human, delays and products on the Round domain as a type, and the synchronous
product along a matching of the movers on the general layer, each with the statement that it does
not lead out of the domain where that is proved (plan decision 16 (b)). No metric and no axiom is
here; the closure statements not yet proved are trial statements.

Moved from `Trial/Power/Operations.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with names,
statements, proofs and documentation comments unchanged. Specification: `notes/model-design.md`,
Section 8.4, and `notes/power-axiomatics.md`, Section 6.4.
-/

namespace SafeAgents

namespace FinDist

variable {α β K : Type}

/-- **The product of two weighted lists**: the law of a pair of independent draws, `d ⊗ e`, the pair
`(a, b)` with the weight `d(a) e(b)`.

* `α`, `β`, `K`: the two types of points and the scalars
* `[Mul K]`: the products of weights
* `d`, `e`: the two laws

The result is a weighted list of pairs. -/
def prod [Mul K] (d : FinDist K α) (e : FinDist K β) : FinDist K (α × β) :=
  d.bind fun a => e.map fun b => (a, b)

/-- A pair that a product charges is charged in both components.

* `α`, `β`, `K`: the two types of points and the scalars
* `[MulZeroClass K]`: products with 0
* `d`, `e`: the two laws
* `p`: a pair
* `h`: the hypothesis that `d.prod e` charges `p`

The result is that `d` charges `p.1` and `e` charges `p.2`. -/
theorem Charges.of_prod [MulZeroClass K] {d : FinDist K α} {e : FinDist K β} {p : α × β}
    (h : (d.prod e).Charges p) : d.Charges p.1 ∧ e.Charges p.2 := by
  obtain ⟨a, ha, hab⟩ := Charges.of_bind h
  obtain ⟨b, hb, rfl⟩ := charges_map_iff.1 hab
  exact ⟨ha, hb⟩

/-- The image of a list with non-negative weights has non-negative weights.

* `α`, `β`, `K`: the two types of points and the scalars
* `[Zero K]`, `[LE K]`: the order in which non-negativity is stated
* `d`: the law
* `hd`: the hypothesis that `d` has non-negative weights
* `g`: the map

The result is `(d.map g).NonNeg`. -/
theorem NonNeg.map [Zero K] [LE K] {d : FinDist K α} (hd : d.NonNeg) (g : α → β) :
    (d.map g).NonNeg := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_entries_map.1 hq
  exact hd p hp

/-- The product of two lists with non-negative weights has non-negative weights.

* `α`, `β`, `K`: the two types of points and the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `d`, `e`: the two laws
* `hd`, `he`: the hypotheses that they have non-negative weights

The result is `(d.prod e).NonNeg`. -/
theorem NonNeg.prod [Semiring K] [PartialOrder K] [IsOrderedRing K] {d : FinDist K α}
    {e : FinDist K β} (hd : d.NonNeg) (he : e.NonNeg) : (d.prod e).NonNeg := by
  intro q hq
  obtain ⟨p, hp, r, hr, rfl⟩ := mem_entries_bind.1 hq
  obtain ⟨t, ht, rfl⟩ := mem_entries_map.1 hr
  exact mul_nonneg (hd p hp) (he t ht)

/-- The product of two probabilities is a probability.

* `α`, `β`, `K`: the two types of points and the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `d`, `e`: the two laws
* `hd`, `he`: the hypotheses that they are probabilities

The result is `(d.prod e).IsProb`. -/
theorem IsProb.prod [Semiring K] [PartialOrder K] [IsOrderedRing K] {d : FinDist K α}
    {e : FinDist K β} (hd : d.IsProb) (he : e.IsProb) : (d.prod e).IsProb :=
  hd.bind fun _ _ _ => he.map _

end FinDist

namespace RoundForm

variable {n : ℕ} {St Ar Ah K : Type}

/-- **A time horizon** of the form `F`: `T s` is the number of steps that remain at `s`.  A state
is terminal exactly where `T` is 0, and every charged transition from a state that is not
terminal, at actions of the menus, lowers `T` by exactly one; so all plays of a well-formed form
from a state have the same length.  A horizon is a special rank: the rank of a form only
witnesses that the form is acyclic.  Not every form has a horizon.

* `n`, `St`, `Ar`, `Ah`, `K`: the number of humans, the states, the robot's and the humans'
  actions, and the scalars
* `[Zero K]`: the 0 that "charged" refers to
* `F`: the form
* `T`: the number of steps that remain at each state

The result is a proposition, the conjunction of the fields. -/
structure HasHorizon [Zero K] (F : RoundForm n St Ar Ah K) (T : St → ℕ) : Prop where
  /-- a state is terminal exactly where no step remains -/
  terminal_iff : ∀ s, F.terminal s = true ↔ T s = 0
  /-- every transition takes exactly one step -/
  step : ∀ s, F.terminal s = false → ∀ ar ∈ F.robotMenu s, ∀ as, F.JointAction s as →
    ∀ s', (F.trans s ar as).Charges s' → T s' + 1 = T s

end RoundForm

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

/-! ### Adding a goal ((I4)) -/

/-- **Adding a goal** for the human `h`: the new label is `none`, with the target `t`; `σ` is
the joint law of the humans while `h` has the new goal; the old labels are `some g`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `M`: the model
* `h`: the human who gets the new goal
* `t`: the target of the new goal
* `σ`: the joint law of the humans, per state, while `h` has the new goal

The result is a model with the goal labels `Option Γ`. -/
def addGoal (M : RoundModel n St Ar Ah Γ K) (h : Fin n) (t : St → Bool)
    (σ : St → FinDist K (List Ah)) : RoundModel n St Ar Ah (Option Γ) K where
  toRoundForm := M.toRoundForm
  goals := fun i => (M.goals i).map some ++ if i = h then [none] else []
  target := fun g s =>
    match g with
    | some g => M.target g s
    | none => t s
  cond := fun i g s =>
    match g with
    | some g => M.cond i g s
    | none => σ s
  joint := M.joint
  weight := M.weight

/-- Adding a goal keeps the laws of the model if the new joint law is a joint law.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `M`: the model
* `hM`: the laws of `M`
* `h`: the human who gets the new goal
* `t`: the target of the new goal
* `σ`: the joint law of the humans for the new goal
* `hσ`: the hypothesis that `σ` is a joint law of the form

The result is `(M.addGoal h t σ).WF`. -/
theorem addGoal_wf [Semiring K] [PartialOrder K] (M : RoundModel n St Ar Ah Γ K) (hM : M.WF)
    (h : Fin n) (t : St → Bool) {σ : St → FinDist K (List Ah)}
    (hσ : M.toRoundForm.IsJoint σ) : (M.addGoal h t σ).WF := by
  refine ⟨hM.form, fun i => ?_, fun i g hg => ?_, hM.joint_joint, fun i s => ?_⟩
  · have h1 : ((M.goals i).map some).Nodup :=
      (hM.goals_nodup i).map (Option.some_injective _)
    by_cases hi : i = h
    · subst hi
      simp [addGoal, List.nodup_append, h1]
    · simp [addGoal, hi, h1]
  · simp only [addGoal, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨g', hg', rfl⟩ | hg
    · exact hM.cond_joint i g' hg'
    · by_cases hi : i = h
      · simp only [hi, ↓reduceIte, List.mem_singleton] at hg
        subst hg
        exact hσ
      · simp [hi] at hg
  · obtain ⟨g, hg, hgs⟩ := hM.coverage i s
    exact ⟨some g, by simp [addGoal, hg], hgs⟩

/-! ### Adding a human ((P4)) -/

/-- **Adding a human** whose actions the transition kernel does not read (a bystander): the new
human is the last one, with the menu `menu` and the goal labels `goals'` with the targets
`target'`.  The labels of the old humans are `Sum.inl g`.  `cond'` and `joint'` are the joint
laws of the `n + 1` humans, given anew: a believed behaviour is a law of the whole joint
action.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `Γ'`: the goal labels of the new human
* `M`: the model
* `menu`: the new human's menu at each state
* `goals'`: the new human's goal labels
* `target'`: the set of states of each new goal label
* `cond'`: the joint law of the `n + 1` humans while a human has a goal (old or new label)
* `joint'`: the joint law of the `n + 1` humans when no goal is conditioned on

The result is a model with `n + 1` humans and goal labels `Γ ⊕ Γ'`. -/
def addHuman {Γ' : Type} (M : RoundModel n St Ar Ah Γ K) (menu : St → List Ah)
    (goals' : List Γ') (target' : Γ' → St → Bool)
    (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist K (List Ah))
    (joint' : St → FinDist K (List Ah)) : RoundModel (n + 1) St Ar Ah (Γ ⊕ Γ') K where
  terminal := M.terminal
  robotMenu := M.robotMenu
  humanMenu := fun h s => if hh : h.val < n then M.humanMenu ⟨h.val, hh⟩ s else menu s
  trans := fun s ar as => M.trans s ar (as.take n)
  rank := M.rank
  goals := fun h =>
    if hh : h.val < n then (M.goals ⟨h.val, hh⟩).map Sum.inl else goals'.map Sum.inr
  target := fun g s =>
    match g with
    | .inl g => M.target g s
    | .inr g => target' g s
  cond := cond'
  joint := joint'
  weight := M.weight

/-- **The step law reads the actions of the old humans only**: under a joint law `ν'` of the
`n + 1` humans whose law of the actions of the first `n` humans is `ν`, the step law of the model
with the added human is the step law of the old model under `ν`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `Γ'`: the goal labels of the new human
* `[Semiring K]`: the arithmetic of the weights
* `M`, `menu`, `goals'`, `target'`, `cond'`, `joint'`: the data of `addHuman`
* `πr`: the robot's policy
* `ν'`: the joint law of the `n + 1` humans
* `ν`: the joint law of the first `n` humans
* `s`: the state
* `hν`: the hypothesis that the image of `ν' s` under keeping the first `n` actions is `ν s`

The result is the equality of the two step laws, up to denotation. -/
theorem addHuman_stepLaw {Γ' : Type} [Semiring K] (M : RoundModel n St Ar Ah Γ K)
    (menu : St → List Ah) (goals' : List Γ') (target' : Γ' → St → Bool)
    (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist K (List Ah))
    (joint' : St → FinDist K (List Ah)) (πr : St → FinDist K Ar)
    (ν' ν : St → FinDist K (List Ah)) (s : St)
    (hν : ((ν' s).map (List.take n)).toFinsupp = (ν s).toFinsupp) :
    ((M.addHuman menu goals' target' cond' joint').stepLaw πr ν' s).toFinsupp
      = (M.stepLaw πr ν s).toFinsupp := by
  show ((πr s).bind fun ar => (ν' s).bind fun as => M.trans s ar (as.take n)).toFinsupp
    = ((πr s).bind fun ar => (ν s).bind fun as => M.trans s ar as).toFinsupp
  refine FinDist.toFinsupp_bind_congr _ fun ar _ => ?_
  rw [FinDist.toFinsupp_bind, FinDist.toFinsupp_bind, ← hν, FinDist.toFinsupp_map,
    Meas.bind_eq_expect, Meas.bind_eq_expect, Meas.expect_map]

/-- adding a human does not lead out of the Round domain, if the new laws are joint laws of the
form with the added human.

Status: proved (step X3 of `notes/phase-a-ptl-findings.md`, Section 7; moved from
`Trial/Power/Operations.lean`): the first `n` actions of a joint action of the new form are a joint
action of `M`, at which the transition kernel of `M` is read.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars
* `Γ'`: the goal labels of the new human
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `M`: the model of the Round domain with `n` humans
* `hM`: the laws of `M` (`M.WF`)
* `menu`: the new human's menu at each state
* `goals'`: the new human's goal labels
* `target'`: the set of states of each new goal label
* `cond'`: the joint law of the `n + 1` humans' actions while a human has a goal (old or new)
* `joint'`: the joint law of the `n + 1` humans' actions when no goal is conditioned on
* `hmenu`: at every state that is not terminal the new menu is not empty and has no repetitions
* `hgoals`: the new goal labels have no repetitions
* `hcond`: every `cond' h g`, for a goal `g` of `h` in the new model, is a joint law of its form
  (`IsJoint`: a probability on joint actions at every state that is not terminal)
* `hjoint`: `joint'` is a joint law of the new form
* `hcov`: coverage for the new human: every state lies in one of its goals

The result is `(M.addHuman menu goals' target' cond' joint').WF`. -/
theorem addHuman_wf {Γ' : Type} [Semiring K] [PartialOrder K] (M : RoundModel n St Ar Ah Γ K)
    (hM : M.WF) {menu : St → List Ah} {goals' : List Γ'} {target' : Γ' → St → Bool}
    {cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist K (List Ah)}
    {joint' : St → FinDist K (List Ah)}
    (hmenu : ∀ s, M.terminal s = false → menu s ≠ [] ∧ (menu s).Nodup)
    (hgoals : goals'.Nodup)
    (hcond : ∀ h, ∀ g ∈ (M.addHuman menu goals' target' cond' joint').goals h,
      (M.addHuman menu goals' target' cond' joint').toRoundForm.IsJoint (cond' h g))
    (hjoint : (M.addHuman menu goals' target' cond' joint').toRoundForm.IsJoint joint')
    (hcov : ∀ s, ∃ g ∈ goals', target' g s = true) :
    (M.addHuman menu goals' target' cond' joint').WF := by
  -- a joint action of the new form gives one of the old form: the first `n` actions
  have hja : ∀ s as, (M.addHuman menu goals' target' cond' joint').toRoundForm.JointAction s as →
      M.toRoundForm.JointAction s (as.take n) := by
    rintro s as ⟨hl, -, hok⟩
    refine ⟨by simp [hl], by simp [hl], fun h a ha => ?_⟩
    rw [List.getElem?_take_of_lt h.isLt] at ha
    simpa [addHuman, h.isLt] using hok h.castSucc a ha
  refine ⟨⟨hM.form.robotMenu_ok, fun s hs h => ?_, fun s hs ar har as has => ?_,
    fun s hs ar har as has => ?_⟩, fun h => ?_, hcond, hjoint, fun h s => ?_⟩
  · by_cases hh : h.val < n
    · simpa [addHuman, hh] using hM.form.humanMenu_ok s hs ⟨h.val, hh⟩
    · simpa [addHuman, hh] using hmenu s hs
  · exact hM.form.trans_prob s hs ar har _ (hja s as has)
  · exact hM.form.rank_lt s hs ar har _ (hja s as has)
  · by_cases hh : h.val < n
    · simpa [addHuman, hh] using (hM.goals_nodup ⟨h.val, hh⟩).map Sum.inl_injective
    · simpa [addHuman, hh] using hgoals.map Sum.inr_injective
  · by_cases hh : h.val < n
    · obtain ⟨g, hg, hgs⟩ := hM.coverage ⟨h.val, hh⟩ s
      exact ⟨Sum.inl g, by simp [addHuman, hh, hg], hgs⟩
    · obtain ⟨g, hg, hgs⟩ := hcov s
      exact ⟨Sum.inr g, by simp [addHuman, hh, hg], hgs⟩

/-! ### A delay: a deterministic step before a state ((I6), (P5), (T7), (L4)) -/

/-- **A delay before the state `s₀`**: a new state `none`, which is not terminal, lies in no
goal, and leads to `s₀` for sure, whatever the players do; `ar` and `ah` are the single actions
at the new state, and every joint law there is the point mass on the joint action in which each
human plays `ah`.  The new state gets the weight 1, as under the counting measure (the
specification does not say).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[One K]`: the weight 1
* `M`: the model
* `s₀`: the state before which the delay is put
* `ar`: the robot's single action at the new state
* `ah`: each human's single action at the new state

The result is a model on the states `Option St` (`none` the new state). -/
def delay [One K] (M : RoundModel n St Ar Ah Γ K) (s₀ : St) (ar : Ar) (ah : Ah) :
    RoundModel n (Option St) Ar Ah Γ K where
  terminal := fun
    | none => false
    | some s => M.terminal s
  robotMenu := fun
    | none => [ar]
    | some s => M.robotMenu s
  humanMenu := fun h => fun
    | none => [ah]
    | some s => M.humanMenu h s
  trans := fun x a as =>
    match x with
    | none => FinDist.pure (some s₀)
    | some s => (M.trans s a as).map some
  rank := fun
    | none => M.rank s₀ + 1
    | some s => M.rank s
  goals := M.goals
  target := fun g => fun
    | none => false
    | some s => M.target g s
  cond := fun h g => fun
    | none => FinDist.pure (List.replicate n ah)
    | some s => M.cond h g s
  joint := fun
    | none => FinDist.pure (List.replicate n ah)
    | some s => M.joint s
  weight := ⟨(none, 1) :: (M.weight.map some).entries⟩

/-- The robot's policy on the model with a delay: the point mass on `ar` at the new state, `πr`
elsewhere.

* `St`, `Ar`, `K`: the states, the robot's actions and the scalars
* `[One K]`: the weight 1 of the point mass
* `πr`: the robot's policy on the old states
* `ar`: the robot's action at the new state

The result is a policy on `Option St`. -/
def delayPolicy [One K] (πr : St → FinDist K Ar) (ar : Ar) : Option St → FinDist K Ar
  | none => FinDist.pure ar
  | some s => πr s

/-- A delay keeps the laws of the form.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `M`: the model
* `hM`: the laws of `M`
* `s₀`: the state before which the delay is put
* `ar`, `ah`: the single actions at the new state

The result is `(M.delay s₀ ar ah).toRoundForm.WF`. -/
theorem delay_form_wf [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (M : RoundModel n St Ar Ah Γ K) (hM : M.WF) (s₀ : St) (ar : Ar) (ah : Ah) :
    (M.delay s₀ ar ah).toRoundForm.WF := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (_ | s) hs
    · exact ⟨by simp [delay], by simp [delay]⟩
    · exact hM.form.robotMenu_ok s hs
  · rintro (_ | s) hs h
    · exact ⟨by simp [delay], by simp [delay]⟩
    · exact hM.form.humanMenu_ok s hs h
  · rintro (_ | s) hs a ha as has
    · exact FinDist.isProb_pure _
    · exact (hM.form.trans_prob s hs a ha as has).map _
  · rintro (_ | s) hs a ha as has s' hs'
    · have h' := FinDist.Charges.of_pure hs'
      subst h'
      simp [delay]
    · obtain ⟨s'', h'', rfl⟩ := FinDist.charges_map_iff.1 hs'
      exact hM.form.rank_lt s hs a ha as has s'' h''

/-- **A delay leads out of the Round domain**: the new state lies in no goal, against coverage
(G1), as soon as there is a human.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of the laws
* `M`: the model
* `s₀`: the state before which the delay is put
* `ar`, `ah`: the single actions at the new state
* `hn`: the hypothesis `0 < n`

The result is `¬ (M.delay s₀ ar ah).WF`. -/
theorem delay_not_wf [Semiring K] [PartialOrder K] (M : RoundModel n St Ar Ah Γ K) (s₀ : St)
    (ar : Ar) (ah : Ah) (hn : 0 < n) : ¬ (M.delay s₀ ar ah).WF := by
  intro h
  obtain ⟨g, -, hg⟩ := h.coverage ⟨0, hn⟩ none
  simp [delay] at hg

/-! ### The synchronous product ((I7), (P8), (T8), (L5)) -/

variable {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}

/-- **The product of two joint laws**: two independent draws of joint actions, zipped.  The zip
cuts lists of unequal length, so the statements about it ask `IsJoint` of both laws.

* `K`: the scalars
* `St₁`, `Ah₁`, `St₂`, `Ah₂`: the states and the humans' actions of the two models
* `[Mul K]`: the products of weights
* `ν₁`, `ν₂`: the joint laws of the humans of the two models, per state

The result is a joint law per pair of states, of lists of pairs of actions. -/
def prodJointLaw [Mul K] (ν₁ : St₁ → FinDist K (List Ah₁)) (ν₂ : St₂ → FinDist K (List Ah₂)) :
    St₁ × St₂ → FinDist K (List (Ah₁ × Ah₂)) := fun s =>
  ((ν₁ s.1).prod (ν₂ s.2)).map fun p => p.1.zip p.2

/-- **The synchronous product of two models with the same players**, as printed in (I7): a state
is a pair of states, each player's action a pair of actions, the transitions are independent, a
goal is a pair of goals, attained where both are attained at the same time, the joint laws of
the humans are products (`prodJointLaw`), and the weight on the states is the product of the
weights.

The product is a partial operation (the user's ruling, 3 December 2026): it is considered at
pairs of states with the same time horizon (`RoundForm.HasHorizon`), where both components stop at
the same step (`prod_terminal_eq`).  The definition is total; at a pair with different horizons,
which no play from a pair with equal horizons reaches (`prod_horizon_eq`), it stops as soon as
one component stops, and its value there is immaterial.

* `n`, `K`: the number of humans and the scalars
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, actions and goal labels of
  the two models
* `[Mul K]`: the products of weights
* `M₁`, `M₂`: the two models

The result is a model on the pairs of states. -/
def prod [Mul K] (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K) (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) :
    RoundModel n (St₁ × St₂) (Ar₁ × Ar₂) (Ah₁ × Ah₂) (Γ₁ × Γ₂) K where
  terminal := fun s => M₁.terminal s.1 || M₂.terminal s.2
  robotMenu := fun s => (M₁.robotMenu s.1).product (M₂.robotMenu s.2)
  humanMenu := fun h s => (M₁.humanMenu h s.1).product (M₂.humanMenu h s.2)
  trans := fun s a as =>
    (M₁.trans s.1 a.1 (as.map Prod.fst)).prod (M₂.trans s.2 a.2 (as.map Prod.snd))
  rank := fun s => M₁.rank s.1 + M₂.rank s.2
  goals := fun h => (M₁.goals h).product (M₂.goals h)
  target := fun g s => M₁.target g.1 s.1 && M₂.target g.2 s.2
  cond := fun h g => prodJointLaw (M₁.cond h g.1) (M₂.cond h g.2)
  joint := prodJointLaw M₁.joint M₂.joint
  weight := M₁.weight.prod M₂.weight

/-- The product of two policies: at a pair of states, independent draws from the two policies.

* `K`: the scalars
* `St₁`, `St₂`: the states of the two models
* `A₁`, `A₂`: the actions of the two policies
* `[Mul K]`: the products of weights
* `π₁`, `π₂`: the two policies

The result is a policy on the pairs of states. -/
def prodPolicy {A₁ A₂ : Type} [Mul K] (π₁ : St₁ → FinDist K A₁) (π₂ : St₂ → FinDist K A₂) :
    St₁ × St₂ → FinDist K (A₁ × A₂) := fun s => (π₁ s.1).prod (π₂ s.2)

/-- **A product of policies is a policy** of the product menu (step W1 of
`notes/phase-a-ptl-findings.md`): a charged pair has charged components, which lie in the
menus; if the product menu is not empty, neither menu is, so both laws are probabilities and so
is their product.

* `K`: the scalars
* `St₁`, `St₂`: the states of the two models
* `A₁`, `A₂`: the actions of the two policies
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `menu₁`, `menu₂`: the menus of the two models
* `π₁`, `π₂`: the two policies
* `h₁`, `h₂`: the hypotheses that they are policies of their menus

The result is that `prodPolicy π₁ π₂` is a policy of the menu `menu₁ s.1 ×ˢ menu₂ s.2`, the
menu of the product (`RoundModel.prod`). -/
theorem prodPolicy_isPolicy {A₁ A₂ : Type} [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {menu₁ : St₁ → List A₁} {menu₂ : St₂ → List A₂} {π₁ : St₁ → FinDist K A₁}
    {π₂ : St₂ → FinDist K A₂} (h₁ : IsPolicy menu₁ π₁) (h₂ : IsPolicy menu₂ π₂) :
    IsPolicy (fun s : St₁ × St₂ => (menu₁ s.1).product (menu₂ s.2)) (prodPolicy π₁ π₂) := by
  intro s
  refine ⟨fun a ha => ?_, fun hne => ?_⟩
  · obtain ⟨c₁, c₂⟩ := FinDist.Charges.of_prod ha
    exact List.mem_product.2 ⟨(h₁ s.1).1 _ c₁, (h₂ s.2).1 _ c₂⟩
  · have hne₁ : menu₁ s.1 ≠ [] := fun h => hne (by simp [h, List.product])
    have hne₂ : menu₂ s.2 ≠ [] := fun h => hne (by simp [h, List.product])
    exact FinDist.IsProb.prod ((h₁ s.1).2 hne₁) ((h₂ s.2).2 hne₂)

/-! ### The time horizon: the product is a partial operation -/

/-- A joint action of the humans in the product is a pair of joint actions.

* `n`, `K`: the number of humans and the scalars
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, actions and goal labels of
  the two models
* `[Mul K]`: the products of weights
* `M₁`, `M₂`: the two models
* `s`: a pair of states
* `as`: a list of pairs of actions
* `h`: the hypothesis that `as` is a joint action of the product at `s`

The result is that the first and second parts are joint actions of the two models. -/
theorem prod_jointAction [Mul K] (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) {s : St₁ × St₂} {as : List (Ah₁ × Ah₂)}
    (h : (M₁.prod M₂).JointAction s as) :
    M₁.JointAction s.1 (as.map Prod.fst) ∧ M₂.JointAction s.2 (as.map Prod.snd) := by
  obtain ⟨hlen, hle, hmem⟩ := h
  refine ⟨⟨by simpa using hlen, by simpa using hle, fun i a ha => ?_⟩,
    ⟨by simpa using hlen, by simpa using hle, fun i a ha => ?_⟩⟩
  · rw [List.getElem?_map] at ha
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 ha
    exact (List.pair_mem_product.1 (hmem i p hp)).1
  · rw [List.getElem?_map] at ha
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 ha
    exact (List.pair_mem_product.1 (hmem i p hp)).2

/-- **The models with a time horizon are closed under the product**: the horizon of the product
is the smaller of the two.

* `n`, `K`: the number of humans and the scalars
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, actions and goal labels of
  the two models
* `[Semiring K]`: the arithmetic of the weights
* `M₁`, `M₂`: the two models
* `T₁`, `T₂`: their horizons
* `h₁`, `h₂`: the hypotheses that `T₁`, `T₂` are horizons of `M₁`, `M₂`

The result is that `min (T₁ s.1) (T₂ s.2)` is a horizon of the product. -/
theorem prod_hasHorizon [Semiring K] (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) {T₁ : St₁ → ℕ} {T₂ : St₂ → ℕ}
    (h₁ : M₁.HasHorizon T₁) (h₂ : M₂.HasHorizon T₂) :
    (M₁.prod M₂).HasHorizon fun s => min (T₁ s.1) (T₂ s.2) := by
  refine ⟨fun s => ?_, fun s hs ar har as has s' hs' => ?_⟩
  · show (M₁.terminal s.1 || M₂.terminal s.2) = true ↔ min (T₁ s.1) (T₂ s.2) = 0
    rw [Bool.or_eq_true, h₁.terminal_iff, h₂.terminal_iff]
    omega
  · have hs12 : M₁.terminal s.1 = false ∧ M₂.terminal s.2 = false :=
      Bool.or_eq_false_iff.1 hs
    obtain ⟨ha1, ha2⟩ := List.pair_mem_product.1 har
    obtain ⟨hj1, hj2⟩ := prod_jointAction M₁ M₂ has
    obtain ⟨hc1, hc2⟩ := FinDist.Charges.of_prod hs'
    have e1 := h₁.step s.1 hs12.1 ar.1 ha1 _ hj1 s'.1 hc1
    have e2 := h₂.step s.2 hs12.2 ar.2 ha2 _ hj2 s'.2 hc2
    show min (T₁ s'.1) (T₂ s'.2) + 1 = min (T₁ s.1) (T₂ s.2)
    omega

/-- **Equal horizons are kept along a play**: from a pair of states with the same time horizon
that is not terminal, every charged transition at actions of the menus leads to a pair with the
same time horizon.

* `n`, `K`: the number of humans and the scalars
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, actions and goal labels of
  the two models
* `[Semiring K]`: the arithmetic of the weights
* `M₁`, `M₂`: the two models
* `T₁`, `T₂`: their horizons
* `h₁`, `h₂`: the hypotheses that they are horizons
* `s`: a pair of states
* `hT`: the hypothesis `T₁ s.1 = T₂ s.2`
* `hs`: the hypothesis that `s` is not terminal in the product
* `ar`: a pair of robot actions
* `har`: the hypothesis that `ar` is on the product's robot menu
* `as`: a list of pairs of human actions
* `has`: the hypothesis that `as` is a joint action of the product
* `s'`: a next pair of states
* `hs'`: the hypothesis that the transition charges `s'`

The result is `T₁ s'.1 = T₂ s'.2`. -/
theorem prod_horizon_eq [Semiring K] (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) {T₁ : St₁ → ℕ} {T₂ : St₂ → ℕ}
    (h₁ : M₁.HasHorizon T₁) (h₂ : M₂.HasHorizon T₂) {s : St₁ × St₂} (hT : T₁ s.1 = T₂ s.2)
    (hs : (M₁.prod M₂).terminal s = false) {ar : Ar₁ × Ar₂}
    (har : ar ∈ (M₁.prod M₂).robotMenu s) {as : List (Ah₁ × Ah₂)}
    (has : (M₁.prod M₂).JointAction s as) {s' : St₁ × St₂}
    (hs' : ((M₁.prod M₂).trans s ar as).Charges s') : T₁ s'.1 = T₂ s'.2 := by
  have hs12 : M₁.terminal s.1 = false ∧ M₂.terminal s.2 = false := Bool.or_eq_false_iff.1 hs
  obtain ⟨ha1, ha2⟩ := List.pair_mem_product.1 har
  obtain ⟨hj1, hj2⟩ := prod_jointAction M₁ M₂ has
  obtain ⟨hc1, hc2⟩ := FinDist.Charges.of_prod hs'
  have e1 := h₁.step s.1 hs12.1 ar.1 ha1 _ hj1 s'.1 hc1
  have e2 := h₂.step s.2 hs12.2 ar.2 ha2 _ hj2 s'.2 hc2
  omega

/-- **With the same time horizon both components stop together**, and the product stops with
them: the question whether a product stops with the first or with the last component does not
arise.

* `n`, `K`: the number of humans and the scalars
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, actions and goal labels of
  the two models
* `[Semiring K]`: the arithmetic of the weights
* `M₁`, `M₂`: the two models
* `T₁`, `T₂`: their horizons
* `h₁`, `h₂`: the hypotheses that they are horizons
* `s`: a pair of states
* `hT`: the hypothesis `T₁ s.1 = T₂ s.2`

The result is that the product is terminal at `s` exactly as `M₁` at `s.1`, which is as `M₂` at
`s.2`. -/
theorem prod_terminal_eq [Semiring K] (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) {T₁ : St₁ → ℕ} {T₂ : St₂ → ℕ}
    (h₁ : M₁.HasHorizon T₁) (h₂ : M₂.HasHorizon T₂) {s : St₁ × St₂} (hT : T₁ s.1 = T₂ s.2) :
    (M₁.prod M₂).terminal s = M₁.terminal s.1 ∧ M₁.terminal s.1 = M₂.terminal s.2 := by
  have h : M₁.terminal s.1 = M₂.terminal s.2 := by
    rw [Bool.eq_iff_iff, h₁.terminal_iff, h₂.terminal_iff, hT]
  refine ⟨?_, h⟩
  show (M₁.terminal s.1 || M₂.terminal s.2) = M₁.terminal s.1
  rw [← h, Bool.or_self]

/-! ### The product does not lead out of the Round domain; independence -/

/-- The product of two non-empty lists is not empty.

* `α`, `β`: the types of the entries of the two lists
* `l₁`, `l₂`: the two lists
* `h₁`, `h₂`: the hypotheses that they are not empty

The result is `l₁.product l₂ ≠ []`. -/
private theorem prodWF_product_ne_nil {α β : Type} {l₁ : List α} {l₂ : List β} (h₁ : l₁ ≠ [])
    (h₂ : l₂ ≠ []) : l₁.product l₂ ≠ [] := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l₁ h₁
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil l₂ h₂
  exact List.ne_nil_of_mem (List.pair_mem_product.2 ⟨ha, hb⟩)

/-- **The product of two joint laws is a joint law of the product**: at a pair of states of
which neither is terminal, `prodJointLaw ν₁ ν₂` is a probability that charges only zips of two
joint actions, which are joint actions of the product.

* `n`, `K`: the number of humans and the scalars
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, actions and goal labels of
  the two models
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `M₁`, `M₂`: the two models
* `ν₁`, `ν₂`: the joint laws of the humans of the two models, per state
* `h₁`, `h₂`: `ν₁` and `ν₂` are joint laws of their forms (`IsJoint`)

The result is `(M₁.prod M₂).toRoundForm.IsJoint (prodJointLaw ν₁ ν₂)`. -/
theorem prodJointLaw_isJoint [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K) (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K)
    {ν₁ : St₁ → FinDist K (List Ah₁)} {ν₂ : St₂ → FinDist K (List Ah₂)}
    (h₁ : M₁.toRoundForm.IsJoint ν₁) (h₂ : M₂.toRoundForm.IsJoint ν₂) :
    (M₁.prod M₂).toRoundForm.IsJoint (prodJointLaw ν₁ ν₂) := by
  intro s hs
  obtain ⟨hs₁, hs₂⟩ := Bool.or_eq_false_iff.1 hs
  obtain ⟨hp₁, hc₁⟩ := h₁ s.1 hs₁
  obtain ⟨hp₂, hc₂⟩ := h₂ s.2 hs₂
  refine ⟨(hp₁.prod hp₂).map _, fun as has => ?_⟩
  obtain ⟨p, hp, rfl⟩ := FinDist.charges_map_iff.1 has
  obtain ⟨hq₁, hq₂⟩ := FinDist.Charges.of_prod hp
  obtain ⟨hl₁, -, hm₁⟩ := hc₁ p.1 hq₁
  obtain ⟨hl₂, -, hm₂⟩ := hc₂ p.2 hq₂
  have hl : (p.1.zip p.2).length = n := by simp [hl₁, hl₂]
  refine ⟨hl, hl.le, fun h a ha => ?_⟩
  rw [List.getElem?_zip_eq_some] at ha
  obtain ⟨⟨a₁, a₂⟩, rfl⟩ : ∃ q : Ah₁ × Ah₂, a = q := ⟨a, rfl⟩
  obtain ⟨e₁, e₂⟩ := ha
  exact List.pair_mem_product.2 ⟨hm₁ h a₁ e₁, hm₂ h a₂ e₂⟩

/-- **The product does not lead out of the Round domain.**

* `n`: the number of humans of both models
* `K`: the scalars
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: the states, the robot's actions, the humans' actions and the goal
  labels of the first model
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the same of the second model
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `M₁`, `M₂`: the two models of the Round domain
* `h₁`, `h₂`: the laws of `M₁` and of `M₂`

The result is `(M₁.prod M₂).WF`. -/
theorem prod_wf [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K) (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) (h₁ : M₁.WF)
    (h₂ : M₂.WF) : (M₁.prod M₂).WF := by
  refine ⟨⟨fun s hs => ?_, fun s hs h => ?_, fun s hs ar har as has => ?_,
    fun s hs ar har as has s' hs' => ?_⟩, fun h => (h₁.goals_nodup h).product (h₂.goals_nodup h),
    fun h g hg => ?_, prodJointLaw_isJoint M₁ M₂ h₁.joint_joint h₂.joint_joint,
    fun h s => ?_⟩
  · obtain ⟨hs₁, hs₂⟩ := Bool.or_eq_false_iff.1 hs
    obtain ⟨hn₁, hd₁⟩ := h₁.form.robotMenu_ok s.1 hs₁
    obtain ⟨hn₂, hd₂⟩ := h₂.form.robotMenu_ok s.2 hs₂
    exact ⟨prodWF_product_ne_nil hn₁ hn₂, hd₁.product hd₂⟩
  · obtain ⟨hs₁, hs₂⟩ := Bool.or_eq_false_iff.1 hs
    obtain ⟨hn₁, hd₁⟩ := h₁.form.humanMenu_ok s.1 hs₁ h
    obtain ⟨hn₂, hd₂⟩ := h₂.form.humanMenu_ok s.2 hs₂ h
    exact ⟨prodWF_product_ne_nil hn₁ hn₂, hd₁.product hd₂⟩
  · obtain ⟨hs₁, hs₂⟩ := Bool.or_eq_false_iff.1 hs
    obtain ⟨ha₁, ha₂⟩ := List.pair_mem_product.1 har
    obtain ⟨hj₁, hj₂⟩ := prod_jointAction M₁ M₂ has
    exact (h₁.form.trans_prob s.1 hs₁ ar.1 ha₁ _ hj₁).prod
      (h₂.form.trans_prob s.2 hs₂ ar.2 ha₂ _ hj₂)
  · obtain ⟨hs₁, hs₂⟩ := Bool.or_eq_false_iff.1 hs
    obtain ⟨ha₁, ha₂⟩ := List.pair_mem_product.1 har
    obtain ⟨hj₁, hj₂⟩ := prod_jointAction M₁ M₂ has
    obtain ⟨hc₁, hc₂⟩ := FinDist.Charges.of_prod hs'
    have e₁ := h₁.form.rank_lt s.1 hs₁ ar.1 ha₁ _ hj₁ s'.1 hc₁
    have e₂ := h₂.form.rank_lt s.2 hs₂ ar.2 ha₂ _ hj₂ s'.2 hc₂
    show M₁.rank s'.1 + M₂.rank s'.2 < M₁.rank s.1 + M₂.rank s.2
    omega
  · obtain ⟨hg₁, hg₂⟩ := List.pair_mem_product.1 hg
    exact prodJointLaw_isJoint M₁ M₂ (h₁.cond_joint h g.1 hg₁) (h₂.cond_joint h g.2 hg₂)
  · obtain ⟨g₁, hg₁, ht₁⟩ := h₁.coverage h s.1
    obtain ⟨g₂, hg₂, ht₂⟩ := h₂.coverage h s.2
    exact ⟨(g₁, g₂), List.pair_mem_product.2 ⟨hg₁, hg₂⟩,
      by simp [RoundModel.prod, ht₁, ht₂]⟩

/-- Fubini for two independent draws: over a commutative semiring the order of two compositions
can be exchanged, `∑_a d(a) ∑_b e(b) k(a, b) = ∑_b e(b) ∑_a d(a) k(a, b)`.

* `K`: the scalars
* `α`, `β`, `γ`: the outcomes of the two draws and of the kernel
* `[CommSemiring K]`: commutative products of weights
* `d`, `e`: the finite measures of the two draws
* `k`: the kernel, read at both outcomes

The result is `Meas.bind d (fun a => Meas.bind e (k a)) = Meas.bind e fun b => Meas.bind d fun
a => k a b`. -/
private theorem prodWF_bind_comm {α β γ : Type} [CommSemiring K] (d : Meas K α) (e : Meas K β)
    (k : α → β → Meas K γ) :
    Meas.bind d (fun a => Meas.bind e (k a)) = Meas.bind e fun b => Meas.bind d fun a => k a b := by
  simp only [Meas.bind, Finsupp.smul_sum, smul_smul]
  rw [Finsupp.sum_comm]
  simp only [mul_comm]

/-- The denotation of the product of two weighted lists: `d ⊗ e = ∑_a d(a) • (a, ·)_* e`.

* `K`: the scalars
* `α`, `β`: the two types of points
* `[Semiring K]`: the arithmetic of the denotations
* `d`, `e`: the two laws

The result is `(d.prod e).toFinsupp = Meas.bind d.toFinsupp fun a => Meas.map (Prod.mk a)
e.toFinsupp`. -/
private theorem prodWF_toFinsupp_prod {α β : Type} [Semiring K] (d : FinDist K α)
    (e : FinDist K β) :
    (d.prod e).toFinsupp = Meas.bind d.toFinsupp fun a => Meas.map (Prod.mk a) e.toFinsupp := by
  rw [FinDist.prod, FinDist.toFinsupp_bind]
  simp only [FinDist.toFinsupp_map]

/-- **Independence of two compositions**, denoted: drawing a pair from `d₁ ⊗ d₂` and then from
`f₁ ⊗ f₂` at its components is drawing from `d₁ >>= f₁` and `d₂ >>= f₂` independently.

* `K`: the scalars
* `α₁`, `α₂`, `β₁`, `β₂`: the outcomes of the first and of the second draws in each component
* `[CommSemiring K]`: commutative products of weights
* `d₁`, `d₂`: the laws of the first draws
* `f₁`, `f₂`: the kernels of the second draws

The result is `((d₁.prod d₂).bind fun p => (f₁ p.1).prod (f₂ p.2)).toFinsupp = ((d₁.bind
f₁).prod (d₂.bind f₂)).toFinsupp`. -/
private theorem prodWF_prod_bind {α₁ α₂ β₁ β₂ : Type} [CommSemiring K] (d₁ : FinDist K α₁)
    (d₂ : FinDist K α₂) (f₁ : α₁ → FinDist K β₁) (f₂ : α₂ → FinDist K β₂) :
    ((d₁.prod d₂).bind fun p => (f₁ p.1).prod (f₂ p.2)).toFinsupp
      = ((d₁.bind f₁).prod (d₂.bind f₂)).toFinsupp := by
  simp only [prodWF_toFinsupp_prod, FinDist.toFinsupp_bind, Meas.map_eq_bind, Meas.bind_assoc,
    Meas.pure_bind]
  congr 1
  funext a
  exact (prodWF_bind_comm _ _ _).symm

/-- Composition after an image is composition with the map read first.

* `K`: the scalars
* `α`, `β`, `γ`: the points of the law, of its image and of the kernel
* `[Mul K]`: the products of weights
* `d`: the law
* `g`: the map
* `k`: the kernel on the image

The result is `(d.map g).bind k = d.bind fun a => k (g a)`. -/
private theorem prodWF_map_bind {α β γ : Type} [Mul K] (d : FinDist K α) (g : α → β)
    (k : β → FinDist K γ) : (d.map g).bind k = d.bind fun a => k (g a) := by
  simp [FinDist.bind, FinDist.map, List.flatMap_map]

/-- **Independence**: under a product of robot policies and a product of two joint laws of the
humans, the step law of the product is the product of the step laws, at a pair of states of
which neither is terminal.  Both laws must be joint laws (`IsJoint`), because the zip cuts lists
of unequal length.
In a formula: `T_{1×2}((s₁, s₂), π₁ ⊗ π₂, ν₁ ⊗ ν₂) = T₁(s₁, π₁, ν₁) ⊗ T₂(s₂, π₂, ν₂)` as finite
measures, with `prodPolicy` and `prodJointLaw` on the left.

* `n`: the number of humans of both models
* `K`: the scalars
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, the robot's and the humans'
  actions and the goal labels of the two models
* `[CommSemiring K]`, `[PartialOrder K]`: commutative products of weights and their order
* `M₁`, `M₂`: the two models of the Round domain
* `π₁`, `π₂`: the robot's policies in the two models
* `ν₁`, `ν₂`: the joint laws of the humans of the two models, per state
* `h₁`, `h₂`: `ν₁` and `ν₂` are joint laws of their forms (`IsJoint`)
* `s`: the pair of states
* `hs`: `s` is not terminal in the product (neither component is)

The result is that equation of the denotations (`toFinsupp`). -/
theorem prod_stepLaw [CommSemiring K] [PartialOrder K] (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) (π₁ : St₁ → FinDist K Ar₁) (π₂ : St₂ → FinDist K Ar₂)
    {ν₁ : St₁ → FinDist K (List Ah₁)} {ν₂ : St₂ → FinDist K (List Ah₂)}
    (h₁ : M₁.toRoundForm.IsJoint ν₁) (h₂ : M₂.toRoundForm.IsJoint ν₂) (s : St₁ × St₂)
    (hs : (M₁.prod M₂).terminal s = false) :
    ((M₁.prod M₂).stepLaw (prodPolicy π₁ π₂) (prodJointLaw ν₁ ν₂) s).toFinsupp
      = ((M₁.stepLaw π₁ ν₁ s.1).prod (M₂.stepLaw π₂ ν₂ s.2)).toFinsupp := by
  obtain ⟨hs₁, hs₂⟩ := Bool.or_eq_false_iff.1 hs
  have hc₁ := (h₁ s.1 hs₁).2
  have hc₂ := (h₂ s.2 hs₂).2
  rw [RoundForm.stepLaw, RoundForm.stepLaw, RoundForm.stepLaw, ← prodWF_prod_bind]
  refine FinDist.toFinsupp_bind_congr _ fun ar _ => ?_
  rw [← prodWF_prod_bind, prodJointLaw, prodWF_map_bind]
  refine FinDist.toFinsupp_bind_congr _ fun p hp => ?_
  obtain ⟨hq₁, hq₂⟩ := FinDist.Charges.of_prod hp
  have hl : p.1.length = p.2.length := ((hc₁ p.1 hq₁).1).trans ((hc₂ p.2 hq₂).1).symm
  show ((M₁.trans s.1 ar.1 ((p.1.zip p.2).map Prod.fst)).prod
      (M₂.trans s.2 ar.2 ((p.1.zip p.2).map Prod.snd))).toFinsupp = _
  rw [List.map_fst_zip hl.le, List.map_snd_zip hl.ge]

end RoundModel

/-! ### On the general layer: adding a goal to a record ((I4)) -/

section AddGoal

variable {S : GameSig} {Γ A X K : Type}

/-- **A goal set with one more goal**: the new label is `none`; it is a goal exactly if `new`
holds; it has the meaning `m` and the volume `v`.  There is one new aim label, `none`: a reach
goal aims at it once, a sequence goal once for each of its cells.

* `Γ`, `A`, `X`, `K`: the goal labels, the aims, the states and the scalars
* `𝒢`: the goal set
* `new`: whether the new label is a goal (a proposition, for example `i = h`)
* `m`: the meaning of the new goal
* `v`: its volume

The result is a goal set with the labels `Option Γ` and the aims `Option A`. -/
def GoalSet.addGoal (𝒢 : GoalSet Γ A X K) (new : Prop) (m : Meaning X) (v : K) :
    GoalSet (Option Γ) (Option A) X K where
  carrier := fun g =>
    match g with
    | some g => 𝒢.carrier g
    | none => new
  meaning := fun g =>
    match g with
    | some g => 𝒢.meaning g
    | none => m
  aims := fun g =>
    match g with
    | some g => (𝒢.aims g).map some
    | none =>
      match m with
      | .reach _ => [none]
      | .waypoints cells => cells.map fun _ => none
  volume := fun g =>
    match g with
    | some g => 𝒢.volume g
    | none => v

/-- The laws of a goal set are kept, if the new volume is positive.

* `Γ`, `A`, `X`, `K`: the goal labels, the aims, the states and the scalars
* `[Zero K]`, `[LT K]`: the order in which positivity is stated
* `𝒢`: the goal set
* `h𝒢`: the laws of `𝒢`
* `new`: whether the new label is a goal
* `m`: the meaning of the new goal
* `v`: its volume
* `hv`: the hypothesis that `v > 0` if the new label is a goal

The result is `(𝒢.addGoal new m v).WF`. -/
theorem GoalSet.addGoal_wf [Zero K] [LT K] {𝒢 : GoalSet Γ A X K} (h𝒢 : 𝒢.WF) {new : Prop}
    {m : Meaning X} {v : K} (hv : new → 0 < v) : (𝒢.addGoal new m v).WF where
  volume_pos := by
    intro g hg
    cases g with
    | none => exact hv hg
    | some g => exact h𝒢.volume_pos g hg
  aims_reach := by
    intro g t hg hm
    cases g with
    | none =>
      have hm' : m = Meaning.reach t := hm
      subst hm'
      rfl
    | some g =>
      have := h𝒢.aims_reach g t hg hm
      simpa [GoalSet.addGoal] using this
  aims_waypoints := by
    intro g cells hg hm
    cases g with
    | none =>
      have hm' : m = Meaning.waypoints cells := hm
      subst hm'
      simp [GoalSet.addGoal]
    | some g =>
      have := h𝒢.aims_waypoints g cells hg hm
      simpa [GoalSet.addGoal] using this

/-- A listed goal set with one more reach goal is listed.

* `Γ`, `X`, `K`: the goal labels, the states and the scalars
* `goals`, `target`, `volume`: the data of the listed goal set
* `new`: whether the new label is a goal
* `[Decidable new]`: `new` can be decided, to list the new label or not
* `t`: the target of the new reach goal
* `v`: its volume

The result is the equality with the listed goal set of the labels `some g` and, if `new`, `none`. -/
theorem GoalSet.listed_addGoal (goals : List Γ) (target : Γ → X → Bool) (volume : Γ → K)
    (new : Prop) [Decidable new] (t : X → Bool) (v : K) :
    (GoalSet.listed goals target volume).addGoal new (Meaning.reach t) v
      = GoalSet.listed (goals.map some ++ if new then [none] else [])
          (fun g => g.elim t target) (fun g => g.elim v volume) := by
  simp only [GoalSet.addGoal, GoalSet.listed, GoalSet.mk.injEq, GoalFamily.mk.injEq]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · funext g
    cases g with
    | none => by_cases hn : new <;> simp [hn]
    | some g => by_cases hn : new <;> simp [hn]
  · funext g
    cases g <;> rfl
  · funext g
    cases g <;> rfl
  · funext g
    cases g <;> rfl

/-- **Adding a goal** for the mover `h`: the new label is `none`, with the meaning `m`, the
volume `v` and the believed joint policy `σ` of the believed players while `h` aims at the new
aim.  The world model is not changed.

* `S`, `Γ`, `A`, `X`, `K`: the signature, the goal labels, the aims, the states and the scalars
* `H`: the record
* `h`: the mover who gets the new goal
* `m`: the meaning of the new goal
* `v`: its volume
* `σ`: the believed joint policy while `h` aims at the new aim

The result is a record with the goal labels `Option Γ` and the aims `Option A`. -/
def HumanModel.addGoal (H : HumanModel S (GoalSet Γ A X K) A X K) (h : S.M) (m : Meaning X)
    (v : K) (σ : InfoPolicy S K) :
    HumanModel S (GoalSet (Option Γ) (Option A) X K) (Option A) X K where
  own := H.own
  relevant := H.relevant
  goals := fun i => (H.goals i).addGoal (i = h) m v
  cond := fun i a =>
    match a with
    | some a => H.cond i a
    | none => σ
  joint := H.joint
  weight := H.weight

/-- The laws of the record are kept, if the new joint policy is a policy on the believed players.

* `S`, `Γ`, `A`, `X`, `K`: the signature, the goal labels, the aims, the states and the scalars
* `D`: the laws of waiting times of the form
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a policy
* `G`: the form
* `H`: the record
* `hH`: the laws of `H` at `G`
* `h`: the mover who gets the new goal
* `m`: the meaning of the new goal
* `v`: its volume
* `σ`: the new joint policy
* `hσ`: the hypothesis that `σ` is a policy on the believed players of `G`

The result is the laws of `H.addGoal h m v σ` at `G`. -/
theorem HumanModel.addGoal_wf {D : Type} [Semiring K] [PartialOrder K] {G : EventGameForm S X K D}
    {H : HumanModel S (GoalSet Γ A X K) A X K} (hH : H.WF G GoalSet.toGoalFamily) (h : S.M)
    (m : Meaning X) (v : K) {σ : InfoPolicy S K} (hσ : σ.IsPolicyOn G H.believed) :
    (H.addGoal h m v σ).WF G GoalSet.toGoalFamily where
  own_player := hH.own_player
  relevant_nodup := hH.relevant_nodup
  relevant_believed := hH.relevant_believed
  joint_isPolicy := hH.joint_isPolicy
  cond_isPolicy := by
    intro x i hi g hg a ha
    cases a with
    | none => exact hσ
    | some a =>
      cases g with
      | none =>
        exfalso
        cases m <;> simp [HumanModel.addGoal, GoalSet.addGoal] at ha
      | some g =>
        have ha' : a ∈ (H.goals i).aims g := by
          simpa [HumanModel.addGoal, GoalSet.addGoal, GoalSet.toGoalFamily] using ha
        exact hH.cond_isPolicy x i hi g hg a ha'

/-- **Adding a reach goal does not lead out of the Round domain**: the new goal has the volume 1,
and the believed joint policy for it is a policy on the believed players.

* `S`, `Γ`, `X`, `K`: the signature, the goal labels, the states and the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `W`, `H`, `r`, `humans`, `stage`: the data of `IsRound`
* `hWH`: the hypothesis `IsRound W H r humans stage`
* `h`: the mover who gets the new goal
* `t`: the target of the new reach goal
* `σ`: the new joint policy
* `hσ`: the hypothesis that `σ` is a policy on the believed players

The result is `IsRound` of the record with the goal added. -/
theorem IsRound.addGoal [Field K] [LinearOrder K] [IsStrictOrderedRing K] {W : WorldModel S X K}
    {H : HumanModel S (GoalSet Γ Γ X K) Γ X K} {r : S.M} {humans : List S.M} {stage : X → ℕ}
    (hWH : IsRound W H r humans stage) (h : S.M) (t : X → Bool) {σ : InfoPolicy S K}
    (hσ : σ.IsPolicyOn W.toEventGameForm H.believed) :
    IsRound W (H.addGoal h (Meaning.reach t) 1 σ) r humans stage where
  gameWF := hWH.gameWF
  dataWF := ⟨HumanModel.addGoal_wf hWH.dataWF.1 h _ 1 hσ, fun i hi =>
    GoalSet.addGoal_wf (hWH.dataWF.2 i hi) fun _ => zero_lt_one⟩
  flat := by
    intro x i hi g hg
    cases g with
    | none => rfl
    | some g => exact hWH.flat x i hi g hg
  unitWeights := hWH.unitWeights
  robot := hWH.robot
  relevant_eq := hWH.relevant_eq
  listed := by
    intro i hi
    obtain ⟨goals, target, volume, hgs⟩ := hWH.listed i hi
    classical
    refine ⟨goals.map some ++ if i = h then [none] else [], fun g => g.elim t target,
      fun g => g.elim 1 volume, ?_⟩
    show (H.goals i).addGoal (i = h) (Meaning.reach t) 1 = _
    rw [hgs]
    exact GoalSet.listed_addGoal goals target volume (i = h) t 1
  draw_same := hWH.draw_same
  stage_le := hWH.stage_le
  owner_robot := hWH.owner_robot
  owner_human := hWH.owner_human
  owner_chance := hWH.owner_chance
  wp_iff := hWH.wp_iff
  stage_next := hWH.stage_next
  observed := hWH.observed
  hidden := hWH.hidden
  reach := by
    intro i hi g hg
    cases g with
    | none => exact ⟨t, rfl⟩
    | some g => exact hWH.reach i hi g hg
  coverage := by
    intro i hi x hx
    obtain ⟨g, hg, t', hm, ht⟩ := hWH.coverage i hi x hx
    exact ⟨some g, hg, t', hm, ht⟩
  time := hWH.time

end AddGoal

/-! ### On the general layer: the synchronous product of event game forms -/

/-- The product of two signatures (ruling 39): the movers of the product, and their kinds, are
those of the first component; event types, information states and actions are pairs; the owner
of a pair of event types is the owner of the first.  With which mover of the second component a
mover is matched is an argument of the product of two forms (`EventGameForm.syncProd`).

* `S₁`, `S₂`: the two signatures

The result is a game signature. -/
def GameSig.prod (S₁ S₂ : GameSig) : GameSig where
  M := S₁.M
  E := S₁.E × S₂.E
  B := S₁.B × S₂.B
  A := S₁.A × S₂.A
  kind := S₁.kind
  owner := fun e => S₁.owner e.1
  menu := fun e b => (S₁.menu e.1 b.1).product (S₂.menu e.2 b.2)

/-- **A matching of the movers of two signatures** (ruling 39): `μ i` is the mover of the second
signature with which the mover `i` of the first is matched, and `κ` leads back.  The two maps are
data; this is the named property of their relations.

* `S₁`, `S₂`: the two signatures
* `μ`: the match in `S₂` of each mover of `S₁`
* `κ`: the map back, from the movers of `S₂` to those of `S₁`

The result is a proposition, the conjunction of the fields. -/
structure GameSig.IsMatching (S₁ S₂ : GameSig) (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) : Prop where
  /-- the map back undoes the matching: `κ (μ i) = i` for every mover `i` of `S₁`; hence
  different movers are matched with different movers (`GameSig.IsMatching.injective`) -/
  back_to : ∀ i, κ (μ i) = i
  /-- every player of the second signature is matched -/
  to_back : ∀ j, S₂.kind j = Kind.player → μ (κ j) = j
  /-- a mover is matched with a mover of its kind -/
  kind_eq : ∀ i, S₂.kind (μ i) = S₁.kind i

/-- In a matching different movers are matched with different movers.

* `S₁`, `S₂`: the two signatures
* `μ`, `κ`: the matching and the map back
* `h`: the hypothesis that they form a matching

The result is that `μ` is injective. -/
theorem GameSig.IsMatching.injective {S₁ S₂ : GameSig} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M}
    (h : GameSig.IsMatching S₁ S₂ μ κ) : Function.Injective μ := fun i i' hii => by
  rw [← h.back_to i, ← h.back_to i', hii]

/-- The identity matches the movers of a signature with themselves.

* `S`: the signature

The result is `GameSig.IsMatching S S id id`. -/
theorem GameSig.IsMatching.id (S : GameSig) : GameSig.IsMatching S S id id :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- The product of two profiles: at a pair of event types and information states, independent
draws from the two profiles.

* `S₁`, `S₂`: the two signatures
* `K`: the scalars
* `[Mul K]`: the products of weights
* `π₁`, `π₂`: the two profiles

The result is a profile of `S₁.prod S₂`. -/
def Profile.prod {S₁ S₂ : GameSig} {K : Type} [Mul K] (π₁ : Profile S₁ K) (π₂ : Profile S₂ K) :
    Profile (S₁.prod S₂) K := fun e b => (π₁ e.1 b.1).prod (π₂ e.2 b.2)

/-- The stage map of a product of synchronous rounds: the common stage of the two components,
and a value that no round reaches (`bad`) where the components are at different stages.

* `X₁`, `X₂`: the states of the two components
* `stage₁`, `stage₂`: their stage maps
* `bad`: the value at pairs at different stages

The result is the stage map on `X₁ × X₂`. -/
def syncProdStage {X₁ X₂ : Type} (stage₁ : X₁ → ℕ) (stage₂ : X₂ → ℕ) (bad : ℕ) :
    X₁ × X₂ → ℕ := fun x => if stage₁ x.1 = stage₂ x.2 then stage₁ x.1 else bad

/-- Where the components are at the same stage, that is the stage of the product.

* `X₁`, `X₂`: the states of the two components
* `stage₁`, `stage₂`: their stage maps
* `bad`: the value at pairs at different stages
* `x`: a pair of states
* `h`: the hypothesis `stage₁ x.1 = stage₂ x.2`

The result is `syncProdStage stage₁ stage₂ bad x = stage₁ x.1`. -/
theorem syncProdStage_of_eq {X₁ X₂ : Type} {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ} {bad : ℕ}
    {x : X₁ × X₂} (h : stage₁ x.1 = stage₂ x.2) :
    syncProdStage stage₁ stage₂ bad x = stage₁ x.1 := by
  unfold syncProdStage
  split
  · rfl
  · exact absurd h ‹_›

/-- A round of the product starts only where a round starts in both components.

* `X₁`, `X₂`: the states of the two components
* `stage₁`, `stage₂`: their stage maps
* `bad`: the value at pairs at different stages
* `x`: a pair of states
* `hb`: the hypothesis `bad ≠ 0`
* `h`: the hypothesis that the product's stage at `x` is 0

The result is `stage₁ x.1 = stage₂ x.2 ∧ stage₁ x.1 = 0`. -/
theorem syncProdStage_eq_zero {X₁ X₂ : Type} {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ} {bad : ℕ}
    {x : X₁ × X₂} (hb : bad ≠ 0) (h : syncProdStage stage₁ stage₂ bad x = 0) :
    stage₁ x.1 = stage₂ x.2 ∧ stage₁ x.1 = 0 := by
  unfold syncProdStage at h
  split at h
  · exact ⟨‹_›, h⟩
  · exact absurd h hb

namespace EventGameForm

variable {S₁ S₂ : GameSig} {X₁ X₂ K : Type}

/-- **The synchronous product of two event game forms with synchronous rounds, along a matching
of the movers** (ruling 39): both components make their sub-move of the same stage at once.  The
information of a mover `i` is the pair of the information of `i` in the first component and of
its match `μ i` in the second.  The stage maps are arguments, because a state in which the
components are at different stages must have no draw.  The product is a partial operation,
considered at pairs of states with the same time horizon (`EventGameForm.HasHorizon`); at other
pairs it stops as soon as one component stops.  The law of the waiting time of a move is that of
the move of the first component: in the Round domain the two laws agree; outside it the choice
is arbitrary (`notes/model-design.md`, Section 2.11).

* `S₁`, `S₂`, `X₁`, `X₂`, `K`: the signatures, the states of the two forms and the scalars
* `[Semiring K]`: the arithmetic of the weights
* `G₁`, `G₂`: the two forms (with laws of the finite family)
* `μ`: the match in `S₂` of each mover of `S₁`
* `stage₁`, `stage₂`: the stage maps of the two forms

The result is an event game form over `S₁.prod S₂` on the pairs of states. -/
def syncProd [Semiring K] (G₁ : EventGameForm S₁ X₁ K) (G₂ : EventGameForm S₂ X₂ K)
    (μ : S₁.M → S₂.M) (stage₁ : X₁ → ℕ) (stage₂ : X₂ → ℕ) :
    EventGameForm (S₁.prod S₂) (X₁ × X₂) K where
  info := fun i x => (G₁.info i x.1, G₂.info (μ i) x.2)
  pre := fun x =>
    if stage₁ x.1 = stage₂ x.2 then
      ((G₁.pre x.1).prod (G₂.pre x.2)).map fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
    else FinDist.zero
  land := fun e y a => (G₁.land e.1 y.1 a.1).prod (G₂.land e.2 y.2 a.2)
  hold := fun m => G₁.hold ⟨m.src.1, m.e.1, m.y.1, m.a.1, m.dst.1⟩
  wp := fun e y => G₁.wp e.1 y.1 && G₂.wp e.2 y.2
  rank := fun x => G₁.rank x.1 + G₂.rank x.2

/-- **The owners of simultaneous draws are matched**: at two states at the same stage, a draw of
the first form and a draw of the second have owners `i` and `μ i`.  The menu of a move of the
product reads the information of the owner of the first event type and of its match; under this
property it is the product of the two menus at every draw.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`: the signatures, the states of the two forms and the scalars
* `[Zero K]`: the 0 that "charged" refers to
* `G₁`, `G₂`: the two forms
* `μ`: the matching
* `stage₁`, `stage₂`: the stage maps

The result is a proposition. -/
def OwnersMatch [Zero K] (G₁ : EventGameForm S₁ X₁ K) (G₂ : EventGameForm S₂ X₂ K)
    (μ : S₁.M → S₂.M) (stage₁ : X₁ → ℕ) (stage₂ : X₂ → ℕ) : Prop :=
  ∀ x₁ x₂ p₁ p₂, stage₁ x₁ = stage₂ x₂ → (G₁.pre x₁).Charges p₁ → (G₂.pre x₂).Charges p₂ →
    S₂.owner p₂.1 = μ (S₁.owner p₁.1)

end EventGameForm

/-- The mover of the sub-move of a stage in an image `RoundForm.toGame`: the robot, then the
humans in their order, then chance.

* `n`: the number of humans

The result is a function from stages to movers: 0 gives the robot, `k + 1` human `k` for
`k < n`, chance after. -/
def RoundMover.atStage (n : ℕ) : ℕ → RoundMover n
  | 0 => .robot
  | k + 1 => if h : k < n then .human ⟨k, h⟩ else .chance

namespace RoundForm

variable {n : ℕ} {St Ar Ah K : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- In an image `toGame` the event type of a draw, which is its owner, is given by the stage.

* `n`, `St`, `Ar`, `Ah`, `K`: the number of humans, the states, the robot's and the humans'
  actions, and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality (section
  variables)
* `[Semiring K]`: the arithmetic of the weights
* `F`: the form
* `x`: a state of the image
* `p`: a draw
* `hp`: the hypothesis that `F.toGame.pre x` charges `p`

The result is `p.1 = RoundMover.atStage n x.stage`. -/
theorem toGame_pre_fst [Semiring K] (F : RoundForm n St Ar Ah K) {x : RoundState St Ar Ah}
    {p : F.sig.E × RoundState St Ar Ah} (hp : (F.toGame.pre x).Charges p) :
    p.1 = RoundMover.atStage n x.stage := by
  cases x with
  | round s =>
    have h : (if F.terminal s then FinDist.zero
        else FinDist.pure ((RoundMover.robot : RoundMover n), RoundState.round s)).Charges p := hp
    split at h
    · obtain ⟨w, hw, -⟩ := h
      cases hw
    · rw [FinDist.Charges.of_pure h]
      rfl
  | mid s ar as =>
    have h : (if F.validMid s ar as then
          if h : as.length < n then
            FinDist.pure ((RoundMover.human ⟨as.length, h⟩ : RoundMover n), RoundState.mid s ar as)
          else FinDist.pure ((RoundMover.chance : RoundMover n), RoundState.mid s ar as)
        else FinDist.zero).Charges p := hp
    split at h
    · split at h
      · rename_i hlt
        rw [FinDist.Charges.of_pure h]
        simp [RoundMover.atStage, RoundState.stage, hlt]
      · rename_i hlt
        rw [FinDist.Charges.of_pure h]
        simp [RoundMover.atStage, RoundState.stage, hlt]
    · obtain ⟨w, hw, -⟩ := h
      cases hw

/-- **In the images of two forms with the same number of humans the owners of simultaneous draws
are matched by the identity**: the hypothesis on the owners in the statements on the product
holds for the images of `toGame`.

* `n`, `St`, `Ar`, `Ah`, `K`: the number of humans, the states and actions of the first form,
  and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality (section
  variables)
* `[Semiring K]`: the arithmetic of the weights
* `St'`, `Ar'`, `Ah'`: the states and actions of the second form
* `[DecidableEq St']`, `[DecidableEq Ar']`, `[DecidableEq Ah']`: their decidable equality
* `F₁`, `F₂`: the two forms

The result is `OwnersMatch` of the two images with `id` and the stage maps `RoundState.stage`. -/
theorem toGame_ownersMatch [Semiring K] {St' Ar' Ah' : Type} [DecidableEq St'] [DecidableEq Ar']
    [DecidableEq Ah'] (F₁ : RoundForm n St Ar Ah K) (F₂ : RoundForm n St' Ar' Ah' K) :
    F₁.toGame.OwnersMatch F₂.toGame id RoundState.stage RoundState.stage := by
  intro x₁ x₂ p₁ p₂ hst hp₁ hp₂
  show p₂.1 = p₁.1
  rw [toGame_pre_fst F₁ hp₁, toGame_pre_fst F₂ hp₂, hst]

end RoundForm

/-! ### On the general layer: the synchronous product of two records ((I7), (P8), (T8), (L5)) -/

section Prod

variable {S₁ S₂ : GameSig} {Γ₁ Γ₂ A₁ A₂ X₁ X₂ K : Type}

/-- **The pair of two meanings**: a pair of reach goals is attained where both are attained at
the same time (as printed in (I7)); a pair of sequence goals is the sequence of the pairs of
cells, cut to the shorter of the two; a pair of goals of different kinds is never attained.

* `X₁`, `X₂`: the states of the two components

The result is a function of two meanings, giving a meaning on `X₁ × X₂`. -/
def Meaning.prod : Meaning X₁ → Meaning X₂ → Meaning (X₁ × X₂)
  | .reach t₁, .reach t₂ => .reach fun x => t₁ x.1 && t₂ x.2
  | .waypoints c₁, .waypoints c₂ =>
      .waypoints (List.zipWith (fun a b => fun x : X₁ × X₂ => a x.1 && b x.2) c₁ c₂)
  | _, _ => .reach fun _ => false

/-- **The product of two goal sets**: a goal is a pair of goals, with the pair of the meanings,
the aims paired in their order, and the product of the volumes (Section 8.4).

* `Γ₁`, `Γ₂`, `A₁`, `A₂`, `X₁`, `X₂`, `K`: the goal labels, aims and states of the two goal
  sets, and the scalars
* `[Mul K]`: the product of volumes
* `𝒢₁`, `𝒢₂`: the two goal sets

The result is a goal set on `X₁ × X₂` with labels `Γ₁ × Γ₂` and aims `A₁ × A₂`. -/
def GoalSet.prod [Mul K] (𝒢₁ : GoalSet Γ₁ A₁ X₁ K) (𝒢₂ : GoalSet Γ₂ A₂ X₂ K) :
    GoalSet (Γ₁ × Γ₂) (A₁ × A₂) (X₁ × X₂) K where
  carrier := fun g => 𝒢₁.carrier g.1 ∧ 𝒢₂.carrier g.2
  meaning := fun g => (𝒢₁.meaning g.1).prod (𝒢₂.meaning g.2)
  aims := fun g => (𝒢₁.aims g.1).zip (𝒢₂.aims g.2)
  volume := fun g => 𝒢₁.volume g.1 * 𝒢₂.volume g.2

/-- The product of two listed goal sets is listed: the pairs of goals, a pair attained where
both are attained at the same time, with the product of the volumes.

* `Γ₁`, `Γ₂`, `X₁`, `X₂`, `K`: the goal labels and states of the two goal sets, and the scalars
* `[Mul K]`: the product of volumes
* `goals₁`, `target₁`, `volume₁`: the data of the first listed goal set
* `goals₂`, `target₂`, `volume₂`: the data of the second

The result is the equality of the product with the listed goal set of the pairs. -/
theorem GoalSet.listed_prod [Mul K] (goals₁ : List Γ₁) (target₁ : Γ₁ → X₁ → Bool)
    (volume₁ : Γ₁ → K) (goals₂ : List Γ₂) (target₂ : Γ₂ → X₂ → Bool) (volume₂ : Γ₂ → K) :
    (GoalSet.listed goals₁ target₁ volume₁).prod (GoalSet.listed goals₂ target₂ volume₂)
      = GoalSet.listed (goals₁.product goals₂) (fun g x => target₁ g.1 x.1 && target₂ g.2 x.2)
          (fun g => volume₁ g.1 * volume₂ g.2) := by
  simp only [GoalSet.prod, GoalSet.listed, Meaning.prod, GoalSet.mk.injEq, GoalFamily.mk.injEq]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · funext ⟨g₁, g₂⟩
    exact propext List.pair_mem_product.symm
  · trivial
  · funext g
    rfl
  · trivial

/-- **The product of two joint policies along a matching**, for the product of two records with
the own movers `own₁` and `own₂`: at a pair of event types whose owners are matched and both
believed players, two independent draws, each component's law reading the component's part of
the tuple of information states; at any other pair of event types the empty law.  The tuple of
the product is indexed by the movers of the first component: the first law reads the first parts
of its entries, and the second law reads, for a believed player `j` of the second component, the
second part of the entry of `κ j`.

* `S₁`, `S₂`, `K`: the two signatures and the scalars
* `[Mul K]`: the products of weights
* `μ`: the match in `S₂` of each mover of `S₁`
* `κ`: the map back
* `own₁`, `own₂`: the own movers of the two records
* `τ₁`, `τ₂`: the two joint policies

The result is a joint policy of `S₁.prod S₂`. -/
def InfoPolicy.prod [Mul K] (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (own₁ : S₁.M → Bool)
    (own₂ : S₂.M → Bool) (τ₁ : InfoPolicy S₁ K) (τ₂ : InfoPolicy S₂ K) :
    InfoPolicy (S₁.prod S₂) K := fun e t =>
  if S₂.owner e.2 = μ (S₁.owner e.1) ∧ believed S₁ own₁ (S₁.owner e.1) = true ∧
      believed S₂ own₂ (S₂.owner e.2) = true then
    (τ₁ e.1 fun i => if believed S₁ own₁ i = true then (t i).map Prod.fst else none).prod
      (τ₂ e.2 fun j => if believed S₂ own₂ j = true then (t (κ j)).map Prod.snd else none)
  else FinDist.zero

/-- **The lift of a product of joint policies is the product of the lifts**, at the pairs of
event types whose owners are matched and both believed players, for a matching of the movers:
in the product of two forms each component's law reads the tuple of the information states of
its own believed players.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`: the signatures, the states of the two forms and the scalars
* `[Semiring K]`: the arithmetic of the weights
* `G₁`, `G₂`: the two forms
* `stage₁`, `stage₂`: their stage maps
* `μ`, `κ`: the matching and the map back
* `hμ`: the hypothesis that they form a matching
* `own₁`, `own₂`: the own movers of the two records
* `τ₁`, `τ₂`: the two joint policies
* `e`: a pair of event types
* `y`: a pair of pre-event states

The result is the equality of the lifted product policy at `(e, y)` with the product of the two
lifts where the owners are matched and believed, and the empty law elsewhere. -/
theorem EventGameForm.liftInfo_syncProd [Semiring K] (G₁ : EventGameForm S₁ X₁ K)
    (G₂ : EventGameForm S₂ X₂ K) (stage₁ : X₁ → ℕ) (stage₂ : X₂ → ℕ) {μ : S₁.M → S₂.M}
    {κ : S₂.M → S₁.M} (hμ : GameSig.IsMatching S₁ S₂ μ κ) (own₁ : S₁.M → Bool)
    (own₂ : S₂.M → Bool) (τ₁ : InfoPolicy S₁ K) (τ₂ : InfoPolicy S₂ K) (e : (S₁.prod S₂).E)
    (y : X₁ × X₂) :
    (G₁.syncProd G₂ μ stage₁ stage₂).liftInfo
        (believed (S₁.prod S₂) fun i => own₁ i && own₂ (μ i))
        (InfoPolicy.prod μ κ own₁ own₂ τ₁ τ₂) e y
      = if S₂.owner e.2 = μ (S₁.owner e.1) ∧ believed S₁ own₁ (S₁.owner e.1) = true ∧
            believed S₂ own₂ (S₂.owner e.2) = true then
          (G₁.liftInfo (believed S₁ own₁) τ₁ e.1 y.1).prod
            (G₂.liftInfo (believed S₂ own₂) τ₂ e.2 y.2)
        else FinDist.zero := by
  have h1 : (fun i => if believed S₁ own₁ i = true then
        ((G₁.syncProd G₂ μ stage₁ stage₂).infoTuple
          (believed (S₁.prod S₂) fun i => own₁ i && own₂ (μ i)) y i).map Prod.fst
        else none) = G₁.infoTuple (believed S₁ own₁) y.1 := by
    funext i
    by_cases hi : believed S₁ own₁ i = true
    · have hk : S₁.kind i = Kind.player ∧ own₁ i = false := by simpa [believed] using hi
      simp [EventGameForm.infoTuple, believed, GameSig.prod, hk.1, hk.2,
        EventGameForm.syncProd]
    · simp [EventGameForm.infoTuple, hi]
  have h2 : (fun j => if believed S₂ own₂ j = true then
        ((G₁.syncProd G₂ μ stage₁ stage₂).infoTuple
          (believed (S₁.prod S₂) fun i => own₁ i && own₂ (μ i)) y (κ j)).map Prod.snd
        else none) = G₂.infoTuple (believed S₂ own₂) y.2 := by
    funext j
    by_cases hj : believed S₂ own₂ j = true
    · have hk : S₂.kind j = Kind.player ∧ own₂ j = false := by simpa [believed] using hj
      have hb : μ (κ j) = j := hμ.to_back j hk.1
      have hκ : S₁.kind (κ j) = Kind.player := by rw [← hμ.kind_eq (κ j), hb, hk.1]
      simp [EventGameForm.infoTuple, believed, GameSig.prod, hκ, hb, hk.1, hk.2,
        EventGameForm.syncProd]
    · simp [EventGameForm.infoTuple, hj]
  show (if S₂.owner e.2 = μ (S₁.owner e.1) ∧ believed S₁ own₁ (S₁.owner e.1) = true ∧
        believed S₂ own₂ (S₂.owner e.2) = true then
      (τ₁ e.1 fun i => if believed S₁ own₁ i = true then
          ((G₁.syncProd G₂ μ stage₁ stage₂).infoTuple
            (believed (S₁.prod S₂) fun i => own₁ i && own₂ (μ i)) y i).map Prod.fst
          else none).prod
        (τ₂ e.2 fun j => if believed S₂ own₂ j = true then
          ((G₁.syncProd G₂ μ stage₁ stage₂).infoTuple
            (believed (S₁.prod S₂) fun i => own₁ i && own₂ (μ i)) y (κ j)).map Prod.snd
          else none)
    else FinDist.zero) = _
  rw [h1, h2]
  rfl

/-- **The record of a synchronous product along a matching**: a mover is the modeller's own if
it is own in the first component and its match is own in the second; a human counts at a pair of
states if it counts at the first state and its match counts at the second; a goal of `h` is a
pair of a goal of `h` and a goal of its match (`GoalSet.prod`); the believed joint policies are
products (`InfoPolicy.prod`); the weight of a player is its weight in the first component (a
matched pair stands for one group of humans; ruling 58).

* `S₁`, `S₂`: the two signatures
* `Γ₁`, `Γ₂`, `A₁`, `A₂`, `X₁`, `X₂`, `K`: the goal labels, aims and states of the two records,
  and the scalars
* `[Mul K]`: the products of weights and volumes
* `μ`: the match in `S₂` of each mover of `S₁`
* `κ`: the map back
* `H₁`, `H₂`: the two records

The result is a record of the product. -/
def HumanModel.prod [Mul K] (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M)
    (H₁ : HumanModel S₁ (GoalSet Γ₁ A₁ X₁ K) A₁ X₁ K)
    (H₂ : HumanModel S₂ (GoalSet Γ₂ A₂ X₂ K) A₂ X₂ K) :
    HumanModel (S₁.prod S₂) (GoalSet (Γ₁ × Γ₂) (A₁ × A₂) (X₁ × X₂) K) (A₁ × A₂) (X₁ × X₂) K where
  own := fun i => H₁.own i && H₂.own (μ i)
  relevant := fun x => (H₁.relevant x.1).filter fun h => decide (μ h ∈ H₂.relevant x.2)
  goals := fun i => (H₁.goals i).prod (H₂.goals (μ i))
  cond := fun i a => InfoPolicy.prod μ κ H₁.own H₂.own (H₁.cond i a.1) (H₂.cond (μ i) a.2)
  joint := InfoPolicy.prod μ κ H₁.own H₂.own H₁.joint H₂.joint
  weight := H₁.weight

/-- With unit weights in the first component the product has unit weights (ruling 58).

* `S₁`, `S₂`: the two signatures
* `Γ₁`, `Γ₂`, `A₁`, `A₂`, `X₁`, `X₂`, `K`: as in `HumanModel.prod`
* `[Mul K]`, `[One K]`: the products and the weight 1
* `μ`, `κ`: the matching and the map back
* `H₁`, `H₂`: the two records
* `h₁`: the hypothesis that `H₁` has unit weights

The result is `(HumanModel.prod μ κ H₁ H₂).UnitWeights`. -/
theorem HumanModel.prod_unitWeights [Mul K] [One K] {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M}
    {H₁ : HumanModel S₁ (GoalSet Γ₁ A₁ X₁ K) A₁ X₁ K}
    {H₂ : HumanModel S₂ (GoalSet Γ₂ A₂ X₂ K) A₂ X₂ K} (h₁ : H₁.UnitWeights) :
    (HumanModel.prod μ κ H₁ H₂).UnitWeights :=
  fun x h hh => h₁ x.1 h (List.mem_filter.1 hh).1

/-- **The world model of a synchronous product**: the product of the two forms along the
matching, with the product of the two weights on the states (Section 8.4).

* `S₁`, `S₂`, `X₁`, `X₂`, `K`: the signatures, the states and the scalars
* `[Semiring K]`: the arithmetic of the weights
* `W₁`, `W₂`: the two world models
* `μ`: the matching
* `stage₁`, `stage₂`: the stage maps

The result is a world model on the pairs of states. -/
def WorldModel.syncProd [Semiring K] (W₁ : WorldModel S₁ X₁ K) (W₂ : WorldModel S₂ X₂ K)
    (μ : S₁.M → S₂.M) (stage₁ : X₁ → ℕ) (stage₂ : X₂ → ℕ) :
    WorldModel (S₁.prod S₂) (X₁ × X₂) K :=
  { W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂ with
    importance := W₁.importance.prod W₂.importance }

end Prod

/-! ### Moves of the product, and the matching of the owners in the Round domain -/

/-- A draw of the product is a pair of draws of the components, made at a common stage.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`: the signatures, the states and the scalars
* `[Semiring K]`: the arithmetic of the weights
* `G₁`, `G₂`: the two forms
* `μ`: the matching
* `stage₁`, `stage₂`: the stage maps
* `x`: a pair of states
* `p`: a draw of the product
* `hp`: the hypothesis that the product charges `p` at `x`

The result is the equality of the stages and the two component draws being charged. -/
theorem EventGameForm.syncProd_pre_charges {S₁ S₂ : GameSig} {X₁ X₂ K : Type} [Semiring K]
    (G₁ : EventGameForm S₁ X₁ K) (G₂ : EventGameForm S₂ X₂ K) (μ : S₁.M → S₂.M)
    (stage₁ : X₁ → ℕ) (stage₂ : X₂ → ℕ) {x : X₁ × X₂} {p : (S₁.prod S₂).E × (X₁ × X₂)}
    (hp : ((G₁.syncProd G₂ μ stage₁ stage₂).pre x).Charges p) :
    stage₁ x.1 = stage₂ x.2 ∧ (G₁.pre x.1).Charges (p.1.1, p.2.1) ∧
      (G₂.pre x.2).Charges (p.1.2, p.2.2) := by
  have hst : stage₁ x.1 = stage₂ x.2 := by
    by_contra hne
    obtain ⟨w, hw, -⟩ := hp
    simp [EventGameForm.syncProd, hne, FinDist.zero] at hw
  have hpre' : (((G₁.pre x.1).prod (G₂.pre x.2)).map fun q =>
      (((q.1.1, q.2.1) : (S₁.prod S₂).E), (q.1.2, q.2.2))).Charges p := by
    have h := hp
    simp only [EventGameForm.syncProd, hst, ↓reduceIte] at h
    exact h
  obtain ⟨q, hq, hqe⟩ := FinDist.charges_map_iff.1 hpre'
  obtain ⟨hq1, hq2⟩ := FinDist.Charges.of_prod hq
  have hqe' : ((q.1.1, q.2.1), (q.1.2, q.2.2)) = (p.1, p.2) := hqe
  obtain ⟨he, hy⟩ := Prod.mk.inj hqe'
  refine ⟨hst, ?_, ?_⟩
  · rw [← he, ← hy]; exact hq1
  · rw [← he, ← hy]; exact hq2

/-- The menu of the product at a pair of event types whose owners are matched is the product of
the two menus.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`: the signatures, the states and the scalars
* `[Semiring K]`: the arithmetic of the weights
* `G₁`, `G₂`: the two forms
* `μ`: the matching
* `stage₁`, `stage₂`: the stage maps
* `e`: a pair of event types
* `y`: a pair of pre-event states
* `ho`: the hypothesis that the owner of `e.2` is the match of the owner of `e.1`

The result is the equality of the menu with the product of the two menus. -/
theorem EventGameForm.syncProd_menuAt {S₁ S₂ : GameSig} {X₁ X₂ K : Type} [Semiring K]
    (G₁ : EventGameForm S₁ X₁ K) (G₂ : EventGameForm S₂ X₂ K) (μ : S₁.M → S₂.M)
    (stage₁ : X₁ → ℕ) (stage₂ : X₂ → ℕ) {e : (S₁.prod S₂).E} (y : X₁ × X₂)
    (ho : S₂.owner e.2 = μ (S₁.owner e.1)) :
    (G₁.syncProd G₂ μ stage₁ stage₂).menuAt e y
      = (G₁.menuAt e.1 y.1).product (G₂.menuAt e.2 y.2) := by
  show (S₁.menu e.1 (G₁.info (S₁.owner e.1) y.1)).product
      (S₂.menu e.2 (G₂.info (μ (S₁.owner e.1)) y.2))
    = (S₁.menu e.1 (G₁.info (S₁.owner e.1) y.1)).product
      (S₂.menu e.2 (G₂.info (S₂.owner e.2) y.2))
  rw [ho]

/-- A move of the product is a pair of moves of the components, made at a common stage, if the
owners of simultaneous draws are matched.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`: the signatures, the states and the scalars
* `[Semiring K]`: the arithmetic of the weights
* `G₁`, `G₂`: the two forms
* `μ`: the matching
* `stage₁`, `stage₂`: the stage maps
* `hμ`: the hypothesis `OwnersMatch`
* `m`: a move of the product
* `hm`: the hypothesis that `m` is a move of the product

The result is the equality of the stages at the source and the two component moves. -/
theorem EventGameForm.syncProd_isMove {S₁ S₂ : GameSig} {X₁ X₂ K : Type} [Semiring K]
    (G₁ : EventGameForm S₁ X₁ K) (G₂ : EventGameForm S₂ X₂ K) {μ : S₁.M → S₂.M}
    (stage₁ : X₁ → ℕ) (stage₂ : X₂ → ℕ) (hμ : G₁.OwnersMatch G₂ μ stage₁ stage₂)
    {m : Move (S₁.prod S₂) (X₁ × X₂)} (hm : (G₁.syncProd G₂ μ stage₁ stage₂).IsMove m) :
    stage₁ m.src.1 = stage₂ m.src.2 ∧ G₁.IsMove ⟨m.src.1, m.e.1, m.y.1, m.a.1, m.dst.1⟩ ∧
      G₂.IsMove ⟨m.src.2, m.e.2, m.y.2, m.a.2, m.dst.2⟩ := by
  obtain ⟨hpre, hmenu, hland⟩ := hm
  obtain ⟨hst, q1, q2⟩ := EventGameForm.syncProd_pre_charges G₁ G₂ μ stage₁ stage₂ hpre
  obtain ⟨hl1, hl2⟩ := FinDist.Charges.of_prod hland
  rw [EventGameForm.syncProd_menuAt G₁ G₂ μ stage₁ stage₂ m.y (hμ _ _ _ _ hst q1 q2)] at hmenu
  obtain ⟨hm1, hm2⟩ := List.pair_mem_product.1 hmenu
  exact ⟨hst, ⟨q1, hm1, hl1⟩, ⟨q2, hm2, hl2⟩⟩

/-- Where the components are at the same stage, the product is terminal exactly where one of
them is.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`: the signatures, the states and the scalars
* `[Semiring K]`: the arithmetic of the weights
* `G₁`, `G₂`: the two forms
* `μ`: the matching
* `stage₁`, `stage₂`: the stage maps
* `x`: a pair of states
* `hst`: the hypothesis `stage₁ x.1 = stage₂ x.2`

The result is the equality of the terminal flag with the disjunction of the two. -/
theorem EventGameForm.syncProd_isTerminal {S₁ S₂ : GameSig} {X₁ X₂ K : Type} [Semiring K]
    (G₁ : EventGameForm S₁ X₁ K) (G₂ : EventGameForm S₂ X₂ K) (μ : S₁.M → S₂.M)
    (stage₁ : X₁ → ℕ) (stage₂ : X₂ → ℕ) {x : X₁ × X₂} (hst : stage₁ x.1 = stage₂ x.2) :
    (G₁.syncProd G₂ μ stage₁ stage₂).isTerminal x
      = (G₁.isTerminal x.1 || G₂.isTerminal x.2) := by
  simp only [EventGameForm.isTerminal, EventGameForm.syncProd, hst, ↓reduceIte, FinDist.map,
    FinDist.prod, FinDist.bind]
  rcases (G₁.pre x.1).entries with _ | ⟨a, l⟩ <;> rcases (G₂.pre x.2).entries with _ | ⟨b, l'⟩ <;>
    simp

section RoundDomain

variable {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [Semiring K] [PartialOrder K]
  {W₁ : WorldModel S₁ X₁ K} {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
  {W₂ : WorldModel S₂ X₂ K} {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
  {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
  {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ} {μ : S₁.M → S₂.M}

/-- **In the Round domain the owners of simultaneous draws are matched** if the robot is matched
with the robot, the humans with the humans in their listed order, and the owners of simultaneous
chance draws with each other.  The last hypothesis is needed because `IsRound` admits several
movers of the kind chance; where each component has one, it says that `μ` matches the two.

* `S₁`, `S₂`, `Γ₁`, `Γ₂`, `X₁`, `X₂`, `K`: the signatures, the goal labels and the states of
  the two members, and the scalars
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of the laws
* `W₁`, `H₁`, `r₁`, `humans₁`, `stage₁`: the data of `IsRound` of the first member
* `W₂`, `H₂`, `r₂`, `humans₂`, `stage₂`: the data of `IsRound` of the second member
* `μ`: the match in the second signature of each mover of the first
* `h₁`, `h₂`: the hypotheses `IsRound` of the two members
* `hr`: the hypothesis `μ r₁ = r₂`
* `hh`: the hypothesis `humans₁.map μ = humans₂`
* `hc`: the hypothesis that the owners of simultaneous chance draws are matched

The result is `OwnersMatch` of the two forms. -/
theorem IsRound.ownersMatch (h₁ : IsRound W₁ H₁ r₁ humans₁ stage₁)
    (h₂ : IsRound W₂ H₂ r₂ humans₂ stage₂) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    (hc : ∀ x₁ x₂ p₁ p₂, (W₁.pre x₁).Charges p₁ → (W₂.pre x₂).Charges p₂ →
      stage₁ x₁ = humans₁.length + 1 → stage₂ x₂ = humans₁.length + 1 →
      S₂.owner p₂.1 = μ (S₁.owner p₁.1)) :
    W₁.toEventGameForm.OwnersMatch W₂.toEventGameForm μ stage₁ stage₂ := by
  intro x₁ x₂ p₁ p₂ hst hp₁ hp₂
  have hle := h₁.stage_le x₁ p₁ hp₁
  rcases Nat.eq_zero_or_pos (stage₁ x₁) with h0 | hpos
  · rw [h₁.owner_robot x₁ p₁ hp₁ h0, h₂.owner_robot x₂ p₂ hp₂ (hst ▸ h0), hr]
  · obtain ⟨k, hk⟩ : ∃ k, stage₁ x₁ = k + 1 := ⟨stage₁ x₁ - 1, by omega⟩
    by_cases hlt : k < humans₁.length
    · have e₁ := h₁.owner_human x₁ p₁ hp₁ k hk hlt
      have hlt₂ : k < humans₂.length := by rw [← hh, List.length_map]; exact hlt
      have e₂ := h₂.owner_human x₂ p₂ hp₂ k (hst ▸ hk) hlt₂
      rw [← hh, List.getElem?_map, e₁] at e₂
      exact (Option.some.inj e₂).symm
    · have hk' : stage₁ x₁ = humans₁.length + 1 := by omega
      exact hc x₁ x₂ p₁ p₂ hp₁ hp₂ hk' (hst ▸ hk')

/-- **The clause `hidden` of the Round domain holds for the product along a matching** (ruling
39): inside a round of the product nobody but the owner of a sub-move learns anything from it,
if different movers are matched with different movers and the owners of simultaneous draws are
matched.  A mover `i` other than the owner `o` learns nothing in the first component; its match
`μ i` learns nothing in the second, where the sub-move is owned by `μ o ≠ μ i`.  No hypothesis
on what an information state records is needed.

* `S₁`, `S₂`, `Γ₁`, `Γ₂`, `X₁`, `X₂`, `K`: the signatures, the goal labels and the states of
  the two members, and the scalars
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of the laws
* `W₁`, `H₁`, `r₁`, `humans₁`, `stage₁`: the data of `IsRound` of the first member
* `W₂`, `H₂`, `r₂`, `humans₂`, `stage₂`: the data of `IsRound` of the second member
* `μ`: the match in the second signature of each mover of the first
* `h₁`, `h₂`: the hypotheses `IsRound` of the two members
* `hn`: the hypothesis that the two members have as many humans
* `hinj`: the hypothesis that `μ` is injective
* `hμ`: the hypothesis `OwnersMatch`
* `i`: a mover of the product
* `m`: a move of the product
* `hm`: the hypothesis that `m` is a move of the product
* `hw`: the hypothesis that `m` is not a waypoint move
* `hi`: the hypothesis that `i` is not the owner of `m`

The result is the equality of the information of `i` at the landing and at the source of `m`. -/
theorem IsRound.prod_hidden (h₁ : IsRound W₁ H₁ r₁ humans₁ stage₁)
    (h₂ : IsRound W₂ H₂ r₂ humans₂ stage₂) (hn : humans₁.length = humans₂.length)
    (hinj : Function.Injective μ)
    (hμ : W₁.toEventGameForm.OwnersMatch W₂.toEventGameForm μ stage₁ stage₂)
    (i : (S₁.prod S₂).M) (m : Move (S₁.prod S₂) (X₁ × X₂))
    (hm : (W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).IsMove m)
    (hw : (W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).wp m.e m.y = false)
    (hi : i ≠ (S₁.prod S₂).owner m.e) :
    (W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).info i m.dst
      = (W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).info i m.src := by
  obtain ⟨hst, hm1, hm2⟩ :=
    EventGameForm.syncProd_isMove W₁.toEventGameForm W₂.toEventGameForm stage₁ stage₂ hμ hm
  have w1 := h₁.wp_iff m.src.1 (m.e.1, m.y.1) hm1.1
  have w2 := h₂.wp_iff m.src.2 (m.e.2, m.y.2) hm2.1
  have hk : ¬ stage₁ m.src.1 = humans₁.length + 1 := by
    intro hk
    have a : W₁.wp m.e.1 m.y.1 = true := w1.2 hk
    have b : W₂.wp m.e.2 m.y.2 = true := w2.2 (by rw [← hst, hk, hn])
    have hw' : (W₁.wp m.e.1 m.y.1 && W₂.wp m.e.2 m.y.2) = false := hw
    simp [a, b] at hw'
  have ho : S₂.owner m.e.2 = μ (S₁.owner m.e.1) := hμ _ _ _ _ hst hm1.1 hm2.1
  have hi₁ : i ≠ S₁.owner m.e.1 := hi
  have e1 : W₁.info i m.dst.1 = W₁.info i m.src.1 :=
    h₁.hidden i _ hm1 (Bool.eq_false_iff.2 fun h => hk (w1.1 h)) hi₁
  have e2 : W₂.info (μ i) m.dst.2 = W₂.info (μ i) m.src.2 :=
    h₂.hidden (μ i) _ hm2 (Bool.eq_false_iff.2 fun h => hk (by rw [hst, w2.1 h, hn]))
      (by rw [ho]; exact fun h => hi₁ (hinj h))
  show (W₁.info i m.dst.1, W₂.info (μ i) m.dst.2) = (W₁.info i m.src.1, W₂.info (μ i) m.src.2)
  rw [e1, e2]

end RoundDomain

section Closure

variable {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] {W₁ : WorldModel S₁ X₁ K}
  {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
  {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K} {r₁ : S₁.M} {r₂ : S₂.M}
  {humans₁ : List S₁.M} {humans₂ : List S₂.M} {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ}
  {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M}

/-- **The laws of the form hold for the product of two members of the Round domain**, where the
owners of simultaneous draws are matched and a mover is matched with a mover of its kind.  The
menu of a draw of the product is the product of the two menus, because the owners are matched;
a chance draw of the product has a single action, because both chance draws have one.

* `S₁`, `S₂`, `Γ₁`, `Γ₂`, `X₁`, `X₂`, `K`: the signatures, the goal labels and the states of
  the two members, and the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `W₁`, `H₁`, `r₁`, `humans₁`, `stage₁`: the data of `IsRound` of the first member
* `W₂`, `H₂`, `r₂`, `humans₂`, `stage₂`: the data of `IsRound` of the second member
* `μ`: the match in the second signature of each mover of the first
* `h₁`, `h₂`: the hypotheses `IsRound` of the two members
* `hk`: the hypothesis that `μ` keeps the kind of every mover
* `hμ`: the hypothesis `OwnersMatch`

The result is the laws `WF` of the product form. -/
theorem IsRound.prod_gameWF (h₁ : IsRound W₁ H₁ r₁ humans₁ stage₁)
    (h₂ : IsRound W₂ H₂ r₂ humans₂ stage₂) (hk : ∀ i, S₂.kind (μ i) = S₁.kind i)
    (hμ : W₁.toEventGameForm.OwnersMatch W₂.toEventGameForm μ stage₁ stage₂) :
    (W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).WF := by
  have g₁ := h₁.gameWF
  have g₂ := h₂.gameWF
  refine ⟨fun x => ?_, fun x => ?_, fun x p hp => ?_, fun x p hp hc => ?_,
    fun x p hp a ha => ?_, fun m hm => ?_, fun m hm => ?_⟩
  · show (if stage₁ x.1 = stage₂ x.2 then
        ((W₁.pre x.1).prod (W₂.pre x.2)).map fun p =>
          (((p.1.1, p.2.1) : (S₁.prod S₂).E), (p.1.2, p.2.2))
      else FinDist.zero).NonNeg
    split
    · exact (FinDist.NonNeg.prod (g₁.pre_nonneg x.1) (g₂.pre_nonneg x.2)).map _
    · intro p hp
      simp [FinDist.zero] at hp
  · by_cases hst : stage₁ x.1 = stage₂ x.2
    · rw [EventGameForm.syncProd_isTerminal _ _ _ _ _ hst]
      rcases g₁.pre_mass x.1 with t1 | m1
      · left; simp [t1]
      · rcases g₂.pre_mass x.2 with t2 | m2
        · left; simp [t2]
        · right
          have hp : (((W₁.pre x.1).prod (W₂.pre x.2)).map fun p =>
              (((p.1.1, p.2.1) : (S₁.prod S₂).E), (p.1.2, p.2.2))).IsProb :=
            (FinDist.IsProb.prod ⟨g₁.pre_nonneg x.1, m1⟩ ⟨g₂.pre_nonneg x.2, m2⟩).map _
          show (if stage₁ x.1 = stage₂ x.2 then
              ((W₁.pre x.1).prod (W₂.pre x.2)).map fun p =>
                (((p.1.1, p.2.1) : (S₁.prod S₂).E), (p.1.2, p.2.2))
            else FinDist.zero).mass = 1
          rw [ite_eq_left_of_eq_true _ _ (eq_true hst)]
          exact hp.2
    · left
      simp [EventGameForm.isTerminal, EventGameForm.syncProd, hst, FinDist.zero]
  · obtain ⟨hst, c1, c2⟩ := EventGameForm.syncProd_pre_charges _ _ _ _ _ hp
    rw [EventGameForm.syncProd_menuAt _ _ _ _ _ _ (hμ _ _ _ _ hst c1 c2)]
    obtain ⟨n1, d1⟩ := g₁.menu_ok x.1 _ c1
    obtain ⟨n2, d2⟩ := g₂.menu_ok x.2 _ c2
    refine ⟨?_, d1.product d2⟩
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ n1
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ n2
    exact List.ne_nil_of_mem (List.pair_mem_product.2 ⟨ha, hb⟩)
  · obtain ⟨hst, c1, c2⟩ := EventGameForm.syncProd_pre_charges _ _ _ _ _ hp
    have ho : S₂.owner p.1.2 = μ (S₁.owner p.1.1) := hμ _ _ _ _ hst c1 c2
    have hc₁ : S₁.kind (S₁.owner p.1.1) = Kind.chance := hc
    have hc₂ : S₂.kind (S₂.owner p.1.2) = Kind.chance := by rw [ho, hk, hc₁]
    have l1 : (W₁.menuAt p.1.1 p.2.1).length = 1 := g₁.chance_forced x.1 _ c1 hc₁
    have l2 : (W₂.menuAt p.1.2 p.2.2).length = 1 := g₂.chance_forced x.2 _ c2 hc₂
    calc ((W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).menuAt p.1 p.2).length
        = ((W₁.menuAt p.1.1 p.2.1).product (W₂.menuAt p.1.2 p.2.2)).length :=
          congrArg List.length (EventGameForm.syncProd_menuAt _ _ _ _ _ _ ho)
      _ = (W₁.menuAt p.1.1 p.2.1).length * (W₂.menuAt p.1.2 p.2.2).length :=
          List.length_product _ _
      _ = 1 := by rw [l1, l2]
  · obtain ⟨hst, c1, c2⟩ := EventGameForm.syncProd_pre_charges _ _ _ _ _ hp
    rw [EventGameForm.syncProd_menuAt _ _ _ _ _ _ (hμ _ _ _ _ hst c1 c2)] at ha
    obtain ⟨ha1, ha2⟩ := List.pair_mem_product.1 ha
    exact FinDist.IsProb.prod (g₁.land_prob x.1 _ c1 a.1 ha1) (g₂.land_prob x.2 _ c2 a.2 ha2)
  · obtain ⟨-, hm1, hm2⟩ :=
      EventGameForm.syncProd_isMove W₁.toEventGameForm W₂.toEventGameForm stage₁ stage₂ hμ hm
    exact Nat.add_lt_add (g₁.rank_lt _ hm1) (g₂.rank_lt _ hm2)
  · obtain ⟨-, hm1, -⟩ :=
      EventGameForm.syncProd_isMove W₁.toEventGameForm W₂.toEventGameForm stage₁ stage₂ hμ hm
    exact g₁.hold_wf _ hm1

/-- **The product of two joint policies that are policies on the believed players is a policy on
the believed players of the product**, for two members of the Round domain and a matching of their
movers that sends the robot to the robot.  At a draw of a believed player of the product both
owners are believed players of their components, so the law is the product of two
probabilities; and an action that the product charges lies on both menus.

* `S₁`, `S₂`, `Γ₁`, `Γ₂`, `X₁`, `X₂`, `K`: the signatures, the goal labels and the states of
  the two members, and the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `W₁`, `H₁`, `r₁`, `humans₁`, `stage₁`: the data of `IsRound` of the first member
* `W₂`, `H₂`, `r₂`, `humans₂`, `stage₂`: the data of `IsRound` of the second member
* `μ`: the match in the second signature of each mover of the first
* `κ`: the map back
* `h₁`, `h₂`: the hypotheses `IsRound` of the two members
* `hmk`: the hypothesis that `μ`, `κ` form a matching
* `hr`: the hypothesis `μ r₁ = r₂`
* `hμ`: the hypothesis `OwnersMatch`
* `τ₁`, `τ₂`: the two joint policies
* `hτ₁`, `hτ₂`: the hypotheses that they are policies on the believed players

The result is that `InfoPolicy.prod μ κ H₁.own H₂.own τ₁ τ₂` is a policy on the believed players
of the product. -/
theorem IsRound.prod_isPolicyOn (h₁ : IsRound W₁ H₁ r₁ humans₁ stage₁)
    (h₂ : IsRound W₂ H₂ r₂ humans₂ stage₂) (hmk : GameSig.IsMatching S₁ S₂ μ κ) (hr : μ r₁ = r₂)
    (hμ : W₁.toEventGameForm.OwnersMatch W₂.toEventGameForm μ stage₁ stage₂)
    {τ₁ : InfoPolicy S₁ K} {τ₂ : InfoPolicy S₂ K}
    (hτ₁ : τ₁.IsPolicyOn W₁.toEventGameForm (believed S₁ H₁.own))
    (hτ₂ : τ₂.IsPolicyOn W₂.toEventGameForm (believed S₂ H₂.own)) :
    (InfoPolicy.prod μ κ H₁.own H₂.own τ₁ τ₂).IsPolicyOn
      (W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂)
      (believed (S₁.prod S₂) fun i => H₁.own i && H₂.own (μ i)) := by
  refine ⟨fun e _ y a ha => ?_, fun x p hp hb _ => ?_⟩
  · rw [EventGameForm.liftInfo_syncProd _ _ _ _ hmk] at ha
    split at ha
    · rename_i hc
      obtain ⟨ho, hb1, hb2⟩ := hc
      obtain ⟨c1, c2⟩ := FinDist.Charges.of_prod ha
      rw [EventGameForm.syncProd_menuAt _ _ _ _ _ _ ho]
      exact List.pair_mem_product.2 ⟨hτ₁.onMenu e.1 hb1 y.1 a.1 c1, hτ₂.onMenu e.2 hb2 y.2 a.2 c2⟩
    · obtain ⟨w, hw, -⟩ := ha
      cases hw
  · obtain ⟨hst, c1, c2⟩ := EventGameForm.syncProd_pre_charges _ _ _ _ _ hp
    have ho : S₂.owner p.1.2 = μ (S₁.owner p.1.1) := hμ _ _ _ _ hst c1 c2
    have hb' : believed (S₁.prod S₂) (fun i => H₁.own i && H₂.own (μ i)) (S₁.owner p.1.1)
        = true := hb
    have hkp : S₁.kind (S₁.owner p.1.1) = Kind.player := by
      have h := hb'
      simp only [believed, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    have hne : S₁.owner p.1.1 ≠ r₁ := by
      intro h
      have h' := hb'
      simp only [believed, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        Bool.and_eq_false_iff] at h'
      rcases h'.2 with h0 | h0
      · have h1 : H₁.own (S₁.owner p.1.1) = true := (h₁.robot _).2 h
        rw [h1] at h0
        exact Bool.noConfusion h0
      · have h2 : H₂.own (μ (S₁.owner p.1.1)) = true := (h₂.robot _).2 (by rw [h, hr])
        rw [h2] at h0
        exact Bool.noConfusion h0
    have hb1 : believed S₁ H₁.own (S₁.owner p.1.1) = true := by
      have ho₁ : H₁.own (S₁.owner p.1.1) = false :=
        Bool.eq_false_iff.2 fun h => hne ((h₁.robot _).1 h)
      simp [believed, hkp, ho₁]
    have hb2 : believed S₂ H₂.own (S₂.owner p.1.2) = true := by
      have hk₂ : S₂.kind (μ (S₁.owner p.1.1)) = Kind.player := by rw [hmk.kind_eq, hkp]
      have ho₂ : H₂.own (μ (S₁.owner p.1.1)) = false :=
        Bool.eq_false_iff.2 fun h =>
          hne (hmk.injective (((h₂.robot _).1 h).trans hr.symm))
      rw [ho]
      simp [believed, hk₂, ho₂]
    rw [EventGameForm.liftInfo_syncProd _ _ _ _ hmk,
      ite_eq_left_of_eq_true _ _ (eq_true ⟨ho, hb1, hb2⟩)]
    exact FinDist.IsProb.prod
      (hτ₁.prob x.1 (p.1.1, p.2.1) c1 hb1 (h₁.gameWF.menu_ok x.1 _ c1).1)
      (hτ₂.prob x.2 (p.1.2, p.2.2) c2 hb2 (h₂.gameWF.menu_ok x.2 _ c2).1)

/-- **The laws of the record hold for the product of two members of the Round domain** along a
matching that sends the robot to the robot and the humans to the humans in their listed order.
A human counts in the product only where its match counts, which shows that the conditional
policies of the product are policies, since those of both components are.

* `S₁`, `S₂`, `Γ₁`, `Γ₂`, `X₁`, `X₂`, `K`: the signatures, the goal labels and the states of
  the two members, and the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `W₁`, `H₁`, `r₁`, `humans₁`, `stage₁`: the data of `IsRound` of the first member
* `W₂`, `H₂`, `r₂`, `humans₂`, `stage₂`: the data of `IsRound` of the second member
* `μ`: the match in the second signature of each mover of the first
* `κ`: the map back
* `h₁`, `h₂`: the hypotheses `IsRound` of the two members
* `hmk`: the hypothesis that `μ`, `κ` form a matching
* `hr`: the hypothesis `μ r₁ = r₂`
* `hh`: the hypothesis `humans₁.map μ = humans₂`
* `hμ`: the hypothesis `OwnersMatch`

The result is the laws of the product record and of its goal sets. -/
theorem IsRound.prod_dataWF (h₁ : IsRound W₁ H₁ r₁ humans₁ stage₁)
    (h₂ : IsRound W₂ H₂ r₂ humans₂ stage₂) (hmk : GameSig.IsMatching S₁ S₂ μ κ) (hr : μ r₁ = r₂)
    (hh : humans₁.map μ = humans₂)
    (hμ : W₁.toEventGameForm.OwnersMatch W₂.toEventGameForm μ stage₁ stage₂) :
    (HumanModel.prod μ κ H₁ H₂).WF
        (W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂) GoalSet.toGoalFamily ∧
      ∀ h ∈ humans₁, ((HumanModel.prod μ κ H₁ H₂).goals h).WF := by
  have d₁ := h₁.dataWF.1
  have d₂ := h₂.dataWF.1
  refine ⟨⟨fun i hi => ?_, fun x => ?_, fun x h hh' => ?_, ?_, fun x h hh' g hg a ha => ?_⟩,
    fun h hmem => ?_⟩
  · have hi' : (H₁.own i && H₂.own (μ i)) = true := hi
    exact d₁.own_player i (Bool.and_eq_true_iff.1 hi').1
  · exact (d₁.relevant_nodup x.1).filter _
  · obtain ⟨hm1, -⟩ := List.mem_filter.1 hh'
    have hb : believed S₁ H₁.own h = true := d₁.relevant_believed x.1 h hm1
    have hk : S₁.kind h = Kind.player ∧ H₁.own h = false := by simpa [believed] using hb
    show believed (S₁.prod S₂) (fun i => H₁.own i && H₂.own (μ i)) h = true
    simp [believed, GameSig.prod, hk.1, hk.2]
  · exact IsRound.prod_isPolicyOn h₁ h₂ hmk hr hμ d₁.joint_isPolicy d₂.joint_isPolicy
  · obtain ⟨hm1, hm2⟩ := List.mem_filter.1 hh'
    have hm2' : μ h ∈ H₂.relevant x.2 := of_decide_eq_true hm2
    have ha' : (a.1, a.2) ∈ ((H₁.goals h).aims g.1).zip ((H₂.goals (μ h)).aims g.2) := ha
    obtain ⟨a1, a2⟩ := List.of_mem_zip ha'
    exact IsRound.prod_isPolicyOn h₁ h₂ hmk hr hμ (d₁.cond_isPolicy x.1 h hm1 g.1 hg.1 a.1 a1)
      (d₂.cond_isPolicy x.2 (μ h) hm2' g.2 hg.2 a.2 a2)
  · have hmem₂ : μ h ∈ humans₂ := hh ▸ List.mem_map_of_mem hmem
    have w₁ := h₁.dataWF.2 h hmem
    have w₂ := h₂.dataWF.2 (μ h) hmem₂
    refine ⟨fun g hg => ?_, fun g t hg _ => ?_, fun g cells hg hm => ?_⟩
    · exact mul_pos (w₁.volume_pos g.1 hg.1) (w₂.volume_pos g.2 hg.2)
    · obtain ⟨t₁, e₁⟩ := h₁.reach h hmem g.1 hg.1
      obtain ⟨t₂, e₂⟩ := h₂.reach (μ h) hmem₂ g.2 hg.2
      show (((H₁.goals h).aims g.1).zip ((H₂.goals (μ h)).aims g.2)).length = 1
      rw [List.length_zip, w₁.aims_reach g.1 t₁ hg.1 e₁, w₂.aims_reach g.2 t₂ hg.2 e₂]
      rfl
    · obtain ⟨t₁, e₁⟩ := h₁.reach h hmem g.1 hg.1
      obtain ⟨t₂, e₂⟩ := h₂.reach (μ h) hmem₂ g.2 hg.2
      have hm' : ((H₁.goals h).meaning g.1).prod ((H₂.goals (μ h)).meaning g.2)
          = Meaning.waypoints cells := hm
      rw [e₁, e₂] at hm'
      simp [Meaning.prod] at hm'

/-- **The synchronous product along a matching does not lead out of the Round domain** (ruling
39), for two members and a matching of their movers that sends the robot to the robot and the
humans to the humans in their listed order, and under which the owners of simultaneous draws are
matched (`IsRound.ownersMatch`).  No hypothesis on what an information state records is needed,
so the statement does not exclude the images of `RoundForm.toGame`.

* `S₁`, `S₂`, `Γ₁`, `Γ₂`, `X₁`, `X₂`, `K`: the signatures, the goal labels and the states of
  the two members, and the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `W₁`, `H₁`, `r₁`, `humans₁`, `stage₁`: the data of `IsRound` of the first member
* `W₂`, `H₂`, `r₂`, `humans₂`, `stage₂`: the data of `IsRound` of the second member
* `μ`: the match in the second signature of each mover of the first
* `κ`: the map back
* `h₁`, `h₂`: the hypotheses `IsRound` of the two members
* `hmk`: the hypothesis that `μ`, `κ` form a matching
* `hr`: the hypothesis `μ r₁ = r₂`
* `hh`: the hypothesis `humans₁.map μ = humans₂`
* `hμ`: the hypothesis `OwnersMatch`

The result is `IsRound` of the product world model and record, with the robot `r₁`, the humans
`humans₁` and the stage map `syncProdStage`. -/
theorem IsRound.prod (h₁ : IsRound W₁ H₁ r₁ humans₁ stage₁) (h₂ : IsRound W₂ H₂ r₂ humans₂ stage₂)
    (hmk : GameSig.IsMatching S₁ S₂ μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    (hμ : W₁.toEventGameForm.OwnersMatch W₂.toEventGameForm μ stage₁ stage₂) :
    IsRound (W₁.syncProd W₂ μ stage₁ stage₂) (HumanModel.prod μ κ H₁ H₂) r₁ humans₁
      (syncProdStage stage₁ stage₂ (humans₁.length + 2)) := by
  have hn : humans₁.length = humans₂.length := by rw [← hh, List.length_map]
  have hmem₂ : ∀ h ∈ humans₁, μ h ∈ humans₂ := fun h hmem => hh ▸ List.mem_map_of_mem hmem
  have hbad : humans₁.length + 2 ≠ 0 := by omega
  refine
    { gameWF := IsRound.prod_gameWF h₁ h₂ hmk.kind_eq hμ
      dataWF := IsRound.prod_dataWF h₁ h₂ hmk hr hh hμ
      flat := ?_
      unitWeights := HumanModel.prod_unitWeights h₁.unitWeights
      robot := ?_
      relevant_eq := ?_
      listed := ?_
      draw_same := ?_
      stage_le := ?_
      owner_robot := ?_
      owner_human := ?_
      owner_chance := ?_
      wp_iff := ?_
      stage_next := ?_
      observed := ?_
      hidden := fun i m hm hw hi => IsRound.prod_hidden h₁ h₂ hn hmk.injective hμ i m hm hw hi
      reach := ?_
      coverage := ?_
      time := ?_ }
  · intro x h hh' g hg
    obtain ⟨hm1, hm2⟩ := List.mem_filter.1 hh'
    have hm2' : μ h ∈ H₂.relevant x.2 := of_decide_eq_true hm2
    show (H₁.goals h).volume g.1 * (H₂.goals (μ h)).volume g.2 = 1
    rw [h₁.flat x.1 h hm1 g.1 hg.1, h₂.flat x.2 (μ h) hm2' g.2 hg.2, mul_one]
  · intro i
    show (H₁.own i && H₂.own (μ i)) = true ↔ i = r₁
    rw [Bool.and_eq_true, h₁.robot i, h₂.robot (μ i)]
    exact ⟨fun h => h.1, fun h => ⟨h, by rw [h, hr]⟩⟩
  · intro x
    show (H₁.relevant x.1).filter (fun h => decide (μ h ∈ H₂.relevant x.2)) = humans₁
    rw [h₁.relevant_eq x.1, h₂.relevant_eq x.2, List.filter_eq_self]
    intro h hmem
    exact decide_eq_true (hmem₂ h hmem)
  · intro h hmem
    obtain ⟨g₁, t₁, v₁, e₁⟩ := h₁.listed h hmem
    obtain ⟨g₂, t₂, v₂, e₂⟩ := h₂.listed (μ h) (hmem₂ h hmem)
    refine ⟨g₁.product g₂, fun g x => t₁ g.1 x.1 && t₂ g.2 x.2, fun g => v₁ g.1 * v₂ g.2, ?_⟩
    show (H₁.goals h).prod (H₂.goals (μ h)) = _
    rw [e₁, e₂, GoalSet.listed_prod]
  · intro x p hp
    obtain ⟨-, c1, c2⟩ := EventGameForm.syncProd_pre_charges _ _ _ _ _ hp
    exact Prod.ext (h₁.draw_same _ _ c1) (h₂.draw_same _ _ c2)
  · intro x p hp
    obtain ⟨hst, c1, -⟩ := EventGameForm.syncProd_pre_charges _ _ _ _ _ hp
    rw [syncProdStage_of_eq hst]
    exact h₁.stage_le _ _ c1
  · intro x p hp h0
    obtain ⟨hst, c1, -⟩ := EventGameForm.syncProd_pre_charges _ _ _ _ _ hp
    rw [syncProdStage_of_eq hst] at h0
    exact h₁.owner_robot _ _ c1 h0
  · intro x p hp k hk hlt
    obtain ⟨hst, c1, -⟩ := EventGameForm.syncProd_pre_charges _ _ _ _ _ hp
    rw [syncProdStage_of_eq hst] at hk
    exact h₁.owner_human _ _ c1 k hk hlt
  · intro x p hp hk
    obtain ⟨hst, c1, -⟩ := EventGameForm.syncProd_pre_charges _ _ _ _ _ hp
    rw [syncProdStage_of_eq hst] at hk
    exact h₁.owner_chance _ _ c1 hk
  · intro x p hp
    obtain ⟨hst, c1, c2⟩ := EventGameForm.syncProd_pre_charges _ _ _ _ _ hp
    have w1 := h₁.wp_iff _ _ c1
    have w2 := h₂.wp_iff _ _ c2
    show (W₁.wp p.1.1 p.2.1 && W₂.wp p.1.2 p.2.2) = true
      ↔ syncProdStage stage₁ stage₂ (humans₁.length + 2) x = humans₁.length + 1
    rw [syncProdStage_of_eq hst, Bool.and_eq_true]
    exact ⟨fun h => w1.1 h.1, fun h => ⟨w1.2 h, w2.2 (by rw [← hst, h, hn])⟩⟩
  · intro m hm
    obtain ⟨hst, hm1, hm2⟩ :=
      EventGameForm.syncProd_isMove W₁.toEventGameForm W₂.toEventGameForm stage₁ stage₂ hμ hm
    have s1 : stage₁ m.dst.1 = if stage₁ m.src.1 = humans₁.length + 1 then 0
        else stage₁ m.src.1 + 1 := h₁.stage_next _ hm1
    have s2 : stage₂ m.dst.2 = if stage₂ m.src.2 = humans₂.length + 1 then 0
        else stage₂ m.src.2 + 1 := h₂.stage_next _ hm2
    have hdst : stage₁ m.dst.1 = stage₂ m.dst.2 := by rw [s1, s2, hst, hn]
    rw [syncProdStage_of_eq hdst, syncProdStage_of_eq hst]
    exact s1
  · intro i x x' hx hx' hinfo
    obtain ⟨e, z⟩ := syncProdStage_eq_zero hbad hx
    obtain ⟨e', z'⟩ := syncProdStage_eq_zero hbad hx'
    have hinfo' : (W₁.info i x.1, W₂.info (μ i) x.2) = (W₁.info i x'.1, W₂.info (μ i) x'.2) :=
      hinfo
    obtain ⟨a, b⟩ := Prod.mk.inj hinfo'
    exact Prod.ext (h₁.observed i _ _ z z' a) (h₂.observed (μ i) _ _ (e ▸ z) (e' ▸ z') b)
  · intro h hmem g hg
    obtain ⟨t₁, e₁⟩ := h₁.reach h hmem g.1 hg.1
    obtain ⟨t₂, e₂⟩ := h₂.reach (μ h) (hmem₂ h hmem) g.2 hg.2
    refine ⟨fun x => t₁ x.1 && t₂ x.2, ?_⟩
    show ((H₁.goals h).meaning g.1).prod ((H₂.goals (μ h)).meaning g.2) = _
    rw [e₁, e₂]
    rfl
  · intro h hmem x hx
    obtain ⟨e, z⟩ := syncProdStage_eq_zero hbad hx
    obtain ⟨g₁, c₁, t₁, m₁, v₁⟩ := h₁.coverage h hmem x.1 z
    obtain ⟨g₂, c₂, t₂, m₂, v₂⟩ := h₂.coverage (μ h) (hmem₂ h hmem) x.2 (e ▸ z)
    refine ⟨(g₁, g₂), ⟨c₁, c₂⟩, fun x => t₁ x.1 && t₂ x.2, ?_, ?_⟩
    · show ((H₁.goals h).meaning g₁).prod ((H₂.goals (μ h)).meaning g₂) = _
      rw [m₁, m₂]
      rfl
    · show (t₁ x.1 && t₂ x.2) = true
      rw [v₁, v₂]
      rfl
  · intro m hm
    obtain ⟨hst, hm1, hm2⟩ :=
      EventGameForm.syncProd_isMove W₁.toEventGameForm W₂.toEventGameForm stage₁ stage₂ hμ hm
    have w1 := h₁.wp_iff m.src.1 (m.e.1, m.y.1) hm1.1
    have w2 := h₂.wp_iff m.src.2 (m.e.2, m.y.2) hm2.1
    have hwp : W₂.wp m.e.2 m.y.2 = W₁.wp m.e.1 m.y.1 := by
      rw [Bool.eq_iff_iff]
      exact ⟨fun h => w1.2 (by rw [hst, w2.1 h, hn]), fun h => w2.2 (by rw [← hst, w1.1 h, hn])⟩
    show W₁.hold ⟨m.src.1, m.e.1, m.y.1, m.a.1, m.dst.1⟩
      = if (W₁.wp m.e.1 m.y.1 && W₂.wp m.e.2 m.y.2) = true then WaitLaw.fixed 1 else WaitLaw.none
    rw [hwp, Bool.and_self]
    exact h₁.time _ hm1

end Closure

/-! ### The time horizon on event game forms -/

/-- **A time horizon** of an event game form with rounds: `T x` is the number of rounds that
remain at `x`.  A state at which a round starts is terminal exactly where `T` is 0; inside a
round `T` does not change; the waypoint move, which ends the round, lowers `T` by exactly one;
and no play ends inside a round, without which `T` would not count the rounds that remain.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Zero K]`: the 0 that "charged" refers to
* `G`: the form (with laws of the finite family)
* `stage`: the stage map
* `T`: the number of rounds that remain at each state

The result is a proposition, the conjunction of the fields. -/
structure EventGameForm.HasHorizon {S : GameSig} {X K : Type} [Zero K]
    (G : EventGameForm S X K) (stage : X → ℕ) (T : X → ℕ) : Prop where
  /-- a state at which a round starts is terminal exactly where no round remains -/
  terminal_iff : ∀ x, stage x = 0 → (G.isTerminal x = true ↔ T x = 0)
  /-- inside a round the horizon does not change -/
  inside : ∀ m, G.IsMove m → G.wp m.e m.y = false → T m.dst = T m.src
  /-- the move that ends a round takes exactly one step -/
  step : ∀ m, G.IsMove m → G.wp m.e m.y = true → T m.dst + 1 = T m.src
  /-- no play ends inside a round -/
  whole : G.WaypointBeforeEnd

/-- **The members of the Round domain with a time horizon are closed under the product**: the
horizon of the product is the smaller of the two.

* `S₁`, `S₂`, `Γ₁`, `Γ₂`, `X₁`, `X₂`, `K`: the signatures, the goal labels and the states of
  the two members, and the scalars
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of the laws
* `W₁`, `H₁`, `r₁`, `humans₁`, `stage₁`: the data of `IsRound` of the first member
* `W₂`, `H₂`, `r₂`, `humans₂`, `stage₂`: the data of `IsRound` of the second member
* `μ`: the match in the second signature of each mover of the first
* `h₁`, `h₂`: the hypotheses `IsRound` of the two members
* `hn`: the hypothesis that they have as many humans
* `hμ`: the hypothesis `OwnersMatch`
* `T₁`, `T₂`: the horizons of the two forms
* `hT₁`, `hT₂`: the hypotheses that they are horizons

The result is that `min (T₁ x.1) (T₂ x.2)` is a horizon of the product with `syncProdStage`. -/
theorem IsRound.prod_hasHorizon {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [Semiring K]
    [PartialOrder K] {W₁ : WorldModel S₁ X₁ K} {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
    {W₂ : WorldModel S₂ X₂ K} {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
    {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
    {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ} {μ : S₁.M → S₂.M}
    (h₁ : IsRound W₁ H₁ r₁ humans₁ stage₁) (h₂ : IsRound W₂ H₂ r₂ humans₂ stage₂)
    (hn : humans₁.length = humans₂.length)
    (hμ : W₁.toEventGameForm.OwnersMatch W₂.toEventGameForm μ stage₁ stage₂)
    {T₁ : X₁ → ℕ} {T₂ : X₂ → ℕ} (hT₁ : W₁.toEventGameForm.HasHorizon stage₁ T₁)
    (hT₂ : W₂.toEventGameForm.HasHorizon stage₂ T₂) :
    (W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).HasHorizon
      (syncProdStage stage₁ stage₂ (humans₁.length + 2)) fun x => min (T₁ x.1) (T₂ x.2) := by
  refine ⟨fun x hx => ?_, fun m hm hw => ?_, fun m hm hw => ?_, fun m hm ht => ?_⟩
  · have hst : stage₁ x.1 = stage₂ x.2 ∧ stage₁ x.1 = 0 := by
      unfold syncProdStage at hx
      split at hx
      · exact ⟨‹_›, hx⟩
      · omega
    rw [EventGameForm.syncProd_isTerminal _ _ _ _ _ hst.1, Bool.or_eq_true,
      hT₁.terminal_iff _ hst.2, hT₂.terminal_iff _ (hst.1 ▸ hst.2)]
    show T₁ x.1 = 0 ∨ T₂ x.2 = 0 ↔ min (T₁ x.1) (T₂ x.2) = 0
    omega
  · obtain ⟨hst, hm1, hm2⟩ :=
      EventGameForm.syncProd_isMove W₁.toEventGameForm W₂.toEventGameForm stage₁ stage₂ hμ hm
    have w1 := h₁.wp_iff m.src.1 (m.e.1, m.y.1) hm1.1
    have w2 := h₂.wp_iff m.src.2 (m.e.2, m.y.2) hm2.1
    have hk : ¬ stage₁ m.src.1 = humans₁.length + 1 := by
      intro hk
      have a : W₁.wp m.e.1 m.y.1 = true := w1.2 hk
      have b : W₂.wp m.e.2 m.y.2 = true := w2.2 (by rw [← hst, hk, hn])
      have hw' : (W₁.wp m.e.1 m.y.1 && W₂.wp m.e.2 m.y.2) = false := hw
      simp [a, b] at hw'
    have e1 : T₁ m.dst.1 = T₁ m.src.1 :=
      hT₁.inside _ hm1 (Bool.eq_false_iff.2 fun h => hk (w1.1 h))
    have e2 : T₂ m.dst.2 = T₂ m.src.2 :=
      hT₂.inside _ hm2 (Bool.eq_false_iff.2 fun h => hk (by rw [hst, w2.1 h, hn]))
    show min (T₁ m.dst.1) (T₂ m.dst.2) = min (T₁ m.src.1) (T₂ m.src.2)
    rw [e1, e2]
  · obtain ⟨hst, hm1, hm2⟩ :=
      EventGameForm.syncProd_isMove W₁.toEventGameForm W₂.toEventGameForm stage₁ stage₂ hμ hm
    have hw' : (W₁.wp m.e.1 m.y.1 && W₂.wp m.e.2 m.y.2) = true := hw
    rw [Bool.and_eq_true] at hw'
    have e1 : T₁ m.dst.1 + 1 = T₁ m.src.1 := hT₁.step _ hm1 hw'.1
    have e2 : T₂ m.dst.2 + 1 = T₂ m.src.2 := hT₂.step _ hm2 hw'.2
    show min (T₁ m.dst.1) (T₂ m.dst.2) + 1 = min (T₁ m.src.1) (T₂ m.src.2)
    omega
  · obtain ⟨hst, hm1, hm2⟩ :=
      EventGameForm.syncProd_isMove W₁.toEventGameForm W₂.toEventGameForm stage₁ stage₂ hμ hm
    have w1 := h₁.wp_iff m.src.1 (m.e.1, m.y.1) hm1.1
    have w2 := h₂.wp_iff m.src.2 (m.e.2, m.y.2) hm2.1
    have s1 : stage₁ m.dst.1 = if stage₁ m.src.1 = humans₁.length + 1 then 0
        else stage₁ m.src.1 + 1 := h₁.stage_next _ hm1
    have s2 : stage₂ m.dst.2 = if stage₂ m.src.2 = humans₂.length + 1 then 0
        else stage₂ m.src.2 + 1 := h₂.stage_next _ hm2
    have hdst : stage₁ m.dst.1 = stage₂ m.dst.2 := by rw [s1, s2, hst, hn]
    rw [EventGameForm.syncProd_isTerminal _ _ _ _ _ hdst, Bool.or_eq_true] at ht
    have hk : stage₁ m.src.1 = humans₁.length + 1 := by
      rcases ht with ht | ht
      · exact w1.1 (hT₁.whole _ hm1 ht)
      · rw [hst, w2.1 (hT₂.whole _ hm2 ht), hn]
    show (W₁.wp m.e.1 m.y.1 && W₂.wp m.e.2 m.y.2) = true
    rw [Bool.and_eq_true]
    exact ⟨w1.2 hk, w2.2 (by rw [← hst, hk, hn])⟩

/-- **Equal horizons are kept along a play**, for the predicate: a move of the product from a
pair of states with the same time horizon leads to a pair with the same time horizon.

* `S₁`, `S₂`, `Γ₁`, `Γ₂`, `X₁`, `X₂`, `K`: the signatures, the goal labels and the states of
  the two members, and the scalars
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of the laws
* `W₁`, `H₁`, `r₁`, `humans₁`, `stage₁`: the data of `IsRound` of the first member
* `W₂`, `H₂`, `r₂`, `humans₂`, `stage₂`: the data of `IsRound` of the second member
* `μ`: the match in the second signature of each mover of the first
* `h₁`, `h₂`: the hypotheses `IsRound` of the two members
* `hn`: the hypothesis that they have as many humans
* `hμ`: the hypothesis `OwnersMatch`
* `T₁`, `T₂`: the horizons of the two forms
* `hT₁`, `hT₂`: the hypotheses that they are horizons
* `m`: a move of the product
* `hm`: the hypothesis that `m` is a move of the product
* `hT`: the hypothesis `T₁ m.src.1 = T₂ m.src.2`

The result is `T₁ m.dst.1 = T₂ m.dst.2`. -/
theorem IsRound.prod_horizon_eq {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [Semiring K]
    [PartialOrder K] {W₁ : WorldModel S₁ X₁ K} {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
    {W₂ : WorldModel S₂ X₂ K} {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
    {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
    {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ} {μ : S₁.M → S₂.M}
    (h₁ : IsRound W₁ H₁ r₁ humans₁ stage₁) (h₂ : IsRound W₂ H₂ r₂ humans₂ stage₂)
    (hn : humans₁.length = humans₂.length)
    (hμ : W₁.toEventGameForm.OwnersMatch W₂.toEventGameForm μ stage₁ stage₂)
    {T₁ : X₁ → ℕ} {T₂ : X₂ → ℕ} (hT₁ : W₁.toEventGameForm.HasHorizon stage₁ T₁)
    (hT₂ : W₂.toEventGameForm.HasHorizon stage₂ T₂) {m : Move (S₁.prod S₂) (X₁ × X₂)}
    (hm : (W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).IsMove m)
    (hT : T₁ m.src.1 = T₂ m.src.2) : T₁ m.dst.1 = T₂ m.dst.2 := by
  obtain ⟨hst, hm1, hm2⟩ :=
    EventGameForm.syncProd_isMove W₁.toEventGameForm W₂.toEventGameForm stage₁ stage₂ hμ hm
  have w1 := h₁.wp_iff m.src.1 (m.e.1, m.y.1) hm1.1
  have w2 := h₂.wp_iff m.src.2 (m.e.2, m.y.2) hm2.1
  by_cases hk : stage₁ m.src.1 = humans₁.length + 1
  · have e1 := hT₁.step _ hm1 (w1.2 hk)
    have e2 := hT₂.step _ hm2 (w2.2 (by rw [← hst, hk, hn]))
    simp only at e1 e2
    omega
  · have e1 := hT₁.inside _ hm1 (Bool.eq_false_iff.2 fun h => hk (w1.1 h))
    have e2 := hT₂.inside _ hm2 (Bool.eq_false_iff.2 fun h => hk (by rw [hst, w2.1 h, hn]))
    simp only at e1 e2
    omega

end SafeAgents
