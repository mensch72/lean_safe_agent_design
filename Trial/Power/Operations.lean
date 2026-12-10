import Trial.Power.Sync

/-!
# Trial: the operations on models that the axioms speak about (plan task 2.1 (d))

The specification is `notes/model-design.md`, Section 8.4, and Section 6.4 of
`notes/power-axiomatics.md`.  An axiom that applies an operation to a model presupposes that the
operation does not lead out of the domain (plan decision 16 (b)); that it does not is stated here
with each operation, and where it does, that is stated.  No metric and no axiom is here.

Four operations of the printed axioms act on models: adding a goal (I4), adding a human (P4),
adding a final state (T4), and the product (I7), (P8), (T8), (L5).  The others (transfers,
discounting all capabilities alike, prepending, swapping) act on value profiles or value
sequences; whether the realised values are closed under them is a matter of part (e).

## State after step 8 of the batch

* **On a `SyncModel`**, in the form of Section 8.4: a believed behaviour is a joint law of the
  humans' joint action, so `addGoal` takes the joint law while the human has the new goal,
  `addHuman` takes the joint laws of the `n + 1` humans, `delay` puts the point mass on one joint
  action at the new state, and the laws of `prod` are products (`prodJointLaw`).
* **On the general layer**: the product of signatures, profiles and event game forms, and the
  statements about the time horizon, are stated with the `IsSync` of step 7.  Step 8 adds the
  operations on the record of the other players (`HumanModel`), which replace those on
  `PowerData`: adding a goal, proved not to lead out of the first domain (`IsSync.addGoal`),
  and the product of two records with the product of two world models.

## A finding of step 8: the product leads out of the first domain as a predicate

The signature of a product has pairs of movers, among them pairs that own no move, such as the
pair of a human of one component and the robot of the other.  The clause `hidden` of `IsSync`
speaks of every mover other than the owner of a sub-move, so also of these pairs.  Where a
human's information state records its own sub-move, as it does in the image `SyncForm.toGame`
(`notes/model-design.md`, Section 3.3), the information of such a pair changes with the sub-move
of that human.  `SyncExample.syncProd_not_hidden` proves this for the product of the example with
itself.  So the product of two members need not be a member, and `IsSync.prod` is stated with
the hypothesis that in both components nobody's information state records its own sub-move
(`EventGameForm.NoOwnRecord`); the images of `toGame` do not satisfy it.  Whether the clause
`hidden` or the product of signatures should change is open (Section 11.1 of the specification,
item 21).  The product of two `SyncModel`s is not affected: there the humans of both components
have the same indices, and no pair of movers is formed.

## What is here

* **On a `SyncModel`** (the first domain as a type): `SyncModel.addGoal`, `SyncModel.addHuman` (a
  bystander: the transition kernel does not read its action), `SyncModel.delay` (a state before a
  given state, in no goal: the example in the footnote of (I6)) with `SyncModel.delayPolicy`,
  `SyncModel.prod` with `SyncModel.prodPolicy` and `SyncModel.prodJointLaw`, and
  `SyncForm.HasHorizon` (a time horizon: the number of steps that remain).
* **On the general layer** (the first domain as a predicate): `GameSig.prod`, `Profile.prod`,
  `EventGameForm.syncProd`, `syncProdStage`, and `EventGameForm.HasHorizon`; on the record,
  `GoalSet.addGoal` and `HumanModel.addGoal`, and for the product `Meaning.prod`,
  `GoalSet.prod`, `InfoPolicy.prod`, `HumanModel.prod` and `WorldModel.syncProd`, with the
  property `EventGameForm.NoOwnRecord`.  Adding a human and the delay are not written for the
  predicate: each needs new states for a whole round and the event types of the movers as
  witnesses.
* **A helper**: `FinDist.prod`, the law of a pair of independent draws, with
  `FinDist.Charges.of_prod` (proved).
* **Statements, proved**: `SyncModel.addGoal_wf` (adding a goal does not lead out of the domain,
  if the new law is a joint law); `SyncModel.addHuman_stepLaw` (the step law reads the actions
  of the old humans only); `SyncModel.delay_form_wf` (a delay keeps the laws of the form);
  `SyncModel.delay_not_wf`: **a delay leads out of the first domain**, because the new state
  lies in no goal, against coverage (G1); and, on the time horizon, `SyncModel.prod_hasHorizon`
  (the product of two models with horizons has the smaller horizon),
  `SyncModel.prod_horizon_eq` (equal horizons are kept along a play),
  `SyncModel.prod_terminal_eq` (with equal horizons both components stop together), with the
  helper `SyncModel.prod_jointAction`; and the same for the predicate,
  `IsSync.prod_hasHorizon` and `IsSync.prod_horizon_eq`, with the helpers
  `EventGameForm.syncProd_isMove` (a move of the product is a pair of moves of the components)
  and `EventGameForm.syncProd_isTerminal`.  On the record: `GoalSet.addGoal_wf` and
  `HumanModel.addGoal_wf` (the laws are kept), `GoalSet.listed_addGoal` and
  `GoalSet.listed_prod` (listed goal sets stay listed), **`IsSync.addGoal`** (adding a reach
  goal of volume 1 with a legal believed joint policy does not lead out of the first domain),
  `EventGameForm.liftInfo_syncProd` (the lift of a product of joint policies is the product of
  the lifts), and `SyncExample.syncProd_not_hidden` (the finding above).
* **Statements, without proof** (`sorry`; Stage 3, plan task 3.8 (b)): `SyncModel.addHuman_wf`,
  `SyncModel.prod_wf`, `SyncModel.prod_stepLaw` (independence, for two joint laws),
  `IsSync.prod` (with the hypothesis `NoOwnRecord` for both components; its clauses were
  checked by hand), `IsSync.prod_nextWaypointAt` (independence at the level of the waypoint
  chain, without discounting).

## The product is a partial operation (question E2)

The user's ruling of 3 December 2026: products are considered only for components with the same
time horizon.  Defined: the synchronous product as printed, in which a pair of goals is attained
where both are attained at the same time.  The definitions are total; the hypothesis that the
horizons agree is carried by the statements that need it and by the axioms (I7), (P8), (T8) and
(L5) of part (e), in the last two of which "one-shot" is horizon 1.  At a pair of states with the
same horizon both components stop together, and a play from such a pair stays among such pairs;
at other pairs the product stops as soon as one component stops, which is immaterial.  Named in
the specification and not defined: the conjunction "each goal attained while it is relevant",
which is not a reach goal; the sequential composition.  No operation is defined for (T4).

## Choices made here that the specification does not fix

* **The weight on the states under the operations** (ruling 25 gives every model a weight):
  adding a goal or a human keeps it; the product has the product of the weights (Section 8.4);
  the new state of a delay gets the weight 1, as under the counting measure.
* **The step law under an added human** is stated for an arbitrary joint law of the `n + 1`
  humans, with the law of the actions of the first `n` humans (`List.take n`) as hypothesis.
  The hypotheses of Section 8.4 on `cond'` and `joint'` ("under each of them the law of the
  actions of the first `n` humans is the old law") are instances of it; they are stated with the
  axiom that needs them (part (e)).
* **Independence under the product** is stated at pairs of states of which neither is terminal:
  `IsJoint` says nothing about a law at a terminal state.
* **The new goal of a record has one new aim label** (`GoalSet.addGoal`): a reach goal aims at
  it once, a sequence goal once for each of its cells, so one believed joint policy serves all
  legs of a new sequence goal.
* **The pair of two sequence goals** (`Meaning.prod`) is the sequence of the pairs of cells, cut
  to the shorter of the two; a pair of goals of different kinds is never attained.  Section 8.4
  speaks of the trajectory goal set of the product, whose goals are sequences of pairs of cells;
  a pair of sequences is one of them only if the two have the same length.
* **The product of two joint policies** (`InfoPolicy.prod`) is empty at the pairs of event types
  that are not both event types of believed players.  A pair of event types of a human and of
  the other component's robot belongs to a believed player of the product; no draw has such a
  pair, and a law that charged actions there could not be legal on the believed players.

## Awkward spots

* **Every operation changes a type**: the labels become `Option Γ`, `Γ ⊕ Γ'` or pairs, the states
  `Option St` or pairs.  An axiom that compares a model with its image therefore speaks about two
  types, which the abstract objects of part (c) allow.
* **The stage maps are arguments of the product on event game forms.**  A state in which the
  components are at different stages must have no draw, or the laws of the domain would fail
  there; and the stage map of the product needs a value for such states that no round reaches.
* **The kind of a pair of movers** has to be defined for the pairs that own no move (a robot
  paired with a human); it is that of the first component.  Such a pair is then a player of the
  product, and a believed one; see the finding above.
* **The product of two joint policies takes a mover of each component** (`r₁` and `r₂`, in the
  first domain the robots).  A joint policy reads the tuple of the information states of the
  believed players; in the product these are pairs, and the tuple of a component has to be read
  off at the pairs with some fixed mover of the other component.  The first of the two must be a
  player (`EventGameForm.liftInfo_syncProd`).
* **The law of the waiting time of a move of the product** is that of the move of the first
  component (`notes/model-design.md`, Section 2.11).  A move of the product is a pair of moves at
  a common stage, and in the first domain the two laws agree (the duration 1 on the move that ends
  a round, no wait before); outside it the choice is arbitrary.  The type representation has no
  such field.
* **The time horizon in each representation.**  The predicate needs the clause that no play ends
  inside a round (`WaypointBeforeEnd`), which the type has by construction, and its proofs first
  take a move of the product apart into moves of the components.
-/

namespace SafeAgents

namespace FinDist

variable {α β K : Type}

/-- **The product of two weighted lists**: the law of a pair of independent draws. -/
def prod [Mul K] (d : FinDist K α) (e : FinDist K β) : FinDist K (α × β) :=
  d.bind fun a => e.map fun b => (a, b)

/-- a pair that a product charges is charged in both components -/
theorem Charges.of_prod [MulZeroClass K] {d : FinDist K α} {e : FinDist K β} {p : α × β}
    (h : (d.prod e).Charges p) : d.Charges p.1 ∧ e.Charges p.2 := by
  obtain ⟨a, ha, hab⟩ := Charges.of_bind h
  obtain ⟨b, hb, rfl⟩ := charges_map_iff.1 hab
  exact ⟨ha, hb⟩

end FinDist

namespace SyncForm

variable {n : ℕ} {St Ar Ah K : Type}

/-- **A time horizon** of the form `F`: `T s` is the number of steps that remain at `s`.  A state
is terminal exactly where `T` is 0, and every charged transition from a state that is not
terminal, at actions of the menus, lowers `T` by exactly one; so all plays of a well-formed form
from a state have the same length.  A horizon is a special rank: the rank of a form only
witnesses that the form is acyclic.  Not every form has a horizon. -/
structure HasHorizon [Zero K] (F : SyncForm n St Ar Ah K) (T : St → ℕ) : Prop where
  /-- a state is terminal exactly where no step remains -/
  terminal_iff : ∀ s, F.terminal s = true ↔ T s = 0
  /-- every transition takes exactly one step -/
  step : ∀ s, F.terminal s = false → ∀ ar ∈ F.robotMenu s, ∀ as, F.JointAction s as →
    ∀ s', (F.trans s ar as).Charges s' → T s' + 1 = T s

end SyncForm

namespace SyncModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

/-! ### Adding a goal ((I4)) -/

/-- **Adding a goal** for the human `h`: the new label is `none`, with the target `t`; `σ` is
the joint law of the humans while `h` has the new goal; the old labels are `some g`. -/
def addGoal (M : SyncModel n St Ar Ah Γ K) (h : Fin n) (t : St → Bool)
    (σ : St → FinDist K (List Ah)) : SyncModel n St Ar Ah (Option Γ) K where
  toSyncForm := M.toSyncForm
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

theorem addGoal_wf [Semiring K] [PartialOrder K] (M : SyncModel n St Ar Ah Γ K) (hM : M.WF)
    (h : Fin n) (t : St → Bool) {σ : St → FinDist K (List Ah)}
    (hσ : M.toSyncForm.IsJoint σ) : (M.addGoal h t σ).WF := by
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
action. -/
def addHuman {Γ' : Type} (M : SyncModel n St Ar Ah Γ K) (menu : St → List Ah)
    (goals' : List Γ') (target' : Γ' → St → Bool)
    (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist K (List Ah))
    (joint' : St → FinDist K (List Ah)) : SyncModel (n + 1) St Ar Ah (Γ ⊕ Γ') K where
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

/-- adding a human does not lead out of the first domain, if the new laws are joint laws of the
form with the added human -/
theorem addHuman_wf {Γ' : Type} [Semiring K] [PartialOrder K] (M : SyncModel n St Ar Ah Γ K)
    (hM : M.WF) {menu : St → List Ah} {goals' : List Γ'} {target' : Γ' → St → Bool}
    {cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist K (List Ah)}
    {joint' : St → FinDist K (List Ah)}
    (hmenu : ∀ s, M.terminal s = false → menu s ≠ [] ∧ (menu s).Nodup)
    (hgoals : goals'.Nodup)
    (hcond : ∀ h, ∀ g ∈ (M.addHuman menu goals' target' cond' joint').goals h,
      (M.addHuman menu goals' target' cond' joint').toSyncForm.IsJoint (cond' h g))
    (hjoint : (M.addHuman menu goals' target' cond' joint').toSyncForm.IsJoint joint')
    (hcov : ∀ s, ∃ g ∈ goals', target' g s = true) :
    (M.addHuman menu goals' target' cond' joint').WF := by
  sorry

/-- **the step law reads the actions of the old humans only**: under a joint law `ν'` of the
`n + 1` humans whose law of the actions of the first `n` humans is `ν`, the step law of the model
with the added human is the step law of the old model under `ν` -/
theorem addHuman_stepLaw {Γ' : Type} [Semiring K] (M : SyncModel n St Ar Ah Γ K)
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

/-! ### A delay: a deterministic step before a state ((I6), (P5), (T7), (L4)) -/

/-- **A delay before the state `s₀`**: a new state `none`, which is not terminal, lies in no
goal, and leads to `s₀` for sure, whatever the players do; `ar` and `ah` are the single actions
at the new state, and every joint law there is the point mass on the joint action in which each
human plays `ah`.  The new state gets the weight 1, as under the counting measure (the
specification does not say). -/
def delay [One K] (M : SyncModel n St Ar Ah Γ K) (s₀ : St) (ar : Ar) (ah : Ah) :
    SyncModel n (Option St) Ar Ah Γ K where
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

/-- the robot's policy on the model with a delay -/
def delayPolicy [One K] (πr : St → FinDist K Ar) (ar : Ar) : Option St → FinDist K Ar
  | none => FinDist.pure ar
  | some s => πr s

/-- a delay keeps the laws of the form -/
theorem delay_form_wf [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (M : SyncModel n St Ar Ah Γ K) (hM : M.WF) (s₀ : St) (ar : Ar) (ah : Ah) :
    (M.delay s₀ ar ah).toSyncForm.WF := by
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

/-- **A delay leads out of the first domain**: the new state lies in no goal, against coverage
(G1), as soon as there is a human. -/
theorem delay_not_wf [Semiring K] [PartialOrder K] (M : SyncModel n St Ar Ah Γ K) (s₀ : St)
    (ar : Ar) (ah : Ah) (hn : 0 < n) : ¬ (M.delay s₀ ar ah).WF := by
  intro h
  obtain ⟨g, -, hg⟩ := h.coverage ⟨0, hn⟩ none
  simp [delay] at hg

/-! ### The synchronous product ((I7), (P8), (T8), (L5)) -/

variable {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}

/-- **the product of two joint laws**: two independent draws of joint actions, zipped.  The zip
cuts lists of unequal length, so the statements about it ask `IsJoint` of both laws. -/
def prodJointLaw [Mul K] (ν₁ : St₁ → FinDist K (List Ah₁)) (ν₂ : St₂ → FinDist K (List Ah₂)) :
    St₁ × St₂ → FinDist K (List (Ah₁ × Ah₂)) := fun s =>
  ((ν₁ s.1).prod (ν₂ s.2)).map fun p => p.1.zip p.2

/-- **The synchronous product of two models with the same players**, as printed in (I7): a state
is a pair of states, each player's action a pair of actions, the transitions are independent, a
goal is a pair of goals, attained where both are attained at the same time, the joint laws of
the humans are products (`prodJointLaw`), and the weight on the states is the product of the
weights.

The product is a partial operation (the user's ruling, 3 December 2026): it is considered at
pairs of states with the same time horizon (`SyncForm.HasHorizon`), where both components stop at
the same step (`prod_terminal_eq`).  The definition is total; at a pair with different horizons,
which no play from a pair with equal horizons reaches (`prod_horizon_eq`), it stops as soon as
one component stops, and its value there is immaterial. -/
def prod [Mul K] (M₁ : SyncModel n St₁ Ar₁ Ah₁ Γ₁ K) (M₂ : SyncModel n St₂ Ar₂ Ah₂ Γ₂ K) :
    SyncModel n (St₁ × St₂) (Ar₁ × Ar₂) (Ah₁ × Ah₂) (Γ₁ × Γ₂) K where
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

/-- the product of two policies -/
def prodPolicy {A₁ A₂ : Type} [Mul K] (π₁ : St₁ → FinDist K A₁) (π₂ : St₂ → FinDist K A₂) :
    St₁ × St₂ → FinDist K (A₁ × A₂) := fun s => (π₁ s.1).prod (π₂ s.2)

/-- **The product does not lead out of the first domain.** -/
theorem prod_wf [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (M₁ : SyncModel n St₁ Ar₁ Ah₁ Γ₁ K) (M₂ : SyncModel n St₂ Ar₂ Ah₂ Γ₂ K) (h₁ : M₁.WF)
    (h₂ : M₂.WF) : (M₁.prod M₂).WF := by
  sorry

/-- **Independence**: under a product of robot policies and a product of two joint laws of the
humans, the step law of the product is the product of the step laws, at a pair of states of
which neither is terminal.  Both laws must be joint laws (`IsJoint`), because the zip cuts lists
of unequal length. -/
theorem prod_stepLaw [CommSemiring K] [PartialOrder K] (M₁ : SyncModel n St₁ Ar₁ Ah₁ Γ₁ K)
    (M₂ : SyncModel n St₂ Ar₂ Ah₂ Γ₂ K) (π₁ : St₁ → FinDist K Ar₁) (π₂ : St₂ → FinDist K Ar₂)
    {ν₁ : St₁ → FinDist K (List Ah₁)} {ν₂ : St₂ → FinDist K (List Ah₂)}
    (h₁ : M₁.toSyncForm.IsJoint ν₁) (h₂ : M₂.toSyncForm.IsJoint ν₂) (s : St₁ × St₂)
    (hs : (M₁.prod M₂).terminal s = false) :
    ((M₁.prod M₂).stepLaw (prodPolicy π₁ π₂) (prodJointLaw ν₁ ν₂) s).toFinsupp
      = ((M₁.stepLaw π₁ ν₁ s.1).prod (M₂.stepLaw π₂ ν₂ s.2)).toFinsupp := by
  sorry

/-! ### The time horizon: the product is a partial operation -/

/-- a joint action of the humans in the product is a pair of joint actions -/
theorem prod_jointAction [Mul K] (M₁ : SyncModel n St₁ Ar₁ Ah₁ Γ₁ K)
    (M₂ : SyncModel n St₂ Ar₂ Ah₂ Γ₂ K) {s : St₁ × St₂} {as : List (Ah₁ × Ah₂)}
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
is the smaller of the two. -/
theorem prod_hasHorizon [Semiring K] (M₁ : SyncModel n St₁ Ar₁ Ah₁ Γ₁ K)
    (M₂ : SyncModel n St₂ Ar₂ Ah₂ Γ₂ K) {T₁ : St₁ → ℕ} {T₂ : St₂ → ℕ}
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
same time horizon. -/
theorem prod_horizon_eq [Semiring K] (M₁ : SyncModel n St₁ Ar₁ Ah₁ Γ₁ K)
    (M₂ : SyncModel n St₂ Ar₂ Ah₂ Γ₂ K) {T₁ : St₁ → ℕ} {T₂ : St₂ → ℕ}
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
arise. -/
theorem prod_terminal_eq [Semiring K] (M₁ : SyncModel n St₁ Ar₁ Ah₁ Γ₁ K)
    (M₂ : SyncModel n St₂ Ar₂ Ah₂ Γ₂ K) {T₁ : St₁ → ℕ} {T₂ : St₂ → ℕ}
    (h₁ : M₁.HasHorizon T₁) (h₂ : M₂.HasHorizon T₂) {s : St₁ × St₂} (hT : T₁ s.1 = T₂ s.2) :
    (M₁.prod M₂).terminal s = M₁.terminal s.1 ∧ M₁.terminal s.1 = M₂.terminal s.2 := by
  have h : M₁.terminal s.1 = M₂.terminal s.2 := by
    rw [Bool.eq_iff_iff, h₁.terminal_iff, h₂.terminal_iff, hT]
  refine ⟨?_, h⟩
  show (M₁.terminal s.1 || M₂.terminal s.2) = M₁.terminal s.1
  rw [← h, Bool.or_self]

end SyncModel

/-! ### On the general layer: adding a goal to a record ((I4)) -/

section AddGoal

variable {S : GameSig} {Γ A X K : Type}

/-- **a goal set with one more goal**: the new label is `none`; it is a goal exactly if `new`
holds; it has the meaning `m` and the volume `v`.  There is one new aim label, `none`: a reach
goal aims at it once, a sequence goal once for each of its cells. -/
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

/-- the laws of a goal set are kept, if the new volume is positive -/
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

/-- a listed goal set with one more reach goal is listed -/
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
aim.  The world model is not changed. -/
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

/-- the laws of the record are kept, if the new joint policy is legal on the believed players -/
theorem HumanModel.addGoal_wf [Semiring K] [PartialOrder K] {G : EventGameForm S X K}
    {H : HumanModel S (GoalSet Γ A X K) A X K} (hH : H.WF G GoalSet.toGoalFamily) (h : S.M)
    (m : Meaning X) (v : K) {σ : InfoPolicy S K} (hσ : σ.LegalOn G H.believed) :
    (H.addGoal h m v σ).WF G GoalSet.toGoalFamily where
  own_player := hH.own_player
  relevant_nodup := hH.relevant_nodup
  relevant_believed := hH.relevant_believed
  joint_legal := hH.joint_legal
  cond_legal := by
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
        exact hH.cond_legal x i hi g hg a ha'

/-- **Adding a reach goal does not lead out of the first domain**: the new goal has the volume 1,
and the believed joint policy for it is legal on the believed players. -/
theorem IsSync.addGoal [Field K] [LinearOrder K] [IsStrictOrderedRing K] {W : WorldModel S X K}
    {H : HumanModel S (GoalSet Γ Γ X K) Γ X K} {r : S.M} {humans : List S.M} {stage : X → ℕ}
    (hWH : IsSync W H r humans stage) (h : S.M) (t : X → Bool) {σ : InfoPolicy S K}
    (hσ : σ.LegalOn W.toEventGameForm H.believed) :
    IsSync W (H.addGoal h (Meaning.reach t) 1 σ) r humans stage where
  gameWF := hWH.gameWF
  dataWF := ⟨HumanModel.addGoal_wf hWH.dataWF.1 h _ 1 hσ, fun i hi =>
    GoalSet.addGoal_wf (hWH.dataWF.2 i hi) fun _ => zero_lt_one⟩
  flat := by
    intro x i hi g hg
    cases g with
    | none => rfl
    | some g => exact hWH.flat x i hi g hg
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

/-- the product of two signatures: movers, event types, information states and actions are
pairs; the kind of a pair of movers is that of its first component (in a product of synchronous
rounds only pairs of movers of the same kind own a move) -/
def GameSig.prod (S₁ S₂ : GameSig) : GameSig where
  M := S₁.M × S₂.M
  E := S₁.E × S₂.E
  B := S₁.B × S₂.B
  A := S₁.A × S₂.A
  kind := fun i => S₁.kind i.1
  owner := fun e => (S₁.owner e.1, S₂.owner e.2)
  menu := fun e b => (S₁.menu e.1 b.1).product (S₂.menu e.2 b.2)

/-- the product of two profiles -/
def Profile.prod {S₁ S₂ : GameSig} {K : Type} [Mul K] (π₁ : Profile S₁ K) (π₂ : Profile S₂ K) :
    Profile (S₁.prod S₂) K := fun e b => (π₁ e.1 b.1).prod (π₂ e.2 b.2)

/-- the stage map of a product of synchronous rounds: the common stage of the two components,
and a value that no round reaches (`bad`) where the components are at different stages -/
def syncProdStage {X₁ X₂ : Type} (stage₁ : X₁ → ℕ) (stage₂ : X₂ → ℕ) (bad : ℕ) :
    X₁ × X₂ → ℕ := fun x => if stage₁ x.1 = stage₂ x.2 then stage₁ x.1 else bad

namespace EventGameForm

variable {S₁ S₂ : GameSig} {X₁ X₂ K : Type}

/-- **The synchronous product of two event game forms with synchronous rounds**: both components
make their sub-move of the same stage at once.  The stage maps are arguments, because a state in
which the components are at different stages must have no draw.  The product is a partial
operation, considered at pairs of states with the same time horizon
(`EventGameForm.HasHorizon`); at other pairs it stops as soon as one component stops.  The law of
the waiting time of a move is that of the move of the first component: in the first domain the
two laws agree; outside it the choice is arbitrary (`notes/model-design.md`, Section 2.11). -/
def syncProd [Semiring K] (G₁ : EventGameForm S₁ X₁ K) (G₂ : EventGameForm S₂ X₂ K)
    (stage₁ : X₁ → ℕ) (stage₂ : X₂ → ℕ) : EventGameForm (S₁.prod S₂) (X₁ × X₂) K where
  info := fun i x => (G₁.info i.1 x.1, G₂.info i.2 x.2)
  pre := fun x =>
    if stage₁ x.1 = stage₂ x.2 then
      ((G₁.pre x.1).prod (G₂.pre x.2)).map fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
    else FinDist.zero
  land := fun e y a => (G₁.land e.1 y.1 a.1).prod (G₂.land e.2 y.2 a.2)
  hold := fun m => G₁.hold ⟨m.src.1, m.e.1, m.y.1, m.a.1, m.dst.1⟩
  wp := fun e y => G₁.wp e.1 y.1 && G₂.wp e.2 y.2
  rank := fun x => G₁.rank x.1 + G₂.rank x.2

end EventGameForm

/-! ### On the general layer: the synchronous product of two records ((I7), (P8), (T8), (L5)) -/

section Prod

variable {S₁ S₂ : GameSig} {Γ₁ Γ₂ A₁ A₂ X₁ X₂ K : Type}

/-- **the pair of two meanings**: a pair of reach goals is attained where both are attained at
the same time (as printed in (I7)); a pair of sequence goals is the sequence of the pairs of
cells, cut to the shorter of the two; a pair of goals of different kinds is never attained -/
def Meaning.prod : Meaning X₁ → Meaning X₂ → Meaning (X₁ × X₂)
  | .reach t₁, .reach t₂ => .reach fun x => t₁ x.1 && t₂ x.2
  | .waypoints c₁, .waypoints c₂ =>
      .waypoints (List.zipWith (fun a b => fun x : X₁ × X₂ => a x.1 && b x.2) c₁ c₂)
  | _, _ => .reach fun _ => false

/-- **the product of two goal sets**: a goal is a pair of goals, with the pair of the meanings,
the aims paired in their order, and the product of the volumes (Section 8.4) -/
def GoalSet.prod [Mul K] (𝒢₁ : GoalSet Γ₁ A₁ X₁ K) (𝒢₂ : GoalSet Γ₂ A₂ X₂ K) :
    GoalSet (Γ₁ × Γ₂) (A₁ × A₂) (X₁ × X₂) K where
  carrier := fun g => 𝒢₁.carrier g.1 ∧ 𝒢₂.carrier g.2
  meaning := fun g => (𝒢₁.meaning g.1).prod (𝒢₂.meaning g.2)
  aims := fun g => (𝒢₁.aims g.1).zip (𝒢₂.aims g.2)
  volume := fun g => 𝒢₁.volume g.1 * 𝒢₂.volume g.2

/-- the product of two listed goal sets is listed: the pairs of goals, a pair attained where
both are attained at the same time, with the product of the volumes -/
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

/-- **the product of two joint policies**, for the product of two records with the own movers
`own₁` and `own₂`: at a pair of event types of believed players of the two components, two
independent draws, each component's law reading the component's part of the tuple of information
states; at any other pair of event types the empty law.  The tuple of a component is read at the
pairs with a fixed mover of the other component (`r₁`, `r₂`): a believed player `i` of the first
component at `(i, r₂)`, one of the second at `(r₁, i)`. -/
def InfoPolicy.prod [Mul K] (own₁ : S₁.M → Bool) (own₂ : S₂.M → Bool) (r₁ : S₁.M) (r₂ : S₂.M)
    (τ₁ : InfoPolicy S₁ K) (τ₂ : InfoPolicy S₂ K) : InfoPolicy (S₁.prod S₂) K := fun e t =>
  if believed S₁ own₁ (S₁.owner e.1) = true ∧ believed S₂ own₂ (S₂.owner e.2) = true then
    (τ₁ e.1 fun i => if believed S₁ own₁ i = true then (t (i, r₂)).map Prod.fst else none).prod
      (τ₂ e.2 fun i => if believed S₂ own₂ i = true then (t (r₁, i)).map Prod.snd else none)
  else FinDist.zero

/-- **the lift of a product of joint policies is the product of the lifts**, at the pairs of
event types of believed players, if `r₁` is a player: in the product of two forms each
component's law reads the tuple of the information states of its own believed players -/
theorem EventGameForm.liftInfo_syncProd [Semiring K] (G₁ : EventGameForm S₁ X₁ K)
    (G₂ : EventGameForm S₂ X₂ K) (stage₁ : X₁ → ℕ) (stage₂ : X₂ → ℕ) (own₁ : S₁.M → Bool)
    (own₂ : S₂.M → Bool) {r₁ : S₁.M} (hr₁ : S₁.kind r₁ = Kind.player) (r₂ : S₂.M)
    (τ₁ : InfoPolicy S₁ K) (τ₂ : InfoPolicy S₂ K) (e₁ : S₁.E) (e₂ : S₂.E) (y₁ : X₁) (y₂ : X₂) :
    (G₁.syncProd G₂ stage₁ stage₂).liftInfo
        (believed (S₁.prod S₂) fun i => own₁ i.1 && own₂ i.2)
        (InfoPolicy.prod own₁ own₂ r₁ r₂ τ₁ τ₂) (e₁, e₂) (y₁, y₂)
      = if believed S₁ own₁ (S₁.owner e₁) = true ∧ believed S₂ own₂ (S₂.owner e₂) = true then
          (G₁.liftInfo (believed S₁ own₁) τ₁ e₁ y₁).prod
            (G₂.liftInfo (believed S₂ own₂) τ₂ e₂ y₂)
        else FinDist.zero := by
  have h1 : (fun i => if believed S₁ own₁ i = true then
        ((G₁.syncProd G₂ stage₁ stage₂).infoTuple
          (believed (S₁.prod S₂) fun i => own₁ i.1 && own₂ i.2) (y₁, y₂) (i, r₂)).map Prod.fst
        else none) = G₁.infoTuple (believed S₁ own₁) y₁ := by
    funext i
    by_cases hi : believed S₁ own₁ i = true
    · have hk : S₁.kind i = Kind.player ∧ own₁ i = false := by simpa [believed] using hi
      simp [EventGameForm.infoTuple, believed, GameSig.prod, hk.1, hk.2,
        EventGameForm.syncProd]
    · simp [EventGameForm.infoTuple, hi]
  have h2 : (fun i => if believed S₂ own₂ i = true then
        ((G₁.syncProd G₂ stage₁ stage₂).infoTuple
          (believed (S₁.prod S₂) fun i => own₁ i.1 && own₂ i.2) (y₁, y₂) (r₁, i)).map Prod.snd
        else none) = G₂.infoTuple (believed S₂ own₂) y₂ := by
    funext i
    by_cases hi : believed S₂ own₂ i = true
    · have hk : S₂.kind i = Kind.player ∧ own₂ i = false := by simpa [believed] using hi
      simp [EventGameForm.infoTuple, believed, GameSig.prod, hr₁, hk.2,
        EventGameForm.syncProd]
    · simp [EventGameForm.infoTuple, hi]
  show (if believed S₁ own₁ (S₁.owner e₁) = true ∧ believed S₂ own₂ (S₂.owner e₂) = true then
      (τ₁ e₁ fun i => if believed S₁ own₁ i = true then
          ((G₁.syncProd G₂ stage₁ stage₂).infoTuple
            (believed (S₁.prod S₂) fun i => own₁ i.1 && own₂ i.2) (y₁, y₂) (i, r₂)).map Prod.fst
          else none).prod
        (τ₂ e₂ fun i => if believed S₂ own₂ i = true then
          ((G₁.syncProd G₂ stage₁ stage₂).infoTuple
            (believed (S₁.prod S₂) fun i => own₁ i.1 && own₂ i.2) (y₁, y₂) (r₁, i)).map Prod.snd
          else none)
    else FinDist.zero) = _
  rw [h1, h2]
  rfl

/-- **The record of a synchronous product**: the modeller's own movers are the pairs of own
movers; the humans who count are paired in their listed order; a goal is a pair of goals
(`GoalSet.prod`); the believed joint policies are products (`InfoPolicy.prod`).  The arguments
`r₁` and `r₂` are one mover of each component, in the first domain the two robots; the product of
the joint policies reads the components' tuples at the pairs with them. -/
def HumanModel.prod [Mul K] (r₁ : S₁.M) (r₂ : S₂.M)
    (H₁ : HumanModel S₁ (GoalSet Γ₁ A₁ X₁ K) A₁ X₁ K)
    (H₂ : HumanModel S₂ (GoalSet Γ₂ A₂ X₂ K) A₂ X₂ K) :
    HumanModel (S₁.prod S₂) (GoalSet (Γ₁ × Γ₂) (A₁ × A₂) (X₁ × X₂) K) (A₁ × A₂) (X₁ × X₂) K where
  own := fun i => H₁.own i.1 && H₂.own i.2
  relevant := fun x => (H₁.relevant x.1).zip (H₂.relevant x.2)
  goals := fun i => (H₁.goals i.1).prod (H₂.goals i.2)
  cond := fun i a => InfoPolicy.prod H₁.own H₂.own r₁ r₂ (H₁.cond i.1 a.1) (H₂.cond i.2 a.2)
  joint := InfoPolicy.prod H₁.own H₂.own r₁ r₂ H₁.joint H₂.joint

/-- **the world model of a synchronous product**: the product of the two forms, with the product
of the two weights on the states (Section 8.4) -/
def WorldModel.syncProd [Semiring K] (W₁ : WorldModel S₁ X₁ K) (W₂ : WorldModel S₂ X₂ K)
    (stage₁ : X₁ → ℕ) (stage₂ : X₂ → ℕ) : WorldModel (S₁.prod S₂) (X₁ × X₂) K :=
  { W₁.toEventGameForm.syncProd W₂.toEventGameForm stage₁ stage₂ with
    importance := W₁.importance.prod W₂.importance }

/-- **no record of the own sub-move**: the owner of a move that is not a waypoint learns nothing
from it.  With the clause `hidden` of `IsSync` this says that nobody's information changes inside
a round.  The image `SyncForm.toGame` does not have this property: there a human's information
state records its own sub-move (`notes/model-design.md`, Section 3.3). -/
def EventGameForm.NoOwnRecord {S : GameSig} {X K : Type} [Zero K] (G : EventGameForm S X K) :
    Prop :=
  ∀ m, G.IsMove m → G.wp m.e m.y = false → G.info (S.owner m.e) m.dst = G.info (S.owner m.e) m.src

/-- **The synchronous product does not lead out of the first domain**, for two members with the
same number of humans in which nobody's information state records its own sub-move.  Without
the last hypothesis the statement is false (`SyncExample.syncProd_not_hidden`). -/
theorem IsSync.prod [Field K] [LinearOrder K] [IsStrictOrderedRing K] {W₁ : WorldModel S₁ X₁ K}
    {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
    {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K} {r₁ : S₁.M} {r₂ : S₂.M}
    {humans₁ : List S₁.M} {humans₂ : List S₂.M} {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ}
    (h₁ : IsSync W₁ H₁ r₁ humans₁ stage₁) (h₂ : IsSync W₂ H₂ r₂ humans₂ stage₂)
    (hn : humans₁.length = humans₂.length) (hq₁ : W₁.toEventGameForm.NoOwnRecord)
    (hq₂ : W₂.toEventGameForm.NoOwnRecord) :
    IsSync (W₁.syncProd W₂ stage₁ stage₂) (HumanModel.prod r₁ r₂ H₁ H₂) (r₁, r₂)
      (humans₁.zip humans₂) (syncProdStage stage₁ stage₂ (humans₁.length + 2)) := by
  sorry

end Prod

namespace SyncExample

/-- **The clause `hidden` of the first domain fails in the product of two images.**  In the
product of the example with itself, take the pair of the humans' sub-moves.  The pair of the
human of the first component and the robot of the second is a mover of the product that does not
own this move, and its information changes with it, because the human's information state
records its own sub-move.  So `IsSync.prod` needs a hypothesis like `NoOwnRecord`, or the clause
`hidden` a restriction to the movers of a round. -/
theorem syncProd_not_hidden :
    ∃ (i : (form.sig.prod form.sig).M)
      (m : Move (form.sig.prod form.sig)
        (SyncState (Fin 3) Bool Bool × SyncState (Fin 3) Bool Bool)),
      (game.syncProd game SyncState.stage SyncState.stage).IsMove m ∧
        (game.syncProd game SyncState.stage SyncState.stage).wp m.e m.y = false ∧
        i ≠ (form.sig.prod form.sig).owner m.e ∧
        (game.syncProd game SyncState.stage SyncState.stage).info i m.dst
          ≠ (game.syncProd game SyncState.stage SyncState.stage).info i m.src :=
  ⟨(SyncMover.human 0, SyncMover.robot),
    ⟨(.mid 0 false [], .mid 0 false []), (SyncMover.human 0, SyncMover.human 0),
      (.mid 0 false [], .mid 0 false []), (SyncAct.h false, SyncAct.h false),
      (.mid 0 false [false], .mid 0 false [false])⟩,
    by decide +kernel, by decide +kernel,
    by
      show ((SyncMover.human 0 : SyncMover 1), (SyncMover.robot : SyncMover 1))
        ≠ (SyncMover.human 0, SyncMover.human 0)
      decide,
    by decide +kernel⟩

end SyncExample

/-- **Independence, for the predicate**, without discounting: at a pair of states at which
rounds start, and under a product of legal profiles, the kernel of the waypoint chain of the
product is the product of the two kernels.  With a weight on the moves the kernel of a round of
the product is the weight of a duration of 1 times this product (`notes/model-design.md`,
Section 2.11). -/
theorem IsSync.prod_nextWaypointAt {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [Semiring K]
    [PartialOrder K] {W₁ : WorldModel S₁ X₁ K} {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
    {W₂ : WorldModel S₂ X₂ K} {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
    {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
    {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ}
    (h₁ : IsSync W₁ H₁ r₁ humans₁ stage₁) (h₂ : IsSync W₂ H₂ r₂ humans₂ stage₂)
    (hn : humans₁.length = humans₂.length) {π₁ : Profile S₁ K}
    {π₂ : Profile S₂ K} (hπ₁ : π₁.Legal) (hπ₂ : π₂.Legal) {x₁ : X₁} {x₂ : X₂}
    (hx₁ : stage₁ x₁ = 0) (hx₂ : stage₂ x₂ = 0) :
    (W₁.toEventGameForm.syncProd W₂.toEventGameForm stage₁ stage₂).nextWaypointAt (fun _ => 1)
        ((W₁.toEventGameForm.syncProd W₂.toEventGameForm stage₁ stage₂).lift (π₁.prod π₂))
        (x₁, x₂)
      = Meas.bind (W₁.nextWaypointAt (fun _ => 1) (W₁.lift π₁) x₁) fun z₁ =>
          Meas.map (fun z₂ => (z₁, z₂)) (W₂.nextWaypointAt (fun _ => 1) (W₂.lift π₂) x₂) := by
  sorry

/-! ### The time horizon on event game forms -/

/-- **A time horizon** of an event game form with rounds: `T x` is the number of rounds that
remain at `x`.  A state at which a round starts is terminal exactly where `T` is 0; inside a
round `T` does not change; the waypoint move, which ends the round, lowers `T` by exactly one;
and no play ends inside a round, without which `T` would not count the rounds that remain. -/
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

/-- a move of the product is a pair of moves of the components, made at a common stage -/
theorem EventGameForm.syncProd_isMove {S₁ S₂ : GameSig} {X₁ X₂ K : Type} [Semiring K]
    (G₁ : EventGameForm S₁ X₁ K) (G₂ : EventGameForm S₂ X₂ K) (stage₁ : X₁ → ℕ)
    (stage₂ : X₂ → ℕ) {m : Move (S₁.prod S₂) (X₁ × X₂)}
    (hm : (G₁.syncProd G₂ stage₁ stage₂).IsMove m) :
    stage₁ m.src.1 = stage₂ m.src.2 ∧ G₁.IsMove ⟨m.src.1, m.e.1, m.y.1, m.a.1, m.dst.1⟩ ∧
      G₂.IsMove ⟨m.src.2, m.e.2, m.y.2, m.a.2, m.dst.2⟩ := by
  obtain ⟨hpre, hmenu, hland⟩ := hm
  have hst : stage₁ m.src.1 = stage₂ m.src.2 := by
    by_contra hne
    obtain ⟨w, hw, -⟩ := hpre
    simp [EventGameForm.syncProd, hne, FinDist.zero] at hw
  have hpre' : (((G₁.pre m.src.1).prod (G₂.pre m.src.2)).map fun p =>
      (((p.1.1, p.2.1) : (S₁.prod S₂).E), (p.1.2, p.2.2))).Charges (m.e, m.y) := by
    have h := hpre
    simp only [EventGameForm.syncProd, hst, ↓reduceIte] at h
    exact h
  obtain ⟨p, hp, hpe⟩ := FinDist.charges_map_iff.1 hpre'
  obtain ⟨hp1, hp2⟩ := FinDist.Charges.of_prod hp
  have hpe' : ((p.1.1, p.2.1), (p.1.2, p.2.2)) = (m.e, m.y) := hpe
  obtain ⟨he, hy⟩ := Prod.mk.inj hpe'
  have q1 : (G₁.pre m.src.1).Charges (m.e.1, m.y.1) := by rw [← he, ← hy]; exact hp1
  have q2 : (G₂.pre m.src.2).Charges (m.e.2, m.y.2) := by rw [← he, ← hy]; exact hp2
  obtain ⟨hl1, hl2⟩ := FinDist.Charges.of_prod hland
  obtain ⟨hm1, hm2⟩ := List.pair_mem_product.1 hmenu
  exact ⟨hst, ⟨q1, hm1, hl1⟩, ⟨q2, hm2, hl2⟩⟩

/-- where the components are at the same stage, the product is terminal exactly where one of
them is -/
theorem EventGameForm.syncProd_isTerminal {S₁ S₂ : GameSig} {X₁ X₂ K : Type} [Semiring K]
    (G₁ : EventGameForm S₁ X₁ K) (G₂ : EventGameForm S₂ X₂ K) (stage₁ : X₁ → ℕ)
    (stage₂ : X₂ → ℕ) {x : X₁ × X₂} (hst : stage₁ x.1 = stage₂ x.2) :
    (G₁.syncProd G₂ stage₁ stage₂).isTerminal x = (G₁.isTerminal x.1 || G₂.isTerminal x.2) := by
  simp only [EventGameForm.isTerminal, EventGameForm.syncProd, hst, ↓reduceIte, FinDist.map,
    FinDist.prod, FinDist.bind]
  rcases (G₁.pre x.1).entries with _ | ⟨a, l⟩ <;> rcases (G₂.pre x.2).entries with _ | ⟨b, l'⟩ <;>
    simp

/-- **The members of the first domain with a time horizon are closed under the product**: the
horizon of the product is the smaller of the two. -/
theorem IsSync.prod_hasHorizon {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [Semiring K]
    [PartialOrder K] {W₁ : WorldModel S₁ X₁ K} {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
    {W₂ : WorldModel S₂ X₂ K} {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
    {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
    {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ}
    (h₁ : IsSync W₁ H₁ r₁ humans₁ stage₁) (h₂ : IsSync W₂ H₂ r₂ humans₂ stage₂)
    (hn : humans₁.length = humans₂.length) {T₁ : X₁ → ℕ} {T₂ : X₂ → ℕ}
    (hT₁ : W₁.toEventGameForm.HasHorizon stage₁ T₁)
    (hT₂ : W₂.toEventGameForm.HasHorizon stage₂ T₂) :
    (W₁.toEventGameForm.syncProd W₂.toEventGameForm stage₁ stage₂).HasHorizon
      (syncProdStage stage₁ stage₂ (humans₁.length + 2)) fun x => min (T₁ x.1) (T₂ x.2) := by
  refine ⟨fun x hx => ?_, fun m hm hw => ?_, fun m hm hw => ?_, fun m hm ht => ?_⟩
  · have hst : stage₁ x.1 = stage₂ x.2 ∧ stage₁ x.1 = 0 := by
      unfold syncProdStage at hx
      split at hx
      · exact ⟨‹_›, hx⟩
      · omega
    rw [EventGameForm.syncProd_isTerminal _ _ _ _ hst.1, Bool.or_eq_true,
      hT₁.terminal_iff _ hst.2, hT₂.terminal_iff _ (hst.1 ▸ hst.2)]
    show T₁ x.1 = 0 ∨ T₂ x.2 = 0 ↔ min (T₁ x.1) (T₂ x.2) = 0
    omega
  · obtain ⟨hst, hm1, hm2⟩ :=
      EventGameForm.syncProd_isMove W₁.toEventGameForm W₂.toEventGameForm stage₁ stage₂ hm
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
      EventGameForm.syncProd_isMove W₁.toEventGameForm W₂.toEventGameForm stage₁ stage₂ hm
    have hw' : (W₁.wp m.e.1 m.y.1 && W₂.wp m.e.2 m.y.2) = true := hw
    rw [Bool.and_eq_true] at hw'
    have e1 : T₁ m.dst.1 + 1 = T₁ m.src.1 := hT₁.step _ hm1 hw'.1
    have e2 : T₂ m.dst.2 + 1 = T₂ m.src.2 := hT₂.step _ hm2 hw'.2
    show min (T₁ m.dst.1) (T₂ m.dst.2) + 1 = min (T₁ m.src.1) (T₂ m.src.2)
    omega
  · obtain ⟨hst, hm1, hm2⟩ :=
      EventGameForm.syncProd_isMove W₁.toEventGameForm W₂.toEventGameForm stage₁ stage₂ hm
    have w1 := h₁.wp_iff m.src.1 (m.e.1, m.y.1) hm1.1
    have w2 := h₂.wp_iff m.src.2 (m.e.2, m.y.2) hm2.1
    have s1 : stage₁ m.dst.1 = if stage₁ m.src.1 = humans₁.length + 1 then 0
        else stage₁ m.src.1 + 1 := h₁.stage_next _ hm1
    have s2 : stage₂ m.dst.2 = if stage₂ m.src.2 = humans₂.length + 1 then 0
        else stage₂ m.src.2 + 1 := h₂.stage_next _ hm2
    have hdst : stage₁ m.dst.1 = stage₂ m.dst.2 := by rw [s1, s2, hst, hn]
    rw [EventGameForm.syncProd_isTerminal _ _ _ _ hdst, Bool.or_eq_true] at ht
    have hk : stage₁ m.src.1 = humans₁.length + 1 := by
      rcases ht with ht | ht
      · exact w1.1 (hT₁.whole _ hm1 ht)
      · rw [hst, w2.1 (hT₂.whole _ hm2 ht), hn]
    show (W₁.wp m.e.1 m.y.1 && W₂.wp m.e.2 m.y.2) = true
    rw [Bool.and_eq_true]
    exact ⟨w1.2 hk, w2.2 (by rw [← hst, hk, hn])⟩

/-- **Equal horizons are kept along a play**, for the predicate: a move of the product from a
pair of states with the same time horizon leads to a pair with the same time horizon. -/
theorem IsSync.prod_horizon_eq {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [Semiring K]
    [PartialOrder K] {W₁ : WorldModel S₁ X₁ K} {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
    {W₂ : WorldModel S₂ X₂ K} {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
    {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
    {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ}
    (h₁ : IsSync W₁ H₁ r₁ humans₁ stage₁) (h₂ : IsSync W₂ H₂ r₂ humans₂ stage₂)
    (hn : humans₁.length = humans₂.length) {T₁ : X₁ → ℕ} {T₂ : X₂ → ℕ}
    (hT₁ : W₁.toEventGameForm.HasHorizon stage₁ T₁)
    (hT₂ : W₂.toEventGameForm.HasHorizon stage₂ T₂) {m : Move (S₁.prod S₂) (X₁ × X₂)}
    (hm : (W₁.toEventGameForm.syncProd W₂.toEventGameForm stage₁ stage₂).IsMove m)
    (hT : T₁ m.src.1 = T₂ m.src.2) : T₁ m.dst.1 = T₂ m.dst.2 := by
  obtain ⟨hst, hm1, hm2⟩ :=
    EventGameForm.syncProd_isMove W₁.toEventGameForm W₂.toEventGameForm stage₁ stage₂ hm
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
