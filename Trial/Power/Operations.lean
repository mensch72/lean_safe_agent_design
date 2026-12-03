import Trial.Power.Sync

/-!
# Trial: the operations on models that the axioms speak about (plan task 2.1 (d))

The specification is Section 6.4 of `notes/power-axiomatics.md`.  An axiom that applies an
operation to a model presupposes that the operation does not lead out of the domain (plan
decision 16 (b)); that it does not is stated here with each operation, and where it does, that is
stated.  No metric and no axiom is here.

Four operations of the printed axioms act on models: adding a goal (I4), adding a human (P4),
adding a final state (T4), and the product (I7), (P8), (T8), (L5).  The others (transfers,
discounting all capabilities alike, prepending, swapping) act on value profiles or value
sequences; whether the realised values are closed under them is a matter of part (e).

## What is here

* **On a `SyncModel`** (the first domain as a type): `SyncModel.addGoal`, `SyncModel.addHuman` (a
  bystander: the transition kernel does not read its action), `SyncModel.delay` (a state before a
  given state, in no goal: the example in the footnote of (I6)) with `SyncModel.delayPolicy`,
  `SyncModel.prod` with `SyncModel.prodPolicy`, and `SyncForm.HasHorizon` (a time horizon: the
  number of steps that remain).
* **On an event game form with data** (the first domain as a predicate): `PowerData.addGoal`,
  and the product, `GameSig.prod`, `Profile.prod`, `EventGameForm.syncProd`, `syncProdStage`,
  `PowerData.prod`; and `EventGameForm.HasHorizon`.  Adding a human and the delay are not written
  for the predicate: each needs new states for a whole round and the event types of the movers as
  witnesses.
* **A helper**: `FinDist.prod`, the law of a pair of independent draws, with
  `FinDist.Charges.of_prod` (proved).
* **Statements, proved**: `SyncModel.addGoal_wf` (adding a goal does not lead out of the domain);
  `SyncModel.delay_form_wf` (a delay keeps the laws of the form); `SyncModel.delay_not_wf`: **a
  delay leads out of the first domain**, because the new state lies in no goal, against coverage
  (G1); and, on the time horizon, `SyncModel.prod_hasHorizon` (the product of two models with
  horizons has the smaller horizon), `SyncModel.prod_horizon_eq` (equal horizons are kept along a
  play), `SyncModel.prod_terminal_eq` (with equal horizons both components stop together), with
  the helper `SyncModel.prod_jointAction`; and the same for the predicate,
  `IsSync.prod_hasHorizon` and `IsSync.prod_horizon_eq`, with the helpers
  `EventGameForm.syncProd_isMove` (a move of the product is a pair of moves of the components)
  and `EventGameForm.syncProd_isTerminal`.
* **Statements, without proof** (`sorry`; Stage 3, plan task 3.8 (b)): `SyncModel.addHuman_wf`,
  `SyncModel.addHuman_stepLaw`, `SyncModel.prod_wf`, `SyncModel.prod_stepLaw` (independence),
  `IsSync.addGoal`, `IsSync.prod`, `IsSync.prod_nextWaypointAt` (independence at the level of the
  waypoint chain, at a rate at which neither component is discounted).

## The product is a partial operation (question E2)

The user's ruling of 3 December 2026: products are considered only for components with the same
time horizon.  Defined: the synchronous product as printed, in which a pair of goals is attained
where both are attained at the same time.  The definitions are total; the hypothesis that the
horizons agree is carried by the statements that need it and by the axioms (I7), (P8), (T8) and
(L5) of part (e), in the last two of which "one-shot" is horizon 1.  At a pair of states with the
same horizon both components stop together, and a play from such a pair stays among such pairs;
at other pairs the product stops as soon as one component stops, which is immaterial.  The
closure statements and the independence statements hold for all pairs and do not carry the
hypothesis.  Named in the specification and not defined: the conjunction "each goal attained
while it is relevant", which is not a reach goal; the sequential composition.  No operation is
defined for (T4).

## Awkward spots

* **Every operation changes a type**: the labels become `Option Γ`, `Γ ⊕ Γ'` or pairs, the states
  `Option St` or pairs.  An axiom that compares a model with its image therefore speaks about two
  types, which the abstract objects of part (c) allow.
* **The stage maps are arguments of the product on event game forms.**  A state in which the
  components are at different stages must have no draw, or the laws of the domain would fail
  there; and the stage map of the product needs a value for such states that no round reaches.
* **The kind of a pair of movers** has to be defined for the pairs that own no move (a robot
  paired with a human); it is that of the first component.
* **The discount weights and the occupation of the product** are taken from the first component.
  This is an arbitrary choice.  An event game form carries time data that the first domain does
  not constrain (the user's ruling, 3 December 2026: a discount factor is a parameter of a
  metric, not of the domain), so the product must fill these fields and nothing in the domain
  says how.  The type representation has no such fields.
* **Adding a goal to the data needs a new goal-averaging measure**, because the old one does not
  charge the new label; the closure statement is for the flat case only.
* **What the product costs in each representation**, as counted in this file, without docstrings.
  As a type: 2 definitions (`SyncModel.prod`, `prodPolicy`), 13 lines; 2 statements, 10 lines.
  As a predicate: 5 definitions (`GameSig.prod`, `Profile.prod`, `syncProdStage`,
  `EventGameForm.syncProd`, `PowerData.prod`), 38 lines; 2 statements, 22 lines, of which the
  independence statement needs the kernel of the waypoint chain and the hypothesis that neither
  component is discounted at the rate.  `FinDist.prod` (2 lines) serves both.
* **The time horizon in each representation**, counted in the same way.  As a type: 1 definition
  (`SyncForm.HasHorizon`), 4 lines; 3 statements with their proofs, 40 lines; 2 helper lemmas, 18
  lines.  As a predicate: 1 definition (`EventGameForm.HasHorizon`), 6 lines; 2 statements with
  their proofs, 78 lines; 2 helper lemmas, 33 lines.  The predicate needs the clause that no play
  ends inside a round (`WaypointBeforeEnd`), which the type has by construction, and its proofs
  first take a move of the product apart into moves of the components.
* **Adding a goal in each representation**: as a type, a definition of 12 lines and a proved
  statement; as a predicate, a definition of 20 lines (the game form is not touched, the data
  have seven fields) and a statement without proof.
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

/-- **Adding a goal** for the human `h`: the new label is `none`, with the target `t` and the
goal-conditioned policy `pol`; the old labels are `some g`. -/
def addGoal (M : SyncModel n St Ar Ah Γ K) (h : Fin n) (t : St → Bool)
    (pol : St → FinDist K Ah) : SyncModel n St Ar Ah (Option Γ) K where
  toSyncForm := M.toSyncForm
  goals := fun i => (M.goals i).map some ++ if i = h then [none] else []
  target := fun g s =>
    match g with
    | some g => M.target g s
    | none => t s
  humanPol := fun i g s =>
    match g with
    | some g => M.humanPol i g s
    | none => pol s

theorem addGoal_wf [Semiring K] [PartialOrder K] (M : SyncModel n St Ar Ah Γ K) (hM : M.WF)
    (h : Fin n) (t : St → Bool) {pol : St → FinDist K Ah}
    (hpol : IsPolicy (M.humanMenu h) pol) : (M.addGoal h t pol).WF := by
  refine ⟨hM.form, fun i => ?_, fun i g hg => ?_, fun i s => ?_⟩
  · have h1 : ((M.goals i).map some).Nodup :=
      (hM.goals_nodup i).map (Option.some_injective _)
    by_cases hi : i = h
    · subst hi
      simp [addGoal, List.nodup_append, h1]
    · simp [addGoal, hi, h1]
  · simp only [addGoal, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨g', hg', rfl⟩ | hg
    · exact hM.pol i g' hg'
    · by_cases hi : i = h
      · simp only [hi, ↓reduceIte, List.mem_singleton] at hg
        subst hg
        subst hi
        exact hpol
      · simp [hi] at hg
  · obtain ⟨g, hg, hgs⟩ := hM.coverage i s
    exact ⟨some g, by simp [addGoal, hg], hgs⟩

/-! ### Adding a human ((P4)) -/

/-- **Adding a human** whose actions the transition kernel does not read (a bystander): the new
human is the last one, with the menu `menu`, the goal labels `goals'` with the targets `target'`,
and the goal-conditioned policies `pol'`.  The labels of the old humans are `Sum.inl g`. -/
def addHuman {Γ' : Type} (M : SyncModel n St Ar Ah Γ K) (menu : St → List Ah)
    (goals' : List Γ') (target' : Γ' → St → Bool) (pol' : Γ' → St → FinDist K Ah) :
    SyncModel (n + 1) St Ar Ah (Γ ⊕ Γ') K where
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
  humanPol := fun h g s =>
    match g with
    | .inl g => if hh : h.val < n then M.humanPol ⟨h.val, hh⟩ g s else FinDist.zero
    | .inr g => pol' g s

theorem addHuman_wf {Γ' : Type} [Semiring K] [PartialOrder K] (M : SyncModel n St Ar Ah Γ K)
    (hM : M.WF) {menu : St → List Ah} {goals' : List Γ'} {target' : Γ' → St → Bool}
    {pol' : Γ' → St → FinDist K Ah}
    (hmenu : ∀ s, M.terminal s = false → menu s ≠ [] ∧ (menu s).Nodup)
    (hgoals : goals'.Nodup) (hpol : ∀ g ∈ goals', IsPolicy menu (pol' g))
    (hcov : ∀ s, ∃ g ∈ goals', target' g s = true) :
    (M.addHuman menu goals' target' pol').WF := by
  sorry

/-- the step law does not read the policy of the added human, if that policy is a probability -/
theorem addHuman_stepLaw {Γ' : Type} [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (M : SyncModel n St Ar Ah Γ K) (menu : St → List Ah) (goals' : List Γ')
    (target' : Γ' → St → Bool) (pol' : Γ' → St → FinDist K Ah) (πr : St → FinDist K Ar)
    (πh : Fin (n + 1) → St → FinDist K Ah) (s : St) (hlast : (πh (Fin.last n) s).IsProb) :
    ((M.addHuman menu goals' target' pol').stepLaw πr πh s).toFinsupp
      = (M.stepLaw πr (fun h => πh h.castSucc) s).toFinsupp := by
  sorry

/-! ### A delay: a deterministic step before a state ((I6), (P5), (T7), (L4)) -/

/-- **A delay before the state `s₀`**: a new state `none`, which is not terminal, lies in no
goal, and leads to `s₀` for sure, whatever the players do; `ar` and `ah` are the single actions
at the new state. -/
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
  humanPol := fun h g => fun
    | none => FinDist.pure ah
    | some s => M.humanPol h g s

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

/-- **The synchronous product of two models with the same players**, as printed in (I7): a state
is a pair of states, each player's action a pair of actions, the transitions are independent, a
goal is a pair of goals, attained where both are attained at the same time, and the policy of a
human for a pair of goals is the product of the policies.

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
  humanPol := fun h g s => (M₁.humanPol h g.1 s.1).prod (M₂.humanPol h g.2 s.2)

/-- the product of two policies -/
def prodPolicy {A₁ A₂ : Type} [Mul K] (π₁ : St₁ → FinDist K A₁) (π₂ : St₂ → FinDist K A₂) :
    St₁ × St₂ → FinDist K (A₁ × A₂) := fun s => (π₁ s.1).prod (π₂ s.2)

/-- **The product does not lead out of the first domain.** -/
theorem prod_wf [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (M₁ : SyncModel n St₁ Ar₁ Ah₁ Γ₁ K) (M₂ : SyncModel n St₂ Ar₂ Ah₂ Γ₂ K) (h₁ : M₁.WF)
    (h₂ : M₂.WF) : (M₁.prod M₂).WF := by
  sorry

/-- **Independence**: under product policies, the step law of the product is the product of the
step laws. -/
theorem prod_stepLaw [CommSemiring K] (M₁ : SyncModel n St₁ Ar₁ Ah₁ Γ₁ K)
    (M₂ : SyncModel n St₂ Ar₂ Ah₂ Γ₂ K) (π₁ : St₁ → FinDist K Ar₁) (π₂ : St₂ → FinDist K Ar₂)
    (ρ₁ : Fin n → St₁ → FinDist K Ah₁) (ρ₂ : Fin n → St₂ → FinDist K Ah₂) (s : St₁ × St₂) :
    ((M₁.prod M₂).stepLaw (prodPolicy π₁ π₂) (fun h => prodPolicy (ρ₁ h) (ρ₂ h)) s).toFinsupp
      = ((M₁.stepLaw π₁ ρ₁ s.1).prod (M₂.stepLaw π₂ ρ₂ s.2)).toFinsupp := by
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

/-! ### On event game forms with the data of part (a): adding a goal -/

namespace PowerData

variable {S : GameSig} {Γ X K : Type}

/-- **Adding a goal** for the mover `h`: the new label is `none`, with the meaning `m`, the
weight `w` and the goal-conditioned policy `pol`; the goal-averaging measure `avg'` of `h` is
given anew, since it must charge the new label.  The game form is not changed. -/
def addGoal (D : PowerData S Γ X K) (h : S.M) (m : Meaning X) (w : K) (pol : Profile S K)
    (avg' : X → FinDist K (Option Γ)) : PowerData S (Option Γ) X K where
  humans := D.humans
  ai := D.ai
  goals := fun i => (D.goals i).map some ++ if i = h then [none] else []
  spec :=
    { meaning := fun g =>
        match g with
        | some g => D.spec.meaning g
        | none => m
      weight := fun g =>
        match g with
        | some g => D.spec.weight g
        | none => w }
  avg := fun i x => if i = h then avg' x else (D.avg i x).map some
  stateWeight := D.stateWeight
  pol := fun g =>
    match g with
    | some g => D.pol g
    | none => pol

end PowerData

/-- **Adding a reach goal does not lead out of the first domain**, in the flat case: the weight
is 1 and the goal-averaging measure is uniform on the enlarged list. -/
theorem IsSync.addGoal {S : GameSig} {Γ X Rate K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {G : EventGameForm S X Rate K} {D : PowerData S Γ X K} {r : S.M}
    {stage : X → ℕ} (hGD : IsSync G D r stage) (h : S.M) (t : X → Bool) {pol : Profile S K}
    (hpol : pol.LegalFor h) :
    IsSync G
      (D.addGoal h (Meaning.reach t) 1 pol fun _ =>
        FinDist.uniformOn ((D.goals h).map some ++ [none]))
      r stage := by
  sorry

/-! ### On event game forms with the data of part (a): the synchronous product -/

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

variable {S₁ S₂ : GameSig} {X₁ X₂ Rate K : Type}

/-- **The synchronous product of two event game forms with synchronous rounds**: both components
make their sub-move of the same stage at once.  The stage maps are arguments, because a state in
which the components are at different stages must have no draw.  The product is a partial
operation, considered at pairs of states with the same time horizon
(`EventGameForm.HasHorizon`); at other pairs it stops as soon as one component stops.  The
discount weights and the occupation kernel are those of the first
component.  This is an arbitrary choice: an event game form has these fields, and the first
domain does not constrain them (the user's ruling, 3 December 2026). -/
def syncProd [Semiring K] (G₁ : EventGameForm S₁ X₁ Rate K) (G₂ : EventGameForm S₂ X₂ Rate K)
    (stage₁ : X₁ → ℕ) (stage₂ : X₂ → ℕ) : EventGameForm (S₁.prod S₂) (X₁ × X₂) Rate K where
  info := fun i x => (G₁.info i.1 x.1, G₂.info i.2 x.2)
  pre := fun x =>
    if stage₁ x.1 = stage₂ x.2 then
      ((G₁.pre x.1).prod (G₂.pre x.2)).map fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
    else FinDist.zero
  disc := fun ω x e y => G₁.disc ω x.1 e.1 y.1
  occ := fun ω x => (G₁.occ ω x.1).map fun z => (z, x.2)
  land := fun e y a => (G₁.land e.1 y.1 a.1).prod (G₂.land e.2 y.2 a.2)
  wp := fun e y => G₁.wp e.1 y.1 && G₂.wp e.2 y.2
  rank := fun x => G₁.rank x.1 + G₂.rank x.2

end EventGameForm

namespace PowerData

variable {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type}

/-- **The data of a synchronous product**: the humans are paired in their listed order; a goal
is a pair of goals, and a pair of reach goals is attained where both are attained at the same
time (as printed in (I7)); weights multiply; the goal-averaging measures and the goal-conditioned
policies are products. -/
def prod [Semiring K] (D₁ : PowerData S₁ Γ₁ X₁ K) (D₂ : PowerData S₂ Γ₂ X₂ K) :
    PowerData (S₁.prod S₂) (Γ₁ × Γ₂) (X₁ × X₂) K where
  humans := D₁.humans.zip D₂.humans
  ai := fun i => D₁.ai i.1 && D₂.ai i.2
  goals := fun i => (D₁.goals i.1).product (D₂.goals i.2)
  spec :=
    { meaning := fun g =>
        match D₁.spec.meaning g.1, D₂.spec.meaning g.2 with
        | Meaning.reach t₁, Meaning.reach t₂ => Meaning.reach fun x => t₁ x.1 && t₂ x.2
        | _, _ => Meaning.reach fun _ => false
      weight := fun g => D₁.spec.weight g.1 * D₂.spec.weight g.2 }
  avg := fun i x => (D₁.avg i.1 x.1).prod (D₂.avg i.2 x.2)
  stateWeight := fun i x => D₁.stateWeight i.1 x.1 * D₂.stateWeight i.2 x.2
  pol := fun g => (D₁.pol g.1).prod (D₂.pol g.2)

end PowerData

/-- **The synchronous product does not lead out of the first domain**, for two members with the
same number of humans. -/
theorem IsSync.prod {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ Rate K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {G₁ : EventGameForm S₁ X₁ Rate K} {D₁ : PowerData S₁ Γ₁ X₁ K}
    {G₂ : EventGameForm S₂ X₂ Rate K} {D₂ : PowerData S₂ Γ₂ X₂ K} {r₁ : S₁.M} {r₂ : S₂.M}
    {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ} (h₁ : IsSync G₁ D₁ r₁ stage₁)
    (h₂ : IsSync G₂ D₂ r₂ stage₂) (hn : D₁.humans.length = D₂.humans.length) :
    IsSync (G₁.syncProd G₂ stage₁ stage₂) (D₁.prod D₂) (r₁, r₂)
      (syncProdStage stage₁ stage₂ (D₁.humans.length + 2)) := by
  sorry

/-- **Independence, for the predicate**, at a rate at which neither component is discounted: at
a pair of states at which rounds start, and under a product of legal profiles, the kernel of the
waypoint chain of the product is the product of the two kernels.  Without the hypotheses `hd₁`
and `hd₂` the statement would depend on the choice of the discount weights of the product, which
the domain does not determine.  (With the choice made in `EventGameForm.syncProd`, `hd₂` alone
would do; `hd₁` is kept so that the statement does not rest on that choice.) -/
theorem IsSync.prod_nextWaypointAt {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ Rate K : Type} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {G₁ : EventGameForm S₁ X₁ Rate K}
    {D₁ : PowerData S₁ Γ₁ X₁ K} {G₂ : EventGameForm S₂ X₂ Rate K} {D₂ : PowerData S₂ Γ₂ X₂ K}
    {r₁ : S₁.M} {r₂ : S₂.M} {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ}
    (h₁ : IsSync G₁ D₁ r₁ stage₁) (h₂ : IsSync G₂ D₂ r₂ stage₂)
    (hn : D₁.humans.length = D₂.humans.length) (ω : Rate)
    (hd₁ : ∀ x p, (G₁.pre x).Charges p → G₁.disc ω x p.1 p.2 = 1)
    (hd₂ : ∀ x p, (G₂.pre x).Charges p → G₂.disc ω x p.1 p.2 = 1) {π₁ : Profile S₁ K}
    {π₂ : Profile S₂ K} (hπ₁ : π₁.Legal) (hπ₂ : π₂.Legal) {x₁ : X₁} {x₂ : X₂}
    (hx₁ : stage₁ x₁ = 0) (hx₂ : stage₂ x₂ = 0) :
    (G₁.syncProd G₂ stage₁ stage₂).nextWaypointAt ω (π₁.prod π₂) (x₁, x₂)
      = Meas.bind (G₁.nextWaypointAt ω π₁ x₁) fun z₁ =>
          Meas.map (fun z₂ => (z₁, z₂)) (G₂.nextWaypointAt ω π₂ x₂) := by
  sorry

/-! ### The time horizon on event game forms -/

/-- **A time horizon** of an event game form with rounds: `T x` is the number of rounds that
remain at `x`.  A state at which a round starts is terminal exactly where `T` is 0; inside a
round `T` does not change; the waypoint move, which ends the round, lowers `T` by exactly one;
and no play ends inside a round, without which `T` would not count the rounds that remain. -/
structure EventGameForm.HasHorizon {S : GameSig} {X Rate K : Type} [Zero K]
    (G : EventGameForm S X Rate K) (stage : X → ℕ) (T : X → ℕ) : Prop where
  /-- a state at which a round starts is terminal exactly where no round remains -/
  terminal_iff : ∀ x, stage x = 0 → (G.isTerminal x = true ↔ T x = 0)
  /-- inside a round the horizon does not change -/
  inside : ∀ m, G.IsMove m → G.wp m.e m.y = false → T m.dst = T m.src
  /-- the move that ends a round takes exactly one step -/
  step : ∀ m, G.IsMove m → G.wp m.e m.y = true → T m.dst + 1 = T m.src
  /-- no play ends inside a round -/
  whole : G.WaypointBeforeEnd

/-- a move of the product is a pair of moves of the components, made at a common stage -/
theorem EventGameForm.syncProd_isMove {S₁ S₂ : GameSig} {X₁ X₂ Rate K : Type} [Semiring K]
    (G₁ : EventGameForm S₁ X₁ Rate K) (G₂ : EventGameForm S₂ X₂ Rate K) (stage₁ : X₁ → ℕ)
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
theorem EventGameForm.syncProd_isTerminal {S₁ S₂ : GameSig} {X₁ X₂ Rate K : Type} [Semiring K]
    (G₁ : EventGameForm S₁ X₁ Rate K) (G₂ : EventGameForm S₂ X₂ Rate K) (stage₁ : X₁ → ℕ)
    (stage₂ : X₂ → ℕ) {x : X₁ × X₂} (hst : stage₁ x.1 = stage₂ x.2) :
    (G₁.syncProd G₂ stage₁ stage₂).isTerminal x = (G₁.isTerminal x.1 || G₂.isTerminal x.2) := by
  simp only [EventGameForm.isTerminal, EventGameForm.syncProd, hst, ↓reduceIte, FinDist.map,
    FinDist.prod, FinDist.bind]
  rcases (G₁.pre x.1).entries with _ | ⟨a, l⟩ <;> rcases (G₂.pre x.2).entries with _ | ⟨b, l'⟩ <;>
    simp

/-- **The members of the first domain with a time horizon are closed under the product**: the
horizon of the product is the smaller of the two. -/
theorem IsSync.prod_hasHorizon {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ Rate K : Type} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {G₁ : EventGameForm S₁ X₁ Rate K}
    {D₁ : PowerData S₁ Γ₁ X₁ K} {G₂ : EventGameForm S₂ X₂ Rate K} {D₂ : PowerData S₂ Γ₂ X₂ K}
    {r₁ : S₁.M} {r₂ : S₂.M} {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ}
    (h₁ : IsSync G₁ D₁ r₁ stage₁) (h₂ : IsSync G₂ D₂ r₂ stage₂)
    (hn : D₁.humans.length = D₂.humans.length) {T₁ : X₁ → ℕ} {T₂ : X₂ → ℕ}
    (hT₁ : G₁.HasHorizon stage₁ T₁) (hT₂ : G₂.HasHorizon stage₂ T₂) :
    (G₁.syncProd G₂ stage₁ stage₂).HasHorizon
      (syncProdStage stage₁ stage₂ (D₁.humans.length + 2)) fun x => min (T₁ x.1) (T₂ x.2) := by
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
  · obtain ⟨hst, hm1, hm2⟩ := EventGameForm.syncProd_isMove G₁ G₂ stage₁ stage₂ hm
    have w1 := h₁.wp_iff m.src.1 (m.e.1, m.y.1) hm1.1
    have w2 := h₂.wp_iff m.src.2 (m.e.2, m.y.2) hm2.1
    have hk : ¬ stage₁ m.src.1 = D₁.humans.length + 1 := by
      intro hk
      have a : G₁.wp m.e.1 m.y.1 = true := w1.2 hk
      have b : G₂.wp m.e.2 m.y.2 = true := w2.2 (by rw [← hst, hk, hn])
      have hw' : (G₁.wp m.e.1 m.y.1 && G₂.wp m.e.2 m.y.2) = false := hw
      simp [a, b] at hw'
    have e1 : T₁ m.dst.1 = T₁ m.src.1 :=
      hT₁.inside _ hm1 (Bool.eq_false_iff.2 fun h => hk (w1.1 h))
    have e2 : T₂ m.dst.2 = T₂ m.src.2 :=
      hT₂.inside _ hm2 (Bool.eq_false_iff.2 fun h => hk (by rw [hst, w2.1 h, hn]))
    show min (T₁ m.dst.1) (T₂ m.dst.2) = min (T₁ m.src.1) (T₂ m.src.2)
    rw [e1, e2]
  · obtain ⟨hst, hm1, hm2⟩ := EventGameForm.syncProd_isMove G₁ G₂ stage₁ stage₂ hm
    have hw' : (G₁.wp m.e.1 m.y.1 && G₂.wp m.e.2 m.y.2) = true := hw
    rw [Bool.and_eq_true] at hw'
    have e1 : T₁ m.dst.1 + 1 = T₁ m.src.1 := hT₁.step _ hm1 hw'.1
    have e2 : T₂ m.dst.2 + 1 = T₂ m.src.2 := hT₂.step _ hm2 hw'.2
    show min (T₁ m.dst.1) (T₂ m.dst.2) + 1 = min (T₁ m.src.1) (T₂ m.src.2)
    omega
  · obtain ⟨hst, hm1, hm2⟩ := EventGameForm.syncProd_isMove G₁ G₂ stage₁ stage₂ hm
    have w1 := h₁.wp_iff m.src.1 (m.e.1, m.y.1) hm1.1
    have w2 := h₂.wp_iff m.src.2 (m.e.2, m.y.2) hm2.1
    have s1 : stage₁ m.dst.1 = if stage₁ m.src.1 = D₁.humans.length + 1 then 0
        else stage₁ m.src.1 + 1 := h₁.stage_next _ hm1
    have s2 : stage₂ m.dst.2 = if stage₂ m.src.2 = D₂.humans.length + 1 then 0
        else stage₂ m.src.2 + 1 := h₂.stage_next _ hm2
    have hdst : stage₁ m.dst.1 = stage₂ m.dst.2 := by rw [s1, s2, hst, hn]
    rw [EventGameForm.syncProd_isTerminal _ _ _ _ hdst, Bool.or_eq_true] at ht
    have hk : stage₁ m.src.1 = D₁.humans.length + 1 := by
      rcases ht with ht | ht
      · exact w1.1 (hT₁.whole _ hm1 ht)
      · rw [hst, w2.1 (hT₂.whole _ hm2 ht), hn]
    show (G₁.wp m.e.1 m.y.1 && G₂.wp m.e.2 m.y.2) = true
    rw [Bool.and_eq_true]
    exact ⟨w1.2 hk, w2.2 (by rw [← hst, hk, hn])⟩

/-- **Equal horizons are kept along a play**, for the predicate: a move of the product from a
pair of states with the same time horizon leads to a pair with the same time horizon. -/
theorem IsSync.prod_horizon_eq {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ Rate K : Type} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {G₁ : EventGameForm S₁ X₁ Rate K}
    {D₁ : PowerData S₁ Γ₁ X₁ K} {G₂ : EventGameForm S₂ X₂ Rate K} {D₂ : PowerData S₂ Γ₂ X₂ K}
    {r₁ : S₁.M} {r₂ : S₂.M} {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ}
    (h₁ : IsSync G₁ D₁ r₁ stage₁) (h₂ : IsSync G₂ D₂ r₂ stage₂)
    (hn : D₁.humans.length = D₂.humans.length) {T₁ : X₁ → ℕ} {T₂ : X₂ → ℕ}
    (hT₁ : G₁.HasHorizon stage₁ T₁) (hT₂ : G₂.HasHorizon stage₂ T₂)
    {m : Move (S₁.prod S₂) (X₁ × X₂)} (hm : (G₁.syncProd G₂ stage₁ stage₂).IsMove m)
    (hT : T₁ m.src.1 = T₂ m.src.2) : T₁ m.dst.1 = T₂ m.dst.2 := by
  obtain ⟨hst, hm1, hm2⟩ := EventGameForm.syncProd_isMove G₁ G₂ stage₁ stage₂ hm
  have w1 := h₁.wp_iff m.src.1 (m.e.1, m.y.1) hm1.1
  have w2 := h₂.wp_iff m.src.2 (m.e.2, m.y.2) hm2.1
  by_cases hk : stage₁ m.src.1 = D₁.humans.length + 1
  · have e1 := hT₁.step _ hm1 (w1.2 hk)
    have e2 := hT₂.step _ hm2 (w2.2 (by rw [← hst, hk, hn]))
    simp only at e1 e2
    omega
  · have e1 := hT₁.inside _ hm1 (Bool.eq_false_iff.2 fun h => hk (w1.1 h))
    have e2 := hT₂.inside _ hm2 (Bool.eq_false_iff.2 fun h => hk (by rw [hst, w2.1 h, hn]))
    simp only at e1 e2
    omega

end SafeAgents
