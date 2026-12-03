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
  given state, in no goal: the example in the footnote of (I6)) with `SyncModel.delayPolicy`, and
  `SyncModel.prod` with `SyncModel.prodPolicy`.
* **On an event game form with data** (the first domain as a predicate): `PowerData.addGoal`,
  and the product, `GameSig.prod`, `Profile.prod`, `EventGameForm.syncProd`, `syncProdStage`,
  `PowerData.prod`.  Adding a human and the delay are not written for the predicate: each needs
  new states for a whole round and the event types of the movers as witnesses.
* **A helper**: `FinDist.prod`, the law of a pair of independent draws.
* **Statements, proved**: `SyncModel.addGoal_wf` (adding a goal does not lead out of the domain);
  `SyncModel.delay_form_wf` (a delay keeps the laws of the form); `SyncModel.delay_not_wf`: **a
  delay leads out of the first domain**, because the new state lies in no goal, against coverage
  (G1).
* **Statements, without proof** (`sorry`; Stage 3, plan task 3.8 (b)): `SyncModel.addHuman_wf`,
  `SyncModel.addHuman_stepLaw`, `SyncModel.prod_wf`, `SyncModel.prod_stepLaw` (independence),
  `IsSync.addGoal`, `IsSync.prod`, `IsSync.prod_nextWaypointAt` (independence at the level of the
  waypoint chain, at a rate at which neither component is discounted).

## The readings of the product (question E2)

Defined: the synchronous product as printed, in which a pair of goals is attained where both are
attained at the same time, and which stops as soon as one component stops (the printed policy
formula needs both components to act).  Named in the specification and not defined: the product
that runs until both components have stopped; the conjunction "each goal attained while it is
relevant", which is not a reach goal; the sequential composition.  Which stopping rule is meant is
a question for the user.  No operation is defined for (T4).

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

end FinDist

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
human for a pair of goals is the product of the policies.  The product stops as soon as one
component stops (reading "either"; Section 6.4 of `notes/power-axiomatics.md`). -/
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
which the components are at different stages must have no draw.  The product stops as soon as one
component stops.  The discount weights and the occupation kernel are those of the first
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

end SafeAgents
