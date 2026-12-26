import Trial.Power.RelabelPath
import SafeAgents.Power.Axioms.SMLevels
import SafeAgents.Power.Axioms.SMLevelsT

/-!
# Trial: relabelling on the SemiMarkov domain (plan task 3.3)

Invariance under relabelling of the metrics as abstract objects on the timed part of the
SemiMarkov domain, from the axioms that say what each level depends on.  The models of the
domain are those of the general layer, so the renamed data are the movers, the event types, the
information states, the actions, the states and the goal labels.

* The relation: `SemiMarkovSit.RelabelledAlong`, `TimedSit.RelabelledAlong` (all data of a
  situation correspond; times are kept).
* Carried: plays (`isPlay_map`), the law of the hitting time (`hitTimeLaw_map`), the plain law
  of the histories (`plainLaw_map`), the event pairs along a history (`eventPairs_map`).
* The candidate axioms, for a pair of admissible situations: `SMAxiomRelabelC` to
  `SMAxiomRelabelL` (definitions, not axioms of Lean).
* The verdicts: C from (C1c), `smAxiomRelabelC_of_axiomC1cSM`; I from C and (I1a),
  `smAxiomRelabelI_of_axiomI1aSM`; P from I and (P1a), `smAxiomRelabelP_of_axiomP1aSM`; T from P
  and (T1-w), `smAxiomRelabelT_of_axiomT1wEv`; L from T and (L1a),
  `smAxiomRelabelL_of_axiomL1aEv`; all at once, `smAxiomRelabel_chain`.

## Choices to revisit (for review)

* The levels P, T and L are read with unit weights, as the axioms (P1a), (T1-w) and (L1a) of the
  domain are.
* Times are kept, not shifted by a constant.
-/

namespace SafeAgents

variable {K : Type}

/-! ### The relation -/

/-- **a situation of the SemiMarkov domain is another one relabelled**: the world models, the
records and the profiles correspond along the relabelling of the signatures, the bijection of
the goal labels (which are also the aims) and that of the states, and so do the robot, the list
of the counted humans (in order) and the start states.

Why this form: it is the relation of the general layer for the model, the record and the
profile, together with the witnesses that a situation carries.

* `K`: the scalars
* `σ`, `σ'`: the two situations
* `ρ`: the relabelling of the signatures
* `γ`: the bijection of the goal labels
* `f`: the bijection of the states

The result is a proposition; its clauses are below. -/
structure SemiMarkovSit.RelabelledAlong (σ σ' : SemiMarkovSit K) (ρ : σ.S.Relabelling σ'.S)
    (γ : σ.Γ ≃ σ'.Γ) (f : σ.X ≃ σ'.X) : Prop where
  /-- the world models correspond -/
  world : σ.W.RelabelledAlong ρ f σ'.W
  /-- the records correspond; the aims are the goal labels -/
  record : σ.H.RelabelledAlong ρ γ γ f σ'.H
  /-- the robot's profiles correspond -/
  profile : σ.π.RelabelledAlong ρ σ'.π
  /-- the robots correspond -/
  robot : σ'.r = ρ.M σ.r
  /-- the counted humans correspond, in order -/
  humans : σ'.humans = σ.humans.map ρ.M
  /-- the start states correspond -/
  start : ∀ x, σ'.start (f x) = σ.start x

/-- **a timed situation is another one relabelled**: the situations correspond
(`SemiMarkovSit.RelabelledAlong`), and the times at the states and the event times are equal at
a state and its image.

* `K`: the scalars
* `σ`, `σ'`: the two timed situations
* `ρ`: the relabelling of the signatures
* `γ`: the bijection of the goal labels
* `f`: the bijection of the states

The result is a proposition; its clauses are below. -/
structure TimedSit.RelabelledAlong (σ σ' : TimedSit K) (ρ : σ.S.Relabelling σ'.S)
    (γ : σ.Γ ≃ σ'.Γ) (f : σ.X ≃ σ'.X) : Prop where
  /-- the situations correspond -/
  sit : σ.toSemiMarkovSit.RelabelledAlong σ'.toSemiMarkovSit ρ γ f
  /-- the times are kept -/
  time : ∀ x, σ'.t (f x) = σ.t x
  /-- the event times are kept -/
  event : ∀ x, σ'.τ (f x) = σ.τ x

/-! ### What is carried -/

/-- the target of a goal is carried

* `K`: the scalars
* `σ`, `σ'`, `ρ`, `γ`, `f`: the two situations and the bijections
* `hr`: `σ'` is `σ` relabelled
* `h`, `g`, `x`: the human, the goal label and the state

The result is `σ'.target (ρ.M h) (γ g) (f x) = σ.target h g x`. -/
theorem SemiMarkovSit.RelabelledAlong.target_map {σ σ' : SemiMarkovSit K}
    {ρ : σ.S.Relabelling σ'.S} {γ : σ.Γ ≃ σ'.Γ} {f : σ.X ≃ σ'.X}
    (hr : σ.RelabelledAlong σ' ρ γ f) (h : σ.S.M) (g : σ.Γ) (x : σ.X) :
    σ'.target (ρ.M h) (γ g) (f x) = σ.target h g x := by
  unfold SemiMarkovSit.target
  rw [(hr.record.goals h).meaning g]
  cases (σ'.H.goals (ρ.M h)).meaning (γ g) <;> rfl

/-- a goal of a counted human is carried to a goal of its image

* `hg`: `σ.IsGoal h g`
* `K`: the scalars
* `σ`, `σ'`, `ρ`, `γ`, `f`: the two situations and the bijections
* `hr`: `σ'` is `σ` relabelled
* `h`, `g`: the human and the goal label, with `hg`: `g` is a goal of the counted human `h`

The result is `σ'.IsGoal (ρ.M h) (γ g)`. -/
theorem SemiMarkovSit.RelabelledAlong.isGoal_map {σ σ' : SemiMarkovSit K}
    {ρ : σ.S.Relabelling σ'.S} {γ : σ.Γ ≃ σ'.Γ} {f : σ.X ≃ σ'.X}
    (hr : σ.RelabelledAlong σ' ρ γ f) {h : σ.S.M} {g : σ.Γ} (hg : σ.IsGoal h g) :
    σ'.IsGoal (ρ.M h) (γ g) :=
  ⟨hr.humans ▸ List.mem_map_of_mem hg.1, ((hr.record.goals h).carrier g).2 hg.2⟩

variable [Field K]

/-- **a play is carried to a play**

* `hp`: `σ.IsPlay x hist`
* `K`, `[Field K]`: the scalars, a field
* `σ`, `σ'`, `ρ`, `γ`, `f`: the two situations and the bijections
* `hr`: `σ'` is `σ` relabelled
* `x`, `hist`: the start state and the moves, with `hp`: they form a play of `σ`

The result is `σ'.IsPlay (f x) (hist.map (Move.map ρ.E ρ.A f))`. -/
theorem SemiMarkovSit.RelabelledAlong.isPlay_map {σ σ' : SemiMarkovSit K}
    {ρ : σ.S.Relabelling σ'.S} {γ : σ.Γ ≃ σ'.Γ} {f : σ.X ≃ σ'.X}
    (hr : σ.RelabelledAlong σ' ρ γ f) {x : σ.X} {hist : List (Move σ.S σ.X)}
    (hp : σ.IsPlay x hist) : σ'.IsPlay (f x) (hist.map (Move.map ρ.E ρ.A f)) := by
  refine ⟨(hr.start x).trans hp.1, hr.world.form.isHistory_map x hist hp.2.1, ?_⟩
  rw [EventGameForm.endState_map ρ f x hist]
  exact (hr.world.form.isTerminal_eq _).trans hp.2.2

/-- **the plain law of the histories is carried entry by entry**

* `K`, `[Field K]`: the scalars, a field
* `σ`, `σ'`, `ρ`, `γ`, `f`: the two situations and the bijections
* `hr`: `σ'` is `σ` relabelled
* `x`: the start state

The result is `σ'.plainLaw (f x) = (σ.plainLaw x).map (List.map (Move.map ρ.E ρ.A f))`. -/
theorem SemiMarkovSit.RelabelledAlong.plainLaw_map {σ σ' : SemiMarkovSit K}
    {ρ : σ.S.Relabelling σ'.S} {γ : σ.Γ ≃ σ'.Γ} {f : σ.X ≃ σ'.X}
    (hr : σ.RelabelledAlong σ' ρ γ f) (x : σ.X) :
    σ'.plainLaw (f x) = (σ.plainLaw x).map (List.map (Move.map ρ.E ρ.A f)) :=
  hr.world.form.pathLawFrom_map (hr.record.plain_relabelled hr.world.form hr.profile) x

/-- **the law of the hitting time is carried entry by entry**

* `K`, `[Field K]`: the scalars, a field
* `σ`, `σ'`, `ρ`, `γ`, `f`: the two timed situations and the bijections
* `hr`: `σ'` is `σ` relabelled
* `h`, `g`, `x`: the human, the goal label and the state

The result is `σ'.hitTimeLaw (ρ.M h) (γ g) (f x) = σ.hitTimeLaw h g x`. -/
theorem TimedSit.RelabelledAlong.hitTimeLaw_map {σ σ' : TimedSit K}
    {ρ : σ.S.Relabelling σ'.S} {γ : σ.Γ ≃ σ'.Γ} {f : σ.X ≃ σ'.X}
    (hr : σ.RelabelledAlong σ' ρ γ f) (h : σ.S.M) (g : σ.Γ) (x : σ.X) :
    σ'.hitTimeLaw (ρ.M h) (γ g) (f x) = σ.hitTimeLaw h g x := by
  show (σ'.W.pathLawFrom (σ'.H.aimed σ'.W.toEventGameForm σ'.π (ρ.M h) (γ g)) (f x)).map
      (σ'.W.hitTimeIn σ'.t (σ'.target (ρ.M h) (γ g)) (f x))
    = (σ.W.pathLawFrom (σ.H.aimed σ.W.toEventGameForm σ.π h g) x).map
      (σ.W.hitTimeIn σ.t (σ.target h g) x)
  rw [hr.sit.world.form.pathLawFrom_map
    (hr.sit.record.aimed_relabelled hr.sit.world.form hr.sit.profile h g) x, FinDist.map_map']
  exact congrArg (fun φ => FinDist.map φ _) (funext fun hist =>
    hr.sit.world.form.hitTimeIn_map hr.time (hr.sit.target_map h g) x hist)

/-- the pairs (value, duration) of the image of a list of states, for values and times that
agree at a state and its image

* `f`: a map of the states
* `l`: a list of states
* `ht`: `∀ (x : X), t' (f x) = t x`
* `K`, `[Field K]`: the scalars, a field
* `X`, `X'`: the states, with `f`: a map between them
* `v`, `v'`: the values, with `hv`: `v' (f x) = v x` at the listed states
* `t`, `t'`: the times, with `ht`: `t' (f x) = t x`
* the unnamed argument: the list `l`

The result is `eventPairs v' t' (l.map f) = eventPairs v t l`. -/
theorem eventPairs_map {X X' : Type} (f : X → X') {v : X → K} {v' : X' → K} {t : X → K}
    {t' : X' → K} (ht : ∀ x, t' (f x) = t x) :
    ∀ l : List X, (∀ x ∈ l, v' (f x) = v x) → eventPairs v' t' (l.map f) = eventPairs v t l
  | [], _ => rfl
  | [x], hv => by simp [eventPairs, hv x (by simp)]
  | x :: y :: l, hv => by
    have ih := eventPairs_map f ht (y :: l) fun z hz => hv z (List.mem_cons_of_mem _ hz)
    simp only [List.map_cons, eventPairs] at ih ⊢
    rw [ih, hv x (by simp), ht, ht]

/-! ### The candidate axioms -/

variable [LinearOrder K]

/-- **candidate axiom: the capability is invariant under relabelling, on the SemiMarkov
domain**: for two admissible timed situations of which the second is the first relabelled, at a
goal of a counted human and a start state.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `C`: the capability object

The result is a proposition. -/
def SMAxiomRelabelC (C : GACObject K) : Prop :=
  ∀ (σ σ' : TimedSit K) (ρ : σ.S.Relabelling σ'.S) (γ : σ.Γ ≃ σ'.Γ) (f : σ.X ≃ σ'.X),
    σ.RelabelledAlong σ' ρ γ f → σ.Adm → σ'.Adm → ∀ (h : σ.S.M) (g : σ.Γ) (x : σ.X),
    σ.IsGoal h g → σ.start x = true → σ'.capv C (ρ.M h) (γ g) (f x) = σ.capv C h g x

/-- **candidate axiom: individual power is invariant under relabelling, on the SemiMarkov
domain**, at a counted human and a start state.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `I`: the individual power object

The result is a proposition. -/
def SMAxiomRelabelI (I : IPObject K) : Prop :=
  ∀ (σ σ' : TimedSit K) (ρ : σ.S.Relabelling σ'.S) (γ : σ.Γ ≃ σ'.Γ) (f : σ.X ≃ σ'.X),
    σ.RelabelledAlong σ' ρ γ f → σ.Adm → σ'.Adm → ∀ (h : σ.S.M) (x : σ.X),
    h ∈ σ.humans → σ.start x = true → σ'.ipv I (ρ.M h) (f x) = σ.ipv I h x

/-- **candidate axiom: present aggregate power is invariant under relabelling, on the
SemiMarkov domain**, with unit weights and counted humans, at a start state.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `P`: the aggregate object

The result is a proposition. -/
def SMAxiomRelabelP (P : PPObject K) : Prop :=
  ∀ (σ σ' : TimedSit K) (ρ : σ.S.Relabelling σ'.S) (γ : σ.Γ ≃ σ'.Γ) (f : σ.X ≃ σ'.X),
    σ.RelabelledAlong σ' ρ γ f → σ.Adm → σ'.Adm → σ.Unit → σ.humans ≠ [] → ∀ x : σ.X,
    σ.start x = true → σ'.ppv P (f x) = σ.ppv P x

/-- **candidate axiom: trajectory-specific power is invariant under relabelling, on the
SemiMarkov domain**, with unit weights and counted humans, along a play.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `T`: the trajectory-specific object

The result is a proposition. -/
def SMAxiomRelabelT (T : TPObject K) : Prop :=
  ∀ (σ σ' : TimedSit K) (ρ : σ.S.Relabelling σ'.S) (γ : σ.Γ ≃ σ'.Γ) (f : σ.X ≃ σ'.X),
    σ.RelabelledAlong σ' ρ γ f → σ.Adm → σ'.Adm → σ.Unit → σ.humans ≠ [] →
    ∀ (x : σ.X) (hist : List (Move σ.S σ.X)), σ.IsPlay x hist →
    σ'.tpv T (f x) (hist.map (Move.map ρ.E ρ.A f)) = σ.tpv T x hist

/-- **candidate axiom: long-term power is invariant under relabelling, on the SemiMarkov
domain**, with unit weights and counted humans, at a start state.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `L`: the long-term object

The result is a proposition. -/
def SMAxiomRelabelL (L : LPObject K) : Prop :=
  ∀ (σ σ' : TimedSit K) (ρ : σ.S.Relabelling σ'.S) (γ : σ.Γ ≃ σ'.Γ) (f : σ.X ≃ σ'.X),
    σ.RelabelledAlong σ' ρ γ f → σ.Adm → σ'.Adm → σ.Unit → σ.humans ≠ [] → ∀ x : σ.X,
    σ.start x = true → σ'.lpv L (f x) = σ.lpv L x

/-! ### The verdicts -/

/-- **the axiom (C1c) forces invariance under relabelling of the capability**: the law of the
hitting time is the same in the two situations, and the capability depends on that law only.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `C`: the capability object
* `hC`: (C1c) for `C` on the SemiMarkov domain

The result is `SMAxiomRelabelC C`. -/
theorem smAxiomRelabelC_of_axiomC1cSM {C : GACObject K} (hC : AxiomC1cSM C) :
    SMAxiomRelabelC C := by
  intro σ σ' ρ γ f hr hA hA' h g x hg hx
  exact hC σ' (ρ.M h) (γ g) (f x) σ h g x hA' hA (hr.sit.isGoal_map hg) hg
    ((hr.sit.start x).trans hx) hx (by rw [hr.hitTimeLaw_map h g x])

/-- **the axiom (I1a) carries invariance under relabelling from level C to level I**: the goals
of a counted human and of its image correspond, so the two profiles of capabilities are equal.

* `hC`, `hI`: `SMAxiomRelabelC C`; `AxiomI1aSM C I`
* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `C`: the capability object, with `hC`: it is invariant under relabelling
* `I`: the individual power object, with `hI`: (I1a) for `C`, `I` on the SemiMarkov domain

The result is `SMAxiomRelabelI I`. -/
theorem smAxiomRelabelI_of_axiomI1aSM {C : GACObject K} {I : IPObject K}
    (hC : SMAxiomRelabelC C) (hI : AxiomI1aSM C I) : SMAxiomRelabelI I := by
  classical
  intro σ σ' ρ γ f hr hA hA' h x hh hx
  have hh' : ρ.M h ∈ σ'.humans := hr.sit.humans ▸ List.mem_map_of_mem hh
  obtain ⟨goals, tg, vol, hl⟩ := hA.1.1.listed h hh
  obtain ⟨goals', tg', vol', hl'⟩ := hA'.1.1.listed (ρ.M h) hh'
  -- the lists without repetitions list the same goal sets
  have hd : σ.H.goals h = GoalSet.listed goals.dedup tg vol := by
    rw [hl]
    simp [GoalSet.listed]
  have hd' : σ'.H.goals (ρ.M h) = GoalSet.listed goals'.dedup tg' vol' := by
    rw [hl']
    simp [GoalSet.listed]
  have hmem : ∀ g, γ g ∈ goals'.dedup ↔ g ∈ goals.dedup := fun g => by
    have h1 := (hr.sit.record.goals h).carrier g
    rw [hd, hd'] at h1
    exact h1
  have hperm : goals'.dedup.Perm (goals.dedup.map γ) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_dedup _)
      ((List.nodup_dedup _).map γ.injective)).2 fun g' => ?_
    rw [List.mem_map]
    constructor
    · intro hg'
      exact ⟨γ.symm g', (hmem _).1 (by rwa [γ.apply_symm_apply]), γ.apply_symm_apply g'⟩
    · rintro ⟨g, hg, rfl⟩
      exact (hmem g).2 hg
  refine hI ((goals.dedup.map fun g => σ.capv C h g x : List K) : Multiset K) _ _
    ⟨σ'.toSemiMarkovSit, ρ.M h, f x, goals'.dedup, tg', vol', hA'.1, hh', hd',
      List.nodup_dedup _, (hr.sit.start x).trans hx, ?_, rfl⟩
    ⟨σ.toSemiMarkovSit, h, x, goals.dedup, tg, vol, hA.1, hh, hd, List.nodup_dedup _, hx, rfl,
      rfl⟩
  refine Multiset.coe_eq_coe.2 ((hperm.map _).trans ?_)
  rw [List.map_map]
  refine List.Perm.of_eq (List.map_congr_left fun g hg => ?_)
  have hgoal : σ.IsGoal h g := ⟨hh, by rw [hd]; exact hg⟩
  exact hC σ σ' ρ γ f hr hA hA' h g x hgoal hx

/-- unit weights are carried

* `K`, `[Field K]`: the scalars, a field
* `σ`, `σ'`, `ρ`, `γ`, `f`: the two situations and the bijections
* `hr`: `σ'` is `σ` relabelled
* `hU`: `σ` has unit weights

The result is `σ'.Unit`. -/
theorem SemiMarkovSit.RelabelledAlong.unit_map {K : Type} [Field K] {σ σ' : SemiMarkovSit K}
    {ρ : σ.S.Relabelling σ'.S} {γ : σ.Γ ≃ σ'.Γ} {f : σ.X ≃ σ'.X}
    (hr : σ.RelabelledAlong σ' ρ γ f) (hU : σ.Unit) : σ'.Unit := by
  intro x' h' hh'
  have h1 := hr.record.relevant (f.symm x')
  rw [f.apply_symm_apply] at h1
  rw [h1] at hh'
  obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hh'
  rw [hr.record.weight h]
  exact hU _ h hh

/-- a situation relabelled has counted humans if the first has

* `K`: the scalars
* `σ`, `σ'`, `ρ`, `γ`, `f`: the two situations and the bijections
* `hr`: `σ'` is `σ` relabelled
* `hne`: `σ` has counted humans

The result is `σ'.humans ≠ []`. -/
theorem SemiMarkovSit.RelabelledAlong.humans_ne_nil {K : Type} {σ σ' : SemiMarkovSit K}
    {ρ : σ.S.Relabelling σ'.S} {γ : σ.Γ ≃ σ'.Γ} {f : σ.X ≃ σ'.X}
    (hr : σ.RelabelledAlong σ' ρ γ f) (hne : σ.humans ≠ []) : σ'.humans ≠ [] := by
  rw [hr.humans]
  simpa using hne

/-- **the axiom (P1a) carries invariance under relabelling from level I to level P**: the
individual powers of the counted humans are the same list.

* `hI`, `hP`: `SMAxiomRelabelI I`; `AxiomP1aSM I P`
* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `I`: the individual power object, with `hI`: it is invariant under relabelling
* `P`: the aggregate object, with `hP`: (P1a) for `I`, `P` on the SemiMarkov domain

The result is `SMAxiomRelabelP P`. -/
theorem smAxiomRelabelP_of_axiomP1aSM {I : IPObject K} {P : PPObject K}
    (hI : SMAxiomRelabelI I) (hP : AxiomP1aSM I P) : SMAxiomRelabelP P := by
  intro σ σ' ρ γ f hr hA hA' hU hne x hx
  refine hP ((σ.humans.map fun h => σ.ipv I h x : List K) : Multiset K) _ _
    ⟨σ'.toSemiMarkovSit, f x, hA'.1, hr.sit.unit_map hU, hr.sit.humans_ne_nil hne,
      (hr.sit.start x).trans hx, ?_, rfl⟩
    ⟨σ.toSemiMarkovSit, x, hA.1, hU, hne, hx, rfl, rfl⟩
  rw [hr.sit.humans, List.map_map]
  exact congrArg _ (List.map_congr_left fun h hh => hI σ σ' ρ γ f hr hA hA' h x hh hx)

/-- a move of a history is a move of the game form

* `X`, `K`, `D`: the states, the scalars, the durations (implicit)
* `[Zero K]`: the 0 of `K`
* `S`: the signature: who moves at an event, and with which actions (implicit)
* `G`: the game form (implicit)
* `x`: a state (implicit)
* `hist`: an element of `List (Move S X)` -/
private theorem isMove_of_mem_isHistory {S : GameSig} {X K D : Type} [Zero K]
    {G : EventGameForm S X K D} :
    ∀ {x : X} {hist : List (Move S X)}, G.IsHistory x hist → ∀ m ∈ hist, G.IsMove m
  | _, [], _, _, hm => absurd hm List.not_mem_nil
  | _, _ :: _, h, m, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h.2.1
    · exact isMove_of_mem_isHistory h.2.2 m hm

/-- the start states along a play are start states

* `hA`, `hp`, `hy`: `σ.Adm`; `σ.IsPlay x hist`; `y ∈ (σ.W.toEventGameForm (WaitLaw K)).startSeq x
  hist`
* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `σ`: the situation, with `hA`: it is admissible
* `x`, `hist`: the start state and the moves, with `hp`: they form a play
* `y`: the state, with `hy`: it is a start state along the play

The result is `σ.start y = true`. -/
theorem SemiMarkovSit.start_of_mem_startSeq {σ : SemiMarkovSit K} (hA : σ.Adm) {x : σ.X}
    {hist : List (Move σ.S σ.X)} (hp : σ.IsPlay x hist) {y : σ.X}
    (hy : y ∈ σ.W.startSeq x hist) : σ.start y = true := by
  rcases List.mem_cons.1 hy with rfl | hy
  · exact hp.1
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hy
    obtain ⟨hm, hw⟩ := List.mem_filter.1 hm
    exact hA.1.starts.wp_lands m (isMove_of_mem_isHistory hp.2.1 m hm) hw

/-- **the axiom (T1-w) carries invariance under relabelling from level P to level T**: the
pairs (value of P, duration) along a play and its image are equal.

* `hP`, `hT`: `SMAxiomRelabelP P`; `AxiomT1wEv P T`
* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `P`: the aggregate object, with `hP`: it is invariant under relabelling
* `T`: the trajectory-specific object, with `hT`: (T1-w) per event for `P`, `T`

The result is `SMAxiomRelabelT T`. -/
theorem smAxiomRelabelT_of_axiomT1wEv {P : PPObject K} {T : TPObject K}
    (hP : SMAxiomRelabelP P) (hT : AxiomT1wEv P T) : SMAxiomRelabelT T := by
  intro σ σ' ρ γ f hr hA hA' hU hne x hist hplay
  refine hT (eventPairs (σ.ppv P) σ.t (σ.W.startSeq x hist)) _ _
    ⟨σ', f x, hist.map (Move.map ρ.E ρ.A f), hA', hr.sit.unit_map hU, hr.sit.humans_ne_nil hne,
      hr.sit.isPlay_map hplay, ?_, rfl⟩
    ⟨σ, x, hist, hA, hU, hne, hplay, rfl, rfl⟩
  rw [hr.sit.world.form.startSeq_map x hist]
  exact eventPairs_map f hr.time _ fun y hy =>
    hP σ σ' ρ γ f hr hA hA' hU hne y (SemiMarkovSit.start_of_mem_startSeq hA.1 hplay hy)

/-- **the axiom (L1a) carries invariance under relabelling from level T to level L**: the plain
law of the histories is carried entry by entry and charges plays only, so the law of T is the
same.

* `hT`, `hL`: `SMAxiomRelabelT T`; `AxiomL1aEv T L`
* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
* `T`: the trajectory-specific object, with `hT`: it is invariant under relabelling
* `L`: the long-term object, with `hL`: (L1a) per event for `T`, `L`

The result is `SMAxiomRelabelL L`. -/
theorem smAxiomRelabelL_of_axiomL1aEv [IsStrictOrderedRing K] {T : TPObject K} {L : LPObject K}
    (hT : SMAxiomRelabelT T) (hL : AxiomL1aEv T L) : SMAxiomRelabelL L := by
  intro σ σ' ρ γ f hr hA hA' hU hne x hx
  refine hL (valueLaw (σ.plainLaw x) (σ.tpv T x)) _ _
    ⟨σ', f x, hA', hr.sit.unit_map hU, hr.sit.humans_ne_nil hne, (hr.sit.start x).trans hx, ?_,
      rfl⟩
    ⟨σ, x, hA, hU, hne, hx, rfl, rfl⟩
  rw [hr.sit.plainLaw_map x]
  unfold valueLaw
  rw [FinDist.map_map', FinDist.toFinsupp_map, FinDist.toFinsupp_map]
  refine Finsupp.mapDomain_congr fun hist hhist => ?_
  have hc := (σ.W.toEventGameForm.charges_pathLawFrom_iff hA.1.1.gameWF
    (HumanModel.plain_isPolicy hA.1.1.dataWF.1 hA.1.2.1) x hist).1
    (FinDist.charges_of_mem_support hhist)
  exact hT σ σ' ρ γ f hr hA hA' hU hne x hist ⟨hx, hc.1, hc.2.1⟩

/-- **all five levels are invariant under relabelling on the timed part of the SemiMarkov
domain**, given the axiom of each level that says what it depends on: (C1c), (I1a), (P1a),
(T1-w), (L1a).

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
* `C`, `I`, `P`, `T`, `L`: the objects of the five levels
* `hC`, `hI`, `hP`, `hT`, `hL`: the five axioms

The result is the conjunction of the five candidate axioms of relabelling. -/
theorem smAxiomRelabel_chain [IsStrictOrderedRing K] {C : GACObject K} {I : IPObject K}
    {P : PPObject K} {T : TPObject K} {L : LPObject K} (hC : AxiomC1cSM C) (hI : AxiomI1aSM C I)
    (hP : AxiomP1aSM I P) (hT : AxiomT1wEv P T) (hL : AxiomL1aEv T L) :
    SMAxiomRelabelC C ∧ SMAxiomRelabelI I ∧ SMAxiomRelabelP P ∧ SMAxiomRelabelT T ∧
      SMAxiomRelabelL L :=
  have h1 := smAxiomRelabelC_of_axiomC1cSM hC
  have h2 := smAxiomRelabelI_of_axiomI1aSM h1 hI
  have h3 := smAxiomRelabelP_of_axiomP1aSM h2 hP
  have h4 := smAxiomRelabelT_of_axiomT1wEv h3 hT
  ⟨h1, h2, h3, h4, smAxiomRelabelL_of_axiomL1aEv h4 hL⟩

end SafeAgents
