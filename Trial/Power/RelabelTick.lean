import Trial.Power.RelabelSM
import SafeAgents.Power.Axioms.LevelCDead

/-!
# Trial: invariance under relabelling on the Tick domain (plan task 3.3)

The situations of the Tick domain (`TickSit`, integer times) relabelled as those of the
SemiMarkov domain in `Trial/Power/RelabelSM.lean`: movers, event types, information states,
actions, states and goal labels are renamed along bijections, the integer times are kept.

* The relation `TickSit.RelabelledAlong`; carried: the law of the hitting time
  (`TickSit.RelabelledAlong.hitTimeLaw_map`).
* The candidate axioms `TickAxiomRelabelC` to `TickAxiomRelabelL`.
* From the domain's own axioms: C from (C1c), I from C and (I1a), P from I when the aggregate
  depends on the profile of individual powers only (in particular for a sum form), T from P and
  (T1-w).
* From the SemiMarkov domain: a Tick situation is a timed one (`levelCTimedOf`), so each verdict
  there gives the one here (`SMAxiomRelabelC.tick` to `SMAxiomRelabelL.tick`); all five levels,
  `tickAxiomRelabel_chain`.  Level L has this way only: the library states no axiom for the
  Tick domain that names what L depends on.
-/

namespace SafeAgents

variable {K : Type}

/-! ### The relation -/

/-- **a situation of the Tick domain is another one relabelled**: the world models, the records
and the profiles correspond along the relabelling of the signatures, the bijection of the goal
labels (which are also the aims) and that of the states, and so do the robot, the list of the
counted humans (in order), the start states, the times and the event times.

* `K`: the scalars
* `σ`, `σ'`: the two situations
* `ρ`: the relabelling of the signatures
* `γ`: the bijection of the goal labels
* `f`: the bijection of the states

The result is a proposition; its clauses are below. -/
structure TickSit.RelabelledAlong (σ σ' : TickSit K) (ρ : σ.S.Relabelling σ'.S)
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
  /-- the times are kept -/
  time : ∀ x, σ'.t (f x) = σ.t x
  /-- the event times are kept -/
  event : ∀ x, σ'.τ (f x) = σ.τ x

/-- the situation without its times

* `K`: the type of the values (implicit)
* `σ`: a situation of the Tick domain -/
private def TickSit.smOf (σ : TickSit K) : SemiMarkovSit K where
  S := σ.S
  X := σ.X
  Γ := σ.Γ
  decX := σ.decX
  W := σ.W
  H := σ.H
  r := σ.r
  humans := σ.humans
  start := σ.start
  π := σ.π

/-- the situations without their times correspond

* `K`: the type of the values (implicit)
* `σ`, `σ'`: a situation of the Tick domain (implicit)
* `ρ`: the relabelling of the signatures (implicit)
* `γ`: the bijection of the goal labels (implicit)
* `f`: the bijection of the states (implicit)
* `hr`: an element of `σ.RelabelledAlong σ' ρ γ f` -/
private theorem TickSit.RelabelledAlong.smOf {σ σ' : TickSit K} {ρ : σ.S.Relabelling σ'.S}
    {γ : σ.Γ ≃ σ'.Γ} {f : σ.X ≃ σ'.X} (hr : σ.RelabelledAlong σ' ρ γ f) :
    SemiMarkovSit.RelabelledAlong σ.smOf σ'.smOf ρ γ f :=
  ⟨hr.world, hr.record, hr.profile, hr.robot, hr.humans, hr.start⟩

/-- **relabelled Tick situations are relabelled as timed situations**.

* `σ`, `σ'`, `ρ`, `γ`, `f`: the two situations over ℝ and the bijections
* `hr`: `σ'` is `σ` relabelled

The result is the relation of timed situations between `levelCTimedOf σ` and
`levelCTimedOf σ'`, along the same bijections. -/
theorem TickSit.RelabelledAlong.timed {σ σ' : TickSit ℝ} {ρ : σ.S.Relabelling σ'.S}
    {γ : σ.Γ ≃ σ'.Γ} {f : σ.X ≃ σ'.X} (hr : σ.RelabelledAlong σ' ρ γ f) :
    TimedSit.RelabelledAlong (levelCTimedOf σ) (levelCTimedOf σ') ρ γ f :=
  ⟨⟨hr.world, hr.record, hr.profile, hr.robot, hr.humans, hr.start⟩,
    fun x => congrArg (Int.cast : ℤ → ℝ) (hr.time x),
    fun x => congrArg (Int.cast : ℤ → ℝ) (hr.event x)⟩

/-- the pairs (value, number of time units) of the image of a list of states

* `f`: a map of the states
* `l`: a list of states
* `ht`: `∀ (x : X), t' (f x) = t x`
* `K`: the type of the values
* `X`, `X'`: the states, with `f`: a map between them
* `v`, `v'`: the values, with the last hypothesis: `v' (f x) = v x` at the listed states
* `t`, `t'`: the times, with `ht`: `t' (f x) = t x`
* the first unnamed argument: the list `l`

The result is `tickPairs v' t' (l.map f) = tickPairs v t l`. -/
theorem tickPairs_relabel {X X' : Type} (f : X → X') {v : X → K} {v' : X' → K} {t : X → ℤ}
    {t' : X' → ℤ} (ht : ∀ x, t' (f x) = t x) :
    ∀ l : List X, (∀ x ∈ l, v' (f x) = v x) → tickPairs v' t' (l.map f) = tickPairs v t l
  | [], _ => rfl
  | [x], hv => by simp [tickPairs, hv x (by simp)]
  | x :: y :: l, hv => by
    have ih := tickPairs_relabel f ht (y :: l) fun z hz => hv z (List.mem_cons_of_mem _ hz)
    simp only [List.map_cons, tickPairs] at ih ⊢
    rw [ih, hv x (by simp), ht, ht]

variable [Field K]

/-- **the law of the hitting time is carried**, entry by entry.

* `K`, `[Field K]`: the scalars, a field
* `σ`, `σ'`, `ρ`, `γ`, `f`: the two situations and the bijections
* `hr`: `σ'` is `σ` relabelled
* `h`, `g`, `x`: the human, the goal label and the state

The result is `σ'.hitTimeLaw (ρ.M h) (γ g) (f x) = σ.hitTimeLaw h g x`. -/
theorem TickSit.RelabelledAlong.hitTimeLaw_map {σ σ' : TickSit K} {ρ : σ.S.Relabelling σ'.S}
    {γ : σ.Γ ≃ σ'.Γ} {f : σ.X ≃ σ'.X} (hr : σ.RelabelledAlong σ' ρ γ f) (h : σ.S.M) (g : σ.Γ)
    (x : σ.X) : σ'.hitTimeLaw (ρ.M h) (γ g) (f x) = σ.hitTimeLaw h g x := by
  show (σ'.W.pathLawFrom (σ'.H.aimed σ'.W.toEventGameForm σ'.π (ρ.M h) (γ g)) (f x)).map
      (σ'.W.hitTime σ'.t (σ'.target (ρ.M h) (γ g)) (f x))
    = (σ.W.pathLawFrom (σ.H.aimed σ.W.toEventGameForm σ.π h g) x).map
      (σ.W.hitTime σ.t (σ.target h g) x)
  rw [hr.world.form.pathLawFrom_map
    (hr.record.aimed_relabelled hr.world.form hr.profile h g) x, FinDist.map_map']
  exact congrArg (fun φ => FinDist.map φ _) (funext fun hist =>
    hr.world.form.hitTime_map hr.time (hr.smOf.target_map h g) x hist)

/-! ### The candidate axioms -/

variable [LinearOrder K]

/-- **candidate axiom: the capability is invariant under relabelling, on the Tick domain**, at a
goal of a counted human and a start state.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `C`: the capability object

The result is a proposition. -/
def TickAxiomRelabelC (C : GACObject K) : Prop :=
  ∀ (σ σ' : TickSit K) (ρ : σ.S.Relabelling σ'.S) (γ : σ.Γ ≃ σ'.Γ) (f : σ.X ≃ σ'.X),
    σ.RelabelledAlong σ' ρ γ f → σ.Adm → σ'.Adm → ∀ (h : σ.S.M) (g : σ.Γ) (x : σ.X),
    σ.IsGoal h g → σ.start x = true → σ'.capv C (ρ.M h) (γ g) (f x) = σ.capv C h g x

/-- **candidate axiom: individual power is invariant under relabelling, on the Tick domain**, at
a counted human and a start state.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `I`: the individual power object

The result is a proposition. -/
def TickAxiomRelabelI (I : IPObject K) : Prop :=
  ∀ (σ σ' : TickSit K) (ρ : σ.S.Relabelling σ'.S) (γ : σ.Γ ≃ σ'.Γ) (f : σ.X ≃ σ'.X),
    σ.RelabelledAlong σ' ρ γ f → σ.Adm → σ'.Adm → ∀ (h : σ.S.M) (x : σ.X),
    h ∈ σ.humans → σ.start x = true → σ'.ipv I (ρ.M h) (f x) = σ.ipv I h x

/-- **candidate axiom: present aggregate power is invariant under relabelling, on the Tick
domain**, with counted humans, at a start state.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `P`: the aggregate object

The result is a proposition. -/
def TickAxiomRelabelP (P : PPObject K) : Prop :=
  ∀ (σ σ' : TickSit K) (ρ : σ.S.Relabelling σ'.S) (γ : σ.Γ ≃ σ'.Γ) (f : σ.X ≃ σ'.X),
    σ.RelabelledAlong σ' ρ γ f → σ.Adm → σ'.Adm → σ.humans ≠ [] → ∀ x : σ.X,
    σ.start x = true → σ'.ppv P (f x) = σ.ppv P x

/-- **candidate axiom: trajectory-specific power is invariant under relabelling, on the Tick
domain**, with counted humans, along a play.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `T`: the trajectory-specific object

The result is a proposition. -/
def TickAxiomRelabelT (T : TPObject K) : Prop :=
  ∀ (σ σ' : TickSit K) (ρ : σ.S.Relabelling σ'.S) (γ : σ.Γ ≃ σ'.Γ) (f : σ.X ≃ σ'.X),
    σ.RelabelledAlong σ' ρ γ f → σ.Adm → σ'.Adm → σ.humans ≠ [] →
    ∀ (x : σ.X) (hist : List (Move σ.S σ.X)), σ.IsPlay x hist →
    σ'.tpv T (f x) (hist.map (Move.map ρ.E ρ.A f)) = σ.tpv T x hist

/-- **candidate axiom: long-term power is invariant under relabelling, on the Tick domain**,
with counted humans, at a start state.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `L`: the long-term object; the current and the reference profile are the situation's

The result is a proposition. -/
def TickAxiomRelabelL (L : LPObject K) : Prop :=
  ∀ (σ σ' : TickSit K) (ρ : σ.S.Relabelling σ'.S) (γ : σ.Γ ≃ σ'.Γ) (f : σ.X ≃ σ'.X),
    σ.RelabelledAlong σ' ρ γ f → σ.Adm → σ'.Adm → σ.humans ≠ [] → ∀ x : σ.X,
    σ.start x = true → σ'.lpv L (f x) = σ.lpv L x

/-! ### From the axioms of the Tick domain -/

/-- **(C1c) forces invariance under relabelling of the capability on the Tick domain**: the law
of the hitting time is the same in the two situations.

* `hC`: `AxiomC1cTick C`
* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `C`: the capability object, with `hC`: (C1c) for `C` on the Tick domain

The result is `TickAxiomRelabelC C`. -/
theorem tickAxiomRelabelC_of_axiomC1cTick {C : GACObject K} (hC : AxiomC1cTick C) :
    TickAxiomRelabelC C := by
  intro σ σ' ρ γ f hr hA hA' h g x hg hx
  exact hC σ' (ρ.M h) (γ g) (f x) σ h g x hA' hA (hr.smOf.isGoal_map hg) hg
    ((hr.start x).trans hx) hx (by rw [hr.hitTimeLaw_map h g x])

/-- **(I1a) carries invariance under relabelling from level C to level I on the Tick domain**.

* `hC`, `hI`: `TickAxiomRelabelC C`; `AxiomI1aTick C I`
* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `C`: the capability object, with `hC`: it is invariant under relabelling
* `I`: the individual power object, with `hI`: (I1a) for `C`, `I` on the Tick domain

The result is `TickAxiomRelabelI I`. -/
theorem tickAxiomRelabelI_of_axiomI1aTick {C : GACObject K} {I : IPObject K}
    (hC : TickAxiomRelabelC C) (hI : AxiomI1aTick C I) : TickAxiomRelabelI I := by
  classical
  intro σ σ' ρ γ f hr hA hA' h x hh hx
  have hh' : ρ.M h ∈ σ'.humans := hr.humans ▸ List.mem_map_of_mem hh
  obtain ⟨goals, tg, vol, hl⟩ := hA.1.listed h hh
  obtain ⟨goals', tg', vol', hl'⟩ := hA'.1.listed (ρ.M h) hh'
  -- the lists without repetitions list the same goal sets
  have hd : σ.H.goals h = GoalSet.listed goals.dedup tg vol := by
    rw [hl]
    simp [GoalSet.listed]
  have hd' : σ'.H.goals (ρ.M h) = GoalSet.listed goals'.dedup tg' vol' := by
    rw [hl']
    simp [GoalSet.listed]
  have hmem : ∀ g, γ g ∈ goals'.dedup ↔ g ∈ goals.dedup := fun g => by
    have h1 := (hr.record.goals h).carrier g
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
    ⟨σ', ρ.M h, f x, goals'.dedup, tg', vol', hA', hh', hd', List.nodup_dedup _,
      (hr.start x).trans hx, ?_, rfl⟩
    ⟨σ, h, x, goals.dedup, tg, vol, hA, hh, hd, List.nodup_dedup _, hx, rfl, rfl⟩
  refine Multiset.coe_eq_coe.2 ((hperm.map _).trans ?_)
  rw [List.map_map]
  refine List.Perm.of_eq (List.map_congr_left fun g hg => ?_)
  have hgoal : σ.IsGoal h g := ⟨hh, by rw [hd]; exact hg⟩
  exact hC σ σ' ρ γ f hr hA hA' h g x hgoal hx

/-- **an aggregate that depends on the profile of individual powers only carries invariance
under relabelling from level I to level P on the Tick domain**.

* `hI`: `TickAxiomRelabelI I`
* `hP`: `∀ (m : Multiset K) (v v' : K), TickPPAt I P m v → TickPPAt I P m v' → v = v'`
* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `I`: the individual power object, with `hI`: it is invariant under relabelling
* `P`: the aggregate object, with `hP`: equal realised profiles (`TickPPAt`) give equal values

The result is `TickAxiomRelabelP P`. -/
theorem tickAxiomRelabelP_of_profile {I : IPObject K} {P : PPObject K}
    (hI : TickAxiomRelabelI I)
    (hP : ∀ (m : Multiset K) (v v' : K), TickPPAt I P m v → TickPPAt I P m v' → v = v') :
    TickAxiomRelabelP P := by
  intro σ σ' ρ γ f hr hA hA' hne x hx
  refine hP ((σ.humans.map fun h => σ.ipv I h x : List K) : Multiset K) _ _
    ⟨σ', f x, hA', hr.smOf.humans_ne_nil hne, (hr.start x).trans hx, ?_, rfl⟩
    ⟨σ, x, hA, hne, hx, rfl, rfl⟩
  rw [hr.humans, List.map_map]
  exact congrArg _ (List.map_congr_left fun h hh => hI σ σ' ρ γ f hr hA hA' h x hh hx)

/-- **a sum form at level P is invariant under relabelling on the Tick domain** when the
individual power is.

* `hI`, `hP`: `TickAxiomRelabelI I`; `TickPPSumForm I P f F`
* `I`: the individual power object over ℝ, with `hI`: it is invariant under relabelling
* `P`: the aggregate object over ℝ
* `f`, `F`: the inner and the outer function, with `hP`: the sum form `P = F(Σ f(I))`

The result is `TickAxiomRelabelP P`. -/
theorem tickAxiomRelabelP_of_ppSumForm {I : IPObject ℝ} {P : PPObject ℝ} {f F : ℝ → ℝ}
    (hI : TickAxiomRelabelI I) (hP : TickPPSumForm I P f F) : TickAxiomRelabelP P :=
  tickAxiomRelabelP_of_profile hI fun m v v' hv hv' =>
    (hP.2.2 m v hv).trans (hP.2.2 m v' hv').symm

/-- **(T1-w) carries invariance under relabelling from level P to level T on the Tick domain**:
the pairs (aggregate, number of time units) along a play and its image are equal.

* `hP`, `hT`: `TickAxiomRelabelP P`; `AxiomT1w P T`
* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `[IsStrictOrderedRing K]`: the order and the operations are compatible
* `P`: the aggregate object, with `hP`: it is invariant under relabelling
* `T`: the trajectory-specific object, with `hT`: (T1-w) for `P`, `T`

The result is `TickAxiomRelabelT T`. -/
theorem tickAxiomRelabelT_of_axiomT1w [IsStrictOrderedRing K] {P : PPObject K} {T : TPObject K}
    (hP : TickAxiomRelabelP P) (hT : AxiomT1w P T) : TickAxiomRelabelT T := by
  intro σ σ' ρ γ f hr hA hA' hne x hist hplay
  refine hT (tickPairs (σ.ppv P) σ.t (σ.W.startSeq x hist)) _ _
    ⟨σ', f x, hist.map (Move.map ρ.E ρ.A f), hA', hr.smOf.humans_ne_nil hne,
      hr.smOf.isPlay_map hplay, ?_, rfl⟩
    ⟨σ, x, hist, hA, hne, hplay, rfl, rfl⟩
  rw [hr.world.form.startSeq_map x hist]
  have hsm : σ.smOf.Adm := ⟨hA.1.toSemiMarkov, hA.2.1, hA.2.2⟩
  exact tickPairs_relabel f hr.time _ fun y hy =>
    hP σ σ' ρ γ f hr hA hA' hne y (SemiMarkovSit.start_of_mem_startSeq hsm hplay hy)

/-! ### From the SemiMarkov domain -/

/-- a capability invariant under relabelling on the SemiMarkov domain is so on the Tick domain

* `h`: `SMAxiomRelabelC C`
* `C`: the capability object over ℝ, with `h`: it is invariant on the SemiMarkov domain

The result is `TickAxiomRelabelC C`. -/
theorem SMAxiomRelabelC.tick {C : GACObject ℝ} (h : SMAxiomRelabelC C) : TickAxiomRelabelC C :=
  fun σ σ' ρ γ f hr hA hA' => h (levelCTimedOf σ) (levelCTimedOf σ') ρ γ f hr.timed
    (levelCTimedOf_adm hA) (levelCTimedOf_adm hA')

/-- an individual power invariant under relabelling on the SemiMarkov domain is so on the Tick
domain

* `h`: `SMAxiomRelabelI I`
* `I`: the individual power object over ℝ, with `h`: it is invariant on the SemiMarkov domain

The result is `TickAxiomRelabelI I`. -/
theorem SMAxiomRelabelI.tick {I : IPObject ℝ} (h : SMAxiomRelabelI I) : TickAxiomRelabelI I :=
  fun σ σ' ρ γ f hr hA hA' => h (levelCTimedOf σ) (levelCTimedOf σ') ρ γ f hr.timed
    (levelCTimedOf_adm hA) (levelCTimedOf_adm hA')

/-- an aggregate invariant under relabelling on the SemiMarkov domain is so on the Tick domain,
whose situations have unit weights

* `h`: `SMAxiomRelabelP P`
* `P`: the aggregate object over ℝ, with `h`: it is invariant on the SemiMarkov domain

The result is `TickAxiomRelabelP P`. -/
theorem SMAxiomRelabelP.tick {P : PPObject ℝ} (h : SMAxiomRelabelP P) : TickAxiomRelabelP P :=
  fun σ σ' ρ γ f hr hA hA' => h (levelCTimedOf σ) (levelCTimedOf σ') ρ γ f hr.timed
    (levelCTimedOf_adm hA) (levelCTimedOf_adm hA') hA.1.unitWeights

/-- a trajectory-specific power invariant under relabelling on the SemiMarkov domain is so on
the Tick domain

* `h`: `SMAxiomRelabelT T`
* `T`: the trajectory-specific object over ℝ, with `h`: it is invariant on the SemiMarkov domain

The result is `TickAxiomRelabelT T`. -/
theorem SMAxiomRelabelT.tick {T : TPObject ℝ} (h : SMAxiomRelabelT T) : TickAxiomRelabelT T :=
  fun σ σ' ρ γ f hr hA hA' => h (levelCTimedOf σ) (levelCTimedOf σ') ρ γ f hr.timed
    (levelCTimedOf_adm hA) (levelCTimedOf_adm hA') hA.1.unitWeights

/-- a long-term power invariant under relabelling on the SemiMarkov domain is so on the Tick
domain

* `h`: `SMAxiomRelabelL L`
* `L`: the long-term object over ℝ, with `h`: it is invariant on the SemiMarkov domain

The result is `TickAxiomRelabelL L`. -/
theorem SMAxiomRelabelL.tick {L : LPObject ℝ} (h : SMAxiomRelabelL L) : TickAxiomRelabelL L :=
  fun σ σ' ρ γ f hr hA hA' => h (levelCTimedOf σ) (levelCTimedOf σ') ρ γ f hr.timed
    (levelCTimedOf_adm hA) (levelCTimedOf_adm hA') hA.1.unitWeights

/-- **all five levels are invariant under relabelling on the Tick domain**, for objects that
satisfy on the SemiMarkov domain the axiom of each level that says what it depends on.

* `C`, `I`, `P`, `T`, `L`: the objects of the five levels, over ℝ
* `hC`, `hI`, `hP`, `hT`, `hL`: (C1c), (I1a), (P1a), (T1-w) and (L1a) on the SemiMarkov domain

The result is the conjunction of the five candidate axioms of relabelling on the Tick domain. -/
theorem tickAxiomRelabel_chain {C : GACObject ℝ} {I : IPObject ℝ} {P : PPObject ℝ}
    {T : TPObject ℝ} {L : LPObject ℝ} (hC : AxiomC1cSM C) (hI : AxiomI1aSM C I)
    (hP : AxiomP1aSM I P) (hT : AxiomT1wEv P T) (hL : AxiomL1aEv T L) :
    TickAxiomRelabelC C ∧ TickAxiomRelabelI I ∧ TickAxiomRelabelP P ∧ TickAxiomRelabelT T ∧
      TickAxiomRelabelL L :=
  have h := smAxiomRelabel_chain hC hI hP hT hL
  ⟨h.1.tick, h.2.1.tick, h.2.2.1.tick, h.2.2.2.1.tick, h.2.2.2.2.tick⟩

end SafeAgents
