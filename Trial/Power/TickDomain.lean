import Trial.Parallel.Relations

/-!
# Trial: the Tick domain as a predicate (plan task 2.20)

The specification is `notes/tick-domain.md`, Sections 1.1, 2 and 3.7, with rulings 56, 59 and 62.
The Tick domain is the domain of event game forms with the world time in the state whose waits
are fixed durations 0 or 1, with the goal and policy data of the Round domain (`IsRound`,
`Trial/Power/Round.lean`), and with weak coverage in place of coverage (ruling 59 (a)).  Since weak
coverage reads the robot's policy, the domain is one of admissible pairs of a model and a robot
policy (`TickAdm`).  Goal persistence is a named predicate on models, not a clause of the domain
(ruling 59 (b)).  The name of the domain is that of ruling 83 (until then a working name).

## What is here

* `EventGameForm.StartStates`: the states at which an event starts (waypoint moves land there,
  sub-moves do not).
* `IsTick W H r humans start t τ`: the clauses on the record (those of `IsRound`), the start
  states, the time `t` in the state, waypoint moves of duration 0 or 1, instantaneous sub-moves,
  and the event times `τ`.  No round clause (ruling 62 (b)) and no coverage clause.
* `Coverage`, `WeakCoverage`, `TickAdm`, `InTickDomain`; `GoalsPersistent` (goal persistence, the
  form `Persistent` of `Trial/Parallel/Clocks.lean` for every goal of every counted human), and
  `EventGameForm.EventPersistent`, the weaker form that reads only events from start states.
* `RoundClauses`: the round clauses of `IsRound`, as a predicate of their own.

## Statements

* Proved: `IsTick.timeInState`, `IsTick.hold_mem` (a waypoint move has the law `fixed 0` or
  `fixed 1`); `IsRound.toTick` (the Round domain with a horizon is contained in the Tick domain),
  `Coverage.weak`, `IsRound.tickAdm`; `isRound_iff_tick` (the Round domain with a time in the
  state is exactly the Tick domain with the round clauses, coverage and durations 1);
  `Persistent.eventPersistent`; `HumanModel.cap_addGoal_some`, `IsTick.addGoal`,
  `WeakCoverage.addGoal`, `GoalsPersistent.addGoal`; `EventGameForm.gacBelow_nonneg`,
  `EventGameForm.gacBelow_pos`, `EventGameForm.gac_pos` (a capability with positive weights is
  positive where the reach probability is), and `WeakCoverage.paper_pos` (under weak coverage the
  paper's sum of powers of capabilities is positive at every start state, so its logarithm is
  finite).

*14 December 2026, ruling 85 (a)*: the predicates here that read no law of waiting times
(`WeakCoverage`, `GoalsPersistent`, `Coverage.weak`, `HumanModel.cap_addGoal_some`,
`HumanModel.cap_listed`, `WeakCoverage.addGoal`, `GoalsPersistent.addGoal`) take world models of
every type `D` of laws, for the SemiMarkov domain (`Trial/Power/SemiMarkovDomain.lean`); at the
default they mean what they meant.  `IsTick` stays at the finite family.

*14 December 2026, ruling 58* (`notes/model-design.md`, Sections 6.8 and 8.1a): the record has a
weight for each counted player.  `IsRound` asks unit weights (the Round domain stays unweighted),
and `IsTick`, which repeats the record clauses of `IsRound`, asks them too (`unitWeights`); a
change of scope of both domains, by which the readings on the Tick domain stay the paper's
unweighted readings.  The statements here keep their form.

## Choices to revisit

* `IsTick` repeats the record clauses of `IsRound` instead of being defined through it.
* The Tick domain asks unit weights; a Tick domain with weighted players (coarse models) is not
  defined.
* The witnesses `start`, `t`, `τ` are arguments of `IsTick`, as `stage` is of `IsRound`; the time
  and the event times are integers, cast into the scalars.
* Weak coverage reads the capability with the weight 1 (the reach probability) and the
  continuation 0, at the start states only.
-/

namespace SafeAgents

variable {S : GameSig} {Γ X K D : Type}

namespace EventGameForm

/-- **the start states** of a form: every waypoint move lands at a state with `start = true`,
every sub-move at one with `start = false` -/
structure StartStates [Zero K] (G : EventGameForm S X K D) (start : X → Bool) : Prop where
  /-- a move that ends an event lands at a start state -/
  wp_lands : ∀ m, G.IsMove m → G.wp m.e m.y = true → start m.dst = true
  /-- a move inside an event does not -/
  sub_lands : ∀ m, G.IsMove m → G.wp m.e m.y = false → start m.dst = false

/-- **a goal is kept by events from start states**: along every history from a start state in
`g` whose last move is the first waypoint move, the landing state of that move is in `g`.  The
form of goal persistence that reads events only; `Persistent` (every move from a state in `g`
lands in `g`) implies it (`Persistent.eventPersistent`). -/
def EventPersistent [Zero K] (G : EventGameForm S X K D) (start g : X → Bool) : Prop :=
  ∀ x, start x = true → g x = true → ∀ (h : List (Move S X)) (m : Move S X),
    G.IsHistory x (h ++ [m]) → (∀ m' ∈ h, G.wp m'.e m'.y = false) → G.wp m.e m.y = true →
      g m.dst = true

/-- along a history from a state in a persistent goal every move lands in the goal -/
theorem Persistent.mem_of_history [Zero K] {G : EventGameForm S X K D} {g : X → Bool}
    (hp : G.Persistent g) :
    ∀ (l : List (Move S X)) (x : X), G.IsHistory x l → g x = true → ∀ m ∈ l, g m.dst = true
  | [], _, _, _ => fun _ hm => absurd hm List.not_mem_nil
  | m' :: l, x, ⟨hs, hm', hl⟩, hx => by
      have hd : g m'.dst = true := hp m' hm' (hs ▸ hx)
      intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact hd
      · exact Persistent.mem_of_history hp l m'.dst hl hd m hm

/-- **persistence implies persistence along events** -/
theorem Persistent.eventPersistent [Zero K] {G : EventGameForm S X K D} {g : X → Bool}
    (hp : G.Persistent g) (start : X → Bool) : G.EventPersistent start g :=
  fun x _ hx h m hh _ _ => hp.mem_of_history (h ++ [m]) x hh hx m (by simp)

end EventGameForm

/-! ### The predicate -/

/-- **The Tick domain as a predicate** on a world model and a record of listed state-set goals:
the record clauses of the Round domain, the start states `start`, the time `t` in the state, waits
of 0 or 1 units of time at the moves that end an event, instantaneous sub-moves, and the event
times `τ` (the duration of an event is fixed when it starts).  No round clause and no coverage
clause: weak coverage, which reads the robot's policy, is `WeakCoverage`. -/
structure IsTick [Ring K] [PartialOrder K] (W : WorldModel S X K)
    (H : HumanModel S (GoalSet Γ Γ X K) Γ X K) (r : S.M) (humans : List S.M)
    (start : X → Bool) (t τ : X → ℤ) : Prop where
  /-- the game form is well-formed -/
  gameWF : W.toEventGameForm.WF
  /-- the laws of the record (its joint policies are policies at the draws) and of its goal sets -/
  dataWF : H.WF W.toEventGameForm GoalSet.toGoalFamily ∧ ∀ h ∈ humans, (H.goals h).WF
  /-- the flat case: every goal has the volume 1 -/
  flat : H.Unweighted
  /-- **unweighted players**: every counted player stands for one human (ruling 58) -/
  unitWeights : H.UnitWeights
  /-- the robot is the modeller's one own mover -/
  robot : ∀ i, H.own i = true ↔ i = r
  /-- who counts: the same humans at every state -/
  relevant_eq : ∀ x, H.relevant x = humans
  /-- finitely many goals: the goal set of every human is listed -/
  listed : ∀ h ∈ humans, ∃ (goals : List Γ) (target : Γ → X → Bool) (volume : Γ → K),
    H.goals h = GoalSet.listed goals target volume
  /-- the goals are reach goals -/
  reach : ∀ h ∈ humans, ∀ g, (H.goals h).carrier g →
    ∃ t, (H.goals h).meaning g = Meaning.reach t
  /-- the start states -/
  starts : W.toEventGameForm.StartStates start
  /-- **the time is in the state** -/
  time : W.toEventGameForm.TimeInState WaitLaw.fixed fun x => (t x : K)
  /-- **waits of 0 or 1 units of time** at the moves that end an event -/
  unit : ∀ m, W.IsMove m → W.wp m.e m.y = true → t m.dst = t m.src ∨ t m.dst = t m.src + 1
  /-- a move inside an event takes no time -/
  sub : ∀ m, W.IsMove m → W.wp m.e m.y = false → W.hold m = WaitLaw.none
  /-- **the event times**: the duration of an event is fixed when it starts -/
  events : W.toEventGameForm.EventTimes (fun x => (t x : K)) fun y => (τ y : K)

/-- **coverage (G1) at the start states**: every start state lies in a reach goal of every
counted human -/
def Coverage (H : HumanModel S (GoalSet Γ Γ X K) Γ X K) (humans : List S.M)
    (start : X → Bool) : Prop :=
  ∀ h ∈ humans, ∀ x, start x = true → ∃ g, (H.goals h).carrier g ∧
    ∃ t, (H.goals h).meaning g = Meaning.reach t ∧ t x = true

/-- **weak coverage** (ruling 59 (a)): at every start state every counted human has a goal that
is reached with positive probability under the robot's policy `π` and the believed behaviour for
that goal (the capability with the weight 1 and the continuation 0) -/
def WeakCoverage [Semiring K] [PartialOrder K] (W : WorldModel S X K D)
    (H : HumanModel S (GoalSet Γ Γ X K) Γ X K) (π : Profile S K) (humans : List S.M)
    (start : X → Bool) : Prop :=
  ∀ h ∈ humans, ∀ x, start x = true → ∃ g, (H.goals h).carrier g ∧
    0 < H.cap W.toEventGameForm (fun _ => 1) π h (fun _ _ => 0) g x

/-- **the admissible pairs of the Tick domain**: a model with witnesses of `IsTick`, and a robot
policy under which weak coverage holds -/
def TickAdm [Ring K] [PartialOrder K] (W : WorldModel S X K)
    (H : HumanModel S (GoalSet Γ Γ X K) Γ X K) (π : Profile S K) : Prop :=
  ∃ r humans start t τ, IsTick W H r humans start t τ ∧ WeakCoverage W H π humans start

/-- **membership of a model in the Tick domain**, without the robot's policy -/
def InTickDomain [Ring K] [PartialOrder K] (W : WorldModel S X K)
    (H : HumanModel S (GoalSet Γ Γ X K) Γ X K) : Prop :=
  ∃ r humans start t τ, IsTick W H r humans start t τ

/-- **goal persistence** (GP, ruling 59 (b)), a predicate on models: the target of every goal of
every counted human is persistent (every move from a state in it lands in it) -/
def GoalsPersistent [Zero K] (W : WorldModel S X K D)
    (H : HumanModel S (GoalSet Γ Γ X K) Γ X K) (humans : List S.M) : Prop :=
  ∀ h ∈ humans, ∀ g, (H.goals h).carrier g → ∀ t, (H.goals h).meaning g = Meaning.reach t →
    W.toEventGameForm.Persistent t

/-- **the round clauses of the Round domain**, as a predicate of their own: a draw does not
change the state; the robot moves first, then each human in the listed order, then chance; only
the landing of chance ends a round; the state is observed at the start of each round; inside a
round nobody but the owner of a sub-move learns from it -/
structure RoundClauses [Zero K] (W : WorldModel S X K) (r : S.M) (humans : List S.M)
    (stage : X → ℕ) : Prop where
  /-- a draw does not change the state -/
  draw_same : ∀ x p, (W.pre x).Charges p → p.2 = x
  /-- a round has one move of the robot, one of each human and one of chance -/
  stage_le : ∀ x p, (W.pre x).Charges p → stage x ≤ humans.length + 1
  /-- the robot moves first -/
  owner_robot : ∀ x p, (W.pre x).Charges p → stage x = 0 → S.owner p.1 = r
  /-- then the humans, in the listed order -/
  owner_human : ∀ x p, (W.pre x).Charges p → ∀ k, stage x = k + 1 → k < humans.length →
    humans[k]? = some (S.owner p.1)
  /-- then chance -/
  owner_chance : ∀ x p, (W.pre x).Charges p → stage x = humans.length + 1 →
    S.kind (S.owner p.1) = Kind.chance
  /-- only the landing of chance is a waypoint -/
  wp_iff : ∀ x p, (W.pre x).Charges p → (W.wp p.1 p.2 = true ↔ stage x = humans.length + 1)
  /-- a move leads to the next stage, and the landing of chance to the start of a round -/
  stage_next : ∀ m, W.IsMove m →
    stage m.dst = if stage m.src = humans.length + 1 then 0 else stage m.src + 1
  /-- the state is observed at the start of a round -/
  observed : ∀ i x x', stage x = 0 → stage x' = 0 → W.info i x = W.info i x' → x = x'
  /-- inside a round nobody but the owner of a sub-move learns from it -/
  hidden : ∀ i m, W.IsMove m → W.wp m.e m.y = false → i ≠ S.owner m.e →
    W.info i m.dst = W.info i m.src

/-! ### First consequences -/

section Basic

variable [Ring K] [PartialOrder K] {W : WorldModel S X K} {H : HumanModel S (GoalSet Γ Γ X K) Γ X K}
  {r : S.M} {humans : List S.M} {start : X → Bool} {t τ : X → ℤ}

/-- the time is in the state -/
theorem IsTick.timeInState (h : IsTick W H r humans start t τ) :
    W.toEventGameForm.TimeInState WaitLaw.fixed fun x => (t x : K) :=
  h.time

/-- **a move that ends an event has the law `fixed 0` or `fixed 1`** -/
theorem IsTick.hold_mem (h : IsTick W H r humans start t τ) {m : Move S X} (hm : W.IsMove m)
    (hw : W.wp m.e m.y = true) : W.hold m = WaitLaw.fixed 0 ∨ W.hold m = WaitLaw.fixed 1 := by
  have e : W.hold m = WaitLaw.fixed ((t m.dst : K) - (t m.src : K)) := (h.time m hm).1 hw
  rw [e]
  rcases h.unit m hm hw with d | d
  · left; rw [d, sub_self]
  · right; rw [d, Int.cast_add, Int.cast_one, add_sub_cancel_left]

end Basic

/-- the law of a fixed duration determines the duration -/
theorem WaitLaw.fixed_inj [One K] {a b : K} (h : WaitLaw.fixed a = WaitLaw.fixed b) : a = b := by
  simpa [WaitLaw.fixed, FinDist.pure] using h

/-! ### The inclusion of the Round domain -/

section Inclusion

variable [Ring K] [PartialOrder K] {W : WorldModel S X K} {H : HumanModel S (GoalSet Γ Γ X K) Γ X K}
  {r : S.M} {humans : List S.M} {stage : X → ℕ}

/-- in a member of the Round domain a round starts exactly where a waypoint move lands -/
theorem IsRound.startStates (h : IsRound W H r humans stage) :
    W.toEventGameForm.StartStates fun x => stage x == 0 := by
  refine ⟨fun m hm hw => ?_, fun m hm hw => ?_⟩
  · have h1 := (h.wp_iff m.src (m.e, m.y) hm.1).1 hw
    have h2 := h.stage_next m hm
    simp only [h1, ↓reduceIte] at h2
    simp [h2]
  · have h1 : ¬ stage m.src = humans.length + 1 := fun e => by
      have := (h.wp_iff m.src (m.e, m.y) hm.1).2 e
      rw [hw] at this
      exact Bool.false_ne_true this
    have h2 := h.stage_next m hm
    simp only [h1, ↓reduceIte] at h2
    simp [h2]

/-- **the Round domain with a time horizon is contained in the Tick domain** (ruling 62): the
start states are the states of stage 0, the time is minus the number of rounds that remain, and
an event ends one unit of time after it starts -/
theorem IsRound.toTick [IsOrderedRing K] {T : X → ℕ} (h : IsRound W H r humans stage)
    (hT : W.toEventGameForm.HasHorizon stage T) :
    IsTick W H r humans (fun x => stage x == 0) (fun x => -(T x : ℤ))
      fun y => 1 - (T y : ℤ) where
  gameWF := h.gameWF
  dataWF := h.dataWF
  flat := h.flat
  unitWeights := h.unitWeights
  robot := h.robot
  relevant_eq := h.relevant_eq
  listed := h.listed
  reach := h.reach
  starts := h.startStates
  time := by
    have e : (fun x => (((-(T x : ℤ)) : ℤ) : K)) = roundTime T := by
      funext x; simp [roundTime]
    rw [e]
    exact h.timeInState hT
  unit := fun m hm hw => Or.inr (by have := hT.step m hm hw; omega)
  sub := fun m hm hw => by simp [h.time m hm, hw]
  events := by
    have e1 : (fun x => (((-(T x : ℤ)) : ℤ) : K)) = roundTime T := by
      funext x; simp [roundTime]
    have e2 : (fun y => (((1 - (T y : ℤ)) : ℤ) : K)) = roundEventTime T := by
      funext y; simp [roundEventTime]
    rw [e1, e2]
    exact h.eventTimes hT

/-- the round clauses of a member of the Round domain -/
theorem IsRound.roundClauses (h : IsRound W H r humans stage) : RoundClauses W r humans stage :=
  ⟨h.draw_same, h.stage_le, h.owner_robot, h.owner_human, h.owner_chance, h.wp_iff,
    h.stage_next, h.observed, h.hidden⟩

/-- coverage of a member of the Round domain, at its start states -/
theorem IsRound.coverage' (h : IsRound W H r humans stage) :
    Coverage H humans fun x => stage x == 0 :=
  fun i hi x hx => h.coverage i hi x (by simpa using hx)

end Inclusion

/-- **coverage gives weak coverage**, for every robot policy: a goal that contains the state has
the capability 1 under every weight (its reach goal has one aim, by the laws of the goal set) -/
theorem Coverage.weak [Semiring K] [PartialOrder K] [ZeroLEOneClass K] [NeZero (1 : K)]
    {W : WorldModel S X K D} {H : HumanModel S (GoalSet Γ Γ X K) Γ X K} {humans : List S.M}
    {start : X → Bool} (hc : Coverage H humans start) (hg : ∀ h ∈ humans, (H.goals h).WF)
    (π : Profile S K) : WeakCoverage W H π humans start := by
  intro h hh x hx
  obtain ⟨g, hgc, t, hm, ht⟩ := hc h hh x hx
  refine ⟨g, hgc, ?_⟩
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 ((hg h hh).aims_reach g t hgc hm)
  have e : H.cap W.toEventGameForm (fun _ => 1) π h (fun _ _ => 0) g x = 1 := by
    simp [HumanModel.cap, HumanModel.capability, hm, ha, EventGameForm.gac, ht]
  rw [e]
  exact zero_lt_one

/-- **a member of the Round domain with a horizon is admissible with every robot policy** -/
theorem IsRound.tickAdm [Ring K] [PartialOrder K] [IsOrderedRing K] [Nontrivial K]
    {W : WorldModel S X K} {H : HumanModel S (GoalSet Γ Γ X K) Γ X K} {r : S.M}
    {humans : List S.M} {stage T : X → ℕ} (h : IsRound W H r humans stage)
    (hT : W.toEventGameForm.HasHorizon stage T) (π : Profile S K) : TickAdm W H π :=
  ⟨r, humans, _, _, _, h.toTick hT, h.coverage'.weak h.dataWF.2 π⟩

/-- **the Round domain with a time in the state is the Tick domain with the round clauses,
coverage and durations 1** (ruling 62 (b)): given a time `t` in the state and event times `τ`, a
model is a member of the Round domain with the stage map `stage` exactly if it satisfies the
clauses of the Tick domain with the start states of stage 0, coverage there, the round clauses,
and every event lasts one unit of time -/
theorem isRound_iff_tick [Ring K] [PartialOrder K] [CharZero K] {W : WorldModel S X K}
    {H : HumanModel S (GoalSet Γ Γ X K) Γ X K} {r : S.M} {humans : List S.M} {stage : X → ℕ}
    {t τ : X → ℤ} (ht : W.toEventGameForm.TimeInState WaitLaw.fixed fun x => (t x : K))
    (he : W.toEventGameForm.EventTimes (fun x => (t x : K)) fun y => (τ y : K)) :
    IsRound W H r humans stage ↔
      IsTick W H r humans (fun x => stage x == 0) t τ ∧ Coverage H humans (fun x => stage x == 0) ∧
        RoundClauses W r humans stage ∧
        ∀ m, W.IsMove m → W.wp m.e m.y = true → t m.dst = t m.src + 1 := by
  have one : ∀ m, W.IsMove m → W.wp m.e m.y = true →
      W.hold m = WaitLaw.fixed 1 → t m.dst = t m.src + 1 := fun m hm hw h1 => by
    have e := (ht m hm).1 hw
    rw [h1] at e
    have e' : ((t m.dst - t m.src : ℤ) : K) = ((1 : ℤ) : K) := by
      push_cast; exact (WaitLaw.fixed_inj e).symm
    have := Int.cast_injective (α := K) e'
    omega
  constructor
  · intro h
    have hone : ∀ m, W.IsMove m → W.wp m.e m.y = true → t m.dst = t m.src + 1 :=
      fun m hm hw => one m hm hw (by simp [h.time m hm, hw])
    refine ⟨⟨h.gameWF, h.dataWF, h.flat, h.unitWeights, h.robot, h.relevant_eq, h.listed,
      h.reach, h.startStates, ht, fun m hm hw => Or.inr (hone m hm hw),
      fun m hm hw => by simp [h.time m hm, hw], he⟩, h.coverage', h.roundClauses, hone⟩
  · rintro ⟨hM, hc, hr, hone⟩
    exact {
      gameWF := hM.gameWF
      dataWF := hM.dataWF
      flat := hM.flat
      unitWeights := hM.unitWeights
      robot := hM.robot
      relevant_eq := hM.relevant_eq
      listed := hM.listed
      draw_same := hr.draw_same
      stage_le := hr.stage_le
      owner_robot := hr.owner_robot
      owner_human := hr.owner_human
      owner_chance := hr.owner_chance
      wp_iff := hr.wp_iff
      stage_next := hr.stage_next
      observed := hr.observed
      hidden := hr.hidden
      reach := hM.reach
      coverage := fun i hi x hx => hc i hi x (by simp [hx])
      time := fun m hm => by
        by_cases hw : W.wp m.e m.y = true
        · have e := (ht m hm).1 hw
          simp only at e
          simp only [hw, ↓reduceIte, e, hone m hm hw, Int.cast_add, Int.cast_one,
            add_sub_cancel_left]
        · have hw' : W.wp m.e m.y = false := by simpa using hw
          simp only [hw', Bool.false_eq_true, ↓reduceIte]
          exact hM.sub m hm hw' }

/-! ### Adding a goal -/

section AddGoal

/-- **the capability of an old goal is unchanged by adding a goal** -/
theorem HumanModel.cap_addGoal_some [Semiring K] {A : Type}
    (H : HumanModel S (GoalSet Γ A X K) A X K) (i : S.M) (m : Meaning X) (v : K)
    (σ : InfoPolicy S K) (G : EventGameForm S X K D) (w : Move S X → K) (π : Profile S K)
    (h : S.M) (cont : X → ℕ → K) (g : Γ) :
    (H.addGoal i m v σ).cap G w π h cont (some g) = H.cap G w π h cont g := by
  have ha : ∀ a, (H.addGoal i m v σ).aimed G π h (some a) = H.aimed G π h a := fun _ => rfl
  unfold HumanModel.cap
  show (H.addGoal i m v σ).capability G w π h cont ((H.goals h).meaning g)
      (((H.goals h).aims g).map some) = H.capability G w π h cont ((H.goals h).meaning g)
      ((H.goals h).aims g)
  cases (H.goals h).meaning g with
  | reach tg =>
    rcases hl : (H.goals h).aims g with _ | ⟨a, _ | ⟨b, l⟩⟩
    · rfl
    · simp only [List.map_cons, List.map_nil, HumanModel.capability, ha]
    · rfl
  | waypoints cells =>
    simp only [HumanModel.capability, List.map_map]
    rfl

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {W : WorldModel S X K}
  {H : HumanModel S (GoalSet Γ Γ X K) Γ X K} {r : S.M} {humans : List S.M} {start : X → Bool}
  {t τ : X → ℤ}

/-- **adding a reach goal keeps the clauses of the Tick domain**: the new goal has the volume 1,
and the believed joint policy for it is a policy on the believed players -/
theorem IsTick.addGoal (hM : IsTick W H r humans start t τ) (h : S.M) (tg : X → Bool)
    {σ : InfoPolicy S K} (hσ : σ.IsPolicyOn W.toEventGameForm H.believed) :
    IsTick W (H.addGoal h (Meaning.reach tg) 1 σ) r humans start t τ where
  gameWF := hM.gameWF
  dataWF := ⟨HumanModel.addGoal_wf hM.dataWF.1 h _ 1 hσ, fun i hi =>
    GoalSet.addGoal_wf (hM.dataWF.2 i hi) fun _ => zero_lt_one⟩
  flat := by
    intro x i hi g hg
    cases g with
    | none => rfl
    | some g => exact hM.flat x i hi g hg
  unitWeights := hM.unitWeights
  robot := hM.robot
  relevant_eq := hM.relevant_eq
  listed := by
    intro i hi
    obtain ⟨goals, target, volume, hgs⟩ := hM.listed i hi
    classical
    refine ⟨goals.map some ++ if i = h then [none] else [], fun g => g.elim tg target,
      fun g => g.elim 1 volume, ?_⟩
    show (H.goals i).addGoal (i = h) (Meaning.reach tg) 1 = _
    rw [hgs]
    exact GoalSet.listed_addGoal goals target volume (i = h) tg 1
  reach := by
    intro i hi g hg
    cases g with
    | none => exact ⟨tg, rfl⟩
    | some g => exact hM.reach i hi g hg
  starts := hM.starts
  time := hM.time
  unit := hM.unit
  sub := hM.sub
  events := hM.events

omit [IsStrictOrderedRing K] in
/-- **adding a goal keeps weak coverage**: the old goals keep their capabilities -/
theorem WeakCoverage.addGoal {W : WorldModel S X K D} {π : Profile S K}
    (hw : WeakCoverage W H π humans start) (h : S.M) (m : Meaning X) (v : K)
    (σ : InfoPolicy S K) : WeakCoverage W (H.addGoal h m v σ) π humans start := by
  intro i hi x hx
  obtain ⟨g, hg, hpos⟩ := hw i hi x hx
  refine ⟨some g, hg, ?_⟩
  rw [HumanModel.cap_addGoal_some]
  exact hpos

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **adding a persistent goal keeps goal persistence** -/
theorem GoalsPersistent.addGoal {W : WorldModel S X K D} (hp : GoalsPersistent W H humans)
    (h : S.M) {tg : X → Bool} (htg : W.toEventGameForm.Persistent tg) (v : K)
    (σ : InfoPolicy S K) :
    GoalsPersistent W (H.addGoal h (Meaning.reach tg) v σ) humans := by
  intro i hi g hg t' hm
  cases g with
  | none =>
    have e : Meaning.reach tg = Meaning.reach t' := hm
    cases e
    exact htg
  | some g => exact hp i hi g hg t' hm

end AddGoal

/-! ### Weak coverage keeps the paper's metrics finite -/

namespace EventGameForm

section Positivity

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
  {G : EventGameForm S X K D} {σ : StatePolicy S X K} {g : X → Bool}

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- the expectation of a function along the weighted law of one move, written over the entries of
the undiscounted law -/
theorem expect_moveLawAt (w : Move S X → K) (σ : StatePolicy S X K) (x : X) (f : Move S X → K) :
    (G.moveLawAt w σ x).expect f
      = ((G.moveLaw σ x).entries.map fun p => p.2 * w p.1 * f p.1).sum := by
  simp [moveLawAt, FinDist.reweight, FinDist.expect, List.map_map, Function.comp_def]

/-- **a capability below the start state is not negative**, for weights in `[0, 1]`, a policy
at the draws and a continuation that is not negative -/
theorem gacBelow_nonneg (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) {w : Move S X → K}
    (hw : G.UnitWeight w) {cont : X → K} (hc : ∀ x, 0 ≤ cont x) :
    ∀ x, 0 ≤ G.gacBelow w σ g cont x := by
  intro x
  induction hx : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [G.gacBelow_eq hG.rank_lt w σ hσ.onMenu g cont x, expect_moveLawAt]
    refine add_nonneg (by split_ifs <;> simp [hc]) (List.sum_nonneg fun z hz => ?_)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    have hn : 0 ≤ p.2 := (G.moveLaw_isSubProb hG hσ x).1 p hp
    by_cases h0 : p.2 = 0
    · simp [h0]
    have hmv := G.moveLaw_charges hσ.onMenu ⟨p.2, hp, h0⟩
    have hwm := hw p.1 hmv.2.1
    refine mul_nonneg (mul_nonneg hn hwm.1) ?_
    split_ifs
    · exact zero_le_one
    · have hr : G.rank p.1.dst < G.rank x := hmv.1 ▸ hG.rank_lt p.1 hmv.2.1
      exact ih _ (hx ▸ hr) _ rfl

/-- **a capability with positive weights is positive where the reach probability is**: below
the start state, under a policy at the draws, with weights in `(0, 1]` and the
continuation 0 -/
theorem gacBelow_pos (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) {w : Move S X → K}
    (hw : G.UnitWeight w) (hpos : ∀ m, G.IsMove m → 0 < w m) :
    ∀ x, 0 < G.gacBelow (fun _ => 1) σ g (fun _ => 0) x → 0 < G.gacBelow w σ g (fun _ => 0) x := by
  have hw1 : G.UnitWeight fun _ => (1 : K) := fun _ _ => ⟨zero_le_one, le_rfl⟩
  intro x
  induction hx : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro h1
    rw [G.gacBelow_eq hG.rank_lt _ σ hσ.onMenu g _ x, expect_moveLawAt] at h1
    rw [G.gacBelow_eq hG.rank_lt w σ hσ.onMenu g _ x, expect_moveLawAt]
    simp only [ite_self, zero_add, mul_one] at h1 ⊢
    -- a term of the first sum is positive
    obtain ⟨p, hp, hpp⟩ : ∃ p ∈ (G.moveLaw σ x).entries,
        0 < p.2 * (if G.hit g p.1 then 1 else G.gacBelow (fun _ => 1) σ g (fun _ => 0) p.1.dst) :=
      List.exists_lt_of_sum_lt (fun _ => (0 : K)) _ (by simpa using h1)
    have hn : 0 ≤ p.2 := (G.moveLaw_isSubProb hG hσ x).1 p hp
    have h0 : p.2 ≠ 0 := fun e => by simp [e] at hpp
    have hp2 : 0 < p.2 := lt_of_le_of_ne hn (Ne.symm h0)
    have hmv := G.moveLaw_charges hσ.onMenu ⟨p.2, hp, h0⟩
    have hr : G.rank p.1.dst < n := hx ▸ hmv.1 ▸ hG.rank_lt p.1 hmv.2.1
    have hf : 0 < (if G.hit g p.1 then 1 else G.gacBelow w σ g (fun _ => 0) p.1.dst) := by
      split_ifs with hh
      · exact zero_lt_one
      · simp only [hh, Bool.false_eq_true, ↓reduceIte] at hpp
        exact ih _ hr _ rfl (pos_of_mul_pos_right hpp hn)
    have hterm : 0 < p.2 * w p.1 *
        (if G.hit g p.1 then 1 else G.gacBelow w σ g (fun _ => 0) p.1.dst) :=
      mul_pos (mul_pos hp2 (hpos p.1 hmv.2.1)) hf
    refine lt_of_lt_of_le hterm (List.single_le_sum (fun z hz => ?_) _
      (List.mem_map.2 ⟨p, hp, rfl⟩))
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
    have hqn : 0 ≤ q.2 := (G.moveLaw_isSubProb hG hσ x).1 q hq
    by_cases hq0 : q.2 = 0
    · simp [hq0]
    have hqm := G.moveLaw_charges hσ.onMenu ⟨q.2, hq, hq0⟩
    refine mul_nonneg (mul_nonneg hqn (hw q.1 hqm.2.1).1) ?_
    split_ifs
    · exact zero_le_one
    · exact gacBelow_nonneg hG hσ hw (fun _ => le_rfl) _

/-- **the capability with positive weights is positive where the reach probability is** -/
theorem gac_pos (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) {w : Move S X → K} (hw : G.UnitWeight w)
    (hpos : ∀ m, G.IsMove m → 0 < w m) (x : X)
    (h1 : 0 < G.gac (fun _ => 1) σ g (fun _ => 0) x) : 0 < G.gac w σ g (fun _ => 0) x := by
  unfold gac at h1 ⊢
  split_ifs at h1 ⊢
  · exact zero_lt_one
  · exact gacBelow_pos hG hσ hw hpos x h1

/-- the capability is not negative -/
theorem gac_nonneg (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) {w : Move S X → K} (hw : G.UnitWeight w)
    (x : X) : 0 ≤ G.gac w σ g (fun _ => 0) x := by
  unfold gac
  split_ifs
  · exact zero_le_one
  · exact gacBelow_nonneg hG hσ hw (fun _ => le_rfl) x

end Positivity

end EventGameForm

section Finite

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {W : WorldModel S X K}
  {H : HumanModel S (GoalSet Γ Γ X K) Γ X K} {r : S.M} {humans : List S.M} {start : X → Bool}
  {t τ : X → ℤ}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the capability of a listed goal is the capability of its reach goal under the policy of its
one aim -/
theorem HumanModel.cap_listed {G : EventGameForm S X K D} {w : Move S X → K} {π : Profile S K}
    {h : S.M} {goals : List Γ} {target : Γ → X → Bool} {volume : Γ → K}
    (hl : H.goals h = GoalSet.listed goals target volume) (g : Γ) :
    H.cap G w π h (fun _ _ => 0) g = G.gac w (H.aimed G π h g) (target g) fun _ => 0 := by
  funext x
  simp only [HumanModel.cap, hl, GoalSet.listed, HumanModel.capability]

/-- the capability of a listed reach goal under a robot policy that is a policy is not negative -/
theorem IsTick.cap_nonneg (hM : IsTick W H r humans start t τ) {π : Profile S K} (hπ : π.IsPolicy)
    {w : Move S X → K} (hw : W.toEventGameForm.UnitWeight w) {h : S.M} (hh : h ∈ humans)
    {goals : List Γ} {target : Γ → X → Bool} {volume : Γ → K}
    (hl : H.goals h = GoalSet.listed goals target volume) {g : Γ} (hg : g ∈ goals) (x : X) :
    0 ≤ H.cap W.toEventGameForm w π h (fun _ _ => 0) g x := by
  have hc : (H.goals h).carrier g := by rw [hl]; exact hg
  have hr : h ∈ H.relevant x := by rw [hM.relevant_eq]; exact hh
  have ha : g ∈ (H.goals h).aims g := by rw [hl]; exact List.mem_singleton_self g
  have hσ := H.aimed_isPolicy hM.dataWF.1 hπ hr hc ha
  rw [HumanModel.cap_listed hl]
  exact EventGameForm.gac_nonneg hM.gameWF hσ hw x

/-- **under weak coverage the paper's sum of powers of capabilities is positive at every start
state** (`notes/tick-domain.md`, (M5)): for a robot policy that is a policy and under which weak
coverage holds, weights in `(0, 1]` (the paper's discount factors) and every exponent `ζ`, the sum
over the listed goals of a counted human of the capabilities to the power `ζ` is positive, so its
logarithm, the paper's individual power, is finite -/
theorem WeakCoverage.paper_pos (hM : IsTick W H r humans start t τ) {π : Profile S K}
    (hπ : π.IsPolicy) (hwc : WeakCoverage W H π humans start) {w : Move S X → K}
    (hw : W.toEventGameForm.UnitWeight w) (hpos : ∀ m, W.IsMove m → 0 < w m) (ζ : ℕ) {h : S.M}
    (hh : h ∈ humans) {goals : List Γ} {target : Γ → X → Bool} {volume : Γ → K}
    (hl : H.goals h = GoalSet.listed goals target volume) {x : X} (hx : start x = true) :
    0 < (goals.map fun g => (H.cap W.toEventGameForm w π h (fun _ _ => 0) g x) ^ ζ).sum := by
  obtain ⟨g, hgc, h1⟩ := hwc h hh x hx
  have hg : g ∈ goals := by rw [hl] at hgc; exact hgc
  have hr : h ∈ H.relevant x := by rw [hM.relevant_eq]; exact hh
  have ha : g ∈ (H.goals h).aims g := by rw [hl]; exact List.mem_singleton_self g
  have hσ := H.aimed_isPolicy hM.dataWF.1 hπ hr hgc ha
  have hp : 0 < H.cap W.toEventGameForm w π h (fun _ _ => 0) g x := by
    rw [HumanModel.cap_listed hl] at h1 ⊢
    exact EventGameForm.gac_pos hM.gameWF hσ hw hpos x h1
  refine lt_of_lt_of_le (pow_pos hp ζ) (List.single_le_sum (fun z hz => ?_) _
    (List.mem_map.2 ⟨g, hg, rfl⟩))
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hz
  exact pow_nonneg (hM.cap_nonneg hπ hw hh hl hg' x) ζ

end Finite

end SafeAgents
