import SafeAgents.Models.Domains.Parallel.Clocks
import SafeAgents.Models.Domains.Parallel.Relations

/-!
# The Tick domain as a predicate

The event game forms with the world time in the state whose waits are fixed durations 0 or 1, with
the goal and policy data of the Round domain (`IsTick`, `InTickDomain`); coverage, goal persistence
(a named predicate on models, ruling 59 (b)), the clauses of the Round domain, and the inclusion of
the Round domain (`IsRound.toTick`, `isRound_iff_tick`). Weak coverage, which reads the capability,
and the admissible pairs (`TickAdm`) are in `SafeAgents/Power/Axioms/Domains.lean`. The name of the
domain is that of ruling 83.

Moved from `Trial/Power/TickDomain.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with names,
statements, proofs and documentation comments unchanged. Specification: `notes/tick-domain.md`,
Sections 1.1, 2 and 3.7, with rulings 56, 59 and 62.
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

end Positivity

end EventGameForm

end SafeAgents
