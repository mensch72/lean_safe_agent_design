import SafeAgents.Models.Domains.Tick

/-!
# The SemiMarkov domain as a predicate

The domain on which the framework's results are stated (ruling 82): event game forms whose waits
have laws of any type, duration 0 included, with the goal and policy data of the Tick domain and
positive weights of the counted players (ruling 85 (b)) (`IsSemiMarkov`, `InSemiMarkovDomain`); the
time in the state is the named predicate `EventGameForm.Timed`; and the inclusions Round ⊂ Tick ⊂
SemiMarkov. The admissible pairs, with weak coverage, and the domain on the general layer
(`SemiMarkovAdm`, `semiMarkovDomain`) are in `SafeAgents/Power/Axioms/Domains.lean`.

Moved from `Trial/Power/SemiMarkovDomain.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with
names, statements, proofs and documentation comments unchanged. Specification:
`notes/semi-markov-domain.md`, Sections 2, 5, 8.1 and 11, with rulings 82 to 85.
-/

namespace SafeAgents

variable {S : GameSig} {Γ X K D : Type}

namespace EventGameForm

/-- **the clauses of the SemiMarkov domain on the form**: well-formed, with the start states
`start`, and no wait on the moves inside an event (the duration of an event is the law on its
waypoint move) -/
structure SemiMarkovForm [Semiring K] [PartialOrder K] [NoWait D] [WaitWF D]
    (G : EventGameForm S X K D) (start : X → Bool) : Prop where
  /-- the form is well-formed -/
  wf : G.WF
  /-- the start states -/
  starts : G.StartStates start
  /-- a move inside an event takes no time -/
  sub : ∀ m, G.IsMove m → G.wp m.e m.y = false → G.hold m = NoWait.noWait

/-- **the time in the state, with event times** (the specification, option (1b)): `t` is the
time at the states, with waits of the fixed durations `fixed` from source to landing at the
waypoint moves (`TimeInState`), and `τ` the time of the event at its pre-event states, fixed when
the event starts (`EventTimes`); at the finite family `fixed` is `WaitLaw.fixed` -/
structure Timed [Ring K] [PartialOrder K] (G : EventGameForm S X K D) (fixed : K → D)
    (t τ : X → K) : Prop where
  /-- the time is in the state -/
  time : G.TimeInState fixed t
  /-- the event times -/
  events : G.EventTimes t τ

/-- **time does not fall along a waypoint move** -/
theorem Timed.time_le [Ring K] [PartialOrder K] {G : EventGameForm S X K D} {fixed : K → D}
    {t τ : X → K} (h : G.Timed fixed t τ) {m : Move S X} (hm : G.IsMove m)
    (hw : G.wp m.e m.y = true) : t m.src ≤ t m.dst := by
  rw [h.events.land_time m hm hw]
  exact h.events.not_past m.src (m.e, m.y) hm.1

/-- **an integer time that counts events**: it rises by 1 at every move that ends an event and is
kept by the moves inside an event -/
structure UnitTime [Zero K] (G : EventGameForm S X K D) (t : X → ℤ) : Prop where
  /-- a move that ends an event raises the time by 1 -/
  wp_step : ∀ m, G.IsMove m → G.wp m.e m.y = true → t m.dst = t m.src + 1
  /-- a move inside an event keeps it -/
  sub_keep : ∀ m, G.IsMove m → G.wp m.e m.y = false → t m.dst = t m.src

end EventGameForm

/-- **a time horizon gives an integer time that counts events**: minus the rounds that remain -/
theorem EventGameForm.HasHorizon.unitTime [Zero K] {G : EventGameForm S X K} {stage T : X → ℕ}
    (hT : G.HasHorizon stage T) : G.UnitTime fun x => -(T x : ℤ) where
  wp_step := fun m hm hw => by have := hT.step m hm hw; omega
  sub_keep := fun m hm hw => by simp [hT.inside m hm hw]

/-! ### The predicate -/

/-- **The SemiMarkov domain as a predicate** on a world model with laws of the type `D` and a
record of listed state-set goals: the record clauses of the Tick domain with positive weights of
the counted players (ruling 85 (b)), the start states `start`, and no wait on the moves inside an
event.  No time, no rule on the durations, no coverage clause: weak coverage, which reads the
robot's policy, is `WeakCoverage`; the time is `EventGameForm.Timed`. -/
structure IsSemiMarkov [Semiring K] [PartialOrder K] [NoWait D] [WaitWF D]
    (W : WorldModel S X K D) (H : HumanModel S (GoalSet Γ Γ X K) Γ X K) (r : S.M)
    (humans : List S.M) (start : X → Bool) : Prop where
  /-- the game form is well-formed -/
  gameWF : W.toEventGameForm.WF
  /-- the laws of the record (its joint policies are policies at the draws) and of its goal sets -/
  dataWF : H.WF W.toEventGameForm GoalSet.toGoalFamily ∧ ∀ h ∈ humans, (H.goals h).WF
  /-- the flat case: every goal has the volume 1 -/
  flat : H.Unweighted
  /-- **positive weights**: every counted player stands for a positive number of humans
  (rulings 58 and 85 (b)) -/
  posWeights : H.PosWeights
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
  /-- a move inside an event takes no time -/
  sub : ∀ m, W.IsMove m → W.wp m.e m.y = false → W.hold m = NoWait.noWait

/-- the clauses on the form -/
theorem IsSemiMarkov.form [Semiring K] [PartialOrder K] [NoWait D] [WaitWF D]
    {W : WorldModel S X K D} {H : HumanModel S (GoalSet Γ Γ X K) Γ X K} {r : S.M}
    {humans : List S.M} {start : X → Bool} (h : IsSemiMarkov W H r humans start) :
    W.toEventGameForm.SemiMarkovForm start :=
  ⟨h.gameWF, h.starts, h.sub⟩

/-- **membership of a model in the SemiMarkov domain**, without the robot's policy -/
def InSemiMarkovDomain [Semiring K] [PartialOrder K] [NoWait D] [WaitWF D]
    (W : WorldModel S X K D) (H : HumanModel S (GoalSet Γ Γ X K) Γ X K) : Prop :=
  ∃ r humans start, IsSemiMarkov W H r humans start

/-! ### Tick ⊂ SemiMarkov -/

section Tick

variable [Ring K] [PartialOrder K] {W : WorldModel S X K} {H : HumanModel S (GoalSet Γ Γ X K) Γ X K}
  {r : S.M} {humans : List S.M} {start : X → Bool} {t τ : X → ℤ}

/-- **a member of the Tick domain is a member of the SemiMarkov domain** (with `0 < 1`: unit
weights are positive) -/
theorem IsTick.toSemiMarkov [ZeroLEOneClass K] [NeZero (1 : K)]
    (h : IsTick W H r humans start t τ) : IsSemiMarkov W H r humans start where
  gameWF := h.gameWF
  dataWF := h.dataWF
  flat := h.flat
  posWeights := fun x i hi => by rw [h.unitWeights x i hi]; exact zero_lt_one
  robot := h.robot
  relevant_eq := h.relevant_eq
  listed := h.listed
  reach := h.reach
  starts := h.starts
  sub := h.sub

/-- **a member of the Tick domain is timed**, with its times cast into the scalars -/
theorem IsTick.timed (h : IsTick W H r humans start t τ) :
    W.toEventGameForm.Timed WaitLaw.fixed (fun x => (t x : K)) fun y => (τ y : K) :=
  ⟨h.time, h.events⟩

/-- **the Tick domain is the SemiMarkov domain with unit weights, the time in the state and
durations 0 or 1** -/
theorem isTick_iff_semiMarkov [ZeroLEOneClass K] [NeZero (1 : K)] :
    IsTick W H r humans start t τ ↔ IsSemiMarkov W H r humans start ∧ H.UnitWeights ∧
      W.toEventGameForm.Timed WaitLaw.fixed (fun x => (t x : K)) (fun y => (τ y : K)) ∧
      ∀ m, W.IsMove m → W.wp m.e m.y = true → t m.dst = t m.src ∨ t m.dst = t m.src + 1 := by
  constructor
  · intro h
    exact ⟨h.toSemiMarkov, h.unitWeights, h.timed, h.unit⟩
  · rintro ⟨hS, hu, ht, hd⟩
    exact ⟨hS.gameWF, hS.dataWF, hS.flat, hu, hS.robot, hS.relevant_eq, hS.listed, hS.reach,
      hS.starts, ht.time, hd, hS.sub, ht.events⟩

end Tick

/-! ### Round ⊂ SemiMarkov, for every member (ruling 84 (a)) -/

section Round

variable [Ring K] [PartialOrder K] {W : WorldModel S X K}
  {H : HumanModel S (GoalSet Γ Γ X K) Γ X K} {r : S.M} {humans : List S.M} {stage : X → ℕ}

/-- **every member of the Round domain is a member of the SemiMarkov domain**, with the start
states of stage 0; no horizon and no time are needed -/
theorem IsRound.toSemiMarkov [ZeroLEOneClass K] [NeZero (1 : K)]
    (h : IsRound W H r humans stage) : IsSemiMarkov W H r humans fun x => stage x == 0 where
  gameWF := h.gameWF
  dataWF := h.dataWF
  flat := h.flat
  posWeights := fun x i hi => by rw [h.unitWeights x i hi]; exact zero_lt_one
  robot := h.robot
  relevant_eq := h.relevant_eq
  listed := h.listed
  reach := h.reach
  starts := h.startStates
  sub := fun m hm hw => by simp [h.time m hm, hw]

/-- **the Round domain is the SemiMarkov domain with unit weights, coverage, the round clauses
and durations 1**, for every member, with no time in the state -/
theorem isRound_iff_semiMarkov [ZeroLEOneClass K] [NeZero (1 : K)] :
    IsRound W H r humans stage ↔
      IsSemiMarkov W H r humans (fun x => stage x == 0) ∧ H.UnitWeights ∧
        Coverage H humans (fun x => stage x == 0) ∧ RoundClauses W r humans stage ∧
        ∀ m, W.IsMove m → W.wp m.e m.y = true → W.hold m = WaitLaw.fixed 1 := by
  constructor
  · intro h
    exact ⟨h.toSemiMarkov, h.unitWeights, h.coverage', h.roundClauses,
      fun m hm hw => by simp [h.time m hm, hw]⟩
  · rintro ⟨hS, hu, hc, hr, hone⟩
    exact {
      gameWF := hS.gameWF
      dataWF := hS.dataWF
      flat := hS.flat
      unitWeights := hu
      robot := hS.robot
      relevant_eq := hS.relevant_eq
      listed := hS.listed
      draw_same := hr.draw_same
      stage_le := hr.stage_le
      owner_robot := hr.owner_robot
      owner_human := hr.owner_human
      owner_chance := hr.owner_chance
      wp_iff := hr.wp_iff
      stage_next := hr.stage_next
      observed := hr.observed
      hidden := hr.hidden
      reach := hS.reach
      coverage := fun i hi x hx => hc i hi x (by simp [hx])
      time := fun m hm => by
        by_cases hw : W.wp m.e m.y = true
        · simp only [hw, ↓reduceIte]
          exact hone m hm hw
        · have hw' : W.wp m.e m.y = false := by simpa using hw
          simp only [hw', Bool.false_eq_true, ↓reduceIte]
          exact hS.sub m hm hw' }

end Round

/-! ### Round ⊂ Tick, for the members with a time function (ruling 84 (b)) -/

/-- **a member of the Round domain with an integer time that counts its rounds is a member of the
Tick domain**, with the event time one unit later; in place of the horizon of `IsRound.toTick`
(`HasHorizon.unitTime`), any such time.  Example (S1) has none
(`SemiMarkovExample.Ungraded.no_time`); its copy by round count has one
(`Trial/Power/RoundCopy.lean`). -/
theorem IsRound.toTick' [Ring K] [PartialOrder K] [IsOrderedRing K] {W : WorldModel S X K}
    {H : HumanModel S (GoalSet Γ Γ X K) Γ X K} {r : S.M} {humans : List S.M} {stage : X → ℕ}
    {t : X → ℤ} (h : IsRound W H r humans stage) (ht : W.toEventGameForm.UnitTime t) :
    IsTick W H r humans (fun x => stage x == 0) t fun y => t y + 1 where
  gameWF := h.gameWF
  dataWF := h.dataWF
  flat := h.flat
  unitWeights := h.unitWeights
  robot := h.robot
  relevant_eq := h.relevant_eq
  listed := h.listed
  reach := h.reach
  starts := h.startStates
  time := fun m hm => by
    refine ⟨fun hw => ?_, fun hw => by simp [ht.sub_keep m hm hw]⟩
    rw [h.time m hm]
    simp only [hw, ↓reduceIte, ht.wp_step m hm hw, Int.cast_add, Int.cast_one,
      add_sub_cancel_left]
  unit := fun m hm hw => Or.inr (ht.wp_step m hm hw)
  sub := fun m hm hw => by simp [h.time m hm, hw]
  events := by
    refine ⟨fun m hm hw => ?_, fun m hm hw p hp => ?_, fun x p hp => ?_⟩
    · have hy : m.y = m.src := h.draw_same m.src (m.e, m.y) hm.1
      simp only [hy, ht.wp_step m hm hw, Int.cast_add, Int.cast_one]
    · have hy : m.y = m.src := h.draw_same m.src (m.e, m.y) hm.1
      have hp' : p.2 = m.dst := h.draw_same m.dst p hp
      simp only [hp', hy, ht.sub_keep m hm hw]
    · have hp' : p.2 = x := h.draw_same x p hp
      simp only [hp', Int.cast_add, Int.cast_one]
      exact le_add_of_nonneg_right zero_le_one

/-! ### Adding a goal, and the paper's sums -/

section AddGoal

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [NoWait D] [WaitWF D]
  {W : WorldModel S X K D} {H : HumanModel S (GoalSet Γ Γ X K) Γ X K} {r : S.M}
  {humans : List S.M} {start : X → Bool}

/-- **adding a reach goal keeps the clauses of the SemiMarkov domain**: the new goal has the
volume 1, and the believed joint policy for it is a policy on the believed players -/
theorem IsSemiMarkov.addGoal (hM : IsSemiMarkov W H r humans start) (h : S.M) (tg : X → Bool)
    {σ : InfoPolicy S K} (hσ : σ.IsPolicyOn W.toEventGameForm H.believed) :
    IsSemiMarkov W (H.addGoal h (Meaning.reach tg) 1 σ) r humans start where
  gameWF := hM.gameWF
  dataWF := ⟨HumanModel.addGoal_wf hM.dataWF.1 h _ 1 hσ, fun i hi =>
    GoalSet.addGoal_wf (hM.dataWF.2 i hi) fun _ => zero_lt_one⟩
  flat := by
    intro x i hi g hg
    cases g with
    | none => rfl
    | some g => exact hM.flat x i hi g hg
  posWeights := hM.posWeights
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
  sub := hM.sub

end AddGoal

end SafeAgents
