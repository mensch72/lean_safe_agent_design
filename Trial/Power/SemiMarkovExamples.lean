import SafeAgents.Power.Axioms.Common
import SafeAgents.Power.Axioms.Domains
import SafeAgents.Power.Axioms.Objects
import Trial.Parallel.Relations

/-!
# Trial: examples of the SemiMarkov domain (plan tasks 2.20 and 2.1 (b))

The specification is `notes/semi-markov-domain.md`, Sections 2.2, 6.4, 8.5 and 11.

* `Ungraded`, example (S1): a member of the Round domain without a time function.  The robot
  and one human, singleton menus, the round states a, b and c, c terminal; from a chance lands at
  b or c with 1/2 each, from b at c; the reach goal of all states.  Proved: `isRound` (by the
  clauses of `IsRound`, not through `RoundModel`, whose map into the Round domain is a statement
  without proof), `no_time` (no `t : X → ℚ` with the time in the state: the rounds from a give
  t c − t a = 1 and t c − t a = 2), `not_isTick` (no witnesses of the Tick domain), and
  `isSemiMarkov`.  Its copy by round count is in the Tick domain (`Trial/Power/RoundCopy.lean`).
* `Clock`: a member of the SemiMarkov domain whose one event waits for an exponential clock.
  Proved: `isSemiMarkov`, `not_timed` (a clock is not a fixed piece, so no time is in the state).
* `SplitRound`, (S7): the two plays of a round and the split of its wait at age 1/2, over ℚ with
  γ = 1/4 and the factor table χ(1/2) = 1/2, χ(1) = 1/4; the inner sums of the per-event reading
  before and after the split, evaluated by the kernel.
-/

namespace SafeAgents

namespace SemiMarkovExample

/-! ### (S1): a member of the Round domain without a time function -/

namespace Ungraded

/-- the movers: the robot, the human and chance.

It has no parameters; the result is a type with three movers. -/
inductive Mv : Type
  /-- the robot, the modeller's own mover -/
  | robot
  /-- the one human -/
  | human
  /-- chance, which draws the landing of a round -/
  | chance
  deriving DecidableEq, Repr

/-- the states at which a round starts.

It has no parameters; the result is a type with three states. -/
inductive Base : Type
  /-- the start state `a` -/
  | a
  /-- the start state `b` -/
  | b
  /-- the start state `c`, terminal -/
  | c
  deriving DecidableEq, Repr

/-- the states: those at which a round starts, those after the robot's sub-move (`a1`, `b1`) and
those after the human's (`a2`, `b2`).

It has no parameters; the result is a type with seven states. -/
inductive St : Type
  /-- the start of a round at `a` -/
  | a
  /-- the start of a round at `b` -/
  | b
  /-- the terminal state `c` -/
  | c
  /-- after the robot's sub-move in the round from `a` -/
  | a1
  /-- after the robot's sub-move in the round from `b` -/
  | b1
  /-- after the human's sub-move in the round from `a` -/
  | a2
  /-- after the human's sub-move in the round from `b` -/
  | b2
  deriving DecidableEq, Repr

/-- the enumeration of the seven states, for the Boolean checkers.  It has no parameters; the
result is an instance of `Enum St`. -/
instance : Enum St :=
  ⟨[.a, .b, .c, .a1, .b1, .a2, .b2], fun x => by cases x <;> decide, by decide⟩

/-- the state at which the round of a state started.
The result is a function from the states to `Base`. -/
def base : St → Base
  | .a | .a1 | .a2 => .a
  | .b | .b1 | .b2 => .b
  | .c => .c

/-- the stage within the round.
The result is a function from the states to ℕ (0 at the start of a round). -/
def stage : St → ℕ
  | .a | .b | .c => 0
  | .a1 | .b1 => 1
  | .a2 | .b2 => 2

/-- the mover of the draw at a state.
The result is a function from the states to the movers. -/
def ev : St → Mv
  | .a | .b => .robot
  | .a1 | .b1 => .human
  | _ => .chance

/-- the landings from a pre-event state.
The result is a function from the pre-event states to the lists of their landing states. -/
def next : St → List St
  | .a => [.a1]
  | .b => [.b1]
  | .a1 => [.a2]
  | .b1 => [.b2]
  | .a2 => [.b, .c]
  | .b2 => [.c]
  | .c => []

/-- the signature: everyone observes the state at which the round started.

It has no parameters; the result is a signature with the movers and event types `Mv`, the
information states `Base` and the one action `()`. -/
@[reducible] def sig : GameSig where
  M := Mv
  E := Mv
  B := Base
  A := Unit
  kind := fun
    | .chance => Kind.chance
    | _ => Kind.player
  owner := id
  menu := fun _ _ => [()]

/-- the form: the robot, then the human, then chance; chance lands from a at b or c with 1/2
each, from b at c; the landing of chance waits one unit, the sub-moves none.

It has no parameters; the result is a world model on the states `St` over ℚ, with the importance
Ψ the point mass at `a`. -/
def W : WorldModel sig St ℚ where
  info := fun _ x => base x
  pre := fun x => match x with
    | .c => FinDist.zero
    | x => FinDist.pure ((ev x : sig.E), x)
  land := fun _ y _ => match y with
    | .a2 => ⟨[(.b, 1 / 2), (.c, 1 / 2)]⟩
    | y => ⟨(next y).map fun x => (x, 1)⟩
  hold := fun m => if m.e = Mv.chance then WaitLaw.fixed 1 else WaitLaw.none
  wp := fun e _ => decide (e = Mv.chance)
  rank := fun
    | .c => 0
    | .b2 => 1
    | .b1 => 2
    | .b => 3
    | .a2 => 4
    | .a1 => 5
    | .a => 6
  importance := FinDist.pure .a

/-- the record: the robot is the modeller's own mover; the human, of weight 1, has the reach
goal of all states and plays its one action.

It has no parameters; the result is a record over the signature `sig`, with the one goal label
`()`. -/
def H : HumanModel sig (GoalSet Unit Unit St ℚ) Unit St ℚ where
  own := fun i => decide (i = Mv.robot)
  relevant := fun _ => [Mv.human]
  goals := fun _ => GoalSet.listed [()] (fun _ _ => true) fun _ => 1
  cond := fun _ _ _ _ => FinDist.pure ()
  joint := fun _ _ => FinDist.pure ()
  weight := fun _ => 1

/-- **a charged draw**: every draw `p` charged at `x` is the draw `(ev x, x)` of the mover of `x` at
`x` itself, and `x` is not the terminal state `c`.

* `x`: the state
* `p`: the draw, a pair of an event type and a pre-event state
* `h`: `p` is charged at `x` (`(W.pre x).Charges p`)

The result is `p = (ev x, x) ∧ x ≠ .c`. -/
theorem charges_pre {x : St} {p : sig.E × St} (h : (W.pre x).Charges p) :
    p = (ev x, x) ∧ x ≠ .c := by
  cases x <;> first
    | exact ⟨FinDist.Charges.of_pure h, by decide⟩
    | (obtain ⟨w, hw, -⟩ := h; simp [W, FinDist.zero] at hw)

/-- **a charged landing** lies in the list `next y`.

* `e`: the event type
* `y`: the pre-event state
* `a`: the action
* `x`: the landing state
* `h`: `x` is charged by the landing law at `(e, y, a)`

The result is `x ∈ next y`. -/
theorem charges_land {e : sig.E} {y : St} {a : Unit} {x : St} (h : (W.land e y a).Charges x) :
    x ∈ next y := by
  obtain ⟨w, hw, -⟩ := h
  cases y <;> simp [W, next] at hw ⊢ <;> tauto

/-- **the moves of (S1)**: a move starts at its own pre-event state, its event type is the mover of
its source, its source is not `c`, and it lands in `next` of its source.

* `m`: the move
* `hm`: `m` is a move of `W` (`W.IsMove m`)

The result is that conjunction. -/
theorem isMove_iff {m : Move sig St} (hm : W.IsMove m) :
    m.y = m.src ∧ m.e = ev m.src ∧ m.src ≠ .c ∧ m.dst ∈ next m.src := by
  obtain ⟨h1, -, h3⟩ := hm
  obtain ⟨hp, hc⟩ := charges_pre h1
  simp only [Prod.mk.injEq] at hp
  obtain ⟨he, hy⟩ := hp
  exact ⟨hy, he, hc, hy ▸ charges_land h3⟩

/-- **the form of (S1) is well formed** (`EventGameForm.WF`), checked by the Boolean checker
`wfB`.  It has no parameters; the result is that proposition. -/
theorem gameWF : W.toEventGameForm.WF := W.toEventGameForm.wfB_iff.1 (by decide +kernel)

/-- **the record of (S1) is well formed**: the laws of the record at the form (`HumanModel.WF`),
and the laws of the goal set of the one human (`GoalSet.WF`).  It has no parameters; the result
is that conjunction. -/
theorem dataWF : H.WF W.toEventGameForm GoalSet.toGoalFamily ∧
    ∀ h ∈ [Mv.human], (H.goals h).WF := by
  refine ⟨⟨fun i hi => ?_, fun _ => by simp [H], fun x h hh => ?_, ⟨fun _ _ _ _ _ => ?_,
    fun _ _ _ _ _ => FinDist.isProb_pure _⟩, fun _ _ _ _ _ _ _ => ⟨fun _ _ _ _ _ => ?_,
    fun _ _ _ _ _ => FinDist.isProb_pure _⟩⟩, fun _ _ => ⟨fun _ _ => zero_lt_one,
    fun _ _ _ _ => rfl, fun _ _ _ h => ?_⟩⟩
  · cases i <;> simp_all [H]
  · cases h <;> simp_all [H, HumanModel.believed, believed]
  · exact List.mem_singleton.2 rfl
  · exact List.mem_singleton.2 rfl
  · simp [H, GoalSet.listed] at h

/-- **(S1) is a member of the Round domain**, with the robot, the one human and the stages.

It has no parameters; the result is `IsRound W H Mv.robot [Mv.human] stage`. -/
theorem isRound : IsRound W H Mv.robot [Mv.human] stage where
  gameWF := gameWF
  dataWF := dataWF
  flat := fun x h hh g hg => rfl
  unitWeights := fun _ _ _ => rfl
  robot := fun i => by cases i <;> simp [H]
  relevant_eq := fun _ => rfl
  listed := fun _ _ => ⟨[()], fun _ _ => true, fun _ => 1, rfl⟩
  draw_same := fun x p hp => by rw [(charges_pre hp).1]
  stage_le := fun x _ _ => by cases x <;> decide
  owner_robot := fun x p hp h0 => by
    obtain ⟨rfl, hc⟩ := charges_pre hp
    cases x <;> simp_all [stage, ev]
  owner_human := fun x p hp k hk hl => by
    obtain ⟨rfl, hc⟩ := charges_pre hp
    simp only [List.length_singleton, Nat.lt_one_iff] at hl
    subst hl
    cases x <;> simp_all [stage, ev]
  owner_chance := fun x p hp h2 => by
    obtain ⟨rfl, hc⟩ := charges_pre hp
    cases x <;> simp_all [stage, ev]
  wp_iff := fun x p hp => by
    obtain ⟨rfl, hc⟩ := charges_pre hp
    cases x <;> simp_all [W, stage, ev]
  stage_next := fun m hm => by
    obtain ⟨-, -, hc, hd⟩ := isMove_iff hm
    cases hs : m.src <;> rw [hs] at hd hc <;> simp [next] at hd hc <;>
      (try rcases hd with hd | hd) <;> simp [hd, stage]
  observed := fun i x x' h h' hi => by
    cases x <;> cases x' <;> simp_all [W, stage, base]
  hidden := fun i m hm hw _ => by
    obtain ⟨hy, he, hc, hd⟩ := isMove_iff hm
    simp only [W, he, hy] at hw ⊢
    cases hs : m.src <;> rw [hs] at hd hw <;> simp [next, ev] at hd hw <;> simp [hd, base]
  reach := fun _ _ g _ => ⟨fun _ => true, rfl⟩
  coverage := fun _ _ _ _ => ⟨(), List.mem_singleton_self _, fun _ => true, rfl, rfl⟩
  time := fun m _ => by simp [W]

/-- **(S1) has no time function**: no `t` with the time in the state, since the two plays from
a reach c after one round and after two.

It has no parameters; the result is that no `t : St → ℚ` is a time in the state with the fixed
waits (`TimeInState WaitLaw.fixed t`). -/
theorem no_time : ¬ ∃ t : St → ℚ, W.toEventGameForm.TimeInState WaitLaw.fixed t := by
  rintro ⟨t, ht⟩
  have hmv : ∀ (src y dst : St) (e : sig.E), (W.pre src).Charges (e, y) →
      (W.land e y ()).Charges dst → W.IsMove ⟨src, e, y, (), dst⟩ :=
    fun _ _ _ _ h1 h2 => ⟨h1, by simp [EventGameForm.menuAt], h2⟩
  have hp : ∀ x : St, x ≠ .c → (W.pre x).Charges ((ev x : sig.E), x) := by
    intro x hx
    cases x <;> first | exact FinDist.charges_pure _ | exact absurd rfl hx
  have hl : ∀ (e : sig.E) (y x : St), x ∈ next y → y ≠ .a2 → (W.land e y ()).Charges x := by
    intro e y x hx hy
    refine ⟨1, ?_, one_ne_zero⟩
    cases y <;> simp_all [W, next]
  have hl2 : ∀ x ∈ [St.b, St.c], (W.land (Mv.chance : sig.E) .a2 ()).Charges x := by
    intro x hx
    refine ⟨1 / 2, ?_, by norm_num⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [W]
  -- the sub-moves keep the time
  have k1 := (ht _ (hmv .a .a .a1 .robot (hp .a (by decide)) (hl _ _ _ (by simp [next])
    (by decide)))).2 rfl
  have k2 := (ht _ (hmv .a1 .a1 .a2 .human (hp .a1 (by decide)) (hl _ _ _ (by simp [next])
    (by decide)))).2 rfl
  have k3 := (ht _ (hmv .b .b .b1 .robot (hp .b (by decide)) (hl _ _ _ (by simp [next])
    (by decide)))).2 rfl
  have k4 := (ht _ (hmv .b1 .b1 .b2 .human (hp .b1 (by decide)) (hl _ _ _ (by simp [next])
    (by decide)))).2 rfl
  -- the landings of chance wait one unit
  have w1 := (ht _ (hmv .a2 .a2 .b .chance (hp .a2 (by decide)) (hl2 _ (by simp)))).1 rfl
  have w2 := (ht _ (hmv .a2 .a2 .c .chance (hp .a2 (by decide)) (hl2 _ (by simp)))).1 rfl
  have w3 := (ht _ (hmv .b2 .b2 .c .chance (hp .b2 (by decide)) (hl _ _ _ (by simp [next])
    (by decide)))).1 rfl
  simp only [W, ↓reduceIte] at w1 w2 w3
  have e1 := WaitLaw.fixed_inj w1
  have e2 := WaitLaw.fixed_inj w2
  have e3 := WaitLaw.fixed_inj w3
  simp only at k1 k2 k3 k4
  linarith

/-- **(S1) is in the Tick domain with no witnesses**: an integer time in the state would be a time
function.

* `start`: the start states, as an indicator
* `t`: the integer time at each state
* `τ`: the integer event time at each pre-event state

The result is `¬ IsTick W H Mv.robot [Mv.human] start t τ`. -/
theorem not_isTick {start : St → Bool} {t τ : St → ℤ} :
    ¬ IsTick W H Mv.robot [Mv.human] start t τ := fun h =>
  no_time ⟨fun x => (t x : ℚ), h.time⟩

/-- (S1) has no horizon either.

* `T`: the candidate horizon, a natural number at each state

The result is `¬ W.toEventGameForm.HasHorizon stage T`. -/
theorem no_horizon {T : St → ℕ} : ¬ W.toEventGameForm.HasHorizon stage T := fun hT =>
  not_isTick (isRound.toTick hT)

/-- **(S1) is a member of the SemiMarkov domain**.

It has no parameters; the result is `IsSemiMarkov W H Mv.robot [Mv.human]` with the start states
of stage 0. -/
theorem isSemiMarkov : IsSemiMarkov W H Mv.robot [Mv.human] fun x => stage x == 0 :=
  isRound.toSemiMarkov

end Ungraded

/-! ### A member with an exponential clock -/

namespace Clock

/-- the states: the start `s` and the end `t`.

It has no parameters; the result is a type with two states. -/
inductive St : Type
  /-- the start state -/
  | s
  /-- the end state, terminal -/
  | t
  deriving DecidableEq, Repr

/-- the enumeration of the two states, for the Boolean checkers.  It has no parameters; the
result is an instance of `Enum St`. -/
instance : Enum St := ⟨[.s, .t], fun x => by cases x <;> decide, by decide⟩

/-- the signature of (S1), with the states as information.

It has no parameters; the result is a signature with the movers `Ungraded.Mv` and the information
states `St`. -/
@[reducible] def sig : GameSig where
  M := Ungraded.Mv
  E := Ungraded.Mv
  B := St
  A := Unit
  kind := fun
    | .chance => Kind.chance
    | _ => Kind.player
  owner := id
  menu := fun _ _ => [()]

/-- the form: one event of chance from `s` to `t`, which waits for a clock of rate 1.

It has no parameters; the result is a world model on the states `St` over ℚ, with the importance
Ψ the point mass at `s`. -/
def W : WorldModel sig St ℚ where
  info := fun _ x => x
  pre := fun
    | .s => FinDist.pure ((Ungraded.Mv.chance : sig.E), St.s)
    | .t => FinDist.zero
  land := fun _ _ _ => FinDist.pure .t
  hold := fun _ => FinDist.pure [WaitPiece.clock 1]
  wp := fun _ _ => true
  rank := fun
    | .s => 1
    | .t => 0
  importance := FinDist.pure .s

/-- the record: the robot is the modeller's own mover, and nobody counts.

It has no parameters; the result is a record over `sig` with no counted human. -/
def H : HumanModel sig (GoalSet Unit Unit St ℚ) Unit St ℚ where
  own := fun i => decide (i = Ungraded.Mv.robot)
  relevant := fun _ => []
  goals := fun _ => GoalSet.listed [] (fun _ _ => true) fun _ => 1
  cond := fun _ _ _ _ => FinDist.pure ()
  joint := fun _ _ => FinDist.pure ()
  weight := fun _ => 1

/-- **the form with the clock is well formed** (`EventGameForm.WF`), checked by `wfB`.  It has no
parameters; the result is that proposition. -/
theorem gameWF : W.toEventGameForm.WF := W.toEventGameForm.wfB_iff.1 (by decide +kernel)

/-- **a member of the SemiMarkov domain whose event waits for a clock**.

It has no parameters; the result is `IsSemiMarkov W H Ungraded.Mv.robot []` with every state a
start state. -/
theorem isSemiMarkov : IsSemiMarkov W H Ungraded.Mv.robot [] fun _ => true where
  gameWF := gameWF
  dataWF := ⟨⟨fun i hi => by cases i <;> simp_all [H], fun _ => List.nodup_nil,
    fun _ _ h => absurd h List.not_mem_nil, ⟨fun _ _ _ _ _ => List.mem_singleton.2 rfl,
      fun _ _ _ _ _ => FinDist.isProb_pure _⟩, fun _ _ h => absurd h List.not_mem_nil⟩,
    fun _ h => absurd h List.not_mem_nil⟩
  flat := fun _ _ h => absurd h List.not_mem_nil
  posWeights := fun _ _ h => absurd h List.not_mem_nil
  robot := fun i => by cases i <;> simp [H]
  relevant_eq := fun _ => rfl
  listed := fun _ h => absurd h List.not_mem_nil
  reach := fun _ h => absurd h List.not_mem_nil
  starts := ⟨fun _ _ _ => rfl, fun _ _ h => absurd h (by simp [W])⟩
  sub := fun _ _ h => absurd h (by simp [W])

/-- **no time is in the state**: the wait of the one event is a clock, not a fixed piece.

It has no parameters; the result is that no pair `t`, `τ` makes the form timed with the fixed
waits (`Timed WaitLaw.fixed t τ`). -/
theorem not_timed : ¬ ∃ t τ : St → ℚ, W.toEventGameForm.Timed WaitLaw.fixed t τ := by
  rintro ⟨t, τ, h⟩
  have hm : W.IsMove ⟨.s, Ungraded.Mv.chance, .s, (), .t⟩ :=
    ⟨FinDist.charges_pure _, List.mem_singleton.2 rfl, FinDist.charges_pure _⟩
  have := (h.time _ hm).1 rfl
  simp [W, WaitLaw.fixed, FinDist.pure] at this

end Clock

/-! ### (S7): the split of a round and the per-event reading -/

namespace SplitRound

/-- the factor of a duration, γ^d with γ = 1/4, for the durations of the example.

It has no parameters; the result is a function `ℚ → ℚ`, the factor of each duration (0 outside
the durations 0, 1/2 and 1). -/
def χ : ℚ → ℚ := fun d => if d = 0 then 1 else if d = 1 / 2 then 1 / 2 else if d = 1 then 1 / 4
  else 0

/-- the weight [d] = (1 − γ^d)/(1 − γ) of an event of duration `d`.

* `d`: the duration of the event

The result is the weight `[d]`, a rational number. -/
def len (d : ℚ) : ℚ := (1 - χ d) / (1 - χ 1)

/-- 2^(−P) at a state with the capability `c` of the goal G₁ (ζ = 2, the other parameters 1).

* `c`: the capability of the goal G₁ at the state

The result is `1 / (1 + c²)`, a rational number. -/
def expNegP (c : ℚ) : ℚ := 1 / (1 + c ^ 2)

/-- the inner sum of the per-event reading: the start states of a play as triples of the
capability, the time and the duration of the event (the terminal state with the duration 1).
In a formula: `∑ χ(t) [d] 2^(−P(c))` over the triples `(c, t, d)`.

* `xs`: the start states of the play, each as the triple of the capability `c`, the time `t` and the
  duration `d` of its event

The result is the inner sum, a rational number. -/
def evSum (xs : List (ℚ × ℚ × ℚ)) : ℚ := (xs.map fun p => χ p.2.1 * len p.2.2 * expNegP p.1).sum

/-- play 1 (s to y surely in one round): (4), the per-event reading, and the round split at age
1/2, where the capability of G₁ is χ(1/2) times the reach probability 1 -/
example : evSum [(χ 1 * 1, 0, 1), (1, 1, 1)] = 145 / 136 ∧
    evSum [(χ 1 * 1, 0, 1 / 2), (χ (1 / 2) * 1, 1 / 2, 1 / 2), (1, 1, 1)] = 693 / 680 := by
  decide +kernel

/-- play 2 (s to y or n with 1/2 each, the play to n): the same, with the reach probability 1/2 -/
example : evSum [(χ 1 * (1 / 2), 0, 1), (0, 1, 1)] = 321 / 260 ∧
    evSum [(χ 1 * (1 / 2), 0, 1 / 2), (χ (1 / 2) * (1 / 2), 1 / 2, 1 / 2), (0, 1, 1)]
      = 5393 / 4420 := by
  decide +kernel

/-- the ratios differ between the plays: the split changes the per-event reading by no common
factor -/
example : (693 / 680 : ℚ) / (145 / 136) ≠ (5393 / 4420) / (321 / 260) := by decide +kernel

end SplitRound

end SemiMarkovExample

end SafeAgents
