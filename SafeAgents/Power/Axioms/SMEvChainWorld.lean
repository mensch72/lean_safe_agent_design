import SafeAgents.Power.Axioms.SMGadgets

/-!
# A chain of events with a stop at every link, on the SemiMarkov domain

The world of the realisation per event (step Y9 of `notes/phase-a-g-semimarkov.md`, Section 6): a
play along a chain of start states `x 0, x 1, …, x n` with prescribed durations `d k` of the
events between them, and at each `x k` a capability of the counted human that the play does not
touch.

* At `x k` with `k < n` the robot owns an event of the duration `d k` (a waypoint); the action
  `true` continues the chain to `x (k + 1)`, the action `false` stops at `u k`, from which an event
  of the duration `D k` ends at the goal state `g k`.
* At `x n` the robot owns an event that is no waypoint; the action `true` ends the play at the
  terminal state `z`, the action `false` goes to `w`, from which the event ends at `g n` after the
  duration `D n`.
* The robot's profile plays `false` everywhere: the laws of the histories stop at once, so from
  `x k` the goal state `g k` is reached surely after `d k + D k` (`k < n`) or `D n` (`k = n`), and
  no other goal state is reached.  The play that continues the chain uses moves of the form that
  the profile does not charge.
* The counted human has the goals `(k, i)`, `k ≤ n`, `i < N`, the goal `(k, i)` being the state
  `g k`.

This file gives the world model, the record and the timed situation (`SMEvChain.sit`), with the
clauses of the SemiMarkov domain (`SMEvChain.isSemiMarkov`) and the times (`SMEvChain.timed`).
-/

namespace SafeAgents

namespace SMEvChain

open SMGadget

/-! ### The states, the events and the signature -/

/-- **The states of the chain**.

The result is the type of the states; its constructors are below. -/
inductive St : Type
  /-- the state `x k` of the chain

  * `k`: the index -/
  | x (k : ℕ)
  /-- the state after the robot stops at `x k`

  * `k`: the index -/
  | u (k : ℕ)
  /-- the goal state of the link `k`

  * `k`: the index -/
  | g (k : ℕ)
  /-- the state inside the last event, on the way to `g n` -/
  | w
  /-- the end of the play after `x n` -/
  | z
  deriving DecidableEq

/-- **The event types of the chain**.

The result is the type of the event types; its constructors are below. -/
inductive Ev : Type
  /-- the robot's event at `x k`, `k < n`, a waypoint -/
  | step
  /-- the robot's event at `x n`, not a waypoint -/
  | last
  /-- the chance event at `u k` and at `w`, a waypoint -/
  | wait
  deriving DecidableEq

/-- **the waypoint flag of an event type**: every event type but `last`.

* `e`: the event type

The result is the flag. -/
def wpE : Ev → Bool
  | .last => false
  | _ => true

/-- **The signature of the chain**: the movers `Mv` of the gadgets, the event types `Ev`, one
belief and the actions `Bool`; the robot owns `step` and `last` with the menu `[true, false]`,
chance owns `wait` with the menu `[false]`.

It has no parameters; the result is the signature. -/
@[reducible] def sig : GameSig where
  M := Mv
  E := Ev
  B := Unit
  A := Bool
  kind := fun
    | .chance => Kind.chance
    | _ => Kind.player
  owner := fun
    | .wait => Mv.chance
    | _ => Mv.robot
  menu := fun e _ => match e with
    | .wait => [false]
    | _ => [true, false]

/-! ### The specification and the times -/

/-- **the specification of a chain**: its length, the durations of the links and the delays
before the goal states.

It has no parameters; the result is the type of the specifications; its fields are below. -/
structure Spec where
  /-- the index of the last state of the chain -/
  n : ℕ
  /-- the duration of the link from `x k` to `x (k + 1)` -/
  d : ℕ → ℝ
  /-- the delay from the stop at the link `k` to the goal state `g k` -/
  D : ℕ → ℝ

/-- **the laws of a specification**: durations and delays that are not negative.

* `s`: the specification

The result is that proposition. -/
def Spec.WF (s : Spec) : Prop := (∀ k, 0 ≤ s.d k) ∧ ∀ k, 0 ≤ s.D k

/-- **the time of `x k`**: the sum of the durations of the links before it.

* `s`: the specification
* `k`: the index

The result is `∑_{i < k} d i`. -/
def Spec.T (s : Spec) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, s.d i

/-- **The time of the next link**: `T (k + 1) = T k + d k`.

* `s`: the specification
* `k`: the index

The result is that equation. -/
theorem Spec.T_succ (s : Spec) (k : ℕ) : s.T (k + 1) = s.T k + s.d k :=
  Finset.sum_range_succ _ _

/-- **The times are not negative**, for a specification that meets its laws.

* `s`: the specification (implicit)
* `hs`: the laws of `s`
* `k`: the index

The result is `0 ≤ T k`. -/
theorem Spec.T_nonneg {s : Spec} (hs : s.WF) (k : ℕ) : 0 ≤ s.T k :=
  Finset.sum_nonneg fun i _ => hs.1 i

/-- **the time at the states**: `T k` at `x k`, `T (k + 1)` at `u k`, the time of the stop plus
`D k` at `g k`, and `T n` at `w` and `z`.

* `s`: the specification
* `y`: the state

The result is the time at `y`. -/
def Spec.time (s : Spec) : St → ℝ
  | .x k => s.T k
  | .u k => s.T (k + 1)
  | .g k => s.T (if k < s.n then k + 1 else k) + s.D k
  | .w => s.T s.n
  | .z => s.T s.n

/-- **the event times at the pre-event states**: the end of the link at `x k` (`k < n`), the time
of `g n` at `x n` and `w`, the time of `g k` at `u k`.

* `s`: the specification
* `y`: the pre-event state

The result is the event time at `y`. -/
def Spec.etime (s : Spec) : St → ℝ
  | .x k => if k < s.n then s.T (k + 1) else s.T k + s.D k
  | .u k => s.T (k + 1) + s.D k
  | .g k => s.T (if k < s.n then k + 1 else k) + s.D k
  | .w => s.T s.n + s.D s.n
  | .z => s.T s.n

/-! ### The world model, the record and the situation -/

/-- **The world model of the chain**: the draws, landings, waits and ranks of the module
docstring.

* `s`: the specification

The result is the world model over ℝ. -/
noncomputable def world (s : Spec) : WorldModel sig St ℝ where
  info := fun _ _ => ()
  pre := fun
    | .x k => if k < s.n then FinDist.pure (Ev.step, St.x k)
        else if k = s.n then FinDist.pure (Ev.last, St.x k) else FinDist.zero
    | .u k => if k < s.n then FinDist.pure (Ev.wait, St.u k) else FinDist.zero
    | .w => FinDist.pure (Ev.wait, St.w)
    | _ => FinDist.zero
  land := fun e y a => match e, y, a with
    | .step, .x k, true => FinDist.pure (St.x (k + 1))
    | .step, .x k, false => FinDist.pure (St.u k)
    | .last, .x _, true => FinDist.pure St.z
    | .last, .x _, false => FinDist.pure St.w
    | .wait, .u k, _ => FinDist.pure (St.g k)
    | .wait, .w, _ => FinDist.pure (St.g s.n)
    | _, _, _ => FinDist.zero
  hold := fun m => if wpE m.e then WaitLaw.fixed (s.time m.dst - s.time m.src) else WaitLaw.none
  wp := fun e _ => wpE e
  rank := fun
    | .x k => s.n - k + 3
    | .u _ => 1
    | .w => 1
    | _ => 0
  importance := FinDist.zero

/-- **the start states**: `x k` and `g k` for `k ≤ n`, `u k` for `k < n`.

* `n`: the index of the last state of the chain
* `y`: the state

The result is whether `y` is a start state. -/
def chainStart (n : ℕ) : St → Bool
  | .x k => decide (k ≤ n)
  | .u k => decide (k < n)
  | .g k => decide (k ≤ n)
  | .w => false
  | .z => false

/-- **the goals of the counted human**: the pairs `(k, i)` with `k ≤ n` and `i < N`.

* `n`: the index of the last state of the chain
* `N`: the number of goals of each link

The result is the list of the goals. -/
def goalList (n N : ℕ) : List (ℕ × Fin N) := List.range (n + 1) ×ˢ List.finRange N

/-- **the target of a goal**: the goal `(k, i)` is the state `g k`.

* `N`: the number of goals of each link (implicit)
* `gl`: the goal
* `y`: the state

The result is whether `y` is `g k`. -/
def tgt {N : ℕ} (gl : ℕ × Fin N) (y : St) : Bool := decide (y = St.g gl.1)

/-- **The record of the humans**: the robot is `robot`, the relevant human `human`; every mover
has the goals `goalList n N` with the targets `tgt` and the volume 1; no believed behaviour is
charged (no player but the robot owns an event); every weight is 1.

* `n`: the index of the last state of the chain
* `N`: the number of goals of each link

The result is the record over ℝ. -/
noncomputable def record (n N : ℕ) :
    HumanModel sig (GoalSet (ℕ × Fin N) (ℕ × Fin N) St ℝ) (ℕ × Fin N) St ℝ where
  own := fun i => decide (i = Mv.robot)
  relevant := fun _ => [Mv.human]
  goals := fun _ => GoalSet.listed (goalList n N) tgt fun _ => 1
  cond := fun _ _ _ _ => FinDist.zero
  joint := fun _ _ => FinDist.zero
  weight := fun _ => 1

/-- **The timed situation of the chain**: the world model `world s`, the record
`record s.n N`, the robot `robot`, the human `human`, the start states `chainStart s.n`, the
profile that plays `false` everywhere, the times `s.time` and `s.etime`.

* `s`: the specification
* `N`: the number of goals of each link

The result is the timed situation over ℝ. -/
@[reducible] noncomputable def sit (s : Spec) (N : ℕ) : TimedSit ℝ where
  S := sig
  X := St
  Γ := ℕ × Fin N
  decX := inferInstance
  W := world s
  H := record s.n N
  r := Mv.robot
  humans := [Mv.human]
  start := chainStart s.n
  π := fun _ _ => FinDist.pure false
  t := s.time
  τ := s.etime

/-! ### The moves -/

/-- **The move from `x k` to `x (k + 1)`.**

* `k`: the index

The result is the move. -/
def mCont (k : ℕ) : Move sig St := ⟨St.x k, Ev.step, St.x k, true, St.x (k + 1)⟩

/-- **The move from `x k` to `u k`.**

* `k`: the index

The result is the move. -/
def mStop (k : ℕ) : Move sig St := ⟨St.x k, Ev.step, St.x k, false, St.u k⟩

/-- **The move from `u k` to `g k`.**

* `k`: the index

The result is the move. -/
def mWaitU (k : ℕ) : Move sig St := ⟨St.u k, Ev.wait, St.u k, false, St.g k⟩

/-- **The move from `x n` to `z`.**

* `n`: the index of the last state

The result is the move. -/
def mEnd (n : ℕ) : Move sig St := ⟨St.x n, Ev.last, St.x n, true, St.z⟩

/-- **The move from `x n` to `w`.**

* `n`: the index of the last state

The result is the move. -/
def mGo (n : ℕ) : Move sig St := ⟨St.x n, Ev.last, St.x n, false, St.w⟩

/-- **The move from `w` to `g n`.**

* `n`: the index of the last state

The result is the move. -/
def mWaitW (n : ℕ) : Move sig St := ⟨St.w, Ev.wait, St.w, false, St.g n⟩

/-- **Every move of the chain is one of the six kinds**.

* `s`: the specification (implicit)
* `m`: the move (implicit)
* `hm`: `m` is a move of `world s`

The result is that `m` is `mCont k`, `mStop k` or `mWaitU k` for some `k < n`, or `mEnd n`,
`mGo n` or `mWaitW n`. -/
theorem isMove_cases {s : Spec} {m : Move sig St} (hm : (world s).IsMove m) :
    (∃ k, k < s.n ∧ (m = mCont k ∨ m = mStop k ∨ m = mWaitU k)) ∨
      m = mEnd s.n ∨ m = mGo s.n ∨ m = mWaitW s.n := by
  obtain ⟨src, e, y, a, dst⟩ := m
  obtain ⟨hpre, hmenu, hland⟩ := hm
  cases src with
  | x k =>
    by_cases hk : k < s.n
    · have hp : ((world s).pre (St.x k)) = FinDist.pure (Ev.step, St.x k) := by
        simp [world, hk]
      rw [hp] at hpre
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (FinDist.Charges.of_pure hpre)
      cases a
      · have := FinDist.Charges.of_pure hland
        subst this
        exact Or.inl ⟨k, hk, Or.inr (Or.inl rfl)⟩
      · have := FinDist.Charges.of_pure hland
        subst this
        exact Or.inl ⟨k, hk, Or.inl rfl⟩
    · by_cases hn : k = s.n
      · subst hn
        have hp : ((world s).pre (St.x s.n)) = FinDist.pure (Ev.last, St.x s.n) := by
          simp [world]
        rw [hp] at hpre
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (FinDist.Charges.of_pure hpre)
        cases a
        · have := FinDist.Charges.of_pure hland
          subst this
          exact Or.inr (Or.inr (Or.inl rfl))
        · have := FinDist.Charges.of_pure hland
          subst this
          exact Or.inr (Or.inl rfl)
      · have hp : ((world s).pre (St.x k)) = FinDist.zero := by simp [world, hk, hn]
        rw [hp] at hpre
        exact (not_charges_zero hpre).elim
  | u k =>
    by_cases hk : k < s.n
    · have hp : ((world s).pre (St.u k)) = FinDist.pure (Ev.wait, St.u k) := by
        simp [world, hk]
      rw [hp] at hpre
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (FinDist.Charges.of_pure hpre)
      have ha : a = false := by simpa [EventGameForm.menuAt] using hmenu
      subst ha
      have := FinDist.Charges.of_pure hland
      subst this
      exact Or.inl ⟨k, hk, Or.inr (Or.inr rfl)⟩
    · have hp : ((world s).pre (St.u k)) = FinDist.zero := by simp [world, hk]
      rw [hp] at hpre
      exact (not_charges_zero hpre).elim
  | w =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (FinDist.Charges.of_pure hpre)
    have ha : a = false := by simpa [EventGameForm.menuAt] using hmenu
    subst ha
    have := FinDist.Charges.of_pure hland
    subst this
    exact Or.inr (Or.inr (Or.inr rfl))
  | g k => exact (not_charges_zero hpre).elim
  | z => exact (not_charges_zero hpre).elim

/-! ### The laws of the chain -/

/-- **Every move of the chain lowers the rank.**

* `s`: the specification

The result is `(world s).toEventGameForm.RankLaw`. -/
theorem rankLaw (s : Spec) : (world s).toEventGameForm.RankLaw := by
  intro m hm
  rcases isMove_cases hm with ⟨k, hk, rfl | rfl | rfl⟩ | rfl | rfl | rfl <;>
    simp [world, mCont, mStop, mWaitU, mEnd, mGo, mWaitW]
  omega

/-- **The waits of the moves are not negative**, for a specification that meets its laws.

* `s`: the specification (implicit)
* `hs`: the laws of `s`
* `m`: the move (implicit)
* `hm`: `m` is a move of `world s`

The result is `s.time m.src ≤ s.time m.dst`. -/
theorem time_le {s : Spec} (hs : s.WF) {m : Move sig St} (hm : (world s).IsMove m) :
    s.time m.src ≤ s.time m.dst := by
  rcases isMove_cases hm with ⟨k, hk, rfl | rfl | rfl⟩ | rfl | rfl | rfl
  · simp [mCont, Spec.time, Spec.T_succ, hs.1 k]
  · simp [mStop, Spec.time, Spec.T_succ, hs.1 k]
  · simp [mWaitU, Spec.time, hk, hs.2 k]
  · simp [mEnd, Spec.time]
  · simp [mGo, Spec.time]
  · simp [mWaitW, Spec.time, hs.2 s.n]

/-- **The event game form of the chain is well formed, for a specification that meets its laws.**

* `s`: the specification (implicit)
* `hs`: the laws of `s`

The result is `(world s).toEventGameForm.WF`. -/
theorem gameWF {s : Spec} (hs : s.WF) : (world s).toEventGameForm.WF where
  pre_nonneg := by
    intro y p hp
    cases y with
    | x k =>
      by_cases hk : k < s.n
      · simp [world, hk, FinDist.pure] at hp
        rw [hp]; norm_num
      · by_cases hn : k = s.n
        · subst hn
          simp [world, FinDist.pure] at hp
          rw [hp]; norm_num
        · simp [world, hk, hn, FinDist.zero] at hp
    | u k =>
      by_cases hk : k < s.n
      · simp [world, hk, FinDist.pure] at hp
        rw [hp]; norm_num
      · simp [world, hk, FinDist.zero] at hp
    | w =>
      simp [world, FinDist.pure] at hp
      rw [hp]; norm_num
    | g k => simp [world, FinDist.zero] at hp
    | z => simp [world, FinDist.zero] at hp
  pre_mass := by
    intro y
    cases y with
    | x k =>
      by_cases hk : k < s.n
      · simp [EventGameForm.isTerminal, world, hk, FinDist.mass, FinDist.pure]
      · by_cases hn : k = s.n
        · subst hn
          simp [EventGameForm.isTerminal, world, FinDist.mass, FinDist.pure]
        · simp [EventGameForm.isTerminal, world, hk, hn, FinDist.zero]
    | u k =>
      by_cases hk : k < s.n
      · simp [EventGameForm.isTerminal, world, hk, FinDist.mass, FinDist.pure]
      · simp [EventGameForm.isTerminal, world, hk, FinDist.zero]
    | w => simp [EventGameForm.isTerminal, world, FinDist.mass, FinDist.pure]
    | g k => simp [EventGameForm.isTerminal, world, FinDist.zero]
    | z => simp [EventGameForm.isTerminal, world, FinDist.zero]
  menu_ok := by
    intro y p _
    obtain ⟨e, b⟩ := p
    cases e <;> simp [EventGameForm.menuAt]
  chance_forced := by
    intro y p _ hc
    obtain ⟨e, b⟩ := p
    cases e <;> simp_all [EventGameForm.menuAt]
  land_prob := by
    intro y p hp a ha
    obtain ⟨e, b⟩ := p
    have hm : ∃ m : Move sig St, m.src = y ∧ m.e = e ∧ m.y = b ∧ m.a = a ∧
        ((world s).pre y).Charges (e, b) := ⟨⟨y, e, b, a, y⟩, rfl, rfl, rfl, rfl, hp⟩
    cases y with
    | x k =>
      by_cases hk : k < s.n
      · have hp' : ((world s).pre (St.x k)) = FinDist.pure (Ev.step, St.x k) := by
          simp [world, hk]
        rw [hp'] at hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (FinDist.Charges.of_pure hp)
        cases a <;> exact FinDist.isProb_pure _
      · by_cases hn : k = s.n
        · subst hn
          have hp' : ((world s).pre (St.x s.n)) = FinDist.pure (Ev.last, St.x s.n) := by
            simp [world]
          rw [hp'] at hp
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (FinDist.Charges.of_pure hp)
          cases a <;> exact FinDist.isProb_pure _
        · have hp' : ((world s).pre (St.x k)) = FinDist.zero := by simp [world, hk, hn]
          rw [hp'] at hp
          exact (not_charges_zero hp).elim
    | u k =>
      by_cases hk : k < s.n
      · have hp' : ((world s).pre (St.u k)) = FinDist.pure (Ev.wait, St.u k) := by
          simp [world, hk]
        rw [hp'] at hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (FinDist.Charges.of_pure hp)
        exact FinDist.isProb_pure _
      · have hp' : ((world s).pre (St.u k)) = FinDist.zero := by simp [world, hk]
        rw [hp'] at hp
        exact (not_charges_zero hp).elim
    | w =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (FinDist.Charges.of_pure hp)
      exact FinDist.isProb_pure _
    | g k => exact (not_charges_zero hp).elim
    | z => exact (not_charges_zero hp).elim
  rank_lt := rankLaw s
  hold_wf := by
    intro m hm
    change WaitWF.WF (if wpE m.e then _ else _)
    split_ifs
    · exact WaitLaw.fixed_wf (sub_nonneg.2 (time_le hs hm))
    · exact WaitLaw.none_wf

/-- **The record of the chain is well formed.**

* `s`: the specification
* `N`: the number of goals of each link

The result is `(record s.n N).WF (world s).toEventGameForm GoalSet.toGoalFamily`. -/
theorem recordWF (s : Spec) (N : ℕ) :
    (record s.n N).WF (world s).toEventGameForm GoalSet.toGoalFamily where
  own_player := by intro i hi; cases i <;> simp_all [record, sig]
  relevant_nodup := by intro _; simp [record]
  relevant_believed := by
    intro _ i hi
    simp [record] at hi
    subst hi
    simp [believed, record, sig]
  joint_isPolicy := by
    refine ⟨fun e he => ?_, fun _ p _ hg => ?_⟩
    · cases e <;> simp [believed, record, sig] at he
    · obtain ⟨e, _⟩ := p
      cases e <;> simp [believed, record, sig] at hg
  cond_isPolicy := by
    intro _ _ _ _ _ _ _
    refine ⟨fun e he => ?_, fun _ p _ hg => ?_⟩
    · cases e <;> simp [believed, record, sig] at he
    · obtain ⟨e, _⟩ := p
      cases e <;> simp [believed, record, sig] at hg

/-- **The goal sets of every mover of the chain are well formed.**

* `n`: the index of the last state
* `N`: the number of goals of each link
* `h`: the mover

The result is `((record n N).goals h).WF`. -/
theorem goals_wf (n N : ℕ) (h : Mv) : ((record n N).goals h).WF where
  volume_pos := by intro _ _; simp [record, GoalSet.listed]
  aims_reach := by intro _ _ _ _; simp [record, GoalSet.listed]
  aims_waypoints := by intro _ _ _ hm; simp [record, GoalSet.listed] at hm

/-- **The start states of the chain**: a move that ends an event lands at a start state, a move
inside an event does not.

* `s`: the specification

The result is `(world s).toEventGameForm.StartStates (chainStart s.n)`. -/
theorem startStates (s : Spec) : (world s).toEventGameForm.StartStates (chainStart s.n) where
  wp_lands := by
    intro m hm hw
    rcases isMove_cases hm with ⟨k, hk, rfl | rfl | rfl⟩ | rfl | rfl | rfl
    · simp [mCont, chainStart]; omega
    · simp [mStop, chainStart, hk]
    · simp [mWaitU, chainStart]; omega
    · simp [world, mEnd, wpE] at hw
    · simp [world, mGo, wpE] at hw
    · simp [mWaitW, chainStart]
  sub_lands := by
    intro m hm hw
    rcases isMove_cases hm with ⟨k, hk, rfl | rfl | rfl⟩ | rfl | rfl | rfl <;>
      simp_all [world, mCont, mStop, mWaitU, mEnd, mGo, mWaitW, wpE, chainStart]

/-- **The chain meets the clauses of the SemiMarkov domain, for a specification that meets its
laws.**

* `s`: the specification (implicit)
* `N`: the number of goals of each link (implicit)
* `hs`: the laws of `s`

The result is `IsSemiMarkov` of the world model, the record, the robot, the humans and the start
states of `sit s N`. -/
theorem isSemiMarkov {s : Spec} {N : ℕ} (hs : s.WF) :
    IsSemiMarkov (sit s N).W (sit s N).H (sit s N).r (sit s N).humans (sit s N).start where
  gameWF := gameWF hs
  dataWF := ⟨recordWF s N, fun h _ => goals_wf s.n N h⟩
  flat := by intro _ h hh g _; simp [sit, record, GoalSet.listed]
  posWeights := by intro _ _ _; simp [sit, record]
  robot := by intro i; cases i <;> simp [sit, record]
  relevant_eq := by intro _; rfl
  listed := by intro h _; exact ⟨_, _, _, rfl⟩
  reach := by intro h _ g _; exact ⟨_, rfl⟩
  starts := startStates s
  sub := by
    intro m _ hw
    change (if wpE m.e then _ else _) = _
    change wpE m.e = false at hw
    rw [hw]
    rfl

/-- **The profile of the chain is a policy.**

* `s`: the specification
* `N`: the number of goals of each link

The result is `(sit s N).π.IsPolicy`. -/
theorem isPolicy (s : Spec) (N : ℕ) : (sit s N).π.IsPolicy := by
  refine ⟨fun e b a ha => ?_, fun e b _ => FinDist.isProb_pure _⟩
  have := FinDist.Charges.of_pure ha
  subst this
  cases e <;> simp

/-- **The chain is timed**, with the times `s.time` and the event times `s.etime`, for a
specification that meets its laws.

* `s`: the specification (implicit)
* `N`: the number of goals of each link (implicit)
* `hs`: the laws of `s`

The result is `(sit s N).W.toEventGameForm.Timed WaitLaw.fixed (sit s N).t (sit s N).τ`. -/
theorem timed {s : Spec} {N : ℕ} (hs : s.WF) :
    (sit s N).W.toEventGameForm.Timed WaitLaw.fixed (sit s N).t (sit s N).τ where
  time := by
    intro m hm
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · change (if wpE m.e then _ else _) = _
      change wpE m.e = true at hw
      simp only [hw, ↓reduceIte]
    · change wpE m.e = false at hw
      rcases isMove_cases hm with ⟨k, hk, rfl | rfl | rfl⟩ | rfl | rfl | rfl <;>
        simp_all [mCont, mStop, mWaitU, mEnd, mGo, mWaitW, wpE, Spec.time]
  events := by
    refine ⟨fun m hm _ => ?_, fun m hm hw p hp => ?_, fun y p hp => ?_⟩
    · rcases isMove_cases hm with ⟨k, hk, rfl | rfl | rfl⟩ | rfl | rfl | rfl
      · simp [sit, mCont, Spec.time, Spec.etime, hk]
      · simp [sit, mStop, Spec.time, Spec.etime, hk]
      · simp [sit, mWaitU, Spec.time, Spec.etime, hk]
      · simp_all [sit, world, mEnd, wpE]
      · simp_all [sit, world, mGo, wpE]
      · simp [sit, mWaitW, Spec.time, Spec.etime]
    · rcases isMove_cases hm with ⟨k, hk, rfl | rfl | rfl⟩ | rfl | rfl | rfl
      · simp [sit, world, mCont, wpE] at hw
      · simp [sit, world, mStop, wpE] at hw
      · simp [sit, world, mWaitU, wpE] at hw
      · exact (not_charges_zero hp).elim
      · have hp' := FinDist.Charges.of_pure hp
        rw [hp']
        simp [mGo, Spec.etime]
      · simp [sit, world, mWaitW, wpE] at hw
    · obtain ⟨e, b⟩ := p
      cases y with
      | x k =>
        by_cases hk : k < s.n
        · have hp' : ((world s).pre (St.x k)) = FinDist.pure (Ev.step, St.x k) := by
            simp [world, hk]
          change ((world s).pre (St.x k)).Charges _ at hp
          rw [hp'] at hp
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (FinDist.Charges.of_pure hp)
          simp [Spec.time, Spec.etime, hk, Spec.T_succ, hs.1 k]
        · by_cases hn : k = s.n
          · subst hn
            have hp' : ((world s).pre (St.x s.n)) = FinDist.pure (Ev.last, St.x s.n) := by
              simp [world]
            change ((world s).pre (St.x s.n)).Charges _ at hp
            rw [hp'] at hp
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (FinDist.Charges.of_pure hp)
            simp [Spec.time, Spec.etime, hs.2 s.n]
          · have hp' : ((world s).pre (St.x k)) = FinDist.zero := by simp [world, hk, hn]
            change ((world s).pre (St.x k)).Charges _ at hp
            rw [hp'] at hp
            exact (not_charges_zero hp).elim
      | u k =>
        by_cases hk : k < s.n
        · have hp' : ((world s).pre (St.u k)) = FinDist.pure (Ev.wait, St.u k) := by
            simp [world, hk]
          change ((world s).pre (St.u k)).Charges _ at hp
          rw [hp'] at hp
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (FinDist.Charges.of_pure hp)
          simp [Spec.time, Spec.etime, hs.2 k]
        · have hp' : ((world s).pre (St.u k)) = FinDist.zero := by simp [world, hk]
          change ((world s).pre (St.u k)).Charges _ at hp
          rw [hp'] at hp
          exact (not_charges_zero hp).elim
      | w =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (FinDist.Charges.of_pure hp)
        simp [Spec.time, Spec.etime, hs.2 s.n]
      | g k => exact (not_charges_zero hp).elim
      | z => exact (not_charges_zero hp).elim

end SMEvChain

end SafeAgents
