import SafeAgents.Power.Axioms.LevelCSelectionForms

/-!
# A situation with one event, for (I7-Z) and (P8-Z) on the Tick domain

The gadget of wave 12 (task S3TC) for the additivity of the individual power on a race product
with a component decided at once ((I7-Z), `AxiomI7Z`).  One human owns one event: from the state
`start` it leads to `hit` with a probability that depends on the goal that the human pursues, and
to `miss` otherwise.  Three things are free: the duration `d` of the event, the flag `w` that says
whether the event ends by a waypoint move or by a move inside the event, and the finite list of
goals with their targets `T` and probabilities `p`.  So a situation of the Tick domain with any
finite list of capabilities at `start` is at hand (`Z2Gadget.sit`), and the race product of two
such situations is small enough to be computed.

* `Z2Gadget.isTick`, `Z2Gadget.isPolicy`: the situation meets the clauses of the Tick domain.
* `Z2Gadget.gac_start`: its goal-attainment capability at `start`.
* `Z2Gadget.tickDisc_eq_gac`: at a start state of any admissible situation the mean discount of
  the hitting time (`LevelCEndPow.tickDisc`) is a goal-attainment capability.

The event may begin in three ways (the pre-event states `start`, `hit`, `miss`, with probability
`1/3` each), which changes nothing for the players; it makes every pending draw of the race
product one that the component can draw, so that no state of the product is stuck.
-/

namespace SafeAgents

namespace Z2Gadget

open Set

/-! ### The situation -/

/-- **The states of the gadget**.

The result is the type of the three states; its constructors are below. -/
inductive St : Type
  /-- the state in which the event of the human is pending -/
  | start
  /-- the terminal state after a success -/
  | hit
  /-- the terminal state after a failure -/
  | miss
  deriving DecidableEq

/-- **The movers of the gadget**.

The result is the type of the two movers; its constructors are below. -/
inductive Mv : Type
  /-- the robot, which owns no event -/
  | robot
  /-- the human, who owns the event -/
  | human
  deriving DecidableEq

/-- **The signature of the gadget**: the movers `Mv`, both players, one event type owned by the
human, one information state, and the actions `true` (success) and `false` (failure).

It has no parameters; the result is the signature. -/
@[reducible] def sig : GameSig where
  M := Mv
  E := Unit
  B := Unit
  A := Bool
  kind := fun _ => Kind.player
  owner := fun _ => Mv.human
  menu := fun _ _ => [true, false]

/-- **The time at the states**: 0 before the event and `d` after it.

* `d`: the duration of the event
* the state is the second argument

The result is an integer. -/
def time (d : ℤ) : St → ℤ
  | .start => 0
  | _ => d

/-- **The landing state of an action**: `true` leads to `hit`, `false` to `miss`.

* `b`: the action

The result is the state. -/
def goto (b : Bool) : St := if b then .hit else .miss

/-- **The world model of the gadget**: at `start` the event begins at one of the three states with
probability `1/3` each, and the action decides between `hit` and `miss`.  With `w = true` the
event ends by a waypoint move after the wait `d`, with `w = false` by a move inside the event,
without a wait.

* `d`: the duration of the event
* `w`: whether the event ends by a waypoint move

The result is the world model over ℝ. -/
noncomputable def world (d : ℤ) (w : Bool) : WorldModel sig St ℝ where
  info := fun _ _ => ()
  pre := fun
    | .start => ⟨[(((), .start), 1 / 3), (((), .hit), 1 / 3), (((), .miss), 1 / 3)]⟩
    | _ => FinDist.zero
  land := fun _ _ b => FinDist.pure (goto b)
  hold := fun _ => if w then WaitLaw.fixed (d : ℝ) else WaitLaw.none
  wp := fun _ _ => w
  rank := fun
    | .start => 1
    | _ => 0
  importance := FinDist.zero

/-- **The law of a success with probability `q`**.

* `q`: the probability of the action `true`

The result is the law on the two actions. -/
noncomputable def bern (q : ℝ) : FinDist ℝ Bool := ⟨[(true, q), (false, 1 - q)]⟩

variable {n : ℕ}

/-- **The record of the humans of the gadget**: the robot is `robot`, the counted human `human`,
with the listed goals `g : Fin n`, the targets `T` and the volume 1; pursuing `g` the human
succeeds with the probability `p g`.

* `n`: the number of goals (implicit)
* `T`: the targets of the goals
* `p`: the probability of a success for each goal

The result is the record over ℝ. -/
noncomputable def record (T : Fin n → St → Bool) (p : Fin n → ℝ) :
    HumanModel sig (GoalSet (Fin n) (Fin n) St ℝ) (Fin n) St ℝ where
  own := fun i => decide (i = Mv.robot)
  relevant := fun _ => [Mv.human]
  goals := fun _ => GoalSet.listed (List.finRange n) T fun _ => 1
  cond := fun _ g _ _ => bern (p g)
  joint := fun _ _ => FinDist.pure true
  weight := fun _ => 1

/-- **The gadget**: the world model `world d w`, the record `record T p`, the robot `robot`, the
human `human`; every state is a start state if the event ends by a waypoint move, and only
`start` otherwise; the profile of the robot is never used.

* `n`: the number of goals (implicit)
* `d`: the duration of the event
* `w`: whether the event ends by a waypoint move
* `T`: the targets of the goals
* `p`: the probability of a success for each goal

The result is the situation over ℝ. -/
@[reducible] noncomputable def sit (d : ℤ) (w : Bool) (T : Fin n → St → Bool) (p : Fin n → ℝ) :
    TickSit ℝ where
  S := sig
  X := St
  Γ := Fin n
  decX := inferInstance
  W := world d w
  H := record T p
  r := Mv.robot
  humans := [Mv.human]
  start := fun x => w || decide (x = St.start)
  t := time d
  τ := fun _ => d
  π := fun _ _ => FinDist.pure true

/-! ### The clauses of the domain -/

/-- The moves of the gadget: from `start`, to the state that the action decides.

* `d`: the duration of the event
* `w`: whether the event ends by a waypoint move
* `m`: the move

The result is the description of the moves. -/
theorem isMove_iff (d : ℤ) (w : Bool) (m : Move sig St) :
    (world d w).IsMove m ↔ m.src = St.start ∧ m.dst = goto m.a := by
  obtain ⟨src, e, y, b, dst⟩ := m
  cases src <;> cases y <;> cases b <;> cases dst <;>
    simp [EventGameForm.IsMove, world, FinDist.Charges, FinDist.pure, FinDist.zero,
      EventGameForm.menuAt, goto]

/-- Every move of the gadget lowers the rank.

* `d`: the duration of the event
* `w`: whether the event ends by a waypoint move

The result is the rank law of the form. -/
theorem rankLaw (d : ℤ) (w : Bool) : (world d w).toEventGameForm.RankLaw := by
  intro m hm
  obtain ⟨h1, h2⟩ := (isMove_iff d w m).1 hm
  rw [h1, h2]
  cases m.a <;> simp [world, goto]

/-- Only `start` has draws.

* `d`: the duration of the event
* `w`: whether the event ends by a waypoint move
* `x`: the state (implicit)
* `q`: the draw (implicit)
* `h`: that `q` is charged at `x`

The result is `x = start`. -/
theorem start_of_charges (d : ℤ) (w : Bool) {x : St} {q : Unit × St}
    (h : ((world d w).pre x).Charges q) : x = St.start := by
  cases x
  · rfl
  all_goals simp [world, FinDist.zero, FinDist.Charges] at h

/-- The law of a success is a probability.

* `q`: the probability (implicit)
* `hq`: it lies in `[0, 1]`

The result is that `bern q` is a probability. -/
theorem bern_isProb {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : (bern q).IsProb := by
  refine ⟨fun e he => ?_, by simp [bern, FinDist.mass]⟩
  simp only [bern, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact hq.1
  · exact sub_nonneg.2 hq.2

/-- The form of the gadget is well formed.

* `d`: the duration of the event (implicit)
* `hd`: it is not negative
* `w`: whether the event ends by a waypoint move

The result is the well-formedness of the form. -/
theorem gameWF {d : ℤ} (hd : 0 ≤ d) (w : Bool) : (world d w).toEventGameForm.WF where
  pre_nonneg := by
    intro s p hp
    cases s <;> simp [world, FinDist.zero] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  pre_mass := by
    intro s
    cases s <;> simp [EventGameForm.isTerminal, world, FinDist.mass, FinDist.zero]
    norm_num
  menu_ok := by intro s p _; simp [EventGameForm.menuAt]
  chance_forced := by intro s p _ h; simp at h
  land_prob := by
    intro s p _ a _
    exact FinDist.isProb_pure _
  rank_lt := rankLaw d w
  hold_wf := by
    intro m _
    have hd' : (0 : ℝ) ≤ d := by exact_mod_cast hd
    cases w <;>
      simp [world, WaitWF.WF, WaitLaw.WF, WaitLaw.fixed, WaitLaw.none, FinDist.IsProb,
        FinDist.NonNeg, FinDist.mass, FinDist.pure, FinDist.Charges, WaitPiece.WF, hd']

/-- The record of the gadget is well formed.

* `n`: the number of goals (implicit)
* `d`: the duration of the event
* `w`: whether the event ends by a waypoint move
* `T`: the targets of the goals
* `p`: the probabilities of a success (implicit)
* `hp`: they lie in `[0, 1]`

The result is the well-formedness of the record. -/
theorem recordWF (d : ℤ) (w : Bool) (T : Fin n → St → Bool) {p : Fin n → ℝ}
    (hp : ∀ g, p g ∈ Icc (0 : ℝ) 1) :
    (record T p).WF (world d w).toEventGameForm GoalSet.toGoalFamily where
  own_player := by intro i _; rfl
  relevant_nodup := by intro _; simp [record]
  relevant_believed := by
    intro _ i hi
    simp only [record, List.mem_singleton] at hi
    subst hi
    rfl
  joint_isPolicy := by
    refine ⟨fun e _ y a _ => ?_, fun s q _ _ _ => FinDist.isProb_pure _⟩
    cases a <;> simp [EventGameForm.menuAt]
  cond_isPolicy := by
    intro _ _ _ g _ a _
    refine ⟨fun e _ y b _ => ?_, fun s q _ _ _ => bern_isProb (hp a)⟩
    cases b <;> simp [EventGameForm.menuAt]

/-- The goal sets of the gadget are well formed.

* `n`: the number of goals (implicit)
* `T`: the targets of the goals
* `p`: the probabilities of a success
* `h`: the mover

The result is the well-formedness of the goal set of `h`. -/
theorem goals_wf (T : Fin n → St → Bool) (p : Fin n → ℝ) (h : Mv) :
    ((record T p).goals h).WF where
  volume_pos := by intro _ _; simp [record, GoalSet.listed]
  aims_reach := by intro _ _ _ _; simp [record, GoalSet.listed]
  aims_waypoints := by intro _ _ _ hm; simp [record, GoalSet.listed] at hm

/-- **The gadget meets the clauses of the Tick domain**, if its event lasts 0 or 1 units, and 0
units when it ends by a move inside the event.

* `n`: the number of goals (implicit)
* `d`: the duration of the event (implicit)
* `hd`: it is 0 or 1
* `w`: whether the event ends by a waypoint move (implicit)
* `hw`: the duration is 0 if it does not
* `T`: the targets of the goals
* `p`: the probabilities of a success (implicit)
* `hp`: they lie in `[0, 1]`

The result is `IsTick` of the parts of `sit d w T p`. -/
theorem isTick {d : ℤ} (hd : d = 0 ∨ d = 1) {w : Bool} (hw : w = false → d = 0)
    (T : Fin n → St → Bool) {p : Fin n → ℝ} (hp : ∀ g, p g ∈ Icc (0 : ℝ) 1) :
    IsTick (sit d w T p).W (sit d w T p).H (sit d w T p).r (sit d w T p).humans
      (sit d w T p).start (sit d w T p).t (sit d w T p).τ where
  gameWF := gameWF (by omega) w
  dataWF := ⟨recordWF d w T hp, fun h _ => goals_wf T p h⟩
  flat := by intro _ h hh g _; simp [record, GoalSet.listed]
  unitWeights := by intro _ _ _; simp [record]
  robot := by intro i; cases i <;> simp [record]
  relevant_eq := by intro _; rfl
  listed := by intro h _; exact ⟨_, _, _, rfl⟩
  reach := by intro h _ g _; exact ⟨_, rfl⟩
  starts := by
    refine ⟨fun m _ hm => ?_, fun m h hm => ?_⟩
    · have hm' : w = true := hm
      simp [hm']
    · have hm' : w = false := hm
      rw [((isMove_iff d w m).1 h).2, hm']
      cases m.a <;> simp [goto]
  time := by
    intro m hm
    obtain ⟨h1, h2⟩ := (isMove_iff d w m).1 hm
    have ht : time d m.dst = d := by rw [h2]; cases m.a <;> rfl
    have hs : time d m.src = 0 := by rw [h1]; rfl
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : w = true := h
      show (if w then WaitLaw.fixed (d : ℝ) else WaitLaw.none) =
        WaitLaw.fixed ((time d m.dst : ℤ) - (time d m.src : ℤ) : ℝ)
      rw [ht, hs, ite_eq_left h', Int.cast_zero, sub_zero]
    · have h' : w = false := h
      show ((time d m.dst : ℤ) : ℝ) = ((time d m.src : ℤ) : ℝ)
      rw [ht, hs, hw h']
  unit := by
    intro m hm _
    obtain ⟨h1, h2⟩ := (isMove_iff d w m).1 hm
    have ht : time d m.dst = d := by rw [h2]; cases m.a <;> rfl
    show time d m.dst = time d m.src ∨ time d m.dst = time d m.src + 1
    rw [ht, h1]
    simpa [time] using hd
  sub := by
    intro m _ h
    have h' : w = false := h
    simp [world, h']
  events := by
    refine ⟨fun m hm _ => ?_, fun _ _ _ _ _ => rfl, fun x q hq => ?_⟩
    · have h2 := ((isMove_iff d w m).1 hm).2
      have ht : time d m.dst = d := by rw [h2]; cases m.a <;> rfl
      show ((time d m.dst : ℤ) : ℝ) = d
      rw [ht]
    · rw [start_of_charges d w hq]
      show ((time d St.start : ℤ) : ℝ) ≤ d
      have : (0 : ℤ) ≤ d := by omega
      exact_mod_cast this

/-- The profile of the gadget is a policy.

* `n`: the number of goals (implicit)
* `d`, `w`, `T`, `p`: the data of `sit`

The result is that the profile is a policy. -/
theorem isPolicy (d : ℤ) (w : Bool) (T : Fin n → St → Bool) (p : Fin n → ℝ) :
    (sit d w T p).π.IsPolicy := by
  refine ⟨fun e b a _ => ?_, fun e b _ => FinDist.isProb_pure _⟩
  cases a <;> simp

/-! ### The capabilities -/

/-- Pursuing `g`, the human succeeds with the probability `p g` at every draw.

* `n`: the number of goals (implicit)
* `d`, `w`, `T`, `p`: the data of `sit`
* `h`: the mover whose goal is pursued
* `g`: the goal

The result is the state policy under which the model is evaluated. -/
theorem aimed_eq (d : ℤ) (w : Bool) (T : Fin n → St → Bool) (p : Fin n → ℝ) (h : Mv)
    (g : Fin n) : (sit d w T p).H.aimed (sit d w T p).W.toEventGameForm (sit d w T p).π h g =
      fun _ _ => bern (p g) := rfl

/-- Every state policy of the gadget plays on the menu.

* `d`, `w`: the duration and the flag of the event
* `σ`: the state policy

The result is that `σ` charges only actions of the menu. -/
theorem onMenu (d : ℤ) (w : Bool) (σ : StatePolicy sig St ℝ) :
    σ.OnMenu (world d w).toEventGameForm := by
  intro e y b _
  cases b <;> simp [EventGameForm.menuAt]

/-- Below a goal the capability is 0 at the two terminal states.

* `d`, `w`: the duration and the flag of the event
* `wt`: the weights of the moves
* `σ`: the state policy
* `T`: the target
* `b`: the action that leads to the state

The result is that `gacBelow` with the continuation 0 is 0 at `goto b`. -/
theorem gacBelow_goto (d : ℤ) (w : Bool) (wt : Move sig St → ℝ) (σ : StatePolicy sig St ℝ)
    (T : St → Bool) (b : Bool) :
    (world d w).toEventGameForm.gacBelow wt σ T (fun _ => 0) (goto b) = 0 := by
  rw [EventGameForm.gacBelow_eq _ (rankLaw d w) _ σ (onMenu d w σ)]
  have hM : (world d w).toEventGameForm.moveLaw σ (goto b) = FinDist.zero := by
    cases b <;> rfl
  simp [EventGameForm.moveLawAt, hM, FinDist.reweight, FinDist.zero, FinDist.expect]

/-- **The capability below a goal at `start`**, for an event that ends by a waypoint move: the
weight of the move times the probability of landing in the target.

* `d`: the duration of the event
* `wt`: the weights of the moves
* `c`: their common value (implicit)
* `hwt`: every move has the weight `c`
* `σ`: the state policy (implicit)
* `q`: the probability of a success (implicit)
* `hσ`: `σ` plays `bern q` at every draw
* `T`: the target

The result is the formula. -/
theorem gacBelow_start (d : ℤ) {wt : Move sig St → ℝ} {c : ℝ} (hwt : ∀ m, wt m = c)
    {σ : StatePolicy sig St ℝ} {q : ℝ} (hσ : ∀ e y, σ e y = bern q) (T : St → Bool) :
    (world d true).toEventGameForm.gacBelow wt σ T (fun _ => 0) St.start =
      c * (q * (if T St.hit then 1 else 0) + (1 - q) * (if T St.miss then 1 else 0)) := by
  rw [EventGameForm.gacBelow_eq _ (rankLaw d true) _ σ (onMenu d true σ),
    EventGameForm.moveLawAt, FinDist.expect_reweight]
  have hb : ∀ x : St, x = St.hit ∨ x = St.miss →
      (world d true).toEventGameForm.gacBelow wt σ T (fun _ => 0) x = 0 := by
    rintro x (rfl | rfl)
    · exact gacBelow_goto d true wt σ T true
    · exact gacBelow_goto d true wt σ T false
  have h1 := hb St.hit (Or.inl rfl)
  have h2 := hb St.miss (Or.inr rfl)
  generalize (world d true).toEventGameForm.gacBelow wt σ T (fun _ => 0) = V at h1 h2 ⊢
  simp only [EventGameForm.moveLaw, hσ, hwt, FinDist.expect_bind, FinDist.expect_map]
  simp only [world, bern, goto, FinDist.expect, FinDist.pure, EventGameForm.hit, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, smul_eq_mul]
  simp only [ite_self, Bool.true_and, ↓reduceIte, Bool.false_eq_true, h1, h2]
  ring

/-- **The capability at `start`**, for an event that ends by a waypoint move: 1 in the target,
otherwise the weight of the move times the probability of landing in it.

* `d`: the duration of the event
* `wt`: the weights of the moves
* `c`: their common value (implicit)
* `hwt`: every move has the weight `c`
* `σ`: the state policy (implicit)
* `q`: the probability of a success (implicit)
* `hσ`: `σ` plays `bern q` at every draw
* `T`: the target

The result is the formula. -/
theorem gac_start (d : ℤ) {wt : Move sig St → ℝ} {c : ℝ} (hwt : ∀ m, wt m = c)
    {σ : StatePolicy sig St ℝ} {q : ℝ} (hσ : ∀ e y, σ e y = bern q) (T : St → Bool) :
    (world d true).toEventGameForm.gac wt σ T (fun _ => 0) St.start =
      if T St.start then 1 else
        c * (q * (if T St.hit then 1 else 0) + (1 - q) * (if T St.miss then 1 else 0)) := by
  rw [EventGameForm.gac, gacBelow_start d hwt hσ T]

/-! ### The mean discount of the hitting time as a capability -/

/-- **The mean discount of the hitting time is a goal-attainment capability**: at a start state of
an admissible situation of the Tick domain, for a goal of a counted human, `tickDisc a` is `gac`
with the discount `e^{−ω d}`, `ω = −log a`, as the weight of a move with the wait `d`, and the
continuation 0.

* `a`: the factor per tick (implicit)
* `ha`: `0 < a`
* `σ`: the situation (implicit)
* `hA`: it is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `x`: the state (implicit)
* `hx`: it is a start state

The result is the equation. -/
theorem tickDisc_eq_gac {a : ℝ} (ha : 0 < a) {σ : TickSit ℝ} (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ}
    (hg : σ.IsGoal h g) {x : σ.X} (hx : σ.start x = true) :
    LevelCEndPow.tickDisc a σ h g x =
      σ.W.toEventGameForm.gac (levelCEndWeight (-Real.log a) σ.W)
        (σ.H.aimed σ.W.toEventGameForm σ.π h g) (σ.target h g) (fun _ => 0) x := by
  obtain ⟨hm, haims, -⟩ := TickSit.levelCEnd_goal hA hg x
  rw [← levelCEndGAC_val_eq σ.W σ.H σ.π h g _ hm haims
    (levelCEnd_not_sub_of_start σ.W hA.1.starts hx)]
  refine Eq.trans ?_ (σ.levelCEnd_capv_hitTime (-Real.log a) hA hg hx).symm
  refine FinDist.expect_congr _ _ _ fun o ho hw => ?_
  rcases o with ⟨_ | k, u⟩
  · rfl
  · have hk := LevelCEndPow.tick_hitTime_nonneg hA hg x k ⟨u, ho, hw⟩
    show a ^ k.toNat = expFactor (-Real.log a) k
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    simp [expFactor, Real.exp_mul, Real.exp_log ha]

end Z2Gadget

end SafeAgents
