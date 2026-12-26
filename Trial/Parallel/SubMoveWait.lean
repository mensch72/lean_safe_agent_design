import Trial.Parallel.OffMenu

/-!
# Trial: Two plays side by side: with a wait inside an event the capabilities do not multiply

The time in the state (`TimeInState`) asks a move inside an event (not a waypoint) to keep the
time; it does not ask it to have no wait.  The race product gives such a move no wait.  A
component whose move inside an event has a wait is then weighed differently by itself and by the
product, and the capabilities of (PE2) do not multiply (`ParAGacDecidedOfWaypointEnd`, in
`Trial/Parallel/Relations.lean`).

The counter-model: the signature of `parSGOffMenuCounter`; component 1 has three states `a`, `b`,
`c` with the times 0, 0, 1 and the event time 1; its event at `a` is a move inside the event to
`b` with the fixed wait 1 (the time is kept), and at `b` a waypoint to the terminal `c`, with the
fixed wait 1.  Component 2 is the world `parSGOffMenuCounter.world`, decided at once at `s₀`.  The
profiles charge `false`; the weight is the standard one with `ω = 1`.  Component 1's capability for
`c` at `a` is `e^(−2)` (`cap₁`), component 2's for `s₁` at `s₀` is 1 (`cap₂`), the pair's at
`(a, s₀, fresh)` is `e^(−1)` (`cap_pair`): the product gives the move inside the event no wait.
The repair, with no wait inside the events of component 1, is `parA_gac_decided_of_subNoWait`
(proved, `SafeAgents/Power/Axioms/ParDecidedGac.lean`).
-/

namespace SafeAgents

namespace parSGSubWaitCounter

open parSGStuckCounter (Mv St)
open parSGOffMenuCounter (sig world tR π₀)

/-- **The states of component 1**: `a`, `b`, `c`.

It has no parameters; the result is the type of states. -/
inductive Q : Type
  /-- the start, at the time 0 -/
  | a
  /-- the state inside the event, at the time 0 -/
  | b
  /-- the end, at the time 1 -/
  | c
  deriving DecidableEq

/-- **The form of component 1**: at `a` and `b` the event starts surely; every action lands at
`b` from `a` (inside the event) and at `c` from `b` (a waypoint); `c` is terminal; every move has
the fixed wait 1; the rank is 2, 1, 0.

It has no parameters; the result is the event game form over ℝ. -/
noncomputable def form : EventGameForm sig Q ℝ (WaitLaw ℝ) where
  info := fun _ _ => ()
  pre := fun
    | .a => FinDist.pure ((), Q.a)
    | .b => FinDist.pure ((), Q.b)
    | .c => FinDist.zero
  land := fun _ y _ => match y with
    | .a => FinDist.pure Q.b
    | .b => FinDist.pure Q.c
    | .c => FinDist.zero
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ y => match y with
    | .b => true
    | _ => false
  rank := fun
    | .a => 2
    | .b => 1
    | .c => 0

/-- **The time of component 1**: 0 at `a` and `b`, 1 at `c`.

It has no parameters; the result is the time function (the state is the argument). -/
noncomputable def tq : Q → ℝ
  | .c => 1
  | _ => 0

/-- **The event time of component 1**: 1 at every state.

* `_s`: an element of `parSGSubWaitCounter.Q`
* `s`: the state

The result is the event time 1. -/
noncomputable def τq (_s : Q) : ℝ := 1

/-- **The move inside the event**, from `a` to `b` with the action `false`.

It has no parameters; the result is the move. -/
def moveA : Move sig Q := ⟨Q.a, (), Q.a, false, Q.b⟩

/-- **The waypoint move**, from `b` to `c` with the action `false`.

It has no parameters; the result is the move. -/
def moveB : Move sig Q := ⟨Q.b, (), Q.b, false, Q.c⟩

/-- The moves of `form`: `moveA` and `moveB`.

* `m`: the move

The result is that `m` is a move of `form` exactly when it is `moveA` or `moveB`. -/
theorem isMove_iff (m : Move sig Q) : form.IsMove m ↔ m = moveA ∨ m = moveB := by
  obtain ⟨src, e, y, act, dst⟩ := m
  cases e
  cases src <;> cases y <;> cases dst <;> cases act <;>
    simp [EventGameForm.IsMove, form, FinDist.Charges, FinDist.pure, FinDist.zero,
      EventGameForm.menuAt, sig, moveA, moveB]

/-- The draws of `form`: `((), a)` at `a` and `((), b)` at `b`.

* `s`: the state
* `p`: the draw

The result is that the law of the draws at `s` charges `p` exactly when `s` is `a` or `b` and
`p = ((), s)`. -/
theorem pre_charges_iff (s : Q) (p : Unit × Q) :
    (form.pre s).Charges p ↔ (s = Q.a ∨ s = Q.b) ∧ p = ((), s) := by
  obtain ⟨e, y⟩ := p
  cases e
  cases s <;> cases y <;> simp [form, FinDist.Charges, FinDist.pure, FinDist.zero]

/-- The form of component 1 is well formed.

It has no parameters; the result is `form.WF`. -/
theorem formWF : form.WF where
  pre_nonneg := by
    intro s p hp
    cases s <;> simp [form, FinDist.zero, FinDist.pure] at hp <;> subst hp <;> norm_num
  pre_mass := by
    intro s
    cases s <;> simp [EventGameForm.isTerminal, form, FinDist.mass, FinDist.zero, FinDist.pure]
  menu_ok := by intro s p _; simp [EventGameForm.menuAt]
  chance_forced := by intro s p _ _; simp [EventGameForm.menuAt]
  land_prob := by
    intro s p hp act _
    obtain ⟨hs | hs, rfl⟩ := (pre_charges_iff s p).1 hp <;> subst hs <;>
      exact FinDist.isProb_pure _
  rank_lt := by
    intro m hm
    rcases (isMove_iff m).1 hm with rfl | rfl <;> simp [form, moveA, moveB]
  hold_wf := fun _ _ => WaitLaw.fixed_wf zero_le_one

/-- Every play of `form` ends with a waypoint move.

It has no parameters; the result is `form.WaypointBeforeEnd`. -/
theorem waypointEnd : form.WaypointBeforeEnd := by
  intro m hm ht
  rcases (isMove_iff m).1 hm with rfl | rfl
  · exact absurd ht (by decide)
  · rfl

/-- The time `tq` is in the states of `form`, with the fixed laws: the move inside the event keeps
the time 0, the waypoint has the wait 1.

It has no parameters; the result is `form.TimeInState WaitLaw.fixed tq`. -/
theorem timeInState : form.TimeInState WaitLaw.fixed tq := by
  intro m hm
  rcases (isMove_iff m).1 hm with rfl | rfl
  · exact ⟨fun h => absurd h (by decide), fun _ => rfl⟩
  · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    show WaitLaw.fixed 1 = WaitLaw.fixed ((1 : ℝ) - 0)
    rw [sub_zero]

/-- The time `tq` and the event time `τq` are event times of `form`.

It has no parameters; the result is `form.EventTimes tq τq`. -/
theorem eventTimes : form.EventTimes tq τq where
  land_time := by
    intro m hm hw
    rcases (isMove_iff m).1 hm with rfl | rfl
    · exact absurd hw (by decide)
    · rfl
  keep := by
    intro m hm _ p _
    rcases (isMove_iff m).1 hm with rfl | rfl <;> rfl
  not_past := by
    intro x p hp
    obtain ⟨hs | hs, rfl⟩ := (pre_charges_iff x p).1 hp <;> subst hs <;>
      show (0 : ℝ) ≤ 1 <;> norm_num

/-- **The standard weight with `ω = 1`**: the factor `e^(−d)` of the fixed duration `d`.

It has no parameters; the result is the weight of each law of waiting times. -/
noncomputable abbrev W₁ : WaitLaw ℝ → ℝ := WaitLaw.discount 1 (expFactor 1)

/-- The law of one move of `form` from `a` under the profile `π₀`: the move `moveA`.

* `f`: the function of the moves

The result is that the expectation of `f` is `f moveA`. -/
theorem moveLaw_a (f : Move sig Q → ℝ) :
    (form.moveLaw (form.lift π₀) Q.a).expect f = f moveA := by
  simp [EventGameForm.moveLaw, form, EventGameForm.lift, π₀, FinDist.expect_bind,
    FinDist.expect_map, moveA]

/-- The law of one move of `form` from `b` under the profile `π₀`: the move `moveB`.

* `f`: the function of the moves

The result is that the expectation of `f` is `f moveB`. -/
theorem moveLaw_b (f : Move sig Q → ℝ) :
    (form.moveLaw (form.lift π₀) Q.b).expect f = f moveB := by
  simp [EventGameForm.moveLaw, form, EventGameForm.lift, π₀, FinDist.expect_bind,
    FinDist.expect_map, moveB]

/-- `form` has no move from `c`.

* `σ`: any state policy
* `f`: the function of the moves

The result is that the expectation of `f` is 0. -/
theorem moveLaw_c (σ : StatePolicy sig Q ℝ) (f : Move sig Q → ℝ) :
    (form.moveLaw σ Q.c).expect f = 0 := by
  simp [EventGameForm.moveLaw, form, FinDist.expect_bind]

/-- **The capability of component 1 for `c` at `a`** is `e^(−2)`: the move inside the event has
the weight `e^(−1)`, the waypoint into `c` the weight `e^(−1)`.

It has no parameters; the result is `gac` of `form` with the weights `weight W₁`, the profile
`π₀`, the goal `c` and the continuation 0, at `a`, equal to `e^(−1) · e^(−1)`. -/
theorem cap₁ : form.gac (form.weight W₁) (form.lift π₀) (fun x => decide (x = Q.c)) (fun _ => 0)
    Q.a = expFactor 1 1 * expFactor 1 1 := by
  unfold EventGameForm.gac
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  unfold EventGameForm.gacBelow EventGameForm.linValue linSolve rankFix
  simp only [rankRec, linStep, EventGameForm.linConst, EventGameForm.linKernel, FinKernel.toKern,
    FinDist.expect_toFinsupp, FinDist.expect_map, FinDist.expect_reweight]
  rw [moveLaw_a, moveLaw_a]
  have hd : moveA.dst = Q.b := rfl
  have hr : form.rank Q.a = 1 + 1 := rfl
  rw [hd, hr]
  simp only [rankRec, linStep, EventGameForm.linConst, EventGameForm.linKernel, FinKernel.toKern,
    FinDist.expect_toFinsupp, FinDist.expect_map, FinDist.expect_reweight]
  rw [moveLaw_b, moveLaw_b]
  have hd' : moveB.dst = Q.c := rfl
  rw [hd', moveLaw_c, moveLaw_c]
  have hwa : form.weight W₁ moveA = expFactor 1 1 := WaitLaw.discount_fixed _ _ _
  have hwb : form.weight W₁ moveB = expFactor 1 1 := WaitLaw.discount_fixed _ _ _
  have hha : form.hit (fun x => decide (x = Q.c)) moveA = false := rfl
  have hhb : form.hit (fun x => decide (x = Q.c)) moveB = true := rfl
  have hta : form.isTerminal Q.a = false := rfl
  have htb : form.isTerminal Q.b = false := rfl
  simp [hwa, hwb, hha, hhb, hta, htb]

/-- **The capability of component 2 for `s₁` at `s₀`** is 1: its one move has the fixed wait 0.

It has no parameters; the result is `gac` of `world` with the weights `weight W₁`, the profile
`π₀`, the goal `s₁` and the continuation 0, at `s₀`, equal to 1. -/
theorem cap₂ : world.gac (world.weight W₁) (world.lift π₀) (fun x => decide (x = St.s₁))
    (fun _ => 0) St.s₀ = 1 := by
  unfold EventGameForm.gac EventGameForm.gacBelow EventGameForm.linValue linSolve rankFix
  simp only [rankRec, linStep, EventGameForm.linConst, EventGameForm.linKernel, FinKernel.toKern,
    FinDist.expect_toFinsupp, FinDist.expect_map, FinDist.expect_reweight]
  simp [EventGameForm.moveLaw, EventGameForm.isTerminal, world, FinDist.bind, FinDist.map,
    FinDist.expect, FinDist.pure, EventGameForm.lift, π₀, EventGameForm.hit, EventGameForm.weight,
    WaitLaw.discount_fixed, expFactor_zero]

/-! ### The race product -/

/-- **The race at `(a, s₀, fresh)`**: the draw of component 2 (event time 0) beats that of
component 1 (event time 1), whose draw is stored.

It has no parameters; the result is the law of the draws of the product there. -/
theorem pre_race : (form.parA world.toEventGameForm id id WaitLaw.fixed tq τq tR tR).pre
    (Q.a, St.s₀, .fresh)
    = (FinDist.pure (Sum.inr (), (Q.a, St.s₀, .in₂ (some ((), Q.a))))
      : FinDist ℝ ((GameSig.par sig sig id).E × ParState sig sig Q St)) := by
  have h10 : ¬ ((1 : ℝ) < 0) := by norm_num
  simp [EventGameForm.parA, EventGameForm.parPre, EventGameForm.parLaw₁, EventGameForm.parLaw₂,
    FinDist.race, FinDist.prod, FinDist.map, FinDist.pure, FinDist.bind, form, world, τq, tR,
    parSGOffMenuCounter.tz, h10]
  rfl

/-- **The pending draw at `(a, s₁, pend₁ ((), a))`**: component 2 is terminal, so component 1's
stored draw starts.

It has no parameters; the result is the law of the draws of the product there. -/
theorem pre_pend : (form.parA world.toEventGameForm id id WaitLaw.fixed tq τq tR tR).pre
    (Q.a, St.s₁, .pend₁ ((), Q.a))
    = (FinDist.pure (Sum.inl (), (Q.a, St.s₁, .in₁ none))
      : FinDist ℝ ((GameSig.par sig sig id).E × ParState sig sig Q St)) := by
  simp [EventGameForm.parA, EventGameForm.parPre, EventGameForm.parLaw₁, EventGameForm.parLaw₂,
    FinDist.race, FinDist.map, FinDist.pure, form, world, FinDist.Charges, FinDist.zero]
  rfl

/-- **The draw inside the event at `(b, s₁, in₁ none)`**: that of component 1 at `b`.

It has no parameters; the result is the law of the draws of the product there. -/
theorem pre_in : (form.parA world.toEventGameForm id id WaitLaw.fixed tq τq tR tR).pre
    (Q.b, St.s₁, .in₁ none)
    = (FinDist.pure (Sum.inl (), (Q.b, St.s₁, .in₁ none))
      : FinDist ℝ ((GameSig.par sig sig id).E × ParState sig sig Q St)) := rfl

/-- The product is terminal at `(c, s₁, fresh)`.

It has no parameters; the result is that the law of the draws there is zero. -/
theorem pre_done : (form.parA world.toEventGameForm id id WaitLaw.fixed tq τq tR tR).pre
    (Q.c, St.s₁, .fresh)
    = (FinDist.zero : FinDist ℝ ((GameSig.par sig sig id).E × ParState sig sig Q St)) := by
  simp [EventGameForm.parA, EventGameForm.parPre, EventGameForm.parLaw₁, EventGameForm.parLaw₂,
    FinDist.race, FinDist.map, form, world, FinDist.zero]
  rfl

/-- **The move of component 2 in the product**, from `(a, s₀, fresh)` to `(a, s₁, pend₁ ((), a))`.

It has no parameters; the result is the move. -/
def moveR : Move (GameSig.par sig sig id) (ParState sig sig Q St) :=
  ⟨(Q.a, St.s₀, .fresh), Sum.inr (), (Q.a, St.s₀, .in₂ (some ((), Q.a))), Sum.inr false,
    (Q.a, St.s₁, .pend₁ ((), Q.a))⟩

/-- **The move of component 1 inside its event in the product**, from `(a, s₁, pend₁ ((), a))` to
`(b, s₁, in₁ none)`.

It has no parameters; the result is the move. -/
def moveL : Move (GameSig.par sig sig id) (ParState sig sig Q St) :=
  ⟨(Q.a, St.s₁, .pend₁ ((), Q.a)), Sum.inl (), (Q.a, St.s₁, .in₁ none), Sum.inl false,
    (Q.b, St.s₁, .in₁ none)⟩

/-- **The waypoint of component 1 in the product**, from `(b, s₁, in₁ none)` to
`(c, s₁, fresh)`.

It has no parameters; the result is the move. -/
def moveW : Move (GameSig.par sig sig id) (ParState sig sig Q St) :=
  ⟨(Q.b, St.s₁, .in₁ none), Sum.inl (), (Q.b, St.s₁, .in₁ none), Sum.inl false,
    (Q.c, St.s₁, .fresh)⟩

/-- The law of one move of the product from `(a, s₀, fresh)` under the product profile: the move
`moveR`.

* `f`: the function of the moves

The result is that the expectation of `f` is `f moveR`. -/
theorem moveLaw_race (f : Move (GameSig.par sig sig id) (ParState sig sig Q St) → ℝ) :
    ((form.parA world.toEventGameForm id id WaitLaw.fixed tq τq tR tR).moveLaw
      ((form.parA world.toEventGameForm id id WaitLaw.fixed tq τq tR tR).lift
        (Profile.par sig sig id π₀ π₀)) (Q.a, St.s₀, .fresh)).expect f = f moveR := by
  have hσ : (form.parA world.toEventGameForm id id WaitLaw.fixed tq τq tR tR).lift
      (Profile.par sig sig id π₀ π₀) (Sum.inr ()) (Q.a, St.s₀, .in₂ (some ((), Q.a)))
      = (FinDist.pure (Sum.inr false) : FinDist ℝ (GameSig.par sig sig id).A) := rfl
  have hl : (form.parA world.toEventGameForm id id WaitLaw.fixed tq τq tR tR).land (Sum.inr ())
      (Q.a, St.s₀, .in₂ (some ((), Q.a))) (Sum.inr false)
      = (FinDist.pure (Q.a, St.s₁, .pend₁ ((), Q.a)) : FinDist ℝ (ParState sig sig Q St)) := by
    simp [EventGameForm.parA, EventGameForm.parLand, world, FinDist.map, FinDist.pure,
      ParPhase.after₂]
  rw [EventGameForm.moveLaw, pre_race, FinDist.expect_bind, FinDist.expect_pure,
    FinDist.expect_bind, hσ]
  erw [FinDist.expect_pure, FinDist.expect_map]
  dsimp only
  rw [hl, FinDist.expect_pure]
  rfl

/-- The law of one move of the product from `(a, s₁, pend₁ ((), a))` under the product profile:
the move `moveL`.

* `f`: the function of the moves

The result is that the expectation of `f` is `f moveL`. -/
theorem moveLaw_pend (f : Move (GameSig.par sig sig id) (ParState sig sig Q St) → ℝ) :
    ((form.parA world.toEventGameForm id id WaitLaw.fixed tq τq tR tR).moveLaw
      ((form.parA world.toEventGameForm id id WaitLaw.fixed tq τq tR tR).lift
        (Profile.par sig sig id π₀ π₀)) (Q.a, St.s₁, .pend₁ ((), Q.a))).expect f = f moveL := by
  have hσ : (form.parA world.toEventGameForm id id WaitLaw.fixed tq τq tR tR).lift
      (Profile.par sig sig id π₀ π₀) (Sum.inl ()) (Q.a, St.s₁, .in₁ none)
      = (FinDist.pure (Sum.inl false) : FinDist ℝ (GameSig.par sig sig id).A) := rfl
  have hl : (form.parA world.toEventGameForm id id WaitLaw.fixed tq τq tR tR).land (Sum.inl ())
      (Q.a, St.s₁, .in₁ none) (Sum.inl false)
      = (FinDist.pure (Q.b, St.s₁, .in₁ none) : FinDist ℝ (ParState sig sig Q St)) := by
    simp [EventGameForm.parA, EventGameForm.parLand, form, FinDist.map, FinDist.pure]
  rw [EventGameForm.moveLaw, pre_pend, FinDist.expect_bind, FinDist.expect_pure,
    FinDist.expect_bind, hσ]
  erw [FinDist.expect_pure, FinDist.expect_map]
  dsimp only
  rw [hl, FinDist.expect_pure]
  rfl

/-- The law of one move of the product from `(b, s₁, in₁ none)` under the product profile: the
move `moveW`.

* `f`: the function of the moves

The result is that the expectation of `f` is `f moveW`. -/
theorem moveLaw_in (f : Move (GameSig.par sig sig id) (ParState sig sig Q St) → ℝ) :
    ((form.parA world.toEventGameForm id id WaitLaw.fixed tq τq tR tR).moveLaw
      ((form.parA world.toEventGameForm id id WaitLaw.fixed tq τq tR tR).lift
        (Profile.par sig sig id π₀ π₀)) (Q.b, St.s₁, .in₁ none)).expect f = f moveW := by
  have hσ : (form.parA world.toEventGameForm id id WaitLaw.fixed tq τq tR tR).lift
      (Profile.par sig sig id π₀ π₀) (Sum.inl ()) (Q.b, St.s₁, .in₁ none)
      = (FinDist.pure (Sum.inl false) : FinDist ℝ (GameSig.par sig sig id).A) := rfl
  have hl : (form.parA world.toEventGameForm id id WaitLaw.fixed tq τq tR tR).land (Sum.inl ())
      (Q.b, St.s₁, .in₁ none) (Sum.inl false)
      = (FinDist.pure (Q.c, St.s₁, .fresh) : FinDist ℝ (ParState sig sig Q St)) := by
    simp [EventGameForm.parA, EventGameForm.parLand, form, FinDist.map, FinDist.pure,
      ParPhase.after₁]
  rw [EventGameForm.moveLaw, pre_in, FinDist.expect_bind, FinDist.expect_pure,
    FinDist.expect_bind, hσ]
  erw [FinDist.expect_pure, FinDist.expect_map]
  dsimp only
  rw [hl, FinDist.expect_pure]
  rfl

/-- The product has no move from `(c, s₁, fresh)`.

* `σ`: any state policy
* `f`: the function of the moves

The result is that the expectation of `f` is 0. -/
theorem moveLaw_done (σ : StatePolicy (GameSig.par sig sig id) (ParState sig sig Q St) ℝ)
    (f : Move (GameSig.par sig sig id) (ParState sig sig Q St) → ℝ) :
    ((form.parA world.toEventGameForm id id WaitLaw.fixed tq τq tR tR).moveLaw σ
      (Q.c, St.s₁, .fresh)).expect f = 0 := by
  rw [EventGameForm.moveLaw, pre_done]
  rfl

/-- **The capability of the pair goal `(c, s₁)` at `(a, s₀, fresh)`** in the product is `e^(−1)`:
component 2 moves first, with the wait 0; component 1's move inside its event has no wait in the
product, its waypoint the wait 1.

It has no parameters; the result is `gac` of the product with the weights `weight W₁`, the product
profile of `π₀` with itself, the pair goal and the continuation 0, at `(a, s₀, fresh)`, equal to
`e^(−1)`. -/
theorem cap_pair :
    (form.parA world.toEventGameForm id id WaitLaw.fixed tq τq tR tR).gac
        ((form.parA world.toEventGameForm id id WaitLaw.fixed tq τq tR tR).weight W₁)
        ((form.parA world.toEventGameForm id id WaitLaw.fixed tq τq tR tR).lift
          (Profile.par sig sig id π₀ π₀))
        (fun x => decide (x.1 = Q.c) && decide (x.2.1 = St.s₁)) (fun _ => 0)
        (Q.a, St.s₀, .fresh) = expFactor 1 1 := by
  unfold EventGameForm.gac
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  unfold EventGameForm.gacBelow EventGameForm.linValue linSolve rankFix
  simp only [rankRec, linStep, EventGameForm.linConst, EventGameForm.linKernel, FinKernel.toKern,
    FinDist.expect_toFinsupp, FinDist.expect_map, FinDist.expect_reweight]
  rw [moveLaw_race, moveLaw_race]
  have hd : moveR.dst = (Q.a, St.s₁, .pend₁ ((), Q.a)) := rfl
  have hr : (form.parA world.toEventGameForm id id WaitLaw.fixed tq τq tR tR).rank
      (Q.a, St.s₀, .fresh) = 2 + 1 := rfl
  rw [hd, hr]
  simp only [rankRec, linStep, EventGameForm.linConst, EventGameForm.linKernel, FinKernel.toKern,
    FinDist.expect_toFinsupp, FinDist.expect_map, FinDist.expect_reweight]
  rw [moveLaw_pend, moveLaw_pend]
  have hd' : moveL.dst = (Q.b, St.s₁, .in₁ none) := rfl
  rw [hd', moveLaw_in, moveLaw_in]
  have hd'' : moveW.dst = (Q.c, St.s₁, .fresh) := rfl
  rw [hd'', moveLaw_done, moveLaw_done]
  have hwR : (form.parA world.toEventGameForm id id WaitLaw.fixed tq τq tR tR).weight W₁ moveR
      = 1 := by
    simp [EventGameForm.weight, EventGameForm.parA, EventGameForm.parWp, moveR,
      WaitLaw.discount_fixed, world, parTime, tq, parSGOffMenuCounter.tz, expFactor_zero]
  have hwL : (form.parA world.toEventGameForm id id WaitLaw.fixed tq τq tR tR).weight W₁ moveL
      = 1 := by
    simp [EventGameForm.weight, EventGameForm.parA, EventGameForm.parWp, moveL, form,
      ParPhase.isJoint₁]
    exact WaitLaw.discount_none _ _
  have hwW : (form.parA world.toEventGameForm id id WaitLaw.fixed tq τq tR tR).weight W₁ moveW
      = expFactor 1 1 := by
    simp [EventGameForm.weight, EventGameForm.parA, EventGameForm.parWp, moveW, form,
      ParPhase.isJoint₁, WaitLaw.discount_fixed, parTime, tq, tR, parSGOffMenuCounter.tz]
  have hhR : (form.parA world.toEventGameForm id id WaitLaw.fixed tq τq tR tR).hit
      (fun x => decide (x.1 = Q.c) && decide (x.2.1 = St.s₁)) moveR = false := rfl
  have hhL : (form.parA world.toEventGameForm id id WaitLaw.fixed tq τq tR tR).hit
      (fun x => decide (x.1 = Q.c) && decide (x.2.1 = St.s₁)) moveL = false := rfl
  have hhW : (form.parA world.toEventGameForm id id WaitLaw.fixed tq τq tR tR).hit
      (fun x => decide (x.1 = Q.c) && decide (x.2.1 = St.s₁)) moveW = true := rfl
  simp [hwR, hwL, hwW, hhR, hhL, hhW]

end parSGSubWaitCounter

/-! ### The disproof -/

open parSGSubWaitCounter in
open parSGStuckCounter (St) in
open parSGOffMenuCounter (world tR π₀ π₀_isPolicy) in
/-- **`ParAGacDecidedOfWaypointEnd` is false**: the counter-model `parSGSubWaitCounter`, whose
component 1 has a move inside its event with the fixed wait 1 (the time kept), and whose
component 2 is decided at once at `s₀`; both end every play with a waypoint move.  With `ω = 1`
the pair's capability at `(a, s₀, fresh)` is `e^(−1)` (`cap_pair`), the product of the components'
is `e^(−2) · 1` (`cap₁`, `cap₂`) (ruling 112).  The repair is
`parA_gac_decided_of_subNoWait` (proved, `SafeAgents/Power/Axioms/ParDecidedGac.lean`).

It has no parameters; the result is `¬ ParAGacDecidedOfWaypointEnd`. -/
theorem not_parAGacDecidedOfWaypointEnd : ¬ ParAGacDecidedOfWaypointEnd := by
  intro h
  have h' := h (G₁ := form) (G₂ := world.toEventGameForm) (t₁ := tq) (τ₁ := τq) (t₂ := tR)
    (τ₂ := tR) parSGOffMenuCounter.isMatching (fun _ _ _ => rfl) formWF
    parSGOffMenuCounter.gameWF waypointEnd parSGOffMenuCounter.waypointEnd timeInState
    parSGOffMenuCounter.timeInState eventTimes parSGOffMenuCounter.eventTimes π₀_isPolicy
    π₀_isPolicy (fun x => decide (x = Q.c)) parSGOffMenuCounter.decided (fun _ _ => rfl)
    (x₁ := Q.a) (by simp [tq, tR, parSGOffMenuCounter.tz]) (fun _ _ => by norm_num [tq, τq]) 1
  have hR : form.gac (form.weight W₁) (form.lift π₀) (fun x => decide (x = Q.c)) (fun _ => 0)
      Q.a * world.gac (world.weight W₁) (world.lift π₀) (fun x => decide (x = St.s₁))
      (fun _ => 0) St.s₀ = expFactor 1 1 * expFactor 1 1 * 1 := by
    rw [cap₁, cap₂]
  have he := cap_pair.symm.trans (h'.trans hR)
  have h0 := expFactor_pos 1 1
  have h1 := parSGOffMenuCounter.expFactor_one_lt
  nlinarith

end SafeAgents
