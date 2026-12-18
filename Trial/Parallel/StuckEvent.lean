import SafeAgents.Models.Domains.Parallel.ProductProof
import SafeAgents.Models.Domains.Parallel.Relations
import SafeAgents.Models.Domains.Parallel.Clocks
import SafeAgents.Power.Axioms.Domains

/-!
# A component that stops in the middle of an event: the counter-model of the race product

The race product `parA` (`SafeAgents/Models/Domains/Parallel/Product.lean`) runs the events of the
component that wins the race to their end before the other component moves.  If the moving
component reaches a terminal state by a move inside an event (a sub-move, not a waypoint), the
product state is terminal, and the other component never moves again.  The clauses of the Tick and
SemiMarkov domains, `TimeInState` and `EventTimes` allow such a component; the property that rules
it out is `EventGameForm.WaypointBeforeEnd` (every play ends with a waypoint move).

The counter-model here: one signature with a robot, a human and chance, which owns every event; a
world with two states `s₀`, `s₁` and one event, from `s₀` to the terminal `s₁`, given by a flag `w`
(whether the move is a waypoint) and a duration `d`.  Component 1 is `world true 1` (a waypoint
of duration 1), component 2 is `world false 0` (a sub-move of duration 0, so a play of component
2 ends in the middle of its event).  In the product, from `(s₀, s₀, fresh)`, component 2 wins the
race (its event time 0 is before 1), its sub-move lands at `(s₀, s₁, in₂ _)`, where the product is
terminal: component 1 never reaches `s₁`.  Hence the capability of every pair goal not attained at
the start is 0 while the components' capabilities are 1 (`prod_gac_zero`, `world_gac`,
`world_gac_true`), and the product's state at the time 1 is `(s₀, s₀)` while the components' are
`s₁` and `s₀` (`prod_stateAt_weight`, `world_stateAt_weight`).

The disproofs that use it are in `Trial/Parallel/Relations.lean` (`not_parAStateAtProd`,
`not_parAStatesAtProd`, `not_parAGacPairGe`, `not_parAGacDecided`),
`Trial/Parallel/TickProduct.lean` (`not_parAWeakOfPersistent`, `not_parADecidedCap`,
`not_parAPairGe`) and `Trial/Parallel/SemiMarkovProduct.lean` (the same three with primes).
-/

namespace SafeAgents

namespace parSGStuckCounter

/-! ### The components -/

/-- **The movers of the counter-model**: the robot, one human and chance.

The result is the type of the three movers; its constructors are below. -/
inductive Mv : Type
  /-- the robot, the modeller's own mover -/
  | robot
  /-- the human, the one counted player -/
  | human
  /-- chance, which owns every event -/
  | chance
  deriving DecidableEq

/-- **The states of a component**: `s₀`, where the one event starts, and the terminal `s₁`, where
it lands.

The result is the type of the two states; its constructors are below. -/
inductive St : Type
  /-- the state where the event starts, at time 0 -/
  | s₀
  /-- the terminal state where the event lands -/
  | s₁
  deriving DecidableEq

/-- **The signature of the counter-model**: the movers `Mv`, one event type, one belief and one
action; every event is owned by chance; the menu is `[()]`.

It has no parameters; the result is the signature. -/
@[reducible] def sig : GameSig where
  M := Mv
  E := Unit
  B := Unit
  A := Unit
  kind := fun
    | .chance => Kind.chance
    | _ => Kind.player
  owner := fun _ => Mv.chance
  menu := fun _ _ => [()]

/-- **The world model of a component**: at `s₀` the event starts surely and lands at `s₁`; `s₁` is
terminal; the move is a waypoint exactly when `w` holds, and then has the fixed wait `d`, else no
wait; the rank is 1 at `s₀` and 0 at `s₁`.

* `w`: whether the move is a waypoint (the end of the event)
* `d`: the duration of the event

The result is the world model over ℝ. -/
noncomputable def world (w : Bool) (d : ℤ) : WorldModel sig St ℝ where
  info := fun _ _ => ()
  pre := fun
    | .s₀ => FinDist.pure ((), St.s₀)
    | .s₁ => FinDist.zero
  land := fun _ y _ => match y with
    | .s₀ => FinDist.pure St.s₁
    | .s₁ => FinDist.zero
  hold := fun _ => if w then WaitLaw.fixed (d : ℝ) else WaitLaw.none
  wp := fun _ _ => w
  rank := fun
    | .s₀ => 1
    | .s₁ => 0
  importance := FinDist.zero

/-- **The integer times of a component**: 0 at `s₀`, `d` at `s₁`.

* `d`: the duration of the event
* `s`: the state

The result is the time at `s`. -/
def time (d : ℤ) (s : St) : ℤ :=
  match s with
  | .s₀ => 0
  | .s₁ => d

/-- **The one move of a component**, from `s₀` to `s₁`.

It has no parameters; the result is the move. -/
def move : Move sig St := ⟨St.s₀, (), St.s₀, (), St.s₁⟩

/-- The moves of a component: the one move `move`.

* `w`, `d`: the flag and the duration of the component
* `m`: the move

The result is that `m` is a move of `world w d` exactly when it is `move`. -/
theorem isMove_iff (w : Bool) (d : ℤ) (m : Move sig St) :
    (world w d).IsMove m ↔ m = move := by
  obtain ⟨src, e, y, act, dst⟩ := m
  cases e
  cases act
  cases src <;> cases y <;> cases dst <;>
    simp [EventGameForm.IsMove, world, FinDist.Charges, FinDist.pure, FinDist.zero,
      EventGameForm.menuAt, sig, move]

/-- The draws of a component: the one draw `((), s₀)` at `s₀`.

* `w`, `d`: the flag and the duration of the component
* `s`: the state
* `p`: the draw

The result is that the law of the draws at `s` charges `p` exactly when `s = s₀` and
`p = ((), s₀)`. -/
theorem pre_charges_iff (w : Bool) (d : ℤ) (s : St) (p : Unit × St) :
    ((world w d).pre s).Charges p ↔ s = St.s₀ ∧ p = ((), St.s₀) := by
  obtain ⟨e, y⟩ := p
  cases e
  cases s <;> cases y <;> simp [world, FinDist.Charges, FinDist.pure, FinDist.zero]

/-- The form of a component is well formed when the duration is not negative.

* `w`, `d`: the flag and the duration of the component
* `hd`: `0 ≤ d`

The result is `(world w d).toEventGameForm.WF`. -/
theorem gameWF (w : Bool) (d : ℤ) (hd : 0 ≤ d) : (world w d).toEventGameForm.WF where
  pre_nonneg := by
    intro s p hp
    cases s <;> simp [world, FinDist.zero, FinDist.pure] at hp
    subst hp
    norm_num
  pre_mass := by
    intro s
    cases s <;> simp [EventGameForm.isTerminal, world, FinDist.mass, FinDist.zero, FinDist.pure]
  menu_ok := by intro s p _; simp [EventGameForm.menuAt]
  chance_forced := by intro s p _ _; simp [EventGameForm.menuAt]
  land_prob := by
    intro s p hp act _
    obtain ⟨rfl, rfl⟩ := (pre_charges_iff w d s p).1 hp
    exact FinDist.isProb_pure _
  rank_lt := by
    intro m hm
    rw [(isMove_iff w d m).1 hm]
    simp [world, move]
  hold_wf := by
    intro m _
    cases w
    · exact WaitLaw.none_wf
    · exact WaitLaw.fixed_wf (by exact_mod_cast hd)

/-- The times `time d` and the event times `d` are event times of a component, when the duration
is not negative.

* `w`, `d`: the flag and the duration of the component
* `hd`: `0 ≤ d`

The result is `EventTimes` of the form of `world w d` with the cast times. -/
theorem eventTimes (w : Bool) (d : ℤ) (hd : 0 ≤ d) :
    (world w d).toEventGameForm.EventTimes (fun s => ((time d s : ℤ) : ℝ))
      fun _ => ((d : ℤ) : ℝ) where
  land_time := by
    intro m hm _
    rw [(isMove_iff w d m).1 hm]
    simp [move, time]
  keep := by
    intro m hm _ p hp
    rfl
  not_past := by
    intro s p hp
    obtain ⟨rfl, rfl⟩ := (pre_charges_iff w d s p).1 hp
    simp only [time, Int.cast_zero]
    exact_mod_cast hd

/-- The time `time d` is in the states of a component, when a sub-move has the duration 0.

* `w`, `d`: the flag and the duration of the component
* `hw`: if the move is not a waypoint, `d = 0`

The result is `TimeInState` of the form of `world w d` with the fixed laws and the cast times. -/
theorem timeInState (w : Bool) (d : ℤ) (hw : w = false → d = 0) :
    (world w d).toEventGameForm.TimeInState WaitLaw.fixed fun s => ((time d s : ℤ) : ℝ) := by
  intro m hm
  rw [(isMove_iff w d m).1 hm]
  cases w
  · refine ⟨fun h => by simp [world] at h, fun _ => ?_⟩
    simp [move, time, hw rfl]
  · refine ⟨fun _ => ?_, fun h => by simp [world] at h⟩
    simp [move, time, world]

/-- The time and event times of a component are timed in the sense of the SemiMarkov domain.

* `w`, `d`: the flag and the duration of the component
* `hd`: `0 ≤ d`
* `hw`: if the move is not a waypoint, `d = 0`

The result is `Timed` of the form of `world w d` with the cast times and event times. -/
theorem timed (w : Bool) (d : ℤ) (hd : 0 ≤ d) (hw : w = false → d = 0) :
    (world w d).toEventGameForm.Timed WaitLaw.fixed (fun s => ((time d s : ℤ) : ℝ))
      fun _ => ((d : ℤ) : ℝ) :=
  ⟨timeInState w d hw, eventTimes w d hd⟩

/-- A component obeys the rank law.

* `w`, `d`: the flag and the duration of the component

The result is `(world w d).toEventGameForm.RankLaw`. -/
theorem rankLaw (w : Bool) (d : ℤ) : (world w d).toEventGameForm.RankLaw := by
  intro m hm
  rw [(isMove_iff w d m).1 hm]
  simp [world, move]

/-- **The goal of component 1**: `s₁`.

* `s`: the state

The result is whether `s` is `s₁`. -/
def goal (s : St) : Bool :=
  match s with
  | .s₀ => false
  | .s₁ => true

/-- The goal `goal` is persistent in a component.

* `w`, `d`: the flag and the duration of the component

The result is `Persistent goal` of the form of `world w d`. -/
theorem goal_persistent (w : Bool) (d : ℤ) : (world w d).toEventGameForm.Persistent goal := by
  intro m hm hs
  rw [(isMove_iff w d m).1 hm] at hs ⊢
  exact absurd hs (by decide)

/-- The goal of all states is persistent in a component.

* `w`, `d`: the flag and the duration of the component

The result is `Persistent (fun _ => true)` of the form of `world w d`. -/
theorem true_persistent (w : Bool) (d : ℤ) :
    (world w d).toEventGameForm.Persistent fun _ => true :=
  fun _ _ _ => rfl

/-- Component 2 is decided at once at `s₀` for the goal of all states: `s₀` is not terminal and
its one move lands at the terminal `s₁`.

It has no parameters; the result is `DecidedAtOnce` of the form of `world false 0` at `s₀`. -/
theorem decided : (world false 0).toEventGameForm.DecidedAtOnce (fun x => decide (x = St.s₀))
    (fun _ => true) St.s₀ where
  instant := by simp
  not_terminal := rfl
  lands_terminal := by
    intro m hm _
    rw [(isMove_iff false 0 m).1 hm]
    rfl
  goal_kept := fun _ _ _ _ => rfl

/-! ### The profiles and the capabilities of the components -/

/-- **The profile of the counter-model**: the one action at every label.

It has no parameters; the result is the profile over ℝ. -/
def π₀ : Profile sig ℝ := fun _ _ => FinDist.pure ()

/-- The profile `π₀` is a policy.

It has no parameters; the result is `π₀.IsPolicy`. -/
theorem π₀_isPolicy : π₀.IsPolicy :=
  ⟨fun _ _ _ _ => List.mem_singleton.2 rfl, fun _ _ _ => FinDist.isProb_pure ()⟩

/-- The lift of `π₀` to a component charges actions of the menu only.

* `w`, `d`: the flag and the duration of the component

The result is `OnMenu` of the lift of `π₀` to the form of `world w d`. -/
theorem lift_onMenu (w : Bool) (d : ℤ) :
    ((world w d).toEventGameForm.lift π₀).OnMenu (world w d).toEventGameForm :=
  fun _ _ _ _ => List.mem_singleton.2 rfl

/-- **The capability of component 1 at `s₀`** for a goal that holds at `s₁` and not at `s₀`: the
weight of the one move.

* `d`: the duration of the component
* `wt`: the weight of each move
* `tg`: the goal
* `h0`: `tg s₀ = false`
* `h1`: `tg s₁ = true`

The result is that the capability `gac` with the continuation 0 at `s₀` under the lift of `π₀` is
`wt move`. -/
theorem world_gac (d : ℤ) (wt : Move sig St → ℝ) (tg : St → Bool) (h0 : tg St.s₀ = false)
    (h1 : tg St.s₁ = true) :
    (world true d).gac wt ((world true d).lift π₀) tg (fun _ => 0) St.s₀ = wt move := by
  rw [EventGameForm.gac, h0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [EventGameForm.gacBelow_eq _ (rankLaw true d) _ _ (lift_onMenu true d)]
  simp [EventGameForm.moveLawAt, EventGameForm.moveLaw, FinDist.reweight, FinDist.bind,
    FinDist.expect, FinDist.map, FinDist.pure, world, EventGameForm.lift, π₀, EventGameForm.hit,
    h1, move]

/-- The capability of a component for the goal of all states is 1.

* `w`, `d`: the flag and the duration of the component
* `wt`: the weight of each move
* `x`: the state

The result is that the capability `gac` with the continuation 0 at `x` under the lift of `π₀` is
1. -/
theorem world_gac_true (w : Bool) (d : ℤ) (wt : Move sig St → ℝ) (x : St) :
    (world w d).gac wt ((world w d).lift π₀) (fun _ => true) (fun _ => 0) x = 1 := by
  simp [EventGameForm.gac]

/-- **A state that stops in the middle of an event has GAC 0 below it**: in a form with the rank
law, under a state policy on the menu, if every move from the non-terminal state `x` is a sub-move
that lands at a terminal state, the GAC below `x` with the continuation 0 is 0.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `G`: the form, over ℝ
* `hG`: `G` obeys the rank law
* `σ`: the state policy
* `hσ`: `σ` charges actions of the menu only
* `w`: the weight of each move
* `g`: the goal
* `x`: the state
* `hx`: `x` is not terminal
* `hm`: every move from `x` is a sub-move that lands at a terminal state

The result is `G.gacBelow w σ g (fun _ => 0) x = 0`. -/
theorem gacBelow_of_stuck {S : GameSig} {X D : Type} (G : EventGameForm S X ℝ D)
    (hG : G.RankLaw) {σ : StatePolicy S X ℝ} (hσ : σ.OnMenu G) (w : Move S X → ℝ)
    (g : X → Bool) {x : X} (hx : G.isTerminal x = false)
    (hm : ∀ m, G.IsMove m → m.src = x → G.wp m.e m.y = false ∧ G.isTerminal m.dst = true) :
    G.gacBelow w σ g (fun _ => 0) x = 0 := by
  rw [G.gacBelow_eq hG w σ hσ g _ x, hx]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  rw [FinDist.expect_congr _ _ (fun _ => 0)]
  · simp [FinDist.expect]
  intro p hp hp0
  obtain ⟨hs, hmv, -⟩ := G.moveLawAt_charges hσ ⟨p.2, hp, hp0⟩
  obtain ⟨hwp, ht⟩ := hm p.1 hmv hs
  have hnil : (G.pre p.1.dst).entries = [] := List.isEmpty_iff.1 ht
  rw [G.gacBelow_eq hG w σ hσ g _ p.1.dst, ht]
  simp [EventGameForm.hit, hwp, EventGameForm.moveLawAt, EventGameForm.moveLaw, FinDist.reweight,
    FinDist.bind, FinDist.expect, hnil]

/-! ### The product -/

/-- `μ = κ = id` is a matching of the signature with itself.

It has no parameters; the result is `GameSig.IsMatching sig sig id id`. -/
theorem isMatching : GameSig.IsMatching sig sig id id :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- **The race product of the two components**, component 1 `world true 1` and component 2
`world false 0`, along `id`, with the fixed laws.

* `t₁`, `τ₁`: the times and event times of component 1
* `t₂`, `τ₂`: the times and event times of component 2

The result is the product form `parA`. -/
noncomputable abbrev prod (t₁ τ₁ t₂ τ₂ : St → ℝ) :
    EventGameForm (GameSig.par sig sig id) (ParState sig sig St St) ℝ (WaitLaw ℝ) :=
  (world true 1).toEventGameForm.parA (world false 0).toEventGameForm id id WaitLaw.fixed
    t₁ τ₁ t₂ τ₂

/-- **The move of the product where component 2 stops**: from `(s₀, s₀, fresh)` component 2 wins
the race, with component 1's draw pending, and its sub-move lands at `(s₀, s₁, in₂ _)`.

It has no parameters; the result is the move. -/
def stuckMove : Move (GameSig.par sig sig id) (ParState sig sig St St) :=
  ⟨(St.s₀, St.s₀, .fresh), Sum.inr (), (St.s₀, St.s₀, .in₂ (some ((), St.s₀))), Sum.inr (),
    (St.s₀, St.s₁, .in₂ (some ((), St.s₀)))⟩

/-- The move `stuckMove` is not a waypoint of the product.

* `t₁`, `τ₁`, `t₂`, `τ₂`: the times and event times of the components

The result is that the waypoint flag of `stuckMove` is `false`. -/
theorem prod_wp_stuck (t₁ τ₁ t₂ τ₂ : St → ℝ) :
    (prod t₁ τ₁ t₂ τ₂).wp stuckMove.e stuckMove.y = false := rfl

/-- The product is terminal where `stuckMove` lands: component 2 is terminal inside its event.

* `t₁`, `τ₁`, `t₂`, `τ₂`: the times and event times of the components

The result is that the landing state of `stuckMove` is terminal in the product. -/
theorem prod_stuck_terminal (t₁ τ₁ t₂ τ₂ : St → ℝ) :
    (prod t₁ τ₁ t₂ τ₂).isTerminal stuckMove.dst = true := rfl

/-- **The draws of the product at `(s₀, s₀, fresh)`**: component 2 wins the race when its event
time is earlier.

* `t₁`, `τ₁`, `t₂`, `τ₂`: the times and event times of the components
* `hτ`: the event time of component 2 at `s₀` is before that of component 1

The result is the list of the one draw of component 2, with component 1's draw pending. -/
theorem prod_pre_fresh {t₁ τ₁ t₂ τ₂ : St → ℝ} (hτ : τ₂ St.s₀ < τ₁ St.s₀) :
    ((prod t₁ τ₁ t₂ τ₂).pre (St.s₀, St.s₀, .fresh)).entries =
      ([((Sum.inr (), (St.s₀, St.s₀, .in₂ (some ((), St.s₀)))), 1 * 1)] :
        List (((GameSig.par sig sig id).E × ParState sig sig St St) × ℝ)) := by
  have h1 : ¬ τ₁ St.s₀ < τ₂ St.s₀ := not_lt.2 hτ.le
  simp [prod, EventGameForm.parA, EventGameForm.parPre, FinDist.race, EventGameForm.parLaw₁,
    EventGameForm.parLaw₂, world, FinDist.pure, FinDist.prod, FinDist.map, FinDist.bind, h1, hτ]
  rfl

/-- **The moves of the product from `(s₀, s₀, fresh)`**: only `stuckMove`, when component 2's
event time is earlier.

* `t₁`, `τ₁`, `t₂`, `τ₂`: the times and event times of the components
* `hτ`: the event time of component 2 at `s₀` is before that of component 1
* `m`: the move
* `hm`: `m` is a move of the product
* `hs`: its source is `(s₀, s₀, fresh)`

The result is `m = stuckMove`. -/
theorem prod_isMove_fresh {t₁ τ₁ t₂ τ₂ : St → ℝ} (hτ : τ₂ St.s₀ < τ₁ St.s₀)
    (m : Move (GameSig.par sig sig id) (ParState sig sig St St))
    (hm : (prod t₁ τ₁ t₂ τ₂).IsMove m) (hs : m.src = (St.s₀, St.s₀, .fresh)) :
    m = stuckMove := by
  obtain ⟨src, e, y, a, dst⟩ := m
  obtain ⟨⟨c, hc, -⟩, hmenu, hland⟩ := hm
  simp only at hs
  subst hs
  rw [prod_pre_fresh hτ, List.mem_singleton] at hc
  simp only [Prod.mk.injEq] at hc
  obtain ⟨⟨rfl, rfl⟩, -⟩ := hc
  rcases a with a | a
  · cases List.mem_singleton.1 hmenu
  · obtain ⟨c', hc', -⟩ := hland
    simp [prod, EventGameForm.parA, EventGameForm.parLand, world, FinDist.map, FinDist.pure]
      at hc'
    obtain ⟨rfl, -⟩ := hc'
    rfl

/-- The product obeys the rank law, for event times of the components.

* `t₁`, `τ₁`, `t₂`, `τ₂`: the times and event times of the components
* `he₁`, `he₂`: they are event times of the two components

The result is `(prod t₁ τ₁ t₂ τ₂).RankLaw`. -/
theorem prod_rankLaw {t₁ τ₁ t₂ τ₂ : St → ℝ}
    (he₁ : (world true 1).toEventGameForm.EventTimes t₁ τ₁)
    (he₂ : (world false 0).toEventGameForm.EventTimes t₂ τ₂) : (prod t₁ τ₁ t₂ τ₂).RankLaw :=
  (EventGameForm.parA_wf (hμ := isMatching) (hm := fun _ _ _ => rfl)
    (hfix := fun _ hd => WaitLaw.fixed_wf hd) (hnone := WaitLaw.none_wf)
    (hG₁ := gameWF true 1 (by norm_num)) (hG₂ := gameWF false 0 le_rfl) (he₁ := he₁)
    (he₂ := he₂)).rank_lt

/-- **The product's capability at `(s₀, s₀, fresh)` is 0** for every goal not attained there,
every weight and every state policy on the menu: its one move stops in the middle of component
2's event.

* `t₁`, `τ₁`, `t₂`, `τ₂`: the times and event times of the components
* `he₁`, `he₂`: they are event times of the two components
* `hτ`: the event time of component 2 at `s₀` is before that of component 1
* `σ`: the state policy of the product
* `hσ`: `σ` charges actions of the menu only
* `w`: the weight of each move
* `g`: the goal
* `hg`: `g` does not hold at `(s₀, s₀, fresh)`

The result is that the capability `gac` with the continuation 0 at `(s₀, s₀, fresh)` is 0. -/
theorem prod_gac_zero {t₁ τ₁ t₂ τ₂ : St → ℝ}
    (he₁ : (world true 1).toEventGameForm.EventTimes t₁ τ₁)
    (he₂ : (world false 0).toEventGameForm.EventTimes t₂ τ₂) (hτ : τ₂ St.s₀ < τ₁ St.s₀)
    {σ : StatePolicy (GameSig.par sig sig id) (ParState sig sig St St) ℝ}
    (hσ : σ.OnMenu (prod t₁ τ₁ t₂ τ₂))
    (w : Move (GameSig.par sig sig id) (ParState sig sig St St) → ℝ)
    (g : ParState sig sig St St → Bool) (hg : g (St.s₀, St.s₀, .fresh) = false) :
    (prod t₁ τ₁ t₂ τ₂).gac w σ g (fun _ => 0) (St.s₀, St.s₀, .fresh) = 0 := by
  rw [EventGameForm.gac, hg]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine gacBelow_of_stuck _ (prod_rankLaw he₁ he₂) hσ w g ?_ ?_
  · rw [EventGameForm.isTerminal, List.isEmpty_eq_false_iff, prod_pre_fresh hτ]
    exact List.cons_ne_nil _ _
  · intro m hm hs
    rw [prod_isMove_fresh hτ m hm hs]
    exact ⟨rfl, rfl⟩

/-- **The lifted product profile of the counter-model**: the lift of `Profile.par` of `π₀` with
itself to the product.

* `t₁`, `τ₁`, `t₂`, `τ₂`: the times and event times of the components

The result is a state policy of the product. -/
noncomputable abbrev σ₀ (t₁ τ₁ t₂ τ₂ : St → ℝ) :
    StatePolicy (GameSig.par sig sig id) (ParState sig sig St St) ℝ :=
  (prod t₁ τ₁ t₂ τ₂).lift (Profile.par sig sig id π₀ π₀)

/-- The lifted product profile `σ₀` charges actions of the menu only.

* `t₁`, `τ₁`, `t₂`, `τ₂`: the times and event times of the components

The result is `(σ₀ t₁ τ₁ t₂ τ₂).OnMenu (prod t₁ τ₁ t₂ τ₂)`. -/
theorem prod_lift_onMenu (t₁ τ₁ t₂ τ₂ : St → ℝ) :
    (σ₀ t₁ τ₁ t₂ τ₂).OnMenu (prod t₁ τ₁ t₂ τ₂) := by
  intro e y a ha
  rcases e with e | e
  all_goals
    obtain ⟨c, hc, -⟩ := ha
    simp only [σ₀, EventGameForm.lift, Profile.par, π₀, FinDist.map, FinDist.pure,
      List.map_cons, List.map_nil, List.mem_singleton] at hc
    obtain ⟨rfl, -⟩ := hc
    exact List.mem_singleton.2 rfl

/-! ### The states at a time -/

/-- The law of the moves of the product at `(s₀, s₀, fresh)` under `σ₀`: `stuckMove` surely.

* `t₁`, `τ₁`, `t₂`, `τ₂`: the times and event times of the components
* `hτ`: the event time of component 2 at `s₀` is before that of component 1

The result is the list of the one entry `(stuckMove, 1)`. -/
theorem prod_moveLaw {t₁ τ₁ t₂ τ₂ : St → ℝ} (hτ : τ₂ St.s₀ < τ₁ St.s₀) :
    ((prod t₁ τ₁ t₂ τ₂).moveLaw (σ₀ t₁ τ₁ t₂ τ₂) (St.s₀, St.s₀, .fresh)).entries =
      [(stuckMove, 1)] := by
  rw [EventGameForm.moveLaw, FinDist.bind, prod_pre_fresh hτ]
  simp [FinDist.bind, FinDist.map, FinDist.pure, EventGameForm.lift, Profile.par, π₀, prod,
    EventGameForm.parA, EventGameForm.parLand, world]
  rfl

/-- The law of the paths of the product from `(s₀, s₀, fresh)` under `σ₀`: the path
`[stuckMove]` surely.

* `t₁`, `τ₁`, `t₂`, `τ₂`: the times and event times of the components
* `hτ`: the event time of component 2 at `s₀` is before that of component 1

The result is the list of the one entry `([stuckMove], 1)`. -/
theorem prod_pathLaw {t₁ τ₁ t₂ τ₂ : St → ℝ} (hτ : τ₂ St.s₀ < τ₁ St.s₀) :
    ((prod t₁ τ₁ t₂ τ₂).pathLawFrom (σ₀ t₁ τ₁ t₂ τ₂) (St.s₀, St.s₀, .fresh)).entries =
      [([stuckMove], 1)] := by
  have hT : (prod t₁ τ₁ t₂ τ₂).isTerminal (St.s₀, St.s₀, .fresh) = false := by
    rw [EventGameForm.isTerminal, List.isEmpty_eq_false_iff, prod_pre_fresh hτ]
    exact List.cons_ne_nil _ _
  show ((prod t₁ τ₁ t₂ τ₂).pathLaw (σ₀ t₁ τ₁ t₂ τ₂) 2 (St.s₀, St.s₀, .fresh)).entries = _
  rw [EventGameForm.pathLaw, hT]
  simp only [Bool.false_eq_true, ↓reduceIte, FinDist.bind, prod_moveLaw hτ]
  simp [EventGameForm.pathLaw, prod_stuck_terminal, FinDist.map, FinDist.pure]

/-- The law of the paths of a component from `s₀` under the lift of `π₀`: the path `[move]`
surely.

* `w`, `d`: the flag and the duration of the component

The result is the list of the one entry `([move], 1)`. -/
theorem world_pathLaw (w : Bool) (d : ℤ) :
    ((world w d).pathLawFrom ((world w d).lift π₀) St.s₀).entries = [([move], 1)] := by
  show ((world w d).pathLaw ((world w d).lift π₀) 1 St.s₀).entries = _
  simp [EventGameForm.pathLaw, EventGameForm.isTerminal, EventGameForm.moveLaw, world,
    FinDist.bind, FinDist.map, FinDist.pure, EventGameForm.lift, π₀, FinDist.zero, move]

/-- In component 1 the last waypoint of `[move]` by a time not before that of `s₁` is `s₁`.

* `t`: the time at the states
* `T`: the time
* `hT`: `t s₁ ≤ T`

The result is `lastWaypointBy t T s₀ [move] = s₁`. -/
theorem world_last_true (t : St → ℝ) (T : ℝ) (hT : t St.s₁ ≤ T) :
    (world true 1).lastWaypointBy t T St.s₀ [move] = St.s₁ := by
  simp [EventGameForm.lastWaypointBy, world, move, hT]

/-- In component 2 the path `[move]` has no waypoint: the state at every time is the start `s₀`.

* `t`: the time at the states
* `T`: the time

The result is `lastWaypointBy t T s₀ [move] = s₀`. -/
theorem world_last_false (t : St → ℝ) (T : ℝ) :
    (world false 0).lastWaypointBy t T St.s₀ [move] = St.s₀ := rfl

/-- **The product's law of the pair of states at the time `T` gives `(s₁, s₀)` the weight 0**:
the product never leaves `s₀` in its first component.

* `t₁`, `τ₁`, `t₂`, `τ₂`: the times and event times of the components
* `hτ`: the event time of component 2 at `s₀` is before that of component 1
* `T`: the time

The result is that the weight of `(s₁, s₀)` in the law of the pair of component states at `T` of
the product from `(s₀, s₀, fresh)` under `σ₀` is 0. -/
theorem prod_stateAt_weight {t₁ τ₁ t₂ τ₂ : St → ℝ} (hτ : τ₂ St.s₀ < τ₁ St.s₀) (T : ℝ) :
    (((prod t₁ τ₁ t₂ τ₂).stateAt (parTime t₁ t₂) T (σ₀ t₁ τ₁ t₂ τ₂)
      (St.s₀, St.s₀, .fresh)).map fun x => (x.1, x.2.1)).toFinsupp (St.s₁, St.s₀) = 0 := by
  rw [FinDist.toFinsupp_apply]
  simp only [EventGameForm.stateAt, FinDist.weight, FinDist.map]
  rw [prod_pathLaw hτ]
  simp [EventGameForm.lastWaypointBy, prod_wp_stuck]

/-- **The product of the components' laws of the states at the time 1 gives `(s₁, s₀)` the
weight 1**: component 1 is at `s₁`, component 2 at `s₀`.

It has no parameters; the result is that the weight of `(s₁, s₀)` in the product of the laws
`stateAt` at the time 1 of the two components from `s₀` under the lifts of `π₀` is 1. -/
theorem world_stateAt_weight :
    (((world true 1).stateAt (fun s => ((time 1 s : ℤ) : ℝ)) 1 ((world true 1).lift π₀)
      St.s₀).prod ((world false 0).stateAt (fun s => ((time 0 s : ℤ) : ℝ)) 1
        ((world false 0).lift π₀) St.s₀)).toFinsupp (St.s₁, St.s₀) = 1 := by
  rw [FinDist.toFinsupp_apply]
  simp only [EventGameForm.stateAt, FinDist.weight, FinDist.map, FinDist.prod, FinDist.bind]
  rw [world_pathLaw, world_pathLaw]
  simp only [List.map_cons, List.map_nil, world_last_false,
    world_last_true (fun s => ((time 1 s : ℤ) : ℝ)) 1 (by simp [time])]
  simp

/-- The product's joint law of the pairs of states at the times `[T]` gives `[(s₁, s₀)]` the
weight 0.

* `t₁`, `τ₁`, `t₂`, `τ₂`: the times and event times of the components
* `hτ`: the event time of component 2 at `s₀` is before that of component 1
* `T`: the time

The result is that the weight of `[(s₁, s₀)]` in the law of the lists of pairs of component
states at `[T]` of the product from `(s₀, s₀, fresh)` under `σ₀` is 0. -/
theorem prod_statesAt_weight {t₁ τ₁ t₂ τ₂ : St → ℝ} (hτ : τ₂ St.s₀ < τ₁ St.s₀) (T : ℝ) :
    (((prod t₁ τ₁ t₂ τ₂).statesAt (parTime t₁ t₂) [T] (σ₀ t₁ τ₁ t₂ τ₂)
      (St.s₀, St.s₀, .fresh)).map fun l => l.map fun x => (x.1, x.2.1)).toFinsupp
        [(St.s₁, St.s₀)] = 0 := by
  rw [FinDist.toFinsupp_apply]
  simp only [EventGameForm.statesAt, FinDist.weight, FinDist.map]
  rw [prod_pathLaw hτ]
  simp [EventGameForm.lastWaypointBy, prod_wp_stuck]

/-- The product of the components' joint laws of the states at the times `[1]`, zipped, gives
`[(s₁, s₀)]` the weight 1.

It has no parameters; the result is that the weight of `[(s₁, s₀)]` in the zipped product of the
laws `statesAt` at `[1]` of the two components from `s₀` under the lifts of `π₀` is 1. -/
theorem world_statesAt_weight :
    ((((world true 1).statesAt (fun s => ((time 1 s : ℤ) : ℝ)) [1] ((world true 1).lift π₀)
      St.s₀).prod ((world false 0).statesAt (fun s => ((time 0 s : ℤ) : ℝ)) [1]
        ((world false 0).lift π₀) St.s₀)).map fun p => p.1.zip p.2).toFinsupp
          [(St.s₁, St.s₀)] = 1 := by
  rw [FinDist.toFinsupp_apply]
  simp only [EventGameForm.statesAt, FinDist.weight, FinDist.map, FinDist.prod, FinDist.bind]
  rw [world_pathLaw, world_pathLaw]
  simp only [List.map_cons, List.map_nil, world_last_false,
    world_last_true (fun s => ((time 1 s : ℤ) : ℝ)) 1 (by simp [time])]
  simp

/-! ### The records: members of the Tick and SemiMarkov domains -/

/-- **The start states of a component**: every state when the move is a waypoint, else `s₀`.

* `w`: whether the move is a waypoint
* `s`: the state

The result is whether `s` is a start state. -/
def start (w : Bool) (s : St) : Bool := w || decide (s = St.s₀)

/-- **The record of a component**: the robot is the own mover; the human counts at every state,
with the one goal `()` of reaching `tg`, of volume 1; no believed behaviour is charged (chance
owns every event); every weight is 1.

* `tg`: the target of the human's goal

The result is the record over ℝ. -/
def record (tg : St → Bool) : HumanModel sig (GoalSet Unit Unit St ℝ) Unit St ℝ where
  own := fun i => decide (i = Mv.robot)
  relevant := fun _ => [Mv.human]
  goals := fun _ => GoalSet.listed [()] (fun _ => tg) fun _ => 1
  cond := fun _ _ _ _ => FinDist.zero
  joint := fun _ _ => FinDist.zero
  weight := fun _ => 1

/-- The record of a component is well formed.

* `w`, `d`: the flag and the duration of the component
* `tg`: the target of the human's goal

The result is `(record tg).WF` on the form of `world w d`. -/
theorem recordWF (w : Bool) (d : ℤ) (tg : St → Bool) :
    (record tg).WF (world w d).toEventGameForm GoalSet.toGoalFamily where
  own_player := by intro i hi; cases i <;> simp_all [record, sig]
  relevant_nodup := by intro _; simp [record]
  relevant_believed := by intro _ i hi; simp [record] at hi; subst hi; rfl
  joint_isPolicy := by
    refine ⟨fun e he => ?_, fun s p _ hg => ?_⟩
    · simp [believed, record, sig] at he
    · simp [believed, record, sig] at hg
  cond_isPolicy := by
    intro _ _ _ _ _ _ _
    refine ⟨fun e he => ?_, fun s p _ hg => ?_⟩
    · simp [believed, record, sig] at he
    · simp [believed, record, sig] at hg

/-- **A component is a member of the Tick domain**, with the robot `robot`, the counted human
`human`, the start states `start w`, the times `time d` and the event times `d`, for a duration 0
or 1 that is 0 when the move is not a waypoint.

* `w`, `d`: the flag and the duration of the component
* `hd`: `0 ≤ d`
* `hd1`: `d ≤ 1`
* `hw`: if the move is not a waypoint, `d = 0`
* `tg`: the target of the human's goal

The result is `IsTick (world w d) (record tg) robot [human] (start w) (time d) (fun _ => d)`. -/
theorem isTick (w : Bool) (d : ℤ) (hd : 0 ≤ d) (hd1 : d ≤ 1) (hw : w = false → d = 0)
    (tg : St → Bool) :
    IsTick (world w d) (record tg) Mv.robot [Mv.human] (start w) (time d) fun _ => d where
  gameWF := gameWF w d hd
  dataWF := ⟨recordWF w d tg, fun _ _ => ⟨fun _ _ => one_pos, fun _ _ _ _ => rfl,
    fun _ _ _ h => by simp [record, GoalSet.listed] at h⟩⟩
  flat := fun _ _ _ _ _ => rfl
  unitWeights := fun _ _ _ => rfl
  robot := by intro i; simp [record]
  relevant_eq := fun _ => rfl
  listed := fun _ _ => ⟨[()], fun _ => tg, fun _ => 1, rfl⟩
  reach := fun _ _ _ _ => ⟨tg, rfl⟩
  starts := by
    refine ⟨fun m hm hw' => ?_, fun m hm hw' => ?_⟩
    · rw [(isMove_iff w d m).1 hm] at hw' ⊢
      simp only [world] at hw'
      simp [start, hw']
    · rw [(isMove_iff w d m).1 hm] at hw' ⊢
      simp only [world] at hw'
      simp [start, hw', move]
  time := timeInState w d hw
  unit := by
    intro m hm _
    rw [(isMove_iff w d m).1 hm]
    simp only [move, time]
    omega
  sub := by
    intro m hm hw'
    rw [(isMove_iff w d m).1 hm] at hw' ⊢
    simp only [world] at hw' ⊢
    simp [hw']
  events := eventTimes w d hd

/-- The goals of the human of component 1 (the target `goal`) are persistent.

It has no parameters; the result is `GoalsPersistent (world true 1) (record goal) [human]`. -/
theorem goalsPersistent : GoalsPersistent (world true 1) (record goal) [Mv.human] := by
  intro _ _ _ _ t ht
  cases Meaning.reach.inj ht
  exact goal_persistent true 1

/-- The goals of the human of component 2 (the target of all states) are persistent.

It has no parameters; the result is `GoalsPersistent` of `world false 0` and
`record (fun _ => true)` for `[human]`. -/
theorem goalsPersistent_true :
    GoalsPersistent (world false 0) (record fun _ => true) [Mv.human] := by
  intro _ _ _ _ t ht
  cases Meaning.reach.inj ht
  exact true_persistent false 0

/-- **The aimed policies of the product record charge actions of the menu only**: every event is
chance's, so the aimed policy is the lifted product profile.

* `t₁`, `τ₁`, `t₂`, `τ₂`: the times and event times of the components
* `tg₁`, `tg₂`: the targets of the goals of the two records
* `h`: the human whose aim is conditioned on
* `a`: the pair of aims

The result is `OnMenu` of the aimed policy of `HumanModel.par id id (record tg₁) (record tg₂)` on
the product. -/
theorem prod_aimed_onMenu (t₁ τ₁ t₂ τ₂ : St → ℝ) (tg₁ tg₂ : St → Bool) (h : Mv)
    (a : Unit × Unit) :
    ((HumanModel.par id id (record tg₁) (record tg₂)).aimed (prod t₁ τ₁ t₂ τ₂)
      (Profile.par sig sig id π₀ π₀) h a).OnMenu (prod t₁ τ₁ t₂ τ₂) := by
  intro e y b hb
  rcases e with e | e
  all_goals
    obtain ⟨c, hc, -⟩ := hb
    simp only [HumanModel.aimed, EventGameForm.closeWith, believed, GameSig.par, sig, Profile.par,
      π₀, FinDist.map, FinDist.pure] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨rfl, -⟩ := Prod.mk.inj (List.mem_singleton.1 hc)
    exact List.mem_singleton.2 rfl

/-- The capability of the human of component 1 at `s₀`: the weight of the one move.

* `d`: the duration of the component
* `wt`: the weight of each move

The result is that `HumanModel.cap` of `record goal` for the goal `()` at `s₀`, under `π₀` and with
the continuation 0, is `wt move`. -/
theorem world_cap (d : ℤ) (wt : Move sig St → ℝ) :
    (record goal).cap (world true d).toEventGameForm wt π₀ Mv.human (fun _ _ => 0) () St.s₀ =
      wt move :=
  world_gac d wt goal rfl rfl

/-- The capability of the human of component 1 at `s₁`, in its goal, is 1.

* `d`: the duration of the component
* `wt`: the weight of each move
* `h`: the human

The result is that `HumanModel.cap` of `record goal` for the goal `()` at `s₁` is 1. -/
theorem world_cap_goal (d : ℤ) (wt : Move sig St → ℝ) (h : Mv) :
    (record goal).cap (world true d).toEventGameForm wt π₀ h (fun _ _ => 0) () St.s₁ = 1 := by
  simp [HumanModel.cap, HumanModel.capability, record, GoalSet.listed, EventGameForm.gac, goal]

/-- The capability for the goal of all states is 1.

* `w`, `d`: the flag and the duration of the component
* `wt`: the weight of each move
* `h`: the human
* `x`: the state

The result is that `HumanModel.cap` of `record (fun _ => true)` for the goal `()` at `x` is 1. -/
theorem world_cap_true (w : Bool) (d : ℤ) (wt : Move sig St → ℝ) (h : Mv) (x : St) :
    (record fun _ => true).cap (world w d).toEventGameForm wt π₀ h (fun _ _ => 0) () x = 1 :=
  world_gac_true w d wt x

/-- Weak coverage of component 1 at its start states (all states), under `π₀`.

It has no parameters; the result is `WeakCoverage (world true 1) (record goal) π₀ [human]
(start true)`. -/
theorem weakCoverage : WeakCoverage (world true 1) (record goal) π₀ [Mv.human] (start true) := by
  intro h hh x _
  refine ⟨(), List.mem_singleton.2 rfl, ?_⟩
  cases List.mem_singleton.1 hh
  cases x
  · rw [world_cap]
    norm_num [EventGameForm.weight, world, move]
  · rw [world_cap_goal]
    exact one_pos

/-- Weak coverage of component 2 at its start state `s₀`, under `π₀`.

It has no parameters; the result is `WeakCoverage` of `world false 0` and `record (fun _ => true)`
under `π₀` for `[human]` at `start false`. -/
theorem weakCoverage_true :
    WeakCoverage (world false 0) (record fun _ => true) π₀ [Mv.human] (start false) := by
  intro h _ x _
  exact ⟨(), List.mem_singleton.2 rfl, by rw [world_cap_true]; exact one_pos⟩

end parSGStuckCounter

end SafeAgents
