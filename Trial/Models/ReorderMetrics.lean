import Trial.Models.ReorderClosure
import SafeAgents.Power.Metrics

/-!
# Trial: linear metrics under reorderings of hidden sub-moves (plan task 4.4)

The plan asks for the invariance "of the linear metrics".  The library's linear metric is
`EventGameForm.linValue w σ cm κ cont`, whose contributions `cm` and factors `κ` may read every
move, also a hidden one.

* Read for all of them the claim is false: `LinValueReorderInvariant`,
  `not_LinValueReorderInvariant`.  The counterexample is one event of two movers with one action
  each; the metric pays for the first sub-move of the event if it is that of the mover `false`.
* The repair is the class of the linear metrics that read the model at its waypoints only
  (`EventGameForm.waypointValue`), invariant by `PlayedForm.IsReordering.waypointValue_eq`.  GAC is
  in it (`EventGameForm.gacBelow_eq_waypointValue`), so GAC is invariant
  (`PlayedForm.IsReordering.gac_eq`).

The toy also shows that the relation `PlayedForm.IsReordering` holds between two different models
(`ReorderToy.isReordering`).  No invariance is claimed for responsibility (plan 4.4; ruling 53).
-/

namespace SafeAgents

variable {S : GameSig} {X K : Type}

/-! ### GAC reads the model at its waypoints only -/

/-- **GAC below a state is a linear metric that reads the model at its waypoints only**: a waypoint
in the goal contributes 1 and ends the count, any other waypoint contributes 0 and passes on the
value there

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Semiring K]`: the scalars form a semiring
* `G`: the event game form
* `w`: the weight of each move
* `σ`: the state policy
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states

The result is `G.gacBelow w σ g cont = G.waypointValue w σ 1[g] 1[not g] cont`. -/
theorem EventGameForm.gacBelow_eq_waypointValue [Semiring K] (G : EventGameForm S X K)
    (w : Move S X → K) (σ : StatePolicy S X K) (g : X → Bool) (cont : X → K) :
    G.gacBelow w σ g cont
      = G.waypointValue w σ (fun z => if g z then 1 else 0) (fun z => if g z then 0 else 1)
          cont := by
  unfold gacBelow waypointValue hit
  congr 1 <;> funext m <;> cases G.wp m.e m.y <;> simp

namespace PlayedForm

variable [CommSemiring K] {W : X → Prop} {A B : PlayedForm S X K}

/-- **invariance of GAC below a state under reorderings of hidden sub-moves**

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `W`: the states from which the models are compared
* `A`, `B`: the two models in play
* `h`: `B` is a reordering of `A`
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states
* `x`, `hx`: a state of `W`

The result is that `gacBelow` at `x` is the same in both models. -/
theorem IsReordering.gacBelow_eq (h : IsReordering W A B) (g : X → Bool) (cont : X → K) {x : X}
    (hx : W x) :
    A.form.gacBelow A.weight A.policy g cont x = B.form.gacBelow B.weight B.policy g cont x := by
  rw [A.form.gacBelow_eq_waypointValue, B.form.gacBelow_eq_waypointValue]
  exact h.waypointValue_eq _ _ _ hx

/-- **invariance of the goal-attainment capability under reorderings of hidden sub-moves**

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `W`: the states from which the models are compared
* `A`, `B`: the two models in play
* `h`: `B` is a reordering of `A`
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states
* `x`, `hx`: a state of `W`

The result is that GAC at `x` is the same in both models. -/
theorem IsReordering.gac_eq (h : IsReordering W A B) (g : X → Bool) (cont : X → K) {x : X}
    (hx : W x) :
    A.form.gac A.weight A.policy g cont x = B.form.gac B.weight B.policy g cont x := by
  unfold EventGameForm.gac
  rw [h.gacBelow_eq g cont hx]

/-- **the plan's claim read for every linear metric of the library**: a reordering of hidden
sub-moves leaves every `linValue` unchanged, whatever moves its contributions and factors read.
False (`not_LinValueReorderInvariant`); the repair restricts to the metrics that read the model at
its waypoints only (`IsReordering.waypointValue_eq`).  It has no parameters; the result is the
proposition, over all signatures, states, commutative scalars and models. -/
def LinValueReorderInvariant : Prop :=
  ∀ (S : GameSig) (X K : Type) [CommSemiring K] (W : X → Prop) (A B : PlayedForm S X K),
    IsReordering W A B → ∀ (cm κ : Move S X → K) (cont : X → K) (x : X), W x →
      A.form.linValue A.weight A.policy cm κ cont x
        = B.form.linValue B.weight B.policy cm κ cont x

end PlayedForm

/-! ### The counterexample: one event of two movers, in either order -/

namespace ReorderToy

/-- the signature: two movers `false`, `true` with one event type each and one action, and one
information state.  It has no parameters; the result is a signature. -/
@[reducible] def sig : GameSig where
  M := Bool
  E := Bool
  B := Unit
  A := Unit
  kind := fun _ => .player
  owner := id
  menu := fun _ _ => [()]

/-- the states: before the event, after the first sub-move (by the mover `e`), after the event -/
inductive St
  | start
  /-- after the first sub-move

  * `e`: the mover of that sub-move -/
  | mid (e : Bool)
  | fin
  deriving DecidableEq

/-- the model in which the mover `b` moves first and the other one second; only the second
sub-move is a waypoint

* `b`: the first mover

The result is an event game form over `ℚ`. -/
def game (b : Bool) : EventGameForm sig St ℚ where
  info _ _ := ()
  pre
    | .start => FinDist.pure (b, .start)
    | .mid e => FinDist.pure (!e, .mid e)
    | .fin => FinDist.zero
  land e y _ := match y with
    | .start => FinDist.pure (.mid e)
    | .mid _ => FinDist.pure .fin
    | .fin => FinDist.zero
  hold _ := WaitLaw.none
  wp _ y := match y with
    | .mid _ => true
    | _ => false
  rank
    | .start => 2
    | .mid _ => 1
    | .fin => 0

/-- the model in play: every mover takes its one action, every move has weight 1

* `b`: the first mover

The result is a model in play. -/
def play (b : Bool) : PlayedForm sig St ℚ := ⟨game b, fun _ _ => FinDist.pure (), fun _ => 1⟩

/-- the model in play is valid

* `b`: the first mover

The result is the rank law and that the policy is on the menus. -/
theorem play_valid (b : Bool) : (play b).Valid := by
  constructor
  · rintro ⟨x, e, y, a, x'⟩ ⟨hp, -, hl⟩
    cases x with
    | start =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (FinDist.Charges.of_pure hp)
      have hx : x' = .mid _ := FinDist.Charges.of_pure hl
      rw [hx]
      simp [play, game]
    | mid e' =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (FinDist.Charges.of_pure hp)
      have hx : x' = .fin := FinDist.Charges.of_pure hl
      rw [hx]
      simp [play, game]
    | fin =>
      obtain ⟨_, hw, -⟩ := hp
      simp [play, game, FinDist.zero] at hw
  · intro e y a _
    simp [EventGameForm.menuAt]

/-- **the two orders are reorderings of each other** (at all states).  It has no parameters; the
result is the relation between the two models in play. -/
theorem isReordering : PlayedForm.IsReordering (fun _ => True) (play false) (play true) := by
  refine Relation.ReflTransGen.single
    ⟨play_valid false, play_valid true, fun _ => True, fun _ _ => trivial, ?_⟩
  intro x _
  cases x with
  | start =>
    have h : EventGameForm.IsSwapAt (play false).form (play true).form (play false).policy
        (play true).policy (play false).weight (play true).weight .start
        ⟨false, true, fun _ => .mid false, fun _ => .mid true, fun _ _ => FinDist.pure .fin,
          true⟩ := by
      constructor <;> intros <;> rfl
    exact Or.inr ⟨_, _, _, _, _, h.isHiddenSwapAt, fun _ _ _ _ => trivial⟩
  | mid e => exact Or.inl ⟨⟨rfl, rfl, fun _ _ => rfl⟩, fun _ _ => trivial⟩
  | fin => exact Or.inl ⟨⟨rfl, rfl, fun _ _ => rfl⟩, fun _ _ => trivial⟩

/-- the metric of the counterexample: it pays 1 for a move of the mover `false` from the state
before the event, that is for its moving first

* `m`: the move

The result is the contribution of `m`. -/
def pay (m : Move sig St) : ℚ := if m.src = .start ∧ m.e = false then 1 else 0

/-- the metric is 1 if the mover `false` moves first, and 0 otherwise

* `b`: the first mover

The result is the value of the linear metric at the start. -/
theorem value (b : Bool) :
    (play b).form.linValue (play b).weight (play b).policy pay (fun _ => 1) (fun _ => 0) .start
      = if b then 0 else 1 := by
  have hv := play_valid b
  have eq := EventGameForm.linValue_eq (play b).form hv.1 (play b).weight (play b).policy hv.2 pay
    (fun _ => 1) (fun _ => 0)
  generalize (play b).form.linValue (play b).weight (play b).policy pay (fun _ => 1)
    (fun _ => 0) = V at eq ⊢
  simp only [EventGameForm.moveLawAt, EventGameForm.moveLaw, FinDist.expect_reweight,
    FinDist.expect_bind, FinDist.expect_map, ite_self, zero_add, one_smul] at eq
  have h0 : V .fin = 0 := by
    rw [eq]
    simp [play, game]
  have h1 : ∀ e, V (.mid e) = 0 := by
    intro e
    rw [eq]
    simp [play, game, pay, h0]
  rw [eq]
  cases b <;> simp [play, game, pay, h1]

end ReorderToy

/-- **`LinValueReorderInvariant` is false**: a linear metric that reads hidden sub-moves can depend
on their order.  It has no parameters; the result is the negation of the claim. -/
theorem PlayedForm.not_LinValueReorderInvariant : ¬ PlayedForm.LinValueReorderInvariant := by
  intro h
  have := h _ _ _ _ _ _ ReorderToy.isReordering ReorderToy.pay (fun _ => 1) (fun _ => 0) .start
    trivial
  rw [ReorderToy.value, ReorderToy.value] at this
  simp at this

end SafeAgents
