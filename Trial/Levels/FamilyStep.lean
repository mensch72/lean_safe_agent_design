import Trial.Levels.Family
import SafeAgents.Core.Fin

/-!
# Trial: where the readings of a family come from (plan task 6.1): game forms, states and steps

`Family.lean` starts from what a linear quantity reads of a model. This file says how a model gives
such a reading, and how a hand-over can be attached to a step instead of a state.

* `EventGameForm.part`: the reading of a game form by a linear metric (`EventGameForm.linValue`)
  with a state policy. `EventGameForm.part_isValue`: the metric's own value function, with the
  inputs as its continuation values, is a value of the reading. So several game forms, each with
  its own weights, policy, meaning of the goal and exits, make a `ModelFamily`, and nothing new is
  asked of a game form.
* `stepPart`: the reading in which every step under one action is a place of its own. A link from a
  step (the coarse model says *that* the robot fetches the cup, the finer one *how*;
  `notes/model-families.md`, Section 6) is a hand-over at such a place. `stepPart_isValue_iff`:
  the steps as places change no value.
-/

namespace SafeAgents

/-! ## The reading of a game form -/

section Form

variable {S : GameSig} {X K D V : Type} [Semiring K] [AddCommMonoid V] [Module K V]

/-- **What a linear metric reads from a game form**, under a state policy.

Choice: at an end of play the model says by `out` whether its description ends there (an exit of
the model, where the value is an input) or the world does (then the quantity collects `fin`).

* `S`, `X`, `K`, `D`, `V`: signature, states, scalars, laws of waiting times, values (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: the values form a module over the scalars
* `G`: the game form
* `w`: the weight of each move, for example its discounting
* `σ`: the state policy of all players
* `cm`, `κ`: the contribution and the factor of each move, as in `EventGameForm.linValue`
* `out`: at which ends of play the description of the model ends
* `fin`: what the quantity collects at the other ends of play

The result is the reading: exits, payments and weighted moves. -/
noncomputable def EventGameForm.part (G : EventGameForm S X K D) (w : Move S X → K)
    (σ : StatePolicy S X K) (cm : Move S X → V) (κ : Move S X → K) (out : X → Bool)
    (fin : X → V) : PartModel K V X where
  exit x := G.isTerminal x && out x
  pay := G.linConst σ (fun m => w m • cm m) fin
  kern := (G.linKernel σ fun m => w m * κ m).toKern

/-- **The metric's value is a value of the reading**, with the inputs as continuation values at the
exits of the model.

* `S`, `X`, `K`, `D`, `V`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: as in
  `EventGameForm.part`
* `G`, `hG`: the game form; it obeys the rank law
* `w`, `cm`, `κ`, `out`, `fin`: as in `EventGameForm.part`
* `σ`, `hσ`: the state policy; it charges menu actions only
* `b`: the inputs

The result is that `G.linValue w σ cm κ cont` solves the system of the reading with the inputs `b`,
where `cont` is `b` at the exits of the model and `fin` at the other ends of play. -/
theorem EventGameForm.part_isValue {G : EventGameForm S X K D} (hG : G.RankLaw)
    (w : Move S X → K) {σ : StatePolicy S X K} (hσ : σ.OnMenu G) (cm : Move S X → V)
    (κ : Move S X → K) (out : X → Bool) (fin b : X → V) :
    (G.part w σ cm κ out fin).IsValue b
      (G.linValue w σ cm κ fun x => if out x then b x else fin x) := by
  have hr := (G.linKernel_rankDecreasing hG σ hσ fun m => w m * κ m).toKern
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hx
    have h0 : (G.pre x).entries = [] := List.isEmpty_iff.1 h1
    rw [G.linValue_eq hG w σ hσ]
    simp [h1, h2, EventGameForm.moveLawAt, EventGameForm.moveLaw, FinDist.reweight, FinDist.bind,
      FinDist.expect, h0]
  · have h1 : G.isTerminal x = true → out x = false := fun h => by
      simpa [EventGameForm.part, h] using hx
    unfold EventGameForm.linValue
    conv_lhs => rw [linSolve_eq hr]
    show _ + _ = G.linConst σ (fun m => w m • cm m) fin x + _
    congr 1
    unfold EventGameForm.linConst
    cases h : G.isTerminal x with
    | true => simp [h1 h]
    | false => rfl

end Form

/-! ## Steps as places -/

section Step

variable {K V X A : Type} [Semiring K] [AddCommMonoid V] [Module K V]

/-- **The reading by states and steps**: from a state the behaviour draws an action, which leads for
nothing to the place *this state, this action*; the step under the action starts there. A hand-over
can be attached to such a place: the finer model then says how the action is done.

* `K`, `V`, `X`, `A`: the scalars, the values, the states and the actions (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`: the arithmetic of the weights and of the values
* `ex`: the exits
* `π`: the behaviour, a law on the actions at each state
* `pay`, `kern`: the payment and the weighted moves of the step under each action

The result is a reading with the states and the steps as places. -/
noncomputable def stepPart (ex : X → Bool) (π : X → Meas K A) (pay : X → A → V)
    (kern : X → A → Meas K X) : PartModel K V (X ⊕ X × A) where
  exit := Sum.elim ex fun _ => false
  pay := Sum.elim (fun _ => 0) fun p => pay p.1 p.2
  kern := Sum.elim (fun x => Meas.map (fun a => Sum.inr (x, a)) (π x))
    fun p => Meas.map Sum.inl (kern p.1 p.2)

/-- **The steps as places change no value**: a function solves the reading by states and steps
exactly if on the states it solves the reading in which the steps are averaged by the behaviour, and
its value of a step is the payment and the mean over the landings of the step.

* `K`, `V`, `X`, `A`: the scalars, the values, the states, the actions (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `K` is a semiring; the elements of `V` can be
  added; vectors with scalars
* `K`, `V`, `X`, `A` and their instances: as in `stepPart`, with `[Module K V]`: the values form a
  module over the scalars
* `ex`, `π`, `pay`, `kern`: as in `stepPart`
* `b`, `v`: the inputs, read at the exits, and the candidate value

The result is the equivalence. -/
theorem stepPart_isValue_iff (ex : X → Bool) (π : X → Meas K A) (pay : X → A → V)
    (kern : X → A → Meas K X) (b v : X ⊕ X × A → V) :
    (stepPart ex π pay kern).IsValue b v ↔
      (PartModel.mk ex (fun x => Meas.expect (π x) (pay x))
        fun x => Meas.bind (π x) (kern x)).IsValue (fun x => b (Sum.inl x))
          (fun x => v (Sum.inl x)) ∧
      ∀ x a, v (Sum.inr (x, a)) = pay x a + Meas.expect (kern x a) fun y => v (Sum.inl y) := by
  have key : (∀ x a, v (Sum.inr (x, a)) =
      pay x a + Meas.expect (kern x a) fun y => v (Sum.inl y)) → ∀ x,
      Meas.expect (Meas.map (fun a => (Sum.inr (x, a) : X ⊕ X × A)) (π x)) v =
        Meas.expect (π x) (pay x) + Meas.expect (Meas.bind (π x) (kern x))
          fun y => v (Sum.inl y) := fun h x => by
    rw [Meas.expect_map, Meas.expect_bind, ← Meas.expect_add_fun]
    exact Meas.expect_congr fun a _ => h x a
  constructor
  · intro h
    have hs : ∀ x a, v (Sum.inr (x, a)) =
        pay x a + Meas.expect (kern x a) fun y => v (Sum.inl y) := fun x a => by
      refine (h.move (Sum.inr (x, a)) rfl).trans ?_
      show pay x a + Meas.expect (Meas.map Sum.inl (kern x a)) v = _
      rw [Meas.expect_map]
    refine ⟨⟨fun x hx => h.stop (Sum.inl x) hx, fun x hx => ?_⟩, hs⟩
    refine (h.move (Sum.inl x) hx).trans ?_
    show 0 + Meas.expect (Meas.map (fun a => Sum.inr (x, a)) (π x)) v = _
    rw [zero_add, key hs]
  · rintro ⟨h, hs⟩
    refine ⟨?_, ?_⟩
    · rintro (x | p) hx
      · exact h.stop x hx
      · exact absurd hx Bool.false_ne_true
    · rintro (x | ⟨x, a⟩) hx
      · show v (Sum.inl x) = 0 + Meas.expect (Meas.map (fun a => Sum.inr (x, a)) (π x)) v
        rw [zero_add, key hs]
        exact h.move x hx
      · show v (Sum.inr (x, a)) = pay x a + Meas.expect (Meas.map Sum.inl (kern x a)) v
        rw [hs, Meas.expect_map]

end Step

end SafeAgents
