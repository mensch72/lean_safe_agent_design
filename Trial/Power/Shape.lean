import SafeAgents.Power.Metrics
import SafeAgents.Bridges.Mathlib
import Trial.Models.Discount
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Trial: Tests that metrics can be written as recursions on event game forms

The specification is `notes/power-axiomatics.md`, Section 6.5, tests (S1) to (S5).  Every
definition here is a shape test, not a definition of a metric; Phase A of Stage 3 does not use
them.  The file changes nothing in the core and has no `sorry`.  A test *passes* if its statements
are written and proved against the core as it is.

* **(S1) Holding times: pass.**  `timeIntegral` (the expected discounted time integral of a
  function of the state; a move contributes `ℓ (G.hold m) • f m.src` and passes on with the
  factor `G.weight δ m`) is `Staged.linear`; locality, the defining equation and uniqueness are
  proved for every type `D` of laws, and the move's timing is read through `hold` only.  For both
  families of laws the discounted length of a fixed wait is the integral of `exp (−ω t)` over
  `[0, d]` (`waitLaw_length_fixed`, `laplaceLength_fixedWait`).  With the time in the state and
  instantaneous sub-moves, the weight of a move is the factor of the time that passes in it
  (`weight_timeInState`, which needs only `χ 0 = 1`), and the weight of a history the factor of
  the time from its start to its end state (`historyWeight_timeInState`).
* **(S2a) The positive form: pass.**  `eventSum` is `Staged.linear`.
* **(S2b) The logarithmic form: pass**, for a corrected reading.  `logEventSum` is a staged
  recursion with values in ℝ whose draw stage (`−logb 2`) is not linear.  Its value is `−logb 2`
  of `f x` plus the value of (S2a), the expected sum with the start state included, which `f > 0`
  makes positive (`logEventSum_value`).  `−logb 2` of the value of (S2a) alone cannot be the value
  of such a recursion: that value is 0 at terminal states, and `−logb 2 0 = −logb 2 1 = 0`.
* **(S2c) Natural ρ = 2: pass.**  `momentPair` (values in `K × K`, the second component reads the
  first, a second weight `w₂` of the same law) is local, has its defining equation, and its first
  component is the value of (S2a) (`momentPair_fst`).  It needs nothing of the model beyond
  `hold`.
* **(S3) Cells that depend on the path: pass.**  `autoCap` (values in `Q → K`, no product of the
  form with the automaton) is local, has its defining equation and is unique.  The automaton of a
  sequence goal gives `seqCap` (`autoCap_seq`); the waypoints reached so far give every goal that
  is a set of finite waypoint sequences (`listCap`).
* **(S4) A decision rule that reads the state: pass.**  The policy of a rule (`rulePolicy`) is an
  argument of `Staged.linear` like every state policy, also combined with the others' policies
  (`rulePolicy_linear_local`); it reads the information states if the rule reads the values on
  the menu only and the values read the information states (`rulePolicy_readsInfo`).  On the form
  `ExS4` it does not, so it is the lift of no joint policy (`ExS4.pol_not_lift`), while the
  linear value under it is defined and computed (`ExS4.pol_value`).
* **(S5) The joint recursion of decision 13: pass.**  `joint` is local given the two hypotheses on
  the rule (`RuleOnList`, `RuleMenuLocal`) and the believed behaviour on the menu (`joint_local`);
  defining equations by component (`joint_eq_cap`, `joint_eq_agg`: at each source a linear step
  under the induced rule at that source) and uniqueness (`joint_unique`).  If the scores do not
  depend on the source (`ScoreSourceBlind`; sufficient: `scoreSourceBlind_of`), the induced rule is
  a state policy (`inducedRule_eq_policy`), each capability component is a `Staged.linear` value
  under the combined policy (`joint_cap_linear`), and the aggregate is its contribution at the
  state plus such a value (`joint_agg_linear`).  On the form `ExS5` the scores depend on the source
  and the induced rule is no state policy (`ExS5.induced_not_statePolicy`), while the joint
  recursion stays local (`ExS5.spec_local`).  The operator that the plan expected to be not local
  is local under the two hypotheses on the rule; what depends on the source is the induced rule.
-/

namespace SafeAgents

namespace Shape

open EventGameForm

variable {S : GameSig} {X K D : Type}

/-! ### Auxiliary lemmas -/

section Aux

variable {α V W : Type}

/-- auxiliary: the expectation of the first component of a pair.

* `K`: the scalars
* `α`: the outcomes
* `V`, `W`: the two types of values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `[AddCommMonoid W]`, `[Module K W]`: `V` and
  `W` are modules over the semiring `K`
* `d`: the distribution
* `F`: the function, with values in `V × W`

The result: the first component of the expectation of `F` under `d` is the expectation of the
first component of `F`. -/
theorem expect_fst [Semiring K] [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]
    (d : FinDist K α) (F : α → V × W) : (d.expect F).1 = d.expect fun a => (F a).1 := by
  obtain ⟨l⟩ := d
  simp only [FinDist.expect]
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.sum_cons, Prod.fst_add, Prod.smul_fst, ih]

/-- auxiliary: the expectation of the second component of a pair.

* `K`: the scalars
* `α`: the outcomes
* `V`, `W`: the two types of values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `[AddCommMonoid W]`, `[Module K W]`: `V` and
  `W` are modules over the semiring `K`
* `d`: the distribution
* `F`: the function, with values in `V × W`

The result: the second component of the expectation of `F` under `d` is the expectation of the
second component of `F`. -/
theorem expect_snd [Semiring K] [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]
    (d : FinDist K α) (F : α → V × W) : (d.expect F).2 = d.expect fun a => (F a).2 := by
  obtain ⟨l⟩ := d
  simp only [FinDist.expect]
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.sum_cons, Prod.snd_add, Prod.smul_snd, ih]

/-- auxiliary: the expectation of a function, applied at a point.

* `K`: the scalars
* `α`: the outcomes
* `[Semiring K]`: the scalars form a semiring
* `Q`: the points
* `d`: the distribution
* `F`: the function, with values in `Q → K`
* `q`: the point

The result: the expectation of `F` under `d`, at `q`, is the expectation of `F a q`. -/
theorem expect_apply [Semiring K] {Q : Type} (d : FinDist K α) (F : α → Q → K) (q : Q) :
    d.expect F q = d.expect fun a => F a q := by
  obtain ⟨l⟩ := d
  simp only [FinDist.expect]
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply, ih]

/-- auxiliary: the expectation of a non-negative function under non-negative weights.

* `K`: the scalars
* `α`: the outcomes
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `d`: the distribution
* `hd`: the hypothesis that the weights of `d` are not negative
* `f`: the function
* `hf`: the hypothesis that `f` is not negative

The result: `0 ≤ d.expect f`. -/
theorem expect_nonneg' [Semiring K] [PartialOrder K] [IsOrderedRing K] (d : FinDist K α)
    (hd : d.NonNeg) {f : α → K} (hf : ∀ a, 0 ≤ f a) : 0 ≤ d.expect f := by
  unfold FinDist.expect
  refine List.sum_nonneg fun z hz => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
  rw [smul_eq_mul]
  exact mul_nonneg (hd p hp) (hf p.1)

/-- auxiliary: the expectation under the law of one move, stage by stage.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `G`: the event game form
* `σ`: the state policy of all movers
* `x`: the state
* `F`: the function of the move, with values in `V`

The result: the expectation of `F` under the law of the move from `x` is the expectation, over
the draw `(e, y)`, the action `a` under `σ e y` and the landing state `x'`, of
`F ⟨x, e, y, a, x'⟩`. -/
theorem expect_moveLaw [Semiring K] [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (x : X) (F : Move S X → V) :
    (G.moveLaw σ x).expect F = (G.pre x).expect fun p => (σ p.1 p.2).expect fun a =>
      (G.land p.1 p.2 a).expect fun x' => F ⟨x, p.1, p.2, a, x'⟩ := by
  simp only [EventGameForm.moveLaw, FinDist.expect_bind, FinDist.expect_map]

/-- auxiliary: the one-step operator of the linear staged recursion, by the law of one move.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `G`: the event game form
* `σ`: the state policy of all movers
* `cm`: the contribution of each move
* `κ`: the factor of each move on the value of its landing state
* `cont`: the continuation value at terminal states
* `x`: the state
* `v`: the values of the landing states

The result: the one-step operator of `Staged.linear G σ cm κ cont` at `x` is `cont x` at a
terminal state, plus the expectation of `cm m + κ m • v m.dst` under the law of the move from
`x`. -/
theorem linear_step_eq [Semiring K] [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (cm : Move S X → V) (κ : Move S X → K) (cont : X → V) (x : X)
    (v : X → V) :
    (Staged.linear G σ cm κ cont).step x v
      = (if G.isTerminal x then cont x else 0)
        + (G.moveLaw σ x).expect fun m => cm m + κ m • v m.dst := by
  rw [expect_moveLaw]
  rfl

/-- auxiliary: the defining equation of the linear staged recursion, by the law of one move.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `G`: the event game form
* `hG`: the rank law of `G` (`RankLaw`): every move lowers the rank
* `σ`: the state policy of all movers
* `hσ`: the hypothesis that `σ` charges only actions on the menu (`OnMenu`)
* `cm`: the contribution of each move
* `κ`: the factor of each move on the value of its landing state
* `cont`: the continuation value at terminal states
* `bot`: the starting values of the recursion (irrelevant under the rank law)
* `x`: the state

The result: the value at `x` is `cont x` at a terminal state, plus the expectation of
`cm m + κ m • (value at m.dst)` under the law of the move from `x`. -/
theorem linear_value_eq [Semiring K] [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D)
    (hG : G.RankLaw) (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (cm : Move S X → V)
    (κ : Move S X → K) (cont : X → V) (bot : X → V) (x : X) :
    (Staged.linear G σ cm κ cont).value bot x
      = (if G.isTerminal x then cont x else 0)
        + (G.moveLaw σ x).expect fun m =>
            cm m + κ m • (Staged.linear G σ cm κ cont).value bot m.dst := by
  rw [Staged.value_eq hG (Staged.linear_local G σ hσ cm κ cont) bot x, linear_step_eq]

/-- auxiliary: uniqueness for the linear staged recursion, by the law of one move.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `G`: the event game form
* `hG`: the rank law of `G` (`RankLaw`): every move lowers the rank
* `σ`: the state policy of all movers
* `hσ`: the hypothesis that `σ` charges only actions on the menu (`OnMenu`)
* `cm`: the contribution of each move
* `κ`: the factor of each move on the value of its landing state
* `cont`: the continuation value at terminal states
* `bot`: the starting values of the recursion (irrelevant under the rank law)
* `v`: the candidate value function
* `hv`: the hypothesis that `v` satisfies the defining equation of `linear_value_eq` at every state

The result: `v` is the value of `Staged.linear G σ cm κ cont`. -/
theorem linear_value_unique [Semiring K] [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (hG : G.RankLaw) (σ : StatePolicy S X K) (hσ : σ.OnMenu G)
    (cm : Move S X → V) (κ : Move S X → K) (cont : X → V) (bot : X → V) (v : X → V)
    (hv : ∀ x, v x = (if G.isTerminal x then cont x else 0)
        + (G.moveLaw σ x).expect fun m => cm m + κ m • v m.dst) :
    v = (Staged.linear G σ cm κ cont).value bot :=
  Staged.value_unique hG (Staged.linear_local G σ hσ cm κ cont) bot v fun x => by
    rw [linear_step_eq]
    exact hv x

/-- auxiliary: replacing the policies of a group keeps a state policy on the menu.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Zero K]`: the zero weight
* `G`: the event game form
* `σ`, `σ'`: the two state policies
* `hσ`, `hσ'`: the hypotheses that both are on the menu (`OnMenu`)
* `g`: the group whose policies are replaced

The result: `σ.updateGroup g σ'`, `σ` with the policies of the members of `g` taken from `σ'`, is
on the menu. -/
theorem updateGroup_onMenu [Zero K] {G : EventGameForm S X K D} {σ σ' : StatePolicy S X K}
    (hσ : σ.OnMenu G) (hσ' : σ'.OnMenu G) (g : S.M → Bool) : (σ.updateGroup g σ').OnMenu G := by
  intro e y a ha
  unfold StatePolicy.updateGroup at ha
  split_ifs at ha
  · exact hσ' e y a ha
  · exact hσ e y a ha

end Aux

/-! ### (S1) Holding times -/

section S1

variable [Semiring K] {V : Type} [AddCommMonoid V] [Module K V]

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S1) The expected discounted
time integral of a function `f` of the state, for a weight `δ` and a discounted length `ℓ` of a
law of a waiting time: during the wait of a move the world is in the source state, so the move
contributes `ℓ (G.hold m) • f m.src` and passes on the value of its landing state with the factor
`G.weight δ m`; `cont` is the value at terminal states.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `V`: the values (a module over `K`)
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the event game form
* `δ`: the weight of a law of waiting times (the factor of the wait)
* `ℓ`: the discounted length of a law of waiting times
* `σ`: the state policy of all movers
* `f`: the function of the state that is integrated over time
* `cont`: the continuation value at terminal states

The result is the staged recursion `Staged.linear G σ (fun m => ℓ (G.hold m) • f m.src) (G.weight
δ) cont`, with values in `V`. -/
def timeIntegral (G : EventGameForm S X K D) (δ ℓ : D → K) (σ : StatePolicy S X K) (f : X → V)
    (cont : X → V) : Staged G V V V :=
  Staged.linear G σ (fun m => ℓ (G.hold m) • f m.src) (G.weight δ) cont

/-- (S1) locality of the time integral.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `V`: the values (a module over `K`)
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the event game form
* `δ`: the weight of a law of waiting times (the factor of the wait)
* `ℓ`: the discounted length of a law of waiting times
* `σ`: the state policy of all movers
* `hσ`: the hypothesis that `σ` charges only actions on the menu (`OnMenu`)
* `f`: the function of the state that is integrated over time
* `cont`: the continuation value at terminal states

The result: the time integral is local (`Staged.Local`). -/
theorem timeIntegral_local (G : EventGameForm S X K D) (δ ℓ : D → K) (σ : StatePolicy S X K)
    (hσ : σ.OnMenu G) (f cont : X → V) : (timeIntegral G δ ℓ σ f cont).Local :=
  Staged.linear_local G σ hσ _ _ cont

/-- (S1) the defining equation of the time integral: only `hold` is read of the move's timing.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `V`: the values (a module over `K`)
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the event game form
* `hG`: the rank law of `G` (`RankLaw`): every move lowers the rank
* `δ`: the weight of a law of waiting times (the factor of the wait)
* `ℓ`: the discounted length of a law of waiting times
* `σ`: the state policy of all movers
* `hσ`: the hypothesis that `σ` charges only actions on the menu (`OnMenu`)
* `f`: the function of the state that is integrated over time
* `cont`: the continuation value at terminal states
* `bot`: the starting values of the recursion (irrelevant under the rank law)
* `x`: the state

The result: the value at `x` is `cont x` at a terminal state, plus the expectation of
`ℓ (G.hold m) • f m.src + G.weight δ m • (value at m.dst)` under the law of the move from `x`. -/
theorem timeIntegral_eq (G : EventGameForm S X K D) (hG : G.RankLaw) (δ ℓ : D → K)
    (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (f cont : X → V) (bot : X → V) (x : X) :
    (timeIntegral G δ ℓ σ f cont).value bot x
      = (if G.isTerminal x then cont x else 0)
        + (G.moveLaw σ x).expect fun m =>
            ℓ (G.hold m) • f m.src
              + G.weight δ m • (timeIntegral G δ ℓ σ f cont).value bot m.dst :=
  linear_value_eq G hG σ hσ _ _ cont bot x

/-- (S1) uniqueness of the time integral.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `V`: the values (a module over `K`)
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the event game form
* `hG`: the rank law of `G` (`RankLaw`): every move lowers the rank
* `δ`: the weight of a law of waiting times (the factor of the wait)
* `ℓ`: the discounted length of a law of waiting times
* `σ`: the state policy of all movers
* `hσ`: the hypothesis that `σ` charges only actions on the menu (`OnMenu`)
* `f`: the function of the state that is integrated over time
* `cont`: the continuation value at terminal states
* `bot`: the starting values of the recursion (irrelevant under the rank law)
* `v`: the candidate value function
* `hv`: the hypothesis that `v` satisfies the defining equation of `timeIntegral_eq` at every state

The result: `v` is the value of the time integral. -/
theorem timeIntegral_unique (G : EventGameForm S X K D) (hG : G.RankLaw) (δ ℓ : D → K)
    (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (f cont : X → V) (bot : X → V) (v : X → V)
    (hv : ∀ x, v x = (if G.isTerminal x then cont x else 0)
        + (G.moveLaw σ x).expect fun m => ℓ (G.hold m) • f m.src + G.weight δ m • v m.dst) :
    v = (timeIntegral G δ ℓ σ f cont).value bot :=
  linear_value_unique G hG σ hσ _ _ cont bot v hv

end S1

section S1Laws

open scoped NNReal
open MeasureTheory

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S1) The discounted length of
a law of the measure family at the rate `ω`: `(1 − laplaceWeight ω μ) / ω`.

* `ω`: the discount rate
* `μ`: the law of the waiting time, a probability measure on `ℝ≥0`

The result is the real number `(1 − laplaceWeight ω μ) / ω`. -/
noncomputable def laplaceLength (ω : ℝ) (μ : ProbabilityMeasure ℝ≥0) : ℝ :=
  (1 - laplaceWeight ω μ) / ω

/-- auxiliary: the integral of `exp (−ω t)` over `[0, d]`.

* `ω`: the rate
* `hω`: the hypothesis `ω ≠ 0`
* `d`: the upper end of the interval

The result: the integral of `exp (−ω t)` over `t` from 0 to `d` is `(1 − exp (−ω d)) / ω`. -/
theorem integral_exp_neg_mul {ω : ℝ} (hω : ω ≠ 0) (d : ℝ) :
    ∫ t in (0 : ℝ)..d, Real.exp (-(ω * t)) = (1 - Real.exp (-(ω * d))) / ω := by
  have h : (fun t => Real.exp (-(ω * t))) = fun t => Real.exp (-ω * t) := by
    funext t; rw [neg_mul]
  rw [h, intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.2 hω), integral_exp,
    mul_zero, Real.exp_zero, smul_eq_mul, neg_mul]
  field_simp
  ring

/-- (S1) the finite family: with `χ = expFactor ω` and `ω ≠ 0`, the discounted length of a fixed
wait `d` is the integral of `exp (−ω t)` over `[0, d]` (for every `d`, not only `d ≥ 0`).

* `ω`: the discount rate
* `hω`: the hypothesis `ω ≠ 0`
* `d`: the duration of the fixed wait

The result: `WaitLaw.length ω (expFactor ω) (WaitLaw.fixed d)` is the integral of `exp (−ω t)`
over `t` from 0 to `d`. -/
theorem waitLaw_length_fixed {ω : ℝ} (hω : ω ≠ 0) (d : ℝ) :
    WaitLaw.length ω (expFactor ω) (WaitLaw.fixed d) = ∫ t in (0 : ℝ)..d, Real.exp (-(ω * t)) := by
  rw [WaitLaw.length, WaitLaw.discount_fixed, integral_exp_neg_mul hω, expFactor]

/-- (S1) the measure family: for `ω ≠ 0`, the discounted length of a fixed wait `d` is the
integral of `exp (−ω t)` over `[0, d]`.

* `ω`: the discount rate
* `hω`: the hypothesis `ω ≠ 0`
* `d`: the duration of the fixed wait, in `ℝ≥0`

The result: `laplaceLength ω (ProbabilityMeasure.fixedWait d)` is the integral of `exp (−ω t)`
over `t` from 0 to `d`. -/
theorem laplaceLength_fixedWait {ω : ℝ} (hω : ω ≠ 0) (d : ℝ≥0) :
    laplaceLength ω (ProbabilityMeasure.fixedWait d)
      = ∫ t in (0 : ℝ)..(d : ℝ), Real.exp (-(ω * t)) := by
  rw [laplaceLength, laplaceWeight_fixedWait, integral_exp_neg_mul hω]

end S1Laws

section S1Time

variable [CommRing K] [NoWait D]

/-- (S1) **the world time in the state**: if the time is in the state and the sub-moves take no
time, a weight with `δ (fixed d) = χ d` and `δ noWait = 1`, for `χ 0 = 1`, gives every move the
factor of the time that passes in it.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[CommRing K]`: the scalars form a commutative ring
* `[NoWait D]`: the laws of waiting times include the law `noWait` of no wait
* `G`: the event game form
* `fixed`: the law of a fixed duration
* `t`: the time at each state
* `ht`: the hypothesis that the time is in the state (`TimeInState`): a waypoint move waits
  `fixed (t dst − t src)`, a sub-move keeps the time
* `hi`: the hypothesis that sub-moves take no time (`InstantSubmoves`)
* `δ`: the weight of a law of waiting times
* `χ`: the factor of a duration
* `hδ`: the hypothesis `δ (fixed d) = χ d` for every `d`
* `hδ0`: the hypothesis `δ noWait = 1`
* `hχ0`: the hypothesis `χ 0 = 1`
* `m`: the move
* `hm`: the hypothesis that `m` is a move of `G` (`IsMove`)

The result: `G.weight δ m = χ (t m.dst − t m.src)`. -/
theorem weight_timeInState (G : EventGameForm S X K D) {fixed : K → D} {t : X → K}
    (ht : G.TimeInState fixed t) (hi : G.InstantSubmoves) {δ : D → K} {χ : K → K}
    (hδ : ∀ d, δ (fixed d) = χ d) (hδ0 : δ NoWait.noWait = 1) (hχ0 : χ 0 = 1) (m : Move S X)
    (hm : G.IsMove m) : G.weight δ m = χ (t m.dst - t m.src) := by
  cases hwp : G.wp m.e m.y
  · rw [(ht m hm).2 hwp, sub_self, hχ0, EventGameForm.weight, (hi m hm hwp).1, hδ0]
  · rw [EventGameForm.weight, (ht m hm).1 hwp, hδ]

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S1) The product of the
weights of the moves of a history.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[CommRing K]`: the scalars form a commutative ring
* `G`: the event game form
* `δ`: the weight of a law of waiting times
* `h`: the history, a list of moves

The result is the product of `G.weight δ m` over the moves `m` of `h`. -/
def historyWeight (G : EventGameForm S X K D) (δ : D → K) (h : List (Move S X)) : K :=
  (h.map (G.weight δ)).prod

/-- (S1) **the weight of a path is a function of the time that has passed**: under the
hypotheses of `weight_timeInState` and a multiplicative factor function, the product of the
weights along a history from `x₀` is the factor of the time from `x₀` to its end state.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[CommRing K]`: the scalars form a commutative ring
* `[NoWait D]`: the laws of waiting times include the law `noWait` of no wait
* `G`: the event game form
* `fixed`: the law of a fixed duration
* `t`: the time at each state
* `ht`: the hypothesis that the time is in the state (`TimeInState`): a waypoint move waits
  `fixed (t dst − t src)`, a sub-move keeps the time
* `hi`: the hypothesis that sub-moves take no time (`InstantSubmoves`)
* `δ`: the weight of a law of waiting times
* `χ`: the factor of a duration
* `hδ`: the hypothesis `δ (fixed d) = χ d` for every `d`
* `hδ0`: the hypothesis `δ noWait = 1`
* `hχ0`: the hypothesis `χ 0 = 1`
* `hχ`: the hypothesis `χ (a + b) = χ a * χ b` for all `a`, `b`
* `h`: the history, a list of moves
* `x₀`: its start state; the unnamed hypothesis after it is `G.IsHistory x₀ h`

The result: for every history `h` from a state `x₀` (`IsHistory`), `historyWeight G δ h` is
`χ (t (endState x₀ h) − t x₀)`. -/
theorem historyWeight_timeInState (G : EventGameForm S X K D) {fixed : K → D} {t : X → K}
    (ht : G.TimeInState fixed t) (hi : G.InstantSubmoves) {δ : D → K} {χ : K → K}
    (hδ : ∀ d, δ (fixed d) = χ d) (hδ0 : δ NoWait.noWait = 1) (hχ0 : χ 0 = 1)
    (hχ : ∀ a b, χ (a + b) = χ a * χ b) :
    ∀ (h : List (Move S X)) (x₀ : X), G.IsHistory x₀ h →
      historyWeight G δ h = χ (t (endState x₀ h) - t x₀)
  | [], x₀, _ => by simp [historyWeight, endState, hχ0]
  | m :: h, x₀, ⟨hs, hm, hh⟩ => by
    have ih := historyWeight_timeInState G ht hi hδ hδ0 hχ0 hχ h m.dst hh
    rw [historyWeight, List.map_cons, List.prod_cons, ← historyWeight, ih,
      weight_timeInState G ht hi hδ hδ0 hχ0 m hm, endState_cons, hs, ← hχ]
    congr 1
    ring

end S1Time

/-! ### (S2) The recursion for ρ = 1, and beyond -/

section S2a

variable [Semiring K] {V : Type} [AddCommMonoid V] [Module K V]

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S2a) The positive form, a sum
over events: every waypoint move contributes `w m • f m.dst`, and every move passes on the value
of its landing state with the factor `w m`.  The expected weighted sum of `f` over the states
reached at waypoints, the start state included, is `f x` plus the value at `x`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `V`: the values (a module over `K`)
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the event game form
* `w`: the weight of every move
* `σ`: the state policy of all movers
* `f`: the function of the state summed at the waypoints

The result is the staged recursion `Staged.linear G σ (fun m => if waypoint then w m • f m.dst
else 0) w (fun _ => 0)`, with values in `V`. -/
def eventSum (G : EventGameForm S X K D) (w : Move S X → K) (σ : StatePolicy S X K) (f : X → V) :
    Staged G V V V :=
  Staged.linear G σ (fun m => if G.wp m.e m.y then w m • f m.dst else 0) w fun _ => 0

/-- (S2a) locality.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `V`: the values (a module over `K`)
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the event game form
* `w`: the weight of every move
* `σ`: the state policy of all movers
* `hσ`: the hypothesis that `σ` charges only actions on the menu (`OnMenu`)
* `f`: the function of the state summed at the waypoints

The result: `eventSum G w σ f` is local (`Staged.Local`). -/
theorem eventSum_local (G : EventGameForm S X K D) (w : Move S X → K) (σ : StatePolicy S X K)
    (hσ : σ.OnMenu G) (f : X → V) : (eventSum G w σ f).Local :=
  Staged.linear_local G σ hσ _ _ _

/-- (S2a) the defining equation.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `V`: the values (a module over `K`)
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the event game form
* `hG`: the rank law of `G` (`RankLaw`): every move lowers the rank
* `w`: the weight of every move
* `σ`: the state policy of all movers
* `hσ`: the hypothesis that `σ` charges only actions on the menu (`OnMenu`)
* `f`: the function of the state summed at the waypoints
* `bot`: the starting values of the recursion (irrelevant under the rank law)
* `x`: the state

The result: the value at `x` is the expectation, under the law of the move from `x`, of
`w m • f m.dst` at a waypoint move (0 otherwise) plus `w m • (value at m.dst)`. -/
theorem eventSum_eq (G : EventGameForm S X K D) (hG : G.RankLaw) (w : Move S X → K)
    (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (f : X → V) (bot : X → V) (x : X) :
    (eventSum G w σ f).value bot x
      = (G.moveLaw σ x).expect fun m =>
          (if G.wp m.e m.y then w m • f m.dst else 0)
            + w m • (eventSum G w σ f).value bot m.dst := by
  rw [eventSum, linear_value_eq G hG σ hσ _ _ _ bot x, ite_self, zero_add]

/-- (S2a) uniqueness.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `V`: the values (a module over `K`)
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the event game form
* `hG`: the rank law of `G` (`RankLaw`): every move lowers the rank
* `w`: the weight of every move
* `σ`: the state policy of all movers
* `hσ`: the hypothesis that `σ` charges only actions on the menu (`OnMenu`)
* `f`: the function of the state summed at the waypoints
* `bot`: the starting values of the recursion (irrelevant under the rank law)
* `v`: the candidate value function
* `hv`: the hypothesis that `v` satisfies the defining equation of `eventSum_eq` at every state

The result: `v` is the value of `eventSum G w σ f`. -/
theorem eventSum_unique (G : EventGameForm S X K D) (hG : G.RankLaw) (w : Move S X → K)
    (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (f : X → V) (bot : X → V) (v : X → V)
    (hv : ∀ x, v x = (G.moveLaw σ x).expect fun m =>
        (if G.wp m.e m.y then w m • f m.dst else 0) + w m • v m.dst) :
    v = (eventSum G w σ f).value bot :=
  linear_value_unique G hG σ hσ _ _ _ bot v fun x => by rw [ite_self, zero_add]; exact hv x

end S2a

section S2b

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S2b) The logarithmic form,
over ℝ: a staged recursion with values in ℝ whose draw stage is not linear.  Its value at `x` is
meant to be `−logb 2` of the expected weighted sum of `f` at the waypoints, the start state
included (`f x` plus the value of (S2a)); the act and land stages carry that sum, and the land
stage recovers it from the logarithmic value of the landing state as `2 ^ (−v x')`.

* `S`, `X`, `D`: the signature, states and laws of waiting times (the scalars are ℝ)
* `G`: the event game form
* `w`: the weight of every move
* `σ`: the state policy of all movers
* `f`: the function of the state summed at the waypoints (positive where used)

The result is a staged recursion with values in ℝ at all three stages, whose draw stage takes
`−logb 2` of `f x` plus the sum carried by the act stage. -/
noncomputable def logEventSum (G : EventGameForm S X ℝ D) (w : Move S X → ℝ)
    (σ : StatePolicy S X ℝ) (f : X → ℝ) : Staged G ℝ ℝ ℝ where
  draw x q := -Real.logb 2 (f x + (G.pre x).expect fun p => q p.1 p.2)
  act _ e y q := (σ e y).expect q
  land x e y a v := (G.land e y a).expect fun x' =>
    w ⟨x, e, y, a, x'⟩ * (if G.wp e y then (2 : ℝ) ^ (-v x') else (2 : ℝ) ^ (-v x') - f x')

/-- (S2b) locality.

* `S`, `X`, `D`: the signature, states and laws of waiting times (the scalars are ℝ)
* `G`: the event game form
* `w`: the weight of every move
* `σ`: the state policy of all movers
* `hσ`: the hypothesis that `σ` charges only actions on the menu (`OnMenu`)
* `f`: the function of the state summed at the waypoints

The result: `logEventSum G w σ f` is local (`Staged.Local`). -/
theorem logEventSum_local (G : EventGameForm S X ℝ D) (w : Move S X → ℝ) (σ : StatePolicy S X ℝ)
    (hσ : σ.OnMenu G) (f : X → ℝ) : (logEventSum G w σ f).Local where
  draw x q q' h := by
    simp only [logEventSum]
    rw [FinDist.expect_congr (G.pre x) (fun p => q p.1 p.2) (fun p => q' p.1 p.2)
      fun p hp hw => h p.1 ⟨p.2, hp, hw⟩]
  act x e y q q' h := FinDist.expect_congr _ _ _ fun p hp hw => h p.1 (hσ e _ p.1 ⟨p.2, hp, hw⟩)
  land x e y a v v' h := by
    simp only [logEventSum]
    exact FinDist.expect_congr _ _ _ fun p hp hw => by rw [h p.1 ⟨p.2, hp, hw⟩]

/-- (S2b) **the logarithmic form is `−logb 2` of the positive form**: for `f > 0` and
non-negative weights of the form, of the moves and of the policy, the value at every state is
`−logb 2 (f x + v x)`, where `v` is the value of (S2a).

* `S`, `X`, `D`: the signature, states and laws of waiting times (the scalars are ℝ)
* `G`: the event game form
* `hG`: the rank law of `G` (`RankLaw`): every move lowers the rank
* `w`: the weight of every move
* `σ`: the state policy of all movers
* `hσ`: the hypothesis that `σ` charges only actions on the menu (`OnMenu`)
* `f`: the function of the state summed at the waypoints
* `hpre`: the hypothesis that the pre-event laws of `G` have no negative weights
* `hland`: the hypothesis that the landing laws of `G` have no negative weights
* `hσn`: the hypothesis that the laws of `σ` have no negative weights
* `hw`: the hypothesis that the weights `w m` are not negative
* `hf`: the hypothesis that `f` is positive
* `bot`: the starting values of the recursion (irrelevant under the rank law)
* `x`: the state

The result: the value of `logEventSum G w σ f` at `x` is
`−logb 2 (f x + (eventSum G w σ f).value 0 x)`. -/
theorem logEventSum_value (G : EventGameForm S X ℝ D) (hG : G.RankLaw) (w : Move S X → ℝ)
    (σ : StatePolicy S X ℝ) (hσ : σ.OnMenu G) (f : X → ℝ)
    (hpre : ∀ x, (G.pre x).NonNeg) (hland : ∀ e y a, (G.land e y a).NonNeg)
    (hσn : ∀ e y, (σ e y).NonNeg) (hw : ∀ m, 0 ≤ w m) (hf : ∀ x, 0 < f x) (bot : X → ℝ)
    (x : X) :
    (logEventSum G w σ f).value bot x = -Real.logb 2 (f x + (eventSum G w σ f).value 0 x) := by
  obtain ⟨P, hPdef⟩ : ∃ P, P = (eventSum G w σ f).value 0 := ⟨_, rfl⟩
  rw [← hPdef]
  have hP : ∀ y, 0 ≤ P y := fun y => hPdef ▸
    rankFix_rel (fun (a _ : ℝ) => 0 ≤ a) G.rank (F' := (eventSum G w σ f).step) (bot' := 0)
      (fun _ => le_rfl) (fun z v _ hv => by
        rw [eventSum, linear_step_eq, ite_self, zero_add, expect_moveLaw]
        refine expect_nonneg' _ (hpre z) fun p => expect_nonneg' _ (hσn _ _) fun a =>
          expect_nonneg' _ (hland _ _ _) fun x' => add_nonneg ?_ (mul_nonneg (hw _) (hv _))
        split_ifs
        · exact mul_nonneg (hw _) (hf _).le
        · exact le_rfl) y
  have key : ∀ y, (2 : ℝ) ^ Real.logb 2 (f y + P y) = f y + P y := fun y =>
    Real.rpow_logb (by norm_num) (by norm_num) (add_pos_of_pos_of_nonneg (hf y) (hP y))
  have hu : ∀ y, (fun z => -Real.logb 2 (f z + P z)) y
      = (logEventSum G w σ f).step y fun z => -Real.logb 2 (f z + P z) := by
    intro y
    have hPy : P y = (G.pre y).expect fun p => (σ p.1 p.2).expect fun a =>
        (G.land p.1 p.2 a).expect fun x' => w ⟨y, p.1, p.2, a, x'⟩ *
          (if G.wp p.1 p.2 then (2 : ℝ) ^ (-(-Real.logb 2 (f x' + P x')))
            else (2 : ℝ) ^ (-(-Real.logb 2 (f x' + P x'))) - f x') := by
      have h := eventSum_eq G hG w σ hσ f 0 y
      rw [← hPdef, expect_moveLaw] at h
      rw [h]
      congr 1; funext p; congr 1; funext a; congr 1; funext x'
      rw [neg_neg, key x']
      split_ifs <;> simp only [smul_eq_mul] <;> ring
    simp only [Staged.step, logEventSum]
    rw [← hPy]
  exact (congrFun (Staged.value_unique hG (logEventSum_local G w σ hσ f) bot _ hu) x).symm

end S2b

section S2c

variable [Semiring K]

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S2c) The first two moments of
the weighted sum of (S2a), with values in `K × K`: `w₁` is the weight of a move at the rate `ω`,
`w₂` at the rate `2ω`.  With `g = f x'` at a waypoint move and `0` otherwise, a move passes on
`(w₁ (g + v₁ x'), w₂ (g² + 2 g v₁ x' + v₂ x'))`: the second component reads the first, so the
factor is not a scalar.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `G`: the event game form
* `w₁`, `w₂`: the weights of a move for the first and for the second moment (at the rates `ω` and
  `2ω`)
* `σ`: the state policy of all movers
* `f`: the function of the state summed at the waypoints

The result is the staged recursion with values in `K × K`, a first and a second moment, whose
land stage passes on `(w₁ (g + v₁ x'), w₂ (g² + 2 g v₁ x' + v₂ x'))`. -/
def momentPair (G : EventGameForm S X K D) (w₁ w₂ : Move S X → K) (σ : StatePolicy S X K)
    (f : X → K) : Staged G (K × K) (K × K) (K × K) where
  draw x q := (G.pre x).expect fun p => q p.1 p.2
  act _ e y q := (σ e y).expect q
  land x e y a v := (G.land e y a).expect fun x' =>
    (w₁ ⟨x, e, y, a, x'⟩ * ((if G.wp e y then f x' else 0) + (v x').1),
      w₂ ⟨x, e, y, a, x'⟩ * ((if G.wp e y then f x' else 0) * (if G.wp e y then f x' else 0)
        + 2 * (if G.wp e y then f x' else 0) * (v x').1 + (v x').2))

/-- (S2c) locality.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `G`: the event game form
* `w₁`, `w₂`: the weights of a move for the first and for the second moment (at the rates `ω` and
  `2ω`)
* `σ`: the state policy of all movers
* `hσ`: the hypothesis that `σ` charges only actions on the menu (`OnMenu`)
* `f`: the function of the state summed at the waypoints

The result: `momentPair G w₁ w₂ σ f` is local (`Staged.Local`). -/
theorem momentPair_local (G : EventGameForm S X K D) (w₁ w₂ : Move S X → K)
    (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (f : X → K) : (momentPair G w₁ w₂ σ f).Local where
  draw x q q' h := FinDist.expect_congr (G.pre x) (fun p => q p.1 p.2) (fun p => q' p.1 p.2)
    fun p hp hw => h p.1 ⟨p.2, hp, hw⟩
  act x e y q q' h := FinDist.expect_congr _ _ _ fun p hp hw => h p.1 (hσ e _ p.1 ⟨p.2, hp, hw⟩)
  land x e y a v v' h := by
    simp only [momentPair]
    exact FinDist.expect_congr _ _ _ fun p hp hw => by rw [h p.1 ⟨p.2, hp, hw⟩]

/-- (S2c) the defining equation.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `G`: the event game form
* `hG`: the rank law of `G` (`RankLaw`): every move lowers the rank
* `w₁`, `w₂`: the weights of a move for the first and for the second moment (at the rates `ω` and
  `2ω`)
* `σ`: the state policy of all movers
* `hσ`: the hypothesis that `σ` charges only actions on the menu (`OnMenu`)
* `f`: the function of the state summed at the waypoints
* `bot`: the starting values of the recursion (irrelevant under the rank law)
* `x`: the state

The result: the value at `x` is the expectation, under the law of the move from `x`, of the pair
`(w₁ m (g + v₁), w₂ m (g² + 2 g v₁ + v₂))`, with `g = f m.dst` at a waypoint move and 0 otherwise
and `(v₁, v₂)` the value at `m.dst`. -/
theorem momentPair_eq (G : EventGameForm S X K D) (hG : G.RankLaw) (w₁ w₂ : Move S X → K)
    (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (f : X → K) (bot : X → K × K) (x : X) :
    (momentPair G w₁ w₂ σ f).value bot x
      = (G.moveLaw σ x).expect fun m =>
          (w₁ m * ((if G.wp m.e m.y then f m.dst else 0)
              + ((momentPair G w₁ w₂ σ f).value bot m.dst).1),
            w₂ m * ((if G.wp m.e m.y then f m.dst else 0) * (if G.wp m.e m.y then f m.dst else 0)
              + 2 * (if G.wp m.e m.y then f m.dst else 0)
                * ((momentPair G w₁ w₂ σ f).value bot m.dst).1
              + ((momentPair G w₁ w₂ σ f).value bot m.dst).2)) := by
  rw [Staged.value_eq hG (momentPair_local G w₁ w₂ σ hσ f) bot x, expect_moveLaw]
  rfl

/-- (S2c) the first component is the value of (S2a) with the weight `w₁`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `G`: the event game form
* `w₁`, `w₂`: the weights of a move for the first and for the second moment (at the rates `ω` and
  `2ω`)
* `σ`: the state policy of all movers
* `f`: the function of the state summed at the waypoints
* `x`: the state

The result: the first component of the value of `momentPair G w₁ w₂ σ f` at `x`, from the
starting values 0, is the value of `eventSum G w₁ σ f` at `x`. -/
theorem momentPair_fst (G : EventGameForm S X K D) (w₁ w₂ : Move S X → K)
    (σ : StatePolicy S X K) (f : X → K) (x : X) :
    ((momentPair G w₁ w₂ σ f).value 0 x).1 = (eventSum G w₁ σ f).value 0 x := by
  refine Staged.value_map (momentPair G w₁ w₂ σ f) (eventSum G w₁ σ f) rfl Prod.fst 0 0
    (fun _ => rfl) (fun z v => ?_) x
  rw [eventSum, linear_step_eq, ite_self, zero_add, expect_moveLaw]
  simp only [Staged.step, momentPair, expect_fst]
  congr 1; funext p; congr 1; funext a; congr 1; funext x'
  split_ifs <;> simp [mul_add]

end S2c

/-! ### (S3) Cells that depend on the path -/

section S3

variable [Semiring K] {Q : Type}

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S3) The capability of a goal
given by a deterministic automaton (`next`, `acc`), with values in `Q → K`, so that no product of
the form with the automaton is built: at an automaton state `q` with `acc q` the value is 1;
otherwise the moves, under the policy `σ q`, contribute nothing and pass on `w m` times the value
of the landing state at the next automaton state, which a waypoint move updates by `next` at its
landing state and a sub-move leaves unchanged; `cont` is the value at terminal states.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `Q`: the automaton states
* `G`: the event game form
* `w`: the weight of every move
* `σ`: the state policy in force at each automaton state
* `next`: the transition of the automaton, from an automaton state and the landing state of a
  waypoint move
* `acc`: the accepting automaton states
* `cont`: the value at terminal states, for each automaton state

The result is the staged recursion with values in `Q → K` at all three stages. -/
def autoCap (G : EventGameForm S X K D) (w : Move S X → K) (σ : Q → StatePolicy S X K)
    (next : Q → X → Q) (acc : Q → Bool) (cont : X → Q → K) : Staged G (Q → K) (Q → K) (Q → K) where
  draw x qd q := if acc q then 1
    else (if G.isTerminal x then cont x q else 0) + (G.pre x).expect fun p => qd p.1 p.2 q
  act _ e y qa q := (σ q e y).expect fun a => qa a q
  land x e y a v q := (G.land e y a).expect fun x' =>
    w ⟨x, e, y, a, x'⟩ * v x' (if G.wp e y then next q x' else q)

/-- (S3) locality.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `Q`: the automaton states
* `G`: the event game form
* `w`: the weight of every move
* `σ`: the state policy in force at each automaton state
* `hσ`: the hypothesis that `σ q` is on the menu for every automaton state `q`
* `next`: the transition of the automaton, from an automaton state and the landing state of a
  waypoint move
* `acc`: the accepting automaton states
* `cont`: the value at terminal states, for each automaton state

The result: `autoCap G w σ next acc cont` is local (`Staged.Local`). -/
theorem autoCap_local (G : EventGameForm S X K D) (w : Move S X → K) (σ : Q → StatePolicy S X K)
    (hσ : ∀ q, (σ q).OnMenu G) (next : Q → X → Q) (acc : Q → Bool) (cont : X → Q → K) :
    (autoCap G w σ next acc cont).Local where
  draw x qd qd' h := by
    funext q
    simp only [autoCap]
    rw [FinDist.expect_congr (G.pre x) (fun p => qd p.1 p.2 q) (fun p => qd' p.1 p.2 q)
      fun p hp hw => by rw [h p.1 ⟨p.2, hp, hw⟩]]
  act x e y qa qa' h := by
    funext q
    simp only [autoCap]
    exact FinDist.expect_congr _ _ _ fun p hp hw => by rw [h p.1 (hσ q e _ p.1 ⟨p.2, hp, hw⟩)]
  land x e y a v v' h := by
    funext q
    simp only [autoCap]
    exact FinDist.expect_congr _ _ _ fun p hp hw => by rw [h p.1 ⟨p.2, hp, hw⟩]

/-- (S3) the defining equation.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `Q`: the automaton states
* `G`: the event game form
* `hG`: the rank law of `G` (`RankLaw`): every move lowers the rank
* `w`: the weight of every move
* `σ`: the state policy in force at each automaton state
* `hσ`: the hypothesis that `σ q` is on the menu for every automaton state `q`
* `next`: the transition of the automaton, from an automaton state and the landing state of a
  waypoint move
* `acc`: the accepting automaton states
* `cont`: the value at terminal states, for each automaton state
* `bot`: the starting values of the recursion (irrelevant under the rank law)
* `x`: the state
* `q`: the automaton state

The result: the value at `(x, q)` is 1 if `acc q`; otherwise `cont x q` at a terminal state, plus
the expectation under the law of the move from `x` under `σ q` of `w m` times the value at
`m.dst` and the next automaton state (`next q m.dst` after a waypoint move, `q` after a
sub-move). -/
theorem autoCap_eq (G : EventGameForm S X K D) (hG : G.RankLaw) (w : Move S X → K)
    (σ : Q → StatePolicy S X K) (hσ : ∀ q, (σ q).OnMenu G) (next : Q → X → Q) (acc : Q → Bool)
    (cont : X → Q → K) (bot : X → Q → K) (x : X) (q : Q) :
    (autoCap G w σ next acc cont).value bot x q
      = if acc q then 1
        else (if G.isTerminal x then cont x q else 0)
          + (G.moveLaw (σ q) x).expect fun m =>
              w m * (autoCap G w σ next acc cont).value bot m.dst
                (if G.wp m.e m.y then next q m.dst else q) := by
  rw [Staged.value_eq hG (autoCap_local G w σ hσ next acc cont) bot x, expect_moveLaw]
  rfl

/-- (S3) uniqueness.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `Q`: the automaton states
* `G`: the event game form
* `hG`: the rank law of `G` (`RankLaw`): every move lowers the rank
* `w`: the weight of every move
* `σ`: the state policy in force at each automaton state
* `hσ`: the hypothesis that `σ q` is on the menu for every automaton state `q`
* `next`: the transition of the automaton, from an automaton state and the landing state of a
  waypoint move
* `acc`: the accepting automaton states
* `cont`: the value at terminal states, for each automaton state
* `bot`: the starting values of the recursion (irrelevant under the rank law)
* `v`: the candidate value function
* `hv`: the hypothesis that `v` satisfies the defining equation of `autoCap_eq` everywhere

The result: `v` is the value of `autoCap G w σ next acc cont`. -/
theorem autoCap_unique (G : EventGameForm S X K D) (hG : G.RankLaw) (w : Move S X → K)
    (σ : Q → StatePolicy S X K) (hσ : ∀ q, (σ q).OnMenu G) (next : Q → X → Q) (acc : Q → Bool)
    (cont : X → Q → K) (bot : X → Q → K) (v : X → Q → K)
    (hv : ∀ x q, v x q = if acc q then 1
        else (if G.isTerminal x then cont x q else 0)
          + (G.moveLaw (σ q) x).expect fun m =>
              w m * v m.dst (if G.wp m.e m.y then next q m.dst else q)) :
    v = (autoCap G w σ next acc cont).value bot :=
  Staged.value_unique hG (autoCap_local G w σ hσ next acc cont) bot v fun x => by
    funext q
    rw [hv x q, expect_moveLaw]
    rfl

/-! #### First instance: the listed cells of a sequence goal -/

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S3) The automaton of a
sequence goal given by legs: `some j` when `j` cells are passed, `none` when the goal is lost.

* `S`, `X`, `K`: the signature, states and scalars
* `legs`: the legs of the sequence goal, in order: for each cell, the state policy in force and the
  test of the cell

The result is the transition of the automaton: from `some j` and a waypoint `x`, `some (j + 1)`
if `x` passes cell `j`, `none` if it does not, `some j` once all cells are passed; `none` stays. -/
def seqNext (legs : List (Leg S X K)) : Option ℕ → X → Option ℕ
  | none, _ => none
  | some j, x =>
    match legs[j]? with
    | none => some j
    | some l => if l.2 x then some (j + 1) else none

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S3) The accepting automaton
states of a sequence goal: all cells passed.

* `S`, `X`, `K`: the signature, states and scalars
* `legs`: the legs of the sequence goal, in order: for each cell, the state policy in force and the
  test of the cell

The result is the test of an automaton state: true at `some j` with `j` at least the number of
legs. -/
def seqAcc (legs : List (Leg S X K)) : Option ℕ → Bool
  | none => false
  | some j => decide (legs.length ≤ j)

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S3) The policy in force at an
automaton state of a sequence goal: that of the current leg; the policy that charges nothing when
the goal is lost or attained.

* `S`, `X`, `K`: the signature, states and scalars
* `legs`: the legs of the sequence goal, in order: for each cell, the state policy in force and the
  test of the cell

The result is the state policy at each automaton state: that of leg `j` at `some j`, the zero
policy at `none` and once all cells are passed. -/
def seqPolicy (legs : List (Leg S X K)) : Option ℕ → StatePolicy S X K
  | none => fun _ _ => FinDist.zero
  | some j =>
    match legs[j]? with
    | none => fun _ _ => FinDist.zero
    | some l => l.1

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S3) The continuation values
of a sequence goal on the automaton states: 0 when the goal is lost.

* `X`, `K`: the states and the scalars
* `[Semiring K]`: the scalars form a semiring
* `cont`: the continuation value, `cont x j` at a terminal state `x` when `j` cells are passed

The result is the continuation value on automaton states: `cont x j` at `some j`, 0 at `none`. -/
def seqAutoCont (cont : X → ℕ → K) : X → Option ℕ → K
  | _, none => 0
  | x, some j => cont x j

/-- (S3) the policies of the sequence automaton are on the menu.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `G`: the event game form
* `legs`: the legs of the sequence goal, in order: for each cell, the state policy in force and the
  test of the cell
* `hlegs`: the hypothesis that the policy of every leg is on the menu
* `q`: the automaton state

The result: `seqPolicy legs q` is on the menu. -/
theorem seqPolicy_onMenu (G : EventGameForm S X K D) (legs : List (Leg S X K))
    (hlegs : ∀ l ∈ legs, l.1.OnMenu G) (q : Option ℕ) : (seqPolicy legs q).OnMenu G := by
  intro e y a ha
  match q, ha with
  | none, ha => exact absurd ha (by simp [seqPolicy, FinDist.Charges, FinDist.zero])
  | some j, ha =>
    cases hl : legs[j]? with
    | none => simp [seqPolicy, hl, FinDist.Charges, FinDist.zero] at ha
    | some l =>
      simp only [seqPolicy, hl] at ha
      exact hlegs l (List.mem_of_getElem? hl) e y a ha

/-- (S3) **the encoding checks**: the value of the automaton of a sequence goal at `some 0` is
`seqCap` of `Power/Metrics.lean` with the same legs.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `G`: the event game form
* `hG`: the rank law of `G` (`RankLaw`): every move lowers the rank
* `w`: the weight of every move
* `legs`: the legs of the sequence goal, in order: for each cell, the state policy in force and the
  test of the cell
* `hlegs`: the hypothesis that the policy of every leg is on the menu
* `cont`: the continuation value, `cont x j` at a terminal state `x` when `j` cells are passed
* `x`: the state

The result: the value at `x` and `some 0` of the automaton of the sequence goal, from the
starting values 0, is `G.seqCap w legs cont x`. -/
theorem autoCap_seq (G : EventGameForm S X K D) (hG : G.RankLaw) (w : Move S X → K)
    (legs : List (Leg S X K)) (hlegs : ∀ l ∈ legs, l.1.OnMenu G) (cont : X → ℕ → K) (x : X) :
    (autoCap G w (seqPolicy legs) (seqNext legs) (seqAcc legs) (seqAutoCont cont)).value 0 x
        (some 0)
      = G.seqCap w legs cont x := by
  have hσ := seqPolicy_onMenu G legs hlegs
  obtain ⟨A, hAdef⟩ : ∃ A, A = (autoCap G w (seqPolicy legs) (seqNext legs) (seqAcc legs)
      (seqAutoCont cont)).value 0 := ⟨_, rfl⟩
  rw [← hAdef]
  have hA : ∀ y q, A y q = if seqAcc legs q then 1
      else (if G.isTerminal y then seqAutoCont cont y q else 0)
        + (G.moveLaw (seqPolicy legs q) y).expect fun m =>
            w m * A m.dst (if G.wp m.e m.y then seqNext legs q m.dst else q) := fun y q => by
    rw [hAdef]; exact autoCap_eq G hG w _ hσ _ _ _ 0 y q
  have hnone : ∀ y, A y none = 0 := fun y => by
    rw [hA, expect_moveLaw]
    simp [seqAcc, seqAutoCont, seqPolicy, FinDist.expect, FinDist.zero]
  have hu : ∀ s : X × ℕ, A s.1 (some s.2) = G.seqConst legs.length cont s
      + Meas.expect ((G.seqKernel w legs).toKern s) fun s => A s.1 (some s.2) := by
    rintro ⟨y, j⟩
    simp only [FinKernel.toKern, FinDist.expect_toFinsupp, seqKernel, seqConst]
    rw [hA]
    cases hl : legs[j]? with
    | none =>
      have hj : legs.length ≤ j := List.getElem?_eq_none_iff.1 hl
      simp [seqAcc, hj]
    | some l =>
      have hj : ¬ legs.length ≤ j := fun h => by
        rw [List.getElem?_eq_none_iff.2 h] at hl; exact absurd hl (by simp)
      simp only [seqAcc, hj, decide_false, Bool.false_eq_true, ↓reduceIte, seqAutoCont,
        seqPolicy, hl, FinDist.expect_map, FinDist.expect_reweight, EventGameForm.moveLawAt]
      congr 1
      congr 1
      funext m
      cases hw : G.wp m.e m.y <;> cases hc : l.2 m.dst <;>
        simp [seqNext, hl, hc, hnone]
  have := linSolve_unique (G.seqKernel_rankDecreasing hG w legs hlegs).toKern _ _ hu
  exact congrFun this (x, 0)

/-! #### Second instance: the waypoints reached so far -/

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S3) The capability of a goal
that is a set `goal` of finite waypoint sequences: the automaton state is the list of the
waypoints reached so far, and `σ q` the believed behaviour after the waypoints `q`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `G`: the event game form
* `w`: the weight of every move
* `σ`: the believed behaviour after each list of waypoints reached
* `goal`: the goal, a set of finite waypoint sequences
* `cont`: the value at terminal states, for each list of waypoints reached

The result is `autoCap G w σ (fun q x => q ++ [x]) goal cont`: the automaton states are the lists
of waypoints reached, a waypoint move appends its landing state, and `goal` accepts. -/
def listCap (G : EventGameForm S X K D) (w : Move S X → K) (σ : List X → StatePolicy S X K)
    (goal : List X → Bool) (cont : X → List X → K) :
    Staged G (List X → K) (List X → K) (List X → K) :=
  autoCap G w σ (fun q x => q ++ [x]) goal cont

/-- (S3) locality of the second instance.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `G`: the event game form
* `w`: the weight of every move
* `σ`: the believed behaviour after each list of waypoints reached
* `hσ`: the hypothesis that `σ q` is on the menu for every list `q`
* `goal`: the goal, a set of finite waypoint sequences
* `cont`: the value at terminal states, for each list of waypoints reached

The result: `listCap G w σ goal cont` is local (`Staged.Local`). -/
theorem listCap_local (G : EventGameForm S X K D) (w : Move S X → K)
    (σ : List X → StatePolicy S X K) (hσ : ∀ q, (σ q).OnMenu G) (goal : List X → Bool)
    (cont : X → List X → K) : (listCap G w σ goal cont).Local :=
  autoCap_local G w σ hσ _ goal cont

end S3

/-! ### (S4) A decision rule that reads the state -/

section S4

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S4, S5) A decision rule
charges only actions of the list.

* `K`: the scalars
* `[Zero K]`: the zero weight
* `A`: the actions
* `rule`: the decision rule, from a list of actions and their values to a law on actions

The result is the proposition: for every list `l` and values `q`, every action charged by
`rule l q` lies in `l`. -/
def RuleOnList [Zero K] {A : Type} (rule : List A → (A → K) → FinDist K A) : Prop :=
  ∀ l q a, (rule l q).Charges a → a ∈ l

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S4, S5) A decision rule reads
the values only at actions of the list.

* `K`: the scalars
* `A`: the actions
* `rule`: the decision rule, from a list of actions and their values to a law on actions

The result is the proposition: for every list `l`, two value functions that agree on `l` give the
same law. -/
def RuleMenuLocal {A : Type} (rule : List A → (A → K) → FinDist K A) : Prop :=
  ∀ l q q', (∀ a ∈ l, q a = q' a) → rule l q = rule l q'

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S4, S5) A decision rule for
the examples: the point mass at the first action of the list with the largest value (the tie
rule: the first); the zero law at an empty list.

* `K`: the scalars
* `[Zero K]`, `[One K]`, `[LinearOrder K]`: the zero law, the point mass and the order of values
* `A`: the actions
* `l`: the list of actions
* `q`: the values of the actions

The result is the law on `A`: the point mass at the first action of `l` with the largest value,
the zero law if `l` is empty. -/
def argmaxRule [Zero K] [One K] [LinearOrder K] {A : Type} (l : List A) (q : A → K) :
    FinDist K A :=
  match l with
  | [] => FinDist.zero
  | a :: t => FinDist.pure (t.foldl (fun b c => if q b < q c then c else b) a)

/-- auxiliary: the fold of the argmax rule ends at an element of the list.

* `K`: the scalars
* `[LinearOrder K]`: the order of values
* `A`: the actions
* `q`: the values of the actions
* `t`: the list of actions folded over
* `b`: the start of the fold

The result: for every list `t` and start `b`, the fold that keeps the action of larger value ends
at an element of `b :: t`. -/
theorem foldl_argmax_mem [LinearOrder K] {A : Type} (q : A → K) :
    ∀ (t : List A) (b : A), t.foldl (fun b c => if q b < q c then c else b) b ∈ b :: t
  | [], _ => List.mem_singleton_self _
  | c :: t, b => by
    rw [List.foldl_cons]
    have h := foldl_argmax_mem q t (if q b < q c then c else b)
    rcases List.mem_cons.1 h with h | h
    · rw [h]; split_ifs <;> simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-- auxiliary: the fold of the argmax rule reads the values only on the list.

* `K`: the scalars
* `[LinearOrder K]`: the order of values
* `A`: the actions
* `q`, `q'`: the two value functions
* `t`: the list of actions folded over
* `b`: the start of the fold; the unnamed hypothesis after it is that `q` and `q'` agree on
  `b :: t`

The result: for every list `t` and start `b`, if `q` and `q'` agree on `b :: t`, the folds under
`q` and under `q'` end at the same action. -/
theorem foldl_argmax_congr [LinearOrder K] {A : Type} (q q' : A → K) :
    ∀ (t : List A) (b : A), (∀ c ∈ b :: t, q c = q' c) →
      t.foldl (fun b c => if q b < q c then c else b) b
        = t.foldl (fun b c => if q' b < q' c then c else b) b
  | [], _, _ => rfl
  | c :: t, b, h => by
    simp only [List.foldl_cons]
    have hb := h b List.mem_cons_self
    have hc := h c (by simp)
    rw [hb, hc]
    refine foldl_argmax_congr q q' t _ fun d hd => ?_
    rcases List.mem_cons.1 hd with rfl | hd
    · split_ifs
      · exact hc
      · exact hb
    · exact h d (by simp [hd])

/-- the argmax rule charges only actions of the list.

* `K`: the scalars
* `[Zero K]`, `[One K]`, `[LinearOrder K]`: the zero law, the point mass and the order of values
* `A`: the actions

The result: the argmax rule charges only actions of the list (`RuleOnList`). -/
theorem argmaxRule_onList [Zero K] [One K] [LinearOrder K] {A : Type} :
    RuleOnList (argmaxRule (K := K) (A := A)) := by
  intro l q a ha
  cases l with
  | nil => simp [argmaxRule, FinDist.Charges, FinDist.zero] at ha
  | cons b t =>
    simp only [argmaxRule] at ha
    rw [FinDist.Charges.of_pure ha]
    exact foldl_argmax_mem q t b

/-- the argmax rule reads the values only on the list.

* `K`: the scalars
* `[Zero K]`, `[One K]`, `[LinearOrder K]`: the zero law, the point mass and the order of values
* `A`: the actions

The result: the argmax rule reads the values only on the list (`RuleMenuLocal`). -/
theorem argmaxRule_menuLocal [Zero K] [One K] [LinearOrder K] {A : Type} :
    RuleMenuLocal (argmaxRule (K := K) (A := A)) := by
  intro l q q' h
  cases l with
  | nil => rfl
  | cons b t =>
    simp only [argmaxRule]
    rw [foldl_argmax_congr q q' t b h]

variable [Semiring K]

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S4) The state policy that a
decision rule makes from values `val e y a` of the actions at the pending move `(e, y)`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the event game form
* `rule`: the decision rule, from the menu and the values of its actions to a law on actions
* `val`: the values `val e y a` of the actions `a` at the pending move `(e, y)`

The result is the state policy `fun e y => rule (G.menuAt e y) (val e y)`. -/
def rulePolicy (G : EventGameForm S X K D) (rule : List S.A → (S.A → K) → FinDist K S.A)
    (val : S.E → X → S.A → K) : StatePolicy S X K :=
  fun e y => rule (G.menuAt e y) (val e y)

/-- (S4) the policy of a rule that charges only actions of the list is on the menu.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `G`: the event game form
* `rule`: the decision rule, from the menu and the values of its actions to a law on actions
* `hr`: the hypothesis that `rule` charges only actions of the list (`RuleOnList`)
* `val`: the values `val e y a` of the actions `a` at the pending move `(e, y)`

The result: `rulePolicy G rule val` is on the menu. -/
theorem rulePolicy_onMenu (G : EventGameForm S X K D) {rule : List S.A → (S.A → K) → FinDist K S.A}
    (hr : RuleOnList rule) (val : S.E → X → S.A → K) : (rulePolicy G rule val).OnMenu G :=
  fun _ _ a ha => hr _ _ a ha

/-- (S4) **the linear metric evaluates it**: it is an argument of `Staged.linear` like every
state policy, alone or combined with the policies of the other movers (`updateGroup`).

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the event game form
* `rule`: the decision rule, from the menu and the values of its actions to a law on actions
* `hr`: the hypothesis that `rule` charges only actions of the list (`RuleOnList`)
* `val`: the values `val e y a` of the actions `a` at the pending move `(e, y)`
* `σ`: the state policy of the other movers
* `hσ`: the hypothesis that `σ` is on the menu
* `ai`: the group of movers that follow the rule
* `cm`: the contribution of each move
* `κ`: the factor of each move on the value of its landing state
* `cont`: the continuation value at terminal states

The result: the linear recursion under `σ` with the policies of `ai` replaced by the policy of
the rule is local (`Staged.Local`). -/
theorem rulePolicy_linear_local {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) {rule : List S.A → (S.A → K) → FinDist K S.A}
    (hr : RuleOnList rule) (val : S.E → X → S.A → K) {σ : StatePolicy S X K} (hσ : σ.OnMenu G)
    (ai : S.M → Bool) (cm : Move S X → V) (κ : Move S X → K) (cont : X → V) :
    (Staged.linear G (σ.updateGroup ai (rulePolicy G rule val)) cm κ cont).Local :=
  Staged.linear_local G _ (updateGroup_onMenu hσ (rulePolicy_onMenu G hr val) ai) cm κ cont

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S4) The values of the actions
at the pending moves of a group read the pre-event state only through the members' information
states, on the menu.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the event game form
* `grp`: the group of movers
* `val`: the values `val e y a` of the actions `a` at the pending move `(e, y)`

The result is the proposition: at every event type owned by a member of `grp`, two pre-event
states `y`, `y'` with the same information states of all members give the same values to every
action of the menu. -/
def ValuesReadInfo (G : EventGameForm S X K D) (grp : S.M → Bool) (val : S.E → X → S.A → K) :
    Prop :=
  ∀ e, grp (S.owner e) = true → ∀ y y', (∀ i, grp i = true → G.info i y = G.info i y') →
    ∀ a ∈ G.menuAt e y, val e y a = val e y' a

omit [Semiring K] in
/-- (S4) **a condition under which the policy of a rule reads the information states**: the
rule reads the values only on the menu, and the values read the information states.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the event game form
* `rule`: the decision rule, from the menu and the values of its actions to a law on actions
* `hloc`: the hypothesis that `rule` reads the values only on the list (`RuleMenuLocal`)
* `grp`: the group of movers
* `val`: the values `val e y a` of the actions `a` at the pending move `(e, y)`
* `hv`: the hypothesis that the values read the information states of `grp` (`ValuesReadInfo`)

The result: `rulePolicy G rule val` reads the information states of `grp` (`ReadsInfo`). -/
theorem rulePolicy_readsInfo (G : EventGameForm S X K D)
    {rule : List S.A → (S.A → K) → FinDist K S.A} (hloc : RuleMenuLocal rule) (grp : S.M → Bool)
    {val : S.E → X → S.A → K} (hv : ValuesReadInfo G grp val) :
    (rulePolicy G rule val).ReadsInfo G grp := by
  intro e he y y' h
  have hm : G.menuAt e y = G.menuAt e y' := by
    simp only [EventGameForm.menuAt, EventGameForm.infoAt, h _ he]
  simp only [rulePolicy]
  rw [hloc _ _ _ (hv e he y y' h), hm]

end S4

/-! #### The small forms of the examples (S4, S5) -/

namespace Ex

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  The mover of the examples: one
AI player.

It has no parameters; the result is the type of movers, with the one constructor below. -/
inductive Mv
  /-- the AI player -/
  | r
  deriving DecidableEq, Repr

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  The event type of the
examples.

It has no parameters; the result is the type of event types, with the one constructor below. -/
inductive Ev
  /-- the choice of the AI player -/
  | choose
  deriving DecidableEq, Repr

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  The actions of the
examples.

It has no parameters; the result is the type of actions, with the two constructors below. -/
inductive Ac
  /-- the action `L` -/
  | L
  /-- the action `R` -/
  | R
  deriving DecidableEq, Repr

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  The signature of the examples:
one AI player who sees nothing (one information state) and chooses `L` or `R`.

It has no parameters; the result is that signature. -/
@[reducible] def sig : GameSig where
  M := Mv
  E := Ev
  B := Unit
  A := Ac
  kind := fun _ => .player
  owner := fun _ => .r
  menu := fun _ _ => [.L, .R]

end Ex

namespace ExS4

open Ex

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  The states of the example of
(S4).

It has no parameters; the result is the type of states, with the four constructors below. -/
inductive St
  /-- the first state at which the AI player moves -/
  | y1
  /-- the second state at which the AI player moves, which it cannot tell from `y1` -/
  | y2
  /-- the terminal state of value 1 -/
  | tA
  /-- the other terminal state -/
  | tB
  deriving DecidableEq, Repr

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S4) The form: the AI player
moves at `y1` and at `y2`, which it cannot tell apart; `L` leads to `tA` from `y1` and to `tB`
from `y2`, `R` the other way round.

It has no parameters; the result is the event game form over `sig` with the states `St` and the
scalars ℚ, every wait the fixed law 1, every move a waypoint, rank 1 at `y1`, `y2` and 0
elsewhere. -/
def form : EventGameForm sig St ℚ where
  info := fun _ _ => ()
  pre := fun
    | .y1 => ⟨[((.choose, .y1), 1)]⟩
    | .y2 => ⟨[((.choose, .y2), 1)]⟩
    | _ => ⟨[]⟩
  land := fun
    | .choose, .y1, .L => ⟨[(.tA, 1)]⟩
    | .choose, .y1, .R => ⟨[(.tB, 1)]⟩
    | .choose, .y2, .L => ⟨[(.tB, 1)]⟩
    | .choose, .y2, .R => ⟨[(.tA, 1)]⟩
    | _, _, _ => ⟨[]⟩
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun
    | .y1 => 1
    | .y2 => 1
    | _ => 0

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S4) The values of the actions:
the expected value of the landing state, with value 1 at `tA` and 0 elsewhere.

It has no parameters; the result is the function `val e y a`, the expectation under the landing
law of `(e, y, a)` of the indicator of `tA`. -/
def val : sig.E → St → sig.A → ℚ := fun e y a =>
  (form.land e y a).expect fun x => if x = St.tA then 1 else 0

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S4) The policy that the
argmax rule makes from these values.

It has no parameters; the result is `rulePolicy form argmaxRule val`. -/
def pol : StatePolicy sig St ℚ := rulePolicy form argmaxRule val

/-- (S4) at `y1` the policy chooses `L`.

It has no parameters; the result: at `(choose, y1)` the policy is the point mass at `L`. -/
theorem pol_y1 : (pol .choose .y1).entries = [(.L, 1)] := by
  decide +kernel

/-- (S4) at `y2` the policy chooses `R`.

It has no parameters; the result: at `(choose, y2)` the policy is the point mass at `R`. -/
theorem pol_y2 : (pol .choose .y2).entries = [(.R, 1)] := by
  decide +kernel

/-- (S4) the policy does not read the AI player's information state.

It has no parameters; the result: `pol` does not read the information states of the group of all
movers. -/
theorem pol_not_readsInfo : ¬ pol.ReadsInfo form fun _ => true := by
  intro h
  have h' := congrArg FinDist.entries (h .choose rfl .y1 .y2 fun _ _ => rfl)
  rw [pol_y1, pol_y2] at h'
  simp at h'

/-- (S4) hence it is the lift of no joint policy of that player (`StatePolicy.readsInfo_iff`).

It has no parameters; the result: no information policy `τ` has
`pol e = form.liftInfo (fun _ => true) τ e` at every event type `e` of the AI player. -/
theorem pol_not_lift :
    ¬ ∃ τ : InfoPolicy sig ℚ,
      ∀ e, sig.owner e = Mv.r → pol e = form.liftInfo (fun _ => true) τ e := by
  rintro ⟨τ, hτ⟩
  exact pol_not_readsInfo ((StatePolicy.readsInfo_iff form _ pol).2 ⟨τ, fun e _ => hτ e rfl⟩)

/-- (S4) while the machinery still evaluates it: the linear recursion under it is local.

* `cm`, `κ`: the contribution and the factor of each move
* `cont`: the continuation value at terminal states

The result: `Staged.linear form pol cm κ cont` is local. -/
theorem pol_linear_local (cm κ : Move sig St → ℚ) (cont : St → ℚ) :
    (Staged.linear form pol cm κ cont).Local :=
  Staged.linear_local form pol (rulePolicy_onMenu form argmaxRule_onList val) cm κ cont

/-- (S4) the value of reaching `tA` under it, from `y1` and from `y2`: 1.

It has no parameters; the result: the linear value under `pol` with the contribution 1 for a move
that lands at `tA`, factor 0 and continuation 0, from the starting values 0, is 1 at `y1` and at
`y2`. -/
theorem pol_value :
    (Staged.linear form pol (fun m => if m.dst = St.tA then (1 : ℚ) else 0) (fun _ => 0)
        (fun _ => 0)).value 0 .y1 = 1 ∧
    (Staged.linear form pol (fun m => if m.dst = St.tA then (1 : ℚ) else 0) (fun _ => 0)
        (fun _ => 0)).value 0 .y2 = 1 := by
  constructor <;> decide +kernel

end ExS4

/-! ### (S5) The joint recursion of decision 13 -/

section S5

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S5) The data of the joint
recursion: the AI players, the decision rule, the score of a state–action pair, the
capability-like linear components indexed by `Γ` (contributions, factors, continuation values,
believed behaviour of the other movers for the aim), and the aggregate component (its
contribution at a state from the capability components there, its factor, the believed
behaviour without an aim).

* `S`: the signature
* `X`: the states
* `K`: the scalars
* `Γ`: the aims (the index of the capability components)

The result is the type of such data, with the fields below. -/
structure JointSpec (S : GameSig) (X K Γ : Type) where
  /-- the AI players -/
  ai : S.M → Bool
  /-- the decision rule: from the menu and the values of its actions to a law on the menu -/
  rule : List S.A → (S.A → K) → FinDist K S.A
  /-- the score of a state–action pair, read from its values -/
  score : (Γ → K) × K → K
  /-- the contribution of a move to the capability component `g` -/
  cm : Γ → Move S X → K
  /-- the factor of a move in the capability component `g` -/
  κ : Γ → Move S X → K
  /-- the continuation value of the capability component `g` -/
  cont : Γ → X → K
  /-- the believed behaviour of the other movers for the aim `g` -/
  σ : Γ → StatePolicy S X K
  /-- the contribution to the aggregate at a state, from the capability components there -/
  F : X → (Γ → K) → K
  /-- the factor of a move in the aggregate -/
  κ₀ : Move S X → K
  /-- the believed behaviour of the other movers without an aim -/
  σ₀ : StatePolicy S X K

variable [CommRing K] {Γ : Type}

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S5) The capability components
at the draw stage.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[CommRing K]`: the scalars form a commutative ring
* `Γ`: the aims (the index of the capability components)
* `G`: the event game form
* `J`: the data of the joint recursion
* `x`: the state
* `qd`: the values of the pending moves `(e, y)` after the draw

The result is the capability components at `x`: for each aim `g`, `J.cont g x` at a terminal
state plus the expectation of the component `g` of `qd e y` under the pre-event law of `x`. -/
def jointDrawCap (G : EventGameForm S X K D) (J : JointSpec S X K Γ) (x : X)
    (qd : S.E → X → (Γ → K) × K) : Γ → K :=
  fun g => (if G.isTerminal x then J.cont g x else 0) + (G.pre x).expect fun p => (qd p.1 p.2).1 g

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S5) The joint recursion of
decision 13, with values in `(Γ → K) × K`.  At a move of an AI player the act stage applies the
rule to the scores of the actions and averages all components under the resulting law; at the
other movers' moves each component uses its own believed behaviour.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[CommRing K]`: the scalars form a commutative ring
* `Γ`: the aims (the index of the capability components)
* `G`: the event game form
* `J`: the data of the joint recursion

The result is the staged recursion with values in `(Γ → K) × K` at all three stages. -/
def joint (G : EventGameForm S X K D) (J : JointSpec S X K Γ) :
    Staged G ((Γ → K) × K) ((Γ → K) × K) ((Γ → K) × K) where
  draw x qd := (jointDrawCap G J x qd,
    J.F x (jointDrawCap G J x qd) + (G.pre x).expect fun p => (qd p.1 p.2).2)
  act _ e y qa :=
    if J.ai (S.owner e) then (J.rule (G.menuAt e y) fun a => J.score (qa a)).expect qa
    else (fun g => (J.σ g e y).expect fun a => (qa a).1 g, (J.σ₀ e y).expect fun a => (qa a).2)
  land x e y a v :=
    (fun g => (G.land e y a).expect fun x' =>
        J.cm g ⟨x, e, y, a, x'⟩ + J.κ g ⟨x, e, y, a, x'⟩ * (v x').1 g,
      (G.land e y a).expect fun x' => J.κ₀ ⟨x, e, y, a, x'⟩ * (v x').2)

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S5) The value of the joint
recursion.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[CommRing K]`: the scalars form a commutative ring
* `Γ`: the aims (the index of the capability components)
* `G`: the event game form
* `J`: the data of the joint recursion

The result is the value of `joint G J` from the starting values 0. -/
def jointValue (G : EventGameForm S X K D) (J : JointSpec S X K Γ) : X → (Γ → K) × K :=
  (joint G J).value 0

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S5) The law that the rule
gives at the pending move `(x; e, y)` from the value of the joint recursion: a function of `x`,
`e` and `y`.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[CommRing K]`: the scalars form a commutative ring
* `Γ`: the aims (the index of the capability components)
* `G`: the event game form
* `J`: the data of the joint recursion
* `x`: the source state
* `e`: the event type
* `y`: the pre-event state

The result is the law `J.rule (G.menuAt e y)` of the scores of the actions, read from the land
stage at `(x; e, y, a)` with the joint value. -/
def inducedRule (G : EventGameForm S X K D) (J : JointSpec S X K Γ) (x : X) (e : S.E) (y : X) :
    FinDist K S.A :=
  J.rule (G.menuAt e y) fun a => J.score ((joint G J).land x e y a (jointValue G J))

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S5) The induced rule at the
pending moves from the source `x`, as a state policy.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[CommRing K]`: the scalars form a commutative ring
* `Γ`: the aims (the index of the capability components)
* `G`: the event game form
* `J`: the data of the joint recursion
* `x`: the source state

The result is the state policy `fun e y => inducedRule G J x e y`. -/
def inducedAt (G : EventGameForm S X K D) (J : JointSpec S X K Γ) (x : X) : StatePolicy S X K :=
  fun e y => inducedRule G J x e y

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S5) The induced rule read at
the pre-event state as source: the state policy that it is when it does not depend on the
source.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[CommRing K]`: the scalars form a commutative ring
* `Γ`: the aims (the index of the capability components)
* `G`: the event game form
* `J`: the data of the joint recursion

The result is the state policy `fun e y => inducedRule G J y e y`. -/
def inducedPolicy (G : EventGameForm S X K D) (J : JointSpec S X K Γ) : StatePolicy S X K :=
  fun e y => inducedRule G J y e y

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S5) The scores of the actions
at the pending moves of the AI players do not depend on the source state.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[CommRing K]`: the scalars form a commutative ring
* `Γ`: the aims (the index of the capability components)
* `G`: the event game form
* `J`: the data of the joint recursion

The result is the proposition: at every event type of an AI player and every action of the menu
at `(e, y)`, the score from the land stage with the joint value is the same for every two
sources. -/
def ScoreSourceBlind (G : EventGameForm S X K D) (J : JointSpec S X K Γ) : Prop :=
  ∀ e y x x', J.ai (S.owner e) = true → ∀ a ∈ G.menuAt e y,
    J.score ((joint G J).land x e y a (jointValue G J))
      = J.score ((joint G J).land x' e y a (jointValue G J))

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  Auxiliary: the law that the
rule gives at the pending moves from the source `x`, from the values `v` of the landing states.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[CommRing K]`: the scalars form a commutative ring
* `Γ`: the aims (the index of the capability components)
* `G`: the event game form
* `J`: the data of the joint recursion
* `x`: the source state
* `v`: the values of the states, a capability component for each aim and an aggregate

The result is the state policy `fun e y => J.rule (G.menuAt e y)` of the scores read from the
land stage at `(x; e, y, a)` with the values `v`. -/
def ruleAt (G : EventGameForm S X K D) (J : JointSpec S X K Γ) (x : X) (v : X → (Γ → K) × K) :
    StatePolicy S X K :=
  fun e y => J.rule (G.menuAt e y) fun a => J.score ((joint G J).land x e y a v)

/-- auxiliary: the one-step operator of the joint recursion, capability component.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[CommRing K]`: the scalars form a commutative ring
* `Γ`: the aims (the index of the capability components)
* `G`: the event game form
* `J`: the data of the joint recursion
* `x`: the state
* `v`: the values of the states, a capability component for each aim and an aggregate
* `g`: the aim

The result: the component `g` of the one-step operator at `x` is `J.cont g x` at a terminal
state, plus the expectation of `J.cm g m + J.κ g m * (v m.dst).1 g` under the law of the move
from `x` under `J.σ g` with the policies of the AI players taken from `ruleAt G J x v`. -/
theorem joint_step_fst (G : EventGameForm S X K D) (J : JointSpec S X K Γ) (x : X)
    (v : X → (Γ → K) × K) (g : Γ) :
    ((joint G J).step x v).1 g
      = (if G.isTerminal x then J.cont g x else 0)
        + (G.moveLaw ((J.σ g).updateGroup J.ai (ruleAt G J x v)) x).expect fun m =>
            J.cm g m + J.κ g m * (v m.dst).1 g := by
  rw [expect_moveLaw]
  simp only [Staged.step, joint, jointDrawCap]
  congr 1
  congr 1
  funext p
  simp only [StatePolicy.updateGroup]
  split_ifs
  · simp only [expect_fst, expect_apply]
    rfl
  · rfl

/-- auxiliary: the one-step operator of the joint recursion, aggregate component.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[CommRing K]`: the scalars form a commutative ring
* `Γ`: the aims (the index of the capability components)
* `G`: the event game form
* `J`: the data of the joint recursion
* `x`: the state
* `v`: the values of the states, a capability component for each aim and an aggregate

The result: the aggregate component of the one-step operator at `x` is `J.F x` of its capability
components, plus the expectation of `J.κ₀ m * (v m.dst).2` under the law of the move from `x`
under `J.σ₀` with the policies of the AI players taken from `ruleAt G J x v`. -/
theorem joint_step_snd (G : EventGameForm S X K D) (J : JointSpec S X K Γ) (x : X)
    (v : X → (Γ → K) × K) :
    ((joint G J).step x v).2
      = J.F x ((joint G J).step x v).1
        + (G.moveLaw (J.σ₀.updateGroup J.ai (ruleAt G J x v)) x).expect fun m =>
            J.κ₀ m * (v m.dst).2 := by
  rw [expect_moveLaw]
  simp only [Staged.step, joint]
  congr 1
  congr 1
  funext p
  simp only [StatePolicy.updateGroup]
  split_ifs
  · simp only [expect_snd]
    rfl
  · rfl

/-- (S5) **locality of the joint recursion**, given the two hypotheses on the rule and the
believed behaviour on the menu.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[CommRing K]`: the scalars form a commutative ring
* `Γ`: the aims (the index of the capability components)
* `G`: the event game form
* `J`: the data of the joint recursion
* `hr`: the hypothesis that the rule of `J` charges only actions of the list (`RuleOnList`)
* `hloc`: the hypothesis that the rule of `J` reads the values only on the list (`RuleMenuLocal`)
* `hσ`: the hypothesis that the believed behaviour `J.σ g` is on the menu for every aim `g`
* `hσ₀`: the hypothesis that the believed behaviour `J.σ₀` without an aim is on the menu

The result: `joint G J` is local (`Staged.Local`). -/
theorem joint_local (G : EventGameForm S X K D) (J : JointSpec S X K Γ) (hr : RuleOnList J.rule)
    (hloc : RuleMenuLocal J.rule) (hσ : ∀ g, (J.σ g).OnMenu G) (hσ₀ : J.σ₀.OnMenu G) :
    (joint G J).Local where
  draw x qd qd' h := by
    have hc : jointDrawCap G J x qd = jointDrawCap G J x qd' := by
      funext g
      simp only [jointDrawCap]
      rw [FinDist.expect_congr (G.pre x) (fun p => (qd p.1 p.2).1 g) (fun p => (qd' p.1 p.2).1 g)
        fun p hp hw => by rw [h p.1 ⟨p.2, hp, hw⟩]]
    simp only [joint]
    rw [hc, FinDist.expect_congr (G.pre x) (fun p => (qd p.1 p.2).2) (fun p => (qd' p.1 p.2).2)
      fun p hp hw => by rw [h p.1 ⟨p.2, hp, hw⟩]]
  act x e y qa qa' h := by
    simp only [joint]
    split_ifs
    · have hl : (J.rule (G.menuAt e y) fun a => J.score (qa a))
          = J.rule (G.menuAt e y) fun a => J.score (qa' a) :=
        hloc _ _ _ fun a ha => by rw [h a ha]
      rw [hl]
      exact FinDist.expect_congr _ _ _ fun p hp hw => h p.1 (hr _ _ p.1 ⟨p.2, hp, hw⟩)
    · rw [Prod.mk.injEq]
      constructor
      · funext g
        exact FinDist.expect_congr _ _ _ fun p hp hw => by
          rw [h p.1 (hσ g e y p.1 ⟨p.2, hp, hw⟩)]
      · exact FinDist.expect_congr _ _ _ fun p hp hw => by rw [h p.1 (hσ₀ e y p.1 ⟨p.2, hp, hw⟩)]
  land x e y a v v' h := by
    simp only [joint]
    rw [Prod.mk.injEq]
    constructor
    · funext g
      exact FinDist.expect_congr _ _ _ fun p hp hw => by rw [h p.1 ⟨p.2, hp, hw⟩]
    · exact FinDist.expect_congr _ _ _ fun p hp hw => by rw [h p.1 ⟨p.2, hp, hw⟩]

/-- (S5) the defining equation of a capability component: at each source `x` it is linear under
the policy that combines the induced rule at `x` with the believed behaviour for the aim.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[CommRing K]`: the scalars form a commutative ring
* `Γ`: the aims (the index of the capability components)
* `G`: the event game form
* `hG`: the rank law of `G` (`RankLaw`): every move lowers the rank
* `J`: the data of the joint recursion
* `hr`: the hypothesis that the rule of `J` charges only actions of the list (`RuleOnList`)
* `hloc`: the hypothesis that the rule of `J` reads the values only on the list (`RuleMenuLocal`)
* `hσ`: the hypothesis that the believed behaviour `J.σ g` is on the menu for every aim `g`
* `hσ₀`: the hypothesis that the believed behaviour `J.σ₀` without an aim is on the menu
* `x`: the state
* `g`: the aim

The result: the component `g` of the joint value at `x` is `J.cont g x` at a terminal state, plus
the expectation of `J.cm g m + J.κ g m * (component g at m.dst)` under the law of the move from
`x` under `J.σ g` with the policies of the AI players taken from `inducedAt G J x`. -/
theorem joint_eq_cap (G : EventGameForm S X K D) (hG : G.RankLaw) (J : JointSpec S X K Γ)
    (hr : RuleOnList J.rule) (hloc : RuleMenuLocal J.rule) (hσ : ∀ g, (J.σ g).OnMenu G)
    (hσ₀ : J.σ₀.OnMenu G) (x : X) (g : Γ) :
    (jointValue G J x).1 g
      = (if G.isTerminal x then J.cont g x else 0)
        + (G.moveLaw ((J.σ g).updateGroup J.ai (inducedAt G J x)) x).expect fun m =>
            J.cm g m + J.κ g m * (jointValue G J m.dst).1 g := by
  have hV : jointValue G J x = (joint G J).step x (jointValue G J) :=
    Staged.value_eq hG (joint_local G J hr hloc hσ hσ₀) 0 x
  rw [hV]
  exact joint_step_fst G J x (jointValue G J) g

/-- (S5) the defining equation of the aggregate component.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[CommRing K]`: the scalars form a commutative ring
* `Γ`: the aims (the index of the capability components)
* `G`: the event game form
* `hG`: the rank law of `G` (`RankLaw`): every move lowers the rank
* `J`: the data of the joint recursion
* `hr`: the hypothesis that the rule of `J` charges only actions of the list (`RuleOnList`)
* `hloc`: the hypothesis that the rule of `J` reads the values only on the list (`RuleMenuLocal`)
* `hσ`: the hypothesis that the believed behaviour `J.σ g` is on the menu for every aim `g`
* `hσ₀`: the hypothesis that the believed behaviour `J.σ₀` without an aim is on the menu
* `x`: the state

The result: the aggregate component of the joint value at `x` is `J.F x` of its capability
components, plus the expectation of `J.κ₀ m * (aggregate at m.dst)` under the law of the move
from `x` under `J.σ₀` with the policies of the AI players taken from `inducedAt G J x`. -/
theorem joint_eq_agg (G : EventGameForm S X K D) (hG : G.RankLaw) (J : JointSpec S X K Γ)
    (hr : RuleOnList J.rule) (hloc : RuleMenuLocal J.rule) (hσ : ∀ g, (J.σ g).OnMenu G)
    (hσ₀ : J.σ₀.OnMenu G) (x : X) :
    (jointValue G J x).2
      = J.F x (jointValue G J x).1
        + (G.moveLaw (J.σ₀.updateGroup J.ai (inducedAt G J x)) x).expect fun m =>
            J.κ₀ m * (jointValue G J m.dst).2 := by
  have hV : jointValue G J x = (joint G J).step x (jointValue G J) :=
    Staged.value_eq hG (joint_local G J hr hloc hσ hσ₀) 0 x
  rw [hV]
  exact joint_step_snd G J x (jointValue G J)

/-- (S5) uniqueness of the joint recursion.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[CommRing K]`: the scalars form a commutative ring
* `Γ`: the aims (the index of the capability components)
* `G`: the event game form
* `hG`: the rank law of `G` (`RankLaw`): every move lowers the rank
* `J`: the data of the joint recursion
* `hr`: the hypothesis that the rule of `J` charges only actions of the list (`RuleOnList`)
* `hloc`: the hypothesis that the rule of `J` reads the values only on the list (`RuleMenuLocal`)
* `hσ`: the hypothesis that the believed behaviour `J.σ g` is on the menu for every aim `g`
* `hσ₀`: the hypothesis that the believed behaviour `J.σ₀` without an aim is on the menu
* `v`: the values of the states, a capability component for each aim and an aggregate
* `hv`: the hypothesis that `v` is a fixed point of the one-step operator of `joint G J`

The result: `v = jointValue G J`. -/
theorem joint_unique (G : EventGameForm S X K D) (hG : G.RankLaw) (J : JointSpec S X K Γ)
    (hr : RuleOnList J.rule) (hloc : RuleMenuLocal J.rule) (hσ : ∀ g, (J.σ g).OnMenu G)
    (hσ₀ : J.σ₀.OnMenu G) (v : X → (Γ → K) × K) (hv : ∀ x, v x = (joint G J).step x v) :
    v = jointValue G J :=
  Staged.value_unique hG (joint_local G J hr hloc hσ hσ₀) 0 v hv

/-- (S5) **if the scores do not depend on the source, the induced rule is a state policy**.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[CommRing K]`: the scalars form a commutative ring
* `Γ`: the aims (the index of the capability components)
* `G`: the event game form
* `J`: the data of the joint recursion
* `hloc`: the hypothesis that the rule of `J` reads the values only on the list (`RuleMenuLocal`)
* `hb`: the hypothesis that the scores do not depend on the source (`ScoreSourceBlind`)
* `x`: the source state
* `e`: the event type
* `y`: the pre-event state
* `he`: the hypothesis that the owner of `e` is an AI player

The result: `inducedRule G J x e y = inducedPolicy G J e y`. -/
theorem inducedRule_eq_policy (G : EventGameForm S X K D) (J : JointSpec S X K Γ)
    (hloc : RuleMenuLocal J.rule) (hb : ScoreSourceBlind G J) (x : X) (e : S.E) (y : X)
    (he : J.ai (S.owner e) = true) : inducedRule G J x e y = inducedPolicy G J e y :=
  hloc _ _ _ fun a ha => hb e y x y he a ha

/-- auxiliary: under `ScoreSourceBlind` the combined policies do not depend on the source.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[CommRing K]`: the scalars form a commutative ring
* `Γ`: the aims (the index of the capability components)
* `G`: the event game form
* `J`: the data of the joint recursion
* `hloc`: the hypothesis that the rule of `J` reads the values only on the list (`RuleMenuLocal`)
* `hb`: the hypothesis that the scores do not depend on the source (`ScoreSourceBlind`)
* `σ`: the state policy of the other movers
* `x`: the source state

The result: `σ` combined with `inducedAt G J x` for the AI players is `σ` combined with
`inducedPolicy G J`. -/
theorem updateGroup_inducedAt (G : EventGameForm S X K D) (J : JointSpec S X K Γ)
    (hloc : RuleMenuLocal J.rule) (hb : ScoreSourceBlind G J) (σ : StatePolicy S X K) (x : X) :
    σ.updateGroup J.ai (inducedAt G J x) = σ.updateGroup J.ai (inducedPolicy G J) := by
  funext e
  simp only [StatePolicy.updateGroup]
  split_ifs with he
  · funext y
    exact inducedRule_eq_policy G J hloc hb x e y he
  · rfl

/-- (S5) and then **each capability component of the joint value is a linear value** under the
policy that combines the induced rule for the AI players with the believed behaviour for the
aim.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[CommRing K]`: the scalars form a commutative ring
* `Γ`: the aims (the index of the capability components)
* `G`: the event game form
* `hG`: the rank law of `G` (`RankLaw`): every move lowers the rank
* `J`: the data of the joint recursion
* `hr`: the hypothesis that the rule of `J` charges only actions of the list (`RuleOnList`)
* `hloc`: the hypothesis that the rule of `J` reads the values only on the list (`RuleMenuLocal`)
* `hσ`: the hypothesis that the believed behaviour `J.σ g` is on the menu for every aim `g`
* `hσ₀`: the hypothesis that the believed behaviour `J.σ₀` without an aim is on the menu
* `hb`: the hypothesis that the scores do not depend on the source (`ScoreSourceBlind`)
* `g`: the aim
* `bot`: the starting values of the recursion (irrelevant under the rank law)
* `x`: the state

The result: the component `g` of the joint value at `x` is the value at `x` of
`Staged.linear G σg (J.cm g) (J.κ g) (J.cont g)`, with `σg` the policy `J.σ g` combined with
`inducedPolicy G J` for the AI players. -/
theorem joint_cap_linear (G : EventGameForm S X K D) (hG : G.RankLaw) (J : JointSpec S X K Γ)
    (hr : RuleOnList J.rule) (hloc : RuleMenuLocal J.rule) (hσ : ∀ g, (J.σ g).OnMenu G)
    (hσ₀ : J.σ₀.OnMenu G) (hb : ScoreSourceBlind G J) (g : Γ) (bot : X → K) (x : X) :
    (jointValue G J x).1 g
      = (Staged.linear G ((J.σ g).updateGroup J.ai (inducedPolicy G J)) (J.cm g) (J.κ g)
          (J.cont g)).value bot x := by
  have hπ : (inducedPolicy G J).OnMenu G := fun _ _ a ha => hr _ _ a ha
  refine congrFun (linear_value_unique G hG _ (updateGroup_onMenu (hσ g) hπ J.ai) _ _ _ bot
    (fun x => (jointValue G J x).1 g) fun x => ?_) x
  rw [joint_eq_cap G hG J hr hloc hσ hσ₀ x g, updateGroup_inducedAt G J hloc hb]
  simp only [smul_eq_mul]

/-- (S5) the same for the aggregate component: its value is its contribution at the state plus
a linear value under the policy that combines the induced rule with the believed behaviour
without an aim, in which a move contributes its factor times the contribution at its landing
state.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[CommRing K]`: the scalars form a commutative ring
* `Γ`: the aims (the index of the capability components)
* `G`: the event game form
* `hG`: the rank law of `G` (`RankLaw`): every move lowers the rank
* `J`: the data of the joint recursion
* `hr`: the hypothesis that the rule of `J` charges only actions of the list (`RuleOnList`)
* `hloc`: the hypothesis that the rule of `J` reads the values only on the list (`RuleMenuLocal`)
* `hσ`: the hypothesis that the believed behaviour `J.σ g` is on the menu for every aim `g`
* `hσ₀`: the hypothesis that the believed behaviour `J.σ₀` without an aim is on the menu
* `hb`: the hypothesis that the scores do not depend on the source (`ScoreSourceBlind`)
* `bot`: the starting values of the recursion (irrelevant under the rank law)
* `x`: the state

The result: the aggregate component of the joint value at `x` is `J.F x` of its capability
components plus the value at `x` of the linear recursion under `J.σ₀` combined with
`inducedPolicy G J`, with the contribution `J.κ₀ m * J.F m.dst (capability components at m.dst)`,
the factor `J.κ₀` and the continuation 0. -/
theorem joint_agg_linear (G : EventGameForm S X K D) (hG : G.RankLaw) (J : JointSpec S X K Γ)
    (hr : RuleOnList J.rule) (hloc : RuleMenuLocal J.rule) (hσ : ∀ g, (J.σ g).OnMenu G)
    (hσ₀ : J.σ₀.OnMenu G) (hb : ScoreSourceBlind G J) (bot : X → K) (x : X) :
    (jointValue G J x).2
      = J.F x (jointValue G J x).1
        + (Staged.linear G (J.σ₀.updateGroup J.ai (inducedPolicy G J))
            (fun m => J.κ₀ m * J.F m.dst (jointValue G J m.dst).1) J.κ₀ fun _ => 0).value bot x :=
    by
  have hπ : (inducedPolicy G J).OnMenu G := fun _ _ a ha => hr _ _ a ha
  have hb' := linear_value_unique G hG _ (updateGroup_onMenu hσ₀ hπ J.ai)
    (fun m => J.κ₀ m * J.F m.dst (jointValue G J m.dst).1) J.κ₀ (fun _ => 0) bot
    (fun x => (jointValue G J x).2 - J.F x (jointValue G J x).1) fun x => by
      rw [ite_self, zero_add, joint_eq_agg G hG J hr hloc hσ hσ₀ x,
        updateGroup_inducedAt G J hloc hb, add_sub_cancel_left]
      congr 1
      funext m
      simp only [smul_eq_mul]
      ring
  rw [← congrFun hb' x]
  ring

/-- (S5) a sufficient condition for `ScoreSourceBlind`: the contributions and factors do not
read the source of a move (for example when the rule reads only the values of the landing
states).

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[CommRing K]`: the scalars form a commutative ring
* `Γ`: the aims (the index of the capability components)
* `G`: the event game form
* `J`: the data of the joint recursion
* `hcm`: the hypothesis that, for every aim, the contribution and the factor of a move depend only
  on its event type, pre-event state, action and landing state
* `hκ₀`: the same hypothesis for the factor of the aggregate

The result: `ScoreSourceBlind G J`. -/
theorem scoreSourceBlind_of (G : EventGameForm S X K D) (J : JointSpec S X K Γ)
    (hcm : ∀ g (m m' : Move S X), m.e = m'.e → m.y = m'.y → m.a = m'.a → m.dst = m'.dst →
      J.cm g m = J.cm g m' ∧ J.κ g m = J.κ g m')
    (hκ₀ : ∀ m m' : Move S X, m.e = m'.e → m.y = m'.y → m.a = m'.a → m.dst = m'.dst →
      J.κ₀ m = J.κ₀ m') :
    ScoreSourceBlind G J := by
  intro e y x x' _ a _
  congr 1
  simp only [joint]
  rw [Prod.mk.injEq]
  constructor
  · funext g
    congr 1
    funext x''
    obtain ⟨h1, h2⟩ := hcm g ⟨x, e, y, a, x''⟩ ⟨x', e, y, a, x''⟩ rfl rfl rfl rfl
    rw [h1, h2]
  · congr 1
    funext x''
    rw [hκ₀ ⟨x, e, y, a, x''⟩ ⟨x', e, y, a, x''⟩ rfl rfl rfl rfl]

end S5

namespace ExS5

open Ex

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  The states of the example of
(S5).

It has no parameters; the result is the type of states, with the five constructors below. -/
inductive St
  /-- the first source state -/
  | x1
  /-- the second source state -/
  | x2
  /-- the pre-event state of the AI player's choice, drawn from both sources -/
  | pend
  /-- the terminal state reached by `L` -/
  | tL
  /-- the terminal state reached by `R` -/
  | tR
  deriving DecidableEq, Repr

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S5) The form: from `x1` and
from `x2` the same pending move `(choose, pend)` of the AI player is drawn; `L` lands at `tL`,
`R` at `tR`.

It has no parameters; the result is the event game form over `sig` with the states `St` and the
scalars ℚ, every wait the fixed law 1, every move a waypoint, rank 1 at `x1`, `x2` and 0
elsewhere. -/
def form : EventGameForm sig St ℚ where
  info := fun _ _ => ()
  pre := fun
    | .x1 => ⟨[((.choose, .pend), 1)]⟩
    | .x2 => ⟨[((.choose, .pend), 1)]⟩
    | _ => ⟨[]⟩
  land := fun
    | .choose, .pend, .L => ⟨[(.tL, 1)]⟩
    | .choose, .pend, .R => ⟨[(.tR, 1)]⟩
    | _, _, _ => ⟨[]⟩
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun
    | .x1 => 1
    | .x2 => 1
    | _ => 0

/-- **Shape test (task 2.1 (f)); not a definition of a metric.**  (S5) The data: one capability
component, whose contribution depends on the source of the move (1 for `L` from `x1` and for `R`
from `x2`); the score reads that component; the argmax rule.

It has no parameters; the result is that `JointSpec` over `sig`, the states `St`, ℚ and the one
aim `()`, with all factors 0 and the believed behaviours the zero policy. -/
def spec : JointSpec sig St ℚ Unit where
  ai := fun _ => true
  rule := argmaxRule
  score := fun v => v.1 ()
  cm := fun _ m => if (m.src = St.x1 ∧ m.a = Ac.L) ∨ (m.src = St.x2 ∧ m.a = Ac.R) then 1 else 0
  κ := fun _ _ => 0
  cont := fun _ _ => 0
  σ := fun _ _ _ => FinDist.zero
  F := fun _ c => c ()
  κ₀ := fun _ => 0
  σ₀ := fun _ _ => FinDist.zero

/-- (S5) the joint recursion of the example is local.

It has no parameters; the result: `joint form spec` is local. -/
theorem spec_local : (joint form spec).Local :=
  joint_local form spec argmaxRule_onList argmaxRule_menuLocal
    (fun _ _ _ _ ha => absurd ha (by simp [FinDist.Charges, FinDist.zero, spec]))
    (fun _ _ _ ha => absurd ha (by simp [FinDist.Charges, FinDist.zero, spec]))

/-- (S5) from `x1` the induced rule chooses `L`.

It has no parameters; the result: from the source `x1` the induced rule at `(choose, pend)` is
the point mass at `L`. -/
theorem induced_x1 : (inducedRule form spec .x1 .choose .pend).entries = [(.L, 1)] := by
  decide +kernel

/-- (S5) from `x2` the induced rule chooses `R`.

It has no parameters; the result: from the source `x2` the induced rule at `(choose, pend)` is
the point mass at `R`. -/
theorem induced_x2 : (inducedRule form spec .x2 .choose .pend).entries = [(.R, 1)] := by
  decide +kernel

/-- (S5) the scores depend on the source state.

It has no parameters; the result: `¬ ScoreSourceBlind form spec`. -/
theorem not_scoreSourceBlind : ¬ ScoreSourceBlind form spec := by
  intro h
  have h' := h .choose .pend .x1 .x2 rfl .L (by decide)
  revert h'
  decide +kernel

/-- (S5) **the induced rule is no state policy**: it differs at two pending moves with the same
event type and pre-event state.

It has no parameters; the result: no state policy `π` has `inducedRule form spec x e y = π e y`
at every source `x` and every pending move `(e, y)` of the AI player. -/
theorem induced_not_statePolicy :
    ¬ ∃ π : StatePolicy sig St ℚ, ∀ x e y, spec.ai (sig.owner e) = true →
      inducedRule form spec x e y = π e y := by
  rintro ⟨π, hπ⟩
  have h := congrArg FinDist.entries
    ((hπ .x1 .choose .pend rfl).trans (hπ .x2 .choose .pend rfl).symm)
  rw [induced_x1, induced_x2] at h
  simp at h

end ExS5

end Shape

end SafeAgents
