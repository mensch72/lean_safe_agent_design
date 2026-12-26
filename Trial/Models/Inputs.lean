import SafeAgents.Power.Axioms.Capability

/-!
# Trial: what an evaluation takes beside the model

The specification is `notes/model-design.md`, Section 7, as far as it has Lean: the numbers at
blind spots in the replacement candidate (Section 7.2), with its defining equation, its values
with no data, the factor candidate as its special case, sub-probability, the named hypotheses
`InputsLower`, `StepsSubProb` and `LandsBelow`, sequence goals and the capability read from the
record with data; the placeholder `PeopleInputs`; the mean over a belief about the present state
and the named property `WithinInfo` (Section 7.3).  Sections 7.1, 7.4 and 7.5 have no Lean.

* No form of numbers at blind spots is fixed (ruling 30): how a metric takes and uses them is
  part of each candidate metric, and the common types (the record, `WorldModel`) carry no field
  for them.  Everything here except Section 7.3 is the machinery of one candidate, (i), the
  replacement; (ii), the factor, is its special case where the data charge only states that the
  model's own landing law charges (`factorStep`); (iii), a vector of moments, is not written.
  Carrying (i) as the machinery of the linear part is the recommendation of Section 11.1,
  item 17; the boundary values of a sequence goal as a function of the state and the number of
  cells passed is its item 7.  `PeopleInputs` has no reader until the general form of
  equation (3) is written (Section 11.2, item 17).
* Not proved here (Section 11.2, item 14): "the landing bound implies capability at most volume"
  with data, under `LandsBelow` (one route).
* Section 7.3: `WithinInfo` is a named property and no law, a reading of ruling 23; a metric
  stays a function of the state, and `atBelief` is the mean over a belief, the value at the
  belief only for quantities that are linear in the law of the start state.
* Not printed in the specification and needed to compile: `replConst_none`, `replKernel_none`
  and `replKernel_rankDecreasing` (steps of the proofs of `linValueRepl_none` and
  `linValueRepl_eq`); `seqCapRepl_none` is named by the specification.
* *14 December 2026, ruling 85 (a)*: the forms here are of every type `D` of laws of waiting
  times, as those of the record (`SafeAgents/Models/Humans.lean`); at the default nothing changes.
-/

namespace SafeAgents

variable {S : GameSig} {X K D V F A : Type}

/-! ## Section 7.2: the replacement candidate

The data for a step (a state, a draw and an action) is a pair `(c*, K*)`: what the metric's
formula collects inside the step, and a discounted landing kernel, a finite measure on the states
of total mass at most 1, which need not be supported inside the model's own landing law.  At each
step an evaluation uses the data where there are some, and else the model's own step. -/

/-- what a metric is given for one step (a state, a draw and an action): what its formula
collects inside the step, and a discounted landing kernel, a finite measure on the states.
Mathematically the pair `(c*, K*)` of Section 7.2: the step contributes `c* + ∑_{x′} K*(x′) v(x′)`
to a value `v` of the landing states.

* `X`: the states, on which the landing kernel lives
* `K`: the scalars, the weights of the kernel
* `V`: the values that the formula collects

The result is the type of such pairs. -/
structure StepInput (X K V : Type) where
  /-- what the formula collects inside the step, `c*` -/
  const : V
  /-- the discounted landing kernel `K*`, a weighted list of states (of total mass at most 1
  where the hypotheses ask it) -/
  kern : FinDist K X

/-- the step that the model itself gives: nothing is collected inside, and the landing law is
weighted move by move: `c* = 0` and `K*(x′) = L_e(y, a; x′) · w(x, e, y, a, x′)`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `V`: the values collected
* `[Semiring K]`, `[Zero V]`: the product of weights, and the value 0 collected
* `G`: the game form, read for its landing law
* `w`: the weight of each move (the metric's discounting, usually `G.weight δ`)
* `x`: the state from which the step starts
* `e`, `y`: the draw, the event type and the pre-event state
* `a`: the action of the owner of `e`

The result is the input `(0, K*)` of the step. -/
def EventGameForm.ownStep [Semiring K] [Zero V] (G : EventGameForm S X K D) (w : Move S X → K)
    (x : X) (e : S.E) (y : X) (a : S.A) : StepInput X K V :=
  ⟨0, (G.land e y a).reweight fun x' => w ⟨x, e, y, a, x'⟩⟩

/-- the inputs of an evaluation: for some steps a replacement, and boundary values at the
terminal states (by the number of cells passed).

* `S`: the signature of the game form
* `X`: the states
* `K`: the scalars, the weights of the replacement kernels
* `V`: the values collected and handed across the boundary

The result is the type of such inputs. -/
structure StepInputs (S : GameSig) (X K V : Type) where
  /-- the replacement of the step from `x` with the draw `(e, y)` and the action `a`, if the
  metric has data for it (`none`: the model's own step is used) -/
  step : X → S.E → X → S.A → Option (StepInput X K V)
  /-- the boundary value `boundary x j` at a terminal state `x` when `j` cells are passed (for
  a state-set goal, `j = 0`) -/
  boundary : X → ℕ → V

/-- no inputs: no step is replaced and every boundary value is 0.

* `S`, `X`, `K`, `V`: the signature, the states, the scalars and the values, as in `StepInputs`
* `[Zero V]`: the boundary value 0

The result is the empty inputs. -/
def StepInputs.none [Zero V] : StepInputs S X K V where
  step := fun _ _ _ _ => Option.none
  boundary := fun _ _ => 0

/-- the step that an evaluation uses: the input where there is one, else the model's own
(`ownStep`).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `V`: the values collected
* `[Semiring K]`, `[Zero V]`: as in `ownStep`
* `G`: the game form, whose own step is the default
* `w`: the weight of each move (the metric's discounting, usually `G.weight δ`)
* `I`: the inputs of the evaluation
* `x`: the state from which the step starts
* `e`, `y`: the draw, the event type and the pre-event state
* `a`: the action

The result is the pair `(c*, K*)` that the evaluation uses at the step. -/
def EventGameForm.stepWith [Semiring K] [Zero V] (G : EventGameForm S X K D) (w : Move S X → K)
    (I : StepInputs S X K V) (x : X) (e : S.E) (y : X) (a : S.A) : StepInput X K V :=
  (I.step x e y a).getD (G.ownStep w x e y a)

/-! ### The formula

For the goal "reach the target g", with `B` the value below the target and `hit` read with the
waypoint flag of the draw: `B(x) = [x terminal] · boundary(x, 0) + E ( c* + Σ K*(x′) (hit +
(1 − hit) B(x′)) )`, and `C(x) = 1` in `g`, `B(x)` otherwise.  `gacRepl` is `C`; `linValueRepl`
with the arrival terms `cm = hit`, `κ = 1 − hit` is `B`.  The number handed across a boundary for
equation (1) is `B`. -/

/-- the kernel of the linear system with inputs: the factor `κ` is read at the landing.
In a formula,
`k(x, x′) = ∑_{(e, y)} pre_x(e, y) ∑_a σ(e, y)(a) K*_{x,e,y,a}(x′) · κ(x, e, y, a, x′)`, with `K*`
the kernel of the step that `stepWith` gives.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `V`: the values of the inputs (not read by the kernel)
* `[Semiring K]`, `[Zero V]`: the arithmetic of the weights, and the 0 of the model's own steps
* `G`: the game form, read for its draws and its own steps
* `w`: the weight of each move (the metric's discounting, usually `G.weight δ`)
* `I`: the inputs of the evaluation
* `σ`: the state policy under which the model is evaluated (the closed model)
* `κ`: the factor of each move on the value of its landing state

The result is a finite kernel from the states to the states. -/
def EventGameForm.replKernel [Semiring K] [Zero V] (G : EventGameForm S X K D) (w : Move S X → K)
    (I : StepInputs S X K V) (σ : StatePolicy S X K) (κ : Move S X → K) : FinKernel K X X :=
  fun x => (G.pre x).bind fun p => (σ p.1 p.2).bind fun a =>
    (G.stepWith w I x p.1 p.2 a).kern.reweight fun x' => κ ⟨x, p.1, p.2, a, x'⟩

/-- the constant of the linear system with inputs: `[x terminal] · boundary(x, 0)` plus the
expectation over the draw and the action of `c* + ∑_{x′} K*(x′) cm(x, e, y, a, x′)`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `G`: the game form
* `w`: the weight of each move (the metric's discounting, usually `G.weight δ`)
* `I`: the inputs of the evaluation
* `σ`: the state policy under which the model is evaluated (the closed model)
* `cm`: the contribution of each move, collected at its landing
* `x`: the state

The result is the constant at `x`, an element of `V`. -/
def EventGameForm.replConst [Semiring K] [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (w : Move S X → K) (I : StepInputs S X K V)
    (σ : StatePolicy S X K) (cm : Move S X → V) (x : X) : V :=
  (if G.isTerminal x then I.boundary x 0 else 0)
    + (G.pre x).expect fun p => (σ p.1 p.2).expect fun a =>
        (G.stepWith w I x p.1 p.2 a).const
          + (G.stepWith w I x p.1 p.2 a).kern.expect fun x' => cm ⟨x, p.1, p.2, a, x'⟩

/-- a linear value with inputs at skipped steps and at exits: the solution `B` of
`B = replConst + replKernel · B` by backward induction on the rank (`linSolve`), that is
`B(x) = [x terminal] · boundary(x, 0) + E(c* + ∑ K*(x′)(cm + κ B(x′)))`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `G`: the game form
* `w`: the weight of each move (the metric's discounting, usually `G.weight δ`)
* `I`: the inputs of the evaluation
* `σ`: the state policy under which the model is evaluated (the closed model)
* `cm`: the contribution of each move, collected at its landing
* `κ`: the factor of each move on the value of its landing state

The result is the value, a function from the states to `V`. -/
noncomputable def EventGameForm.linValueRepl [Semiring K] [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (w : Move S X → K) (I : StepInputs S X K V)
    (σ : StatePolicy S X K) (cm : Move S X → V) (κ : Move S X → K) : X → V :=
  linSolve G.rank (G.replConst w I σ cm) (G.replKernel w I σ κ).toKern

/-- the capability of a state-set goal with inputs: the general form of equation (1).  It is `C`
of the formula above: 1 in the goal, else the linear value with the arrival terms `cm = hit`,
`κ = 1 − hit`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: the arithmetic of the weights
* `G`: the game form
* `w`: the weight of each move (the metric's discounting, usually `G.weight δ`)
* `I`: the inputs, with values in the scalars `K`
* `σ`: the state policy under which the model is evaluated (the closed model)
* `g`: the goal, a set of states as its indicator
* `x`: the start state

The result is the capability of reaching `g` from `x`, an element of `K`. -/
noncomputable def EventGameForm.gacRepl [Semiring K] (G : EventGameForm S X K D)
    (w : Move S X → K) (I : StepInputs S X K K) (σ : StatePolicy S X K) (g : X → Bool) (x : X) :
    K :=
  if g x then 1
  else G.linValueRepl w I σ (fun m => if G.hit g m then 1 else 0)
    (fun m => if G.hit g m then 0 else 1) x

/-! ### What is proved of it

The defining equation, under the hypothesis `InputsLower` (every kernel `K*` charges only states
of lower rank; the model's own steps have this by `RankLaw`); with no data the value is the linear
value of Section 2.6 with the boundary values 0. -/

/-- named hypothesis on the inputs: the kernel of every input charges only states of lower
rank.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `V`: the values of the inputs
* `[Semiring K]`: the 0 of the weights (to say which states are charged)
* `G`: the game form, read for its rank
* `I`: the inputs of the evaluation

The result is the proposition: for every replaced step `s` from `x` and every `x′` that `s.kern`
charges, `G.rank x′ < G.rank x`. -/
def EventGameForm.InputsLower [Semiring K] (G : EventGameForm S X K D)
    (I : StepInputs S X K V) : Prop :=
  ∀ x e y a s, I.step x e y a = some s → ∀ x', s.kern.Charges x' → G.rank x' < G.rank x

/-- needed to compile (a step of the proof of `linValueRepl_eq`): under `InputsLower` the kernel
with inputs charges only states of lower rank.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `V`: the values of the inputs
* `[Semiring K]`, `[Zero V]`: as in `replKernel`
* `G`: the game form
* `hG`: the rank law of `G` (every move lowers the rank)
* `σ`: the state policy
* `hσ`: `σ` charges menu actions only
* `w`: the weight of each move (the metric's discounting, usually `G.weight δ`)
* `I`: the inputs of the evaluation
* `hI`: every replacement kernel charges only states of lower rank (`InputsLower`)
* `κ`: the factor of each move

The result is `RankDecreasingL G.rank (G.replKernel w I σ κ)`. -/
theorem EventGameForm.replKernel_rankDecreasing [Semiring K] [Zero V]
    (G : EventGameForm S X K D) (hG : G.RankLaw) {σ : StatePolicy S X K} (hσ : σ.OnMenu G)
    (w : Move S X → K) {I : StepInputs S X K V} (hI : G.InputsLower I) (κ : Move S X → K) :
    RankDecreasingL G.rank (G.replKernel w I σ κ) := by
  have key : ∀ x, ∀ p ∈ (G.replKernel w I σ κ x).entries, p.2 ≠ 0 →
      G.rank p.1 < G.rank x := by
    intro x p hp hw
    obtain ⟨p1, hp1, r, hr, rfl⟩ := FinDist.mem_entries_bind.1 hp
    obtain ⟨pa, hpa, s, hs, rfl⟩ := FinDist.mem_entries_bind.1 hr
    obtain ⟨pk, hpk, rfl⟩ := FinDist.mem_entries_reweight.1 hs
    have h1 : p1.2 ≠ 0 := by rintro h; apply hw; simp [h]
    have ha : pa.2 ≠ 0 := by rintro h; apply hw; simp [h]
    have hk : pk.2 ≠ 0 := by rintro h; apply hw; simp [h]
    cases hstep : I.step x p1.1.1 p1.1.2 pa.1 with
    | none =>
      simp only [stepWith, hstep, Option.getD_none, ownStep] at hpk
      obtain ⟨pl, hpl, rfl⟩ := FinDist.mem_entries_reweight.1 hpk
      have hl : pl.2 ≠ 0 := by rintro h; apply hk; simp [h]
      exact hG ⟨x, p1.1.1, p1.1.2, pa.1, pl.1⟩
        ⟨⟨p1.2, hp1, h1⟩, hσ _ _ pa.1 ⟨pa.2, hpa, ha⟩, ⟨pl.2, hpl, hl⟩⟩
    | some st =>
      simp only [stepWith, hstep, Option.getD_some] at hpk
      exact hI x _ _ _ st hstep pk.1 ⟨pk.2, hpk, hk⟩
  exact fun x y ⟨w', hp, hw⟩ => key x (y, w') hp hw

/-- **the defining equation** of the linear value with replaced steps: at a step, what the
input collects, plus the kernel of the input applied to the arrival terms of the move.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `G`: the game form
* `hG`: the rank law of `G`
* `σ`: the state policy
* `hσ`: `σ` charges menu actions only
* `w`: the weight of each move (the metric's discounting, usually `G.weight δ`)
* `I`: the inputs of the evaluation
* `hI`: every replacement kernel charges only states of lower rank (`InputsLower`)
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `x`: the state at which the equation is read

The result is the equation `B(x) = [x terminal] · boundary(x, 0) + E(c* + ∑ K*(x′)(cm + κ B(x′)))`
with `B = G.linValueRepl w I σ cm κ`. -/
theorem EventGameForm.linValueRepl_eq [Semiring K] [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (hG : G.RankLaw) {σ : StatePolicy S X K} (hσ : σ.OnMenu G)
    (w : Move S X → K) {I : StepInputs S X K V} (hI : G.InputsLower I) (cm : Move S X → V)
    (κ : Move S X → K) (x : X) :
    G.linValueRepl w I σ cm κ x
      = (if G.isTerminal x then I.boundary x 0 else 0)
        + (G.pre x).expect fun p => (σ p.1 p.2).expect fun a =>
            (G.stepWith w I x p.1 p.2 a).const
              + (G.stepWith w I x p.1 p.2 a).kern.expect fun x' =>
                  cm ⟨x, p.1, p.2, a, x'⟩
                    + κ ⟨x, p.1, p.2, a, x'⟩ • G.linValueRepl w I σ cm κ x' := by
  unfold linValueRepl
  rw [linSolve_eq (G.replKernel_rankDecreasing hG hσ w hI κ).toKern]
  simp only [replConst, replKernel, FinKernel.toKern, FinDist.expect_toFinsupp,
    FinDist.expect_bind, FinDist.expect_reweight, add_assoc, ← FinDist.expect_add_fun]

/-- needed to compile (a step of the proof of `linValueRepl_none`): with no inputs the constant
is the one of Section 2.6.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `G`: the game form
* `w`: the weight of each move (the metric's discounting, usually `G.weight δ`)
* `σ`: the state policy under which the model is evaluated (the closed model)
* `cm`: the contribution of each move

The result is the equation `replConst = linConst σ (w • cm) 0` with no inputs. -/
theorem EventGameForm.replConst_none [Semiring K] [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (w : Move S X → K) (σ : StatePolicy S X K) (cm : Move S X → V) :
    G.replConst w (StepInputs.none : StepInputs S X K V) σ cm
      = G.linConst σ (fun m => w m • cm m) fun _ => 0 := by
  funext x
  simp only [replConst, stepWith, StepInputs.none, Option.getD_none, ownStep, zero_add,
    linConst, moveLaw, FinDist.expect_bind, FinDist.expect_map, FinDist.expect_reweight]

/-- needed to compile (a step of the proof of `linValueRepl_none`): with no inputs the kernel is
the one of Section 2.6.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `V`: the values of the (empty) inputs
* `[Semiring K]`, `[Zero V]`: as in `replKernel`
* `G`: the game form
* `w`: the weight of each move (the metric's discounting, usually `G.weight δ`)
* `σ`: the state policy under which the model is evaluated (the closed model)
* `κ`: the factor of each move

The result is the equation of the two kernels, with the factor `w · κ` in `linKernel`. -/
theorem EventGameForm.replKernel_none [Semiring K] [Zero V] (G : EventGameForm S X K D)
    (w : Move S X → K) (σ : StatePolicy S X K) (κ : Move S X → K) :
    (G.replKernel w (StepInputs.none : StepInputs S X K V) σ κ).toKern
      = (G.linKernel σ fun m => w m * κ m).toKern := by
  funext x
  simp only [FinKernel.toKern, FinDist.toFinsupp, replKernel, stepWith, StepInputs.none,
    Option.getD_none, ownStep, linKernel, moveLaw, FinDist.expect_bind, FinDist.expect_map,
    FinDist.expect_reweight, mul_smul]

/-- with no inputs the linear value with replaced steps is the linear value of Section 2.6.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `G`: the game form
* `w`: the weight of each move (the metric's discounting, usually `G.weight δ`)
* `σ`: the state policy under which the model is evaluated (the closed model)
* `cm`: the contribution of each move
* `κ`: the factor of each move

The result is the equation `linValueRepl w none σ cm κ = linValue w σ cm κ 0` (boundary 0). -/
theorem EventGameForm.linValueRepl_none [Semiring K] [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (w : Move S X → K) (σ : StatePolicy S X K) (cm : Move S X → V)
    (κ : Move S X → K) :
    G.linValueRepl w (StepInputs.none : StepInputs S X K V) σ cm κ
      = G.linValue w σ cm κ fun _ => 0 := by
  unfold linValueRepl linValue
  rw [replConst_none, replKernel_none]

/-- with no inputs the capability of a state-set goal is `gac` with the boundary values 0.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: the arithmetic of the weights
* `G`: the game form
* `w`: the weight of each move (the metric's discounting, usually `G.weight δ`)
* `σ`: the state policy under which the model is evaluated (the closed model)
* `g`: the goal, a set of states as its indicator

The result is the equation `G.gacRepl w none σ g = G.gac w σ g 0`, as functions of the state. -/
theorem EventGameForm.gacRepl_none [Semiring K] (G : EventGameForm S X K D) (w : Move S X → K)
    (σ : StatePolicy S X K) (g : X → Bool) :
    G.gacRepl w StepInputs.none σ g = G.gac w σ g fun _ => 0 := by
  funext x
  unfold gacRepl gac gacBelow
  rw [linValueRepl_none]

/-! ### The factor candidate

A weight `wt` on the model's own landing law `P` and a contribution `c` beside it:
`K*(x′) = P(x′) · wt(x′)`.  A pair `(c*, K*)` has this form exactly if `K*` charges only states
that `P` charges; the contribution is not scaled by the weight. -/

/-- the factor form: a weight on the model's own landing law, and a contribution:
`(c, K*)` with `K*(x′) = L_e(y, a; x′) · wt(x′)`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `V`: the values collected
* `[Semiring K]`: the product of weights
* `G`: the game form, read for its landing law
* `c`: the contribution `c*`, not scaled by the weight
* `wt`: the weight on each landing state
* `e`, `y`: the draw, the event type and the pre-event state
* `a`: the action

The result is the input `(c, K*)` of the step. -/
def EventGameForm.factorStep [Semiring K] (G : EventGameForm S X K D) (c : V) (wt : X → K)
    (e : S.E) (y : X) (a : S.A) : StepInput X K V :=
  ⟨c, (G.land e y a).reweight wt⟩

/-- the model's own step is the factor form with the model's own weight and no contribution.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `V`: the values collected
* `[Semiring K]`, `[Zero V]`: as in `ownStep`
* `G`: the game form
* `w`: the weight of each move (the metric's discounting, usually `G.weight δ`)
* `x`: the state from which the step starts
* `e`, `y`: the draw
* `a`: the action

The result is the equation `G.factorStep 0 (x′ ↦ w(x, e, y, a, x′)) e y a = G.ownStep w x e y a`,
by definition. -/
theorem EventGameForm.factorStep_own [Semiring K] [Zero V] (G : EventGameForm S X K D)
    (w : Move S X → K) (x : X) (e : S.E) (y : X) (a : S.A) :
    G.factorStep (0 : V) (fun x' => w ⟨x, e, y, a, x'⟩) e y a = G.ownStep w x e y a := rfl

/-! ### Sub-probability, and the landing bound

`StepsSubProb` is the hypothesis under which one step of the model with data is a
sub-probability (`UnitWeight` is sufficient for the model's own steps, not necessary).
`LandsBelow bound`: a step that ends an event has `K*(x′) ≤ bound(x′)`, every other step a kernel
of mass at most 1; the bound of Section 5.6 is `Ψ({x′})/p₀`. -/

/-- the one-step kernel of a model with inputs: the draw, then the action under `σ`, then the
kernel `K*` of the step that `stepWith` gives (no factor).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `V`: the values of the inputs (not read)
* `[Semiring K]`, `[Zero V]`: as in `replKernel`
* `G`: the game form
* `w`: the weight of each move (the metric's discounting, usually `G.weight δ`)
* `I`: the inputs of the evaluation
* `σ`: the state policy under which the model is evaluated (the closed model)

The result is a finite kernel from the states to the states. -/
def EventGameForm.replStep [Semiring K] [Zero V] (G : EventGameForm S X K D) (w : Move S X → K)
    (I : StepInputs S X K V) (σ : StatePolicy S X K) : FinKernel K X X := fun x =>
  (G.pre x).bind fun p => (σ p.1 p.2).bind fun a => (G.stepWith w I x p.1 p.2 a).kern

/-- named hypothesis: every step that an evaluation uses has a kernel of mass at most 1.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `V`: the values of the inputs
* `[Semiring K]`, `[PartialOrder K]`, `[Zero V]`: the arithmetic and the order of the masses
* `G`: the game form
* `w`: the weight of each move (the metric's discounting, usually `G.weight δ`)
* `I`: the inputs of the evaluation

The result is the proposition: for every `x`, `e`, `y`, `a`, the kernel of `G.stepWith w I x e y a`
is a sub-probability (`IsSubProb`: weights `≥ 0`, total mass `≤ 1`). -/
def EventGameForm.StepsSubProb [Semiring K] [PartialOrder K] [Zero V] (G : EventGameForm S X K D)
    (w : Move S X → K) (I : StepInputs S X K V) : Prop :=
  ∀ x e y a, (G.stepWith w I x e y a).kern.IsSubProb

/-- with it, one step of the model with inputs is a sub-probability.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `V`: the values of the inputs
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring of weights
* `[Zero V]`: as in `replStep`
* `[WaitWF D]`: the well-formedness predicate on the laws of waiting times (for `G.WF`)
* `G`: the game form
* `hG`: `G` is well formed
* `σ`: the state policy
* `hσ`: `σ` is a policy at the draws of `G`
* `w`: the weight of each move (the metric's discounting, usually `G.weight δ`)
* `I`: the inputs of the evaluation
* `hI`: every step the evaluation uses has a kernel of mass at most 1 (`StepsSubProb`)
* `x`: the start state of the step

The result is that `G.replStep w I σ x` is a sub-probability. -/
theorem EventGameForm.replStep_isSubProb [Semiring K] [PartialOrder K] [IsOrderedRing K]
    [Zero V] [WaitWF D] (G : EventGameForm S X K D) (hG : G.WF) {σ : StatePolicy S X K}
    (hσ : σ.IsPolicyAtDraws G) {w : Move S X → K} {I : StepInputs S X K V}
    (hI : G.StepsSubProb w I) (x : X) : (G.replStep w I σ x).IsSubProb :=
  FinDist.IsSubProb.bind (G.pre_isSubProb hG x) fun p hp hw =>
    FinDist.IsSubProb.bind
      (hσ.prob x p.1 ⟨p.2, hp, hw⟩ (hG.menu_ok x p.1 ⟨p.2, hp, hw⟩).1).isSubProb
      fun q _ _ => hI x p.1.1 p.1.2 q.1

/-- named hypothesis for "the landing bound implies capability at most volume" with inputs: a
step that ends an event has a kernel below the bound, and a step that does not end one has a
kernel of mass at most 1.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `V`: the values of the inputs
* `[Semiring K]`, `[PartialOrder K]`, `[Zero V]`: the arithmetic and the order of the weights
* `G`: the game form, read for its waypoint flags
* `w`: the weight of each move (the metric's discounting, usually `G.weight δ`)
* `I`: the inputs of the evaluation
* `bound`: the bound on the kernel at each landing state (in Section 5.6, `Ψ({x′})/p₀`)

The result is a proposition, the conjunction of the two fields. -/
structure EventGameForm.LandsBelow [Semiring K] [PartialOrder K] [Zero V]
    (G : EventGameForm S X K D) (w : Move S X → K) (I : StepInputs S X K V) (bound : X → K) :
    Prop where
  /-- a step whose draw is a waypoint (ends an event) has `K*(x′) ≤ bound(x′)` at every `x′` -/
  ending : ∀ x e y a, G.wp e y = true →
    ∀ x', (G.stepWith w I x e y a).kern.toFinsupp x' ≤ bound x'
  /-- a step whose draw is not a waypoint has a kernel of mass at most 1 -/
  inside : ∀ x e y a, G.wp e y = false → (G.stepWith w I x e y a).kern.IsSubProb

/-! ### Sequence goals, and the capability read from the record

A replaced step keeps the waypoint flag of its draw; what the data collect inside the step is not
read, so a waypoint of a finer model inside the step does not count for a sequence goal of the
coarser model.  `capabilityRepl` is the general form of equation (1) in the replacement
candidate. -/

/-- the kernel of a sequence goal with inputs: a replaced step keeps the waypoint flag of its
draw, and what an input collects inside the step is not read.  On the pairs `(x, j)` of a
state and the number of cells passed, it follows the leg `j`: its policy chooses, the kernel of
the step is cut to 0 at a waypoint landing outside the leg's cell, and `j` grows at a waypoint.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: the arithmetic of the weights
* `G`: the game form
* `w`: the weight of each move (the metric's discounting, usually `G.weight δ`)
* `I`: the inputs, with values in the scalars `K`
* `legs`: the legs of the sequence goal, a state policy and a cell for each target in turn

The result is a finite kernel on the pairs (state, number of cells passed); it is 0 once every
leg is passed. -/
def EventGameForm.seqKernelRepl [Semiring K] (G : EventGameForm S X K D) (w : Move S X → K)
    (I : StepInputs S X K K) (legs : List (EventGameForm.Leg S X K)) :
    FinKernel K (X × ℕ) (X × ℕ) := fun s =>
  match legs[s.2]? with
  | none => FinDist.zero
  | some st => (G.pre s.1).bind fun p => (st.1 p.1 p.2).bind fun a =>
      ((G.stepWith w I s.1 p.1 p.2 a).kern.reweight fun x' =>
        if G.wp p.1 p.2 && !st.2 x' then 0 else 1).map fun x' =>
          (x', if G.wp p.1 p.2 then s.2 + 1 else s.2)

/-- the capability of a sequence goal with inputs: the solution of the waypoint-sequence system
with the constant `seqConst` (boundary values from `I.boundary`) and the kernel `seqKernelRepl`,
read at `(x, 0)`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: the arithmetic of the weights
* `G`: the game form
* `w`: the weight of each move (the metric's discounting, usually `G.weight δ`)
* `I`: the inputs, with values in the scalars `K`
* `legs`: the legs of the sequence goal
* `x`: the start state

The result is the capability of passing all the cells in order from `x`, an element of `K`. -/
noncomputable def EventGameForm.seqCapRepl [Semiring K] (G : EventGameForm S X K D)
    (w : Move S X → K) (I : StepInputs S X K K) (legs : List (EventGameForm.Leg S X K))
    (x : X) : K :=
  linSolve (fun s : X × ℕ => G.rank s.1) (G.seqConst legs.length I.boundary)
    (G.seqKernelRepl w I legs).toKern (x, 0)

/-- with no inputs it is `seqCap` (Section 5.3) with the boundary values 0 (named in Section 7.2;
needed for `capabilityRepl_none`).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: the arithmetic of the weights
* `G`: the game form
* `w`: the weight of each move (the metric's discounting, usually `G.weight δ`)
* `legs`: the legs of the sequence goal

The result is the equation `G.seqCapRepl w none legs = G.seqCap w legs 0`, as functions of the
state. -/
theorem EventGameForm.seqCapRepl_none [Semiring K] (G : EventGameForm S X K D)
    (w : Move S X → K) (legs : List (EventGameForm.Leg S X K)) :
    G.seqCapRepl w StepInputs.none legs = G.seqCap w legs fun _ _ => 0 := by
  funext x
  unfold seqCapRepl seqCap
  have hk : (G.seqKernelRepl w StepInputs.none legs).toKern = (G.seqKernel w legs).toKern := by
    funext s
    simp only [FinKernel.toKern, seqKernelRepl, seqKernel]
    cases legs[s.2]? with
    | none => rfl
    | some st =>
      simp only [FinDist.toFinsupp, stepWith, StepInputs.none, Option.getD_none, ownStep,
        moveLawAt, moveLaw, FinDist.expect_bind, FinDist.expect_map, FinDist.expect_reweight]
  rw [hk]
  rfl

/-- the capability of a goal with inputs, read from the record: the general form of
equation (1).  A state-set goal reads the replaced steps and the boundary values; a sequence
goal reads the kernels of the replaced steps and the boundary values.  A reach goal with one aim
`a` gives `gacRepl` under the policy `H.aimed G π h a`; a waypoint goal gives `seqCapRepl` with the
legs that pair the policy of each aim with its cell (`zip`: the shorter list counts); a reach goal
with no aim or several aims gives 0.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `F`, `A`: the goal families and the aims of the record
* `[Semiring K]`: the arithmetic of the weights
* `H`: the record, read for the policies under an aim
* `G`: the game form
* `w`: the weight of each move (the metric's discounting, usually `G.weight δ`)
* `I`: the inputs, with values in the scalars `K`
* `π`: the profile of the modeller's own movers (and of chance and the ambiguity agent)
* `h`: the human whose capability is taken

Applied to a meaning, a list of aims and a start state (the unnamed arguments), the result is the
capability, an element of `K`. -/
noncomputable def HumanModel.capabilityRepl [Semiring K] (H : HumanModel S F A X K)
    (G : EventGameForm S X K D) (w : Move S X → K) (I : StepInputs S X K K) (π : Profile S K)
    (h : S.M) : Meaning X → List A → X → K
  | .reach t, [a] => G.gacRepl w I (H.aimed G π h a) t
  | .waypoints cells, as => G.seqCapRepl w I ((as.map (H.aimed G π h)).zip cells)
  | .reach _, _ => fun _ => 0

/-- with no inputs it is the capability of Section 6.4 with the boundary values 0.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `F`, `A`: the goal families and the aims of the record
* `[Semiring K]`: the arithmetic of the weights
* `H`: the record
* `G`: the game form
* `w`: the weight of each move (the metric's discounting, usually `G.weight δ`)
* `π`: the profile of the modeller's own movers
* `h`: the human
* `μ`: the meaning of the goal
* `as`: the aims, one per target

The result is the equation `H.capabilityRepl G w none π h μ as = H.capability G w π h 0 μ as`. -/
theorem HumanModel.capabilityRepl_none [Semiring K] (H : HumanModel S F A X K)
    (G : EventGameForm S X K D) (w : Move S X → K) (π : Profile S K) (h : S.M) (μ : Meaning X)
    (as : List A) :
    H.capabilityRepl G w StepInputs.none π h μ as
      = H.capability G w π h (fun _ _ => 0) μ as := by
  cases μ with
  | reach t =>
    match as with
    | [] => rfl
    | [a] => exact G.gacRepl_none w (H.aimed G π h a) t
    | _ :: _ :: _ => rfl
  | waypoints cells => exact G.seqCapRepl_none w _

/-! ### People inside a player, and people left to chance

A placeholder of the replacement candidate: it fixes what the data of the last two rows of the
table of Section 7.2 are indexed by, and has no reader yet.  Whose power counts is an argument of
the aggregating metrics (ruling 12); who is summed where is the candidate's rule (ruling 28). -/

/-- what a metric that aggregates over humans is given for the people whom the model does not
have as single players: a value for each player that stands for several people, and a value for
the people whom the model leaves to chance.  A placeholder with no reader yet.

* `S`: the signature of the game form (its movers)
* `X`: the states
* `V`: the values given

The result is the type of such inputs. -/
structure PeopleInputs (S : GameSig) (X V : Type) where
  /-- the value at each state for each player that stands for several people -/
  group : S.M → X → V
  /-- the value at each state for the people whom the model leaves to chance -/
  absent : X → V

/-! ## Section 7.3: the belief about the present state

A world model contains no present state; the modeller's belief about it is a separate item of
its state, one for each model (ruling 23), and a metric stays a function of the state.  Two named
properties, no laws (a reading of ruling 23): the belief lies within one information state of the
modeller's mover (`WithinInfo`); two beliefs of one modeller in two of its models are consistent
where one is the image of the other (`MergedAlong`, `SafeAgents/Models/World.lean`). -/

/-- the mean over a belief of a function of the state: `∑_x b(x) • v(x)` (`FinDist.expect`).

* `X`: the states
* `K`: the scalars, the weights of the belief
* `V`: the values of the function
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `b`: the modeller's belief about the present state, a weighted list of states
* `v`: the function of the state that is averaged (for example a metric)

The result is the mean, an element of `V`. -/
def atBelief [Semiring K] [AddCommMonoid V] [Module K V] (b : FinDist K X) (v : X → V) : V :=
  b.expect v

/-- named property, reading (Section 7.3, ruling 23): the belief lies within one information
state of the mover `i`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Zero K]`: the 0 of the weights (to say which states are charged)
* `G`: the game form, read for its information map
* `i`: the mover (the modeller's) whose information state is asked
* `b`: the belief about the present state

The result is the proposition: any two states that `b` charges give `i` the same information
state. -/
def EventGameForm.WithinInfo [Zero K] (G : EventGameForm S X K D) (i : S.M) (b : FinDist K X) :
    Prop :=
  ∀ x x', b.Charges x → b.Charges x' → G.info i x = G.info i x'

end SafeAgents
