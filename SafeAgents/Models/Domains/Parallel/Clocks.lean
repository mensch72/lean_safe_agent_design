import SafeAgents.Models.Domains.Parallel.Product

/-!
# The parallel product of forms whose waits are clocks or instants

The race product of forms whose waits are clocks or instants, with ties by ruling 55.

Moved from `Trial/Parallel/Clocks.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with names,
statements, proofs and documentation comments unchanged. Specification:
`notes/parallel-evolution.md`, Sections 1.2, 2.7 and 5.
-/

namespace SafeAgents

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type}

/-- The clock of rate `Λ` in the finite family: the law of an exponential waiting time with rate
`Λ`, as the point mass on the one-piece sequence `[clock Λ]`.

* `K`: the scalars
* `[One K]`: the weight 1 of the point mass
* `Λ`: the rate

The result is a law of a waiting time. -/
def clockLaw {K : Type} [One K] (Λ : K) : WaitLaw K := FinDist.pure [WaitPiece.clock Λ]

/-- The standard weight of a clock: `E[e^(−ωτ)] = Λ/(Λ + ω)` for `τ` exponential of rate `Λ`.

* `K`: the scalars
* `[Field K]`: the division
* `ω`: the rate of the metric
* `χ`: the factor function (not read by a clock)
* `Λ`: the rate of the clock

The result is `WaitLaw.discount ω χ (clockLaw Λ) = Λ / (Λ + ω)`. -/
theorem discount_clockLaw [Field K] (ω : K) (χ : K → K) (Λ : K) :
    WaitLaw.discount ω χ (clockLaw Λ) = Λ / (Λ + ω) := by
  simp [WaitLaw.discount, WaitLaw.weightOf, clockLaw, WaitPiece.discount]

/-- The standard weight of no wait is 1.

* `K`: the scalars
* `[Field K]`: the division
* `ω`: the rate of the metric
* `χ`: the factor function

The result is `WaitLaw.discount ω χ WaitLaw.none = 1`. -/
theorem discount_none [Field K] (ω : K) (χ : K → K) :
    WaitLaw.discount ω χ (WaitLaw.none : WaitLaw K) = 1 := by
  simp [WaitLaw.discount, WaitLaw.weightOf, WaitLaw.none]

/-- The phase of a state of the clock product: no joint instant (`idle`); a joint instant, at the
pre-event state of component 1's move (`joint₁ old`, component 1's state before the instant), or
at component 2's turn (`joint₂ new`, component 1's landing).

* `X₁`: the states of component 1

The result is the type of phases. -/
inductive ClockPhase (X₁ : Type) : Type
  /-- no joint instant is in progress -/
  | idle
  /-- a joint instant, at the pre-event state of component 1's move

  * `old`: component 1's state before the instant -/
  | joint₁ (old : X₁)
  /-- a joint instant, at component 2's turn

  * `new`: component 1's landing state, applied when component 2 has moved -/
  | joint₂ (new : X₁)
  deriving DecidableEq

/-- The states of the clock product: a state of each component and the phase.

* `X₁`, `X₂`: the states of the two components

The result is the type `X₁ × X₂ × ClockPhase X₁`. -/
abbrev ClockState (X₁ X₂ : Type) : Type := X₁ × X₂ × ClockPhase X₁

namespace EventGameForm

variable {S : GameSig} {X : Type}

/-- The rate of a form at a state, 0 at a terminal state.

* `K`, `D`, `S`, `X`: the scalars, the laws of waiting times, the signature and the states
* `[Zero K]`: the rate 0
* `G`: the event game form, read for its terminal states
* `Λ`: the rate at each state
* `x`: the state

The result is `Λ x`, or 0 if `x` is terminal. -/
def rateAt [Zero K] (G : EventGameForm S X K D) (Λ : X → K) (x : X) : K :=
  if G.isTerminal x then 0 else Λ x

/-- **The clock laws of a form**: at an instant state no wait, else the clock of the state's
rate.

* `K`, `D`, `S`, `X`: the scalars, the laws of waiting times, the signature and the states
* `[Zero K]`: the 0 that "charged" refers to
* `[NoWait D]`: the law of no wait in `D`
* `G`: the event game form
* `clock`: the law in `D` of the clock of each rate
* `Λ`: the rate at each state
* `inst`: the instant states

The result is a proposition: every move from `x` has the law `noWait` if `inst x`, else
`clock (Λ x)`. -/
def ClockLaws [Zero K] [NoWait D] (G : EventGameForm S X K D) (clock : K → D) (Λ : X → K)
    (inst : X → Bool) : Prop :=
  ∀ m, G.IsMove m → G.hold m = if inst m.src then NoWait.noWait else clock (Λ m.src)

/-- Every move of the form ends an event.

* `K`, `D`, `S`, `X`: the scalars, the laws of waiting times, the signature and the states
* `[Zero K]`: the 0 that "charged" refers to
* `G`: the event game form

The result is a proposition. -/
def OneMoveEvents [Zero K] (G : EventGameForm S X K D) : Prop :=
  ∀ m, G.IsMove m → G.wp m.e m.y = true

/-- **A component of the clock product**: well-formed, one move per event, the clock laws of the
finite family, and a positive rate at every timed state that is not terminal.

* `K`, `S`, `X`: the scalars, the signature and the states (the laws are the finite family)
* `[Field K]`, `[LinearOrder K]`: an ordered field
* `G`: the event game form
* `Λ`: the rate at each state
* `inst`: the instant states

The result is a proposition, the conjunction of the fields. -/
structure ClockForm [Field K] [LinearOrder K] (G : EventGameForm S X K) (Λ : X → K)
    (inst : X → Bool) : Prop where
  /-- the form is well-formed -/
  wf : G.WF
  /-- every move ends an event -/
  oneMove : G.OneMoveEvents
  /-- the waits are the clock laws of the finite family -/
  laws : G.ClockLaws clockLaw Λ inst
  /-- at every timed state that is not terminal the rate is positive -/
  rate_pos : ∀ x, inst x = false → G.isTerminal x = false → 0 < Λ x

/-- A goal is **persistent** if every move from a state in it lands in it.

* `K`, `D`, `S`, `X`: the scalars, the laws of waiting times, the signature and the states
* `[Zero K]`: the 0 that "charged" refers to
* `G`: the event game form
* `g`: the goal, a set of states as its indicator

The result is a proposition. -/
def Persistent [Zero K] (G : EventGameForm S X K D) (g : X → Bool) : Prop :=
  ∀ m, G.IsMove m → g m.src = true → g m.dst = true

/-- **A form decided at once** at `r` for the goal `g`: `r` is an instant state that is not
terminal, every move from `r` lands at a terminal state, and if `r` is in `g` so is every landing
of `r`.

* `K`, `D`, `S`, `X`: the scalars, the laws of waiting times, the signature and the states
* `[Zero K]`: the 0 that "charged" refers to
* `G`: the event game form
* `inst`: the instant states
* `g`: the goal
* `r`: the state at which the form is decided

The result is a proposition, the conjunction of the fields. -/
structure DecidedAtOnce [Zero K] (G : EventGameForm S X K D) (inst : X → Bool) (g : X → Bool)
    (r : X) : Prop where
  /-- `r` is an instant state -/
  instant : inst r = true
  /-- `r` is not terminal -/
  not_terminal : G.isTerminal r = false
  /-- every move from `r` lands at a terminal state -/
  lands_terminal : ∀ m, G.IsMove m → m.src = r → G.isTerminal m.dst = true
  /-- if `r` is in `g`, every move from `r` lands in `g` -/
  goal_kept : g r = true → ∀ m, G.IsMove m → m.src = r → g m.dst = true

end EventGameForm

namespace EventGameForm

/-- **The parallel product of forms whose waits are clocks or instants**: an instant component
moves first; two instants form one joint event; else the race of the two clocks.  In the race
component `i` moves with probability `Λᵢ/(Λ₁ + Λ₂)` and the wait is the clock of the total rate.

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`, `D`: the scalars and the laws of waiting times
* `[Field K]`, `[DecidableEq K]`: the division of the rates and the test of the total rate 0
* `[NoWait D]`: the law of no wait in `D`
* `G₁`, `G₂`: the two event game forms
* `μ`: the mover of component 2 whose information a mover of the product reads there
* `κ`: the matching: the mover of the product that owns an event type of component 2
* `clock`: the law in `D` of the clock of each rate
* `Λ₁`, `Λ₂`: the rates of the two components at their states
* `inst₁`, `inst₂`: the instant states of the two components

The result is an event game form over `GameSig.par S₁ S₂ κ` with states `ClockState X₁ X₂`. -/
def parC [Field K] [DecidableEq K] [NoWait D] (G₁ : EventGameForm S₁ X₁ K D)
    (G₂ : EventGameForm S₂ X₂ K D) (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (clock : K → D)
    (Λ₁ : X₁ → K) (inst₁ : X₁ → Bool) (Λ₂ : X₂ → K) (inst₂ : X₂ → Bool) :
    EventGameForm (GameSig.par S₁ S₂ κ) (ClockState X₁ X₂) K D where
  info := fun i x => (G₁.info i x.1, G₂.info (μ i) x.2.1)
  pre := fun x => match x with
    | (x₁, x₂, .idle) =>
        let i₁ := inst₁ x₁ && !G₁.isTerminal x₁
        let i₂ := inst₂ x₂ && !G₂.isTerminal x₂
        let r₁ := rateAt G₁ Λ₁ x₁
        let r₂ := rateAt G₂ Λ₂ x₂
        let emb₁ := fun p : S₁.E × X₁ =>
          ((Sum.inl p.1 : S₁.E ⊕ S₂.E), ((p.2, x₂, .idle) : ClockState X₁ X₂))
        let emb₂ := fun p : S₂.E × X₂ =>
          ((Sum.inr p.1 : S₁.E ⊕ S₂.E), ((x₁, p.2, .idle) : ClockState X₁ X₂))
        if i₁ && i₂ then (G₁.pre x₁).map fun p => (Sum.inl p.1, (p.2, x₂, .joint₁ x₁))
        else if i₁ then (G₁.pre x₁).map emb₁
        else if i₂ then (G₂.pre x₂).map emb₂
        else if r₁ + r₂ = 0 then FinDist.zero
        else (((G₁.pre x₁).reweight fun _ => r₁ / (r₁ + r₂)).map emb₁).add
          (((G₂.pre x₂).reweight fun _ => r₂ / (r₁ + r₂)).map emb₂)
    | (_, _, .joint₁ _) => FinDist.zero
    | (x₁, x₂, .joint₂ new) => (G₂.pre x₂).map fun p => (Sum.inr p.1, (x₁, p.2, .joint₂ new))
  land := fun e y a => match e, a, y with
    | .inl e, .inl a, (y₁, x₂, .joint₁ old) =>
        (G₁.land e y₁ a).map fun x₁' => (old, x₂, .joint₂ x₁')
    | .inl e, .inl a, (y₁, x₂, _) => (G₁.land e y₁ a).map fun x₁' => (x₁', x₂, .idle)
    | .inr e, .inr a, (_, y₂, .joint₂ new) =>
        (G₂.land e y₂ a).map fun x₂' => (new, x₂', .idle)
    | .inr e, .inr a, (x₁, y₂, _) => (G₂.land e y₂ a).map fun x₂' => (x₁, x₂', .idle)
    | _, _, _ => FinDist.zero
  hold := fun m =>
    let instNow : Bool := match m.e with
      | .inl _ => inst₁ m.src.1
      | .inr _ => inst₂ m.src.2.1
    if instNow then NoWait.noWait
    else clock (rateAt G₁ Λ₁ m.src.1 + rateAt G₂ Λ₂ m.src.2.1)
  wp := fun e y => match e, y.2.2 with
    | .inl _, .joint₁ _ => false
    | .inl e, _ => G₁.wp e y.1
    | .inr e, _ => G₂.wp e y.2.1
  rank := fun x => match x.2.2 with
    | .joint₂ new => G₁.rank new + G₂.rank x.2.1
    | _ => G₁.rank x.1 + G₂.rank x.2.1

section Statements

variable [Field K] [DecidableEq K] [NoWait D] (G₁ : EventGameForm S₁ X₁ K D)
  (G₂ : EventGameForm S₂ X₂ K D) (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (clock : K → D)
  (Λ₁ : X₁ → K) (inst₁ : X₁ → Bool) (Λ₂ : X₂ → K) (inst₂ : X₂ → Bool)

/-- In a joint instant component 1's move is not a waypoint (goals are evaluated after both).

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parC`
* `[Field K]`, `[DecidableEq K]`, `[NoWait D]`: as in `parC`
* `G₁`, `G₂`, `μ`, `κ`, `clock`, `Λ₁`, `inst₁`, `Λ₂`, `inst₂`: the data of `parC`
* `e`: an event type of component 1
* `y₁`: component 1's pre-event state
* `x₂`: component 2's state
* `old`: component 1's state before the instant

The result is that the waypoint flag of `parC` at `(y₁, x₂, joint₁ old)` is `false`. -/
@[simp] theorem parC_wp_joint₁ (e : S₁.E) (y₁ : X₁) (x₂ : X₂) (old : X₁) :
    (parC G₁ G₂ μ κ clock Λ₁ inst₁ Λ₂ inst₂).wp (Sum.inl e) (y₁, x₂, .joint₁ old) = false := rfl

end Statements

end EventGameForm

end SafeAgents
