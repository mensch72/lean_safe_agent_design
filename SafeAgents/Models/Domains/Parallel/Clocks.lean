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

/-- the clock of rate `Λ` in the finite family -/
def clockLaw {K : Type} [One K] (Λ : K) : WaitLaw K := FinDist.pure [WaitPiece.clock Λ]

/-- the standard weight of a clock -/
theorem discount_clockLaw [Field K] (ω : K) (χ : K → K) (Λ : K) :
    WaitLaw.discount ω χ (clockLaw Λ) = Λ / (Λ + ω) := by
  simp [WaitLaw.discount, WaitLaw.weightOf, clockLaw, WaitPiece.discount]

/-- the standard weight of no wait -/
theorem discount_none [Field K] (ω : K) (χ : K → K) :
    WaitLaw.discount ω χ (WaitLaw.none : WaitLaw K) = 1 := by
  simp [WaitLaw.discount, WaitLaw.weightOf, WaitLaw.none]

/-- the phase of a state of the clock product: no joint instant (`idle`); a joint instant, at the
pre-event state of component 1's move (`joint₁ old`, component 1's state before the instant), or
at component 2's turn (`joint₂ new`, component 1's landing) -/
inductive ClockPhase (X₁ : Type) : Type
  | idle
  | joint₁ (old : X₁)
  | joint₂ (new : X₁)
  deriving DecidableEq

/-- the states of the clock product -/
abbrev ClockState (X₁ X₂ : Type) : Type := X₁ × X₂ × ClockPhase X₁

namespace EventGameForm

variable {S : GameSig} {X : Type}

/-- the rate of a form at a state, 0 at a terminal state -/
def rateAt [Zero K] (G : EventGameForm S X K D) (Λ : X → K) (x : X) : K :=
  if G.isTerminal x then 0 else Λ x

/-- **the clock laws of a form**: at an instant state no wait, else the clock of the state's
rate -/
def ClockLaws [Zero K] [NoWait D] (G : EventGameForm S X K D) (clock : K → D) (Λ : X → K)
    (inst : X → Bool) : Prop :=
  ∀ m, G.IsMove m → G.hold m = if inst m.src then NoWait.noWait else clock (Λ m.src)

/-- every move of the form ends an event -/
def OneMoveEvents [Zero K] (G : EventGameForm S X K D) : Prop :=
  ∀ m, G.IsMove m → G.wp m.e m.y = true

/-- **a component of the clock product**: well-formed, one move per event, the clock laws of the
finite family, and a positive rate at every timed state that is not terminal -/
structure ClockForm [Field K] [LinearOrder K] (G : EventGameForm S X K) (Λ : X → K)
    (inst : X → Bool) : Prop where
  wf : G.WF
  oneMove : G.OneMoveEvents
  laws : G.ClockLaws clockLaw Λ inst
  rate_pos : ∀ x, inst x = false → G.isTerminal x = false → 0 < Λ x

/-- a goal is **persistent** if every move from a state in it lands in it -/
def Persistent [Zero K] (G : EventGameForm S X K D) (g : X → Bool) : Prop :=
  ∀ m, G.IsMove m → g m.src = true → g m.dst = true

/-- **a form decided at once** at `r` for the goal `g`: `r` is an instant state that is not
terminal, every move from `r` lands at a terminal state, and if `r` is in `g` so is every landing
of `r` -/
structure DecidedAtOnce [Zero K] (G : EventGameForm S X K D) (inst : X → Bool) (g : X → Bool)
    (r : X) : Prop where
  instant : inst r = true
  not_terminal : G.isTerminal r = false
  lands_terminal : ∀ m, G.IsMove m → m.src = r → G.isTerminal m.dst = true
  goal_kept : g r = true → ∀ m, G.IsMove m → m.src = r → g m.dst = true

end EventGameForm

namespace EventGameForm

/-- **the parallel product of forms whose waits are clocks or instants**: an instant component
moves first; two instants form one joint event; else the race of the two clocks -/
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

/-- in a joint instant component 1's move is not a waypoint (goals are evaluated after both) -/
@[simp] theorem parC_wp_joint₁ (e : S₁.E) (y₁ : X₁) (x₂ : X₂) (old : X₁) :
    (parC G₁ G₂ μ κ clock Λ₁ inst₁ Λ₂ inst₂).wp (Sum.inl e) (y₁, x₂, .joint₁ old) = false := rfl

end Statements

end EventGameForm

end SafeAgents
