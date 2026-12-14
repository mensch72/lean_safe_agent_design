import Trial.Parallel.Product
import SafeAgents.Power.Metrics

/-!
# The parallel product of forms whose waits are clocks or instants (plan task 2.19 (b), (d))

Specification: `notes/parallel-evolution.md`, Sections 1.2, 2.7 and 5; ties by ruling 55.

For forms whose every event is one move and whose law at a state is the clock of the state's rate
or no wait (an *instant* state), the race needs neither the time nor a pending draw: the race of
two clocks is the clock of the sum of the rates, and component i wins with the probability of its
share.  Two clocks tie with probability 0; two instants at the same time form one joint event
(ruling 55): component 1's move, then component 2's move, which sees component 1 at its state
before the instant; only the second move is a waypoint.  An instant component moves before a
clock.

## Definitions

* `clockLaw`; `ClockPhase`, `ClockState`.
* `EventGameForm.rateAt`, `ClockLaws`, `OneMoveEvents`, `ClockForm`, `Persistent`,
  `DecidedAtOnce`: named predicates.
* `EventGameForm.parC`: the product.

## Statements

* Proved: `discount_clockLaw`, `discount_none`, `parC_wp_joint₁`.
* Stated, without proof: `parC_rankLaw`, `parC_wf`, `parC_rates`, `parC_gac_terminal_right`,
  `parC_gac_pair_ge` (the inequality for persistent goals, (PE1) of the note),
  `parC_gac_pair_eq_rate_zero`, `parC_gac_and_add_or`, `parC_gac_decided` ((PE2)).

## Choices to revisit

* An instant component moves before a clock; component 1's part comes first in a joint instant.
* Events of more than one move are not covered (`OneMoveEvents`).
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

/-- the rank law of the clock product -/
theorem parC_rankLaw (hm : ParMatched G₂ μ κ) (h₁ : G₁.RankLaw) (h₂ : G₂.RankLaw) :
    (parC G₁ G₂ μ κ clock Λ₁ inst₁ Λ₂ inst₂).RankLaw := by
  sorry

/-- **the jump intensities add**: at an idle state where neither component is an instant and the
rates do not both vanish, the product's draw law times the sum of the rates is component 1's draw
law times its rate plus component 2's times its rate -/
theorem parC_rates (x₁ : X₁) (x₂ : X₂) (h₁ : (inst₁ x₁ && !G₁.isTerminal x₁) = false)
    (h₂ : (inst₂ x₂ && !G₂.isTerminal x₂) = false)
    (h0 : rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂ ≠ 0) :
    (((parC G₁ G₂ μ κ clock Λ₁ inst₁ Λ₂ inst₂).pre (x₁, x₂, .idle)).reweight
        fun _ => rateAt G₁ Λ₁ x₁ + rateAt G₂ Λ₂ x₂).toFinsupp
      = ((((G₁.pre x₁).reweight fun _ => rateAt G₁ Λ₁ x₁).map fun p =>
            ((Sum.inl p.1 : S₁.E ⊕ S₂.E), ((p.2, x₂, .idle) : ClockState X₁ X₂))).add
          (((G₂.pre x₂).reweight fun _ => rateAt G₂ Λ₂ x₂).map fun p =>
            ((Sum.inr p.1 : S₁.E ⊕ S₂.E), ((x₁, p.2, .idle) : ClockState X₁ X₂)))).toFinsupp := by
  sorry

end Statements

section Capabilities

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {G₁ : EventGameForm S₁ X₁ K}
  {G₂ : EventGameForm S₂ X₂ K} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M} {Λ₁ : X₁ → K}
  {inst₁ : X₁ → Bool} {Λ₂ : X₂ → K} {inst₂ : X₂ → Bool}

/-- the laws of the clock product -/
theorem parC_wf (hμ : GameSig.IsMatching S₁ S₂ μ κ) (hm : ParMatched G₂ μ κ)
    (hc₁ : G₁.ClockForm Λ₁ inst₁) (hc₂ : G₂.ClockForm Λ₂ inst₂) :
    (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).WF := by
  sorry

/-- **a terminal second component**: at a pair whose second state is terminal the capability of a
pair goal is that of the first goal if the second state is in the second goal, else 0 -/
theorem parC_gac_terminal_right (hμ : GameSig.IsMatching S₁ S₂ μ κ) (hm : ParMatched G₂ μ κ)
    (hc₁ : G₁.ClockForm Λ₁ inst₁) (hc₂ : G₂.ClockForm Λ₂ inst₂) {π₁ : Profile S₁ K}
    {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) (ω : K) (χ : K → K) (g₁ : X₁ → Bool)
    (g₂ : X₂ → Bool) (x₁ : X₁) (r : X₂) (hr : G₂.isTerminal r = true) :
    (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).gac
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).weight (WaitLaw.discount ω χ))
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, r, .idle)
      = if g₂ r then G₁.gac (G₁.weight (WaitLaw.discount ω χ)) (G₁.lift π₁) g₁ (fun _ => 0) x₁
        else 0 := by
  sorry

/-- **(PE1) persistent goals**: under product policies and the standard weight with `ω ≥ 0`, the
capability of a pair of persistent goals is at least the product of the capabilities -/
theorem parC_gac_pair_ge (hμ : GameSig.IsMatching S₁ S₂ μ κ) (hm : ParMatched G₂ μ κ)
    (hc₁ : G₁.ClockForm Λ₁ inst₁) (hc₂ : G₂.ClockForm Λ₂ inst₂) {π₁ : Profile S₁ K}
    {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) {g₁ : X₁ → Bool} {g₂ : X₂ → Bool}
    (hp₁ : G₁.Persistent g₁) (hp₂ : G₂.Persistent g₂) {ω : K} (hω : 0 ≤ ω) (χ : K → K)
    (x₁ : X₁) (x₂ : X₂) :
    G₁.gac (G₁.weight (WaitLaw.discount ω χ)) (G₁.lift π₁) g₁ (fun _ => 0) x₁ *
        G₂.gac (G₂.weight (WaitLaw.discount ω χ)) (G₂.lift π₂) g₂ (fun _ => 0) x₂
      ≤ (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).gac
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).weight (WaitLaw.discount ω χ))
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, x₂, .idle) := by
  sorry

/-- **(PE1), the equality case**: at the rate 0 the two sides are equal -/
theorem parC_gac_pair_eq_rate_zero (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : ParMatched G₂ μ κ) (hc₁ : G₁.ClockForm Λ₁ inst₁) (hc₂ : G₂.ClockForm Λ₂ inst₂)
    {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy)
    {g₁ : X₁ → Bool} {g₂ : X₂ → Bool} (hp₁ : G₁.Persistent g₁) (hp₂ : G₂.Persistent g₂)
    (χ : K → K) (x₁ : X₁) (x₂ : X₂) :
    G₁.gac (G₁.weight (WaitLaw.discount 0 χ)) (G₁.lift π₁) g₁ (fun _ => 0) x₁ *
        G₂.gac (G₂.weight (WaitLaw.discount 0 χ)) (G₂.lift π₂) g₂ (fun _ => 0) x₂
      = (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).gac
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).weight (WaitLaw.discount 0 χ))
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, x₂, .idle) := by
  sorry

/-- **(PE1), the disjunction identity**: for persistent goals the capabilities of the pair and of
the disjunction add up to the sum of the capabilities -/
theorem parC_gac_and_add_or (hμ : GameSig.IsMatching S₁ S₂ μ κ) (hm : ParMatched G₂ μ κ)
    (hc₁ : G₁.ClockForm Λ₁ inst₁) (hc₂ : G₂.ClockForm Λ₂ inst₂) {π₁ : Profile S₁ K}
    {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) {g₁ : X₁ → Bool} {g₂ : X₂ → Bool}
    (hp₁ : G₁.Persistent g₁) (hp₂ : G₂.Persistent g₂) (ω : K) (χ : K → K) (x₁ : X₁)
    (x₂ : X₂) :
    (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).gac
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).weight (WaitLaw.discount ω χ))
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, x₂, .idle) +
      (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).gac
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).weight (WaitLaw.discount ω χ))
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 || g₂ x.2.1) (fun _ => 0) (x₁, x₂, .idle)
      = G₁.gac (G₁.weight (WaitLaw.discount ω χ)) (G₁.lift π₁) g₁ (fun _ => 0) x₁ +
        G₂.gac (G₂.weight (WaitLaw.discount ω χ)) (G₂.lift π₂) g₂ (fun _ => 0) x₂ := by
  sorry

/-- **(PE2) a component decided at once**: if component 2 is decided at once at `r` and the first
state is not an instant (no event of duration 0 is pending), the capabilities multiply, for every
first goal -/
theorem parC_gac_decided (hμ : GameSig.IsMatching S₁ S₂ μ κ) (hm : ParMatched G₂ μ κ)
    (hc₁ : G₁.ClockForm Λ₁ inst₁) (hc₂ : G₂.ClockForm Λ₂ inst₂) {π₁ : Profile S₁ K}
    {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) (g₁ : X₁ → Bool) {g₂ : X₂ → Bool}
    {r : X₂} (hr : G₂.DecidedAtOnce inst₂ g₂ r) {x₁ : X₁} (hx₁ : inst₁ x₁ = false) (ω : K)
    (χ : K → K) :
    (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).gac
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).weight (WaitLaw.discount ω χ))
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, r, .idle)
      = G₁.gac (G₁.weight (WaitLaw.discount ω χ)) (G₁.lift π₁) g₁ (fun _ => 0) x₁ *
        G₂.gac (G₂.weight (WaitLaw.discount ω χ)) (G₂.lift π₂) g₂ (fun _ => 0) r := by
  sorry

end Capabilities

end EventGameForm

end SafeAgents
