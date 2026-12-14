import Trial.Power.Operations

/-!
# The independent parallel evolution: the race product (plan task 2.19 (b))

Specification: `notes/parallel-evolution.md`, Sections 1.1 and 2; the rule at ties is ruling 55:
simultaneous events of the two components form **one joint event**, in which neither component
sees the other's result of that instant, and goals are evaluated after both.

Two forms with the world time in their states (`TimeInState`, ruling 48 (b)) run side by side.
The product state holds the two component states and a phase.  The phase stores the draw of the
component that lost the last race (its *pending* draw), so that a tie is known when the first of
its events is drawn; the component that moved last draws afresh.  The earlier event wins; at equal
event times the two events form one joint event: component 1's part first, then component 2's,
with component 1 shown at its state before the instant while component 2 moves; only the last move
of the joint event is a waypoint.  The product reads of `D` only `fixed` and `NoWait.noWait`.

## Definitions

* `GameSig.par`: the signature of the product along a matching of the movers.
* `FinDist.race`: the race of two laws of draws with event times, with a third outcome at a tie.
* `ParPhase`, `ParState`: the phase of a product state, and the product states.
* `parTime`: the time of a product state.
* `EventGameForm.EventTimes`, `EventGameForm.ParMatched`: named predicates on the components.
* `EventGameForm.parA`: the product (with its parts `parLaw₁`, `parLaw₂`, `parPre`, `parLand`,
  `parWp`, `parRank`).
* `Profile.par`, `InfoPolicy.par`, `Meaning.par`, `GoalSet.par`, `HumanModel.par`,
  `WorldModel.par`: product policies and the record of the product.

## Statements

* Proved: `FinDist.race_isProb`; `parA_wp_joint₁`, `parA_info_joint₂`, `parA_info_jointMid`
  (inside a joint event nothing is a waypoint before the last move, and component 1 is shown at
  its state before the instant); `HumanModel.par_unitWeights` (14 December 2026, ruling 58: the
  record of the product takes the weights of the first component, so it has unit weights if
  that component has).
* Stated, without proof: `parA_rankLaw`, `parA_timeInState`, `parA_waypointBeforeEnd`,
  `parA_wf`.

## Choices to revisit

* A joint event pairs the first pending event of each component at the instant; a second event of
  the same component at the same instant (an event of duration 0 after it) comes after the joint
  event and sees its result, or forms the next joint event with the other's second event.
* Inside a joint event component 1's part comes first; with the information shown as above the
  order of the two parts is not observable by the movers.
* The product state stores the pending draw (the proposal of `notes/model-design.md`, Section
  2.14); state policies, the staged choices and ambiguity movers can read it.
* Stored data that is not consistent with the component states (a pending draw that is not a draw
  of the component state, a joint event whose stored times are out of order) makes the state
  terminal (`parPre`): no play from a start state reaches such a state.
* Movers of the first component; the second component's owners are matched by `κ`.
-/

namespace SafeAgents

/-! ### The signature -/

/-- **the signature of the parallel product** along a matching: movers and kinds of the first
component, event types and actions the disjoint unions, information states pairs; an event type
of the second component is owned by the match `κ j` of its owner `j` -/
def GameSig.par (S₁ S₂ : GameSig) (κ : S₂.M → S₁.M) : GameSig where
  M := S₁.M
  E := S₁.E ⊕ S₂.E
  B := S₁.B × S₂.B
  A := S₁.A ⊕ S₂.A
  kind := S₁.kind
  owner := fun e => match e with
    | .inl e => S₁.owner e
    | .inr e => κ (S₂.owner e)
  menu := fun e b => match e with
    | .inl e => (S₁.menu e b.1).map Sum.inl
    | .inr e => (S₂.menu e b.2).map Sum.inr

/-! ### The race of two laws of draws -/

namespace FinDist

variable {K α β γ : Type}

/-- **the race of two laws of draws with event times**: for every pair of draws the earlier one
wins and the loser is passed on; at equal event times the pair goes to `tie`.  An empty law is an
event that never comes: the other law alone, with no loser. -/
def race [Mul K] [LinearOrder K] (d₁ : FinDist K α) (d₂ : FinDist K β) (τ₁ : α → K)
    (τ₂ : β → K) (win₁ : α → Option β → γ) (win₂ : β → Option α → γ) (tie : α → β → γ) :
    FinDist K γ :=
  if d₁.entries.isEmpty then d₂.map fun b => win₂ b none
  else if d₂.entries.isEmpty then d₁.map fun a => win₁ a none
  else (d₁.prod d₂).map fun p =>
    if τ₁ p.1 < τ₂ p.2 then win₁ p.1 (some p.2)
    else if τ₂ p.2 < τ₁ p.1 then win₂ p.2 (some p.1)
    else tie p.1 p.2

/-- the race of two laws, each a probability or empty and not both empty, is a probability -/
theorem race_isProb [Semiring K] [LinearOrder K] [IsOrderedRing K] {d₁ : FinDist K α}
    {d₂ : FinDist K β} (h₁ : d₁.IsProb ∨ d₁.entries = []) (h₂ : d₂.IsProb ∨ d₂.entries = [])
    (hne : ¬ (d₁.entries = [] ∧ d₂.entries = [])) (τ₁ : α → K) (τ₂ : β → K)
    (win₁ : α → Option β → γ) (win₂ : β → Option α → γ) (tie : α → β → γ) :
    (race d₁ d₂ τ₁ τ₂ win₁ win₂ tie).IsProb := by
  unfold race
  split_ifs with c₁ c₂
  · exact (h₂.resolve_right fun e₂ => hne ⟨List.isEmpty_iff.1 c₁, e₂⟩).map _
  · exact (h₁.resolve_right fun e => c₁ (List.isEmpty_iff.2 e)).map _
  · exact ((h₁.resolve_right fun e => c₁ (List.isEmpty_iff.2 e)).prod
      (h₂.resolve_right fun e => c₂ (List.isEmpty_iff.2 e))).map _

end FinDist

/-! ### The phase and the states of the product -/

/-- **the phase of a state of the parallel product** (ruling 55): `fresh`, both components draw
afresh; `pend₁ p`, component 1's draw `p` is pending and component 2 draws afresh (`pend₂`
symmetrically); `in₁ q`, component 1 is inside an event outside a joint event, with the other's
pending draw `q` (`in₂` symmetrically); `joint₁ old p`, a joint event, component 1's part, with
component 1's state `old` before the instant and component 2's draw `p` of the instant;
`jointMid new p`, component 1's part has ended at `new` and component 2's draw `p` comes next;
`joint₂ new`, component 2's part.  During `jointMid` and `joint₂` the first component of the
product state is component 1's state before the instant. -/
inductive ParPhase (E₁ X₁ E₂ X₂ : Type) : Type
  | fresh
  | pend₁ (p : E₁ × X₁)
  | pend₂ (p : E₂ × X₂)
  | in₁ (q : Option (E₂ × X₂))
  | in₂ (q : Option (E₁ × X₁))
  | joint₁ (old : X₁) (p : E₂ × X₂)
  | jointMid (new : X₁) (p : E₂ × X₂)
  | joint₂ (new : X₁)
  deriving DecidableEq

namespace ParPhase

variable {E₁ X₁ E₂ X₂ : Type}

/-- the phase after component 1 ends an event outside a joint event -/
def after₁ : Option (E₂ × X₂) → ParPhase E₁ X₁ E₂ X₂
  | some p => pend₂ p
  | none => fresh

/-- the phase after component 2 ends an event outside a joint event -/
def after₂ : Option (E₁ × X₁) → ParPhase E₁ X₁ E₂ X₂
  | some p => pend₁ p
  | none => fresh

/-- the phase of component 1's part of a joint event -/
def isJoint₁ : ParPhase E₁ X₁ E₂ X₂ → Bool
  | joint₁ _ _ => true
  | _ => false

end ParPhase

/-- the states of the parallel product: the two component states and the phase -/
abbrev ParState (S₁ S₂ : GameSig) (X₁ X₂ : Type) : Type :=
  X₁ × X₂ × ParPhase S₁.E X₁ S₂.E X₂

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type}

/-- **the time of a product state**: the later of the two component times; during component 1's
part of a joint event, the time before the instant -/
def parTime [LinearOrder K] (t₁ : X₁ → K) (t₂ : X₂ → K) (x : ParState S₁ S₂ X₁ X₂) : K :=
  match x.2.2 with
  | .joint₁ old _ => max (t₁ old) (t₂ x.2.1)
  | _ => max (t₁ x.1) (t₂ x.2.1)

namespace EventGameForm

/-- **the event times of a form**: `t` the time at the states, `τ` the time of the event at its
pre-event states.  A move that ends an event lands at the time of its pre-event state; along the
sub-moves of an event the time of the event is kept; no draw has an event time before the time
of its source. -/
structure EventTimes {S : GameSig} {X : Type} [Zero K] [LE K] (G : EventGameForm S X K D)
    (t τ : X → K) : Prop where
  land_time : ∀ m, G.IsMove m → G.wp m.e m.y = true → t m.dst = τ m.y
  keep : ∀ m, G.IsMove m → G.wp m.e m.y = false → ∀ p, (G.pre m.dst).Charges p → τ p.2 = τ m.y
  not_past : ∀ x p, (G.pre x).Charges p → t x ≤ τ p.2

/-- a named property of the matching for the parallel product: every owner of a draw of the
second form is matched back to itself -/
def ParMatched [Zero K] (G₂ : EventGameForm S₂ X₂ K D) (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) :
    Prop :=
  ∀ x p, (G₂.pre x).Charges p → μ (κ (S₂.owner p.1)) = S₂.owner p.1

section ParA

variable [Ring K] [LinearOrder K] [DecidableEq X₁] [DecidableEq X₂]

/-- the law of component 1's draws at a product state where a race is run: its pending draw if
one is stored and it is a draw of the component state, else a fresh draw -/
def parLaw₁ (G₁ : EventGameForm S₁ X₁ K D) (x : ParState S₁ S₂ X₁ X₂) : FinDist K (S₁.E × X₁) :=
  match x.2.2 with
  | .pend₁ p => if (G₁.pre x.1).Charges p then FinDist.pure p else FinDist.zero
  | _ => G₁.pre x.1

/-- the law of component 2's draws at a product state where a race is run -/
def parLaw₂ (G₂ : EventGameForm S₂ X₂ K D) (x : ParState S₁ S₂ X₁ X₂) : FinDist K (S₂.E × X₂) :=
  match x.2.2 with
  | .pend₂ p => if (G₂.pre x.2.1).Charges p then FinDist.pure p else FinDist.zero
  | _ => G₂.pre x.2.1

/-- **the pre-event kernel of the product**: inside an event the moving component draws; at a
phase `fresh`, `pend₁` or `pend₂` the race of the two components' draws by their event times,
the earlier moving with the loser's draw stored, a tie starting a joint event -/
def parPre (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D) (t₁ τ₁ : X₁ → K)
    (τ₂ : X₂ → K) (x : ParState S₁ S₂ X₁ X₂) : FinDist K ((S₁.E ⊕ S₂.E) × ParState S₁ S₂ X₁ X₂) :=
  match x with
  | (x₁, x₂, .in₁ q) => (G₁.pre x₁).map fun p => (Sum.inl p.1, (p.2, x₂, .in₁ q))
  | (x₁, x₂, .in₂ q) => (G₂.pre x₂).map fun p => (Sum.inr p.1, (x₁, p.2, .in₂ q))
  | (x₁, x₂, .joint₁ old p₂) =>
      if (G₂.pre x₂).Charges p₂ ∧ t₁ old ≤ t₁ x₁ then
        (G₁.pre x₁).map fun p => (Sum.inl p.1, (p.2, x₂, .joint₁ old p₂))
      else FinDist.zero
  | (x₁, x₂, .jointMid new p₂) =>
      if (G₂.pre x₂).Charges p₂ ∧ t₁ x₁ ≤ t₁ new then
        FinDist.pure (Sum.inr p₂.1, (x₁, p₂.2, .joint₂ new))
      else FinDist.zero
  | (x₁, x₂, .joint₂ new) =>
      if t₁ x₁ ≤ t₁ new then (G₂.pre x₂).map fun p => (Sum.inr p.1, (x₁, p.2, .joint₂ new))
      else FinDist.zero
  | (x₁, x₂, φ) =>
      FinDist.race (parLaw₁ G₁ (x₁, x₂, φ)) (parLaw₂ G₂ (x₁, x₂, φ)) (fun p => τ₁ p.2)
        (fun p => τ₂ p.2)
        (fun p q => (Sum.inl p.1, (p.2, x₂, .in₁ q)))
        (fun p q => (Sum.inr p.1, (x₁, p.2, .in₂ q)))
        (fun p₁ p₂ => (Sum.inl p₁.1, (p₁.2, x₂, .joint₁ x₁ p₂)))

/-- **the landing kernel of the product**: the moving component lands; the end of component 1's
part of a joint event shows component 1 at its state before the instant and stores its landing;
the end of the joint event shows both landings -/
def parLand (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D) :
    S₁.E ⊕ S₂.E → ParState S₁ S₂ X₁ X₂ → S₁.A ⊕ S₂.A → FinDist K (ParState S₁ S₂ X₁ X₂)
  | .inl e, (y₁, x₂, φ), .inl a => (G₁.land e y₁ a).map fun x₁' =>
      match φ with
      | .joint₁ old p₂ =>
          if G₁.wp e y₁ then (old, x₂, .jointMid x₁' p₂) else (x₁', x₂, .joint₁ old p₂)
      | .in₁ q => if G₁.wp e y₁ then (x₁', x₂, ParPhase.after₁ q) else (x₁', x₂, .in₁ q)
      | φ => (x₁', x₂, φ)
  | .inr e, (x₁, y₂, φ), .inr a => (G₂.land e y₂ a).map fun x₂' =>
      match φ with
      | .joint₂ new => if G₂.wp e y₂ then (new, x₂', .fresh) else (x₁, x₂', .joint₂ new)
      | .in₂ q => if G₂.wp e y₂ then (x₁, x₂', ParPhase.after₂ q) else (x₁, x₂', .in₂ q)
      | φ => (x₁, x₂', φ)
  | _, _, _ => FinDist.zero

/-- **the waypoint flag of the product**: that of the moving component, except inside component
1's part of a joint event (goals are evaluated after both parts) -/
def parWp (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D) :
    S₁.E ⊕ S₂.E → ParState S₁ S₂ X₁ X₂ → Bool
  | .inl e, y => G₁.wp e y.1 && !y.2.2.isJoint₁
  | .inr e, y => G₂.wp e y.2.1

/-- the rank of the product: the sum of the ranks, reading component 1's landing during the
second part of a joint event -/
def parRank (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D)
    (x : ParState S₁ S₂ X₁ X₂) : ℕ :=
  match x.2.2 with
  | .jointMid new _ => G₁.rank new + G₂.rank x.2.1
  | .joint₂ new => G₁.rank new + G₂.rank x.2.1
  | _ => G₁.rank x.1 + G₂.rank x.2.1

/-- **the parallel product with pending draws and joint events at ties** (task 2.19 (b), ruling
55): the information of a mover is the pair of its own and its match's component information
states; the waiting time of a move that ends an event is the fixed duration from the time of its
source to that of its landing state, every other move takes no time -/
def parA [NoWait D] (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D)
    (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (fixed : K → D) (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K) :
    EventGameForm (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K D where
  info := fun i x => (G₁.info i x.1, G₂.info (μ i) x.2.1)
  pre := parPre G₁ G₂ t₁ τ₁ τ₂
  land := parLand G₁ G₂
  hold := fun m => if parWp G₁ G₂ m.e m.y then
      fixed (parTime t₁ t₂ m.dst - parTime t₁ t₂ m.src)
    else NoWait.noWait
  wp := parWp G₁ G₂
  rank := parRank G₁ G₂

variable [NoWait D] (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D)
  (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (fixed : K → D) (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K)

/-- inside component 1's part of a joint event no move is a waypoint -/
@[simp] theorem parA_wp_joint₁ (e : S₁.E) (y₁ : X₁) (x₂ : X₂) (old : X₁) (p : S₂.E × X₂) :
    (parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂).wp (Sum.inl e) (y₁, x₂, .joint₁ old p) = false := by
  simp [parA, parWp, ParPhase.isJoint₁]

/-- during component 2's part of a joint event every mover sees component 1 at its state before
the instant -/
theorem parA_info_joint₂ (i : S₁.M) (old : X₁) (x₂ : X₂) (new : X₁) :
    (parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂).info i (old, x₂, .joint₂ new)
      = (G₁.info i old, G₂.info (μ i) x₂) := rfl

/-- between the two parts of a joint event every mover sees component 1 at its state before the
instant -/
theorem parA_info_jointMid (i : S₁.M) (old : X₁) (x₂ : X₂) (new : X₁) (p : S₂.E × X₂) :
    (parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂).info i (old, x₂, .jointMid new p)
      = (G₁.info i old, G₂.info (μ i) x₂) := rfl

/-- **the rank law of the product**, from those of the components; the matching of the second
component's owners makes the product's menus the components' menus -/
theorem parA_rankLaw (hm : ParMatched G₂ μ κ) (h₁ : G₁.RankLaw) (h₂ : G₂.RankLaw) :
    (parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂).RankLaw := by
  sorry

/-- **the time is in the state of the product**, from the sub-move clauses of the components -/
theorem parA_timeInState (hm : ParMatched G₂ μ κ) (h₁ : G₁.TimeInState fixed t₁)
    (h₂ : G₂.TimeInState fixed t₂) :
    (parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂).TimeInState fixed (parTime t₁ t₂) := by
  sorry

/-- **no play of the product ends inside an event**, from the same property of the components and
the event times of component 1 (which keep a joint event's stored times in order) -/
theorem parA_waypointBeforeEnd (hm : ParMatched G₂ μ κ) (h₁ : G₁.WaypointBeforeEnd)
    (h₂ : G₂.WaypointBeforeEnd) (he₁ : EventTimes G₁ t₁ τ₁) :
    (parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂).WaypointBeforeEnd := by
  sorry

/-- **the laws of the product**, from those of the components, the matching, the event times and
the well-formedness of fixed durations that are not negative and of no wait -/
theorem parA_wf [IsOrderedRing K] [WaitWF D] {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M}
    (hμ : GameSig.IsMatching S₁ S₂ μ κ) (hm : ParMatched G₂ μ κ)
    (hfix : ∀ d, 0 ≤ d → WaitWF.WF (fixed d)) (hnone : WaitWF.WF (NoWait.noWait : D))
    (hG₁ : G₁.WF) (hG₂ : G₂.WF) (he₁ : EventTimes G₁ t₁ τ₁) (he₂ : EventTimes G₂ t₂ τ₂) :
    (parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂).WF := by
  sorry

end ParA

end EventGameForm

/-! ### Product policies and the record of the product -/

section Record

variable {Γ₁ Γ₂ A₁ A₂ : Type}

/-- **the product of two profiles**: each component's law reads its own information state -/
def Profile.par [Zero K] (S₁ S₂ : GameSig) (κ : S₂.M → S₁.M) (π₁ : Profile S₁ K)
    (π₂ : Profile S₂ K) : Profile (GameSig.par S₁ S₂ κ) K := fun e b => match e with
  | .inl e => (π₁ e b.1).map Sum.inl
  | .inr e => (π₂ e b.2).map Sum.inr

/-- **the product of two joint policies along a matching**: at an event of component 1 its law
reads the first parts of the tuple of information states of its believed players; at an event of
component 2 its law reads, for a believed player `j`, the second part of the entry of `κ j` -/
def InfoPolicy.par (κ : S₂.M → S₁.M) (own₁ : S₁.M → Bool) (own₂ : S₂.M → Bool)
    (τ₁ : InfoPolicy S₁ K) (τ₂ : InfoPolicy S₂ K) : InfoPolicy (GameSig.par S₁ S₂ κ) K :=
  fun e t => match e with
  | .inl e => (τ₁ e fun i => if believed S₁ own₁ i then (t i).map Prod.fst else none).map Sum.inl
  | .inr e =>
      (τ₂ e fun j => if believed S₂ own₂ j then (t (κ j)).map Prod.snd else none).map Sum.inr

/-- **the pair of two meanings** on the product states: a pair of reach goals is attained where
both hold at the two component states; a pair of goals of other kinds is never attained -/
def Meaning.par {P : Type} : Meaning X₁ → Meaning X₂ → Meaning (X₁ × X₂ × P)
  | .reach t₁, .reach t₂ => .reach fun x => t₁ x.1 && t₂ x.2.1
  | _, _ => .reach fun _ => false

/-- **the product of two goal sets** on the product states: pairs of goals, the pair of the
meanings, the aims paired in their order, the product of the volumes -/
def GoalSet.par {P : Type} [Mul K] (𝒢₁ : GoalSet Γ₁ A₁ X₁ K) (𝒢₂ : GoalSet Γ₂ A₂ X₂ K) :
    GoalSet (Γ₁ × Γ₂) (A₁ × A₂) (X₁ × X₂ × P) K where
  carrier := fun g => 𝒢₁.carrier g.1 ∧ 𝒢₂.carrier g.2
  meaning := fun g => (𝒢₁.meaning g.1).par (𝒢₂.meaning g.2)
  aims := fun g => (𝒢₁.aims g.1).zip (𝒢₂.aims g.2)
  volume := fun g => 𝒢₁.volume g.1 * 𝒢₂.volume g.2

/-- **the record of the parallel product along a matching**, as `HumanModel.prod`: own movers
own in both components, relevant humans relevant in both, pairs of goals, goal-wise product
policies, the weights of the first component (ruling 58) -/
def HumanModel.par [Mul K] (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M)
    (H₁ : HumanModel S₁ (GoalSet Γ₁ A₁ X₁ K) A₁ X₁ K)
    (H₂ : HumanModel S₂ (GoalSet Γ₂ A₂ X₂ K) A₂ X₂ K) :
    HumanModel (GameSig.par S₁ S₂ κ) (GoalSet (Γ₁ × Γ₂) (A₁ × A₂) (ParState S₁ S₂ X₁ X₂) K)
      (A₁ × A₂) (ParState S₁ S₂ X₁ X₂) K where
  own := fun i => H₁.own i && H₂.own (μ i)
  relevant := fun x => (H₁.relevant x.1).filter fun h => decide (μ h ∈ H₂.relevant x.2.1)
  goals := fun i => (H₁.goals i).par (H₂.goals (μ i))
  cond := fun i a => InfoPolicy.par κ H₁.own H₂.own (H₁.cond i a.1) (H₂.cond (μ i) a.2)
  joint := InfoPolicy.par κ H₁.own H₂.own H₁.joint H₂.joint
  weight := H₁.weight

/-- with unit weights in the first component the product has unit weights (ruling 58) -/
theorem HumanModel.par_unitWeights [Mul K] [One K] {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M}
    {H₁ : HumanModel S₁ (GoalSet Γ₁ A₁ X₁ K) A₁ X₁ K}
    {H₂ : HumanModel S₂ (GoalSet Γ₂ A₂ X₂ K) A₂ X₂ K} (h₁ : H₁.UnitWeights) :
    (HumanModel.par μ κ H₁ H₂).UnitWeights :=
  fun x h hh => h₁ x.1 h (List.mem_filter.1 hh).1

/-- **the world model of the parallel product**: the product with the laws of the finite family,
and the product of the two weights at the phase `fresh` -/
def WorldModel.par [Ring K] [LinearOrder K] [DecidableEq X₁] [DecidableEq X₂]
    (W₁ : WorldModel S₁ X₁ K) (W₂ : WorldModel S₂ X₂ K) (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M)
    (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K) :
    WorldModel (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K :=
  { W₁.toEventGameForm.parA W₂.toEventGameForm μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂ with
    importance := (W₁.importance.prod W₂.importance).map fun p => (p.1, p.2, .fresh) }

end Record

end SafeAgents
