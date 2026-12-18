import SafeAgents.Power.Axioms.ParClockGac
import Trial.Parallel.Product

/-!
# The parallel product of forms whose waits are clocks or instants (plan task 2.19 (b), (d))

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Models/Domains/Parallel/Clocks.lean`. What stays here: two
statements that are false as stated, with their disproofs and counter-models; every other
statement of the file is proved and moved.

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
* Proved in Stage 3 (wave 11), in `SafeAgents/Models/Domains/Parallel/ClocksProof.lean`, with
  the statements unchanged: `parC_rankLaw`, `parC_rates` (imported here, so their copies are
  gone).  Proved in wave 11 and moved, with the statements unchanged, to
  `SafeAgents/Power/Axioms/ParClockGac.lean` (they read `gac`; `notes/phase-a-move.md`, Section
  2): `parC_gac_terminal_right` and `parC_gac_decided` ((PE2)), then `parC_gac_pair_ge` (the
  inequality for persistent goals, (PE1) of the note), `parC_gac_pair_eq_rate_zero` and
  `parC_gac_and_add_or_of_nonneg`, with their helpers.
* **False as stated**: the statement formerly named `parC_wf` is the proposition `ParCWF`,
  disproved by `not_parCWF` (at a state of phase `joint₂` that no idle state reaches, the rate of
  component 1 at an instant, which `ClockForm` leaves free, enters the clock); the repair, with
  rates of component 1 that are not negative, is `parC_wf_of_rate_nonneg` (proved, in
  `ClocksProof.lean`).  The statement formerly named `parC_gac_and_add_or` is the proposition
  `ParCGacAndAddOr`, disproved by `not_parCGacAndAddOr` (a negative discount rate); the repair,
  with `0 ≤ ω`, is `parC_gac_and_add_or_of_nonneg` (proved, in `ParClockGac.lean`).  The
  counter-models are in `parSGCClockCounter`.

## Choices to revisit

* An instant component moves before a clock; component 1's part comes first in a joint instant.
* Events of more than one move are not covered (`OneMoveEvents`).
-/

namespace SafeAgents

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type}

namespace EventGameForm

/-- **The laws of the clock product** for components of the clock product (disproved:
`not_parCWF`; the statement formerly named `parC_wf`, unchanged).

It has no parameters.  The result is the proposition that quantifies over the original's
arguments, in its order, with these roles:

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `G₁`, `G₂`: the two forms, with the finite laws of waits
* `μ`: the mover of component 2 whose information a mover of the product reads there
* `κ`: the matching: the mover of the product that owns an event type of component 2
* `Λ₁`, `Λ₂`: the rates of the two components at their states
* `inst₁`, `inst₂`: the instant states of the two components
* the hypothesis `GameSig.IsMatching S₁ S₂ μ κ`: `μ` and `κ` are a matching of the movers
* the hypothesis `ParMatched G₂ μ κ`: every owner of a draw of `G₂` is matched back to itself
* the hypotheses `G₁.ClockForm Λ₁ inst₁`, `G₂.ClockForm Λ₂ inst₂`: both are components of the
  clock product with these rates and instants

and says `(parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).WF`. -/
def ParCWF : Prop :=
  ∀ {S₁ S₂ : GameSig} {X₁ X₂ K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (G₁ : EventGameForm S₁ X₁ K) (G₂ : EventGameForm S₂ X₂ K) (μ : S₁.M → S₂.M)
    (κ : S₂.M → S₁.M) (Λ₁ : X₁ → K) (inst₁ : X₁ → Bool) (Λ₂ : X₂ → K) (inst₂ : X₂ → Bool),
    GameSig.IsMatching S₁ S₂ μ κ → ParMatched G₂ μ κ → G₁.ClockForm Λ₁ inst₁ →
    G₂.ClockForm Λ₂ inst₂ → (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).WF

/-- **(PE1), the disjunction identity** for persistent goals and every discount rate (disproved:
`not_parCGacAndAddOr`; the statement formerly named `parC_gac_and_add_or`, unchanged; the repair
with `0 ≤ ω` is `parC_gac_and_add_or_of_nonneg`).

It has no parameters.  The result is the proposition that quantifies over the original's
arguments, in its order, with these roles:

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `G₁`, `G₂`: the two forms, with the finite laws of waits
* `μ`: the mover of component 2 whose information a mover of the product reads there
* `κ`: the matching: the mover of the product that owns an event type of component 2
* `Λ₁`, `Λ₂`: the rates of the two components at their states
* `inst₁`, `inst₂`: the instant states of the two components
* the hypothesis `GameSig.IsMatching S₁ S₂ μ κ`: `μ` and `κ` are a matching of the movers
* the hypothesis `ParMatched G₂ μ κ`: every owner of a draw of `G₂` is matched back to itself
* the hypotheses `G₁.ClockForm Λ₁ inst₁`, `G₂.ClockForm Λ₂ inst₂`: both are components of the
  clock product with these rates and instants
* `π₁`, `π₂`: the profiles of the two components
* the hypotheses `π₁.IsPolicy`, `π₂.IsPolicy`: both are policies
* `g₁`, `g₂`: the goals of the two components
* the hypotheses `G₁.Persistent g₁`, `G₂.Persistent g₂`: both goals are persistent
* `ω`: the discount rate
* `χ`: the factor of a fixed duration
* `x₁`, `x₂`: the states of the two components

and says `GAC(g₁ ∧ g₂) + GAC(g₁ ∨ g₂) = GAC₁(g₁, x₁) + GAC₂(g₂, x₂)` at `(x₁, x₂, idle)`, GAC
taken with the standard weight `WaitLaw.discount ω χ` and the continuation 0, under `π₁`, `π₂`
and the product profile `Profile.par S₁ S₂ κ π₁ π₂`. -/
def ParCGacAndAddOr : Prop :=
  ∀ {S₁ S₂ : GameSig} {X₁ X₂ K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {G₁ : EventGameForm S₁ X₁ K} {G₂ : EventGameForm S₂ X₂ K} {μ : S₁.M → S₂.M}
    {κ : S₂.M → S₁.M} {Λ₁ : X₁ → K} {inst₁ : X₁ → Bool} {Λ₂ : X₂ → K} {inst₂ : X₂ → Bool},
    GameSig.IsMatching S₁ S₂ μ κ → ParMatched G₂ μ κ → G₁.ClockForm Λ₁ inst₁ →
    G₂.ClockForm Λ₂ inst₂ → ∀ {π₁ : Profile S₁ K} {π₂ : Profile S₂ K}, π₁.IsPolicy →
    π₂.IsPolicy → ∀ {g₁ : X₁ → Bool} {g₂ : X₂ → Bool}, G₁.Persistent g₁ → G₂.Persistent g₂ →
    ∀ (ω : K) (χ : K → K) (x₁ : X₁) (x₂ : X₂),
    (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).gac
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).weight (WaitLaw.discount ω χ))
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, x₂, .idle) +
      (parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).gac
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).weight (WaitLaw.discount ω χ))
        ((parC G₁ G₂ μ κ clockLaw Λ₁ inst₁ Λ₂ inst₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 || g₂ x.2.1) (fun _ => 0) (x₁, x₂, .idle)
      = G₁.gac (G₁.weight (WaitLaw.discount ω χ)) (G₁.lift π₁) g₁ (fun _ => 0) x₁ +
        G₂.gac (G₂.weight (WaitLaw.discount ω χ)) (G₂.lift π₂) g₂ (fun _ => 0) x₂

end EventGameForm

namespace parSGCClockCounter

/-- **The signature of the counter-models**: one mover, chance, with one event type and one
action; the information states are trivial.

It has no parameters; the result is the signature. -/
@[reducible] def sig : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Unit
  kind := fun _ => Kind.chance
  owner := fun _ => ()
  menu := fun _ _ => [()]

/-- **The states of a component**: the start state and the terminal state.

The result is the type of the two states; its constructors are below. -/
inductive St : Type
  /-- the start state -/
  | s
  /-- the terminal state -/
  | t
  deriving DecidableEq

/-- The enumeration `[s, t]` of the states.

It has no parameters; the result is the instance. -/
instance : Enum St := ⟨[.s, .t], fun x => by cases x <;> decide, by decide⟩

/-- **A component with one move**: chance moves from `s` to the terminal state `t`; every move has
the law of waiting times `h`; the information state is trivial.

* `h`: the law of waiting times of every move

The result is an event game form over `sig` with states `St` and scalars `ℚ`. -/
def form (h : WaitLaw ℚ) : EventGameForm sig St ℚ where
  info := fun _ _ => ()
  pre := fun x => match x with
    | .s => FinDist.pure ((), .s)
    | .t => FinDist.zero
  land := fun _ _ _ => FinDist.pure .t
  hold := fun _ => h
  wp := fun _ _ => true
  rank := fun x => match x with
    | .s => 1
    | .t => 0

/-- **The instant component**: `form` with no wait.

It has no parameters; the result is an event game form. -/
def Gi : EventGameForm sig St ℚ := form NoWait.noWait

/-- **The clock component**: `form` with the clock of rate 1.

It has no parameters; the result is an event game form. -/
def Gc : EventGameForm sig St ℚ := form (clockLaw 1)

/-- The instant component is a component of the clock product with the rate -2 at every state and
every state an instant (`ClockForm` constrains the rates only at timed states).

It has no parameters; the result is `Gi.ClockForm (fun _ => -2) (fun _ => true)`. -/
theorem Gi_clockForm : Gi.ClockForm (fun _ => -2) (fun _ => true) where
  wf := Gi.wfB_iff.1 (by decide +kernel)
  oneMove := fun _ _ => rfl
  laws := fun _ _ => rfl
  rate_pos := fun _ h _ => absurd h (by decide)

/-- The clock component is a component of the clock product with the rate 1 at every state and no
instant state.

It has no parameters; the result is `Gc.ClockForm (fun _ => 1) (fun _ => false)`. -/
theorem Gc_clockForm : Gc.ClockForm (fun _ => 1) (fun _ => false) where
  wf := Gc.wfB_iff.1 (by decide +kernel)
  oneMove := fun _ _ => rfl
  laws := fun _ _ => rfl
  rate_pos := fun _ _ _ => one_pos

/-- **The move of the product whose law of waiting times is not well-formed**: from the state
`(s, s, joint₂ s)` (not reachable from an idle state, since `s` is no instant of the clock
component) component 2 moves to `t`; the law is the clock of the total rate `-2 + 1 = -1`.

It has no parameters; the result is a move of the product. -/
def badMove : Move (GameSig.par sig sig id) (ClockState St St) :=
  ⟨(.s, .s, .joint₂ .s), .inr (), (.s, .s, .joint₂ .s), .inr (), (.s, .t, .idle)⟩

/-- **The profile of a component**: chance plays its only action.

It has no parameters; the result is a profile of `sig`. -/
def pol : Profile sig ℚ := fun _ _ => FinDist.pure ()

/-- `pol` is a policy.

It has no parameters; the result is `pol.IsPolicy`. -/
theorem pol_isPolicy : pol.IsPolicy :=
  ⟨fun _ _ _ _ => List.mem_singleton.2 rfl, fun _ _ _ => FinDist.isProb_pure _⟩

/-- The lift of `pol` charges menu actions only.

It has no parameters; the result is `(Gc.lift pol).OnMenu Gc`. -/
theorem pol_onMenu : (Gc.lift pol).OnMenu Gc := fun _ _ _ _ => List.mem_singleton.2 rfl

/-- **The product of two clock components**: `parC` of `Gc` with itself along the identity, the
rate 1 everywhere and no instant state.

It has no parameters; the result is an event game form. -/
abbrev P : EventGameForm (GameSig.par sig sig id) (ClockState St St) ℚ :=
  EventGameForm.parC Gc Gc id id clockLaw (fun _ => 1) (fun _ => false) (fun _ => 1)
    (fun _ => false)

/-- The lift of the product profile charges menu actions only.

It has no parameters; the result is `(P.lift (Profile.par sig sig id pol pol)).OnMenu P`. -/
theorem polP_onMenu : (P.lift (Profile.par sig sig id pol pol)).OnMenu P := by
  rintro (e | e) y a ha
  · obtain ⟨b, -, rfl⟩ := FinDist.charges_map_iff.1 ha
    exact List.mem_singleton.2 rfl
  · obtain ⟨b, -, rfl⟩ := FinDist.charges_map_iff.1 ha
    exact List.mem_singleton.2 rfl

/-- The goal `{t}` of the clock component is persistent.

It has no parameters; the result is `Gc.Persistent fun x => decide (x = .t)`. -/
theorem pers_t : Gc.Persistent fun x => decide (x = .t) := by
  rintro ⟨src, e, y, a, dst⟩ ⟨-, -, hland⟩ -
  rw [FinDist.Charges.of_pure hland]
  rfl

/-- The empty goal of the clock component is persistent.

It has no parameters; the result is `Gc.Persistent fun _ => false`. -/
theorem pers_none : Gc.Persistent fun _ => false := fun _ _ h => absurd h Bool.false_ne_true

/-- **The states of the product**, by decreasing rank.

The result is the list of the four pairs of states, each with the phase `idle`. -/
def states : List (ClockState St St) :=
  [(.s, .s, .idle), (.t, .s, .idle), (.s, .t, .idle), (.t, .t, .idle)]

end parSGCClockCounter

namespace EventGameForm

open parSGCClockCounter in
/-- **`ParCWF` is false** (ruling 112): `ClockForm` asks a positive rate only at the timed states
that are not terminal, and the law of waiting times of component 2's move from a state of phase
`joint₂` is the clock of the sum of the rates when that state of component 2 is no instant.  Such
a state is not reached from an idle state (a joint instant needs both states instants), but `WF`
asks well-formed laws at every move.  The counter-model (`parSGCClockCounter`): component 1 is
`Gi`, one instant move with the rate -2, component 2 is `Gc`, one move under the clock of rate 1;
`badMove`, from `(s, s, joint₂ s)`, has the law `clockLaw (-1)`.  The repair, with rates of
component 1 that are not negative, is `parC_wf_of_rate_nonneg`
(`SafeAgents/Models/Domains/Parallel/ClocksProof.lean`).

It has no parameters; the result is the negation of `ParCWF`. -/
theorem not_parCWF : ¬ ParCWF := by
  intro h
  have hw := (h Gi Gc id id (fun _ => -2) (fun _ => true) (fun _ => 1) (fun _ => false)
    (GameSig.IsMatching.id sig) (fun _ _ _ => rfl) Gi_clockForm Gc_clockForm).hold_wf badMove
    (by decide +kernel)
  exact absurd hw (by decide +kernel)

open parSGCClockCounter in
/-- **`ParCGacAndAddOr` is false** (ruling 112): for a negative discount rate the weight
`Λ / (Λ + ω)` of a clock divides by 0 where `Λ = -ω`, and a field gives 0 there.  The
counter-model (`parSGCClockCounter`): both components are `Gc`, one move from `s` to `t` under the
clock of rate 1, with `g₁ = {t}`, `g₂ = ∅`, `ω = -1`; at `(s, s, idle)` the capabilities of the
pair and of the disjunction are 0 and 1, those of the components 0 and 0 (the weight of the clock
of rate 1 is `1 / 0 = 0`, that of the race `2 / 1 = 2`), evaluated by the kernel with
`gac_eq_table`.  The repair with `0 ≤ ω` is `parC_gac_and_add_or_of_nonneg`.

It has no parameters; the result is the negation of `ParCGacAndAddOr`. -/
theorem not_parCGacAndAddOr : ¬ ParCGacAndAddOr := by
  intro h
  have hP : ∀ g : ClockState St St → Bool,
      P.gac (P.weight (WaitLaw.discount (-1) fun _ => 1)) (P.lift (Profile.par sig sig id pol pol))
        g (fun _ => 0) (.s, .s, .idle)
      = P.gacTable (P.weight (WaitLaw.discount (-1) fun _ => 1))
        (P.lift (Profile.par sig sig id pol pol)) g (fun _ => 0) states (.s, .s, .idle) :=
    fun g => P.gac_eq_table _ _ polP_onMenu g _ states (by decide +kernel) _ (by decide)
  have hG : ∀ g : St → Bool,
      Gc.gac (Gc.weight (WaitLaw.discount (-1) fun _ => 1)) (Gc.lift pol) g (fun _ => 0) .s
      = Gc.gacTable (Gc.weight (WaitLaw.discount (-1) fun _ => 1)) (Gc.lift pol) g (fun _ => 0)
        [.s, .t] .s :=
    fun g => Gc.gac_eq_table _ _ pol_onMenu g _ [.s, .t] (by decide +kernel) _ (by decide)
  have := h (G₁ := Gc) (G₂ := Gc) (μ := id) (κ := id) (Λ₁ := fun _ => 1)
    (inst₁ := fun _ => false) (Λ₂ := fun _ => 1) (inst₂ := fun _ => false)
    (GameSig.IsMatching.id sig) (fun _ _ _ => rfl) Gc_clockForm Gc_clockForm pol_isPolicy
    pol_isPolicy pers_t pers_none (-1) (fun _ => 1) .s .s
  rw [hP, hP, hG, hG] at this
  exact absurd this (by decide +kernel)

end EventGameForm

end SafeAgents
