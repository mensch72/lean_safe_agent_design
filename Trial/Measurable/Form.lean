import SafeAgents.Bridges.Mathlib
import SafeAgents.Power.Metrics

/-!
# The measurable layer: the event game form with Mathlib's kernels (trial of task 2.11)

Specification `notes/measurable-layer.md` (Sections 2 and 4; phase 2 with ruling 87, Section 10):
the counterparts of the core objects on the measurable layer, with Mathlib's kernels for the
weighted lists of the finite layer.

* Carriers: the discrete σ-algebra on the event types, information states and actions of every
  signature; moves through the product of their five components; lists through their lengths.
* `KernelForm S X D`: the six fields of `EventGameForm`, with Mathlib kernels for `pre` and
  `land`, one law of the wait for every move (`hold`, ruling 87), and `info`, `wp`, `rank` as
  functions; the laws `WF` at almost every draw and move (`ForAEMove`), and `MeasurableData`.
* Policies are the finite types; `StatePolicy.toKernel` is the kernel of a state policy.
* `moveLaw`, `moveLawAt`, `step`, `stepAt`, `pathLaw`: kernels; `linValue` is the core's
  `rankFix` with a Bochner integral, values in a real Banach space; `gacBelow`, `gac`.
* The laws of waits: measurability lemmas for the measure instance; ruling 34's κ (`kappa`) and
  the occupation kernel (`Occupation`), derived for the forms whose waits depend on the draw only
  (`HoldOnDraws`), the finest models of ruling 20.

**Junk values.** `Kernel.map` along a map that is not measurable, `Kernel.withDensity` with a
density that is not measurable, `Kernel.compProd` with a kernel that is not s-finite and the
Bochner integral of a function that is not integrable are 0. The definitions are total; the
statements that compute ask the hypotheses (measurability of the data, s-finiteness of `pre` and
of the landing kernels). Trial file: nothing here enters the core.
-/

namespace SafeAgents

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### Carriers -/

/-- the discrete σ-algebra on the event types of a signature

* `S`: the signature

The result is the σ-algebra `⊤` on `S.E`, in which every set is measurable. -/
instance GameSig.instMeasurableSpaceE (S : GameSig) : MeasurableSpace S.E := ⊤

/-- the discrete σ-algebra on the information states of a signature

* `S`: the signature

The result is the σ-algebra `⊤` on `S.B`, in which every set is measurable. -/
instance GameSig.instMeasurableSpaceB (S : GameSig) : MeasurableSpace S.B := ⊤

/-- the discrete σ-algebra on the actions of a signature

* `S`: the signature

The result is the σ-algebra `⊤` on `S.A`, in which every set is measurable. -/
instance GameSig.instMeasurableSpaceA (S : GameSig) : MeasurableSpace S.A := ⊤

/-- the σ-algebra on the event types of a signature is discrete

* `S`: the signature

The result is the instance `DiscreteMeasurableSpace S.E`. -/
instance GameSig.instDiscreteE (S : GameSig) : DiscreteMeasurableSpace S.E := ⟨fun _ => trivial⟩
/-- the σ-algebra on the information states of a signature is discrete

* `S`: the signature

The result is the instance `DiscreteMeasurableSpace S.B`. -/
instance GameSig.instDiscreteB (S : GameSig) : DiscreteMeasurableSpace S.B := ⟨fun _ => trivial⟩
/-- the σ-algebra on the actions of a signature is discrete

* `S`: the signature

The result is the instance `DiscreteMeasurableSpace S.A`. -/
instance GameSig.instDiscreteA (S : GameSig) : DiscreteMeasurableSpace S.A := ⟨fun _ => trivial⟩

/-- the product of a countable discrete space and a discrete space is discrete

* `α`: the first factor, countable and discrete
* `β`: the second factor
* `[MeasurableSpace α]`: the σ-algebra on `α`
* `[MeasurableSpace β]`: the σ-algebra on `β`
* `[Countable α]`: `α` is countable
* `[DiscreteMeasurableSpace α]`: every set of points of `α` is measurable
* `[DiscreteMeasurableSpace β]`: every set of points of `β` is measurable

The result is the instance `DiscreteMeasurableSpace (α × β)`. -/
instance discreteMeasurableSpace_prod_left {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] :
    DiscreteMeasurableSpace (α × β) := ⟨fun s => by
  have h : s = ⋃ a : α, ({a} : Set α) ×ˢ (Prod.mk a ⁻¹' s) := by
    ext ⟨a, b⟩; simp
  rw [h]
  exact MeasurableSet.iUnion fun a => MeasurableSet.of_discrete.prod MeasurableSet.of_discrete⟩

/-- the product of a discrete space and a countable discrete space is discrete

* `α`: the first factor, discrete
* `β`: the second factor, countable and discrete
* `[MeasurableSpace α]`: the σ-algebra on `α`
* `[MeasurableSpace β]`: the σ-algebra on `β`
* `[Countable β]`: `β` is countable
* `[DiscreteMeasurableSpace α]`: every set of points of `α` is measurable
* `[DiscreteMeasurableSpace β]`: every set of points of `β` is measurable

The result is the instance `DiscreteMeasurableSpace (α × β)`. -/
instance discreteMeasurableSpace_prod_right {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [Countable β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] :
    DiscreteMeasurableSpace (α × β) := ⟨fun s => by
  have h : s = ⋃ b : β, ((fun a => (a, b)) ⁻¹' s) ×ˢ ({b} : Set β) := by
    ext ⟨a, b⟩; simp
  rw [h]
  exact MeasurableSet.iUnion fun b => MeasurableSet.of_discrete.prod MeasurableSet.of_discrete⟩

namespace Move

variable {S : GameSig} {X : Type}

/-- the five components of a move

* `S`: the signature
* `X`: the states
* `m`: the move `(x, e, y, a, x′)`

The result is the tuple `(m.src, m.e, m.y, m.a, m.dst)`. -/
def toTuple (m : Move S X) : X × S.E × X × S.A × X := (m.src, m.e, m.y, m.a, m.dst)

/-- the move of five components

* `S`: the signature
* `X`: the states
* `p`: the tuple `(x, e, y, a, x′)`

The result is the move with source `x`, event type `e`, pre-event state `y`, action `a` and landing
state `x′`. -/
def ofTuple (p : X × S.E × X × S.A × X) : Move S X :=
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩

/-- a move is determined by its five components

* `S`: the signature
* `X`: the states

The result is `Function.Injective toTuple`. -/
theorem toTuple_injective : Function.Injective (toTuple : Move S X → _) := fun m m' h => by
  cases m; cases m'; simp only [toTuple, Prod.mk.injEq] at h; obtain ⟨h1, h2, h3, h4, h5⟩ := h
  subst h1 h2 h3 h4 h5; rfl

/-- the σ-algebra on moves: through the product of their five components

* `S`: the signature
* `X`: the states
* `[MeasurableSpace X]`: the σ-algebra on the states

The result is the σ-algebra on `Move S X` pulled back by `toTuple` from the product σ-algebra. -/
instance instMeasurableSpace [MeasurableSpace X] : MeasurableSpace (Move S X) :=
  MeasurableSpace.comap toTuple inferInstance

variable [MeasurableSpace X]

/-- the five components of a move depend measurably on the move

* `S`: the signature
* `X`: the states
* `[MeasurableSpace X]`: the σ-algebra on the states

The result is `Measurable toTuple`. -/
theorem measurable_toTuple : Measurable (toTuple : Move S X → _) := comap_measurable _

/-- the move of five components depends measurably on them

* `S`: the signature
* `X`: the states
* `[MeasurableSpace X]`: the σ-algebra on the states

The result is `Measurable ofTuple`. -/
theorem measurable_ofTuple : Measurable (ofTuple : _ → Move S X) := by
  rintro _ ⟨t, ht, rfl⟩
  exact ht

/-- moves and the product of their five components, as measurable spaces

* `S`: the signature
* `X`: the states
* `[MeasurableSpace X]`: the σ-algebra on the states

The result is the measurable equivalence `Move S X ≃ᵐ X × S.E × X × S.A × X` given by `toTuple` and
`ofTuple`. -/
def equivProd : Move S X ≃ᵐ X × S.E × X × S.A × X where
  toFun := toTuple
  invFun := ofTuple
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_toTuple
  measurable_invFun := measurable_ofTuple

/-- the source of a move is measurable in the move

* `S`: the signature
* `X`: the states
* `[MeasurableSpace X]`: the σ-algebra on the states

The result is `Measurable Move.src`. -/
@[fun_prop] theorem measurable_src : Measurable (Move.src : Move S X → X) :=
  measurable_fst.comp measurable_toTuple

/-- the event type of a move is measurable in the move

* `S`: the signature
* `X`: the states
* `[MeasurableSpace X]`: the σ-algebra on the states

The result is `Measurable Move.e`. -/
@[fun_prop] theorem measurable_e : Measurable (Move.e : Move S X → S.E) :=
  measurable_fst.comp (measurable_snd.comp measurable_toTuple)

/-- the pre-event state of a move is measurable in the move

* `S`: the signature
* `X`: the states
* `[MeasurableSpace X]`: the σ-algebra on the states

The result is `Measurable Move.y`. -/
@[fun_prop] theorem measurable_y : Measurable (Move.y : Move S X → X) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_toTuple))

/-- the action of a move is measurable in the move

* `S`: the signature
* `X`: the states
* `[MeasurableSpace X]`: the σ-algebra on the states

The result is `Measurable Move.a`. -/
@[fun_prop] theorem measurable_a : Measurable (Move.a : Move S X → S.A) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    measurable_toTuple)))

/-- the landing state of a move is measurable in the move

* `S`: the signature
* `X`: the states
* `[MeasurableSpace X]`: the σ-algebra on the states

The result is `Measurable Move.dst`. -/
@[fun_prop] theorem measurable_dst : Measurable (Move.dst : Move S X → X) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    measurable_toTuple)))

/-- the moves are measurable sets when the states are

* `S`: the signature
* `X`: the states
* `[MeasurableSpace X]`: the σ-algebra on the states
* `[MeasurableSingletonClass X]`: the states are measurable sets

The result is the instance `MeasurableSingletonClass (Move S X)`. -/
instance [MeasurableSingletonClass X] : MeasurableSingletonClass (Move S X) :=
  ⟨fun m => by
    have : ({m} : Set (Move S X)) = toTuple ⁻¹' {toTuple m} := by
      ext m'; simp [toTuple_injective.eq_iff]
    rw [this]
    exact measurable_toTuple (measurableSet_singleton _)⟩

/-- the moves are countable when the states, the event types and the actions are

* `S`: the signature
* `X`: the states
* `[Countable X]`: the states are countable
* `[Countable S.E]`: the event types are countable
* `[Countable S.A]`: the actions are countable

The result is the instance `Countable (Move S X)`. -/
instance [Countable X] [Countable S.E] [Countable S.A] : Countable (Move S X) :=
  toTuple_injective.countable

end Move

/-- **lists as the sum of their lengths**: a σ-algebra on histories (Mathlib has none on `List`)

* `α`: the entries of the lists, a measurable space
* `[MeasurableSpace α]`: the σ-algebra on `α`

The result is the σ-algebra on `List α` pulled back from `Σ n, Fin n → α` by the length and the
entries. -/
instance List.instMeasurableSpaceLengths {α : Type} [MeasurableSpace α] :
    MeasurableSpace (List α) :=
  MeasurableSpace.comap (fun l => (⟨l.length, l.get⟩ : Σ n, Fin n → α)) inferInstance

/-! ### Finite measures as measures -/

/-- **the measure of a finite measure of the reference layer** (L1): the sum of the point masses, a
negative weight cut to 0: `d.toMeasure = ∑ₐ ofReal (d a) • δₐ`

* `α`: the points, a measurable space
* `[MeasurableSpace α]`: the σ-algebra on `α`
* `d`: the finite measure of the reference layer (`Meas ℝ α`)

The result is a measure on `α`. -/
noncomputable def Meas.toMeasure {α : Type} [MeasurableSpace α] (d : Meas ℝ α) : Measure α :=
  Measure.sum fun a => ENNReal.ofReal (d a) • Measure.dirac a

/-! ### The form -/

/-- **The measurable event game form**: the fields of `EventGameForm`, with Mathlib kernels for the
pre-event and the landing kernels and one law of the wait for every whole move (ruling 87)

* `S`: the signature
* `X`: the states
* `[MeasurableSpace X]`: the σ-algebra on the states
* `D`: the laws of waiting times, by default the probability measures on `ℝ≥0`

The result is the type of the measurable forms over `S` on `X`. -/
structure KernelForm (S : GameSig) (X : Type) [MeasurableSpace X]
    (D : Type := ProbabilityMeasure ℝ≥0) where
  /-- information maps `b_i : X → B` -/
  info : S.M → X → S.B
  /-- the undiscounted pre-event kernel R⁰(x; e, y); the zero measure at terminal states -/
  pre : Kernel X (S.E × X)
  /-- the landing kernel L_e(y, a; x′) -/
  land : S.E → Kernel (X × S.A) X
  /-- the law of the waiting time of a move: start, event, action and end (ruling 87) -/
  hold : Move S X → D
  /-- the waypoint flag of a move of type `e` from pre-event state `y` -/
  wp : S.E → X → Bool
  /-- the rank -/
  rank : X → ℕ

namespace KernelForm

variable {S : GameSig} {X D : Type} [MeasurableSpace X] (G : KernelForm S X D)

/-! #### Derived data (the finite bodies) -/

/-- the owner's information state at a move of type `e` in pre-event state `y`

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `e`: the event type
* `y`: the pre-event state

The result is an information state, `G.info (S.owner e) y`. -/
def infoAt (e : S.E) (y : X) : S.B := G.info (S.owner e) y

/-- the label of a move of type `e` in pre-event state `y`

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `e`: the event type
* `y`: the pre-event state

The result is the label `(e, G.infoAt e y)`. -/
def label (e : S.E) (y : X) : S.Label := (e, G.infoAt e y)

/-- the menu at a move of type `e` in pre-event state `y`

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `e`: the event type
* `y`: the pre-event state

The result is the list of actions `S.menu e (G.infoAt e y)`. -/
def menuAt (e : S.E) (y : X) : List S.A := S.menu e (G.infoAt e y)

/-- the label of a recorded move

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `m`: the move

The result is the label `G.label m.e m.y`. -/
def labelOf (m : Move S X) : S.Label := G.label m.e m.y

/-- the weight of a move under a weight function `δ` on laws of waiting times

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `δ`: the weight of each law of waiting times

The result is the function `m ↦ δ (G.hold m)` on moves. -/
def weight (δ : D → ℝ) : Move S X → ℝ := fun m => δ (G.hold m)

/-- a state is terminal when the pre-event kernel has no mass there

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `x`: the state

The result is the proposition `G.pre x = 0`. -/
def IsTerminal (x : X) : Prop := G.pre x = 0

/-- the terminal states form a measurable set, for every kernel

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form

The result is `MeasurableSet {x | G.IsTerminal x}`. -/
theorem measurableSet_isTerminal : MeasurableSet {x | G.IsTerminal x} := by
  have : {x | G.IsTerminal x} = (fun x => G.pre x Set.univ) ⁻¹' {0} := by
    ext x; simp [IsTerminal, Measure.measure_univ_eq_zero]
  rw [this]
  exact G.pre.measurable_coe MeasurableSet.univ (measurableSet_singleton 0)

/-! #### Laws -/

/-- `P` holds **at almost every move**: at almost every draw from every state, for every action of
the menu, at almost every landing state. The counterpart of `∀ m, G.IsMove m → P m`.

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `P`: the property of moves

The result is a proposition. -/
def ForAEMove (P : Move S X → Prop) : Prop :=
  ∀ x, ∀ᵐ p ∂(G.pre x), ∀ a ∈ G.menuAt p.1 p.2,
    ∀ᵐ x' ∂(G.land p.1 (p.2, a)), P ⟨x, p.1, p.2, a, x'⟩

variable {G} in
/-- a property that holds at almost every move and implies another gives the other at almost every
move

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `P`, `Q`: properties of moves
* `hP`: `P` holds at almost every move of `G`
* `h`: `P m` implies `Q m` for every move

The result is `G.ForAEMove Q`. -/
theorem ForAEMove.mono {P Q : Move S X → Prop} (hP : G.ForAEMove P) (h : ∀ m, P m → Q m) :
    G.ForAEMove Q := fun x =>
  (hP x).mono fun _ hp a ha => (hp a ha).mono fun _ => h _

variable {G} in
/-- two properties that hold at almost every move hold together at almost every move

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `P`, `Q`: properties of moves
* `hP`: `P` holds at almost every move of `G`
* `hQ`: `Q` holds at almost every move of `G`

The result is `G.ForAEMove fun m => P m ∧ Q m`. -/
theorem ForAEMove.and {P Q : Move S X → Prop} (hP : G.ForAEMove P) (hQ : G.ForAEMove Q) :
    G.ForAEMove fun m => P m ∧ Q m := fun x =>
  ((hP x).and (hQ x)).mono fun _ hp a ha => ((hp.1 a ha).and (hp.2 a ha)).mono fun _ h => h

/-- the rank law at almost every move

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form

The result is the proposition that `G.rank m.dst < G.rank m.src` at almost every move. -/
def RankLaw : Prop := G.ForAEMove fun m => G.rank m.dst < G.rank m.src

/-- **Well-formedness**: the clauses of `EventGameForm.WF`, at almost every draw and move

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[WaitWF D]`: the well-formedness of the laws of waiting times

The result is a proposition, the conjunction of the fields. -/
structure WF [WaitWF D] : Prop where
  /-- a state is terminal or its pre-event kernel has mass one -/
  pre_mass : ∀ x, IsZeroOrProbabilityMeasure (G.pre x)
  /-- the menu of almost every draw is non-empty and has no repetitions -/
  menu_ok : ∀ x, ∀ᵐ p ∂(G.pre x), G.menuAt p.1 p.2 ≠ [] ∧ (G.menuAt p.1 p.2).Nodup
  /-- chance has a single action -/
  chance_forced : ∀ x, ∀ᵐ p ∂(G.pre x),
    S.kind (S.owner p.1) = Kind.chance → (G.menuAt p.1 p.2).length = 1
  /-- the landing kernel of almost every draw and an available action is a probability -/
  land_prob : ∀ x, ∀ᵐ p ∂(G.pre x), ∀ a ∈ G.menuAt p.1 p.2,
    IsProbabilityMeasure (G.land p.1 (p.2, a))
  /-- the rank law -/
  rank_lt : G.RankLaw
  /-- the law of the waiting time of almost every move is well-formed -/
  hold_wf : G.ForAEMove fun m => WaitWF.WF (G.hold m)

/-- the measurability of the fields that are not kernels

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[MeasurableSpace D]`: the σ-algebra on the laws

The result is a proposition, the conjunction of the fields. -/
structure MeasurableData [MeasurableSpace D] : Prop where
  /-- every information map is measurable -/
  info : ∀ i, Measurable (G.info i)
  /-- the law of the wait is measurable in the move -/
  hold : Measurable G.hold
  /-- the waypoint flag is measurable in the pre-event state, for every event type -/
  wp : ∀ e, Measurable (G.wp e)
  /-- the rank is measurable -/
  rank : Measurable G.rank

/-- the pre-event kernel of a well-formed form is a finite kernel

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the measurable form
* `hG`: `G` is well formed (`G.WF`)

The result is `IsFiniteKernel G.pre`. -/
theorem WF.isFiniteKernel_pre [WaitWF D] {G : KernelForm S X D} (hG : G.WF) :
    IsFiniteKernel G.pre := by
  refine ⟨⟨1, ENNReal.one_lt_top, fun x => ?_⟩⟩
  rcases (hG.pre_mass x).measure_univ with h | h <;> simp [h]

/-! #### Named predicates outside well-formedness (almost everywhere) -/

/-- **sub-moves are instantaneous**, at almost every move

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[NoWait D]`: the law of no wait in `D`

The result is the proposition that at almost every move that is not a waypoint move the wait is no
wait and almost every draw from the landing state keeps the state. -/
def InstantSubmoves [NoWait D] : Prop :=
  G.ForAEMove fun m => G.wp m.e m.y = false →
    G.hold m = NoWait.noWait ∧ ∀ᵐ p ∂(G.pre m.dst), p.2 = m.dst

/-- **the law of the wait depends on the draw only**: the counterpart of `DrawOnly`, as a function
of the draw, since the finite form compares pairs of moves

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `h`: the law of the wait of every draw, a function of the source and the draw

The result is the proposition `G.hold m = h (m.src, (m.e, m.y))` at almost every move. -/
def HoldOnDraws (h : X × (S.E × X) → D) : Prop :=
  G.ForAEMove fun m => G.hold m = h (m.src, (m.e, m.y))

/-- **the world time is in the state**, at almost every move

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `fixed`: the law in `D` of a fixed duration
* `t`: the world time of each state

The result is the proposition that at almost every move a waypoint move waits
`fixed (t m.dst - t m.src)` and any other move keeps the time. -/
def TimeInState (fixed : ℝ → D) (t : X → ℝ) : Prop :=
  G.ForAEMove fun m => (G.wp m.e m.y = true → G.hold m = fixed (t m.dst - t m.src)) ∧
    (G.wp m.e m.y = false → t m.dst = t m.src)

/-- **event times**: the counterpart of `EventTimes` of `Trial/Parallel/Product.lean`

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `t`: the time of each state
* `τ`: the event time of each pre-event state

The result is a proposition, the conjunction of the fields. -/
structure EventTimes (t τ : X → ℝ) : Prop where
  /-- a waypoint move lands at the event time of its pre-event state, at almost every move -/
  land_time : G.ForAEMove fun m => G.wp m.e m.y = true → t m.dst = τ m.y
  /-- after a move that is not a waypoint move, almost every next draw keeps the event time -/
  keep : G.ForAEMove fun m => G.wp m.e m.y = false → ∀ᵐ p ∂(G.pre m.dst), τ p.2 = τ m.y
  /-- almost every draw has an event time not before the time of its state -/
  not_past : ∀ x, ∀ᵐ p ∂(G.pre x), t x ≤ τ p.2

/-- **the time and the event times are in the state**: the counterpart of `Timed` of
`SafeAgents/Models/Domains/SemiMarkov.lean`

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `fixed`: the law in `D` of a fixed duration
* `t`: the time of each state
* `τ`: the event time of each pre-event state

The result is a proposition, the conjunction of the fields. -/
structure Timed (fixed : ℝ → D) (t τ : X → ℝ) : Prop where
  /-- the time is in the state (`TimeInState`) -/
  time : G.TimeInState fixed t
  /-- `t` and `τ` are event times (`EventTimes`) -/
  events : G.EventTimes t τ

end KernelForm

/-! ### Policies: the finite types, with a kernel -/

namespace StatePolicy

variable {S : GameSig} {X : Type} [MeasurableSpace X]

/-- the weight of every action is measurable in the pre-event state

* `S`: the signature
* `X`: the states
* `[MeasurableSpace X]`: the σ-algebra on the states
* `σ`: the state policy

The result is the proposition that `y ↦ (σ e y).toFinsupp a` is measurable for every `e` and `a`. -/
def MeasurableIn (σ : StatePolicy S X ℝ) : Prop :=
  ∀ e a, Measurable fun y => (σ e y).toFinsupp a

/-- **the kernel of a state policy**: at `(e, y)` the measure of `(σ e y).toFinsupp`. Each action
carries its weight as a density on its point mass; where a weight is not measurable, its term is the
junk value 0.

* `S`: the signature
* `X`: the states
* `[MeasurableSpace X]`: the σ-algebra on the states
* `[Countable S.A]`: the actions are countable
* `σ`: the state policy

The result is a kernel from the draws `S.E × X` to the actions. -/
noncomputable def toKernel [Countable S.A] (σ : StatePolicy S X ℝ) : Kernel (S.E × X) S.A :=
  Kernel.sum fun a => (Kernel.const (S.E × X) (Measure.dirac a)).withDensity
    fun p _ => (((σ p.1 p.2).toFinsupp a).toNNReal : ℝ≥0∞)

/-- the kernel of a state policy is s-finite

* `S`: the signature
* `X`: the states
* `[MeasurableSpace X]`: the σ-algebra on the states
* `[Countable S.A]`: the actions are countable
* `σ`: the state policy

The result is the instance `IsSFiniteKernel σ.toKernel`. -/
instance [Countable S.A] (σ : StatePolicy S X ℝ) : IsSFiniteKernel σ.toKernel := by
  unfold toKernel; infer_instance

/-- the weight of an action under a measurable state policy is measurable in the draw

* `S`: the signature
* `X`: the states
* `[MeasurableSpace X]`: the σ-algebra on the states
* `[Countable S.E]`: the event types are countable
* `σ`: the state policy
* `hσ`: `σ` is measurable in the pre-event state (`MeasurableIn`)
* `a`: the action

The result is `Measurable fun p => (σ p.1 p.2).toFinsupp a`. -/
theorem measurable_weight [Countable S.E] {σ : StatePolicy S X ℝ} (hσ : σ.MeasurableIn)
    (a : S.A) : Measurable fun p : S.E × X => (σ p.1 p.2).toFinsupp a :=
  measurable_from_prod_countable_right fun e => hσ e a

/-- the kernel of a measurable state policy is the measure of its weighted list

* `S`: the signature
* `X`: the states
* `[MeasurableSpace X]`: the σ-algebra on the states
* `[Countable S.E]`: the event types are countable
* `[Countable S.A]`: the actions are countable
* `σ`: the state policy
* `hσ`: `σ` is measurable in the pre-event state (`MeasurableIn`)
* `p`: the draw, an event type and a pre-event state

The result is the equation `σ.toKernel p = (σ p.1 p.2).toFinsupp.toMeasure`. -/
theorem toKernel_apply [Countable S.E] [Countable S.A] {σ : StatePolicy S X ℝ}
    (hσ : σ.MeasurableIn) (p : S.E × X) : σ.toKernel p = (σ p.1 p.2).toFinsupp.toMeasure := by
  rw [toKernel, Kernel.sum_apply, Meas.toMeasure]
  congr 1
  funext a
  have hm : Measurable (Function.uncurry fun (p : S.E × X) (_ : S.A) =>
      (((σ p.1 p.2).toFinsupp a).toNNReal : ℝ≥0∞)) :=
    ((measurable_weight hσ a).real_toNNReal.coe_nnreal_ennreal).comp measurable_fst
  rw [Kernel.withDensity_apply _ hm, Kernel.const_apply, withDensity_const]
  rfl

end StatePolicy

namespace KernelForm

variable {S : GameSig} {X D : Type} [MeasurableSpace X] (G : KernelForm S X D)

/-- the state policy of a profile: the owner of the event reads its information state

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `π`: the profile

The result is the state policy `(e, y) ↦ π e (G.infoAt e y)`. -/
def lift (π : Profile S ℝ) : StatePolicy S X ℝ := fun e y => π e (G.infoAt e y)

/-- the tuple of the information states of the members of a group

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `grp`: the group, as its indicator on the movers
* `y`: the pre-event state

The result is the function giving `some (G.info i y)` at each member `i` and `none` elsewhere. -/
def infoTuple (grp : S.M → Bool) (y : X) : S.M → Option S.B :=
  fun i => if grp i = true then some (G.info i y) else none

/-- the state policy of a joint policy of a group

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `grp`: the group, as its indicator on the movers
* `τ`: the joint policy, which reads the tuple of the members' information states

The result is the state policy `(e, y) ↦ τ e (G.infoTuple grp y)`. -/
def liftInfo (grp : S.M → Bool) (τ : InfoPolicy S ℝ) : StatePolicy S X ℝ :=
  fun e y => τ e (G.infoTuple grp y)

/-- the state policy of a closed model (the body of `EventGameForm.closeWith`)

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `own`: the modeller's own movers, as their indicator
* `π`: the profile of the own movers
* `τ`: the believed joint policy of the other movers

The result is the state policy that follows `τ` on the information tuple of the believed movers at
their events and `π` at the others. -/
def closeWith (own : S.M → Bool) (π : Profile S ℝ) (τ : InfoPolicy S ℝ) : StatePolicy S X ℝ :=
  fun e y => if believed S own (S.owner e) = true then G.liftInfo (believed S own) τ e y
    else π e (G.infoAt e y)

/-- the lift of a profile is measurable when the information maps are

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `hinfo`: every information map is measurable
* `π`: the profile

The result is `(G.lift π).MeasurableIn`. -/
theorem lift_measurableIn (hinfo : ∀ i, Measurable (G.info i)) (π : Profile S ℝ) :
    (G.lift π).MeasurableIn := fun e a =>
  (Measurable.of_discrete (f := fun b : S.B => (π e b).toFinsupp a)).comp (hinfo (S.owner e))

/-- only actions of the menu are charged: the counterpart of `StatePolicy.OnMenu`

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `σ`: the state policy

The result is the proposition that `σ e y` charges only actions of `G.menuAt e y`. -/
def OnMenu (σ : StatePolicy S X ℝ) : Prop := ∀ e y a, (σ e y).Charges a → a ∈ G.menuAt e y

/-- a state policy that is a policy of the form

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `σ`: the state policy

The result is a proposition, the conjunction of the fields. -/
structure IsPolicy (σ : StatePolicy S X ℝ) : Prop where
  /-- only actions of the menu are charged -/
  onMenu : G.OnMenu σ
  /-- at every draw with a non-empty menu the law of the actions is a probability -/
  prob : ∀ e y, G.menuAt e y ≠ [] → (σ e y).IsProb

/-- a policy at almost every draw of the form

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `σ`: the state policy

The result is a proposition, the conjunction of the fields. -/
structure IsPolicyAtDraws (σ : StatePolicy S X ℝ) : Prop where
  /-- only actions of the menu are charged -/
  onMenu : G.OnMenu σ
  /-- at almost every draw with a non-empty menu the law of the actions is a probability -/
  prob : ∀ x, ∀ᵐ p ∂(G.pre x), G.menuAt p.1 p.2 ≠ [] → (σ p.1 p.2).IsProb

/-- the kernel of a state policy on the menu charges almost only actions of the menu

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.A]`: the actions are countable
* `σ`: the state policy
* `hσ`: `σ` charges only actions of the menu (`G.OnMenu σ`)
* `p`: the draw, an event type and a pre-event state

The result is `∀ᵐ a ∂(σ.toKernel p), a ∈ G.menuAt p.1 p.2`. -/
theorem ae_toKernel_menu [Countable S.A] {σ : StatePolicy S X ℝ} (hσ : G.OnMenu σ)
    (p : S.E × X) : ∀ᵐ a ∂(σ.toKernel p), a ∈ G.menuAt p.1 p.2 := by
  rw [StatePolicy.toKernel, Kernel.sum_apply, Measure.ae_sum_iff]
  intro a'
  by_cases hm : Measurable (Function.uncurry fun (p : S.E × X) (_ : S.A) =>
      (((σ p.1 p.2).toFinsupp a').toNNReal : ℝ≥0∞))
  · rw [Kernel.withDensity_apply _ hm, Kernel.const_apply, withDensity_const]
    by_cases ha : a' ∈ G.menuAt p.1 p.2
    · exact Measure.ae_smul_measure ((ae_dirac_iff MeasurableSet.of_discrete).2 ha) _
    · have h0 : (σ p.1 p.2).toFinsupp a' = 0 :=
        Finsupp.notMem_support_iff.1 fun h => ha (hσ _ _ _ (FinDist.charges_of_mem_support h))
      simp [h0]
  · rw [Kernel.withDensity_of_not_measurable _ hm]
    simp

/-! ### The step law and the weights -/

/-- **the landing kernel as one kernel** from the pending move: `((e, y), a) ↦ L_e(y, a)`

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`: the event types are countable

The result is a kernel from `(S.E × X) × S.A` to the states. -/
noncomputable def landKernel [Countable S.E] : Kernel ((S.E × X) × S.A) X where
  toFun q := G.land q.1.1 (q.1.2, q.2)
  measurable' := by
    have h : Measurable fun r : S.E × (X × S.A) => G.land r.1 r.2 :=
      measurable_from_prod_countable_right fun e => (G.land e).measurable
    exact h.comp (by fun_prop : Measurable fun q : (S.E × X) × S.A => (q.1.1, (q.1.2, q.2)))

/-- the landing kernel as one kernel at a pending move is the landing kernel of its event type

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`: the event types are countable
* `e`: the event type
* `y`: the pre-event state
* `a`: the action

The result is the equation `G.landKernel ((e, y), a) = G.land e (y, a)`, by definition. -/
@[simp] theorem landKernel_apply [Countable S.E] (e : S.E) (y : X) (a : S.A) :
    G.landKernel ((e, y), a) = G.land e (y, a) := rfl

omit G in
/-- the pending moves of one event type form a measurable set

* `S`: the signature
* `X`: the states
* `[MeasurableSpace X]`: the σ-algebra on the states
* `[Countable S.E]`: the event types are countable
* `e`: the event type

The result is `MeasurableSet {q | q.1.1 = e}`. -/
theorem measurableSet_fst_fst_eq [Countable S.E] (e : S.E) :
    MeasurableSet {q : (S.E × X) × S.A | q.1.1 = e} :=
  (measurable_fst.comp measurable_fst) (measurableSet_singleton e)

open Classical in
/-- the landing kernel is the sum over the event types of its pieces

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`: the event types are countable

The result is the equation of `G.landKernel` with the sum over `e` of `G.land e` on the pending
moves of type `e` and 0 elsewhere. -/
theorem landKernel_eq_sum [Countable S.E] : G.landKernel = Kernel.sum fun e =>
    Kernel.piecewise (s := {q : (S.E × X) × S.A | q.1.1 = e})
      (measurableSet_fst_fst_eq e)
      ((G.land e).comap (fun q : (S.E × X) × S.A => (q.1.2, q.2)) (by fun_prop)) 0 := by
  ext q s hs
  rw [Kernel.sum_apply' _ _ hs]
  simp only [Kernel.piecewise_apply, Set.mem_ofPred_eq]
  rw [tsum_eq_single q.1.1 fun e he => by simp [Ne.symm he]]
  simp [landKernel]

/-- the landing kernel is s-finite when every landing kernel is

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`: the event types are countable
* `[∀ e, IsSFiniteKernel (G.land e)]`: every landing kernel is s-finite

The result is the instance `IsSFiniteKernel G.landKernel`. -/
instance [Countable S.E] [∀ e, IsSFiniteKernel (G.land e)] : IsSFiniteKernel G.landKernel := by
  rw [landKernel_eq_sum]
  exact Kernel.isSFiniteKernel_sum (hκs := fun e => by
    classical
    exact Kernel.IsSFiniteKernel.piecewise)

/-- the move of a source and a pending move with its action and landing state

* `S`: the signature
* `X`: the states
* `q`: the source `x` and `(((e, y), a), x′)`

The result is the move `(x, e, y, a, x′)`. -/
def moveOf (q : X × (((S.E × X) × S.A) × X)) : Move S X :=
  ⟨q.1, q.2.1.1.1, q.2.1.1.2, q.2.1.2, q.2.2⟩

omit G in
/-- the move depends measurably on its source and pending move

* `S`: the signature
* `X`: the states
* `[MeasurableSpace X]`: the σ-algebra on the states

The result is `Measurable moveOf`. -/
theorem measurable_moveOf : Measurable (moveOf : _ → Move S X) :=
  Move.measurable_ofTuple.comp (by fun_prop :
    Measurable fun q : X × (((S.E × X) × S.A) × X) =>
      (q.1, q.2.1.1.1, q.2.1.1.2, q.2.1.2, q.2.2))

variable [Countable S.E] [Countable S.A]

/-- the three stages of a move from `x`: the draw, the action and the landing

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`: the event types are countable
* `[Countable S.A]`: the actions are countable
* `σ`: the state policy under which the moves are drawn

The result is the kernel `(G.pre ⊗ₖ σ.toKernel) ⊗ₖ G.landKernel` from the states to the pending
moves with their landing states. -/
noncomputable def stages (σ : StatePolicy S X ℝ) : Kernel X (((S.E × X) × S.A) × X) :=
  (G.pre ⊗ₖ Kernel.prodMkLeft X σ.toKernel) ⊗ₖ Kernel.prodMkLeft X G.landKernel

/-- the kernel of the three stages is s-finite

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`: the event types are countable
* `[Countable S.A]`: the actions are countable
* `σ`: the state policy under which the moves are drawn

The result is the instance `IsSFiniteKernel (G.stages σ)`. -/
instance (σ : StatePolicy S X ℝ) : IsSFiniteKernel (G.stages σ) := by
  unfold stages; infer_instance

/-- **the undiscounted law of one move**: R⁰ · σ · L, a kernel from states to moves

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`: the event types are countable
* `[Countable S.A]`: the actions are countable
* `σ`: the state policy under which the moves are drawn

The result is a kernel from the states to the moves. -/
noncomputable def moveLaw (σ : StatePolicy S X ℝ) : Kernel X (Move S X) :=
  (Kernel.id ×ₖ G.stages σ).map moveOf

/-- the law of one move from `x` is the image of the three stages under `moveOf`

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`: the event types are countable
* `[Countable S.A]`: the actions are countable
* `σ`: the state policy under which the moves are drawn
* `x`: the state

The result is the equation `G.moveLaw σ x = (G.stages σ x).map fun q => moveOf (x, q)`. -/
theorem moveLaw_apply (σ : StatePolicy S X ℝ) (x : X) :
    G.moveLaw σ x = (G.stages σ x).map fun q => moveOf (x, q) := by
  rw [moveLaw, Kernel.map_apply _ measurable_moveOf, Kernel.prod_apply, Kernel.id_apply,
    Measure.dirac_prod, Measure.map_map measurable_moveOf measurable_prodMk_left]
  rfl

/-- **the law of one move as the iterated integral** over the draw, the action and the landing

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`: the event types are countable
* `[Countable S.A]`: the actions are countable
* `[IsSFiniteKernel G.pre]`: the pre-event kernel is s-finite
* `[IsSFiniteKernel G.landKernel]`: the landing kernel as one kernel is s-finite
* `σ`: the state policy under which the moves are drawn
* `x`: the state
* `f`: the function of moves integrated, with values in `ℝ≥0∞`
* `hf`: `f` is measurable

The result is the equation of `∫⁻ m, f m ∂(G.moveLaw σ x)` with the iterated integral
`∫⁻ p, ∫⁻ a, ∫⁻ x′, f ⟨x, p.1, p.2, a, x′⟩ ∂(G.land p.1 (p.2, a)) ∂(σ.toKernel p) ∂(G.pre x)`. -/
theorem lintegral_moveLaw [IsSFiniteKernel G.pre] [IsSFiniteKernel G.landKernel]
    (σ : StatePolicy S X ℝ) (x : X) {f : Move S X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ m, f m ∂(G.moveLaw σ x) = ∫⁻ p, ∫⁻ a, ∫⁻ x', f ⟨x, p.1, p.2, a, x'⟩
      ∂(G.land p.1 (p.2, a)) ∂(σ.toKernel p) ∂(G.pre x) := by
  have hx : Measurable fun q : ((S.E × X) × S.A) × X => moveOf (x, q) :=
    measurable_moveOf.comp measurable_prodMk_left
  have hg : Measurable fun q => f (moveOf (x, q)) := hf.comp hx
  rw [moveLaw_apply, lintegral_map (f := f) (g := fun q => moveOf (x, q)) hf hx, stages,
    Kernel.lintegral_compProd _ _ _ hg, Kernel.lintegral_compProd]
  · rfl
  · exact (hg.lintegral_kernel_prod_right' (κ := G.landKernel))

/-- the kernel of the move law is s-finite

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`: the event types are countable
* `[Countable S.A]`: the actions are countable
* `σ`: the state policy under which the moves are drawn

The result is the instance `IsSFiniteKernel (G.moveLaw σ)`. -/
instance (σ : StatePolicy S X ℝ) : IsSFiniteKernel (G.moveLaw σ) := by
  unfold moveLaw; infer_instance

/-- a property of almost every move holds almost surely under the law of one move, for a state
policy on the menu and a measurable property

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`: the event types are countable
* `[Countable S.A]`: the actions are countable
* `[IsSFiniteKernel G.landKernel]`: the landing kernel as one kernel is s-finite
* `σ`: the state policy under which the moves are drawn
* `hσ`: `σ` charges only actions of the menu (`G.OnMenu σ`)
* `P`: the property of moves
* `hPm`: the set of moves with `P` is measurable
* `x`: the state
* `hP`: `P` holds at almost every draw from `x`, for every action of the menu, at almost every
  landing state

The result is `∀ᵐ m ∂(G.moveLaw σ x), P m`. -/
theorem ae_moveLaw [IsSFiniteKernel G.landKernel] {σ : StatePolicy S X ℝ} (hσ : G.OnMenu σ)
    {P : Move S X → Prop} (hPm : MeasurableSet {m | P m}) (x : X)
    (hP : ∀ᵐ p ∂(G.pre x), ∀ a ∈ G.menuAt p.1 p.2,
      ∀ᵐ x' ∂(G.land p.1 (p.2, a)), P ⟨x, p.1, p.2, a, x'⟩) :
    ∀ᵐ m ∂(G.moveLaw σ x), P m := by
  have hx : Measurable fun q : ((S.E × X) × S.A) × X => moveOf (x, q) :=
    measurable_moveOf.comp measurable_prodMk_left
  rw [moveLaw_apply, ae_map_iff (f := fun q => moveOf (x, q)) hx.aemeasurable hPm, stages]
  refine Kernel.ae_compProd_of_ae_ae (hx hPm) ?_
  have hm : MeasurableSet {b : (S.E × X) × S.A |
      ∀ᵐ c ∂(Kernel.prodMkLeft X G.landKernel (x, b)), P (moveOf (x, (b, c)))} := by
    have h := G.landKernel.measurable_kernel_prodMk_left (hx hPm).compl
    simp only [Kernel.prodMkLeft_apply, ae_iff]
    exact h (measurableSet_singleton 0)
  refine Kernel.ae_compProd_of_ae_ae hm ?_
  filter_upwards [hP] with p hp
  filter_upwards [G.ae_toKernel_menu hσ p] with a ha
  exact hp a ha

/-- the same for a property of almost every move

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`: the event types are countable
* `[Countable S.A]`: the actions are countable
* `[IsSFiniteKernel G.landKernel]`: the landing kernel as one kernel is s-finite
* `σ`: the state policy under which the moves are drawn
* `hσ`: `σ` charges only actions of the menu (`G.OnMenu σ`)
* `P`: the property of moves
* `hP`: `P` holds at almost every move of `G`
* `hPm`: the set of moves with `P` is measurable
* `x`: the state

The result is `∀ᵐ m ∂(G.moveLaw σ x), P m`. -/
theorem ae_moveLaw_of_forAEMove [IsSFiniteKernel G.landKernel] {σ : StatePolicy S X ℝ}
    (hσ : G.OnMenu σ) {P : Move S X → Prop} (hP : G.ForAEMove P) (hPm : MeasurableSet {m | P m})
    (x : X) : ∀ᵐ m ∂(G.moveLaw σ x), P m :=
  G.ae_moveLaw hσ hPm x (hP x)

/-- the law of one move, every move weighted by `w` (a density; a negative weight is cut to 0)

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`: the event types are countable
* `[Countable S.A]`: the actions are countable
* `w`: the weight of every move (the discounting)
* `σ`: the state policy under which the moves are drawn

The result is a kernel from the states to the moves. -/
noncomputable def moveLawAt (w : Move S X → ℝ) (σ : StatePolicy S X ℝ) : Kernel X (Move S X) :=
  (G.moveLaw σ).withDensity fun _ m => ((w m).toNNReal : ℝ≥0∞)

/-- the closed undiscounted one-step kernel

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`: the event types are countable
* `[Countable S.A]`: the actions are countable
* `σ`: the state policy under which the moves are drawn

The result is the kernel `(G.moveLaw σ).map Move.dst` from states to states. -/
noncomputable def step (σ : StatePolicy S X ℝ) : Kernel X X := (G.moveLaw σ).map Move.dst

/-- the closed one-step kernel with the weight `w` of every move

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`: the event types are countable
* `[Countable S.A]`: the actions are countable
* `w`: the weight of every move (the discounting)
* `σ`: the state policy under which the moves are drawn

The result is the kernel `(G.moveLawAt w σ).map Move.dst` from states to states. -/
noncomputable def stepAt (w : Move S X → ℝ) (σ : StatePolicy S X ℝ) : Kernel X X :=
  (G.moveLawAt w σ).map Move.dst

omit [Countable S.E] [Countable S.A] in
/-- the weight of almost every move lies in `[0, 1]`

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `w`: the weight of every move (the discounting)

The result is the proposition `0 ≤ w m ∧ w m ≤ 1` at almost every move. -/
def UnitWeight (w : Move S X → ℝ) : Prop := G.ForAEMove fun m => 0 ≤ w m ∧ w m ≤ 1

omit [Countable S.E] [Countable S.A] in
/-- at a rate that is not negative, the Laplace weight of every move is a unit weight

* `S`: the signature
* `X`: the states
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form, with the probability measures on `ℝ≥0` as laws
* `ω`: the rate
* `hω`: `0 ≤ ω`

The result is `G.UnitWeight (G.weight (laplaceWeight ω))`. -/
theorem laplaceWeight_unitWeight (G : KernelForm S X (ProbabilityMeasure ℝ≥0)) {ω : ℝ}
    (hω : 0 ≤ ω) : G.UnitWeight (G.weight (laplaceWeight ω)) := fun _ =>
  ae_of_all _ fun _ _ _ => ae_of_all _ fun _ =>
    ⟨laplaceWeight_nonneg ω _, laplaceWeight_le_one hω _⟩

/-! ### The path law -/

open Classical in
/-- **the path law** with fuel `n`, a kernel into histories; it stops at terminal states

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`: the event types are countable
* `[Countable S.A]`: the actions are countable
* `σ`: the state policy under which the moves are drawn

The result is, for each fuel `n`, a kernel from the states to the lists of moves. -/
noncomputable def pathLaw (σ : StatePolicy S X ℝ) : ℕ → Kernel X (List (Move S X))
  | 0 => Kernel.const X (Measure.dirac [])
  | n + 1 => Kernel.piecewise G.measurableSet_isTerminal (Kernel.const X (Measure.dirac []))
      ((G.moveLaw σ ⊗ₖ (pathLaw σ n).comap (fun p : X × Move S X => p.2.dst)
        (Move.measurable_dst.comp measurable_snd)).map fun p => p.1 :: p.2)

/-- the path law from `x`: the rank bounds the number of moves

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`: the event types are countable
* `[Countable S.A]`: the actions are countable
* `σ`: the state policy under which the moves are drawn
* `x`: the state

The result is the measure `G.pathLaw σ (G.rank x) x` on the lists of moves. -/
noncomputable def pathLawFrom (σ : StatePolicy S X ℝ) (x : X) : Measure (List (Move S X)) :=
  G.pathLaw σ (G.rank x) x

/-! ### Values -/

section Values

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

open Classical in
/-- the one-step operator of a linear metric: the continuation value at terminal states, and the
integral of the weighted contribution and the passed-on value over the law of one move

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`: the event types are countable
* `[Countable S.A]`: the actions are countable
* `V`: the values, a real normed space
* `[NormedAddCommGroup V]`, `[NormedSpace ℝ V]`: `V` is a real normed space
* `w`: the weight of every move (the discounting)
* `σ`: the state policy under which the moves are drawn
* `cm`: the contribution of every move, a value
* `κ`: the factor with which a move passes on the value of its landing state
* `cont`: the continuation value at terminal states
* `x`: the state
* `v`: the values at the landing states

The result is the value
`[x terminal] cont x + ∫ m, w m • (cm m + κ m • v m.dst) ∂(G.moveLaw σ x)`. -/
noncomputable def linOp (w : Move S X → ℝ) (σ : StatePolicy S X ℝ) (cm : Move S X → V)
    (κ : Move S X → ℝ) (cont : X → V) (x : X) (v : X → V) : V :=
  (if G.IsTerminal x then cont x else 0) + ∫ m, w m • (cm m + κ m • v m.dst) ∂(G.moveLaw σ x)

/-- **a linear metric** on a measurable form: every move contributes `w m • cm m` and passes on the
value of its landing state with the factor `w m * κ m`; `cont` at terminal states. The core's
`rankFix`, as on the finite layer.

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`: the event types are countable
* `[Countable S.A]`: the actions are countable
* `V`: the values, a real normed space
* `[NormedAddCommGroup V]`, `[NormedSpace ℝ V]`: `V` is a real normed space
* `w`: the weight of every move (the discounting)
* `σ`: the state policy under which the moves are drawn
* `cm`: the contribution of every move, a value
* `κ`: the factor with which a move passes on the value of its landing state
* `cont`: the continuation value at terminal states

The result is the value of each state, `rankFix G.rank (G.linOp w σ cm κ cont) 0`. -/
noncomputable def linValue (w : Move S X → ℝ) (σ : StatePolicy S X ℝ) (cm : Move S X → V)
    (κ : Move S X → ℝ) (cont : X → V) : X → V :=
  rankFix G.rank (G.linOp w σ cm κ cont) 0

/-- the one-step operator reads the value only at states of lower rank, under the rank law, for a
state policy on the menu, a measurable rank and s-finite landing kernels

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`: the event types are countable
* `[Countable S.A]`: the actions are countable
* `V`: the values, a real normed space
* `[NormedAddCommGroup V]`, `[NormedSpace ℝ V]`: `V` is a real normed space
* `[IsSFiniteKernel G.landKernel]`: the landing kernel as one kernel is s-finite
* `hG`: `G` satisfies the rank law at almost every move (`G.RankLaw`)
* `σ`: the state policy under which the moves are drawn
* `hσ`: `σ` charges only actions of the menu (`G.OnMenu σ`)
* `hr`: the rank is measurable
* `w`: the weight of every move (the discounting)
* `cm`: the contribution of every move, a value
* `κ`: the factor with which a move passes on the value of its landing state
* `cont`: the continuation value at terminal states

The result is `RankLocal G.rank (G.linOp w σ cm κ cont)`. -/
theorem linOp_local [IsSFiniteKernel G.landKernel] (hG : G.RankLaw) {σ : StatePolicy S X ℝ}
    (hσ : G.OnMenu σ) (hr : Measurable G.rank) (w : Move S X → ℝ) (cm : Move S X → V)
    (κ : Move S X → ℝ) (cont : X → V) : RankLocal G.rank (G.linOp w σ cm κ cont) := by
  intro x v v' h
  unfold linOp
  congr 1
  refine integral_congr_ae ?_
  have hlt : ∀ᵐ m ∂(G.moveLaw σ x), G.rank m.dst < G.rank x :=
    G.ae_moveLaw hσ (P := fun m => G.rank m.dst < G.rank x)
      ((hr.comp Move.measurable_dst) (MeasurableSet.of_discrete : MeasurableSet {n | n < G.rank x}))
      x (hG x)
  filter_upwards [hlt] with m hm
  simp only [h _ hm]

open Classical in
/-- **Defining equation of a linear metric**

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`: the event types are countable
* `[Countable S.A]`: the actions are countable
* `V`: the values, a real normed space
* `[NormedAddCommGroup V]`, `[NormedSpace ℝ V]`: `V` is a real normed space
* `[IsSFiniteKernel G.landKernel]`: the landing kernel as one kernel is s-finite
* `hG`: `G` satisfies the rank law at almost every move (`G.RankLaw`)
* `σ`: the state policy under which the moves are drawn
* `hσ`: `σ` charges only actions of the menu (`G.OnMenu σ`)
* `hr`: the rank is measurable
* `w`: the weight of every move (the discounting)
* `cm`: the contribution of every move, a value
* `κ`: the factor with which a move passes on the value of its landing state
* `cont`: the continuation value at terminal states
* `x`: the state

The result is the equation
`linValue x = [x terminal] cont x + ∫ m, w m • (cm m + κ m • linValue m.dst) ∂(G.moveLaw σ x)`. -/
theorem linValue_eq [IsSFiniteKernel G.landKernel] (hG : G.RankLaw) {σ : StatePolicy S X ℝ}
    (hσ : G.OnMenu σ) (hr : Measurable G.rank) (w : Move S X → ℝ) (cm : Move S X → V)
    (κ : Move S X → ℝ) (cont : X → V) (x : X) :
    G.linValue w σ cm κ cont x = (if G.IsTerminal x then cont x else 0) +
      ∫ m, w m • (cm m + κ m • G.linValue w σ cm κ cont m.dst) ∂(G.moveLaw σ x) :=
  rankFix_eq (G.linOp_local hG hσ hr w cm κ cont) 0 x

open Classical in
/-- **Uniqueness of a linear metric**

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`: the event types are countable
* `[Countable S.A]`: the actions are countable
* `V`: the values, a real normed space
* `[NormedAddCommGroup V]`, `[NormedSpace ℝ V]`: `V` is a real normed space
* `[IsSFiniteKernel G.landKernel]`: the landing kernel as one kernel is s-finite
* `hG`: `G` satisfies the rank law at almost every move (`G.RankLaw`)
* `σ`: the state policy under which the moves are drawn
* `hσ`: `σ` charges only actions of the menu (`G.OnMenu σ`)
* `hr`: the rank is measurable
* `w`: the weight of every move (the discounting)
* `cm`: the contribution of every move, a value
* `κ`: the factor with which a move passes on the value of its landing state
* `cont`: the continuation value at terminal states
* `v`: a function that satisfies the defining equation
* `hv`: `v` satisfies the defining equation at every state

The result is the equation `v = G.linValue w σ cm κ cont`. -/
theorem linValue_unique [IsSFiniteKernel G.landKernel] (hG : G.RankLaw) {σ : StatePolicy S X ℝ}
    (hσ : G.OnMenu σ) (hr : Measurable G.rank) (w : Move S X → ℝ) (cm : Move S X → V)
    (κ : Move S X → ℝ) (cont : X → V) (v : X → V)
    (hv : ∀ x, v x = (if G.IsTerminal x then cont x else 0) +
      ∫ m, w m • (cm m + κ m • v m.dst) ∂(G.moveLaw σ x)) :
    v = G.linValue w σ cm κ cont :=
  rankFix_unique (G.linOp_local hG hσ hr w cm κ cont) 0 v hv

open Classical in
/-- the defining equation with the weighted law of one move, for measurable weights that are not
negative

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`: the event types are countable
* `[Countable S.A]`: the actions are countable
* `V`: the values, a real normed space
* `[NormedAddCommGroup V]`, `[NormedSpace ℝ V]`: `V` is a real normed space
* `[IsSFiniteKernel G.landKernel]`: the landing kernel as one kernel is s-finite
* `hG`: `G` satisfies the rank law at almost every move (`G.RankLaw`)
* `σ`: the state policy under which the moves are drawn
* `hσ`: `σ` charges only actions of the menu (`G.OnMenu σ`)
* `hr`: the rank is measurable
* `w`: the weight of every move (the discounting)
* `hw`: `w` is measurable
* `hw0`: every weight is not negative
* `cm`: the contribution of every move, a value
* `κ`: the factor with which a move passes on the value of its landing state
* `cont`: the continuation value at terminal states
* `x`: the state

The result is the equation
`linValue x = [x terminal] cont x + ∫ m, cm m + κ m • linValue m.dst ∂(G.moveLawAt w σ x)`. -/
theorem linValue_eq' [IsSFiniteKernel G.landKernel] (hG : G.RankLaw) {σ : StatePolicy S X ℝ}
    (hσ : G.OnMenu σ) (hr : Measurable G.rank) {w : Move S X → ℝ} (hw : Measurable w)
    (hw0 : ∀ m, 0 ≤ w m) (cm : Move S X → V) (κ : Move S X → ℝ) (cont : X → V) (x : X) :
    G.linValue w σ cm κ cont x = (if G.IsTerminal x then cont x else 0) +
      ∫ m, cm m + κ m • G.linValue w σ cm κ cont m.dst ∂(G.moveLawAt w σ x) := by
  have hm : Measurable (Function.uncurry fun (_ : X) (m : Move S X) => ((w m).toNNReal : ℝ≥0∞)) :=
    (hw.real_toNNReal.coe_nnreal_ennreal).comp measurable_snd
  rw [G.linValue_eq hG hσ hr w cm κ cont x, moveLawAt, Kernel.withDensity_apply _ hm,
    integral_withDensity_eq_integral_toReal_smul hw.real_toNNReal.coe_nnreal_ennreal
      (ae_of_all _ fun _ => ENNReal.coe_lt_top)]
  simp only [ENNReal.coe_toReal, Real.coe_toNNReal _ (hw0 _)]

/-! #### Goal attainment (the finite bodies of `SafeAgents/Power/Metrics.lean`) -/

omit [Countable S.E] [Countable S.A] in
/-- the move `m` attains the reach goal `g`: it is a waypoint move and lands in `g`

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `g`: the reach goal, the indicator of its set of states
* `m`: the move

The result is the Boolean `G.wp m.e m.y && g m.dst`. -/
def hit (g : X → Bool) (m : Move S X) : Bool := G.wp m.e m.y && g m.dst

/-- GAC from a state that does not itself count as a hit

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`: the event types are countable
* `[Countable S.A]`: the actions are countable
* `w`: the weight of every move (the discounting)
* `σ`: the state policy under which the moves are drawn
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states

The result is the linear metric with the contribution 1 and the factor 0 at a hit and the
contribution 0 and the factor 1 at every other move. -/
noncomputable def gacBelow (w : Move S X → ℝ) (σ : StatePolicy S X ℝ) (g : X → Bool)
    (cont : X → ℝ) : X → ℝ :=
  G.linValue w σ (fun m => if G.hit g m then 1 else 0) (fun m => if G.hit g m then 0 else 1) cont

/-- **goal-attainment capability** for the reach goal `g`

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`: the event types are countable
* `[Countable S.A]`: the actions are countable
* `w`: the weight of every move (the discounting)
* `σ`: the state policy under which the moves are drawn
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states
* `x`: the state

The result is 1 if `x` is in `g`, and `G.gacBelow w σ g cont x` otherwise. -/
noncomputable def gac (w : Move S X → ℝ) (σ : StatePolicy S X ℝ) (g : X → Bool) (cont : X → ℝ)
    (x : X) : ℝ :=
  if g x then 1 else G.gacBelow w σ g cont x

open Classical in
/-- **Defining equation of GAC** below the start state

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`: the event types are countable
* `[Countable S.A]`: the actions are countable
* `[IsSFiniteKernel G.landKernel]`: the landing kernel as one kernel is s-finite
* `hG`: `G` satisfies the rank law at almost every move (`G.RankLaw`)
* `σ`: the state policy under which the moves are drawn
* `hσ`: `σ` charges only actions of the menu (`G.OnMenu σ`)
* `hr`: the rank is measurable
* `w`: the weight of every move (the discounting)
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states
* `x`: the state

The result is the equation `gacBelow x = [x terminal] cont x + ∫ m, w m * h m ∂(G.moveLaw σ x)`,
with `gacBelow = G.gacBelow w σ g cont`, `h m = 1` at a hit and `h m = gacBelow m.dst` at every
other move. -/
theorem gacBelow_eq [IsSFiniteKernel G.landKernel] (hG : G.RankLaw) {σ : StatePolicy S X ℝ}
    (hσ : G.OnMenu σ) (hr : Measurable G.rank) (w : Move S X → ℝ) (g : X → Bool)
    (cont : X → ℝ) (x : X) :
    G.gacBelow w σ g cont x = (if G.IsTerminal x then cont x else 0) +
      ∫ m, w m * (if G.hit g m then 1 else G.gacBelow w σ g cont m.dst) ∂(G.moveLaw σ x) := by
  unfold gacBelow
  rw [G.linValue_eq hG hσ hr w _ _ cont x]
  congr 2
  funext m
  split_ifs <;> simp

end Values

end KernelForm

/-! ### The laws of waits (the measure instance of the bridge) -/

/-- the point mass is measurable in its point

The result is `Measurable ProbabilityMeasure.fixedWait`. -/
theorem measurable_fixedWait : Measurable ProbabilityMeasure.fixedWait :=
  Measure.measurable_dirac.subtype_mk

/-- the fixed wait 0 is the law of no wait

The result is the equation `ProbabilityMeasure.fixedWait 0 = NoWait.noWait`, by definition. -/
theorem fixedWait_zero : ProbabilityMeasure.fixedWait 0 = NoWait.noWait := rfl

/-- the Laplace weight is measurable in the law, at every rate

* `ω`: the rate

The result is `Measurable (laplaceWeight ω)`. -/
theorem measurable_laplaceWeight (ω : ℝ) : Measurable (laplaceWeight ω) := by
  have hf : Measurable fun t : ℝ≥0 => Real.exp (-(ω * t)) := by fun_prop
  have h : laplaceWeight ω = fun μ : ProbabilityMeasure ℝ≥0 =>
      (∫⁻ t, ENNReal.ofReal (Real.exp (-(ω * t))) ∂(μ : Measure ℝ≥0)).toReal := by
    funext μ
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
      hf.aestronglyMeasurable
  rw [h]
  exact ((Measure.measurable_lintegral hf.ennreal_ofReal).comp
    measurable_subtype_coe).ennreal_toReal

namespace KernelForm

variable {S : GameSig} {X D : Type} [MeasurableSpace X] (G : KernelForm S X D)

/-- **the weight of a move with the time in the state** is the factor of the time that passes in it,
at almost every move: the counterpart of `Shape.weight_timeInState`

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[NoWait D]`: the law of no wait in `D`
* `fixed`: the law in `D` of a fixed duration
* `t`: the world time of each state
* `ht`: the time is in the state (`TimeInState fixed t`)
* `hi`: sub-moves are instantaneous (`InstantSubmoves`)
* `δ`: the weight of each law of waiting times
* `χ`: the factor of each duration
* `hδ`: `δ (fixed d) = χ d` for every duration `d`
* `hδ0`: `δ` gives no wait the factor 1
* `hχ0`: `χ 0 = 1`

The result is `G.weight δ m = χ (t m.dst - t m.src)` at almost every move. -/
theorem weight_timeInState [NoWait D] {fixed : ℝ → D} {t : X → ℝ} (ht : G.TimeInState fixed t)
    (hi : G.InstantSubmoves) {δ : D → ℝ} {χ : ℝ → ℝ} (hδ : ∀ d, δ (fixed d) = χ d)
    (hδ0 : δ NoWait.noWait = 1) (hχ0 : χ 0 = 1) :
    G.ForAEMove fun m => G.weight δ m = χ (t m.dst - t m.src) :=
  (ht.and hi).mono fun m h => by
    cases hwp : G.wp m.e m.y
    · rw [h.1.2 hwp, sub_self, hχ0, weight, (h.2 hwp).1, hδ0]
    · rw [weight, h.1.1 hwp, hδ]

/-- with the Laplace weight: the weight of almost every move is `e^(−ω d)` for the time `d` that
passes in it (cut to 0 where the time would fall); the model holds no rate

* `S`: the signature
* `X`: the states
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form, with the probability measures on `ℝ≥0` as laws
* `t`: the world time of each state
* `ht`: the time is in the state, with the point masses `fixedWait d` as fixed laws
* `hi`: sub-moves are instantaneous (`InstantSubmoves`)
* `ω`: the rate

The result is `G.weight (laplaceWeight ω) m = Real.exp (-(ω * (t m.dst - t m.src).toNNReal))` at
almost every move. -/
theorem laplaceWeight_timeInState (G : KernelForm S X (ProbabilityMeasure ℝ≥0)) {t : X → ℝ}
    (ht : G.TimeInState (fun d => ProbabilityMeasure.fixedWait d.toNNReal) t)
    (hi : G.InstantSubmoves) (ω : ℝ) :
    G.ForAEMove fun m =>
      G.weight (laplaceWeight ω) m = Real.exp (-(ω * (t m.dst - t m.src).toNNReal)) :=
  G.weight_timeInState ht hi (fun d => laplaceWeight_fixedWait ω _) (laplaceWeight_noWait ω)
    (by simp)

/-! ### Ruling 34's pre-event kernel κ and the occupation kernel, derived (ruling 87) -/

omit G in
/-- the kernel of the laws of the waits of the draws, `p ↦ h p`; the junk value 0 where `h` is not
measurable

* `S`: the signature
* `X`: the states
* `[MeasurableSpace X]`: the σ-algebra on the states
* `h`: the law of the wait of every draw, a function of the source and the draw

The result is a kernel from `X × (S.E × X)` to `ℝ≥0`. -/
noncomputable def holdKernel (h : X × (S.E × X) → ProbabilityMeasure ℝ≥0) :
    Kernel (X × (S.E × X)) ℝ≥0 :=
  open Classical in
  if hh : Measurable h then ⟨fun p => h p, measurable_subtype_coe.comp hh⟩ else 0

omit G in
/-- the kernel of a measurable `h` is `h`

* `S`: the signature
* `X`: the states
* `[MeasurableSpace X]`: the σ-algebra on the states
* `h`: the law of the wait of every draw, a function of the source and the draw
* `hh`: `h` is measurable
* `p`: the source and the draw

The result is the equation `holdKernel h p = h p`. -/
theorem holdKernel_apply {h : X × (S.E × X) → ProbabilityMeasure ℝ≥0} (hh : Measurable h)
    (p : X × (S.E × X)) : holdKernel h p = h p := by
  simp only [holdKernel, hh, ↓reduceDIte]
  rfl

omit G in
/-- the kernel of a measurable `h` is a Markov kernel

* `S`: the signature
* `X`: the states
* `[MeasurableSpace X]`: the σ-algebra on the states
* `h`: the law of the wait of every draw, a function of the source and the draw
* `hh`: `h` is measurable

The result is `IsMarkovKernel (holdKernel h)`. -/
theorem isMarkovKernel_holdKernel {h : X × (S.E × X) → ProbabilityMeasure ℝ≥0}
    (hh : Measurable h) : IsMarkovKernel (holdKernel h) :=
  ⟨fun p => by rw [holdKernel_apply hh p]; infer_instance⟩

/-- **the pre-event kernel of ruling 34**, κ(x; de, dy, dτ): the draw, then its wait. It is the law
of the draw and the wait for a form with `HoldOnDraws h`, the finest models of ruling 20.

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `h`: the law of the wait of every draw, a function of the source and the draw

The result is the kernel `G.pre ⊗ₖ holdKernel h` from the states to the draws with their waits. -/
noncomputable def kappa (h : X × (S.E × X) → ProbabilityMeasure ℝ≥0) :
    Kernel X ((S.E × X) × ℝ≥0) :=
  G.pre ⊗ₖ holdKernel h

/-- the law of the draw is recovered from κ

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[IsSFiniteKernel G.pre]`: the pre-event kernel is s-finite
* `h`: the law of the wait of every draw, a function of the source and the draw
* `hh`: `h` is measurable

The result is the equation `(G.kappa h).fst = G.pre`. -/
theorem kappa_fst [IsSFiniteKernel G.pre] {h : X × (S.E × X) → ProbabilityMeasure ℝ≥0}
    (hh : Measurable h) : (G.kappa h).fst = G.pre := by
  have := isMarkovKernel_holdKernel hh
  exact Kernel.fst_compProd _ _

omit G in
/-- **every κ on a standard Borel space disintegrates** into the law of the draw and the law of the
wait given the draw (Mathlib's `condKernel`, a Markov kernel)

* `S`: the signature
* `X`: the states
* `[MeasurableSpace X]`: the σ-algebra on the states
* `[Countable S.E]`: the event types are countable
* `[StandardBorelSpace X]`: the states form a standard Borel space
* `κ`: the kernel of the draws with their waits
* `[IsFiniteKernel κ]`: `κ` is a finite kernel

The result is the equation `κ.fst ⊗ₖ κ.condKernel = κ`. -/
theorem kappa_disintegrate [Countable S.E] [StandardBorelSpace X]
    (κ : Kernel X ((S.E × X) × ℝ≥0)) [IsFiniteKernel κ] : κ.fst ⊗ₖ κ.condKernel = κ :=
  κ.disintegrate κ.condKernel

/-- so every κ on a standard Borel space is `kappa` of the form with `pre := κ.fst`, for a
measurable law of the wait of every draw

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`: the event types are countable
* `[StandardBorelSpace X]`: the states form a standard Borel space
* `κ`: the kernel of the draws with their waits
* `[IsFiniteKernel κ]`: `κ` is a finite kernel

The result is the existence of a measurable `h` with `({ G with pre := κ.fst }).kappa h = κ`. -/
theorem kappa_condKernel [Countable S.E] [StandardBorelSpace X]
    (κ : Kernel X ((S.E × X) × ℝ≥0)) [IsFiniteKernel κ] :
    ∃ h : X × (S.E × X) → ProbabilityMeasure ℝ≥0, Measurable h ∧
      ({ G with pre := κ.fst } : KernelForm S X D).kappa h = κ := by
  refine ⟨fun p => ⟨κ.condKernel p, inferInstance⟩, κ.condKernel.measurable.subtype_mk, ?_⟩
  have hk : holdKernel (fun p => (⟨κ.condKernel p, inferInstance⟩ : ProbabilityMeasure ℝ≥0))
      = κ.condKernel := by
    ext1 p
    rw [holdKernel_apply κ.condKernel.measurable.subtype_mk]
    rfl
  simp only [kappa, hk]
  exact kappa_disintegrate κ

/-- the Lebesgue measure on `[0, ∞)`

The result is the measure on `ℝ≥0` pulled back from the Lebesgue measure on `ℝ`. -/
noncomputable def lebNN : Measure ℝ≥0 := Measure.comap ((↑) : ℝ≥0 → ℝ) volume

omit [MeasurableSpace X] in
/-- **an occupation kernel**: the expected time spent in each set of states at each time after `x`,
before the next event; it holds no rate (ruling 34)

* `X`: the states
* `[MeasurableSpace X]`: the σ-algebra on the states

The result is the type of the occupation kernels on `X`. -/
structure Occupation (X : Type) [MeasurableSpace X] where
  /-- the kernel from the start state to the pairs of a time and a state -/
  occ : Kernel X (ℝ≥0 × X)

/-- named property 2 of `notes/model-design.md`, Section 2.13: the time spent before the event, near
the time `s`, is the probability that no event has come by `s`; stated without a rate. For the forms
with `HoldOnDraws h` (Section 5.5 of the note).

* `S`: the signature
* `X`: the states
* `D`: the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `O`: the occupation kernel
* `h`: the law of the wait of every draw, a function of the source and the draw

The result is the proposition that at every `x` the time marginal of `O.occ x` is the Lebesgue
measure with the density `s ↦ G.kappa h x {p | s < p.2}`. -/
def Occupation.Agrees (O : Occupation X) (h : X × (S.E × X) → ProbabilityMeasure ℝ≥0) :
    Prop :=
  ∀ x, (O.occ x).map Prod.fst = lebNN.withDensity fun s => G.kappa h x {p | s < p.2}

end KernelForm

end SafeAgents
