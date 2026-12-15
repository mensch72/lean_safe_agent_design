import SafeAgents.Core.Fin
import SafeAgents.Models.Discount

/-!
# The world model

The importance measure Ψ and the consistency of two weights (`MergedAlong`); the world model as a
record beside the event game form, with its laws (`WorldModel.WF`) and the mean duration of a move.
A world model has no time unit: time is measured on one scale in all models (ruling 38).

Moved from `Trial/Models/World.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with names,
statements, proofs and documentation comments unchanged. Specification: `notes/model-design.md`,
Section 4.
-/

namespace SafeAgents

variable {S : GameSig} {X Y K : Type}

/-! ## Section 4.1: Ψ, and the consistency of two weights

Ψ is a finite measure on the states and a datum of the world model (the user, answer 2); it need
not sum to one.  Every model has its own weight on its states, its modeller's (ruling 25), and
no type asks two weights to agree.  That one is the image of the other is the named property
`MergedAlong`, for later requirements; it also relates two beliefs about the present state
(Section 7.3).  p₀ is not a datum of the world model: it is with the goal set (Section 5.2). -/

/-- **Merged along `p`**: `Ψ'` is the image of `Ψ` under the map `p` of states, up to denotation.
Mathematically `Ψ' = p_* Ψ`, that is `Ψ'(B) = Ψ(p⁻¹(B))` for every set `B ⊆ Y` of coarse states:
the weight of each fine state `x` goes to its coarse state `p x`.  The two weighted lists are
compared by their denotations (`FinDist.toFinsupp`, the finite measures they stand for), so the
order and the splitting of the entries do not matter.

* `X`: the fine states, on which `Ψ` lives
* `Y`: the coarse states, on which `Ψ'` lives
* `K`: the scalars, the type of the weights
* `[Semiring K]`: the sums of weights that the image measure needs
* `p`: the map from fine to coarse states (a merging, or the reading of a belief)
* `Ψ`: the weight on the fine states, a weighted list
* `Ψ'`: the weight on the coarse states, a weighted list

The result is a proposition, the equality `Ψ' = p_* Ψ` of the denotations. -/
def MergedAlong [Semiring K] (p : X → Y) (Ψ : FinDist K X) (Ψ' : FinDist K Y) : Prop :=
  Ψ'.toFinsupp = (Ψ.map p).toFinsupp

/-- The mass of a set of coarse states is the mass of its preimage: if `Ψ'` is merged from `Ψ`
along `p`, then `Ψ'(B) = Ψ(p⁻¹(B))` for the set `B`, written with `FinDist.filter` and
`FinDist.mass`.

* `X`, `Y`, `K`: the fine states, the coarse states and the scalars, as in `MergedAlong`
* `[Semiring K]`: the sums of weights
* `p`: the map from fine to coarse states
* `Ψ`, `Ψ'`: the weights on the fine and on the coarse states
* `h`: the hypothesis that `Ψ'` is merged from `Ψ` along `p` (`MergedAlong p Ψ Ψ'`)
* `B`: the set of coarse states, as its indicator `Y → Bool`

The result is the equality of the mass of `Ψ'` on `B` with the mass of `Ψ` on `B ∘ p`. -/
theorem MergedAlong.mass_filter [Semiring K] {p : X → Y} {Ψ : FinDist K X} {Ψ' : FinDist K Y}
    (h : MergedAlong p Ψ Ψ') (B : Y → Bool) :
    (Ψ'.filter B).mass = (Ψ.filter (B ∘ p)).mass := by
  rw [← FinDist.mass_toFinsupp, FinDist.toFinsupp_filter, h, ← FinDist.toFinsupp_filter,
    FinDist.mass_toFinsupp]
  simp [FinDist.mass, FinDist.map, FinDist.filter, List.filter_map, Function.comp_def]

/-! ## Section 4.2: the record

The abstract objects and the domains take the world model; the laws of a record (Section 6.2),
the closed policies and the capability are stated for a form and used at the form inside the world
model (`W.toEventGameForm`).  The world model's own datum, Ψ, is read by the trajectory goal set
and by `HumanModel.TrajectoryGoals` only.

*14 December 2026, ruling 85 (a)*: the record is generic in the type `D` of the laws of waiting
times, by default the finite family `WaitLaw K`; at the default every statement means what it
meant.  The mean duration of a move reads `WaitLaw.mean` and stays at the default. -/

/-- **A world model**: an event game form with the importance measure Ψ on its states.  It is
generic in the type `D` of the laws of waiting times, with the core's default, the finite family
(ruling 85 (a)).  Mathematically it is the event game form `(info, R, L, hold, wp, rank)` of the
core (`EventGameForm`, inherited as the field `toEventGameForm`) together with a finite measure
`Ψ` on the states, not necessarily of mass 1.

* `S`: the signature: movers, event types, information states and actions
* `X`: the states
* `K`: the scalars, the type of the weights and probabilities
* `D`: the type of the laws of waiting times (default `WaitLaw K`, the finite family)

The result is the type of such records. -/
structure WorldModel (S : GameSig) (X K : Type) (D : Type := WaitLaw K) extends
    EventGameForm S X K D where
  /-- the importance measure Ψ on the states, a weighted list; it need not sum to one -/
  importance : FinDist K X

/-- **The laws of a world model**: those of the form, and weights that are not negative.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times, as
  in `WorldModel`
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and the order that the laws are stated in
* `[WaitWF D]`: the well-formedness predicate on the laws of waiting times
* `W`: the world model whose laws are asked

The result is a proposition: the conjunction of its two fields. -/
structure WorldModel.WF {S : GameSig} {X K D : Type} [Semiring K] [PartialOrder K] [WaitWF D]
    (W : WorldModel S X K D) : Prop where
  /-- the event game form of `W` satisfies its laws (`EventGameForm.WF`) -/
  form : W.toEventGameForm.WF
  /-- the importance measure Ψ has no negative weight -/
  importance_nonneg : W.importance.NonNeg

/-- **The mean duration of a move**: the mean `E[τ]` of the law of its waiting time,
`(W.hold m).mean`.  Stated at the default type of laws, the finite family `WaitLaw K`.

* `S`, `X`, `K`: the signature, the states and the scalars of the world model
* `[Field K]`: the division that the mean of a law of a waiting time needs
* `W`: the world model, read for the law of the waiting time of `m`
* `m`: the move whose mean duration is taken

The result is the mean waiting time of `m`, an element of `K`. -/
def WorldModel.meanDuration {S : GameSig} {X K : Type} [Field K] (W : WorldModel S X K)
    (m : Move S X) : K := (W.hold m).mean

end SafeAgents
