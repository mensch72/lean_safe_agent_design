import SafeAgents.Core.Fin
import Trial.Models.Discount

/-!
# Trial: the world model (step 5 of the batch)

The specification is `notes/model-design.md`, Section 4, as revised for ruling 38: the importance
measure Ψ and the consistency of two weights (`MergedAlong`, Section 4.1); the world model as a
record beside the event game form, with its laws and the mean duration of a move (Section 4.2).
A world model has no time unit: time is measured on one scale in all models.

* `GoalSet.trajectory_scale` (Section 4.1) needs the trajectory goal set and is in
  `Trial/Models/Goals.lean`.
* Choice of Section 11.1 that this file follows, as recommended there: Ψ is a weighted list, in a
  record that extends the game form and is not a field of it (item 12).
-/

namespace SafeAgents

variable {S : GameSig} {X Y K : Type}

/-! ## Section 4.1: Ψ, and the consistency of two weights

Ψ is a finite measure on the states and a datum of the world model (the user, answer 2); it need
not sum to one.  Every model has its own weight on its states, its modeller's (ruling 25), and
no type asks two weights to agree.  That one is the image of the other is the named property
`MergedAlong`, for later requirements; it also relates two beliefs about the present state
(Section 7.3).  p₀ is not a datum of the world model: it is with the goal set (Section 5.2). -/

/-- `Ψ'` is the image of `Ψ` under the map `p` of states, up to denotation -/
def MergedAlong [Semiring K] (p : X → Y) (Ψ : FinDist K X) (Ψ' : FinDist K Y) : Prop :=
  Ψ'.toFinsupp = (Ψ.map p).toFinsupp

/-- the mass of a set of coarse states is the mass of its preimage -/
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

/-- a world model: an event game form with the importance measure Ψ on its states.  It is generic
in the type `D` of the laws of waiting times, with the core's default, the finite family
(ruling 85 (a)). -/
structure WorldModel (S : GameSig) (X K : Type) (D : Type := WaitLaw K) extends
    EventGameForm S X K D where
  importance : FinDist K X

/-- the laws of a world model: those of the form, and weights that are not negative -/
structure WorldModel.WF {S : GameSig} {X K D : Type} [Semiring K] [PartialOrder K] [WaitWF D]
    (W : WorldModel S X K D) : Prop where
  form : W.toEventGameForm.WF
  importance_nonneg : W.importance.NonNeg

/-- the mean duration of a move -/
def WorldModel.meanDuration {S : GameSig} {X K : Type} [Field K] (W : WorldModel S X K)
    (m : Move S X) : K := (W.hold m).mean

end SafeAgents
