import Trial.Levels.EntityRelayOne
import Trial.Levels.EntityRelaySure

/-!
# Two examples on players and members that know different things (trial, for review)

Plan task 6.6, second round. Both are cases of `carried` (`EntityRelay.lean`), evaluated in the
kernel.

* **`match_odquws`**: two members choose at the same time, and what is undesired is that their
  choices differ. The player, who makes both choices in one move, takes no risk in variant 3, and
  the group of the two members has the degree 1. The members cover the plans of the player
  (`match_covers`), so the inequality of `degree_carried_le` can be strict, and no multiple of the
  degree of the player bounds that of the members.
* **`unseen_eq`**, **`not_covers`**: the example of the coin of the first round is a case of
  `carried` in which the members do **not** cover the plans of the player: the one who names the
  side does not see the coin. There the degree of the player is greater than that of the members on
  one play and smaller on another, for the variants 1 and 3 (`startCoin_lbods`,
  `startCoin_odquws`). So the condition `Covers` is needed in `degree_carried_le` and in
  `degree_carried_lbods`; for variant 0 no condition is (`degree_carried_clbodm`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents

open Responsibility (GTree Path Res Step)

namespace Entity

/-! ### Two members choose at the same time -/

namespace Match

/-- the labels of the members: one each, with two acts. It has no parameters. The result is a
signature of the library. -/
abbrev Two : Responsibility.Sig :=
  { Y := Fin 2, ys := [0, 1], mem_ys := by decide, act := fun _ => .fin 1 }

/-- the label of the player: one, with the four pairs of choices as acts, given as the choice of
the second member on the side of the choice of the first. It has no parameters. The result is a
signature of the library. -/
abbrev One : Responsibility.Sig :=
  { Y := Unit, ys := [()], mem_ys := by decide, act := fun _ => .sum (.fin 1) (.fin 1) }

/-- how a pair of choices is carried out: the first member chooses, then the second, who does not
know the choice of the first. Its argument is the label. The result is the relay.

* `y`: an element of `Entity.Match.One.Y` -/
def both : ∀ y : One.Y, Relay Two (One.Act y) := fun _ =>
  .move (0 : Fin 2) fun a : Fin 2 => .move (1 : Fin 2) fun b : Fin 2 =>
    .done (if a = 0 then Sum.inl b else Sum.inr b)

/-- the tree of the player. It has no parameters. The result is a tree of the library; the outcome
says whether the two choices agree. -/
def player : GTree One Bool ℚ :=
  .decision () fun x : Fin 2 ⊕ Fin 2 => .outcome (Sum.elim (fun b => b = 0) (fun b => b = 1) x)

/-- undesired: the choices differ. Its argument is the outcome. The result is a proposition. -/
def Differ : Responsibility.Event Bool := fun o => o = false

instance : DecidablePred Differ := fun o => inferInstanceAs (Decidable (o = false))

/-- the play in which both choose 0, for the player. It has no parameters. The result is a position
of its tree. -/
def agreed : Path player := .cons (.dec (Sum.inl (0 : Fin 2))) .here

/-- the same play for the members. It has no parameters. The result is a position of their
tree. -/
def agreed' : Path (carried both id player) :=
  .cons (.dec (0 : Fin 2)) (.cons (.dec (0 : Fin 2)) .here)

end Match

open Match

/-- **A player that takes no risk, and members that do.** It has no parameters.

The result, for variant 3 on the play in which both choose the same: the player has the degree 0,
and the group of its two members has the degree 1, since the second does not know what the first has
chosen. -/
theorem match_odquws :
    (Responsibility.odquws (Responsibility.ownerInfos ℚ)).Rb One (fun _ => ()) player Differ {()}
        agreed = 0 ∧
      (Responsibility.odquws (Responsibility.ownerInfos ℚ)).Rb Two (fun y : Fin 2 => y)
        (carried both id player) Differ Finset.univ agreed' = 1 := by
  constructor <;> decide +kernel

/-- the members cover the plans of the player: what the other one does at the same time need not be
known. It has no parameters.

The result is `Covers`. -/
theorem match_covers : Covers both player := by
  refine covers_of_separate (fun _ b => ?_) (fun _ _ a => ⟨?_, fun b => ⟨id, trivial⟩⟩)
    fun _ _ _ _ _ _ _ => rfl
  · rcases b with b | b
    · exact .move (S := Two) (z := (0 : Fin 2)) (0 : Fin 2)
        (.move (S := Two) (z := (1 : Fin 2)) b (.done _))
    · exact .move (S := Two) (z := (0 : Fin 2)) (1 : Fin 2)
        (.move (S := Two) (z := (1 : Fin 2)) b (.done _))
  · rintro (h | ⟨_, h⟩)
    · exact absurd h (by decide)
    · exact h

/-! ### The one who names the side does not see the coin -/

open StartCoin

/-- how the moves of the player that sees the coin are carried out: both information sets at which
it names a side lie in the one of the member that does not see it. Its argument is the label of the
player. The result is the relay: one move each.

* `y`: an element of `Entity.StartCoin.Sg.Y` -/
def hidden : ∀ y : Sg.Y, Relay Sg (Sg.Act y) := fun y =>
  .move ((![0, 1, 1] : Fin 3 → Fin 3) y) fun a : Fin 2 => .done a

/-- the tree of the members of the first round is that of `carried`. It has no parameters.

The result is the equation. -/
theorem unseen_eq : carried hidden id (tree seen) = tree unseen := by
  refine congrArg (GTree.decision (S := Sg) (0 : Fin 3)) (funext fun a : Fin 2 => ?_)
  fin_cases a
  · rfl
  · refine congrArg (GTree.chance (S := Sg) (.fin 1) _) (funext fun s : Fin 2 => ?_)
    fin_cases s <;> rfl

/-- **The members do not cover the plans of the player that sees the coin.** It has no parameters.

The result is the negation of `Covers`. -/
theorem not_covers : ¬ Covers hidden (tree seen) := fun h => by
  obtain ⟨σ, hσ⟩ := h (![0, 0, 1] : Fin 3 → Fin 2)
  have h1 := hσ (1 : Fin 3) ⟨.cons (.dec (1 : Fin 2)) (.cons (.chn (0 : Fin 2)) .here), rfl⟩
  have h2 := hσ (2 : Fin 3) ⟨.cons (.dec (1 : Fin 2)) (.cons (.chn (1 : Fin 2)) .here), rfl⟩
  exact absurd (h1.symm.trans h2) (by decide)

end Entity

end SafeAgents
