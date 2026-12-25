import SafeAgents.Power.Axioms.ParPairComp

/-!
# The capability of a reach goal is monotone in the weight of the moves

For a well-formed form and a policy at the draws, raising the weight of every move raises the
capability of a reach goal with continuation value 0, provided the smaller weight lies in
`[0, 1]`. An application is the weight `parSGSubOne G w`, which is `w` at the waypoint moves and
1 at the sub-moves: it is a unit weight above the unit weight `w`.
-/

namespace SafeAgents

section Mono

variable {S : GameSig} {X K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [WaitWF D] (G : EventGameForm S X K D)

variable {w w' : Move S X → K} {σ : StatePolicy S X K} {g : X → Bool}

/-- **The capability below a state is monotone in the weight of the moves.**

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered
  field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`: the game form
* `hG`: it is well formed
* `σ`: the state policy
* `hσ`: it is a policy at the draws
* `w`, `w'`: the two weights of the moves
* `hw`: every weight `w m` of a move lies in `[0, 1]`
* `hww`: `w m ≤ w' m` at every move `m`
* `g`: the reach goal
* `z`: the state, bound in the result

The result is `G.gacBelow w σ g 0 z ≤ G.gacBelow w' σ g 0 z` at every state `z`. -/
theorem parSG_gacBelow_mono_weight (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hw : G.UnitWeight w)
    (hww : ∀ m, G.IsMove m → w m ≤ w' m) :
    ∀ z, G.gacBelow w σ g (fun _ => 0) z ≤ G.gacBelow w' σ g (fun _ => 0) z := by
  intro z
  induction hz : G.rank z using Nat.strong_induction_on generalizing z with
  | _ n ih =>
    rw [G.gacBelow_eq hG.rank_lt w σ hσ.onMenu g _ z,
      G.gacBelow_eq hG.rank_lt w' σ hσ.onMenu g _ z]
    simp only [ite_self, zero_add, EventGameForm.moveLawAt, FinDist.expect_reweight]
    refine parSG_expect_le (G.moveLaw_isSubProb hG hσ z).1 fun m hm => ?_
    obtain ⟨hsrc, hmv, -⟩ := G.moveLaw_charges hσ.onMenu hm
    simp only [smul_eq_mul]
    split_ifs
    · simpa using hww m hmv
    · exact mul_le_mul (hww m hmv) (ih _ (hz ▸ hsrc ▸ hG.rank_lt m hmv) _ rfl)
        (EventGameForm.gacBelow_nonneg hG hσ hw (fun _ => le_rfl) _)
        (le_trans (hw m hmv).1 (hww m hmv))

/-- **The capability is monotone in the weight of the moves.**

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered
  field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`: the game form
* `hG`: it is well formed
* `σ`: the state policy
* `hσ`: it is a policy at the draws
* `w`, `w'`: the two weights of the moves
* `hw`: every weight `w m` of a move lies in `[0, 1]`
* `hww`: `w m ≤ w' m` at every move `m`
* `g`: the reach goal
* `z`: the state

The result is `G.gac w σ g 0 z ≤ G.gac w' σ g 0 z`. -/
theorem parSG_gac_mono_weight (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hw : G.UnitWeight w)
    (hww : ∀ m, G.IsMove m → w m ≤ w' m) (z : X) :
    G.gac w σ g (fun _ => 0) z ≤ G.gac w' σ g (fun _ => 0) z := by
  unfold EventGameForm.gac
  split_ifs
  · exact le_rfl
  · exact parSG_gacBelow_mono_weight G hG hσ hw hww z

end Mono

section SubOne

variable {S : GameSig} {X K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (G : EventGameForm S X K D) {w : Move S X → K}

/-- **The weight with the sub-moves weighed 1**: the given weight at a move that ends at a
waypoint, and 1 at a sub-move. The race product weighs the moves of its components in this way.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`: the scalars, a field
* `G`: the game form
* `w`: the weight of every move
* `m`: the move

The result is a scalar: `w m` if `G.wp m.e m.y`, and 1 otherwise. -/
def parSGSubOne (w : Move S X → K) (m : Move S X) : K :=
  if G.wp m.e m.y then w m else 1

/-- **The weight with the sub-moves weighed 1 is a unit weight above a unit weight.**

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, a linearly ordered
  field
* `G`: the game form
* `w`: the weight of every move
* `hw`: every weight `w m` of a move lies in `[0, 1]`

The result has four parts: `parSGSubOne G w` lies in `[0, 1]` at every move; it is at least `w`
at every move; it is `w` at the moves that end at a waypoint; it is 1 at the sub-moves. -/
theorem parSGSubOne_spec (hw : G.UnitWeight w) :
    G.UnitWeight (parSGSubOne G w) ∧ (∀ m, G.IsMove m → w m ≤ parSGSubOne G w m) ∧
      (∀ m, G.wp m.e m.y = true → parSGSubOne G w m = w m) ∧
      ∀ m, G.wp m.e m.y = false → parSGSubOne G w m = 1 := by
  refine ⟨fun m hmv => ?_, fun m hmv => ?_, fun m hwp => ?_, fun m hwp => ?_⟩
  · unfold parSGSubOne
    split_ifs
    · exact hw m hmv
    · exact ⟨zero_le_one, le_rfl⟩
  · unfold parSGSubOne
    split_ifs
    · exact le_rfl
    · exact (hw m hmv).2
  · simp [parSGSubOne, hwp]
  · simp [parSGSubOne, hwp]

end SubOne

end SafeAgents
