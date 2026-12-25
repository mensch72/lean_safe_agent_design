import Trial.Steer.Sequential

/-!
# Trial: steerability over trajectory prevention goals, the statements still open (task 4.5 (B))

The statements of `notes/steerability.md`, Section 3, on the objects of
`Trial/Steer/Sequential.lean` that are not yet proved or disproved; each is `sorry`.  A statement
leaves this file when it is settled: its proof is then in one of the files
`Trial/Steer/Sequential*.lean`, under the same name and with the same statement.
-/

namespace SafeAgents

namespace Steerability

open EventGameForm

variable {S : GameSig} {X K D Q C : Type}

section Prev

variable [DecidableEq C]

/-- **D11, attainment.**  If the information map of `h` is injective on the pre-event states of
its moves, a family of state policies of `h` that read its information attains the optimum.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `C`: the cells into which the actions are partitioned
* `[DecidableEq C]`: cells are compared
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[WaitWF D]`: the laws of waiting times are well-formed
* `G`: the game form
* `hG`: the well-formedness of `G`
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each action
* `τ`: the family of state policies
* `hτ`: the hypothesis that every `τ q` is a policy at the draws of `G`
* `hinj`: the hypothesis that the information of `h` determines its pre-event state at its moves
* `g`: the goal
* `x`: the state

The result is a family `τ'` of policies at the draws that read the information of `h`, agree with
`τ` off `h`, and attain `prevCapOpt`.  Stated, not proved: `sorry`. -/
theorem prevCapOpt_attained [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M) (cellOf : S.A → C)
    (τ : PrevState C → StatePolicy S X K) (hτ : ∀ q, (τ q).IsPolicyAtDraws G)
    (hinj : ∀ x x' p p', (G.pre x).Charges p → (G.pre x').Charges p' → S.owner p.1 = h →
      S.owner p'.1 = h → G.info h p.2 = G.info h p'.2 → p.2 = p'.2)
    (g : List C) (x : X) :
    ∃ τ' : PrevState C → StatePolicy S X K, (∀ q, (τ' q).IsPolicyAtDraws G) ∧
      (∀ q, (τ' q).ReadsInfo G fun i => decide (i = h)) ∧
      (∀ q e, S.owner e ≠ h → τ' q e = τ q e) ∧
      prevCap G r cellOf τ' g x = prevCapOpt G h r cellOf τ g x := by
  sorry

end Prev

namespace LayeredModel

variable {St Ah Ar : Type}

section Recursions

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq C]

end Recursions

section RealExponents

variable [DecidableEq C]

end RealExponents

variable [DecidableEq St] [DecidableEq Ah] [DecidableEq Ar]

section Image

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable [DecidableEq C] [Inhabited C]

/-- **the optimum of the image is reading (iii)** (C11): at round states, the optimal capability
of the image is `capExact`.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[DecidableEq St]`: states of the model are compared
* `[DecidableEq Ah]`: the overseer's actions are compared
* `[DecidableEq Ar]`: the robot's actions are compared
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `[Inhabited C]`: the cell `default`, given to the overseer's actions
* `M`: the model
* `hM`: the laws of the model
* `g`: the goal
* `s`: the state of the model
* `hg`: the hypothesis that `g` has at most `T s` cells

The result is `prevCapOpt … g (.round s) = M.capExact g s`.  Stated, not proved: `sorry`. -/
theorem prevCapOpt_toGame (M : LayeredModel K St Ah Ar C) (hM : M.WF) (g : List C) (s : St)
    (hg : g.length ≤ M.T s) :
    prevCapOpt M.toGame StepMover.overseer StepMover.robot M.cellA
      (fun _ => M.policy fun _ => FinDist.zero) g (.round s) = M.capExact g s := by
  sorry

/-- **the greedy family on the image** (C11): at round states, its capability is
`capExactGreedy`.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[DecidableEq St]`: states of the model are compared
* `[DecidableEq Ah]`: the overseer's actions are compared
* `[DecidableEq Ar]`: the robot's actions are compared
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `[Inhabited C]`: the cell `default`, given to the overseer's actions
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `g`: the goal
* `s`: the state of the model
* `hg`: the hypothesis that `g` has at most `T s` cells

The result is `prevCap … (M.greedyFamily greedy) g (.round s) = M.capExactGreedy greedy g s`.
Stated, not proved: `sorry`. -/
theorem prevCap_toGame_greedy (M : LayeredModel K St Ah Ar C) (hM : M.WF)
    (greedy : St → C → Ah) (hgr : M.IsGreedy greedy) (g : List C) (s : St)
    (hg : g.length ≤ M.T s) :
    Steerability.prevCap M.toGame StepMover.robot M.cellA (M.greedyFamily greedy) g (.round s)
      = M.capExactGreedy greedy g s := by
  sorry

/-- the steerability of the image at a round state is the one built on `capExact`.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[DecidableEq St]`: states of the model are compared
* `[DecidableEq Ah]`: the overseer's actions are compared
* `[DecidableEq Ar]`: the robot's actions are compared
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `[Inhabited C]`: the cell `default`, given to the overseer's actions
* `M`: the model
* `hM`: the laws of the model
* `κ`: the natural exponent
* `s`: the state of the model

The result is `steerCountAt κ M.toGame … (.round s) = prevCount κ [capExact g s | g ∈ G(s)]`. -/
theorem steerCountAt_toGame (M : LayeredModel K St Ah Ar C) (hM : M.WF) (κ : ℕ) (s : St) :
    steerCountAt κ M.toGame StepMover.overseer StepMover.robot M.cellA
        (fun _ => M.policy fun _ => FinDist.zero) M.cells (M.T s) (.round s)
      = prevCount κ ((goalsUpTo M.cells (M.T s)).map fun g => M.capExact g s) := by
  unfold steerCountAt
  congr 1
  exact List.map_congr_left fun g hg =>
    prevCapOpt_toGame M hM g s (length_le_of_mem_goalsUpTo _ _ g hg)

/-- agreement with `worstPath` at round states.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[DecidableEq St]`: states of the model are compared
* `[DecidableEq Ah]`: the overseer's actions are compared
* `[DecidableEq Ar]`: the robot's actions are compared
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `[Inhabited C]`: the cell `default`, given to the overseer's actions
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `bot`: the starting values of the recursion
* `s`: the state of the model

The result is `(M.worstPathStaged greedy).value bot (.round s) none = M.worstPath greedy s`.
Stated, not proved: `sorry`. -/
theorem worstPath_toGame (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (bot : StepState St Ah → Option C → K) (s : St) :
    (M.worstPathStaged greedy).value bot (.round s) none = M.worstPath greedy s := by
  sorry

end Image

end LayeredModel

end Steerability

end SafeAgents
