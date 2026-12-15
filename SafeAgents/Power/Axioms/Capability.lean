import SafeAgents.Models.Humans
import SafeAgents.Power.Metrics

/-!
# The capability of a goal, read from the record

A reach goal under the policy of its one aim, with `gac`; a sequence goal leg by leg, under
Assumption T (`HumanModel.capability`, `HumanModel.cap`). Both read the goal-attainment capability
of `SafeAgents/Power/Metrics.lean`, so they stand here and not beside the record
(`SafeAgents/Models/Humans.lean`).

Moved from `Trial/Models/Humans.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with names,
statements, proofs and documentation comments unchanged. Specification: `notes/model-design.md`,
Section 6.4.
-/

namespace SafeAgents

variable {S : GameSig} {X K D Γ A C F M : Type}

/-! ## Section 6.4: the capability of a goal, read from the record

A state-set goal under the policy of its one aim, with `gac`; a sequence goal leg by leg, under
Assumption T (Section 5.3).  The form of the replacement candidate, with numbers at blind spots,
is `capabilityRepl` (`Trial/Models/Inputs.lean`). -/

/-- the capability of a goal with the given meaning and aims: a reach goal under the policy of
its one aim; a sequence leg by leg (Assumption T) -/
noncomputable def HumanModel.capability [Semiring K] (H : HumanModel S F A X K)
    (G : EventGameForm S X K D) (w : Move S X → K) (π : Profile S K) (h : S.M)
    (cont : X → ℕ → K) : Meaning X → List A → X → K
  | .reach t, [a] => G.gac w (H.aimed G π h a) t fun x => cont x 0
  | .waypoints cells, as => G.seqCap w ((as.map (H.aimed G π h)).zip cells) cont
  | .reach _, _ => fun _ => 0

/-- the capability of a goal of a goal set with volume -/
noncomputable def HumanModel.cap [Semiring K] (H : HumanModel S (GoalSet Γ A X K) A X K)
    (G : EventGameForm S X K D) (w : Move S X → K) (π : Profile S K) (h : S.M)
    (cont : X → ℕ → K) (g : Γ) : X → K :=
  H.capability G w π h cont ((H.goals h).meaning g) ((H.goals h).aims g)

end SafeAgents
