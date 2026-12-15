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

/- `S`: the signature; `X`: the states; `K`: the scalars; `D`: the laws of waiting times; `Γ`:
the goal labels; `A`: the aim labels; `F`: the goal families of the record (each docstring
lists those it uses). -/
variable {S : GameSig} {X K D Γ A C F M : Type}

/-! ## Section 6.4: the capability of a goal, read from the record

A state-set goal under the policy of its one aim, with `gac`; a sequence goal leg by leg, under
Assumption T (Section 5.3).  The form of the replacement candidate, with numbers at blind spots,
is `capabilityRepl` (`Trial/Models/Inputs.lean`). -/

/-- the capability of a goal with the given meaning and aims: a reach goal under the policy of
its one aim; a sequence leg by leg (Assumption T).  In formulas: for a reach goal with target
set `t` and the one aim `a`, the goal-attainment capability `G.gac w σ_a t` (the weighted
probability of a first hit of `t`) under the closed policy `σ_a = H.aimed G π h a`, in which `h`
aims at `a`; for a waypoint-sequence goal with cells `C₁, …, C_k` and aims `a₁, …, a_k`,
`G.seqCap` with leg `j` under `σ_{a_j}` and cell `C_j`; a reach goal with other than one aim
gets 0.

* `S`: the signature of the model
* `X`: its states
* `K`: the scalars
* `D`: the type of the laws of waiting times of the form
* `F`: the type of the goal families of the record
* `A`: the aim labels
* `[Semiring K]`: the scalars form a semiring
* `H`: the modeller's record of the other players
* `G`: the event game form evaluated
* `w`: the weight of every move (the discounting, usually `G.weight δ`)
* `π`: the own policy, the profile of the modeller's own movers
* `h`: the human whose goal it is
* `cont`: the continuation values at terminal states: `cont x j` at the terminal state `x` when
  `j` cells have been passed (a reach goal reads `cont x 0`)

The result is the function that takes the goal's meaning (`Meaning X`), its list of aims and the
state `x`, and gives the capability at `x`. -/
noncomputable def HumanModel.capability [Semiring K] (H : HumanModel S F A X K)
    (G : EventGameForm S X K D) (w : Move S X → K) (π : Profile S K) (h : S.M)
    (cont : X → ℕ → K) : Meaning X → List A → X → K
  | .reach t, [a] => G.gac w (H.aimed G π h a) t fun x => cont x 0
  | .waypoints cells, as => G.seqCap w ((as.map (H.aimed G π h)).zip cells) cont
  | .reach _, _ => fun _ => 0

/-- the capability of a goal of a goal set with volume: `HumanModel.capability` at the meaning
`(H.goals h).meaning g` and the aims `(H.goals h).aims g` of the goal `g` of `h`'s goal set.

* `S`: the signature of the model
* `X`: its states
* `K`: the scalars
* `D`: the type of the laws of waiting times of the form
* `Γ`: the goal labels
* `A`: the aim labels
* `[Semiring K]`: the scalars form a semiring
* `H`: the record, whose goal families are goal sets with volume (`GoalSet Γ A X K`)
* `G`: the event game form evaluated
* `w`: the weight of every move (the discounting)
* `π`: the own policy, the profile of the modeller's own movers
* `h`: the human whose goal it is
* `cont`: the continuation values at terminal states, as in `HumanModel.capability`
* `g`: the goal label

The result is the capability of `h` for `g`, as a function of the state. -/
noncomputable def HumanModel.cap [Semiring K] (H : HumanModel S (GoalSet Γ A X K) A X K)
    (G : EventGameForm S X K D) (w : Move S X → K) (π : Profile S K) (h : S.M)
    (cont : X → ℕ → K) (g : Γ) : X → K :=
  H.capability G w π h cont ((H.goals h).meaning g) ((H.goals h).aims g)

end SafeAgents
