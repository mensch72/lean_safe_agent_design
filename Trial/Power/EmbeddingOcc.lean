import SafeAgents.Power.EmbeddingPath
import SafeAgents.Power.Axioms.TForms

/-!
# Trial: Long-term power as a sum over time and as a sum over events differ only by a factor

Plan task 3.1 (Phase B), point (d): "under the time integral of decision 2 the theorem reads
'occupation form = κ · per-event form', with `κ = (1 − γ_r)/ω_r`".  Over ℝ this is proved in
`SafeAgents/Power/EmbeddingOcc.lean` with the time integral written out.  Here the time integral
is a finite sum over the events of a history, over any ordered field, with the discounted length
`(1 − E χ(w))/ω` of a wait `w` (`WaitLaw.length`) in place of the integral over the wait.

* `EventGameForm.occSum`: **the occupation sum along a history** (a definition for review).
* `RoundModel.occSum_onRound` (proved): along every history of an embedded model it is
  `κ ∑_u γ_r^u v(s_u)` over the start states of the events, with `γ_r = χ_r(1)` and
  `κ = (1 − χ_r(1))/ω_r`, if the terminal value is `κ v`.
* `RoundModel.occSum_onRound_expect` (proved): so its expectation over the paths is `κ` times the
  expectation of the paper's discounted sum over the trajectories.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- **The occupation sum of a value along a history**: the time integral of the discounted value
of the current event, written as a sum over the moves.  In a formula, for the moves `m₁, …, m_k`
from the state `s`, with `x_j` the start state of the event that `m_j` belongs to:
`∑_j (∏_{i<j} δ(m_i)) · len(m_j) · v(x_j) + (∏_{i≤k} δ(m_i)) · e(x_{k+1})`,
where `δ(m) = E χ(w)` is the discount of the wait of `m` (`WaitLaw.discount`) and
`len(m) = (1 − δ(m))/ω` its discounted length (`WaitLaw.length`), the integral of the discount
over the wait if `χ(t) = e^(−ω t)`; `e` is the value of the last start state, where no further move
is made.
Why this form: a wait of length `t` in an event with the value `v` contributes
`∫_0^t e^(−ω u) v du = v (1 − e^(−ω t))/ω`, so no real integral is needed and the sum is computable
over ℚ; the terminal value is a parameter, since the paper's last state has no duration.  Other
forms: the last state held for one unit of time (`e = len(1) v`, the choice of the theorems
below), or held for ever (`e = v/ω`).

* `S`, `X`, `K`: the signature, the states and the scalars (implicit)
* `[Field K]`: the arithmetic
* `G`: the event game form
* `ω`: the rate
* `χ`: the factor function `t ↦ e^(−ω t)`, given as a function
* `v`: the value of an event, read at its start state
* `e`: the value of the last start state

The result is a function of the start state of the current event and of the list of moves. -/
def EventGameForm.occSum {S : GameSig} {X K : Type} [Field K] (G : EventGameForm S X K) (ω : K)
    (χ : K → K) (v e : X → K) : X → List (Move S X) → K
  | s, [] => e s
  | s, m :: l => (G.hold m).length ω χ * v s + (G.hold m).discount ω χ *
      EventGameForm.occSum G ω χ v e (if G.wp m.e m.y = true then m.dst else s) l

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ K : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **Occupation form = κ · per-event form, along a history of an embedded model**, over any field:
the occupation sum with the terminal value `κ v` is `κ ∑_u γ^u v(s_u)` over the start states of
the events, with `γ = χ(1)` and `κ = (1 − χ(1))/ω`, the discounted length of one round.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the paper's states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `[Field K]`: the arithmetic
* `M`: the model of the Round domain
* `ω`: the robot's rate
* `χ`: the robot's factor function
* `v`: the value at a state of the image
* `hist`: the history
* `x`: its start state

The result is that equation. -/
theorem occSum_onRound [Field K] (M : RoundModel n St Ar Ah Γ K) (ω : K) (χ : K → K)
    (v : RoundState St Ar Ah → K) :
    ∀ (hist : List (Move M.toRoundForm.sig (RoundState St Ar Ah))) (x : RoundState St Ar Ah),
      M.toRoundForm.toGame.occSum ω χ v (fun y => (1 - χ 1) / ω * v y) x hist
        = (1 - χ 1) / ω * discSum (χ 1) ((M.toRoundForm.toGame.startSeq x hist).map v)
  | [], x => by
    simp [EventGameForm.occSum, EventGameForm.startSeq, discSum_singleton]
  | m :: l, x => by
    by_cases hw : M.toRoundForm.toGame.wp m.e m.y = true
    · have hh := M.toRoundForm.toGame_hold_waypoint m hw
      have h1 := occSum_onRound M ω χ v l m.dst
      simp only [EventGameForm.occSum, hw, ↓reduceIte, hh, WaitLaw.length,
        WaitLaw.discount_fixed, h1, EventGameForm.startSeq, List.filter_cons, List.map_cons,
        discSum_cons]
      ring
    · have hw' : M.toRoundForm.toGame.wp m.e m.y = false := by simpa using hw
      have hh := M.toRoundForm.toGame_hold_sub m hw'
      have h1 := occSum_onRound M ω χ v l x
      simp only [EventGameForm.occSum, hw', Bool.false_eq_true, ↓reduceIte, hh, WaitLaw.length,
        WaitLaw.discount_none, h1, EventGameForm.startSeq, List.filter_cons, sub_self, zero_div,
        zero_mul, zero_add, one_mul]

/-- **Occupation form = κ · per-event form, in expectation**, over any ordered field: the
expected occupation sum over the paths of the embedded model is `κ = (1 − χ(1))/ω` times the
expectation of the paper's discounted sum `∑_u γ^u v(s_u)`, `γ = χ(1)`, over its trajectories.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the paper's states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: the scalars, an
  ordered field
* `M`: the model of the Round domain (implicit)
* `hM`: the laws of the model
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `πh`: the humans' part of the profile, which the law of the paths does not read (implicit)
* `hh`: it consists of policies
* `ν`: the joint law of the humans' joint action at each state (implicit)
* `hν`: `ν` is a joint law
* `ω`: the robot's rate
* `χ`: the robot's factor function
* `v`: the value at a state of the image
* `s`: the state in which the first round begins

The result is that equation. -/
theorem occSum_onRound_expect [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    {M : RoundModel n St Ar Ah Γ K} (hM : M.WF) {πr : St → FinDist K Ar}
    (hπ : IsPolicy M.robotMenu πr) {πh : Fin n → St → FinDist K Ah}
    (hh : ∀ h, IsPolicy (M.humanMenu h) (πh h)) {ν : St → FinDist K (List Ah)}
    (hν : M.toRoundForm.IsJoint ν) (ω : K) (χ : K → K) (v : RoundState St Ar Ah → K) (s : St) :
    ((M.toRoundForm.toGame.pathLawFrom (M.toRoundForm.toGame.closeWith
        (fun i => decide (i = RoundMover.robot)) (M.toRoundForm.toProfile πr πh)
        (M.toRoundForm.toInfoPolicy ν)) (RoundState.round s)).expect fun hist =>
          M.toRoundForm.toGame.occSum ω χ v (fun y => (1 - χ 1) / ω * v y)
            (RoundState.round s) hist)
      = (1 - χ 1) / ω * (M.restLaw πr ν s).expect fun rest =>
          discSum (χ 1) ((s :: rest).map fun s' => v (RoundState.round s')) := by
  simp only [occSum_onRound]
  have h := embedded_path_expect hM hπ hh hν s
    fun l => (1 - χ 1) / ω * discSum (χ 1) (l.map v)
  rw [h, ← FinDist.expect_const_mul]
  simp only [List.map_map]
  rfl

end RoundModel

end SafeAgents
