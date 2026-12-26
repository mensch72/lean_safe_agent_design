import SafeAgents.Power.LPBellman

/-!
# The positive sum of long-term power is the solution of the linear core (Round domain)

Task 3.2 of the plan asks for the Bellman equation of long-term power for `ρ = 1` "for the
positive sum of the linear core".  `SafeAgents/Power/LPBellman.lean` proves the equation for the
expected discounted sum `W(s) = E ∑_u γ^u c(s_u)` over the trajectories.  This file identifies
that sum with the linear core: with the kernel `k(s) = 1[s not terminal] γ • stepLaw(s)`, `W`
satisfies `W = c + k W` in the form of the core (`RoundModel.lpBellman_restLaw_meas`), the
kernel lowers the rank, and hence `W = linSolve M.rank c k`
(`RoundModel.lpBellman_eq_linSolve`), the unique solution of the system.  The laws of the core
(`linSolve_nonneg`, `linSolve_mono`, `linSolve_add`, `linSolve_smul`, `linSolve_mapK`) then
apply to the sum.

The note is `notes/phase-b-ip-lp.md`.
-/

namespace SafeAgents

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ K : Type} [CommSemiring K] [PartialOrder K] [IsOrderedRing K]
  [Nontrivial K] {M : RoundModel n St Ar Ah Γ K} {π : St → FinDist K Ar}
  {ν : St → FinDist K (List Ah)}

/-- **The Bellman equation of the positive sum, in the form of the linear core**:
`W(s) = c(s) + ∑_{s'} k(s)(s') W(s')` for the kernel `k(s) = γ • stepLaw(s)` at a state that is
not terminal and `k(s) = 0` at a terminal state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars of the model (implicit)
* `[CommSemiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered commutative semiring
* `[Nontrivial K]`: `0 ≠ 1` in `K`
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `ν`: the joint law of the humans' joint action at each state (implicit)
* `hM`: `M` satisfies the laws of the Round domain (`WF`)
* `hπ`: `π` is a policy on the robot's menus
* `hν`: `ν` is a joint law (`IsJoint`)
* `γ`: the discount factor
* `c`: the cost of each state
* `s`: the start state

The result is that equation, the sum over `s'` written as `Meas.expect`. -/
theorem lpBellman_restLaw_meas (hM : M.WF) (hπ : IsPolicy M.robotMenu π)
    (hν : M.toRoundForm.IsJoint ν) (γ : K) (c : St → K) (s : St) :
    ((M.restLaw π ν s).expect fun rest => discSum γ ((s :: rest).map c)) =
      c s + Meas.expect (if M.terminal s then 0 else γ • (M.stepLaw π ν s).toFinsupp)
        fun s' => (M.restLaw π ν s').expect fun rest => discSum γ ((s' :: rest).map c) := by
  rw [lpBellman_restLaw hM hπ hν γ c s]
  cases hs : M.terminal s
  · simp only [Bool.false_eq_true, ↓reduceIte, Meas.expect_smul, FinDist.expect_toFinsupp,
      smul_eq_mul]
  · simp

/-- **The positive sum is the solution of the linear core**: the expected discounted sum
`W(s) = E ∑_u γ^u c(s_u)` is `linSolve` for the rank of the model, the costs `c` and the kernel
`k(s) = 1[s not terminal] γ • stepLaw(s)`: the unique `V` with `V = c + k V`.

* `[CommSemiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`, `[Nontrivial K]`: `K` is a
  commutative semiring; `K` is ordered; sums and products in `K` respect the order; `K` has at least
  two elements
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `lpBellman_restLaw_meas` (implicit)
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `ν`: the joint law of the humans' joint action at each state (implicit)
* `hM`: `M` satisfies the laws of the Round domain (`WF`)
* `hπ`: `π` is a policy on the robot's menus
* `hν`: `ν` is a joint law (`IsJoint`)
* `γ`: the discount factor
* `c`: the cost of each state

The result is the equation of the two functions of the start state. -/
theorem lpBellman_eq_linSolve (hM : M.WF) (hπ : IsPolicy M.robotMenu π)
    (hν : M.toRoundForm.IsJoint ν) (γ : K) (c : St → K) :
    (fun s => (M.restLaw π ν s).expect fun rest => discSum γ ((s :: rest).map c)) =
      linSolve M.rank c
        fun s => if M.terminal s then 0 else γ • (M.stepLaw π ν s).toFinsupp := by
  refine linSolve_unique ?_ c _ fun s => lpBellman_restLaw_meas hM hπ hν γ c s
  intro s y hy
  cases hs : M.terminal s
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hy
    exact stepLaw_rank_lt hM hπ hν hs
      (FinDist.charges_of_mem_support (Finsupp.support_smul hy))
  · simp [hs] at hy

end RoundModel

end SafeAgents
