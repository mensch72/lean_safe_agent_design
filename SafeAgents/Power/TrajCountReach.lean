import SafeAgents.Power.Metrics
import SafeAgents.Power.TrajCountRank

/-!
# The reach capability at the next waypoint, and uniqueness for a listed kernel

Lemmas for the tree case of the weighted trajectory count (plan, task 3.2 (b)); they name library
objects only.

* `EventGameForm.gacBelow_zero_eq_nextWaypointAt`, `EventGameForm.gac_zero_eq_nextWaypointAt`:
  with the boundary values 0, the capability of a reach goal from a state outside the goal is the
  expectation of the capability under the kernel to the next waypoint.  No hypothesis on the moves
  to terminal states is needed, because the boundary values are 0.
* `EventGameForm.gac_zero_rank_lt`: outside the goal, a capability other than 0 needs a state of
  the goal of lower rank.
* `linSolve_one_ofFn_unique`: a function that satisfies `U = 1 + K U` at the listed states is the
  solution there.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- **GAC below a state is read at the next waypoint, with the boundary values 0**:
`gacBelow(x) = E_{z ∼ nextWaypointAt(x)}[C(z)]`, with `C` the capability `gac` of the same goal.
At a terminal state both sides are 0.

* `S`: the signature of the game form
* `X`: the states
* `K`: the scalars
* `G`: the event game form
* `[Semiring K]`: the scalars form a semiring
* `hG`: the rank law of `G` (every move lowers the rank)
* `w`: the weight of each move
* `σ`: the state policy
* `hσ`: `σ` charges only menu actions
* `g`: the reach goal
* `x`: the start state

The result is that equation at `x`, for the continuation value 0 at every terminal state. -/
theorem EventGameForm.gacBelow_zero_eq_nextWaypointAt {S : GameSig} {X K : Type}
    (G : EventGameForm S X K) [Semiring K] (hG : G.RankLaw) (w : Move S X → K)
    (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (g : X → Bool) (x : X) :
    G.gacBelow w σ g (fun _ => 0) x
      = (G.nextWaypointAt w σ x).expect (G.gac w σ g fun _ => 0) := by
  obtain ⟨N, hN⟩ : ∃ N, G.rank x = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    rw [G.gacBelow_eq hG w σ hσ g _ x, G.nextWaypointAt_eq hG w σ hσ x]
    simp only [ite_self, zero_add]
    simp only [← FinDist.expect_toFinsupp]
    conv_rhs => rw [← Meas.bind_eq_expect, Meas.expect_bind]
    apply Meas.expect_congr
    intro m hm
    have hmove := G.moveLawAt_charges hσ (FinDist.charges_of_mem_support hm)
    have hlt := hG m hmove.2.1
    rw [hmove.1] at hlt
    have hih := ih (G.rank m.dst) (by rw [← hN]; exact hlt) m.dst rfl
    cases hwp : G.wp m.e m.y with
    | true => simp [hwp, EventGameForm.hit, EventGameForm.gac]
    | false => simpa [hwp, EventGameForm.hit] using hih

/-- **GAC outside the goal is read at the next waypoint, with the boundary values 0**:
`C(x) = E_{z ∼ nextWaypointAt(x)}[C(z)]` for a state `x` outside the goal.

* `S`: the signature of the game form
* `X`: the states
* `K`: the scalars
* `G`: the event game form
* `[Semiring K]`: the scalars form a semiring
* `hG`: the rank law of `G` (every move lowers the rank)
* `w`: the weight of each move
* `σ`: the state policy
* `hσ`: `σ` charges only menu actions
* `g`: the reach goal
* `x`: the start state (implicit)
* `hx`: `x` is outside the goal

The result is that equation at `x`, for the continuation value 0 at every terminal state. -/
theorem EventGameForm.gac_zero_eq_nextWaypointAt {S : GameSig} {X K : Type}
    (G : EventGameForm S X K) [Semiring K] (hG : G.RankLaw) (w : Move S X → K)
    (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (g : X → Bool) {x : X} (hx : g x = false) :
    G.gac w σ g (fun _ => 0) x
      = (G.nextWaypointAt w σ x).expect (G.gac w σ g fun _ => 0) := by
  rw [← G.gacBelow_zero_eq_nextWaypointAt hG w σ hσ g x]
  simp [EventGameForm.gac, hx]

/-- **Outside the goal, a capability other than 0 needs a goal state of lower rank**, with the
boundary values 0.

* `S`: the signature of the game form
* `X`: the states
* `K`: the scalars
* `G`: the event game form
* `[Semiring K]`: the scalars form a semiring
* `hG`: the rank law of `G` (every move lowers the rank)
* `w`: the weight of each move
* `σ`: the state policy
* `hσ`: `σ` charges only menu actions
* `g`: the reach goal
* `x`: the start state
* `hx`: `x` is outside the goal
* `hne`: the capability at `x` is not 0

The result is a state `y` of the goal with `G.rank y < G.rank x`. -/
theorem EventGameForm.gac_zero_rank_lt {S : GameSig} {X K : Type}
    (G : EventGameForm S X K) [Semiring K] (hG : G.RankLaw) (w : Move S X → K)
    (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (g : X → Bool) (x : X) (hx : g x = false)
    (hne : G.gac w σ g (fun _ => 0) x ≠ 0) : ∃ y, g y = true ∧ G.rank y < G.rank x := by
  obtain ⟨N, hN⟩ : ∃ N, G.rank x = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    rw [G.gac_zero_eq_nextWaypointAt hG w σ hσ g hx] at hne
    obtain ⟨z, -, hz⟩ : ∃ z ∈ (G.nextWaypointAt w σ x).support,
        G.nextWaypointAt w σ x z • G.gac w σ g (fun _ => 0) z ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero hne
    have hq : G.nextWaypointAt w σ x z ≠ 0 := fun h0 => hz (by simp [h0])
    have hgz : G.gac w σ g (fun _ => 0) z ≠ 0 := fun h0 => hz (by simp [h0])
    have hlt := G.nextWaypointAt_rank_lt hG w σ hσ x z hq
    cases hgz' : g z with
    | true => exact ⟨z, hgz', hlt⟩
    | false =>
      obtain ⟨y, hy, hylt⟩ := ih (G.rank z) (by rw [← hN]; exact hlt) z hgz' hgz rfl
      exact ⟨y, hy, hylt.trans hlt⟩

/-- **Uniqueness of `V = 1 + K V` at the listed states**: for the kernel listed over `L` with the
weights `k x a` that lowers the rank, a function `U` with `U(x) = 1 + ∑_{a ∈ L} k x a · U(a)` at
every state `x` of `L` is the solution at every state of `L`.

* `α`: the states
* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring
* `rank`: the rank of each state
* `k`: the kernel, `k x a` the weight of the step from `x` to `a`
* `L`: the list of the states that the kernel may charge
* `hk`: every step of nonzero weight to a state of `L` lowers the rank
* `U`: the function
* `hU`: `U` satisfies the equation at every state of `L`
* `x`: the state
* `hx`: `x` is a state of `L`

The result is `U x = linSolve rank (fun _ => 1) K x` for the kernel `K = x ↦ FinDist.ofFn L (k x)`.
-/
theorem linSolve_one_ofFn_unique {α K : Type} [Semiring K] (rank : α → ℕ) (k : α → α → K)
    (L : List α) (hk : ∀ x, ∀ a ∈ L, k x a ≠ 0 → rank a < rank x) (U : α → K)
    (hU : ∀ x ∈ L, U x = 1 + (L.map fun a => k x a * U a).sum) (x : α) (hx : x ∈ L) :
    U x = linSolve rank (fun _ => (1 : K)) (FinKernel.toKern fun x => FinDist.ofFn L (k x)) x := by
  obtain ⟨N, hN⟩ : ∃ N, rank x = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    rw [hU x hx, linSolve_one_ofFn_eq rank k L hk x]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
    by_cases hka : k x a = 0
    · rw [hka, zero_mul, zero_mul]
    · rw [ih (rank a) (by rw [← hN]; exact hk x a ha hka) a ha rfl]

end SafeAgents
