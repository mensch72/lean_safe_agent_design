import SafeAgents.Core.Fin

/-!
# The kernel of the waypoint chain

An event is a maximal run of moves that ends with a waypoint move. `EventGameForm.nextWaypointAt w σ
x` is the law of the landing state of the first waypoint move from `x` under the state policy `σ`,
every move weighted by `w`, written with the core's `EventGameForm.linValue`;
`EventGameForm.nextWaypointAt_eq` is its defining equation.

Moved from `Trial/Power/Waypoints.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with names,
statements, proofs and documentation comments unchanged. Specification: `notes/power-axiomatics.md`,
Section 6.2.
-/

namespace SafeAgents

namespace EventGameForm

variable {S : GameSig} {X K : Type} (G : EventGameForm S X K) [Semiring K]

/-- **The kernel of the waypoint chain**: the law of the landing state of the first waypoint move
from `x` under `σ`, every move weighted by `w`.  At a terminal state it is zero.
Mathematically `N(x, B) = ∑_h P_σ^w(h) [dst of the first waypoint move of h ∈ B]`, the sum over
the runs `h` from `x` that end with their first waypoint move, each run weighted by the product
of the probabilities and of the weights `w` of its moves.

* `S`: the signature of the game
* `X`: the states
* `K`: the scalars
* `G`: the event game form whose moves and waypoint flags are read
* `[Semiring K]`: the sums and products of weights
* `w`: the weight of each move (1 for the plain law; a discount factor otherwise)
* `σ`: the state policy that chooses the actions

The result is a kernel `X → Meas K X`: for each start state `x`, the finite measure of the
landing state of the first waypoint move. -/
noncomputable def nextWaypointAt (w : Move S X → K) (σ : StatePolicy S X K) : X → Meas K X :=
  G.linValue w σ (fun m => if G.wp m.e m.y then Meas.pure m.dst else 0)
    (fun m => if G.wp m.e m.y then 0 else 1) (fun _ => 0)

/-- **Defining equation of the kernel of the waypoint chain**: a waypoint move contributes the
point mass at its landing state; after any other move the kernel is read at the landing state.
Mathematically `N(x) = ∑_m P(m) (wp(m) ? δ_{dst m} : N(dst m))`, the sum over the moves `m` from
`x` with their weighted law.

* `S`, `X`, `K`: the signature, the states and the scalars
* `G`: the event game form
* `[Semiring K]`: the sums and products of weights
* `hG`: the rank law of `G` (every move lowers the rank), which makes the recursion well-founded
* `w`: the weight of each move
* `σ`: the state policy
* `hσ`: the hypothesis that `σ` charges only actions of the menu (`StatePolicy.OnMenu`)
* `x`: the start state

The result is the equality of `G.nextWaypointAt w σ x` with the expectation, under the weighted
law of one move from `x` (`moveLawAt`), of the point mass at the landing state for a waypoint move
and of the kernel at the landing state otherwise. -/
theorem nextWaypointAt_eq (hG : G.RankLaw) (w : Move S X → K) (σ : StatePolicy S X K)
    (hσ : σ.OnMenu G) (x : X) :
    G.nextWaypointAt w σ x
      = (G.moveLawAt w σ x).expect fun m =>
          if G.wp m.e m.y then Meas.pure m.dst else G.nextWaypointAt w σ m.dst := by
  unfold nextWaypointAt
  rw [G.linValue_eq hG w σ hσ]
  simp only [ite_self, zero_add]
  congr 1
  funext m
  split_ifs <;> simp

end EventGameForm

end SafeAgents
