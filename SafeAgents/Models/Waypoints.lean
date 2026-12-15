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
from `x` under `σ`, every move weighted by `w`.  At a terminal state it is zero. -/
noncomputable def nextWaypointAt (w : Move S X → K) (σ : StatePolicy S X K) : X → Meas K X :=
  G.linValue w σ (fun m => if G.wp m.e m.y then Meas.pure m.dst else 0)
    (fun m => if G.wp m.e m.y then 0 else 1) (fun _ => 0)

/-- **Defining equation of the kernel of the waypoint chain**: a waypoint move contributes the
point mass at its landing state; after any other move the kernel is read at the landing state. -/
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
