import SafeAgents.Core.Fin

/-!
# Trial: the kernel of the waypoint chain (plan task 2.1 (b))

The specification is Section 6.2 of `notes/power-axiomatics.md`.

An *event* is a maximal run of moves that ends with a waypoint move.  The core has the kernel of
single moves (`EventGameForm.stepAt`) but no named kernel of events.  This file adds it:
`EventGameForm.nextWaypointAt w σ x` is the law of the landing state of the first waypoint move
from `x` under the state policy `σ`, every move weighted by `w`.  For weights in `[0, 1]` it is a
measure on the states of total mass at most 1; with the weight 1 on every move it is the
undiscounted kernel.

It is a linear metric with values in the measures on the states (`EventGameForm.linValue`, whose
values may lie in any module): a waypoint move contributes the point mass at its landing state
and ends the recursion, and every other move passes the value of its landing state on.  No new
solver is needed.

Not here: a computable form for the table evaluator.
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
