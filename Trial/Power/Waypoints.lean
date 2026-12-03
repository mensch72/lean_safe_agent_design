import SafeAgents.Core.Fin

/-!
# Trial: the kernel of the waypoint chain (plan task 2.1 (b))

The specification is Section 6.2 of `notes/power-axiomatics.md`.

An *event* is a maximal run of moves that ends with a waypoint move.  The core has the kernel of
single moves (`EventGameForm.stepAt`) but no named kernel of events.  This file adds it:
`EventGameForm.nextWaypointAt ω π x` is the law of the landing state of the first waypoint move
from `x` under the profile `π`, discounted at the rate `ω`.  It is a measure on the states, of
total mass at most 1.

It is a linear metric with values in the measures on the states (`EventGameForm.linValue`, whose
values may lie in any module): a waypoint move contributes the point mass at its landing state
and ends the recursion, and every other move passes the value of its landing state on.  No new
solver is needed.

Not here: the undiscounted kernel (the core's linear metrics are discounted at a rate; a game
form need not have a rate with discount weight 1), and a computable form for the table
evaluator.
-/

namespace SafeAgents

namespace EventGameForm

variable {S : GameSig} {X Rate K : Type} (G : EventGameForm S X Rate K) [Semiring K]

/-- **The kernel of the waypoint chain**: the law of the landing state of the first waypoint move
from `x` under `π`, discounted at the rate `ω`.  At a terminal state it is zero. -/
noncomputable def nextWaypointAt (ω : Rate) (π : Profile S K) : X → Meas K X :=
  G.linValue ω π (fun m => if G.wp m.e m.y then Meas.pure m.dst else 0)
    (fun m => if G.wp m.e m.y then 0 else 1) (fun _ => 0)

/-- **Defining equation of the kernel of the waypoint chain**: a waypoint move contributes the
point mass at its landing state; after any other move the kernel is read at the landing state. -/
theorem nextWaypointAt_eq (hG : G.RankLaw) (ω : Rate) (π : Profile S K) (hπ : π.OnMenu) (x : X) :
    G.nextWaypointAt ω π x
      = (G.moveLawAt ω π x).expect fun m =>
          if G.wp m.e m.y then Meas.pure m.dst else G.nextWaypointAt ω π m.dst := by
  unfold nextWaypointAt
  rw [G.linValue_eq hG ω π hπ]
  simp only [ite_self, zero_add]
  congr 1
  funext m
  split_ifs <;> simp

end EventGameForm

end SafeAgents
