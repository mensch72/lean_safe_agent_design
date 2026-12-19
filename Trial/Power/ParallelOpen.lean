import Trial.Power.Parallel

/-!
# Trial: the open statement of plan task 2.19 (b) (the parallel product)

The statement marked S in `notes/parallel-product.md`, Section 1.1: independence.  It may stay
`sorry`; nothing imports this file.  Its instance on the example ex1, for both orders at ties, is
checked by the kernel in `Parallel.lean` (`ParExample.ex1_split`).  The profiles are on the menu
(added on 19 December 2026): without it the statement is false (`ParallelCounter.lean`,
`ParSplitCounter.not_parSplitNoMenu`).

Route of a proof (not carried out): induction on the fuel over the states that satisfy
`ParInv`, with the law of the remaining component moves as a product of two laws, one per
component: its path law from its state where it has no pending draw, and the continuation of its
pending draw (policy, landing, then the path law) where it has one.  At a race the two draws (at
a start state) or the fresh draw and the pending one are bound in either order; binds of
independent laws commute in the denotation, which needs commutative scalars.  The guard cuts no
reachable state (`par_reach_ok`); `WaypointBeforeEnd` keeps a component from ending inside an
event, where the product would stop with the other component's draw pending.
-/

namespace SafeAgents

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type}

/-- **statement (`sorry`): independence of the parallel product** (ruling 47 (c)): from a start
state with equal times, under the goal-wise product of two profiles on the menu, the law of the
component moves of the product's histories is the product of the components' path laws, whatever
the order at ties. -/
theorem par_split [CommRing K] [LinearOrder K] [IsOrderedRing K] [NoWait D] [WaitWF D]
    [DecidableEq X₁] [DecidableEq X₂] {G₁ : EventGameForm S₁ X₁ K D}
    {G₂ : EventGameForm S₂ X₂ K D} {c₁ : TimeData S₁ X₁ K} {c₂ : TimeData S₂ X₂ K}
    {κ : S₂.M → S₁.M} {I : S₁.M → ParState S₁ S₂ X₁ X₂ → S₁.B × S₂.B} (fixed : K → D)
    (tie : S₁.E → X₁ → S₂.E → X₂ → Bool) (hI : ParInfoAgrees G₁ G₂ κ I)
    {fixed₁ fixed₂ : K → D} (h₁ : G₁.WF) (h₂ : G₂.WF)
    (ht₁ : G₁.TimeInState fixed₁ c₁.t) (ht₂ : G₂.TimeInState fixed₂ c₂.t)
    (hi₁ : G₁.InstantSubmoves) (hi₂ : G₂.InstantSubmoves)
    (hw₁ : G₁.WaypointBeforeEnd) (hw₂ : G₂.WaypointBeforeEnd)
    (he₁ : G₁.EventTimeAt c₁) (he₂ : G₂.EventTimeAt c₂)
    (hn₁ : G₁.EventNotEarly c₁) (hn₂ : G₂.EventNotEarly c₂) {x₁ : X₁} {x₂ : X₂}
    (h0 : c₁.t x₁ = c₂.t x₂) (π₁ : Profile S₁ K) (π₂ : Profile S₂ K) (hπ₁ : π₁.OnMenu)
    (hπ₂ : π₂.OnMenu) :
    (((G₁.par G₂ c₁ c₂ κ I fixed tie).pathLawFrom
        ((G₁.par G₂ c₁ c₂ κ I fixed tie).lift (Profile.par π₁ π₂)) ⟨x₁, x₂, .start⟩).map
        (parSplit κ)).toFinsupp
      = ((G₁.pathLawFrom (G₁.lift π₁) x₁).bind fun h₁ =>
          (G₂.pathLawFrom (G₂.lift π₂) x₂).map fun h₂ => (h₁, h₂)).toFinsupp := by
  sorry

end SafeAgents
