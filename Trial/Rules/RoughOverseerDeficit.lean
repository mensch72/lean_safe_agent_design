import Trial.Rules.OverseerPlans

/-!
# The overseer deficit under one plan, and cell by cell

`HierProposal.unprevented` takes the best prevention capability separately for
each cell.  Consequently it lower-bounds the deficit of every single overseer
behaviour, but the cellwise maxima need not be attained by one common behaviour.
-/

namespace SafeAgents

open Hierarchy Constrained

variable {H A Ar B Γ Θ ι : Type} {St : ι → Type}

namespace HierProposal

variable (D : HierProposal H A Ar B Γ Θ ι St)

/-- The unprevented deficit under one fixed overseer behaviour, along one play.
Unlike `unprevented`, this uses the chances achieved by that same behaviour for
all cells, rather than the best chance for each cell separately. -/
noncomputable def planDeficit (κ : ℕ) (ε : ℝ) (ν : HierPeople ι St Ar B)
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St)
    (past : List (Sit ι St × Option (Ar × B × ℝ))) : ℝ :=
  Steerability.deficit κ (D.cells.map fun c => max ε (D.prevents ν c p s past))

variable {D}

/-- The overseer's deficit is at most the deficit under every fixed behaviour
that does not see the robot's present action.  This is an exact along-play
consequence of the cellwise upper bound `prevents_le`. -/
theorem unprevented_le_planDeficit (hN : D.hier.Ok) (hS : D.hier.Sound)
    (hO : D.OrdersOk) {κ : ℕ} {ε : ℝ} (hε : 0 < ε)
    {ν : HierPeople ι St Ar B} (hν : D.orderMoves.Within D.hier ν) (hu : Unseen ν)
    {p : Sit ι St → Ar → ℝ} (hp : D.hier.Laws p) (s : Sit ι St)
    (past : List (Sit ι St × Option (Ar × B × ℝ))) :
    D.unprevented κ ε p s ≤ D.planDeficit κ ε ν p s past := by
  unfold unprevented planDeficit Steerability.deficit
  rw [List.map_map, List.map_map]
  refine List.sum_le_sum fun c _ => ?_
  show (max ε (D.canPrevent c p s))⁻¹ ^ κ - 1 ≤
    (max ε (D.prevents ν c p s past))⁻¹ ^ κ - 1
  have h1 : 0 < max ε (D.prevents ν c p s past) :=
    hε.trans_le (le_max_left _ _)
  have h2 : max ε (D.prevents ν c p s past) ≤ max ε (D.canPrevent c p s) :=
    max_le_max le_rfl (prevents_le hN hS hO hν hu hp c s past)
  exact sub_le_sub_right (pow_le_pow_left₀ (inv_nonneg.2 (h1.trans_le h2).le)
    (inv_anti₀ h1 h2) κ) 1

/-- If one behaviour attains the best prevention chance for every listed cell
simultaneously, its plan deficit is exactly `unprevented`. -/
theorem unprevented_eq_planDeficit_of_prevents_eq {κ : ℕ} {ε : ℝ}
    {ν : HierPeople ι St Ar B} {p : Sit ι St → Ar → ℝ} (s : Sit ι St)
    (past : List (Sit ι St × Option (Ar × B × ℝ)))
    (h : ∀ c ∈ D.cells, D.prevents ν c p s past = D.canPrevent c p s) :
    D.unprevented κ ε p s = D.planDeficit κ ε ν p s past := by
  unfold planDeficit unprevented
  exact congrArg (Steerability.deficit κ)
    (List.map_congr_left fun c hc => congrArg (max ε) (h c hc).symm)

/-- **Cellwise optimality does not say that one plan attains the aggregate deficit.**
The first component says that `unprevented` is a lower bound for all deficits of
single unseen behaviours.  The second gives the exact equality criterion when one
behaviour attains every cellwise maximum.  The third says that each listed cell's
capability is separately the greatest prevention chance attained by such a
behaviour.  No common behaviour attaining all the cellwise maxima is asserted. -/
theorem unprevented_plan_characterization
    (hN : D.hier.Ok) (hS : D.hier.Sound) (hO : D.OrdersOk) (b₀ : B)
    {p : Sit ι St → Ar → ℝ} (hp : D.hier.Laws p) (κ : ℕ) {ε : ℝ} (hε : 0 < ε)
    (s : Sit ι St) (past : List (Sit ι St × Option (Ar × B × ℝ))) :
    (∀ ν : HierPeople ι St Ar B, D.orderMoves.Within D.hier ν → Unseen ν →
      D.unprevented κ ε p s ≤ D.planDeficit κ ε ν p s past) ∧
    (∀ ν : HierPeople ι St Ar B,
      (∀ c ∈ D.cells, D.prevents ν c p s past = D.canPrevent c p s) →
      D.unprevented κ ε p s = D.planDeficit κ ε ν p s past) ∧
    ∀ c ∈ D.cells, IsGreatest {v : ℝ | ∃ ν, D.orderMoves.Within D.hier ν ∧ Unseen ν ∧
      v = D.prevents ν c p s past} (D.canPrevent c p s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ν hν hu
    exact unprevented_le_planDeficit hN hS hO hε hν hu hp s past
  · intro ν h
    exact unprevented_eq_planDeficit_of_prevents_eq s past h
  · intro c _
    exact canPrevent_isGreatest hN hS hO b₀ hp c s past

end HierProposal

end SafeAgents
