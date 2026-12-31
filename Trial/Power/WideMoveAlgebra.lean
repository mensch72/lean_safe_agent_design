import Trial.Power.WideMoveStruct

/-!
# Algebraic interface for the stay-inclusive Move rule

This file writes `WideOpen.FollowsMove` in terms of the same families of numbers as
`WideOpen.Follows`, and unpacks `WideOpen.PickedMove` as maximization of the present power.
-/

namespace SafeAgents

open MeasureTheory

namespace WideOpen

variable {H A Ar J S Y : Type} [MeasurableSpace Y] (O : WideOpen H A Ar J S Y) [Fintype Ar]
variable [Fintype H] [Fintype A] {φ : S → Ar → ℝ}

open Classical in
/-- The mean value of one robot action, including the present stay. The present player counts
are read at `x`; the powerlessness count is read at the next state. -/
noncomputable def moveMeanAt (m : MetricPar) (p : Y → Y) (u : Option H × S → ℝ)
    (x : S) (b : Ar) : ℝ :=
  if x ∈ O.terminal then 1 else ∫ z, O.move b x z *
    (stayExp m.ωr (O.dur b x (p z)) * O.lowFor m (fun h => u (some h, x)) +
      expFactor m.ωr (O.dur b x (p z)) * u (none, O.next x (p z))) ∂O.vol x

/-- The stay-inclusive soft rule for a family of player and powerlessness counts. -/
noncomputable def moveRuleFor (m : MetricPar) (p : Y → Y) (u : Option H × S → ℝ)
    (x : S) (b : Ar) : ℝ :=
  softRule Finset.univ m.β (fun b => levelL m.η (O.moveMeanAt m p u x b)) b

/-- On the continuum, the stay-inclusive rule for the metric numbers is `widePiMove`. -/
theorem moveRuleFor_numbers (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ)
    {x : S} (hx : x ∉ O.terminal) :
    O.moveRuleFor m id (O.numbers m Vbar VLbar φ) x =
      (O.under φ).widePiMove m Vbar VLbar x := by
  unfold moveRuleFor moveMeanAt
  simp only [hx, ite_false]
  rfl

/-- `FollowsMove` is the fixed-point equation for `moveRuleFor` on the metric numbers. -/
theorem followsMove_iff_moveRuleFor (m : MetricPar)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    O.FollowsMove m Vbar VLbar φ ↔ IsBehaviour φ ∧
      ∀ x ∉ O.terminal, φ x = O.moveRuleFor m id (O.numbers m Vbar VLbar φ) x :=
  and_congr_right fun _ => forall₂_congr fun x hx => by
    rw [moveRuleFor_numbers O m Vbar VLbar hx, funext_iff]

/-- The picked criterion is the aggregate present power computed from the player counts. -/
theorem movePower_eq_levelP_numbers (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ)
    (x : S) :
    O.movePower m Vbar φ x = levelP m.ξ O.humans fun h =>
      levelI m.ζ (O.numbers m Vbar VLbar φ (some h, x)) := by
  rfl

open Classical in
/-- A picked Move behaviour follows the rule and maximizes present power among all one-state
changes that still solve the step rule. -/
theorem pickedMove_iff_max_movePower [Nonempty Ar] (m : MetricPar)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    O.PickedMove m Vbar VLbar φ ↔ O.FollowsMove m Vbar VLbar φ ∧
      ∀ x ∉ O.terminal, ∀ q : Ar → ℝ,
        (O.moveStepRule m Vbar VLbar).SolvesAt (Function.update φ x q) x →
        O.movePower m Vbar (Function.update φ x q) x ≤ O.movePower m Vbar φ x := by
  classical
  constructor
  · rintro ⟨hφ, hfollows, hbest⟩
    refine ⟨(O.followsMove_iff_stepRule m Vbar VLbar).2 ⟨hφ, hfollows⟩, ?_⟩
    intro x hx q hq
    have h := hbest x hx q hq
    simp only [List.map_cons, List.map_nil, Constrained.AtLeast, Function.update_eq_self,
      and_true] at h
    rcases h with hlt | heq
    · exact hlt.le
    · exact heq.le
  · rintro ⟨hmove, hmax⟩
    have hfollows := (O.followsMove_iff_stepRule m Vbar VLbar).1 hmove
    refine ⟨hfollows.1, hfollows.2, ?_⟩
    intro x hx q hq
    have h := hmax x hx q hq
    simp only [List.map_cons, List.map_nil, Constrained.AtLeast, Function.update_eq_self,
      and_true]
    rcases h.lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr heq

omit [Fintype A] in
/-- The stay-inclusive mean depends only on the present player counts and lower-rank numbers. -/
theorem moveMeanAt_congr {dens : (Ar → ℝ) → H → S → Y → ℝ} {p : Y → Y}
    {u u' : Option H × S → ℝ} {x : S} (hd : O.Lowers dens p) (m : MetricPar)
    (hu : ∀ y : Option H × S, O.rank y.2 < O.rank x → u y = u' y)
    (hv : ∀ h, u (some h, x) = u' (some h, x)) (b : Ar) :
    O.moveMeanAt m p u x b = O.moveMeanAt m p u' x b := by
  unfold moveMeanAt
  split_ifs with hx
  · rfl
  · rw [funext hv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    show O.move b x z * (_ + _ * u (none, O.next x (p z))) =
      O.move b x z * (_ + _ * u' (none, O.next x (p z)))
    rcases lt_or_ge (O.rank (O.next x (p z))) (O.rank x) with hz | hz
    · rw [hu (none, O.next x (p z)) hz]
    · rw [hd.move_zero b x hx z hz, zero_mul, zero_mul]

omit [Fintype A] in
/-- The stay-inclusive soft rule depends only on the present player counts and lower-rank numbers. -/
theorem moveRuleFor_congr {dens : (Ar → ℝ) → H → S → Y → ℝ} {p : Y → Y}
    {u u' : Option H × S → ℝ} {x : S} (hd : O.Lowers dens p) (m : MetricPar)
    (hu : ∀ y : Option H × S, O.rank y.2 < O.rank x → u y = u' y)
    (hv : ∀ h, u (some h, x) = u' (some h, x)) :
    O.moveRuleFor m p u x = O.moveRuleFor m p u' x := by
  unfold moveRuleFor
  exact congrArg (fun Q => softRule Finset.univ m.β Q) (funext fun b => by
    rw [moveMeanAt_congr O hd m hu hv b])

/-- The stay-inclusive mean on the metric numbers is `WideModel.withStay`. -/
theorem moveMeanAt_numbers (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ)
    {x : S} (hx : x ∉ O.terminal) (b : Ar) :
    O.moveMeanAt m id (O.numbers m Vbar VLbar φ) x b =
      (O.under φ).withStay m ((O.under φ).wideLow m Vbar x)
        ((O.under φ).wideVL m Vbar VLbar) b x := by
  unfold moveMeanAt WideModel.withStay
  simp only [hx, ite_false]
  rfl

/-- The stay-inclusive action value is the level of `moveMeanAt` on the metric numbers. -/
theorem wideQMove_eq_levelL_moveMeanAt_numbers (m : MetricPar)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) {x : S} (hx : x ∉ O.terminal) (b : Ar) :
    (O.under φ).wideQMove m Vbar VLbar x b =
      levelL m.η (O.moveMeanAt m id (O.numbers m Vbar VLbar φ) x b) := by
  rw [moveMeanAt_numbers O m Vbar VLbar hx b]
  rfl

section Grid

variable [MeasurableSingletonClass Y] {r : SimpleFunc Y Y}

/-- On a rank-keeping grid, the stay-inclusive rule for the grid numbers is `metricPiMove`. -/
theorem moveRuleFor_numbersOn (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ)
    (hO : O.Fits) (hr : O.Keeps r) (hφ : IsBehaviour φ) {x : S} (hx : x ∉ O.terminal) :
    O.moveRuleFor m r (O.numbersOn m r Vbar VLbar φ) x =
      ((O.under φ).gridHier r).metricPiMove m (WideModel.gridBar Vbar)
        (WideModel.gridBarL VLbar) (WideModel.gridAt x) := by
  unfold moveRuleFor moveMeanAt
  simp only [hx, ite_false]
  refine funext fun b => congrArg (softRule Finset.univ m.β · b) (funext fun b' => ?_)
  exact congrArg (levelL m.η)
    (WideModel.gridAct_eq (hO φ hφ) m hr Vbar VLbar b' x).symm

/-- `FollowsOnMove` is the fixed-point equation for `moveRuleFor` on the grid numbers. -/
theorem followsOnMove_iff_moveRuleFor (m : MetricPar)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) (hO : O.Fits) (hr : O.Keeps r) :
    O.FollowsOnMove m r Vbar VLbar φ ↔ IsBehaviour φ ∧
      ∀ x ∉ O.terminal, φ x = O.moveRuleFor m r (O.numbersOn m r Vbar VLbar φ) x :=
  and_congr_right fun hφ => forall₂_congr fun x hx => by
    rw [moveRuleFor_numbersOn O m Vbar VLbar hO hr hφ hx, funext_iff]

omit [MeasurableSingletonClass Y] in
/-- The grid picked criterion is aggregate present power computed from the grid player counts. -/
theorem gridMovePower_eq_levelP_numbersOn (m : MetricPar) (Vbar : H → S → ℝ)
    (VLbar : S → ℝ) (x : S) :
    O.gridMovePower m r Vbar φ x = levelP m.ξ O.humans fun h =>
      levelI m.ζ (O.numbersOn m r Vbar VLbar φ (some h, x)) := by
  rfl

open Classical in
/-- A picked grid Move behaviour follows the grid rule and maximizes present grid power among
all one-state changes that still solve the grid step rule. -/
theorem pickedOnMove_iff_max_gridMovePower [Nonempty Ar] (m : MetricPar)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    O.PickedOnMove m r Vbar VLbar φ ↔ O.FollowsOnMove m r Vbar VLbar φ ∧
      ∀ x ∉ O.terminal, ∀ q : Ar → ℝ,
        (O.gridMoveStepRule m r Vbar VLbar).SolvesAt (Function.update φ x q) x →
        O.gridMovePower m r Vbar (Function.update φ x q) x ≤
          O.gridMovePower m r Vbar φ x := by
  classical
  constructor
  · rintro ⟨hφ, hfollows, hbest⟩
    refine ⟨(O.followsOnMove_iff_stepRule m r Vbar VLbar).2 ⟨hφ, hfollows⟩, ?_⟩
    intro x hx q hq
    have h := hbest x hx q hq
    simp only [List.map_cons, List.map_nil, Constrained.AtLeast, Function.update_eq_self,
      and_true] at h
    rcases h with hlt | heq
    · exact hlt.le
    · exact heq.le
  · rintro ⟨hmove, hmax⟩
    have hfollows := (O.followsOnMove_iff_stepRule m r Vbar VLbar).1 hmove
    refine ⟨hfollows.1, hfollows.2, ?_⟩
    intro x hx q hq
    have h := hmax x hx q hq
    simp only [List.map_cons, List.map_nil, Constrained.AtLeast, Function.update_eq_self,
      and_true]
    rcases h.lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr heq

end Grid

end WideOpen

end SafeAgents
