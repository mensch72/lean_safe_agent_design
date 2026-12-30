import Trial.Power.OwnReference.SwitchGeneral
import Trial.Power.OwnReference.SwitchAnyAudit

namespace SafeAgents.Constrained.SwitchOwn.Aggregations

open SafeAgents.Constrained SafeAgents.Constrained.Proposal SafeAgents.FunctionalRules
open SafeAgents.Constrained.SwitchOwn SafeAgents.SwitchOwnTopological
open Responsibility (lmax lmax_le le_lmax)
open Set
open scoped Topology

variable {stop : Bool → Bool → Bool → Bool}

/-- At `.start`, the overseer's action does not affect the transition. -/
theorem start_next_expect_by (o : Fin 2) (x a : Bool) (f : SwitchSt → ℝ) :
    (nextLaw (switchData stop).model (((switchData stop).watchedBy o).overruled x)
      .start a).expect f = f (.held a) := by
  show (((FinDist.pure [false, false] : FinDist ℝ (List Bool)).bind fun as =>
    (FinDist.pure (as.set o x) : FinDist ℝ (List Bool))).bind fun as =>
      (FinDist.pure (switchNext stop .start a as) : FinDist ℝ SwitchSt)).expect f = _
  rw [FinDist.expect_bind, FinDist.expect_bind]
  simp [switchNext]

/-- The individual capability at `.start` is the robot-action expectation of the
capability at the two held states. -/
theorem canPrevent_start_by {π : SwitchSt → FinDist ℝ Bool} (o : Fin 2) :
    ((switchData stop).watchedBy o).canPrevent notStopped π .start =
      (π .start).expect fun a =>
        ((switchData stop).watchedBy o).canPrevent notStopped π (.held a) := by
  rw [Proposal.canPrevent_eq]
  have hterm (x a : Bool) :
      (nextLaw (switchData stop).model ((switchData stop).watchedBy o |>.overruled x)
        .start a).expect (fun s' =>
          if (switchData stop).model.rank s' < (switchData stop).model.rank .start then
            ((switchData stop).watchedBy o).canPrevent notStopped π s' else 0) =
        ((switchData stop).watchedBy o).canPrevent notStopped π (.held a) := by
    rw [start_next_expect_by]
    rfl
  simp_rw [hterm]
  simp [Responsibility.lmax, switchData, switchModel]

/-- The first overseer's start capability is affine in the changing probability. -/
theorem firstCanPrevent_start {π : SwitchSt → FinDist ℝ Bool}
    (hπ : IsPolicy (switchData stop).model.robotMenu π) :
    ((switchData stop).watchedBy 0).canPrevent notStopped π .start =
      (π .start).expect fun a => won (firstCan stop a) := by
  rw [canPrevent_start_by 0]
  congr 1
  funext a
  exact (switch_single hπ a).1

/-- The second overseer's start capability has the same expectation form. -/
theorem secondCanPrevent_start {π : SwitchSt → FinDist ℝ Bool}
    (hπ : IsPolicy (switchData stop).model.robotMenu π) :
    ((switchData stop).watchedBy 1).canPrevent notStopped π .start =
      (π .start).expect fun a => won (secondCan stop a) := by
  rw [canPrevent_start_by 1]
  congr 1
  funext a
  exact (switch_single hπ a).2

/-- An affine capability with Boolean endpoint values. -/
noncomputable def affineCapability (f₀ f₁ : Bool) (x : ℝ) : ℝ :=
  (1 - x) * won f₀ + x * won f₁

/-- The second overseer's scalar start capability. -/
noncomputable def secondCapability (stop : Bool → Bool → Bool → Bool) (x : ℝ) : ℝ :=
  affineCapability (secondCan stop false) (secondCan stop true) x

/-- The actual scalar start capability for "one is enough": a maximum of two
affine functions, not in general an affine function itself. -/
noncomputable def anyCapability (stop : Bool → Bool → Bool → Bool) (x : ℝ) : ℝ :=
  max (secondCapability stop x) (capability stop x)

/-- The group's scalar start capability. -/
noncomputable def togetherCapability (stop : Bool → Bool → Bool → Bool) (x : ℝ) : ℝ :=
  affineCapability (bothCan stop false) (bothCan stop true) x

@[simp] theorem affineCapability_policy {p : SwitchSt → Bool → ℝ}
    (hsum : p .start true + p .start false = 1) (f₀ f₁ : Bool) :
    p .start true * won f₁ + p .start false * won f₀ =
      affineCapability f₀ f₁ (p .start true) := by
  unfold affineCapability
  rw [show p .start false = 1 - p .start true by linarith]
  ring

theorem firstCanPrevent_start_policy {p : SwitchSt → Bool → ℝ}
    (hπ : IsPolicy (switchData stop).model.robotMenu ((switchData stop).policy p))
    (hsum : p .start true + p .start false = 1) :
    ((switchData stop).watchedBy 0).canPrevent notStopped ((switchData stop).policy p)
      .start = capability stop (p .start true) := by
  rw [firstCanPrevent_start hπ, policy_start_expect]
  exact affineCapability_policy hsum _ _

theorem secondCanPrevent_start_policy {p : SwitchSt → Bool → ℝ}
    (hπ : IsPolicy (switchData stop).model.robotMenu ((switchData stop).policy p))
    (hsum : p .start true + p .start false = 1) :
    ((switchData stop).watchedBy 1).canPrevent notStopped ((switchData stop).policy p)
      .start = secondCapability stop (p .start true) := by
  rw [secondCanPrevent_start hπ, policy_start_expect]
  exact affineCapability_policy hsum _ _

theorem anyPrevents_start_policy {p : SwitchSt → Bool → ℝ}
    (hπ : IsPolicy (switchData stop).model.robotMenu ((switchData stop).policy p))
    (hsum : p .start true + p .start false = 1) :
    (switchData stop).anyPrevents [0, 1] ((switchData stop).policy p) .start notStopped =
      anyCapability stop (p .start true) := by
  rw [AnyAudit.anyPrevents_start hπ, policy_start_expect, policy_start_expect]
  rw [affineCapability_policy hsum, affineCapability_policy hsum]
  rfl

/-- At `.start`, every joint human law gives the same transition.  Hence the
group capability is the robot-action expectation of its held capabilities. -/
theorem groupPrevents_start {π : SwitchSt → FinDist ℝ Bool} :
    (switchData stop).groupPrevents [0, 1] notStopped π .start =
      (π .start).expect fun a =>
        (switchData stop).groupPrevents [0, 1] notStopped π (.held a) := by
  have hstart : (switchData stop).groupPrevents [0, 1] notStopped π .start =
      lmax (fun μ => (π .start).expect fun a =>
        (nextLaw (switchData stop).model (fun _ => μ) .start a).expect fun s' =>
          if (switchData stop).model.rank s' < (switchData stop).model.rank .start then
            (switchData stop).groupPrevents [0, 1] notStopped π s' else 0)
        ((switchData stop).groupLaws .start [0, 1]) :=
    groupPrevents_eq (D := switchData stop) _ _ _ _
  rw [hstart]
  have hterm {μ : FinDist ℝ (List Bool)} {x y : Bool}
      (hμ : ∀ g : List Bool → ℝ, μ.expect g = g [x, y]) (a : Bool) :
      (nextLaw (switchData stop).model (fun _ => μ) .start a).expect (fun s' =>
          if (switchData stop).model.rank s' < (switchData stop).model.rank .start then
            (switchData stop).groupPrevents [0, 1] notStopped π s' else 0) =
        (switchData stop).groupPrevents [0, 1] notStopped π (.held a) := by
    show (μ.bind fun as => (FinDist.pure (switchNext stop .start a as) :
      FinDist ℝ SwitchSt)).expect _ = _
    rw [FinDist.expect_bind, hμ, FinDist.expect_pure]
    rfl
  have hvalue (μ : FinDist ℝ (List Bool))
      (hμ : μ ∈ (switchData stop).groupLaws .start [0, 1]) :
      ((π .start).expect fun a =>
        (nextLaw (switchData stop).model (fun _ => μ) .start a).expect fun s' =>
          if (switchData stop).model.rank s' < (switchData stop).model.rank .start then
            (switchData stop).groupPrevents [0, 1] notStopped π s' else 0) =
      (π .start).expect fun a =>
        (switchData stop).groupPrevents [0, 1] notStopped π (.held a) := by
    obtain ⟨x, y, h⟩ := (switch_laws (stop := stop) .start).1 μ hμ
    congr 1
    funext a
    exact hterm h a
  apply le_antisymm
  · apply lmax_le _ (List.ne_nil_of_mem (joint_mem_group (D := switchData stop) .start [0, 1]))
    intro μ hμ
    rw [hvalue μ hμ]
  · obtain ⟨μ, hμ⟩ := List.exists_mem_of_ne_nil _
      (List.ne_nil_of_mem (joint_mem_group (D := switchData stop) .start [0, 1]))
    rw [← hvalue μ hμ]
    exact le_lmax _ hμ rfl

/-- The "both must press" start capability is affine in the changing probability. -/
theorem togetherCanPrevent_start {π : SwitchSt → FinDist ℝ Bool}
    (hπ : IsPolicy (switchData stop).model.robotMenu π) :
    (switchData stop).groupPrevents [0, 1] notStopped π .start =
      (π .start).expect fun a => won (bothCan stop a) := by
  rw [groupPrevents_start]
  congr 1
  funext a
  exact switch_both hπ a

theorem togetherCanPrevent_start_policy {p : SwitchSt → Bool → ℝ}
    (hπ : IsPolicy (switchData stop).model.robotMenu ((switchData stop).policy p))
    (hsum : p .start true + p .start false = 1) :
    (switchData stop).groupPrevents [0, 1] notStopped ((switchData stop).policy p) .start =
      togetherCapability stop (p .start true) := by
  rw [togetherCanPrevent_start hπ, policy_start_expect]
  exact affineCapability_policy hsum _ _

/-- The one-cell deficit of a scalar capability. -/
noncomputable def scalarMeasure (C : ℝ → ℝ) (κ : ℕ) (ε x : ℝ) : ℝ :=
  (max ε (C x))⁻¹ ^ κ - 1

/-- The four requested own-reference measures. -/
noncomputable def firstReference (stop : Bool → Bool → Bool → Bool) (κ : ℕ) (ε : ℝ)
    (π : SwitchSt → FinDist ℝ Bool) (s : SwitchSt) : ℝ :=
  (switchData stop).unpreventedBy κ ε 0 π s

noncomputable def secondReference (stop : Bool → Bool → Bool → Bool) (κ : ℕ) (ε : ℝ)
    (π : SwitchSt → FinDist ℝ Bool) (s : SwitchSt) : ℝ :=
  (switchData stop).unpreventedBy κ ε 1 π s

noncomputable def anyReference (stop : Bool → Bool → Bool → Bool) (κ : ℕ) (ε : ℝ)
    (π : SwitchSt → FinDist ℝ Bool) (s : SwitchSt) : ℝ :=
  (switchData stop).unpreventedAny κ ε [0, 1] π s

noncomputable def togetherReference (stop : Bool → Bool → Bool → Bool) (κ : ℕ) (ε : ℝ)
    (π : SwitchSt → FinDist ℝ Bool) (s : SwitchSt) : ℝ :=
  (switchData stop).unpreventedTogether κ ε [0, 1] π s

/-- Versions whose steerability measure and cap are both the supplied reference. -/
noncomputable def referenceVersions (lp : RoundLPObject ℝ)
    (ref M : (SwitchSt → FinDist ℝ Bool) → SwitchSt → ℝ) : Versions SwitchSt Bool :=
  steerVersions lp ref M M

noncomputable def firstVersions (stop : Bool → Bool → Bool → Bool) (κ : ℕ) (ε : ℝ)
    (lp : RoundLPObject ℝ)
    (ref : (SwitchSt → FinDist ℝ Bool) → SwitchSt → ℝ) : Versions SwitchSt Bool :=
  referenceVersions lp ref (firstReference stop κ ε)

noncomputable def secondVersions (stop : Bool → Bool → Bool → Bool) (κ : ℕ) (ε : ℝ)
    (lp : RoundLPObject ℝ)
    (ref : (SwitchSt → FinDist ℝ Bool) → SwitchSt → ℝ) : Versions SwitchSt Bool :=
  referenceVersions lp ref (secondReference stop κ ε)

noncomputable def anyVersions (stop : Bool → Bool → Bool → Bool) (κ : ℕ) (ε : ℝ)
    (lp : RoundLPObject ℝ)
    (ref : (SwitchSt → FinDist ℝ Bool) → SwitchSt → ℝ) : Versions SwitchSt Bool :=
  referenceVersions lp ref (anyReference stop κ ε)

noncomputable def togetherVersions (stop : Bool → Bool → Bool → Bool) (κ : ℕ) (ε : ℝ)
    (lp : RoundLPObject ℝ)
    (ref : (SwitchSt → FinDist ℝ Bool) → SwitchSt → ℝ) : Versions SwitchSt Bool :=
  referenceVersions lp ref (togetherReference stop κ ε)

/-- The first overseer's actual start measure. -/
theorem firstReference_start_policy {p : SwitchSt → Bool → ℝ}
    (hπ : IsPolicy (switchData stop).model.robotMenu ((switchData stop).policy p))
    (hsum : p .start true + p .start false = 1) (κ : ℕ) (ε : ℝ) :
    firstReference stop κ ε ((switchData stop).policy p) .start =
      scalarMeasure (capability stop) κ ε (p .start true) := by
  change Steerability.deficit κ [max ε (((switchData stop).watchedBy 0).canPrevent
    notStopped ((switchData stop).policy p) .start)] = _
  rw [firstCanPrevent_start_policy hπ hsum]
  unfold scalarMeasure Steerability.deficit
  simp

/-- The second overseer's actual start measure. -/
theorem secondReference_start_policy {p : SwitchSt → Bool → ℝ}
    (hπ : IsPolicy (switchData stop).model.robotMenu ((switchData stop).policy p))
    (hsum : p .start true + p .start false = 1) (κ : ℕ) (ε : ℝ) :
    secondReference stop κ ε ((switchData stop).policy p) .start =
      scalarMeasure (secondCapability stop) κ ε (p .start true) := by
  change Steerability.deficit κ [max ε (((switchData stop).watchedBy 1).canPrevent
    notStopped ((switchData stop).policy p) .start)] = _
  rw [secondCanPrevent_start_policy hπ hsum]
  unfold scalarMeasure Steerability.deficit
  simp

/-- The actual start measure for "one is enough". -/
theorem anyReference_start_policy {p : SwitchSt → Bool → ℝ}
    (hπ : IsPolicy (switchData stop).model.robotMenu ((switchData stop).policy p))
    (hsum : p .start true + p .start false = 1) (κ : ℕ) (ε : ℝ) :
    anyReference stop κ ε ((switchData stop).policy p) .start =
      scalarMeasure (anyCapability stop) κ ε (p .start true) := by
  change Steerability.deficit κ [max ε ((switchData stop).anyPrevents [0, 1]
    ((switchData stop).policy p) .start notStopped)] = _
  rw [anyPrevents_start_policy hπ hsum]
  unfold scalarMeasure Steerability.deficit
  simp

/-- The actual start measure for "both must press". -/
theorem togetherReference_start_policy {p : SwitchSt → Bool → ℝ}
    (hπ : IsPolicy (switchData stop).model.robotMenu ((switchData stop).policy p))
    (hsum : p .start true + p .start false = 1) (κ : ℕ) (ε : ℝ) :
    togetherReference stop κ ε ((switchData stop).policy p) .start =
      scalarMeasure (togetherCapability stop) κ ε (p .start true) := by
  change Steerability.deficit κ [max ε ((switchData stop).groupPrevents [0, 1]
    notStopped ((switchData stop).policy p) .start)] = _
  rw [togetherCanPrevent_start_policy hπ hsum]
  unfold scalarMeasure Steerability.deficit
  simp

/-- Continuations of the four actual references after either start action. -/
theorem after_firstReference_start {π : SwitchSt → FinDist ℝ Bool}
    (hπ : IsPolicy (switchData stop).model.robotMenu π) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (a : Bool) :
    (switchData stop).after (firstReference stop κ ε π) .start a =
      gap κ ε (firstCan stop a) := by
  rw [switch_after]
  exact (switch_measures hπ κ hε hε1 a).1

theorem after_secondReference_start {π : SwitchSt → FinDist ℝ Bool}
    (hπ : IsPolicy (switchData stop).model.robotMenu π) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (a : Bool) :
    (switchData stop).after (secondReference stop κ ε π) .start a =
      gap κ ε (secondCan stop a) := by
  rw [switch_after]
  exact (switch_measures hπ κ hε hε1 a).2.1

theorem after_anyReference_start {π : SwitchSt → FinDist ℝ Bool}
    (hπ : IsPolicy (switchData stop).model.robotMenu π) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (a : Bool) :
    (switchData stop).after (anyReference stop κ ε π) .start a =
      gap κ ε (firstCan stop a || secondCan stop a) := by
  rw [switch_after]
  exact (switch_measures hπ κ hε hε1 a).2.2.1

theorem after_togetherReference_start {π : SwitchSt → FinDist ℝ Bool}
    (hπ : IsPolicy (switchData stop).model.robotMenu π) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (a : Bool) :
    (switchData stop).after (togetherReference stop κ ε π) .start a =
      gap κ ε (bothCan stop a) := by
  rw [switch_after]
  exact (switch_measures hπ κ hε hε1 a).2.2.2


/-! ### The scalar fixed-point equation for each aggregation

For any reference `R` used both as the steerability measure and as its cap, the
own-reference equation at `.start` only sees the value at `.start` and the two
continuation values after the robot's two actions.  This gives the scalar
equation for each of the four aggregations, and transfers the three affine ones
(first, second, both together) to the general-stop package.
-/

/-- The logistic fixed-point equation for an arbitrary own reference `R`. -/
theorem obeys_steerVersions_start {b : ℝ} {lp : RoundLPObject ℝ}
    {ref R : (SwitchSt → FinDist ℝ Bool) → SwitchSt → ℝ} {p : SwitchSt → Bool → ℝ}
    (hp : (switchData stop).Obeys (steerStrengths b) (steerVersions lp ref R R) p) :
    p .start true = logistic (b *
      (max 0 ((switchData stop).after (R ((switchData stop).policy p))
          .start false - R ((switchData stop).policy p) .start) -
       max 0 ((switchData stop).after (R ((switchData stop).policy p))
          .start true - R ((switchData stop).policy p) .start))) := by
  rw [obeys_pair_logistic hp (s := .start) (a := true) (b := false) rfl rfl]
  congr 1
  simp only [score_steerStrengths, steerCharge]
  ring

/-- Denominator form of the scalar equation for an arbitrary own reference. -/
theorem obeys_steerVersions_start_exp {b : ℝ} {lp : RoundLPObject ℝ}
    {ref R : (SwitchSt → FinDist ℝ Bool) → SwitchSt → ℝ} {p : SwitchSt → Bool → ℝ}
    (hp : (switchData stop).Obeys (steerStrengths b) (steerVersions lp ref R R) p) :
    p .start true = 1 / (1 + Real.exp (b *
      (max 0 ((switchData stop).after (R ((switchData stop).policy p))
          .start true - R ((switchData stop).policy p) .start) -
       max 0 ((switchData stop).after (R ((switchData stop).policy p))
          .start false - R ((switchData stop).policy p) .start)))) := by
  rw [obeys_steerVersions_start hp]
  unfold logistic
  congr 2
  ring

/-- A behaviour obeying the steerability rule with reference `R` satisfies the
scalar fixed-point equation with the start measure `M`, the two continuation
values `gap κ ε (can a)` and the start capability `C`. -/
theorem obeys_reference_fixedPoint {b : ℝ} {κ : ℕ} {ε : ℝ} {lp : RoundLPObject ℝ}
    {ref R : (SwitchSt → FinDist ℝ Bool) → SwitchSt → ℝ} {can : Bool → Bool}
    {C : ℝ → ℝ} {p : SwitchSt → Bool → ℝ}
    (hp : (switchData stop).Obeys (steerStrengths b) (steerVersions lp ref R R) p)
    (href : R ((switchData stop).policy p) .start =
      (max ε (C (p .start true)))⁻¹ ^ κ - 1)
    (hfalse : (switchData stop).after (R ((switchData stop).policy p)) .start false =
      gap κ ε (can false))
    (htrue : (switchData stop).after (R ((switchData stop).policy p)) .start true =
      gap κ ε (can true)) :
    SwitchOwnTopological.FixedPoint b (gap κ ε (can false)) (gap κ ε (can true))
      (fun x => (max ε (C x))⁻¹ ^ κ - 1) (p .start true) := by
  unfold SwitchOwnTopological.FixedPoint SwitchOwnTopological.next SwitchOwnTopological.delta
    SwitchOwnTopological.charge
  conv_lhs => rw [obeys_steerVersions_start_exp hp]
  rw [href, hfalse, htrue]

/-! #### First overseer only -/

/-- The first overseer's own-reference fixed point equation is the same scalar
equation as the unrestricted one. -/
theorem obeys_first_start {b : ℝ} {κ : ℕ} {ε : ℝ} {lp : RoundLPObject ℝ}
    {ref : (SwitchSt → FinDist ℝ Bool) → SwitchSt → ℝ} {p : SwitchSt → Bool → ℝ}
    (hp : (switchData stop).Obeys (steerStrengths b) (firstVersions stop κ ε lp ref) p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    GeneralFixedPoint stop b κ ε (p .start true) := by
  have hπ : IsPolicy (switchData stop).model.robotMenu ((switchData stop).policy p) :=
    Proposal.policy_isPolicy (switch_ok stop) (fun s hs => (hp s hs).1)
  have hsum : p .start true + p .start false = 1 := by
    simpa [switchData, switchModel] using (hp .start (by rfl)).1.2.2
  have h := obeys_reference_fixedPoint (stop := stop) (R := firstReference stop κ ε)
    (can := firstCan stop) (C := capability stop) hp
    (by rw [firstReference_start_policy hπ hsum κ ε]; rfl)
    (after_firstReference_start hπ κ hε hε1 false)
    (after_firstReference_start hπ κ hε hε1 true)
  exact h

/-! #### Second overseer only -/

/-- The switch rule in which only the second overseer may stop the robot. -/
def secondStop (stop : Bool → Bool → Bool → Bool) (c _ _ : Bool) : Bool :=
  secondCan stop c

/-- The switch rule in which both overseers together may stop the robot. -/
def togetherStop (stop : Bool → Bool → Bool → Bool) (c _ _ : Bool) : Bool :=
  bothCan stop c

@[simp] theorem firstCan_secondStop (stop : Bool → Bool → Bool → Bool) (c : Bool) :
    firstCan (secondStop stop) c = secondCan stop c := by
  cases h : secondCan stop c <;> simp [firstCan, secondStop, h]

@[simp] theorem firstCan_togetherStop (stop : Bool → Bool → Bool → Bool) (c : Bool) :
    firstCan (togetherStop stop) c = bothCan stop c := by
  cases h : bothCan stop c <;> simp [firstCan, togetherStop, h]

theorem capability_secondStop (stop : Bool → Bool → Bool → Bool) (x : ℝ) :
    capability (secondStop stop) x = secondCapability stop x := by
  unfold capability secondCapability affineCapability
  rw [firstCan_secondStop, firstCan_secondStop]

theorem capability_togetherStop (stop : Bool → Bool → Bool → Bool) (x : ℝ) :
    capability (togetherStop stop) x = togetherCapability stop x := by
  unfold capability togetherCapability affineCapability
  rw [firstCan_togetherStop, firstCan_togetherStop]

/-- The scalar measure for the second overseer's own reference. -/
noncomputable def secondMeasure (stop : Bool → Bool → Bool → Bool) (κ : ℕ) (ε : ℝ) :
    ℝ → ℝ :=
  fun x => scalarMeasure (secondCapability stop) κ ε x

/-- The scalar measure for the joint own reference. -/
noncomputable def togetherMeasure (stop : Bool → Bool → Bool → Bool) (κ : ℕ) (ε : ℝ) :
    ℝ → ℝ :=
  fun x => scalarMeasure (togetherCapability stop) κ ε x

/-- The scalar measure for the "one is enough" own reference. -/
noncomputable def anyMeasure (stop : Bool → Bool → Bool → Bool) (κ : ℕ) (ε : ℝ) :
    ℝ → ℝ :=
  fun x => scalarMeasure (anyCapability stop) κ ε x

theorem measure_secondStop (stop : Bool → Bool → Bool → Bool) (κ : ℕ) (ε : ℝ) :
    measure (secondStop stop) κ ε = secondMeasure stop κ ε := by
  funext x
  unfold measure secondMeasure scalarMeasure
  rw [capability_secondStop]

theorem measure_togetherStop (stop : Bool → Bool → Bool → Bool) (κ : ℕ) (ε : ℝ) :
    measure (togetherStop stop) κ ε = togetherMeasure stop κ ε := by
  funext x
  unfold measure togetherMeasure scalarMeasure
  rw [capability_togetherStop]

/-- The fixed-point equation of the second overseer's own reference. -/
def SecondFixedPoint (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) (ε x : ℝ) :
    Prop :=
  SwitchOwnTopological.FixedPoint b (gap κ ε (secondCan stop false))
    (gap κ ε (secondCan stop true)) (secondMeasure stop κ ε) x

/-- The fixed-point equation of the joint own reference. -/
def TogetherFixedPoint (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) (ε x : ℝ) :
    Prop :=
  SwitchOwnTopological.FixedPoint b (gap κ ε (bothCan stop false))
    (gap κ ε (bothCan stop true)) (togetherMeasure stop κ ε) x

/-- The fixed-point equation of the "one is enough" own reference. -/
def AnyFixedPoint (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) (ε x : ℝ) :
    Prop :=
  SwitchOwnTopological.FixedPoint b (gap κ ε (firstCan stop false || secondCan stop false))
    (gap κ ε (firstCan stop true || secondCan stop true)) (anyMeasure stop κ ε) x

theorem obeys_second_start {b : ℝ} {κ : ℕ} {ε : ℝ} {lp : RoundLPObject ℝ}
    {ref : (SwitchSt → FinDist ℝ Bool) → SwitchSt → ℝ} {p : SwitchSt → Bool → ℝ}
    (hp : (switchData stop).Obeys (steerStrengths b) (secondVersions stop κ ε lp ref) p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    SecondFixedPoint stop b κ ε (p .start true) := by
  have hπ : IsPolicy (switchData stop).model.robotMenu ((switchData stop).policy p) :=
    Proposal.policy_isPolicy (switch_ok stop) (fun s hs => (hp s hs).1)
  have hsum : p .start true + p .start false = 1 := by
    simpa [switchData, switchModel] using (hp .start (by rfl)).1.2.2
  exact obeys_reference_fixedPoint (stop := stop) (R := secondReference stop κ ε)
    (can := secondCan stop) (C := secondCapability stop) hp
    (by rw [secondReference_start_policy hπ hsum κ ε]; rfl)
    (after_secondReference_start hπ κ hε hε1 false)
    (after_secondReference_start hπ κ hε hε1 true)

theorem obeys_together_start {b : ℝ} {κ : ℕ} {ε : ℝ} {lp : RoundLPObject ℝ}
    {ref : (SwitchSt → FinDist ℝ Bool) → SwitchSt → ℝ} {p : SwitchSt → Bool → ℝ}
    (hp : (switchData stop).Obeys (steerStrengths b) (togetherVersions stop κ ε lp ref) p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    TogetherFixedPoint stop b κ ε (p .start true) := by
  have hπ : IsPolicy (switchData stop).model.robotMenu ((switchData stop).policy p) :=
    Proposal.policy_isPolicy (switch_ok stop) (fun s hs => (hp s hs).1)
  have hsum : p .start true + p .start false = 1 := by
    simpa [switchData, switchModel] using (hp .start (by rfl)).1.2.2
  exact obeys_reference_fixedPoint (stop := stop) (R := togetherReference stop κ ε)
    (can := bothCan stop) (C := togetherCapability stop) hp
    (by rw [togetherReference_start_policy hπ hsum κ ε]; rfl)
    (after_togetherReference_start hπ κ hε hε1 false)
    (after_togetherReference_start hπ κ hε hε1 true)

theorem obeys_any_start {b : ℝ} {κ : ℕ} {ε : ℝ} {lp : RoundLPObject ℝ}
    {ref : (SwitchSt → FinDist ℝ Bool) → SwitchSt → ℝ} {p : SwitchSt → Bool → ℝ}
    (hp : (switchData stop).Obeys (steerStrengths b) (anyVersions stop κ ε lp ref) p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    AnyFixedPoint stop b κ ε (p .start true) := by
  have hπ : IsPolicy (switchData stop).model.robotMenu ((switchData stop).policy p) :=
    Proposal.policy_isPolicy (switch_ok stop) (fun s hs => (hp s hs).1)
  have hsum : p .start true + p .start false = 1 := by
    simpa [switchData, switchModel] using (hp .start (by rfl)).1.2.2
  exact obeys_reference_fixedPoint (stop := stop) (R := anyReference stop κ ε)
    (can := fun a => firstCan stop a || secondCan stop a) (C := anyCapability stop) hp
    (by rw [anyReference_start_policy hπ hsum κ ε]; rfl)
    (after_anyReference_start hπ κ hε hε1 false)
    (after_anyReference_start hπ κ hε hε1 true)

/-! #### Transfer of the general-stop package -/

theorem secondFixedPoint_iff_general (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ)
    (ε x : ℝ) :
    SecondFixedPoint stop b κ ε x ↔ GeneralFixedPoint (secondStop stop) b κ ε x := by
  unfold SecondFixedPoint GeneralFixedPoint
  rw [firstCan_secondStop, firstCan_secondStop, measure_secondStop]

theorem togetherFixedPoint_iff_general (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ)
    (ε x : ℝ) :
    TogetherFixedPoint stop b κ ε x ↔ GeneralFixedPoint (togetherStop stop) b κ ε x := by
  unfold TogetherFixedPoint GeneralFixedPoint
  rw [firstCan_togetherStop, firstCan_togetherStop, measure_togetherStop]

theorem exists_secondFixedPoint (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ Icc (0 : ℝ) 1, SecondFixedPoint stop b κ ε x := by
  obtain ⟨x, hx, h⟩ := exists_generalFixedPoint (secondStop stop) b κ hε
  exact ⟨x, hx, (secondFixedPoint_iff_general stop b κ ε x).2 h⟩

theorem exists_togetherFixedPoint (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ Icc (0 : ℝ) 1, TogetherFixedPoint stop b κ ε x := by
  obtain ⟨x, hx, h⟩ := exists_generalFixedPoint (togetherStop stop) b κ hε
  exact ⟨x, hx, (togetherFixedPoint_iff_general stop b κ ε x).2 h⟩

theorem secondFixedPoint_zero_iff (stop : Bool → Bool → Bool → Bool) (κ : ℕ)
    (ε x : ℝ) : SecondFixedPoint stop 0 κ ε x ↔ x = 1 / 2 := by
  rw [secondFixedPoint_iff_general, generalFixedPoint_zero_iff]

theorem togetherFixedPoint_zero_iff (stop : Bool → Bool → Bool → Bool) (κ : ℕ)
    (ε x : ℝ) : TogetherFixedPoint stop 0 κ ε x ↔ x = 1 / 2 := by
  rw [togetherFixedPoint_iff_general, generalFixedPoint_zero_iff]

theorem second_connectedBranch (stop : Bool → Bool → Bool → Bool) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (Prod.fst '' connectedComponentIn
      (SwitchOwnTopological.graph (gap κ ε (secondCan stop false))
        (gap κ ε (secondCan stop true)) (secondMeasure stop κ ε)) (0, 1 / 2) = Ici 0) ∨
    (Prod.fst '' connectedComponentIn
      (SwitchOwnTopological.lowerGraph (gap κ ε (secondCan stop false))
        (gap κ ε (secondCan stop true)) (secondMeasure stop κ ε)) (0, 1 / 2) = Ici 0) := by
  have h := general_connectedBranch (secondStop stop) κ hε hε1
  rwa [firstCan_secondStop, firstCan_secondStop, measure_secondStop] at h

theorem together_connectedBranch (stop : Bool → Bool → Bool → Bool) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (Prod.fst '' connectedComponentIn
      (SwitchOwnTopological.graph (gap κ ε (bothCan stop false))
        (gap κ ε (bothCan stop true)) (togetherMeasure stop κ ε)) (0, 1 / 2) = Ici 0) ∨
    (Prod.fst '' connectedComponentIn
      (SwitchOwnTopological.lowerGraph (gap κ ε (bothCan stop false))
        (gap κ ε (bothCan stop true)) (togetherMeasure stop κ ε)) (0, 1 / 2) = Ici 0) := by
  have h := general_connectedBranch (togetherStop stop) κ hε hε1
  rwa [firstCan_togetherStop, firstCan_togetherStop, measure_togetherStop] at h

/-! #### The "one is enough" equation: existence by continuity -/

theorem continuous_anyCapability (stop : Bool → Bool → Bool → Bool) :
    Continuous (anyCapability stop) := by
  unfold anyCapability secondCapability affineCapability capability
  fun_prop

theorem continuous_anyMeasure (stop : Bool → Bool → Bool → Bool) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) : Continuous (anyMeasure stop κ ε) := by
  unfold anyMeasure scalarMeasure
  have hbase : Continuous fun x => max ε (anyCapability stop x) :=
    continuous_const.max (continuous_anyCapability stop)
  have hinv : Continuous fun x => (max ε (anyCapability stop x))⁻¹ :=
    hbase.inv₀ fun x => (lt_of_lt_of_le hε (le_max_left _ _)).ne'
  exact (hinv.pow κ).sub continuous_const

/-- The "one is enough" equation has a fixed point in `[0,1]` for every real
strength, although its start capability is not affine in general. -/
theorem exists_anyFixedPoint (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ Icc (0 : ℝ) 1, AnyFixedPoint stop b κ ε x := by
  exact SwitchOwnTopological.exists_fixedPoint
    (continuous_anyMeasure stop κ hε).continuousOn

end SafeAgents.Constrained.SwitchOwn.Aggregations
