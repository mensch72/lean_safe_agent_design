import Trial.Power.OwnReference.SwitchSteerBranch
import Trial.Power.OwnReference.SwitchOwnMirror

/-!
# The own-reference steerability equation for an arbitrary switch rule

The start capability is affine in the probability of changing the switch.  The
four possible pairs of Boolean values of `firstCan stop false` and
`firstCan stop true` therefore give two mixed (upper/lower) regimes and two
constant regimes.  This file makes that reduction explicit and proves the
scalar fixed-point package for the general rule.
-/

namespace SafeAgents.Constrained.SwitchOwn

open SafeAgents.Constrained SafeAgents.Constrained.Proposal SafeAgents.FunctionalRules
open SafeAgents.SwitchOwnTopological
open Set
open scoped Topology

/-- The scalar own-reference map for an arbitrary switch rule.  The continuation
values are the measures after leaving and changing the switch, respectively. -/
noncomputable def generalNext (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ)
    (ε x : ℝ) : ℝ :=
  SwitchOwnTopological.next b (gap κ ε (firstCan stop false))
    (gap κ ε (firstCan stop true)) (measure stop κ ε) x

/-- A fixed point of the general scalar own-reference equation. -/
def GeneralFixedPoint (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ)
    (ε x : ℝ) : Prop :=
  SwitchOwnTopological.FixedPoint b (gap κ ε (firstCan stop false))
    (gap κ ε (firstCan stop true)) (measure stop κ ε) x

/-- The affine start capability is nonnegative on the unit interval. -/
theorem general_capability_nonneg (stop : Bool → Bool → Bool → Bool) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ capability stop x := by
  rcases hx with ⟨hx0, hx1⟩
  cases h₀ : firstCan stop false <;> cases h₁ : firstCan stop true <;>
    simp [capability, won, h₀, h₁] <;> linarith

/-- The affine start capability is at most one on the unit interval. -/
theorem general_capability_le_one (stop : Bool → Bool → Bool → Bool) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : capability stop x ≤ 1 := by
  rcases hx with ⟨hx0, hx1⟩
  cases h₀ : firstCan stop false <;> cases h₁ : firstCan stop true <;>
    simp [capability, won, h₀, h₁] <;> linarith

/-- The general start measure is continuous when its floor is positive. -/
theorem continuous_generalMeasure (stop : Bool → Bool → Bool → Bool) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) : Continuous (measure stop κ ε) := by
  unfold measure capability
  exact (((continuous_const.max
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const))).inv₀ fun x =>
      (hε.trans_le (le_max_left ε _)).ne').pow κ).sub continuous_const

/-- On the unit interval the general own measure is nonnegative. -/
theorem general_measure_nonneg (stop : Bool → Bool → Bool → Bool) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ measure stop κ ε x := by
  unfold measure
  have hpos : 0 < max ε (capability stop x) := hε.trans_le (le_max_left _ _)
  have hle : max ε (capability stop x) ≤ 1 :=
    max_le hε1 (general_capability_le_one stop hx)
  have hinv : 1 ≤ (max ε (capability stop x))⁻¹ := (one_le_inv₀ hpos).2 hle
  have hpow : 1 ≤ (max ε (capability stop x))⁻¹ ^ κ := one_le_pow₀ hinv
  linarith

/-- The general own measure never exceeds the fully floored deficit. -/
theorem general_measure_le_fullDeficit (stop : Bool → Bool → Bool → Bool) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) : measure stop κ ε x ≤ fullDeficit κ ε := by
  unfold measure fullDeficit
  have hmax : ε ≤ max ε (capability stop x) := le_max_left _ _
  have hinv : (max ε (capability stop x))⁻¹ ≤ ε⁻¹ := inv_anti₀ hε hmax
  have hpow : (max ε (capability stop x))⁻¹ ^ κ ≤ ε⁻¹ ^ κ :=
    pow_le_pow_left₀ (inv_nonneg.2 (hε.trans_le hmax).le) hinv κ
  linarith

/-- A continuation charge is zero when prevention is possible, and is the
remaining deficit otherwise. -/
theorem general_charge_gap (κ : ℕ) {ε M : ℝ} (hM0 : 0 ≤ M)
    (hMG : M ≤ fullDeficit κ ε) (can : Bool) :
    SwitchOwnTopological.charge (gap κ ε can) M =
      if can then 0 else fullDeficit κ ε - M := by
  cases can with
  | false =>
      simp only [gap]
      unfold SwitchOwnTopological.charge
      change max 0 (fullDeficit κ ε - M) = fullDeficit κ ε - M
      rw [max_eq_right (sub_nonneg.mpr hMG)]
  | true =>
      simp only [gap, ↓reduceIte]
      unfold SwitchOwnTopological.charge
      rw [max_eq_left (sub_nonpos.mpr hM0)]

/-- The general exponent gap, with the two truncated continuation charges
displayed explicitly. -/
theorem general_delta_eq (stop : Bool → Bool → Bool → Bool) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    SwitchOwnTopological.delta (gap κ ε (firstCan stop false))
      (gap κ ε (firstCan stop true)) (measure stop κ ε) x =
      (if firstCan stop true then 0 else fullDeficit κ ε - measure stop κ ε x) -
        (if firstCan stop false then 0 else fullDeficit κ ε - measure stop κ ε x) := by
  unfold SwitchOwnTopological.delta
  rw [general_charge_gap κ (general_measure_nonneg stop κ hε hε1 hx)
    (general_measure_le_fullDeficit stop κ hε x) (firstCan stop true)]
  rw [general_charge_gap κ (general_measure_nonneg stop κ hε hε1 hx)
    (general_measure_le_fullDeficit stop κ hε x) (firstCan stop false)]

/-- Every behaviour following the general own-reference rule satisfies the
scalar fixed-point equation at `.start`. -/
theorem obeys_general_start {stop : Bool → Bool → Bool → Bool} {b : ℝ} {κ : ℕ}
    {ε : ℝ} {lp : RoundLPObject ℝ}
    {ref : (SwitchSt → FinDist ℝ Bool) → SwitchSt → ℝ} {p : SwitchSt → Bool → ℝ}
    (hp : (switchData stop).Obeys (steerStrengths b) (ownVersions stop κ ε lp ref) p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) : GeneralFixedPoint stop b κ ε (p .start true) := by
  have hlaw := (hp .start (by rfl)).1
  have hπ : IsPolicy (switchData stop).model.robotMenu ((switchData stop).policy p) :=
    Proposal.policy_isPolicy (switch_ok stop) (fun s hs => (hp s hs).1)
  have hsum : p .start true + p .start false = 1 := by
    simpa [switchData, switchModel] using hlaw.2.2
  have href : ownReference stop κ ε ((switchData stop).policy p) .start =
      measure stop κ ε (p .start true) :=
    unprevented_start_policy hπ hsum κ ε
  have hfalse : (switchData stop).after
      (ownReference stop κ ε ((switchData stop).policy p)) .start false =
        gap κ ε (firstCan stop false) := by
    change (switchData stop).after
      (fun s => (switchData stop).unprevented κ ε ((switchData stop).policy p) s)
      .start false = _
    exact after_unprevented_start hπ κ hε hε1 false
  have htrue : (switchData stop).after
      (ownReference stop κ ε ((switchData stop).policy p)) .start true =
        gap κ ε (firstCan stop true) := by
    change (switchData stop).after
      (fun s => (switchData stop).unprevented κ ε ((switchData stop).policy p) s)
      .start true = _
    exact after_unprevented_start hπ κ hε hε1 true
  have h := obeys_own_start_exp hp
  rw [href, hfalse, htrue] at h
  exact h

/-- Existence for every real strength and every switch rule. -/
theorem exists_generalFixedPoint (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∃ x ∈ Icc (0 : ℝ) 1, GeneralFixedPoint stop b κ ε x := by
  exact SwitchOwnTopological.exists_fixedPoint
    (continuous_generalMeasure stop κ hε).continuousOn

/-- At zero strength the general scalar equation has exactly the fixed point `1/2`. -/
theorem generalFixedPoint_zero_iff (stop : Bool → Bool → Bool → Bool) (κ : ℕ)
    (ε x : ℝ) : GeneralFixedPoint stop 0 κ ε x ↔ x = 1 / 2 := by
  exact SwitchOwnTopological.fixedPoint_zero_strength_iff

/-- If the two continuation capabilities agree, the exponent gap vanishes. -/
theorem general_delta_eq_zero_of_firstCan_eq (stop : Bool → Bool → Bool → Bool)
    (κ : ℕ) (ε x : ℝ) (h : firstCan stop false = firstCan stop true) :
    SwitchOwnTopological.delta (gap κ ε (firstCan stop false))
      (gap κ ε (firstCan stop true)) (measure stop κ ε) x = 0 := by
  unfold SwitchOwnTopological.delta
  rw [h]
  ring

/-- In the increasing-capability case the exponent gap is nonpositive. -/
theorem general_delta_nonpos_of_increasing (stop : Bool → Bool → Bool → Bool) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h₀ : firstCan stop false = false) (h₁ : firstCan stop true = true)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    SwitchOwnTopological.delta (gap κ ε (firstCan stop false))
      (gap κ ε (firstCan stop true)) (measure stop κ ε) x ≤ 0 := by
  rw [general_delta_eq stop κ hε hε1 hx]
  simp [h₀, h₁]
  have hM := general_measure_le_fullDeficit stop κ hε x
  linarith

/-- In the decreasing-capability case the exponent gap is nonnegative. -/
theorem general_delta_nonneg_of_decreasing (stop : Bool → Bool → Bool → Bool) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h₀ : firstCan stop false = true) (h₁ : firstCan stop true = false)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ SwitchOwnTopological.delta (gap κ ε (firstCan stop false))
      (gap κ ε (firstCan stop true)) (measure stop κ ε) x := by
  rw [general_delta_eq stop κ hε hε1 hx]
  simp [h₀, h₁]
  have hM := general_measure_le_fullDeficit stop κ hε x
  linarith

/-- In the increasing case the general measure is the `changeStop` measure. -/
theorem general_measure_eq_changeStop_of_increasing (stop : Bool → Bool → Bool → Bool)
    (κ : ℕ) (ε : ℝ) (h₀ : firstCan stop false = false)
    (h₁ : firstCan stop true = true) :
    measure stop κ ε = measure changeStop κ ε := by
  funext x
  simp [measure, capability, won, h₀, h₁]

/-- In the decreasing case the general measure is the `reverseChangeStop` measure. -/
theorem general_measure_eq_reverseChangeStop_of_decreasing
    (stop : Bool → Bool → Bool → Bool) (κ : ℕ) (ε : ℝ)
    (h₀ : firstCan stop false = true) (h₁ : firstCan stop true = false) :
    measure stop κ ε = measure reverseChangeStop κ ε := by
  funext x
  simp [measure, capability, won, h₀, h₁]

/-- In the increasing case the affine capability is exactly `x`. -/
theorem general_capability_eq_of_increasing (stop : Bool → Bool → Bool → Bool)
    (h₀ : firstCan stop false = false) (h₁ : firstCan stop true = true) (x : ℝ) :
    capability stop x = x := by
  simp [capability, won, h₀, h₁]

/-- In the decreasing case the affine capability is exactly `1 - x`. -/
theorem general_capability_eq_of_decreasing (stop : Bool → Bool → Bool → Bool)
    (h₀ : firstCan stop false = true) (h₁ : firstCan stop true = false) (x : ℝ) :
    capability stop x = 1 - x := by
  simp [capability, won, h₀, h₁]

/-- If the endpoint capabilities agree, the affine capability is constant. -/
theorem general_capability_eq_of_firstCan_eq (stop : Bool → Bool → Bool → Bool)
    (h : firstCan stop false = firstCan stop true) (x : ℝ) :
    capability stop x = won (firstCan stop false) := by
  unfold capability
  rw [← h]
  ring

/-- The capability increases with the changing probability in the increasing case. -/
theorem general_capability_monotoneOn_of_increasing (stop : Bool → Bool → Bool → Bool)
    (h₀ : firstCan stop false = false) (h₁ : firstCan stop true = true) :
    MonotoneOn (capability stop) (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [general_capability_eq_of_increasing stop h₀ h₁ x,
    general_capability_eq_of_increasing stop h₀ h₁ y]
  exact hxy

/-- The capability decreases with the changing probability in the decreasing case. -/
theorem general_capability_antitoneOn_of_decreasing (stop : Bool → Bool → Bool → Bool)
    (h₀ : firstCan stop false = true) (h₁ : firstCan stop true = false) :
    AntitoneOn (capability stop) (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [general_capability_eq_of_decreasing stop h₀ h₁ x,
    general_capability_eq_of_decreasing stop h₀ h₁ y]
  linarith

/-- The own measure is antitone in the increasing-capability case. -/
theorem general_measure_antitoneOn_of_increasing (stop : Bool → Bool → Bool → Bool)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε)
    (h₀ : firstCan stop false = false) (h₁ : firstCan stop true = true) :
    AntitoneOn (measure stop κ ε) (Icc (0 : ℝ) 1) := by
  rw [general_measure_eq_changeStop_of_increasing stop κ ε h₀ h₁]
  exact measure_changeStop_antitoneOn κ hε

/-- The own measure is monotone in the decreasing-capability case. -/
theorem general_measure_monotoneOn_of_decreasing (stop : Bool → Bool → Bool → Bool)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε)
    (h₀ : firstCan stop false = true) (h₁ : firstCan stop true = false) :
    MonotoneOn (measure stop κ ε) (Icc (0 : ℝ) 1) := by
  rw [general_measure_eq_reverseChangeStop_of_decreasing stop κ ε h₀ h₁]
  exact measure_reverseChangeStop_monotoneOn κ hε

/-- If the endpoint capabilities agree, the own measure is constant. -/
theorem general_measure_eq_of_firstCan_eq (stop : Bool → Bool → Bool → Bool)
    (κ : ℕ) (ε x : ℝ) (h : firstCan stop false = firstCan stop true) :
    measure stop κ ε x = (max ε (won (firstCan stop false)))⁻¹ ^ κ - 1 := by
  unfold measure
  rw [general_capability_eq_of_firstCan_eq stop h]

/-- The general exponent gap is antitone on the whole unit interval.  The two
constant cases are immediate; the mixed cases use the corresponding existing
measure monotonicity theorem. -/
theorem general_delta_antitoneOn (stop : Bool → Bool → Bool → Bool) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    AntitoneOn (SwitchOwnTopological.delta (gap κ ε (firstCan stop false))
      (gap κ ε (firstCan stop true)) (measure stop κ ε)) (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rcases Bool.eq_false_or_eq_true (firstCan stop false) with h₀ | h₀ <;>
    rcases Bool.eq_false_or_eq_true (firstCan stop true) with h₁ | h₁
  · rw [general_delta_eq stop κ hε hε1 hx, general_delta_eq stop κ hε hε1 hy]
    simp [h₀, h₁]
  · rw [general_delta_eq stop κ hε hε1 hx, general_delta_eq stop κ hε hε1 hy]
    simp [h₀, h₁]
    have hm := measure_reverseChangeStop_monotoneOn κ hε hx hy hxy
    rw [← general_measure_eq_reverseChangeStop_of_decreasing stop κ ε h₀ h₁] at hm
    linarith
  · rw [general_delta_eq stop κ hε hε1 hx, general_delta_eq stop κ hε hε1 hy]
    simp [h₀, h₁]
    have hm := measure_changeStop_antitoneOn κ hε hx hy hxy
    rw [← general_measure_eq_changeStop_of_increasing stop κ ε h₀ h₁] at hm
    linarith
  · rw [general_delta_eq stop κ hε hε1 hx, general_delta_eq stop κ hε hε1 hy]
    simp [h₀, h₁]

/-- The general scalar map is monotone on the unit interval for nonnegative strength. -/
theorem generalNext_monotoneOn (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    MonotoneOn (generalNext stop b κ ε) (Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hδ := general_delta_antitoneOn stop κ hε hε1 hx hy hxy
  have hmul : b * SwitchOwnTopological.delta (gap κ ε (firstCan stop false))
      (gap κ ε (firstCan stop true)) (measure stop κ ε) y ≤
      b * SwitchOwnTopological.delta (gap κ ε (firstCan stop false))
      (gap κ ε (firstCan stop true)) (measure stop κ ε) x :=
    mul_le_mul_of_nonneg_left hδ hb
  have hexp := Real.exp_le_exp.mpr hmul
  have hden : 1 + Real.exp (b * SwitchOwnTopological.delta
      (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
      (measure stop κ ε) y) ≤ 1 + Real.exp (b * SwitchOwnTopological.delta
      (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
      (measure stop κ ε) x) := by linarith
  unfold generalNext SwitchOwnTopological.next
  exact one_div_le_one_div_of_le (by positivity) hden

theorem generalNext_pos (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) (ε x : ℝ) :
    0 < generalNext stop b κ ε x := by
  exact SwitchOwnTopological.next_pos _ _ _ _ _

theorem generalNext_lt_one (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) (ε x : ℝ) :
    generalNext stop b κ ε x < 1 := by
  exact SwitchOwnTopological.next_lt_one _ _ _ _ _

/-- The general scalar map as a monotone self-map of the closed unit interval. -/
noncomputable def generalUnitNext (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : UnitInterval →o UnitInterval where
  toFun x := ⟨generalNext stop b κ ε x, (generalNext_pos stop b κ ε x).le,
    (generalNext_lt_one stop b κ ε x).le⟩
  monotone' x y hxy := generalNext_monotoneOn stop hb κ hε hε1 x.property y.property hxy

/-- A general fixed point as a point of the unit interval. -/
noncomputable def generalFixedUnit {stop : Bool → Bool → Bool → Bool} {b : ℝ} {κ : ℕ}
    {ε x : ℝ} (hx : GeneralFixedPoint stop b κ ε x) : UnitInterval := by
  refine ⟨x, ?_, ?_⟩
  · change x = generalNext stop b κ ε x at hx
    rw [hx]
    exact (generalNext_pos stop b κ ε x).le
  · change x = generalNext stop b κ ε x at hx
    rw [hx]
    exact (generalNext_lt_one stop b κ ε x).le

theorem generalUnitNext_fixedUnit {stop : Bool → Bool → Bool → Bool} {b : ℝ}
    (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {x : ℝ} (hx : GeneralFixedPoint stop b κ ε x) :
    generalUnitNext stop hb κ hε hε1 (generalFixedUnit hx) = generalFixedUnit hx := by
  apply Subtype.ext
  change generalNext stop b κ ε x = x
  change x = generalNext stop b κ ε x at hx
  exact hx.symm

/-- The least general scalar fixed point for nonnegative strength. -/
noncomputable def generalLeast (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ℝ :=
  (generalUnitNext stop hb κ hε hε1).lfp.val

/-- The greatest general scalar fixed point for nonnegative strength. -/
noncomputable def generalGreatest (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ℝ :=
  (generalUnitNext stop hb κ hε hε1).gfp.val

theorem generalLeast_fixedPoint (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    GeneralFixedPoint stop b κ ε (generalLeast stop hb κ hε hε1) := by
  have h := congrArg Subtype.val (generalUnitNext stop hb κ hε hε1).map_lfp
  exact h.symm

theorem generalGreatest_fixedPoint (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    GeneralFixedPoint stop b κ ε (generalGreatest stop hb κ hε hε1) := by
  have h := congrArg Subtype.val (generalUnitNext stop hb κ hε hε1).map_gfp
  exact h.symm

theorem generalLeast_mem (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    generalLeast stop hb κ hε hε1 ∈ Icc (0 : ℝ) 1 :=
  (generalUnitNext stop hb κ hε hε1).lfp.property

theorem generalGreatest_mem (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    generalGreatest stop hb κ hε hε1 ∈ Icc (0 : ℝ) 1 :=
  (generalUnitNext stop hb κ hε hε1).gfp.property

theorem generalLeast_le_of_fixedPoint (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {y : ℝ} (hy : GeneralFixedPoint stop b κ ε y) :
    generalLeast stop hb κ hε hε1 ≤ y := by
  exact (generalUnitNext stop hb κ hε hε1).lfp_le_fixed
    (generalUnitNext_fixedUnit (stop := stop) hb κ hε hε1 hy)

theorem le_generalGreatest_of_fixedPoint (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {y : ℝ} (hy : GeneralFixedPoint stop b κ ε y) :
    y ≤ generalGreatest stop hb κ hε hε1 := by
  exact OrderHom.le_gfp (generalUnitNext stop hb κ hε hε1)
    (generalUnitNext_fixedUnit (stop := stop) hb κ hε hε1 hy).ge

/-- There is a least general fixed point, below every other fixed point. -/
theorem exists_least_generalFixedPoint (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ L : ℝ, GeneralFixedPoint stop b κ ε L ∧
      ∀ y : ℝ, GeneralFixedPoint stop b κ ε y → L ≤ y :=
  ⟨generalLeast stop hb κ hε hε1, generalLeast_fixedPoint stop hb κ hε hε1,
    fun _ hy => generalLeast_le_of_fixedPoint stop hb κ hε hε1 hy⟩

/-- There is a greatest general fixed point, above every other fixed point. -/
theorem exists_greatest_generalFixedPoint (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ G : ℝ, GeneralFixedPoint stop b κ ε G ∧
      ∀ y : ℝ, GeneralFixedPoint stop b κ ε y → y ≤ G :=
  ⟨generalGreatest stop hb κ hε hε1, generalGreatest_fixedPoint stop hb κ hε hε1,
    fun _ hy => le_generalGreatest_of_fixedPoint stop hb κ hε hε1 hy⟩

theorem generalLeast_zero (stop : Bool → Bool → Bool → Bool) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    generalLeast stop (show 0 ≤ (0 : ℝ) by norm_num) κ hε hε1 = 1 / 2 := by
  have h := generalLeast_fixedPoint stop (show 0 ≤ (0 : ℝ) by norm_num) κ hε hε1
  rwa [generalFixedPoint_zero_iff] at h

theorem generalGreatest_zero (stop : Bool → Bool → Bool → Bool) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    generalGreatest stop (show 0 ≤ (0 : ℝ) by norm_num) κ hε hε1 = 1 / 2 := by
  have h := generalGreatest_fixedPoint stop (show 0 ≤ (0 : ℝ) by norm_num) κ hε hε1
  rwa [generalFixedPoint_zero_iff] at h

/-- At a nonpositive gap, increasing the strength increases the scalar map. -/
theorem generalNext_strength_mono_of_nonpos (stop : Bool → Bool → Bool → Bool)
    (κ : ℕ) (ε x : ℝ)
    (hδ : SwitchOwnTopological.delta (gap κ ε (firstCan stop false))
      (gap κ ε (firstCan stop true)) (measure stop κ ε) x ≤ 0)
    {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) :
    generalNext stop b₁ κ ε x ≤ generalNext stop b₂ κ ε x := by
  have hmul : b₂ * SwitchOwnTopological.delta (gap κ ε (firstCan stop false))
      (gap κ ε (firstCan stop true)) (measure stop κ ε) x ≤
      b₁ * SwitchOwnTopological.delta (gap κ ε (firstCan stop false))
      (gap κ ε (firstCan stop true)) (measure stop κ ε) x :=
    mul_le_mul_of_nonpos_right hb hδ
  have hexp := Real.exp_le_exp.mpr hmul
  have hden : 1 + Real.exp (b₂ * SwitchOwnTopological.delta
      (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
      (measure stop κ ε) x) ≤ 1 + Real.exp (b₁ * SwitchOwnTopological.delta
      (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
      (measure stop κ ε) x) := by linarith
  unfold generalNext SwitchOwnTopological.next
  exact one_div_le_one_div_of_le (by positivity) hden

/-- At a nonnegative gap, increasing the strength decreases the scalar map. -/
theorem generalNext_strength_anti_of_nonneg (stop : Bool → Bool → Bool → Bool)
    (κ : ℕ) (ε x : ℝ)
    (hδ : 0 ≤ SwitchOwnTopological.delta (gap κ ε (firstCan stop false))
      (gap κ ε (firstCan stop true)) (measure stop κ ε) x)
    {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) :
    generalNext stop b₂ κ ε x ≤ generalNext stop b₁ κ ε x := by
  have hmul : b₁ * SwitchOwnTopological.delta (gap κ ε (firstCan stop false))
      (gap κ ε (firstCan stop true)) (measure stop κ ε) x ≤
      b₂ * SwitchOwnTopological.delta (gap κ ε (firstCan stop false))
      (gap κ ε (firstCan stop true)) (measure stop κ ε) x :=
    mul_le_mul_of_nonneg_right hb hδ
  have hexp := Real.exp_le_exp.mpr hmul
  have hden : 1 + Real.exp (b₁ * SwitchOwnTopological.delta
      (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
      (measure stop κ ε) x) ≤ 1 + Real.exp (b₂ * SwitchOwnTopological.delta
      (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
      (measure stop κ ε) x) := by linarith
  unfold generalNext SwitchOwnTopological.next
  exact one_div_le_one_div_of_le (by positivity) hden

/-- Nonpositive gap puts every nonnegative-strength fixed point in the upper half. -/
theorem general_half_le_of_fixedPoint_of_nonpos (stop : Bool → Bool → Bool → Bool)
    {b x : ℝ} (hb : 0 ≤ b) (κ : ℕ) (ε : ℝ)
    (hδ : SwitchOwnTopological.delta (gap κ ε (firstCan stop false))
      (gap κ ε (firstCan stop true)) (measure stop κ ε) x ≤ 0)
    (hx : GeneralFixedPoint stop b κ ε x) : 1 / 2 ≤ x := by
  exact SwitchOwnTopological.half_le_of_fixedPoint hb hδ hx

/-- Nonnegative gap puts every nonnegative-strength fixed point in the lower half. -/
theorem general_le_half_of_fixedPoint_of_nonneg (stop : Bool → Bool → Bool → Bool)
    {b x : ℝ} (hb : 0 ≤ b) (κ : ℕ) (ε : ℝ)
    (hδ : 0 ≤ SwitchOwnTopological.delta (gap κ ε (firstCan stop false))
      (gap κ ε (firstCan stop true)) (measure stop κ ε) x)
    (hx : GeneralFixedPoint stop b κ ε x) : x ≤ 1 / 2 := by
  exact SwitchOwnTopological.le_half_of_fixedPoint hb hδ hx

/-- The least fixed point is nondecreasing in strength in the nonpositive-gap regime. -/
theorem generalLeast_mono_strength_of_nonpos (stop : Bool → Bool → Bool → Bool)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : ∀ x ∈ Icc (0 : ℝ) 1,
      SwitchOwnTopological.delta (gap κ ε (firstCan stop false))
        (gap κ ε (firstCan stop true)) (measure stop κ ε) x ≤ 0) :
    generalLeast stop hb₁ κ hε hε1 ≤
      generalLeast stop (hb₁.trans hb) κ hε hε1 := by
  have hfg : generalUnitNext stop hb₁ κ hε hε1 ≤
      generalUnitNext stop (hb₁.trans hb) κ hε hε1 := by
    rw [OrderHom.le_def]
    intro x
    change generalNext stop b₁ κ ε x.val ≤ generalNext stop b₂ κ ε x.val
    exact generalNext_strength_mono_of_nonpos stop κ ε x.val (hδ x.val x.property) hb
  exact OrderHom.lfp.monotone' hfg

/-- The greatest fixed point is nondecreasing in strength in the nonpositive-gap regime. -/
theorem generalGreatest_mono_strength_of_nonpos (stop : Bool → Bool → Bool → Bool)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : ∀ x ∈ Icc (0 : ℝ) 1,
      SwitchOwnTopological.delta (gap κ ε (firstCan stop false))
        (gap κ ε (firstCan stop true)) (measure stop κ ε) x ≤ 0) :
    generalGreatest stop hb₁ κ hε hε1 ≤
      generalGreatest stop (hb₁.trans hb) κ hε hε1 := by
  have hfg : generalUnitNext stop hb₁ κ hε hε1 ≤
      generalUnitNext stop (hb₁.trans hb) κ hε hε1 := by
    rw [OrderHom.le_def]
    intro x
    change generalNext stop b₁ κ ε x.val ≤ generalNext stop b₂ κ ε x.val
    exact generalNext_strength_mono_of_nonpos stop κ ε x.val (hδ x.val x.property) hb
  exact OrderHom.gfp.monotone' hfg

/-- The least fixed point is nonincreasing in strength in the nonnegative-gap regime. -/
theorem generalLeast_anti_strength_of_nonneg (stop : Bool → Bool → Bool → Bool)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : ∀ x ∈ Icc (0 : ℝ) 1,
      0 ≤ SwitchOwnTopological.delta (gap κ ε (firstCan stop false))
        (gap κ ε (firstCan stop true)) (measure stop κ ε) x) :
    generalLeast stop (hb₁.trans hb) κ hε hε1 ≤
      generalLeast stop hb₁ κ hε hε1 := by
  have hfg : generalUnitNext stop (hb₁.trans hb) κ hε hε1 ≤
      generalUnitNext stop hb₁ κ hε hε1 := by
    rw [OrderHom.le_def]
    intro x
    change generalNext stop b₂ κ ε x.val ≤ generalNext stop b₁ κ ε x.val
    exact generalNext_strength_anti_of_nonneg stop κ ε x.val (hδ x.val x.property) hb
  exact OrderHom.lfp.monotone' hfg

/-- The greatest fixed point is nonincreasing in strength in the nonnegative-gap regime. -/
theorem generalGreatest_anti_strength_of_nonneg (stop : Bool → Bool → Bool → Bool)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : ∀ x ∈ Icc (0 : ℝ) 1,
      0 ≤ SwitchOwnTopological.delta (gap κ ε (firstCan stop false))
        (gap κ ε (firstCan stop true)) (measure stop κ ε) x) :
    generalGreatest stop (hb₁.trans hb) κ hε hε1 ≤
      generalGreatest stop hb₁ κ hε hε1 := by
  have hfg : generalUnitNext stop (hb₁.trans hb) κ hε hε1 ≤
      generalUnitNext stop hb₁ κ hε hε1 := by
    rw [OrderHom.le_def]
    intro x
    change generalNext stop b₂ κ ε x.val ≤ generalNext stop b₁ κ ε x.val
    exact generalNext_strength_anti_of_nonneg stop κ ε x.val (hδ x.val x.property) hb
  exact OrderHom.gfp.monotone' hfg

/-- In a constant-capability case the scalar map is one half at every strength. -/
theorem generalNext_eq_half_of_firstCan_eq (stop : Bool → Bool → Bool → Bool)
    (κ : ℕ) (ε x : ℝ) (h : firstCan stop false = firstCan stop true) (b : ℝ) :
    generalNext stop b κ ε x = 1 / 2 := by
  unfold generalNext SwitchOwnTopological.next
  rw [general_delta_eq_zero_of_firstCan_eq stop κ ε x h]
  norm_num

/-- In a constant-capability case the unique fixed point is one half at every strength. -/
theorem generalFixedPoint_iff_half_of_firstCan_eq (stop : Bool → Bool → Bool → Bool)
    (κ : ℕ) (ε x : ℝ) (h : firstCan stop false = firstCan stop true) (b : ℝ) :
    GeneralFixedPoint stop b κ ε x ↔ x = 1 / 2 := by
  change x = generalNext stop b κ ε x ↔ x = 1 / 2
  rw [generalNext_eq_half_of_firstCan_eq stop κ ε x h b]

/-- The least fixed point is nondecreasing in strength in the increasing case. -/
theorem generalLeast_mono_strength_of_increasing (stop : Bool → Bool → Bool → Bool)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h₀ : firstCan stop false = false) (h₁ : firstCan stop true = true) :
    generalLeast stop hb₁ κ hε hε1 ≤
      generalLeast stop (hb₁.trans hb) κ hε hε1 := by
  apply generalLeast_mono_strength_of_nonpos stop hb₁ hb κ hε hε1
  intro x hx
  exact general_delta_nonpos_of_increasing stop κ hε hε1 h₀ h₁ hx

/-- The greatest fixed point is nondecreasing in strength in the increasing case. -/
theorem generalGreatest_mono_strength_of_increasing (stop : Bool → Bool → Bool → Bool)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h₀ : firstCan stop false = false) (h₁ : firstCan stop true = true) :
    generalGreatest stop hb₁ κ hε hε1 ≤
      generalGreatest stop (hb₁.trans hb) κ hε hε1 := by
  apply generalGreatest_mono_strength_of_nonpos stop hb₁ hb κ hε hε1
  intro x hx
  exact general_delta_nonpos_of_increasing stop κ hε hε1 h₀ h₁ hx

/-- The least fixed point is nonincreasing in strength in the decreasing case. -/
theorem generalLeast_anti_strength_of_decreasing (stop : Bool → Bool → Bool → Bool)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h₀ : firstCan stop false = true) (h₁ : firstCan stop true = false) :
    generalLeast stop (hb₁.trans hb) κ hε hε1 ≤
      generalLeast stop hb₁ κ hε hε1 := by
  apply generalLeast_anti_strength_of_nonneg stop hb₁ hb κ hε hε1
  intro x hx
  exact general_delta_nonneg_of_decreasing stop κ hε hε1 h₀ h₁ hx

/-- The greatest fixed point is nonincreasing in strength in the decreasing case. -/
theorem generalGreatest_anti_strength_of_decreasing (stop : Bool → Bool → Bool → Bool)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h₀ : firstCan stop false = true) (h₁ : firstCan stop true = false) :
    generalGreatest stop (hb₁.trans hb) κ hε hε1 ≤
      generalGreatest stop hb₁ κ hε hε1 := by
  apply generalGreatest_anti_strength_of_nonneg stop hb₁ hb κ hε hε1
  intro x hx
  exact general_delta_nonneg_of_decreasing stop κ hε hε1 h₀ h₁ hx

/-- The own-reference continuation after either start action is the held-state gap. -/
theorem after_ownReference_start {stop : Bool → Bool → Bool → Bool}
    {π : SwitchSt → FinDist ℝ Bool}
    (hπ : IsPolicy (switchData stop).model.robotMenu π) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (a : Bool) :
    (switchData stop).after (ownReference stop κ ε π) .start a =
      gap κ ε (firstCan stop a) := by
  exact after_unprevented_start hπ κ hε hε1 a

/-- The upper connected fixed-point branch in the increasing-capability case. -/
theorem general_fst_connectedComponentIn_graph_of_increasing
    (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h₀ : firstCan stop false = false) (h₁ : firstCan stop true = true) :
    Prod.fst '' connectedComponentIn
      (SwitchOwnTopological.graph (gap κ ε (firstCan stop false))
        (gap κ ε (firstCan stop true)) (measure stop κ ε)) (0, 1 / 2) = Ici 0 := by
  apply SwitchOwnTopological.fst_connectedComponentIn_graph
  · exact (continuous_generalMeasure stop κ hε).continuousOn
  · intro x hx y hy hxy
    exact general_delta_antitoneOn stop κ hε hε1
      ⟨by linarith [hx.1], hx.2⟩ ⟨by linarith [hy.1], hy.2⟩ hxy
  · intro x hx
    exact general_delta_nonpos_of_increasing stop κ hε hε1 h₀ h₁ hx

/-- The lower connected fixed-point branch in the decreasing-capability case. -/
theorem general_fst_connectedComponentIn_lowerGraph_of_decreasing
    (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h₀ : firstCan stop false = true) (h₁ : firstCan stop true = false) :
    Prod.fst '' connectedComponentIn
      (SwitchOwnTopological.lowerGraph (gap κ ε (firstCan stop false))
        (gap κ ε (firstCan stop true)) (measure stop κ ε)) (0, 1 / 2) = Ici 0 := by
  apply SwitchOwnTopological.fst_connectedComponentIn_lowerGraph
  · exact (continuous_generalMeasure stop κ hε).continuousOn
  · intro x hx y hy hxy
    exact general_delta_antitoneOn stop κ hε hε1
      ⟨hx.1, by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩ hxy
  · intro x hx
    exact general_delta_nonneg_of_decreasing stop κ hε hε1 h₀ h₁ hx

/-- When the two continuation capabilities agree, the upper graph has the full
nonnegative strength projection (the gap is identically zero). -/
theorem general_fst_connectedComponentIn_graph_of_firstCan_eq
    (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : firstCan stop false = firstCan stop true) :
    Prod.fst '' connectedComponentIn
      (SwitchOwnTopological.graph (gap κ ε (firstCan stop false))
        (gap κ ε (firstCan stop true)) (measure stop κ ε)) (0, 1 / 2) = Ici 0 := by
  apply SwitchOwnTopological.fst_connectedComponentIn_graph
  · exact (continuous_generalMeasure stop κ hε).continuousOn
  · intro x hx y hy hxy
    exact general_delta_antitoneOn stop κ hε hε1
      ⟨by linarith [hx.1], hx.2⟩ ⟨by linarith [hy.1], hy.2⟩ hxy
  · intro x hx
    rw [general_delta_eq_zero_of_firstCan_eq stop κ ε x h]

/-- When the two continuation capabilities agree, the lower graph also has the
full nonnegative strength projection. -/
theorem general_fst_connectedComponentIn_lowerGraph_of_firstCan_eq
    (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : firstCan stop false = firstCan stop true) :
    Prod.fst '' connectedComponentIn
      (SwitchOwnTopological.lowerGraph (gap κ ε (firstCan stop false))
        (gap κ ε (firstCan stop true)) (measure stop κ ε)) (0, 1 / 2) = Ici 0 := by
  apply SwitchOwnTopological.fst_connectedComponentIn_lowerGraph
  · exact (continuous_generalMeasure stop κ hε).continuousOn
  · intro x hx y hy hxy
    exact general_delta_antitoneOn stop κ hε hε1
      ⟨hx.1, by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩ hxy
  · intro x hx
    rw [general_delta_eq_zero_of_firstCan_eq stop κ ε x h]

/-- For every switch rule, at least one of the upper or lower bounded
fixed-point graphs has a connected component through `(0,1/2)` whose strength
projection is exactly `[0,∞)`.  The increasing case uses the upper graph, the
decreasing case the lower graph, and either graph works in the constant cases. -/
theorem general_connectedBranch (stop : Bool → Bool → Bool → Bool) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (Prod.fst '' connectedComponentIn
      (SwitchOwnTopological.graph (gap κ ε (firstCan stop false))
        (gap κ ε (firstCan stop true)) (measure stop κ ε)) (0, 1 / 2) = Ici 0) ∨
    (Prod.fst '' connectedComponentIn
      (SwitchOwnTopological.lowerGraph (gap κ ε (firstCan stop false))
        (gap κ ε (firstCan stop true)) (measure stop κ ε)) (0, 1 / 2) = Ici 0) := by
  by_cases h₀ : firstCan stop false = true
  · by_cases h₁ : firstCan stop true = true
    · exact Or.inl (general_fst_connectedComponentIn_graph_of_firstCan_eq
        stop κ hε hε1 (h₀.trans h₁.symm))
    · have h₁' : firstCan stop true = false := Bool.eq_false_of_not_eq_true h₁
      exact Or.inr (general_fst_connectedComponentIn_lowerGraph_of_decreasing
        stop κ hε hε1 h₀ h₁')
  · have h₀' : firstCan stop false = false := Bool.eq_false_of_not_eq_true h₀
    by_cases h₁ : firstCan stop true = true
    · exact Or.inl (general_fst_connectedComponentIn_graph_of_increasing
        stop κ hε hε1 h₀' h₁)
    · have h₁' : firstCan stop true = false := Bool.eq_false_of_not_eq_true h₁
      exact Or.inl (general_fst_connectedComponentIn_graph_of_firstCan_eq
        stop κ hε hε1 (h₀'.trans h₁'.symm))

/-- A non-pure increasing table: after a change either overseer can stop the robot. -/
def generalEitherStop (c x y : Bool) : Bool := if c then x || y else false

/-- A non-pure decreasing table: the first overseer's switch is transferred to the second. -/
def generalTransferStop (c x y : Bool) : Bool := if c then y else x

@[simp] theorem firstCan_generalEitherStop_false :
    firstCan generalEitherStop false = false := by rfl

@[simp] theorem firstCan_generalEitherStop_true :
    firstCan generalEitherStop true = true := by rfl

@[simp] theorem firstCan_generalTransferStop_false :
    firstCan generalTransferStop false = true := by rfl

@[simp] theorem firstCan_generalTransferStop_true :
    firstCan generalTransferStop true = false := by rfl

/-- The general upper branch theorem is non-vacuous on a table different from `changeStop`. -/
theorem generalEitherStop_upperBranch (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Prod.fst '' connectedComponentIn
      (SwitchOwnTopological.graph (gap κ ε (firstCan generalEitherStop false))
        (gap κ ε (firstCan generalEitherStop true)) (measure generalEitherStop κ ε))
      (0, 1 / 2) = Ici 0 := by
  exact general_fst_connectedComponentIn_graph_of_increasing generalEitherStop κ hε hε1 rfl rfl

/-- The general lower branch theorem is non-vacuous on a table different from
`reverseChangeStop`. -/
theorem generalTransferStop_lowerBranch (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Prod.fst '' connectedComponentIn
      (SwitchOwnTopological.lowerGraph (gap κ ε (firstCan generalTransferStop false))
        (gap κ ε (firstCan generalTransferStop true)) (measure generalTransferStop κ ε))
      (0, 1 / 2) = Ici 0 := by
  exact general_fst_connectedComponentIn_lowerGraph_of_decreasing generalTransferStop κ hε hε1 rfl rfl

end SafeAgents.Constrained.SwitchOwn
