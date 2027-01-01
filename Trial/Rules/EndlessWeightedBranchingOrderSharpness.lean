import Trial.Rules.EndlessWeightedBranchingBanach
import Trial.Rules.EndlessLevelReadingDiscontinuous
import Mathlib.Order.FixedPoints
import Mathlib.Order.CompleteLatticeIntervals

/-!
# Order structure and sharpness at unit Lipschitz constant

This module separates two different boundary phenomena for weighted branching
rooms.  A monotone update has least and greatest fixed points in its invariant
box by Knaster--Tarski, even when it is not a contraction.  On the other hand,
the unit-bound estimate itself cannot be used to recover uniqueness: an explicit
one-room system has update equal to the identity and Lipschitz constant one.
-/

namespace SafeAgents.OpenHier.WeightedBranchingOrderSharpness

open Set Function
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.WeightedBranchingKernel
open SafeAgents.OpenHier.BranchingDynamics

/-- Fixed points of a weighted branching system restricted to its invariant box. -/
def weightedFixedPoints {ι : Type*} [Fintype ι] (φ : ℝ → ℝ)
    (e₀ e₁ e₂ : ι → ℝ) (P : ι → ι → ℝ) (r : ι → ℝ) (v : ℝ) : Set (ι → ℝ) :=
  {w | w ∈ branchBox (ι := ι) v ∧ BranchFixed φ e₀ e₁ e₂ P r v w}

/-! ### A one-room identity update at `K = 1` -/

/-- A probability-valued level law; its precise value cancels in the example. -/
noncomputable def identityΦ (_ : ℝ) : ℝ := 1 / 2

/-- The sole room has all its successor weight on itself. -/
def identityP : Unit → Unit → ℝ := fun _ _ => 1

/-- There is no terminal-edge weight in the identity example. -/
def identityR : Unit → ℝ := fun _ => 0

/-- All three discounts equal one. -/
noncomputable def identityDiscount (_ : Unit) : ℝ := 1

/-- The terminal edge value, chosen different from one so the box is nontrivial. -/
noncomputable def identityValue : ℝ := 2

/-- The weighted update of the one-room identity example. -/
noncomputable def identityMap (w : Unit → ℝ) : Unit → ℝ :=
  branchMap identityΦ identityDiscount identityDiscount identityDiscount
    identityP identityR identityValue w

/-- With unit discounts the scalar room update returns its outside value. -/
theorem selfRoomMap_unit_discounts (φ : ℝ → ℝ) (v w : ℝ) :
    selfRoomMap φ 1 1 1 v w = v := by
  simp only [selfRoomMap, roomValueMap, levelDiscount, mixedDiscount]
  ring

/-- The one-room weighted update is literally the identity, not merely nonexpansive. -/
theorem identityMap_eq_id (w : Unit → ℝ) : identityMap w = w := by
  funext i
  cases i
  simp [identityMap, branchMap, outside, identityP, identityR, identityDiscount,
    identityValue, selfRoomMap_unit_discounts]

/-- The successor and terminal weights are stochastic. -/
theorem identity_stochasticWeights : StochasticWeights identityP identityR := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    cases i
    cases j
    norm_num [identityP]
  · intro i
    cases i
    norm_num [identityR]
  · intro i
    cases i
    norm_num [identityP, identityR]

/-- The level law takes values in the unit interval. -/
theorem identityΦ_mem_Icc (x : ℝ) : identityΦ x ∈ Icc (0 : ℝ) 1 := by
  norm_num [identityΦ]

/-- A constant level law has Lipschitz constant zero after the level reading. -/
theorem identity_levelReadingLipschitz :
    LevelReadingLipschitzOn identityΦ identityValue 0 := by
  intro x _ y _
  simp [identityΦ]

/-- The kernel's per-room bound is exactly one in the identity example. -/
theorem identity_branchLip (i : Unit) :
    branchLip identityDiscount identityDiscount identityDiscount identityP
      identityValue 0 i = 1 := by
  cases i
  norm_num [branchLip, identityDiscount, identityP, identityValue]

/-- Every vector is a room-local fixed point of the identity example. -/
theorem identity_branchFixed (w : Unit → ℝ) :
    BranchFixed identityΦ identityDiscount identityDiscount identityDiscount
      identityP identityR identityValue w := by
  apply isFixedPt_branchMap_iff.1
  simpa only [identityMap, IsFixedPt] using identityMap_eq_id w

/-- The fixed-point set in the box is the whole box. -/
theorem identity_fixedPoints_eq_box :
    weightedFixedPoints identityΦ identityDiscount identityDiscount identityDiscount
      identityP identityR identityValue = branchBox (ι := Unit) identityValue := by
  ext w
  constructor
  · exact And.left
  · intro hw
    exact ⟨hw, identity_branchFixed w⟩

/-- The lower endpoint of the box is a fixed point. -/
theorem identity_one_mem_box :
    (fun _ : Unit => (1 : ℝ)) ∈ branchBox (ι := Unit) identityValue := by
  rw [mem_branchBox]
  intro i
  cases i
  norm_num [identityValue]

/-- The upper endpoint of the box is a fixed point. -/
theorem identity_two_mem_box :
    (fun _ : Unit => (2 : ℝ)) ∈ branchBox (ι := Unit) identityValue := by
  rw [mem_branchBox]
  intro i
  cases i
  norm_num [identityValue]

/-- The endpoints are distinct fixed points, so unit nonexpansiveness does not
imply uniqueness. -/
theorem identity_two_fixedPoints :
    ∃ w w' : Unit → ℝ,
      w ∈ weightedFixedPoints identityΦ identityDiscount identityDiscount identityDiscount
        identityP identityR identityValue ∧
      w' ∈ weightedFixedPoints identityΦ identityDiscount identityDiscount identityDiscount
        identityP identityR identityValue ∧ w ≠ w' := by
  refine ⟨fun _ => 1, fun _ => 2, ?_, ?_, ?_⟩
  · exact ⟨identity_one_mem_box, identity_branchFixed _⟩
  · exact ⟨identity_two_mem_box, identity_branchFixed _⟩
  · intro h
    have h' := congrFun h ()
    norm_num at h'

/-- Every Lipschitz constant for the identity update on its box is at least one. -/
theorem identity_one_le_lipschitzConstant {K : ℝ}
    (h : ∀ w w' : Unit → ℝ,
      w ∈ branchBox (ι := Unit) identityValue →
      w' ∈ branchBox (ι := Unit) identityValue →
      dist (branchMap identityΦ identityDiscount identityDiscount identityDiscount
        identityP identityR identityValue w)
        (branchMap identityΦ identityDiscount identityDiscount identityDiscount
          identityP identityR identityValue w') ≤ K * dist w w') :
    1 ≤ K := by
  have h' := h (fun _ => 1) (fun _ => 2) identity_one_mem_box identity_two_mem_box
  change dist (identityMap (fun _ : Unit => (1 : ℝ)))
    (identityMap (fun _ : Unit => (2 : ℝ))) ≤
      K * dist (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => (2 : ℝ)) at h'
  rw [identityMap_eq_id, identityMap_eq_id] at h'
  norm_num [dist_pi_const, Real.dist_eq] at h'
  exact h'

/-- Consequently no strict sup-norm contraction hypothesis holds for this system. -/
theorem identity_no_strict_contraction {K : ℝ} (hK : K < 1)
    (h : ∀ w w' : Unit → ℝ,
      w ∈ branchBox (ι := Unit) identityValue →
      w' ∈ branchBox (ι := Unit) identityValue →
      dist (branchMap identityΦ identityDiscount identityDiscount identityDiscount
        identityP identityR identityValue w)
        (branchMap identityΦ identityDiscount identityDiscount identityDiscount
          identityP identityR identityValue w') ≤ K * dist w w') :
    False :=
  (not_lt_of_ge (identity_one_le_lipschitzConstant h)) hK

/-- The least fixed point in the box is the constant-one vector. -/
theorem identity_isLeast_fixedPoint :
    IsLeast (weightedFixedPoints identityΦ identityDiscount identityDiscount identityDiscount
      identityP identityR identityValue) (fun _ : Unit => (1 : ℝ)) := by
  rw [identity_fixedPoints_eq_box]
  refine ⟨identity_one_mem_box, ?_⟩
  intro w hw i
  cases i
  exact (mem_branchBox.1 hw ()).1

/-- The greatest fixed point in the box is the constant-two vector. -/
theorem identity_isGreatest_fixedPoint :
    IsGreatest (weightedFixedPoints identityΦ identityDiscount identityDiscount identityDiscount
      identityP identityR identityValue) (fun _ : Unit => (2 : ℝ)) := by
  rw [identity_fixedPoints_eq_box]
  refine ⟨identity_two_mem_box, ?_⟩
  intro w hw i
  cases i
  exact (mem_branchBox.1 hw ()).2

/-! ### Knaster--Tarski fixed points on the branching box -/

/-- A vector in the branching box, with each coordinate bundled as a point of a
closed real interval.  Finite products of these intervals are complete lattices. -/
abbrev BranchBoxVector (ι : Type*) (v : ℝ) :=
  ι → Set.Icc (min (1 : ℝ) v) (max (1 : ℝ) v)

/-- Forget the coordinatewise interval proofs. -/
def boxValue {ι : Type*} {v : ℝ} (w : BranchBoxVector ι v) : ι → ℝ :=
  fun i => (w i).val

/-- Bundle a vector known to lie in the branching box. -/
def boxVector {ι : Type*} [Fintype ι] {v : ℝ} (w : ι → ℝ)
    (hw : w ∈ branchBox (ι := ι) v) : BranchBoxVector ι v :=
  fun i => ⟨w i, (mem_branchBox.1 hw) i⟩

/-- The underlying real vector of a bundled box vector lies in the branching box. -/
theorem boxValue_mem_branchBox {ι : Type*} [Fintype ι] {v : ℝ}
    (w : BranchBoxVector ι v) : boxValue w ∈ branchBox (ι := ι) v := by
  rw [mem_branchBox]
  intro i
  exact (w i).property

/-- Bundling and then forgetting a box vector returns the original vector. -/
theorem boxValue_boxVector {ι : Type*} [Fintype ι] {v : ℝ} {w : ι → ℝ}
    (hw : w ∈ branchBox (ι := ι) v) : boxValue (boxVector w hw) = w :=
  rfl

/-- A monotone weighted branching update has least and greatest fixed points in
its invariant box.  No strict contraction or continuity hypothesis is needed. -/
theorem exists_isLeast_isGreatest_weightedFixedPoints
    {ι : Type*} [Fintype ι] {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ}
    {P : ι → ι → ℝ} {r : ι → ℝ} {v : ℝ}
    (hmaps : MapsTo (branchMap φ e₀ e₁ e₂ P r v)
      (branchBox (ι := ι) v) (branchBox (ι := ι) v))
    (hmono : MonotoneOn (branchMap φ e₀ e₁ e₂ P r v) (branchBox (ι := ι) v)) :
    ∃ lo hi : ι → ℝ,
      IsLeast (weightedFixedPoints φ e₀ e₁ e₂ P r v) lo ∧
      IsGreatest (weightedFixedPoints φ e₀ e₁ e₂ P r v) hi := by
  letI : Fact (min (1 : ℝ) v ≤ max (1 : ℝ) v) := ⟨min_le_max⟩
  let F : BranchBoxVector ι v → BranchBoxVector ι v := fun w =>
    boxVector (branchMap φ e₀ e₁ e₂ P r v (boxValue w)) (hmaps (boxValue_mem_branchBox w))
  have hF : Monotone F := by
    intro w w' hww'
    intro i
    change branchMap φ e₀ e₁ e₂ P r v (boxValue w) i ≤
      branchMap φ e₀ e₁ e₂ P r v (boxValue w') i
    exact (hmono (boxValue_mem_branchBox w) (boxValue_mem_branchBox w')
      (fun j => hww' j)) i
  let H : BranchBoxVector ι v →o BranchBoxVector ι v := ⟨F, hF⟩
  let lo : ι → ℝ := boxValue H.lfp
  let hi : ι → ℝ := boxValue H.gfp
  have hlofix : IsFixedPt (branchMap φ e₀ e₁ e₂ P r v) lo := by
    change branchMap φ e₀ e₁ e₂ P r v lo = lo
    funext i
    have h := congrArg (fun z : BranchBoxVector ι v => (z i).val) H.map_lfp
    change branchMap φ e₀ e₁ e₂ P r v (boxValue H.lfp) i = (H.lfp i).val at h
    exact h
  have hifix : IsFixedPt (branchMap φ e₀ e₁ e₂ P r v) hi := by
    change branchMap φ e₀ e₁ e₂ P r v hi = hi
    funext i
    have h := congrArg (fun z : BranchBoxVector ι v => (z i).val) H.map_gfp
    change branchMap φ e₀ e₁ e₂ P r v (boxValue H.gfp) i = (H.gfp i).val at h
    exact h
  refine ⟨lo, hi, ?_, ?_⟩
  · refine ⟨⟨boxValue_mem_branchBox H.lfp, isFixedPt_branchMap_iff.1 hlofix⟩, ?_⟩
    intro w hw
    let ww : BranchBoxVector ι v := boxVector w hw.1
    have hwwfix : H ww = ww := by
      funext i
      apply Subtype.ext
      change branchMap φ e₀ e₁ e₂ P r v w i = w i
      exact hw.2 i
    have hle := H.lfp_le_fixed hwwfix
    intro i
    change (H.lfp i).val ≤ w i
    exact hle i
  · refine ⟨⟨boxValue_mem_branchBox H.gfp, isFixedPt_branchMap_iff.1 hifix⟩, ?_⟩
    intro w hw
    let ww : BranchBoxVector ι v := boxVector w hw.1
    have hwwfix : H ww = ww := by
      funext i
      apply Subtype.ext
      change branchMap φ e₀ e₁ e₂ P r v w i = w i
      exact hw.2 i
    have hle : ww ≤ H.gfp := H.le_gfp hwwfix.symm.le
    intro i
    change w i ≤ (H.gfp i).val
    exact hle i

/-! ### Monotonicity from the stochastic kernel -/

/-- Nonnegative successor weights make the outside value monotone in the room vector. -/
theorem outside_monotone {ι : Type*} [Fintype ι] {P : ι → ι → ℝ} {r : ι → ℝ}
    {v : ℝ} (hP : ∀ i j, 0 ≤ P i j) {w w' : ι → ℝ} (hww' : w ≤ w') (i : ι) :
    outside P r v w i ≤ outside P r v w' i := by
  unfold outside
  exact add_le_add
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hww' j) (hP i j)) le_rfl

/-- Equal staying discounts eliminate the own-value reading, leaving an affine
outside-value map.  Nonnegative leaving discounts and successor weights therefore
give a monotone weighted branching update on every branching box. -/
theorem branchMap_monotoneOn_of_staying_eq
    {ι : Type*} [Fintype ι] {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ}
    {P : ι → ι → ℝ} {r : ι → ℝ} {v : ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (he₀ : ∀ i, 0 ≤ e₀ i) (he₁ : ∀ i, e₁ i ≤ 1)
    (h12 : ∀ i, e₁ i = e₂ i) :
    MonotoneOn (branchMap φ e₀ e₁ e₂ P r v) (branchBox (ι := ι) v) := by
  have hAff := roomMapAffine_of_staying_eq φ e₀ e₁ e₂ h12
  intro w _ w' _ hww' i
  change selfRoomMap φ (e₀ i) (e₁ i) (e₂ i) (outside P r v w i) (w i) ≤
    selfRoomMap φ (e₀ i) (e₁ i) (e₂ i) (outside P r v w' i) (w' i)
  rw [hAff i, hAff i]
  have hout : outside P r v w i ≤ outside P r v w' i := outside_monotone hP hww' i
  have ha : 0 ≤ e₀ i / (2 - e₁ i) :=
    div_nonneg (he₀ i) (by linarith [he₁ i])
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hout 1) ha)

/-- The standard kernel hypotheses reduce the invariant-box obligation to
`branchMap_mem_branchBox`; monotonicity is the only additional order hypothesis. -/
theorem exists_isLeast_isGreatest_weightedFixedPoints_of_monotoneOn
    {ι : Type*} [Fintype ι] {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ}
    {P : ι → ι → ℝ} {r : ι → ℝ} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (he₀0 : ∀ i, 0 < e₀ i) (he₀1 : ∀ i, e₀ i ≤ 1)
    (he₁0 : ∀ i, 0 < e₁ i) (he₁1 : ∀ i, e₁ i ≤ 1)
    (he₂0 : ∀ i, 0 < e₂ i) (he₂1 : ∀ i, e₂ i ≤ 1)
    (hsw : StochasticWeights P r) (hv : 0 < v)
    (hmono : MonotoneOn (branchMap φ e₀ e₁ e₂ P r v) (branchBox (ι := ι) v)) :
    ∃ lo hi : ι → ℝ,
      IsLeast (weightedFixedPoints φ e₀ e₁ e₂ P r v) lo ∧
      IsGreatest (weightedFixedPoints φ e₀ e₁ e₂ P r v) hi :=
  exists_isLeast_isGreatest_weightedFixedPoints
    (fun _ hw => branchMap_mem_branchBox hφ he₀0 he₀1 he₁0 he₁1 he₂0 he₂1 hsw hv hw) hmono

/-- **Least and greatest solutions for equal staying discounts.**  This applies
to finite stochastic multi-successor systems even at unit Lipschitz constant;
it does not require the Banach strict-contraction hypothesis. -/
theorem exists_isLeast_isGreatest_weightedFixedPoints_of_staying_eq
    {ι : Type*} [Fintype ι] {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ}
    {P : ι → ι → ℝ} {r : ι → ℝ} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (he₀0 : ∀ i, 0 < e₀ i) (he₀1 : ∀ i, e₀ i ≤ 1)
    (he₁0 : ∀ i, 0 < e₁ i) (he₁1 : ∀ i, e₁ i ≤ 1)
    (he₂0 : ∀ i, 0 < e₂ i) (he₂1 : ∀ i, e₂ i ≤ 1)
    (hsw : StochasticWeights P r) (hv : 0 < v)
    (h12 : ∀ i, e₁ i = e₂ i) :
    ∃ lo hi : ι → ℝ,
      IsLeast (weightedFixedPoints φ e₀ e₁ e₂ P r v) lo ∧
      IsGreatest (weightedFixedPoints φ e₀ e₁ e₂ P r v) hi :=
  exists_isLeast_isGreatest_weightedFixedPoints_of_monotoneOn
    hφ he₀0 he₀1 he₁0 he₁1 he₂0 he₂1 hsw hv
    (branchMap_monotoneOn_of_staying_eq hsw.1 (fun i => (he₀0 i).le) he₁1 h12)

/-! ### A positive-feedback monotonicity criterion -/

/-- The scalar room value is monotone in its outside value. -/
theorem roomValueMap_mono_outside {e₀ outside outside' e : ℝ}
    (he₀ : 0 ≤ e₀) (he : e ≤ 1) (h : outside ≤ outside') :
    roomValueMap e₀ outside e ≤ roomValueMap e₀ outside' e := by
  unfold roomValueMap
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (two_sub_pos he).le
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right h 1) he₀

/-- Above the unit outside value, the scalar room value is monotone in the
staying discount.  This is the sign that creates positive level-reading feedback. -/
theorem roomValueMap_mono_discount_of_one_le {e₀ outside e e' : ℝ}
    (he₀ : 0 ≤ e₀) (hout : 1 ≤ outside) (he' : e' ≤ 1) (hee : e ≤ e') :
    roomValueMap e₀ outside e ≤ roomValueMap e₀ outside e' := by
  unfold roomValueMap
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_left (mul_nonneg he₀ (sub_nonneg.2 hout))
    (two_sub_pos he')
  linarith

/-- If the composed level reading increases and `e₂ ≤ e₁`, the staying discount
increases as well. -/
theorem levelDiscount_mono_of_reading_mono {φ : ℝ → ℝ} {e₁ e₂ own own' : ℝ}
    (h12 : e₂ ≤ e₁) (hq : φ (levelL 1 own) ≤ φ (levelL 1 own')) :
    levelDiscount φ e₁ e₂ own ≤ levelDiscount φ e₁ e₂ own' := by
  simp only [levelDiscount_eq_add]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hq (sub_nonneg.2 h12))

/-- Monotonicity of the scalar self-referential map when the outside value stays
above one and the own-value reading makes the staying discount increase. -/
theorem selfRoomMap_mono_of_one_le {φ : ℝ → ℝ} {e₀ e₁ e₂ outside outside' own own' : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (he₀ : 0 ≤ e₀) (he₁ : e₁ ≤ 1) (he₂ : e₂ ≤ 1)
    (hout : 1 ≤ outside) (hout' : outside ≤ outside')
    (hdisc : levelDiscount φ e₁ e₂ own ≤ levelDiscount φ e₁ e₂ own') :
    selfRoomMap φ e₀ e₁ e₂ outside own ≤ selfRoomMap φ e₀ e₁ e₂ outside' own' := by
  unfold selfRoomMap
  calc
    roomValueMap e₀ outside (levelDiscount φ e₁ e₂ own) ≤
        roomValueMap e₀ outside' (levelDiscount φ e₁ e₂ own) :=
      roomValueMap_mono_outside he₀ (levelDiscount_le_one hφ he₁ he₂) hout'
    _ ≤ roomValueMap e₀ outside' (levelDiscount φ e₁ e₂ own') :=
      roomValueMap_mono_discount_of_one_le he₀ (hout.trans hout')
        (levelDiscount_le_one hφ he₁ he₂) hdisc

/-- An antitone law in level coordinates gives a monotone reading in positive
room-value coordinates, because `levelL 1` reverses their order. -/
theorem monotoneOn_levelReading_of_antitone {φ : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hφ : Antitone φ) :
    MonotoneOn (fun x : ℝ => φ (levelL 1 x)) (Icc a b) := by
  intro x hx y hy hxy
  change φ (levelL 1 x) ≤ φ (levelL 1 y)
  apply hφ
  exact (SafeAgents.OpenHier.LevelReadingDiscontinuous.levelL_one_le_iff
    (ha.trans_le hy.1) (ha.trans_le hx.1)).2 hxy

/-- **Monotonicity from a monotone composed level reading.**  For edge value at
least one, nonnegative successor/leaving weights, `e₂ ≤ e₁`, and an own-value
increasing composed reading make the full multi-successor update monotone. -/
theorem branchMap_monotoneOn_of_reading_mono
    {ι : Type*} [Fintype ι] {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ}
    {P : ι → ι → ℝ} {r : ι → ℝ} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hsw : StochasticWeights P r)
    (he₀ : ∀ i, 0 ≤ e₀ i) (he₁ : ∀ i, e₁ i ≤ 1) (he₂ : ∀ i, e₂ i ≤ 1)
    (h12 : ∀ i, e₂ i ≤ e₁ i) (hv : 1 ≤ v)
    (hread : MonotoneOn (fun x : ℝ => φ (levelL 1 x)) (Icc (min 1 v) (max 1 v))) :
    MonotoneOn (branchMap φ e₀ e₁ e₂ P r v) (branchBox (ι := ι) v) := by
  intro w hw w' hw' hww' i
  change selfRoomMap φ (e₀ i) (e₁ i) (e₂ i) (outside P r v w i) (w i) ≤
    selfRoomMap φ (e₀ i) (e₁ i) (e₂ i) (outside P r v w' i) (w' i)
  have hi := outside_mem_Icc hsw hw i
  rw [min_eq_left hv] at hi
  have hout : 1 ≤ outside P r v w i := hi.1
  apply selfRoomMap_mono_of_one_le hφ (he₀ i) (he₁ i) (he₂ i) hout
    (outside_monotone hsw.1 hww' i)
  apply levelDiscount_mono_of_reading_mono (h12 i)
  exact hread ((mem_branchBox.1 hw) i) ((mem_branchBox.1 hw') i) (hww' i)

/-- An antitone level law is a concrete sufficient condition for the preceding
positive-feedback monotonicity theorem on a positive box above one. -/
theorem branchMap_monotoneOn_of_antitone
    {ι : Type*} [Fintype ι] {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ}
    {P : ι → ι → ℝ} {r : ι → ℝ} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hanti : Antitone φ)
    (hsw : StochasticWeights P r) (he₀ : ∀ i, 0 ≤ e₀ i)
    (he₁ : ∀ i, e₁ i ≤ 1) (he₂ : ∀ i, e₂ i ≤ 1)
    (h12 : ∀ i, e₂ i ≤ e₁ i) (hv0 : 0 < v) (hv : 1 ≤ v) :
    MonotoneOn (branchMap φ e₀ e₁ e₂ P r v) (branchBox (ι := ι) v) := by
  apply branchMap_monotoneOn_of_reading_mono hφ hsw he₀ he₁ he₂ h12 hv
  exact monotoneOn_levelReading_of_antitone (lt_min zero_lt_one hv0) hanti

/-- Least and greatest fixed points for an antitone level law in the positive
feedback regime.  This is a nonlinear alternative to the Banach contraction
route and remains valid when the best Lipschitz constant is one. -/
theorem exists_isLeast_isGreatest_weightedFixedPoints_of_antitone
    {ι : Type*} [Fintype ι] {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ}
    {P : ι → ι → ℝ} {r : ι → ℝ} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hanti : Antitone φ)
    (he₀0 : ∀ i, 0 < e₀ i) (he₀1 : ∀ i, e₀ i ≤ 1)
    (he₁0 : ∀ i, 0 < e₁ i) (he₁1 : ∀ i, e₁ i ≤ 1)
    (he₂0 : ∀ i, 0 < e₂ i) (he₂1 : ∀ i, e₂ i ≤ 1)
    (hsw : StochasticWeights P r) (hv0 : 0 < v) (hv : 1 ≤ v)
    (h12 : ∀ i, e₂ i ≤ e₁ i) :
    ∃ lo hi : ι → ℝ,
      IsLeast (weightedFixedPoints φ e₀ e₁ e₂ P r v) lo ∧
      IsGreatest (weightedFixedPoints φ e₀ e₁ e₂ P r v) hi :=
  exists_isLeast_isGreatest_weightedFixedPoints_of_monotoneOn
    hφ he₀0 he₀1 he₁0 he₁1 he₂0 he₂1 hsw hv0
    (branchMap_monotoneOn_of_antitone hφ hanti hsw (fun i => (he₀0 i).le)
      he₁1 he₂1 h12 hv0 hv)

end SafeAgents.OpenHier.WeightedBranchingOrderSharpness
