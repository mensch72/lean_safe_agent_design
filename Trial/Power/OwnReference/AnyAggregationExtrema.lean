import Trial.Power.OwnReference.AnyAggregationFibres

/-!
# Extremal fixed points for the "one is enough" aggregation

The maximum of the two affine start capabilities is not affine in general.
Nevertheless, on the unit interval its fixed-point equation reduces to the
general-stop equation for the stop table whose first-overseer endpoint is the
disjunction of the two original endpoints.  In the mixed orientations the two
capabilities agree; when the endpoints agree, both equations have the unique
fixed point `1/2`.  The general-stop least and greatest fixed points therefore
give extremal fixed points for the maximum aggregation as well.
-/

namespace SafeAgents.Constrained.SwitchOwn.Aggregations

open SafeAgents.Constrained SafeAgents.Constrained.Proposal SafeAgents.FunctionalRules
open SafeAgents.Constrained.SwitchOwn SafeAgents.SwitchOwnTopological
open Set
open scoped Topology

variable {stop : Bool → Bool → Bool → Bool}

/-- A one-overseer stop table with the disjunction of the two original
overseers' endpoint capabilities. -/
def anyStop (stop : Bool → Bool → Bool → Bool) (c x _ : Bool) : Bool :=
  (firstCan stop c || secondCan stop c) && x

@[simp] theorem firstCan_anyStop (stop : Bool → Bool → Bool → Bool) (c : Bool) :
    firstCan (anyStop stop) c = (firstCan stop c || secondCan stop c) := by
  change (anyStop stop c true false || anyStop stop c false false) =
    (firstCan stop c || secondCan stop c)
  cases h : (firstCan stop c || secondCan stop c) <;> simp [anyStop, h]

/-- In the increasing orientation the auxiliary general-stop capability is `x`. -/
theorem capability_anyStop_eq_id_of_false_true
    (h0 : (firstCan stop false || secondCan stop false) = false)
    (h1 : (firstCan stop true || secondCan stop true) = true) (x : ℝ) :
    capability (anyStop stop) x = x := by
  unfold capability
  rw [firstCan_anyStop, firstCan_anyStop]
  simp [won, h0, h1]

/-- In the decreasing orientation the auxiliary general-stop capability is `1 - x`. -/
theorem capability_anyStop_eq_one_sub_of_true_false
    (h0 : (firstCan stop false || secondCan stop false) = true)
    (h1 : (firstCan stop true || secondCan stop true) = false) (x : ℝ) :
    capability (anyStop stop) x = 1 - x := by
  unfold capability
  rw [firstCan_anyStop, firstCan_anyStop]
  simp [won, h0, h1]

/-- In the increasing orientation the maximum and auxiliary measures agree on
the nonnegative axis. -/
theorem anyMeasure_eq_measure_anyStop_of_false_true
    (h0 : (firstCan stop false || secondCan stop false) = false)
    (h1 : (firstCan stop true || secondCan stop true) = true)
    (κ : ℕ) {ε x : ℝ} (hx : 0 ≤ x) :
    anyMeasure stop κ ε x = measure (anyStop stop) κ ε x := by
  unfold anyMeasure measure scalarMeasure
  rw [anyCapability_eq_id_of_false_true h0 h1 hx,
    capability_anyStop_eq_id_of_false_true h0 h1]

/-- In the decreasing orientation the maximum and auxiliary measures agree on
the sub-unit axis. -/
theorem anyMeasure_eq_measure_anyStop_of_true_false
    (h0 : (firstCan stop false || secondCan stop false) = true)
    (h1 : (firstCan stop true || secondCan stop true) = false)
    (κ : ℕ) {ε x : ℝ} (hx : x ≤ 1) :
    anyMeasure stop κ ε x = measure (anyStop stop) κ ε x := by
  unfold anyMeasure measure scalarMeasure
  rw [anyCapability_eq_one_sub_of_true_false h0 h1 hx,
    capability_anyStop_eq_one_sub_of_true_false h0 h1]

/-- Every fixed point of the maximum aggregation lies in the closed unit
interval. -/
theorem anyFixedPoint_mem_Icc {b : ℝ} {κ : ℕ} {ε x : ℝ}
    (hfix : AnyFixedPoint stop b κ ε x) : x ∈ Icc (0 : ℝ) 1 := by
  have h := SwitchOwnTopological.fixedPoint_bounds hfix
  exact ⟨h.1.le, h.2.le⟩

/-- On the unit interval the maximum-aggregation equation is exactly the
general-stop equation for `anyStop`.  No affinity of the maximum capability is
needed in the equal-endpoint case, since both exponent gaps vanish. -/
theorem anyFixedPoint_iff_general_anyStop (stop : Bool → Bool → Bool → Bool)
    (b : ℝ) (κ : ℕ) (ε x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    AnyFixedPoint stop b κ ε x ↔ GeneralFixedPoint (anyStop stop) b κ ε x := by
  by_cases h0 : (firstCan stop false || secondCan stop false) = true
  · by_cases h1 : (firstCan stop true || secondCan stop true) = true
    · have heq : (firstCan stop false || secondCan stop false) =
          (firstCan stop true || secondCan stop true) := h0.trans h1.symm
      rw [anyFixedPoint_iff_half_of_eq stop b κ ε x heq]
      have hg : firstCan (anyStop stop) false = firstCan (anyStop stop) true := by
        simpa using h0.trans h1.symm
      rw [generalFixedPoint_iff_half_of_firstCan_eq (anyStop stop) κ ε x hg b]
    · have h1' : (firstCan stop true || secondCan stop true) = false :=
        Bool.eq_false_of_not_eq_true h1
      have hM : anyMeasure stop κ ε x = measure (anyStop stop) κ ε x :=
        anyMeasure_eq_measure_anyStop_of_true_false h0 h1' κ hx.2
      unfold AnyFixedPoint GeneralFixedPoint SwitchOwnTopological.FixedPoint
        SwitchOwnTopological.next SwitchOwnTopological.delta
      rw [firstCan_anyStop, firstCan_anyStop, hM]
  · have h0' : (firstCan stop false || secondCan stop false) = false :=
      Bool.eq_false_of_not_eq_true h0
    by_cases h1 : (firstCan stop true || secondCan stop true) = true
    · have hM : anyMeasure stop κ ε x = measure (anyStop stop) κ ε x :=
        anyMeasure_eq_measure_anyStop_of_false_true h0' h1 κ hx.1
      unfold AnyFixedPoint GeneralFixedPoint SwitchOwnTopological.FixedPoint
        SwitchOwnTopological.next SwitchOwnTopological.delta
      rw [firstCan_anyStop, firstCan_anyStop, hM]
    · have h1' : (firstCan stop true || secondCan stop true) = false :=
        Bool.eq_false_of_not_eq_true h1
      have heq : (firstCan stop false || secondCan stop false) =
          (firstCan stop true || secondCan stop true) := h0'.trans h1'.symm
      rw [anyFixedPoint_iff_half_of_eq stop b κ ε x heq]
      have hg : firstCan (anyStop stop) false = firstCan (anyStop stop) true := by
        simpa using h0'.trans h1'.symm
      rw [generalFixedPoint_iff_half_of_firstCan_eq (anyStop stop) κ ε x hg b]

/-- The least fixed point of the maximum aggregation, transported from the
auxiliary general-stop equation. -/
noncomputable def anyLeast (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ℝ :=
  generalLeast (anyStop stop) hb κ hε hε1

/-- The greatest fixed point of the maximum aggregation, transported from the
auxiliary general-stop equation. -/
noncomputable def anyGreatest (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ℝ :=
  generalGreatest (anyStop stop) hb κ hε hε1

theorem anyLeast_mem (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    anyLeast stop hb κ hε hε1 ∈ Icc (0 : ℝ) 1 := by
  exact generalLeast_mem (anyStop stop) hb κ hε hε1

theorem anyGreatest_mem (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    anyGreatest stop hb κ hε hε1 ∈ Icc (0 : ℝ) 1 := by
  exact generalGreatest_mem (anyStop stop) hb κ hε hε1

/-- `anyLeast` is a fixed point of the original maximum-aggregation equation. -/
theorem anyLeast_fixedPoint (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    AnyFixedPoint stop b κ ε (anyLeast stop hb κ hε hε1) := by
  apply (anyFixedPoint_iff_general_anyStop stop b κ ε _
    (anyLeast_mem stop hb κ hε hε1)).2
  exact generalLeast_fixedPoint (anyStop stop) hb κ hε hε1

/-- `anyGreatest` is a fixed point of the original maximum-aggregation equation. -/
theorem anyGreatest_fixedPoint (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    AnyFixedPoint stop b κ ε (anyGreatest stop hb κ hε hε1) := by
  apply (anyFixedPoint_iff_general_anyStop stop b κ ε _
    (anyGreatest_mem stop hb κ hε hε1)).2
  exact generalGreatest_fixedPoint (anyStop stop) hb κ hε hε1

/-- `anyLeast` is below every fixed point of the original equation. -/
theorem anyLeast_le_of_fixedPoint (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {y : ℝ}
    (hy : AnyFixedPoint stop b κ ε y) :
    anyLeast stop hb κ hε hε1 ≤ y := by
  apply generalLeast_le_of_fixedPoint (anyStop stop) hb κ hε hε1
  exact (anyFixedPoint_iff_general_anyStop stop b κ ε y
    (anyFixedPoint_mem_Icc hy)).1 hy

/-- Every fixed point of the original equation is below `anyGreatest`. -/
theorem le_anyGreatest_of_fixedPoint (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {y : ℝ}
    (hy : AnyFixedPoint stop b κ ε y) :
    y ≤ anyGreatest stop hb κ hε hε1 := by
  apply le_generalGreatest_of_fixedPoint (anyStop stop) hb κ hε hε1
  exact (anyFixedPoint_iff_general_anyStop stop b κ ε y
    (anyFixedPoint_mem_Icc hy)).1 hy

/-- The maximum-aggregation equation has a least fixed point at every
nonnegative strength. -/
theorem exists_least_anyFixedPoint (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ L : ℝ, AnyFixedPoint stop b κ ε L ∧
      ∀ y : ℝ, AnyFixedPoint stop b κ ε y → L ≤ y :=
  ⟨anyLeast stop hb κ hε hε1, anyLeast_fixedPoint stop hb κ hε hε1,
    fun _ hy => anyLeast_le_of_fixedPoint stop hb κ hε hε1 hy⟩

/-- The maximum-aggregation equation has a greatest fixed point at every
nonnegative strength. -/
theorem exists_greatest_anyFixedPoint (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ G : ℝ, AnyFixedPoint stop b κ ε G ∧
      ∀ y : ℝ, AnyFixedPoint stop b κ ε y → y ≤ G :=
  ⟨anyGreatest stop hb κ hε hε1, anyGreatest_fixedPoint stop hb κ hε hε1,
    fun _ hy => le_anyGreatest_of_fixedPoint stop hb κ hε hε1 hy⟩

/-- At zero strength both extremal fixed points equal `1/2`. -/
theorem anyLeast_zero (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    anyLeast stop (show 0 ≤ (0 : ℝ) by norm_num) κ hε hε1 = 1 / 2 := by
  apply (anyFixedPoint_zero_iff stop κ ε _).1
  exact anyLeast_fixedPoint stop (by norm_num) κ hε hε1

theorem anyGreatest_zero (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    anyGreatest stop (show 0 ≤ (0 : ℝ) by norm_num) κ hε hε1 = 1 / 2 := by
  apply (anyFixedPoint_zero_iff stop κ ε _).1
  exact anyGreatest_fixedPoint stop (by norm_num) κ hε hε1

/-- When the endpoint capabilities agree, the least fixed point is `1/2` at
every nonnegative strength. -/
theorem anyLeast_eq_half_of_eq (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : (firstCan stop false || secondCan stop false) =
      (firstCan stop true || secondCan stop true)) :
    anyLeast stop hb κ hε hε1 = 1 / 2 := by
  apply (anyFixedPoint_iff_half_of_eq stop b κ ε _ h).1
  exact anyLeast_fixedPoint stop hb κ hε hε1

/-- When the endpoint capabilities agree, the greatest fixed point is `1/2` at
every nonnegative strength. -/
theorem anyGreatest_eq_half_of_eq (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : (firstCan stop false || secondCan stop false) =
      (firstCan stop true || secondCan stop true)) :
    anyGreatest stop hb κ hε hε1 = 1 / 2 := by
  apply (anyFixedPoint_iff_half_of_eq stop b κ ε _ h).1
  exact anyGreatest_fixedPoint stop hb κ hε hε1

/-- In the increasing orientation the least fixed point is nondecreasing in
strength. -/
theorem anyLeast_mono_strength_of_false_true (stop : Bool → Bool → Bool → Bool)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : (firstCan stop false || secondCan stop false) = false)
    (h1 : (firstCan stop true || secondCan stop true) = true) :
    anyLeast stop hb₁ κ hε hε1 ≤ anyLeast stop (hb₁.trans hb) κ hε hε1 := by
  apply generalLeast_mono_strength_of_increasing (anyStop stop) hb₁ hb κ hε hε1
  · simpa using h0
  · simpa using h1

/-- In the increasing orientation the greatest fixed point is nondecreasing in
strength. -/
theorem anyGreatest_mono_strength_of_false_true (stop : Bool → Bool → Bool → Bool)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : (firstCan stop false || secondCan stop false) = false)
    (h1 : (firstCan stop true || secondCan stop true) = true) :
    anyGreatest stop hb₁ κ hε hε1 ≤ anyGreatest stop (hb₁.trans hb) κ hε hε1 := by
  apply generalGreatest_mono_strength_of_increasing (anyStop stop) hb₁ hb κ hε hε1
  · simpa using h0
  · simpa using h1

/-- In the decreasing orientation the least fixed point is nonincreasing in
strength. -/
theorem anyLeast_anti_strength_of_true_false (stop : Bool → Bool → Bool → Bool)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : (firstCan stop false || secondCan stop false) = true)
    (h1 : (firstCan stop true || secondCan stop true) = false) :
    anyLeast stop (hb₁.trans hb) κ hε hε1 ≤ anyLeast stop hb₁ κ hε hε1 := by
  apply generalLeast_anti_strength_of_decreasing (anyStop stop) hb₁ hb κ hε hε1
  · simpa using h0
  · simpa using h1

/-- In the decreasing orientation the greatest fixed point is nonincreasing in
strength. -/
theorem anyGreatest_anti_strength_of_true_false (stop : Bool → Bool → Bool → Bool)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : (firstCan stop false || secondCan stop false) = true)
    (h1 : (firstCan stop true || secondCan stop true) = false) :
    anyGreatest stop (hb₁.trans hb) κ hε hε1 ≤ anyGreatest stop hb₁ κ hε hε1 := by
  apply generalGreatest_anti_strength_of_decreasing (anyStop stop) hb₁ hb κ hε hε1
  · simpa using h0
  · simpa using h1

/-- With equal endpoint capabilities the least fixed point is independent of
strength. -/
theorem anyLeast_strength_eq_of_eq (stop : Bool → Bool → Bool → Bool)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : (firstCan stop false || secondCan stop false) =
      (firstCan stop true || secondCan stop true)) :
    anyLeast stop hb₁ κ hε hε1 = anyLeast stop hb₂ κ hε hε1 := by
  rw [anyLeast_eq_half_of_eq stop hb₁ κ hε hε1 h,
    anyLeast_eq_half_of_eq stop hb₂ κ hε hε1 h]

/-- With equal endpoint capabilities the greatest fixed point is independent of
strength. -/
theorem anyGreatest_strength_eq_of_eq (stop : Bool → Bool → Bool → Bool)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : (firstCan stop false || secondCan stop false) =
      (firstCan stop true || secondCan stop true)) :
    anyGreatest stop hb₁ κ hε hε1 = anyGreatest stop hb₂ κ hε hε1 := by
  rw [anyGreatest_eq_half_of_eq stop hb₁ κ hε hε1 h,
    anyGreatest_eq_half_of_eq stop hb₂ κ hε hε1 h]

end SafeAgents.Constrained.SwitchOwn.Aggregations
