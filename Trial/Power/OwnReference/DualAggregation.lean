import Trial.Power.OwnReference.AnyAggregationExtrema

/-!
# The min-of-two-affines dual of the "one is enough" aggregation

`anyCapability` takes the maximum of the two expected individual capabilities and
uses their endpoint disjunction in the continuation gaps.  This module studies
the previously undefined dual equation: it takes the minimum of the same two
affine functions and uses their endpoint conjunction.  This is not the existing
`togetherCapability`, which is affine and is defined using `bothCan`.

On the unit interval the mixed orientations again reduce to `x` and `1 - x`;
when the endpoints agree the exponent gap vanishes.  Consequently the dual
fixed-point equation is exactly a general-stop equation, and inherits least and
greatest fixed points and their strength comparative statics.
-/

namespace SafeAgents.Constrained.SwitchOwn.Aggregations

open SafeAgents.Constrained SafeAgents.Constrained.Proposal SafeAgents.FunctionalRules
open SafeAgents.Constrained.SwitchOwn SafeAgents.SwitchOwnTopological
open Set
open scoped Topology

variable {stop : Bool → Bool → Bool → Bool}

/-- The minimum of the two expected individual start capabilities. -/
noncomputable def dualCapability (stop : Bool → Bool → Bool → Bool) (x : ℝ) : ℝ :=
  min (secondCapability stop x) (capability stop x)

/-- The scalar own-reference measure for the min-of-two-affines equation. -/
noncomputable def dualMeasure (stop : Bool → Bool → Bool → Bool) (κ : ℕ) (ε : ℝ) :
    ℝ → ℝ :=
  fun x => scalarMeasure (dualCapability stop) κ ε x

/-- The fixed-point equation dual to `AnyFixedPoint`: minimum start capability
and conjunction of the two endpoint continuation capabilities. -/
def DualFixedPoint (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ) (ε x : ℝ) :
    Prop :=
  SwitchOwnTopological.FixedPoint b
    (gap κ ε (firstCan stop false && secondCan stop false))
    (gap κ ε (firstCan stop true && secondCan stop true))
    (dualMeasure stop κ ε) x

/-- The dual capability is below each individual capability and below the
maximum aggregation capability. -/
theorem dualCapability_le_secondCapability (stop : Bool → Bool → Bool → Bool) (x : ℝ) :
    dualCapability stop x ≤ secondCapability stop x :=
  min_le_left _ _

theorem dualCapability_le_capability (stop : Bool → Bool → Bool → Bool) (x : ℝ) :
    dualCapability stop x ≤ capability stop x :=
  min_le_right _ _

theorem dualCapability_le_anyCapability (stop : Bool → Bool → Bool → Bool) (x : ℝ) :
    dualCapability stop x ≤ anyCapability stop x := by
  exact (dualCapability_le_secondCapability stop x).trans (le_max_left _ _)

/-- The dual capability takes values in `[0,1]` on the unit interval. -/
theorem dualCapability_mem_Icc (stop : Bool → Bool → Bool → Bool) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : dualCapability stop x ∈ Icc (0 : ℝ) 1 := by
  have hsec := secondCapability_mem_Icc stop hx
  have hcap := capability_mem_Icc (stop := stop) hx
  refine ⟨le_min hsec.1 hcap.1, ?_⟩
  exact (dualCapability_le_secondCapability stop x).trans hsec.2

/-- The dual capability and its floored measure are continuous for a positive
floor. -/
theorem continuous_dualCapability (stop : Bool → Bool → Bool → Bool) :
    Continuous (dualCapability stop) := by
  unfold dualCapability secondCapability affineCapability capability
  fun_prop

theorem continuous_dualMeasure (stop : Bool → Bool → Bool → Bool) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) : Continuous (dualMeasure stop κ ε) := by
  unfold dualMeasure scalarMeasure
  have hbase : Continuous fun x => max ε (dualCapability stop x) :=
    continuous_const.max (continuous_dualCapability stop)
  have hinv : Continuous fun x => (max ε (dualCapability stop x))⁻¹ :=
    hbase.inv₀ fun x => (hε.trans_le (le_max_left _ _)).ne'
  exact (hinv.pow κ).sub continuous_const

/-- A larger capability gives a smaller floored scalar measure. -/
theorem scalarMeasure_le_of_capability_le {C D : ℝ → ℝ}
    (hCD : ∀ x, C x ≤ D x) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    scalarMeasure D κ ε x ≤ scalarMeasure C κ ε x := by
  unfold scalarMeasure
  have hmax : max ε (C x) ≤ max ε (D x) := max_le_max le_rfl (hCD x)
  have hpos : 0 < max ε (C x) := hε.trans_le (le_max_left _ _)
  have hinv : (max ε (D x))⁻¹ ≤ (max ε (C x))⁻¹ := inv_anti₀ hpos hmax
  have hnonneg : 0 ≤ (max ε (D x))⁻¹ :=
    inv_nonneg.2 (hε.le.trans (le_max_left _ _))
  have hpow : (max ε (D x))⁻¹ ^ κ ≤ (max ε (C x))⁻¹ ^ κ :=
    pow_le_pow_left₀ hnonneg hinv κ
  linarith

/-- The maximum aggregation has the smallest measure and the dual minimum
aggregation the largest one among these two equations. -/
theorem anyMeasure_le_dualMeasure (stop : Bool → Bool → Bool → Bool) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    anyMeasure stop κ ε x ≤ dualMeasure stop κ ε x := by
  unfold anyMeasure dualMeasure
  exact scalarMeasure_le_of_capability_le
    (fun y => dualCapability_le_anyCapability stop y) κ hε x

/-- Each individual affine capability also has measure below the dual measure. -/
theorem measure_le_dualMeasure (stop : Bool → Bool → Bool → Bool) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    measure stop κ ε x ≤ dualMeasure stop κ ε x := by
  unfold measure dualMeasure
  exact scalarMeasure_le_of_capability_le
    (fun y => dualCapability_le_capability stop y) κ hε x

theorem secondMeasure_le_dualMeasure (stop : Bool → Bool → Bool → Bool) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    secondMeasure stop κ ε x ≤ dualMeasure stop κ ε x := by
  unfold secondMeasure dualMeasure
  exact scalarMeasure_le_of_capability_le
    (fun y => dualCapability_le_secondCapability stop y) κ hε x

/-- The dual measure is nonnegative on the unit interval and never exceeds the
fully floored deficit. -/
theorem dualMeasure_nonneg (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ dualMeasure stop κ ε x := by
  exact scalarMeasure_nonneg hε hε1 (dualCapability_mem_Icc stop hx).2

theorem dualMeasure_le_fullDeficit (stop : Bool → Bool → Bool → Bool) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    dualMeasure stop κ ε x ≤ fullDeficit κ ε :=
  scalarMeasure_le_fullDeficit (dualCapability stop) κ hε

/-- Every real strength has a dual fixed point in the closed unit interval. -/
theorem exists_dualFixedPoint (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ Icc (0 : ℝ) 1, DualFixedPoint stop b κ ε x := by
  exact SwitchOwnTopological.exists_fixedPoint
    (continuous_dualMeasure stop κ hε).continuousOn

/-! ### Endpoint identities of the minimum -/

/-- In the increasing orientation both individual capabilities equal `1` at
`x = 1`, and at least one equals `x`; hence their minimum is `x` below one. -/
theorem dualCapability_eq_id_of_false_true
    (h0 : (firstCan stop false && secondCan stop false) = false)
    (h1 : (firstCan stop true && secondCan stop true) = true)
    {x : ℝ} (hx : x ≤ 1) :
    dualCapability stop x = x := by
  have hf1 : firstCan stop true = true := by
    cases h : firstCan stop true <;> simp_all
  have hs1 : secondCan stop true = true := by
    cases h : secondCan stop true <;> simp_all
  cases hf0 : firstCan stop false <;> cases hs0 : secondCan stop false
  · simp [dualCapability, secondCapability, capability, affineCapability, won,
      hf0, hs0, hf1, hs1]
  · simp [dualCapability, secondCapability, capability, affineCapability, won,
      hf0, hs0, hf1, hs1, min_eq_right hx]
  · simp [dualCapability, secondCapability, capability, affineCapability, won,
      hf0, hs0, hf1, hs1, min_eq_left hx]
  · simp [hf0, hs0] at h0

/-- In the decreasing orientation both individual capabilities equal `1` at
`x = 0`, and at least one equals `1 - x`; hence their minimum is `1 - x` on the
nonnegative axis. -/
theorem dualCapability_eq_one_sub_of_true_false
    (h0 : (firstCan stop false && secondCan stop false) = true)
    (h1 : (firstCan stop true && secondCan stop true) = false)
    {x : ℝ} (hx : 0 ≤ x) :
    dualCapability stop x = 1 - x := by
  have hsub : (1 : ℝ) - x ≤ 1 := by linarith
  have hf0 : firstCan stop false = true := by
    cases h : firstCan stop false <;> simp_all
  have hs0 : secondCan stop false = true := by
    cases h : secondCan stop false <;> simp_all
  cases hf1 : firstCan stop true <;> cases hs1 : secondCan stop true
  · simp [dualCapability, secondCapability, capability, affineCapability, won,
      hf0, hs0, hf1, hs1]
  · simp [dualCapability, secondCapability, capability, affineCapability, won,
      hf0, hs0, hf1, hs1, min_eq_right hsub]
  · simp [dualCapability, secondCapability, capability, affineCapability, won,
      hf0, hs0, hf1, hs1, min_eq_left hsub]
  · simp [hf1, hs1] at h1

/-- A one-overseer stop table with the conjunction of the two original
overseers' endpoint capabilities. -/
def dualStop (stop : Bool → Bool → Bool → Bool) (c x _ : Bool) : Bool :=
  (firstCan stop c && secondCan stop c) && x

@[simp] theorem firstCan_dualStop (stop : Bool → Bool → Bool → Bool) (c : Bool) :
    firstCan (dualStop stop) c = (firstCan stop c && secondCan stop c) := by
  change (dualStop stop c true false || dualStop stop c false false) =
    (firstCan stop c && secondCan stop c)
  cases h : (firstCan stop c && secondCan stop c) <;> simp [dualStop, h]

/-- The auxiliary general-stop capability is `x` in the increasing orientation. -/
theorem capability_dualStop_eq_id_of_false_true
    (h0 : (firstCan stop false && secondCan stop false) = false)
    (h1 : (firstCan stop true && secondCan stop true) = true) (x : ℝ) :
    capability (dualStop stop) x = x := by
  unfold capability
  rw [firstCan_dualStop, firstCan_dualStop]
  simp [won, h0, h1]

/-- The auxiliary general-stop capability is `1 - x` in the decreasing orientation. -/
theorem capability_dualStop_eq_one_sub_of_true_false
    (h0 : (firstCan stop false && secondCan stop false) = true)
    (h1 : (firstCan stop true && secondCan stop true) = false) (x : ℝ) :
    capability (dualStop stop) x = 1 - x := by
  unfold capability
  rw [firstCan_dualStop, firstCan_dualStop]
  simp [won, h0, h1]

/-- In the increasing orientation the dual and auxiliary measures agree below
one. -/
theorem dualMeasure_eq_measure_dualStop_of_false_true
    (h0 : (firstCan stop false && secondCan stop false) = false)
    (h1 : (firstCan stop true && secondCan stop true) = true)
    (κ : ℕ) {ε x : ℝ} (hx : x ≤ 1) :
    dualMeasure stop κ ε x = measure (dualStop stop) κ ε x := by
  unfold dualMeasure measure scalarMeasure
  rw [dualCapability_eq_id_of_false_true h0 h1 hx,
    capability_dualStop_eq_id_of_false_true h0 h1]

/-- In the decreasing orientation the dual and auxiliary measures agree on the
nonnegative axis. -/
theorem dualMeasure_eq_measure_dualStop_of_true_false
    (h0 : (firstCan stop false && secondCan stop false) = true)
    (h1 : (firstCan stop true && secondCan stop true) = false)
    (κ : ℕ) {ε x : ℝ} (hx : 0 ≤ x) :
    dualMeasure stop κ ε x = measure (dualStop stop) κ ε x := by
  unfold dualMeasure measure scalarMeasure
  rw [dualCapability_eq_one_sub_of_true_false h0 h1 hx,
    capability_dualStop_eq_one_sub_of_true_false h0 h1]

/-! ### Exact fixed-point reduction and extrema -/

/-- Equal endpoint capabilities make the dual exponent gap vanish identically. -/
theorem dual_delta_eq_zero_of_eq {κ : ℕ} {ε : ℝ}
    (h : (firstCan stop false && secondCan stop false) =
      (firstCan stop true && secondCan stop true)) (x : ℝ) :
    delta (gap κ ε (firstCan stop false && secondCan stop false))
      (gap κ ε (firstCan stop true && secondCan stop true))
      (dualMeasure stop κ ε) x = 0 := by
  unfold delta
  rw [h]
  ring

/-- If the two endpoint conjunctions agree, the unique dual fixed point is
`1/2` at every real strength. -/
theorem dualFixedPoint_iff_half_of_eq (stop : Bool → Bool → Bool → Bool)
    (b : ℝ) (κ : ℕ) (ε x : ℝ)
    (h : (firstCan stop false && secondCan stop false) =
      (firstCan stop true && secondCan stop true)) :
    DualFixedPoint stop b κ ε x ↔ x = 1 / 2 := by
  change x = SwitchOwnTopological.next b
    (gap κ ε (firstCan stop false && secondCan stop false))
    (gap κ ε (firstCan stop true && secondCan stop true))
    (dualMeasure stop κ ε) x ↔ x = 1 / 2
  rw [SwitchOwnTopological.next,
    dual_delta_eq_zero_of_eq (stop := stop) (κ := κ) (ε := ε) h x]
  norm_num

/-- At zero strength the dual equation has exactly the fixed point `1/2`. -/
theorem dualFixedPoint_zero_iff (stop : Bool → Bool → Bool → Bool) (κ : ℕ)
    (ε x : ℝ) : DualFixedPoint stop 0 κ ε x ↔ x = 1 / 2 := by
  exact SwitchOwnTopological.fixedPoint_zero_strength_iff

/-- Every dual fixed point lies in the closed unit interval. -/
theorem dualFixedPoint_mem_Icc {b : ℝ} {κ : ℕ} {ε x : ℝ}
    (hfix : DualFixedPoint stop b κ ε x) : x ∈ Icc (0 : ℝ) 1 := by
  have h := SwitchOwnTopological.fixedPoint_bounds hfix
  exact ⟨h.1.le, h.2.le⟩

/-- On the unit interval the dual equation is exactly the general-stop equation
for `dualStop`.  No affinity of the minimum capability is needed when the
endpoints agree, since then both exponent gaps vanish. -/
theorem dualFixedPoint_iff_general_dualStop (stop : Bool → Bool → Bool → Bool)
    (b : ℝ) (κ : ℕ) (ε x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    DualFixedPoint stop b κ ε x ↔ GeneralFixedPoint (dualStop stop) b κ ε x := by
  by_cases h0 : (firstCan stop false && secondCan stop false) = true
  · by_cases h1 : (firstCan stop true && secondCan stop true) = true
    · have heq : (firstCan stop false && secondCan stop false) =
          (firstCan stop true && secondCan stop true) := h0.trans h1.symm
      rw [dualFixedPoint_iff_half_of_eq stop b κ ε x heq]
      have hg : firstCan (dualStop stop) false = firstCan (dualStop stop) true := by
        simpa using h0.trans h1.symm
      rw [generalFixedPoint_iff_half_of_firstCan_eq (dualStop stop) κ ε x hg b]
    · have h1' : (firstCan stop true && secondCan stop true) = false :=
        Bool.eq_false_of_not_eq_true h1
      have hM : dualMeasure stop κ ε x = measure (dualStop stop) κ ε x :=
        dualMeasure_eq_measure_dualStop_of_true_false h0 h1' κ hx.1
      unfold DualFixedPoint GeneralFixedPoint SwitchOwnTopological.FixedPoint
        SwitchOwnTopological.next SwitchOwnTopological.delta
      rw [firstCan_dualStop, firstCan_dualStop, hM]
  · have h0' : (firstCan stop false && secondCan stop false) = false :=
      Bool.eq_false_of_not_eq_true h0
    by_cases h1 : (firstCan stop true && secondCan stop true) = true
    · have hM : dualMeasure stop κ ε x = measure (dualStop stop) κ ε x :=
        dualMeasure_eq_measure_dualStop_of_false_true h0' h1 κ hx.2
      unfold DualFixedPoint GeneralFixedPoint SwitchOwnTopological.FixedPoint
        SwitchOwnTopological.next SwitchOwnTopological.delta
      rw [firstCan_dualStop, firstCan_dualStop, hM]
    · have h1' : (firstCan stop true && secondCan stop true) = false :=
        Bool.eq_false_of_not_eq_true h1
      have heq : (firstCan stop false && secondCan stop false) =
          (firstCan stop true && secondCan stop true) := h0'.trans h1'.symm
      rw [dualFixedPoint_iff_half_of_eq stop b κ ε x heq]
      have hg : firstCan (dualStop stop) false = firstCan (dualStop stop) true := by
        simpa using h0'.trans h1'.symm
      rw [generalFixedPoint_iff_half_of_firstCan_eq (dualStop stop) κ ε x hg b]

/-- The least fixed point of the dual equation, transported from `dualStop`. -/
noncomputable def dualLeast (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ℝ :=
  generalLeast (dualStop stop) hb κ hε hε1

/-- The greatest fixed point of the dual equation, transported from `dualStop`. -/
noncomputable def dualGreatest (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ℝ :=
  generalGreatest (dualStop stop) hb κ hε hε1

theorem dualLeast_mem (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    dualLeast stop hb κ hε hε1 ∈ Icc (0 : ℝ) 1 := by
  exact generalLeast_mem (dualStop stop) hb κ hε hε1

theorem dualGreatest_mem (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    dualGreatest stop hb κ hε hε1 ∈ Icc (0 : ℝ) 1 := by
  exact generalGreatest_mem (dualStop stop) hb κ hε hε1

theorem dualLeast_fixedPoint (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    DualFixedPoint stop b κ ε (dualLeast stop hb κ hε hε1) := by
  apply (dualFixedPoint_iff_general_dualStop stop b κ ε _
    (dualLeast_mem stop hb κ hε hε1)).2
  exact generalLeast_fixedPoint (dualStop stop) hb κ hε hε1

theorem dualGreatest_fixedPoint (stop : Bool → Bool → Bool → Bool) {b : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    DualFixedPoint stop b κ ε (dualGreatest stop hb κ hε hε1) := by
  apply (dualFixedPoint_iff_general_dualStop stop b κ ε _
    (dualGreatest_mem stop hb κ hε hε1)).2
  exact generalGreatest_fixedPoint (dualStop stop) hb κ hε hε1

/-- `dualLeast` is below every fixed point of the dual equation. -/
theorem dualLeast_le_of_fixedPoint (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {y : ℝ}
    (hy : DualFixedPoint stop b κ ε y) :
    dualLeast stop hb κ hε hε1 ≤ y := by
  apply generalLeast_le_of_fixedPoint (dualStop stop) hb κ hε hε1
  exact (dualFixedPoint_iff_general_dualStop stop b κ ε y
    (dualFixedPoint_mem_Icc hy)).1 hy

/-- Every fixed point of the dual equation is below `dualGreatest`. -/
theorem le_dualGreatest_of_fixedPoint (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {y : ℝ}
    (hy : DualFixedPoint stop b κ ε y) :
    y ≤ dualGreatest stop hb κ hε hε1 := by
  apply le_generalGreatest_of_fixedPoint (dualStop stop) hb κ hε hε1
  exact (dualFixedPoint_iff_general_dualStop stop b κ ε y
    (dualFixedPoint_mem_Icc hy)).1 hy

/-- The dual equation has least and greatest fixed points at every nonnegative
strength. -/
theorem exists_least_dualFixedPoint (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ L : ℝ, DualFixedPoint stop b κ ε L ∧
      ∀ y : ℝ, DualFixedPoint stop b κ ε y → L ≤ y :=
  ⟨dualLeast stop hb κ hε hε1, dualLeast_fixedPoint stop hb κ hε hε1,
    fun _ hy => dualLeast_le_of_fixedPoint stop hb κ hε hε1 hy⟩

theorem exists_greatest_dualFixedPoint (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ G : ℝ, DualFixedPoint stop b κ ε G ∧
      ∀ y : ℝ, DualFixedPoint stop b κ ε y → y ≤ G :=
  ⟨dualGreatest stop hb κ hε hε1, dualGreatest_fixedPoint stop hb κ hε hε1,
    fun _ hy => le_dualGreatest_of_fixedPoint stop hb κ hε hε1 hy⟩

/-- At zero strength both extremal dual fixed points equal `1/2`. -/
theorem dualLeast_zero (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    dualLeast stop (show 0 ≤ (0 : ℝ) by norm_num) κ hε hε1 = 1 / 2 := by
  apply (dualFixedPoint_zero_iff stop κ ε _).1
  exact dualLeast_fixedPoint stop (by norm_num) κ hε hε1

theorem dualGreatest_zero (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    dualGreatest stop (show 0 ≤ (0 : ℝ) by norm_num) κ hε hε1 = 1 / 2 := by
  apply (dualFixedPoint_zero_iff stop κ ε _).1
  exact dualGreatest_fixedPoint stop (by norm_num) κ hε hε1

/-- With equal endpoint conjunctions both extrema are `1/2` at every
nonnegative strength. -/
theorem dualLeast_eq_half_of_eq (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : (firstCan stop false && secondCan stop false) =
      (firstCan stop true && secondCan stop true)) :
    dualLeast stop hb κ hε hε1 = 1 / 2 := by
  apply (dualFixedPoint_iff_half_of_eq stop b κ ε _ h).1
  exact dualLeast_fixedPoint stop hb κ hε hε1

theorem dualGreatest_eq_half_of_eq (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : (firstCan stop false && secondCan stop false) =
      (firstCan stop true && secondCan stop true)) :
    dualGreatest stop hb κ hε hε1 = 1 / 2 := by
  apply (dualFixedPoint_iff_half_of_eq stop b κ ε _ h).1
  exact dualGreatest_fixedPoint stop hb κ hε hε1

/-- In the increasing orientation both dual extrema are nondecreasing in
strength. -/
theorem dualLeast_mono_strength_of_false_true (stop : Bool → Bool → Bool → Bool)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : (firstCan stop false && secondCan stop false) = false)
    (h1 : (firstCan stop true && secondCan stop true) = true) :
    dualLeast stop hb₁ κ hε hε1 ≤ dualLeast stop (hb₁.trans hb) κ hε hε1 := by
  apply generalLeast_mono_strength_of_increasing (dualStop stop) hb₁ hb κ hε hε1
  · simpa using h0
  · simpa using h1

theorem dualGreatest_mono_strength_of_false_true (stop : Bool → Bool → Bool → Bool)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : (firstCan stop false && secondCan stop false) = false)
    (h1 : (firstCan stop true && secondCan stop true) = true) :
    dualGreatest stop hb₁ κ hε hε1 ≤ dualGreatest stop (hb₁.trans hb) κ hε hε1 := by
  apply generalGreatest_mono_strength_of_increasing (dualStop stop) hb₁ hb κ hε hε1
  · simpa using h0
  · simpa using h1

/-- In the decreasing orientation both dual extrema are nonincreasing in
strength. -/
theorem dualLeast_anti_strength_of_true_false (stop : Bool → Bool → Bool → Bool)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : (firstCan stop false && secondCan stop false) = true)
    (h1 : (firstCan stop true && secondCan stop true) = false) :
    dualLeast stop (hb₁.trans hb) κ hε hε1 ≤ dualLeast stop hb₁ κ hε hε1 := by
  apply generalLeast_anti_strength_of_decreasing (dualStop stop) hb₁ hb κ hε hε1
  · simpa using h0
  · simpa using h1

theorem dualGreatest_anti_strength_of_true_false (stop : Bool → Bool → Bool → Bool)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : (firstCan stop false && secondCan stop false) = true)
    (h1 : (firstCan stop true && secondCan stop true) = false) :
    dualGreatest stop (hb₁.trans hb) κ hε hε1 ≤ dualGreatest stop hb₁ κ hε hε1 := by
  apply generalGreatest_anti_strength_of_decreasing (dualStop stop) hb₁ hb κ hε hε1
  · simpa using h0
  · simpa using h1

end SafeAgents.Constrained.SwitchOwn.Aggregations
