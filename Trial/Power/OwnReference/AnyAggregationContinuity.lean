import Trial.Power.OwnReference.AnyAggregationExtrema
import Mathlib.Topology.Order.LeftRightLim

/-!
# One-sided continuity of extreme own-reference fixed points

For a general stop rule, a nonpositive exponent gap makes the scalar map
nondecreasing in strength.  Closedness of the fixed-point graph then gives
left-continuity of the least selection and right-continuity of the greatest
selection.  A nonnegative gap reverses both the monotonicity and the continuous
sides.  The selections are totalised by `1 / 2` below zero strength so that the
statements concern ordinary functions on `ℝ`.
-/

namespace SafeAgents.Constrained.SwitchOwn

open SafeAgents.Constrained SafeAgents.Constrained.Proposal SafeAgents.FunctionalRules
open SafeAgents.SwitchOwnTopological
open Set Filter
open scoped Topology

/-- The least general-stop fixed point, totalised by `1 / 2` at negative strength. -/
noncomputable def generalLeastTotal (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ℝ :=
  if hb : 0 ≤ b then generalLeast stop hb κ hε hε1 else 1 / 2

/-- The greatest general-stop fixed point, totalised by `1 / 2` at negative strength. -/
noncomputable def generalGreatestTotal (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ℝ :=
  if hb : 0 ≤ b then generalGreatest stop hb κ hε hε1 else 1 / 2

theorem generalLeastTotal_of_nonneg (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    generalLeastTotal stop b κ hε hε1 = generalLeast stop hb κ hε hε1 := by
  rw [generalLeastTotal, dite_eq_left hb]

theorem generalGreatestTotal_of_nonneg (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    generalGreatestTotal stop b κ hε hε1 = generalGreatest stop hb κ hε hε1 := by
  rw [generalGreatestTotal, dite_eq_left hb]

/-- A joint limit of general-stop fixed points is again a fixed point. -/
theorem generalFixedPoint_of_tendsto_of_tendsto (stop : Bool → Bool → Bool → Bool)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) {ι : Type*} {l : Filter ι} [NeBot l]
    {bs xs : ι → ℝ} {b y : ℝ} (hb : Tendsto bs l (𝓝 b)) (hy : Tendsto xs l (𝓝 y))
    (hfix : ∀ᶠ i in l, GeneralFixedPoint stop (bs i) κ ε (xs i)) :
    GeneralFixedPoint stop b κ ε y := by
  exact SwitchOwnTopological.fixedPoint_of_tendsto_of_tendsto
    (continuous_generalMeasure stop κ hε).continuousAt hb hy hfix

/-- With a nonpositive exponent gap, the least selection is left-continuous at
every positive strength, without a uniqueness assumption. -/
theorem continuousWithinAt_generalLeastTotal_left_of_nonpos
    (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε b : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : 0 < b)
    (hδ : ∀ x ∈ Icc (0 : ℝ) 1,
      SwitchOwnTopological.delta (gap κ ε (firstCan stop false))
        (gap κ ε (firstCan stop true)) (measure stop κ ε) x ≤ 0) :
    ContinuousWithinAt (fun a : ℝ => generalLeastTotal stop a κ hε hε1) (Iio b) b := by
  have hbb : b / 2 < b := by linarith
  have hnonempty : (Ioo (b / 2) b).Nonempty := nonempty_Ioo.mpr hbb
  have ha0 {a : ℝ} (ha : a ∈ Ioo (b / 2) b) : 0 ≤ a := by linarith [ha.1]
  have hmono : MonotoneOn (fun a : ℝ => generalLeastTotal stop a κ hε hε1)
      (Ioo (b / 2) b) := by
    intro a ha c _ hac
    simp only [generalLeastTotal_of_nonneg stop (ha0 ha) κ hε hε1,
      generalLeastTotal_of_nonneg stop ((ha0 ha).trans hac) κ hε hε1]
    exact generalLeast_mono_strength_of_nonpos stop (ha0 ha) hac κ hε hε1 hδ
  have hbdd : BddAbove ((fun a : ℝ => generalLeastTotal stop a κ hε hε1) ''
      Ioo (b / 2) b) := by
    refine ⟨1, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    simp only [generalLeastTotal_of_nonneg stop (ha0 ha) κ hε hε1]
    exact (generalLeast_mem stop (ha0 ha) κ hε hε1).2
  have hlim : Tendsto (fun a : ℝ => generalLeastTotal stop a κ hε hε1) (𝓝[<] b)
      (𝓝 (sSup ((fun a : ℝ => generalLeastTotal stop a κ hε hε1) ''
        Ioo (b / 2) b))) :=
    MonotoneOn.tendsto_nhdsWithin_Ioo_left hnonempty hmono hbdd
  have hfix : ∀ᶠ a in 𝓝[<] b,
      GeneralFixedPoint stop a κ ε (generalLeastTotal stop a κ hε hε1) := by
    filter_upwards [Ioo_mem_nhdsLT hbb] with a ha
    simp only [generalLeastTotal_of_nonneg stop (ha0 ha) κ hε hε1]
    exact generalLeast_fixedPoint stop (ha0 ha) κ hε hε1
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[<] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfixlim : GeneralFixedPoint stop b κ ε
      (sSup ((fun a : ℝ => generalLeastTotal stop a κ hε hε1) '' Ioo (b / 2) b)) :=
    generalFixedPoint_of_tendsto_of_tendsto stop κ hε hb_tendsto hlim hfix
  have hle : sSup ((fun a : ℝ => generalLeastTotal stop a κ hε hε1) ''
      Ioo (b / 2) b) ≤ generalLeastTotal stop b κ hε hε1 := by
    simp only [generalLeastTotal_of_nonneg stop hb.le κ hε hε1]
    refine csSup_le (hnonempty.image _) ?_
    rintro z ⟨a, ha, rfl⟩
    simp only [generalLeastTotal_of_nonneg stop (ha0 ha) κ hε hε1]
    exact generalLeast_mono_strength_of_nonpos stop (ha0 ha) ha.2.le κ hε hε1 hδ
  have hge : generalLeastTotal stop b κ hε hε1 ≤
      sSup ((fun a : ℝ => generalLeastTotal stop a κ hε hε1) '' Ioo (b / 2) b) := by
    simp only [generalLeastTotal_of_nonneg stop hb.le κ hε hε1]
    exact generalLeast_le_of_fixedPoint stop hb.le κ hε hε1 hfixlim
  rwa [le_antisymm hle hge] at hlim

/-- With a nonpositive exponent gap, the greatest selection is right-continuous
at every nonnegative strength, without a uniqueness assumption. -/
theorem continuousWithinAt_generalGreatestTotal_right_of_nonpos
    (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε b : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : 0 ≤ b)
    (hδ : ∀ x ∈ Icc (0 : ℝ) 1,
      SwitchOwnTopological.delta (gap κ ε (firstCan stop false))
        (gap κ ε (firstCan stop true)) (measure stop κ ε) x ≤ 0) :
    ContinuousWithinAt (fun a : ℝ => generalGreatestTotal stop a κ hε hε1) (Ioi b) b := by
  have hbc : b < b + 1 := by linarith
  have hnonempty : (Ioo b (b + 1)).Nonempty := nonempty_Ioo.mpr hbc
  have ha0 {a : ℝ} (ha : a ∈ Ioo b (b + 1)) : 0 ≤ a := hb.trans ha.1.le
  have hmono : MonotoneOn (fun a : ℝ => generalGreatestTotal stop a κ hε hε1)
      (Ioo b (b + 1)) := by
    intro a ha c _ hac
    simp only [generalGreatestTotal_of_nonneg stop (ha0 ha) κ hε hε1,
      generalGreatestTotal_of_nonneg stop ((ha0 ha).trans hac) κ hε hε1]
    exact generalGreatest_mono_strength_of_nonpos stop (ha0 ha) hac κ hε hε1 hδ
  have hbdd : BddBelow ((fun a : ℝ => generalGreatestTotal stop a κ hε hε1) ''
      Ioo b (b + 1)) := by
    refine ⟨0, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    simp only [generalGreatestTotal_of_nonneg stop (ha0 ha) κ hε hε1]
    exact (generalGreatest_mem stop (ha0 ha) κ hε hε1).1
  have hlim : Tendsto (fun a : ℝ => generalGreatestTotal stop a κ hε hε1) (𝓝[>] b)
      (𝓝 (sInf ((fun a : ℝ => generalGreatestTotal stop a κ hε hε1) ''
        Ioo b (b + 1)))) :=
    MonotoneOn.tendsto_nhdsWithin_Ioo_right hnonempty hmono hbdd
  have hfix : ∀ᶠ a in 𝓝[>] b,
      GeneralFixedPoint stop a κ ε (generalGreatestTotal stop a κ hε hε1) := by
    filter_upwards [Ioo_mem_nhdsGT hbc] with a ha
    simp only [generalGreatestTotal_of_nonneg stop (ha0 ha) κ hε hε1]
    exact generalGreatest_fixedPoint stop (ha0 ha) κ hε hε1
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[>] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfixlim : GeneralFixedPoint stop b κ ε
      (sInf ((fun a : ℝ => generalGreatestTotal stop a κ hε hε1) '' Ioo b (b + 1))) :=
    generalFixedPoint_of_tendsto_of_tendsto stop κ hε hb_tendsto hlim hfix
  have hge : generalGreatestTotal stop b κ hε hε1 ≤
      sInf ((fun a : ℝ => generalGreatestTotal stop a κ hε hε1) '' Ioo b (b + 1)) := by
    simp only [generalGreatestTotal_of_nonneg stop hb κ hε hε1]
    refine le_csInf (hnonempty.image _) ?_
    rintro z ⟨a, ha, rfl⟩
    simp only [generalGreatestTotal_of_nonneg stop (ha0 ha) κ hε hε1]
    exact generalGreatest_mono_strength_of_nonpos stop hb ha.1.le κ hε hε1 hδ
  have hle : sInf ((fun a : ℝ => generalGreatestTotal stop a κ hε hε1) ''
      Ioo b (b + 1)) ≤ generalGreatestTotal stop b κ hε hε1 := by
    simp only [generalGreatestTotal_of_nonneg stop hb κ hε hε1]
    exact le_generalGreatest_of_fixedPoint stop hb κ hε hε1 hfixlim
  rwa [le_antisymm hle hge] at hlim

/-- With a nonnegative exponent gap, the least selection is right-continuous at
every nonnegative strength, without a uniqueness assumption. -/
theorem continuousWithinAt_generalLeastTotal_right_of_nonneg
    (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε b : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : 0 ≤ b)
    (hδ : ∀ x ∈ Icc (0 : ℝ) 1,
      0 ≤ SwitchOwnTopological.delta (gap κ ε (firstCan stop false))
        (gap κ ε (firstCan stop true)) (measure stop κ ε) x) :
    ContinuousWithinAt (fun a : ℝ => generalLeastTotal stop a κ hε hε1) (Ioi b) b := by
  have hbc : b < b + 1 := by linarith
  have hnonempty : (Ioo b (b + 1)).Nonempty := nonempty_Ioo.mpr hbc
  have ha0 {a : ℝ} (ha : a ∈ Ioo b (b + 1)) : 0 ≤ a := hb.trans ha.1.le
  have hanti : AntitoneOn (fun a : ℝ => generalLeastTotal stop a κ hε hε1)
      (Ioo b (b + 1)) := by
    intro a ha c _ hac
    simp only [generalLeastTotal_of_nonneg stop (ha0 ha) κ hε hε1,
      generalLeastTotal_of_nonneg stop ((ha0 ha).trans hac) κ hε hε1]
    exact generalLeast_anti_strength_of_nonneg stop (ha0 ha) hac κ hε hε1 hδ
  have hbdd : BddAbove ((fun a : ℝ => generalLeastTotal stop a κ hε hε1) ''
      Ioo b (b + 1)) := by
    refine ⟨1, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    simp only [generalLeastTotal_of_nonneg stop (ha0 ha) κ hε hε1]
    exact (generalLeast_mem stop (ha0 ha) κ hε hε1).2
  have hlim : Tendsto (fun a : ℝ => generalLeastTotal stop a κ hε hε1) (𝓝[>] b)
      (𝓝 (sSup ((fun a : ℝ => generalLeastTotal stop a κ hε hε1) ''
        Ioo b (b + 1)))) :=
    AntitoneOn.tendsto_nhdsWithin_Ioo_right hnonempty hanti hbdd
  have hfix : ∀ᶠ a in 𝓝[>] b,
      GeneralFixedPoint stop a κ ε (generalLeastTotal stop a κ hε hε1) := by
    filter_upwards [Ioo_mem_nhdsGT hbc] with a ha
    simp only [generalLeastTotal_of_nonneg stop (ha0 ha) κ hε hε1]
    exact generalLeast_fixedPoint stop (ha0 ha) κ hε hε1
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[>] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfixlim : GeneralFixedPoint stop b κ ε
      (sSup ((fun a : ℝ => generalLeastTotal stop a κ hε hε1) '' Ioo b (b + 1))) :=
    generalFixedPoint_of_tendsto_of_tendsto stop κ hε hb_tendsto hlim hfix
  have hle : sSup ((fun a : ℝ => generalLeastTotal stop a κ hε hε1) ''
      Ioo b (b + 1)) ≤ generalLeastTotal stop b κ hε hε1 := by
    simp only [generalLeastTotal_of_nonneg stop hb κ hε hε1]
    refine csSup_le (hnonempty.image _) ?_
    rintro z ⟨a, ha, rfl⟩
    simp only [generalLeastTotal_of_nonneg stop (ha0 ha) κ hε hε1]
    exact generalLeast_anti_strength_of_nonneg stop hb ha.1.le κ hε hε1 hδ
  have hge : generalLeastTotal stop b κ hε hε1 ≤
      sSup ((fun a : ℝ => generalLeastTotal stop a κ hε hε1) '' Ioo b (b + 1)) := by
    simp only [generalLeastTotal_of_nonneg stop hb κ hε hε1]
    exact generalLeast_le_of_fixedPoint stop hb κ hε hε1 hfixlim
  rwa [le_antisymm hle hge] at hlim

/-- With a nonnegative exponent gap, the greatest selection is left-continuous
at every positive strength, without a uniqueness assumption. -/
theorem continuousWithinAt_generalGreatestTotal_left_of_nonneg
    (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε b : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : 0 < b)
    (hδ : ∀ x ∈ Icc (0 : ℝ) 1,
      0 ≤ SwitchOwnTopological.delta (gap κ ε (firstCan stop false))
        (gap κ ε (firstCan stop true)) (measure stop κ ε) x) :
    ContinuousWithinAt (fun a : ℝ => generalGreatestTotal stop a κ hε hε1) (Iio b) b := by
  have hnonempty : (Ioo (0 : ℝ) b).Nonempty := nonempty_Ioo.mpr hb
  have hanti : AntitoneOn (fun a : ℝ => generalGreatestTotal stop a κ hε hε1)
      (Ioo 0 b) := by
    intro a ha c _ hac
    simp only [generalGreatestTotal_of_nonneg stop ha.1.le κ hε hε1,
      generalGreatestTotal_of_nonneg stop (ha.1.le.trans hac) κ hε hε1]
    exact generalGreatest_anti_strength_of_nonneg stop ha.1.le hac κ hε hε1 hδ
  have hbdd : BddBelow ((fun a : ℝ => generalGreatestTotal stop a κ hε hε1) ''
      Ioo 0 b) := by
    refine ⟨0, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    simp only [generalGreatestTotal_of_nonneg stop ha.1.le κ hε hε1]
    exact (generalGreatest_mem stop ha.1.le κ hε hε1).1
  have hlim : Tendsto (fun a : ℝ => generalGreatestTotal stop a κ hε hε1) (𝓝[<] b)
      (𝓝 (sInf ((fun a : ℝ => generalGreatestTotal stop a κ hε hε1) ''
        Ioo 0 b))) :=
    AntitoneOn.tendsto_nhdsWithin_Ioo_left hnonempty hanti hbdd
  have hfix : ∀ᶠ a in 𝓝[<] b,
      GeneralFixedPoint stop a κ ε (generalGreatestTotal stop a κ hε hε1) := by
    filter_upwards [Ioo_mem_nhdsLT hb] with a ha
    simp only [generalGreatestTotal_of_nonneg stop ha.1.le κ hε hε1]
    exact generalGreatest_fixedPoint stop ha.1.le κ hε hε1
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[<] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfixlim : GeneralFixedPoint stop b κ ε
      (sInf ((fun a : ℝ => generalGreatestTotal stop a κ hε hε1) '' Ioo 0 b)) :=
    generalFixedPoint_of_tendsto_of_tendsto stop κ hε hb_tendsto hlim hfix
  have hge : generalGreatestTotal stop b κ hε hε1 ≤
      sInf ((fun a : ℝ => generalGreatestTotal stop a κ hε hε1) '' Ioo 0 b) := by
    simp only [generalGreatestTotal_of_nonneg stop hb.le κ hε hε1]
    refine le_csInf (hnonempty.image _) ?_
    rintro z ⟨a, ha, rfl⟩
    simp only [generalGreatestTotal_of_nonneg stop ha.1.le κ hε hε1]
    exact generalGreatest_anti_strength_of_nonneg stop ha.1.le ha.2.le κ hε hε1 hδ
  have hle : sInf ((fun a : ℝ => generalGreatestTotal stop a κ hε hε1) ''
      Ioo 0 b) ≤ generalGreatestTotal stop b κ hε hε1 := by
    simp only [generalGreatestTotal_of_nonneg stop hb.le κ hε hε1]
    exact le_generalGreatest_of_fixedPoint stop hb.le κ hε hε1 hfixlim
  rwa [le_antisymm hle hge] at hlim

end SafeAgents.Constrained.SwitchOwn


namespace SafeAgents.Constrained.SwitchOwn.Aggregations

open SafeAgents.Constrained SafeAgents.Constrained.Proposal SafeAgents.FunctionalRules
open SafeAgents.Constrained.SwitchOwn SafeAgents.SwitchOwnTopological
open Set Filter
open scoped Topology

/-- The least max-aggregation fixed point, totalised by `1 / 2` at negative strength. -/
noncomputable def anyLeastTotal (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ℝ :=
  generalLeastTotal (anyStop stop) b κ hε hε1

/-- The greatest max-aggregation fixed point, totalised by `1 / 2` at negative strength. -/
noncomputable def anyGreatestTotal (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ℝ :=
  generalGreatestTotal (anyStop stop) b κ hε hε1

theorem anyLeastTotal_of_nonneg (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    anyLeastTotal stop b κ hε hε1 = anyLeast stop hb κ hε hε1 := by
  change generalLeastTotal (anyStop stop) b κ hε hε1 =
    generalLeast (anyStop stop) hb κ hε hε1
  exact generalLeastTotal_of_nonneg (anyStop stop) hb κ hε hε1

theorem anyGreatestTotal_of_nonneg (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    anyGreatestTotal stop b κ hε hε1 = anyGreatest stop hb κ hε hε1 := by
  change generalGreatestTotal (anyStop stop) b κ hε hε1 =
    generalGreatest (anyStop stop) hb κ hε hε1
  exact generalGreatestTotal_of_nonneg (anyStop stop) hb κ hε hε1

/-- The auxiliary `anyStop` gap is nonpositive in the increasing orientation. -/
theorem anyStop_delta_nonpos_of_false_true (stop : Bool → Bool → Bool → Bool)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : (firstCan stop false || secondCan stop false) = false)
    (h1 : (firstCan stop true || secondCan stop true) = true) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      SwitchOwnTopological.delta (gap κ ε (firstCan (anyStop stop) false))
        (gap κ ε (firstCan (anyStop stop) true)) (measure (anyStop stop) κ ε) x ≤ 0 := by
  intro x hx
  exact general_delta_nonpos_of_increasing (anyStop stop) κ hε hε1
    (by simpa using h0) (by simpa using h1) hx

/-- The auxiliary `anyStop` gap is nonnegative in the decreasing orientation. -/
theorem anyStop_delta_nonneg_of_true_false (stop : Bool → Bool → Bool → Bool)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : (firstCan stop false || secondCan stop false) = true)
    (h1 : (firstCan stop true || secondCan stop true) = false) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      0 ≤ SwitchOwnTopological.delta (gap κ ε (firstCan (anyStop stop) false))
        (gap κ ε (firstCan (anyStop stop) true)) (measure (anyStop stop) κ ε) x := by
  intro x hx
  exact general_delta_nonneg_of_decreasing (anyStop stop) κ hε hε1
    (by simpa using h0) (by simpa using h1) hx

/-- In the increasing orientation the least max-aggregation selection is
left-continuous at every positive strength. -/
theorem continuousWithinAt_anyLeastTotal_left_of_false_true
    (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε b : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : 0 < b)
    (h0 : (firstCan stop false || secondCan stop false) = false)
    (h1 : (firstCan stop true || secondCan stop true) = true) :
    ContinuousWithinAt (fun a : ℝ => anyLeastTotal stop a κ hε hε1) (Iio b) b := by
  change ContinuousWithinAt
    (fun a : ℝ => generalLeastTotal (anyStop stop) a κ hε hε1) (Iio b) b
  exact continuousWithinAt_generalLeastTotal_left_of_nonpos (anyStop stop) κ hε hε1 hb
    (anyStop_delta_nonpos_of_false_true stop κ hε hε1 h0 h1)

/-- In the increasing orientation the greatest max-aggregation selection is
right-continuous at every nonnegative strength. -/
theorem continuousWithinAt_anyGreatestTotal_right_of_false_true
    (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε b : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : 0 ≤ b)
    (h0 : (firstCan stop false || secondCan stop false) = false)
    (h1 : (firstCan stop true || secondCan stop true) = true) :
    ContinuousWithinAt (fun a : ℝ => anyGreatestTotal stop a κ hε hε1) (Ioi b) b := by
  change ContinuousWithinAt
    (fun a : ℝ => generalGreatestTotal (anyStop stop) a κ hε hε1) (Ioi b) b
  exact continuousWithinAt_generalGreatestTotal_right_of_nonpos (anyStop stop) κ hε hε1 hb
    (anyStop_delta_nonpos_of_false_true stop κ hε hε1 h0 h1)

/-- In the decreasing orientation the least max-aggregation selection is
right-continuous at every nonnegative strength. -/
theorem continuousWithinAt_anyLeastTotal_right_of_true_false
    (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε b : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : 0 ≤ b)
    (h0 : (firstCan stop false || secondCan stop false) = true)
    (h1 : (firstCan stop true || secondCan stop true) = false) :
    ContinuousWithinAt (fun a : ℝ => anyLeastTotal stop a κ hε hε1) (Ioi b) b := by
  change ContinuousWithinAt
    (fun a : ℝ => generalLeastTotal (anyStop stop) a κ hε hε1) (Ioi b) b
  exact continuousWithinAt_generalLeastTotal_right_of_nonneg (anyStop stop) κ hε hε1 hb
    (anyStop_delta_nonneg_of_true_false stop κ hε hε1 h0 h1)

/-- In the decreasing orientation the greatest max-aggregation selection is
left-continuous at every positive strength. -/
theorem continuousWithinAt_anyGreatestTotal_left_of_true_false
    (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε b : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hb : 0 < b)
    (h0 : (firstCan stop false || secondCan stop false) = true)
    (h1 : (firstCan stop true || secondCan stop true) = false) :
    ContinuousWithinAt (fun a : ℝ => anyGreatestTotal stop a κ hε hε1) (Iio b) b := by
  change ContinuousWithinAt
    (fun a : ℝ => generalGreatestTotal (anyStop stop) a κ hε hε1) (Iio b) b
  exact continuousWithinAt_generalGreatestTotal_left_of_nonneg (anyStop stop) κ hε hε1 hb
    (anyStop_delta_nonneg_of_true_false stop κ hε hε1 h0 h1)

/-- With equal endpoint capabilities the totalised least selection is constant. -/
theorem anyLeastTotal_eq_half_of_eq (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : (firstCan stop false || secondCan stop false) =
      (firstCan stop true || secondCan stop true)) :
    anyLeastTotal stop b κ hε hε1 = 1 / 2 := by
  by_cases hb : 0 ≤ b
  · rw [anyLeastTotal_of_nonneg stop hb κ hε hε1]
    exact anyLeast_eq_half_of_eq stop hb κ hε hε1 h
  · simp [anyLeastTotal, generalLeastTotal, hb]

/-- With equal endpoint capabilities the totalised greatest selection is constant. -/
theorem anyGreatestTotal_eq_half_of_eq (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : (firstCan stop false || secondCan stop false) =
      (firstCan stop true || secondCan stop true)) :
    anyGreatestTotal stop b κ hε hε1 = 1 / 2 := by
  by_cases hb : 0 ≤ b
  · rw [anyGreatestTotal_of_nonneg stop hb κ hε hε1]
    exact anyGreatest_eq_half_of_eq stop hb κ hε hε1 h
  · simp [anyGreatestTotal, generalGreatestTotal, hb]

/-- With equal endpoint capabilities the totalised least selection is continuous
everywhere, including at zero strength. -/
theorem continuousAt_anyLeastTotal_of_eq (stop : Bool → Bool → Bool → Bool)
    (κ : ℕ) {ε b : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : (firstCan stop false || secondCan stop false) =
      (firstCan stop true || secondCan stop true)) :
    ContinuousAt (fun a : ℝ => anyLeastTotal stop a κ hε hε1) b := by
  have heq : (fun a : ℝ => anyLeastTotal stop a κ hε hε1) = fun _ => (1 / 2 : ℝ) := by
    funext a
    exact anyLeastTotal_eq_half_of_eq stop a κ hε hε1 h
  rw [heq]
  exact continuous_const.continuousAt

/-- With equal endpoint capabilities the totalised greatest selection is continuous
everywhere, including at zero strength. -/
theorem continuousAt_anyGreatestTotal_of_eq (stop : Bool → Bool → Bool → Bool)
    (κ : ℕ) {ε b : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : (firstCan stop false || secondCan stop false) =
      (firstCan stop true || secondCan stop true)) :
    ContinuousAt (fun a : ℝ => anyGreatestTotal stop a κ hε hε1) b := by
  have heq : (fun a : ℝ => anyGreatestTotal stop a κ hε hε1) = fun _ => (1 / 2 : ℝ) := by
    funext a
    exact anyGreatestTotal_eq_half_of_eq stop a κ hε hε1 h
  rw [heq]
  exact continuous_const.continuousAt

end SafeAgents.Constrained.SwitchOwn.Aggregations
