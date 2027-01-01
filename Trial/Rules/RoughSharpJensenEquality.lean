import Trial.Rules.RoughPersonLevelSharp
import Trial.Rules.RoughPersonLevelRange

/-!
# Equality and endpoint cases for the sharp logarithmic Jensen gap

The two-point bound in `RoughPersonLevelSharp` is attained only at the canonical
weight.  More generally, a law supported in `[m, M]` attains the sharp bound only
when its support is contained in the two endpoints and its mean is the logarithmic
mean.  This file proves those equality statements and records the degenerate cases.
-/

namespace SafeAgents.SharpEquality

open SafeAgents
open SafeAgents.SharpTwoPoint

/-- A weighted two-point mean equal to the logarithmic mean determines the weight. -/
theorem eq_optimalWeight_of_weighted_mean_eq {m M q : ℝ} (_hm : 0 < m) (hM : m < M)
    (hmean : (1 - q) * m + q * M = logarithmicMean m M) :
    q = optimalWeight m M := by
  dsimp [optimalWeight]
  apply (eq_div_iff (sub_ne_zero.mpr hM.ne')).2
  linear_combination hmean

/-- A nonoptimal two-point mean gives a strictly smaller Jensen gap. -/
theorem weighted_log_gap_lt_optimal_of_mean_ne {m M q : ℝ} (hm : 0 < m) (hM : m < M)
    (hq0 : 0 ≤ q) (_hq1 : q ≤ 1)
    (hmean : (1 - q) * m + q * M ≠ logarithmicMean m M) :
    Real.log ((1 - q) * m + q * M) -
        ((1 - q) * Real.log m + q * Real.log M) < optimalLogGap m M := by
  have hx := logarithmicMean_pos hm hM
  have hqM : 0 ≤ q * (M - m) := mul_nonneg hq0 (sub_pos.mpr hM).le
  have hmean_lower : m ≤ (1 - q) * m + q * M := by
    rw [show (1 - q) * m + q * M = m + q * (M - m) by ring]
    linarith
  have hmeanpos : 0 < (1 - q) * m + q * M := hm.trans_le hmean_lower
  have hzne : ((1 - q) * m + q * M) / logarithmicMean m M ≠ 1 := by
    intro h
    apply hmean
    exact (div_eq_one_iff_eq hx.ne').1 h
  have htangent := Real.log_lt_sub_one_of_pos (div_pos hmeanpos hx) hzne
  rw [Real.log_div hmeanpos.ne' hx.ne'] at htangent
  have hdiv : ((1 - q) * m + q * M) / logarithmicMean m M =
      gapParameter m M + q * Real.log (M / m) := by
    rw [weighted_mean_eq_factor hm hM q]
    field_simp [hx.ne']
  have hchord : (1 - q) * Real.log m + q * Real.log M =
      Real.log m + q * Real.log (M / m) := by
    rw [log_ratio_eq hm hM]
    ring
  rw [hchord]
  dsimp only [optimalLogGap]
  have hlogt := log_gapParameter hm hM
  linarith

/-- Equality in the two-point bound characterizes the canonical optimal weight. -/
theorem weighted_log_gap_eq_optimal_iff {m M q : ℝ} (hm : 0 < m) (hM : m < M)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Real.log ((1 - q) * m + q * M) -
        ((1 - q) * Real.log m + q * Real.log M) = optimalLogGap m M ↔
      q = optimalWeight m M := by
  constructor
  · intro heq
    by_contra hq
    have hmean : (1 - q) * m + q * M ≠ logarithmicMean m M := by
      intro hmean
      exact hq (eq_optimalWeight_of_weighted_mean_eq hm hM hmean)
    have hlt := weighted_log_gap_lt_optimal_of_mean_ne hm hM hq0 hq1 hmean
    linarith
  · intro hq
    subst q
    exact weighted_log_gap_optimalWeight hm hM

/-- The logarithmic mean lies strictly above the lower endpoint. -/
theorem lt_logarithmicMean {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    m < logarithmicMean m M := by
  have hMpos : 0 < M := hm.trans hM
  have hratio : 1 < M / m := (one_lt_div hm).2 hM
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hMpos hm) hratio.ne'
  dsimp [logarithmicMean]
  apply (lt_div_iff₀ (log_ratio_pos hm hM)).2
  calc
    m * Real.log (M / m) < m * (M / m - 1) := mul_lt_mul_of_pos_left hlog hm
    _ = M - m := by field_simp [hm.ne']

/-- The logarithmic mean lies strictly below the upper endpoint. -/
theorem logarithmicMean_lt {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    logarithmicMean m M < M := by
  have hMpos : 0 < M := hm.trans hM
  have hratio : 1 < M / m := (one_lt_div hm).2 hM
  have hinvne : (M / m)⁻¹ ≠ 1 := inv_ne_one.mpr hratio.ne'
  have hinv := Real.log_lt_sub_one_of_pos (inv_pos.mpr (div_pos hMpos hm)) hinvne
  rw [Real.log_inv] at hinv
  have hlog : 1 - (M / m)⁻¹ < Real.log (M / m) := by linarith
  dsimp [logarithmicMean]
  apply (div_lt_iff₀ (log_ratio_pos hm hM)).2
  calc
    M - m = M * (1 - (M / m)⁻¹) := by field_simp [hm.ne', hMpos.ne']
    _ < M * Real.log (M / m) := mul_lt_mul_of_pos_left hlog hMpos

/-- The optimal weight is strictly between zero and one. -/
theorem optimalWeight_pos {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    0 < optimalWeight m M := by
  exact div_pos (sub_pos.mpr (lt_logarithmicMean hm hM)) (sub_pos.mpr hM)

/-- The optimal weight is strictly below one. -/
theorem optimalWeight_lt_one {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    optimalWeight m M < 1 := by
  apply (div_lt_one (sub_pos.mpr hM)).2
  have h := logarithmicMean_lt hm hM
  linarith

/-- The sharp gap is strictly positive for a nondegenerate positive interval. -/
theorem optimalLogGap_pos {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    0 < optimalLogGap m M := by
  have htne : gapParameter m M ≠ 1 := by
    intro ht
    have h := gapParameter_mul_logarithmicMean hm hM
    rw [ht, one_mul] at h
    exact (lt_logarithmicMean hm hM).ne h.symm
  have ht := Real.log_lt_sub_one_of_pos (gapParameter_pos hm hM) htne
  dsimp [optimalLogGap]
  linarith

/-- At the lower endpoint weight, the two-point Jensen gap is zero. -/
theorem weighted_log_gap_zero_weight_zero (m M : ℝ) :
    Real.log ((1 - (0 : ℝ)) * m + (0 : ℝ) * M) -
        ((1 - (0 : ℝ)) * Real.log m + (0 : ℝ) * Real.log M) = 0 := by
  simp

/-- At the upper endpoint weight, the two-point Jensen gap is zero. -/
theorem weighted_log_gap_zero_weight_one (m M : ℝ) :
    Real.log ((1 - (1 : ℝ)) * m + (1 : ℝ) * M) -
        ((1 - (1 : ℝ)) * Real.log m + (1 : ℝ) * Real.log M) = 0 := by
  simp

/-- A constant finite-support law has zero natural-log Jensen gap. -/
theorem expect_log_gap_const {α : Type} {law : Meas ℝ α} (hlaw : Meas.IsProb law)
    (c : ℝ) :
    Real.log (Meas.expect law (fun _ => c)) -
      Meas.expect law (fun _ => Real.log c) = 0 := by
  simp only [compound_expect_const, hlaw.2, mul_one, sub_self]

/-- If a random variable is constant on the support, its natural-log Jensen gap is zero. -/
theorem expect_log_gap_eq_zero_of_support_const {α : Type} {law : Meas ℝ α}
    (hlaw : Meas.IsProb law) {X : α → ℝ} {c : ℝ}
    (hX : ∀ a ∈ law.support, X a = c) :
    Real.log (Meas.expect law X) - Meas.expect law (fun a => Real.log (X a)) = 0 := by
  have hmean : Meas.expect law X = c := by
    calc
      Meas.expect law X = Meas.expect law (fun _ => c) := Meas.expect_congr hX
      _ = c := by simp only [compound_expect_const, hlaw.2, mul_one]
  have hlog : Meas.expect law (fun a => Real.log (X a)) = Real.log c := by
    calc
      Meas.expect law (fun a => Real.log (X a)) =
          Meas.expect law (fun _ => Real.log c) := Meas.expect_congr (fun a ha => by rw [hX a ha])
      _ = Real.log c := by simp only [compound_expect_const, hlaw.2, mul_one]
  rw [hmean, hlog, sub_self]

/-- The displayed formula for `optimalLogGap` is only for `m < M`: at `m = M`,
Lean's totalized divisions make its value `-1`, not the constant-law gap `0`. -/
theorem optimalLogGap_self (m : ℝ) : optimalLogGap m m = -1 := by
  simp [optimalLogGap, gapParameter, logarithmicMean]

/-- The affine chord of `Real.log` through `(m, log m)` and `(M, log M)`. -/
noncomputable def logChord (m M x : ℝ) : ℝ :=
  Real.log m + (x - m) / (M - m) * (Real.log M - Real.log m)

@[simp] theorem logChord_left (m M : ℝ) : logChord m M m = Real.log m := by
  simp [logChord]

theorem logChord_right {m M : ℝ} (hM : m < M) : logChord m M M = Real.log M := by
  have hden : M - m ≠ 0 := sub_ne_zero.mpr hM.ne'
  dsimp [logChord]
  rw [div_self hden]
  ring

/-- Strict concavity makes the chord strictly below `log` at an interior point. -/
theorem logChord_lt_log_of_interior {m M x : ℝ} (hm : 0 < m) (hM : m < M)
    (hx : m < x ∧ x < M) : logChord m M x < Real.log x := by
  have hMpos : 0 < M := hm.trans hM
  have hden : 0 < M - m := sub_pos.mpr hM
  let a := (M - x) / (M - m)
  let b := (x - m) / (M - m)
  have ha : 0 < a := div_pos (sub_pos.mpr hx.2) hden
  have hb : 0 < b := div_pos (sub_pos.mpr hx.1) hden
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp [hden.ne'] <;> ring
  have h := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.mpr hm) (Set.mem_Ioi.mpr hMpos)
    hM.ne ha hb hab
  have hmean : a • m + b • M = x := by
    dsimp [a, b]
    field_simp [hden.ne'] <;> ring
  have hchord : a • Real.log m + b • Real.log M = logChord m M x := by
    dsimp [a, b, logChord]
    field_simp [hden.ne'] <;> ring
  rw [hmean, hchord] at h
  exact h

/-- The logarithmic chord is a lower bound throughout the closed interval. -/
theorem logChord_le_log {m M x : ℝ} (hm : 0 < m) (hM : m < M)
    (hx : m ≤ x ∧ x ≤ M) : logChord m M x ≤ Real.log x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hxlower
  · exact (logChord_left m M).le
  rcases eq_or_lt_of_le hx.2 with rfl | hxupper
  · exact (logChord_right hM).le
  exact (logChord_lt_log_of_interior hm hM ⟨hxlower, hxupper⟩).le

/-- Expectation commutes with the affine logarithmic chord. -/
theorem expect_logChord {α : Type} {law : Meas ℝ α} (hlaw : Meas.IsProb law)
    {m M : ℝ} (X : α → ℝ) :
    Meas.expect law (fun a => logChord m M (X a)) =
      logChord m M (Meas.expect law X) := by
  let A := (Real.log M - Real.log m) / (M - m)
  let B := Real.log m - m * A
  have haffine (x : ℝ) : logChord m M x = A • x + B := by
    dsimp [logChord, A, B]
    ring
  simp_rw [haffine]
  rw [Meas.expect_add_fun, Meas.expect_smul_fun, compound_expect_const, hlaw.2]
  simp only [smul_eq_mul, mul_one]

/-- An interior support atom causes a strictly positive expectation loss against the chord. -/
theorem expect_logChord_lt_expect_log {α : Type} {law : Meas ℝ α}
    (hlaw : Meas.IsProb law) {m M : ℝ} (hm : 0 < m) (hM : m < M) {X : α → ℝ}
    (hX : ∀ a ∈ law.support, m ≤ X a ∧ X a ≤ M) {a : α} (ha : a ∈ law.support)
    (haint : m < X a ∧ X a < M) :
    Meas.expect law (fun i => logChord m M (X i)) <
      Meas.expect law (fun i => Real.log (X i)) := by
  classical
  have hsum : (∑ i ∈ law.support, law i * logChord m M (X i)) <
      ∑ i ∈ law.support, law i * Real.log (X i) := by
    apply Finset.sum_lt_sum
    · intro i hi
      exact mul_le_mul_of_nonneg_left (logChord_le_log hm hM (hX i hi)) (hlaw.1 i)
    · refine ⟨a, ha, ?_⟩
      have hwa : 0 < law a :=
        lt_of_le_of_ne (hlaw.1 a) (Ne.symm (Finsupp.mem_support_iff.1 ha))
      exact mul_lt_mul_of_pos_left (logChord_lt_log_of_interior hm hM haint) hwa
  simpa only [Meas.expect, Finsupp.sum, smul_eq_mul] using hsum

/-- The endpoint weight on `M` giving a prescribed mean `μ`. -/
noncomputable def weightOfMean (m M μ : ℝ) : ℝ := (μ - m) / (M - m)

theorem weighted_mean_weightOfMean {m M μ : ℝ} (hM : m < M) :
    (1 - weightOfMean m M μ) * m + weightOfMean m M μ * M = μ := by
  dsimp [weightOfMean]
  field_simp [sub_ne_zero.mpr hM.ne'] <;> ring

theorem weightOfMean_nonneg {m M μ : ℝ} (hM : m < M) (hμ : m ≤ μ) :
    0 ≤ weightOfMean m M μ := by
  exact div_nonneg (sub_nonneg.mpr hμ) (sub_pos.mpr hM).le

theorem weightOfMean_le_one {m M μ : ℝ} (hM : m < M) (hμ : μ ≤ M) :
    weightOfMean m M μ ≤ 1 := by
  dsimp [weightOfMean]
  apply (div_le_one (sub_pos.mpr hM)).2
  linarith

@[simp] theorem weightOfMean_logarithmicMean (m M : ℝ) :
    weightOfMean m M (logarithmicMean m M) = optimalWeight m M := rfl

theorem expect_weightOfMean_count {m M μ : ℝ} (hM : m < M) :
    Meas.expect (law (weightOfMean m M μ)) (count m M) = μ := by
  rw [expect_law]
  exact weighted_mean_weightOfMean hM

theorem expect_log_weightOfMean_count {m M μ : ℝ} (hM : m < M) :
    Meas.expect (law (weightOfMean m M μ)) (fun b => Real.log (count m M b)) =
      logChord m M μ := by
  rw [expect_law]
  simp only [count]
  dsimp [logChord, weightOfMean]
  field_simp [sub_ne_zero.mpr hM.ne'] <;> ring

/-- Any law with an interior support atom has gap strictly below the sharp constant. -/
theorem log_gap_lt_optimal_of_interior_support {α : Type} {law : Meas ℝ α}
    {m M : ℝ} (hm : 0 < m) (hM : m < M) (hlaw : Meas.IsProb law) {X : α → ℝ}
    (hX : ∀ a ∈ law.support, m ≤ X a ∧ X a ≤ M)
    (hint : ∃ a ∈ law.support, m < X a ∧ X a < M) :
    Real.log (Meas.expect law X) - Meas.expect law (fun a => Real.log (X a)) <
      optimalLogGap m M := by
  obtain ⟨a, ha, haint⟩ := hint
  have hmeanlower : m ≤ Meas.expect law X :=
    Meas.le_expect_of_isProb_on_support hlaw (fun i hi => (hX i hi).1)
  have hmeanupper : Meas.expect law X ≤ M :=
    Meas.expect_le_of_isProb_on_support hlaw (fun i hi => (hX i hi).2)
  let q := weightOfMean m M (Meas.expect law X)
  have hq0 : 0 ≤ q := weightOfMean_nonneg hM hmeanlower
  have hq1 : q ≤ 1 := weightOfMean_le_one hM hmeanupper
  have hstrict : logChord m M (Meas.expect law X) <
      Meas.expect law (fun i => Real.log (X i)) := by
    rw [← expect_logChord hlaw X]
    exact expect_logChord_lt_expect_log hlaw hm hM hX ha haint
  have hbound := weighted_log_gap_le_optimal (m := m) (M := M) (q := q) hm hM hq0 hq1
  have hmeanweighted : (1 - q) * m + q * M = Meas.expect law X := by
    dsimp [q]
    exact weighted_mean_weightOfMean hM
  have hlogweighted : (1 - q) * Real.log m + q * Real.log M =
      logChord m M (Meas.expect law X) := by
    dsimp [q]
    have h := expect_log_weightOfMean_count (m := m) (M := M)
      (μ := Meas.expect law X) hM
    rw [expect_law] at h
    simpa only [count] using h
  rw [hmeanweighted, hlogweighted] at hbound
  linarith

/-- On endpoint-supported laws, expected `log X` is exactly the chord at the mean. -/
theorem expect_log_eq_logChord_of_support_endpoints {α : Type} {law : Meas ℝ α}
    (hlaw : Meas.IsProb law) {m M : ℝ} (hM : m < M) {X : α → ℝ}
    (hends : ∀ a ∈ law.support, X a = m ∨ X a = M) :
    Meas.expect law (fun a => Real.log (X a)) =
      logChord m M (Meas.expect law X) := by
  rw [← expect_logChord hlaw X]
  apply Meas.expect_congr
  intro a ha
  rcases hends a ha with h | h
  · rw [h, logChord_left]
  · rw [h, logChord_right hM]

/-- For an endpoint-supported law, equality in the sharp bound is equivalent to
having logarithmic mean. -/
theorem log_gap_eq_optimal_iff_mean_of_support_endpoints {α : Type} {law : Meas ℝ α}
    {m M : ℝ} (hm : 0 < m) (hM : m < M) (hlaw : Meas.IsProb law) {X : α → ℝ}
    (hX : ∀ a ∈ law.support, m ≤ X a ∧ X a ≤ M)
    (hends : ∀ a ∈ law.support, X a = m ∨ X a = M) :
    Real.log (Meas.expect law X) - Meas.expect law (fun a => Real.log (X a)) =
        optimalLogGap m M ↔ Meas.expect law X = logarithmicMean m M := by
  have hmeanlower : m ≤ Meas.expect law X :=
    Meas.le_expect_of_isProb_on_support hlaw (fun i hi => (hX i hi).1)
  have hmeanupper : Meas.expect law X ≤ M :=
    Meas.expect_le_of_isProb_on_support hlaw (fun i hi => (hX i hi).2)
  let q := weightOfMean m M (Meas.expect law X)
  have hq0 : 0 ≤ q := weightOfMean_nonneg hM hmeanlower
  have hq1 : q ≤ 1 := weightOfMean_le_one hM hmeanupper
  have hmean : (1 - q) * m + q * M = Meas.expect law X := by
    dsimp [q]
    exact weighted_mean_weightOfMean hM
  have hlog : Meas.expect law (fun a => Real.log (X a)) =
      (1 - q) * Real.log m + q * Real.log M := by
    calc
      Meas.expect law (fun a => Real.log (X a)) =
          logChord m M (Meas.expect law X) :=
        expect_log_eq_logChord_of_support_endpoints hlaw hM hends
      _ = (1 - q) * Real.log m + q * Real.log M := by
        dsimp [q]
        have h := expect_log_weightOfMean_count (m := m) (M := M)
          (μ := Meas.expect law X) hM
        rw [expect_law] at h
        simpa only [count] using h.symm
  rw [hlog]
  constructor
  · intro heq
    have heq' : Real.log ((1 - q) * m + q * M) -
        ((1 - q) * Real.log m + q * Real.log M) = optimalLogGap m M := by
      rwa [hmean]
    have hq : q = optimalWeight m M :=
      (weighted_log_gap_eq_optimal_iff hm hM hq0 hq1).1 heq'
    rw [hq] at hmean
    exact hmean.symm.trans (weighted_mean_optimalWeight hm hM)
  · intro hμ
    have heq := weighted_log_gap_eq_optimal_of_mean (q := q) hm hM (hmean.trans hμ)
    rwa [hmean] at heq

/-- **General equality characterization.**  A finite probability law supported in
`[m,M]` attains the sharp gap exactly when all its support values are endpoints and
its mean is the logarithmic mean. -/
theorem log_gap_eq_optimal_iff {α : Type} {law : Meas ℝ α} {m M : ℝ}
    (hm : 0 < m) (hM : m < M) (hlaw : Meas.IsProb law) {X : α → ℝ}
    (hX : ∀ a ∈ law.support, m ≤ X a ∧ X a ≤ M) :
    Real.log (Meas.expect law X) - Meas.expect law (fun a => Real.log (X a)) =
        optimalLogGap m M ↔
      (∀ a ∈ law.support, X a = m ∨ X a = M) ∧
        Meas.expect law X = logarithmicMean m M := by
  constructor
  · intro heq
    have hends : ∀ a ∈ law.support, X a = m ∨ X a = M := by
      by_contra h
      push_neg at h
      obtain ⟨a, ha, hnem, hneM⟩ := h
      have hx := hX a ha
      have haint : m < X a ∧ X a < M := by
        constructor
        · exact lt_of_le_of_ne hx.1 (Ne.symm hnem)
        · exact lt_of_le_of_ne hx.2 hneM
      have hlt := log_gap_lt_optimal_of_interior_support hm hM hlaw hX ⟨a, ha, haint⟩
      linarith
    exact ⟨hends, (log_gap_eq_optimal_iff_mean_of_support_endpoints hm hM hlaw hX hends).1 heq⟩
  · rintro ⟨hends, hmean⟩
    exact (log_gap_eq_optimal_iff_mean_of_support_endpoints hm hM hlaw hX hends).2 hmean

/-- The canonical endpoint law attains the bound in expectation notation. -/
theorem expect_log_gap_optimalWeight {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    Real.log (Meas.expect (law (optimalWeight m M)) (count m M)) -
        Meas.expect (law (optimalWeight m M)) (fun b => Real.log (count m M b)) =
      optimalLogGap m M := by
  rw [expect_law, expect_law]
  exact weighted_log_gap_optimalWeight hm hM

/-- Among all endpoint laws, only the canonical optimal weight attains the bound. -/
theorem expect_log_gap_law_eq_optimal_iff {m M q : ℝ} (hm : 0 < m) (hM : m < M)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Real.log (Meas.expect (law q) (count m M)) -
        Meas.expect (law q) (fun b => Real.log (count m M b)) = optimalLogGap m M ↔
      q = optimalWeight m M := by
  rw [expect_law, expect_law]
  exact weighted_log_gap_eq_optimal_iff hm hM hq0 hq1

/-- The weighted mean equals the lower endpoint exactly at weight zero. -/
theorem weighted_mean_eq_lower_iff {m M q : ℝ} (hM : m < M) :
    (1 - q) * m + q * M = m ↔ q = 0 := by
  constructor
  · intro h
    have hprod : q * (M - m) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hprod with hq | hden
    · exact hq
    · exact absurd hden (sub_ne_zero.mpr hM.ne')
  · rintro rfl
    ring

/-- The weighted mean equals the upper endpoint exactly at weight one. -/
theorem weighted_mean_eq_upper_iff {m M q : ℝ} (hM : m < M) :
    (1 - q) * m + q * M = M ↔ q = 1 := by
  constructor
  · intro h
    have hprod : (q - 1) * (M - m) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hprod with hq | hden
    · exact sub_eq_zero.mp hq
    · exact absurd hden (sub_ne_zero.mpr hM.ne')
  · rintro rfl
    ring

/-- Neither endpoint law attains the positive sharp gap. -/
theorem weighted_log_gap_endpoint_lt_optimal {m M q : ℝ} (hm : 0 < m) (hM : m < M)
    (hq : q = 0 ∨ q = 1) :
    Real.log ((1 - q) * m + q * M) -
        ((1 - q) * Real.log m + q * Real.log M) < optimalLogGap m M := by
  rcases hq with rfl | rfl
  · rw [weighted_log_gap_zero_weight_zero]
    exact optimalLogGap_pos hm hM
  · rw [weighted_log_gap_zero_weight_one]
    exact optimalLogGap_pos hm hM

/-- On a degenerate interval every supported value is constant, so the gap is zero. -/
theorem expect_log_gap_eq_zero_of_degenerate_support {α : Type} {law : Meas ℝ α}
    (hlaw : Meas.IsProb law) {X : α → ℝ} {m : ℝ}
    (hX : ∀ a ∈ law.support, m ≤ X a ∧ X a ≤ m) :
    Real.log (Meas.expect law X) - Meas.expect law (fun a => Real.log (X a)) = 0 := by
  apply expect_log_gap_eq_zero_of_support_const hlaw (c := m)
  intro a ha
  exact le_antisymm (hX a ha).2 (hX a ha).1

/-- In particular, the totalized formula at `m = M` cannot serve as an upper bound. -/
theorem not_nonneg_optimalLogGap_self (m : ℝ) : ¬ 0 ≤ optimalLogGap m m := by
  rw [optimalLogGap_self]
  norm_num

end SafeAgents.SharpEquality
