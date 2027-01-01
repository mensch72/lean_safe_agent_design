import Trial.Rules.RoughCoordinateBridge
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Trial.Rules.RoughSharpCap

/-!
# The exact two-action scalar supremum

The scalar root is the unique solution in `(2, ∞)` of
`exp y * (y - 2) = y + 2`.  This file develops its elementary properties and
the boundary asymptotics of `pairValue`.
-/

namespace SafeAgents.Rough.ExactSupremum

open scoped Real Topology
open Set Filter
open SafeAgents.Rough SafeAgents.Rough.CoordinateBridge

/-- The equation whose root gives the exact two-action scalar supremum. -/
noncomputable def rootEq (y : ℝ) : ℝ := Real.exp y * (y - 2) - (y + 2)

lemma rootEq_two : rootEq 2 = -4 := by
  norm_num [rootEq]

/-- An eighth-order Taylor certificate for the numerical endpoint. -/
lemma eleven_lt_exp_twelve_div_five : (11 : ℝ) < Real.exp (12 / 5) := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 12 / 5 by norm_num) 9
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma rootEq_twelve_div_five_pos : 0 < rootEq (12 / 5) := by
  have h := eleven_lt_exp_twelve_div_five
  norm_num [rootEq] at *
  nlinarith

lemma continuous_rootEq : Continuous rootEq := by
  unfold rootEq
  fun_prop

/-- Existence of a root in the explicitly certified numerical interval. -/
lemma exists_rootEq_eq_zero :
    ∃ y : ℝ, y ∈ Icc (2 : ℝ) (12 / 5) ∧ rootEq y = 0 := by
  have hmem : (0 : ℝ) ∈ Icc (rootEq 2) (rootEq (12 / 5)) := by
    constructor
    · rw [rootEq_two]
      norm_num
    · exact rootEq_twelve_div_five_pos.le
  rcases intermediate_value_Icc (show (2 : ℝ) ≤ 12 / 5 by norm_num)
      continuous_rootEq.continuousOn hmem with ⟨y, hy, heq⟩
  exact ⟨y, hy, heq⟩

/-- The certified root, chosen once and for all. -/
noncomputable def yStar : ℝ := Classical.choose exists_rootEq_eq_zero

lemma yStar_mem : yStar ∈ Icc (2 : ℝ) (12 / 5) :=
  (Classical.choose_spec exists_rootEq_eq_zero).1

lemma rootEq_yStar : rootEq yStar = 0 :=
  (Classical.choose_spec exists_rootEq_eq_zero).2

lemma two_lt_yStar : 2 < yStar := by
  have hlo := yStar_mem.1
  have hne : yStar ≠ 2 := by
    intro h
    have hzero := rootEq_yStar
    rw [h, rootEq_two] at hzero
    norm_num at hzero
  exact lt_of_le_of_ne hlo (Ne.symm hne)

lemma yStar_lt_twelve_div_five : yStar < 12 / 5 := by
  have hhi := yStar_mem.2
  have hne : yStar ≠ 12 / 5 := by
    intro h
    have hzero := rootEq_yStar
    rw [h] at hzero
    exact rootEq_twelve_div_five_pos.ne' hzero
  exact lt_of_le_of_ne hhi hne

lemma hasDerivAt_rootEq (y : ℝ) :
    HasDerivAt rootEq (Real.exp y * (y - 1) - 1) y := by
  change HasDerivAt (fun y : ℝ => Real.exp y * (y - 2) - (y + 2))
    (Real.exp y * (y - 1) - 1) y
  convert ((Real.hasDerivAt_exp y).mul ((hasDerivAt_id y).sub_const 2)).sub
    ((hasDerivAt_id y).add_const 2) using 1
  · ext z
    simp
  · simp
    ring

lemma strictMonoOn_rootEq : StrictMonoOn rootEq (Ici 2) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 2) continuous_rootEq.continuousOn
  intro y hy
  rw [interior_Ici] at hy
  change 2 < y at hy
  rw [(hasDerivAt_rootEq y).deriv]
  have hexp : (1 : ℝ) < Real.exp y := Real.one_lt_exp_iff.mpr (by linarith [hy])
  have hfac : (1 : ℝ) ≤ y - 1 := by linarith [hy]
  have hmul : Real.exp y ≤ Real.exp y * (y - 1) := by
    nlinarith [Real.exp_pos y]
  linarith

/-- Uniqueness of the root in `(2, ∞)`. -/
lemma rootEq_eq_zero_unique {y : ℝ} (hy : 2 < y) (heq : rootEq y = 0) : y = yStar := by
  apply strictMonoOn_rootEq.injOn (mem_Ici.mpr hy.le) (mem_Ici.mpr two_lt_yStar.le)
  rw [heq, rootEq_yStar]

lemma yStar_half_lt_six_div_five : yStar / 2 < 6 / 5 := by
  linarith [yStar_lt_twelve_div_five]

/-- The exponential form of the defining root equation. -/
lemma exp_neg_yStar_eq : Real.exp (-yStar) = (yStar - 2) / (yStar + 2) := by
  have hzero := rootEq_yStar
  unfold rootEq at hzero
  rw [Real.exp_neg]
  field_simp [Real.exp_ne_zero, show yStar + 2 ≠ 0 by linarith [two_lt_yStar]]
  nlinarith

/-- The limiting first coefficient on the boundary path. -/
noncomputable def boundaryU (y : ℝ) : ℝ :=
  (1 + Real.exp (-y) * (1 + y)) / (1 + Real.exp (-y)) ^ 2

/-- The limiting scalar value on the boundary path (with the essential factor two). -/
noncomputable def boundaryValue (y : ℝ) : ℝ :=
  1 + 2 * Real.exp (-y) * (y - 1 - Real.exp (-y)) / (1 + Real.exp (-y)) ^ 2

lemma boundaryU_yStar : boundaryU yStar = (yStar + 2) / 4 := by
  rw [boundaryU, exp_neg_yStar_eq]
  have hy : yStar + 2 ≠ 0 := by linarith [two_lt_yStar]
  have hy0 : yStar ≠ 0 := by linarith [two_lt_yStar]
  field_simp [hy, hy0]
  ring

lemma boundaryValue_yStar : boundaryValue yStar = yStar / 2 := by
  rw [boundaryValue, exp_neg_yStar_eq]
  have hy : yStar + 2 ≠ 0 := by linarith [two_lt_yStar]
  have hy0 : yStar ≠ 0 := by linarith [two_lt_yStar]
  field_simp [hy, hy0]
  ring

lemma boundaryValue_eq_two_boundaryU_sub_one (y : ℝ) :
    boundaryValue y = 2 * boundaryU y - 1 := by
  unfold boundaryValue boundaryU
  have hden : (1 + Real.exp (-y)) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- A valid sequence of exponents tending to infinity. -/
noncomputable def tSeq (n : ℕ) : ℝ := (n : ℝ) + 3

/-- The boundary path, with `tSeq n * (1 - wSeq n) = yStar` exactly. -/
noncomputable def wSeq (n : ℕ) : ℝ := 1 - yStar / tSeq n

lemma tSeq_pos (n : ℕ) : 0 < tSeq n := by
  dsimp [tSeq]
  positivity

lemma tSeq_ne (n : ℕ) : tSeq n ≠ 0 := (tSeq_pos n).ne'

lemma wSeq_pos (n : ℕ) : 0 < wSeq n := by
  have ht : (3 : ℝ) ≤ tSeq n := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp [tSeq]
    linarith
  have hfrac : yStar / tSeq n < 1 := by
    rw [div_lt_one (tSeq_pos n)]
    linarith [yStar_lt_twelve_div_five]
  dsimp [wSeq]
  linarith

lemma wSeq_le_one (n : ℕ) : wSeq n ≤ 1 := by
  have hy : 0 ≤ yStar := by linarith [two_lt_yStar]
  dsimp [wSeq]
  have : 0 ≤ yStar / tSeq n := div_nonneg hy (tSeq_pos n).le
  linarith

lemma tSeq_mul_one_sub_wSeq (n : ℕ) : tSeq n * (1 - wSeq n) = yStar := by
  dsimp [wSeq]
  field_simp [tSeq_ne n]
  ring

lemma tendsto_tSeq : Tendsto tSeq atTop atTop := by
  exact tendsto_atTop_add_const_right atTop 3 tendsto_natCast_atTop_atTop

lemma tendsto_wSeq : Tendsto wSeq atTop (𝓝 1) := by
  have hdiv := tendsto_tSeq.const_div_atTop yStar
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h := hconst.sub hdiv
  unfold wSeq
  simpa using h

lemma tendsto_rpow_wSeq : Tendsto (fun n => wSeq n ^ tSeq n) atTop
    (𝓝 (Real.exp (-yStar))) := by
  have h := (Real.tendsto_one_add_div_rpow_exp (-yStar)).comp tendsto_tSeq
  convert h using 1
  ext n
  dsimp [wSeq]
  congr 2
  ring

/-- The power `wSeq n ^ tSeq n` on the boundary path. -/
noncomputable def aSeq (n : ℕ) : ℝ := wSeq n ^ tSeq n

lemma tendsto_aSeq : Tendsto aSeq atTop (𝓝 (Real.exp (-yStar))) := by
  unfold aSeq
  exact tendsto_rpow_wSeq

lemma tendsto_pairU_seq : Tendsto (fun n => pairU (tSeq n) (wSeq n)) atTop
    (𝓝 (boundaryU yStar)) := by
  have hconst (c : ℝ) : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
  have hA := tendsto_aSeq
  have hnum : Tendsto (fun n => 1 + aSeq n * (1 + yStar)) atTop
      (𝓝 (1 + Real.exp (-yStar) * (1 + yStar))) :=
    (hconst 1).add (hA.mul_const (1 + yStar))
  have hden : Tendsto (fun n => (1 + aSeq n) * (1 + wSeq n * aSeq n)) atTop
      (𝓝 ((1 + Real.exp (-yStar)) * (1 + 1 * Real.exp (-yStar)))) :=
    ((hconst 1).add hA).mul ((hconst 1).add (tendsto_wSeq.mul hA))
  have hden0 : (1 + Real.exp (-yStar)) * (1 + 1 * Real.exp (-yStar)) ≠ 0 := by
    positivity
  have hdiv := hnum.div hden hden0
  have hlimit : (1 + Real.exp (-yStar) * (1 + yStar)) /
      ((1 + Real.exp (-yStar)) * (1 + 1 * Real.exp (-yStar))) = boundaryU yStar := by
    unfold boundaryU
    ring
  rw [hlimit] at hdiv
  apply hdiv.congr'
  filter_upwards with n
  rw [RationalCap.pairU_eq_quotient (wSeq_pos n), tSeq_mul_one_sub_wSeq]
  rfl

lemma tendsto_pairValue_seq : Tendsto (fun n => pairValue (tSeq n) (wSeq n)) atTop
    (𝓝 (yStar / 2)) := by
  have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hsub := hconst.sub tendsto_pairU_seq
  have h := tendsto_pairU_seq.abs.add hsub.abs
  rw [boundaryU_yStar] at h
  rw [abs_of_pos (show 0 < (yStar + 2) / 4 by linarith [two_lt_yStar]),
    abs_of_neg (show 1 - (yStar + 2) / 4 < 0 by linarith [two_lt_yStar])] at h
  unfold pairValue
  convert h using 1 <;> ring

lemma pairValueSeq_mem (n : ℕ) : pairValue (tSeq n) (wSeq n) ∈ PairValueSet := by
  exact ⟨tSeq n, wSeq n, tSeq_pos n, wSeq_pos n, wSeq_le_one n, rfl⟩

lemma bddAbove_pairValueSet : BddAbove PairValueSet := by
  refine ⟨9 / 7, ?_⟩
  rintro v ⟨t, w, ht, hw, hw1, rfl⟩
  exact SharpCap.abs_pairU_add_abs_one_sub_pairU_le_ninths ht hw hw1

/-- The boundary path proves the sharp lower bound for the scalar supremum. -/
lemma yStar_half_le_sSup_pairValueSet : yStar / 2 ≤ sSup PairValueSet := by
  apply le_of_tendsto' tendsto_pairValue_seq
  intro n
  exact le_csSup bddAbove_pairValueSet (pairValueSeq_mem n)

lemma yStar_half_le_sSup_twoCoeffValueSet : yStar / 2 ≤ sSup TwoCoeffValueSet := by
  rw [← sSup_pairValueSet_eq_sSup_twoCoeffValueSet]
  exact yStar_half_le_sSup_pairValueSet

end SafeAgents.Rough.ExactSupremum
