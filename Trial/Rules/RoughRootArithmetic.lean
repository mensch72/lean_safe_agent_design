import Trial.Rules.RoughExactSupremum
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Certified rational arithmetic around the exact scalar root

This file supplies numerical enclosures and sign lemmas for `yStar`.  It does
not assume or prove the global two-action upper bound.
-/

namespace SafeAgents.Rough.RootArithmetic

open Set
open SafeAgents.Rough.ExactSupremum

/-- A fourth-order exponential Taylor bound at `2 / 5`. -/
lemma exp_two_fifths_le : Real.exp (2 / 5) ≤ (373 / 250 : ℝ) := by
  have h := Real.exp_bound' (x := (2 / 5 : ℝ)) (by norm_num) (by norm_num)
    (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact h

/-- A rational upper bound for `exp (12 / 5)`, obtained from
`exp (12 / 5) = (exp 1)^2 * exp (2 / 5)`. -/
lemma exp_twelve_div_five_lt : Real.exp (12 / 5) < (110245 / 10000 : ℝ) := by
  have hdecomp : Real.exp (12 / 5) =
      (Real.exp 1) ^ 2 * Real.exp (2 / 5) := by
    rw [show (12 / 5 : ℝ) = 1 + 1 + 2 / 5 by norm_num,
      Real.exp_add, Real.exp_add]
    ring
  rw [hdecomp]
  calc
    (Real.exp 1) ^ 2 * Real.exp (2 / 5) ≤
        (2.7182818286 : ℝ) ^ 2 * (373 / 250 : ℝ) := by
      gcongr
      · exact Real.exp_one_lt_d9.le
      · exact exp_two_fifths_le
    _ < (110245 / 10000 : ℝ) := by norm_num

/-- The defining polynomial is negative at the rational point `2399 / 1000`. -/
lemma rootEq_2399_div_1000_neg : rootEq (2399 / 1000) < 0 := by
  have hmono : Real.exp (2399 / 1000) ≤ Real.exp (12 / 5) :=
    Real.exp_le_exp.mpr (by norm_num)
  have hupper := exp_twelve_div_five_lt
  have hpos := Real.exp_pos (2399 / 1000)
  norm_num [rootEq]
  nlinarith

/-- A certified rational lower endpoint for the exact root. -/
lemma two399_div_1000_lt_yStar : (2399 / 1000 : ℝ) < yStar := by
  by_contra h
  have hle : yStar ≤ (2399 / 1000 : ℝ) := le_of_not_gt h
  have hm := strictMonoOn_rootEq.monotoneOn
    (mem_Ici.mpr two_lt_yStar.le)
    (mem_Ici.mpr (show (2 : ℝ) ≤ 2399 / 1000 by norm_num)) hle
  rw [rootEq_yStar] at hm
  linarith [rootEq_2399_div_1000_neg]

/-- The certified rational enclosure `2.399 < yStar < 2.4`. -/
lemma yStar_rational_enclosure :
    (2399 / 1000 : ℝ) < yStar ∧ yStar < (12 / 5 : ℝ) :=
  ⟨two399_div_1000_lt_yStar, yStar_lt_twelve_div_five⟩

/-- The exact scalar cap lies strictly between `2399 / 2000` and `6 / 5`. -/
lemma yStar_half_rational_enclosure :
    (2399 / 2000 : ℝ) < yStar / 2 ∧ yStar / 2 < (6 / 5 : ℝ) := by
  constructor <;> linarith [yStar_rational_enclosure.1, yStar_rational_enclosure.2]

/-- The exact collapse threshold lies strictly between `399 / 4000` and `1 / 10`. -/
lemma collapseThreshold_rational_enclosure :
    (399 / 4000 : ℝ) < (yStar - 2) / 4 ∧ (yStar - 2) / 4 < (1 / 10 : ℝ) := by
  constructor <;> linarith [yStar_rational_enclosure.1, yStar_rational_enclosure.2]

/-- In particular, `β = 1 / 10` is strictly above the exact collapse threshold. -/
lemma collapseThreshold_lt_one_tenth : (yStar - 2) / 4 < (1 / 10 : ℝ) :=
  collapseThreshold_rational_enclosure.2

/-- Rational bounds for the exponential at the root, using
`exp (-yStar) = (yStar - 2) / (yStar + 2)`. -/
lemma exp_neg_yStar_rational_enclosure :
    (399 / 4399 : ℝ) < Real.exp (-yStar) ∧ Real.exp (-yStar) < (1 / 11 : ℝ) := by
  rw [exp_neg_yStar_eq]
  have hden : 0 < yStar + 2 := by linarith [two_lt_yStar]
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hden]
    nlinarith [yStar_rational_enclosure.1]
  · rw [div_lt_iff₀ hden]
    nlinarith [yStar_rational_enclosure.2]

/-- `rootEq` is strictly negative before the root on `[2, yStar)`. -/
lemma rootEq_neg_of_lt_yStar {y : ℝ} (hy : 2 ≤ y) (hyStar : y < yStar) :
    rootEq y < 0 := by
  have h := strictMonoOn_rootEq (mem_Ici.mpr hy) (mem_Ici.mpr two_lt_yStar.le) hyStar
  rwa [rootEq_yStar] at h

/-- `rootEq` is strictly positive after the root. -/
lemma rootEq_pos_of_yStar_lt {y : ℝ} (hyStar : yStar < y) : 0 < rootEq y := by
  have hy : 2 ≤ y := two_lt_yStar.le.trans hyStar.le
  have h := strictMonoOn_rootEq (mem_Ici.mpr two_lt_yStar.le) (mem_Ici.mpr hy) hyStar
  rwa [rootEq_yStar] at h

/-- A negative `rootEq` certificate at a point above two forces the point to lie
below `yStar`. -/
lemma lt_yStar_of_rootEq_neg {y : ℝ} (hy : 2 < y) (h : rootEq y < 0) : y < yStar := by
  by_contra hnot
  have hle : yStar ≤ y := le_of_not_gt hnot
  have hm := strictMonoOn_rootEq.monotoneOn
    (mem_Ici.mpr two_lt_yStar.le) (mem_Ici.mpr hy.le) hle
  rw [rootEq_yStar] at hm
  linarith

/-- A positive `rootEq` certificate at a point above two forces the point to lie
above `yStar`. -/
lemma yStar_lt_of_rootEq_pos {y : ℝ} (hy : 2 < y) (h : 0 < rootEq y) : yStar < y := by
  by_contra hnot
  have hle : y ≤ yStar := le_of_not_gt hnot
  have hm := strictMonoOn_rootEq.monotoneOn
    (mem_Ici.mpr hy.le) (mem_Ici.mpr two_lt_yStar.le) hle
  rw [rootEq_yStar] at hm
  linarith

/-- An exponential upper bound with a rational root-equation certificate. -/
lemma rootEq_neg_of_exp_upper {y E : ℝ} (hy : 2 < y)
    (h : Real.exp y < E) (hcert : E * (y - 2) ≤ y + 2) : rootEq y < 0 := by
  have hmul := mul_lt_mul_of_pos_right h (sub_pos.mpr hy)
  unfold rootEq
  linarith

/-- An exponential lower bound with a rational root-equation certificate. -/
lemma rootEq_pos_of_exp_lower {y E : ℝ} (hy : 2 < y)
    (h : E < Real.exp y) (hcert : y + 2 ≤ E * (y - 2)) : 0 < rootEq y := by
  have hmul := mul_lt_mul_of_pos_right h (sub_pos.mpr hy)
  unfold rootEq
  linarith

/-- Package an exponential upper certificate as a lower bound for `yStar`. -/
lemma lt_yStar_of_exp_upper {y E : ℝ} (hy : 2 < y)
    (h : Real.exp y < E) (hcert : E * (y - 2) ≤ y + 2) : y < yStar :=
  lt_yStar_of_rootEq_neg hy (rootEq_neg_of_exp_upper hy h hcert)

/-- Package an exponential lower certificate as an upper bound for `yStar`. -/
lemma yStar_lt_of_exp_lower {y E : ℝ} (hy : 2 < y)
    (h : E < Real.exp y) (hcert : y + 2 ≤ E * (y - 2)) : yStar < y :=
  yStar_lt_of_rootEq_pos hy (rootEq_pos_of_exp_lower hy h hcert)

/-- Fifth-order Taylor arithmetic gives an exponential upper certificate at
`2.39935 = 2 + 7987 / 20000`. -/
lemma exp_239935_lt : Real.exp (47987 / 20000) < (110161 / 10000 : ℝ) := by
  have hTaylor := Real.exp_bound' (x := (7987 / 20000 : ℝ)) (by norm_num) (by norm_num)
    (n := 5) (by norm_num)
  have hdecomp : Real.exp (47987 / 20000) =
      (Real.exp 1) ^ 2 * Real.exp (7987 / 20000) := by
    rw [show (47987 / 20000 : ℝ) = 1 + 1 + 7987 / 20000 by norm_num,
      Real.exp_add, Real.exp_add]
    ring
  rw [hdecomp]
  calc
    (Real.exp 1) ^ 2 * Real.exp (7987 / 20000) ≤
        (2.7182818286 : ℝ) ^ 2 *
          ((∑ m ∈ Finset.range 5, (7987 / 20000 : ℝ) ^ m / m.factorial) +
            (7987 / 20000 : ℝ) ^ 5 * (5 + 1) / (Nat.factorial 5 * 5)) := by
      gcongr
      · exact Real.exp_one_lt_d9.le
      · exact hTaylor
    _ < (110161 / 10000 : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Fifth-order Taylor arithmetic gives an exponential lower certificate at
`2.3994 = 2 + 1997 / 5000`. -/
lemma exp_23994_gt : (110158 / 10000 : ℝ) < Real.exp (11997 / 5000) := by
  have hTaylor := Real.sum_le_exp_of_nonneg
    (show (0 : ℝ) ≤ 1997 / 5000 by norm_num) 5
  have hdecomp : Real.exp (11997 / 5000) =
      (Real.exp 1) ^ 2 * Real.exp (1997 / 5000) := by
    rw [show (11997 / 5000 : ℝ) = 1 + 1 + 1997 / 5000 by norm_num,
      Real.exp_add, Real.exp_add]
    ring
  rw [hdecomp]
  calc
    (110158 / 10000 : ℝ) < (2.7182818283 : ℝ) ^ 2 *
        (∑ m ∈ Finset.range 5, (1997 / 5000 : ℝ) ^ m / m.factorial) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    _ ≤ (Real.exp 1) ^ 2 * Real.exp (1997 / 5000) := by
      gcongr
      exact Real.exp_one_gt_d9.le

/-- A substantially tighter certified enclosure: `2.39935 < yStar < 2.3994`. -/
lemma yStar_tight_rational_enclosure :
    (47987 / 20000 : ℝ) < yStar ∧ yStar < (11997 / 5000 : ℝ) := by
  constructor
  · apply lt_yStar_of_exp_upper (E := (110161 / 10000 : ℝ)) (by norm_num)
      exp_239935_lt
    norm_num
  · apply yStar_lt_of_exp_lower (E := (110158 / 10000 : ℝ)) (by norm_num)
      exp_23994_gt
    norm_num

/-- The tight root enclosure gives a tight enclosure for the exact scalar cap. -/
lemma yStar_half_tight_rational_enclosure :
    (47987 / 40000 : ℝ) < yStar / 2 ∧ yStar / 2 < (11997 / 10000 : ℝ) := by
  constructor <;> linarith [yStar_tight_rational_enclosure.1, yStar_tight_rational_enclosure.2]

/-- The tight root enclosure gives a tight enclosure for the collapse threshold. -/
lemma collapseThreshold_tight_rational_enclosure :
    (7987 / 80000 : ℝ) < (yStar - 2) / 4 ∧
      (yStar - 2) / 4 < (1997 / 20000 : ℝ) := by
  constructor <;> linarith [yStar_tight_rational_enclosure.1, yStar_tight_rational_enclosure.2]

/-- Tight rational bounds for `exp (-yStar)`, again using its exact rational
form at the root. -/
lemma exp_neg_yStar_tight_rational_enclosure :
    (7987 / 87987 : ℝ) < Real.exp (-yStar) ∧
      Real.exp (-yStar) < (1997 / 21997 : ℝ) := by
  rw [exp_neg_yStar_eq]
  have hden : 0 < yStar + 2 := by linarith [two_lt_yStar]
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hden]
    nlinarith [yStar_tight_rational_enclosure.1]
  · rw [div_lt_iff₀ hden]
    nlinarith [yStar_tight_rational_enclosure.2]

end SafeAgents.Rough.RootArithmetic
