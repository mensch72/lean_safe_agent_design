import Trial.Rules.RoughPersonLevelJensenTables
import Trial.Rules.RoughSharpJensenUniversal
import Trial.Rules.RoughSharpJensenEquality
import Trial.Rules.RoughSharpJensenRatio

/-!
# Minimality of the sharp uniform drift constants

The person-level table theorems accept an arbitrary uniform Jensen drift.  This
file proves that the canonical two-point constants are not merely sufficient:
they are the least possible uniform constants.  It also compares the resulting
per-step drift with the full level range used by the older range table.
-/

namespace SafeAgents.SharpTable

open SafeAgents

/-- A uniform natural-log gap bound holds exactly when it dominates the sharp
two-point constant. -/
theorem uniformLogGap_iff_optimalLogGap_le {m M G : ℝ}
    (hm : 0 < m) (hM : m < M) :
    UniformLogGap m M G ↔ SharpTwoPoint.optimalLogGap m M ≤ G := by
  constructor
  · intro h
    have hle := h (SharpTwoPoint.law (SharpTwoPoint.optimalWeight m M))
      (SharpUniversal.optimalWeight_law_isProb hm hM) (SharpTwoPoint.count m M)
      (fun b _ => SharpUniversal.count_mem_range hM b)
    rwa [SharpUniversal.expect_log_gap_optimalWeight hm hM] at hle
  · intro hG α μ hμ X hX
    exact (SharpUniversal.expect_log_gap_le_optimal hμ hm hM hX).trans hG

/-- The sharp natural-log constant is a uniform gap bound. -/
theorem uniformLogGap_optimal {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    UniformLogGap m M (SharpTwoPoint.optimalLogGap m M) :=
  (uniformLogGap_iff_optimalLogGap_le hm hM).2 le_rfl

/-- Every uniform natural-log gap bound dominates the sharp constant. -/
theorem optimalLogGap_le_of_uniformLogGap {m M G : ℝ}
    (hm : 0 < m) (hM : m < M) (h : UniformLogGap m M G) :
    SharpTwoPoint.optimalLogGap m M ≤ G :=
  (uniformLogGap_iff_optimalLogGap_le hm hM).1 h

/-- For positive `ζ`, a uniform additive-level gap bound holds exactly when it
dominates the sharp level drift. -/
theorem uniformLevelIGap_iff_sharpLevelDrift_le {ζ m M ρ : ℝ}
    (hζ : 0 < ζ) (hm : 0 < m) (hM : m < M) :
    UniformLevelIGap ζ m M ρ ↔ SharpRatio.sharpLevelDrift ζ m M ≤ ρ := by
  constructor
  · intro h
    have hle := h (SharpTwoPoint.law (SharpTwoPoint.optimalWeight m M))
      (SharpUniversal.optimalWeight_law_isProb hm hM) (SharpTwoPoint.count m M)
      (fun b _ => SharpUniversal.count_mem_range hM b)
    rwa [SharpRatio.expect_levelI_gap_optimalWeight hm hM] at hle
  · intro hρ α μ hμ X hX
    apply le_trans ?_ hρ
    simpa only [SharpRatio.sharpLevelDrift] using
      (SharpUniversal.expect_levelI_gap_le_optimal hμ hζ hm hM hX)

/-- The sharp level drift is a uniform additive-level gap bound for positive `ζ`. -/
theorem uniformLevelIGap_optimal {ζ m M : ℝ}
    (hζ : 0 < ζ) (hm : 0 < m) (hM : m < M) :
    UniformLevelIGap ζ m M (SharpRatio.sharpLevelDrift ζ m M) :=
  (uniformLevelIGap_iff_sharpLevelDrift_le hζ hm hM).2 le_rfl

/-- Every uniform additive-level gap bound dominates the sharp level drift. -/
theorem sharpLevelDrift_le_of_uniformLevelIGap {ζ m M ρ : ℝ}
    (hζ : 0 < ζ) (hm : 0 < m) (hM : m < M)
    (h : UniformLevelIGap ζ m M ρ) :
    SharpRatio.sharpLevelDrift ζ m M ≤ ρ :=
  (uniformLevelIGap_iff_sharpLevelDrift_le hζ hm hM).1 h

/-- The sharp gap is strictly smaller than the whole logarithmic range.  The
canonical optimizer has mean strictly below `M` and puts positive weight on `M`. -/
theorem optimalLogGap_lt_log_ratio {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    SharpTwoPoint.optimalLogGap m M < Real.log (M / m) := by
  let q := SharpTwoPoint.optimalWeight m M
  have hq : 0 < q := by
    dsimp [q]
    exact SharpEquality.optimalWeight_pos hm hM
  have hmean : (1 - q) * m + q * M = SharpTwoPoint.logarithmicMean m M := by
    dsimp [q]
    exact SharpTwoPoint.weighted_mean_optimalWeight hm hM
  have hmeanpos : 0 < (1 - q) * m + q * M := by
    rw [hmean]
    exact hm.trans (SharpEquality.lt_logarithmicMean hm hM)
  have hmeanlt : (1 - q) * m + q * M < M := by
    rw [hmean]
    exact SharpEquality.logarithmicMean_lt hm hM
  have hlogmean : Real.log ((1 - q) * m + q * M) < Real.log M :=
    Real.log_lt_log hmeanpos hmeanlt
  have hlogmM : Real.log m < Real.log M := Real.log_lt_log hm hM
  have hweighted : Real.log m < (1 - q) * Real.log m + q * Real.log M := by
    calc
      Real.log m = (1 - q) * Real.log m + q * Real.log m := by ring
      _ < (1 - q) * Real.log m + q * Real.log M :=
        add_lt_add_right (mul_lt_mul_of_pos_left hlogmM hq) _
  have hgap : Real.log ((1 - q) * m + q * M) -
      ((1 - q) * Real.log m + q * Real.log M) =
        SharpTwoPoint.optimalLogGap m M := by
    dsimp [q]
    exact SharpTwoPoint.weighted_log_gap_optimalWeight hm hM
  rw [Real.log_div (hm.trans hM).ne' hm.ne']
  linarith

/-- The sharp per-step drift in the person-level table is strictly smaller than
the full additive-level range on a nondegenerate interval. -/
theorem sharpLevelDrift_lt_levelI_range {ζ m M : ℝ}
    (hζ : 0 < ζ) (hm : 0 < m) (hM : m < M) :
    SharpRatio.sharpLevelDrift ζ m M < levelI ζ M - levelI ζ m := by
  rw [levelI_sub_levelI_eq_logb_div hm (hm.trans hM)]
  have hgap := optimalLogGap_lt_log_ratio hm hM
  have hc : 0 < 1 / ζ / Real.log 2 :=
    div_pos (one_div_pos.mpr hζ) (Real.log_pos one_lt_two)
  have hmul := mul_lt_mul_of_pos_left hgap hc
  dsimp only [SharpRatio.sharpLevelDrift, Real.logb]
  convert hmul using 1 <;> ring

end SafeAgents.SharpTable
