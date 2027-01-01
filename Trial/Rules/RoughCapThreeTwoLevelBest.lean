import Trial.Rules.RoughCapThreeBridge
import Trial.Rules.RoughCapThreeUpper
import Trial.Rules.RoughCapThreeCoefficient

namespace SafeAgents.Rough.Cap3.TwoLevelOptM5

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.UpperM7
open SafeAgents.Rough.Cap3.M9MinScale

/-- The two-level vector `(1, r, r)` on `Fin 3`. -/
def twoLevel (r : ℝ) : Fin 3 → ℝ := fun i => if i = 0 then 1 else r

lemma twoLevel_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < twoLevel r i := by
  intro i
  fin_cases i <;> simp [twoLevel] <;> linarith

lemma twoLevel_three_zero (r : ℝ) (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 3 (twoLevel r) 0 =
      r^2 * (r^3 + 6*r - 4) / ((r^2 + 2)*(r^3 + 2)) := by
  rw [menuCoeff_three_eq_ratio (t := (Finset.univ : Finset (Fin 3))) (ht := Finset.univ_nonempty)
    (hq := fun a _ => twoLevel_pos hr a) (a := 0) (ha := by simp)]
  simp only [Fin.sum_univ_three]
  simp only [twoLevel]
  norm_num
  have h1 : r ^ (3:ℕ) ≠ 0 := by positivity
  have h2 : r ^ (2:ℕ) ≠ 0 := by positivity
  field_simp
  ring

lemma twoLevel_three_one (r : ℝ) (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 3 (twoLevel r) 1 =
      -(2*r^3 - 3*r^2 - 2) / ((r^2 + 2)*(r^3 + 2)) := by
  rw [menuCoeff_three_eq_ratio (t := (Finset.univ : Finset (Fin 3))) (ht := Finset.univ_nonempty)
    (hq := fun a _ => twoLevel_pos hr a) (a := 1) (ha := by simp)]
  simp only [Fin.sum_univ_three]
  simp only [twoLevel]
  norm_num
  have h1 : r ^ (3:ℕ) ≠ 0 := by positivity
  have h2 : r ^ (2:ℕ) ≠ 0 := by positivity
  field_simp
  ring

lemma twoLevel_three_two (r : ℝ) (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 3 (twoLevel r) 2 =
      -(2*r^3 - 3*r^2 - 2) / ((r^2 + 2)*(r^3 + 2)) := by
  rw [menuCoeff_three_eq_ratio (t := (Finset.univ : Finset (Fin 3))) (ht := Finset.univ_nonempty)
    (hq := fun a _ => twoLevel_pos hr a) (a := 2) (ha := by simp)]
  simp only [Fin.sum_univ_three]
  simp only [twoLevel]
  norm_num
  have h1 : r ^ (3:ℕ) ≠ 0 := by positivity
  have h2 : r ^ (2:ℕ) ≠ 0 := by positivity
  field_simp
  ring

lemma coeffSum_three_twoLevel (r : ℝ) (hr : 2 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 3 (twoLevel r) a|) =
      (r^5 + 10*r^3 - 10*r^2 - 4) / ((r^2 + 2)*(r^3 + 2)) := by
  have hr0 : 0 < r := by linarith
  have h0 := twoLevel_three_zero r hr0
  have h1 := twoLevel_three_one r hr0
  have h2 := twoLevel_three_two r hr0
  have hden : 0 < (r^2 + 2)*(r^3 + 2) := by positivity
  have hr2 : 4 ≤ r^2 := by nlinarith
  have hr3 : 8 ≤ r^3 := by nlinarith [sq_nonneg r, mul_nonneg (sq_nonneg r) (by linarith : 0 ≤ r)]
  have hnum0 : 0 ≤ r^2 * (r^3 + 6*r - 4) := by
    apply mul_nonneg (sq_nonneg r)
    linarith
  have hnum1 : 2*r^3 - 3*r^2 - 2 ≥ 0 := by nlinarith
  have hc0 : 0 ≤ menuCoeff (Finset.univ : Finset (Fin 3)) 3 (twoLevel r) 0 := by
    rw [h0]; exact div_nonneg hnum0 hden.le
  have hc1 : menuCoeff (Finset.univ : Finset (Fin 3)) 3 (twoLevel r) 1 ≤ 0 := by
    rw [h1]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  have hc2 : menuCoeff (Finset.univ : Finset (Fin 3)) 3 (twoLevel r) 2 ≤ 0 := by
    rw [h2]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  rw [Fin.sum_univ_three]
  rw [abs_of_nonneg hc0, abs_of_nonpos hc1, abs_of_nonpos hc2]
  rw [h0, h1, h2]
  field_simp
  ring

lemma twoLevel_two_zero (r : ℝ) (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 2 (twoLevel r) 0 =
      r * (r^2 + 4*r - 2) / ((r + 2)*(r^2 + 2)) := by
  rw [menuCoeff_two_eq_ratio (t := (Finset.univ : Finset (Fin 3))) (ht := Finset.univ_nonempty)
    (hq := fun a _ => twoLevel_pos hr a) (a := 0) (ha := by simp)]
  simp only [Fin.sum_univ_three]
  simp only [twoLevel]
  norm_num
  have h1 : r ^ (2:ℕ) ≠ 0 := by positivity
  have h2 : r ≠ 0 := by linarith
  have hrpow1 : r ^ (-1 : ℝ) = r⁻¹ := by
    rw [show (-1 : ℝ) = -((1 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le,
      Real.rpow_natCast, pow_one]
  simp only [hrpow1]
  field_simp
  ring

lemma twoLevel_two_one (r : ℝ) (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 2 (twoLevel r) 1 =
      -(r^2 - 2*r - 2) / ((r + 2)*(r^2 + 2)) := by
  rw [menuCoeff_two_eq_ratio (t := (Finset.univ : Finset (Fin 3))) (ht := Finset.univ_nonempty)
    (hq := fun a _ => twoLevel_pos hr a) (a := 1) (ha := by simp)]
  simp only [Fin.sum_univ_three]
  simp only [twoLevel]
  norm_num
  have h1 : r ^ (2:ℕ) ≠ 0 := by positivity
  have h2 : r ≠ 0 := by linarith
  have hrpow1 : r ^ (-1 : ℝ) = r⁻¹ := by
    rw [show (-1 : ℝ) = -((1 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le,
      Real.rpow_natCast, pow_one]
  simp only [hrpow1]
  field_simp
  ring

lemma twoLevel_two_two (r : ℝ) (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 2 (twoLevel r) 2 =
      -(r^2 - 2*r - 2) / ((r + 2)*(r^2 + 2)) := by
  rw [menuCoeff_two_eq_ratio (t := (Finset.univ : Finset (Fin 3))) (ht := Finset.univ_nonempty)
    (hq := fun a _ => twoLevel_pos hr a) (a := 2) (ha := by simp)]
  simp only [Fin.sum_univ_three]
  simp only [twoLevel]
  norm_num
  have h1 : r ^ (2:ℕ) ≠ 0 := by positivity
  have h2 : r ≠ 0 := by linarith
  have hrpow1 : r ^ (-1 : ℝ) = r⁻¹ := by
    rw [show (-1 : ℝ) = -((1 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le,
      Real.rpow_natCast, pow_one]
  simp only [hrpow1]
  field_simp
  ring

lemma coeffSum_two_twoLevel (r : ℝ) (hr : 3 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 2 (twoLevel r) a|) =
      (r^3 + 6*r^2 - 6*r - 4) / ((r + 2)*(r^2 + 2)) := by
  have hr0 : 0 < r := by linarith
  have h0 := twoLevel_two_zero r hr0
  have h1 := twoLevel_two_one r hr0
  have h2 := twoLevel_two_two r hr0
  have hden : 0 < (r + 2)*(r^2 + 2) := by positivity
  have hnum0 : 0 ≤ r * (r^2 + 4*r - 2) := by
    apply mul_nonneg (by linarith)
    nlinarith
  have hnum1 : r^2 - 2*r - 2 ≥ 0 := by nlinarith
  have hc0 : 0 ≤ menuCoeff (Finset.univ : Finset (Fin 3)) 2 (twoLevel r) 0 := by
    rw [h0]; exact div_nonneg hnum0 hden.le
  have hc1 : menuCoeff (Finset.univ : Finset (Fin 3)) 2 (twoLevel r) 1 ≤ 0 := by
    rw [h1]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  have hc2 : menuCoeff (Finset.univ : Finset (Fin 3)) 2 (twoLevel r) 2 ≤ 0 := by
    rw [h2]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  rw [Fin.sum_univ_three]
  rw [abs_of_nonneg hc0, abs_of_nonpos hc1, abs_of_nonpos hc2]
  rw [h0, h1, h2]
  field_simp
  ring



/-- The parametric formula at `r = 3` recovers the original `419 / 319`
witness sum. -/
lemma coeffSum_three_twoLevel_three :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 3 (twoLevel 3) a|) =
      419 / 319 := by
  rw [coeffSum_three_twoLevel 3 (by norm_num)]
  norm_num

/-- The new exponent-three witness lies strictly below the current uniform
upper bound `371 / 243`. -/
lemma witness311_lt_upper :
    (5083713169247 / 3869274513759 : ℝ) < 371 / 243 := by norm_num

/-- The new exponent-two witness lies strictly below the current uniform
upper bound `3 / 2`. -/
lemma witness1026_lt_upper :
    (241085119 / 186882566 : ℝ) < 3 / 2 := by norm_num

/-! ## Exact rational witnesses and sharp lower bounds -/

/-- The rational two-level witness `r = 311/106` (a continued-fraction convergent
to the critical point `2.9339246778...`). -/
noncomputable def witnessR3 : ℝ := 311 / 106

/-- Exact coefficient-sum evaluation at `r = 311/106`, `s = 3`. -/
lemma coeffSum_three_witness311 :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 3
      (twoLevel witnessR3) a|) = 5083713169247 / 3869274513759 := by
  rw [coeffSum_three_twoLevel witnessR3 (by norm_num [witnessR3])]
  norm_num [witnessR3]

/-- The improved exponent-three witness beats the old rational witness
`419 / 319`. -/
lemma old_witness_lt_witness311 :
    (419 / 319 : ℝ) < 5083713169247 / 3869274513759 := by norm_num

/-- It also beats the two-level witness `44/15` whose exact sum is
`72050681 / 54838631`. -/
lemma twoLevel44_lt_witness311 :
    (72050681 / 54838631 : ℝ) < 5083713169247 / 3869274513759 := by norm_num

/-- The rational two-level witness `r = 1026/163` for exponent two. -/
noncomputable def witnessR2 : ℝ := 1026 / 163

/-- Exact coefficient-sum evaluation at `r = 1026/163`, `s = 2`. -/
lemma coeffSum_two_witness1026 :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 2
      (twoLevel witnessR2) a|) = 241085119 / 186882566 := by
  rw [coeffSum_two_twoLevel witnessR2 (by norm_num [witnessR2])]
  norm_num [witnessR2]

/-- The exponent-two witness beats the old witness `49 / 38`. -/
lemma old_witness_two_lt_witness1026 :
    (49 / 38 : ℝ) < 241085119 / 186882566 := by norm_num

/-- It also beats the two-level witness `107/17` whose exact sum is
`729217 / 565269`. -/
lemma twoLevel107_lt_witness1026 :
    (729217 / 565269 : ℝ) < 241085119 / 186882566 := by norm_num

/-- A general coefficient-sum witness on `Fin 3` gives a lower bound for the
sharp universal menu constant at every budget `K ≥ 3`. -/
theorem coeffSum_witness_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) {s c : ℝ}
    (hs : 1 ≤ s) {q : Fin 3 → ℝ} (hq : ∀ i, 0 < q i)
    (hc : (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) s q a|) = c) :
    c ≤ SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K s := by
  apply SafeAgents.Rough.Cap3.SharpBudget.le_sharpMenuConstant_of_lowerBound hs
  intro d hd
  have h3 : MenuMeanBound (Fin 3) 3 s d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 3))) (by exact ⟨0, by simp⟩) (by simp)
    (q := q) (fun a _ => hq a) h3
  rwa [hc] at hle

/-- **Sharper lower bound at exponent three.**  The witness `(1, 311/106, 311/106)`
certifies `5083713169247 / 3869274513759 ≤ sharpMenuConstant K 3`. -/
theorem witness311_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    (5083713169247 / 3869274513759 : ℝ) ≤
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 3 :=
  coeffSum_witness_le_sharpMenuConstant hK (by norm_num)
    (fun i => twoLevel_pos (by norm_num [witnessR3]) i)
    coeffSum_three_witness311

/-- **Sharper lower bound at exponent two.**  The witness `(1, 1026/163, 1026/163)`
certifies `241085119 / 186882566 ≤ sharpMenuConstant K 2`. -/
theorem witness1026_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    (241085119 / 186882566 : ℝ) ≤
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 2 :=
  coeffSum_witness_le_sharpMenuConstant hK (by norm_num)
    (fun i => twoLevel_pos (by norm_num [witnessR2]) i)
    coeffSum_two_witness1026

/-- The old exponent-three lower bound is strictly improved at every `K ≥ 3`. -/
theorem old_witness_lt_sharpMenuConstant_three {K : ℕ} (hK : 3 ≤ K) :
    (419 / 319 : ℝ) <
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 3 := by
  have h := witness311_le_sharpMenuConstant hK
  linarith [old_witness_lt_witness311]

/-- The old exponent-two lower bound `49/38` is strictly improved at every `K ≥ 3`. -/
theorem old_witness_two_lt_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    (49 / 38 : ℝ) <
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 2 := by
  have h := witness1026_le_sharpMenuConstant hK
  linarith [old_witness_two_lt_witness1026]

end SafeAgents.Rough.Cap3.TwoLevelOptM5
