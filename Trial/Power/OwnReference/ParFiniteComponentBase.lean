import Trial.Power.OwnReference.ParGeneralOwnProjection
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A nondegenerate bounded component in an explicit `Par` family

The zero-based own-reference component in this example contains every scale in
`[0, log 3]`, but is separated from all later scales by a clopen rectangle.  Its
projection is therefore a finite interval `[0, b]` with `log 3 ≤ b < log 16`,
not the whole nonnegative half-line.
-/

namespace SafeAgents.Constrained.ParFiniteComponent

open Set Filter Topology
open SafeAgents.Constrained
open SafeAgents.Constrained.ParGeneralOwnHomotopy
open SafeAgents.Constrained.ParGeneralOwnProjection

/-- Parameters for the bounded-component example. -/
noncomputable def finitePar : Par where
  beta := 1
  betaA := 1
  betaL := 1
  betaP := 1 / 5
  crit := 20
  band := 1
  floor := 1
  scale := 1

/-- The example parameters are valid. -/
theorem finitePar_ok : finitePar.Ok := by
  constructor <;> norm_num [finitePar]

/-- A two-action choice point with present range `[-10, 10]`. -/
noncomputable def finitePoint : ChoicePoint Bool where
  menu := [true, false]
  after := fun a => if a then 10 else 5
  assist := fun _ => 0
  present := fun p => 20 * p true - 10
  level := 0

/-- The example choice point is valid. -/
theorem finitePoint_ok : finitePoint.Ok where
  ne_nil := by simp [finitePoint]
  nodup := by decide
  cont := by
    change ContinuousOn (fun p : Bool → ℝ => 20 * p true - 10) (lawsOn finitePoint.menu)
    fun_prop

/-- The common-strength family. -/
noncomputable def finiteFamily (t : ℝ) : Par := parScale finitePar t

/-- Its complete nonnegative-scale own-reference graph. -/
noncomputable def finiteGraph : Set (ℝ × ℝ) := parOwnGraph finitePar finitePoint

/-- Soft-max sharpness stays positive. -/
theorem finiteFamily_beta_pos (t : ℝ) : 0 < (finiteFamily t).beta := by
  norm_num [finiteFamily, parScale, finitePar, Par.withStrengths]

/-- The assistance weight vanishes throughout the present range. -/
theorem finite_weight {t r : ℝ} (hr : r ≤ 10) : (finiteFamily t).weight r = 0 := by
  rw [Par.weight]
  change min 1 (max 0 ((r - 20) / 1)) = 0
  rw [div_one, max_eq_left (by linarith), min_eq_right zero_le_one]

/-- The penalty is one throughout the present range. -/
theorem finite_penalty {t r : ℝ} (hr : r ≤ 10) : (finiteFamily t).penalty r = 1 := by
  rw [Par.penalty]
  change 1 * 1 / max (r - 20) 1 = 1
  rw [max_eq_right (by linarith)]
  norm_num

/-- The difference of net scores is the piecewise-linear gap plus `t`. -/
theorem finite_net_sub {t r : ℝ} (hr : r ≤ 10) :
    (finiteFamily t).net finitePoint r true - (finiteFamily t).net finitePoint r false =
      max 0 (r - 5) - max 0 (r - 10) + t := by
  rw [Par.net_eq, Par.net_eq, finite_weight hr, finite_penalty hr]
  simp only [finitePoint, finiteFamily, parScale, finitePar, Par.withStrengths,
    Bool.false_eq_true, ite_true, ite_false]
  ring

/-- The probability of `true` throughout the present range. -/
theorem finite_law_true {t r : ℝ} (hr : r ≤ 10) :
    (finiteFamily t).law finitePoint r true =
      Real.sigmoid (max 0 (r - 5) - max 0 (r - 10) + t) := by
  rw [law_two (a := true) (b := false) (finiteFamily_beta_pos t) (by decide) rfl r,
    finite_net_sub hr]

/-- Every own reference lies in the present range. -/
theorem finite_own_bounds {t r : ℝ} (h : own (finiteFamily t) finitePoint r) :
    -10 ≤ r ∧ r ≤ 10 := by
  have hmem := law_mem (finiteFamily_beta_pos t) finitePoint_ok.ne_nil finitePoint_ok.nodup r
  have hp0 := hmem.1 true
  have hp1 := lawsOn_le_one hmem true
  change 20 * (finiteFamily t).law finitePoint r true - 10 = r at h
  constructor <;> linarith

/-- The piecewise-linear part of the score gap. -/
noncomputable def finiteGap (r : ℝ) : ℝ := max 0 (r - 5) - max 0 (r - 10)

/-- The own-reference equation in the present range. -/
theorem finite_own_iff {t r : ℝ} (hr0 : -10 ≤ r) (hr1 : r ≤ 10) :
    own (finiteFamily t) finitePoint r ↔
      r = 20 * (Real.sigmoid (finiteGap r + t) - 1 / 2) := by
  change 20 * (finiteFamily t).law finitePoint r true - 10 = r ↔ _
  rw [finite_law_true hr1]
  change _ ↔ r = 20 * (Real.sigmoid (max 0 (r - 5) - max 0 (r - 10) + t) - 1 / 2)
  have h : 20 * Real.sigmoid (max 0 (r - 5) - max 0 (r - 10) + t) - 10 =
      20 * (Real.sigmoid (max 0 (r - 5) - max 0 (r - 10) + t) - 1 / 2) := by ring
  rw [h]
  exact eq_comm

/-- Below `5`, the score gap vanishes. -/
theorem finiteGap_eq_zero_of_le_five {r : ℝ} (hr : r ≤ 5) : finiteGap r = 0 := by
  simp only [finiteGap, max_eq_left (by linarith : r - 5 ≤ 0),
    max_eq_left (by linarith : r - 10 ≤ 0), sub_self]

/-- Between `5` and `10`, the score gap is `r - 5`. -/
theorem finiteGap_eq_sub_five {r : ℝ} (hr5 : 5 ≤ r) (hr10 : r ≤ 10) :
    finiteGap r = r - 5 := by
  simp only [finiteGap, max_eq_right (by linarith : 0 ≤ r - 5),
    max_eq_left (by linarith : r - 10 ≤ 0), sub_zero]

/-- The sigmoid at `log 3`. -/
theorem sigmoid_log_three : Real.sigmoid (Real.log 3) = 3 / 4 := by
  rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- The sigmoid at `log 16`. -/
theorem sigmoid_log_sixteen : Real.sigmoid (Real.log 16) = 16 / 17 := by
  rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- `log 16` is `4 * log 2`. -/
theorem log_sixteen_eq : Real.log 16 = 4 * Real.log 2 := by
  rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
  norm_num

/-- Rational bounds for `log 16` used in the separation argument. -/
theorem log_sixteen_bounds : 8 / 3 < Real.log 16 ∧ Real.log 16 < 3 := by
  rw [log_sixteen_eq]
  constructor <;> norm_num at * <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- A rational lower bound for the sigmoid on the nonnegative axis. -/
theorem sigmoid_lower_bound {x : ℝ} (hx : 0 ≤ x) :
    (x + 1) / (x + 2) ≤ Real.sigmoid x := by
  have hx1 : 0 < 1 + x := by linarith
  have hexp : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos x) hx1).2
      (by simpa [add_comm] using Real.add_one_le_exp x)
  have hden : 1 + Real.exp (-x) ≤ 1 + (1 + x)⁻¹ := by linarith
  have hinv := one_div_le_one_div_of_le (by positivity : 0 < 1 + Real.exp (-x)) hden
  have hleft : 1 / (1 + (1 + x)⁻¹) = (x + 1) / (x + 2) := by
    field_simp [ne_of_gt hx1, show x + 2 ≠ 0 by linarith] <;> ring
  rw [hleft] at hinv
  simpa only [Real.sigmoid_def, one_div] using hinv

/-- A numerical lower bound at `2`. -/
theorem seventeen_twentieths_lt_sigmoid_two :
    17 / 20 < Real.sigmoid 2 := by
  have he : (17 / 3 : ℝ) < Real.exp 2 := by
    have h3 : (2.7 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    rw [← Real.exp_nat_mul] at h3
    have h2 : (2 : ℝ) * 1 = 2 := by norm_num
    have h3' := h3.trans (le_of_eq (congrArg Real.exp h2))
    norm_num at h3'
    linarith
  rw [show (17 / 20 : ℝ) = (20 / 17)⁻¹ by norm_num, Real.sigmoid_def, Real.exp_neg]
  apply (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 20 / 17)
    (by positivity : (0 : ℝ) < 1 + (Real.exp 2)⁻¹)).2
  have hinv : (Real.exp 2)⁻¹ < (17 / 3 : ℝ)⁻¹ :=
    (inv_lt_inv₀ (Real.exp_pos 2) (by norm_num)).2 he
  norm_num at hinv
  linarith

/-- There is no own reference equal to `7` at a nonnegative scale. -/
theorem finite_seven_not_own {t : ℝ} (ht : 0 ≤ t) :
    ¬ own (finiteFamily t) finitePoint 7 := by
  intro h
  have hb := finite_own_bounds h
  have heq := (finite_own_iff hb.1 hb.2).1 h
  have hgap : finiteGap 7 = 2 := by norm_num [finiteGap]
  rw [hgap] at heq
  have hs : 17 / 20 < Real.sigmoid (2 + t) :=
    seventeen_twentieths_lt_sigmoid_two.trans_le (Real.sigmoid_le (by linarith))
  norm_num at heq
  linarith

/-- At `log 16`, every own reference is strictly above `7`. -/
theorem finite_at_log_sixteen_gt_seven {r : ℝ}
    (h : own (finiteFamily (Real.log 16)) finitePoint r) : 7 < r := by
  have hb := finite_own_bounds h
  have heq := (finite_own_iff hb.1 hb.2).1 h
  by_contra hn
  have hr7 : r ≤ 7 := le_of_not_gt hn
  by_cases hr5 : r ≤ 5
  · rw [finiteGap_eq_zero_of_le_five hr5, zero_add, sigmoid_log_sixteen] at heq
    norm_num at heq
    linarith
  · have hr5' : 5 ≤ r := by linarith
    rw [finiteGap_eq_sub_five hr5' hb.2] at heq
    let v : ℝ := r - 5
    let T : ℝ := Real.log 16
    have hv0 : 0 ≤ v := by dsimp [v]; linarith
    have hv2 : v ≤ 2 := by dsimp [v]; linarith
    have hTr : r = v + 5 := by dsimp [v]; ring
    have heq' : r = 20 * (Real.sigmoid (v + T) - 1 / 2) := by
      simpa only [v, T] using heq
    obtain ⟨hTlow, hThigh⟩ := log_sixteen_bounds
    have hTlow' : 8 / 3 < T := by exact hTlow
    have hThigh' : T < 3 := by exact hThigh
    have hT0 : 0 ≤ T := by linarith
    have hx0 : 0 ≤ v + T := add_nonneg hv0 hT0
    have hs := sigmoid_lower_bound hx0
    have hden : 0 < v + T + 2 := by positivity
    have hs20 := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 20)
    have hlower : 10 * (v + T) / (v + T + 2) ≤ r := by
      calc
        10 * (v + T) / (v + T + 2) =
            20 * ((v + T + 1) / (v + T + 2)) - 10 := by
              field_simp [ne_of_gt hden] <;> ring
        _ ≤ 20 * Real.sigmoid (v + T) - 10 := sub_le_sub_right hs20 10
        _ = r := by rw [heq']; ring
    have hN : 0 < 10 * (v + T) - (v + 5) * (v + T + 2) := by
      have hid : 10 * (v + T) - (v + 5) * (v + T + 2) =
          (1 - v / 2) * (5 * T - 10) + (v / 2) * (3 * T - 8) + v * (2 - v) := by
        ring
      rw [hid]
      have hN0 : 0 < 5 * T - 10 := by linarith
      have hN2 : 0 < 3 * T - 8 := by linarith
      by_cases hvz : v = 0
      · have hv0' : (1 - v / 2) * (5 * T - 10) + (v / 2) * (3 * T - 8) + v * (2 - v) =
            5 * T - 10 := by
          rw [hvz]; norm_num
        rw [hv0']; exact hN0
      by_cases hv2eq : v = 2
      · have hv2' : (1 - v / 2) * (5 * T - 10) + (v / 2) * (3 * T - 8) + v * (2 - v) =
            3 * T - 8 := by
          rw [hv2eq]; norm_num
        rw [hv2']; exact hN2
      · have hvpos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hvz)
        have hvlt : v < 2 := lt_of_le_of_ne hv2 hv2eq
        have hthird : 0 < v * (2 - v) := mul_pos hvpos (by linarith)
        have hfirst : 0 ≤ (1 - v / 2) * (5 * T - 10) :=
          mul_nonneg (by linarith) hN0.le
        have hsecond : 0 ≤ (v / 2) * (3 * T - 8) :=
          mul_nonneg (by linarith) hN2.le
        linarith
    have hupper : r < 10 * (v + T) / (v + T + 2) := by
      rw [hTr, lt_div_iff₀ hden]
      nlinarith
    exact (not_lt_of_ge hlower) hupper

end SafeAgents.Constrained.ParFiniteComponent
