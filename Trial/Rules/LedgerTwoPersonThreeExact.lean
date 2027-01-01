import Trial.Rules.LedgerTwoPersonRadialExact
import Trial.Rules.LedgerTwoPersonNormalForm

/-!
# The exact three-step value at the origin

The upper bound uses the exact two-step radial value and a weighted average
of the two continuations.  The algebra is isolated in the first section.
-/

namespace SafeAgents.Ledger.TwoPersonThreeExact

open Finset SafeAgents.Ledger SafeAgents.Ledger.TwoPersonOffers
  SafeAgents.Ledger.TwoPersonValue SafeAgents.Ledger.TwoPersonSmallHorizons
  SafeAgents.Ledger.TwoPersonMetric SafeAgents.Ledger.TwoPersonStructure
  SafeAgents.Ledger.TwoPersonRadialExact SafeAgents.Ledger.TwoPersonThreeStep
  SafeAgents.Ledger.TwoPersonValue.SqrtHalf

/-- The unit-gain two-step radial formula on `[0, 1]`. -/
noncomputable def radialTwoUnit (t : ℝ) : ℝ :=
  4 - t - 2 * Real.sqrt (3 - 2 * t)

lemma sqrt_two_sq_local : (Real.sqrt 2) ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

lemma sqrt_three_sq_local : (Real.sqrt 3) ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

lemma sqrt_three_lt_seven_quarters_local : Real.sqrt 3 < 7 / 4 := by
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 7 / 4)]
  norm_num

lemma sqrt_two_lt_sqrt_three_local : Real.sqrt 2 < Real.sqrt 3 :=
  Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- The two-step radial formula is monotone on the nonsaturated interval. -/
lemma radialTwoUnit_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    radialTwoUnit s ≤ radialTwoUnit t := by
  have ht0 : 0 ≤ t := hs.trans hst
  have hd : 0 ≤ t - s := sub_nonneg.mpr hst
  have hd1 : t - s ≤ 1 := by linarith
  have hA : 0 ≤ 3 - 2 * s := by linarith
  have hB : 0 ≤ 3 - 2 * t := by linarith
  have hsqrtA : (Real.sqrt (3 - 2 * s)) ^ 2 = 3 - 2 * s := Real.sq_sqrt hA
  have hsqrtB : (Real.sqrt (3 - 2 * t)) ^ 2 = 3 - 2 * t := Real.sq_sqrt hB
  have hsqrtB_nonneg : 0 ≤ Real.sqrt (3 - 2 * t) := Real.sqrt_nonneg _
  have hsqrtB_le : Real.sqrt (3 - 2 * t) ≤ Real.sqrt 3 := by
    apply Real.sqrt_le_sqrt
    linarith
  have hfactor : 0 ≤ (t - s) * (2 - Real.sqrt (3 - 2 * t) - (t - s) / 4) := by
    apply mul_nonneg hd
    have h3 := sqrt_three_lt_seven_quarters_local
    linarith
  have hsquare : (Real.sqrt (3 - 2 * t) + (t - s) / 2) ^ 2 ≤
      (Real.sqrt (3 - 2 * s)) ^ 2 := by
    nlinarith
  have hsqrt_add : Real.sqrt (3 - 2 * t) + (t - s) / 2 ≤
      Real.sqrt (3 - 2 * s) := by
    have hnonneg : 0 ≤ Real.sqrt (3 - 2 * t) + (t - s) / 2 := by positivity
    nlinarith [Real.sqrt_nonneg (3 - 2 * s)]
  unfold radialTwoUnit
  linarith

/-- The chord under `sqrt (3 + 4r)` on `0 ≤ r ≤ 1/4`. -/
lemma sqrt_three_add_four_mul_chord {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 4) :
    Real.sqrt 3 + 4 * (2 - Real.sqrt 3) * r ≤ Real.sqrt (3 + 4 * r) := by
  have h30 : (0 : ℝ) ≤ 3 := by norm_num
  have h3sq := sqrt_three_sq_local
  have h3nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have h23 : 0 ≤ 2 - Real.sqrt 3 := by
    linarith [SafeAgents.Ledger.TwoPersonSmallHorizons.sqrt_three_lt_two]
  have hcoef : 0 ≤ 7 - 4 * Real.sqrt 3 := by
    linarith [sqrt_three_lt_seven_quarters_local]
  have hleft : 0 ≤ Real.sqrt 3 + 4 * (2 - Real.sqrt 3) * r := by
    exact add_nonneg h3nonneg (mul_nonneg (mul_nonneg (by norm_num) h23) hr0)
  have hright : 0 ≤ 3 + 4 * r := by positivity
  apply (Real.le_sqrt hleft hright).2
  have hprod : 0 ≤ 4 * (7 - 4 * Real.sqrt 3) * r * (1 - 4 * r) := by
    have hr : 0 ≤ 1 - 4 * r := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcoef) hr0) hr
  nlinarith

/-- At `b = 1`, the weighted two-step radial average is at most the
three-step constant. -/
lemma weighted_radialTwoUnit_one {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) :
    p * radialTwoUnit q + q * radialTwoUnit p ≤ threeConstant := by
  have hq' : q = 1 - p := by linarith
  subst q
  have hp1 : p ≤ 1 := by linarith
  let r := p * (1 - p)
  let S := p * Real.sqrt (1 + 2 * p) + (1 - p) * Real.sqrt (3 - 2 * p)
  have hr0 : 0 ≤ r := by dsimp [r]; exact mul_nonneg hp (by linarith)
  have hr1 : r ≤ 1 / 4 := by
    dsimp [r]
    nlinarith [sq_nonneg (p - 1 / 2)]
  have harg1 : 0 ≤ 1 + 2 * p := by positivity
  have harg2 : 0 ≤ 3 - 2 * p := by linarith
  have hsqrt1 : (Real.sqrt (1 + 2 * p)) ^ 2 = 1 + 2 * p := Real.sq_sqrt harg1
  have hsqrt2 : (Real.sqrt (3 - 2 * p)) ^ 2 = 3 - 2 * p := Real.sq_sqrt harg2
  have hprod : Real.sqrt (1 + 2 * p) * Real.sqrt (3 - 2 * p) =
      Real.sqrt (3 + 4 * r) := by
    rw [← Real.sqrt_mul harg1]
    congr 1
    dsimp [r]
    ring
  have hSsq : S ^ 2 = 3 - 8 * r + 2 * r * Real.sqrt (3 + 4 * r) := by
    dsimp [S]
    rw [add_sq, mul_pow, mul_pow, hsqrt1, hsqrt2]
    rw [show 2 * (p * Real.sqrt (1 + 2 * p)) *
        ((1 - p) * Real.sqrt (3 - 2 * p)) =
        2 * (p * (1 - p)) * (Real.sqrt (1 + 2 * p) * Real.sqrt (3 - 2 * p)) by ring]
    rw [hprod]
    dsimp [r]
    ring
  have hchord := sqrt_three_add_four_mul_chord hr0 hr1
  have hlower : 3 + (2 * Real.sqrt 3 - 8) * r +
      8 * (2 - Real.sqrt 3) * r ^ 2 ≤ S ^ 2 := by
    rw [hSsq]
    have hmul := mul_le_mul_of_nonneg_left hchord
      (show 0 ≤ 2 * r by positivity)
    nlinarith
  let T := Real.sqrt 2 + 1 / 4 - r
  have hT0 : 0 ≤ T := by
    dsimp [T]
    have := Real.sqrt_nonneg (2 : ℝ)
    linarith
  have hbracket : 0 ≤ 15 / 16 - Real.sqrt 2 / 2 +
      (2 * Real.sqrt 3 - 15 / 4) * r := by
    have hB : 2 * Real.sqrt 3 - 15 / 4 ≤ 0 := by
      linarith [sqrt_three_lt_seven_quarters_local]
    have hprod := mul_nonneg (sub_nonneg.mpr hr1) (neg_nonneg.mpr hB)
    have h23 := sqrt_two_lt_sqrt_three_local
    nlinarith
  have hfactor : 0 ≤ (1 - 4 * r) * (15 / 16 - Real.sqrt 2 / 2 +
      (2 * Real.sqrt 3 - 15 / 4) * r) :=
    mul_nonneg (by linarith) hbracket
  have hTSq : T ^ 2 ≤ S ^ 2 := by
    have hid : 3 + (2 * Real.sqrt 3 - 8) * r +
        8 * (2 - Real.sqrt 3) * r ^ 2 - T ^ 2 =
        (1 - 4 * r) * (15 / 16 - Real.sqrt 2 / 2 +
          (2 * Real.sqrt 3 - 15 / 4) * r) := by
      dsimp [T]
      nlinarith [sqrt_two_sq_local, sqrt_three_sq_local]
    linarith
  have hST : T ≤ S := by
    have hS0 : 0 ≤ S := by
      dsimp [S]
      positivity
    nlinarith
  have hcore : Real.sqrt 2 + 1 / 4 ≤ S + r := by
    dsimp [T] at hST
    linarith
  dsimp [radialTwoUnit, threeConstant]
  have harg1' : 3 - 2 * (1 - p) = 1 + 2 * p := by ring
  have harg2' : 3 - 2 * p = 3 - 2 * p := rfl
  rw [harg1']
  dsimp [S] at hcore
  dsimp [r] at hcore
  nlinarith

/-- The weighted radial average is bounded at every `b ∈ [0,1]`, by
monotonicity in `b` and the endpoint lemma. -/
lemma weighted_radialTwoUnit_le {p q b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    p * radialTwoUnit (q * b) + q * radialTwoUnit (p * b) ≤ threeConstant := by
  have hp1 : p ≤ 1 := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hqb0 : 0 ≤ q * b := mul_nonneg hq hb0
  have hpb0 : 0 ≤ p * b := mul_nonneg hp hb0
  have hqb : q * b ≤ q := by
    simpa using mul_le_mul_of_nonneg_left hb1 hq
  have hpb : p * b ≤ p := by
    simpa using mul_le_mul_of_nonneg_left hb1 hp
  have hqmono : radialTwoUnit (q * b) ≤ radialTwoUnit q :=
    radialTwoUnit_mono hqb0 hqb hq1
  have hpmono : radialTwoUnit (p * b) ≤ radialTwoUnit p :=
    radialTwoUnit_mono hpb0 hpb hp1
  exact (add_le_add (mul_le_mul_of_nonneg_left hqmono hp)
    (mul_le_mul_of_nonneg_left hpmono hq)).trans
      (weighted_radialTwoUnit_one hp hq hpq)

/-- The exact two-step radial formula, including the origin, on the
nonsaturated unit interval. -/
lemma radialValue_two_unit_eq {h : ℝ} (hh : |h| ≤ 1) :
    radialValue 1 2 h = radialTwoUnit |h| := by
  by_cases h0 : h = 0
  · subst h
    change value 1 2 (0, 0) = radialTwoUnit |(0 : ℝ)|
    rw [value_two_origin_pos (by norm_num : (0 : ℝ) < 1)]
    norm_num [radialTwoUnit]
  · change value 1 2 (h, -h) = radialTwoUnit |h|
    rw [value_two_center_eq_of_ne (by norm_num : (0 : ℝ) < 1) h0]
    simp [hh, radialTwoUnit]

/-- Every first offer has horizon-three continuation at most the explicit
constant.  The lot-weighted average cancels the two midpoints. -/
theorem value_three_origin_upper_unit : value 1 3 (0, 0) ≤ threeConstant := by
  change sSup (nextValues 1 (value 1 2) (0, 0)) ≤ threeConstant
  apply csSup_le (nextValues_nonempty (by norm_num) _ _)
  rintro x ⟨o, ho, rfl⟩
  rw [min_comm]
  refine (min_le_actionAvg ho (fun a => value 1 2 (move (0, 0) o a))).trans ?_
  let p := o.lot false
  let q := o.lot true
  let Df := move (0, 0) o false
  let Dt := move (0, 0) o true
  let hf := halfDiff Df
  let ht := halfDiff Dt
  let d := hf - ht
  let b := |d|
  have hp : 0 ≤ p := ho.law.1 false
  have hq : 0 ≤ q := ho.law.1 true
  have hpq : p + q = 1 := by
    simpa only [p, q, Fintype.sum_bool, add_comm] using ho.law.2
  have hp1 : p ≤ 1 := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hvalf : value 1 2 Df = mid Df + radialValue 1 2 hf :=
    value_eq_mid_add_radialValue (by norm_num) 2 Df
  have hvalt : value 1 2 Dt = mid Dt + radialValue 1 2 ht :=
    value_eq_mid_add_radialValue (by norm_num) 2 Dt
  have hmid : q * mid Dt + p * mid Df = 0 := by
    have h := actionAvg_mid_move (G := 1) ho (0, 0)
    simpa only [actionAvg, p, q, Df, Dt, mid, Prod.fst_zero, Prod.snd_zero,
      add_zero, zero_div] using h
  have hhalf : q * ht + p * hf = 0 := by
    have h := actionAvg_halfDiff_move (G := 1) ho (0, 0)
    simpa only [actionAvg, p, q, Df, Dt, hf, ht, halfDiff, Prod.fst_zero,
      Prod.snd_zero, sub_self, zero_div] using h
  have hmean : p * hf + q * ht = 0 := by linarith
  have hf_eq : hf = q * d := by
    exact eq_mul_sub_of_weighted hpq hmean
  have ht_eq : ht = -(p * d) := by
    have h := eq_mul_sub_of_weighted' hpq hmean
    dsimp [d]
    linarith
  have hrange : |ht - hf| ≤ 1 := by
    simpa only [Df, Dt, hf, ht] using
      (halfDiff_move_range (G := 1) ho (0, 0))
  have hb0 : 0 ≤ b := abs_nonneg _
  have hb1 : b ≤ 1 := by
    dsimp [b, d]
    rwa [abs_sub_comm]
  have hqd : |q * d| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hq]
    dsimp [b] at hb1
    calc
      q * |d| ≤ 1 * |d| := mul_le_mul_of_nonneg_right hq1 (abs_nonneg _)
      _ ≤ 1 := by simpa using hb1
  have hpd : |-(p * d)| ≤ 1 := by
    rw [abs_neg, abs_mul, abs_of_nonneg hp]
    dsimp [b] at hb1
    calc
      p * |d| ≤ 1 * |d| := mul_le_mul_of_nonneg_right hp1 (abs_nonneg _)
      _ ≤ 1 := by simpa using hb1
  have hradf : radialValue 1 2 hf = radialTwoUnit (q * b) := by
    rw [hf_eq, radialValue_two_unit_eq hqd]
    simp only [abs_mul, abs_of_nonneg hq]
    rfl
  have hradt : radialValue 1 2 ht = radialTwoUnit (p * b) := by
    rw [ht_eq, radialValue_two_unit_eq hpd]
    simp only [abs_neg, abs_mul, abs_of_nonneg hp]
    rfl
  simp only [actionAvg]
  change q * value 1 2 Dt + p * value 1 2 Df ≤ threeConstant
  rw [hvalt, hvalf, hradt, hradf]
  calc
    q * (mid Dt + radialTwoUnit (p * b)) +
        p * (mid Df + radialTwoUnit (q * b)) =
        (q * mid Dt + p * mid Df) +
          (p * radialTwoUnit (q * b) + q * radialTwoUnit (p * b)) := by ring
    _ = p * radialTwoUnit (q * b) + q * radialTwoUnit (p * b) := by rw [hmid]; ring
    _ ≤ threeConstant := weighted_radialTwoUnit_le hp hq hpq hb0 hb1

/-- The exact unit-gain value with three offers remaining. -/
theorem value_three_origin_eq_unit : value 1 3 (0, 0) = threeConstant := by
  apply le_antisymm value_three_origin_upper_unit
  simpa using (value_three_origin_lower (G := 1) (by norm_num))

/-- The exact three-step origin value at every positive gain bound. -/
theorem value_three_origin_eq {G : ℝ} (hG : 0 < G) :
    value G 3 (0, 0) = threeConstant * G := by
  calc
    value G 3 (0, 0) = G * value 1 3 (0, 0) := by
      simpa using (value_scale_origin (G := 1) (by norm_num) 3 (c := G) hG)
    _ = G * threeConstant := by rw [value_three_origin_eq_unit]
    _ = threeConstant * G := by ring

/-- The exact three-step origin value, including zero gain bound. -/
theorem value_three_origin_eq_of_nonneg {G : ℝ} (hG : 0 ≤ G) :
    value G 3 (0, 0) = threeConstant * G := by
  rcases hG.eq_or_lt with h0 | hpos
  · have hG0 : G = 0 := h0.symm
    subst G
    simp [value_zero_gain_origin]
  · exact value_three_origin_eq hpos

/-- The exact horizon-three value with the constant written explicitly. -/
theorem value_three_origin_eq_explicit {G : ℝ} (hG : 0 ≤ G) :
    value G 3 (0, 0) = (7 / 2 - 2 * Real.sqrt 2) * G := by
  simpa only [threeConstant] using value_three_origin_eq_of_nonneg hG

/-- The fair extreme offer is an optimal first offer at horizon three. -/
theorem value_three_origin_eq_extreme {G : ℝ} (hG : 0 ≤ G) :
    value G 3 (0, 0) = min
      (value G 2 (move (0, 0) (extreme G) false))
      (value G 2 (move (0, 0) (extreme G) true)) := by
  apply le_antisymm
  · rw [value_three_origin_eq_of_nonneg hG, extreme_move_origin_false,
      extreme_move_origin_true]
    exact le_min (threeConstant_le_value_two_left hG)
      (threeConstant_le_value_two_right hG)
  · change min (value G 2 (move (0, 0) (extreme G) false))
      (value G 2 (move (0, 0) (extreme G) true)) ≤
      sSup (nextValues G (value G 2) (0, 0))
    exact le_csSup (nextValues_bddAbove hG 2 (0, 0))
      ⟨extreme G, extreme_within hG, rfl⟩

end SafeAgents.Ledger.TwoPersonThreeExact
