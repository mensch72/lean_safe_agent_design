import Trial.Rules.RoughCapFourFourFiveMarginM12Precision

/-!
# Four-action exponent five: a sharper inner-shift and denominator tightening

This fresh certificate strengthens the inner quadratic certificate in
`RoughCapFourFourFiveMarginM12Precision`. It replaces the coarse bound
`certQ t ≥ 5000000000000000` by the exact constant lower bound
`certQ t ≥ 5991873202896376`, reduces the left endpoint of the inner
denominator interval from `53002096423191 / 10^14` to
`5300209642319017 / 10^16`, and uses the sharper rational denominator cap
`1391943794204226113960935259321 / 10^30` there. The exact shifted minimum is
`599834100554711510320910369 / 37459218312393937500000000000000000000000000000`.

The perturbation margin is increased from
`58709398987192 / 10^30` to `58709399597044 / 10^30`. Exact rational
arithmetic verifies the inner, outside, and tail domination inequalities at
the larger margin. The resulting absolute-coefficient cap is
`1431516427847466374999999999999985322650100739 /
  1010591353352320625000000000000000000000000000`,
strictly below the cap in `RoughCapFourFourFiveMarginM12Precision` by exactly
`152463 / 1010591353352320625000000000000000000000000000`.
-/

namespace SafeAgents.Rough.Cap4.FourFourFiveMarginM13Precision

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FourFourFiveScalarDualM9
  (certQ certR certS certC certV certQ_nonneg certC_nonneg certV_nonneg)
open SafeAgents.Rough.Cap4.FourFourFiveMarginM4Refine
  (oldPoly denomPoly innerA innerB)

set_option maxRecDepth 10000

noncomputable def margin : ℝ := 58709399597044 / 1000000000000000000000000000000

/-- The exact minimum of the strengthened shifted quadratic lower bound. -/
noncomputable def innerShift : ℝ :=
  599834100554711510320910369 / 37459218312393937500000000000000000000000000000

/-- The tighter left endpoint of the inner denominator interval. -/
noncomputable def innerBSharp : ℝ := 5300209642319017 / 10000000000000000

/-- A tight rational upper bound for the denominator on the inner interval. -/
noncomputable def innerDenCap : ℝ :=
  1391943794204226113960935259321 / 1000000000000000000000000000000

/-- The new positive scalar cap induced by the enlarged margin. -/
noncomputable def positiveCap : ℝ :=
  2442107781199786999999999999999985322650100739 /
    2021182706704641250000000000000000000000000000

/-- The induced absolute-coefficient cap, namely `2 * positiveCap - 1`. -/
noncomputable def absCap : ℝ :=
  1431516427847466374999999999999985322650100739 /
    1010591353352320625000000000000000000000000000

/-- The equalized three-ratio positive scalar. -/
noncomputable def orderedNormFive (t : ℝ) : ℝ :=
  5 / (1 + 3 * t ^ 5) - 4 / (1 + 3 * t ^ 4)

lemma positiveCap_eq_scalarDual_sub :
    positiveCap = FourFourFiveScalarDualM9.positiveCap -
      margin / 8084730826818565 := by
  norm_num [positiveCap, FourFourFiveScalarDualM9.positiveCap, margin]

lemma absCap_eq_two_positiveCap_sub_one : absCap = 2 * positiveCap - 1 := by
  norm_num [absCap, positiveCap]

lemma certQ_ge_a0 {t : ℝ} (ht : 0 ≤ t) :
    (5991873202896376 : ℝ) ≤ certQ t := by
  have h0 : (5991873202896376 : ℝ) ≤ certQ 0 := by
    unfold certQ
    norm_num
  have hmono : certQ 0 ≤ certQ t := by
    have h : 0 ≤ certQ t - certQ 0 := by
      unfold certQ
      ring_nf
      positivity
    linarith
  linarith

lemma certC_ge : (1601727086654 : ℝ) ≤ certC := by
  unfold certC
  norm_num

lemma certS_sub_certR : certS - certR = (1 / 10000000000000000 : ℝ) := by
  unfold certS certR
  norm_num

lemma shift_quadratic_ge {t : ℝ} :
    innerShift ≤
      5991873202896376 * (t - certR) ^ 2 +
        1601727086654 * (t - certS) ^ 2 := by
  let x : ℝ := t - certR
  let y : ℝ := t - certS
  let a : ℝ := 5991873202896376
  let b : ℝ := 1601727086654
  let d : ℝ := 1 / 10000000000000000
  have hxy : x - y = d := by
    dsimp [x, y, d]
    have h := certS_sub_certR
    linarith
  have hden : (0 : ℝ) < a + b := by dsimp [a, b]; norm_num
  have hident : (a + b) * (a * x ^ 2 + b * y ^ 2) =
      (a * x + b * y) ^ 2 + a * b * d ^ 2 := by
    have hx : x = y + d := by linarith
    rw [hx]
    dsimp [a, b]
    ring
  have hsq : 0 ≤ (a * x + b * y) ^ 2 := sq_nonneg _
  have hlow : innerShift ≤ a * x ^ 2 + b * y ^ 2 := by
    have hmul : innerShift * (a + b) ≤
        (a + b) * (a * x ^ 2 + b * y ^ 2) := by
      rw [hident]
      have hnum : innerShift * (a + b) ≤ a * b * d ^ 2 := by
        dsimp [a, b, d]
        norm_num [innerShift]
      linarith
    rw [mul_comm (a + b) (a * x ^ 2 + b * y ^ 2)] at hmul
    exact le_of_mul_le_mul_right hmul hden
  simpa [a, b, x, y] using hlow

lemma inner_oldPoly_ge {t : ℝ} (ht : 0 ≤ t) :
    certV + innerShift ≤ oldPoly t := by
  have hident : oldPoly t =
      certQ t * (t - certR) ^ 2 + certC * (t - certS) ^ 2 + certV := by
    unfold oldPoly certQ certR certS certC certV
    ring
  rw [hident]
  have hQ := certQ_ge_a0 ht
  have hQ2 : 5991873202896376 * (t - certR) ^ 2 ≤
      certQ t * (t - certR) ^ 2 :=
    mul_le_mul_of_nonneg_right hQ (sq_nonneg _)
  have hC2 : 1601727086654 * (t - certS) ^ 2 ≤
      certC * (t - certS) ^ 2 :=
    mul_le_mul_of_nonneg_right certC_ge (sq_nonneg _)
  have hshift := shift_quadratic_ge (t := t)
  linarith

/-- On the tightened interval up to `innerBSharp`, the denominator polynomial
stays below the sharpened rational `innerDenCap`. -/
lemma denomPoly_le_innerCap {t : ℝ} (ht : 0 ≤ t) (htB : t ≤ innerBSharp) :
    denomPoly t ≤ innerDenCap := by
  have ht4 : t ^ 4 ≤ innerBSharp ^ 4 :=
    pow_le_pow_left₀ ht htB 4
  have ht5 : t ^ 5 ≤ innerBSharp ^ 5 :=
    pow_le_pow_left₀ ht htB 5
  have ht9 : t ^ 9 ≤ innerBSharp ^ 9 :=
    pow_le_pow_left₀ ht htB 9
  have hnum :
      1 + 3 * (innerBSharp ^ 4) + 3 * (innerBSharp ^ 5) + 9 * (innerBSharp ^ 9) ≤
        innerDenCap := by
    norm_num [innerBSharp, innerDenCap]
  unfold denomPoly
  linarith

lemma inner_margin_le {t : ℝ} (ht : 0 ≤ t) (htB : t ≤ innerBSharp) :
    margin * denomPoly t ≤ oldPoly t := by
  have hmargin : 0 ≤ margin := by norm_num [margin]
  have hden := denomPoly_le_innerCap ht htB
  have hmul : margin * denomPoly t ≤ margin * innerDenCap :=
    mul_le_mul_of_nonneg_left hden hmargin
  have hsmall : margin * innerDenCap ≤ certV + innerShift := by
    norm_num [margin, certV, innerShift, innerDenCap]
  have hold := inner_oldPoly_ge ht
  linarith


lemma sixteen_margin_le_oldPoly_of_outside {t : ℝ} (ht : 0 ≤ t)
    (hdist : (82119 / 100000000000000000000 : ℝ) ^ 2 ≤ (t - certR) ^ 2) :
    (16 : ℝ) * margin ≤ oldPoly t := by
  have hident : oldPoly t =
      certQ t * (t - certR) ^ 2 + certC * (t - certS) ^ 2 + certV := by
    unfold oldPoly certQ certR certS certC certV
    ring
  rw [hident]
  have hQ := SafeAgents.Rough.Cap4.FourFourFiveMarginM4Refine.certQ_ge_q0 ht
  have hQnonneg : 0 ≤ certQ t := certQ_nonneg ht
  have hsqnonneg : 0 ≤ (t - certR) ^ 2 := sq_nonneg _
  have hterm :
      (5000000000000000 : ℝ) *
          (82119 / 100000000000000000000 : ℝ) ^ 2 ≤
        certQ t * (t - certR) ^ 2 :=
    mul_le_mul hQ hdist (by positivity) hQnonneg
  have hC : 0 ≤ certC * (t - certS) ^ 2 :=
    mul_nonneg certC_nonneg (sq_nonneg _)
  have hnum :
      (16 : ℝ) * margin ≤
        (5000000000000000 : ℝ) *
            (82119 / 100000000000000000000 : ℝ) ^ 2 + certV := by
    norm_num [margin, certV]
  linarith

/-- The enlarged perturbation is dominated by the previous certificate on all
of `[0, ∞)`. -/
lemma margin_mul_denomPoly_le_oldPoly {t : ℝ} (ht : 0 ≤ t) :
    margin * denomPoly t ≤ oldPoly t := by
  have hmargin : 0 ≤ margin := by norm_num [margin]
  rcases le_total t 1 with ht1 | ht1
  · rcases lt_or_ge t innerA with hltA | hgeA
    · -- left of the tiny interval
      have hdistR :
          (82119 / 100000000000000000000 : ℝ) ≤ certR - t := by
        have hRa : certR - innerA =
            (82119 / 100000000000000000000 : ℝ) := by
          norm_num [certR, innerA]
        linarith
      have hd_nonneg : 0 ≤ (82119 / 100000000000000000000 : ℝ) := by
        norm_num
      have hsq : (82119 / 100000000000000000000 : ℝ) ^ 2 ≤
          (t - certR) ^ 2 := by
        have h := pow_le_pow_left₀ hd_nonneg hdistR 2
        have hrew : (certR - t) ^ 2 = (t - certR) ^ 2 := by ring
        rwa [hrew] at h
      have hdom := sixteen_margin_le_oldPoly_of_outside ht hsq
      have hB : denomPoly t ≤ 16 := by
        have h4 : t ^ 4 ≤ 1 := pow_le_one₀ ht ht1
        have h5 : t ^ 5 ≤ 1 := pow_le_one₀ ht ht1
        have h9 : t ^ 9 ≤ 1 := pow_le_one₀ ht ht1
        unfold denomPoly
        linarith
      have hmul : margin * denomPoly t ≤ margin * 16 :=
        mul_le_mul_of_nonneg_left hB hmargin
      linarith
    · by_cases htB : t ≤ innerBSharp
      · -- inside the tightened interval, using the shifted quadratic term
        exact inner_margin_le ht htB
      · -- right of the tightened interval, still in `[0,1]`
        have hgtB : innerBSharp < t := lt_of_not_ge htB
        have hdistR :
            (82119 / 100000000000000000000 : ℝ) ≤ t - certR := by
          have hbR : innerBSharp - certR =
              (87881 / 100000000000000000000 : ℝ) := by
            norm_num [certR, innerBSharp]
          have hle : (82119 / 100000000000000000000 : ℝ) ≤
              (87881 / 100000000000000000000 : ℝ) := by norm_num
          linarith
        have hd_nonneg : 0 ≤ (82119 / 100000000000000000000 : ℝ) := by
          norm_num
        have hsq : (82119 / 100000000000000000000 : ℝ) ^ 2 ≤
            (t - certR) ^ 2 :=
          pow_le_pow_left₀ hd_nonneg hdistR 2
        have hdom := sixteen_margin_le_oldPoly_of_outside ht hsq
        have hB : denomPoly t ≤ 16 := by
          have h4 : t ^ 4 ≤ 1 := pow_le_one₀ ht ht1
          have h5 : t ^ 5 ≤ 1 := pow_le_one₀ ht ht1
          have h9 : t ^ 9 ≤ 1 := pow_le_one₀ ht ht1
          unfold denomPoly
          linarith
        have hmul : margin * denomPoly t ≤ margin * 16 :=
          mul_le_mul_of_nonneg_left hB hmargin
        linarith
  · -- `t ≥ 1`
    have h1 : 1 ≤ t ^ 9 := one_le_pow₀ ht1
    have h4 : t ^ 4 ≤ t ^ 9 := pow_le_pow_right₀ ht1 (by norm_num)
    have h5 : t ^ 9 ≤ t ^ 9 := le_rfl
    have h5' : t ^ 5 ≤ t ^ 9 := pow_le_pow_right₀ ht1 (by norm_num)
    have hB : denomPoly t ≤ 16 * t ^ 9 := by
      unfold denomPoly
      linarith
    have hmid : 0 ≤ 126322063296220224 * t ^ 5 -
        91965669027881031 * t ^ 4 := by
      rw [show 126322063296220224 * t ^ 5 - 91965669027881031 * t ^ 4 =
        t ^ 4 * (126322063296220224 * t - 91965669027881031) by ring]
      exact mul_nonneg (by positivity) (by linarith)
    have hlead : 87915880123192332 * t ^ 9 ≤ oldPoly t := by
      unfold oldPoly
      linarith
    calc
      margin * denomPoly t ≤ margin * (16 * t ^ 9) :=
        mul_le_mul_of_nonneg_left hB hmargin
      _ = (margin * 16) * t ^ 9 := by ring
      _ ≤ 87915880123192332 * t ^ 9 :=
        mul_le_mul_of_nonneg_right (by norm_num [margin]) (by positivity)
      _ ≤ oldPoly t := hlead

lemma orderedNormFive_le_positiveCap {t : ℝ} (ht : 0 ≤ t) :
    orderedNormFive t ≤ positiveCap := by
  have h₅ : 0 < 1 + 3 * t ^ 5 := by positivity
  have h₄ : 0 < 1 + 3 * t ^ 4 := by positivity
  have hg : orderedNormFive t =
      (1 + 15 * t ^ 4 - 12 * t ^ 5) / ((1 + 3 * t ^ 5) * (1 + 3 * t ^ 4)) := by
    unfold orderedNormFive
    field_simp [h₅.ne', h₄.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₅ h₄)]
  have hperturb := margin_mul_denomPoly_le_oldPoly ht
  have hid : positiveCap * ((1 + 3 * t ^ 5) * (1 + 3 * t ^ 4)) -
      (1 + 15 * t ^ 4 - 12 * t ^ 5) =
      (oldPoly t - margin * denomPoly t) / 8084730826818565 := by
    rw [positiveCap_eq_scalarDual_sub]
    unfold FourFourFiveScalarDualM9.positiveCap oldPoly denomPoly margin
    ring
  have hnonneg : 0 ≤ positiveCap * ((1 + 3 * t ^ 5) * (1 + 3 * t ^ 4)) -
      (1 + 15 * t ^ 4 - 12 * t ^ 5) := by
    rw [hid]
    exact div_nonneg (sub_nonneg.mpr hperturb) (by norm_num)
  linarith

variable {A : Type} [DecidableEq A]

/-- Propagate the further tightened equal-ratio scalar bound through the
three-term power mean. -/
lemma ratio_pos_le_of_power_mean_three {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 5 ≤ 3 * Y ^ 4) :
    5 / (1 + Y) - 4 / (1 + X) ≤ positiveCap := by
  let t : ℝ := (X / 3) ^ ((4 : ℝ)⁻¹)
  have ht : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have htn : t ^ 4 = X / 3 := by
    dsimp [t]
    exact Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  have htX : 3 * t ^ 4 = X := by rw [htn]; ring
  have hpow' : (3 * t ^ 4) ^ 5 ≤ 3 * Y ^ 4 := by rwa [htX]
  have hfour : (3 * t ^ 5) ^ 4 ≤ Y ^ 4 := by
    have hid : (3 * t ^ 5) ^ 4 = (3 * t ^ 4) ^ 5 / 3 := by ring
    rw [hid]
    linarith
  have htY : 3 * t ^ 5 ≤ Y :=
    (pow_le_pow_iff_left₀ (by positivity : 0 ≤ 3 * t ^ 5) hY
      (by norm_num : 4 ≠ 0)).mp hfour
  have hcompare : 5 / (1 + Y) ≤ 5 / (1 + 3 * t ^ 5) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  calc
    5 / (1 + Y) - 4 / (1 + X) ≤ 5 / (1 + 3 * t ^ 5) - 4 / (1 + X) := by
      linarith
    _ = 5 / (1 + 3 * t ^ 5) - 4 / (1 + 3 * t ^ 4) := by rw [htX]
    _ = orderedNormFive t := rfl
    _ ≤ positiveCap := orderedNormFive_le_positiveCap ht

/-- The normalized positive coefficient for at most three nonnegative ratios. -/
lemma normalized_pos_sum_le_positiveCap {s : Finset A} (hcard : s.card ≤ 3)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    5 / (1 + ∑ a ∈ s, f a ^ 5) - 4 / (1 + ∑ a ∈ s, f a ^ 4) ≤ positiveCap := by
  have hX : 0 ≤ ∑ a ∈ s, f a ^ 4 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 4
  have hY : 0 ≤ ∑ a ∈ s, f a ^ 5 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 5
  have hpow : (∑ a ∈ s, f a ^ 4) ^ 5 ≤ 3 * (∑ a ∈ s, f a ^ 5) ^ 4 := by
    have h := SafeAgents.Rough.Cap4.FourFourFiveRefined.M8.sum_fourth_fifth_le_card_mul
      (s := s) (f := f) hf
    have hcardR : (s.card : ℝ) ≤ 3 := by exact_mod_cast hcard
    have hY4 : 0 ≤ (∑ a ∈ s, f a ^ 5) ^ 4 := by positivity
    exact h.trans (mul_le_mul_of_nonneg_right hcardR hY4)
  exact ratio_pos_le_of_power_mean_three hX hY hpow

/-- Every exponent-five coefficient on at most four actions is at most
the tightened positive cap. -/
lemma menuCoeff_five_le_positiveCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 5 q a ≤ positiveCap := by
  classical
  rw [SafeAgents.Rough.Cap3.BelowCardFive.M8.menuCoeff_five_eq_normalized_erase
    ht hq ha]
  have hcardErase : (t.erase a).card ≤ 3 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  exact normalized_pos_sum_le_positiveCap hcardErase hratio

/-! ## Ordered sign-count cases and the menu bound -/

/-- The further tightened ordered sign-case estimate for the absolute
coefficient sum on at most four actions. -/
lemma sum_abs_menuCoeff_five_le_absCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ absCap := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ absCap
  have hsum : (∑ a ∈ t, f a) = 1 := by
    dsimp [f]
    exact sum_menuCoeff ht hq
  have hpoint (b : A) : |f b| = f b + 2 * (if f b < 0 then -f b else 0) := by
    split_ifs with h
    · rw [abs_of_neg h]
      ring
    · rw [abs_of_nonneg (le_of_not_gt h)]
      ring
  have habs : (∑ b ∈ t, |f b|) = 1 + 2 * ∑ b ∈ n, -f b := by
    calc
      (∑ b ∈ t, |f b|) = ∑ b ∈ t, (f b + 2 * (if f b < 0 then -f b else 0)) := by
        apply sum_congr rfl
        intro b hb
        exact hpoint b
      _ = (∑ b ∈ t, f b) + 2 * ∑ b ∈ t, (if f b < 0 then -f b else 0) := by
        rw [sum_add_distrib, Finset.mul_sum]
      _ = 1 + 2 * ∑ b ∈ n, -f b := by
        rw [hsum, Finset.sum_filter]
  have hcards : n.card + p.card = t.card := by
    dsimp [n, p]
    exact Finset.card_filter_add_card_filter_not (s := t) (fun a => f a < 0)
  have hex : ∃ a ∈ t, 0 ≤ f a := by
    by_contra! h
    have hlt : (∑ a ∈ t, f a) < ∑ _a ∈ t, (0 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ht (fun a ha => by simpa using h a ha)
    simp only [sum_const_zero] at hlt
    linarith
  obtain ⟨a₀, ha₀, ha₀0⟩ := hex
  have hpnonempty : p.Nonempty :=
    ⟨a₀, Finset.mem_filter.2 ⟨ha₀, not_lt_of_ge ha₀0⟩⟩
  have hp_pos : 0 < p.card := Finset.card_pos.2 hpnonempty
  by_cases hp1 : p.card = 1
  · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.1 hp1
    have hap : a ∈ p := by rw [ha_eq]; simp
    have hat : a ∈ t := (Finset.mem_filter.1 hap).1
    have hsum_p : (∑ b ∈ p, f b) = f a := by rw [ha_eq]; simp
    have hsum_split : (∑ b ∈ n, f b) + (∑ b ∈ p, f b) = 1 := by
      calc
        (∑ b ∈ n, f b) + (∑ b ∈ p, f b) = ∑ b ∈ t, f b := by
          simpa only [n, p] using
            (Finset.sum_filter_add_sum_filter_not t (fun a => f a < 0) f)
        _ = 1 := hsum
    rw [hsum_p] at hsum_split
    have hneg_sum : (∑ b ∈ n, -f b) = f a - 1 := by
      rw [Finset.sum_neg_distrib]
      linarith
    rw [habs, hneg_sum]
    have hfa : f a ≤ positiveCap := by
      dsimp [f]
      exact menuCoeff_five_le_positiveCap ht hcard hq hat
    have hcap : 2 * positiveCap - 1 = absCap := by
      rw [absCap_eq_two_positiveCap_sub_one]
    linarith
  · have hp2 : 2 ≤ p.card := by omega
    have hn_le : n.card ≤ 2 := by omega
    have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * (1 / 10) := by
      calc
        (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, (1 / 10 : ℝ) := by
          apply sum_le_sum
          intro b hb
          have hb' := Finset.mem_filter.1 hb
          dsimp [f]
          exact SafeAgents.Rough.Cap4.FourFourFiveRefined.M8.neg_menuCoeff_five_le_one_tenth_any
            ht hq hb'.1
        _ = (n.card : ℝ) * (1 / 10) := by simp [nsmul_eq_mul]
    have hncardR : (n.card : ℝ) ≤ 2 := by exact_mod_cast hn_le
    have hmul : (n.card : ℝ) * (1 / 10 : ℝ) ≤ 2 * (1 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_right hncardR (by norm_num)
    rw [habs]
    have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) ≤ absCap := by
      norm_num [absCap]
    linarith

/-- The further tightened cap as a canonical four-action menu bound. -/
lemma menuMeanBound_fin_four_five_absCap :
    MenuMeanBound (Fin 4) 4 5 absCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_absCap ht hcard hq

/-- Explicit-fraction form of the tightened canonical finite menu cap. -/
lemma menuMeanBound_fin_four_five_margin :
    MenuMeanBound (Fin 4) 4 5
      (1431516427847466374999999999999985322650100739 /
        1010591353352320625000000000000000000000000000) := by
  change MenuMeanBound (Fin 4) 4 5 absCap
  exact menuMeanBound_fin_four_five_absCap

/-- The same cap uniformly over all action types. -/
lemma universalMenuBound_four_five_absCap : UniversalMenuBound 4 5 absCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_absCap ht hcard hq

/-- Upper bound for the four-action exponent-five sharp constant. -/
lemma sharpMenuConstant_four_five_le_absCap :
    sharpMenuConstant 4 5 ≤ absCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_four_five_absCap

/-- Explicit-fraction upper bound for the sharp constant. -/
lemma sharpMenuConstant_four_five_le_margin :
    sharpMenuConstant 4 5 ≤
      (1431516427847466374999999999999985322650100739 /
        1010591353352320625000000000000000000000000000 : ℝ) := by
  change sharpMenuConstant 4 5 ≤ absCap
  exact sharpMenuConstant_four_five_le_absCap

/-- The new perturbation margin strictly exceeds the immediately preceding margin. -/
lemma margin_gt_previous :
    FourFourFiveMarginM12Precision.margin < margin := by
  norm_num [margin, FourFourFiveMarginM12Precision.margin]

lemma margin_gap_previous :
    margin - FourFourFiveMarginM12Precision.margin =
      152463 / 250000000000000000000000000000 := by
  norm_num [margin, FourFourFiveMarginM12Precision.margin]

/-- The new absolute cap is strictly below the immediately preceding cap. -/
lemma absCap_lt_previous :
    absCap < FourFourFiveMarginM12Precision.absCap := by
  norm_num [absCap, FourFourFiveMarginM12Precision.absCap]

lemma absCap_gap_previous :
    FourFourFiveMarginM12Precision.absCap - absCap =
      152463 / 1010591353352320625000000000000000000000000000 := by
  norm_num [absCap, FourFourFiveMarginM12Precision.absCap]

lemma positiveCap_lt_previous :
    positiveCap < FourFourFiveMarginM12Precision.positiveCap := by
  norm_num [positiveCap, FourFourFiveMarginM12Precision.positiveCap]

lemma positiveCap_gap_previous :
    FourFourFiveMarginM12Precision.positiveCap - positiveCap =
      152463 / 2021182706704641250000000000000000000000000000 := by
  norm_num [positiveCap, FourFourFiveMarginM12Precision.positiveCap]

/-- The sharp constant is strictly below the immediately preceding cap. -/
theorem sharpMenuConstant_four_five_lt_previous :
    sharpMenuConstant 4 5 < FourFourFiveMarginM12Precision.absCap :=
  sharpMenuConstant_four_five_le_absCap.trans_lt absCap_lt_previous

end SafeAgents.Rough.Cap4.FourFourFiveMarginM13Precision

/-! Rational bracket against the audited symmetric witness. -/
namespace SafeAgents.Rough.Cap4.FourFourFiveMarginBracketM13Precision

open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FourFourFiveMarginM13Precision
open SafeAgents.Rough.Cap4.FourFourFiveTighterBracketM13

/-- Rational bracket for the tightened four-action exponent-five cap. -/
theorem sharpMenuConstant_four_five_margin_bracket :
    tightWitnessValue ≤ sharpMenuConstant 4 5 ∧
      sharpMenuConstant 4 5 ≤
        (1431516427847466374999999999999985322650100739 /
          1010591353352320625000000000000000000000000000 : ℝ) := by
  constructor
  · exact tightWitnessValue_le_sharpMenuConstant (by norm_num)
  · exact sharpMenuConstant_four_five_le_margin

/-- Rational identity for the width of the tightened bracket. -/
lemma margin_bracket_width :
    (1431516427847466374999999999999985322650100739 /
        1010591353352320625000000000000000000000000000 : ℝ) - tightWitnessValue =
    (2841905715636915746808195410323007913552388386202151233903003876337314958885474320469 /
      92479971702216290075841070285796869789880317704666486642656938424764375000000000000000000000000000 : ℝ) := by
  norm_num [tightWitnessValue]

/-- The bracket has positive width below `10^-13`. -/
lemma margin_bracket_width_lt :
    0 < (1431516427847466374999999999999985322650100739 /
        1010591353352320625000000000000000000000000000 : ℝ) - tightWitnessValue ∧
    (1431516427847466374999999999999985322650100739 /
        1010591353352320625000000000000000000000000000 : ℝ) - tightWitnessValue < 1 / 10000000000000 := by
  constructor <;> norm_num [tightWitnessValue]

/-- The tightened bracket is strictly narrower than the immediately preceding one. -/
lemma margin_bracket_width_lt_previous :
    (1431516427847466374999999999999985322650100739 /
        1010591353352320625000000000000000000000000000 : ℝ) - tightWitnessValue <
    FourFourFiveMarginM12Precision.absCap - tightWitnessValue := by
  norm_num [FourFourFiveMarginM12Precision.absCap, tightWitnessValue]

end SafeAgents.Rough.Cap4.FourFourFiveMarginBracketM13Precision
