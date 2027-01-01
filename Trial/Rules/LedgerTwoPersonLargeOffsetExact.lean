import Trial.Rules.LedgerTwoPersonLargeOffset

/-!
# Exact horizon-three values on the large-offset centred line

For unit gain, the horizon-three radial value is exactly `h` whenever
`3 / 2 ≤ h`.  The upper bound is a scalar certificate in the shift normal
form; the matching lower bound is the permanent larger shortfall.
-/

namespace SafeAgents.Ledger.TwoPersonLargeOffsetExact

open SafeAgents.Ledger.TwoPersonOffers SafeAgents.Ledger.TwoPersonValue
open SafeAgents.Ledger.TwoPersonValue.SqrtHalf
open SafeAgents.Ledger.TwoPersonMetric SafeAgents.Ledger.TwoPersonStructure
open SafeAgents.Ledger.TwoPersonNormalForm
open SafeAgents.Ledger.TwoPersonRadialTwo
open SafeAgents.Ledger.TwoPersonHorizonTwoGeneral
open SafeAgents.Ledger.TwoPersonLargeOffset

lemma radialTwoFormula_one_eq_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    radialTwoFormula 1 x = x := by
  have hx0 : 0 ≤ x := by linarith
  rw [radialTwoFormula, abs_of_nonneg hx0]
  by_cases h : x ≤ 1
  · have hx1 : x = 1 := le_antisymm h hx
    subst x
    norm_num
  · rw [if_neg h]

lemma radialTwoFormula_one_le_one_of_mem {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    radialTwoFormula 1 x ≤ 1 := by
  apply radialTwoFormula_one_le_one
  rwa [abs_of_nonneg hx0]

lemma abs_half_add_add_abs_half_sub_le_one {a b : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |(a + b) / 2| + |(a - b) / 2| ≤ 1 := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hadd : |(a + b) / 2| = |a + b| / 2 := by
    rw [abs_div]
    norm_num
  have hsub : |(a - b) / 2| = |a - b| / 2 := by
    rw [abs_div]
    norm_num
  rw [hadd, hsub]
  rcases abs_cases (a + b) with ⟨hab, _⟩ | ⟨hab, _⟩ <;>
    rcases abs_cases (a - b) with ⟨hba, _⟩ | ⟨hba, _⟩ <;>
    rw [hab, hba] <;> linarith [ha'.1, ha'.2, hb'.1, hb'.2]

/-- The scalar large-offset certificate when the false continuation has the
smaller half-difference.  Here `t = -Δh ≥ 0`. -/
lemma min_largeOffset_le_core {h p q dm t : ℝ}
    (hh : 3 / 2 ≤ h) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (ht : 0 ≤ t) (hcons : |dm| + t ≤ 1) :
    min (q * dm + radialTwoFormula 1 (h - q * t))
      (-p * dm + radialTwoFormula 1 (h + p * t)) ≤ h := by
  have hp1 : p ≤ 1 := by linarith
  have hq1 : q ≤ 1 := by linarith
  have ht1 : t ≤ 1 := by
    have := abs_nonneg dm
    linarith
  have hdm_upper : dm ≤ 1 - t := by
    have hd : |dm| ≤ 1 - t := by linarith
    exact (le_abs_self dm).trans hd
  have hy : 1 ≤ h + p * t := by
    have := mul_nonneg hp ht
    linarith
  rw [radialTwoFormula_one_eq_of_one_le hy]
  by_cases hB : h < -p * dm + (h + p * t)
  · have hB' : h < h + p * (t - dm) := by
      convert hB using 1 <;> ring
    have hprod : 0 < p * (t - dm) := by linarith
    have hp_pos : 0 < p := by
      by_contra! hpnot
      have hp0 : p = 0 := le_antisymm hpnot hp
      subst p
      norm_num at hprod
    have hdm_t : dm < t := by
      by_contra! hnot
      have hnonpos : p * (t - dm) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hp (by linarith)
      linarith
    have hA : q * dm + radialTwoFormula 1 (h - q * t) ≤ h := by
      by_cases ht_half : t ≤ 1 / 2
      · have hqt : q * t ≤ 1 / 2 := by
          have hm := mul_le_mul hq1 ht_half ht (by norm_num : (0 : ℝ) ≤ 1)
          simpa using hm
        have hx : 1 ≤ h - q * t := by linarith
        rw [radialTwoFormula_one_eq_of_one_le hx]
        have hq_dm : q * dm ≤ q * t :=
          mul_le_mul_of_nonneg_left hdm_t.le hq
        linarith
      · have ht_half : 1 / 2 ≤ t := by linarith
        by_cases hx : 1 ≤ h - q * t
        · rw [radialTwoFormula_one_eq_of_one_le hx]
          have hq_dm : q * dm ≤ q * (1 - t) :=
            mul_le_mul_of_nonneg_left hdm_upper hq
          have hnonpos : q * (1 - 2 * t) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hq (by linarith)
          nlinarith
        · have hqt : q * t ≤ t := by
            simpa using mul_le_mul_of_nonneg_right hq1 ht
          have hx0 : 0 ≤ h - q * t := by linarith
          have hx1 : h - q * t ≤ 1 := by linarith
          have hf1 : radialTwoFormula 1 (h - q * t) ≤ 1 :=
            radialTwoFormula_one_le_one_of_mem hx0 hx1
          have hq_dm : q * dm ≤ q * (1 - t) :=
            mul_le_mul_of_nonneg_left hdm_upper hq
          have hqprod : q * (1 - t) ≤ 1 / 2 := by
            have h1t0 : 0 ≤ 1 - t := by linarith
            have h1th : 1 - t ≤ 1 / 2 := by linarith
            have hm := mul_le_mul hq1 h1th h1t0 (by norm_num : (0 : ℝ) ≤ 1)
            simpa using hm
          linarith
    exact (min_le_left _ _).trans hA
  · have hBle : -p * dm + (h + p * t) ≤ h := by linarith
    exact (min_le_right _ _).trans hBle

/-- The scalar large-offset certificate for either orientation of the two
continuation half-differences. -/
lemma min_largeOffset_le {h p q dm dh : ℝ}
    (hh : 3 / 2 ≤ h) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (hcons : |dm| + |dh| ≤ 1) :
    min (q * dm + radialTwoFormula 1 (h + q * dh))
      (-p * dm + radialTwoFormula 1 (h - p * dh)) ≤ h := by
  by_cases hdh : dh ≤ 0
  · have hcore := min_largeOffset_le_core (p := p) (q := q) (dm := dm)
      (t := -dh) hh hp hq hpq (by linarith) (by
        simpa [abs_of_nonpos hdh] using hcons)
    convert hcore using 1 <;> ring
  · have hdh0 : 0 ≤ dh := by linarith
    have hcore := min_largeOffset_le_core (p := q) (q := p) (dm := -dm)
      (t := dh) hh hq hp (by linarith) hdh0 (by
        simpa [abs_of_nonneg hdh0] using hcons)
    rw [min_comm]
    convert hcore using 1 <;> ring

/-- Every horizon-three first offer at a sufficiently large positive centred
state has continuation value at most the current larger shortfall. -/
theorem value_three_center_upper_of_three_half_le {h : ℝ} (hh : 3 / 2 ≤ h) :
    value 1 3 (h, -h) ≤ h := by
  rw [show 3 = 2 + 1 by norm_num,
    value_succ_eq_sSup_shiftValues 1 (by norm_num) 2]
  have hne : (shiftValues 1 (value 1 2) (h, -h)).Nonempty := by
    rw [← nextValues_eq_shiftValues 1 (by norm_num)]
    exact nextValues_nonempty (by norm_num) _ _
  apply csSup_le hne
  rintro x ⟨d, rfl⟩
  let p := d.p
  let q := 1 - d.p
  let a := d.xf - d.xt
  let b := d.yf - d.yt
  let dm := (a + b) / 2
  let dh := (a - b) / 2
  have hp : 0 ≤ p := d.hp0
  have hq : 0 ≤ q := by
    dsimp [q]
    linarith [d.hp1]
  have hpq : p + q = 1 := by
    dsimp [p, q]
    ring
  have ha : |a| ≤ 1 := by
    rw [abs_le]
    constructor <;> dsimp [a] <;> linarith [d.hxf, d.hxt]
  have hb : |b| ≤ 1 := by
    rw [abs_le]
    constructor <;> dsimp [b] <;> linarith [d.hyf, d.hyt]
  have hcons : |dm| + |dh| ≤ 1 := by
    dsimp [dm, dh]
    exact abs_half_add_add_abs_half_sub_le_one ha hb
  have hmidf : mid (h + d.xf, -h + d.yf) = q * dm := by
    dsimp [mid, p, q, dm, a, b]
    linear_combination (d.hx + d.hy) / 2
  have hmidt : mid (h + d.xt, -h + d.yt) = -p * dm := by
    dsimp [mid, p, q, dm, a, b]
    linear_combination (d.hx + d.hy) / 2
  have hhalff : halfDiff (h + d.xf, -h + d.yf) = h + q * dh := by
    dsimp [halfDiff, p, q, dh, a, b]
    linear_combination (d.hx - d.hy) / 2
  have hhalft : halfDiff (h + d.xt, -h + d.yt) = h - p * dh := by
    dsimp [halfDiff, p, q, dh, a, b]
    linear_combination (d.hx - d.hy) / 2
  change min (value 1 2 (h + d.xf, -h + d.yf))
    (value 1 2 (h + d.xt, -h + d.yt)) ≤ h
  rw [value_two_eq (by norm_num : (0 : ℝ) < 1),
    value_two_eq (by norm_num : (0 : ℝ) < 1), hmidf, hmidt, hhalff, hhalft]
  exact min_largeOffset_le hh hp hq hpq hcons

theorem value_three_center_lower_of_nonneg {h : ℝ} (hh : 0 ≤ h) :
    h ≤ value 1 3 (h, -h) := by
  have hmax := max_le_value (G := 1) (by norm_num) 3 (h, -h)
  rwa [max_eq_left (by linarith : -h ≤ h)] at hmax

/-- The exact unit-gain horizon-three radial value at and above the large
offset threshold `3 / 2`. -/
theorem radialValue_three_eq_of_three_half_le {h : ℝ} (hh : 3 / 2 ≤ h) :
    radialValue 1 3 h = h := by
  apply le_antisymm
  · exact value_three_center_upper_of_three_half_le hh
  · exact value_three_center_lower_of_nonneg (by linarith)

/-- Evenness gives the same exact value on the negative large-offset ray. -/
theorem radialValue_three_eq_of_three_half_le_abs {h : ℝ} (hh : 3 / 2 ≤ |h|) :
    radialValue 1 3 h = |h| := by
  by_cases hh0 : 0 ≤ h
  · rw [abs_of_nonneg hh0] at hh ⊢
    exact radialValue_three_eq_of_three_half_le hh
  · have hlt : h < 0 := lt_of_not_ge hh0
    rw [abs_of_neg hlt]
    have heven : radialValue 1 3 (-h) = radialValue 1 3 h :=
      centerValue_even 1 3 h
    rw [← heven]
    apply radialValue_three_eq_of_three_half_le
    rwa [abs_of_neg hlt] at hh

/-- At every positive gain bound, the exact horizon-three radial value is
`|h|` throughout the large-offset regime `3 * G / 2 ≤ |h|`. -/
theorem radialValue_three_eq_of_largeOffset {G h : ℝ} (hG : 0 < G)
    (hh : 3 * G / 2 ≤ |h|) : radialValue G 3 h = |h| := by
  have hunit : 3 / 2 ≤ |h / G| := by
    rw [abs_div, abs_of_pos hG]
    apply (le_div_iff₀ hG).2
    convert hh using 1 <;> ring
  have hu := radialValue_three_eq_of_three_half_le_abs hunit
  have hscale : radialValue G 3 h = G * radialValue 1 3 (h / G) := by
    simpa only [mul_one, mul_div_cancel₀ h hG.ne'] using
      (radialValue_scale (G := 1) (c := G) (by norm_num) hG 3 (h / G))
  calc
    radialValue G 3 h = G * radialValue 1 3 (h / G) := hscale
    _ = G * |h / G| := by rw [hu]
    _ = |h| := by
      rw [abs_div, abs_of_pos hG]
      field_simp [hG.ne']

/-- The same exact large-offset result in uncentred value notation. -/
theorem value_three_center_eq_of_largeOffset {G h : ℝ} (hG : 0 < G)
    (hh : 3 * G / 2 ≤ |h|) : value G 3 (h, -h) = |h| :=
  radialValue_three_eq_of_largeOffset hG hh

/-- The active scalar estimate at the rational large-offset point.  Here
`x = 53/54 - q*t` and `y = 53/54 + p*t`, with `0 ≤ x ≤ 1 ≤ y`. -/
lemma weighted_largeOffset_active_le {p q t x y : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy1 : 1 ≤ y)
    (hx : x = 53 / 54 - q * t) (hy : y = 53 / 54 + p * t)
    (hA : 55 / 54 < q * (1 - t) + radialTwoFormula 1 x) :
    p * radialTwoFormula 1 x + q * radialTwoFormula 1 y ≤ 55 / 54 := by
  let u := Real.sqrt (3 - 2 * x)
  let g := (u - 1) ^ 2
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu1 : 1 ≤ u := by
    dsimp [u]
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    apply Real.sqrt_le_sqrt
    linarith
  have hu_sq : u ^ 2 = 3 - 2 * x := by
    dsimp [u]
    exact Real.sq_sqrt (by linarith)
  have hg0 : 0 ≤ g := sq_nonneg _
  have hfx : radialTwoFormula 1 x = x + g := by
    rw [radialTwoFormula, abs_of_nonneg hx0, if_pos hx1]
    norm_num only [div_one, mul_one]
    dsimp [g]
    nlinarith [hu_sq]
  have hfy : radialTwoFormula 1 y = y :=
    radialTwoFormula_one_eq_of_one_le hy1
  have hmean : p * x + q * y = 53 / 54 := by
    rw [hx, hy]
    linear_combination (53 / 54) * hpq
  have hF : p * radialTwoFormula 1 x + q * radialTwoFormula 1 y =
      53 / 54 + p * g := by
    rw [hfx, hfy]
    linear_combination hmean
  have hqt : q * t = 53 / 54 - x := by rw [hx]; ring
  have hqlower : 2 < q + 2 * x + g := by
    rw [hfx] at hA
    nlinarith
  have hp_le : p ≤ 3 - 2 * u := by
    have hid : 1 + 2 * x + g = 5 - 2 * u := by
      dsimp [g]
      nlinarith [hu_sq]
    nlinarith
  have hboundary : (3 - 2 * u) * g ≤ 1 / 27 := by
    have hb := boundary_u_le hu1
    have hden : 0 < 1 + (u - 1) ^ 2 := by positivity
    have hb' : ((5 - 2 * u - 2 * (53 / 54 : ℝ)) * g) /
        (1 + (u - 1) ^ 2) ≤ 1 / 27 := by
      convert hb using 1 <;> ring
    have hb'' := (div_le_iff₀ hden).mp hb'
    dsimp [g] at hb'' ⊢
    nlinarith
  rw [hF]
  have hpg : p * g ≤ (3 - 2 * u) * g :=
    mul_le_mul_of_nonneg_right hp_le hg0
  linarith

end SafeAgents.Ledger.TwoPersonLargeOffsetExact
