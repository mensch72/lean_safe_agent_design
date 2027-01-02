import Trial.Rules.RoughCapFourFourSixPerturbRootPrecisionM7

/-!
# Four-action exponent six: a strict scalar-certificate tightening

This file strengthens the preceding four-action exponent-six cap
`889 / 625` to `142239 / 100000`.  The two-negative scalar parameter is
now `B = 42239 / 200000`, rather than `132 / 625`; the fourth-entry ratio
argument remains at `31 / 20`.  With `L = (20 / 31)^6` and
`t0 = 25 / (6 * (6 + B)) = 2500000 / 3726717`, the exact certificate
remainder is

`B * (1 + L) - (5 / 3) * t0^5 =
1441143337467375737996194567241674160884889 /
382783743887143285075910032163722776676270200000 > 0`.

Thus the same separable sixth-degree argument proves the two-negative
bound with the smaller `B`, and the absolute-coefficient cap is
`C = 1 + 2 * B = 142239 / 100000 = 1.42239`.  This is strictly below
`889 / 625` by `1 / 100000`.  The packaged finite and universal menu
bounds, the sharp-constant upper bound, and the rational bracket are
proved below.  This is an explicit upper bound, not a claim of
optimality; the lower endpoint is the previously proved symmetric
witness `7092442201565119 / 5000000000000000`.
-/

namespace SafeAgents.Rough.Cap4.FourFourSixRatio42239M7

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FourFourSixGlobalMajorant.M8
open SafeAgents.Rough.Cap4.FourFourSixTightenM6

set_option maxHeartbeats 4000000

/-- The optimized two-negative scalar cap. -/
noncomputable def newTwoNegCapRatio42239M7 : ℝ := 42239 / 200000

/-- The resulting four-action absolute-coefficient cap. -/
noncomputable def newAbsCapRatio42239M7 : ℝ := 142239 / 100000

/-- Pointwise minimum of the separable sixth-degree polynomial. -/
lemma phi_lower_bound_Ratio42239M7 {t : ℝ} (ht : 0 ≤ t) :
    -(5 / 6) * (25 / (6 * (6 + (42239 / 200000 : ℝ)))) ^ 5 ≤
      -5 * t ^ 5 + (6 + (42239 / 200000 : ℝ)) * t ^ 6 := by
  let B : ℝ := 42239 / 200000
  let t0 : ℝ := 25 / (6 * (6 + B))
  have ht0pos : 0 < t0 := by
    dsimp [t0, B]
    norm_num
  let rho : ℝ := t / t0
  have hrho : 0 ≤ rho := div_nonneg ht ht0pos.le
  have hfac :
      -5 * t ^ 5 + (6 + B) * t ^ 6 + (5 / 6) * t0 ^ 5 =
        (5 / 6) * t0 ^ 5 * (rho - 1) ^ 2 *
          (5 * rho ^ 4 + 4 * rho ^ 3 + 3 * rho ^ 2 + 2 * rho + 1) := by
    dsimp [rho, t0, B]
    field_simp
    ring
  have hpoly : 0 ≤ 5 * rho ^ 4 + 4 * rho ^ 3 + 3 * rho ^ 2 + 2 * rho + 1 := by
    positivity
  have hsq : 0 ≤ (rho - 1) ^ 2 := sq_nonneg _
  have hcoef : 0 ≤ (5 / 6) * t0 ^ 5 := by positivity
  have hprod : 0 ≤ (5 / 6) * t0 ^ 5 * (rho - 1) ^ 2 *
      (5 * rho ^ 4 + 4 * rho ^ 3 + 3 * rho ^ 2 + 2 * rho + 1) :=
    mul_nonneg (mul_nonneg hcoef hsq) hpoly
  linarith

/-- Direct two-negative ratio bound with the fourth-entry denominator term. -/
lemma two_neg_ratio_le_ratio42239M7 {x y r : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hr0 : 0 < r) (hr : r ≤ 31 / 20) :
    ((5 * x - 6) / x ^ 6 + (5 * y - 6) / y ^ 6) /
        (1 + 1 / x ^ 6 + 1 / y ^ 6 + 1 / r ^ 6) ≤
      newTwoNegCapRatio42239M7 := by
  let B : ℝ := 42239 / 200000
  let L : ℝ := (20 / 31 : ℝ) ^ 6
  let t0 : ℝ := 25 / (6 * (6 + B))
  let u : ℝ := 1 / x
  let v : ℝ := 1 / y
  have hEpos : 0 < 1 + 1 / x ^ 6 + 1 / y ^ 6 + 1 / r ^ 6 := by positivity
  have hrinv : L ≤ 1 / r ^ 6 := by
    dsimp [L]
    have hr6le : r ^ 6 ≤ (31 / 20 : ℝ) ^ 6 := by gcongr
    have hbase : (20 / 31 : ℝ) ^ 6 = 1 / (31 / 20 : ℝ) ^ 6 := by norm_num
    rw [hbase]
    exact one_div_le_one_div_of_le (by positivity) hr6le
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hu := phi_lower_bound_Ratio42239M7 (t := u) hu0
  have hv := phi_lower_bound_Ratio42239M7 (t := v) hv0
  have hPstar : 0 ≤ B * (1 + L) - (5 / 3) * t0 ^ 5 := by
    dsimp [B, L, t0]
    norm_num
  have hux : (5 * x - 6) / x ^ 6 = 5 * u ^ 5 - 6 * u ^ 6 := by
    dsimp [u]
    field_simp [hx.ne']
  have hvy : (5 * y - 6) / y ^ 6 = 5 * v ^ 5 - 6 * v ^ 6 := by
    dsimp [v]
    field_simp [hy.ne']
  have hNbound : (5 * x - 6) / x ^ 6 + (5 * y - 6) / y ^ 6 ≤
      B * (1 + L + u ^ 6 + v ^ 6) := by
    rw [hux, hvy]
    have hsum := add_le_add hu hv
    have hsum' : -(5 / 3) * t0 ^ 5 ≤
        -5 * u ^ 5 + (6 + B) * u ^ 6 + (-5 * v ^ 5 + (6 + B) * v ^ 6) := by
      dsimp [B, t0] at hsum ⊢
      linarith
    let rest : ℝ :=
      -5 * u ^ 5 + (6 + B) * u ^ 6 + (-5 * v ^ 5 + (6 + B) * v ^ 6)
    have hrest' := add_le_add_left hsum' ((5 / 3) * t0 ^ 5)
    have hrest : 0 ≤ rest + (5 / 3) * t0 ^ 5 := by
      have hleft : -(5 / 3) * t0 ^ 5 + (5 / 3) * t0 ^ 5 = 0 := by ring
      rw [hleft] at hrest'
      simpa [rest] using hrest'
    have hcomb : 0 ≤ B * (1 + L) + rest := by
      have hsumpos := add_nonneg hPstar hrest
      have heq : (B * (1 + L) - (5 / 3) * t0 ^ 5) +
          (rest + (5 / 3) * t0 ^ 5) = B * (1 + L) + rest := by ring
      rwa [heq] at hsumpos
    have hid : B * (1 + L + u ^ 6 + v ^ 6) -
        (5 * u ^ 5 - 6 * u ^ 6 + (5 * v ^ 5 - 6 * v ^ 6)) =
        B * (1 + L) + rest := by
      dsimp [rest]
      ring
    have hnonneg : 0 ≤ B * (1 + L + u ^ 6 + v ^ 6) -
        (5 * u ^ 5 - 6 * u ^ 6 + (5 * v ^ 5 - 6 * v ^ 6)) := by
      rw [hid]
      exact hcomb
    linarith
  have hEge : 1 + L + u ^ 6 + v ^ 6 ≤
      1 + 1 / x ^ 6 + 1 / y ^ 6 + 1 / r ^ 6 := by
    have hu6 : u ^ 6 = 1 / x ^ 6 := by
      dsimp [u]
      rw [one_div_pow]
    have hv6 : v ^ 6 = 1 / y ^ 6 := by
      dsimp [v]
      rw [one_div_pow]
    rw [hu6, hv6]
    linarith
  have hBE : (5 * x - 6) / x ^ 6 + (5 * y - 6) / y ^ 6 ≤
      B * (1 + 1 / x ^ 6 + 1 / y ^ 6 + 1 / r ^ 6) := by
    have hBnonneg : 0 ≤ B := by dsimp [B]; norm_num
    have hmul := mul_le_mul_of_nonneg_left hEge hBnonneg
    linarith
  have hgoal : ((5 * x - 6) / x ^ 6 + (5 * y - 6) / y ^ 6) /
      (1 + 1 / x ^ 6 + 1 / y ^ 6 + 1 / r ^ 6) ≤ B := by
    rw [div_le_iff₀ hEpos]
    exact hBE
  simpa [B, newTwoNegCapRatio42239M7] using hgoal

variable {A : Type} [DecidableEq A]

/-- In the two-negative sign case, the fourth, nonnegative coefficient on at
most four actions has minimum-scaled ratio at most `31 / 20`.  The previous
`8 / 5` bound supplies only the fourth entry's denominator contribution. -/
lemma fourth_ratio_le_31_twenty {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a)
    {a₀ a b c : A} (ha₀ : a₀ ∈ t) (hmin : ∀ d ∈ t, q a₀ ≤ q d)
    (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t)
    (ha0a : a ≠ a₀) (ha0b : b ≠ a₀) (ha0c : c ≠ a₀)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hfa : menuCoeff t 6 q a < 0) (hfb : menuCoeff t 6 q b < 0)
    (hfc : 0 ≤ menuCoeff t 6 q c) :
    q c / q a₀ ≤ 31 / 20 := by
  classical
  let Z₅ : ℝ := ∑ d ∈ t, q d ^ (-5 : ℝ)
  let Z₆ : ℝ := ∑ d ∈ t, q d ^ (-6 : ℝ)
  let μ : ℝ := Z₅ / Z₆
  have hZ₅ : 0 < Z₅ := by
    dsimp [Z₅]
    exact sum_pos (fun d hd => Real.rpow_pos_of_pos (hq d hd) _) ht
  have hZ₆ : 0 < Z₆ := by
    dsimp [Z₆]
    exact sum_pos (fun d hd => Real.rpow_pos_of_pos (hq d hd) _) ht
  have hμ : 0 < μ := div_pos hZ₅ hZ₆
  have hq0 : 0 < q a₀ := hq a₀ ha₀
  have hcoeff_c : menuCoeff t 6 q c =
      (q c ^ (-6 : ℝ) / Z₆) * (6 - 5 * q c / μ) := by
    dsimp [μ, Z₅, Z₆]
    exact SafeAgents.Rough.Cap3.BelowCardSix.M9.menuCoeff_six_eq_ratio ht hq hc
  have hweight_c : 0 < q c ^ (-6 : ℝ) / Z₆ :=
    div_pos (Real.rpow_pos_of_pos (hq c hc) _) hZ₆
  have hbracket_c : 0 ≤ 6 - 5 * q c / μ := by
    by_contra! h
    have hneg : menuCoeff t 6 q c < 0 := by
      rw [hcoeff_c]
      exact mul_neg_of_pos_of_neg hweight_c h
    linarith
  have hc_le : q c ≤ (6 / 5 : ℝ) * μ := by
    have hdiv : 5 * q c / μ ≤ 6 := by linarith
    have hmul := (div_le_iff₀ hμ).1 hdiv
    linarith
  have hr_old : q c / q a₀ ≤ 8 / 5 :=
    SafeAgents.Rough.Cap4.FourFourSixFourthRatioPrecisionTightenM9.fourth_ratio_le_eight_fifths
      ht hcard hq ha₀ hmin ha hb hc ha0a ha0b ha0c hab hac hbc hfa hfb hfc
  by_contra hgt
  have hgt' : (31 / 20 : ℝ) < q c / q a₀ := not_le.mp hgt
  have hc_gt : (31 / 20 : ℝ) * q a₀ < q c := (lt_div_iff₀ hq0).mp hgt'
  have hμ_gt : (31 / 24 : ℝ) * q a₀ < μ := by
    have hstep : (31 / 20 : ℝ) * q a₀ < (6 / 5) * μ := lt_of_lt_of_le hc_gt hc_le
    linarith
  have hcoeff_a : menuCoeff t 6 q a =
      (q a ^ (-6 : ℝ) / Z₆) * (6 - 5 * q a / μ) := by
    dsimp [μ, Z₅, Z₆]
    exact SafeAgents.Rough.Cap3.BelowCardSix.M9.menuCoeff_six_eq_ratio ht hq ha
  have hweight_a : 0 < q a ^ (-6 : ℝ) / Z₆ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₆
  have hbracket_a : 6 - 5 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-6 : ℝ) / Z₆) * (6 - 5 * q a / μ) :=
      mul_nonneg hweight_a.le h
    linarith
  have ha_gt_mu : (6 / 5 : ℝ) * μ < q a := by
    have h1 : 6 < 5 * q a / μ := by linarith
    have h2 : 6 * μ < 5 * q a := (lt_div_iff₀ hμ).mp h1
    linarith
  have hcoeff_b : menuCoeff t 6 q b =
      (q b ^ (-6 : ℝ) / Z₆) * (6 - 5 * q b / μ) := by
    dsimp [μ, Z₅, Z₆]
    exact SafeAgents.Rough.Cap3.BelowCardSix.M9.menuCoeff_six_eq_ratio ht hq hb
  have hweight_b : 0 < q b ^ (-6 : ℝ) / Z₆ :=
    div_pos (Real.rpow_pos_of_pos (hq b hb) _) hZ₆
  have hbracket_b : 6 - 5 * q b / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q b ^ (-6 : ℝ) / Z₆) * (6 - 5 * q b / μ) :=
      mul_nonneg hweight_b.le h
    linarith
  have hb_gt_mu : (6 / 5 : ℝ) * μ < q b := by
    have h1 : 6 < 5 * q b / μ := by linarith
    have h2 : 6 * μ < 5 * q b := (lt_div_iff₀ hμ).mp h1
    linarith
  have ha_gt : (31 / 20 : ℝ) * q a₀ < q a := by linarith
  have hb_gt : (31 / 20 : ℝ) * q a₀ < q b := by linarith
  let x : ℝ := q a / q a₀
  let y : ℝ := q b / q a₀
  let r : ℝ := q c / q a₀
  have hx3120 : (31 / 20 : ℝ) < x := by
    dsimp [x]
    exact (lt_div_iff₀ hq0).2 ha_gt
  have hy3120 : (31 / 20 : ℝ) < y := by
    dsimp [y]
    exact (lt_div_iff₀ hq0).2 hb_gt
  have hr3120 : (31 / 20 : ℝ) < r := hgt'
  have hxpos : 0 < x := by linarith
  have hypos : 0 < y := by linarith
  have hrpos : 0 < r := by linarith
  have hsubset : ({a₀, a, b, c} : Finset A) ⊆ t := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact ha₀
    · exact ha
    · exact hb
    · exact hc
  have hsetcard : ({a₀, a, b, c} : Finset A).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp_all [Ne.symm]
  have hseteq : ({a₀, a, b, c} : Finset A) = t :=
    Finset.eq_of_subset_of_card_le hsubset (by rw [hsetcard]; exact hcard)
  have hZ5sum : Z₅ = q a₀ ^ (-5 : ℝ) + q a ^ (-5 : ℝ) +
      q b ^ (-5 : ℝ) + q c ^ (-5 : ℝ) := by
    dsimp [Z₅]
    rw [← hseteq]
    rw [Finset.sum_insert (by simp [Ne.symm ha0a, Ne.symm ha0b, Ne.symm ha0c]),
      Finset.sum_insert (by simp [hab, hac]),
      Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
    ring
  have hZ6sum : Z₆ = q a₀ ^ (-6 : ℝ) + q a ^ (-6 : ℝ) +
      q b ^ (-6 : ℝ) + q c ^ (-6 : ℝ) := by
    dsimp [Z₆]
    rw [← hseteq]
    rw [Finset.sum_insert (by simp [Ne.symm ha0a, Ne.symm ha0b, Ne.symm ha0c]),
      Finset.sum_insert (by simp [hab, hac]),
      Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
    ring
  have hqa5 : q a ^ (-5 : ℝ) = q a₀ ^ (-5 : ℝ) * x ^ (-5 : ℝ) := by
    have hqd : q a = q a₀ * x := by dsimp [x]; field_simp [hq0.ne']
    rw [hqd, Real.mul_rpow hq0.le hxpos.le]
  have hqb5 : q b ^ (-5 : ℝ) = q a₀ ^ (-5 : ℝ) * y ^ (-5 : ℝ) := by
    have hqd : q b = q a₀ * y := by dsimp [y]; field_simp [hq0.ne']
    rw [hqd, Real.mul_rpow hq0.le hypos.le]
  have hqc5 : q c ^ (-5 : ℝ) = q a₀ ^ (-5 : ℝ) * r ^ (-5 : ℝ) := by
    have hqd : q c = q a₀ * r := by dsimp [r]; field_simp [hq0.ne']
    rw [hqd, Real.mul_rpow hq0.le hrpos.le]
  have hqa6 : q a ^ (-6 : ℝ) = q a₀ ^ (-6 : ℝ) * x ^ (-6 : ℝ) := by
    have hqd : q a = q a₀ * x := by dsimp [x]; field_simp [hq0.ne']
    rw [hqd, Real.mul_rpow hq0.le hxpos.le]
  have hqb6 : q b ^ (-6 : ℝ) = q a₀ ^ (-6 : ℝ) * y ^ (-6 : ℝ) := by
    have hqd : q b = q a₀ * y := by dsimp [y]; field_simp [hq0.ne']
    rw [hqd, Real.mul_rpow hq0.le hypos.le]
  have hqc6 : q c ^ (-6 : ℝ) = q a₀ ^ (-6 : ℝ) * r ^ (-6 : ℝ) := by
    have hqd : q c = q a₀ * r := by dsimp [r]; field_simp [hq0.ne']
    rw [hqd, Real.mul_rpow hq0.le hrpos.le]
  have hZ5form : Z₅ = q a₀ ^ (-5 : ℝ) *
      (1 + x ^ (-5 : ℝ) + y ^ (-5 : ℝ) + r ^ (-5 : ℝ)) := by
    rw [hZ5sum, hqa5, hqb5, hqc5]
    ring
  have hZ6form : Z₆ = q a₀ ^ (-6 : ℝ) *
      (1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ) + r ^ (-6 : ℝ)) := by
    rw [hZ6sum, hqa6, hqb6, hqc6]
    ring
  have hrR : r ≤ 8 / 5 := by
    dsimp [r]
    exact hr_old
  have hbase5 : (31 / 20 : ℝ) ^ (-5 : ℝ) = (20 / 31 : ℝ) ^ 5 := by
    rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have hbaseR6 : (8 / 5 : ℝ) ^ (-6 : ℝ) = (5 / 8 : ℝ) ^ 6 := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have hx5lt : x ^ (-5 : ℝ) < (20 / 31 : ℝ) ^ 5 := by
    have h := Real.rpow_lt_rpow_of_neg (by norm_num : (0 : ℝ) < 31 / 20) hx3120
      (by norm_num : (-5 : ℝ) < 0)
    rwa [hbase5] at h
  have hy5lt : y ^ (-5 : ℝ) < (20 / 31 : ℝ) ^ 5 := by
    have h := Real.rpow_lt_rpow_of_neg (by norm_num : (0 : ℝ) < 31 / 20) hy3120
      (by norm_num : (-5 : ℝ) < 0)
    rwa [hbase5] at h
  have hr5lt : r ^ (-5 : ℝ) < (20 / 31 : ℝ) ^ 5 := by
    have h := Real.rpow_lt_rpow_of_neg (by norm_num : (0 : ℝ) < 31 / 20) hr3120
      (by norm_num : (-5 : ℝ) < 0)
    rwa [hbase5] at h
  have hA_lt : 1 + x ^ (-5 : ℝ) + y ^ (-5 : ℝ) + r ^ (-5 : ℝ) <
      (38229151 / 28629151 : ℝ) := by
    have hval : (38229151 / 28629151 : ℝ) = 1 + 3 * (20 / 31 : ℝ) ^ 5 := by norm_num
    rw [hval]
    linarith
  have hr6ge : (5 / 8 : ℝ) ^ 6 ≤ r ^ (-6 : ℝ) := by
    have h := Real.rpow_le_rpow_of_nonpos hrpos hrR (by norm_num : (-6 : ℝ) ≤ 0)
    rwa [hbaseR6] at h
  have hB_ge : (277769 / 262144 : ℝ) ≤
      1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ) + r ^ (-6 : ℝ) := by
    have hval : (277769 / 262144 : ℝ) = 1 + (5 / 8 : ℝ) ^ 6 := by norm_num
    have hx6nonneg : 0 ≤ x ^ (-6 : ℝ) := (Real.rpow_pos_of_pos hxpos _).le
    have hy6nonneg : 0 ≤ y ^ (-6 : ℝ) := (Real.rpow_pos_of_pos hypos _).le
    rw [hval]
    linarith
  have hm_eq : μ / q a₀ =
      (1 + x ^ (-5 : ℝ) + y ^ (-5 : ℝ) + r ^ (-5 : ℝ)) /
        (1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ) + r ^ (-6 : ℝ)) := by
    have hpow : q a₀ ^ (-6 : ℝ) * q a₀ = q a₀ ^ (-5 : ℝ) := by
      calc
        q a₀ ^ (-6 : ℝ) * q a₀ = q a₀ ^ (-6 : ℝ) * q a₀ ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        _ = q a₀ ^ (-6 + 1 : ℝ) := (Real.rpow_add hq0 (-6) 1).symm
        _ = q a₀ ^ (-5 : ℝ) := by norm_num
    have hq5 : q a₀ ^ (-5 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
    dsimp [μ]
    rw [hZ5form, hZ6form]
    calc
      (q a₀ ^ (-5 : ℝ) * (1 + x ^ (-5 : ℝ) + y ^ (-5 : ℝ) + r ^ (-5 : ℝ))) /
          (q a₀ ^ (-6 : ℝ) * (1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ) + r ^ (-6 : ℝ))) /
            q a₀
          = (q a₀ ^ (-5 : ℝ) * (1 + x ^ (-5 : ℝ) + y ^ (-5 : ℝ) + r ^ (-5 : ℝ))) /
              ((q a₀ ^ (-6 : ℝ) * (1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ) + r ^ (-6 : ℝ))) * q a₀) := by
            rw [div_div]
      _ = (q a₀ ^ (-5 : ℝ) * (1 + x ^ (-5 : ℝ) + y ^ (-5 : ℝ) + r ^ (-5 : ℝ))) /
              (q a₀ ^ (-5 : ℝ) * (1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ) + r ^ (-6 : ℝ))) := by
            rw [show (q a₀ ^ (-6 : ℝ) * (1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ) + r ^ (-6 : ℝ))) * q a₀ =
                (q a₀ ^ (-6 : ℝ) * q a₀) * (1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ) + r ^ (-6 : ℝ)) by ring,
              hpow]
      _ = (1 + x ^ (-5 : ℝ) + y ^ (-5 : ℝ) + r ^ (-5 : ℝ)) /
              (1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ) + r ^ (-6 : ℝ)) := by
            exact mul_div_mul_left _ _ hq5
  have hBpos : 0 < 1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ) + r ^ (-6 : ℝ) := by
    have h1 : 0 < x ^ (-6 : ℝ) := Real.rpow_pos_of_pos hxpos _
    have h2 : 0 < y ^ (-6 : ℝ) := Real.rpow_pos_of_pos hypos _
    have h3 : 0 < r ^ (-6 : ℝ) := Real.rpow_pos_of_pos hrpos _
    positivity
  have hApos : 0 ≤ 1 + x ^ (-5 : ℝ) + y ^ (-5 : ℝ) + r ^ (-5 : ℝ) := by
    have h1 : 0 < x ^ (-5 : ℝ) := Real.rpow_pos_of_pos hxpos _
    have h2 : 0 < y ^ (-5 : ℝ) := Real.rpow_pos_of_pos hypos _
    have h3 : 0 < r ^ (-5 : ℝ) := Real.rpow_pos_of_pos hrpos _
    positivity
  have hm_lt : μ / q a₀ <
      (38229151 / 28629151 : ℝ) / (277769 / 262144 : ℝ) := by
    rw [hm_eq]
    have hdiv1 :
        (1 + x ^ (-5 : ℝ) + y ^ (-5 : ℝ) + r ^ (-5 : ℝ)) /
            (1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ) + r ^ (-6 : ℝ)) <
          (38229151 / 28629151 : ℝ) /
            (1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ) + r ^ (-6 : ℝ)) :=
      (div_lt_div_iff_of_pos_right hBpos).2 hA_lt
    have hdiv2 : (38229151 / 28629151 : ℝ) /
          (1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ) + r ^ (-6 : ℝ)) ≤
        (38229151 / 28629151 : ℝ) / (277769 / 262144 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hB_ge
    exact hdiv1.trans_le hdiv2
  have hm_gt : (31 / 24 : ℝ) < μ / q a₀ := (lt_div_iff₀ hq0).2 hμ_gt
  have hnum : (38229151 / 28629151 : ℝ) / (277769 / 262144 : ℝ) < 31 / 24 := by
    norm_num
  linarith



lemma neg_sum_two_menuCoeff_six_le_ratio42239M7 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a)
    {a₀ : A} (ha₀ : a₀ ∈ t) (hmin : ∀ b ∈ t, q a₀ ≤ q b)
    {a b c : A} (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t)
    (hab : a ≠ b) (hc0 : c ≠ a₀)
    (hfa : menuCoeff t 6 q a < 0) (hfb : menuCoeff t 6 q b < 0)
    (hfc : 0 ≤ menuCoeff t 6 q c) :
    -menuCoeff t 6 q a - menuCoeff t 6 q b ≤ newTwoNegCapRatio42239M7 := by
  classical
  let x : ℝ := q a / q a₀
  let y : ℝ := q b / q a₀
  let r : ℝ := q c / q a₀
  obtain ⟨hxa, hbounda⟩ :=
    neg_menuCoeff_six_le_ratio_bound_m6 ht hq ha₀ hmin ha hfa
  obtain ⟨hyb, hboundb⟩ :=
    neg_menuCoeff_six_le_ratio_bound_m6 ht hq ha₀ hmin hb hfb
  have hq0 : 0 < q a₀ := hq a₀ ha₀
  have hxpos : 0 < x := by dsimp [x]; exact div_pos (hq a ha) hq0
  have hypos : 0 < y := by dsimp [y]; exact div_pos (hq b hb) hq0
  have hrpos : 0 < r := by dsimp [r]; exact div_pos (hq c hc) hq0
  have ha_ne : a ≠ a₀ := by
    intro h
    subst a
    rw [div_self hq0.ne'] at hxa
    norm_num at hxa
  have hb_ne : b ≠ a₀ := by
    intro h
    subst b
    rw [div_self hq0.ne'] at hyb
    norm_num at hyb
  have ha0_ne : a₀ ≠ a := Ne.symm ha_ne
  have hb0_ne : a₀ ≠ b := Ne.symm hb_ne
  have hc0_ne : a₀ ≠ c := Ne.symm hc0
  have hne_of_neg_nonneg {u v : A} (hu : menuCoeff t 6 q u < 0)
      (hv : 0 ≤ menuCoeff t 6 q v) : v ≠ u := by
    intro h
    subst v
    exact (not_lt_of_ge hv) hu
  have hca : c ≠ a := hne_of_neg_nonneg hfa hfc
  have hcb : c ≠ b := hne_of_neg_nonneg hfb hfc
  have hr3120 : r ≤ 31 / 20 := fourth_ratio_le_31_twenty ht hcard hq ha₀ hmin
    ha hb hc ha_ne hb_ne hc0 hab (Ne.symm hca) (Ne.symm hcb) hfa hfb hfc
  let Z₆ : ℝ := ∑ d ∈ t, q d ^ (-6 : ℝ)
  have hZ₆pos : 0 < Z₆ := by
    dsimp [Z₆]
    exact sum_pos (fun d hd => Real.rpow_pos_of_pos (hq d hd) _) ht
  let M : ℝ := q a₀ ^ (-6 : ℝ) + q a ^ (-6 : ℝ) +
    q b ^ (-6 : ℝ) + q c ^ (-6 : ℝ)
  have hMpos : 0 < M := by
    dsimp [M]
    have h1 : 0 < q a₀ ^ (-6 : ℝ) := Real.rpow_pos_of_pos hq0 _
    have h2 : 0 < q a ^ (-6 : ℝ) := Real.rpow_pos_of_pos (hq a ha) _
    have h3 : 0 < q b ^ (-6 : ℝ) := Real.rpow_pos_of_pos (hq b hb) _
    have h4 : 0 < q c ^ (-6 : ℝ) := Real.rpow_pos_of_pos (hq c hc) _
    positivity
  have hMle : M ≤ Z₆ := by
    have hsubset : ({a₀, a, b, c} : Finset A) ⊆ t := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact ha₀
      · exact ha
      · exact hb
      · exact hc
    have h := Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun d hd _ => (Real.rpow_pos_of_pos (hq d hd) (-6 : ℝ)).le)
    have hval : (∑ d ∈ ({a₀, a, b, c} : Finset A), q d ^ (-6 : ℝ)) =
        q a₀ ^ (-6 : ℝ) + q a ^ (-6 : ℝ) + q b ^ (-6 : ℝ) + q c ^ (-6 : ℝ) := by
      rw [Finset.sum_insert (by simp [ha0_ne, hb0_ne, hc0_ne]),
        Finset.sum_insert (by simp [hab, Ne.symm hca]),
        Finset.sum_insert (by simp [Ne.symm hcb]), Finset.sum_singleton]
      ring
    rw [hval] at h
    exact h
  have hwa : q a ^ (-6 : ℝ) / Z₆ ≤ q a ^ (-6 : ℝ) / M :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg (hq a ha).le (-6 : ℝ)) hMpos hMle
  have hwb : q b ^ (-6 : ℝ) / Z₆ ≤ q b ^ (-6 : ℝ) / M :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg (hq b hb).le (-6 : ℝ)) hMpos hMle
  have hstep1 : -menuCoeff t 6 q a - menuCoeff t 6 q b ≤
      (q a ^ (-6 : ℝ) / Z₆) * (5 * x - 6) +
        (q b ^ (-6 : ℝ) / Z₆) * (5 * y - 6) := by
    have hadd := add_le_add hbounda hboundb
    dsimp [x, y]
    linarith
  have hstep2 : (q a ^ (-6 : ℝ) / Z₆) * (5 * x - 6) +
        (q b ^ (-6 : ℝ) / Z₆) * (5 * y - 6) ≤
      (q a ^ (-6 : ℝ) / M) * (5 * x - 6) +
        (q b ^ (-6 : ℝ) / M) * (5 * y - 6) := by
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right hwa (by linarith)
    · exact mul_le_mul_of_nonneg_right hwb (by linarith)
  have hqd_a : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hq0.ne']
  have hqd_b : q b = q a₀ * y := by
    dsimp [y]
    field_simp [hq0.ne']
  have hqd_c : q c = q a₀ * r := by
    dsimp [r]
    field_simp [hq0.ne']
  have hqa : q a ^ (-6 : ℝ) = q a₀ ^ (-6 : ℝ) * x ^ (-6 : ℝ) := by
    rw [hqd_a, Real.mul_rpow hq0.le hxpos.le]
  have hqb : q b ^ (-6 : ℝ) = q a₀ ^ (-6 : ℝ) * y ^ (-6 : ℝ) := by
    rw [hqd_b, Real.mul_rpow hq0.le hypos.le]
  have hqc : q c ^ (-6 : ℝ) = q a₀ ^ (-6 : ℝ) * r ^ (-6 : ℝ) := by
    rw [hqd_c, Real.mul_rpow hq0.le hrpos.le]
  have hMform : M = q a₀ ^ (-6 : ℝ) *
      (1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ) + r ^ (-6 : ℝ)) := by
    dsimp [M]
    rw [hqa, hqb, hqc]
    ring
  have hxneg : x ^ (-6 : ℝ) = (x ^ (6 : ℕ))⁻¹ := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hxpos.le,
      Real.rpow_natCast]
  have hyneg : y ^ (-6 : ℝ) = (y ^ (6 : ℕ))⁻¹ := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hypos.le,
      Real.rpow_natCast]
  have hrneg : r ^ (-6 : ℝ) = (r ^ (6 : ℕ))⁻¹ := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hrpos.le,
      Real.rpow_natCast]
  have hfinal : (q a ^ (-6 : ℝ) / M) * (5 * x - 6) +
        (q b ^ (-6 : ℝ) / M) * (5 * y - 6) ≤ newTwoNegCapRatio42239M7 := by
    have hExpr : (q a ^ (-6 : ℝ) / M) * (5 * x - 6) +
          (q b ^ (-6 : ℝ) / M) * (5 * y - 6) =
        ((5 * x - 6) / x ^ 6 + (5 * y - 6) / y ^ 6) /
          (1 + 1 / x ^ 6 + 1 / y ^ 6 + 1 / r ^ 6) := by
      rw [hMform, hqa, hqb, hxneg, hyneg, hrneg]
      have hq0pow : q a₀ ^ (-6 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
      have hx6 : (x ^ (6 : ℕ)) ≠ 0 := pow_ne_zero 6 hxpos.ne'
      have hy6 : (y ^ (6 : ℕ)) ≠ 0 := pow_ne_zero 6 hypos.ne'
      have hr6 : (r ^ (6 : ℕ)) ≠ 0 := pow_ne_zero 6 hrpos.ne'
      field_simp [hq0pow, hx6, hy6, hr6]
    rw [hExpr]
    exact two_neg_ratio_le_ratio42239M7 hxpos hypos hrpos hr3120
  linarith

lemma sum_abs_menuCoeff_six_le_newAbsCap_ratio42239M7 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 6 q a|) ≤ newAbsCapRatio42239M7 := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 6 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  have hf : ∀ a ∈ t, f a = menuCoeff t 6 q a := by
    intro a _
    rfl
  have hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a := by
    intro a ha
    have ha' := Finset.mem_filter.1 ha
    exact ⟨ha'.1, le_of_not_gt ha'.2⟩
  change (∑ a ∈ t, |f a|) ≤ newAbsCapRatio42239M7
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
    have hfa : f a ≤ positiveCapTightM6 := by
      dsimp [f]
      exact menuCoeff_six_le_positiveCap_m6 ht hcard hq hat
    have hcap : 2 * positiveCapTightM6 - 1 ≤ newAbsCapRatio42239M7 := by
      norm_num [positiveCapTightM6, newAbsCapRatio42239M7]
    linarith
  · have hp2 : 2 ≤ p.card := by omega
    have hn_le : n.card ≤ 2 := by omega
    obtain ⟨am, ham, hmin⟩ := Finset.exists_min_image t q ht
    by_cases hn2 : n.card = 2
    · obtain ⟨a, b, hab, hn_eq⟩ := Finset.card_eq_two.mp hn2
      have ha_n : a ∈ n := by rw [hn_eq]; simp
      have hb_n : b ∈ n := by rw [hn_eq]; simp
      have ha_f : f a < 0 := (Finset.mem_filter.1 ha_n).2
      have hb_f : f b < 0 := (Finset.mem_filter.1 hb_n).2
      have ha_t : a ∈ t := (Finset.mem_filter.1 ha_n).1
      have hb_t : b ∈ t := (Finset.mem_filter.1 hb_n).1
      have hsum_n : (∑ c ∈ n, -f c) = -f a - f b := by
        rw [hn_eq, Finset.sum_pair hab]
        ring
      have hp2card : p.card = 2 := by omega
      have hamp : am ∈ p := by
        by_contra hnot
        have hamneg : f am < 0 := by
          by_contra! hnonneg
          exact hnot (Finset.mem_filter.2 ⟨ham, not_lt_of_ge hnonneg⟩)
        have hamneg' : menuCoeff t 6 q am < 0 := by
          simpa only [hf am ham] using hamneg
        obtain ⟨hamratio, _⟩ :=
          neg_menuCoeff_six_le_ratio_bound_m6 ht hq ham hmin ham hamneg'
        rw [div_self (hq am ham).ne'] at hamratio
        norm_num at hamratio
      obtain ⟨c, d, hcd, hp_eq⟩ := Finset.card_eq_two.1 hp2card
      have hamcd : am = c ∨ am = d := by
        rw [hp_eq] at hamp
        simpa using hamp
      have hneg_two : (∑ c ∈ n, -f c) ≤ newTwoNegCapRatio42239M7 := by
        rw [hsum_n, hf a ha_t, hf b hb_t]
        have ha_f' : menuCoeff t 6 q a < 0 := by
          simpa only [hf a ha_t] using ha_f
        have hb_f' : menuCoeff t 6 q b < 0 := by
          simpa only [hf b hb_t] using hb_f
        rcases hamcd with hamc | hamd
        · subst c
          have hd_p : d ∈ p := by rw [hp_eq]; simp
          have hd_t : d ∈ t := (hp_mem d hd_p).1
          have hd_f : 0 ≤ menuCoeff t 6 q d := by
            simpa only [hf d hd_t] using (hp_mem d hd_p).2
          exact neg_sum_two_menuCoeff_six_le_ratio42239M7 ht hcard hq ham hmin
            ha_t hb_t hd_t hab (Ne.symm hcd) ha_f' hb_f' hd_f
        · subst d
          have hc_p : c ∈ p := by rw [hp_eq]; simp
          have hc_t : c ∈ t := (hp_mem c hc_p).1
          have hc_f : 0 ≤ menuCoeff t 6 q c := by
            simpa only [hf c hc_t] using (hp_mem c hc_p).2
          exact neg_sum_two_menuCoeff_six_le_ratio42239M7 ht hcard hq ham hmin
            ha_t hb_t hc_t hab hcd ha_f' hb_f' hc_f
      rw [habs]
      have hcap : 1 + 2 * newTwoNegCapRatio42239M7 ≤ newAbsCapRatio42239M7 := by
        norm_num [newTwoNegCapRatio42239M7, newAbsCapRatio42239M7]
      linarith
    · have hn_le1 : n.card ≤ 1 := by omega
      have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * negativeCapTightM6 := by
        calc
          (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, negativeCapTightM6 := by
            apply sum_le_sum
            intro b hb
            have hb' := Finset.mem_filter.1 hb
            dsimp [f]
            exact neg_menuCoeff_six_le_negativeCap_m6 ht hq ham hmin hb'.1
          _ = (n.card : ℝ) * negativeCapTightM6 := by simp [nsmul_eq_mul]
      have hncardR : (n.card : ℝ) ≤ 1 := by exact_mod_cast hn_le1
      have hB : 0 ≤ negativeCapTightM6 := by norm_num [negativeCapTightM6]
      have hmul : (n.card : ℝ) * negativeCapTightM6 ≤ 1 * negativeCapTightM6 :=
        mul_le_mul_of_nonneg_right hncardR hB
      rw [habs]
      have hcap : 1 + 2 * (1 * negativeCapTightM6) ≤ newAbsCapRatio42239M7 := by
        norm_num [negativeCapTightM6, newAbsCapRatio42239M7]
      linarith





/-! The tightened cap as a canonical four-action menu bound. -/
lemma menuMeanBound_fin_four_six_newAbsCap_ratio42239M7 :
    MenuMeanBound (Fin 4) 4 6 newAbsCapRatio42239M7 := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_newAbsCap_ratio42239M7 ht hcard hq

/-- Explicit-fraction form of the tightened finite menu cap. -/
lemma menuMeanBound_fin_four_six_ratio42239M7 :
    MenuMeanBound (Fin 4) 4 6 (142239 / 100000) := by
  change MenuMeanBound (Fin 4) 4 6 newAbsCapRatio42239M7
  exact menuMeanBound_fin_four_six_newAbsCap_ratio42239M7

/-- The tightened cap uniformly over all action types. -/
lemma universalMenuBound_four_six_newAbsCap_ratio42239M7 :
    UniversalMenuBound 4 6 newAbsCapRatio42239M7 := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_newAbsCap_ratio42239M7 ht hcard hq

/-- Upper bound for the four-action exponent-six sharp constant. -/
lemma sharpMenuConstant_four_six_le_newAbsCap_ratio42239M7 :
    sharpMenuConstant 4 6 ≤ newAbsCapRatio42239M7 :=
  sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_four_six_newAbsCap_ratio42239M7

/-- Explicit rational upper bound for the sharp constant. -/
lemma sharpMenuConstant_four_six_le_ratio42239M7 :
    sharpMenuConstant 4 6 ≤ (142239 / 100000 : ℝ) := by
  change sharpMenuConstant 4 6 ≤ newAbsCapRatio42239M7
  exact sharpMenuConstant_four_six_le_newAbsCap_ratio42239M7

/-- The tightened cap is exactly one plus twice the scalar cap. -/
lemma newAbsCapRatio42239M7_eq_one_add_two_scalar :
    newAbsCapRatio42239M7 = 1 + 2 * newTwoNegCapRatio42239M7 := by
  norm_num [newAbsCapRatio42239M7, newTwoNegCapRatio42239M7]

/-- The new cap strictly improves the latest preceding high-precision cap. -/
lemma newAbsCapRatio42239M7_lt_perturbRootPrecisionM7 :
    newAbsCapRatio42239M7 <
      (7133193736887240176796481136082571422737 /
        5000000000000000000000000000000000000000 : ℝ) := by
  norm_num [newAbsCapRatio42239M7]

/-- Exact decrease from the latest preceding high-precision cap. -/
lemma perturbRootPrecisionM7_cap_sub_newAbsCapRatio42239M7 :
    (7133193736887240176796481136082571422737 /
        5000000000000000000000000000000000000000 : ℝ) -
      newAbsCapRatio42239M7 =
    21243736887240176796481136082571422737 /
      5000000000000000000000000000000000000000 := by
  norm_num [newAbsCapRatio42239M7]

/-- The new cap strictly improves the immediately preceding `889 / 625` cap. -/
lemma newAbsCapRatio42239M7_lt_ratio31TwentyM7 :
    newAbsCapRatio42239M7 < (889 / 625 : ℝ) := by
  norm_num [newAbsCapRatio42239M7]

lemma ratio31TwentyM7_cap_sub_newAbsCapRatio42239M7 :
    (889 / 625 : ℝ) - newAbsCapRatio42239M7 = 1 / 100000 := by
  norm_num [newAbsCapRatio42239M7]

/-- The sharp constant is strictly below the immediately preceding cap. -/
lemma sharpMenuConstant_four_six_lt_ratio31TwentyM7 :
    sharpMenuConstant 4 6 < (889 / 625 : ℝ) :=
  sharpMenuConstant_four_six_le_newAbsCap_ratio42239M7.trans_lt
    newAbsCapRatio42239M7_lt_ratio31TwentyM7

/-- The sharp constant is strictly below the latest preceding cap. -/
lemma sharpMenuConstant_four_six_lt_perturbRootPrecisionM7 :
    sharpMenuConstant 4 6 <
      (7133193736887240176796481136082571422737 /
        5000000000000000000000000000000000000000 : ℝ) :=
  sharpMenuConstant_four_six_le_newAbsCap_ratio42239M7.trans_lt
    newAbsCapRatio42239M7_lt_perturbRootPrecisionM7

/-- The new cap also remains strictly below `107 / 75`. -/
lemma newAbsCapRatio42239M7_lt_107_75 :
    newAbsCapRatio42239M7 < (107 / 75 : ℝ) := by
  norm_num [newAbsCapRatio42239M7]

/-- Rational bracket with the tightened upper endpoint. -/
theorem sharpMenuConstant_four_six_bracket_rational_ratio42239M7 :
    (7092442201565119 / 5000000000000000 : ℝ) ≤ sharpMenuConstant 4 6 ∧
      sharpMenuConstant 4 6 ≤ (142239 / 100000 : ℝ) := by
  constructor
  · exact SafeAgents.Rough.Cap4.FourFourSixTighterM2.shortWitnessLower_le_sharpMenuConstant_tighterM2
  · exact sharpMenuConstant_four_six_le_ratio42239M7

/-- Width of the tightened rational bracket. -/
lemma sharpMenuConstant_four_six_bracket_width_ratio42239M7 :
    (142239 / 100000 : ℝ) - 7092442201565119 / 5000000000000000 =
      19507798434881 / 5000000000000000 := by
  norm_num

end SafeAgents.Rough.Cap4.FourFourSixRatio42239M7
