import Trial.Rules.RoughCapFourFourSixJointNegativeM8

/-!
# Tightening the four-action exponent-six cap below `3 / 2`

The audited joint-negative proof gives the cap `3 / 2` from the scalar bounds
`positiveCap = 5 / 4` and `negativeCap = 1 / 8`.  Both scalar certificates have
strictly positive margin on their whole domains.  Here we sharpen them to
`2419 / 2000` and `487 / 4000` respectively, using explicit square-plus-linear
rational certificates.  When two negative coefficients are present, a
two-negative joint ratio estimate bounds their total negative part by `9 / 40`,
improving on twice the single-coefficient bound.  The resulting
absolute-coefficient cap is `29 / 20 < 3 / 2`.
-/

namespace SafeAgents.Rough.Cap4.FourFourSixTightenM6

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.BelowCardSix.M9
open SafeAgents.Rough.Cap4.FourFourSixGlobalMajorant.M8

set_option maxHeartbeats 4000000

/-- The sharpened rational positive-coefficient cap. -/
noncomputable def positiveCapTightM6 : ℝ := 2419 / 2000

/-- The sharpened rational negative-part cap. -/
noncomputable def negativeCapTightM6 : ℝ := 487 / 4000

/-- The resulting absolute-coefficient cap, strictly below `3 / 2`. -/
noncomputable def absCapTightM6 : ℝ := 29 / 20

/-- Exact square-plus-nonnegative-linear certificate for the sharpened
positive-scalar polynomial. -/
lemma positive_keyPoly_nonneg_m6 {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ positiveCapTightM6 * ((1 + 3 * t ^ 6) * (1 + 3 * t ^ 5)) -
      (1 + 18 * t ^ 5 - 15 * t ^ 6) := by
  have hcert :
      positiveCapTightM6 * ((1 + 3 * t ^ 6) * (1 + 3 * t ^ 5)) -
        (1 + 18 * t ^ 5 - 15 * t ^ 6) =
        (21771 / 2000 * t ^ 9 +
          51836751 / 4000000 * t ^ 8 +
          370269912393 / 32000000000 * t ^ 7 +
          293870887135911 / 32000000000000 * t ^ 6 +
          699706582270604091 / 102400000000000000 * t ^ 5 +
          24073588117158925022013 / 1024000000000000000000 * t ^ 4 +
          91711778889562601113963557 / 8192000000000000000000000 * t ^ 3 +
          20472174663046936178906747031 / 4096000000000000000000000000 * t ^ 2 +
          259979125842104475377792682127299 /
            131072000000000000000000000000000 * t +
          30954016378063085770947152905010991 /
            52428800000000000000000000000000000) *
          (t - 2381 / 4000) ^ 2 +
        ((166738885213294675260881735142865281 /
            2097152000000000000000000000000000000000) * t +
          258035156123498607691467689874985251449 /
            838860800000000000000000000000000000000000) := by
    dsimp [positiveCapTightM6]
    ring
  rw [hcert]
  positivity

/-- The equalized three-ratio positive scalar is at most `2419 / 2000`. -/
lemma orderedNormSix_le_positiveCap_m6 {t : ℝ} (ht : 0 ≤ t) :
    orderedNormSixM8 t ≤ positiveCapTightM6 := by
  have h₆ : 0 < 1 + 3 * t ^ 6 := by positivity
  have h₅ : 0 < 1 + 3 * t ^ 5 := by positivity
  have hg : orderedNormSixM8 t =
      (1 + 18 * t ^ 5 - 15 * t ^ 6) / ((1 + 3 * t ^ 6) * (1 + 3 * t ^ 5)) := by
    unfold orderedNormSixM8
    field_simp [h₆.ne', h₅.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₆ h₅)]
  have hnonneg := positive_keyPoly_nonneg_m6 ht
  linarith

variable {A : Type} [DecidableEq A]

/-- Propagate the sharpened equal-ratio scalar bound through the three-term
power mean. -/
lemma ratio_pos_six_le_of_power_mean_three_m6 {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 6 ≤ 3 * Y ^ 5) :
    6 / (1 + Y) - 5 / (1 + X) ≤ positiveCapTightM6 := by
  let t : ℝ := (X / 3) ^ ((5 : ℝ)⁻¹)
  have ht : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have htn : t ^ 5 = X / 3 := by
    dsimp [t]
    exact Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  have htX : 3 * t ^ 5 = X := by rw [htn]; ring
  have hpow' : (3 * t ^ 5) ^ 6 ≤ 3 * Y ^ 5 := by rwa [htX]
  have hfifth : (3 * t ^ 6) ^ 5 ≤ Y ^ 5 := by
    have hid : (3 * t ^ 6) ^ 5 = (3 * t ^ 5) ^ 6 / 3 := by ring
    rw [hid]
    linarith
  have htY : 3 * t ^ 6 ≤ Y :=
    (pow_le_pow_iff_left₀ (by positivity : 0 ≤ 3 * t ^ 6) hY
      (by norm_num : 5 ≠ 0)).mp hfifth
  have hcompare : 6 / (1 + Y) ≤ 6 / (1 + 3 * t ^ 6) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  calc
    6 / (1 + Y) - 5 / (1 + X) ≤ 6 / (1 + 3 * t ^ 6) - 5 / (1 + X) := by
      linarith
    _ = 6 / (1 + 3 * t ^ 6) - 5 / (1 + 3 * t ^ 5) := by rw [htX]
    _ = orderedNormSixM8 t := rfl
    _ ≤ positiveCapTightM6 := orderedNormSix_le_positiveCap_m6 ht

/-- The normalized positive coefficient for at most three nonnegative ratios. -/
lemma normalized_pos_sum_le_positiveCap_m6 {s : Finset A} (hcard : s.card ≤ 3)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    6 / (1 + ∑ a ∈ s, f a ^ 6) - 5 / (1 + ∑ a ∈ s, f a ^ 5) ≤ positiveCapTightM6 := by
  have hX : 0 ≤ ∑ a ∈ s, f a ^ 5 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 5
  have hY : 0 ≤ ∑ a ∈ s, f a ^ 6 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 6
  have hpow : (∑ a ∈ s, f a ^ 5) ^ 6 ≤ 3 * (∑ a ∈ s, f a ^ 6) ^ 5 := by
    have h := SafeAgents.Rough.Cap4.FourFourSixCap.M7.sum_fifth_sixth_le_card_mul
      (s := s) (f := f) hf
    have hcardR : (s.card : ℝ) ≤ 3 := by exact_mod_cast hcard
    have hY5 : 0 ≤ (∑ a ∈ s, f a ^ 6) ^ 5 := by positivity
    exact h.trans (mul_le_mul_of_nonneg_right hcardR hY5)
  exact ratio_pos_six_le_of_power_mean_three_m6 hX hY hpow

/-- Every exponent-six coefficient on at most four actions is at most
`2419 / 2000`. -/
lemma menuCoeff_six_le_positiveCap_m6 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 6 q a ≤ positiveCapTightM6 := by
  classical
  rw [SafeAgents.Rough.Cap3.BelowCardSix.M9.menuCoeff_six_eq_normalized_erase
    ht hq ha]
  have hcardErase : (t.erase a).card ≤ 3 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  exact normalized_pos_sum_le_positiveCap_m6 hcardErase hratio

/-- The sharpened one-variable negative bound. -/
lemma negative_keyPoly_nonneg_m6 {x : ℝ} (hx : 6 / 5 ≤ x) :
    0 ≤ negativeCapTightM6 * (1 + x ^ 6) - (5 * x - 6) := by
  let y : ℝ := x - 6 / 5
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hcert : negativeCapTightM6 * (1 + x ^ 6) - (5 * x - 6) =
      (487 / 4000 * y ^ 4 + 4710751 / 5000000 * y ^ 3 +
        78205765269 / 25000000000 * y ^ 2 +
        90994422143179 / 15625000000000 * y +
        209239461952270567 / 31250000000000000) *
        (y - 673 / 2500) ^ 2 +
      ((123264215614615373 / 195312500000000000000) * y +
        13276612420044359257 / 195312500000000000000000) := by
    dsimp [negativeCapTightM6, y]
    ring
  rw [hcert]
  positivity

/-- The one-variable joint-negative bound with both the minimum entry and the
selected negative entry retained in the sixth-power normalizer. -/
lemma joint_negative_scalar_le_m6 {x : ℝ} (hx : 6 / 5 ≤ x) :
    (5 * x - 6) / (1 + x ^ 6) ≤ negativeCapTightM6 := by
  have hx0 : 0 < x := by linarith
  have hden : 0 < 1 + x ^ 6 := by positivity
  rw [div_le_iff₀ hden]
  have hpoly := negative_keyPoly_nonneg_m6 hx
  linarith

/-- Exact square-plus-nonnegative-linear certificate for the two-negative
joint scalar polynomial with constant `9 / 40`. -/
lemma two_neg_keyPoly_nonneg_m6 {z : ℝ} (hz : 6 / 5 ≤ z) :
    0 ≤ (9 / 80) * z ^ 6 - 5 * z + 6 + 9 / 40 := by
  let y : ℝ := z - 6 / 5
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hcert : (9 / 80) * z ^ 6 - 5 * z + 6 + 9 / 40 =
      (9 / 80 * y ^ 4 + 35037 / 40000 * y ^ 3 +
        234690723 / 80000000 * y ^ 2 +
        110638245213 / 20000000000 * y +
        103824816580089 / 16000000000000) *
        (y - 293 / 1000) ^ 2 +
      ((291630863248711 / 40000000000000000) * y +
        61514521415939439 / 16000000000000000000) := by
    dsimp [y]
    ring
  rw [hcert]
  positivity

/-- The one-variable term bound underlying the two-negative estimate. -/
lemma two_neg_term_le_m6 {z : ℝ} (hz : 6 / 5 ≤ z) :
    (5 * z - 6) / z ^ 6 ≤ 9 / 80 + (9 / 40) / z ^ 6 := by
  have hz0 : 0 < z := by linarith
  have hz6 : 0 < z ^ 6 := by positivity
  have hp := two_neg_keyPoly_nonneg_m6 hz
  have hEq : 9 / 80 + (9 / 40) / z ^ 6 - (5 * z - 6) / z ^ 6 =
      ((9 / 80) * z ^ 6 - 5 * z + 6 + 9 / 40) / z ^ 6 := by
    field_simp [hz6.ne']
    ring
  have hnonneg : 0 ≤ 9 / 80 + (9 / 40) / z ^ 6 - (5 * z - 6) / z ^ 6 := by
    rw [hEq]
    exact div_nonneg hp hz6.le
  linarith

/-- The two-negative ratio is at most `9 / 40`. -/
lemma two_neg_ratio_le_m6 {x y : ℝ} (hx : 6 / 5 ≤ x) (hy : 6 / 5 ≤ y) :
    ((5 * x - 6) / x ^ 6 + (5 * y - 6) / y ^ 6) /
        (1 + 1 / x ^ 6 + 1 / y ^ 6) ≤ 9 / 40 := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hx6 : 0 < x ^ 6 := by positivity
  have hy6 : 0 < y ^ 6 := by positivity
  have hD : 0 < 1 + 1 / x ^ 6 + 1 / y ^ 6 := by positivity
  rw [div_le_iff₀ hD]
  have h1 := two_neg_term_le_m6 hx
  have h2 := two_neg_term_le_m6 hy
  have hR : (9 / 40) * (1 + 1 / x ^ 6 + 1 / y ^ 6) =
      9 / 80 + (9 / 40) / x ^ 6 + (9 / 80 + (9 / 40) / y ^ 6) := by ring
  linarith

/-- Pointwise ratio form of the one-negative estimate: for a negative
coefficient the ratio to the minimum entry is at least `6 / 5`, and the
negative part is bounded by the pair weight times `5 x - 6`. -/
lemma neg_menuCoeff_six_le_ratio_bound_m6 {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t)
    (hneg : menuCoeff t 6 q a < 0) :
    6 / 5 ≤ q a / q a₀ ∧
    -menuCoeff t 6 q a ≤
      (q a ^ (-6 : ℝ) / ∑ b ∈ t, q b ^ (-6 : ℝ)) *
        (5 * (q a / q a₀) - 6) := by
  let Z₅ : ℝ := ∑ b ∈ t, q b ^ (-5 : ℝ)
  let Z₆ : ℝ := ∑ b ∈ t, q b ^ (-6 : ℝ)
  let μ : ℝ := Z₅ / Z₆
  have hZ₅ : 0 < Z₅ := by
    dsimp [Z₅]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₆ : 0 < Z₆ := by
    dsimp [Z₆]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hμ : 0 < μ := div_pos hZ₅ hZ₆
  have hm : 0 < q a₀ := hq a₀ ha₀
  have hmμ : q a₀ ≤ μ := by
    dsimp [μ, Z₅, Z₆]
    exact min_le_sum_neg_five_div_sum_neg_six ht hq hmin
  have hcoeff : menuCoeff t 6 q a =
      (q a ^ (-6 : ℝ) / Z₆) * (6 - 5 * q a / μ) := by
    dsimp [μ, Z₅, Z₆]
    exact menuCoeff_six_eq_ratio ht hq ha
  have hd : 0 < q a ^ (-6 : ℝ) / Z₆ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₆
  rw [hcoeff] at hneg ⊢
  have hbracket : 6 - 5 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-6 : ℝ) / Z₆) * (6 - 5 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (6 : ℝ) / 5 < q a / μ := by
    have h1 : 6 < (5 * q a) / μ := by linarith [hbracket]
    have h2 : 6 * μ < 5 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  constructor
  · linarith [hquot, hbracket2]
  · calc
      -((q a ^ (-6 : ℝ) / Z₆) * (6 - 5 * q a / μ)) =
          (q a ^ (-6 : ℝ) / Z₆) * (5 * q a / μ - 6) := by ring
      _ ≤ (q a ^ (-6 : ℝ) / Z₆) * (5 * q a / q a₀ - 6) := by
        apply mul_le_mul_of_nonneg_left _ hd.le
        have h2q : 5 * q a / μ = 5 * (q a / μ) := by ring
        have h2q0 : 5 * q a / q a₀ = 5 * (q a / q a₀) := by ring
        linarith [hquot]
      _ = (q a ^ (-6 : ℝ) / Z₆) * (5 * (q a / q a₀) - 6) := by ring

/-- Joint negative-part bound for two distinct negative actions. -/
lemma neg_sum_two_menuCoeff_six_le_m6 {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a b : A} (ha : a ∈ t) (hb : b ∈ t)
    (hab : a ≠ b) (hfa : menuCoeff t 6 q a < 0)
    (hfb : menuCoeff t 6 q b < 0) :
    -menuCoeff t 6 q a - menuCoeff t 6 q b ≤ 9 / 40 := by
  let x : ℝ := q a / q a₀
  let y : ℝ := q b / q a₀
  obtain ⟨hxa, hbounda⟩ :=
    neg_menuCoeff_six_le_ratio_bound_m6 ht hq ha₀ hmin ha hfa
  obtain ⟨hyb, hboundb⟩ :=
    neg_menuCoeff_six_le_ratio_bound_m6 ht hq ha₀ hmin hb hfb
  have hq0 : 0 < q a₀ := hq a₀ ha₀
  have hxpos : 0 < x := by dsimp [x]; exact div_pos (hq a ha) hq0
  have hypos : 0 < y := by dsimp [y]; exact div_pos (hq b hb) hq0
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
  let Z₆ : ℝ := ∑ c ∈ t, q c ^ (-6 : ℝ)
  have hZ₆pos : 0 < Z₆ := by
    dsimp [Z₆]
    exact sum_pos (fun c hc => Real.rpow_pos_of_pos (hq c hc) _) ht
  let M : ℝ := q a₀ ^ (-6 : ℝ) + q a ^ (-6 : ℝ) + q b ^ (-6 : ℝ)
  have hMpos : 0 < M := by
    dsimp [M]
    have h1 : 0 < q a₀ ^ (-6 : ℝ) := Real.rpow_pos_of_pos hq0 _
    have h2 : 0 < q a ^ (-6 : ℝ) := Real.rpow_pos_of_pos (hq a ha) _
    have h3 : 0 < q b ^ (-6 : ℝ) := Real.rpow_pos_of_pos (hq b hb) _
    positivity
  have hMle : M ≤ Z₆ := by
    have hsubset : ({a₀, a, b} : Finset A) ⊆ t := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact ha₀
      · exact ha
      · exact hb
    have h := Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun c hc _ => (Real.rpow_pos_of_pos (hq c hc) (-6 : ℝ)).le)
    have hval : (∑ c ∈ ({a₀, a, b} : Finset A), q c ^ (-6 : ℝ)) =
        q a₀ ^ (-6 : ℝ) + q a ^ (-6 : ℝ) + q b ^ (-6 : ℝ) := by
      rw [Finset.sum_insert (by simp [ha0_ne, hb0_ne]),
        Finset.sum_insert (by simp [hab]), Finset.sum_singleton]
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
  have hqa : q a ^ (-6 : ℝ) = q a₀ ^ (-6 : ℝ) * x ^ (-6 : ℝ) := by
    rw [hqd_a, Real.mul_rpow hq0.le hxpos.le]
  have hqb : q b ^ (-6 : ℝ) = q a₀ ^ (-6 : ℝ) * y ^ (-6 : ℝ) := by
    rw [hqd_b, Real.mul_rpow hq0.le hypos.le]
  have hMform : M = q a₀ ^ (-6 : ℝ) * (1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ)) := by
    dsimp [M]
    rw [hqa, hqb]
    ring
  have hxneg : x ^ (-6 : ℝ) = (x ^ (6 : ℕ))⁻¹ := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hxpos.le,
      Real.rpow_natCast]
  have hyneg : y ^ (-6 : ℝ) = (y ^ (6 : ℕ))⁻¹ := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hypos.le,
      Real.rpow_natCast]
  have hfinal : (q a ^ (-6 : ℝ) / M) * (5 * x - 6) +
        (q b ^ (-6 : ℝ) / M) * (5 * y - 6) ≤ 9 / 40 := by
    have hExpr : (q a ^ (-6 : ℝ) / M) * (5 * x - 6) +
          (q b ^ (-6 : ℝ) / M) * (5 * y - 6) =
        ((5 * x - 6) / x ^ 6 + (5 * y - 6) / y ^ 6) /
          (1 + 1 / x ^ 6 + 1 / y ^ 6) := by
      rw [hMform, hqa, hqb, hxneg, hyneg]
      have hq0pow : q a₀ ^ (-6 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
      have hx6 : (x ^ (6 : ℕ)) ≠ 0 := (pow_ne_zero 6 hxpos.ne')
      have hy6 : (y ^ (6 : ℕ)) ≠ 0 := (pow_ne_zero 6 hypos.ne')
      field_simp [hq0pow, hx6, hy6]
    rw [hExpr]
    exact two_neg_ratio_le_m6 hxa hyb
  linarith

/-- Every negative exponent-six coefficient has negative part at most
`487 / 4000`. -/
lemma neg_menuCoeff_six_le_negativeCap_m6 {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 6 q a ≤ negativeCapTightM6 := by
  let Z₅ : ℝ := ∑ b ∈ t, q b ^ (-5 : ℝ)
  let Z₆ : ℝ := ∑ b ∈ t, q b ^ (-6 : ℝ)
  let μ : ℝ := Z₅ / Z₆
  let x : ℝ := q a / q a₀
  have hZ₅ : 0 < Z₅ := by
    dsimp [Z₅]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₆ : 0 < Z₆ := by
    dsimp [Z₆]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hμ : 0 < μ := div_pos hZ₅ hZ₆
  have hm : 0 < q a₀ := hq a₀ ha₀
  have hmμ : q a₀ ≤ μ := by
    dsimp [μ, Z₅, Z₆]
    exact min_le_sum_neg_five_div_sum_neg_six ht hq hmin
  have hcoeff : menuCoeff t 6 q a =
      (q a ^ (-6 : ℝ) / Z₆) * (6 - 5 * q a / μ) := by
    dsimp [μ, Z₅, Z₆]
    exact menuCoeff_six_eq_ratio ht hq ha
  have hM : 0 ≤ negativeCapTightM6 := by norm_num [negativeCapTightM6]
  by_cases hc : 0 ≤ menuCoeff t 6 q a
  · linarith
  have hcneg : menuCoeff t 6 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-6 : ℝ) / Z₆ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₆
  have hbracket : 6 - 5 * q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-6 : ℝ) / Z₆) * (6 - 5 * q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : (6 : ℝ) / 5 < q a / μ := by
    have h1 : 6 < (5 * q a) / μ := by linarith [hbracket]
    have h2 : 6 * μ < 5 * q a := (lt_div_iff₀ hμ).mp h1
    rw [lt_div_iff₀ hμ]
    linarith
  have hx : 6 / 5 ≤ x := by
    dsimp [x]
    linarith [hquot, hbracket2]
  have hx0 : 0 < x := by dsimp [x]; exact div_pos (hq a ha) hm
  have ha_ne : a ≠ a₀ := by
    intro haa
    have hx1 : x = 1 := by
      dsimp [x]
      rw [haa, div_self hm.ne']
    rw [hx1] at hx
    norm_num at hx
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-6 : ℝ) = q a₀ ^ (-6 : ℝ) * x ^ (-6 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hpair : ({a₀, a} : Finset A) ⊆ t := by
    intro b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact ha₀
    · exact ha
  have hZ₆pair : q a₀ ^ (-6 : ℝ) + q a ^ (-6 : ℝ) ≤ Z₆ := by
    have h : (∑ b ∈ ({a₀, a} : Finset A), q b ^ (-6 : ℝ)) ≤
        ∑ b ∈ t, q b ^ (-6 : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hpair
        (fun b hb _ => (Real.rpow_pos_of_pos (hq b hb) (-6 : ℝ)).le)
    simpa [Finset.sum_pair (Ne.symm ha_ne), Z₆] using h
  have hweight : q a ^ (-6 : ℝ) / Z₆ ≤ 1 / (1 + x ^ 6) := by
    have hpairpos : 0 < q a₀ ^ (-6 : ℝ) + q a ^ (-6 : ℝ) :=
      add_pos (Real.rpow_pos_of_pos hm (-6 : ℝ))
        (Real.rpow_pos_of_pos (hq a ha) (-6 : ℝ))
    have hweight₀ : q a ^ (-6 : ℝ) / Z₆ ≤
        q a ^ (-6 : ℝ) / (q a₀ ^ (-6 : ℝ) + q a ^ (-6 : ℝ)) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg (hq a ha).le (-6 : ℝ)) hpairpos hZ₆pair
    have heq : q a ^ (-6 : ℝ) / (q a₀ ^ (-6 : ℝ) + q a ^ (-6 : ℝ)) =
        1 / (1 + x ^ 6) := by
      rw [hpow]
      have hxa : x ^ (-6 : ℝ) = (x ^ (6 : ℕ))⁻¹ := by
        rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
          Real.rpow_natCast]
      have hma : q a₀ ^ (-6 : ℝ) = (q a₀ ^ (6 : ℕ))⁻¹ := by
        rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hm.le,
          Real.rpow_natCast]
      rw [hxa, hma]
      field_simp [hm.ne', hx0.ne']
      ring
    exact hweight₀.trans_eq heq
  have hfactor : 5 * q a / q a₀ - 6 = 5 * x - 6 := by
    dsimp [x]
    ring
  calc
    -((q a ^ (-6 : ℝ) / Z₆) * (6 - 5 * q a / μ)) =
        (q a ^ (-6 : ℝ) / Z₆) * (5 * q a / μ - 6) := by ring
    _ ≤ (q a ^ (-6 : ℝ) / Z₆) * (5 * q a / q a₀ - 6) := by
      apply mul_le_mul_of_nonneg_left _ hd.le
      have h2q : 5 * q a / μ = 5 * (q a / μ) := by ring
      have h2q0 : 5 * q a / q a₀ = 5 * (q a / q a₀) := by ring
      linarith [hquot]
    _ = (q a ^ (-6 : ℝ) / Z₆) * (5 * x - 6) := by rw [hfactor]
    _ ≤ (1 / (1 + x ^ 6)) * (5 * x - 6) := by
      apply mul_le_mul_of_nonneg_right hweight
      linarith
    _ = (5 * x - 6) / (1 + x ^ 6) := by ring
    _ ≤ negativeCapTightM6 := joint_negative_scalar_le_m6 hx

/-- The sharpened ordered sign-case estimate for the absolute coefficient sum
on at most four actions. -/
lemma sum_abs_menuCoeff_six_le_absCapTight_m6 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 6 q a|) ≤ absCapTightM6 := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 6 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ absCapTightM6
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
    have hcap : 2 * positiveCapTightM6 - 1 ≤ absCapTightM6 := by
      norm_num [positiveCapTightM6, absCapTightM6]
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
      have hneg_two : (∑ c ∈ n, -f c) ≤ 9 / 40 := by
        rw [hsum_n]
        dsimp [f]
        exact neg_sum_two_menuCoeff_six_le_m6 ht hq ham hmin ha_t hb_t hab ha_f hb_f
      rw [habs]
      have hcap : 1 + 2 * (9 / 40) ≤ absCapTightM6 := by
        norm_num [absCapTightM6]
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
      have hcap : 1 + 2 * (1 * negativeCapTightM6) ≤ absCapTightM6 := by
        norm_num [negativeCapTightM6, absCapTightM6]
      linarith

/-- The tightened cap as a canonical four-action menu bound. -/
lemma menuMeanBound_fin_four_six_absCapTight_m6 :
    MenuMeanBound (Fin 4) 4 6 absCapTightM6 := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_absCapTight_m6 ht hcard hq

/-- Explicit-fraction form of the tightened canonical finite menu cap. -/
lemma menuMeanBound_fin_four_six_29_20 :
    MenuMeanBound (Fin 4) 4 6 (29 / 20) := by
  change MenuMeanBound (Fin 4) 4 6 absCapTightM6
  exact menuMeanBound_fin_four_six_absCapTight_m6

/-- The tightened cap uniformly over all action types. -/
lemma universalMenuBound_four_six_absCapTight_m6 :
    UniversalMenuBound 4 6 absCapTightM6 := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_absCapTight_m6 ht hcard hq

/-- Upper bound for the four-action exponent-six sharp constant. -/
lemma sharpMenuConstant_four_six_le_absCapTight_m6 :
    sharpMenuConstant 4 6 ≤ absCapTightM6 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_four_six_absCapTight_m6

/-- The new rational cap is strictly below `3 / 2`. -/
lemma absCapTightM6_lt_three_halves :
    absCapTightM6 < (3 / 2 : ℝ) := by
  norm_num [absCapTightM6]

/-- The sharp constant itself is strictly below `3 / 2`. -/
lemma sharpMenuConstant_four_six_lt_three_halves_m6 :
    sharpMenuConstant 4 6 < (3 / 2 : ℝ) :=
  sharpMenuConstant_four_six_le_absCapTight_m6.trans_lt absCapTightM6_lt_three_halves

/-- A sharp-constant bracket using the committed symmetric witness and the
tightened upper cap. -/
theorem sharpMenuConstant_four_six_bracket_tightM6 :
    SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue ≤
      sharpMenuConstant 4 6 ∧ sharpMenuConstant 4 6 ≤ absCapTightM6 := by
  constructor
  · exact SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue_le_sharpMenuConstant
      (K := 4) (by norm_num)
  · exact sharpMenuConstant_four_six_le_absCapTight_m6

/-- Explicit-fraction upper endpoint for the tightened sharp-constant bracket. -/
theorem sharpMenuConstant_four_six_bracket_29_20 :
    SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue ≤
      sharpMenuConstant 4 6 ∧ sharpMenuConstant 4 6 ≤ (29 / 20 : ℝ) := by
  constructor
  · exact SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue_le_sharpMenuConstant
      (K := 4) (by norm_num)
  · change sharpMenuConstant 4 6 ≤ absCapTightM6
    exact sharpMenuConstant_four_six_le_absCapTight_m6

end SafeAgents.Rough.Cap4.FourFourSixTightenM6
