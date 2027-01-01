import Trial.Rules.RoughCapThreeCoefficient
import Trial.Rules.RoughCapThreeSharpBudget
import Trial.Rules.RoughMenuNormalize

/-!
# Improved three-action coefficient caps

The cardinality estimate uses only the smallest action.  For three actions we
instead bound every negative coefficient and use that the coefficients sum to
one, so at most two of them can be negative.
-/

namespace SafeAgents.Rough.Cap3.UpperM7

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.MenuNormalize
open SafeAgents.Rough.Cap3.M9MinScale
open SafeAgents.Rough.Cap3.SharpBudget

variable {A : Type} [DecidableEq A]

/-- At exponent two, the smallest value is at most the ratio of the two
negative-power normalizers. -/
lemma min_le_sum_neg_one_div_sum_neg_two {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A}
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) :
    q a₀ ≤ (∑ a ∈ t, q a ^ (-1 : ℝ)) / (∑ a ∈ t, q a ^ (-2 : ℝ)) := by
  have hZ₂ : 0 < ∑ a ∈ t, q a ^ (-2 : ℝ) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hterm : ∀ a ∈ t, q a₀ * q a ^ (-2 : ℝ) ≤ q a ^ (-1 : ℝ) := by
    intro a ha
    rw [show (-1 : ℝ) = 1 + (-2) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hmin a ha)
      (Real.rpow_nonneg (hq a ha).le _)
  apply (le_div_iff₀ hZ₂).2
  rw [Finset.mul_sum]
  exact sum_le_sum hterm

/-- The exponent-two coefficient as a negative-power weight times a bracket. -/
lemma menuCoeff_two_eq_ratio {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 2 q a =
      (q a ^ (-2 : ℝ) / (∑ b ∈ t, q b ^ (-2 : ℝ))) *
        (2 - q a / ((∑ b ∈ t, q b ^ (-1 : ℝ)) /
          (∑ b ∈ t, q b ^ (-2 : ℝ)))) := by
  have hZ₁ : 0 < ∑ b ∈ t, q b ^ (-1 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₂ : 0 < ∑ b ∈ t, q b ^ (-2 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow : q a ^ (-1 : ℝ) = q a * q a ^ (-2 : ℝ) := by
    rw [show (-1 : ℝ) = 1 + (-2) by norm_num, Real.rpow_add (hq a ha), Real.rpow_one]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  norm_num only [OfNat.ofNat, sub_eq_add_neg]
  field_simp [hZ₁.ne', hZ₂.ne']
  rw [hpow]
  ring

/-- The scalar bound behind the exponent-two negative-coefficient estimate.
The maximum occurs at `x = 4`. -/
lemma rpow_neg_two_mul_sub_two_le {x : ℝ} (hx : 2 ≤ x) :
    x ^ (-2 : ℝ) * (x - 2) ≤ 1 / 8 := by
  have hx0 : 0 < x := by linarith
  have hpow : x ^ (-2 : ℝ) = (x ^ (2 : ℕ))⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx0.le,
      Real.rpow_natCast]
  have hden : 0 < x ^ (2 : ℕ) := pow_pos hx0 _
  rw [hpow, inv_mul_eq_div, div_le_iff₀ hden]
  nlinarith [sq_nonneg (x - 4)]

/-- Every exponent-two menu coefficient has negative part at most `1/8`. -/
lemma neg_menuCoeff_two_le {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a : A} (ha : a ∈ t) :
    -menuCoeff t 2 q a ≤ 1 / 8 := by
  let Z₁ : ℝ := ∑ b ∈ t, q b ^ (-1 : ℝ)
  let Z₂ : ℝ := ∑ b ∈ t, q b ^ (-2 : ℝ)
  let μ : ℝ := Z₁ / Z₂
  let x : ℝ := q a / q a₀
  have hZ₁ : 0 < Z₁ := by
    dsimp [Z₁]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ₂ : 0 < Z₂ := by
    dsimp [Z₂]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hμ : 0 < μ := div_pos hZ₁ hZ₂
  have hm : 0 < q a₀ := hq a₀ ha₀
  have hmμ : q a₀ ≤ μ := by
    dsimp [μ, Z₁, Z₂]
    exact min_le_sum_neg_one_div_sum_neg_two ht hq hmin
  have hZ₂min : q a₀ ^ (-2 : ℝ) ≤ Z₂ := by
    dsimp [Z₂]
    exact single_le_sum (fun b hb => (Real.rpow_pos_of_pos (hq b hb) _).le) ha₀
  have hcoeff : menuCoeff t 2 q a =
      (q a ^ (-2 : ℝ) / Z₂) * (2 - q a / μ) := by
    dsimp [μ, Z₁, Z₂]
    exact menuCoeff_two_eq_ratio ht hq ha
  by_cases hc : 0 ≤ menuCoeff t 2 q a
  · linarith
  have hcneg : menuCoeff t 2 q a < 0 := lt_of_not_ge hc
  rw [hcoeff] at hcneg ⊢
  have hd : 0 < q a ^ (-2 : ℝ) / Z₂ :=
    div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ₂
  have hbracket : 2 - q a / μ < 0 := by
    by_contra! h
    have hnonneg : 0 ≤ (q a ^ (-2 : ℝ) / Z₂) * (2 - q a / μ) :=
      mul_nonneg hd.le h
    linarith
  have hquot : q a / μ ≤ q a / q a₀ :=
    div_le_div_of_nonneg_left (hq a ha).le hm hmμ
  have hbracket2 : 2 < q a / μ := by linarith
  have hx : 2 ≤ x := by
    dsimp [x]
    linarith
  have hx0 : 0 < x := div_pos (hq a ha) hm
  have hqd : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hm.ne']
  have hpow : q a ^ (-2 : ℝ) = q a₀ ^ (-2 : ℝ) * x ^ (-2 : ℝ) := by
    rw [hqd, Real.mul_rpow hm.le hx0.le]
  have hdx : q a ^ (-2 : ℝ) / Z₂ ≤ x ^ (-2 : ℝ) := by
    rw [hpow]
    apply (div_le_iff₀ hZ₂).2
    have hmul := mul_le_mul_of_nonneg_right hZ₂min
      (Real.rpow_nonneg hx0.le (-2 : ℝ))
    simpa only [mul_comm] using hmul
  have hfactor : q a / q a₀ - 2 = x - 2 := by
    dsimp [x]
  calc
    -((q a ^ (-2 : ℝ) / Z₂) * (2 - q a / μ)) =
        (q a ^ (-2 : ℝ) / Z₂) * (q a / μ - 2) := by ring
    _ ≤ (q a ^ (-2 : ℝ) / Z₂) * (q a / q a₀ - 2) := by
      exact mul_le_mul_of_nonneg_left (by linarith) hd.le
    _ = (q a ^ (-2 : ℝ) / Z₂) * (x - 2) := by rw [hfactor]
    _ ≤ x ^ (-2 : ℝ) * (x - 2) := by
      apply mul_le_mul_of_nonneg_right hdx
      linarith
    _ ≤ 1 / 8 := rpow_neg_two_mul_sub_two_le hx

/-- If at most three numbers sum to one and each has negative part at most `B`,
their absolute values sum to at most `1 + 4B`.  The point is that at most two
of the numbers can be negative. -/
lemma sum_abs_le_one_add_four_mul_of_card_le_three {t : Finset A} (f : A → ℝ)
    (ht : t.Nonempty) (hcard : t.card ≤ 3) {B : ℝ}
    (hsum : ∑ a ∈ t, f a = 1) (hB : 0 ≤ B) (hneg : ∀ a ∈ t, -f a ≤ B) :
    (∑ a ∈ t, |f a|) ≤ 1 + 4 * B := by
  classical
  let n : Finset A := t.filter fun a => f a < 0
  have hex : ∃ a ∈ t, 0 ≤ f a := by
    by_contra! h
    have hlt : (∑ a ∈ t, f a) < ∑ _a ∈ t, (0 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ht (fun a ha => by simpa using h a ha)
    simp only [sum_const_zero] at hlt
    linarith
  obtain ⟨a, ha, ha0⟩ := hex
  have hnsub : n ⊂ t :=
    (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2
      ⟨a, ha, by simp [n, not_lt_of_ge ha0]⟩
  have hncard : n.card ≤ 2 := by
    have := Finset.card_lt_card hnsub
    omega
  have hpoint (b : A) : |f b| = f b + 2 * (if f b < 0 then -f b else 0) := by
    split_ifs with h
    · rw [abs_of_neg h]
      ring
    · rw [abs_of_nonneg (le_of_not_gt h)]
      ring
  have hidentity : (∑ b ∈ t, |f b|) = 1 + 2 * ∑ b ∈ n, -f b := by
    calc
      (∑ b ∈ t, |f b|) = ∑ b ∈ t, (f b + 2 * (if f b < 0 then -f b else 0)) := by
        apply sum_congr rfl
        intro b hb
        exact hpoint b
      _ = (∑ b ∈ t, f b) + 2 * ∑ b ∈ t, (if f b < 0 then -f b else 0) := by
        rw [sum_add_distrib, Finset.mul_sum]
      _ = 1 + 2 * ∑ b ∈ n, -f b := by
        rw [hsum, Finset.sum_filter]
  have hnegSum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * B := by
    calc
      (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, B := by
        apply sum_le_sum
        intro b hb
        exact hneg b (Finset.mem_filter.1 hb).1
      _ = (n.card : ℝ) * B := by simp [nsmul_eq_mul]
  rw [hidentity]
  have hncardR : (n.card : ℝ) ≤ 2 := by exact_mod_cast hncard
  have hmul : (n.card : ℝ) * B ≤ 2 * B :=
    mul_le_mul_of_nonneg_right hncardR hB
  linarith

/-- The sharp negative-part argument gives a coefficient cap below the generic
cardinality factor at exponent two. -/
lemma sum_abs_menuCoeff_two_le {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 2 q a|) ≤ 3 / 2 := by
  obtain ⟨a₀, ha₀, hmin⟩ := exists_min_image t q ht
  have h := sum_abs_le_one_add_four_mul_of_card_le_three
    (fun a => menuCoeff t 2 q a) ht hcard (sum_menuCoeff ht hq)
    (by norm_num : (0 : ℝ) ≤ 1 / 8)
    (fun a ha => neg_menuCoeff_two_le ht hq ha₀ hmin ha)
  norm_num at h ⊢
  exact h

/-- The same finite negative-part argument at exponent three, using the
existing `32/243` coefficient estimate. -/
lemma sum_abs_menuCoeff_three_le {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 3 q a|) ≤ 371 / 243 := by
  obtain ⟨a₀, ha₀, hmin⟩ := exists_min_image t q ht
  have h := sum_abs_le_one_add_four_mul_of_card_le_three
    (fun a => menuCoeff t 3 q a) ht hcard (sum_menuCoeff ht hq)
    (by norm_num : (0 : ℝ) ≤ 32 / 243)
    (fun a ha => neg_menuCoeff_three_le ht hq ha₀ hmin ha)
  norm_num at h ⊢
  exact h

/-- An exact rational two-level witness at exponent two. -/
lemma witness_coeffSum_two :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 2
      (fun i => if i = 0 then 1 else 6) a|) = 49 / 38 := by
  norm_num [menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_three,
    Real.rpow_neg, Real.rpow_natCast]

/-- The rational witness is compatible with the proved cap. -/
lemma witness_coeffSum_two_le : (49 / 38 : ℝ) ≤ 3 / 2 := by norm_num

/-- The new exponent-two cap is strictly below the old cardinality factor. -/
lemma three_div_two_lt_cardFactor : (3 / 2 : ℝ) < cardFactor 3 2 := by
  norm_num [cardFactor]

/-- The improved coefficient cap gives a genuine three-action menu-mean bound.
This is the segment-derivative argument from `RoughFiniteMenuCap`, with the
new coefficient estimate in place of `cardFactor`. -/
lemma menuMeanBound_fin_three_two :
    MenuMeanBound (Fin 3) 3 2 (3 / 2) := by
  classical
  intro t ht hcard b q q' hq hq' hup
  have hinput : ∀ a ∈ t, |Real.log (q' a) - Real.log (q a)| ≤ Real.log 2 * b :=
    fun a ha => abs_log_sub_le_of_upto (hq a ha) (hq' a ha) (hup a ha)
  let x : Fin 3 → ℝ := fun a => Real.log (q a)
  let u : Fin 3 → ℝ := fun a => Real.log (q' a) - Real.log (q a)
  have hu : ∀ a ∈ t, |u a| ≤ Real.log 2 * b := by
    intro a ha
    exact hinput a ha
  have hcoeff (r : Fin 3 → ℝ) (hr : ∀ a ∈ t, 0 < r a) :
      (∑ a ∈ t, |menuCoeff t 2 r a|) ≤ 3 / 2 :=
    sum_abs_menuCoeff_two_le ht hcard hr
  have hM0 : 0 ≤ Real.log 2 * b := by
    obtain ⟨a, ha⟩ := ht
    exact (abs_nonneg (u a)).trans (hu a ha)
  have hpath (l : ℝ) :
      |menuPathDeriv t 2 x u l| ≤ (3 / 2) * (Real.log 2 * b) := by
    have hc := hcoeff (fun a => Real.exp (x a + l * u a))
      (fun a _ => Real.exp_pos _)
    unfold menuPathDeriv
    calc
      |∑ a ∈ t, u a * menuCoeff t 2 (fun b => Real.exp (x b + l * u b)) a| ≤
          ∑ a ∈ t, |u a * menuCoeff t 2 (fun b => Real.exp (x b + l * u b)) a| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a ∈ t, |u a| * |menuCoeff t 2 (fun b => Real.exp (x b + l * u b)) a| := by
        apply sum_congr rfl
        intro a ha
        rw [abs_mul]
      _ ≤ ∑ a ∈ t, (Real.log 2 * b) *
          |menuCoeff t 2 (fun b => Real.exp (x b + l * u b)) a| := by
        apply sum_le_sum
        intro a ha
        exact mul_le_mul_of_nonneg_right (hu a ha) (abs_nonneg _)
      _ = (Real.log 2 * b) *
          ∑ a ∈ t, |menuCoeff t 2 (fun b => Real.exp (x b + l * u b)) a| := by
        rw [Finset.mul_sum]
      _ ≤ (Real.log 2 * b) * (3 / 2) :=
        mul_le_mul_of_nonneg_left hc hM0
      _ = (3 / 2) * (Real.log 2 * b) := by ring
  let f : ℝ → ℝ := menuLogPath t 2 x u
  let f' : ℝ → ℝ := menuPathDeriv t 2 x u
  have hd (l : ℝ) : HasDerivAt f (f' l) l := by
    dsimp [f, f']
    rw [← menuPathDerivRaw_eq]
    exact hasDerivAt_menuLogPath_raw ht 2 x u l
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := f) (f' := f') (C := (3 / 2) * (Real.log 2 * b))
    (fun l _ => (hd l).hasDerivWithinAt)
    (fun l _ => by
      dsimp [f']
      exact hpath l)
  have hlip :
      |menuLogTilted t 2 (fun a => x a + u a) - menuLogTilted t 2 x| ≤
        (3 / 2) * (Real.log 2 * b) := by
    simpa [f, menuLogPath, Real.norm_eq_abs] using h
  have hadd : (fun a => x a + u a) = (fun a => Real.log (q' a)) := by
    funext a
    dsimp [x, u]
    ring
  rw [hadd, menuLogTilted_log ht hq', menuLogTilted_log ht hq] at hlip
  exact upto_of_abs_log_sub_le (tiltedMean_pos_of_positive ht hq)
    (tiltedMean_pos_of_positive ht hq') hlip

/-- The canonical finite bound is universal over action types after reindexing. -/
lemma universalMenuBound_three_two : UniversalMenuBound 3 2 (3 / 2) := by
  intro Ar
  exact menuMeanBound_of_fin menuMeanBound_fin_three_two Ar

/-- Consequently the sharp universal constant at budget three and exponent two
is at most `3/2`, rather than the old cardinality value `7/3`. -/
lemma sharpMenuConstant_three_two_le : sharpMenuConstant 3 2 ≤ 3 / 2 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_two

end SafeAgents.Rough.Cap3.UpperM7
