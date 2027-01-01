import Trial.Rules.RoughCapThreeBelow12901

/-!
# Exponent-two coefficient cap below `12900355 / 10000000`

We sharpen the square-factor rational certificate behind
`menuCoeff_two_le_572509_500000` from `572509 / 500000` to
`114501775 / 100000000`, using the exact identity

`(114501775/100000000) * (2 + X^2) * (1 + X) - (2 + 4 X - X^2) =
  ((114501775/100000000) X + 34897212657/12148000000) (X - 965/3037)^2
  + (9569433/36893476000000) X + 11875739901/112045486612000000`.

The remainder coefficients are strictly positive, so the certificate yields
`2 / (1 + Y) - 1 / (1 + X) ≤ 114501775 / 100000000` under Cauchy's inequality
`X^2 ≤ 2 Y`.  Combined with the sharp single-negative bound
`neg_menuCoeff_two_le_4499_50000`, the sign-case analysis upgrades the
coefficient-sum cap to `2580071 / 2000000 = 12900355 / 10000000`, strictly
below the previous `322509 / 250000 = 1290036 / 1000000`.
-/

namespace SafeAgents.Rough.Cap3.Below322509M6

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough

/-- The exact rational polynomial certificate behind the refined pointwise
bound: the difference is a nonnegative square factor plus a positive linear
remainder. -/
lemma certificate_114501775_100000000 (X : ℝ) :
    (114501775 / 100000000 : ℝ) * ((2 + X ^ 2) * (1 + X)) -
        (2 + 4 * X - X ^ 2) =
      ((114501775 / 100000000 : ℝ) * X + 34897212657 / 12148000000) *
        (X - 965 / 3037) ^ 2 +
        (9569433 / 36893476000000 : ℝ) * X +
        11875739901 / 112045486612000000 := by
  ring

/-- The refined one-variable rational certificate. -/
lemma normalized_le_114501775_100000000 {X : ℝ} (hX : 0 ≤ X) :
    2 / (1 + X ^ 2 / 2) - 1 / (1 + X) ≤ 114501775 / 100000000 := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 1 + X ^ 2 / 2 := by positivity
  have hden : 0 < (2 + X ^ 2) * (1 + X) :=
    mul_pos (by positivity) hXden
  have hg : 2 / (1 + X ^ 2 / 2) - 1 / (1 + X) =
      (2 + 4 * X - X ^ 2) / ((2 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfirst : 0 ≤ (114501775 / 100000000 : ℝ) * X +
      34897212657 / 12148000000 := by
    have h1 : 0 ≤ (114501775 / 100000000 : ℝ) * X :=
      mul_nonneg (by norm_num) hX
    linarith
  have hfac : 0 ≤ ((114501775 / 100000000 : ℝ) * X +
      34897212657 / 12148000000) * (X - 965 / 3037) ^ 2 :=
    mul_nonneg hfirst (sq_nonneg _)
  have hlin : 0 ≤ (9569433 / 36893476000000 : ℝ) * X +
      11875739901 / 112045486612000000 := by
    have h1 : 0 ≤ (9569433 / 36893476000000 : ℝ) * X :=
      mul_nonneg (by norm_num) hX
    linarith
  have hnonneg : 0 ≤ (114501775 / 100000000 : ℝ) * ((2 + X ^ 2) * (1 + X)) -
      (2 + 4 * X - X ^ 2) := by
    rw [certificate_114501775_100000000]
    linarith
  linarith

/-- Cauchy's inequality reduces the normalized coefficient formula to the
refined scalar certificate. -/
lemma normalized_le_114501775_100000000_of_sq_sum_le {X Y : ℝ} (hX : 0 ≤ X)
    (hXY : X ^ 2 ≤ 2 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ 114501775 / 100000000 := by
  have hYlower : 1 + X ^ 2 / 2 ≤ 1 + Y := by linarith
  have hXsqden : 0 < 1 + X ^ 2 / 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 2 / (1 + X ^ 2 / 2) :=
    div_le_div_of_nonneg_left (by norm_num) hXsqden hYlower
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_le_114501775_100000000 hX)

variable {A : Type} [DecidableEq A]

/-- Every exponent-two coefficient on a menu of cardinality at most three is
at most `114501775 / 100000000`. -/
lemma menuCoeff_two_le_114501775_100000000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 2 q a ≤ 114501775 / 100000000 := by
  classical
  let X : ℝ := ∑ b ∈ t.erase a, q a / q b
  let Y : ℝ := ∑ b ∈ t.erase a, (q a / q b) ^ 2
  have hX : 0 ≤ X := by
    dsimp [X]
    exact sum_nonneg fun b hb =>
      (div_pos (hq a ha) (hq b (mem_erase.1 hb).2)).le
  have hY : 0 ≤ Y := by
    dsimp [Y]
    exact sum_nonneg fun b _ => sq_nonneg _
  have hcheb : X ^ 2 ≤ ((t.erase a).card : ℝ) * Y := by
    dsimp [X, Y]
    exact sq_sum_le_card_mul_sum_sq
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hcardEraseR : ((t.erase a).card : ℝ) ≤ 2 := by exact_mod_cast hcardErase
  have hXY : X ^ 2 ≤ 2 * Y :=
    hcheb.trans (mul_le_mul_of_nonneg_right hcardEraseR hY)
  have hneg := SafeAgents.Rough.Cap3.NegativeBoundM9.neg_menuCoeff_two_eq_sub
    ht hq ha
  have hcoeff : menuCoeff t 2 q a = 2 / (1 + Y) - 1 / (1 + X) := by
    dsimp [X, Y]
    linarith
  rw [hcoeff]
  exact normalized_le_114501775_100000000_of_sq_sum_le hX hXY

/-- The sign cases for three numbers summing to one: with the refined
positive-part bound `114501775 / 100000000` and the sharp negative-part bound
`4499 / 50000`, the absolute-value sum is at most
`2580071 / 2000000 = 12900355 / 10000000`. -/
lemma abs_sum_three_le_12900355_10000000 {x y z : ℝ} (hsum : x + y + z = 1)
    (hx : x ≤ 114501775 / 100000000) (hy : y ≤ 114501775 / 100000000)
    (hz : z ≤ 114501775 / 100000000)
    (hxneg : -x ≤ 4499 / 50000) (hyneg : -y ≤ 4499 / 50000)
    (hzneg : -z ≤ 4499 / 50000) :
    |x| + |y| + |z| ≤ 12900355 / 10000000 := by
  rcases abs_cases x with ⟨hxabs, hxsign⟩ | ⟨hxabs, hxsign⟩ <;>
    rcases abs_cases y with ⟨hyabs, hysign⟩ | ⟨hyabs, hysign⟩ <;>
    rcases abs_cases z with ⟨hzabs, hzsign⟩ | ⟨hzabs, hzsign⟩ <;>
    rw [hxabs, hyabs, hzabs] <;> linarith

/-- The refined sign-region coefficient cap at exponent two. -/
lemma sum_abs_menuCoeff_two_le_12900355_10000000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 2 q a|) ≤ 12900355 / 10000000 := by
  classical
  have hneg (a : A) (ha : a ∈ t) :
      -menuCoeff t 2 q a ≤ 4499 / 50000 :=
    SafeAgents.Rough.Cap3.NegativeSharpM6.neg_menuCoeff_two_le_4499_50000
      ht hq ha
  have hpos (a : A) (ha : a ∈ t) :
      menuCoeff t 2 q a ≤ 114501775 / 100000000 :=
    menuCoeff_two_le_114501775_100000000 ht hcard hq ha
  have hcardpos : 0 < t.card := Finset.card_pos.2 ht
  have hcases : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  rcases hcases with hc | hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    have hsum : menuCoeff ({a} : Finset A) 2 q a + 0 + 0 = 1 := by
      simpa using sum_menuCoeff (t := ({a} : Finset A)) (by simp) hq
    have h := abs_sum_three_le_12900355_10000000 hsum
      (hpos a (by simp)) (by norm_num : (0 : ℝ) ≤ 114501775 / 100000000)
      (by norm_num : (0 : ℝ) ≤ 114501775 / 100000000)
      (hneg a (by simp))
      (by norm_num : -(0 : ℝ) ≤ 4499 / 50000)
      (by norm_num : -(0 : ℝ) ≤ 4499 / 50000)
    simpa using h
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    have hsum : menuCoeff ({a, b} : Finset A) 2 q a +
        menuCoeff ({a, b} : Finset A) 2 q b + 0 = 1 := by
      simpa [hab, hab.symm] using
        (sum_menuCoeff (t := ({a, b} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_12900355_10000000 hsum
      (hpos a (by simp)) (hpos b (by simp))
      (by norm_num : (0 : ℝ) ≤ 114501775 / 100000000)
      (hneg a (by simp)) (hneg b (by simp))
      (by norm_num : -(0 : ℝ) ≤ 4499 / 50000)
    simpa [hab, hab.symm, add_assoc] using h
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
    have hsum : menuCoeff ({a, b, c} : Finset A) 2 q a +
        menuCoeff ({a, b, c} : Finset A) 2 q b +
        menuCoeff ({a, b, c} : Finset A) 2 q c = 1 := by
      simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using
        (sum_menuCoeff (t := ({a, b, c} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_12900355_10000000 hsum
      (hpos a (by simp)) (hpos b (by simp)) (hpos c (by simp))
      (hneg a (by simp)) (hneg b (by simp)) (hneg c (by simp))
    simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using h

/-- The new cap is strictly below the previous `322509 / 250000` cap. -/
lemma cap_12900355_10000000_lt_322509_250000 :
    (12900355 / 10000000 : ℝ) < 322509 / 250000 := by
  norm_num

/-- The refined cap equals `2580071 / 2000000` in lowest terms. -/
lemma cap_12900355_10000000_eq_2580071_2000000 :
    (12900355 / 10000000 : ℝ) = 2580071 / 2000000 := by
  norm_num

/-- The certified three-distinct rational witness is strictly below the
refined upper cap. -/
lemma lower_witness_lt_cap :
    (825545763871411145353738875849 /
        639940413245443375092182211751 : ℝ) < 12900355 / 10000000 := by
  norm_num

/-- The refined coefficient cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_two_12900355_10000000 :
    MenuMeanBound (Fin 3) 3 2 (12900355 / 10000000) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_12900355_10000000 ht hcard hq

/-- The same bound is universal over action types. -/
lemma universalMenuBound_three_two_12900355_10000000 :
    SafeAgents.Rough.Cap3.SharpBudget.UniversalMenuBound 3 2 (12900355 / 10000000) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_12900355_10000000 ht hcard hq

/-- Consequently the sharp universal constant at exponent two is at most
`12900355 / 10000000`. -/
lemma sharpMenuConstant_three_two_le_12900355_10000000 :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 3 2 ≤ 12900355 / 10000000 :=
  SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant_le_of_bound
    (by norm_num) universalMenuBound_three_two_12900355_10000000

/-- The refined upper bound strictly improves `322509 / 250000`. -/
lemma sharpMenuConstant_three_two_lt_322509_250000 :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 3 2 < 322509 / 250000 :=
  (sharpMenuConstant_three_two_le_12900355_10000000).trans_lt
    cap_12900355_10000000_lt_322509_250000

/-- The certified three-distinct witness and the refined upper cap bracket the
sharp exponent-two constant. -/
lemma sharpMenuConstant_three_two_bracket :
    (825545763871411145353738875849 /
        639940413245443375092182211751 : ℝ) ≤
        SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 3 2 ∧
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 3 2 ≤
        12900355 / 10000000 :=
  ⟨SafeAgents.Rough.Cap3.BetterLowerTwo.threeDistinct_witness_le_sharpMenuConstant
      (by norm_num : 3 ≤ 3),
    sharpMenuConstant_three_two_le_12900355_10000000⟩

/-- The certified lower witness and the refined upper cap differ by less than
`2 * 10⁻⁷`. -/
lemma lower_witness_close_to_cap :
    (12900355 / 10000000 : ℝ) -
        825545763871411145353738875849 /
        639940413245443375092182211751 < 2 / 10000000 := by
  norm_num

/-! ## A nearly extremal tightening: cap `258007073 / 200000000`

The same square-factor method with `c = 11450176825 / 10000000000` and
center `r = 39718471 / 125000000` leaves strictly positive remainder
coefficients and improves the coefficient-sum cap to
`258007073 / 200000000 = 1.290035365`, within `1.2 * 10⁻⁹` of the
certified three-distinct lower witness. -/

/-- Exact rational certificate for the tightened pointwise constant
`c = 11450176825 / 10000000000`. -/
lemma certificate_tight (X : ℝ) :
    (11450176825 / 10000000000 : ℝ) * ((2 + X ^ 2) * (1 + X)) -
        (2 + 4 * X - X ^ 2) =
      ((458007073 / 400000000 : ℝ) * X + 71816782709245383 / 25000000000000000) *
        (X - 39718471 / 125000000) ^ 2 +
        (722978967208179 / 6250000000000000000000000 : ℝ) * X +
        583817827766389684641897 / 390625000000000000000000000000000 := by
  ring

/-- The tightened one-variable rational certificate. -/
lemma normalized_tight {X : ℝ} (hX : 0 ≤ X) :
    2 / (1 + X ^ 2 / 2) - 1 / (1 + X) ≤ 11450176825 / 10000000000 := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 1 + X ^ 2 / 2 := by positivity
  have hden : 0 < (2 + X ^ 2) * (1 + X) :=
    mul_pos (by positivity) hXden
  have hg : 2 / (1 + X ^ 2 / 2) - 1 / (1 + X) =
      (2 + 4 * X - X ^ 2) / ((2 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfirst : 0 ≤ (458007073 / 400000000 : ℝ) * X +
      71816782709245383 / 25000000000000000 := by
    have h1 : 0 ≤ (458007073 / 400000000 : ℝ) * X :=
      mul_nonneg (by norm_num) hX
    linarith
  have hfac : 0 ≤ ((458007073 / 400000000 : ℝ) * X +
      71816782709245383 / 25000000000000000) *
      (X - 39718471 / 125000000) ^ 2 :=
    mul_nonneg hfirst (sq_nonneg _)
  have hlin : 0 ≤ (722978967208179 / 6250000000000000000000000 : ℝ) * X +
      583817827766389684641897 / 390625000000000000000000000000000 := by
    have h1 : 0 ≤ (722978967208179 / 6250000000000000000000000 : ℝ) * X :=
      mul_nonneg (by norm_num) hX
    linarith
  have hnonneg : 0 ≤ (11450176825 / 10000000000 : ℝ) * ((2 + X ^ 2) * (1 + X)) -
      (2 + 4 * X - X ^ 2) := by
    rw [certificate_tight]
    linarith
  linarith

/-- Cauchy reduction to the tightened scalar certificate. -/
lemma normalized_tight_of_sq_sum_le {X Y : ℝ} (hX : 0 ≤ X)
    (hXY : X ^ 2 ≤ 2 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ 11450176825 / 10000000000 := by
  have hYlower : 1 + X ^ 2 / 2 ≤ 1 + Y := by linarith
  have hXsqden : 0 < 1 + X ^ 2 / 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 2 / (1 + X ^ 2 / 2) :=
    div_le_div_of_nonneg_left (by norm_num) hXsqden hYlower
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans (normalized_tight hX)

/-- Every exponent-two coefficient on a menu of cardinality at most three is
at most `11450176825 / 10000000000`. -/
lemma menuCoeff_two_le_tight {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 2 q a ≤ 11450176825 / 10000000000 := by
  classical
  let X : ℝ := ∑ b ∈ t.erase a, q a / q b
  let Y : ℝ := ∑ b ∈ t.erase a, (q a / q b) ^ 2
  have hX : 0 ≤ X := by
    dsimp [X]
    exact sum_nonneg fun b hb =>
      (div_pos (hq a ha) (hq b (mem_erase.1 hb).2)).le
  have hY : 0 ≤ Y := by
    dsimp [Y]
    exact sum_nonneg fun b _ => sq_nonneg _
  have hcheb : X ^ 2 ≤ ((t.erase a).card : ℝ) * Y := by
    dsimp [X, Y]
    exact sq_sum_le_card_mul_sum_sq
  have hcardErase : (t.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hcardEraseR : ((t.erase a).card : ℝ) ≤ 2 := by exact_mod_cast hcardErase
  have hXY : X ^ 2 ≤ 2 * Y :=
    hcheb.trans (mul_le_mul_of_nonneg_right hcardEraseR hY)
  have hneg := SafeAgents.Rough.Cap3.NegativeBoundM9.neg_menuCoeff_two_eq_sub
    ht hq ha
  have hcoeff : menuCoeff t 2 q a = 2 / (1 + Y) - 1 / (1 + X) := by
    dsimp [X, Y]
    linarith
  rw [hcoeff]
  exact normalized_tight_of_sq_sum_le hX hXY

/-- Sign cases with the tightened positive-part bound `11450176825 / 10000000000`. -/
lemma abs_sum_three_le_tight {x y z : ℝ} (hsum : x + y + z = 1)
    (hx : x ≤ 11450176825 / 10000000000) (hy : y ≤ 11450176825 / 10000000000)
    (hz : z ≤ 11450176825 / 10000000000)
    (hxneg : -x ≤ 4499 / 50000) (hyneg : -y ≤ 4499 / 50000)
    (hzneg : -z ≤ 4499 / 50000) :
    |x| + |y| + |z| ≤ 258007073 / 200000000 := by
  rcases abs_cases x with ⟨hxabs, hxsign⟩ | ⟨hxabs, hxsign⟩ <;>
    rcases abs_cases y with ⟨hyabs, hysign⟩ | ⟨hyabs, hysign⟩ <;>
    rcases abs_cases z with ⟨hzabs, hzsign⟩ | ⟨hzabs, hzsign⟩ <;>
    rw [hxabs, hyabs, hzabs] <;> linarith

/-- The tightened sign-region coefficient cap at exponent two. -/
lemma sum_abs_menuCoeff_two_le_tight {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 3) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 2 q a|) ≤ 258007073 / 200000000 := by
  classical
  have hneg (a : A) (ha : a ∈ t) :
      -menuCoeff t 2 q a ≤ 4499 / 50000 :=
    SafeAgents.Rough.Cap3.NegativeSharpM6.neg_menuCoeff_two_le_4499_50000
      ht hq ha
  have hpos (a : A) (ha : a ∈ t) :
      menuCoeff t 2 q a ≤ 11450176825 / 10000000000 :=
    menuCoeff_two_le_tight ht hcard hq ha
  have hcardpos : 0 < t.card := Finset.card_pos.2 ht
  have hcases : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  rcases hcases with hc | hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    have hsum : menuCoeff ({a} : Finset A) 2 q a + 0 + 0 = 1 := by
      simpa using sum_menuCoeff (t := ({a} : Finset A)) (by simp) hq
    have h := abs_sum_three_le_tight hsum
      (hpos a (by simp)) (by norm_num : (0 : ℝ) ≤ 11450176825 / 10000000000)
      (by norm_num : (0 : ℝ) ≤ 11450176825 / 10000000000)
      (hneg a (by simp))
      (by norm_num : -(0 : ℝ) ≤ 4499 / 50000)
      (by norm_num : -(0 : ℝ) ≤ 4499 / 50000)
    simpa using h
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    have hsum : menuCoeff ({a, b} : Finset A) 2 q a +
        menuCoeff ({a, b} : Finset A) 2 q b + 0 = 1 := by
      simpa [hab, hab.symm] using
        (sum_menuCoeff (t := ({a, b} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_tight hsum
      (hpos a (by simp)) (hpos b (by simp))
      (by norm_num : (0 : ℝ) ≤ 11450176825 / 10000000000)
      (hneg a (by simp)) (hneg b (by simp))
      (by norm_num : -(0 : ℝ) ≤ 4499 / 50000)
    simpa [hab, hab.symm, add_assoc] using h
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
    have hsum : menuCoeff ({a, b, c} : Finset A) 2 q a +
        menuCoeff ({a, b, c} : Finset A) 2 q b +
        menuCoeff ({a, b, c} : Finset A) 2 q c = 1 := by
      simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using
        (sum_menuCoeff (t := ({a, b, c} : Finset A)) (by simp) hq)
    have h := abs_sum_three_le_tight hsum
      (hpos a (by simp)) (hpos b (by simp)) (hpos c (by simp))
      (hneg a (by simp)) (hneg b (by simp)) (hneg c (by simp))
    simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using h

/-- The tightened cap is strictly below the previous `12900355 / 10000000` cap. -/
lemma cap_tight_lt_12900355_10000000 :
    (258007073 / 200000000 : ℝ) < 12900355 / 10000000 := by
  norm_num

/-- The certified three-distinct witness is strictly below the tightened cap. -/
lemma lower_witness_lt_tight_cap :
    (825545763871411145353738875849 /
        639940413245443375092182211751 : ℝ) < 258007073 / 200000000 := by
  norm_num

/-- The tightened coefficient cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_three_two_tight :
    MenuMeanBound (Fin 3) 3 2 (258007073 / 200000000) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_tight ht hcard hq

/-- The tightened bound is universal over action types. -/
lemma universalMenuBound_three_two_tight :
    SafeAgents.Rough.Cap3.SharpBudget.UniversalMenuBound 3 2 (258007073 / 200000000) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_tight ht hcard hq

/-- Consequently the sharp universal constant at exponent two is at most
`258007073 / 200000000`. -/
lemma sharpMenuConstant_three_two_le_tight :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 3 2 ≤ 258007073 / 200000000 :=
  SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant_le_of_bound
    (by norm_num) universalMenuBound_three_two_tight

/-- The tightened bracket for the exponent-two sharp constant. -/
lemma sharpMenuConstant_three_two_tight_bracket :
    (825545763871411145353738875849 /
        639940413245443375092182211751 : ℝ) ≤
        SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 3 2 ∧
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 3 2 ≤
        258007073 / 200000000 :=
  ⟨SafeAgents.Rough.Cap3.BetterLowerTwo.threeDistinct_witness_le_sharpMenuConstant
      (by norm_num : 3 ≤ 3),
    sharpMenuConstant_three_two_le_tight⟩

/-- The tightened upper cap is within `1.2 * 10⁻⁹` of the certified lower
witness. -/
lemma lower_witness_close_to_tight_cap :
    (258007073 / 200000000 : ℝ) -
        825545763871411145353738875849 /
        639940413245443375092182211751 < 12 / 10000000000 := by
  norm_num

end SafeAgents.Rough.Cap3.Below322509M6
