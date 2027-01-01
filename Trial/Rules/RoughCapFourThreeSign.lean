import Trial.Rules.RoughCapFourThreeOrder

namespace SafeAgents.Rough.Cap4.ThreeSign.M10.PowerTest

open scoped Real
open Finset

variable {A : Type} [DecidableEq A]

lemma sum_sq_cubed_le_card_mul_sum_cube_sq {s : Finset A} {f : A → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    (∑ a ∈ s, f a ^ 2) ^ 3 ≤ (s.card : ℝ) * (∑ a ∈ s, f a ^ 3) ^ 2 := by
  classical
  let X : ℝ := ∑ a ∈ s, f a ^ 2
  let Y : ℝ := ∑ a ∈ s, f a ^ 3
  let S : ℝ := ∑ a ∈ s, f a
  change X ^ 3 ≤ (s.card : ℝ) * Y ^ 2
  have hX : 0 ≤ X := by
    dsimp [X]
    positivity
  have hY : 0 ≤ Y := by
    dsimp [Y]
    exact sum_nonneg fun a ha => pow_nonneg (hf a ha) 3
  have hS : 0 ≤ S := by
    dsimp [S]
    exact sum_nonneg hf
  have hXY : X ^ 2 ≤ S * Y := by
    dsimp [X, Y, S]
    exact (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
        (r := fun a => f a ^ 2) (f := fun a => f a) (g := fun a => f a ^ 3)
        hf (fun a ha => pow_nonneg (hf a ha) 3)
        (fun a ha => by rw [show (f a ^ 2) ^ 2 = f a * f a ^ 3 by ring]))
  have hSX : S ^ 2 ≤ (s.card : ℝ) * X := by
    dsimp [S, X]
    exact sq_sum_le_card_mul_sum_sq
  have hsq : (X ^ 2) ^ 2 ≤ (S * Y) ^ 2 :=
    (sq_le_sq₀ (sq_nonneg X) (mul_nonneg hS hY)).2 hXY
  have hmul : S ^ 2 * Y ^ 2 ≤ ((s.card : ℝ) * X) * Y ^ 2 :=
    mul_le_mul_of_nonneg_right hSX (sq_nonneg Y)
  have hX4 : X ^ 4 ≤ (s.card : ℝ) * X * Y ^ 2 := by
    calc
      X ^ 4 = (X ^ 2) ^ 2 := by ring
      _ ≤ (S * Y) ^ 2 := hsq
      _ = S ^ 2 * Y ^ 2 := by ring
      _ ≤ ((s.card : ℝ) * X) * Y ^ 2 := hmul
      _ = (s.card : ℝ) * X * Y ^ 2 := by ring
  by_cases hX0 : X = 0
  · have hright : 0 ≤ (s.card : ℝ) * Y ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg Y)
    simpa [hX0] using hright
  · have hXpos : 0 < X := lt_of_le_of_ne hX (Ne.symm hX0)
    apply le_of_mul_le_mul_left _ hXpos
    calc
      X * X ^ 3 = X ^ 4 := by ring
      _ ≤ (s.card : ℝ) * X * Y ^ 2 := hX4
      _ = X * ((s.card : ℝ) * Y ^ 2) := by ring

lemma sum_sq_cubed_le_three_mul_sum_cube_sq {s : Finset A} (hcard : s.card ≤ 3)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    (∑ a ∈ s, f a ^ 2) ^ 3 ≤ 3 * (∑ a ∈ s, f a ^ 3) ^ 2 := by
  have h := sum_sq_cubed_le_card_mul_sum_cube_sq (s := s) (f := f) hf
  have hcardR : (s.card : ℝ) ≤ 3 := by exact_mod_cast hcard
  have hY : 0 ≤ (∑ a ∈ s, f a ^ 3) ^ 2 := sq_nonneg _
  exact h.trans (mul_le_mul_of_nonneg_right hcardR hY)

end SafeAgents.Rough.Cap4.ThreeSign.M10.PowerTest

namespace SafeAgents.Rough.Cap4.ThreeSign.M10.PowerTest

variable {A : Type} [DecidableEq A]

lemma keyPoly_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 207 * t ^ 5 + 183 * t ^ 3 - 102 * t ^ 2 + 4 := by
  have hcert : 207 * t ^ 5 + 183 * t ^ 3 - 102 * t ^ 2 + 4 =
      (207 * t ^ 3 + (4554 / 35) * t ^ 2 + (299316 / 1225) * t +
        1660668 / 42875) * (t - 11 / 35) ^ 2 +
        (63492 / 300125) * t + 9146672 / 52521875 := by
    ring
  rw [hcert]
  have hQ : 0 ≤ 207 * t ^ 3 + (4554 / 35) * t ^ 2 + (299316 / 1225) * t +
      1660668 / 42875 := by positivity
  have hprod : 0 ≤ (207 * t ^ 3 + (4554 / 35) * t ^ 2 + (299316 / 1225) * t +
      1660668 / 42875) * (t - 11 / 35) ^ 2 :=
    mul_nonneg hQ (sq_nonneg _)
  have hlin : 0 ≤ (63492 / 300125 : ℝ) * t :=
    mul_nonneg (by norm_num) ht
  linarith

lemma normalized_le_23_19 {t : ℝ} (ht : 0 ≤ t) :
    3 / (1 + 3 * t ^ 3) - 2 / (1 + 3 * t ^ 2) ≤ 23 / 19 := by
  have h₃ : 0 < 1 + 3 * t ^ 3 := by positivity
  have h₂ : 0 < 1 + 3 * t ^ 2 := by positivity
  have hg : 3 / (1 + 3 * t ^ 3) - 2 / (1 + 3 * t ^ 2) =
      (1 + 9 * t ^ 2 - 6 * t ^ 3) / ((1 + 3 * t ^ 3) * (1 + 3 * t ^ 2)) := by
    field_simp [h₃.ne', h₂.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₃ h₂)]
  nlinarith [keyPoly_nonneg ht]

lemma ratio_le_of_power_mean_three {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 3 ≤ 3 * Y ^ 2) :
    3 / (1 + Y) - 2 / (1 + X) ≤ 23 / 19 := by
  let t : ℝ := Real.sqrt (X / 3)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have htsq : t ^ 2 = X / 3 := by
    dsimp [t]
    exact Real.sq_sqrt (by linarith)
  have htX : 3 * t ^ 2 = X := by rw [htsq]; ring
  have ht3 : 0 ≤ 3 * t ^ 3 := by positivity
  have hsq : (3 * t ^ 3) ^ 2 ≤ Y ^ 2 := by
    calc
      (3 * t ^ 3) ^ 2 = X ^ 3 / 3 := by rw [← htX]; ring
      _ ≤ Y ^ 2 := by linarith
  have htY : 3 * t ^ 3 ≤ Y := (sq_le_sq₀ ht3 hY).mp hsq
  have hdent : 0 < 1 + 3 * t ^ 3 := by positivity
  have hfrac : 3 / (1 + Y) ≤ 3 / (1 + 3 * t ^ 3) :=
    div_le_div_of_nonneg_left (by norm_num) hdent (by linarith)
  calc
    3 / (1 + Y) - 2 / (1 + X) ≤ 3 / (1 + 3 * t ^ 3) - 2 / (1 + X) := by
      linarith
    _ = 3 / (1 + 3 * t ^ 3) - 2 / (1 + 3 * t ^ 2) := by rw [htX]
    _ ≤ 23 / 19 := normalized_le_23_19 ht

lemma normalized_pos_sum_le_23_19 {s : Finset A} (hcard : s.card ≤ 3)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    3 / (1 + ∑ a ∈ s, f a ^ 3) - 2 / (1 + ∑ a ∈ s, f a ^ 2) ≤ 23 / 19 := by
  have hX : 0 ≤ ∑ a ∈ s, f a ^ 2 :=
    Finset.sum_nonneg fun a ha => sq_nonneg (f a)
  have hY : 0 ≤ ∑ a ∈ s, f a ^ 3 :=
    Finset.sum_nonneg fun a ha => pow_nonneg (hf a ha) 3
  exact ratio_le_of_power_mean_three hX hY
    (sum_sq_cubed_le_three_mul_sum_cube_sq hcard hf)


lemma menuCoeff_three_le_23_19 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : SafeAgents.Rough.menuCoeff t 3 q a ≤ 23 / 19 := by
  classical
  have hsum2 : (∑ b ∈ t, (q a / q b) ^ 2) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 2 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 2) =
          (q a / q a) ^ 2 + ∑ b ∈ t.erase a, (q a / q b) ^ 2 :=
        (Finset.add_sum_erase t (fun b => (q a / q b) ^ 2) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 2 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum3 : (∑ b ∈ t, (q a / q b) ^ 3) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 3 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 3) =
          (q a / q a) ^ 3 + ∑ b ∈ t.erase a, (q a / q b) ^ 3 :=
        (Finset.add_sum_erase t (fun b => (q a / q b) ^ 3) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 3 := by
        rw [div_self (hq a ha).ne']
        norm_num
  rw [SafeAgents.Rough.Cap3.NegativeMassThreeM10.menuCoeff_three_eq_normalized ht hq ha,
    hsum2, hsum3]
  have hcardErase : (t.erase a).card ≤ 3 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  exact normalized_pos_sum_le_23_19 hcardErase hratio


lemma abs_sum_four_le_27_19 {x y z w : ℝ} (hsum : x + y + z + w = 1)
    (hx : x ≤ 23 / 19) (hy : y ≤ 23 / 19) (hz : z ≤ 23 / 19) (hw : w ≤ 23 / 19)
    (hxneg : -x ≤ 2 / 19) (hyneg : -y ≤ 2 / 19)
    (hzneg : -z ≤ 2 / 19) (hwneg : -w ≤ 2 / 19) :
    |x| + |y| + |z| + |w| ≤ 27 / 19 := by
  rcases abs_cases x with ⟨hxabs, hxsign⟩ | ⟨hxabs, hxsign⟩ <;>
    rcases abs_cases y with ⟨hyabs, hysign⟩ | ⟨hyabs, hysign⟩ <;>
    rcases abs_cases z with ⟨hzabs, hzsign⟩ | ⟨hzabs, hzsign⟩ <;>
    rcases abs_cases w with ⟨hwabs, hwsign⟩ | ⟨hwabs, hwsign⟩ <;>
    rw [hxabs, hyabs, hzabs, hwabs] <;> nlinarith


lemma sum_abs_menuCoeff_three_le_27_19 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 3 q a|) ≤ 27 / 19 := by
  classical
  have hupper (a : A) (ha : a ∈ t) : SafeAgents.Rough.menuCoeff t 3 q a ≤ 23 / 19 :=
    menuCoeff_three_le_23_19 ht hcard hq ha
  have hneg (a : A) (ha : a ∈ t) : -SafeAgents.Rough.menuCoeff t 3 q a ≤ 2 / 19 :=
    SafeAgents.Rough.Cap4.ThreeBelow.OrderStatisticM9.neg_menuCoeff_three_le_two_nineteenths
      ht hq ha
  have hcardpos : 0 < t.card := Finset.card_pos.2 ht
  have hcases : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 ∨ t.card = 4 := by omega
  rcases hcases with hc | hc | hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hc
    have hsum : SafeAgents.Rough.menuCoeff ({a} : Finset A) 3 q a + 0 + 0 + 0 = 1 := by
      simpa using SafeAgents.Rough.sum_menuCoeff (t := ({a} : Finset A)) (by simp) hq
    have h := abs_sum_four_le_27_19 hsum
      (hupper a (by simp)) (by norm_num : (0 : ℝ) ≤ 23 / 19)
      (by norm_num : (0 : ℝ) ≤ 23 / 19) (by norm_num : (0 : ℝ) ≤ 23 / 19)
      (hneg a (by simp)) (by norm_num : -(0 : ℝ) ≤ 2 / 19)
      (by norm_num : -(0 : ℝ) ≤ 2 / 19) (by norm_num : -(0 : ℝ) ≤ 2 / 19)
    simpa using h
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    have hsum : SafeAgents.Rough.menuCoeff ({a, b} : Finset A) 3 q a +
        SafeAgents.Rough.menuCoeff ({a, b} : Finset A) 3 q b + 0 + 0 = 1 := by
      simpa [hab, hab.symm] using
        (SafeAgents.Rough.sum_menuCoeff (t := ({a, b} : Finset A)) (by simp) hq)
    have h := abs_sum_four_le_27_19 hsum
      (hupper a (by simp)) (hupper b (by simp [hab]))
      (by norm_num : (0 : ℝ) ≤ 23 / 19) (by norm_num : (0 : ℝ) ≤ 23 / 19)
      (hneg a (by simp)) (hneg b (by simp [hab]))
      (by norm_num : -(0 : ℝ) ≤ 2 / 19) (by norm_num : -(0 : ℝ) ≤ 2 / 19)
    simpa [hab, hab.symm, add_assoc] using h
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hc
    have hsum : SafeAgents.Rough.menuCoeff ({a, b, c} : Finset A) 3 q a +
        SafeAgents.Rough.menuCoeff ({a, b, c} : Finset A) 3 q b +
        SafeAgents.Rough.menuCoeff ({a, b, c} : Finset A) 3 q c + 0 = 1 := by
      simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using
        (SafeAgents.Rough.sum_menuCoeff (t := ({a, b, c} : Finset A)) (by simp) hq)
    have h := abs_sum_four_le_27_19 hsum
      (hupper a (by simp)) (hupper b (by simp [hab]))
      (hupper c (by simp [hab, hac, hbc])) (by norm_num : (0 : ℝ) ≤ 23 / 19)
      (hneg a (by simp)) (hneg b (by simp [hab]))
      (hneg c (by simp [hab, hac, hbc])) (by norm_num : -(0 : ℝ) ≤ 2 / 19)
    simpa [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, add_assoc] using h
  · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.1 hc
    have hsum : SafeAgents.Rough.menuCoeff ({a, b, c, d} : Finset A) 3 q a +
        SafeAgents.Rough.menuCoeff ({a, b, c, d} : Finset A) 3 q b +
        SafeAgents.Rough.menuCoeff ({a, b, c, d} : Finset A) 3 q c +
        SafeAgents.Rough.menuCoeff ({a, b, c, d} : Finset A) 3 q d = 1 := by
      simpa [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm,
        hbc.symm, hbd.symm, hcd.symm, add_assoc] using
        (SafeAgents.Rough.sum_menuCoeff (t := ({a, b, c, d} : Finset A)) (by simp) hq)
    have h := abs_sum_four_le_27_19 hsum
      (hupper a (by simp)) (hupper b (by simp [hab]))
      (hupper c (by simp [hab, hac, hbc])) (hupper d (by simp [had, hbd, hcd]))
      (hneg a (by simp)) (hneg b (by simp [hab]))
      (hneg c (by simp [hab, hac, hbc])) (hneg d (by simp [had, hbd, hcd]))
    simpa [hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm,
      hbc.symm, hbd.symm, hcd.symm, add_assoc] using h


lemma three_negative_mass_le_four_nineteenths {x y z w : ℝ}
    (hsum : x + y + z + w = 1) (hx : x < 0) (hy : y < 0) (hz : z < 0)
    (hw : 0 ≤ w) (hwle : w ≤ 23 / 19) :
    -x + -y + -z ≤ 4 / 19 := by
  nlinarith

lemma abs_sum_four_of_three_negative {x y z w : ℝ}
    (hsum : x + y + z + w = 1) (hx : x < 0) (hy : y < 0) (hz : z < 0)
    (hw : 0 ≤ w) (hwle : w ≤ 23 / 19) :
    |x| + |y| + |z| + |w| ≤ 27 / 19 := by
  rw [abs_of_neg hx, abs_of_neg hy, abs_of_neg hz, abs_of_nonneg hw]
  nlinarith

lemma negative_mass_cap_certificate :
    (1 + 4 * (2 / 19 : ℝ) = 27 / 19) ∧
      (2 * (23 / 19 : ℝ) - 1 = 27 / 19) := by
  constructor <;> norm_num

lemma menuMeanBound_fin_four_three_27_19 :
    SafeAgents.Rough.MenuMeanBound (Fin 4) 4 3 (27 / 19) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_27_19 ht hcard hq

lemma universalMenuBound_four_three_27_19 :
    SafeAgents.Rough.Cap3.SharpBudget.UniversalMenuBound 4 3 (27 / 19) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_27_19 ht hcard hq

lemma sharpMenuConstant_four_three_le_27_19 :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 4 3 ≤ 27 / 19 :=
  SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant_le_of_bound
    (by norm_num) universalMenuBound_four_three_27_19

lemma sharpMenuConstant_four_three_sandwich_27_19 :
    (1454343605843099 / 1036453154955281 : ℝ) ≤
        SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 4 3 ∧
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 4 3 ≤ 27 / 19 :=
  ⟨SafeAgents.Rough.Cap3.FourEntryBetter.fourEntryBetter_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_four_three_le_27_19⟩

lemma optimized_symmetric_witness_lt_27_19 :
    (1454343605843099 / 1036453154955281 : ℝ) < 27 / 19 := by
  norm_num

lemma cap_27_19_lt_31_19 : (27 / 19 : ℝ) < 31 / 19 := by
  norm_num

lemma sharpMenuConstant_four_three_lt_31_19 :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 4 3 < 31 / 19 :=
  sharpMenuConstant_four_three_le_27_19.trans_lt cap_27_19_lt_31_19

end SafeAgents.Rough.Cap4.ThreeSign.M10.PowerTest
