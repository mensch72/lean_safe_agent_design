import Trial.Rules.RoughCapFourFiveThreeBelow
import Trial.Rules.RoughCapFourFiveThreeTight
import Trial.Rules.RoughCapFourSixThreeWitness
import Trial.Rules.RoughFiniteMenuCap
import Trial.Rules.RoughCapThreeSharpBudget

/-!
# Six-entry exponent-three cap
-/

namespace SafeAgents.Rough.Cap4.SixThreeBelow

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap4.FiveThreeBelow
open SafeAgents.Rough.Cap4.FiveThreeTight

variable {A : Type} [DecidableEq A]

/-- Exact square certificate for the five-ratio positive scalar bound. -/
lemma positive_keyPoly_six_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 31663154675 * t ^ 5 + 16332630935 * t ^ 3 -
      8667369065 * t ^ 2 + 266526187 := by
  have hcert : 31663154675 * t ^ 5 + 16332630935 * t ^ 3 -
      8667369065 * t ^ 2 + 266526187 =
      (31663154675 * t ^ 3 +
        (222923818624979683 / 12500000) * t ^ 2 +
        (372909165869777874767039441 / 15625000000000000) * t +
        (8204561436124712079561506330882323 /
          2441406250000000000000000)) *
          (t - 176012009 / 625000000) ^ 2 +
        (1047055328932010029302316413816907 /
          1220703125000000000000000000000000) * t +
        903403757023703040673274818087910840763837 /
          953674316406250000000000000000000000000000 := by
    ring
  rw [hcert]
  have hQ : 0 ≤ 31663154675 * t ^ 3 +
      (222923818624979683 / 12500000) * t ^ 2 +
      (372909165869777874767039441 / 15625000000000000) * t +
      8204561436124712079561506330882323 /
        2441406250000000000000000 := by positivity
  have hprod : 0 ≤ (31663154675 * t ^ 3 +
      (222923818624979683 / 12500000) * t ^ 2 +
      (372909165869777874767039441 / 15625000000000000) * t +
      8204561436124712079561506330882323 /
        2441406250000000000000000) *
      (t - 176012009 / 625000000) ^ 2 := mul_nonneg hQ (sq_nonneg _)
  have hlin : 0 ≤
      (1047055328932010029302316413816907 /
        1220703125000000000000000000000000 : ℝ) * t :=
    mul_nonneg (by norm_num) ht
  have hc : 0 ≤
      (903403757023703040673274818087910840763837 /
        953674316406250000000000000000000000000000 : ℝ) := by norm_num
  linarith

/-- Scalar positive bound for five ratios. -/
lemma normalized_five_le_cPos {t : ℝ} (ht : 0 ≤ t) :
    3 / (1 + 5 * t ^ 3) - 2 / (1 + 5 * t ^ 2) ≤
      1266526187 / 1000000000 := by
  have h₃ : 0 < 1 + 5 * t ^ 3 := by positivity
  have h₂ : 0 < 1 + 5 * t ^ 2 := by positivity
  have hg : 3 / (1 + 5 * t ^ 3) - 2 / (1 + 5 * t ^ 2) =
      (1 + 15 * t ^ 2 - 10 * t ^ 3) / ((1 + 5 * t ^ 3) * (1 + 5 * t ^ 2)) := by
    field_simp [h₃.ne', h₂.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₃ h₂)]
  nlinarith [positive_keyPoly_six_nonneg ht]

/-- Power-mean relaxation for five ratios. -/
lemma ratio_le_of_power_mean_five {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 3 ≤ 5 * Y ^ 2) :
    3 / (1 + Y) - 2 / (1 + X) ≤ 1266526187 / 1000000000 := by
  let t : ℝ := Real.sqrt (X / 5)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have htsq : t ^ 2 = X / 5 := by
    dsimp [t]
    exact Real.sq_sqrt (by linarith)
  have htX : 5 * t ^ 2 = X := by rw [htsq]; ring
  have ht3 : 0 ≤ 5 * t ^ 3 := by positivity
  have hsq : (5 * t ^ 3) ^ 2 ≤ Y ^ 2 := by
    calc
      (5 * t ^ 3) ^ 2 = X ^ 3 / 5 := by rw [← htX]; ring
      _ ≤ Y ^ 2 := by linarith
  have htY : 5 * t ^ 3 ≤ Y := (sq_le_sq₀ ht3 hY).mp hsq
  have hdent : 0 < 1 + 5 * t ^ 3 := by positivity
  have hfrac : 3 / (1 + Y) ≤ 3 / (1 + 5 * t ^ 3) :=
    div_le_div_of_nonneg_left (by norm_num) hdent (by linarith)
  calc
    3 / (1 + Y) - 2 / (1 + X) ≤ 3 / (1 + 5 * t ^ 3) - 2 / (1 + X) := by
      linarith
    _ = 3 / (1 + 5 * t ^ 3) - 2 / (1 + 5 * t ^ 2) := by rw [htX]
    _ ≤ 1266526187 / 1000000000 := normalized_five_le_cPos ht

/-- Positive coefficient bound for at most five normalized ratios. -/
lemma normalized_pos_sum_le_sixCap {s : Finset A} (hcard : s.card ≤ 5)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    3 / (1 + ∑ a ∈ s, f a ^ 3) - 2 / (1 + ∑ a ∈ s, f a ^ 2) ≤
      1266526187 / 1000000000 := by
  have hX : 0 ≤ ∑ a ∈ s, f a ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg (f a)
  have hY : 0 ≤ ∑ a ∈ s, f a ^ 3 :=
    Finset.sum_nonneg fun a ha => pow_nonneg (hf a ha) 3
  have hpow : (∑ a ∈ s, f a ^ 2) ^ 3 ≤
      5 * (∑ a ∈ s, f a ^ 3) ^ 2 := by
    have h := SafeAgents.Rough.Cap4.ThreeSign.M10.PowerTest.sum_sq_cubed_le_card_mul_sum_cube_sq
      (s := s) (f := f) hf
    have hcardR : (s.card : ℝ) ≤ 5 := by exact_mod_cast hcard
    have hYsq : 0 ≤ (∑ a ∈ s, f a ^ 3) ^ 2 := sq_nonneg _
    exact h.trans (mul_le_mul_of_nonneg_right hcardR hYsq)
  exact ratio_le_of_power_mean_five hX hY hpow

/-- Every exponent-three coefficient on a menu of cardinality at most six is
at most `1266526187 / 1000000000`. -/
lemma menuCoeff_three_le_cPos {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 6) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : SafeAgents.Rough.menuCoeff t 3 q a ≤ 1266526187 / 1000000000 := by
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
  have hcardErase : (t.erase a).card ≤ 5 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  exact normalized_pos_sum_le_sixCap hcardErase hratio

/-- Order-statistic sum-of-cubes bound: if at least `k` entries of `s` are at
least one, then `∑ f³ ≤ (k-1) + (√(∑ f² - (k-1)))³`. -/
lemma sum_cubes_le_of_card_ge_one (k : ℕ) :
    ∀ {s : Finset A} {f : A → ℝ}, (∀ a ∈ s, 0 ≤ f a) →
      (∃ u ⊆ s, u.card = k ∧ ∀ a ∈ u, 1 ≤ f a) → 1 ≤ k →
      (∑ a ∈ s, f a ^ 3) ≤
        ((k : ℝ) - 1) +
          (Real.sqrt ((∑ a ∈ s, f a ^ 2) - ((k : ℝ) - 1))) ^ 3 := by
  induction k with
  | zero =>
      intro s f hf hk hk1
      omega
  | succ k ih =>
      intro s f hf hk hk1
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst k
        have hD0 : 0 ≤ ∑ a ∈ s, f a ^ 2 :=
          Finset.sum_nonneg fun a _ => sq_nonneg (f a)
        have h := sum_cubes_le_sqrt_mul_sum_sq hf
        have hroot : Real.sqrt (∑ a ∈ s, f a ^ 2) * (∑ a ∈ s, f a ^ 2) =
            (Real.sqrt (∑ a ∈ s, f a ^ 2)) ^ 3 := by
          calc
            Real.sqrt (∑ a ∈ s, f a ^ 2) * (∑ a ∈ s, f a ^ 2) =
                Real.sqrt (∑ a ∈ s, f a ^ 2) *
                  (Real.sqrt (∑ a ∈ s, f a ^ 2)) ^ 2 := by
              nth_rewrite 2 [← Real.sq_sqrt hD0]
              ring
            _ = (Real.sqrt (∑ a ∈ s, f a ^ 2)) ^ 3 := by ring
        have hle : (∑ a ∈ s, f a ^ 3) ≤ (Real.sqrt (∑ a ∈ s, f a ^ 2)) ^ 3 :=
          h.trans_eq hroot
        simpa using hle
      · obtain ⟨u, hus, hcard, hu1⟩ := hk
        have hu_nonempty : u.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨m, hm⟩ := hu_nonempty
        have hm_s : m ∈ s := hus hm
        let s' : Finset A := s.erase m
        let u' : Finset A := u.erase m
        have hu'_sub : u' ⊆ s' := by
          intro a ha
          have ha' := Finset.mem_erase.1 ha
          exact Finset.mem_erase.2 ⟨ha'.1, hus (Finset.mem_erase.1 ha).2⟩
        have hcard' : u'.card = k := by
          dsimp [u']
          rw [Finset.card_erase_of_mem hm, hcard]
          omega
        have hu'1 : ∀ a ∈ u', 1 ≤ f a := fun a ha =>
          hu1 a (Finset.mem_erase.1 ha).2
        have hf' : ∀ a ∈ s', 0 ≤ f a := fun a ha =>
          hf a (Finset.mem_erase.1 ha).2
        have hih := ih hf' ⟨u', hu'_sub, hcard', hu'1⟩ hkpos
        let M : ℝ := f m
        have hM1 : 1 ≤ M := hu1 m hm
        let R : ℝ := ∑ a ∈ s', f a ^ 2
        have hRk : (k : ℝ) ≤ R := by
          have hsub : (∑ a ∈ u', f a ^ 2) ≤ R := by
            dsimp [R, s']
            exact Finset.sum_le_sum_of_subset_of_nonneg hu'_sub
              (fun a _ _ => sq_nonneg (f a))
          have hcardR : (u'.card : ℝ) = k := by exact_mod_cast hcard'
          calc
            (k : ℝ) = (u'.card : ℝ) := hcardR.symm
            _ = ∑ a ∈ u', (1 : ℝ) := by simp
            _ ≤ ∑ a ∈ u', f a ^ 2 := by
              apply Finset.sum_le_sum
              intro a ha
              have h1 := hu'1 a ha
              nlinarith [sq_nonneg (f a - 1)]
            _ ≤ R := hsub
        let T : ℝ := R - ((k : ℝ) - 1)
        have hT1 : 1 ≤ T := by
          dsimp [T]
          have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
          linarith
        have hT0 : 0 ≤ T := by linarith
        have hroot1 : 1 ≤ Real.sqrt T := by
          have hsq : (1 : ℝ) ^ 2 ≤ T := by norm_num; linarith
          exact Real.le_sqrt_of_sq_le hsq
        have hcube := cube_add_le_one_add_sqrt_cube (u := M) (v := Real.sqrt T) hM1 hroot1
        rw [Real.sq_sqrt hT0] at hcube
        have hsumY : (∑ a ∈ s, f a ^ 3) = M ^ 3 + ∑ a ∈ s', f a ^ 3 := by
          dsimp [M, s']
          exact (Finset.add_sum_erase s (fun a => f a ^ 3) hm_s).symm
        have hsumX : (∑ a ∈ s, f a ^ 2) = M ^ 2 + R := by
          dsimp [M, R, s']
          exact (Finset.add_sum_erase s (fun a => f a ^ 2) hm_s).symm
        rw [hsumY]
        calc
          M ^ 3 + (∑ a ∈ s', f a ^ 3) ≤
              M ^ 3 + (((k : ℝ) - 1) +
                (Real.sqrt ((∑ a ∈ s', f a ^ 2) - ((k : ℝ) - 1))) ^ 3) := by
            linarith
          _ = ((k : ℝ) - 1) + (M ^ 3 + (Real.sqrt T) ^ 3) := by
            dsimp [T, R]
            ring
          _ ≤ ((k : ℝ) - 1) + (1 + (Real.sqrt (M ^ 2 + T - 1)) ^ 3) := by
            linarith
          _ = (((k + 1 : ℕ) : ℝ) - 1) +
                (Real.sqrt ((∑ a ∈ s, f a ^ 2) - (((k + 1 : ℕ) : ℝ) - 1))) ^ 3 := by
            rw [hsumX]
            have hexp : M ^ 2 + T - 1 = M ^ 2 + R - (((k + 1 : ℕ) : ℝ) - 1) := by
              dsimp [T]
              push_cast
              ring
            rw [hexp]
            push_cast
            ring


/-- Exact cubic certificate for the `k = 3` order-statistic negative bound. -/
lemma order_three_poly_nonneg {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ 17 * z ^ 5 - 449 * z ^ 3 + 801 * z ^ 2 + 903 := by
  have hcert : 17 * z ^ 5 - 449 * z ^ 3 + 801 * z ^ 2 + 903 =
      (17 * z ^ 3 + (2669 / 25) * z ^ 2 + (134599 / 2500) * z +
          2703181 / 31250) * (z - 157 / 50) ^ 2 +
        (15492917 / 1250000) * z + 3916166531 / 78125000 := by
    ring
  rw [hcert]
  have hQ : 0 ≤ 17 * z ^ 3 + (2669 / 25) * z ^ 2 + (134599 / 2500) * z +
      2703181 / 31250 := by positivity
  have hprod : 0 ≤ (17 * z ^ 3 + (2669 / 25) * z ^ 2 + (134599 / 2500) * z +
      2703181 / 31250) * (z - 157 / 50) ^ 2 := mul_nonneg hQ (sq_nonneg _)
  have hlin : 0 ≤ (15492917 / 1250000 : ℝ) * z := mul_nonneg (by norm_num) hz
  have hc : (0 : ℝ) ≤ 3916166531 / 78125000 := by norm_num
  linarith

lemma scalar_order_three_le {z : ℝ} (hz0 : 0 ≤ z) :
    2 / (z ^ 2 + 3) - 3 / (z ^ 3 + 3) ≤ 17 / 250 := by
  have hden1 : 0 < z ^ 2 + 3 := by positivity
  have hden2 : 0 < z ^ 3 + 3 := by positivity
  have hg : 2 / (z ^ 2 + 3) - 3 / (z ^ 3 + 3) =
      (2 * z ^ 3 - 3 * z ^ 2 - 3) / ((z ^ 2 + 3) * (z ^ 3 + 3)) := by
    field_simp [hden1.ne', hden2.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hden1 hden2)]
  nlinarith [order_three_poly_nonneg hz0]

/-- Exact cubic certificate for the `k = 4` order-statistic negative bound. -/
lemma order_four_poly_nonneg {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ 3 * z ^ 5 - 88 * z ^ 3 + 162 * z ^ 2 + 248 := by
  have hcert : 3 * z ^ 5 - 88 * z ^ 3 + 162 * z ^ 2 + 248 =
      (3 * z ^ 3 + (501 / 25) * z ^ 2 + (31001 / 2500) * z +
          664889 / 31250) * (z - 167 / 50) ^ 2 +
        (4740963 / 1250000) * z + 831910679 / 78125000 := by
    ring
  rw [hcert]
  have hQ : 0 ≤ 3 * z ^ 3 + (501 / 25) * z ^ 2 + (31001 / 2500) * z +
      664889 / 31250 := by positivity
  have hprod : 0 ≤ (3 * z ^ 3 + (501 / 25) * z ^ 2 + (31001 / 2500) * z +
      664889 / 31250) * (z - 167 / 50) ^ 2 := mul_nonneg hQ (sq_nonneg _)
  have hlin : 0 ≤ (4740963 / 1250000 : ℝ) * z := mul_nonneg (by norm_num) hz
  have hc : (0 : ℝ) ≤ 831910679 / 78125000 := by norm_num
  linarith

lemma scalar_order_four_le {z : ℝ} (hz0 : 0 ≤ z) :
    2 / (z ^ 2 + 4) - 3 / (z ^ 3 + 4) ≤ 3 / 50 := by
  have hden1 : 0 < z ^ 2 + 4 := by positivity
  have hden2 : 0 < z ^ 3 + 4 := by positivity
  have hg : 2 / (z ^ 2 + 4) - 3 / (z ^ 3 + 4) =
      (2 * z ^ 3 - 3 * z ^ 2 - 4) / ((z ^ 2 + 4) * (z ^ 3 + 4)) := by
    field_simp [hden1.ne', hden2.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hden1 hden2)]
  nlinarith [order_four_poly_nonneg hz0]

/-- Exact cubic certificate for the `k = 5` order-statistic negative bound. -/
lemma order_five_poly_nonneg {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ 27 * z ^ 5 - 865 * z ^ 3 + 1635 * z ^ 2 + 3175 := by
  have hcert : 27 * z ^ 5 - 865 * z ^ 3 + 1635 * z ^ 2 + 3175 =
      (27 * z ^ 3 + (4752 / 25) * z ^ 2 + (86639 / 625) * z +
          3995851 / 15625) * (z - 88 / 25) ^ 2 +
        (6467472 / 78125) * z + 61989231 / 9765625 := by
    ring
  rw [hcert]
  have hQ : 0 ≤ 27 * z ^ 3 + (4752 / 25) * z ^ 2 + (86639 / 625) * z +
      3995851 / 15625 := by positivity
  have hprod : 0 ≤ (27 * z ^ 3 + (4752 / 25) * z ^ 2 + (86639 / 625) * z +
      3995851 / 15625) * (z - 88 / 25) ^ 2 := mul_nonneg hQ (sq_nonneg _)
  have hlin : 0 ≤ (6467472 / 78125 : ℝ) * z := mul_nonneg (by norm_num) hz
  have hc : (0 : ℝ) ≤ 61989231 / 9765625 := by norm_num
  linarith

lemma scalar_order_five_le {z : ℝ} (hz0 : 0 ≤ z) :
    2 / (z ^ 2 + 5) - 3 / (z ^ 3 + 5) ≤ 27 / 500 := by
  have hden1 : 0 < z ^ 2 + 5 := by positivity
  have hden2 : 0 < z ^ 3 + 5 := by positivity
  have hg : 2 / (z ^ 2 + 5) - 3 / (z ^ 3 + 5) =
      (2 * z ^ 3 - 3 * z ^ 2 - 5) / ((z ^ 2 + 5) * (z ^ 3 + 5)) := by
    field_simp [hden1.ne', hden2.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hden1 hden2)]
  nlinarith [order_five_poly_nonneg hz0]

/-- Generic normalized negative-coefficient bound from `k` large erased ratios. -/
lemma normalized_neg_le_order {s : Finset A} {f : A → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : ∃ u ⊆ s, u.card = k ∧ ∀ a ∈ u, 1 ≤ f a)
    {B : ℝ}
    (hscalar : ∀ z : ℝ, 1 ≤ z → 2 / (z ^ 2 + (k : ℝ)) - 3 / (z ^ 3 + (k : ℝ)) ≤ B) :
    2 / (1 + ∑ a ∈ s, f a ^ 2) - 3 / (1 + ∑ a ∈ s, f a ^ 3) ≤ B := by
  let X : ℝ := ∑ a ∈ s, f a ^ 2
  let Y : ℝ := ∑ a ∈ s, f a ^ 3
  obtain ⟨u, hus, hcard, hu1⟩ := hk
  have hkX : (k : ℝ) ≤ X := by
    have hsub : (∑ a ∈ u, f a ^ 2) ≤ X := by
      dsimp [X]
      exact Finset.sum_le_sum_of_subset_of_nonneg hus
        (fun a _ _ => sq_nonneg (f a))
    calc
      (k : ℝ) = (u.card : ℝ) := by exact_mod_cast hcard.symm
      _ = ∑ a ∈ u, (1 : ℝ) := by simp
      _ ≤ ∑ a ∈ u, f a ^ 2 := by
        apply Finset.sum_le_sum
        intro a ha
        have h1 := hu1 a ha
        nlinarith [sq_nonneg (f a - 1)]
      _ ≤ X := hsub
  have hYle : Y ≤ ((k : ℝ) - 1) +
      (Real.sqrt (X - ((k : ℝ) - 1))) ^ 3 := by
    dsimp [X, Y]
    exact sum_cubes_le_of_card_ge_one k hf ⟨u, hus, hcard, hu1⟩ hk1
  let z : ℝ := Real.sqrt (X - ((k : ℝ) - 1))
  have hXnonneg : 0 ≤ X - ((k : ℝ) - 1) := by
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith
  have hz_sq : z ^ 2 = X - ((k : ℝ) - 1) := by
    dsimp [z]
    exact Real.sq_sqrt hXnonneg
  have hz1 : 1 ≤ z := by
    have hsq : (1 : ℝ) ^ 2 ≤ X - ((k : ℝ) - 1) := by
      have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      norm_num
      linarith
    dsimp [z]
    exact Real.le_sqrt_of_sq_le hsq
  have hz0 : 0 ≤ z := by linarith
  have hY0 : 0 ≤ Y := by
    dsimp [Y]
    exact sum_nonneg fun a ha => pow_nonneg (hf a ha) 3
  have hXden : 0 < 1 + X := by linarith
  have hYden : 0 < 1 + Y := by linarith
  have hkden : 0 < (k : ℝ) + z ^ 3 := by
    have hkN : (0 : ℝ) ≤ k := by positivity
    positivity
  have hcomm : (k : ℝ) + z ^ 3 = z ^ 3 + (k : ℝ) := by ring
  have hYX : 1 + Y ≤ z ^ 3 + (k : ℝ) := by linarith
  have hfrac : 3 / (z ^ 3 + (k : ℝ)) ≤ 3 / (1 + Y) :=
    div_le_div_of_nonneg_left (by norm_num) hYden hYX
  have h1X : 1 + X = z ^ 2 + (k : ℝ) := by
    rw [hz_sq]
    ring
  have hZ : 2 / (1 + X) - 3 / (1 + Y) ≤
      2 / (z ^ 2 + (k : ℝ)) - 3 / (z ^ 3 + (k : ℝ)) := by
    rw [h1X]
    linarith
  exact hZ.trans (hscalar z hz1)

/-- Menu-level negative coefficient bound from a witness set of `k` smaller
entries. -/
lemma neg_menuCoeff_three_le_of_witness {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t)
    {k : ℕ} (hk1 : 1 ≤ k) {B : ℝ}
    (hscalar : ∀ z : ℝ, 1 ≤ z → 2 / (z ^ 2 + (k : ℝ)) - 3 / (z ^ 3 + (k : ℝ)) ≤ B)
    (hsmall : ∃ u ⊆ t.erase a, u.card = k ∧ ∀ b ∈ u, q b ≤ q a) :
    -SafeAgents.Rough.menuCoeff t 3 q a ≤ B := by
  classical
  have hsum2 : (∑ d ∈ t, (q a / q d) ^ 2) =
      1 + ∑ d ∈ t.erase a, (q a / q d) ^ 2 := by
    calc
      (∑ d ∈ t, (q a / q d) ^ 2) =
          (q a / q a) ^ 2 + ∑ d ∈ t.erase a, (q a / q d) ^ 2 :=
        (Finset.add_sum_erase t (fun d => (q a / q d) ^ 2) ha).symm
      _ = 1 + ∑ d ∈ t.erase a, (q a / q d) ^ 2 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum3 : (∑ d ∈ t, (q a / q d) ^ 3) =
      1 + ∑ d ∈ t.erase a, (q a / q d) ^ 3 := by
    calc
      (∑ d ∈ t, (q a / q d) ^ 3) =
          (q a / q a) ^ 3 + ∑ d ∈ t.erase a, (q a / q d) ^ 3 :=
        (Finset.add_sum_erase t (fun d => (q a / q d) ^ 3) ha).symm
      _ = 1 + ∑ d ∈ t.erase a, (q a / q d) ^ 3 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hf : ∀ d ∈ t.erase a, 0 ≤ q a / q d := fun d hd =>
    (div_pos (hq a ha) (hq d (Finset.mem_erase.1 hd).2)).le
  obtain ⟨u, hu_sub, hcard, hu_le⟩ := hsmall
  have hkex : ∃ u ⊆ t.erase a, u.card = k ∧ ∀ b ∈ u, 1 ≤ q a / q b := by
    refine ⟨u, hu_sub, hcard, ?_⟩
    intro b hb
    rw [le_div_iff₀ (hq b (Finset.mem_erase.1 (hu_sub hb)).2)]
    simpa using hu_le b hb
  have h := normalized_neg_le_order hf hk1 hkex hscalar
  rw [SafeAgents.Rough.Cap3.NegativeMassThreeM10.menuCoeff_three_eq_normalized ht hq ha,
    hsum2, hsum3]
  linarith



/-- The order-statistic negative bounds used for six-entry sign cases. -/
noncomputable def orderBound : ℕ → ℝ
  | 2 => 3 / 38
  | 3 => 17 / 250
  | 4 => 3 / 50
  | 5 => 27 / 500
  | _ => 0

lemma scalar_order_le_orderBound {k : ℕ} (hk2 : 2 ≤ k) (hk5 : k ≤ 5)
    {z : ℝ} (hz : 1 ≤ z) :
    2 / (z ^ 2 + (k : ℝ)) - 3 / (z ^ 3 + (k : ℝ)) ≤ orderBound k := by
  have hz0 : 0 ≤ z := by linarith
  interval_cases k
  · simpa [orderBound] using scalar_two_large_le_3_38 hz0
  · simpa [orderBound] using scalar_order_three_le hz0
  · simpa [orderBound] using scalar_order_four_le hz0
  · simpa [orderBound] using scalar_order_five_le hz0

lemma orderBound_nonneg {k : ℕ} (hk : k ∈ Finset.Ico 2 6) : 0 ≤ orderBound k := by
  obtain ⟨h2, h6⟩ := Finset.mem_Ico.1 hk
  interval_cases k <;> norm_num [orderBound]

lemma sum_neg_le_order_bounds_aux (m : ℕ) :
    ∀ {t n p : Finset A} {q : A → ℝ}, (ht : t.Nonempty) →
      (∀ a ∈ t, 0 < q a) → n ⊆ t → p ⊆ t → Disjoint n p →
      p.card + n.card ≤ 6 → 2 ≤ p.card →
      (∀ x ∈ n, SafeAgents.Rough.menuCoeff t 3 q x < 0) →
      (∀ b ∈ p, 0 ≤ SafeAgents.Rough.menuCoeff t 3 q b) →
      n.card = m →
      (∑ x ∈ n, -SafeAgents.Rough.menuCoeff t 3 q x) ≤
        ∑ j ∈ Finset.Ico p.card (p.card + n.card), orderBound j := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro t n p q ht hq hn_sub hp_sub hdisj hbound hp2 hnneg hppos hncard
      subst m
      classical
      rcases Nat.eq_zero_or_pos n.card with hm0 | hmpos
      · have hne : n = ∅ := Finset.card_eq_zero.mp hm0
        subst n
        simp
      · have hn_nonempty : n.Nonempty := Finset.card_pos.mp hmpos
        obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image n q hn_nonempty
        let n' : Finset A := n.erase x
        have hn'_card : n'.card = n.card - 1 := by
          dsimp [n']
          rw [Finset.card_erase_of_mem hx]
        have hn'_lt : n'.card < n.card := by omega
        have hxneg : SafeAgents.Rough.menuCoeff t 3 q x < 0 := hnneg x hx
        have hx_t : x ∈ t := hn_sub hx
        have hx_notp : x ∉ p := by
          intro hxp
          exact Finset.disjoint_left.1 hdisj hx hxp
        let u : Finset A := p ∪ n'
        have hu_sub : u ⊆ t.erase x := by
          intro b hb
          rcases Finset.mem_union.1 hb with hbp | hbn'
          · have hb_t : b ∈ t := hp_sub hbp
            have hb_ne : b ≠ x := by
              intro h
              subst b
              exact hx_notp hbp
            exact Finset.mem_erase.2 ⟨hb_ne, hb_t⟩
          · have hbn := Finset.mem_erase.1 hbn'
            exact Finset.mem_erase.2 ⟨hbn.1, hn_sub hbn.2⟩
        have hu_card : u.card = p.card + n'.card := by
          dsimp [u]
          rw [Finset.card_union_of_disjoint]
          exact Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hdisj.symm
        have hK2 : 2 ≤ p.card + n'.card := by omega
        have hK5 : p.card + n'.card ≤ 5 := by omega
        have hu_le : ∀ b ∈ u, q b ≤ q x := by
          intro b hb
          rcases Finset.mem_union.1 hb with hbp | hbn'
          · exact le_of_menuCoeff_three_neg_of_nonneg ht hq hx_t (hp_sub hbp)
              hxneg (hppos b hbp)
          · exact hmax b (Finset.mem_erase.1 hbn').2
        have hxb : -SafeAgents.Rough.menuCoeff t 3 q x ≤ orderBound (p.card + n'.card) := by
          apply neg_menuCoeff_three_le_of_witness ht hq hx_t (by omega : 1 ≤ p.card + n'.card)
          · intro z hz
            exact scalar_order_le_orderBound hK2 hK5 hz
          · exact ⟨u, hu_sub, hu_card, hu_le⟩
        have hn'_sub : n' ⊆ t := fun a ha => hn_sub (Finset.mem_erase.1 ha).2
        have hdisj' : Disjoint n' p := Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisj
        have hbound' : p.card + n'.card ≤ 6 := by omega
        have hnneg' : ∀ y ∈ n', SafeAgents.Rough.menuCoeff t 3 q y < 0 :=
          fun y hy => hnneg y (Finset.mem_erase.1 hy).2
        have hsum_n' := ih n'.card hn'_lt ht hq hn'_sub hp_sub hdisj' hbound' hp2
          hnneg' hppos rfl
        have hsplit : (∑ y ∈ n, -SafeAgents.Rough.menuCoeff t 3 q y) =
            -SafeAgents.Rough.menuCoeff t 3 q x +
              ∑ y ∈ n', -SafeAgents.Rough.menuCoeff t 3 q y := by
          dsimp [n']
          exact (Finset.add_sum_erase n (fun y => -SafeAgents.Rough.menuCoeff t 3 q y) hx).symm
        rw [hsplit]
        have hple : p.card ≤ p.card + n'.card := by omega
        have hstep : p.card + n.card = (p.card + n'.card) + 1 := by omega
        rw [hstep, Finset.sum_Ico_succ_top hple]
        linarith

lemma sum_neg_le_order_bounds {t n p : Finset A} {q : A → ℝ}
    (ht : t.Nonempty) (hq : ∀ a ∈ t, 0 < q a) (hn_sub : n ⊆ t)
    (hp_sub : p ⊆ t) (hdisj : Disjoint n p) (hbound : p.card + n.card ≤ 6)
    (hp2 : 2 ≤ p.card)
    (hnneg : ∀ x ∈ n, SafeAgents.Rough.menuCoeff t 3 q x < 0)
    (hppos : ∀ b ∈ p, 0 ≤ SafeAgents.Rough.menuCoeff t 3 q b) :
    (∑ x ∈ n, -SafeAgents.Rough.menuCoeff t 3 q x) ≤
      ∑ j ∈ Finset.Ico p.card (p.card + n.card), orderBound j :=
  sum_neg_le_order_bounds_aux n.card ht hq hn_sub hp_sub hdisj hbound hp2 hnneg hppos rfl


/-- Five-entry total negative-mass bound from the order-statistic estimates. -/
lemma neg_mass_le_worst {t n p : Finset A} {q : A → ℝ}
    (ht : t.Nonempty) (hq : ∀ a ∈ t, 0 < q a) (hn_sub : n ⊆ t)
    (hp_sub : p ⊆ t) (hdisj : Disjoint n p) (hbound : p.card + n.card ≤ 6)
    (hp2 : 2 ≤ p.card)
    (hnneg : ∀ x ∈ n, SafeAgents.Rough.menuCoeff t 3 q x < 0)
    (hppos : ∀ b ∈ p, 0 ≤ SafeAgents.Rough.menuCoeff t 3 q b) :
    (∑ x ∈ n, -SafeAgents.Rough.menuCoeff t 3 q x) ≤ 2479 / 9500 := by
  have h1 := sum_neg_le_order_bounds ht hq hn_sub hp_sub hdisj hbound hp2 hnneg hppos
  have hsub : Finset.Ico p.card (p.card + n.card) ⊆ Finset.Ico 2 6 := by
    intro j hj
    rw [Finset.mem_Ico] at hj ⊢
    constructor <;> omega
  have h2 : (∑ j ∈ Finset.Ico p.card (p.card + n.card), orderBound j) ≤
      ∑ j ∈ Finset.Ico 2 6, orderBound j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j hj _ => orderBound_nonneg hj)
  have hIco : (Finset.Ico 2 6 : Finset ℕ) = ({2, 3, 4, 5} : Finset ℕ) := by decide
  have h3 : (∑ j ∈ Finset.Ico 2 6, orderBound j) = 2479 / 9500 := by
    rw [hIco]
    simp [orderBound]
    norm_num
  linarith

/-- Six-entry exponent-three absolute-coefficient cap `766526187 / 500000000`. -/
lemma sum_abs_menuCoeff_three_le_sixCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 6) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 3 q a|) ≤ 766526187 / 500000000 := by
  classical
  let f : A → ℝ := fun a => SafeAgents.Rough.menuCoeff t 3 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ 766526187 / 500000000
  have hsum : (∑ a ∈ t, f a) = 1 := by
    dsimp [f]
    exact SafeAgents.Rough.sum_menuCoeff ht hq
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
  have hpnonempty : p.Nonempty := by
    refine ⟨a₀, ?_⟩
    exact Finset.mem_filter.2 ⟨ha₀, not_lt_of_ge ha₀0⟩
  have hp_pos : 0 < p.card := Finset.card_pos.2 hpnonempty
  by_cases hn2 : n.card ≤ 2
  · have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * (1 / 10) := by
      calc
        (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, (1 / 10 : ℝ) := by
          apply sum_le_sum
          intro b hb
          have hb' := Finset.mem_filter.1 hb
          dsimp [f]
          exact SafeAgents.Rough.Cap4.ThreeBelow27.M10.neg_menuCoeff_three_le_one_tenth
            ht hq hb'.1
        _ = (n.card : ℝ) * (1 / 10) := by simp [nsmul_eq_mul]
    have hncardR : (n.card : ℝ) ≤ 2 := by exact_mod_cast hn2
    have hmul : (n.card : ℝ) * (1 / 10) ≤ 2 * (1 / 10) :=
      mul_le_mul_of_nonneg_right hncardR (by norm_num)
    rw [habs]
    have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) = 7 / 5 := by norm_num
    have hle : (7 / 5 : ℝ) ≤ 766526187 / 500000000 := by norm_num
    linarith
  · have hn3 : 3 ≤ n.card := by omega
    have hp_cases : p.card = 1 ∨ 2 ≤ p.card := by omega
    rcases hp_cases with hp1 | hp2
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
      have hfa : f a ≤ 1266526187 / 1000000000 := by
        dsimp [f]
        exact menuCoeff_three_le_cPos ht hcard hq hat
      have hcap : 2 * (1266526187 / 1000000000 : ℝ) - 1 = 766526187 / 500000000 := by
        norm_num
      linarith
    · have hneg_bound : (∑ x ∈ n, -f x) ≤ 2479 / 9500 := by
        apply neg_mass_le_worst (t := t) (n := n) (p := p) (q := q) ht hq
        · exact Finset.filter_subset _ _
        · exact Finset.filter_subset _ _
        · rw [Finset.disjoint_left]
          intro a han hap
          exact (Finset.mem_filter.1 hap).2 (Finset.mem_filter.1 han).2
        · have hh := hcards; omega
        · exact hp2
        · intro x hx; exact (Finset.mem_filter.1 hx).2
        · intro b hb; exact le_of_not_gt (Finset.mem_filter.1 hb).2
      rw [habs]
      have hcap : 1 + 2 * (2479 / 9500 : ℝ) = 7229 / 4750 := by norm_num
      have hle : (7229 / 4750 : ℝ) ≤ 766526187 / 500000000 := by norm_num
      linarith

/-- Six-entry exponent-three cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_six_three_sixCap :
    SafeAgents.Rough.MenuMeanBound (Fin 6) 6 3 (766526187 / 500000000) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_sixCap ht hcard hq

/-- Six-entry exponent-three cap uniformly over all action types. -/
lemma universalMenuBound_six_three_sixCap :
    SafeAgents.Rough.Cap3.SharpBudget.UniversalMenuBound 6 3 (766526187 / 500000000) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_sixCap ht hcard hq

/-- Sharp budget-six exponent-three constant cap. -/
lemma sharpMenuConstant_six_three_le_sixCap :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 6 3 ≤ 766526187 / 500000000 :=
  SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_six_three_sixCap

/-- Exact bracket for the budget-six exponent-three sharp constant. -/
lemma sharpMenuConstant_six_three_bracket_sixCap :
    (379597425899 / 247608909589 : ℝ) ≤
        SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 6 3 ∧
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 6 3 ≤
        766526187 / 500000000 :=
  ⟨SafeAgents.Rough.Cap4.SixThreeWitness.M6.sixWitness174_49_le_sharpMenuConstant
      (by norm_num), sharpMenuConstant_six_three_le_sixCap⟩

/-- Exact width of the six-entry exponent-three bracket. -/
lemma six_three_bracket_width_sixCap :
    (766526187 / 500000000 : ℝ) - 379597425899 / 247608909589 =
      384983907143 / 123804454794500000000 := by
  norm_num

end SafeAgents.Rough.Cap4.SixThreeBelow
