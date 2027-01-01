import Trial.Rules.RoughCapFiveFourThreeHalves

/-!
# Sharper five-action exponent-four cap `749 / 500`

We sharpen the positive coefficient bound from `5 / 4` to `311 / 250` and
the three ordered negative bounds from `9/100`, `83/1000`, `77/1000` to
`56/625`, `413/5000`, `48/625`.  Their sum is `249/1000`, so the aggregate
cap improves from `3/2` to `749/500 = 1.498`.
-/

namespace SafeAgents.Rough.Cap4.FiveFourSharperCap

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveFourMaxRatioM9
open SafeAgents.Rough.Cap4.FiveFourThreeHalvesM7

variable {A : Type} [DecidableEq A]

/-! ## Positive coefficient bound `311 / 250` -/

lemma positive_keyPoly_311_250_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 4976 * t ^ 7 + 4244 * t ^ 4 - 2756 * t ^ 3 + 61 := by
  by_cases h2 : t ≤ 2 / 5
  · by_cases hq : t ≤ 1 / 4
    · have h3 : t ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ ht hq 3
      have ht4 : 0 ≤ t ^ 4 := pow_nonneg ht 4
      have ht7 : 0 ≤ t ^ 7 := pow_nonneg ht 7
      nlinarith [h3, ht4, ht7]
    · push_neg at hq
      have ha : 0 ≤ t - 1 / 4 := by linarith
      have hb : 0 ≤ 2 / 5 - t := by linarith
      have hid : 4976 * t ^ 7 + 4244 * t ^ 4 - 2756 * t ^ 3 + 61 =
          (14856250000 / 729) * (2 / 5 - t) ^ 7 +
            (88442000000 / 729) * (t - 1 / 4) * (2 / 5 - t) ^ 6 +
            (23898400000 / 81) * (t - 1 / 4) ^ 2 * (2 / 5 - t) ^ 5 +
            (271889120000 / 729) * (t - 1 / 4) ^ 3 * (2 / 5 - t) ^ 4 +
            (187076224000 / 729) * (t - 1 / 4) ^ 4 * (2 / 5 - t) ^ 3 +
            (7368089600 / 81) * (t - 1 / 4) ^ 5 * (2 / 5 - t) ^ 2 +
            (10225991680 / 729) * (t - 1 / 4) ^ 6 * (2 / 5 - t) +
            (603766784 / 729) * (t - 1 / 4) ^ 7 := by
        ring
      rw [hid]
      positivity
  · push_neg at h2
    let s : ℝ := t - 2 / 5
    have hs : 0 ≤ s := by dsimp [s]; linarith
    have hid : 4976 * t ^ 7 + 4244 * t ^ 4 - 2756 * t ^ 3 + 61 =
        4976 * s ^ 7 + (69664 / 5) * s ^ 6 + (417984 / 25) * s ^ 5 +
          (384756 / 25) * s ^ 4 + (1061612 / 125) * s ^ 3 +
          (5740872 / 3125) * (s - 91547 / 3588045) ^ 2 +
          2457400421 / 11212640625 := by
      dsimp [s]
      ring
    rw [hid]
    positivity

lemma normalized_four_le_311_250 {t : ℝ} (ht : 0 ≤ t) :
    4 / (1 + 4 * t ^ 4) - 3 / (1 + 4 * t ^ 3) ≤ 311 / 250 := by
  have h₄ : 0 < 1 + 4 * t ^ 4 := by positivity
  have h₃ : 0 < 1 + 4 * t ^ 3 := by positivity
  have hg : 4 / (1 + 4 * t ^ 4) - 3 / (1 + 4 * t ^ 3) =
      (1 + 16 * t ^ 3 - 12 * t ^ 4) / ((1 + 4 * t ^ 4) * (1 + 4 * t ^ 3)) := by
    field_simp [h₄.ne', h₃.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₄ h₃)]
  have hpoly := positive_keyPoly_311_250_nonneg ht
  nlinarith [hpoly]

lemma ratio_pos_le_of_power_mean_four_311_250 {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 4 ≤ 4 * Y ^ 3) :
    4 / (1 + Y) - 3 / (1 + X) ≤ 311 / 250 := by
  let t : ℝ := (X / 4) ^ ((3 : ℝ)⁻¹)
  have ht : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have htn : t ^ 3 = X / 4 := by
    dsimp [t]
    exact Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  have htX : 4 * t ^ 3 = X := by rw [htn]; ring
  have hpow' : (4 * t ^ 3) ^ 4 ≤ 4 * Y ^ 3 := by rwa [htX]
  have hcube : (4 * t ^ 4) ^ 3 ≤ Y ^ 3 := by
    have hid : (4 * t ^ 3) ^ 4 = 4 * (4 * t ^ 4) ^ 3 := by ring
    rw [hid] at hpow'
    linarith
  have htY : 4 * t ^ 4 ≤ Y :=
    (pow_le_pow_iff_left₀ (by positivity : 0 ≤ 4 * t ^ 4) hY (by norm_num : 3 ≠ 0)).mp hcube
  have hdent : 0 < 1 + 4 * t ^ 4 := by positivity
  have hfrac : 4 / (1 + Y) ≤ 4 / (1 + 4 * t ^ 4) :=
    div_le_div_of_nonneg_left (by norm_num) hdent (by linarith)
  calc
    4 / (1 + Y) - 3 / (1 + X) ≤ 4 / (1 + 4 * t ^ 4) - 3 / (1 + X) := by
      linarith
    _ = 4 / (1 + 4 * t ^ 4) - 3 / (1 + 4 * t ^ 3) := by rw [htX]
    _ ≤ 311 / 250 := normalized_four_le_311_250 ht

lemma normalized_pos_sum_le_311_250 {s : Finset A} (hcard : s.card ≤ 4)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    4 / (1 + ∑ a ∈ s, f a ^ 4) - 3 / (1 + ∑ a ∈ s, f a ^ 3) ≤ 311 / 250 := by
  have hX : 0 ≤ ∑ a ∈ s, f a ^ 3 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 3
  have hY : 0 ≤ ∑ a ∈ s, f a ^ 4 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 4
  have hpow : (∑ a ∈ s, f a ^ 3) ^ 4 ≤ 4 * (∑ a ∈ s, f a ^ 4) ^ 3 := by
    have h := sum_cube_fourth_le_card_mul (s := s) (f := f) hf
    have hcardR : (s.card : ℝ) ≤ 4 := by exact_mod_cast hcard
    have hY3 : 0 ≤ (∑ a ∈ s, f a ^ 4) ^ 3 := by positivity
    exact h.trans (mul_le_mul_of_nonneg_right hcardR hY3)
  exact ratio_pos_le_of_power_mean_four_311_250 hX hY hpow

lemma menuCoeff_four_le_311_250 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 4 q a ≤ 311 / 250 := by
  classical
  rw [SafeAgents.Rough.Cap3.ExponentFourSharpM8.menuCoeff_four_eq_normalized_erase
    ht hq ha]
  have hcardErase : (t.erase a).card ≤ 4 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  exact normalized_pos_sum_le_311_250 hcardErase hratio

/-! ## Improved negative scalar bounds

The three ordered negative bounds are sharpened to `56/625`, `413/5000` and
`48/625`, with shifted-polynomial and Bernstein certificates below. -/

lemma neg_two_boundary_poly_nonneg {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ 56 * u ^ 7 - 1707 * u ^ 4 + 2556 * u ^ 3 - 1763 * u + 3237 := by
  by_cases h2 : 2 ≤ u
  · let s : ℝ := u - 2
    have hs : 0 ≤ s := by dsimp [s]; linarith
    have hid : 56 * u ^ 7 - 1707 * u ^ 4 + 2556 * u ^ 3 - 1763 * u + 3237 =
        56 * s ^ 7 + 784 * s ^ 6 + 4704 * s ^ 5 + 13973 * s ^ 4 + 20260 * s ^ 3 +
          12000 * (s - 209 / 8000) ^ 2 + 108957 / 16000 := by
      dsimp [s]
      ring
    rw [hid]
    positivity
  · push_neg at h2
    by_cases hm : u ≤ 3 / 2
    · have ha : 0 ≤ u - 1 := by linarith
      have hb : 0 ≤ 3 / 2 - u := by linarith
      have hid : 56 * u ^ 7 - 1707 * u ^ 4 + 2556 * u ^ 3 - 1763 * u + 3237 =
          304512 * (3 / 2 - u) ^ 7 +
            2097600 * (u - 1) * (3 / 2 - u) ^ 6 +
            6146112 * (u - 1) ^ 2 * (3 / 2 - u) ^ 5 +
            9887488 * (u - 1) ^ 3 * (3 / 2 - u) ^ 4 +
            9384936 * (u - 1) ^ 4 * (3 / 2 - u) ^ 3 +
            5226456 * (u - 1) ^ 5 * (3 / 2 - u) ^ 2 +
            1572296 * (u - 1) ^ 6 * (3 / 2 - u) +
            196368 * (u - 1) ^ 7 := by
        ring
      rw [hid]
      positivity
    · push_neg at hm
      have ha : 0 ≤ u - 3 / 2 := by linarith
      have hb : 0 ≤ 2 - u := by linarith
      have hid : 56 * u ^ 7 - 1707 * u ^ 4 + 2556 * u ^ 3 - 1763 * u + 3237 =
          196368 * (2 - u) ^ 7 +
            1176856 * (u - 3 / 2) * (2 - u) ^ 6 +
            2853816 * (u - 3 / 2) ^ 2 * (2 - u) ^ 5 +
            3524904 * (u - 3 / 2) ^ 3 * (2 - u) ^ 4 +
            2264960 * (u - 3 / 2) ^ 4 * (2 - u) ^ 3 +
            665088 * (u - 3 / 2) ^ 5 * (2 - u) ^ 2 +
            53568 * (u - 3 / 2) ^ 6 * (2 - u) +
            1920 * (u - 3 / 2) ^ 7 := by
        ring
      rw [hid]
      positivity

lemma neg_two_deriv_poly_nonneg {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ 112 * u ^ 4 - 1707 * u + 2556 := by
  have hu0 : 0 ≤ u := by linarith
  have hid : 112 * u ^ 4 - 1707 * u + 2556 =
      (112 * u ^ 2 + (8848 / 25) * u + 524244 / 625) * (u - 79 / 50) ^ 2 +
        180485799 / 390625 + (938309 / 15625) * u := by
    ring
  rw [hid]
  positivity

lemma neg_two_cleared_poly_nonneg {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 1 ≤ X) :
    0 ≤ 56 * u * X ^ 2 + (2556 - 1819 * u) * X + 681 := by
  let v : ℝ := X - (u ^ 3 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := neg_two_boundary_poly_nonneg hu
  have hD := neg_two_deriv_poly_nonneg hu
  have hprod : 0 ≤ (112 * u ^ 4 - 1707 * u + 2556) * v := mul_nonneg hD hv
  have hsq : 0 ≤ 56 * u * v ^ 2 := by positivity
  have hid : 56 * u * X ^ 2 + (2556 - 1819 * u) * X + 681 =
      (56 * u ^ 7 - 1707 * u ^ 4 + 2556 * u ^ 3 - 1763 * u + 3237) +
        (112 * u ^ 4 - 1707 * u + 2556) * v + 56 * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma normalized_neg_four_two_max_le_56_625 {u X Y : ℝ}
    (hu : 1 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 + 1 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ 56 / 625 := by
  have hu0 : 0 ≤ u := by linarith
  have huX : 0 ≤ u * X := mul_nonneg hu0 (by nlinarith [pow_nonneg hu0 3])
  have hX0 : 0 ≤ X := by nlinarith [pow_nonneg hu0 3]
  have hdenX : 0 < 1 + X := by linarith
  have hdenY : 0 < 1 + Y := by linarith
  have hdenu : 0 < 1 + u * X := by linarith
  have hcompare : 4 / (1 + u * X) ≤ 4 / (1 + Y) :=
    div_le_div_of_nonneg_left (by norm_num) hdenY (by linarith)
  have hle : 3 / (1 + X) - 4 / (1 + Y) ≤
      3 / (1 + X) - 4 / (1 + u * X) := by linarith
  refine hle.trans ?_
  have hg : 3 / (1 + X) - 4 / (1 + u * X) =
      ((3 * u - 4) * X - 1) / ((1 + X) * (1 + u * X)) := by
    field_simp [hdenX.ne', hdenu.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hdenX hdenu)]
  have hpoly := neg_two_cleared_poly_nonneg hu hX
  nlinarith [hpoly]

lemma neg_three_boundary_poly_nonneg {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ 413 * u ^ 7 - 12935 * u ^ 4 + 20413 * u ^ 3 - 27522 * u + 46239 := by
  by_cases h2 : 2 ≤ u
  · let s : ℝ := u - 2
    have hs : 0 ≤ s := by dsimp [s]; linarith
    have hid : 413 * u ^ 7 - 12935 * u ^ 4 + 20413 * u ^ 3 - 27522 * u + 46239 =
        413 * s ^ 7 + 5782 * s ^ 6 + 34692 * s ^ 5 + 102705 * s ^ 4 +
          148213 * s ^ 3 + 89574 * (s - 5731 / 89574) ^ 2 + 3253961 / 89574 := by
      dsimp [s]
      ring
    rw [hid]
    positivity
  · push_neg at h2
    by_cases hm : u ≤ 3 / 2
    · have ha : 0 ≤ u - 1 := by linarith
      have hb : 0 ≤ 3 / 2 - u := by linarith
      have hid : 413 * u ^ 7 - 12935 * u ^ 4 + 20413 * u ^ 3 - 27522 * u + 46239 =
          3405824 * (3 / 2 - u) ^ 7 +
            22872320 * (u - 1) * (3 / 2 - u) ^ 6 +
            65465280 * (u - 1) ^ 2 * (3 / 2 - u) ^ 5 +
            103175488 * (u - 1) ^ 3 * (3 / 2 - u) ^ 4 +
            96303872 * (u - 1) ^ 4 * (3 / 2 - u) ^ 3 +
            52983684 * (u - 1) ^ 5 * (3 / 2 - u) ^ 2 +
            15830238 * (u - 1) ^ 6 * (3 / 2 - u) +
            1974135 * (u - 1) ^ 7 := by
        ring
      rw [hid]
      positivity
    · push_neg at hm
      have ha : 0 ≤ u - 3 / 2 := by linarith
      have hb : 0 ≤ 2 - u := by linarith
      have hid : 413 * u ^ 7 - 12935 * u ^ 4 + 20413 * u ^ 3 - 27522 * u + 46239 =
          1974135 * (2 - u) ^ 7 +
            11807652 * (u - 3 / 2) * (2 - u) ^ 6 +
            28848168 * (u - 3 / 2) ^ 2 * (2 - u) ^ 5 +
            36476488 * (u - 3 / 2) ^ 3 * (2 - u) ^ 4 +
            24769392 * (u - 3 / 2) ^ 4 * (2 - u) ^ 3 +
            8351040 * (u - 3 / 2) ^ 5 * (2 - u) ^ 2 +
            1094656 * (u - 3 / 2) ^ 6 * (2 - u) +
            51584 * (u - 3 / 2) ^ 7 := by
        ring
      rw [hid]
      positivity

lemma neg_three_deriv_poly_nonneg {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ 826 * u ^ 4 - 12935 * u + 20413 := by
  have hu0 : 0 ≤ u := by linarith
  have hid : 826 * u ^ 4 - 12935 * u + 20413 =
      (826 * u ^ 2 + (65254 / 25) * u + 7732599 / 1250) * (u - 79 / 50) ^ 2 +
        15531474641 / 3125000 + (1515732 / 15625) * u := by
    ring
  rw [hid]
  positivity

lemma neg_three_cleared_poly_nonneg {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 2 ≤ X) :
    0 ≤ 413 * u * X ^ 2 + (20413 - 14587 * u) * X + 5413 := by
  let v : ℝ := X - (u ^ 3 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := neg_three_boundary_poly_nonneg hu
  have hD := neg_three_deriv_poly_nonneg hu
  have hprod : 0 ≤ (826 * u ^ 4 - 12935 * u + 20413) * v := mul_nonneg hD hv
  have hsq : 0 ≤ 413 * u * v ^ 2 := by positivity
  have hid : 413 * u * X ^ 2 + (20413 - 14587 * u) * X + 5413 =
      (413 * u ^ 7 - 12935 * u ^ 4 + 20413 * u ^ 3 - 27522 * u + 46239) +
        (826 * u ^ 4 - 12935 * u + 20413) * v + 413 * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma normalized_neg_four_three_max_le_413_5000 {u X Y : ℝ}
    (hu : 1 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 + 2 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ 413 / 5000 := by
  have hu0 : 0 ≤ u := by linarith
  have huX : 0 ≤ u * X := mul_nonneg hu0 (by nlinarith [pow_nonneg hu0 3])
  have hX0 : 0 ≤ X := by nlinarith [pow_nonneg hu0 3]
  have hdenX : 0 < 1 + X := by linarith
  have hdenY : 0 < 1 + Y := by linarith
  have hdenu : 0 < 1 + u * X := by linarith
  have hcompare : 4 / (1 + u * X) ≤ 4 / (1 + Y) :=
    div_le_div_of_nonneg_left (by norm_num) hdenY (by linarith)
  have hle : 3 / (1 + X) - 4 / (1 + Y) ≤
      3 / (1 + X) - 4 / (1 + u * X) := by linarith
  refine hle.trans ?_
  have hg : 3 / (1 + X) - 4 / (1 + u * X) =
      ((3 * u - 4) * X - 1) / ((1 + X) * (1 + u * X)) := by
    field_simp [hdenX.ne', hdenu.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hdenX hdenu)]
  have hpoly := neg_three_cleared_poly_nonneg hu hX
  nlinarith [hpoly]

lemma neg_four_boundary_poly_nonneg {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ 48 * u ^ 7 - 1539 * u ^ 4 + 2548 * u ^ 3 - 5049 * u + 8317 := by
  by_cases h2 : 2 ≤ u
  · let s : ℝ := u - 2
    have hs : 0 ≤ s := by dsimp [s]; linarith
    have hid : 48 * u ^ 7 - 1539 * u ^ 4 + 2548 * u ^ 3 - 5049 * u + 8317 =
        48 * s ^ 7 + 672 * s ^ 6 + 4032 * s ^ 5 + 11901 * s ^ 4 +
          17116 * s ^ 3 + 10608 * (s - 739 / 7072) ^ 2 + 101349 / 14144 := by
      dsimp [s]
      ring
    rw [hid]
    positivity
  · push_neg at h2
    by_cases hm : u ≤ 3 / 2
    · have ha : 0 ≤ u - 1 := by linarith
      have hb : 0 ≤ 3 / 2 - u := by linarith
      have hid : 48 * u ^ 7 - 1539 * u ^ 4 + 2548 * u ^ 3 - 5049 * u + 8317 =
          553600 * (3 / 2 - u) ^ 7 +
            3668800 * (u - 1) * (3 / 2 - u) ^ 6 +
            10368576 * (u - 1) ^ 2 * (3 / 2 - u) ^ 5 +
            16156032 * (u - 1) ^ 3 * (3 / 2 - u) ^ 4 +
            14939496 * (u - 1) ^ 4 * (3 / 2 - u) ^ 3 +
            8165688 * (u - 1) ^ 5 * (3 / 2 - u) ^ 2 +
            2432408 * (u - 1) ^ 6 * (3 / 2 - u) +
            303608 * (u - 1) ^ 7 := by
        ring
      rw [hid]
      positivity
    · push_neg at hm
      have ha : 0 ≤ u - 3 / 2 := by linarith
      have hb : 0 ≤ 2 - u := by linarith
      have hid : 48 * u ^ 7 - 1539 * u ^ 4 + 2548 * u ^ 3 - 5049 * u + 8317 =
          303608 * (2 - u) ^ 7 +
            1818104 * (u - 3 / 2) * (2 - u) ^ 6 +
            4479864 * (u - 3 / 2) ^ 2 * (2 - u) ^ 5 +
            5783144 * (u - 3 / 2) ^ 3 * (2 - u) ^ 4 +
            4102784 * (u - 3 / 2) ^ 4 * (2 - u) ^ 3 +
            1521408 * (u - 3 / 2) ^ 5 * (2 - u) ^ 2 +
            252096 * (u - 3 / 2) ^ 6 * (2 - u) +
            15744 * (u - 3 / 2) ^ 7 := by
        ring
      rw [hid]
      positivity

lemma neg_four_deriv_poly_nonneg {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ 96 * u ^ 4 - 1539 * u + 2548 := by
  have hu0 : 0 ≤ u := by linarith
  have hid : 96 * u ^ 4 - 1539 * u + 2548 =
      (96 * u ^ 2 + (1536 / 5) * u + 18432 / 25) * (u - 8 / 5) ^ 2 +
        412852 / 625 + (4233 / 125) * u := by
    ring
  rw [hid]
  positivity

lemma neg_four_cleared_poly_nonneg {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 3 ≤ X) :
    0 ≤ 48 * u * X ^ 2 + (2548 - 1827 * u) * X + 673 := by
  let v : ℝ := X - (u ^ 3 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := neg_four_boundary_poly_nonneg hu
  have hD := neg_four_deriv_poly_nonneg hu
  have hprod : 0 ≤ (96 * u ^ 4 - 1539 * u + 2548) * v := mul_nonneg hD hv
  have hsq : 0 ≤ 48 * u * v ^ 2 := by positivity
  have hid : 48 * u * X ^ 2 + (2548 - 1827 * u) * X + 673 =
      (48 * u ^ 7 - 1539 * u ^ 4 + 2548 * u ^ 3 - 5049 * u + 8317) +
        (96 * u ^ 4 - 1539 * u + 2548) * v + 48 * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma normalized_neg_four_four_max_le_48_625 {u X Y : ℝ}
    (hu : 1 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 + 3 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ 48 / 625 := by
  have hu0 : 0 ≤ u := by linarith
  have huX : 0 ≤ u * X := mul_nonneg hu0 (by nlinarith [pow_nonneg hu0 3])
  have hX0 : 0 ≤ X := by nlinarith [pow_nonneg hu0 3]
  have hdenX : 0 < 1 + X := by linarith
  have hdenY : 0 < 1 + Y := by linarith
  have hdenu : 0 < 1 + u * X := by linarith
  have hcompare : 4 / (1 + u * X) ≤ 4 / (1 + Y) :=
    div_le_div_of_nonneg_left (by norm_num) hdenY (by linarith)
  have hle : 3 / (1 + X) - 4 / (1 + Y) ≤
      3 / (1 + X) - 4 / (1 + u * X) := by linarith
  refine hle.trans ?_
  have hg : 3 / (1 + X) - 4 / (1 + u * X) =
      ((3 * u - 4) * X - 1) / ((1 + X) * (1 + u * X)) := by
    field_simp [hdenX.ne', hdenu.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hdenX hdenu)]
  have hpoly := neg_four_cleared_poly_nonneg hu hX
  nlinarith [hpoly]

/-! ## Ordered negative menu bounds and sign-case assembly -/

/-- Order three negative entries by `q`.  Together with two nonnegative
entries `b`, `c`, this gives negative-mass bounds `56/625`, `413/5000`,
and `48/625`, whose sum is `249/1000`. -/
lemma sum_neg_menuCoeff_four_le_249_1000_of_ordered_three {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 4 q a) {n p : Finset A}
    (hn_card : n.card = 3) (hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0)
    (hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a) {x y z b c : A}
    (hx : x ∈ n) (hy : y ∈ n) (hz : z ∈ n) (hb : b ∈ p) (hc : c ∈ p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hbc : b ≠ c)
    (hxyq : q x ≤ q y) (hyzq : q y ≤ q z) :
    (∑ a ∈ n, -f a) ≤ 249 / 1000 := by
  classical
  have hx' := hn_mem x hx
  have hy' := hn_mem y hy
  have hz' := hn_mem z hz
  have hb' := hp_mem b hb
  have hc' := hp_mem c hc
  have hx_t : x ∈ t := hx'.1
  have hy_t : y ∈ t := hy'.1
  have hz_t : z ∈ t := hz'.1
  have hb_t : b ∈ t := hb'.1
  have hc_t : c ∈ t := hc'.1
  have hx_neg : f x < 0 := hx'.2
  have hy_neg : f y < 0 := hy'.2
  have hz_neg : f z < 0 := hz'.2
  have hb0 : 0 ≤ f b := hb'.2
  have hc0 : 0 ≤ f c := hc'.2
  have hne_of_neg_nonneg {u v : A} (hu : f u < 0) (hv : 0 ≤ f v) : v ≠ u := by
    intro h
    subst v
    exact (not_lt_of_ge hv) hu
  have hbx : b ≠ x := hne_of_neg_nonneg hx_neg hb0
  have hcx : c ≠ x := hne_of_neg_nonneg hx_neg hc0
  have hby : b ≠ y := hne_of_neg_nonneg hy_neg hb0
  have hcy : c ≠ y := hne_of_neg_nonneg hy_neg hc0
  have hbz : b ≠ z := hne_of_neg_nonneg hz_neg hb0
  have hcz : c ≠ z := hne_of_neg_nonneg hz_neg hc0
  have hbq : ∀ u ∈ n, q b ≤ q u := by
    intro u hu
    have hu' := hn_mem u hu
    apply SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.le_of_menuCoeff_four_neg_of_nonneg
      ht hq hu'.1 hb_t
    · rw [← hf u hu'.1]
      exact hu'.2
    · rw [← hf b hb_t]
      exact hb0
  have hcq : ∀ u ∈ n, q c ≤ q u := by
    intro u hu
    have hu' := hn_mem u hu
    apply SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.le_of_menuCoeff_four_neg_of_nonneg
      ht hq hu'.1 hc_t
    · rw [← hf u hu'.1]
      exact hu'.2
    · rw [← hf c hc_t]
      exact hc0
  have hx_bound_menu : -menuCoeff t 4 q x ≤ 56 / 625 := by
    refine neg_menuCoeff_four_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := 56 / 625) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact Finset.mem_erase.2 ⟨hbx, hb_t⟩
      · exact Finset.mem_erase.2 ⟨hcx, hc_t⟩
    · rw [Finset.card_pair hbc]
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact hbq x hx
      · exact hcq x hx
    · intro u X Y hu hY0 hX hY
      exact normalized_neg_four_two_max_le_56_625 hu hY0 hX hY
  have hcard_bcx : ({b, c, x} : Finset A).card = 3 :=
    Finset.card_triple_eq_three_iff.2 ⟨hbc, hbx, hcx⟩
  have hy_bound_menu : -menuCoeff t 4 q y ≤ 413 / 5000 := by
    refine neg_menuCoeff_four_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := 413 / 5000) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact Finset.mem_erase.2 ⟨hby, hb_t⟩
      · exact Finset.mem_erase.2 ⟨hcy, hc_t⟩
      · exact Finset.mem_erase.2 ⟨hxy, hx_t⟩
    · rw [hcard_bcx]
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact hbq y hy
      · exact hcq y hy
      · exact hxyq
    · intro u X Y hu hY0 hX hY
      exact normalized_neg_four_three_max_le_413_5000 hu hY0 hX hY
  have hcard_bcxy : ({b, c, x, y} : Finset A).card = 4 := by
    simp [hbc, hbx, hby, hcx, hcy, hxy]
  have hxzq : q x ≤ q z := hxyq.trans hyzq
  have hz_bound_menu : -menuCoeff t 4 q z ≤ 48 / 625 := by
    refine neg_menuCoeff_four_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := 48 / 625) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact Finset.mem_erase.2 ⟨hbz, hb_t⟩
      · exact Finset.mem_erase.2 ⟨hcz, hc_t⟩
      · exact Finset.mem_erase.2 ⟨hxz, hx_t⟩
      · exact Finset.mem_erase.2 ⟨hyz, hy_t⟩
    · rw [hcard_bcxy]
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact hbq z hz
      · exact hcq z hz
      · exact hxzq
      · exact hyzq
    · intro u X Y hu hY0 hX hY
      exact normalized_neg_four_four_max_le_48_625 hu hY0 hX hY
  have hx_bound : -f x ≤ 56 / 625 := by rwa [hf x hx_t]
  have hy_bound : -f y ≤ 413 / 5000 := by rwa [hf y hy_t]
  have hz_bound : -f z ≤ 48 / 625 := by rwa [hf z hz_t]
  have hsub : ({x, y, z} : Finset A) ⊆ n := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> assumption
  have hcard_xyz : ({x, y, z} : Finset A).card = 3 :=
    Finset.card_triple_eq_three_iff.2 ⟨hxy, hxz, hyz⟩
  have hn_eq : n = {x, y, z} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hsum : (∑ a ∈ ({x, y, z} : Finset A), -f a) = -f x + -f y + -f z := by
    rw [Finset.sum_insert (by simp [hxy, hxz]),
      Finset.sum_insert (by simp [hyz]), Finset.sum_singleton]
    ring
  rw [hn_eq, hsum]
  have hconst : (56 / 625 : ℝ) + 413 / 5000 + 48 / 625 = 249 / 1000 := by norm_num
  linarith

/-- The five-action exponent-four absolute-coefficient cap `749 / 500`. -/
lemma sum_abs_menuCoeff_four_le_749_500 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ 749 / 500 := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 4 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ 749 / 500
  have hf : ∀ a ∈ t, f a = menuCoeff t 4 q a := by
    intro a _
    rfl
  have hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0 := by
    intro a ha
    exact Finset.mem_filter.1 ha
  have hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a := by
    intro a ha
    have ha' := Finset.mem_filter.1 ha
    exact ⟨ha'.1, le_of_not_gt ha'.2⟩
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
  by_cases hn2 : n.card ≤ 2
  · have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * (3 / 28) := by
      calc
        (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, (3 / 28 : ℝ) := by
          apply sum_le_sum
          intro b hb
          have hb' := hn_mem b hb
          dsimp [f]
          exact SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.neg_menuCoeff_four_le_three_twentyEighth_any
            ht hq hb'.1
        _ = (n.card : ℝ) * (3 / 28) := by simp [nsmul_eq_mul]
    have hncardR : (n.card : ℝ) ≤ 2 := by exact_mod_cast hn2
    have hmul : (n.card : ℝ) * (3 / 28 : ℝ) ≤ 2 * (3 / 28 : ℝ) :=
      mul_le_mul_of_nonneg_right hncardR (by norm_num)
    rw [habs]
    have hcap : 1 + 2 * (2 * (3 / 28 : ℝ)) ≤ 749 / 500 := by norm_num
    linarith
  · have hn3 : 3 ≤ n.card := by omega
    have hp_cases : p.card = 1 ∨ 2 ≤ p.card := by omega
    rcases hp_cases with hp1 | hp2
    · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.1 hp1
      have hap : a ∈ p := by rw [ha_eq]; simp
      have hat : a ∈ t := (hp_mem a hap).1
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
      have hfa : f a ≤ 311 / 250 := by
        dsimp [f]
        exact menuCoeff_four_le_311_250 ht hcard hq hat
      linarith
    · have hn3card : n.card = 3 := by omega
      have hp2card : p.card = 2 := by omega
      obtain ⟨x, y, z, hxy, hxz, hyz, hnxyz⟩ := Finset.card_eq_three.1 hn3card
      obtain ⟨b, c, hbc, hpbc⟩ := Finset.card_eq_two.1 hp2card
      have hx : x ∈ n := by rw [hnxyz]; simp
      have hy : y ∈ n := by rw [hnxyz]; simp
      have hz : z ∈ n := by rw [hnxyz]; simp
      have hb : b ∈ p := by rw [hpbc]; simp
      have hc : c ∈ p := by rw [hpbc]; simp
      have hordered (u v w : A) (hu : u ∈ n) (hv : v ∈ n) (hw : w ∈ n)
          (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
          (huvq : q u ≤ q v) (hvwq : q v ≤ q w) :
          (∑ a ∈ n, -f a) ≤ 249 / 1000 := by
        exact sum_neg_menuCoeff_four_le_249_1000_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ 249 / 1000 := by
        rcases le_total (q x) (q y) with hxyq | hyxq
        · rcases le_total (q y) (q z) with hyzq | hzyq
          · exact hordered x y z hx hy hz hxy hxz hyz hxyq hyzq
          · rcases le_total (q x) (q z) with hxzq | hzxq
            · exact hordered x z y hx hz hy hxz hxy (Ne.symm hyz) hxzq hzyq
            · exact hordered z x y hz hx hy (Ne.symm hxz) (Ne.symm hyz) hxy hzxq hxyq
        · rcases le_total (q x) (q z) with hxzq | hzxq
          · exact hordered y x z hy hx hz (Ne.symm hxy) hyz hxz hyxq hxzq
          · rcases le_total (q y) (q z) with hyzq | hzyq
            · exact hordered y z x hy hz hx hyz (Ne.symm hxy) (Ne.symm hxz) hyzq hzxq
            · exact hordered z y x hz hy hx (Ne.symm hyz) (Ne.symm hxz) (Ne.symm hxy) hzyq hyxq
      rw [habs]
      have hcap : 1 + 2 * (249 / 1000 : ℝ) = 749 / 500 := by norm_num
      linarith

/-- The canonical finite five-action menu bound with cap `749 / 500`. -/
lemma menuMeanBound_fin_five_four_749_500 :
    MenuMeanBound (Fin 5) 5 4 (749 / 500) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_749_500 ht hcard hq

/-- The `749 / 500` cap uniformly over all action types. -/
lemma universalMenuBound_five_four_749_500 :
    UniversalMenuBound 5 4 (749 / 500) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_749_500 ht hcard hq

/-- Upper bound for the five-action exponent-four sharp constant. -/
lemma sharpMenuConstant_five_four_le_749_500 :
    sharpMenuConstant 5 4 ≤ 749 / 500 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_four_749_500

/-- The new cap strictly improves the previous `3 / 2` cap. -/
lemma sharpMenuConstant_five_four_lt_three_halves_again :
    sharpMenuConstant 5 4 < 3 / 2 := by
  apply lt_of_le_of_lt sharpMenuConstant_five_four_le_749_500
  norm_num

/-- Exact rational bracket using the audited symmetric witness. -/
theorem sharpMenuConstant_five_four_bracket_749_500 :
    SafeAgents.Rough.Cap4.FiveFourSymmetricMax.fiveSymFourWitnessValue ≤
      sharpMenuConstant 5 4 ∧ sharpMenuConstant 5 4 ≤ (749 / 500 : ℝ) :=
  ⟨SafeAgents.Rough.Cap4.FiveFourSymmetricMax.fiveSymFourWitnessValue_le_sharpMenuConstant
      (by norm_num), sharpMenuConstant_five_four_le_749_500⟩

/-- The exact symmetric-witness bracket has width below `1 / 50`. -/
lemma sharpMenuConstant_five_four_bracket_749_500_width :
    0 < (749 / 500 : ℝ) -
      SafeAgents.Rough.Cap4.FiveFourSymmetricMax.fiveSymFourWitnessValue ∧
    (749 / 500 : ℝ) - SafeAgents.Rough.Cap4.FiveFourSymmetricMax.fiveSymFourWitnessValue < 1 / 50 := by
  constructor <;>
    norm_num [SafeAgents.Rough.Cap4.FiveFourSymmetricMax.fiveSymFourWitnessValue]

end SafeAgents.Rough.Cap4.FiveFourSharperCap
