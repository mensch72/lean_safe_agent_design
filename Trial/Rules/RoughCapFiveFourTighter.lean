import Trial.Rules.RoughCapFiveFourSymmetricMax

/-!
# Five-action exponent-four caps by maximum-ratio estimates

For a selected coefficient, write `X` for the sum of the other entries'
reciprocal ratios cubed and `Y` for the corresponding fourth-power sum.
If `u` is the largest ratio, then `u^3 ≤ X` and `Y ≤ u * X`.  This elementary
observation gives both the universal negative-part bound `3 / 28` and, when
two ratios are at least one, the improved bound `9 / 100`.  The positive part
is bounded by the four-ratio power-mean reduction and the rational scalar cap
`5 / 4`.
-/

namespace SafeAgents.Rough.Cap4.FiveFourMaxRatioM9

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Scalar polynomials for the negative estimates -/

lemma universal_deriv_poly_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 6 * u ^ 4 - 81 * u + 115 := by
  have hcert : 6 * u ^ 4 - 81 * u + 115 =
      (6 * u ^ 2 + 18 * u + 81 / 2) * (u - 3 / 2) ^ 2 + 191 / 8 := by
    ring
  rw [hcert]
  positivity

lemma universal_boundary_poly_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 3 * u ^ 7 - 81 * u ^ 4 + 115 * u ^ 3 + 31 := by
  have h := SafeAgents.Rough.Cap3.ExponentFourTight.thirtyOne_le_keyPoly_four_three_twentyEighth hu
  linarith

lemma universal_cleared_poly_nonneg {u X : ℝ} (hu : 0 ≤ u) (hX : u ^ 3 ≤ X) :
    0 ≤ 3 * u * X ^ 2 + (115 - 81 * u) * X + 31 := by
  let v : ℝ := X - u ^ 3
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := universal_boundary_poly_nonneg hu
  have hD := universal_deriv_poly_nonneg hu
  have hprod : 0 ≤ (6 * u ^ 4 - 81 * u + 115) * v := mul_nonneg hD hv
  have hsq : 0 ≤ 3 * u * v ^ 2 := by positivity
  have hid : 3 * u * X ^ 2 + (115 - 81 * u) * X + 31 =
      (3 * u ^ 7 - 81 * u ^ 4 + 115 * u ^ 3 + 31) +
        (6 * u ^ 4 - 81 * u + 115) * v + 3 * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

/-- The universal negative scalar estimate, using only a largest-ratio bound. -/
lemma normalized_neg_four_max_le_three_twentyEighth {u X Y : ℝ}
    (hu : 0 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ 3 / 28 := by
  have huX : 0 ≤ u * X := mul_nonneg hu (by nlinarith [pow_nonneg hu 3])
  have hX0 : 0 ≤ X := by nlinarith [pow_nonneg hu 3]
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
  have hpoly := universal_cleared_poly_nonneg hu hX
  nlinarith

lemma two_large_deriv_poly_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 18 * u ^ 4 - 273 * u + 409 := by
  have hcert : 18 * u ^ 4 - 273 * u + 409 =
      (18 * u ^ 2 + (225 / 4) * u + 16875 / 128) * (u - 25 / 16) ^ 2 +
        (849 / 512) * u + 2855237 / 32768 := by
    ring
  rw [hcert]
  positivity

lemma two_large_boundary_poly_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 9 * u ^ 7 - 273 * u ^ 4 + 409 * u ^ 3 - 282 * u + 518 := by
  have hcert : 9 * u ^ 7 - 273 * u ^ 4 + 409 * u ^ 3 - 282 * u + 518 =
      (9 * u ^ 5 + (909 / 25) * u ^ 4 + (275427 / 2500) * u ^ 3 +
        (741459 / 31250) * u ^ 2 + (69143609 / 1250000) * u +
        19790276027 / 156250000) * (u - 101 / 50) ^ 2 +
        (62351737863 / 15625000000) * u + 463144248573 / 390625000000 := by
    ring
  rw [hcert]
  positivity

lemma two_large_cleared_poly_nonneg {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 3 + 1 ≤ X) :
    0 ≤ 9 * u * X ^ 2 + (409 - 291 * u) * X + 109 := by
  let v : ℝ := X - (u ^ 3 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := two_large_boundary_poly_nonneg hu
  have hD := two_large_deriv_poly_nonneg hu
  have hprod : 0 ≤ (18 * u ^ 4 - 273 * u + 409) * v := mul_nonneg hD hv
  have hsq : 0 ≤ 9 * u * v ^ 2 := by positivity
  have hid : 9 * u * X ^ 2 + (409 - 291 * u) * X + 109 =
      (9 * u ^ 7 - 273 * u ^ 4 + 409 * u ^ 3 - 282 * u + 518) +
        (18 * u ^ 4 - 273 * u + 409) * v + 9 * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

/-- The improved negative scalar estimate when two ratios are at least one. -/
lemma normalized_neg_four_two_max_le_nine_hundredth {u X Y : ℝ}
    (hu : 1 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 + 1 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ 9 / 100 := by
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
  have hpoly := two_large_cleared_poly_nonneg (X := X) hu0 hX
  nlinarith

/-! ## Menu-level negative bounds -/

/-- The exponent-four negative part is at most `3 / 28` on every nonempty menu. -/
lemma neg_menuCoeff_four_le_three_twentyEighth_any {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    -menuCoeff t 4 q a ≤ 3 / 28 := by
  classical
  rw [SafeAgents.Rough.Cap3.ExponentFourSharpM8.menuCoeff_four_eq_normalized_erase
    ht hq ha]
  let s : Finset A := t.erase a
  let f : A → ℝ := fun b => q a / q b
  have hf : ∀ b ∈ s, 0 ≤ f b := by
    intro b hb
    exact (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  by_cases hs : s.Nonempty
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s f hs
    let u : ℝ := f m
    let X : ℝ := ∑ b ∈ s, f b ^ 3
    let Y : ℝ := ∑ b ∈ s, f b ^ 4
    have hu : 0 ≤ u := hf m hm
    have hY0 : 0 ≤ Y := by
      dsimp [Y]
      exact sum_nonneg fun b hb => pow_nonneg (hf b hb) 4
    have hX : u ^ 3 ≤ X := by
      dsimp [u, X]
      exact Finset.single_le_sum (fun b _ => pow_nonneg (hf b (by assumption)) 3) hm
    have hY : Y ≤ u * X := by
      calc
        Y = ∑ b ∈ s, f b * f b ^ 3 := by
          dsimp [Y]
          apply sum_congr rfl
          intro b _
          ring
        _ ≤ ∑ b ∈ s, u * f b ^ 3 := by
          apply sum_le_sum
          intro b hb
          exact mul_le_mul_of_nonneg_right (hmax b hb) (pow_nonneg (hf b hb) 3)
        _ = u * X := by dsimp [X]; rw [Finset.mul_sum]
    have h : 3 / (1 + X) - 4 / (1 + Y) ≤ 3 / 28 :=
      normalized_neg_four_max_le_three_twentyEighth hu hY0 hX hY
    dsimp [X, Y, s, f] at h
    linarith
  · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    dsimp [s] at hs0 ⊢
    rw [hs0]
    norm_num

/-- The exponent-four negative part is at most `9 / 100` when two smaller
entries are available. -/
lemma neg_menuCoeff_four_le_nine_hundredth_of_two_smaller {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a b c : A} (ha : a ∈ t) (hb : b ∈ t)
    (hc : c ∈ t) (hba : b ≠ a) (hca : c ≠ a) (hbc : b ≠ c)
    (hbq : q b ≤ q a) (hcq : q c ≤ q a) :
    -menuCoeff t 4 q a ≤ 9 / 100 := by
  classical
  rw [SafeAgents.Rough.Cap3.ExponentFourSharpM8.menuCoeff_four_eq_normalized_erase
    ht hq ha]
  let s : Finset A := t.erase a
  let f : A → ℝ := fun d => q a / q d
  have hf : ∀ d ∈ s, 0 ≤ f d := by
    intro d hd
    exact (div_pos (hq a ha) (hq d (Finset.mem_erase.1 hd).2)).le
  have hb' : b ∈ s := Finset.mem_erase.2 ⟨hba, hb⟩
  have hc' : c ∈ s := Finset.mem_erase.2 ⟨hca, hc⟩
  have hfb : 1 ≤ f b := by
    dsimp [f]
    rw [le_div_iff₀ (hq b hb)]
    simpa using hbq
  have hfc : 1 ≤ f c := by
    dsimp [f]
    rw [le_div_iff₀ (hq c hc)]
    simpa using hcq
  have hs : s.Nonempty := ⟨b, hb'⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s f hs
  let u : ℝ := f m
  let X : ℝ := ∑ d ∈ s, f d ^ 3
  let Y : ℝ := ∑ d ∈ s, f d ^ 4
  have hu : 1 ≤ u := hfb.trans (hmax b hb')
  have hY0 : 0 ≤ Y := by
    dsimp [Y]
    exact sum_nonneg fun d hd => pow_nonneg (hf d hd) 4
  have hY : Y ≤ u * X := by
    calc
      Y = ∑ d ∈ s, f d * f d ^ 3 := by
        dsimp [Y]
        apply sum_congr rfl
        intro d _
        ring
      _ ≤ ∑ d ∈ s, u * f d ^ 3 := by
        apply sum_le_sum
        intro d hd
        exact mul_le_mul_of_nonneg_right (hmax d hd) (pow_nonneg (hf d hd) 3)
      _ = u * X := by dsimp [X]; rw [Finset.mul_sum]
  have hR1 : 1 ≤ ∑ d ∈ s.erase m, f d ^ 3 := by
    have hd : ∃ d ∈ s.erase m, 1 ≤ f d := by
      by_cases hbm : m = b
      · refine ⟨c, ?_, hfc⟩
        apply Finset.mem_erase.2
        constructor
        · rw [hbm]
          exact Ne.symm hbc
        · exact hc'
      · refine ⟨b, ?_, hfb⟩
        exact Finset.mem_erase.2 ⟨Ne.symm hbm, hb'⟩
    obtain ⟨d, hd, hd1⟩ := hd
    have hle : f d ^ 3 ≤ ∑ e ∈ s.erase m, f e ^ 3 :=
      Finset.single_le_sum (s := s.erase m) (f := fun e => f e ^ 3)
        (fun e he => pow_nonneg (hf e (Finset.mem_erase.1 he).2) 3) hd
    have hd1' : (1 : ℝ) ≤ f d ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hd1 3
      norm_num at h
      exact h
    linarith
  have hX : u ^ 3 + 1 ≤ X := by
    have hsum : X = u ^ 3 + ∑ d ∈ s.erase m, f d ^ 3 := by
      dsimp [X, u]
      exact (Finset.add_sum_erase s (fun d => f d ^ 3) hm).symm
    rw [hsum]
    linarith
  have h : 3 / (1 + X) - 4 / (1 + Y) ≤ 9 / 100 :=
    normalized_neg_four_two_max_le_nine_hundredth hu hY0 hX hY
  dsimp [X, Y, s, f] at h
  linarith

/-! ## Positive power-mean estimate -/

lemma sum_cube_fourth_le_card_mul {s : Finset A} {f : A → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    (∑ a ∈ s, f a ^ 3) ^ 4 ≤ (s.card : ℝ) * (∑ a ∈ s, f a ^ 4) ^ 3 := by
  classical
  let X : ℝ := ∑ a ∈ s, f a ^ 3
  let Y : ℝ := ∑ a ∈ s, f a ^ 4
  let Z : ℝ := ∑ a ∈ s, f a ^ 2
  have hY : 0 ≤ Y := by
    dsimp [Y]
    exact sum_nonneg fun a ha => pow_nonneg (hf a ha) 4
  have hZ : 0 ≤ Z := by
    dsimp [Z]
    exact sum_nonneg fun a _ => sq_nonneg (f a)
  have hXY : X ^ 2 ≤ Z * Y := by
    dsimp [X, Y, Z]
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (r := fun a => f a ^ 3) (f := fun a => f a ^ 2) (g := fun a => f a ^ 4)
      (fun a _ => sq_nonneg (f a)) (fun a _ => by positivity)
      (fun a _ => le_of_eq (by ring))
  have hZY : Z ^ 2 ≤ (s.card : ℝ) * Y := by
    dsimp [Z, Y]
    have h := sq_sum_le_card_mul_sum_sq (s := s) (f := fun a => f a ^ 2)
    have hYeq : (∑ a ∈ s, (f a ^ 2) ^ 2) = ∑ a ∈ s, f a ^ 4 := by
      apply sum_congr rfl
      intro a _
      ring
    rw [hYeq] at h
    exact h
  have hsq : (X ^ 2) ^ 2 ≤ (Z * Y) ^ 2 :=
    (sq_le_sq₀ (sq_nonneg X) (mul_nonneg hZ hY)).2 hXY
  have hmul : Z ^ 2 * Y ^ 2 ≤ ((s.card : ℝ) * Y) * Y ^ 2 :=
    mul_le_mul_of_nonneg_right hZY (sq_nonneg Y)
  change X ^ 4 ≤ (s.card : ℝ) * Y ^ 3
  calc
    X ^ 4 = (X ^ 2) ^ 2 := by ring
    _ ≤ (Z * Y) ^ 2 := hsq
    _ = Z ^ 2 * Y ^ 2 := by ring
    _ ≤ ((s.card : ℝ) * Y) * Y ^ 2 := hmul
    _ = (s.card : ℝ) * Y ^ 3 := by ring

set_option maxHeartbeats 800000 in
lemma positive_keyPoly_five_quarters_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 20 * t ^ 7 + 17 * t ^ 4 - 11 * t ^ 3 + 1 / 4 := by
  have hcert : 20 * t ^ 7 + 17 * t ^ 4 - 11 * t ^ 3 + 1 / 4 =
      (20 * t ^ 5 + (421 / 25) * t ^ 4 + (531723 / 50000) * t ^ 3 +
        (287118461 / 12500000) * t ^ 2 + (64554372081 / 10000000000) * t +
        34108626938303 / 25000000000000) * (t - 421 / 1000) ^ 2 +
        (230520454059647 / 50000000000000000) * t +
        204552852828237977 / 25000000000000000000 := by
    ring
  rw [hcert]
  positivity

lemma normalized_four_le_five_quarters {t : ℝ} (ht : 0 ≤ t) :
    4 / (1 + 4 * t ^ 4) - 3 / (1 + 4 * t ^ 3) ≤ 5 / 4 := by
  have h₄ : 0 < 1 + 4 * t ^ 4 := by positivity
  have h₃ : 0 < 1 + 4 * t ^ 3 := by positivity
  have hg : 4 / (1 + 4 * t ^ 4) - 3 / (1 + 4 * t ^ 3) =
      (1 + 16 * t ^ 3 - 12 * t ^ 4) / ((1 + 4 * t ^ 4) * (1 + 4 * t ^ 3)) := by
    field_simp [h₄.ne', h₃.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₄ h₃)]
  nlinarith [positive_keyPoly_five_quarters_nonneg ht]

/-- Power-mean relaxation for four ratios at exponent four. -/
lemma ratio_pos_le_of_power_mean_four {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 4 ≤ 4 * Y ^ 3) :
    4 / (1 + Y) - 3 / (1 + X) ≤ 5 / 4 := by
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
    _ ≤ 5 / 4 := normalized_four_le_five_quarters ht

lemma normalized_pos_sum_le_five_quarters {s : Finset A} (hcard : s.card ≤ 4)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    4 / (1 + ∑ a ∈ s, f a ^ 4) - 3 / (1 + ∑ a ∈ s, f a ^ 3) ≤ 5 / 4 := by
  have hX : 0 ≤ ∑ a ∈ s, f a ^ 3 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 3
  have hY : 0 ≤ ∑ a ∈ s, f a ^ 4 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 4
  have hpow : (∑ a ∈ s, f a ^ 3) ^ 4 ≤ 4 * (∑ a ∈ s, f a ^ 4) ^ 3 := by
    have h := sum_cube_fourth_le_card_mul (s := s) (f := f) hf
    have hcardR : (s.card : ℝ) ≤ 4 := by exact_mod_cast hcard
    have hY3 : 0 ≤ (∑ a ∈ s, f a ^ 4) ^ 3 := by positivity
    exact h.trans (mul_le_mul_of_nonneg_right hcardR hY3)
  exact ratio_pos_le_of_power_mean_four hX hY hpow

/-- Every exponent-four coefficient on at most five actions is at most `5 / 4`. -/
lemma menuCoeff_four_le_five_quarters {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 4 q a ≤ 5 / 4 := by
  classical
  rw [SafeAgents.Rough.Cap3.ExponentFourSharpM8.menuCoeff_four_eq_normalized_erase
    ht hq ha]
  have hcardErase : (t.erase a).card ≤ 4 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  exact normalized_pos_sum_le_five_quarters hcardErase hratio


/-- Sign threshold representation at exponent four. -/
lemma menuCoeff_four_eq_threshold {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 4 q a =
      3 * (q a) ^ (-3 : ℝ) / (∑ b ∈ t, q b ^ (-3 : ℝ)) *
        (4 * (∑ b ∈ t, q b ^ (-3 : ℝ)) /
          (3 * (∑ b ∈ t, q b ^ (-4 : ℝ)) * q a) - 1) := by
  have hZ3pos : 0 < ∑ b ∈ t, q b ^ (-3 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ4pos : 0 < ∑ b ∈ t, q b ^ (-4 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hqa : 0 < q a := hq a ha
  have hpow1 : q a ^ (-1 : ℝ) = (q a)⁻¹ := by
    rw [show (-1 : ℝ) = -((1 : ℕ) : ℝ) by norm_num, Real.rpow_neg hqa.le,
      Real.rpow_natCast]
    norm_num
  have hlink : q a ^ (-4 : ℝ) = q a ^ (-3 : ℝ) * q a ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hqa, show (-3 : ℝ) + (-1 : ℝ) = -4 by norm_num]
  have hcoeff : menuCoeff t 4 q a =
      4 * (q a ^ (-4 : ℝ) / ∑ b ∈ t, q b ^ (-4 : ℝ)) -
        3 * (q a ^ (-3 : ℝ) / ∑ b ∈ t, q b ^ (-3 : ℝ)) := by
    simp only [menuCoeff, menuDenWeight, menuNumWeight]
    norm_num only [show (1 : ℝ) - 4 = -3 by norm_num,
      show (4 : ℝ) - 1 = 3 by norm_num]
  rw [hcoeff, hlink, hpow1]
  field_simp [hZ3pos.ne', hZ4pos.ne', hqa.ne']

lemma menuCoeff_four_neg_iff {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    menuCoeff t 4 q a < 0 ↔
      4 * (∑ b ∈ t, q b ^ (-3 : ℝ)) <
        3 * q a * (∑ b ∈ t, q b ^ (-4 : ℝ)) := by
  have hZ3pos : 0 < ∑ b ∈ t, q b ^ (-3 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ4pos : 0 < ∑ b ∈ t, q b ^ (-4 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hqa : 0 < q a := hq a ha
  have hfac : 0 < 3 * (q a) ^ (-3 : ℝ) / (∑ b ∈ t, q b ^ (-3 : ℝ)) :=
    div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hqa _)) hZ3pos
  rw [menuCoeff_four_eq_threshold ht hq ha]
  have hden : 0 < 3 * (∑ b ∈ t, q b ^ (-4 : ℝ)) * q a :=
    mul_pos (mul_pos (by norm_num) hZ4pos) hqa
  have hiff : 4 * (∑ b ∈ t, q b ^ (-3 : ℝ)) /
      (3 * (∑ b ∈ t, q b ^ (-4 : ℝ)) * q a) - 1 < 0 ↔
      4 * (∑ b ∈ t, q b ^ (-3 : ℝ)) <
        3 * q a * (∑ b ∈ t, q b ^ (-4 : ℝ)) := by
    rw [sub_lt_zero, div_lt_iff₀ hden]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    have h' : 4 * (∑ b ∈ t, q b ^ (-3 : ℝ)) /
        (3 * (∑ b ∈ t, q b ^ (-4 : ℝ)) * q a) - 1 < 0 := by
      by_contra hge
      have hnonneg : 0 ≤ 3 * (q a) ^ (-3 : ℝ) /
          (∑ b ∈ t, q b ^ (-3 : ℝ)) *
            (4 * (∑ b ∈ t, q b ^ (-3 : ℝ)) /
              (3 * (∑ b ∈ t, q b ^ (-4 : ℝ)) * q a) - 1) :=
        mul_nonneg hfac.le (le_of_not_gt hge)
      linarith
    exact hiff.1 h'
  · intro h
    exact mul_neg_of_pos_of_neg hfac (hiff.2 h)

lemma le_of_menuCoeff_four_neg_of_nonneg {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a b : A} (ha : a ∈ t) (hb : b ∈ t)
    (ha_neg : menuCoeff t 4 q a < 0) (hb_nonneg : 0 ≤ menuCoeff t 4 q b) :
    q b ≤ q a := by
  have hZ4pos : 0 < ∑ d ∈ t, q d ^ (-4 : ℝ) :=
    sum_pos (fun d hd => Real.rpow_pos_of_pos (hq d hd) _) ht
  have h1 := (menuCoeff_four_neg_iff ht hq ha).1 ha_neg
  have h2 : ¬ (4 * (∑ d ∈ t, q d ^ (-3 : ℝ)) <
      3 * q b * (∑ d ∈ t, q d ^ (-4 : ℝ))) := by
    intro h
    exact (not_lt_of_ge hb_nonneg) ((menuCoeff_four_neg_iff ht hq hb).2 h)
  have h2' : 3 * q b * (∑ d ∈ t, q d ^ (-4 : ℝ)) ≤
      4 * (∑ d ∈ t, q d ^ (-3 : ℝ)) := le_of_not_gt h2
  nlinarith [h1, h2', hZ4pos]

lemma sum_abs_menuCoeff_four_le_seventySeven_fiftieths {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ 77 / 50 := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 4 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ 77 / 50
  have hsum : (∑ a ∈ t, f a) = 1 := by
    dsimp [f]; exact sum_menuCoeff ht hq
  have hpoint (b : A) : |f b| = f b + 2 * (if f b < 0 then -f b else 0) := by
    split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (le_of_not_gt h)]; ring
  have habs : (∑ b ∈ t, |f b|) = 1 + 2 * ∑ b ∈ n, -f b := by
    calc
      (∑ b ∈ t, |f b|) = ∑ b ∈ t, (f b + 2 * (if f b < 0 then -f b else 0)) := by
        apply sum_congr rfl; intro b hb; exact hpoint b
      _ = (∑ b ∈ t, f b) + 2 * ∑ b ∈ t, (if f b < 0 then -f b else 0) := by
        rw [sum_add_distrib, Finset.mul_sum]
      _ = 1 + 2 * ∑ b ∈ n, -f b := by
        rw [hsum, Finset.sum_filter]
  have hcards : n.card + p.card = t.card := by
    dsimp [n, p]; exact Finset.card_filter_add_card_filter_not (s := t) (fun a => f a < 0)
  have hex : ∃ a ∈ t, 0 ≤ f a := by
    by_contra! h
    have hlt : (∑ a ∈ t, f a) < ∑ _a ∈ t, (0 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ht (fun a ha => by simpa using h a ha)
    simp only [sum_const_zero] at hlt
    linarith
  obtain ⟨a₀, ha₀, ha₀0⟩ := hex
  have hpnonempty : p.Nonempty := ⟨a₀, Finset.mem_filter.2 ⟨ha₀, not_lt_of_ge ha₀0⟩⟩
  have hp_pos : 0 < p.card := Finset.card_pos.2 hpnonempty
  by_cases hn2 : n.card ≤ 2
  · have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * (3 / 28) := by
      calc
        (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, (3 / 28 : ℝ) := by
          apply sum_le_sum
          intro b hb
          have hb' := Finset.mem_filter.1 hb
          dsimp [f]
          exact neg_menuCoeff_four_le_three_twentyEighth_any ht hq hb'.1
        _ = (n.card : ℝ) * (3 / 28) := by simp [nsmul_eq_mul]
    have hncardR : (n.card : ℝ) ≤ 2 := by exact_mod_cast hn2
    have hmul : (n.card : ℝ) * (3 / 28) ≤ 2 * (3 / 28) :=
      mul_le_mul_of_nonneg_right hncardR (by norm_num : (0:ℝ) ≤ 3/28)
    rw [habs]
    have hcap : 1 + 2 * (2 * (3 / 28 : ℝ)) = 10 / 7 := by norm_num
    have hle : (10 / 7 : ℝ) ≤ 77 / 50 := by norm_num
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
            simpa only [n, p] using (Finset.sum_filter_add_sum_filter_not t (fun a => f a < 0) f)
          _ = 1 := hsum
      rw [hsum_p] at hsum_split
      have hneg_sum : (∑ b ∈ n, -f b) = f a - 1 := by
        rw [Finset.sum_neg_distrib]; linarith
      rw [habs, hneg_sum]
      have hfa : f a ≤ 5 / 4 := by
        dsimp [f]; exact menuCoeff_four_le_five_quarters ht hcard hq hat
      linarith
    · have hpcR : p.card = 2 := by omega
      have hncardR : n.card = 3 := by omega
      obtain ⟨b, hbp, c, hcp, hbc⟩ := Finset.one_lt_card.1 hp2
      have hb_t : b ∈ t := (Finset.mem_filter.1 hbp).1
      have hc_t : c ∈ t := (Finset.mem_filter.1 hcp).1
      have hb_nonneg : 0 ≤ f b := le_of_not_gt (Finset.mem_filter.1 hbp).2
      have hc_nonneg : 0 ≤ f c := le_of_not_gt (Finset.mem_filter.1 hcp).2
      have hneg_sum : (∑ x ∈ n, -f x) ≤ (n.card : ℝ) * (9 / 100) := by
        calc
          (∑ x ∈ n, -f x) ≤ ∑ _x ∈ n, (9 / 100 : ℝ) := by
            apply sum_le_sum
            intro x hx
            have hx' := Finset.mem_filter.1 hx
            have hx_t : x ∈ t := hx'.1
            have hx_neg : f x < 0 := hx'.2
            have hbx : b ≠ x := by
              intro h; subst b; exact (not_lt_of_ge hb_nonneg) hx_neg
            have hcx : c ≠ x := by
              intro h; subst c; exact (not_lt_of_ge hc_nonneg) hx_neg
            have hbq : q b ≤ q x :=
              le_of_menuCoeff_four_neg_of_nonneg ht hq hx_t hb_t hx_neg hb_nonneg
            have hcq : q c ≤ q x :=
              le_of_menuCoeff_four_neg_of_nonneg ht hq hx_t hc_t hx_neg hc_nonneg
            dsimp [f]
            exact neg_menuCoeff_four_le_nine_hundredth_of_two_smaller ht hq hx_t hb_t hc_t
              hbx hcx hbc hbq hcq
          _ = (n.card : ℝ) * (9 / 100) := by simp [nsmul_eq_mul]
      have hncardR' : (n.card : ℝ) = 3 := by exact_mod_cast hncardR
      have hmul : (n.card : ℝ) * (9 / 100) = 27 / 100 := by rw [hncardR']; norm_num
      rw [habs]
      have hcap : 1 + 2 * (27 / 100 : ℝ) = 77 / 50 := by norm_num
      linarith

lemma menuMeanBound_fin_five_four_seventySeven_fiftieths :
    MenuMeanBound (Fin 5) 5 4 (77 / 50) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_seventySeven_fiftieths ht hcard hq

lemma universalMenuBound_five_four_seventySeven_fiftieths :
    UniversalMenuBound 5 4 (77 / 50) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_seventySeven_fiftieths ht hcard hq

lemma sharpMenuConstant_five_four_le_seventySeven_fiftieths :
    sharpMenuConstant 5 4 ≤ 77 / 50 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_four_seventySeven_fiftieths


/-- The improved cap and the audited symmetric witness give an exact bracket. -/
theorem sharpMenuConstant_five_four_bracket_nineHundredth :
    SafeAgents.Rough.Cap4.FiveFourSymmetricMax.fiveSymFourWitnessValue ≤
      sharpMenuConstant 5 4 ∧ sharpMenuConstant 5 4 ≤ (77 / 50 : ℝ) :=
  ⟨SafeAgents.Rough.Cap4.FiveFourSymmetricMax.fiveSymFourWitnessValue_le_sharpMenuConstant
      (by norm_num), sharpMenuConstant_five_four_le_seventySeven_fiftieths⟩

lemma sharpMenuConstant_five_four_bracket_nineHundredth_width :
    0 < (77 / 50 : ℝ) -
      SafeAgents.Rough.Cap4.FiveFourSymmetricMax.fiveSymFourWitnessValue ∧
    (77 / 50 : ℝ) -
      SafeAgents.Rough.Cap4.FiveFourSymmetricMax.fiveSymFourWitnessValue < 1 / 10 := by
  constructor <;> norm_num [
    SafeAgents.Rough.Cap4.FiveFourSymmetricMax.fiveSymFourWitnessValue]

end SafeAgents.Rough.Cap4.FiveFourMaxRatioM9
