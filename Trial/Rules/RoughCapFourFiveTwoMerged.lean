import Trial.Rules.RoughCapFourFiveTwoBelow17939
import Trial.Rules.RoughCapFourSixTwoWitness

/-!
# Five-entry exponent-two cap by merging the nonnegative coefficients
-/

namespace SafeAgents.Rough.Cap4.FiveTwoMergedPositive.M10

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveTwoTight

/-- A square-plus-nonnegative-linear certificate for the positive scalar
envelope at `12157 / 10000`. -/
lemma normalized_five_le_12157_10000 {X : ℝ} (hX : 0 ≤ X) :
    8 / (4 + X ^ 2) - 1 / (1 + X) ≤ 12157 / 10000 := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 4 + X ^ 2 := by positivity
  have hden : 0 < (4 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 8 / (4 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 8 * X + 4) / ((4 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hcert :
      (12157 / 10000 : ℝ) * X ^ 3 + (12157 / 10000 + 1) * X ^ 2 +
          (4 * (12157 / 10000) - 8) * X + (4 * (12157 / 10000) - 4) =
        ((12157 / 10000 : ℝ) * X + 1717170997 / 500000000) *
            (X - 50121 / 100000) ^ 2 +
          (5532471911 / 100000000000000 : ℝ) * X +
          269597335732923 / 5000000000000000000 := by
    ring
  have hfac : 0 ≤ (12157 / 10000 : ℝ) * X + 1717170997 / 500000000 := by
    positivity
  have hprod : 0 ≤ ((12157 / 10000 : ℝ) * X + 1717170997 / 500000000) *
      (X - 50121 / 100000) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ (5532471911 / 100000000000000 : ℝ) * X :=
    mul_nonneg (by norm_num) hX
  have hconst : (0 : ℝ) ≤ 269597335732923 / 5000000000000000000 := by norm_num
  have hP : 0 ≤ (12157 / 10000 : ℝ) * X ^ 3 + (12157 / 10000 + 1) * X ^ 2 +
      (4 * (12157 / 10000) - 8) * X + (4 * (12157 / 10000) - 4) := by
    rw [hcert]
    linarith
  nlinarith

/-- Cauchy reduction for the positive scalar envelope at `12157 / 10000`. -/
lemma normalized_five_le_12157_10000_of_sq_sum_le {X Y : ℝ} (hX : 0 ≤ X)
    (hXY : X ^ 2 ≤ 4 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ 12157 / 10000 := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 4 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 8 / (4 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_five_le_12157_10000 hX)

variable {A : Type} [DecidableEq A]

/-- Merge all nonnegative coefficients of a normalized exponent-two probability
vector.  The merged coefficient is bounded by the same scalar envelope. -/
lemma sum_abs_normalized_two_le_of_scalar {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {p : A → ℝ} (hp : ∀ a ∈ t, 0 < p a)
    (hpsum : ∑ a ∈ t, p a = 1) {c : ℝ}
    (hscalar : ∀ {X Y : ℝ}, 0 ≤ X → X ^ 2 ≤ 4 * Y →
      2 / (1 + Y) - 1 / (1 + X) ≤ c) :
    (∑ a ∈ t, |2 * ((p a) ^ 2 / (∑ b ∈ t, (p b) ^ 2)) - p a|) ≤ 2 * c - 1 := by
  classical
  let H : ℝ := ∑ a ∈ t, (p a) ^ 2
  let f : A → ℝ := fun a => 2 * ((p a) ^ 2 / H) - p a
  have hH : 0 < H := by
    dsimp [H]
    exact sum_pos (fun a ha => sq_pos_of_pos (hp a ha)) ht
  have hfsum : (∑ a ∈ t, f a) = 1 := by
    dsimp [f]
    rw [sum_sub_distrib]
    simp only [← mul_sum, ← sum_div]
    rw [hpsum]
    have hHsum : (∑ i ∈ t, p i ^ 2) = H := rfl
    rw [hHsum]
    field_simp [hH.ne']
    norm_num
  let P : Finset A := t.filter fun a => 0 ≤ f a
  let N : Finset A := t.filter fun a => ¬0 ≤ f a
  have hex : ∃ a ∈ t, 0 ≤ f a := by
    by_contra! h
    have hlt : (∑ a ∈ t, f a) < ∑ _a ∈ t, (0 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ht (fun a ha => by simpa using h a ha)
    simp only [sum_const_zero] at hlt
    linarith
  obtain ⟨a₀, ha₀, ha₀0⟩ := hex
  have hPnonempty : P.Nonempty := ⟨a₀, Finset.mem_filter.2 ⟨ha₀, ha₀0⟩⟩
  let B : ℝ := ∑ a ∈ P, p a
  let A0 : ℝ := ∑ a ∈ P, (p a) ^ 2
  let C : ℝ := ∑ a ∈ N, (p a) ^ 2
  let R : ℝ := ∑ a ∈ N, p a
  have hA0 : 0 ≤ A0 := by
    dsimp [A0]
    exact sum_nonneg fun a _ => sq_nonneg _
  have hC : 0 ≤ C := by
    dsimp [C]
    exact sum_nonneg fun a _ => sq_nonneg _
  have hR : 0 ≤ R := by
    dsimp [R]
    exact sum_nonneg fun a ha => (hp a (Finset.mem_filter.1 ha).1).le
  have hB : 0 < B := by
    dsimp [B]
    exact sum_pos (fun a ha => hp a (Finset.mem_filter.1 ha).1) hPnonempty
  have hBA : A0 ≤ B ^ 2 := by
    dsimp [A0, B]
    exact sum_sq_le_sq_sum_of_nonneg
      (fun a ha => (hp a (Finset.mem_filter.1 ha).1).le)
  have hHC : A0 + C = H := by
    simpa only [A0, C, H, P, N] using
      (Finset.sum_filter_add_sum_filter_not t (fun a => 0 ≤ f a) (fun a => (p a) ^ 2))
  have hBR : B + R = 1 := by
    calc
      B + R = ∑ a ∈ t, p a := by
        simpa only [B, R, P, N] using
          (Finset.sum_filter_add_sum_filter_not t (fun a => 0 ≤ f a) p)
      _ = 1 := hpsum
  have hcards : P.card + N.card = t.card := by
    simpa only [P, N] using
      (Finset.card_filter_add_card_filter_not (s := t) (fun a => 0 ≤ f a))
  have hNcard : N.card ≤ 4 := by
    have hPcard : 0 < P.card := Finset.card_pos.2 hPnonempty
    omega
  have hR4 : R ^ 2 ≤ 4 * C := by
    have hcheb : R ^ 2 ≤ (N.card : ℝ) * C := by
      dsimp [R, C]
      exact sq_sum_le_card_mul_sum_sq
    have hcardR : (N.card : ℝ) ≤ 4 := by exact_mod_cast hNcard
    exact hcheb.trans (mul_le_mul_of_nonneg_right hcardR hC)
  have hM : 0 < B ^ 2 + C := by positivity
  have hmerge : 2 * A0 / H - B ≤ 2 * B ^ 2 / (B ^ 2 + C) - B := by
    have hfrac : A0 / H ≤ B ^ 2 / (B ^ 2 + C) := by
      apply (div_le_div_iff₀ hH hM).2
      rw [← hHC]
      nlinarith [mul_nonneg hC (sub_nonneg.2 hBA)]
    have h2 : 2 * (A0 / H) ≤ 2 * (B ^ 2 / (B ^ 2 + C)) :=
      mul_le_mul_of_nonneg_left hfrac (by norm_num)
    have hl : 2 * A0 / H = 2 * (A0 / H) := by ring
    have hr : 2 * B ^ 2 / (B ^ 2 + C) = 2 * (B ^ 2 / (B ^ 2 + C)) := by ring
    linarith
  have hF : (∑ a ∈ P, f a) = 2 * A0 / H - B := by
    dsimp [f]
    rw [sum_sub_distrib]
    simp only [← mul_sum, ← sum_div]
    ring
  let X : ℝ := R / B
  let Y : ℝ := C / B ^ 2
  have hX : 0 ≤ X := div_nonneg hR hB.le
  have hY : 0 ≤ Y := div_nonneg hC (sq_nonneg _)
  have hB2 : 0 < B ^ 2 := sq_pos_of_pos hB
  have hXY : X ^ 2 ≤ 4 * Y := by
    have hid : 4 * Y - X ^ 2 = (4 * C - R ^ 2) / B ^ 2 := by
      dsimp [X, Y]
      field_simp [hB.ne']
    have hn : 0 ≤ 4 * C - R ^ 2 := by linarith
    have hh : 0 ≤ 4 * Y - X ^ 2 := by
      rw [hid]
      exact div_nonneg hn hB2.le
    linarith
  have hXden : 0 < 1 + X := by linarith
  have hYden : 0 < 1 + Y := by linarith
  have hFm : 2 * B ^ 2 / (B ^ 2 + C) - B = 2 / (1 + Y) - 1 / (1 + X) := by
    dsimp [X, Y] at hXden hYden ⊢
    field_simp [hB.ne', hM.ne', hXden.ne', hYden.ne']
    nlinarith [hBR]
  have hFc : (∑ a ∈ P, f a) ≤ c := by
    rw [hF]
    apply hmerge.trans
    rw [hFm]
    exact hscalar hX hXY
  have hsum_split : (∑ a ∈ P, f a) + (∑ a ∈ N, f a) = 1 := by
    calc
      (∑ a ∈ P, f a) + (∑ a ∈ N, f a) = ∑ a ∈ t, f a := by
        simpa only [P, N] using
          (Finset.sum_filter_add_sum_filter_not t (fun a => 0 ≤ f a) f)
      _ = 1 := hfsum
  have hPabs : (∑ a ∈ P, |f a|) = ∑ a ∈ P, f a := by
    apply sum_congr rfl
    intro a ha
    exact abs_of_nonneg (Finset.mem_filter.1 ha).2
  have hNabs : (∑ a ∈ N, |f a|) = ∑ a ∈ N, -f a := by
    apply sum_congr rfl
    intro a ha
    have hna : f a < 0 := lt_of_not_ge (Finset.mem_filter.1 ha).2
    exact abs_of_neg hna
  have hsplit := Finset.sum_filter_add_sum_filter_not t (fun a => 0 ≤ f a)
    (fun a => |f a|)
  change (∑ a ∈ t, |f a|) ≤ 2 * c - 1
  rw [← hsplit]
  change (∑ a ∈ P, |f a|) + (∑ a ∈ N, |f a|) ≤ 2 * c - 1
  rw [hPabs, hNabs, sum_neg_distrib]
  linarith


/-- The exponent-two coefficient as a normalized quadratic-minus-linear form
in the reciprocal softmax weights `p a = q a ^ (-1) / Z₁`. -/
lemma menuCoeff_two_eq_normalized_p {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ b ∈ t, 0 < q b) {a : A} (ha : a ∈ t) :
    let Z1 : ℝ := ∑ b ∈ t, q b ^ (-1 : ℝ)
    SafeAgents.Rough.menuCoeff t 2 q a =
      2 * ((q a ^ (-1 : ℝ) / Z1) ^ 2) /
          (∑ b ∈ t, (q b ^ (-1 : ℝ) / Z1) ^ 2) -
        q a ^ (-1 : ℝ) / Z1 := by
  intro Z1
  have hZ1 : 0 < Z1 := by
    dsimp [Z1]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hZ2 : 0 < ∑ b ∈ t, q b ^ (-2 : ℝ) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hpow1 (b : A) (hb : b ∈ t) : q b ^ (-1 : ℝ) = (q b)⁻¹ := by
    rw [show (-1 : ℝ) = -((1 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
    norm_num
  have hpow2 (b : A) (hb : b ∈ t) : q b ^ (-2 : ℝ) = ((q b) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hq b hb).le,
      Real.rpow_natCast]
  have hterm (b : A) (hb : b ∈ t) :
      (q b ^ (-1 : ℝ) / Z1) ^ 2 = q b ^ (-2 : ℝ) / Z1 ^ 2 := by
    rw [div_pow, hpow1 b hb, hpow2 b hb]
    field_simp [(hq b hb).ne', hZ1.ne']
  have hsumP : (∑ b ∈ t, (q b ^ (-1 : ℝ) / Z1) ^ 2) =
      (∑ b ∈ t, q b ^ (-2 : ℝ)) / Z1 ^ 2 := by
    calc
      (∑ b ∈ t, (q b ^ (-1 : ℝ) / Z1) ^ 2) =
          ∑ b ∈ t, q b ^ (-2 : ℝ) / Z1 ^ 2 := by
        apply sum_congr rfl
        intro b hb
        exact hterm b hb
      _ = (∑ b ∈ t, q b ^ (-2 : ℝ)) / Z1 ^ 2 := by rw [Finset.sum_div]
  have hcoeff : SafeAgents.Rough.menuCoeff t 2 q a =
      2 * (q a ^ (-2 : ℝ) / ∑ b ∈ t, q b ^ (-2 : ℝ)) -
        q a ^ (-1 : ℝ) / Z1 := by
    simp only [SafeAgents.Rough.menuCoeff, SafeAgents.Rough.menuDenWeight,
      SafeAgents.Rough.menuNumWeight]
    norm_num only [show (1 : ℝ) - 2 = -1 by norm_num,
      show (2 : ℝ) - 1 = 1 by norm_num]
    dsimp [Z1]
    ring
  rw [hcoeff, hsumP]
  rw [div_pow, hpow1 a ha, hpow2 a ha]
  field_simp [(hq a ha).ne', hZ1.ne', hZ2.ne']

/-- Five-entry exponent-two absolute-coefficient cap `7157 / 5000`. -/
lemma sum_abs_menuCoeff_two_le_7157_5000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ 7157 / 5000 := by
  classical
  let Z1 : ℝ := ∑ b ∈ t, q b ^ (-1 : ℝ)
  let p : A → ℝ := fun a => q a ^ (-1 : ℝ) / Z1
  have hZ1 : 0 < Z1 := by
    dsimp [Z1]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hp : ∀ a ∈ t, 0 < p a := by
    intro a ha
    dsimp [p]
    exact div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ1
  have hpsum : (∑ a ∈ t, p a) = 1 := by
    dsimp [p, Z1]
    rw [← Finset.sum_div]
    exact div_self hZ1.ne'
  have hbound := sum_abs_normalized_two_le_of_scalar (t := t) ht hcard hp hpsum (c := 12157 / 10000)
    (fun hX hXY => normalized_five_le_12157_10000_of_sq_sum_le hX hXY)
  have hsumEq : (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) =
      ∑ a ∈ t, |2 * ((p a) ^ 2 / (∑ b ∈ t, (p b) ^ 2)) - p a| := by
    apply sum_congr rfl
    intro a ha
    rw [menuCoeff_two_eq_normalized_p ht hq ha]
    dsimp [p, Z1]
    ring
  rw [hsumEq]
  have hcap : 2 * (12157 / 10000 : ℝ) - 1 = 7157 / 5000 := by norm_num
  linarith


/-- The new five-entry exponent-two cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_five_two_7157_5000 :
    SafeAgents.Rough.MenuMeanBound (Fin 5) 5 2 (7157 / 5000) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_7157_5000 ht hcard hq

/-- The new cap uniformly over all action types. -/
lemma universalMenuBound_five_two_7157_5000 :
    SafeAgents.Rough.Cap3.SharpBudget.UniversalMenuBound 5 2 (7157 / 5000) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_7157_5000 ht hcard hq

/-- The sharp budget-five exponent-two constant is at most `7157 / 5000`. -/
lemma sharpMenuConstant_five_two_le_7157_5000 :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 2 ≤ 7157 / 5000 :=
  SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_five_two_7157_5000

/-- Strictly below the previous `17939 / 12500` cap. -/
lemma sharpMenuConstant_five_two_lt_17939_12500 :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 2 < 17939 / 12500 :=
  sharpMenuConstant_five_two_le_7157_5000.trans_lt (by norm_num)

/-- Exact bracket against the optimized symmetric five-entry witness. -/
lemma sharpMenuConstant_five_two_bracket_7157_5000 :
    (145071799 / 101351399 : ℝ) ≤
        SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 2 ∧
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 2 ≤ 7157 / 5000 :=
  ⟨SafeAgents.Rough.Cap4.FiveTwoSeparationM7.witnessValue_le_sharpMenuConstant
      (by norm_num), sharpMenuConstant_five_two_le_7157_5000⟩

/-- Exact bracket width. -/
lemma five_two_bracket_width_7157_5000 :
    (7157 / 5000 : ℝ) - 145071799 / 101351399 =
      12967643 / 506756995000 := by
  norm_num

/-- The new cap lies below the six-entry sharp witness. -/
lemma fiveCap_lt_sharpSixWitness :
    (7157 / 5000 : ℝ) <
      SafeAgents.Rough.Cap4.SixTwoWitness.M7.sharpWitnessValue := by
  norm_num [SafeAgents.Rough.Cap4.SixTwoWitness.M7.sharpWitnessValue]

/-- **Improved unconditional five-versus-`K` separation at exponent two for
every `K ≥ 6`.** -/
theorem sharpMenuConstant_five_two_lt_of_six_le {K : ℕ} (hK : 6 ≤ K) :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 2 <
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 2 := by
  calc
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 2 ≤ (7157 / 5000 : ℝ) :=
      sharpMenuConstant_five_two_le_7157_5000
    _ < SafeAgents.Rough.Cap4.SixTwoWitness.M7.sharpWitnessValue :=
      fiveCap_lt_sharpSixWitness
    _ ≤ SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 2 :=
      SafeAgents.Rough.Cap4.SixTwoWitness.M7.sharpWitnessValue_le_sharpMenuConstant hK

/-- Exact improved separation gap certificate. -/
lemma separation_gap_7157_5000_certificate :
    SafeAgents.Rough.Cap4.SixTwoWitness.M7.sharpWitnessValue - 7157 / 5000 =
        2134715559605798240325902897 / 42132764715715615986365895000 ∧
      (0 : ℝ) < 2134715559605798240325902897 / 42132764715715615986365895000 := by
  constructor
  · norm_num [SafeAgents.Rough.Cap4.SixTwoWitness.M7.sharpWitnessValue]
  · norm_num

/-- The explicit gap lower-bounds the actual difference of sharp constants. -/
theorem separation_gap_7157_5000_le_sharpConstant_sub_of_six_le {K : ℕ}
    (hK : 6 ≤ K) :
    (2134715559605798240325902897 / 42132764715715615986365895000 : ℝ) ≤
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 2 -
        SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 2 := by
  have h5 := sharpMenuConstant_five_two_le_7157_5000
  have h6 := SafeAgents.Rough.Cap4.SixTwoWitness.M7.sharpWitnessValue_le_sharpMenuConstant hK
  rw [← separation_gap_7157_5000_certificate.1]
  linarith

end SafeAgents.Rough.Cap4.FiveTwoMergedPositive.M10
