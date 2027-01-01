import Trial.Rules.RoughCapFourFiveTwoMerged
import Trial.Rules.RoughCapFourSixTwoWitness

/-!
# Six-entry exponent-two cap by the normalized merge
-/

namespace SafeAgents.Rough.Cap4.SixTwoMerged

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveTwoTight

/-- Exact cubic certificate for the six-entry positive scalar envelope at
`1241033200587 / 1000000000000`. -/
lemma positive_cubic_six_nonneg {X : ℝ} (hX : 0 ≤ X) :
    0 ≤ 1241033200587 * X ^ 3 + 2241033200587 * X ^ 2 -
      3794833997065 * X + 1205166002935 := by
  have hcert : 1241033200587 * X ^ 3 + 2241033200587 * X ^ 2 -
      3794833997065 * X + 1205166002935 =
      (1241033200587 * X + 1832225472637963119911093 / 500000000000) *
          (X - 573480928639 / 1000000000000) ^ 2 +
        (80885111688474272477281 / 1000000000000000000000000) * X +
        2484408743637245639897627491030083147 /
          500000000000000000000000000000000000 := by
    ring
  rw [hcert]
  have hQ : 0 ≤ 1241033200587 * X +
      1832225472637963119911093 / 500000000000 := by positivity
  have hprod : 0 ≤ (1241033200587 * X +
      1832225472637963119911093 / 500000000000) *
      (X - 573480928639 / 1000000000000) ^ 2 := mul_nonneg hQ (sq_nonneg _)
  have hlin : 0 ≤
      (80885111688474272477281 / 1000000000000000000000000 : ℝ) * X :=
    mul_nonneg (by norm_num) hX
  have hc : 0 ≤
      (2484408743637245639897627491030083147 /
        500000000000000000000000000000000000 : ℝ) := by norm_num
  linarith

/-- Scalar positive bound for five negative terms and one merged positive
coefficient. -/
lemma normalized_six_le_1241033200587_1000000000000 {X : ℝ} (hX : 0 ≤ X) :
    10 / (5 + X ^ 2) - 1 / (1 + X) ≤ 1241033200587 / 1000000000000 := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 5 + X ^ 2 := by positivity
  have hden : 0 < (5 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 10 / (5 + X ^ 2) - 1 / (1 + X) =
      (5 + 10 * X - X ^ 2) / ((5 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  nlinarith [positive_cubic_six_nonneg hX]

/-- Cauchy reduction for the six-entry scalar envelope. -/
lemma normalized_six_le_1241033200587_1000000000000_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 5 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ 1241033200587 / 1000000000000 := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 5 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 10 / (5 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_six_le_1241033200587_1000000000000 hX)

variable {A : Type} [DecidableEq A]

/-- Merge all nonnegative coefficients of a normalized exponent-two probability
vector.  The merged coefficient is bounded by the same scalar envelope. -/
lemma sum_abs_normalized_two_le_of_scalar_six {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 6) {p : A → ℝ} (hp : ∀ a ∈ t, 0 < p a)
    (hpsum : ∑ a ∈ t, p a = 1) {c : ℝ}
    (hscalar : ∀ {X Y : ℝ}, 0 ≤ X → X ^ 2 ≤ 5 * Y →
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
  have hNcard : N.card ≤ 5 := by
    have hPcard : 0 < P.card := Finset.card_pos.2 hPnonempty
    omega
  have hR5 : R ^ 2 ≤ 5 * C := by
    have hcheb : R ^ 2 ≤ (N.card : ℝ) * C := by
      dsimp [R, C]
      exact sq_sum_le_card_mul_sum_sq
    have hcardR : (N.card : ℝ) ≤ 5 := by exact_mod_cast hNcard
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
  have hXY : X ^ 2 ≤ 5 * Y := by
    have hid : 5 * Y - X ^ 2 = (5 * C - R ^ 2) / B ^ 2 := by
      dsimp [X, Y]
      field_simp [hB.ne']
    have hn : 0 ≤ 5 * C - R ^ 2 := by linarith
    have hh : 0 ≤ 5 * Y - X ^ 2 := by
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



/-- Six-entry exponent-two absolute-coefficient cap `741033200587 / 500000000000`. -/
lemma sum_abs_menuCoeff_two_le_sixCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 6) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤
      741033200587 / 500000000000 := by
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
  have hbound := sum_abs_normalized_two_le_of_scalar_six (t := t) ht hcard hp hpsum
    (c := 1241033200587 / 1000000000000)
    (fun hX hXY => normalized_six_le_1241033200587_1000000000000_of_sq_sum_le hX hXY)
  have hsumEq : (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) =
      ∑ a ∈ t, |2 * ((p a) ^ 2 / (∑ b ∈ t, (p b) ^ 2)) - p a| := by
    apply sum_congr rfl
    intro a ha
    rw [SafeAgents.Rough.Cap4.FiveTwoMergedPositive.M10.menuCoeff_two_eq_normalized_p ht hq ha]
    dsimp [p, Z1]
    ring
  rw [hsumEq]
  have hcap : 2 * (1241033200587 / 1000000000000 : ℝ) - 1 =
      741033200587 / 500000000000 := by norm_num
  linarith

/-- Six-entry exponent-two cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_six_two_sixCap :
    SafeAgents.Rough.MenuMeanBound (Fin 6) 6 2 (741033200587 / 500000000000) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_sixCap ht hcard hq

/-- Six-entry exponent-two cap uniformly over all action types. -/
lemma universalMenuBound_six_two_sixCap :
    SafeAgents.Rough.Cap3.SharpBudget.UniversalMenuBound 6 2 (741033200587 / 500000000000) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_sixCap ht hcard hq

/-- Sharp budget-six exponent-two constant cap. -/
lemma sharpMenuConstant_six_two_le_sixCap :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 6 2 ≤
      741033200587 / 500000000000 :=
  SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_six_two_sixCap

/-- Exact six-entry exponent-two bracket against the sharp symmetric witness. -/
lemma sharpMenuConstant_six_two_bracket :
    SafeAgents.Rough.Cap4.SixTwoWitness.M7.sharpWitnessValue ≤
        SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 6 2 ∧
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 6 2 ≤
        741033200587 / 500000000000 :=
  ⟨SafeAgents.Rough.Cap4.SixTwoWitness.M7.sharpWitnessValue_le_sharpMenuConstant
      (by norm_num), sharpMenuConstant_six_two_le_sixCap⟩

/-- Exact bracket width against the sharp symmetric witness. -/
lemma six_two_bracket_width :
    (741033200587 / 500000000000 : ℝ) -
        SafeAgents.Rough.Cap4.SixTwoWitness.M7.sharpWitnessValue =
      5040122173583925342156073 / 4213276471571561598636589500000000000 := by
  norm_num [SafeAgents.Rough.Cap4.SixTwoWitness.M7.sharpWitnessValue]

/-- The six-entry cap lies strictly below the five-entry cap `7157/5000`. -/
lemma fiveCap_lt_sixCap : (7157 / 5000 : ℝ) < 741033200587 / 500000000000 := by
  norm_num

/-- **Unconditional five-versus-six separation at exponent two with near-exact
six-entry upper endpoint.** -/
theorem sharpMenuConstant_five_two_lt_six_with_sixCap :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 2 <
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 6 2 := by
  have h1 := SafeAgents.Rough.Cap4.FiveTwoMergedPositive.M10.sharpMenuConstant_five_two_le_7157_5000
  have h2 : (7157 / 5000 : ℝ) < SafeAgents.Rough.Cap4.SixTwoWitness.M7.sharpWitnessValue := by
    norm_num [SafeAgents.Rough.Cap4.SixTwoWitness.M7.sharpWitnessValue]
  have h3 := SafeAgents.Rough.Cap4.SixTwoWitness.M7.sharpWitnessValue_le_sharpMenuConstant
    (K := 6) (by norm_num)
  exact (h1.trans_lt h2).trans_le h3

end SafeAgents.Rough.Cap4.SixTwoMerged
