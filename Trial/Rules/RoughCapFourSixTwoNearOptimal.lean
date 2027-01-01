import Trial.Rules.RoughCapFourFiveTwoMerged

/-!
# Near-optimal six-entry exponent-two cap by merging negative coefficients

For a menu with at most `m + 1` entries there are at most `m` negative
coefficients.  Cauchy--Schwarz therefore gives `R² ≤ m * C`; for `m = 5`
the resulting scalar envelope is `10 / (5 + X²) - 1 / (1 + X)`.  The exact
rational certificate below bounds its maximum and hence the absolute
coefficient sum by `2 * c - 1`.
-/

namespace SafeAgents.Rough.Cap4.SixTwoMergedNearOptimal.M7

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

/-- An exact square-plus-nonnegative-linear certificate for the six-entry
positive scalar envelope.  All coefficients on the right are nonnegative. -/
lemma normalized_six_le_nearOptimal {X : ℝ} (hX : 0 ≤ X) :
    10 / (5 + X ^ 2) - 1 / (1 + X) ≤
      1551291500733002345204558824554588207043 /
        1250000000000000000000000000000000000000 := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 5 + X ^ 2 := by positivity
  have hden : 0 < (5 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 10 / (5 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 10 * X + 5) / ((5 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hcert :
      (1551291500733002345204558824554588207043 /
          1250000000000000000000000000000000000000 : ℝ) * X ^ 3 +
        (1551291500733002345204558824554588207043 /
            1250000000000000000000000000000000000000 + 1) * X ^ 2 +
        (5 * (1551291500733002345204558824554588207043 /
            1250000000000000000000000000000000000000 : ℝ) - 10) * X +
        (5 * (1551291500733002345204558824554588207043 /
            1250000000000000000000000000000000000000 : ℝ) - 5) =
      ((1551291500733002345204558824554588207043 /
            1250000000000000000000000000000000000000 : ℝ) * X +
          11451409203986966144507488960465654877630484654295330291880206585451127518592126961083984025221 /
            3125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) *
        (X - 2867404643197391304846292815637431840810896530785639447 /
          5000000000000000000000000000000000000000000000000000000) ^ 2 +
        (5603440866181802005072496820932532912328547432729315596772788083293850222395178413630896580859339784381478361 /
          31250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * X +
        8432152213106578895580653083068346379877875379031651330578616234517874137932295450054012973990235741288706519846977621584760479168405623427058089269482924473831211 /
          78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    ring
  have hfac : 0 ≤ (1551291500733002345204558824554588207043 /
      1250000000000000000000000000000000000000 : ℝ) * X +
      11451409203986966144507488960465654877630484654295330291880206585451127518592126961083984025221 /
        3125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    positivity
  have hsqprod : 0 ≤ ((1551291500733002345204558824554588207043 /
      1250000000000000000000000000000000000000 : ℝ) * X +
      11451409203986966144507488960465654877630484654295330291880206585451127518592126961083984025221 /
        3125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) *
      (X - 2867404643197391304846292815637431840810896530785639447 /
        5000000000000000000000000000000000000000000000000000000) ^ 2 :=
    mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ (5603440866181802005072496820932532912328547432729315596772788083293850222395178413630896580859339784381478361 /
      31250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * X :=
    mul_nonneg (by norm_num) hX
  have hconst : (0 : ℝ) ≤
      8432152213106578895580653083068346379877875379031651330578616234517874137932295450054012973990235741288706519846977621584760479168405623427058089269482924473831211 /
        78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    norm_num
  have hP : 0 ≤
      (1551291500733002345204558824554588207043 /
          1250000000000000000000000000000000000000 : ℝ) * X ^ 3 +
        (1551291500733002345204558824554588207043 /
            1250000000000000000000000000000000000000 + 1) * X ^ 2 +
        (5 * (1551291500733002345204558824554588207043 /
            1250000000000000000000000000000000000000 : ℝ) - 10) * X +
        (5 * (1551291500733002345204558824554588207043 /
            1250000000000000000000000000000000000000 : ℝ) - 5) := by
    rw [hcert]
    linarith
  nlinarith

/-- Cauchy reduction for the six-entry positive scalar envelope. -/
lemma normalized_six_le_nearOptimal_of_sq_sum_le {X Y : ℝ} (hX : 0 ≤ X)
    (hXY : X ^ 2 ≤ 5 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤
      1551291500733002345204558824554588207043 /
        1250000000000000000000000000000000000000 := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 5 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 10 / (5 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_six_le_nearOptimal hX)

variable {A : Type} [DecidableEq A]

omit [DecidableEq A] in
/-- Merge all nonnegative coefficients of a normalized exponent-two probability
vector on at most `m + 1` entries.  There are at most `m` negative entries,
so the Cauchy exponent is `m`, and the merged positive part is bounded by the
same scalar envelope. -/
lemma sum_abs_normalized_two_le_of_scalar_of_card_le_succ
    (m : ℕ) {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ m + 1) {p : A → ℝ} (hp : ∀ a ∈ t, 0 < p a)
    (hpsum : ∑ a ∈ t, p a = 1) {c : ℝ}
    (hscalar : ∀ {X Y : ℝ}, 0 ≤ X → X ^ 2 ≤ (m : ℝ) * Y →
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
  have hNcard : N.card ≤ m := by
    have hPcard : 0 < P.card := Finset.card_pos.2 hPnonempty
    omega
  have hRm : R ^ 2 ≤ (m : ℝ) * C := by
    have hcheb : R ^ 2 ≤ (N.card : ℝ) * C := by
      dsimp [R, C]
      exact sq_sum_le_card_mul_sum_sq
    have hcardR : (N.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hNcard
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
  have hXY : X ^ 2 ≤ (m : ℝ) * Y := by
    have hid : (m : ℝ) * Y - X ^ 2 = ((m : ℝ) * C - R ^ 2) / B ^ 2 := by
      dsimp [X, Y]
      field_simp [hB.ne']
    have hn : 0 ≤ (m : ℝ) * C - R ^ 2 := by linarith
    have hh : 0 ≤ (m : ℝ) * Y - X ^ 2 := by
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

/-- The near-optimal six-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_nearOptimal {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 6) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤
      926291500733002345204558824554588207043 /
        625000000000000000000000000000000000000 := by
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
  have hbound := sum_abs_normalized_two_le_of_scalar_of_card_le_succ 5
    (t := t) ht (by omega) hp hpsum
    (c := 1551291500733002345204558824554588207043 /
      1250000000000000000000000000000000000000)
    (fun hX hXY => normalized_six_le_nearOptimal_of_sq_sum_le hX hXY)
  have hsumEq : (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) =
      ∑ a ∈ t, |2 * ((p a) ^ 2 / (∑ b ∈ t, (p b) ^ 2)) - p a| := by
    apply sum_congr rfl
    intro a ha
    rw [SafeAgents.Rough.Cap4.FiveTwoMergedPositive.M10.menuCoeff_two_eq_normalized_p ht hq ha]
    dsimp [p, Z1]
    ring
  rw [hsumEq]
  have hcap : 2 * (1551291500733002345204558824554588207043 /
      1250000000000000000000000000000000000000 : ℝ) - 1 =
      926291500733002345204558824554588207043 /
        625000000000000000000000000000000000000 := by
    norm_num
  linarith

/-- The near-optimal cap packaged as a finite six-entry menu-mean bound. -/
lemma menuMeanBound_fin_six_two_nearOptimal :
    SafeAgents.Rough.MenuMeanBound (Fin 6) 6 2
      (926291500733002345204558824554588207043 /
        625000000000000000000000000000000000000) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_nearOptimal ht hcard hq

/-- The near-optimal cap uniformly over all action types. -/
lemma universalMenuBound_six_two_nearOptimal :
    SafeAgents.Rough.Cap3.SharpBudget.UniversalMenuBound 6 2
      (926291500733002345204558824554588207043 /
        625000000000000000000000000000000000000) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_nearOptimal ht hcard hq

/-- The sharp budget-six exponent-two constant is at most the exact cap. -/
lemma sharpMenuConstant_six_two_le_nearOptimal :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 6 2 ≤
      926291500733002345204558824554588207043 /
        625000000000000000000000000000000000000 :=
  SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_six_two_nearOptimal

/-- Exact bracket against the optimized symmetric six-entry witness. -/
lemma sharpMenuConstant_six_two_bracket_nearOptimal :
    (12488710994736226192642009 / 8426552943143123197273179 : ℝ) ≤
        SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 6 2 ∧
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 6 2 ≤
        926291500733002345204558824554588207043 /
          625000000000000000000000000000000000000 := by
  constructor
  · exact SafeAgents.Rough.Cap4.SixTwoWitness.M7.sharpWitnessValue_le_sharpMenuConstant
      (K := 6) (by norm_num)
  · exact sharpMenuConstant_six_two_le_nearOptimal

/-- The exact bracket width is below `2 * 10⁻³⁴`. -/
lemma six_two_bracket_width_nearOptimal :
    (926291500733002345204558824554588207043 /
          625000000000000000000000000000000000000 : ℝ) -
        12488710994736226192642009 / 8426552943143123197273179 =
      845816735917892489928282799697 /
        5266595589464451998295736875000000000000000000000000000000000000 ∧
      (926291500733002345204558824554588207043 /
          625000000000000000000000000000000000000 : ℝ) -
        12488710994736226192642009 / 8426552943143123197273179 <
      2 / 10 ^ 34 := by
  constructor <;> norm_num

/-- A closer rational point in the symmetric six-entry family.  It is `5 / a`,
where `a` is the center of the scalar square certificate above. -/
noncomputable def nearWitnessR : ℝ :=
  25000000000000000000000000000000000000000000000000000000 /
    2867404643197391304846292815637431840810896530785639447

/-- The exact symmetric value at `nearWitnessR`. -/
noncomputable def nearWitnessValue : ℝ :=
  SafeAgents.Rough.Cap4.SixTwoWitness.M7.symValueSixTwo nearWitnessR

lemma nearWitnessR_four_le : 4 ≤ nearWitnessR := by
  norm_num [nearWitnessR]

/-- The closer symmetric value lower-bounds every sharp constant with `K ≥ 6`. -/
theorem nearWitnessValue_le_sharpMenuConstant {K : ℕ} (hK : 6 ≤ K) :
    nearWitnessValue ≤ sharpMenuConstant K 2 := by
  have h := SafeAgents.Rough.Cap4.SixTwoWitness.M7.sixQOfTwo_le_sharpMenuConstant
    hK (r := nearWitnessR) nearWitnessR_four_le
  simpa only [nearWitnessValue] using h

/-- This rational witness strictly improves the audited `sharpWitnessValue`. -/
lemma sharpWitnessValue_lt_nearWitnessValue :
    SafeAgents.Rough.Cap4.SixTwoWitness.M7.sharpWitnessValue < nearWitnessValue := by
  norm_num [nearWitnessValue, nearWitnessR,
    SafeAgents.Rough.Cap4.SixTwoWitness.M7.symValueSixTwo,
    SafeAgents.Rough.Cap4.SixTwoWitness.M7.symDenSixTwo,
    SafeAgents.Rough.Cap4.SixTwoWitness.M7.sharpWitnessValue]

/-- The tighter exact bracket using the closer rational symmetric witness. -/
lemma sharpMenuConstant_six_two_bracket_tighter :
    nearWitnessValue ≤ SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 6 2 ∧
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 6 2 ≤
        926291500733002345204558824554588207043 /
          625000000000000000000000000000000000000 :=
  ⟨nearWitnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_six_two_le_nearOptimal⟩

/-- The tighter bracket has width below `6 * 10⁻⁴¹`. -/
lemma six_two_bracket_width_tighter :
    (0 : ℝ) < 926291500733002345204558824554588207043 /
          625000000000000000000000000000000000000 - nearWitnessValue ∧
      926291500733002345204558824554588207043 /
          625000000000000000000000000000000000000 - nearWitnessValue <
        6 / 10 ^ 40 := by
  constructor <;>
    norm_num [nearWitnessValue, nearWitnessR,
      SafeAgents.Rough.Cap4.SixTwoWitness.M7.symValueSixTwo,
      SafeAgents.Rough.Cap4.SixTwoWitness.M7.symDenSixTwo]

/-- The new rational witness strictly improves the previous explicit
five-versus-`K` separation gap. -/
lemma previous_separation_gap_lt_nearOptimal :
    (2134715559605798240325902897 / 42132764715715615986365895000 : ℝ) <
      nearWitnessValue - 7157 / 5000 := by
  rw [← SafeAgents.Rough.Cap4.FiveTwoMergedPositive.M10.separation_gap_7157_5000_certificate.1]
  linarith [sharpWitnessValue_lt_nearWitnessValue]

/-- Strict five-versus-`K` separation using the closer six-entry witness. -/
theorem sharpMenuConstant_five_two_lt_of_six_le_nearOptimal {K : ℕ} (hK : 6 ≤ K) :
    sharpMenuConstant 5 2 < sharpMenuConstant K 2 := by
  calc
    sharpMenuConstant 5 2 ≤ (7157 / 5000 : ℝ) :=
      SafeAgents.Rough.Cap4.FiveTwoMergedPositive.M10.sharpMenuConstant_five_two_le_7157_5000
    _ < nearWitnessValue :=
      SafeAgents.Rough.Cap4.FiveTwoMergedPositive.M10.fiveCap_lt_sharpSixWitness.trans
        sharpWitnessValue_lt_nearWitnessValue
    _ ≤ sharpMenuConstant K 2 := nearWitnessValue_le_sharpMenuConstant hK

/-- The improved explicit gap lower-bounds the actual sharp-constant difference. -/
theorem separation_gap_nearOptimal_le_sharpConstant_sub_of_six_le {K : ℕ}
    (hK : 6 ≤ K) :
    (nearWitnessValue - 7157 / 5000 : ℝ) ≤
      sharpMenuConstant K 2 - sharpMenuConstant 5 2 := by
  have h5 := SafeAgents.Rough.Cap4.FiveTwoMergedPositive.M10.sharpMenuConstant_five_two_le_7157_5000
  have h6 := nearWitnessValue_le_sharpMenuConstant hK
  linarith

end SafeAgents.Rough.Cap4.SixTwoMergedNearOptimal.M7
