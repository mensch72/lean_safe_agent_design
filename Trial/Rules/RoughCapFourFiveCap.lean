import Trial.Rules.RoughCapFourTwoTight
import Trial.Rules.RoughCapFourFiveWitness

/-!
# A five-entry exponent-two cap and a five/six separation

For a coefficient on a menu with at most five entries, Cauchy's inequality
gives the positive-part bound `49 / 40`.  If at least two coefficients are
nonnegative, every negative coefficient has two smaller menu entries.  The
resulting two-ratio estimate improves its negative part to `3 / 40`.  The two
sign cases therefore give the common absolute-coefficient cap `29 / 20`.
The exact six-entry witness `(1, 8, 8, 8, 8, 8)` has value `1327 / 897`,
strictly above this cap.
-/

namespace SafeAgents.Rough.Cap4.FiveCap.M8TwoSmaller

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.NegativeBoundM9

/-- The scalar positive-coefficient certificate for five entries. -/
lemma normalized_five_le_49_40 {X : ℝ} (hX : 0 ≤ X) :
    8 / (4 + X ^ 2) - 1 / (1 + X) ≤ 49 / 40 := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 4 + X ^ 2 := by positivity
  have hden : 0 < (4 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 8 / (4 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 8 * X + 4) / ((4 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hcert : 49 * X ^ 3 + 89 * X ^ 2 - 124 * X + 36 =
      (49 * X + 138) * (X - 1 / 2) ^ 2 + (7 / 4 : ℝ) * X + 3 / 2 := by
    ring
  have hfac : 0 ≤ 49 * X + 138 := by
    have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 49) hX
    linarith
  have hprod : 0 ≤ (49 * X + 138) * (X - 1 / 2) ^ 2 :=
    mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ (7 / 4 : ℝ) * X + 3 / 2 := by
    have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 4) hX
    linarith
  have hP : 0 ≤ 49 * X ^ 3 + 89 * X ^ 2 - 124 * X + 36 := by
    rw [hcert]
    linarith
  nlinarith

/-- Cauchy's inequality reduces the five-entry positive part to the scalar
certificate. -/
lemma normalized_five_le_49_40_of_sq_sum_le {X Y : ℝ} (hX : 0 ≤ X)
    (hXY : X ^ 2 ≤ 4 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ 49 / 40 := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 4 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 8 / (4 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_five_le_49_40 hX)

/-- The scalar negative-part certificate when two reciprocal ratios are at
least one.  After clearing denominators, the polynomial is
`(3X - 1)(X - 7)^2 + 2X + 18`. -/
lemma normalized_neg_two_smaller_le_3_40 {X : ℝ} (hX : 2 ≤ X) :
    1 / (1 + X) - 2 / ((X - 1) ^ 2 + 2) ≤ 3 / 40 := by
  have hXden : 0 < 1 + X := by linarith
  have hYden : 0 < (X - 1) ^ 2 + 2 := by positivity
  have hden : 0 < (1 + X) * ((X - 1) ^ 2 + 2) := mul_pos hXden hYden
  have hg : 1 / (1 + X) - 2 / ((X - 1) ^ 2 + 2) =
      (X ^ 2 - 4 * X + 1) / ((1 + X) * ((X - 1) ^ 2 + 2)) := by
    field_simp [hXden.ne', hYden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hcert : 3 * X ^ 3 - 43 * X ^ 2 + 163 * X - 31 =
      (3 * X - 1) * (X - 7) ^ 2 + 2 * X + 18 := by
    ring
  have hfac : 0 ≤ 3 * X - 1 := by linarith
  have hprod : 0 ≤ (3 * X - 1) * (X - 7) ^ 2 :=
    mul_nonneg hfac (sq_nonneg _)
  have hP : 0 ≤ 3 * X ^ 3 - 43 * X ^ 2 + 163 * X - 31 := by
    rw [hcert]
    linarith
  nlinarith

/-- Replacing the sum of squares by its two-smaller-ratio upper bound. -/
lemma ratioBound_two_smaller_of_sum_sq_le {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hYX : Y ≤ (X - 1) ^ 2 + 1) :
    1 / (1 + X) - 2 / (1 + Y) ≤
      1 / (1 + X) - 2 / ((X - 1) ^ 2 + 2) := by
  have hXden : 0 < 1 + X := by linarith
  have hYden : 0 < 1 + Y := by linarith
  have hZden : 0 < (X - 1) ^ 2 + 2 := by positivity
  have hfrac : 2 / ((X - 1) ^ 2 + 2) ≤ 2 / (1 + Y) := by
    apply (div_le_div_iff₀ hZden hYden).2
    nlinarith
  linarith

variable {A : Type} [DecidableEq A]

/-- Every exponent-two coefficient on a menu of cardinality at most five is
at most `49 / 40`. -/
lemma menuCoeff_two_le_49_40 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 2 q a ≤ 49 / 40 := by
  classical
  let X : ℝ := ∑ b ∈ t.erase a, q a / q b
  let Y : ℝ := ∑ b ∈ t.erase a, (q a / q b) ^ 2
  have hX : 0 ≤ X := by
    dsimp [X]
    exact sum_nonneg fun b hb =>
      (div_pos (hq a ha) (hq b (mem_erase.1 hb).2)).le
  have hcheb : X ^ 2 ≤ ((t.erase a).card : ℝ) * Y := by
    dsimp [X, Y]
    exact sq_sum_le_card_mul_sum_sq
  have hcardErase : (t.erase a).card ≤ 4 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hcardEraseR : ((t.erase a).card : ℝ) ≤ 4 := by exact_mod_cast hcardErase
  have hY : 0 ≤ Y := by
    dsimp [Y]
    exact sum_nonneg fun b _ => sq_nonneg _
  have hXY : X ^ 2 ≤ 4 * Y :=
    hcheb.trans (mul_le_mul_of_nonneg_right hcardEraseR hY)
  have hneg := neg_menuCoeff_two_eq_sub ht hq ha
  have hcoeff : menuCoeff t 2 q a = 2 / (1 + Y) - 1 / (1 + X) := by
    dsimp [X, Y]
    linarith
  rw [hcoeff]
  exact normalized_five_le_49_40_of_sq_sum_le hX hXY

/-- If two other menu entries are no larger than the selected entry, the
negative part of its exponent-two coefficient is at most `3 / 40`. -/
lemma neg_menuCoeff_two_le_3_40_of_two_smaller {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a b c : A}
    (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t)
    (hba : b ≠ a) (hca : c ≠ a) (hbc : b ≠ c)
    (hbq : q b ≤ q a) (hcq : q c ≤ q a) :
    -menuCoeff t 2 q a ≤ 3 / 40 := by
  classical
  let u : Finset A := ((t.erase a).erase b).erase c
  let r : ℝ := q a / q b
  let s : ℝ := q a / q c
  let R : ℝ := ∑ d ∈ u, q a / q d
  let Z : ℝ := ∑ d ∈ u, (q a / q d) ^ 2
  let X : ℝ := ∑ d ∈ t.erase a, q a / q d
  let Y : ℝ := ∑ d ∈ t.erase a, (q a / q d) ^ 2
  have hb' : b ∈ t.erase a := mem_erase.2 ⟨hba, hb⟩
  have hc' : c ∈ (t.erase a).erase b :=
    mem_erase.2 ⟨Ne.symm hbc, mem_erase.2 ⟨hca, hc⟩⟩
  have hXeq : X = r + s + R := by
    calc
      X = q a / q b + ∑ d ∈ (t.erase a).erase b, q a / q d := by
        dsimp [X]
        exact (Finset.add_sum_erase _ _ hb').symm
      _ = q a / q b + (q a / q c + ∑ d ∈ u, q a / q d) := by
        congr 1
        exact (Finset.add_sum_erase _ _ hc').symm
      _ = r + s + R := by
        dsimp [r, s, R]
        ring
  have hYeq : Y = r ^ 2 + s ^ 2 + Z := by
    calc
      Y = (q a / q b) ^ 2 + ∑ d ∈ (t.erase a).erase b, (q a / q d) ^ 2 := by
        dsimp [Y]
        exact (Finset.add_sum_erase _ _ hb').symm
      _ = (q a / q b) ^ 2 +
          ((q a / q c) ^ 2 + ∑ d ∈ u, (q a / q d) ^ 2) := by
        congr 1
        exact (Finset.add_sum_erase _ _ hc').symm
      _ = r ^ 2 + s ^ 2 + Z := by
        dsimp [r, s, Z]
        ring
  have hu_subset : u ⊆ t.erase a := by
    intro d hd
    change d ∈ ((t.erase a).erase b).erase c at hd
    exact (mem_erase.1 (mem_erase.1 hd).2).2
  have hratio (d : A) (hd : d ∈ t.erase a) : 0 ≤ q a / q d :=
    (div_pos (hq a ha) (hq d (mem_erase.1 hd).2)).le
  have hR : 0 ≤ R := by
    dsimp [R]
    exact sum_nonneg fun d hd => hratio d (hu_subset hd)
  have hZ : 0 ≤ Z := by
    dsimp [Z]
    exact sum_nonneg fun d _ => sq_nonneg _
  have hZR : Z ≤ R ^ 2 := by
    dsimp [Z, R]
    exact sum_sq_le_sq_sum_of_nonneg (fun d hd => hratio d (hu_subset hd))
  have hr : 1 ≤ r := by
    dsimp [r]
    apply (le_div_iff₀ (hq b hb)).2
    simpa using hbq
  have hs : 1 ≤ s := by
    dsimp [s]
    apply (le_div_iff₀ (hq c hc)).2
    simpa using hcq
  have hX2 : 2 ≤ X := by
    rw [hXeq]
    linarith
  have hY : 0 ≤ Y := by
    rw [hYeq]
    nlinarith [sq_nonneg r, sq_nonneg s]
  have hYbound : Y ≤ (X - 1) ^ 2 + 1 := by
    rw [hXeq, hYeq]
    have hrs : 0 ≤ (r - 1) * (s - 1) :=
      mul_nonneg (by linarith) (by linarith)
    have hrR : 0 ≤ (r + s - 1) * R := mul_nonneg (by linarith) hR
    have hRZ : 0 ≤ R ^ 2 - Z := sub_nonneg.2 hZR
    have hid : (r + s + R - 1) ^ 2 + 1 - (r ^ 2 + s ^ 2 + Z) =
        2 * ((r - 1) * (s - 1) + (r + s - 1) * R) + (R ^ 2 - Z) := by
      ring
    nlinarith
  have hsub := neg_menuCoeff_two_eq_sub ht hq ha
  change -menuCoeff t 2 q a = 1 / (1 + X) - 2 / (1 + Y) at hsub
  rw [hsub]
  exact (ratioBound_two_smaller_of_sum_sq_le (by linarith) hY hYbound).trans
    (normalized_neg_two_smaller_le_3_40 hX2)

/-- The joint exponent-two absolute-coefficient cap for menus of cardinality
at most five. -/
lemma sum_abs_menuCoeff_two_le_29_20 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 2 q a|) ≤ 29 / 20 := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 2 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬f a < 0
  change (∑ a ∈ t, |f a|) ≤ 29 / 20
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
  have hpnonempty : p.Nonempty := by
    refine ⟨a₀, ?_⟩
    exact Finset.mem_filter.2 ⟨ha₀, not_lt_of_ge ha₀0⟩
  have hsum_split : (∑ b ∈ n, f b) + (∑ b ∈ p, f b) = 1 := by
    calc
      (∑ b ∈ n, f b) + (∑ b ∈ p, f b) = ∑ b ∈ t, f b := by
        simpa only [n, p] using
          (Finset.sum_filter_add_sum_filter_not t (fun a => f a < 0) f)
      _ = 1 := hsum
  by_cases hp1 : p.card = 1
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hp1
    have hap : a ∈ p := by rw [ha]; simp
    have hat : a ∈ t := (Finset.mem_filter.1 hap).1
    have hsum_p : (∑ b ∈ p, f b) = f a := by rw [ha]; simp
    have hneg_sum : (∑ b ∈ n, -f b) = f a - 1 := by
      rw [Finset.sum_neg_distrib]
      linarith
    rw [habs, hneg_sum]
    have hfa : f a ≤ 49 / 40 := by
      dsimp [f]
      exact menuCoeff_two_le_49_40 ht hcard hq hat
    linarith
  · have hp2 : 2 ≤ p.card := by
      have hp_pos : 0 < p.card := Finset.card_pos.2 hpnonempty
      omega
    have hncard : n.card ≤ 3 := by omega
    have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * (3 / 40) := by
      calc
        (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, (3 / 40 : ℝ) := by
          apply sum_le_sum
          intro a ha
          have ha' := Finset.mem_filter.1 ha
          have hat : a ∈ t := ha'.1
          have hana : f a < 0 := ha'.2
          obtain ⟨b, hbp, c, hcp, hbc⟩ := Finset.one_lt_card.1 hp2
          have hb_t : b ∈ t := (Finset.mem_filter.1 hbp).1
          have hc_t : c ∈ t := (Finset.mem_filter.1 hcp).1
          have hb_nonneg : 0 ≤ f b := le_of_not_gt (Finset.mem_filter.1 hbp).2
          have hc_nonneg : 0 ≤ f c := le_of_not_gt (Finset.mem_filter.1 hcp).2
          have hba : b ≠ a := by
            intro h
            subst b
            exact (not_lt_of_ge hb_nonneg) hana
          have hca : c ≠ a := by
            intro h
            subst c
            exact (not_lt_of_ge hc_nonneg) hana
          have hbq : q b ≤ q a := by
            apply SafeAgents.Rough.Cap3.SignUpperM7.le_of_menuCoeff_two_neg_of_nonneg
              ht hq hat hb_t hana hb_nonneg
          have hcq : q c ≤ q a := by
            apply SafeAgents.Rough.Cap3.SignUpperM7.le_of_menuCoeff_two_neg_of_nonneg
              ht hq hat hc_t hana hc_nonneg
          exact neg_menuCoeff_two_le_3_40_of_two_smaller ht hq hat hb_t hc_t
            hba hca hbc hbq hcq
        _ = (n.card : ℝ) * (3 / 40) := by simp [nsmul_eq_mul]
    have hncardR : (n.card : ℝ) ≤ 3 := by exact_mod_cast hncard
    have hmul : (n.card : ℝ) * (3 / 40) ≤ 3 * (3 / 40) :=
      mul_le_mul_of_nonneg_right hncardR (by norm_num)
    rw [habs]
    linarith

/-- The five-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_five_two_29_20 :
    MenuMeanBound (Fin 5) 5 2 (29 / 20) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_29_20 ht hcard hq

/-- The same cap uniformly over all action types. -/
lemma universalMenuBound_five_two_29_20 :
    UniversalMenuBound 5 2 (29 / 20) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_29_20 ht hcard hq

/-- The sharp budget-five exponent-two constant is at most `29 / 20`. -/
lemma sharpMenuConstant_five_two_le_29_20 :
    sharpMenuConstant 5 2 ≤ 29 / 20 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_two_29_20

/-- The exact six-entry exponent-two witness `(1, 8, 8, 8, 8, 8)`. -/
noncomputable def witnessSixQ : Fin 6 → ℝ :=
  fun i => if i = 0 then 1 else 8

lemma witnessSixQ_pos : ∀ i, 0 < witnessSixQ i := by
  intro i
  fin_cases i <;> norm_num [witnessSixQ]

/-- Exact rational absolute-coefficient-sum certificate for the six-entry
witness. -/
lemma coeffSum_witnessSixQ :
    (∑ a : Fin 6, |menuCoeff (Finset.univ : Finset (Fin 6)) 2 witnessSixQ a|) =
      (1327 / 897 : ℝ) := by
  norm_num [witnessSixQ, menuCoeff, menuDenWeight, menuNumWeight,
    Fin.sum_univ_six, Real.rpow_neg, Real.rpow_natCast]

/-- Embed the six-entry witness into every budget `K ≥ 6`. -/
theorem witnessSix_le_sharpMenuConstant {K : ℕ} (hK : 6 ≤ K) :
    (1327 / 897 : ℝ) ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h6 : MenuMeanBound (Fin 6) 6 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 6))) (by exact ⟨0, by simp⟩) (by simp)
    (q := witnessSixQ) (fun a _ => witnessSixQ_pos a) h6
  rwa [coeffSum_witnessSixQ] at hle

/-- The exact rational gap between the five-entry cap and six-entry witness. -/
lemma cap_29_20_lt_witnessSix_certificate :
    (29 / 20 : ℝ) < 1327 / 897 ∧
      (1327 / 897 : ℝ) - 29 / 20 = 527 / 17940 := by
  norm_num

/-- **Unconditional strict separation of five and six actions at exponent two.** -/
theorem sharpMenuConstant_five_two_lt_six :
    sharpMenuConstant 5 2 < sharpMenuConstant 6 2 :=
  (sharpMenuConstant_five_two_le_29_20.trans_lt
    cap_29_20_lt_witnessSix_certificate.1).trans_le
      (witnessSix_le_sharpMenuConstant (by norm_num))

/-- Exact lower/upper bracket at budget five, followed by the strict separator
and the six-entry lower bound. -/
lemma five_six_separation_certificate :
    (73 / 51 : ℝ) ≤ sharpMenuConstant 5 2 ∧
      sharpMenuConstant 5 2 ≤ 29 / 20 ∧
      (29 / 20 : ℝ) < 1327 / 897 ∧
      (1327 / 897 : ℝ) ≤ sharpMenuConstant 6 2 :=
  ⟨SafeAgents.Rough.Cap4.FiveWitness.M8.witnessTwo_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_five_two_le_29_20,
    cap_29_20_lt_witnessSix_certificate.1,
    witnessSix_le_sharpMenuConstant (by norm_num)⟩

end SafeAgents.Rough.Cap4.FiveCap.M8TwoSmaller
