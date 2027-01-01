import Trial.Rules.RoughCapFiveFiveFurther

/-!
# First six-action exponent-five cap: `9 / 5`

For a menu with at most six entries, the normalized positive exponent-five
coefficient has at most five reciprocal ratios.  The five-ratio power-mean
reduction bounds it by `13 / 10`.  If there is only one nonnegative
coefficient, the absolute sum is therefore at most `2 * (13/10) - 1 = 8/5`.
Otherwise there are at most four negative coefficients, and the universal
negative bound `1/10` gives absolute sum at most
`1 + 2 * 4 * (1/10) = 9/5`.
-/

namespace SafeAgents.Rough.Cap4.SixFiveFirstM8

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-- Positive coefficient cap for six actions at exponent five. -/
noncomputable def sixFivePositiveCap : ℝ := 13 / 10

/-- First absolute-coefficient cap for six actions at exponent five. -/
noncomputable def sixFiveAbsCap : ℝ := 9 / 5

/-- Exact square-plus-affine certificate for the five-ratio positive scalar. -/
lemma six_five_positive_keyPoly_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 3 - 185 * t ^ 4 + 265 * t ^ 5 + 325 * t ^ 9 := by
  have hcert : 3 - 185 * t ^ 4 + 265 * t ^ 5 + 325 * t ^ 9 =
      (325 * t ^ 7 + (1287 / 4) * t ^ 6 + (382239 / 1600) * t ^ 5 +
        (12613887 / 80000) * t ^ 4 + (4640774813 / 12800000) * t ^ 3 +
        (865926119461 / 6400000000) * t ^ 2 +
        (115485573595491 / 2560000000000) * t +
        736532472279087 / 64000000000000) * (t - 99 / 200) ^ 2 +
      (34793329280666517 / 102400000000000000) * t +
      461245239192668313 / 2560000000000000000 := by
    ring
  rw [hcert]
  positivity

/-- The equalized five-ratio positive scalar is at most `13 / 10`. -/
lemma orderedNormFiveFive_le_thirteen_tenths {t : ℝ} (ht : 0 ≤ t) :
    5 / (1 + 5 * t ^ 5) - 4 / (1 + 5 * t ^ 4) ≤ 13 / 10 := by
  have h₅ : 0 < 1 + 5 * t ^ 5 := by positivity
  have h₄ : 0 < 1 + 5 * t ^ 4 := by positivity
  have hg : 5 / (1 + 5 * t ^ 5) - 4 / (1 + 5 * t ^ 4) =
      (1 + 25 * t ^ 4 - 20 * t ^ 5) / ((1 + 5 * t ^ 5) * (1 + 5 * t ^ 4)) := by
    field_simp [h₅.ne', h₄.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₅ h₄)]
  have hpoly := six_five_positive_keyPoly_nonneg ht
  have hid : (13 / 10 : ℝ) * ((1 + 5 * t ^ 5) * (1 + 5 * t ^ 4)) -
      (1 + 25 * t ^ 4 - 20 * t ^ 5) =
      (3 - 185 * t ^ 4 + 265 * t ^ 5 + 325 * t ^ 9) / 10 := by ring
  have hnonneg : 0 ≤ (13 / 10 : ℝ) * ((1 + 5 * t ^ 5) * (1 + 5 * t ^ 4)) -
      (1 + 25 * t ^ 4 - 20 * t ^ 5) := by
    rw [hid]
    exact div_nonneg hpoly (by norm_num)
  linarith

/-- Power-mean propagation from five equal ratios to arbitrary aggregates. -/
lemma ratio_pos_le_of_power_mean_five_six {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 5 ≤ 5 * Y ^ 4) :
    5 / (1 + Y) - 4 / (1 + X) ≤ 13 / 10 := by
  let t : ℝ := (X / 5) ^ ((4 : ℝ)⁻¹)
  have ht : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have htn : t ^ 4 = X / 5 := by
    dsimp [t]
    exact Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  have htX : 5 * t ^ 4 = X := by rw [htn]; ring
  have hpow' : (5 * t ^ 4) ^ 5 ≤ 5 * Y ^ 4 := by rwa [htX]
  have hfour : (5 * t ^ 5) ^ 4 ≤ Y ^ 4 := by
    have hid : (5 * t ^ 5) ^ 4 = (5 * t ^ 4) ^ 5 / 5 := by ring
    rw [hid]
    linarith
  have htY : 5 * t ^ 5 ≤ Y :=
    (pow_le_pow_iff_left₀ (by positivity : 0 ≤ 5 * t ^ 5) hY
      (by norm_num : 4 ≠ 0)).mp hfour
  have hcompare : 5 / (1 + Y) ≤ 5 / (1 + 5 * t ^ 5) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  calc
    5 / (1 + Y) - 4 / (1 + X) ≤ 5 / (1 + 5 * t ^ 5) - 4 / (1 + X) := by
      linarith
    _ = 5 / (1 + 5 * t ^ 5) - 4 / (1 + 5 * t ^ 4) := by rw [htX]
    _ ≤ 13 / 10 := orderedNormFiveFive_le_thirteen_tenths ht

/-- The normalized positive coefficient for at most five nonnegative ratios. -/
lemma normalized_pos_sum_le_sixFivePositiveCap {s : Finset A} (hcard : s.card ≤ 5)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    5 / (1 + ∑ a ∈ s, f a ^ 5) - 4 / (1 + ∑ a ∈ s, f a ^ 4) ≤
      sixFivePositiveCap := by
  have hX : 0 ≤ ∑ a ∈ s, f a ^ 4 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 4
  have hY : 0 ≤ ∑ a ∈ s, f a ^ 5 :=
    sum_nonneg fun a ha => pow_nonneg (hf a ha) 5
  have hpow : (∑ a ∈ s, f a ^ 4) ^ 5 ≤ 5 * (∑ a ∈ s, f a ^ 5) ^ 4 := by
    have h := SafeAgents.Rough.Cap4.FourFourFiveScalar.M10.sum_fourth_fifth_le_card_mul
      (s := s) (f := f) hf
    have hcardR : (s.card : ℝ) ≤ 5 := by exact_mod_cast hcard
    have hY4 : 0 ≤ (∑ a ∈ s, f a ^ 5) ^ 4 := by positivity
    exact h.trans (mul_le_mul_of_nonneg_right hcardR hY4)
  exact ratio_pos_le_of_power_mean_five_six hX hY hpow

/-- Every exponent-five coefficient on at most six actions is at most `13/10`. -/
lemma menuCoeff_five_le_sixFivePositiveCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 6) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : menuCoeff t 5 q a ≤ sixFivePositiveCap := by
  classical
  rw [SafeAgents.Rough.Cap3.BelowCardFive.M8.menuCoeff_five_eq_normalized_erase
    ht hq ha]
  have hcardErase : (t.erase a).card ≤ 5 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  exact normalized_pos_sum_le_sixFivePositiveCap hcardErase hratio

/-- In the four-negative/two-nonnegative case, order the negative entries by
`q`.  The largest two use the compiled `k = 3` scalar bound, the third uses
`k = 2`, and the smallest uses `k = 1`; their sum is `207249/625000`. -/
lemma sum_neg_menuCoeff_five_le_207249_625000_of_four_neg_two_pos
    {t : Finset A} (ht : t.Nonempty) (hcard : t.card ≤ 6) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a)
    (hn4 : (t.filter fun a => f a < 0).card = 4)
    (hp2 : (t.filter fun a => ¬ f a < 0).card = 2) :
    (∑ x ∈ (t.filter fun a => f a < 0), -f x) ≤ 207249 / 625000 := by
  classical
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ x ∈ n, -f x) ≤ 207249 / 625000
  have hn4' : n.card = 4 := hn4
  have hp2' : p.card = 2 := hp2
  have hcards : n.card + p.card = t.card := by
    dsimp [n, p]
    exact Finset.card_filter_add_card_filter_not (s := t) (fun a => f a < 0)
  have htcard : t.card = 6 := by
    have hle : t.card ≤ 6 := hcard
    omega
  have hqle_of_pos : ∀ {x b : A}, x ∈ n → b ∈ p → q b ≤ q x := by
    intro x b hxn hbp
    have hx' := Finset.mem_filter.1 hxn
    have hb' := Finset.mem_filter.1 hbp
    have hxneg : menuCoeff t 5 q x < 0 := by
      rw [← hf x hx'.1]
      exact hx'.2
    have hbnonneg : 0 ≤ menuCoeff t 5 q b := by
      rw [← hf b hb'.1]
      exact le_of_not_gt hb'.2
    exact SafeAgents.Rough.Cap4.FiveFiveRefined.M1.le_of_menuCoeff_five_neg_of_nonneg
      ht hq hx'.1 hb'.1 hxneg hbnonneg
  -- Largest-`q` negative entry a3.
  have hnne : n.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a3, ha3n, hmax3⟩ := Finset.exists_max_image n q hnne
  have ha3' := Finset.mem_filter.1 ha3n
  have ha3t : a3 ∈ t := ha3'.1
  have hn3card : (n.erase a3).card = 3 := by
    rw [Finset.card_erase_of_mem ha3n, hn4']
  have hn3ne : (n.erase a3).Nonempty := Finset.card_pos.1 (by omega)
  -- Second largest negative entry a2.
  obtain ⟨a2, ha2n3, hmax2⟩ := Finset.exists_max_image (n.erase a3) q hn3ne
  have ha2n : a2 ∈ n := (Finset.mem_erase.1 ha2n3).2
  have ha2neo3 : a2 ≠ a3 := (Finset.mem_erase.1 ha2n3).1
  have ha2' := Finset.mem_filter.1 ha2n
  have ha2t : a2 ∈ t := ha2'.1
  have hn2card : ((n.erase a3).erase a2).card = 2 := by
    rw [Finset.card_erase_of_mem ha2n3, hn3card]
  have hn2ne : ((n.erase a3).erase a2).Nonempty := Finset.card_pos.1 (by omega)
  -- Third largest negative entry a1.
  obtain ⟨a1, ha1n2, hmax1⟩ :=
    Finset.exists_max_image ((n.erase a3).erase a2) q hn2ne
  have ha1n3 : a1 ∈ n.erase a3 := (Finset.mem_erase.1 ha1n2).2
  have ha1n : a1 ∈ n := (Finset.mem_erase.1 ha1n3).2
  have ha1' := Finset.mem_filter.1 ha1n
  have ha1t : a1 ∈ t := ha1'.1
  have hn1card : (((n.erase a3).erase a2).erase a1).card = 1 := by
    rw [Finset.card_erase_of_mem ha1n2, hn2card]
  -- Smallest negative entry a0.
  obtain ⟨a0, ha0eq⟩ := Finset.card_eq_one.1 hn1card
  have ha0n1 : a0 ∈ (((n.erase a3).erase a2).erase a1) := by
    rw [ha0eq]
    simp
  have ha0n2 : a0 ∈ (n.erase a3).erase a2 := (Finset.mem_erase.1 ha0n1).2
  have ha0n3 : a0 ∈ n.erase a3 := (Finset.mem_erase.1 ha0n2).2
  have ha0n : a0 ∈ n := (Finset.mem_erase.1 ha0n3).2
  have ha0' := Finset.mem_filter.1 ha0n
  have ha0t : a0 ∈ t := ha0'.1
  -- Bound for a3 (five smaller entries).
  have hsmall3 : ∀ d ∈ t.erase a3, q d ≤ q a3 := by
    intro d hd
    have hdt : d ∈ t := (Finset.mem_erase.1 hd).2
    by_cases hdn : d ∈ n
    · exact hmax3 d hdn
    · have hdp : d ∈ p := Finset.mem_filter.2 ⟨hdt, by
        intro hfd
        exact hdn (Finset.mem_filter.2 ⟨hdt, hfd⟩)⟩
      exact hqle_of_pos ha3n hdp
  have ha3card : (t.erase a3).card = 5 := by
    rw [Finset.card_erase_of_mem ha3t, htcard]
  have hbound3 : -f a3 ≤ 784149 / 10000000 := by
    rw [hf a3 ha3t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha3t (r := t.erase a3) (k := 3) (C := 784149 / 10000000)
      (by intro d hd; exact hd) (by rw [ha3card]; norm_num) hsmall3 ?_
    intro u X Y hu hY0 hX hY
    exact SafeAgents.Rough.Cap4.FiveFiveFurtherM10.refine_negative_five_k3_le
      hu hY0 (by simpa using hX) hY
  -- Bound for a2 (four smaller entries).
  have hr2 : ((t.erase a3).erase a2) ⊆ t.erase a2 := by
    intro d hd
    have hd1 := Finset.mem_erase.1 hd
    have hd2 := Finset.mem_erase.1 hd1.2
    exact Finset.mem_erase.2 ⟨hd1.1, hd2.2⟩
  have hr2card : ((t.erase a3).erase a2).card = 4 := by
    have hmem : a2 ∈ t.erase a3 := Finset.mem_erase.2 ⟨ha2neo3, ha2t⟩
    rw [Finset.card_erase_of_mem hmem]
    have h3card : (t.erase a3).card = 5 := by
      rw [Finset.card_erase_of_mem ha3t, htcard]
    rw [h3card]
  have hr2q : ∀ d ∈ (t.erase a3).erase a2, q d ≤ q a2 := by
    intro d hd
    have hd1 := Finset.mem_erase.1 hd
    have hdt : d ∈ t := (Finset.mem_erase.1 hd1.2).2
    by_cases hdn : d ∈ n
    · have hdn3 : d ∈ n.erase a3 := by
        apply Finset.mem_erase.2
        refine ⟨?_, hdn⟩
        intro h
        exact (Finset.mem_erase.1 hd1.2).1 h
      exact hmax2 d hdn3
    · have hdp : d ∈ p := Finset.mem_filter.2 ⟨hdt, by
        intro hfd
        exact hdn (Finset.mem_filter.2 ⟨hdt, hfd⟩)⟩
      exact hqle_of_pos ha2n hdp
  have hbound2 : -f a2 ≤ 784149 / 10000000 := by
    rw [hf a2 ha2t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha2t (r := (t.erase a3).erase a2) (k := 3)
      (C := 784149 / 10000000) hr2 (by rw [hr2card]) hr2q ?_
    intro u X Y hu hY0 hX hY
    exact SafeAgents.Rough.Cap4.FiveFiveFurtherM10.refine_negative_five_k3_le
      hu hY0 (by simpa using hX) hY
  -- Bound for a1 (three smaller entries).
  have hr1 : (((t.erase a3).erase a2).erase a1) ⊆ t.erase a1 := by
    intro d hd
    have hd1 := Finset.mem_erase.1 hd
    have hd2 := Finset.mem_erase.1 hd1.2
    have hd3 := Finset.mem_erase.1 hd2.2
    exact Finset.mem_erase.2 ⟨hd1.1, hd3.2⟩
  have hr1card : (((t.erase a3).erase a2).erase a1).card = 3 := by
    have hmem2 : a1 ∈ (t.erase a3).erase a2 := by
      apply Finset.mem_erase.2
      refine ⟨?_, ?_⟩
      · exact (Finset.mem_erase.1 ha1n2).1
      · exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 ha1n3).1, ha1t⟩
    rw [Finset.card_erase_of_mem hmem2]
    have h2card : ((t.erase a3).erase a2).card = 4 := by
      have hmem : a2 ∈ t.erase a3 := Finset.mem_erase.2 ⟨ha2neo3, ha2t⟩
      rw [Finset.card_erase_of_mem hmem]
      have h3card : (t.erase a3).card = 5 := by
        rw [Finset.card_erase_of_mem ha3t, htcard]
      rw [h3card]
    rw [h2card]
  have hr1q : ∀ d ∈ ((t.erase a3).erase a2).erase a1, q d ≤ q a1 := by
    intro d hd
    have hd1 := Finset.mem_erase.1 hd
    have hd2 := Finset.mem_erase.1 hd1.2
    have hd3 := Finset.mem_erase.1 hd2.2
    have hdt : d ∈ t := hd3.2
    by_cases hdn : d ∈ n
    · have hdn2 : d ∈ (n.erase a3).erase a2 := by
        apply Finset.mem_erase.2
        refine ⟨hd2.1, ?_⟩
        exact Finset.mem_erase.2 ⟨hd3.1, hdn⟩
      exact hmax1 d hdn2
    · have hdp : d ∈ p := Finset.mem_filter.2 ⟨hdt, by
        intro hfd
        exact hdn (Finset.mem_filter.2 ⟨hdt, hfd⟩)⟩
      exact hqle_of_pos ha1n hdp
  have hbound1 : -f a1 ≤ 210117 / 2500000 := by
    rw [hf a1 ha1t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha1t (r := ((t.erase a3).erase a2).erase a1) (k := 2)
      (C := 210117 / 2500000) hr1 (by rw [hr1card]) hr1q ?_
    intro u X Y hu hY0 hX hY
    exact SafeAgents.Rough.Cap4.FiveFiveFurtherM10.refine_negative_five_k2_le
      hu hY0 (by simpa using hX) hY
  -- Bound for a0 (two smaller entries: the two nonnegative entries).
  have hr0 : p ⊆ t.erase a0 := by
    intro d hd
    have hd' := Finset.mem_filter.1 hd
    apply Finset.mem_erase.2
    refine ⟨?_, hd'.1⟩
    intro hda
    exact hd'.2 (hda ▸ ha0'.2)
  have hr0q : ∀ d ∈ p, q d ≤ q a0 := fun d hd => hqle_of_pos ha0n hd
  have hbound0 : -f a0 ≤ 453609 / 5000000 := by
    rw [hf a0 ha0t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha0t (r := p) (k := 1) (C := 453609 / 5000000)
      hr0 (by rw [hp2']) hr0q ?_
    intro u X Y hu hY0 hX hY
    exact SafeAgents.Rough.Cap4.FiveFiveFurtherM10.refine_negative_five_k1_le
      hu hY0 (by simpa using hX) hY
  -- Split the negative sum along a3, a2, a1, a0.
  have hsplit3 : (∑ x ∈ n, -f x) = -f a3 + ∑ x ∈ n.erase a3, -f x :=
    (Finset.add_sum_erase n (fun x => -f x) ha3n).symm
  have hsplit2 : (∑ x ∈ n.erase a3, -f x) =
      -f a2 + ∑ x ∈ (n.erase a3).erase a2, -f x :=
    (Finset.add_sum_erase (n.erase a3) (fun x => -f x) ha2n3).symm
  have hsplit1 : (∑ x ∈ (n.erase a3).erase a2, -f x) =
      -f a1 + ∑ x ∈ ((n.erase a3).erase a2).erase a1, -f x :=
    (Finset.add_sum_erase ((n.erase a3).erase a2) (fun x => -f x) ha1n2).symm
  have hsplit0 : (∑ x ∈ ((n.erase a3).erase a2).erase a1, -f x) = -f a0 := by
    have hlast : (((n.erase a3).erase a2).erase a1) = {a0} := ha0eq
    rw [hlast]
    simp
  have htotal : (∑ x ∈ n, -f x) = -f a3 + -f a2 + -f a1 + -f a0 := by
    rw [hsplit3, hsplit2, hsplit1, hsplit0]
    ring
  rw [htotal]
  have hconst : (453609 / 5000000 : ℝ) + 210117 / 2500000 +
      784149 / 10000000 + 784149 / 10000000 = 207249 / 625000 := by
    norm_num
  linarith [hbound0, hbound1, hbound2, hbound3]

/-- The first six-action exponent-five absolute-coefficient cap, `9/5`. -/
lemma sum_abs_menuCoeff_five_le_sixFiveAbsCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 6) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ sixFiveAbsCap := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ sixFiveAbsCap
  have hf : ∀ a ∈ t, f a = menuCoeff t 5 q a := by
    intro a _
    rfl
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
  by_cases hp1 : p.card = 1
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
    have hfa : f a ≤ sixFivePositiveCap := by
      dsimp [f]
      exact menuCoeff_five_le_sixFivePositiveCap ht hcard hq hat
    have hcap : 2 * sixFivePositiveCap - 1 ≤ sixFiveAbsCap := by
      norm_num [sixFivePositiveCap, sixFiveAbsCap]
    linarith
  · have hp2 : 2 ≤ p.card := by omega
    have hn_le : n.card ≤ 4 := by omega
    have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * (1 / 10) := by
      calc
        (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, (1 / 10 : ℝ) := by
          apply sum_le_sum
          intro b hb
          have hb' := Finset.mem_filter.1 hb
          dsimp [f]
          exact SafeAgents.Rough.Cap4.FourFourFiveScalar.M10.neg_menuCoeff_five_le_one_tenth_any
            ht hq hb'.1
        _ = (n.card : ℝ) * (1 / 10) := by simp [nsmul_eq_mul]
    have hncardR : (n.card : ℝ) ≤ 4 := by exact_mod_cast hn_le
    have hmul : (n.card : ℝ) * (1 / 10 : ℝ) ≤ 4 * (1 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_right hncardR (by norm_num)
    rw [habs]
    have hcap : 1 + 2 * (4 * (1 / 10 : ℝ)) = sixFiveAbsCap := by
      norm_num [sixFiveAbsCap]
    linarith

/-- The explicit `9/5` cap as a canonical six-action menu bound. -/
lemma menuMeanBound_fin_six_five_nine_fifths :
    MenuMeanBound (Fin 6) 6 5 (9 / 5 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_sixFiveAbsCap ht hcard hq

/-- The same cap uniformly over all action types. -/
lemma universalMenuBound_six_five_nine_fifths :
    UniversalMenuBound 6 5 (9 / 5 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_sixFiveAbsCap ht hcard hq

/-- Upper bound for the six-action exponent-five sharp constant. -/
lemma sharpMenuConstant_six_five_le_nine_fifths :
    sharpMenuConstant 6 5 ≤ (9 / 5 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_six_five_nine_fifths

/-- Exact rational bracket using the audited symmetric exponent-five witness. -/
theorem sharpMenuConstant_six_five_bracket_nine_fifths :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 6 5 ∧
      sharpMenuConstant 6 5 ≤ (9 / 5 : ℝ) :=
  ⟨SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_five_47_26 (by norm_num),
    sharpMenuConstant_six_five_le_nine_fifths⟩

/-- The exact bracket has width below `1/2`. -/
lemma sharpMenuConstant_six_five_bracket_nine_fifths_width :
    0 < (9 / 5 : ℝ) - 646771187982277 / 488804488366149 ∧
      (9 / 5 : ℝ) - 646771187982277 / 488804488366149 < 1 / 2 := by
  constructor <;> norm_num

/-! ## Explicit six-entry symmetric witness -/

/-- The symmetric six-entry menu `(1,r,r,r,r,r)`. -/
noncomputable def sixFiveQ (r : ℝ) : Fin 6 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma sixFiveQ_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < sixFiveQ r i := by
  intro i
  fin_cases i <;> norm_num [sixFiveQ, hr]

/-- Common denominator of the six-entry exponent-five symmetric coefficients. -/
noncomputable def symDenSixFive (r : ℝ) : ℝ := (r ^ 5 + 5) * (r ^ 4 + 5)

/-- Distinguished exponent-five coefficient on `(1,r,r,r,r,r)`. -/
noncomputable def symZeroSixFive (r : ℝ) : ℝ :=
  (r ^ 9 + 25 * r ^ 5 - 20 * r ^ 4) / symDenSixFive r

/-- Common value of the other five exponent-five coefficients. -/
noncomputable def symOtherSixFive (r : ℝ) : ℝ :=
  (-4 * r ^ 5 + 5 * r ^ 4 + 5) / symDenSixFive r

/-- Absolute coefficient sum in the one-positive/five-negative sign regime. -/
noncomputable def symValueSixFive (r : ℝ) : ℝ :=
  (r ^ 9 + 45 * r ^ 5 - 45 * r ^ 4 - 25) / symDenSixFive r

lemma symDenSixFive_pos {r : ℝ} (hr : 0 < r) : 0 < symDenSixFive r := by
  unfold symDenSixFive
  positivity

/-- Exact formula for the exponent-five coefficients of `sixFiveQ r`. -/
lemma menuCoeff_sixFiveQ_apply {r : ℝ} (hr : 0 < r) (a : Fin 6) :
    menuCoeff (Finset.univ : Finset (Fin 6)) 5 (sixFiveQ r) a =
      if a = 0 then symZeroSixFive r else symOtherSixFive r := by
  fin_cases a <;>
    norm_num [sixFiveQ, symZeroSixFive, symOtherSixFive, symDenSixFive,
      menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_six,
      Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

lemma symZeroSixFive_nonneg {r : ℝ} (hr : (3 / 2 : ℝ) ≤ r) :
    0 ≤ symZeroSixFive r := by
  have hr0 : 0 < r := by linarith
  have hD := (symDenSixFive_pos hr0).le
  apply div_nonneg _ hD
  have h4 : 0 ≤ r ^ 4 := pow_nonneg hr0.le 4
  have h5 : 0 ≤ r ^ 5 := pow_nonneg hr0.le 5
  have hlin : 0 ≤ r ^ 5 + 25 * r - 20 := by linarith
  have hid : r ^ 9 + 25 * r ^ 5 - 20 * r ^ 4 =
      r ^ 4 * (r ^ 5 + 25 * r - 20) := by ring
  rw [hid]
  exact mul_nonneg h4 hlin

lemma symOtherSixFive_nonpos {r : ℝ} (hr : (3 / 2 : ℝ) ≤ r) :
    symOtherSixFive r ≤ 0 := by
  have hr0 : 0 < r := by linarith
  have hD := (symDenSixFive_pos hr0).le
  apply div_nonpos_of_nonpos_of_nonneg _ hD
  have h4 : (81 / 16 : ℝ) ≤ r ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) hr 4
    norm_num at h ⊢
    exact h
  have hlin : (1 : ℝ) ≤ 4 * r - 5 := by linarith
  have hprod : (81 / 16 : ℝ) ≤ r ^ 4 * (4 * r - 5) := by
    have h := mul_le_mul h4 hlin (by norm_num : (0 : ℝ) ≤ 1)
      (by positivity : (0 : ℝ) ≤ r ^ 4)
    norm_num at h ⊢
    exact h
  have hid : -4 * r ^ 5 + 5 * r ^ 4 + 5 = 5 - r ^ 4 * (4 * r - 5) := by
    ring
  rw [hid]
  linarith

/-- In the sign regime `r ≥ 3/2`, the absolute coefficient sum is
`symValueSixFive r`. -/
lemma coeffSum_sixFiveQ_of_three_halves_le {r : ℝ} (hr : (3 / 2 : ℝ) ≤ r) :
    (∑ a : Fin 6, |menuCoeff (Finset.univ : Finset (Fin 6)) 5 (sixFiveQ r) a|) =
      symValueSixFive r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenSixFive_pos hr0
  have hzero := symZeroSixFive_nonneg hr
  have hother := symOtherSixFive_nonpos hr
  have h0 : menuCoeff (Finset.univ : Finset (Fin 6)) 5 (sixFiveQ r) 0 =
      symZeroSixFive r := by
    simpa using menuCoeff_sixFiveQ_apply hr0 0
  have h1 : menuCoeff (Finset.univ : Finset (Fin 6)) 5 (sixFiveQ r) 1 =
      symOtherSixFive r := by
    simpa using menuCoeff_sixFiveQ_apply hr0 1
  have h2 : menuCoeff (Finset.univ : Finset (Fin 6)) 5 (sixFiveQ r) 2 =
      symOtherSixFive r := by
    simpa using menuCoeff_sixFiveQ_apply hr0 2
  have h3 : menuCoeff (Finset.univ : Finset (Fin 6)) 5 (sixFiveQ r) 3 =
      symOtherSixFive r := by
    simpa using menuCoeff_sixFiveQ_apply hr0 3
  have h4 : menuCoeff (Finset.univ : Finset (Fin 6)) 5 (sixFiveQ r) 4 =
      symOtherSixFive r := by
    simpa using menuCoeff_sixFiveQ_apply hr0 4
  have h5 : menuCoeff (Finset.univ : Finset (Fin 6)) 5 (sixFiveQ r) 5 =
      symOtherSixFive r := by
    simpa using menuCoeff_sixFiveQ_apply hr0 5
  rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5,
    abs_of_nonneg hzero, abs_of_nonpos hother]
  unfold symValueSixFive symZeroSixFive symOtherSixFive
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime gives a lower bound for the
sharp constant at every budget at least six. -/
theorem sixFiveQ_le_sharpMenuConstant {K : ℕ} (hK : 6 ≤ K) {r : ℝ}
    (hr : (3 / 2 : ℝ) ≤ r) :
    symValueSixFive r ≤ sharpMenuConstant K 5 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 5)
  intro d hd
  have h6 : MenuMeanBound (Fin 6) 6 5 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 6))) (by exact ⟨0, by simp⟩) (by simp)
    (q := sixFiveQ r) (fun a _ => sixFiveQ_pos (by linarith) a) h6
  rwa [coeffSum_sixFiveQ_of_three_halves_le hr] at hle

/-- The short rational symmetric witness ratio `2`. -/
noncomputable def sixFiveWitnessR : ℝ := 2

/-- Exact absolute-coefficient sum at `r = 2`. -/
noncomputable def sixFiveWitnessValue : ℝ := 1207 / 777

lemma sixFiveWitnessR_three_halves_le : (3 / 2 : ℝ) ≤ sixFiveWitnessR := by
  norm_num [sixFiveWitnessR]

lemma symValue_sixFiveWitnessR : symValueSixFive sixFiveWitnessR =
    sixFiveWitnessValue := by
  norm_num [symValueSixFive, symDenSixFive, sixFiveWitnessR, sixFiveWitnessValue]

/-- Exact rational absolute-coefficient-sum certificate at `r = 2`. -/
lemma coeffSum_sixFiveWitnessR :
    (∑ a : Fin 6, |menuCoeff (Finset.univ : Finset (Fin 6)) 5
      (sixFiveQ sixFiveWitnessR) a|) = sixFiveWitnessValue := by
  rw [coeffSum_sixFiveQ_of_three_halves_le sixFiveWitnessR_three_halves_le]
  exact symValue_sixFiveWitnessR

/-- The six-entry symmetric witness lower-bounds every sharp constant with
budget at least six. -/
theorem sixFiveWitnessValue_le_sharpMenuConstant {K : ℕ} (hK : 6 ≤ K) :
    sixFiveWitnessValue ≤ sharpMenuConstant K 5 := by
  have h := sixFiveQ_le_sharpMenuConstant hK (r := sixFiveWitnessR)
    sixFiveWitnessR_three_halves_le
  rwa [symValue_sixFiveWitnessR] at h

lemma sixFiveWitnessValue_pos : 0 < sixFiveWitnessValue := by
  norm_num [sixFiveWitnessValue]

/-- The explicit six-entry witness improves the previously audited lower bound. -/
lemma audited_lower_lt_sixFiveWitnessValue :
    (646771187982277 / 488804488366149 : ℝ) < sixFiveWitnessValue := by
  norm_num [sixFiveWitnessValue]

/-- Exact rational bracket using the explicit six-entry symmetric witness. -/
theorem sharpMenuConstant_six_five_bracket_symmetric :
    sixFiveWitnessValue ≤ sharpMenuConstant 6 5 ∧
      sharpMenuConstant 6 5 ≤ (9 / 5 : ℝ) :=
  ⟨sixFiveWitnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_six_five_le_nine_fifths⟩

/-- The explicit symmetric bracket has width below `1/4`. -/
lemma sharpMenuConstant_six_five_bracket_symmetric_width :
    0 < (9 / 5 : ℝ) - sixFiveWitnessValue ∧
      (9 / 5 : ℝ) - sixFiveWitnessValue < 1 / 4 := by
  constructor <;> norm_num [sixFiveWitnessValue]

end SafeAgents.Rough.Cap4.SixFiveFirstM8
