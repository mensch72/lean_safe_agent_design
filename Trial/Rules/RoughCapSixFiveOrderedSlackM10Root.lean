import Trial.Rules.RoughCapSixFiveOrderedSlackM1Refine

/-!
# Six-action exponent-five cap: ordered-slack remainder refinement

The `k = 2` ordered scalar ceiling is lowered by `10^-21`, from
`2101150703109532673/25000000000000000000` to
`84046028124381306919/1000000000000000000000`.  The other three scalar
bounds are imported unchanged from the audited M1Refine file.  New exact
square-plus-linear certificates use the rational tangency point
`21856375765424517853/12500000000000000000` for the boundary polynomial and `7183/5000` for its derivative;
all quotient and remainder coefficients are strictly positive.

The resulting cap is `826780355828373406419/500000000000000000000`,
strictly below the preceding cap
`41339017791418670321/25000000000000000000` by exactly
`1/500000000000000000000 = 2 * 10^-21`.
-/

namespace SafeAgents.Rough.Cap4.SixFiveOrderedSlackM10Root

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

noncomputable def sixFiveOrderedSlackM10RootNegativeSum : ℝ :=
  (326780355828373406419 / 1000000000000000000000 : ℝ)

noncomputable def sixFiveOrderedSlackM10RootAbsCap : ℝ :=
  (826780355828373406419 / 500000000000000000000 : ℝ)

lemma sixFiveOrderedSlackM10RootAbsCap_eq :
    sixFiveOrderedSlackM10RootAbsCap = 1 + 2 * sixFiveOrderedSlackM10RootNegativeSum := by
  norm_num [sixFiveOrderedSlackM10RootAbsCap, sixFiveOrderedSlackM10RootNegativeSum]

set_option maxHeartbeats 40000000 in
lemma orderedSlackM10Root_boundary_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (84046028124381306919 / 1000000000000000000000 : ℝ) * u ^ 9 +
      (5 * (84046028124381306919 / 1000000000000000000000 : ℝ) - 4) * u ^ 5 +
      ((84046028124381306919 / 1000000000000000000000 : ℝ) + 5) * u ^ 4 +
      (6 * (84046028124381306919 / 1000000000000000000000 : ℝ) - 8) * u +
      (3 * (84046028124381306919 / 1000000000000000000000 : ℝ) + 11) := by
  have hcert :
      (84046028124381306919 / 1000000000000000000000 : ℝ) * u ^ 9 +
      (5 * (84046028124381306919 / 1000000000000000000000 : ℝ) - 4) * u ^ 5 +
      ((84046028124381306919 / 1000000000000000000000 : ℝ) + 5) * u ^ 4 +
      (6 * (84046028124381306919 / 1000000000000000000000 : ℝ) - 8) * u +
      (3 * (84046028124381306919 / 1000000000000000000000 : ℝ) + 11) =
        ((84046028124381306919 / 1000000000000000000000 : ℝ) * u ^ 7 +
      (1836941572277915041575998387401587924907 / 6250000000000000000000000000000000000000 : ℝ) * u ^ 6 +
      (120446655788507497955341450118548188648615537100581734594013 / 156250000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 5 +
      (877509122867454666516093049259132149883493799469920743538209550105270408471363 / 488281250000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 4 +
      (1699824110484564770258246600416489936865651473173960573429086854539389696159934287506391032743639 / 4882812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 3 +
      (123149577125533499111908502038156396390340095774030634256997281135320685976840859029574094697074072227522851983061201 / 152587890625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 +
      (6706373971569127044538041336760341221522344790655545301389652821663488079170875166143994151882662195933658063377263889587785962970950057 / 3814697265625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u +
      (21937083375682633913301889737499787945721118262900318098199132394462714750110808211211343746738916261298267043933955197128167850929670882409161974938266803 / 5960464477539062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (u - (21856375765424517853 / 12500000000000000000 : ℝ)) ^ 2 +
        ((323698376618133106816705484744957480398880433893773474965812943370684622466149488550323635644964743542974462749949896780526544859975023499909359131756605631 / 596046447753906250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u +
      (1086461313950324384333445488766676768933493627884595481823149323799522666843246261078844730009650949793106307016504520986823432771601759648645646751798601774969978771551129973 / 931322574615478515625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 40000000 in
lemma orderedSlackM10Root_deriv_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (2 * (84046028124381306919 / 1000000000000000000000 : ℝ)) * u ^ 5 +
      (5 * (84046028124381306919 / 1000000000000000000000 : ℝ) - 4) * u +
      ((84046028124381306919 / 1000000000000000000000 : ℝ) + 5) := by
  have hcert :
      (2 * (84046028124381306919 / 1000000000000000000000 : ℝ)) * u ^ 5 +
      (5 * (84046028124381306919 / 1000000000000000000000 : ℝ) - 4) * u +
      ((84046028124381306919 / 1000000000000000000000 : ℝ) + 5) =
        ((84046028124381306919 / 500000000000000000000 : ℝ) * u ^ 3 +
      (603702620017430927599177 / 1250000000000000000000000 : ℝ) * u ^ 2 +
      (13009187758755619058834665173 / 12500000000000000000000000000 : ℝ) * u +
      (31148331890380537233203133312553 / 15625000000000000000000000000000 : ℝ)) * (u - (7183 / 5000 : ℝ)) ^ 2 +
        ((2851757472557358285606584068199 / 62500000000000000000000000000000000 : ℝ) * u +
      (378842064317608233385411675406638126583 / 390625000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma orderedSlackM10Root_cleared_poly_nonneg_k2 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (84046028124381306919 / 1000000000000000000000 : ℝ) * u * X ^ 2 +
      ((((84046028124381306919 / 1000000000000000000000 : ℝ)) - 4) * u + (((84046028124381306919 / 1000000000000000000000 : ℝ)) + 5)) * X +
      (((84046028124381306919 / 1000000000000000000000 : ℝ)) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := orderedSlackM10Root_boundary_poly_nonneg_k2 hu
  have hD := orderedSlackM10Root_deriv_poly_nonneg_k2 hu
  have hprod : 0 ≤ ((2 * (84046028124381306919 / 1000000000000000000000 : ℝ)) * u ^ 5 +
      (5 * (84046028124381306919 / 1000000000000000000000 : ℝ) - 4) * u +
      ((84046028124381306919 / 1000000000000000000000 : ℝ) + 5)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (84046028124381306919 / 1000000000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (84046028124381306919 / 1000000000000000000000 : ℝ) * u * X ^ 2 +
      ((((84046028124381306919 / 1000000000000000000000 : ℝ)) - 4) * u + (((84046028124381306919 / 1000000000000000000000 : ℝ)) + 5)) * X +
      (((84046028124381306919 / 1000000000000000000000 : ℝ)) + 1) =
      ((84046028124381306919 / 1000000000000000000000 : ℝ) * u ^ 9 +
      (5 * (84046028124381306919 / 1000000000000000000000 : ℝ) - 4) * u ^ 5 +
      ((84046028124381306919 / 1000000000000000000000 : ℝ) + 5) * u ^ 4 +
      (6 * (84046028124381306919 / 1000000000000000000000 : ℝ) - 8) * u +
      (3 * (84046028124381306919 / 1000000000000000000000 : ℝ) + 11)) +
        (((2 * (84046028124381306919 / 1000000000000000000000 : ℝ)) * u ^ 5 +
      (5 * (84046028124381306919 / 1000000000000000000000 : ℝ) - 4) * u +
      ((84046028124381306919 / 1000000000000000000000 : ℝ) + 5)) * v) +
        ((84046028124381306919 / 1000000000000000000000 : ℝ) * u * v ^ 2) := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma orderedSlackM10Root_negative_five_k2_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (84046028124381306919 / 1000000000000000000000 : ℝ) := by
  have hX0 : 0 ≤ X := by nlinarith [pow_nonneg hu 4]
  have huX : 0 ≤ u * X := mul_nonneg hu hX0
  have hdenX : 0 < 1 + X := by linarith
  have hdenY : 0 < 1 + Y := by linarith
  have hdenu : 0 < 1 + u * X := by linarith
  have hcompare : 5 / (1 + u * X) ≤ 5 / (1 + Y) :=
    div_le_div_of_nonneg_left (by norm_num) hdenY (by linarith)
  have hle : 4 / (1 + X) - 5 / (1 + Y) ≤
      4 / (1 + X) - 5 / (1 + u * X) := by linarith
  refine hle.trans ?_
  have hg : 4 / (1 + X) - 5 / (1 + u * X) =
      ((4 * u - 5) * X - 1) / ((1 + X) * (1 + u * X)) := by
    field_simp [hdenX.ne', hdenu.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hdenX hdenu)]
  have hpoly := orderedSlackM10Root_cleared_poly_nonneg_k2 hu hX
  have hdiff : (84046028124381306919 / 1000000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (84046028124381306919 / 1000000000000000000000 : ℝ) * u * X ^ 2 +
      ((((84046028124381306919 / 1000000000000000000000 : ℝ)) - 4) * u + (((84046028124381306919 / 1000000000000000000000 : ℝ)) + 5)) * X +
      (((84046028124381306919 / 1000000000000000000000 : ℝ)) + 1) := by ring
  have hnonneg : 0 ≤ (84046028124381306919 / 1000000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith

variable {A : Type} [DecidableEq A]

lemma sum_neg_menuCoeff_five_le_orderedSlackM10Root_of_four_neg_two_pos
    {t : Finset A} (ht : t.Nonempty) (hcard : t.card ≤ 6) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a)
    (hn4 : (t.filter fun a => f a < 0).card = 4)
    (hp2 : (t.filter fun a => ¬ f a < 0).card = 2) :
    (∑ x ∈ (t.filter fun a => f a < 0), -f x) ≤
      326780355828373406419 / 1000000000000000000000 := by
  classical
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ x ∈ n, -f x) ≤ 326780355828373406419 / 1000000000000000000000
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
  have hbound3 : -f a3 ≤ (7359801452367859707 / 100000000000000000000 : ℝ) := by
    rw [hf a3 ha3t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha3t (r := t.erase a3) (k := 4) (C := (7359801452367859707 / 100000000000000000000 : ℝ))
      (by intro d hd; exact hd) (by rw [ha3card]) hsmall3 ?_
    intro u X Y hu hY0 hX hY
    exact SafeAgents.Rough.Cap4.SixFiveOrderedSlackM1Refine.orderedSlackM1Refine_negative_five_k4_le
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
  have hbound2 : -f a2 ≤ (1568293895352202237 / 20000000000000000000 : ℝ) := by
    rw [hf a2 ha2t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha2t (r := (t.erase a3).erase a2) (k := 3)
      (C := (1568293895352202237 / 20000000000000000000 : ℝ)) hr2 (by rw [hr2card]) hr2q ?_
    intro u X Y hu hY0 hX hY
    exact SafeAgents.Rough.Cap4.SixFiveOrderedSlackM1Refine.orderedSlackM1Refine_negative_five_k3_le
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
  have hbound1 : -f a1 ≤ (84046028124381306919 / 1000000000000000000000 : ℝ) := by
    rw [hf a1 ha1t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha1t (r := ((t.erase a3).erase a2).erase a1) (k := 2)
      (C := (84046028124381306919 / 1000000000000000000000 : ℝ)) hr1 (by rw [hr1card]) hr1q ?_
    intro u X Y hu hY0 hX hY
    exact orderedSlackM10Root_negative_five_k2_le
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
  have hbound0 : -f a0 ≤ (4536080920635169529 / 50000000000000000000 : ℝ) := by
    rw [hf a0 ha0t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha0t (r := p) (k := 1) (C := (4536080920635169529 / 50000000000000000000 : ℝ))
      hr0 (by rw [hp2']) hr0q ?_
    intro u X Y hu hY0 hX hY
    exact SafeAgents.Rough.Cap4.SixFiveOrderedSlackM1Refine.orderedSlackM1Refine_negative_five_k1_le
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
  have hconst : ((4536080920635169529 / 50000000000000000000 : ℝ) : ℝ) + (84046028124381306919 / 1000000000000000000000 : ℝ) + (1568293895352202237 / 20000000000000000000 : ℝ) + (7359801452367859707 / 100000000000000000000 : ℝ) =
      326780355828373406419 / 1000000000000000000000 := by
    norm_num
  linarith [hbound0, hbound1, hbound2, hbound3]

lemma sum_abs_menuCoeff_five_le_orderedSlackM10Root {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 6) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ sixFiveOrderedSlackM10RootAbsCap := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ sixFiveOrderedSlackM10RootAbsCap
  have hf : ∀ a ∈ t, f a = menuCoeff t 5 q a := by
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
    have hfa : f a ≤ SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFivePositiveCap := by
      dsimp [f]
      exact SafeAgents.Rough.Cap4.SixFiveFirstM8.menuCoeff_five_le_sixFivePositiveCap
        ht hcard hq hat
    have hcap : 2 * SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFivePositiveCap - 1 ≤
        sixFiveOrderedSlackM10RootAbsCap := by
      norm_num [SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFivePositiveCap,
        sixFiveOrderedSlackM10RootAbsCap]
    linarith
  · have hp2 : 2 ≤ p.card := by omega
    have hn_le4 : n.card ≤ 4 := by omega
    have hp_two : ∃ b c, b ∈ p ∧ c ∈ p ∧ b ≠ c := by
      obtain ⟨b, hb⟩ := Finset.card_pos.1 (by omega : 0 < p.card)
      have hpe : (p.erase b).Nonempty := Finset.card_pos.1 (by
        rw [Finset.card_erase_of_mem hb]
        omega)
      obtain ⟨c, hc⟩ := hpe
      have hcb : c ≠ b := (Finset.mem_erase.1 hc).1
      exact ⟨b, c, hb, (Finset.mem_erase.1 hc).2, Ne.symm hcb⟩
    by_cases hn0 : n.card = 0
    · have nempty : n = ∅ := Finset.card_eq_zero.1 hn0
      rw [habs, nempty, Finset.sum_empty]
      have hcap : (1 : ℝ) ≤ sixFiveOrderedSlackM10RootAbsCap := by
        norm_num [sixFiveOrderedSlackM10RootAbsCap]
      linarith
    · by_cases hn1 : n.card = 1
      · obtain ⟨x, hnx⟩ := Finset.card_eq_one.1 hn1
        have hx : x ∈ n := by rw [hnx]; simp
        obtain ⟨b, c, hb, hc, hbc⟩ := hp_two
        have hneg_sum := SafeAgents.Rough.Cap4.SixFiveOrderedM4.sum_neg_menuCoeff_five_le_refined_of_ordered_one
          ht hq hf hn1 hn_mem hp_mem hx hb hc hbc
        rw [habs]
        have hcap : 1 + 2 * (453609/5000000 : ℝ) ≤ sixFiveOrderedSlackM10RootAbsCap := by
          norm_num [sixFiveOrderedSlackM10RootAbsCap]
        linarith
      · by_cases hn2 : n.card = 2
        · obtain ⟨x, y, hxy, hnxy⟩ := Finset.card_eq_two.1 hn2
          have hx : x ∈ n := by rw [hnxy]; simp
          have hy : y ∈ n := by rw [hnxy]; simp
          obtain ⟨b, c, hb, hc, hbc⟩ := hp_two
          have hneg_sum : (∑ a ∈ n, -f a) ≤ (873843/5000000 : ℝ) := by
            rcases le_total (q x) (q y) with hxyq | hyxq
            · exact SafeAgents.Rough.Cap4.SixFiveOrderedM4.sum_neg_menuCoeff_five_le_refined_of_ordered_two
                ht hq hf hn2 hn_mem hp_mem hx hy hb hc hxy hbc hxyq
            · exact SafeAgents.Rough.Cap4.SixFiveOrderedM4.sum_neg_menuCoeff_five_le_refined_of_ordered_two
                ht hq hf hn2 hn_mem hp_mem hy hx hb hc (Ne.symm hxy) hbc hyxq
          rw [habs]
          have hcap : 1 + 2 * (873843/5000000 : ℝ) ≤ sixFiveOrderedSlackM10RootAbsCap := by
            norm_num [sixFiveOrderedSlackM10RootAbsCap]
          linarith
        · by_cases hn3 : n.card = 3
          · obtain ⟨x, y, z, hxy, hxz, hyz, hnxyz⟩ := Finset.card_eq_three.1 hn3
            have hx : x ∈ n := by rw [hnxyz]; simp
            have hy : y ∈ n := by rw [hnxyz]; simp
            have hz : z ∈ n := by rw [hnxyz]; simp
            obtain ⟨b, c, hb, hc, hbc⟩ := hp_two
            have hordered (u v w : A) (hu : u ∈ n) (hv : v ∈ n) (hw : w ∈ n)
                (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
                (huvq : q u ≤ q v) (hvwq : q v ≤ q w) :
                (∑ a ∈ n, -f a) ≤ (506367/2000000 : ℝ) :=
              SafeAgents.Rough.Cap4.FiveFiveFurtherM10.sum_neg_menuCoeff_five_le_refined_of_ordered_three
                ht hq hf hn3 hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
            have hneg_sum : (∑ a ∈ n, -f a) ≤ (506367/2000000 : ℝ) := by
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
            have hcap : 1 + 2 * (506367/2000000 : ℝ) ≤ sixFiveOrderedSlackM10RootAbsCap := by
              norm_num [sixFiveOrderedSlackM10RootAbsCap]
            linarith
          · have hn4 : n.card = 4 := by omega
            have hp2eq : p.card = 2 := by omega
            have hneg_sum := sum_neg_menuCoeff_five_le_orderedSlackM10Root_of_four_neg_two_pos
              ht hcard hq hf (by simpa [n] using hn4) (by simpa [p] using hp2eq)
            rw [habs]
            have hcap : 1 + 2 * (326780355828373406419 / 1000000000000000000000 : ℝ) =
                sixFiveOrderedSlackM10RootAbsCap := by
              norm_num [sixFiveOrderedSlackM10RootAbsCap]
            linarith

/-- The canonical finite six-action menu bound with the further tightened cap. -/
lemma menuMeanBound_fin_six_five_orderedSlackM10Root :
    MenuMeanBound (Fin 6) 6 5 (826780355828373406419 / 500000000000000000000 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_orderedSlackM10Root ht hcard hq

/-- The further tightened cap uniformly over all action types. -/
lemma universalMenuBound_six_five_orderedSlackM10Root :
    UniversalMenuBound 6 5 (826780355828373406419 / 500000000000000000000 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_orderedSlackM10Root ht hcard hq

lemma sharpMenuConstant_six_five_le_orderedSlackM10Root :
    sharpMenuConstant 6 5 ≤ (826780355828373406419 / 500000000000000000000 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_six_five_orderedSlackM10Root

theorem sharpMenuConstant_six_five_bracket_orderedSlackM10Root :
    SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue ≤ sharpMenuConstant 6 5 ∧
      sharpMenuConstant 6 5 ≤ (826780355828373406419 / 500000000000000000000 : ℝ) :=
  ⟨SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_six_five_le_orderedSlackM10Root⟩

lemma sharpMenuConstant_six_five_bracket_orderedSlackM10Root_width :
    0 < (826780355828373406419 / 500000000000000000000 : ℝ) -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue ∧
      (826780355828373406419 / 500000000000000000000 : ℝ) -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue < 1 / 8 := by
  constructor <;>
    norm_num [SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue]

lemma sixFiveOrderedSlackM10RootAbsCap_lt_orderedSlackM1Refine :
    sixFiveOrderedSlackM10RootAbsCap <
      (41339017791418670321 / 25000000000000000000 : ℝ) := by
  norm_num [sixFiveOrderedSlackM10RootAbsCap]

lemma sixFiveOrderedSlackM10Root_gap_orderedSlackM1Refine :
    (41339017791418670321 / 25000000000000000000 : ℝ) -
        sixFiveOrderedSlackM10RootAbsCap =
      1 / 500000000000000000000 := by
  norm_num [sixFiveOrderedSlackM10RootAbsCap]

theorem sharpMenuConstant_six_five_lt_orderedSlackM1Refine_cap :
    sharpMenuConstant 6 5 < (41339017791418670321 / 25000000000000000000 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_six_five_le_orderedSlackM10Root
  norm_num

end SafeAgents.Rough.Cap4.SixFiveOrderedSlackM10Root
