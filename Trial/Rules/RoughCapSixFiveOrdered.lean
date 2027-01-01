import Trial.Rules.RoughCapSixFiveFirst

/-!
# Ordered six-action exponent-five negative bounds: cap `1033477 / 625000`

The audited six-action exponent-five cap `9 / 5` bounds every negative
coefficient by the universal `1 / 10` and uses at most four negative
coefficients.  Here we add the missing `k = 4` ordered scalar bound
`735981 / 10000000` and use the ordered `k = 4, 3, 2, 1` bounds in the
four-negative/two-positive case.  Their sum is `408477 / 1250000`, so the
absolute-coefficient cap becomes

`1 + 2 * (408477 / 1250000) = 1033477 / 625000`,

strictly below `9 / 5`.
-/

namespace SafeAgents.Rough.Cap4.SixFiveOrderedM4

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

/-- Ordered scalar bound for four smaller entries. -/
noncomputable def orderedNegK4Cap : ℝ := 735981 / 10000000

/-- New six-action exponent-five absolute-coefficient cap. -/
noncomputable def sixFiveOrderedAbsCap : ℝ := 1033477 / 625000

set_option maxHeartbeats 1000000 in
lemma refine_negative_boundary_poly_nonneg_k4 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ((735981/10000000 : ℝ)) * u ^ 9 + ((-33376171/10000000 : ℝ)) * u ^ 5 + ((50735981/10000000 : ℝ)) * u ^ 4 + ((-7264019/500000 : ℝ)) * u + ((42735981/2000000 : ℝ)) := by
  have hcert :
      ((735981/10000000 : ℝ)) * u ^ 9 + ((-33376171/10000000 : ℝ)) * u ^ 5 + ((50735981/10000000 : ℝ)) * u ^ 4 + ((-7264019/500000 : ℝ)) * u + ((42735981/2000000 : ℝ)) =
        (((735981/10000000 : ℝ)) * u ^ 7 + ((13152802560777/50000000000000 : ℝ)) * u ^ 6 + ((705165820324636133727/1000000000000000000000 : ℝ)) * u ^ 5 + ((4200700293140850109420954353/2500000000000000000000000000 : ℝ)) * u ^ 4 + ((8318864420654429784924677494122301/20000000000000000000000000000000000 : ℝ)) * u ^ 3 + ((596923420293929593764021243054179360440651/500000000000000000000000000000000000000000 : ℝ)) * u ^ 2 + ((29386490695437383047685019391915578941980106346723/10000000000000000000000000000000000000000000000000 : ℝ)) * u + ((83631476998165087562807286655027452199266098884961328513/12500000000000000000000000000000000000000000000000000000 : ℝ))) * (u - (17871117/10000000 : ℝ)) ^ 2 +
        (((4532708036647420593804478811673184925905760420980981331189/1000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * u + ((32712939080937704620229901921709628465722424949186625317278403543/1250000000000000000000000000000000000000000000000000000000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 1000000 in
lemma refine_negative_deriv_poly_nonneg_k4 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ((735981/5000000 : ℝ)) * u ^ 5 + ((-33376171/10000000 : ℝ)) * u + ((50735981/10000000 : ℝ)) := by
  have hcert :
      ((735981/5000000 : ℝ)) * u ^ 5 + ((-33376171/10000000 : ℝ)) * u + ((50735981/10000000 : ℝ)) =
        (((735981/5000000 : ℝ)) * u ^ 3 + ((53726613/125000000 : ℝ)) * u ^ 2 + ((11766128247/12500000000 : ℝ)) * u + ((286309120677/156250000000 : ℝ))) * (u - (73/50 : ℝ)) ^ 2 +
        (((40458934421/6250000000000 : ℝ)) * u + ((456132953724767/390625000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

lemma refine_negative_cleared_poly_nonneg_k4 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 4 ≤ X) :
    0 ≤ (735981/10000000 : ℝ) * u * X ^ 2 +
      (((735981/10000000 : ℝ) - 4) * u + ((735981/10000000 : ℝ) + 5)) * X +
      ((735981/10000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 4)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_negative_boundary_poly_nonneg_k4 hu
  have hD := refine_negative_deriv_poly_nonneg_k4 hu
  have hprod : 0 ≤ (((735981/5000000 : ℝ)) * u ^ 5 +
        ((-33376171/10000000 : ℝ)) * u +
        (50735981/10000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (735981/10000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (735981/10000000 : ℝ) * u * X ^ 2 +
      (((735981/10000000 : ℝ) - 4) * u + ((735981/10000000 : ℝ) + 5)) * X +
      ((735981/10000000 : ℝ) + 1) =
      (((735981/10000000 : ℝ)) * u ^ 9 +
        ((-33376171/10000000 : ℝ)) * u ^ 5 +
        ((50735981/10000000 : ℝ)) * u ^ 4 +
        ((-7264019/500000 : ℝ)) * u +
        (42735981/2000000 : ℝ)) +
        (((735981/5000000 : ℝ)) * u ^ 5 +
        ((-33376171/10000000 : ℝ)) * u +
        (50735981/10000000 : ℝ)) * v +
        (735981/10000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_negative_five_k4_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 4 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (735981/10000000 : ℝ) := by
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
  have hpoly := refine_negative_cleared_poly_nonneg_k4 hu hX
  have hdiff : (735981/10000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (735981/10000000 : ℝ) * u * X ^ 2 +
        (((735981/10000000 : ℝ) - 4) * u + ((735981/10000000 : ℝ) + 5)) * X +
        ((735981/10000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (735981/10000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

variable {A : Type} [DecidableEq A]

/-- In the four-negative/two-nonnegative case, order the negative entries by
`q`.  The largest two use the compiled `k = 3` scalar bound, the third uses
`k = 2`, and the smallest uses `k = 1`; their sum is `408477/1250000`. -/
lemma sum_neg_menuCoeff_five_le_408477_1250000_of_four_neg_two_pos
    {t : Finset A} (ht : t.Nonempty) (hcard : t.card ≤ 6) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a)
    (hn4 : (t.filter fun a => f a < 0).card = 4)
    (hp2 : (t.filter fun a => ¬ f a < 0).card = 2) :
    (∑ x ∈ (t.filter fun a => f a < 0), -f x) ≤ 408477 / 1250000 := by
  classical
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ x ∈ n, -f x) ≤ 408477 / 1250000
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
  have hbound3 : -f a3 ≤ 735981 / 10000000 := by
    rw [hf a3 ha3t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha3t (r := t.erase a3) (k := 4) (C := 735981 / 10000000)
      (by intro d hd; exact hd) (by rw [ha3card]) hsmall3 ?_
    intro u X Y hu hY0 hX hY
    exact refine_negative_five_k4_le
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
      784149 / 10000000 + 735981 / 10000000 = 408477 / 1250000 := by
    norm_num
  linarith [hbound0, hbound1, hbound2, hbound3]

/-- Ordered sum of one negative exponent-five coefficient with two positive
entries, using the `k = 1` bound. -/
lemma sum_neg_menuCoeff_five_le_refined_of_ordered_one {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a) {n p : Finset A}
    (hn_card : n.card = 1) (hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0)
    (hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a) {x b c : A}
    (hx : x ∈ n) (hb : b ∈ p) (hc : c ∈ p) (hbc : b ≠ c) :
    (∑ a ∈ n, -f a) ≤ (453609/5000000 : ℝ) := by
  classical
  have hx' := hn_mem x hx
  have hb' := hp_mem b hb
  have hc' := hp_mem c hc
  have hx_t : x ∈ t := hx'.1
  have hb_t : b ∈ t := hb'.1
  have hc_t : c ∈ t := hc'.1
  have hx_neg : f x < 0 := hx'.2
  have hb0 : 0 ≤ f b := hb'.2
  have hc0 : 0 ≤ f c := hc'.2
  have hne_of_neg_nonneg {u v : A} (hu : f u < 0) (hv : 0 ≤ f v) : v ≠ u := by
    intro h
    subst v
    exact (not_lt_of_ge hv) hu
  have hbx : b ≠ x := hne_of_neg_nonneg hx_neg hb0
  have hcx : c ≠ x := hne_of_neg_nonneg hx_neg hc0
  have hbq : q b ≤ q x :=
    SafeAgents.Rough.Cap4.FiveFiveRefined.M1.le_of_menuCoeff_five_neg_of_nonneg ht hq hx_t hb_t
      (by rw [← hf x hx_t]; exact hx_neg)
      (by rw [← hf b hb_t]; exact hb0)
  have hcq : q c ≤ q x :=
    SafeAgents.Rough.Cap4.FiveFiveRefined.M1.le_of_menuCoeff_five_neg_of_nonneg ht hq hx_t hc_t
      (by rw [← hf x hx_t]; exact hx_neg)
      (by rw [← hf c hc_t]; exact hc0)
  have hx_bound_menu : -menuCoeff t 5 q x ≤ (453609/5000000 : ℝ) := by
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := (453609/5000000 : ℝ)) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact Finset.mem_erase.2 ⟨hbx, hb_t⟩
      · exact Finset.mem_erase.2 ⟨hcx, hc_t⟩
    · rw [Finset.card_pair hbc]
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact hbq
      · exact hcq
    · intro u X Y hu hY0 hX hY
      exact SafeAgents.Rough.Cap4.FiveFiveFurtherM10.refine_negative_five_k1_le hu hY0 hX hY
  have hx_bound : -f x ≤ (453609/5000000 : ℝ) := by
    rw [hf x hx_t]; exact hx_bound_menu
  have hsub : ({x} : Finset A) ⊆ n := by
    intro d hd
    simp only [Finset.mem_singleton] at hd
    rwa [hd]
  have hcard_single : ({x} : Finset A).card = 1 := by simp
  have hn_eq : n = {x} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  rw [hn_eq, Finset.sum_singleton]
  exact hx_bound

/-- Ordered sum of two negative exponent-five coefficients with two positive
entries, using the `k = 1, 2` bounds. -/
lemma sum_neg_menuCoeff_five_le_refined_of_ordered_two {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a) {n p : Finset A}
    (hn_card : n.card = 2) (hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0)
    (hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a) {x y b c : A}
    (hx : x ∈ n) (hy : y ∈ n) (hb : b ∈ p) (hc : c ∈ p)
    (hxy : x ≠ y) (hbc : b ≠ c) (hxyq : q x ≤ q y) :
    (∑ a ∈ n, -f a) ≤ (873843/5000000 : ℝ) := by
  classical
  have hx' := hn_mem x hx
  have hy' := hn_mem y hy
  have hb' := hp_mem b hb
  have hc' := hp_mem c hc
  have hx_t : x ∈ t := hx'.1
  have hy_t : y ∈ t := hy'.1
  have hb_t : b ∈ t := hb'.1
  have hc_t : c ∈ t := hc'.1
  have hx_neg : f x < 0 := hx'.2
  have hy_neg : f y < 0 := hy'.2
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
  have hbq : ∀ u ∈ n, q b ≤ q u := by
    intro u hu
    have hu' := hn_mem u hu
    exact SafeAgents.Rough.Cap4.FiveFiveRefined.M1.le_of_menuCoeff_five_neg_of_nonneg ht hq hu'.1 hb_t
      (by rw [← hf u hu'.1]; exact hu'.2)
      (by rw [← hf b hb_t]; exact hb0)
  have hcq : ∀ u ∈ n, q c ≤ q u := by
    intro u hu
    have hu' := hn_mem u hu
    exact SafeAgents.Rough.Cap4.FiveFiveRefined.M1.le_of_menuCoeff_five_neg_of_nonneg ht hq hu'.1 hc_t
      (by rw [← hf u hu'.1]; exact hu'.2)
      (by rw [← hf c hc_t]; exact hc0)
  have hx_bound_menu : -menuCoeff t 5 q x ≤ (453609/5000000 : ℝ) := by
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := (453609/5000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact SafeAgents.Rough.Cap4.FiveFiveFurtherM10.refine_negative_five_k1_le hu hY0 hX hY
  have hcard_bcx : ({b, c, x} : Finset A).card = 3 :=
    Finset.card_triple_eq_three_iff.2 ⟨hbc, hbx, hcx⟩
  have hy_bound_menu : -menuCoeff t 5 q y ≤ (210117/2500000 : ℝ) := by
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := (210117/2500000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact SafeAgents.Rough.Cap4.FiveFiveFurtherM10.refine_negative_five_k2_le hu hY0 hX hY
  have hx_bound : -f x ≤ (453609/5000000 : ℝ) := by
    rw [hf x hx_t]; exact hx_bound_menu
  have hy_bound : -f y ≤ (210117/2500000 : ℝ) := by
    rw [hf y hy_t]; exact hy_bound_menu
  have hsub : ({x, y} : Finset A) ⊆ n := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> assumption
  have hcard_xy : ({x, y} : Finset A).card = 2 := Finset.card_pair hxy
  have hn_eq : n = {x, y} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hsum : (∑ a ∈ ({x, y} : Finset A), -f a) = -f x + -f y := by
    rw [Finset.sum_pair hxy]
  rw [hn_eq, hsum]
  have hconst : (453609/5000000 : ℝ) + 210117/2500000 = 873843/5000000 := by norm_num
  linarith

/-- The refined six-action exponent-five absolute-coefficient cap
`1033477 / 625000`. -/
lemma sum_abs_menuCoeff_five_le_ordered {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 6) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ sixFiveOrderedAbsCap := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ sixFiveOrderedAbsCap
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
        sixFiveOrderedAbsCap := by
      norm_num [SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFivePositiveCap,
        sixFiveOrderedAbsCap]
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
      have hcap : (1 : ℝ) ≤ sixFiveOrderedAbsCap := by
        norm_num [sixFiveOrderedAbsCap]
      linarith
    · by_cases hn1 : n.card = 1
      · obtain ⟨x, hnx⟩ := Finset.card_eq_one.1 hn1
        have hx : x ∈ n := by rw [hnx]; simp
        obtain ⟨b, c, hb, hc, hbc⟩ := hp_two
        have hneg_sum := sum_neg_menuCoeff_five_le_refined_of_ordered_one
          ht hq hf hn1 hn_mem hp_mem hx hb hc hbc
        rw [habs]
        have hcap : 1 + 2 * (453609/5000000 : ℝ) ≤ sixFiveOrderedAbsCap := by
          norm_num [sixFiveOrderedAbsCap]
        linarith
      · by_cases hn2 : n.card = 2
        · obtain ⟨x, y, hxy, hnxy⟩ := Finset.card_eq_two.1 hn2
          have hx : x ∈ n := by rw [hnxy]; simp
          have hy : y ∈ n := by rw [hnxy]; simp
          obtain ⟨b, c, hb, hc, hbc⟩ := hp_two
          have hneg_sum : (∑ a ∈ n, -f a) ≤ (873843/5000000 : ℝ) := by
            rcases le_total (q x) (q y) with hxyq | hyxq
            · exact sum_neg_menuCoeff_five_le_refined_of_ordered_two
                ht hq hf hn2 hn_mem hp_mem hx hy hb hc hxy hbc hxyq
            · exact sum_neg_menuCoeff_five_le_refined_of_ordered_two
                ht hq hf hn2 hn_mem hp_mem hy hx hb hc (Ne.symm hxy) hbc hyxq
          rw [habs]
          have hcap : 1 + 2 * (873843/5000000 : ℝ) ≤ sixFiveOrderedAbsCap := by
            norm_num [sixFiveOrderedAbsCap]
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
            have hcap : 1 + 2 * (506367/2000000 : ℝ) ≤ sixFiveOrderedAbsCap := by
              norm_num [sixFiveOrderedAbsCap]
            linarith
          · have hn4 : n.card = 4 := by omega
            have hp2eq : p.card = 2 := by omega
            have hneg_sum := sum_neg_menuCoeff_five_le_408477_1250000_of_four_neg_two_pos
              ht hcard hq hf (by simpa [n] using hn4) (by simpa [p] using hp2eq)
            rw [habs]
            have hcap : 1 + 2 * (408477/1250000 : ℝ) = sixFiveOrderedAbsCap := by
              norm_num [sixFiveOrderedAbsCap]
            linarith

/-- The canonical finite six-action menu bound with cap `1033477 / 625000`. -/
lemma menuMeanBound_fin_six_five_ordered :
    MenuMeanBound (Fin 6) 6 5 (1033477 / 625000 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_ordered ht hcard hq

/-- The same refined cap uniformly over all action types. -/
lemma universalMenuBound_six_five_ordered :
    UniversalMenuBound 6 5 (1033477 / 625000 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_ordered ht hcard hq

/-- Upper bound for the six-action exponent-five sharp constant. -/
lemma sharpMenuConstant_six_five_le_ordered :
    sharpMenuConstant 6 5 ≤ (1033477 / 625000 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_six_five_ordered

/-- The new six-action exponent-five cap strictly improves `9 / 5`. -/
lemma sharpMenuConstant_six_five_lt_nine_fifths_ordered :
    sharpMenuConstant 6 5 < (9 / 5 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_six_five_le_ordered
  norm_num

/-- Exact rational bracket using the audited symmetric six-action witness. -/
theorem sharpMenuConstant_six_five_bracket_ordered :
    SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue ≤ sharpMenuConstant 6 5 ∧
      sharpMenuConstant 6 5 ≤ (1033477 / 625000 : ℝ) :=
  ⟨SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_six_five_le_ordered⟩

/-- The refined bracket has width below `1/8`, hence below the previous `1/4`. -/
lemma sharpMenuConstant_six_five_bracket_ordered_width :
    0 < (1033477 / 625000 : ℝ) -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue ∧
      (1033477 / 625000 : ℝ) -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue < 1 / 8 := by
  constructor <;>
    norm_num [SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue]

/-- The refined cap itself is strictly below `9 / 5`. -/
lemma sixFiveOrderedAbsCap_lt_nine_fifths :
    (1033477 / 625000 : ℝ) < 9 / 5 := by
  norm_num

end SafeAgents.Rough.Cap4.SixFiveOrderedM4
