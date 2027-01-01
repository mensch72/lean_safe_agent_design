import Trial.Rules.RoughCapSixFourTightenM10
import Trial.Rules.RoughCapFiveFourTightenM13

/-!
# Six-action exponent-four cap tightened to `820512481343 / 500000000000`

The four ordered scalar caps are `89544073589 / 1000000000000`,
`82548602778 / 1000000000000`, `76695692896 / 1000000000000`, and
`71724112080 / 1000000000000`.  The first three are reused from
`RoughCapFiveFourTightenM13.lean`; the last has a new exact
quotient-plus-remainder certificate centered at `609377 / 287898`.
Their sum is `320512481343 / 1000000000000`, giving the aggregate cap
above, strictly below `820512503 / 500000000` by
`21657 / 500000000000`.
-/

namespace SafeAgents.Rough.Cap4.SixFourTightenM11

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveFourMaxRatioM9
open SafeAgents.Rough.Cap4.SixFourFirstCapM5
open SafeAgents.Rough.Cap4.SixFourSymmetricMax
open SafeAgents.Rough.Cap4.SixFourCap8219_5000M7
open SafeAgents.Rough.Cap4.SixFourSymOrderedM7
open SafeAgents.Rough.Cap4.SixFourSymOrderedM8

variable {A : Type} [DecidableEq A]

set_option maxHeartbeats 8000000

/-- Boundary certificate for the tightened five-smaller-entry scalar bound. -/
lemma tighter_five_boundary_poly_nonneg_m11 {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ (896551401 / 12500000000 : ℝ) * u ^ 7 +
      (-29431037391 / 12500000000 : ℝ) * u ^ 4 +
      (50896551401 / 12500000000 : ℝ) * u ^ 3 +
      (-6603448599 / 625000000 : ℝ) * u +
      (43396551401 / 2500000000 : ℝ) := by
  have hu0 : 0 ≤ u := by linarith
  have hcert :
      (896551401 / 12500000000 : ℝ) * u ^ 7 +
      (-29431037391 / 12500000000 : ℝ) * u ^ 4 +
      (50896551401 / 12500000000 : ℝ) * u ^ 3 +
      (-6603448599 / 625000000 : ℝ) * u +
      (43396551401 / 2500000000 : ℝ) =
        ((896551401 / 12500000000 : ℝ) * u ^ 5 +
      (182112601029059 / 599787500000000 : ℝ) * u ^ 4 +
      (110975230477284886243 / 115118414450000000000 : ℝ) * u ^ 3 +
      (1820181714644072097465661 / 4971354192498915000000000 : ℝ) * u ^ 2 +
      (37290866320585230143169788549711 / 28624858586241052613400000000000 : ℝ) * u +
      (5321709164711970005926019328852819119 / 1373506589543604427548772200000000000 : ℝ)) * (u - (609377 / 287898 : ℝ)) ^ 2 +
        (291558751853787634652310206511397 / 2372578800698547764894618513013600000000000 : ℝ) * (u - 1) + (598656227325163610555208712579940971 / 5692172429695920870146924005496578440000000000 : ℝ) := by
    ring
  rw [hcert]
  have hQ : 0 ≤ ((896551401 / 12500000000 : ℝ) * u ^ 5 +
      (182112601029059 / 599787500000000 : ℝ) * u ^ 4 +
      (110975230477284886243 / 115118414450000000000 : ℝ) * u ^ 3 +
      (1820181714644072097465661 / 4971354192498915000000000 : ℝ) * u ^ 2 +
      (37290866320585230143169788549711 / 28624858586241052613400000000000 : ℝ) * u +
      (5321709164711970005926019328852819119 / 1373506589543604427548772200000000000 : ℝ)) := by positivity
  have hsq : 0 ≤ (u - (609377 / 287898 : ℝ)) ^ 2 := sq_nonneg _
  have hlin : 0 ≤ (291558751853787634652310206511397 / 2372578800698547764894618513013600000000000 : ℝ) * (u - 1) + (598656227325163610555208712579940971 / 5692172429695920870146924005496578440000000000 : ℝ) := by
    have hs : 0 ≤ (291558751853787634652310206511397 / 2372578800698547764894618513013600000000000 : ℝ) := by norm_num
    have ht : 0 ≤ (598656227325163610555208712579940971 / 5692172429695920870146924005496578440000000000 : ℝ) := by norm_num
    have hu1 : 0 ≤ u - 1 := by linarith
    nlinarith [mul_nonneg hs hu1]
  have hprod := mul_nonneg hQ hsq
  linarith

/-- The cleared polynomial is increasing above the boundary `X = u ^ 3 + 4`. -/
lemma tighter_five_deriv_poly_nonneg_m11 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (896551401 / 6250000000 : ℝ) * u ^ 4 +
      (-29431037391 / 12500000000 : ℝ) * u +
      (50896551401 / 12500000000 : ℝ) := by
  have hcert :
      (896551401 / 6250000000 : ℝ) * u ^ 4 +
      (-29431037391 / 12500000000 : ℝ) * u +
      (50896551401 / 12500000000 : ℝ) =
        ((896551401 / 6250000000 : ℝ) * u ^ 2 +
      (298850467 / 625000000 : ℝ) * u +
      (298850467 / 250000000 : ℝ)) * (u - (5 / 3 : ℝ)) ^ 2 +
        (33971130481 / 112500000000 : ℝ) * u + (84505878859 / 112500000000 : ℝ) := by
    ring
  rw [hcert]
  positivity

lemma tighter_five_cleared_poly_nonneg_m11 {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 4 ≤ X) :
    0 ≤ (896551401 / 12500000000 : ℝ) * u * X ^ 2 +
      (((-36603448599 / 12500000000 : ℝ) * u + (50896551401 / 12500000000 : ℝ)) * X) + (13396551401 / 12500000000 : ℝ) := by
  let v : ℝ := X - (u ^ 3 + 4)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := tighter_five_boundary_poly_nonneg_m11 hu
  have hD := tighter_five_deriv_poly_nonneg_m11 hu0
  have hprod : 0 ≤ ((896551401 / 6250000000 : ℝ) * u ^ 4 +
      (-29431037391 / 12500000000 : ℝ) * u +
      (50896551401 / 12500000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (896551401 / 12500000000 : ℝ) * u * v ^ 2 := by positivity
  have hid :
      (896551401 / 12500000000 : ℝ) * u * X ^ 2 +
        (((-36603448599 / 12500000000 : ℝ) * u + (50896551401 / 12500000000 : ℝ)) * X) + (13396551401 / 12500000000 : ℝ) =
      ((896551401 / 12500000000 : ℝ) * u ^ 7 +
      (-29431037391 / 12500000000 : ℝ) * u ^ 4 +
      (50896551401 / 12500000000 : ℝ) * u ^ 3 +
      (-6603448599 / 625000000 : ℝ) * u +
      (43396551401 / 2500000000 : ℝ)) + ((896551401 / 6250000000 : ℝ) * u ^ 4 +
      (-29431037391 / 12500000000 : ℝ) * u +
      (50896551401 / 12500000000 : ℝ)) * v + (896551401 / 12500000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

/-- Tightened negative scalar estimate for five reciprocal ratios at least one. -/
lemma tighter_normalized_neg_four_five_max_le_71724112080_1000000000000_m11
    {u X Y : ℝ} (hu : 1 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 3 + 4 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ (71724112080 / 1000000000000 : ℝ) := by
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
  have hpoly := tighter_five_cleared_poly_nonneg_m11 hu hX
  nlinarith [hpoly]

lemma sum_neg_menuCoeff_four_le_320512481343_1000000000000_of_four_neg_two_pos
    {t : Finset A} (ht : t.Nonempty) (hcard : t.card ≤ 6) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 4 q a)
    (hn4 : (t.filter fun a => f a < 0).card = 4)
    (hp2 : (t.filter fun a => ¬ f a < 0).card = 2) :
    (∑ x ∈ (t.filter fun a => f a < 0), -f x) ≤ 320512481343 / 1000000000000 := by
  classical
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ x ∈ n, -f x) ≤ 320512481343 / 1000000000000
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
    have hxneg : menuCoeff t 4 q x < 0 := by
      rw [← hf x hx'.1]
      exact hx'.2
    have hbnonneg : 0 ≤ menuCoeff t 4 q b := by
      rw [← hf b hb'.1]
      exact le_of_not_gt hb'.2
    exact SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.le_of_menuCoeff_four_neg_of_nonneg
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
  have hbound3 : -f a3 ≤ 71724112080 / 1000000000000 := by
    rw [hf a3 ha3t]
    exact neg_menuCoeff_four_le_of_smaller_card ht hq ha3t 5 (by norm_num)
      (t.erase a3) (by intro d hd; exact hd) ha3card hsmall3
      (fun u X Y hu hY0 hX hY =>
        tighter_normalized_neg_four_five_max_le_71724112080_1000000000000_m11 hu hY0
          (by norm_num at hX ⊢; exact hX) hY)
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
  have hbound2 : -f a2 ≤ 76695692896 / 1000000000000 := by
    rw [hf a2 ha2t]
    exact neg_menuCoeff_four_le_of_smaller_card ht hq ha2t 4 (by norm_num)
      ((t.erase a3).erase a2) hr2 hr2card hr2q
      (fun u X Y hu hY0 hX hY =>
        SafeAgents.Rough.Cap4.FiveFourTightenM13.normalized_neg_four_four_max_le_76695692896_1000000000000_m13 hu hY0
          (by norm_num at hX ⊢; exact hX) hY)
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
  have hbound1 : -f a1 ≤ 82548602778 / 1000000000000 := by
    rw [hf a1 ha1t]
    exact neg_menuCoeff_four_le_of_smaller_card ht hq ha1t 3 (by norm_num)
      (((t.erase a3).erase a2).erase a1) hr1 hr1card hr1q
      (fun u X Y hu hY0 hX hY =>
        SafeAgents.Rough.Cap4.FiveFourTightenM13.normalized_neg_four_three_max_le_82548602778_1000000000000_m13 hu hY0
          (by norm_num at hX ⊢; exact hX) hY)
  -- Bound for a0 (two smaller entries: the two nonnegative entries).
  have hr0 : p ⊆ t.erase a0 := by
    intro d hd
    have hd' := Finset.mem_filter.1 hd
    apply Finset.mem_erase.2
    refine ⟨?_, hd'.1⟩
    intro hda
    exact hd'.2 (hda ▸ ha0'.2)
  have hr0q : ∀ d ∈ p, q d ≤ q a0 := fun d hd => hqle_of_pos ha0n hd
  have hbound0 : -f a0 ≤ 89544073589 / 1000000000000 := by
    rw [hf a0 ha0t]
    exact neg_menuCoeff_four_le_of_smaller_card ht hq ha0t 2 (by norm_num)
      p hr0 hp2' hr0q
      (fun u X Y hu hY0 hX hY =>
        SafeAgents.Rough.Cap4.FiveFourTightenM13.normalized_neg_four_two_max_le_89544073589_1000000000000_m13 hu hY0
          (by norm_num at hX ⊢; exact hX) hY)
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
  linarith [hbound0, hbound1, hbound2, hbound3]

/-! ## Assembly of the `820512481343 / 500000000000` six-action cap -/

/-- The improved six-action absolute-coefficient cap. -/
noncomputable def sixAbsCapTightenM11 : ℝ := 820512481343 / 500000000000

/-- Ordered sign-case estimate for the absolute coefficient sum on at most six
actions, with the four-negative/two-nonnegative case bounded by `320512481343 / 1000000000000`. -/
lemma sum_abs_menuCoeff_four_le_sixAbsCapTightenM11 {t : Finset A}
    (ht : t.Nonempty) (hcard : t.card ≤ 6) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ sixAbsCapTightenM11 := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 4 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ sixAbsCapTightenM11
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
          have hb' := Finset.mem_filter.1 hb
          dsimp [f]
          exact SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.neg_menuCoeff_four_le_three_twentyEighth_any
            ht hq hb'.1
        _ = (n.card : ℝ) * (3 / 28) := by simp [nsmul_eq_mul]
    have hncardR : (n.card : ℝ) ≤ 2 := by exact_mod_cast hn2
    have hmul : (n.card : ℝ) * (3 / 28 : ℝ) ≤ 2 * (3 / 28 : ℝ) :=
      mul_le_mul_of_nonneg_right hncardR (by norm_num : (0 : ℝ) ≤ 3 / 28)
    rw [habs]
    have hcap : 1 + 2 * (2 * (3 / 28 : ℝ)) ≤ sixAbsCapTightenM11 := by
      norm_num [sixAbsCapTightenM11]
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
      have hfa : f a ≤ sixPositiveCap := by
        dsimp [f]
        exact menuCoeff_four_le_sixPositiveCap ht hcard hq hat
      have hcap : 2 * sixPositiveCap - 1 ≤ sixAbsCapTightenM11 := by
        norm_num [sixPositiveCap, sixAbsCapTightenM11]
      linarith
    · have hn_le : n.card ≤ 4 := by omega
      by_cases hn4 : n.card = 4
      · have hp_eq : p.card = 2 := by omega
        have hneg_sum : (∑ b ∈ n, -f b) ≤ 320512481343 / 1000000000000 := by
          exact sum_neg_menuCoeff_four_le_320512481343_1000000000000_of_four_neg_two_pos
            ht hcard hq (f := f) (fun a _ => rfl) hn4 hp_eq
        rw [habs]
        have hcap : 1 + 2 * (320512481343 / 1000000000000 : ℝ) ≤ sixAbsCapTightenM11 := by
          norm_num [sixAbsCapTightenM11]
        linarith
      · have hn3card : n.card = 3 := by omega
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
                intro h
                subst b
                exact (not_lt_of_ge hb_nonneg) hx_neg
              have hcx : c ≠ x := by
                intro h
                subst c
                exact (not_lt_of_ge hc_nonneg) hx_neg
              have hbq : q b ≤ q x :=
                SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.le_of_menuCoeff_four_neg_of_nonneg
                  ht hq hx_t hb_t (by simpa only [f] using hx_neg)
                  (by simpa only [f] using hb_nonneg)
              have hcq : q c ≤ q x :=
                SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.le_of_menuCoeff_four_neg_of_nonneg
                  ht hq hx_t hc_t (by simpa only [f] using hx_neg)
                  (by simpa only [f] using hc_nonneg)
              dsimp [f]
              exact SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.neg_menuCoeff_four_le_nine_hundredth_of_two_smaller
                ht hq hx_t hb_t hc_t hbx hcx hbc hbq hcq
            _ = (n.card : ℝ) * (9 / 100) := by simp [nsmul_eq_mul]
        have hncardR : (n.card : ℝ) = 3 := by exact_mod_cast hn3card
        have hmul : (n.card : ℝ) * (9 / 100 : ℝ) = 27 / 100 := by
          rw [hncardR]
          norm_num
        rw [habs]
        have hcap : 1 + 2 * (27 / 100 : ℝ) ≤ sixAbsCapTightenM11 := by
          norm_num [sixAbsCapTightenM11]
        linarith

/-! ## Explicit `820512481343 / 500000000000` cap and exact symmetric bracket -/

/-- The improved cap as a canonical six-action menu bound. -/
lemma menuMeanBound_fin_six_four_sixAbsCapTightenM11 :
    MenuMeanBound (Fin 6) 6 4 sixAbsCapTightenM11 := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_sixAbsCapTightenM11 ht hcard hq

/-- The improved cap uniformly over all action types. -/
lemma universalMenuBound_six_four_sixAbsCapTightenM11 :
    UniversalMenuBound 6 4 sixAbsCapTightenM11 := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_sixAbsCapTightenM11 ht hcard hq

/-- Upper bound for the six-action exponent-four sharp constant. -/
lemma sharpMenuConstant_six_four_le_sixAbsCapTightenM11 :
    sharpMenuConstant 6 4 ≤ sixAbsCapTightenM11 :=
  sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_six_four_sixAbsCapTightenM11

/-- Explicit-fraction form of the canonical finite menu cap. -/
lemma menuMeanBound_fin_six_four_820512481343_500000000000 :
    MenuMeanBound (Fin 6) 6 4 (820512481343 / 500000000000) := by
  change MenuMeanBound (Fin 6) 6 4 sixAbsCapTightenM11
  exact menuMeanBound_fin_six_four_sixAbsCapTightenM11

/-- Explicit-fraction form of the universal cap. -/
lemma universalMenuBound_six_four_820512481343_500000000000 :
    UniversalMenuBound 6 4 (820512481343 / 500000000000) := by
  change UniversalMenuBound 6 4 sixAbsCapTightenM11
  exact universalMenuBound_six_four_sixAbsCapTightenM11

/-- Explicit-fraction upper bound for the sharp constant. -/
lemma sharpMenuConstant_six_four_le_820512481343_500000000000 :
    sharpMenuConstant 6 4 ≤ 820512481343 / 500000000000 := by
  change sharpMenuConstant 6 4 ≤ sixAbsCapTightenM11
  exact sharpMenuConstant_six_four_le_sixAbsCapTightenM11

/-- The new cap is strictly smaller than the audited `8205127 / 5000000` cap. -/
lemma sixAbsCapTightenM11_lt_8205127_5000000 :
    sixAbsCapTightenM11 < 8205127 / 5000000 := by
  norm_num [sixAbsCapTightenM11]

/-- The sharp constant is strictly below the audited `8205127 / 5000000` cap. -/
lemma sharpMenuConstant_six_four_lt_8205127_5000000 :
    sharpMenuConstant 6 4 < 8205127 / 5000000 :=
  sharpMenuConstant_six_four_le_sixAbsCapTightenM11.trans_lt
    sixAbsCapTightenM11_lt_8205127_5000000

/-- The new cap strictly improves the audited `33 / 20` cap. -/
lemma sixAbsCapTightenM11_lt_33_20 : sixAbsCapTightenM11 < 33 / 20 := by
  norm_num [sixAbsCapTightenM11]

/-- The sharp constant is strictly below the previous `33 / 20` cap. -/
lemma sharpMenuConstant_six_four_lt_33_20 : sharpMenuConstant 6 4 < 33 / 20 :=
  sharpMenuConstant_six_four_le_sixAbsCapTightenM11.trans_lt sixAbsCapTightenM11_lt_33_20

/-- The new cap strictly improves the earlier `8219 / 5000` cap. -/
lemma sixAbsCapTightenM11_lt_8219_5000 : sixAbsCapTightenM11 < 8219 / 5000 := by
  norm_num [sixAbsCapTightenM11]

/-- The sharp constant is strictly below the earlier `8219 / 5000` cap. -/
lemma sharpMenuConstant_six_four_lt_8219_5000 : sharpMenuConstant 6 4 < 8219 / 5000 :=
  sharpMenuConstant_six_four_le_sixAbsCapTightenM11.trans_lt sixAbsCapTightenM11_lt_8219_5000

/-- Exact rational bracket using the high-precision symmetric witness. -/
lemma sixAbsCapTightenM11_lt_411_250 : sixAbsCapTightenM11 < 411 / 250 := by
  norm_num [sixAbsCapTightenM11]

/-- The strengthened cap is strictly below the audited `411 / 250` cap. -/
lemma sharpMenuConstant_six_four_lt_411_250 : sharpMenuConstant 6 4 < 411 / 250 :=
  sharpMenuConstant_six_four_le_sixAbsCapTightenM11.trans_lt sixAbsCapTightenM11_lt_411_250

theorem sharpMenuConstant_six_four_bracket_820512481343_500000000000 :
    sixSymFourWitnessValue ≤ sharpMenuConstant 6 4 ∧
      sharpMenuConstant 6 4 ≤ sixAbsCapTightenM11 :=
  ⟨sixSymFourWitnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_six_four_le_sixAbsCapTightenM11⟩

/-- The exact bracket has width below `1 / 10`. -/
lemma sharpMenuConstant_six_four_bracket_820512481343_500000000000_width_lt_one_tenth :
    0 < sixAbsCapTightenM11 - sixSymFourWitnessValue ∧
      sixAbsCapTightenM11 - sixSymFourWitnessValue < 1 / 10 := by
  constructor <;> norm_num [sixAbsCapTightenM11, sixSymFourWitnessValue]

/-- The exact bracket has width below `47 / 500`. -/
lemma sharpMenuConstant_six_four_bracket_820512481343_500000000000_width_lt_47_500 :
    0 < sixAbsCapTightenM11 - sixSymFourWitnessValue ∧
      sixAbsCapTightenM11 - sixSymFourWitnessValue < 47 / 500 := by
  constructor <;> norm_num [sixAbsCapTightenM11, sixSymFourWitnessValue]

/-- The new bracket is strictly narrower than the earlier `8219 / 5000` bracket. -/
lemma sharpMenuConstant_six_four_bracket_improves_8219_5000 :
    sixAbsCapTightenM11 - sixSymFourWitnessValue <
      8219 / 5000 - sixSymFourWitnessValue := by
  linarith [sixAbsCapTightenM11_lt_8219_5000]


/-- The new cap strictly improves the audited `82051253 / 50000000` cap. -/
lemma sixAbsCapTightenM11_lt_82051253_50000000 :
    sixAbsCapTightenM11 < 82051253 / 50000000 := by
  norm_num [sixAbsCapTightenM11]

/-- The sharp constant is strictly below the audited `82051253 / 50000000` cap. -/
lemma sharpMenuConstant_six_four_lt_82051253_50000000 :
    sharpMenuConstant 6 4 < 82051253 / 50000000 :=
  sharpMenuConstant_six_four_le_sixAbsCapTightenM11.trans_lt
    sixAbsCapTightenM11_lt_82051253_50000000

/-- The new cap strictly improves the audited `82051251 / 50000000` cap. -/
lemma sixAbsCapTightenM11_lt_82051251_50000000 :
    sixAbsCapTightenM11 < 82051251 / 50000000 := by
  norm_num [sixAbsCapTightenM11]

/-- The sharp constant is strictly below the audited `82051251 / 50000000` cap. -/
lemma sharpMenuConstant_six_four_lt_82051251_50000000 :
    sharpMenuConstant 6 4 < 82051251 / 50000000 :=
  sharpMenuConstant_six_four_le_sixAbsCapTightenM11.trans_lt
    sixAbsCapTightenM11_lt_82051251_50000000


/-- The new cap strictly improves the audited `164102501 / 100000000` cap. -/
lemma sixAbsCapTightenM11_lt_164102501_100000000 :
    sixAbsCapTightenM11 < 164102501 / 100000000 := by
  norm_num [sixAbsCapTightenM11]

/-- The sharp constant is strictly below the audited `164102501 / 100000000` cap. -/
lemma sharpMenuConstant_six_four_lt_164102501_100000000 :
    sharpMenuConstant 6 4 < 164102501 / 100000000 :=
  sharpMenuConstant_six_four_le_sixAbsCapTightenM11.trans_lt
    sixAbsCapTightenM11_lt_164102501_100000000

/-- The new cap strictly improves the latest audited `102564063 / 62500000` cap. -/
lemma sixAbsCapTightenM11_lt_102564063_62500000 :
    sixAbsCapTightenM11 < 102564063 / 62500000 := by
  norm_num [sixAbsCapTightenM11]

/-- The sharp constant is strictly below the latest audited cap. -/
lemma sharpMenuConstant_six_four_lt_102564063_62500000 :
    sharpMenuConstant 6 4 < 102564063 / 62500000 :=
  sharpMenuConstant_six_four_le_sixAbsCapTightenM11.trans_lt
    sixAbsCapTightenM11_lt_102564063_62500000


/-- Direct strict improvement over the audited M10 cap. -/
lemma sixAbsCapTightenM11_lt_820512503_500000000 :
    sixAbsCapTightenM11 < 820512503 / 500000000 := by
  norm_num [sixAbsCapTightenM11]

/-- The sharp constant is strictly below the audited M10 cap. -/
lemma sharpMenuConstant_six_four_lt_820512503_500000000_m11 :
    sharpMenuConstant 6 4 < 820512503 / 500000000 :=
  sharpMenuConstant_six_four_le_sixAbsCapTightenM11.trans_lt
    sixAbsCapTightenM11_lt_820512503_500000000

/-- Exact improvement in the four-negative/two-nonnegative negative mass. -/
lemma negative_mass_improvement_m11 :
    (320512503 / 1000000000 : ℝ) - 320512481343 / 1000000000000 =
      21657 / 1000000000000 := by
  norm_num

/-- Exact improvement over the audited M10 aggregate cap. -/
lemma cap_improvement_m11 :
    (820512503 / 500000000 : ℝ) - 820512481343 / 500000000000 =
      21657 / 500000000000 := by
  norm_num

/-- A decimal-endpoint rational bracket for the sharp constant. -/
theorem sharpMenuConstant_six_four_bracket_explicit_m11 :
    (154749741 / 100000000 : ℝ) ≤ sharpMenuConstant 6 4 ∧
      sharpMenuConstant 6 4 ≤ 820512481343 / 500000000000 := by
  constructor
  · apply le_trans ?_ (sixSymFourWitnessValue_le_sharpMenuConstant (K := 6) (by norm_num))
    norm_num [sixSymFourWitnessValue]
  · exact sharpMenuConstant_six_four_le_820512481343_500000000000

/-- Exact width of the decimal-endpoint bracket. -/
lemma sharpMenuConstant_six_four_bracket_explicit_width_m11 :
    (820512481343 / 500000000000 : ℝ) - 154749741 / 100000000 =
      46763776343 / 500000000000 := by
  norm_num

end SafeAgents.Rough.Cap4.SixFourTightenM11
