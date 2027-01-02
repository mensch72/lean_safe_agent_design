import Trial.Rules.RoughCapSixFiveOrderedPrecisionM8

/-!
# Six-action exponent-five cap: exact k=1 tightening by 10^-28

This file strictly improves `RoughCapSixFiveOrderedPrecisionM8.lean` by lowering
only the `k = 1` ordered scalar ceiling by exactly `10^-28`, from
`90721618412703390574226999/10^27` to
`907216184127033905742269989/10^28`.  The other three ordered scalar bounds are
imported unchanged.  Exact polynomial division at the same rational tangency
points `55212470833375/31945917049764` and `7119/5000` gives square-plus-linear
certificates whose quotient and remainder coefficients are all strictly positive.

The resulting negative-sum bound is
`3267803558283734063856658989/10^28`, and the absolute cap is
`8267803558283734063856658989/(5*10^27)`, strictly below the preceding cap by
`1/(5*10^27) = 2*10^-28`.
-/

namespace SafeAgents.Rough.Cap4.SixFiveK1TightenM7

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

noncomputable def sixFiveK1TightenM7NegativeSum : ℝ :=
  (3267803558283734063856658989 / 10000000000000000000000000000 : ℝ)

noncomputable def sixFiveK1TightenM7AbsCap : ℝ :=
  (8267803558283734063856658989 / 5000000000000000000000000000 : ℝ)

lemma sixFiveK1TightenM7AbsCap_eq :
    sixFiveK1TightenM7AbsCap = 1 + 2 * sixFiveK1TightenM7NegativeSum := by
  norm_num [sixFiveK1TightenM7AbsCap, sixFiveK1TightenM7NegativeSum]

set_option maxHeartbeats 40000000 in
lemma k1TightenM7_boundary_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (907216184127033905742269989 / 10000000000000000000000000000 : ℝ) * u ^ 9 +
      (-37278351447618898282773190033 / 10000000000000000000000000000 : ℝ) * u ^ 5 +
      (50907216184127033905742269989 / 10000000000000000000000000000 : ℝ) * u ^ 4 +
      (-19092783815872966094257730011 / 5000000000000000000000000000 : ℝ) * u +
      (30907216184127033905742269989 / 5000000000000000000000000000 : ℝ) := by
  have hcert :
      (907216184127033905742269989 / 10000000000000000000000000000 : ℝ) * u ^ 9 +
      (-37278351447618898282773190033 / 10000000000000000000000000000 : ℝ) * u ^ 5 +
      (50907216184127033905742269989 / 10000000000000000000000000000 : ℝ) * u ^ 4 +
      (-19092783815872966094257730011 / 5000000000000000000000000000 : ℝ) * u +
      (30907216184127033905742269989 / 5000000000000000000000000000 : ℝ) =
        (((907216184127033905742269989 / 10000000000000000000000000000 : ℝ) * u ^ 7 +
      (400717176845436985253158325580216656663 / 1277836681990560000000000000000000000000 : ℝ) * u ^ 6 +
      (176996683512088491509971952333590114639353950852221 / 217715544778752475659190548480000000000000000000000 : ℝ) * u ^ 5 +
      (78179393808122332773810621849461199782620420947050601498717407 / 41730736403677237927937158485783087687352320000000000000000000 : ℝ) * u ^ 4 +
      (3327504071530683378752348661620813377003452640721070440914086942000795882613859897 / 10415051902948749250216613394129194954299912032428444160000000000000000000000000000 : ℝ) * u ^ 3 +
      (33219107433503566096084499741768431551973505313742902124105120596089986211177130713962324153531 / 55453064026764573616595620199619849705388173433506867992710635863040000000000000000000000000000 : ℝ) * u ^ 2 +
      (94925505909679946057945640163890102545212563579090560467907216652047755474975041966799453241098401836759999 / 85031951210605110025155155852008492505024987617312919355366065140183261956879482880000000000000000000000000 : ℝ) * u +
      (5621390347961890319915947561050276877785451195055477855669936740281928056282932664990688346201837612212454095929725539 / 2716423659953570384684027216262148760680000958368769768542177940385324716899809387109551546040320000000000000000000000 : ℝ)) * (u - (55212470833375 / 31945917049764 : ℝ)) ^ 2 +
        ((66497592646417570615564617925707436180533624989537622005722183523802992693162342523793493297741200854261603877 / 1205258957123515144120881684720383124172302015311788084864181753396020478464793155669787749127020340424867840000000000000000000000000000 : ℝ) * u +
      (137122601317174132526912618003665178232074348435176002466055519256457106354576610266651619938285992109635474408139223951478469 / 43315990501221990320201248386295219107863474630317742366965419924845489000253149246456721119977423275091814595201453588480000000000000000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 40000000 in
lemma k1TightenM7_deriv_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (907216184127033905742269989 / 5000000000000000000000000000 : ℝ) * u ^ 5 +
      (-37278351447618898282773190033 / 10000000000000000000000000000 : ℝ) * u +
      (50907216184127033905742269989 / 10000000000000000000000000000 : ℝ) := by
  have hcert :
      (907216184127033905742269989 / 5000000000000000000000000000 : ℝ) * u ^ 5 +
      (-37278351447618898282773190033 / 10000000000000000000000000000 : ℝ) * u +
      (50907216184127033905742269989 / 10000000000000000000000000000 : ℝ) =
        (((907216184127033905742269989 / 5000000000000000000000000000 : ℝ) * u ^ 3 +
      (6458472014800354374979220051691 / 12500000000000000000000000000000 : ℝ) * u ^ 2 +
      (137933586820091168386431202643964687 / 125000000000000000000000000000000000 : ℝ) * u +
      (327316401524076342581001243874128202251 / 156250000000000000000000000000000000000 : ℝ)) * (u - (7119 / 5000 : ℝ)) ^ 2 +
        ((268496973718340160823478077418671824869 / 625000000000000000000000000000000000000000 : ℝ) * u +
      (3297183394743788201134275633712043975278757589 / 3906250000000000000000000000000000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

lemma k1TightenM7_cleared_poly_nonneg_k1 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ (907216184127033905742269989 / 10000000000000000000000000000 : ℝ) * u * X ^ 2 +
      ((((907216184127033905742269989 / 10000000000000000000000000000 : ℝ)) - 4) * u + (((907216184127033905742269989 / 10000000000000000000000000000 : ℝ)) + 5)) * X +
      (((907216184127033905742269989 / 10000000000000000000000000000 : ℝ)) + 1) := by
  let vv : ℝ := X - (u ^ 4 + 1)
  have hvv : 0 ≤ vv := by dsimp [vv]; linarith
  have hK := k1TightenM7_boundary_poly_nonneg_k1 hu
  have hD := k1TightenM7_deriv_poly_nonneg_k1 hu
  have hprod : 0 ≤ ((907216184127033905742269989 / 5000000000000000000000000000 : ℝ) * u ^ 5 +
      (-37278351447618898282773190033 / 10000000000000000000000000000 : ℝ) * u +
      (50907216184127033905742269989 / 10000000000000000000000000000 : ℝ)) * vv := mul_nonneg hD hvv
  have hsq : 0 ≤ (907216184127033905742269989 / 10000000000000000000000000000 : ℝ) * u * vv ^ 2 := by positivity
  have hid : (907216184127033905742269989 / 10000000000000000000000000000 : ℝ) * u * X ^ 2 +
      ((((907216184127033905742269989 / 10000000000000000000000000000 : ℝ)) - 4) * u + (((907216184127033905742269989 / 10000000000000000000000000000 : ℝ)) + 5)) * X +
      (((907216184127033905742269989 / 10000000000000000000000000000 : ℝ)) + 1) =
      ((907216184127033905742269989 / 10000000000000000000000000000 : ℝ) * u ^ 9 +
      (-37278351447618898282773190033 / 10000000000000000000000000000 : ℝ) * u ^ 5 +
      (50907216184127033905742269989 / 10000000000000000000000000000 : ℝ) * u ^ 4 +
      (-19092783815872966094257730011 / 5000000000000000000000000000 : ℝ) * u +
      (30907216184127033905742269989 / 5000000000000000000000000000 : ℝ)) +
        (((907216184127033905742269989 / 5000000000000000000000000000 : ℝ) * u ^ 5 +
      (-37278351447618898282773190033 / 10000000000000000000000000000 : ℝ) * u +
      (50907216184127033905742269989 / 10000000000000000000000000000 : ℝ)) * vv) +
        ((907216184127033905742269989 / 10000000000000000000000000000 : ℝ) * u * vv ^ 2) := by
    dsimp [vv]
    ring
  rw [hid]
  linarith

lemma k1TightenM7_negative_five_k1_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (907216184127033905742269989 / 10000000000000000000000000000 : ℝ) := by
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
  have hpoly := k1TightenM7_cleared_poly_nonneg_k1 hu hX
  have hdiff : (907216184127033905742269989 / 10000000000000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (907216184127033905742269989 / 10000000000000000000000000000 : ℝ) * u * X ^ 2 +
      ((((907216184127033905742269989 / 10000000000000000000000000000 : ℝ)) - 4) * u + (((907216184127033905742269989 / 10000000000000000000000000000 : ℝ)) + 5)) * X +
      (((907216184127033905742269989 / 10000000000000000000000000000 : ℝ)) + 1) := by ring
  have hnonneg : 0 ≤ (907216184127033905742269989 / 10000000000000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith

variable {A : Type} [DecidableEq A]

lemma sum_neg_menuCoeff_five_le_k1TightenM7_of_four_neg_two_pos
    {t : Finset A} (ht : t.Nonempty) (hcard : t.card ≤ 6) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a)
    (hn4 : (t.filter fun a => f a < 0).card = 4)
    (hp2 : (t.filter fun a => ¬ f a < 0).card = 2) :
    (∑ x ∈ (t.filter fun a => f a < 0), -f x) ≤
      3267803558283734063856658989 / 10000000000000000000000000000 := by
  classical
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ x ∈ n, -f x) ≤ 3267803558283734063856658989 / 10000000000000000000000000000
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
  have hbound3 : -f a3 ≤ (45998759077299123162879 / 625000000000000000000000 : ℝ) := by
    rw [hf a3 ha3t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha3t (r := t.erase a3) (k := 4) (C := (45998759077299123162879 / 625000000000000000000000 : ℝ))
      (by intro d hd; exact hd) (by rw [ha3card]) hsmall3 ?_
    intro u X Y hu hY0 hX hY
    exact SafeAgents.Rough.Cap4.SixFiveOrderedSharpM2.orderedSharpM2_negative_five_k4_le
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
  have hbound2 : -f a2 ≤ (196036736919025279600141 / 2500000000000000000000000 : ℝ) := by
    rw [hf a2 ha2t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha2t (r := (t.erase a3).erase a2) (k := 3)
      (C := (196036736919025279600141 / 2500000000000000000000000 : ℝ)) hr2 (by rw [hr2card]) hr2q ?_
    intro u X Y hu hY0 hX hY
    exact SafeAgents.Rough.Cap4.SixFiveOrderedSharpM2.orderedSharpM2_negative_five_k3_le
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
  have hbound1 : -f a1 ≤ (840460281243813069107761 / 10000000000000000000000000 : ℝ) := by
    rw [hf a1 ha1t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha1t (r := ((t.erase a3).erase a2).erase a1) (k := 2)
      (C := (840460281243813069107761 / 10000000000000000000000000 : ℝ)) hr1 (by rw [hr1card]) hr1q ?_
    intro u X Y hu hY0 hX hY
    exact SafeAgents.Rough.Cap4.SixFiveOrderedSharpM2.orderedSharpM2_negative_five_k2_le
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
  have hbound0 : -f a0 ≤ (907216184127033905742269989 / 10000000000000000000000000000 : ℝ) := by
    rw [hf a0 ha0t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha0t (r := p) (k := 1) (C := (907216184127033905742269989 / 10000000000000000000000000000 : ℝ))
      hr0 (by rw [hp2']) hr0q ?_
    intro u X Y hu hY0 hX hY
    exact k1TightenM7_negative_five_k1_le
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
  have hconst : ((907216184127033905742269989 / 10000000000000000000000000000 : ℝ) : ℝ) + (840460281243813069107761 / 10000000000000000000000000 : ℝ) + (196036736919025279600141 / 2500000000000000000000000 : ℝ) + (45998759077299123162879 / 625000000000000000000000 : ℝ) =
      3267803558283734063856658989 / 10000000000000000000000000000 := by
    norm_num
  linarith [hbound0, hbound1, hbound2, hbound3]

lemma sum_abs_menuCoeff_five_le_k1TightenM7 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 6) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ sixFiveK1TightenM7AbsCap := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ sixFiveK1TightenM7AbsCap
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
        sixFiveK1TightenM7AbsCap := by
      norm_num [SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFivePositiveCap,
        sixFiveK1TightenM7AbsCap]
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
      have hcap : (1 : ℝ) ≤ sixFiveK1TightenM7AbsCap := by
        norm_num [sixFiveK1TightenM7AbsCap]
      linarith
    · by_cases hn1 : n.card = 1
      · obtain ⟨x, hnx⟩ := Finset.card_eq_one.1 hn1
        have hx : x ∈ n := by rw [hnx]; simp
        obtain ⟨b, c, hb, hc, hbc⟩ := hp_two
        have hneg_sum := SafeAgents.Rough.Cap4.SixFiveOrderedM4.sum_neg_menuCoeff_five_le_refined_of_ordered_one
          ht hq hf hn1 hn_mem hp_mem hx hb hc hbc
        rw [habs]
        have hcap : 1 + 2 * (453609/5000000 : ℝ) ≤ sixFiveK1TightenM7AbsCap := by
          norm_num [sixFiveK1TightenM7AbsCap]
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
          have hcap : 1 + 2 * (873843/5000000 : ℝ) ≤ sixFiveK1TightenM7AbsCap := by
            norm_num [sixFiveK1TightenM7AbsCap]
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
            have hcap : 1 + 2 * (506367/2000000 : ℝ) ≤ sixFiveK1TightenM7AbsCap := by
              norm_num [sixFiveK1TightenM7AbsCap]
            linarith
          · have hn4 : n.card = 4 := by omega
            have hp2eq : p.card = 2 := by omega
            have hneg_sum := sum_neg_menuCoeff_five_le_k1TightenM7_of_four_neg_two_pos
              ht hcard hq hf (by simpa [n] using hn4) (by simpa [p] using hp2eq)
            rw [habs]
            have hcap : 1 + 2 * (3267803558283734063856658989 / 10000000000000000000000000000 : ℝ) =
                sixFiveK1TightenM7AbsCap := by
              norm_num [sixFiveK1TightenM7AbsCap]
            linarith

set_option maxHeartbeats 40000000 in
/-- The canonical finite six-action menu bound with the tightened ordered cap. -/
lemma menuMeanBound_fin_six_five_k1TightenM7 :
    MenuMeanBound (Fin 6) 6 5 (8267803558283734063856658989 / 5000000000000000000000000000 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_k1TightenM7 ht hcard hq

/-- The tightened cap uniformly over all action types. -/
lemma universalMenuBound_six_five_k1TightenM7 :
    UniversalMenuBound 6 5 (8267803558283734063856658989 / 5000000000000000000000000000 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_k1TightenM7 ht hcard hq

lemma sharpMenuConstant_six_five_le_k1TightenM7 :
    sharpMenuConstant 6 5 ≤ (8267803558283734063856658989 / 5000000000000000000000000000 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_six_five_k1TightenM7

theorem sharpMenuConstant_six_five_bracket_k1TightenM7 :
    SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue ≤ sharpMenuConstant 6 5 ∧
      sharpMenuConstant 6 5 ≤ (8267803558283734063856658989 / 5000000000000000000000000000 : ℝ) :=
  ⟨SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_six_five_le_k1TightenM7⟩

lemma sharpMenuConstant_six_five_bracket_k1TightenM7_width :
    0 < (8267803558283734063856658989 / 5000000000000000000000000000 : ℝ) -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue ∧
      (8267803558283734063856658989 / 5000000000000000000000000000 : ℝ) -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue < 1 / 8 := by
  constructor <;>
    norm_num [SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue]

lemma sixFiveK1TightenM7AbsCap_lt_orderedPrecisionM8 :
    sixFiveK1TightenM7AbsCap <
      SafeAgents.Rough.Cap4.SixFiveOrderedPrecisionM8.sixFiveOrderedPrecisionM8AbsCap := by
  norm_num [sixFiveK1TightenM7AbsCap,
    SafeAgents.Rough.Cap4.SixFiveOrderedPrecisionM8.sixFiveOrderedPrecisionM8AbsCap]

lemma sixFiveK1TightenM7_gap_orderedPrecisionM8 :
    SafeAgents.Rough.Cap4.SixFiveOrderedPrecisionM8.sixFiveOrderedPrecisionM8AbsCap -
        sixFiveK1TightenM7AbsCap =
      1 / 5000000000000000000000000000 := by
  norm_num [sixFiveK1TightenM7AbsCap,
    SafeAgents.Rough.Cap4.SixFiveOrderedPrecisionM8.sixFiveOrderedPrecisionM8AbsCap]

theorem sharpMenuConstant_six_five_lt_orderedPrecisionM8_cap :
    sharpMenuConstant 6 5 <
      SafeAgents.Rough.Cap4.SixFiveOrderedPrecisionM8.sixFiveOrderedPrecisionM8AbsCap := by
  apply lt_of_le_of_lt sharpMenuConstant_six_five_le_k1TightenM7
  norm_num [SafeAgents.Rough.Cap4.SixFiveOrderedPrecisionM8.sixFiveOrderedPrecisionM8AbsCap]


end SafeAgents.Rough.Cap4.SixFiveK1TightenM7
