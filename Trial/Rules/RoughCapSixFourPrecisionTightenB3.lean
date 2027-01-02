import Trial.Rules.RoughCapSixFourCrossReuseM17M10
import Trial.Rules.RoughCapFiveFourTightenM3Precision100

/-!
# Six-action exponent-four cap tightened via a sharper five-smaller-entry bound

This file strictly tightens the audited precision-100 cap in
`RoughCapSixFourCrossReusePrecision100M10.lean` by lowering its largest-negative
five-smaller-entry scalar estimate from `71724112079433403189 / 10^21` to the
strictly smaller exact rational bound `71724112079433403185 / 10^21`.  The
split boundary and derivative certificates are regenerated with rational split
points, and every polynomial identity and sign is checked by exact rational
arithmetic.

The remaining three negative entries still use the hundred-digit ordered-three
bound of `RoughCapFiveFourTightenM3Precision100.lean`.  The four-negative sum
becomes
`1602562406703119256958253771743230274777445683841897446421221514712279510654784492131023773183319959 / (5*10^99)`,
and the absolute-coefficient cap becomes
`4102562406703119256958253771743230274777445683841897446421221514712279510654784492131023773183319959 / (25*10^98)`.
It is strictly below the audited precision-100 cap by exactly
`1 / 125000000000000000000`.  The rational bracket retains lower endpoint
`154749741 / 10^8`.  These are explicit upper and lower bounds, not claims of
optimality or exactness of the sharp constant.  No repository source file is
changed.
-/

namespace SafeAgents.Rough.Cap4.SixFourPrecisionTightenB3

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

set_option maxHeartbeats 64000000

lemma boundary_poly_nonneg_five_m3_split {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ (71724112079433403185 / 1000000000000000000000 : ℝ) * u ^ 7 + (-470896598257019874267/200000000000000000000 : ℝ) * u ^ 4 + (814344822415886680637/200000000000000000000 : ℝ) * u ^ 3 + (-105655177584113319363/10000000000000000000 : ℝ) * u + (694344822415886680637/40000000000000000000 : ℝ) := by
  have hu0 : 0 ≤ u := by linarith
  by_cases hsplit : u ≤ (105832100258150183639/50000000000000000000 : ℝ)
  · have hcert : (71724112079433403185 / 1000000000000000000000 : ℝ) * u ^ 7 + (-470896598257019874267/200000000000000000000 : ℝ) * u ^ 4 + (814344822415886680637/200000000000000000000 : ℝ) * u ^ 3 + (-105655177584113319363/10000000000000000000 : ℝ) * u + (694344822415886680637/40000000000000000000 : ℝ) =
        ((71724112079433403185 / 1000000000000000000000 : ℝ) * u ^ 5 + (3036285368206958629330903538673090786531/10000000000000000000000000000000000000000 : ℝ) * u ^ 4 + (1928018745002599750292844470718604211492993960943890501203959/2000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 3 + (18306699182883718166825095861688159191749858756197045137235587491820391789864739/50000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 + (5210976495567586118969345925650989522686008495622303916789771619536291830468725378183514666793639357/4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u + (3874542142846037534945903750945395508735157831873250602760084754013848181173540480063181593980338289596867411954413509673/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (u - (211664200516300367263/100000000000000000000 : ℝ)) ^ 2 + (2656674746822177966450745992308260940447179424663535622975289047786087000290611024313346523695507339276091155854756582169606895633143344229693/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) + ((-1004978927186406932117621565465898168243554231610661267229820223347970147941887418835867431586427705665481757398143026251669/200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (u - (105832100258150183639/50000000000000000000 : ℝ)) := by
      ring
    rw [hcert]
    have hQ : 0 ≤ ((71724112079433403185 / 1000000000000000000000 : ℝ) * u ^ 5 + (3036285368206958629330903538673090786531/10000000000000000000000000000000000000000 : ℝ) * u ^ 4 + (1928018745002599750292844470718604211492993960943890501203959/2000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 3 + (18306699182883718166825095861688159191749858756197045137235587491820391789864739/50000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 + (5210976495567586118969345925650989522686008495622303916789771619536291830468725378183514666793639357/4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u + (3874542142846037534945903750945395508735157831873250602760084754013848181173540480063181593980338289596867411954413509673/1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by positivity
    have hprod := mul_nonneg hQ (sq_nonneg (u - (211664200516300367263/100000000000000000000 : ℝ)))
    have hs : (-1004978927186406932117621565465898168243554231610661267229820223347970147941887418835867431586427705665481757398143026251669/200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ 0 := by norm_num
    have hd : u - (105832100258150183639/50000000000000000000 : ℝ) ≤ 0 := by linarith
    have hrem : 0 ≤ ((-1004978927186406932117621565465898168243554231610661267229820223347970147941887418835867431586427705665481757398143026251669/200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (u - (105832100258150183639/50000000000000000000 : ℝ)) :=
      mul_nonneg_of_nonpos_of_nonpos hs hd
    have hR : 0 ≤ (2656674746822177966450745992308260940447179424663535622975289047786087000290611024313346523695507339276091155854756582169606895633143344229693/2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    linarith
  · have hsplit' : (105832100258150183639/50000000000000000000 : ℝ) ≤ u := by linarith
    have hcert : (71724112079433403185 / 1000000000000000000000 : ℝ) * u ^ 7 + (-470896598257019874267/200000000000000000000 : ℝ) * u ^ 4 + (814344822415886680637/200000000000000000000 : ℝ) * u ^ 3 + (-105655177584113319363/10000000000000000000 : ℝ) * u + (694344822415886680637/40000000000000000000 : ℝ) =
        ((71724112079433403185 / 1000000000000000000000 : ℝ) * u ^ 5 + (1518142684103479314773037937455695498043/5000000000000000000000000000000000000000 : ℝ) * u ^ 4 + (482004686250649937641527538464307622035614508638798045355431/500000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 3 + (2288337397860464774468172129590894431024002305064475673059658821279587891997803/6250000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 + (325686030972974132769113578808574467622882667660922709747970813075142523460712582157773743034545117/250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u + (121079441963938673067518026094272937986672667472298856399092865476221855580319994410981636308100346737907757223142222289/31250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (u - (105832100258150183639/50000000000000000000 : ℝ)) ^ 2 + (166042171676386122996531093958322241741856163824862798164410952098083162848867381607385163097257429855901723253222057879607769415374861950923/156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) + ((9193062779793973811798344141217503306974441224626770777129981589257250574835362766785398109306801597719763997213120835899/3125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (u - (105832100258150183639/50000000000000000000 : ℝ)) := by
      ring
    rw [hcert]
    have hQ : 0 ≤ ((71724112079433403185 / 1000000000000000000000 : ℝ) * u ^ 5 + (1518142684103479314773037937455695498043/5000000000000000000000000000000000000000 : ℝ) * u ^ 4 + (482004686250649937641527538464307622035614508638798045355431/500000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 3 + (2288337397860464774468172129590894431024002305064475673059658821279587891997803/6250000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 + (325686030972974132769113578808574467622882667660922709747970813075142523460712582157773743034545117/250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u + (121079441963938673067518026094272937986672667472298856399092865476221855580319994410981636308100346737907757223142222289/31250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by positivity
    have hprod := mul_nonneg hQ (sq_nonneg (u - (105832100258150183639/50000000000000000000 : ℝ)))
    have hs : 0 ≤ (9193062779793973811798344141217503306974441224626770777129981589257250574835362766785398109306801597719763997213120835899/3125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    have hd : 0 ≤ u - (105832100258150183639/50000000000000000000 : ℝ) := by linarith
    have hrem : 0 ≤ ((9193062779793973811798344141217503306974441224626770777129981589257250574835362766785398109306801597719763997213120835899/3125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (u - (105832100258150183639/50000000000000000000 : ℝ)) := mul_nonneg hs hd
    have hR : 0 ≤ (166042171676386122996531093958322241741856163824862798164410952098083162848867381607385163097257429855901723253222057879607769415374861950923/156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    linarith

lemma deriv_poly_nonneg_five_m3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 2 * (71724112079433403185 / 1000000000000000000000 : ℝ) * u ^ 4 + ((9 * (71724112079433403185 / 1000000000000000000000 : ℝ) - 3) * u) + ((71724112079433403185 / 1000000000000000000000 : ℝ) + 4) := by
  have hcert : 2 * (71724112079433403185 / 1000000000000000000000 : ℝ) * u ^ 4 + ((9 * (71724112079433403185 / 1000000000000000000000 : ℝ) - 3) * u) + ((71724112079433403185 / 1000000000000000000000 : ℝ) + 4) =
      (((14344822415886680637/100000000000000000000 : ℝ)) * u ^ 2 +
      ((4781607471962226879/10000000000000000000 : ℝ)) * u ^ 1 +
      ((4781607471962226879/4000000000000000000 : ℝ))) * (u - (5 / 3 : ℝ)) ^ 2 +
        ((181179362549682670199/600000000000000000000 : ℝ)) * u + ((450698020596732175661/600000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma cleared_poly_nonneg_five_m3 {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 4 ≤ X) :
    0 ≤ (71724112079433403185 / 1000000000000000000000 : ℝ) * u * X ^ 2 +
      (((((71724112079433403185 / 1000000000000000000000 : ℝ) - 3) * u + ((71724112079433403185 / 1000000000000000000000 : ℝ) + 4)) * X) + ((71724112079433403185 / 1000000000000000000000 : ℝ) + 1)) := by
  let v : ℝ := X - (u ^ 3 + 4)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := boundary_poly_nonneg_five_m3_split hu
  have hD := deriv_poly_nonneg_five_m3 hu0
  have hprod : 0 ≤ (2 * (71724112079433403185 / 1000000000000000000000 : ℝ) * u ^ 4 + ((9 * (71724112079433403185 / 1000000000000000000000 : ℝ) - 3) * u) + ((71724112079433403185 / 1000000000000000000000 : ℝ) + 4)) * v :=
    mul_nonneg hD hv
  have hsq : 0 ≤ (71724112079433403185 / 1000000000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (71724112079433403185 / 1000000000000000000000 : ℝ) * u * X ^ 2 +
      (((((71724112079433403185 / 1000000000000000000000 : ℝ) - 3) * u + ((71724112079433403185 / 1000000000000000000000 : ℝ) + 4)) * X) + ((71724112079433403185 / 1000000000000000000000 : ℝ) + 1)) =
      ((71724112079433403185 / 1000000000000000000000 : ℝ) * u ^ 7 + (-470896598257019874267/200000000000000000000 : ℝ) * u ^ 4 + (814344822415886680637/200000000000000000000 : ℝ) * u ^ 3 + (-105655177584113319363/10000000000000000000 : ℝ) * u + (694344822415886680637/40000000000000000000 : ℝ)) +
      (2 * (71724112079433403185 / 1000000000000000000000 : ℝ) * u ^ 4 + ((9 * (71724112079433403185 / 1000000000000000000000 : ℝ) - 3) * u) + ((71724112079433403185 / 1000000000000000000000 : ℝ) + 4)) * v +
      (71724112079433403185 / 1000000000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma normalized_neg_four_five_max_le_m3 {u X Y : ℝ} (hu : 1 ≤ u)
    (hY0 : 0 ≤ Y) (hX : u ^ 3 + 4 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ (71724112079433403185 / 1000000000000000000000 : ℝ) := by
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
  have hpoly := cleared_poly_nonneg_five_m3 hu hX
  nlinarith [hpoly]

/-- Four negative entries: reuse the ordered-three hundred-digit bound for the
three smaller entries and the new five-smaller bound for the largest entry. -/
lemma sum_neg_menuCoeff_four_le_tightened_m3
    {t : Finset A} (ht : t.Nonempty) (hcard : t.card ≤ 6) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 4 q a)
    (hn4 : (t.filter fun a => f a < 0).card = 4)
    (hp2 : (t.filter fun a => ¬ f a < 0).card = 2) :
    (∑ x ∈ (t.filter fun a => f a < 0), -f x) ≤ 1602562406703119256958253771743230274777445683841897446421221514712279510654784492131023773183319959 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  classical
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ x ∈ n, -f x) ≤ 1602562406703119256958253771743230274777445683841897446421221514712279510654784492131023773183319959 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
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
  -- Largest-`q` negative entry a3; every other menu entry is smaller.
  have hnne : n.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a3, ha3n, hmax3⟩ := Finset.exists_max_image n q hnne
  have ha3' := Finset.mem_filter.1 ha3n
  have ha3t : a3 ∈ t := ha3'.1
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
  have hbound3 : -f a3 ≤ 71724112079433403185 / 1000000000000000000000 := by
    rw [hf a3 ha3t]
    exact neg_menuCoeff_four_le_of_smaller_card ht hq ha3t 5 (by norm_num)
      (t.erase a3) (by intro d hd; exact hd) ha3card hsmall3
      (fun u X Y hu hY0 hX hY =>
        normalized_neg_four_five_max_le_m3 hu hY0
          (by norm_num at hX ⊢; exact hX) hY)
  -- The remaining three negative entries satisfy the ordered-three theorem.
  let n3 : Finset A := n.erase a3
  have hn3card : n3.card = 3 := by
    dsimp [n3]
    rw [Finset.card_erase_of_mem ha3n, hn4']
  have hn3mem : ∀ a ∈ n3, a ∈ t ∧ f a < 0 := by
    intro a ha
    have ha' : a ∈ n.erase a3 := by simpa [n3] using ha
    exact Finset.mem_filter.1 (Finset.mem_erase.1 ha').2
  have hpmem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a := by
    intro a ha
    have ha' : a ∈ t.filter (fun a => ¬ f a < 0) := by simpa [p] using ha
    have ha'' := Finset.mem_filter.1 ha'
    exact ⟨ha''.1, le_of_not_gt ha''.2⟩
  obtain ⟨x, y, z, hxy, hxz, hyz, hn3eq⟩ := Finset.card_eq_three.1 hn3card
  obtain ⟨b, c, hbc, hpeq⟩ := Finset.card_eq_two.1 hp2'
  have hx : x ∈ n3 := by rw [hn3eq]; simp
  have hy : y ∈ n3 := by rw [hn3eq]; simp
  have hz : z ∈ n3 := by rw [hn3eq]; simp
  have hb : b ∈ p := by rw [hpeq]; simp
  have hc : c ∈ p := by rw [hpeq]; simp
  have hordered (u v w : A) (hu : u ∈ n3) (hv : v ∈ n3) (hw : w ∈ n3)
      (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
      (huvq : q u ≤ q v) (hvwq : q v ≤ q w) :
      (∑ a ∈ n3, -f a) ≤
        (1243941846305952241033253771743230274777445683841897446421221514712279510654784492131023773183319959 /
          5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    exact SafeAgents.Rough.Cap4.FiveFourTightenM3Precision100.sum_neg_menuCoeff_four_le_ordered_three_p100
      ht hq hf hn3card hn3mem hpmem hu hv hw hb hc huv huw hvw hbc huvq hvwq
  have hrest : (∑ a ∈ n3, -f a) ≤
      (1243941846305952241033253771743230274777445683841897446421221514712279510654784492131023773183319959 /
        5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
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
  have hsplit : (∑ x ∈ n, -f x) = -f a3 + ∑ x ∈ n3, -f x := by
    dsimp [n3]
    exact (Finset.add_sum_erase n (fun x => -f x) ha3n).symm
  rw [hsplit]
  have hconst :
      (71724112079433403185 / 1000000000000000000000 : ℝ) +
      (1243941846305952241033253771743230274777445683841897446421221514712279510654784492131023773183319959 /
        5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) =
      (1602562406703119256958253771743230274777445683841897446421221514712279510654784492131023773183319959 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    norm_num
  linarith

/-- The strictly tightened six-action absolute-coefficient cap. -/
noncomputable def sixAbsCapCrossReuseTightenM3 : ℝ := 4102562406703119256958253771743230274777445683841897446421221514712279510654784492131023773183319959 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

lemma sum_abs_menuCoeff_four_le_sixAbsCapCrossReuseTightenM3 {t : Finset A}
    (ht : t.Nonempty) (hcard : t.card ≤ 6) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ sixAbsCapCrossReuseTightenM3 := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 4 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ sixAbsCapCrossReuseTightenM3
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
    have hcap : 1 + 2 * (2 * (3 / 28 : ℝ)) ≤ sixAbsCapCrossReuseTightenM3 := by
      norm_num [sixAbsCapCrossReuseTightenM3]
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
      have hcap : 2 * sixPositiveCap - 1 ≤ sixAbsCapCrossReuseTightenM3 := by
        norm_num [sixPositiveCap, sixAbsCapCrossReuseTightenM3]
      linarith
    · have hn_le : n.card ≤ 4 := by omega
      by_cases hn4 : n.card = 4
      · have hp_eq : p.card = 2 := by omega
        have hneg_sum : (∑ b ∈ n, -f b) ≤ 1602562406703119256958253771743230274777445683841897446421221514712279510654784492131023773183319959 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
          exact sum_neg_menuCoeff_four_le_tightened_m3
            ht hcard hq (f := f) (fun a _ => rfl) hn4 hp_eq
        rw [habs]
        have hcap : 1 + 2 * (1602562406703119256958253771743230274777445683841897446421221514712279510654784492131023773183319959 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ sixAbsCapCrossReuseTightenM3 := by
          norm_num [sixAbsCapCrossReuseTightenM3]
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
        have hcap : 1 + 2 * (27 / 100 : ℝ) ≤ sixAbsCapCrossReuseTightenM3 := by
          norm_num [sixAbsCapCrossReuseTightenM3]
        linarith





/-- Packaged finite and universal menu bounds at the tightened cap. -/
lemma menuMeanBound_fin_six_four_tighten_m3 :
    MenuMeanBound (Fin 6) 6 4 sixAbsCapCrossReuseTightenM3 := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_sixAbsCapCrossReuseTightenM3 ht hcard hq

lemma universalMenuBound_six_four_tighten_m3 :
    UniversalMenuBound 6 4 sixAbsCapCrossReuseTightenM3 := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_sixAbsCapCrossReuseTightenM3 ht hcard hq

lemma sharpMenuConstant_six_four_le_tighten_m3 :
    sharpMenuConstant 6 4 ≤ sixAbsCapCrossReuseTightenM3 :=
  sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_six_four_tighten_m3

lemma menuMeanBound_fin_six_four_explicit_tighten_m3 :
    MenuMeanBound (Fin 6) 6 4 (4102562406703119256958253771743230274777445683841897446421221514712279510654784492131023773183319959 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  change MenuMeanBound (Fin 6) 6 4 sixAbsCapCrossReuseTightenM3
  exact menuMeanBound_fin_six_four_tighten_m3

lemma universalMenuBound_six_four_explicit_tighten_m3 :
    UniversalMenuBound 6 4 (4102562406703119256958253771743230274777445683841897446421221514712279510654784492131023773183319959 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  change UniversalMenuBound 6 4 sixAbsCapCrossReuseTightenM3
  exact universalMenuBound_six_four_tighten_m3

lemma sharpMenuConstant_six_four_le_explicit_tighten_m3 :
    sharpMenuConstant 6 4 ≤ (4102562406703119256958253771743230274777445683841897446421221514712279510654784492131023773183319959 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  change sharpMenuConstant 6 4 ≤ sixAbsCapCrossReuseTightenM3
  exact sharpMenuConstant_six_four_le_tighten_m3

/-- Strict improvement over the audited M17 cap. -/
lemma sixAbsCapCrossReuseTightenM3_lt_M17M10 :
    sixAbsCapCrossReuseTightenM3 < (820512481340623851409 / 500000000000000000000 : ℝ) := by
  norm_num [sixAbsCapCrossReuseTightenM3]

lemma sharpMenuConstant_six_four_lt_M17M10 :
    sharpMenuConstant 6 4 < (820512481340623851409 / 500000000000000000000 : ℝ) :=
  sharpMenuConstant_six_four_le_tighten_m3.trans_lt
    sixAbsCapCrossReuseTightenM3_lt_M17M10

/-- The hundred-digit cap strictly improves the latest audited precision-60 cap. -/
lemma sixAbsCapCrossReuseTightenM3_lt_precision60 :
    sixAbsCapCrossReuseTightenM3 <
      (410256240670311925697825377174323027477744568384189744642123 /
        250000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  norm_num [sixAbsCapCrossReuseTightenM3]

/-- The sharp constant is strictly below the audited precision-60 cap. -/
lemma sharpMenuConstant_six_four_lt_precision60 :
    sharpMenuConstant 6 4 <
      (410256240670311925697825377174323027477744568384189744642123 /
        250000000000000000000000000000000000000000000000000000000000 : ℝ) :=
  sharpMenuConstant_six_four_le_tighten_m3.trans_lt
    sixAbsCapCrossReuseTightenM3_lt_precision60

/-- Exact decrease from the audited precision-60 cap. -/
lemma cap_improvement_over_precision60 :
    (410256240670311925697825377174323027477744568384189744642123 /
        250000000000000000000000000000000000000000000000000000000000 : ℝ) -
      sixAbsCapCrossReuseTightenM3 =
    (20000000000000000000000000000000000000008485287720489345215507868976226816680041 /
      2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  norm_num [sixAbsCapCrossReuseTightenM3]

lemma cap_improvement_over_m17m10 :
    (820512481340623851409 / 500000000000000000000 : ℝ) - (4102562406703119256958253771743230274777445683841897446421221514712279510654784492131023773183319959 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) =
      (86746228256769725222554316158102553578778485287720489345215507868976226816680041 /
        2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  norm_num [sixAbsCapCrossReuseTightenM3]

theorem sharpMenuConstant_six_four_bracket_explicit_tighten_m3 :
    (154749741 / 100000000 : ℝ) ≤ sharpMenuConstant 6 4 ∧
      sharpMenuConstant 6 4 ≤ (4102562406703119256958253771743230274777445683841897446421221514712279510654784492131023773183319959 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  constructor
  · apply le_trans ?_ (sixSymFourWitnessValue_le_sharpMenuConstant (K := 6) (by norm_num))
    norm_num [sixSymFourWitnessValue]
  · exact sharpMenuConstant_six_four_le_explicit_tighten_m3

lemma sharpMenuConstant_six_four_bracket_explicit_width_tighten_m3 :
    (4102562406703119256958253771743230274777445683841897446421221514712279510654784492131023773183319959 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) - 154749741 / 100000000 =
      (233818881703119256958253771743230274777445683841897446421221514712279510654784492131023773183319959 /
        2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  norm_num


/-- Strict improvement over the audited precision-100 cap. -/
lemma sixAbsCapCrossReuseTightenM3_lt_precision100 :
    sixAbsCapCrossReuseTightenM3 <
      (4102562406703119256978253771743230274777445683841897446421221514712279510654784492131023773183319959 /
        2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
  norm_num [sixAbsCapCrossReuseTightenM3]

lemma sharpMenuConstant_six_four_lt_precision100 :
    sharpMenuConstant 6 4 <
      (4102562406703119256978253771743230274777445683841897446421221514712279510654784492131023773183319959 /
        2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) :=
  sharpMenuConstant_six_four_le_tighten_m3.trans_lt
    sixAbsCapCrossReuseTightenM3_lt_precision100

/-- Exact decrease from the audited precision-100 cap. -/
lemma cap_improvement_over_precision100 :
    (4102562406703119256978253771743230274777445683841897446421221514712279510654784492131023773183319959 /
        2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) -
      sixAbsCapCrossReuseTightenM3 =
    (1 / 125000000000000000000 : ℝ) := by
  norm_num [sixAbsCapCrossReuseTightenM3]

end SafeAgents.Rough.Cap4.SixFourPrecisionTightenB3
