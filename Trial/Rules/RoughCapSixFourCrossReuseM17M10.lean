import Trial.Rules.RoughCapSixFourCrossReuseM16

/-!
# Six-action exponent-four cap, finer split five-smaller certificate M17

This strictly improves `RoughCapSixFourCrossReuseM16.lean` by lowering its
five-smaller-entry scalar bound from
`7172411207943340319 / 100000000000000000000` to
`71724112079433403189 / 1000000000000000000000`.  The split points are reused,
but every boundary and derivative coefficient is regenerated and checked by
exact rational arithmetic.  The other three ordered bounds are reused unchanged.
The four-negative sum becomes
`320512481340623851409 / 1000000000000000000000`, giving the
absolute-coefficient cap
`820512481340623851409 / 500000000000000000000`.  This is below the M16 cap by
exactly `1 / 500000000000000000000`, and below the M15 cap by exactly
`6811 / 500000000000000000000`.  Both boundary quotients have nonnegative
coefficients and the remainder signs are proved exactly.  This is an upper bound,
not a claim of optimality.  No repository source file is changed.
-/

namespace SafeAgents.Rough.Cap4.SixFourCrossReuseM17M10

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

set_option maxHeartbeats 16000000

/-- Two-sided exact boundary certificate for the five-smaller-entry scalar bound. -/
lemma boundary_poly_nonneg_five_m17m10_split {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ (71724112079433403189 / 1000000000000000000000 : ℝ) * u * (u ^ 3 + 4) ^ 2 +
    (((((71724112079433403189 / 1000000000000000000000 : ℝ) - 3) * u + ((71724112079433403189 / 1000000000000000000000 : ℝ) + 4)) * (u ^ 3 + 4)) + ((71724112079433403189 / 1000000000000000000000 : ℝ) + 1)) := by
  have hu0 : 0 ≤ u := by linarith
  by_cases hsplit : u ≤ (105832100258150183639 / 50000000000000000000 : ℝ)
  · have hcert : (71724112079433403189 / 1000000000000000000000 : ℝ) * u * (u ^ 3 + 4) ^ 2 +
    (((((71724112079433403189 / 1000000000000000000000 : ℝ) - 3) * u + ((71724112079433403189 / 1000000000000000000000 : ℝ) + 4)) * (u ^ 3 + 4)) + ((71724112079433403189 / 1000000000000000000000 : ℝ) + 1)) =
        ((71724112079433403189 / 1000000000000000000000 : ℝ) * u ^ 5 +
      (15181426841034793147501174495430655401707 / 50000000000000000000000000000000000000000 : ℝ) * u ^ 4 +
      (9640093725012998752001843158955476361378060665950356691353823 / 10000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 3 +
      (91533495914418590881057171957765339690544880418152373136972460302809450526365483 / 250000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 +
      (26054882477837930606003475514538979837126269284804160066615253494539816756359936364278327537466383029 / 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 1 +
      (19372710714230187682331694846787293331813530418926189376482906278428005819290817197243711934356004356816485251166791138881 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (u - (211664200516300367263 / 100000000000000000000 : ℝ)) ^ 2 +
        (34673580607651104473754046037201499472955629263292423349721725875236527036117641764263579572471307168734865891246091360597603360565478105824821 / 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) + (-1007668332345167714950519412904284444525842046684163414995800894020773884902104425715933446601606193486663409561893209343693 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (u - (105832100258150183639 / 50000000000000000000 : ℝ)) := by
      ring
    rw [hcert]
    have hQ : 0 ≤ ((71724112079433403189 / 1000000000000000000000 : ℝ) * u ^ 5 +
      (15181426841034793147501174495430655401707 / 50000000000000000000000000000000000000000 : ℝ) * u ^ 4 +
      (9640093725012998752001843158955476361378060665950356691353823 / 10000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 3 +
      (91533495914418590881057171957765339690544880418152373136972460302809450526365483 / 250000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 +
      (26054882477837930606003475514538979837126269284804160066615253494539816756359936364278327537466383029 / 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 1 +
      (19372710714230187682331694846787293331813530418926189376482906278428005819290817197243711934356004356816485251166791138881 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by positivity
    have hprod := mul_nonneg hQ (sq_nonneg (u - (211664200516300367263 / 100000000000000000000 : ℝ)))
    have hs : (-1007668332345167714950519412904284444525842046684163414995800894020773884902104425715933446601606193486663409561893209343693 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ 0 := by norm_num
    have hd : u - (105832100258150183639 / 50000000000000000000 : ℝ) ≤ 0 := by linarith
    have hrem : 0 ≤ (-1007668332345167714950519412904284444525842046684163414995800894020773884902104425715933446601606193486663409561893209343693 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (u - (105832100258150183639 / 50000000000000000000 : ℝ)) :=
      mul_nonneg_of_nonpos_of_nonpos hs hd
    have hR : 0 ≤ (34673580607651104473754046037201499472955629263292423349721725875236527036117641764263579572471307168734865891246091360597603360565478105824821 / 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    linarith
  · have hsplit' : (105832100258150183639 / 50000000000000000000 : ℝ) ≤ u := by linarith
    have hcert : (71724112079433403189 / 1000000000000000000000 : ℝ) * u * (u ^ 3 + 4) ^ 2 +
    (((((71724112079433403189 / 1000000000000000000000 : ℝ) - 3) * u + ((71724112079433403189 / 1000000000000000000000 : ℝ) + 4)) * (u ^ 3 + 4)) + ((71724112079433403189 / 1000000000000000000000 : ℝ) + 1)) =
        ((71724112079433403189 / 1000000000000000000000 : ℝ) * u ^ 5 +
      (7590713420517396574288518088311078224771 / 25000000000000000000000000000000000000000 : ℝ) * u ^ 4 +
      (2410023431253249688342042893662151936175395036548183306165007 / 2500000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 3 +
      (11441686989302323878207322229120040122602498865022875491556091494343572628573491 / 31250000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 +
      (1628430154864870664542864511935624352251171361157870617915857812719555825918331760686680640257313749 / 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 1 +
      (605397209819693365575158133348249558380023121084539188817847529420095205783813055592495542076706587317943621551568657833 / 156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (u - (105832100258150183639 / 50000000000000000000 : ℝ)) ^ 2 +
        (2167098787978194030076425224520373381959453179720553312136750953361171759133853295159530662779522857372607842614803602385318538132965135690131 / 781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) + (108734474892514665105962800174232764920777717028074676296816521892525892951417538499857995545330442050746014998913313520003 / 15625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (u - (105832100258150183639 / 50000000000000000000 : ℝ)) := by
      ring
    rw [hcert]
    have hQ : 0 ≤ ((71724112079433403189 / 1000000000000000000000 : ℝ) * u ^ 5 +
      (7590713420517396574288518088311078224771 / 25000000000000000000000000000000000000000 : ℝ) * u ^ 4 +
      (2410023431253249688342042893662151936175395036548183306165007 / 2500000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 3 +
      (11441686989302323878207322229120040122602498865022875491556091494343572628573491 / 31250000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 +
      (1628430154864870664542864511935624352251171361157870617915857812719555825918331760686680640257313749 / 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 1 +
      (605397209819693365575158133348249558380023121084539188817847529420095205783813055592495542076706587317943621551568657833 / 156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by positivity
    have hprod := mul_nonneg hQ (sq_nonneg (u - (105832100258150183639 / 50000000000000000000 : ℝ)))
    have hs : 0 ≤ (108734474892514665105962800174232764920777717028074676296816521892525892951417538499857995545330442050746014998913313520003 / 15625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    have hd : 0 ≤ u - (105832100258150183639 / 50000000000000000000 : ℝ) := by linarith
    have hrem : 0 ≤ (108734474892514665105962800174232764920777717028074676296816521892525892951417538499857995545330442050746014998913313520003 / 15625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (u - (105832100258150183639 / 50000000000000000000 : ℝ)) := mul_nonneg hs hd
    have hR : 0 ≤ (2167098787978194030076425224520373381959453179720553312136750953361171759133853295159530662779522857372607842614803602385318538132965135690131 / 781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    linarith

/-- Derivative certificate for the new five-smaller-entry bound. -/
lemma deriv_poly_nonneg_five_m17m10 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 2 * (71724112079433403189 / 1000000000000000000000 : ℝ) * u ^ 4 + ((9 * (71724112079433403189 / 1000000000000000000000 : ℝ) - 3) * u) + ((71724112079433403189 / 1000000000000000000000 : ℝ) + 4) := by
  have hcert : 2 * (71724112079433403189 / 1000000000000000000000 : ℝ) * u ^ 4 + ((9 * (71724112079433403189 / 1000000000000000000000 : ℝ) - 3) * u) + ((71724112079433403189 / 1000000000000000000000 : ℝ) + 4) =
      ((71724112079433403189 / 500000000000000000000 : ℝ) * u ^ 2 +
      (71724112079433403189 / 150000000000000000000 : ℝ) * u ^ 1 +
      (71724112079433403189 / 60000000000000000000 : ℝ)) * (u - (5 / 3 : ℝ)) ^ 2 +
        (8153071314735720163927 / 27000000000000000000000 : ℝ) * u + (20281410926852947899853 / 27000000000000000000000 : ℝ) := by
    ring
  rw [hcert]
  positivity

/-- Propagate the split boundary and derivative certificates to every larger `X`. -/
lemma cleared_poly_nonneg_five_m17m10 {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 4 ≤ X) :
    0 ≤ (71724112079433403189 / 1000000000000000000000 : ℝ) * u * X ^ 2 +
      (((((71724112079433403189 / 1000000000000000000000 : ℝ) - 3) * u + ((71724112079433403189 / 1000000000000000000000 : ℝ) + 4)) * X) + ((71724112079433403189 / 1000000000000000000000 : ℝ) + 1)) := by
  let v : ℝ := X - (u ^ 3 + 4)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := boundary_poly_nonneg_five_m17m10_split hu
  have hD := deriv_poly_nonneg_five_m17m10 hu0
  have hprod : 0 ≤ (2 * (71724112079433403189 / 1000000000000000000000 : ℝ) * u ^ 4 + ((9 * (71724112079433403189 / 1000000000000000000000 : ℝ) - 3) * u) + ((71724112079433403189 / 1000000000000000000000 : ℝ) + 4)) * v :=
    mul_nonneg hD hv
  have hsq : 0 ≤ (71724112079433403189 / 1000000000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (71724112079433403189 / 1000000000000000000000 : ℝ) * u * X ^ 2 +
      (((((71724112079433403189 / 1000000000000000000000 : ℝ) - 3) * u + ((71724112079433403189 / 1000000000000000000000 : ℝ) + 4)) * X) + ((71724112079433403189 / 1000000000000000000000 : ℝ) + 1)) =
      ((71724112079433403189 / 1000000000000000000000 : ℝ) * u * (u ^ 3 + 4) ^ 2 +
    (((((71724112079433403189 / 1000000000000000000000 : ℝ) - 3) * u + ((71724112079433403189 / 1000000000000000000000 : ℝ) + 4)) * (u ^ 3 + 4)) + ((71724112079433403189 / 1000000000000000000000 : ℝ) + 1))) +
      (2 * (71724112079433403189 / 1000000000000000000000 : ℝ) * u ^ 4 + ((9 * (71724112079433403189 / 1000000000000000000000 : ℝ) - 3) * u) + ((71724112079433403189 / 1000000000000000000000 : ℝ) + 4)) * v +
      (71724112079433403189 / 1000000000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

/-- Sharpened negative scalar estimate for five smaller entries. -/
lemma normalized_neg_four_five_max_le_m17m10 {u X Y : ℝ} (hu : 1 ≤ u)
    (hY0 : 0 ≤ Y) (hX : u ^ 3 + 4 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ (71724112079433403189 / 1000000000000000000000 : ℝ) := by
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
  have hpoly := cleared_poly_nonneg_five_m17m10 hu hX
  nlinarith [hpoly]

lemma sum_neg_menuCoeff_four_le_320512481340623851409_1000000000000000000000_of_four_neg_two_pos_m17m10
    {t : Finset A} (ht : t.Nonempty) (hcard : t.card ≤ 6) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 4 q a)
    (hn4 : (t.filter fun a => f a < 0).card = 4)
    (hp2 : (t.filter fun a => ¬ f a < 0).card = 2) :
    (∑ x ∈ (t.filter fun a => f a < 0), -f x) ≤ 320512481340623851409 / 1000000000000000000000 := by
  classical
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ x ∈ n, -f x) ≤ 320512481340623851409 / 1000000000000000000000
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
  have hbound3 : -f a3 ≤ 71724112079433403189 / 1000000000000000000000 := by
    rw [hf a3 ha3t]
    exact neg_menuCoeff_four_le_of_smaller_card ht hq ha3t 5 (by norm_num)
      (t.erase a3) (by intro d hd; exact hd) ha3card hsmall3
      (fun u X Y hu hY0 hX hY =>
        SafeAgents.Rough.Cap4.SixFourCrossReuseM17M10.normalized_neg_four_five_max_le_m17m10 hu hY0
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
  have hbound2 : -f a2 ≤ 958696161195840923 / 12500000000000000000 := by
    rw [hf a2 ha2t]
    exact neg_menuCoeff_four_le_of_smaller_card ht hq ha2t 4 (by norm_num)
      ((t.erase a3).erase a2) hr2 hr2card hr2q
      (fun u X Y hu hY0 hX hY =>
        SafeAgents.Rough.Cap4.FiveFourTightenM23M5.normalized_neg_four_four_max_le_958696161195840923_12500000000000000000_m23m5 hu hY0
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
  have hbound1 : -f a1 ≤ 8254860277732803419 / 100000000000000000000 := by
    rw [hf a1 ha1t]
    exact neg_menuCoeff_four_le_of_smaller_card ht hq ha1t 3 (by norm_num)
      (((t.erase a3).erase a2).erase a1) hr1 hr1card hr1q
      (fun u X Y hu hY0 hX hY =>
        SafeAgents.Rough.Cap4.FiveFourTightenM23M5.normalized_neg_four_three_max_le_8254860277732803419_100000000000000000000_m23m5 hu hY0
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
  have hbound0 : -f a0 ≤ 8954407358819514019 / 100000000000000000000 := by
    rw [hf a0 ha0t]
    exact neg_menuCoeff_four_le_of_smaller_card ht hq ha0t 2 (by norm_num)
      p hr0 hp2' hr0q
      (fun u X Y hu hY0 hX hY =>
        SafeAgents.Rough.Cap4.FiveFourTightenM23M5.normalized_neg_four_two_max_le_8954407358819514019_100000000000000000000_m23m5 hu hY0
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




/-- The strictly improved six-action absolute-coefficient cap. -/
noncomputable def sixAbsCapCrossReuseM17M10 : ℝ := 820512481340623851409 / 500000000000000000000

lemma sum_abs_menuCoeff_four_le_sixAbsCapCrossReuseM17M10 {t : Finset A}
    (ht : t.Nonempty) (hcard : t.card ≤ 6) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ sixAbsCapCrossReuseM17M10 := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 4 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ sixAbsCapCrossReuseM17M10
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
    have hcap : 1 + 2 * (2 * (3 / 28 : ℝ)) ≤ sixAbsCapCrossReuseM17M10 := by
      norm_num [sixAbsCapCrossReuseM17M10]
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
      have hcap : 2 * sixPositiveCap - 1 ≤ sixAbsCapCrossReuseM17M10 := by
        norm_num [sixPositiveCap, sixAbsCapCrossReuseM17M10]
      linarith
    · have hn_le : n.card ≤ 4 := by omega
      by_cases hn4 : n.card = 4
      · have hp_eq : p.card = 2 := by omega
        have hneg_sum : (∑ b ∈ n, -f b) ≤ 320512481340623851409 / 1000000000000000000000 := by
          exact sum_neg_menuCoeff_four_le_320512481340623851409_1000000000000000000000_of_four_neg_two_pos_m17m10
            ht hcard hq (f := f) (fun a _ => rfl) hn4 hp_eq
        rw [habs]
        have hcap : 1 + 2 * (320512481340623851409 / 1000000000000000000000 : ℝ) ≤ sixAbsCapCrossReuseM17M10 := by
          norm_num [sixAbsCapCrossReuseM17M10]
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
        have hcap : 1 + 2 * (27 / 100 : ℝ) ≤ sixAbsCapCrossReuseM17M10 := by
          norm_num [sixAbsCapCrossReuseM17M10]
        linarith





/-- Packaged menu bounds and the strict M15 improvement. -/
lemma menuMeanBound_fin_six_four_sixAbsCapCrossReuseM17M10 :
    MenuMeanBound (Fin 6) 6 4 sixAbsCapCrossReuseM17M10 := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_sixAbsCapCrossReuseM17M10 ht hcard hq

lemma universalMenuBound_six_four_sixAbsCapCrossReuseM17M10 :
    UniversalMenuBound 6 4 sixAbsCapCrossReuseM17M10 := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_sixAbsCapCrossReuseM17M10 ht hcard hq

lemma sharpMenuConstant_six_four_le_sixAbsCapCrossReuseM17M10 :
    sharpMenuConstant 6 4 ≤ sixAbsCapCrossReuseM17M10 :=
  sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_six_four_sixAbsCapCrossReuseM17M10

lemma menuMeanBound_fin_six_four_820512481340623851409_500000000000000000000 :
    MenuMeanBound (Fin 6) 6 4 (820512481340623851409 / 500000000000000000000) := by
  change MenuMeanBound (Fin 6) 6 4 sixAbsCapCrossReuseM17M10
  exact menuMeanBound_fin_six_four_sixAbsCapCrossReuseM17M10

lemma universalMenuBound_six_four_820512481340623851409_500000000000000000000 :
    UniversalMenuBound 6 4 (820512481340623851409 / 500000000000000000000) := by
  change UniversalMenuBound 6 4 sixAbsCapCrossReuseM17M10
  exact universalMenuBound_six_four_sixAbsCapCrossReuseM17M10

lemma sharpMenuConstant_six_four_le_820512481340623851409_500000000000000000000 :
    sharpMenuConstant 6 4 ≤ 820512481340623851409 / 500000000000000000000 := by
  change sharpMenuConstant 6 4 ≤ sixAbsCapCrossReuseM17M10
  exact sharpMenuConstant_six_four_le_sixAbsCapCrossReuseM17M10

lemma sixAbsCapCrossReuseM17M10_lt_M15 :
    sixAbsCapCrossReuseM17M10 < (41025624067031192911 / 25000000000000000000 : ℝ) := by
  norm_num [sixAbsCapCrossReuseM17M10]

lemma sharpMenuConstant_six_four_lt_M15 :
    sharpMenuConstant 6 4 < (41025624067031192911 / 25000000000000000000 : ℝ) :=
  sharpMenuConstant_six_four_le_sixAbsCapCrossReuseM17M10.trans_lt
    sixAbsCapCrossReuseM17M10_lt_M15

lemma cap_improvement_m17m10 :
    (41025624067031192911 / 25000000000000000000 : ℝ) -
      820512481340623851409 / 500000000000000000000 =
        6811 / 500000000000000000000 := by
  norm_num [sixAbsCapCrossReuseM17M10]

theorem sharpMenuConstant_six_four_bracket_explicit_m17m10 :
    (154749741 / 100000000 : ℝ) ≤ sharpMenuConstant 6 4 ∧
      sharpMenuConstant 6 4 ≤ 820512481340623851409 / 500000000000000000000 := by
  constructor
  · apply le_trans ?_ (sixSymFourWitnessValue_le_sharpMenuConstant (K := 6) (by norm_num))
    norm_num [sixSymFourWitnessValue]
  · exact sharpMenuConstant_six_four_le_820512481340623851409_500000000000000000000

lemma sharpMenuConstant_six_four_bracket_explicit_width_m17m10 :
    (820512481340623851409 / 500000000000000000000 : ℝ) - 154749741 / 100000000 =
      46763776340623851409 / 500000000000000000000 := by
  norm_num


/-- The strict improvement over the preceding M16 cap. -/
lemma sixAbsCapCrossReuseM17M10_lt_M16 :
    sixAbsCapCrossReuseM17M10 < (82051248134062385141 / 50000000000000000000 : ℝ) := by
  norm_num [sixAbsCapCrossReuseM17M10]

lemma sharpMenuConstant_six_four_lt_M16 :
    sharpMenuConstant 6 4 < (82051248134062385141 / 50000000000000000000 : ℝ) :=
  sharpMenuConstant_six_four_le_sixAbsCapCrossReuseM17M10.trans_lt
    sixAbsCapCrossReuseM17M10_lt_M16

lemma cap_improvement_over_m16 :
    (82051248134062385141 / 50000000000000000000 : ℝ) -
      820512481340623851409 / 500000000000000000000 =
        1 / 500000000000000000000 := by
  norm_num [sixAbsCapCrossReuseM17M10]

end SafeAgents.Rough.Cap4.SixFourCrossReuseM17M10
