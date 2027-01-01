import Trial.Rules.RoughCapFiveFourTightenM11

/-!
# Five-action exponent-four cap `74878837 / 50000000`

The ordered three-negative/two-nonnegative scalar bounds are sharpened to
`89544074 / 1000000000` (two smaller entries), `82548603 / 1000000000`
(three smaller entries), and `76695693 / 1000000000` (four smaller entries).
Their sum is `248788370 / 1000000000`, so the aggregate cap is
`74878837 / 50000000`, strictly below `7487883799 / 5000000000` by
`99 / 5000000000`.  All scalar certificates are exact quotient-plus-remainder
identities.
-/

namespace SafeAgents.Rough.Cap4.FiveFourTightenM12M2

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveFourMaxRatioM9
open SafeAgents.Rough.Cap4.FiveFourThreeHalvesM7
open SafeAgents.Rough.Cap4.FiveFourSharperCap
open SafeAgents.Rough.Cap4.FiveFourTighterM2
open SafeAgents.Rough.Cap4.FiveFourTighterM9
open SafeAgents.Rough.Cap4.FiveFourM4

variable {A : Type} [DecidableEq A]

set_option maxHeartbeats 8000000

/-! ## k = 1: scalar bound `89544074 / 1000000000` -/

lemma boundary_poly_nonneg_k1 {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ (89544074 : ℝ) * u ^ 7 + (-2731367778 : ℝ) * u ^ 4 +
      (4089544074 : ℝ) * u ^ 3 + (-2820911852 : ℝ) * u +
      (5179088148 : ℝ) := by
  have hu0 : 0 ≤ u := by linarith
  have hcert :
      (89544074 : ℝ) * u ^ 7 + (-2731367778 : ℝ) * u ^ 4 +
      (4089544074 : ℝ) * u ^ 3 + (-2820911852 : ℝ) * u +
      (5179088148 : ℝ) =
        ((89544074 : ℝ) * u ^ 5 +
          (9002895516071 / 24821 : ℝ) * u ^ 4 +
          (5430987717174314679 / 4928656328 : ℝ) * u ^ 3 +
          (29886800481027091453055 / 122334178717288 : ℝ) * u ^ 2 +
          (27162810276844302537193973321 / 48583306399068887168 : ℝ) * u +
          (3045071308680694916038714320854853 / 2411772496262577696793856 : ℝ)) *
          (u - (201083 / 99284 : ℝ)) ^ 2 +
        (37990188361408557023833703167611 / 478900841037867528096962398208 : ℝ) * (u - 1) +
        (69621726743581363223011505230980273 / 23773595550801819829789407371841536 : ℝ) := by
    ring
  rw [hcert]
  have hQ : 0 ≤ ((89544074 : ℝ) * u ^ 5 +
          (9002895516071 / 24821 : ℝ) * u ^ 4 +
          (5430987717174314679 / 4928656328 : ℝ) * u ^ 3 +
          (29886800481027091453055 / 122334178717288 : ℝ) * u ^ 2 +
          (27162810276844302537193973321 / 48583306399068887168 : ℝ) * u +
          (3045071308680694916038714320854853 / 2411772496262577696793856 : ℝ)) := by positivity
  have hsq : 0 ≤ (u - (201083 / 99284 : ℝ)) ^ 2 := sq_nonneg _
  have hlin : 0 ≤ (37990188361408557023833703167611 / 478900841037867528096962398208 : ℝ) * (u - 1) +
      (69621726743581363223011505230980273 / 23773595550801819829789407371841536 : ℝ) := by
    have hs : 0 ≤ (37990188361408557023833703167611 / 478900841037867528096962398208 : ℝ) := by norm_num
    have hst : 0 ≤ (69621726743581363223011505230980273 / 23773595550801819829789407371841536 : ℝ) := by norm_num
    have hu1 : 0 ≤ u - 1 := by linarith
    nlinarith [mul_nonneg hs hu1]
  have hprod := mul_nonneg hQ hsq
  linarith

lemma deriv_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (179088148 : ℝ) * u ^ 4 + (-2731367778 : ℝ) * u +
      (4089544074 : ℝ) := by
  have hcert :
      (179088148 : ℝ) * u ^ 4 + (-2731367778 : ℝ) * u +
      (4089544074 : ℝ) =
        ((179088148 : ℝ) * u ^ 2 + (2865410368 / 5 : ℝ) * u +
          (34384924416 / 25 : ℝ)) * (u - (8 / 5 : ℝ)) ^ 2 +
        (25351554854 / 125 : ℝ) * u + (355329883626 / 625 : ℝ) := by
    ring
  rw [hcert]
  positivity

lemma cleared_poly_nonneg_k1 {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 1 ≤ X) :
    0 ≤ (89544074 : ℝ) * u * X ^ 2 +
      ((-2910455926 : ℝ) * u + (4089544074 : ℝ)) * X +
      (1089544074 : ℝ) := by
  let v : ℝ := X - (u ^ 3 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := boundary_poly_nonneg_k1 hu
  have hD := deriv_poly_nonneg_k1 hu0
  have hprod : 0 ≤ ((179088148 : ℝ) * u ^ 4 + (-2731367778 : ℝ) * u +
      (4089544074 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (89544074 : ℝ) * u * v ^ 2 := by positivity
  have hid : (89544074 : ℝ) * u * X ^ 2 +
      ((-2910455926 : ℝ) * u + (4089544074 : ℝ)) * X +
      (1089544074 : ℝ) =
      ((89544074 : ℝ) * u ^ 7 + (-2731367778 : ℝ) * u ^ 4 +
      (4089544074 : ℝ) * u ^ 3 + (-2820911852 : ℝ) * u +
      (5179088148 : ℝ)) +
      ((179088148 : ℝ) * u ^ 4 + (-2731367778 : ℝ) * u +
      (4089544074 : ℝ)) * v + (89544074 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma normalized_neg_four_two_max_le_89544074_1000000000 {u X Y : ℝ}
    (hu : 1 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 + 1 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ (89544074 / 1000000000 : ℝ) := by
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
  have hpoly := cleared_poly_nonneg_k1 hu hX
  nlinarith [hpoly]


/-! ## k = 2: scalar bound `82548603 / 1000000000` -/

lemma boundary_poly_nonneg_k2 {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ (82548603 : ℝ) * u ^ 7 + (-2587256985 : ℝ) * u ^ 4 +
      (4082548603 : ℝ) * u ^ 3 + (-5504708382 : ℝ) * u +
      (9247645809 : ℝ) := by
  have hu0 : 0 ≤ u := by linarith
  have hcert :
      (82548603 : ℝ) * u ^ 7 + (-2587256985 : ℝ) * u ^ 4 +
      (4082548603 : ℝ) * u ^ 3 + (-5504708382 : ℝ) * u +
      (9247645809 : ℝ) =
        ((82548603 : ℝ) * u ^ 5 +
          (20547502967142 / 60515 : ℝ) * u ^ 4 +
          (3835920865172387841 / 3662065225 : ℝ) * u ^ 3 +
          (63181235040655341191241 / 221609877090875 : ℝ) * u ^ 2 +
          (2211989770356881630944111628 / 2682144342430860125 : ℝ) * u +
          (1774327534715622925690988453392351 / 811549824411017502321875 : ℝ)) *
          (u - (124457 / 60515 : ℝ)) ^ 2 +
        (31550125452888976173520238172 / 7015848232033246307572609375 : ℝ) * (u - 1) +
        (163975165251963495809595410278346936 / 2971948390330443302119295194296875 : ℝ) := by
    ring
  rw [hcert]
  have hQ : 0 ≤ ((82548603 : ℝ) * u ^ 5 +
          (20547502967142 / 60515 : ℝ) * u ^ 4 +
          (3835920865172387841 / 3662065225 : ℝ) * u ^ 3 +
          (63181235040655341191241 / 221609877090875 : ℝ) * u ^ 2 +
          (2211989770356881630944111628 / 2682144342430860125 : ℝ) * u +
          (1774327534715622925690988453392351 / 811549824411017502321875 : ℝ)) := by positivity
  have hsq : 0 ≤ (u - (124457 / 60515 : ℝ)) ^ 2 := sq_nonneg _
  have hlin : 0 ≤ (31550125452888976173520238172 / 7015848232033246307572609375 : ℝ) * (u - 1) +
      (163975165251963495809595410278346936 / 2971948390330443302119295194296875 : ℝ) := by
    have hs : 0 ≤ (31550125452888976173520238172 / 7015848232033246307572609375 : ℝ) := by norm_num
    have hst : 0 ≤ (163975165251963495809595410278346936 / 2971948390330443302119295194296875 : ℝ) := by norm_num
    have hu1 : 0 ≤ u - 1 := by linarith
    nlinarith [mul_nonneg hs hu1]
  have hprod := mul_nonneg hQ hsq
  linarith

lemma deriv_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (165097206 : ℝ) * u ^ 4 + (-2587256985 : ℝ) * u +
      (4082548603 : ℝ) := by
  have hcert :
      (165097206 : ℝ) * u ^ 4 + (-2587256985 : ℝ) * u +
      (4082548603 : ℝ) =
        ((165097206 : ℝ) * u ^ 2 + (550324020 : ℝ) * u +
          (1375810050 : ℝ)) * (u - (5 / 3 : ℝ)) ^ 2 +
        (1410296045 / 3 : ℝ) * u + (782562059 / 3 : ℝ) := by
    ring
  rw [hcert]
  positivity

lemma cleared_poly_nonneg_k2 {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 2 ≤ X) :
    0 ≤ (82548603 : ℝ) * u * X ^ 2 +
      ((-2917451397 : ℝ) * u + (4082548603 : ℝ)) * X +
      (1082548603 : ℝ) := by
  let v : ℝ := X - (u ^ 3 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := boundary_poly_nonneg_k2 hu
  have hD := deriv_poly_nonneg_k2 hu0
  have hprod : 0 ≤ ((165097206 : ℝ) * u ^ 4 + (-2587256985 : ℝ) * u +
      (4082548603 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (82548603 : ℝ) * u * v ^ 2 := by positivity
  have hid : (82548603 : ℝ) * u * X ^ 2 +
      ((-2917451397 : ℝ) * u + (4082548603 : ℝ)) * X +
      (1082548603 : ℝ) =
      ((82548603 : ℝ) * u ^ 7 + (-2587256985 : ℝ) * u ^ 4 +
      (4082548603 : ℝ) * u ^ 3 + (-5504708382 : ℝ) * u +
      (9247645809 : ℝ)) +
      ((165097206 : ℝ) * u ^ 4 + (-2587256985 : ℝ) * u +
      (4082548603 : ℝ)) * v + (82548603 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma normalized_neg_four_three_max_le_82548603_1000000000 {u X Y : ℝ}
    (hu : 1 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 + 2 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ (82548603 / 1000000000 : ℝ) := by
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
  have hpoly := cleared_poly_nonneg_k2 hu hX
  nlinarith [hpoly]


/-! ## k = 3: scalar bound `76695693 / 1000000000` -/

lemma boundary_poly_nonneg_k3 {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ (76695693 : ℝ) * u ^ 7 + (-2463130149 : ℝ) * u ^ 4 +
      (4076695693 : ℝ) * u ^ 3 + (-8079651684 : ℝ) * u +
      (13306782772 : ℝ) := by
  have hu0 : 0 ≤ u := by linarith
  have hcert :
      (76695693 : ℝ) * u ^ 7 + (-2463130149 : ℝ) * u ^ 4 +
      (4076695693 : ℝ) * u ^ 3 + (-8079651684 : ℝ) * u +
      (13306782772 : ℝ) =
        ((76695693 : ℝ) * u ^ 5 +
          (17834356276062 / 55705 : ℝ) * u ^ 4 +
          (3110320651723350831 / 3103047025 : ℝ) * u ^ 3 +
          (56405262041099530557711 / 172855234527625 : ℝ) * u ^ 2 +
          (2064975531984968094107654528 / 1925780167872270125 : ℝ) * u +
          (1638397907121328053526286695226281 / 536377921256624036565625 : ℝ)) *
          (u - (116267 / 55705 : ℝ)) ^ 2 +
        (783657004137280505980167570594 / 29878932103600241956888140625 : ℝ) * (u - 1) +
        (12197068366783644105013470470141061 / 1664405912831051478208453873515625 : ℝ) := by
    ring
  rw [hcert]
  have hQ : 0 ≤ ((76695693 : ℝ) * u ^ 5 +
          (17834356276062 / 55705 : ℝ) * u ^ 4 +
          (3110320651723350831 / 3103047025 : ℝ) * u ^ 3 +
          (56405262041099530557711 / 172855234527625 : ℝ) * u ^ 2 +
          (2064975531984968094107654528 / 1925780167872270125 : ℝ) * u +
          (1638397907121328053526286695226281 / 536377921256624036565625 : ℝ)) := by positivity
  have hsq : 0 ≤ (u - (116267 / 55705 : ℝ)) ^ 2 := sq_nonneg _
  have hlin : 0 ≤ (783657004137280505980167570594 / 29878932103600241956888140625 : ℝ) * (u - 1) +
      (12197068366783644105013470470141061 / 1664405912831051478208453873515625 : ℝ) := by
    have hs : 0 ≤ (783657004137280505980167570594 / 29878932103600241956888140625 : ℝ) := by norm_num
    have hst : 0 ≤ (12197068366783644105013470470141061 / 1664405912831051478208453873515625 : ℝ) := by norm_num
    have hu1 : 0 ≤ u - 1 := by linarith
    nlinarith [mul_nonneg hs hu1]
  have hprod := mul_nonneg hQ hsq
  linarith

lemma deriv_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (153391386 : ℝ) * u ^ 4 + (-2463130149 : ℝ) * u +
      (4076695693 : ℝ) := by
  have hcert :
      (153391386 : ℝ) * u ^ 4 + (-2463130149 : ℝ) * u +
      (4076695693 : ℝ) =
        ((153391386 : ℝ) * u ^ 2 + (511304620 : ℝ) * u +
          (1278261550 : ℝ)) * (u - (5 / 3 : ℝ)) ^ 2 +
        (3397059659 / 9 : ℝ) * u + (4733722487 / 9 : ℝ) := by
    ring
  rw [hcert]
  positivity

lemma cleared_poly_nonneg_k3 {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 3 ≤ X) :
    0 ≤ (76695693 : ℝ) * u * X ^ 2 +
      ((-2923304307 : ℝ) * u + (4076695693 : ℝ)) * X +
      (1076695693 : ℝ) := by
  let v : ℝ := X - (u ^ 3 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := boundary_poly_nonneg_k3 hu
  have hD := deriv_poly_nonneg_k3 hu0
  have hprod : 0 ≤ ((153391386 : ℝ) * u ^ 4 + (-2463130149 : ℝ) * u +
      (4076695693 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (76695693 : ℝ) * u * v ^ 2 := by positivity
  have hid : (76695693 : ℝ) * u * X ^ 2 +
      ((-2923304307 : ℝ) * u + (4076695693 : ℝ)) * X +
      (1076695693 : ℝ) =
      ((76695693 : ℝ) * u ^ 7 + (-2463130149 : ℝ) * u ^ 4 +
      (4076695693 : ℝ) * u ^ 3 + (-8079651684 : ℝ) * u +
      (13306782772 : ℝ)) +
      ((153391386 : ℝ) * u ^ 4 + (-2463130149 : ℝ) * u +
      (4076695693 : ℝ)) * v + (76695693 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma normalized_neg_four_four_max_le_76695693_1000000000 {u X Y : ℝ}
    (hu : 1 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 + 3 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ (76695693 / 1000000000 : ℝ) := by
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
  have hpoly := cleared_poly_nonneg_k3 hu hX
  nlinarith [hpoly]

/-- Ordered negative-mass bound `248788370 / 1000000000`. -/
lemma sum_neg_menuCoeff_four_le_248788370_1000000000_of_ordered_three {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 4 q a) {n p : Finset A}
    (hn_card : n.card = 3) (hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0)
    (hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a) {x y z b c : A}
    (hx : x ∈ n) (hy : y ∈ n) (hz : z ∈ n) (hb : b ∈ p) (hc : c ∈ p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hbc : b ≠ c)
    (hxyq : q x ≤ q y) (hyzq : q y ≤ q z) :
    (∑ a ∈ n, -f a) ≤ 248788370 / 1000000000 := by
  classical
  have hx' := hn_mem x hx
  have hy' := hn_mem y hy
  have hz' := hn_mem z hz
  have hb' := hp_mem b hb
  have hc' := hp_mem c hc
  have hx_t : x ∈ t := hx'.1
  have hy_t : y ∈ t := hy'.1
  have hz_t : z ∈ t := hz'.1
  have hb_t : b ∈ t := hb'.1
  have hc_t : c ∈ t := hc'.1
  have hx_neg : f x < 0 := hx'.2
  have hy_neg : f y < 0 := hy'.2
  have hz_neg : f z < 0 := hz'.2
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
  have hbz : b ≠ z := hne_of_neg_nonneg hz_neg hb0
  have hcz : c ≠ z := hne_of_neg_nonneg hz_neg hc0
  have hbq : ∀ u ∈ n, q b ≤ q u := by
    intro u hu
    have hu' := hn_mem u hu
    apply SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.le_of_menuCoeff_four_neg_of_nonneg
      ht hq hu'.1 hb_t
    · rw [← hf u hu'.1]
      exact hu'.2
    · rw [← hf b hb_t]
      exact hb0
  have hcq : ∀ u ∈ n, q c ≤ q u := by
    intro u hu
    have hu' := hn_mem u hu
    apply SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.le_of_menuCoeff_four_neg_of_nonneg
      ht hq hu'.1 hc_t
    · rw [← hf u hu'.1]
      exact hu'.2
    · rw [← hf c hc_t]
      exact hc0
  have hx_bound_menu : -menuCoeff t 4 q x ≤ 89544074 / 1000000000 := by
    refine neg_menuCoeff_four_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := 89544074 / 1000000000) ?_ ?_ ?_ ?_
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
      exact normalized_neg_four_two_max_le_89544074_1000000000 hu hY0 hX hY
  have hcard_bcx : ({b, c, x} : Finset A).card = 3 :=
    Finset.card_triple_eq_three_iff.2 ⟨hbc, hbx, hcx⟩
  have hy_bound_menu : -menuCoeff t 4 q y ≤ 82548603 / 1000000000 := by
    refine neg_menuCoeff_four_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := 82548603 / 1000000000) ?_ ?_ ?_ ?_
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
      exact normalized_neg_four_three_max_le_82548603_1000000000 hu hY0 hX hY
  have hcard_bcxy : ({b, c, x, y} : Finset A).card = 4 := by
    simp [hbc, hbx, hby, hcx, hcy, hxy]
  have hxzq : q x ≤ q z := hxyq.trans hyzq
  have hz_bound_menu : -menuCoeff t 4 q z ≤ 76695693 / 1000000000 := by
    refine neg_menuCoeff_four_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := 76695693 / 1000000000) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact Finset.mem_erase.2 ⟨hbz, hb_t⟩
      · exact Finset.mem_erase.2 ⟨hcz, hc_t⟩
      · exact Finset.mem_erase.2 ⟨hxz, hx_t⟩
      · exact Finset.mem_erase.2 ⟨hyz, hy_t⟩
    · rw [hcard_bcxy]
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact hbq z hz
      · exact hcq z hz
      · exact hxzq
      · exact hyzq
    · intro u X Y hu hY0 hX hY
      exact normalized_neg_four_four_max_le_76695693_1000000000 hu hY0 hX hY
  have hx_bound : -f x ≤ 89544074 / 1000000000 := by rwa [hf x hx_t]
  have hy_bound : -f y ≤ 82548603 / 1000000000 := by rwa [hf y hy_t]
  have hz_bound : -f z ≤ 76695693 / 1000000000 := by rwa [hf z hz_t]
  have hsub : ({x, y, z} : Finset A) ⊆ n := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> assumption
  have hcard_xyz : ({x, y, z} : Finset A).card = 3 :=
    Finset.card_triple_eq_three_iff.2 ⟨hxy, hxz, hyz⟩
  have hn_eq : n = {x, y, z} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hsum : (∑ a ∈ ({x, y, z} : Finset A), -f a) = -f x + -f y + -f z := by
    rw [Finset.sum_insert (by simp [hxy, hxz]),
      Finset.sum_insert (by simp [hyz]), Finset.sum_singleton]
    ring
  rw [hn_eq, hsum]
  have hconst : (89544074 / 1000000000 : ℝ) + 82548603 / 1000000000 + 76695693 / 1000000000 = 248788370 / 1000000000 := by
    norm_num
  linarith

/-- The five-action exponent-four absolute-coefficient cap `74878837 / 50000000`. -/
lemma sum_abs_menuCoeff_four_le_74878837_50000000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ 74878837 / 50000000 := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 4 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ 74878837 / 50000000
  have hf : ∀ a ∈ t, f a = menuCoeff t 4 q a := by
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
  by_cases hn2 : n.card ≤ 2
  · have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * (3 / 28) := by
      calc
        (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, (3 / 28 : ℝ) := by
          apply sum_le_sum
          intro b hb
          have hb' := hn_mem b hb
          dsimp [f]
          exact SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.neg_menuCoeff_four_le_three_twentyEighth_any
            ht hq hb'.1
        _ = (n.card : ℝ) * (3 / 28) := by simp [nsmul_eq_mul]
    have hncardR : (n.card : ℝ) ≤ 2 := by exact_mod_cast hn2
    have hmul : (n.card : ℝ) * (3 / 28 : ℝ) ≤ 2 * (3 / 28 : ℝ) :=
      mul_le_mul_of_nonneg_right hncardR (by norm_num)
    rw [habs]
    have hcap : 1 + 2 * (2 * (3 / 28 : ℝ)) ≤ 74878837 / 50000000 := by norm_num
    linarith
  · have hn3 : 3 ≤ n.card := by omega
    have hp_cases : p.card = 1 ∨ 2 ≤ p.card := by omega
    rcases hp_cases with hp1 | hp2
    · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.1 hp1
      have hap : a ∈ p := by rw [ha_eq]; simp
      have hat : a ∈ t := (hp_mem a hap).1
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
      have hfa : f a ≤ 311 / 250 := by
        dsimp [f]
        exact menuCoeff_four_le_311_250 ht hcard hq hat
      linarith
    · have hn3card : n.card = 3 := by omega
      have hp2card : p.card = 2 := by omega
      obtain ⟨x, y, z, hxy, hxz, hyz, hnxyz⟩ := Finset.card_eq_three.1 hn3card
      obtain ⟨b, c, hbc, hpbc⟩ := Finset.card_eq_two.1 hp2card
      have hx : x ∈ n := by rw [hnxyz]; simp
      have hy : y ∈ n := by rw [hnxyz]; simp
      have hz : z ∈ n := by rw [hnxyz]; simp
      have hb : b ∈ p := by rw [hpbc]; simp
      have hc : c ∈ p := by rw [hpbc]; simp
      have hordered (u v w : A) (hu : u ∈ n) (hv : v ∈ n) (hw : w ∈ n)
          (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
          (huvq : q u ≤ q v) (hvwq : q v ≤ q w) :
          (∑ a ∈ n, -f a) ≤ 248788370 / 1000000000 := by
        exact sum_neg_menuCoeff_four_le_248788370_1000000000_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ 248788370 / 1000000000 := by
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
      have hcap : 1 + 2 * (248788370 / 1000000000 : ℝ) = 74878837 / 50000000 := by norm_num
      linarith

/-- The finite five-action menu bound with cap `74878837 / 50000000`. -/
lemma menuMeanBound_fin_five_four_74878837_50000000 :
    MenuMeanBound (Fin 5) 5 4 (74878837 / 50000000) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_74878837_50000000 ht hcard hq

/-- The `74878837 / 50000000` cap uniformly over all action types. -/
lemma universalMenuBound_five_four_74878837_50000000 :
    UniversalMenuBound 5 4 (74878837 / 50000000) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_74878837_50000000 ht hcard hq

/-- Upper bound for the five-action exponent-four sharp constant. -/
lemma sharpMenuConstant_five_four_le_74878837_50000000 :
    sharpMenuConstant 5 4 ≤ 74878837 / 50000000 :=
  sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_five_four_74878837_50000000

/-- The new bound strictly improves the committed five-action exponent-four cap. -/
lemma sharpMenuConstant_five_four_lt_7487883799_5000000000_m12 :
    sharpMenuConstant 5 4 < 7487883799 / 5000000000 := by
  apply lt_of_le_of_lt sharpMenuConstant_five_four_le_74878837_50000000
  norm_num

/-- Exact bracket using the audited high-precision symmetric witness. -/
theorem sharpMenuConstant_five_four_bracket_74878837_50000000 :
    SafeAgents.Rough.Cap4.FiveFourSymmetricTight.tightWitnessValue ≤
      sharpMenuConstant 5 4 ∧
        sharpMenuConstant 5 4 ≤ (74878837 / 50000000 : ℝ) :=
  ⟨SafeAgents.Rough.Cap4.FiveFourSymmetricTight.tightWitnessValue_le_sharpMenuConstant
      (by norm_num),
    sharpMenuConstant_five_four_le_74878837_50000000⟩

/-- A decimal-endpoint bracket of width `57053700 / 5000000000`. -/
theorem sharpMenuConstant_five_four_bracket_explicit_m12 :
    (1486166 / 1000000 : ℝ) ≤ sharpMenuConstant 5 4 ∧
      sharpMenuConstant 5 4 ≤ 74878837 / 50000000 := by
  constructor
  · apply le_trans ?_ (SafeAgents.Rough.Cap4.FiveFourSymmetricTight.tightWitnessValue_le_sharpMenuConstant
      (K := 5) (by norm_num))
    norm_num [SafeAgents.Rough.Cap4.FiveFourSymmetricTight.tightWitnessValue]
  · exact sharpMenuConstant_five_four_le_74878837_50000000

lemma sharpMenuConstant_five_four_bracket_explicit_width_m12 :
    (74878837 / 50000000 : ℝ) - 1486166 / 1000000 = 57053700 / 5000000000 := by
  norm_num

/-- The new cap is strictly below `7487883799 / 5000000000` by `99 / 5000000000`. -/
lemma cap_7487883799_5000000000_improvement_m12 :
    (7487883799 / 5000000000 : ℝ) - 74878837 / 50000000 = 99 / 5000000000 := by
  norm_num

end SafeAgents.Rough.Cap4.FiveFourTightenM12M2
