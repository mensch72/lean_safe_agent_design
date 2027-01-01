import Trial.Rules.RoughCapFiveFourTightenM12M2

/-!
# Five-action exponent-four cap `74878836929 / 50000000000`

This sharpens `RoughCapFiveFourTightenM9R1.lean` by improving all three
ordered scalar bounds to `8954407359 / 100000000000`,
`825486028 / 10000000000`, and `766956929 / 10000000000`.  Their sum is
`24878836929 / 100000000000`, so the aggregate five-action exponent-four cap
is `74878836929 / 50000000000`, strictly below `467992731 / 312500000` by
`31 / 50000000000`.  Each scalar certificate is an exact quotient-plus-remainder
identity with nonnegative quotient coefficients.
-/

namespace SafeAgents.Rough.Cap4.FiveFourTightenM4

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
open SafeAgents.Rough.Cap4.FiveFourTightenM12M2

variable {A : Type} [DecidableEq A]

set_option maxHeartbeats 8000000

/-! ## k = 1: scalar bound `8954407359 / 100000000000` -/

lemma boundary_poly_nonneg_k1_m4 {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ (8954407359 : ℝ) * u ^ 7 + (-273136777923 : ℝ) * u ^ 4 +
      (408954407359 : ℝ) * u ^ 3 + (-282091185282 : ℝ) * u +
      (517908814718 : ℝ) := by
  have hu0 : 0 ≤ u := by linarith
  have hcert :
      (8954407359 : ℝ) * u ^ 7 + (-273136777923 : ℝ) * u ^ 4 +
      (408954407359 : ℝ) * u ^ 3 + (-282091185282 : ℝ) * u +
      (517908814718 : ℝ) =
        ((8954407359 : ℝ) * u ^ 5 +
          (17324217279160326 / 477629 : ℝ) * u ^ 4 +
          (25138054281775043217573 / 228129461641 : ℝ) * u ^ 3 +
          (2661973210354038447377258301 / 108961246634129189 : ℝ) * u ^ 2 +
          (2909714514373553533190206790916916 / 52043051268612490412881 : ℝ) * u +
          (3138445272939733684683628314607222179875 / 24857270534376115183413939149 : ℝ)) *
          (u - (967357 / 477629 : ℝ)) ^ 2 +
        (237468207408484992904486442195103144 / 11872553268063529518938816341797721 : ℝ) * (u - 1) +
        (93135060576260139619180514202410099512163 / 5670675744871915540601227910516503683509 : ℝ) := by
    ring
  rw [hcert]
  have hQ : 0 ≤ ((8954407359 : ℝ) * u ^ 5 +
          (17324217279160326 / 477629 : ℝ) * u ^ 4 +
          (25138054281775043217573 / 228129461641 : ℝ) * u ^ 3 +
          (2661973210354038447377258301 / 108961246634129189 : ℝ) * u ^ 2 +
          (2909714514373553533190206790916916 / 52043051268612490412881 : ℝ) * u +
          (3138445272939733684683628314607222179875 / 24857270534376115183413939149 : ℝ)) := by
    positivity
  have hsq : 0 ≤ (u - (967357 / 477629 : ℝ)) ^ 2 := sq_nonneg _
  have hlin : 0 ≤ (237468207408484992904486442195103144 / 11872553268063529518938816341797721 : ℝ) * (u - 1) + (93135060576260139619180514202410099512163 / 5670675744871915540601227910516503683509 : ℝ) := by
    have hs : 0 ≤ (237468207408484992904486442195103144 / 11872553268063529518938816341797721 : ℝ) := by norm_num
    have hst : 0 ≤ (93135060576260139619180514202410099512163 / 5670675744871915540601227910516503683509 : ℝ) := by norm_num
    have hu1 : 0 ≤ u - 1 := by linarith
    nlinarith [mul_nonneg hs hu1]
  have hprod := mul_nonneg hQ hsq
  linarith

lemma deriv_poly_nonneg_k1_m4 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (17908814718 : ℝ) * u ^ 4 + (-273136777923 : ℝ) * u +
      (408954407359 : ℝ) := by
  have hcert :
      (17908814718 : ℝ) * u ^ 4 + (-273136777923 : ℝ) * u +
      (408954407359 : ℝ) =
        ((17908814718 : ℝ) * u ^ 2 + (286541035488 / 5 : ℝ) * u +
          (3438492425856 / 25 : ℝ)) * (u - (8 / 5 : ℝ)) ^ 2 +
        (2535155302089 / 125 : ℝ) * u + (35532989344591 / 625 : ℝ) := by
    ring
  rw [hcert]
  positivity

lemma cleared_poly_nonneg_k1_m4 {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 1 ≤ X) :
    0 ≤ (8954407359 : ℝ) * u * X ^ 2 +
      ((-291045592641 : ℝ) * u + (408954407359 : ℝ)) * X +
      (108954407359 : ℝ) := by
  let v : ℝ := X - (u ^ 3 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := boundary_poly_nonneg_k1_m4 hu
  have hD := deriv_poly_nonneg_k1_m4 hu0
  have hprod : 0 ≤ ((17908814718 : ℝ) * u ^ 4 + (-273136777923 : ℝ) * u +
      (408954407359 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (8954407359 : ℝ) * u * v ^ 2 := by positivity
  have hid : (8954407359 : ℝ) * u * X ^ 2 +
      ((-291045592641 : ℝ) * u + (408954407359 : ℝ)) * X +
      (108954407359 : ℝ) =
      (8954407359 : ℝ) * u ^ 7 + (-273136777923 : ℝ) * u ^ 4 +
      (408954407359 : ℝ) * u ^ 3 + (-282091185282 : ℝ) * u +
      (517908814718 : ℝ) +
      ((17908814718 : ℝ) * u ^ 4 + (-273136777923 : ℝ) * u +
      (408954407359 : ℝ)) * v + (8954407359 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma normalized_neg_four_two_max_le_8954407359_100000000000_m4 {u X Y : ℝ}
    (hu : 1 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 + 1 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ (8954407359 / 100000000000 : ℝ) := by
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
  have hpoly := cleared_poly_nonneg_k1_m4 hu hX
  nlinarith [hpoly]

/-! ## k = 2: scalar bound `825486028 / 10000000000` -/

lemma boundary_poly_nonneg_k2_m4 {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ (825486028 : ℝ) * u ^ 7 + (-25872569860 : ℝ) * u ^ 4 +
      (40825486028 : ℝ) * u ^ 3 + (-55047083832 : ℝ) * u +
      (92476458084 : ℝ) := by
  have hu0 : 0 ≤ u := by linarith
  have hcert :
      (825486028 : ℝ) * u ^ 7 + (-25872569860 : ℝ) * u ^ 4 +
      (40825486028 : ℝ) * u ^ 3 + (-55047083832 : ℝ) * u +
      (92476458084 : ℝ) =
        ((825486028 : ℝ) * u ^ 5 +
          (291454351905960 / 85837 : ℝ) * u ^ 4 +
          (77177841020577972900 / 7367990569 : ℝ) * u ^ 3 +
          (1803111559804165936967420 / 632446206471253 : ℝ) * u ^ 2 +
          (447712369999096218017800948208 / 54287285024872943761 : ℝ) * u +
          (101880544734538532155397165829609060 / 4659857684680018873612957 : ℝ)) *
          (u - (176535 / 85837 : ℝ)) ^ 2 +
        (14543970677646771960932933184912 / 399988204079878780054315390009 : ℝ) * (u - 1) +
        (775776171723179176050961066774019616 / 34333787473604554843522270132202533 : ℝ) := by
    ring
  rw [hcert]
  have hQ : 0 ≤ ((825486028 : ℝ) * u ^ 5 +
          (291454351905960 / 85837 : ℝ) * u ^ 4 +
          (77177841020577972900 / 7367990569 : ℝ) * u ^ 3 +
          (1803111559804165936967420 / 632446206471253 : ℝ) * u ^ 2 +
          (447712369999096218017800948208 / 54287285024872943761 : ℝ) * u +
          (101880544734538532155397165829609060 / 4659857684680018873612957 : ℝ)) := by
    positivity
  have hsq : 0 ≤ (u - (176535 / 85837 : ℝ)) ^ 2 := sq_nonneg _
  have hlin : 0 ≤ (14543970677646771960932933184912 / 399988204079878780054315390009 : ℝ) * (u - 1) + (775776171723179176050961066774019616 / 34333787473604554843522270132202533 : ℝ) := by
    have hs : 0 ≤ (14543970677646771960932933184912 / 399988204079878780054315390009 : ℝ) := by norm_num
    have hst : 0 ≤ (775776171723179176050961066774019616 / 34333787473604554843522270132202533 : ℝ) := by norm_num
    have hu1 : 0 ≤ u - 1 := by linarith
    nlinarith [mul_nonneg hs hu1]
  have hprod := mul_nonneg hQ hsq
  linarith

lemma deriv_poly_nonneg_k2_m4 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (1650972056 : ℝ) * u ^ 4 + (-25872569860 : ℝ) * u +
      (40825486028 : ℝ) := by
  have hcert :
      (1650972056 : ℝ) * u ^ 4 + (-25872569860 : ℝ) * u +
      (40825486028 : ℝ) =
        ((1650972056 : ℝ) * u ^ 2 + (26415552896 / 5 : ℝ) * u +
          (316986634752 / 25 : ℝ)) * (u - (8 / 5 : ℝ)) ^ 2 +
        (147119538188 / 125 : ℝ) * u + (5228784143372 / 625 : ℝ) := by
    ring
  rw [hcert]
  positivity

lemma cleared_poly_nonneg_k2_m4 {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 2 ≤ X) :
    0 ≤ (825486028 : ℝ) * u * X ^ 2 +
      ((-29174513972 : ℝ) * u + (40825486028 : ℝ)) * X +
      (10825486028 : ℝ) := by
  let v : ℝ := X - (u ^ 3 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := boundary_poly_nonneg_k2_m4 hu
  have hD := deriv_poly_nonneg_k2_m4 hu0
  have hprod : 0 ≤ ((1650972056 : ℝ) * u ^ 4 + (-25872569860 : ℝ) * u +
      (40825486028 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (825486028 : ℝ) * u * v ^ 2 := by positivity
  have hid : (825486028 : ℝ) * u * X ^ 2 +
      ((-29174513972 : ℝ) * u + (40825486028 : ℝ)) * X +
      (10825486028 : ℝ) =
      (825486028 : ℝ) * u ^ 7 + (-25872569860 : ℝ) * u ^ 4 +
      (40825486028 : ℝ) * u ^ 3 + (-55047083832 : ℝ) * u +
      (92476458084 : ℝ) +
      ((1650972056 : ℝ) * u ^ 4 + (-25872569860 : ℝ) * u +
      (40825486028 : ℝ)) * v + (825486028 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma normalized_neg_four_three_max_le_825486028_10000000000_m4 {u X Y : ℝ}
    (hu : 1 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 + 2 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ (825486028 / 10000000000 : ℝ) := by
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
  have hpoly := cleared_poly_nonneg_k2_m4 hu hX
  nlinarith [hpoly]

/-! ## k = 3: scalar bound `766956929 / 10000000000` -/

lemma boundary_poly_nonneg_k3_m4 {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ (766956929 : ℝ) * u ^ 7 + (-24631301497 : ℝ) * u ^ 4 +
      (40766956929 : ℝ) * u ^ 3 + (-80796516852 : ℝ) * u +
      (133067827716 : ℝ) := by
  have hu0 : 0 ≤ u := by linarith
  have hcert :
      (766956929 : ℝ) * u ^ 7 + (-24631301497 : ℝ) * u ^ 4 +
      (40766956929 : ℝ) * u ^ 3 + (-80796516852 : ℝ) * u +
      (133067827716 : ℝ) =
        ((766956929 : ℝ) * u ^ 5 +
          (402604069438473 / 125752 : ℝ) * u ^ 4 +
          (634025317196471103603 / 63254262016 : ℝ) * u ^ 3 +
          (12978119975519566895079385 / 3977174978518016 : ℝ) * u ^ 2 +
          (42903012302490508498755371949477 / 4001101663188780384256 : ℝ) * u +
          (15368906834779743681924534693287949819 / 503146536349315510880960512 : ℝ)) *
          (u - (524937 / 251504 : ℝ)) ^ 2 +
        (2326110046526791214760246774563607 / 253086732955996496497210185220096 : ℝ) * (u - 1) +
        (155707510254091861126979346796167239325 / 31826162842682471427517175211797512192 : ℝ) := by
    ring
  rw [hcert]
  have hQ : 0 ≤ ((766956929 : ℝ) * u ^ 5 +
          (402604069438473 / 125752 : ℝ) * u ^ 4 +
          (634025317196471103603 / 63254262016 : ℝ) * u ^ 3 +
          (12978119975519566895079385 / 3977174978518016 : ℝ) * u ^ 2 +
          (42903012302490508498755371949477 / 4001101663188780384256 : ℝ) * u +
          (15368906834779743681924534693287949819 / 503146536349315510880960512 : ℝ)) := by
    positivity
  have hsq : 0 ≤ (u - (524937 / 251504 : ℝ)) ^ 2 := sq_nonneg _
  have hlin : 0 ≤ (2326110046526791214760246774563607 / 253086732955996496497210185220096 : ℝ) * (u - 1) + (155707510254091861126979346796167239325 / 31826162842682471427517175211797512192 : ℝ) := by
    have hs : 0 ≤ (2326110046526791214760246774563607 / 253086732955996496497210185220096 : ℝ) := by norm_num
    have hst : 0 ≤ (155707510254091861126979346796167239325 / 31826162842682471427517175211797512192 : ℝ) := by norm_num
    have hu1 : 0 ≤ u - 1 := by linarith
    nlinarith [mul_nonneg hs hu1]
  have hprod := mul_nonneg hQ hsq
  linarith

lemma deriv_poly_nonneg_k3_m4 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (1533913858 : ℝ) * u ^ 4 + (-24631301497 : ℝ) * u +
      (40766956929 : ℝ) := by
  have hcert :
      (1533913858 : ℝ) * u ^ 4 + (-24631301497 : ℝ) * u +
      (40766956929 : ℝ) =
        ((1533913858 : ℝ) * u ^ 2 + (24542621728 / 5 : ℝ) * u +
          (294511460736 / 25 : ℝ)) * (u - (8 / 5 : ℝ)) ^ 2 +
        (62542894059 / 125 : ℝ) * u + (6630614593521 / 625 : ℝ) := by
    ring
  rw [hcert]
  positivity

lemma cleared_poly_nonneg_k3_m4 {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 3 ≤ X) :
    0 ≤ (766956929 : ℝ) * u * X ^ 2 +
      ((-29233043071 : ℝ) * u + (40766956929 : ℝ)) * X +
      (10766956929 : ℝ) := by
  let v : ℝ := X - (u ^ 3 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := boundary_poly_nonneg_k3_m4 hu
  have hD := deriv_poly_nonneg_k3_m4 hu0
  have hprod : 0 ≤ ((1533913858 : ℝ) * u ^ 4 + (-24631301497 : ℝ) * u +
      (40766956929 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (766956929 : ℝ) * u * v ^ 2 := by positivity
  have hid : (766956929 : ℝ) * u * X ^ 2 +
      ((-29233043071 : ℝ) * u + (40766956929 : ℝ)) * X +
      (10766956929 : ℝ) =
      (766956929 : ℝ) * u ^ 7 + (-24631301497 : ℝ) * u ^ 4 +
      (40766956929 : ℝ) * u ^ 3 + (-80796516852 : ℝ) * u +
      (133067827716 : ℝ) +
      ((1533913858 : ℝ) * u ^ 4 + (-24631301497 : ℝ) * u +
      (40766956929 : ℝ)) * v + (766956929 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma normalized_neg_four_four_max_le_766956929_10000000000_m4 {u X Y : ℝ}
    (hu : 1 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 + 3 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ (766956929 / 10000000000 : ℝ) := by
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
  have hpoly := cleared_poly_nonneg_k3_m4 hu hX
  nlinarith [hpoly]

/-- Ordered negative-mass bound `24878836929 / 100000000000`. -/
lemma sum_neg_menuCoeff_four_le_24878836929_100000000000_of_ordered_three {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 4 q a) {n p : Finset A}
    (hn_card : n.card = 3) (hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0)
    (hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a) {x y z b c : A}
    (hx : x ∈ n) (hy : y ∈ n) (hz : z ∈ n) (hb : b ∈ p) (hc : c ∈ p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hbc : b ≠ c)
    (hxyq : q x ≤ q y) (hyzq : q y ≤ q z) :
    (∑ a ∈ n, -f a) ≤ 24878836929 / 100000000000 := by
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
  have hx_bound_menu : -menuCoeff t 4 q x ≤ 8954407359 / 100000000000 := by
    refine neg_menuCoeff_four_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := 8954407359 / 100000000000) ?_ ?_ ?_ ?_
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
      exact normalized_neg_four_two_max_le_8954407359_100000000000_m4 hu hY0 hX hY
  have hcard_bcx : ({b, c, x} : Finset A).card = 3 :=
    Finset.card_triple_eq_three_iff.2 ⟨hbc, hbx, hcx⟩
  have hy_bound_menu : -menuCoeff t 4 q y ≤ 825486028 / 10000000000 := by
    refine neg_menuCoeff_four_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := 825486028 / 10000000000) ?_ ?_ ?_ ?_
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
      exact normalized_neg_four_three_max_le_825486028_10000000000_m4 hu hY0 hX hY
  have hcard_bcxy : ({b, c, x, y} : Finset A).card = 4 := by
    simp [hbc, hbx, hby, hcx, hcy, hxy]
  have hxzq : q x ≤ q z := hxyq.trans hyzq
  have hz_bound_menu : -menuCoeff t 4 q z ≤ 766956929 / 10000000000 := by
    refine neg_menuCoeff_four_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := 766956929 / 10000000000) ?_ ?_ ?_ ?_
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
      exact normalized_neg_four_four_max_le_766956929_10000000000_m4 hu hY0 hX hY
  have hx_bound : -f x ≤ 8954407359 / 100000000000 := by rwa [hf x hx_t]
  have hy_bound : -f y ≤ 825486028 / 10000000000 := by rwa [hf y hy_t]
  have hz_bound : -f z ≤ 766956929 / 10000000000 := by rwa [hf z hz_t]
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
  have hconst : (8954407359 / 100000000000 : ℝ) + 825486028 / 10000000000 + 766956929 / 10000000000 = 24878836929 / 100000000000 := by
    norm_num
  linarith

/-- The five-action exponent-four absolute-coefficient cap `74878836929 / 50000000000`. -/
lemma sum_abs_menuCoeff_four_le_74878836929_50000000000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ 74878836929 / 50000000000 := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 4 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ 74878836929 / 50000000000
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
    have hcap : 1 + 2 * (2 * (3 / 28 : ℝ)) ≤ 74878836929 / 50000000000 := by norm_num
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
          (∑ a ∈ n, -f a) ≤ 24878836929 / 100000000000 := by
        exact sum_neg_menuCoeff_four_le_24878836929_100000000000_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ 24878836929 / 100000000000 := by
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
      have hcap : 1 + 2 * (24878836929 / 100000000000 : ℝ) = 74878836929 / 50000000000 := by norm_num
      linarith

/-! ## Packaged cap and bracket -/

/-- The finite five-action menu bound with cap `74878836929 / 50000000000`. -/
lemma menuMeanBound_fin_five_four_74878836929_50000000000 :
    MenuMeanBound (Fin 5) 5 4 (74878836929 / 50000000000) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_74878836929_50000000000 ht hcard hq

/-- The `74878836929 / 50000000000` cap uniformly over all action types. -/
lemma universalMenuBound_five_four_74878836929_50000000000 :
    UniversalMenuBound 5 4 (74878836929 / 50000000000) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_74878836929_50000000000 ht hcard hq

/-- Upper bound for the five-action exponent-four sharp constant. -/
lemma sharpMenuConstant_five_four_le_74878836929_50000000000 :
    sharpMenuConstant 5 4 ≤ 74878836929 / 50000000000 :=
  sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_five_four_74878836929_50000000000

/-- The new cap strictly improves the previously committed cap. -/
lemma sharpMenuConstant_five_four_lt_467992731_312500000_m4 :
    sharpMenuConstant 5 4 < 467992731 / 312500000 := by
  apply lt_of_le_of_lt sharpMenuConstant_five_four_le_74878836929_50000000000
  norm_num

/-- Exact bracket using the audited high-precision symmetric witness. -/
theorem sharpMenuConstant_five_four_bracket_m4 :
    SafeAgents.Rough.Cap4.FiveFourSymmetricTight.tightWitnessValue ≤
      sharpMenuConstant 5 4 ∧
        sharpMenuConstant 5 4 ≤ (74878836929 / 50000000000 : ℝ) :=
  ⟨SafeAgents.Rough.Cap4.FiveFourSymmetricTight.tightWitnessValue_le_sharpMenuConstant
      (by norm_num),
    sharpMenuConstant_five_four_le_74878836929_50000000000⟩

/-- A decimal-endpoint bracket of width `570536929 / 50000000000`. -/
theorem sharpMenuConstant_five_four_bracket_explicit_m4 :
    (1486166 / 1000000 : ℝ) ≤ sharpMenuConstant 5 4 ∧
      sharpMenuConstant 5 4 ≤ 74878836929 / 50000000000 := by
  constructor
  · apply le_trans ?_ (SafeAgents.Rough.Cap4.FiveFourSymmetricTight.tightWitnessValue_le_sharpMenuConstant
      (K := 5) (by norm_num))
    norm_num [SafeAgents.Rough.Cap4.FiveFourSymmetricTight.tightWitnessValue]
  · exact sharpMenuConstant_five_four_le_74878836929_50000000000

lemma sharpMenuConstant_five_four_bracket_explicit_width_m4 :
    (74878836929 / 50000000000 : ℝ) - 1486166 / 1000000 = 570536929 / 50000000000 := by
  norm_num

/-- The cap improvement over `467992731 / 312500000` is `31 / 50000000000`. -/
lemma cap_467992731_312500000_improvement_m4 :
    (467992731 / 312500000 : ℝ) - 74878836929 / 50000000000 = 31 / 50000000000 := by
  norm_num

end SafeAgents.Rough.Cap4.FiveFourTightenM4
