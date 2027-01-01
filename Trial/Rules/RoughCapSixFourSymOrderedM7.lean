import Trial.Rules.RoughCapSixFourCap8219

/-!
# Symmetric-witness/ordered-certificate six-action exponent-four cap

This file strictly improves `82051253 / 50000000` to
`82051251 / 50000000`.  The four-negative/two-nonnegative ordered case uses
the new two-smaller-entry scalar bound `8954408 / 100000000`; the other three
ordered scalar bounds are unchanged.  Its negative mass is at most
`32051251 / 100000000`.  All scalar certificates are exact
quotient-plus-remainder identities, and all previous sign cases are preserved.
-/

namespace SafeAgents.Rough.Cap4.SixFourSymOrderedM7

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

variable {A : Type} [DecidableEq A]


/-! ## k = 5: five smaller entries, bound `7172412 / 100000000` -/

/-- Boundary certificate for the refined `7172412 / 100000000` scalar bound. -/
lemma tight_five_boundary_poly_nonneg {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ (7172412 : ℝ) * u ^ 7 + (-235448292 : ℝ) * u ^ 4 + (407172412 : ℝ) * u ^ 3 + (-1056551760 : ℝ) * u + (1735862060 : ℝ) := by
  have hu0 : 0 ≤ u := by linarith
  have hcert :
      (7172412 : ℝ) * u ^ 7 + (-235448292 : ℝ) * u ^ 4 + (407172412 : ℝ) * u ^ 3 + (-1056551760 : ℝ) * u + (1735862060 : ℝ) =
        ((7172412 : ℝ) * u ^ 5 + (20434201788/673 : ℝ) * u ^ 4 + (43662780670509/452929 : ℝ) * u ^ 3 + (11160539845508730/304821217 : ℝ) * u ^ 2 + (106900425366608632939/820578716164 : ℝ) * u + (213971430890902890070481/552249475978372 : ℝ)) * (u - (2849/1346 : ℝ)) ^ 2 +
          (367492175252019827097/1486655589333777424 : ℝ) * (u - 1) + (7856328112232862648765/125064901452704025794 : ℝ) := by
    ring
  rw [hcert]
  have hQ : 0 ≤ ((7172412 : ℝ) * u ^ 5 + (20434201788/673 : ℝ) * u ^ 4 + (43662780670509/452929 : ℝ) * u ^ 3 + (11160539845508730/304821217 : ℝ) * u ^ 2 + (106900425366608632939/820578716164 : ℝ) * u + (213971430890902890070481/552249475978372 : ℝ)) := by positivity
  have hsq : 0 ≤ (u - (2849/1346 : ℝ)) ^ 2 := sq_nonneg _
  have hlin : 0 ≤ (367492175252019827097/1486655589333777424 : ℝ) * (u - 1) + (7856328112232862648765/125064901452704025794 : ℝ) := by
    have hs : 0 ≤ (367492175252019827097/1486655589333777424 : ℝ) := by norm_num
    have hst : 0 ≤ (7856328112232862648765/125064901452704025794 : ℝ) := by norm_num
    have hu1 : 0 ≤ u - 1 := by linarith
    nlinarith [mul_nonneg hs hu1]
  have hprod := mul_nonneg hQ hsq
  linarith

lemma tight_five_deriv_poly_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (14344824 : ℝ) * u ^ 4 + (-235448292 : ℝ) * u + (407172412 : ℝ) := by
  have hcert :
      (14344824 : ℝ) * u ^ 4 + (-235448292 : ℝ) * u + (407172412 : ℝ) =
        ((14344824 : ℝ) * u ^ 2 + (47816080 : ℝ) * u + (119540200 : ℝ)) * (u - (5/3 : ℝ)) ^ 2 +
          ((271769372/9 : ℝ) * u + (676046708/9 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma tight_five_cleared_poly_nonneg {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 4 ≤ X) :
    0 ≤ (7172412 : ℝ) * u * X ^ 2 + ((-292827588 : ℝ) * u + (407172412 : ℝ)) * X + (107172412 : ℝ) := by
  let v : ℝ := X - (u ^ 3 + 4)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := tight_five_boundary_poly_nonneg hu
  have hD := tight_five_deriv_poly_nonneg hu0
  have hprod : 0 ≤ ((14344824 : ℝ) * u ^ 4 + (-235448292 : ℝ) * u + (407172412 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (7172412 : ℝ) * u * v ^ 2 := by positivity
  have hid : (7172412 : ℝ) * u * X ^ 2 + ((-292827588 : ℝ) * u + (407172412 : ℝ)) * X + (107172412 : ℝ) =
      ((7172412 : ℝ) * u ^ 7 + (-235448292 : ℝ) * u ^ 4 + (407172412 : ℝ) * u ^ 3 + (-1056551760 : ℝ) * u + (1735862060 : ℝ)) + ((14344824 : ℝ) * u ^ 4 + (-235448292 : ℝ) * u + (407172412 : ℝ)) * v + (7172412 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

/-- The refined negative scalar estimate for `5` reciprocal ratios at least one. -/
lemma normalized_neg_four_five_max_le_7172412_100000000 {u X Y : ℝ}
    (hu : 1 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 + 4 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ (7172412 : ℝ) / 100000000 := by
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
  have hpoly := tight_five_cleared_poly_nonneg hu hX
  nlinarith [hpoly]


/-! ## k = 4: four smaller entries, bound `766957 / 10000000` -/

lemma tight_four_boundary_poly_nonneg {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ (766957 : ℝ) * u ^ 7 + (-24631301 : ℝ) * u ^ 4 + (40766957 : ℝ) * u ^ 3 + (-80796516 : ℝ) * u + (133067828 : ℝ) := by
  have hu0 : 0 ≤ u := by linarith
  have hcert :
      (766957 : ℝ) * u ^ 7 + (-24631301 : ℝ) * u ^ 4 + (40766957 : ℝ) * u ^ 3 + (-80796516 : ℝ) * u + (133067828 : ℝ) =
        ((766957 : ℝ) * u ^ 5 + (2074618685/648 : ℝ) * u ^ 4 + (5611843542925/559872 : ℝ) * u ^ 3 + (1775791551237341/544195584 : ℝ) * u ^ 2 + (30250196959296396257/2821109907456 : ℝ) * u + (18613253474837313938045/609359740010496 : ℝ)) * (u - (2705/1296 : ℝ)) ^ 2 +
          (56771319563923030939/4738381338321616896 : ℝ) * (u - 1) + (11647940725562396494507/1023490369077469249536 : ℝ) := by
    ring
  rw [hcert]
  have hQ : 0 ≤ ((766957 : ℝ) * u ^ 5 + (2074618685/648 : ℝ) * u ^ 4 + (5611843542925/559872 : ℝ) * u ^ 3 + (1775791551237341/544195584 : ℝ) * u ^ 2 + (30250196959296396257/2821109907456 : ℝ) * u + (18613253474837313938045/609359740010496 : ℝ)) := by positivity
  have hsq : 0 ≤ (u - (2705/1296 : ℝ)) ^ 2 := sq_nonneg _
  have hlin : 0 ≤ (56771319563923030939/4738381338321616896 : ℝ) * (u - 1) + (11647940725562396494507/1023490369077469249536 : ℝ) := by
    have hs : 0 ≤ (56771319563923030939/4738381338321616896 : ℝ) := by norm_num
    have hst : 0 ≤ (11647940725562396494507/1023490369077469249536 : ℝ) := by norm_num
    have hu1 : 0 ≤ u - 1 := by linarith
    nlinarith [mul_nonneg hs hu1]
  have hprod := mul_nonneg hQ hsq
  linarith

lemma tight_four_deriv_poly_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (1533914 : ℝ) * u ^ 4 + (-24631301 : ℝ) * u + (40766957 : ℝ) := by
  have hcert :
      (1533914 : ℝ) * u ^ 4 + (-24631301 : ℝ) * u + (40766957 : ℝ) =
        ((1533914 : ℝ) * u ^ 2 + (15339140/3 : ℝ) * u + (38347850/3 : ℝ)) * (u - (5/3 : ℝ)) ^ 2 +
          ((101911873/27 : ℝ) * u + (142011589/27 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma tight_four_cleared_poly_nonneg {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 3 ≤ X) :
    0 ≤ (766957 : ℝ) * u * X ^ 2 + ((-29233043 : ℝ) * u + (40766957 : ℝ)) * X + (10766957 : ℝ) := by
  let v : ℝ := X - (u ^ 3 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := tight_four_boundary_poly_nonneg hu
  have hD := tight_four_deriv_poly_nonneg hu0
  have hprod : 0 ≤ ((1533914 : ℝ) * u ^ 4 + (-24631301 : ℝ) * u + (40766957 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (766957 : ℝ) * u * v ^ 2 := by positivity
  have hid : (766957 : ℝ) * u * X ^ 2 + ((-29233043 : ℝ) * u + (40766957 : ℝ)) * X + (10766957 : ℝ) =
      ((766957 : ℝ) * u ^ 7 + (-24631301 : ℝ) * u ^ 4 + (40766957 : ℝ) * u ^ 3 + (-80796516 : ℝ) * u + (133067828 : ℝ)) + ((1533914 : ℝ) * u ^ 4 + (-24631301 : ℝ) * u + (40766957 : ℝ)) * v + (766957 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

/-- The refined negative scalar estimate for `four` reciprocal ratios at least one. -/
lemma normalized_neg_four_four_max_le_766957_10000000 {u X Y : ℝ}
    (hu : 1 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 + 3 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ (766957 : ℝ) / 10000000 := by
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
  have hpoly := tight_four_cleared_poly_nonneg hu hX
  nlinarith [hpoly]


/-! ## k = 3: three smaller entries, bound `8254861 / 100000000` -/

/-- Boundary certificate for the refined `8254861 / 100000000` scalar bound. -/
lemma tight_three_boundary_poly_nonneg {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ (8254861 : ℝ) * u ^ 7 + (-258725695 : ℝ) * u ^ 4 + (408254861 : ℝ) * u ^ 3 + (-550470834 : ℝ) * u + (924764583 : ℝ) := by
  have hu0 : 0 ≤ u := by linarith
  have hcert :
      (8254861 : ℝ) * u ^ 7 + (-258725695 : ℝ) * u ^ 4 + (408254861 : ℝ) * u ^ 3 + (-550470834 : ℝ) * u + (924764583 : ℝ) =
        ((8254861 : ℝ) * u ^ 5 + (71949368476/2119 : ℝ) * u ^ 4 + (470333021727612/4490161 : ℝ) * u ^ 3 + (271263677790413623/9514651159 : ℝ) * u ^ 2 + (1662741412896285537681/20161545805921 : ℝ) * u + (9340569898965331590577424/42722315562746599 : ℝ)) * (u - (4358/2119 : ℝ)) ^ 2 +
          (3026881141194438929546/90528586677460043281 : ℝ) * (u - 1) + (30510364437554666628150375/191830075169537831712439 : ℝ) := by
    ring
  rw [hcert]
  have hQ : 0 ≤ ((8254861 : ℝ) * u ^ 5 + (71949368476/2119 : ℝ) * u ^ 4 + (470333021727612/4490161 : ℝ) * u ^ 3 + (271263677790413623/9514651159 : ℝ) * u ^ 2 + (1662741412896285537681/20161545805921 : ℝ) * u + (9340569898965331590577424/42722315562746599 : ℝ)) := by positivity
  have hsq : 0 ≤ (u - (4358/2119 : ℝ)) ^ 2 := sq_nonneg _
  have hlin : 0 ≤ (3026881141194438929546/90528586677460043281 : ℝ) * (u - 1) + (30510364437554666628150375/191830075169537831712439 : ℝ) := by
    have hs : 0 ≤ (3026881141194438929546/90528586677460043281 : ℝ) := by norm_num
    have hst : 0 ≤ (30510364437554666628150375/191830075169537831712439 : ℝ) := by norm_num
    have hu1 : 0 ≤ u - 1 := by linarith
    nlinarith [mul_nonneg hs hu1]
  have hprod := mul_nonneg hQ hsq
  linarith

lemma tight_three_deriv_poly_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (16509722 : ℝ) * u ^ 4 + (-258725695 : ℝ) * u + (408254861 : ℝ) := by
  have hcert :
      (16509722 : ℝ) * u ^ 4 + (-258725695 : ℝ) * u + (408254861 : ℝ) =
        ((16509722 : ℝ) * u ^ 2 + (165097220/3 : ℝ) * u + (412743050/3 : ℝ)) * (u - (5/3 : ℝ)) ^ 2 +
          ((1269267235/27 : ℝ) * u + (704304997/27 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma tight_three_cleared_poly_nonneg {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 2 ≤ X) :
    0 ≤ (8254861 : ℝ) * u * X ^ 2 + ((-291745139 : ℝ) * u + (408254861 : ℝ)) * X + (108254861 : ℝ) := by
  let v : ℝ := X - (u ^ 3 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := tight_three_boundary_poly_nonneg hu
  have hD := tight_three_deriv_poly_nonneg hu0
  have hprod : 0 ≤ ((16509722 : ℝ) * u ^ 4 + (-258725695 : ℝ) * u + (408254861 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (8254861 : ℝ) * u * v ^ 2 := by positivity
  have hid : (8254861 : ℝ) * u * X ^ 2 + ((-291745139 : ℝ) * u + (408254861 : ℝ)) * X + (108254861 : ℝ) =
      ((8254861 : ℝ) * u ^ 7 + (-258725695 : ℝ) * u ^ 4 + (408254861 : ℝ) * u ^ 3 + (-550470834 : ℝ) * u + (924764583 : ℝ)) + ((16509722 : ℝ) * u ^ 4 + (-258725695 : ℝ) * u + (408254861 : ℝ)) * v + (8254861 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

/-- The refined negative scalar estimate for `3` reciprocal ratios at least one. -/
lemma normalized_neg_four_three_max_le_8254861_100000000 {u X Y : ℝ}
    (hu : 1 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 + 2 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ (8254861 : ℝ) / 100000000 := by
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
  have hpoly := tight_three_cleared_poly_nonneg hu hX
  nlinarith [hpoly]


/-! ## k = 2: two smaller entries, bound `8954408 / 100000000` -/

lemma tight_two_boundary_poly_nonneg {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ (8954408 : ℝ) * u ^ 7 + (-273136776 : ℝ) * u ^ 4 + (408954408 : ℝ) * u ^ 3 + (-282091184 : ℝ) * u + (517908816 : ℝ) := by
  have hu0 : 0 ≤ u := by linarith
  have hcert :
      (8954408 : ℝ) * u ^ 7 + (-273136776 : ℝ) * u ^ 4 + (408954408 : ℝ) * u ^ 3 + (-282091184 : ℝ) * u + (517908816 : ℝ) =
        ((8954408 : ℝ) * u ^ 5 + (22669553494213/625000 : ℝ) * u ^ 4 + (1377400687465618733007/12500000000000 : ℝ) * u ^ 3 + (763451499885450979418067397/31250000000000000000 : ℝ) * u ^ 2 + (13977437634895352832310676846536261/250000000000000000000000000 : ℝ) * u + (789116544184432279376773954244255579648079/6250000000000000000000000000000000 : ℝ)) * (u - (20253313/10000000 : ℝ)) ^ 2 +
          (6365202465040317929355132035648754272283363/125000000000000000000000000000000000000000 : ℝ) * (u - 1) + (49369074074806458498414093228463180645713025486449/625000000000000000000000000000000000000000000000 : ℝ) := by
    ring
  rw [hcert]
  have hQ : 0 ≤ ((8954408 : ℝ) * u ^ 5 + (22669553494213/625000 : ℝ) * u ^ 4 + (1377400687465618733007/12500000000000 : ℝ) * u ^ 3 + (763451499885450979418067397/31250000000000000000 : ℝ) * u ^ 2 + (13977437634895352832310676846536261/250000000000000000000000000 : ℝ) * u + (789116544184432279376773954244255579648079/6250000000000000000000000000000000 : ℝ)) := by positivity
  have hsq : 0 ≤ (u - (20253313/10000000 : ℝ)) ^ 2 := sq_nonneg _
  have hlin : 0 ≤ (6365202465040317929355132035648754272283363/125000000000000000000000000000000000000000 : ℝ) * (u - 1) + (49369074074806458498414093228463180645713025486449/625000000000000000000000000000000000000000000000 : ℝ) := by
    have hs : 0 ≤ (6365202465040317929355132035648754272283363/125000000000000000000000000000000000000000 : ℝ) := by norm_num
    have hst : 0 ≤ (49369074074806458498414093228463180645713025486449/625000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    have hu1 : 0 ≤ u - 1 := by linarith
    nlinarith [mul_nonneg hs hu1]
  have hprod := mul_nonneg hQ hsq
  linarith

lemma tight_two_deriv_poly_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (17908816 : ℝ) * u ^ 4 + (-273136776 : ℝ) * u + (408954408 : ℝ) := by
  have hcert :
      (17908816 : ℝ) * u ^ 4 + (-273136776 : ℝ) * u + (408954408 : ℝ) =
        ((17908816 : ℝ) * u ^ 2 + (286541056/5 : ℝ) * u + (3438492672/25 : ℝ)) * (u - (8/5 : ℝ)) ^ 2 +
          ((2535158168/125 : ℝ) * u + (35532973992/625 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma tight_two_cleared_poly_nonneg {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 1 ≤ X) :
    0 ≤ (8954408 : ℝ) * u * X ^ 2 + ((-291045592 : ℝ) * u + (408954408 : ℝ)) * X + (108954408 : ℝ) := by
  let v : ℝ := X - (u ^ 3 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := tight_two_boundary_poly_nonneg hu
  have hD := tight_two_deriv_poly_nonneg hu0
  have hprod : 0 ≤ ((17908816 : ℝ) * u ^ 4 + (-273136776 : ℝ) * u + (408954408 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (8954408 : ℝ) * u * v ^ 2 := by positivity
  have hid : (8954408 : ℝ) * u * X ^ 2 + ((-291045592 : ℝ) * u + (408954408 : ℝ)) * X + (108954408 : ℝ) =
      ((8954408 : ℝ) * u ^ 7 + (-273136776 : ℝ) * u ^ 4 + (408954408 : ℝ) * u ^ 3 + (-282091184 : ℝ) * u + (517908816 : ℝ)) + ((17908816 : ℝ) * u ^ 4 + (-273136776 : ℝ) * u + (408954408 : ℝ)) * v + (8954408 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

/-- The refined negative scalar estimate for `two` reciprocal ratios at least one. -/
lemma normalized_neg_four_two_max_le_8954408_100000000 {u X Y : ℝ}
    (hu : 1 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 + 1 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ (8954408 : ℝ) / 100000000 := by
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
  have hpoly := tight_two_cleared_poly_nonneg hu hX
  nlinarith [hpoly]

/-- In a six-entry menu with four negative and two nonnegative exponent-four
coefficients, ordering the four negative entries gives total negative mass at
most `32051251 / 100000000`. -/
lemma sum_neg_menuCoeff_four_le_32051251_100000000_of_four_neg_two_pos
    {t : Finset A} (ht : t.Nonempty) (hcard : t.card ≤ 6) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 4 q a)
    (hn4 : (t.filter fun a => f a < 0).card = 4)
    (hp2 : (t.filter fun a => ¬ f a < 0).card = 2) :
    (∑ x ∈ (t.filter fun a => f a < 0), -f x) ≤ 32051251 / 100000000 := by
  classical
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ x ∈ n, -f x) ≤ 32051251 / 100000000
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
  have hbound3 : -f a3 ≤ 7172412 / 100000000 := by
    rw [hf a3 ha3t]
    exact neg_menuCoeff_four_le_of_smaller_card ht hq ha3t 5 (by norm_num)
      (t.erase a3) (by intro d hd; exact hd) ha3card hsmall3
      (fun u X Y hu hY0 hX hY =>
        normalized_neg_four_five_max_le_7172412_100000000 hu hY0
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
  have hbound2 : -f a2 ≤ 766957 / 10000000 := by
    rw [hf a2 ha2t]
    exact neg_menuCoeff_four_le_of_smaller_card ht hq ha2t 4 (by norm_num)
      ((t.erase a3).erase a2) hr2 hr2card hr2q
      (fun u X Y hu hY0 hX hY =>
        normalized_neg_four_four_max_le_766957_10000000 hu hY0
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
  have hbound1 : -f a1 ≤ 8254861 / 100000000 := by
    rw [hf a1 ha1t]
    exact neg_menuCoeff_four_le_of_smaller_card ht hq ha1t 3 (by norm_num)
      (((t.erase a3).erase a2).erase a1) hr1 hr1card hr1q
      (fun u X Y hu hY0 hX hY =>
        normalized_neg_four_three_max_le_8254861_100000000 hu hY0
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
  have hbound0 : -f a0 ≤ 8954408 / 100000000 := by
    rw [hf a0 ha0t]
    exact neg_menuCoeff_four_le_of_smaller_card ht hq ha0t 2 (by norm_num)
      p hr0 hp2' hr0q
      (fun u X Y hu hY0 hX hY =>
        normalized_neg_four_two_max_le_8954408_100000000 hu hY0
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

/-! ## Assembly of the `82051251 / 50000000` six-action cap -/

/-- The improved six-action absolute-coefficient cap. -/
noncomputable def sixAbsCapSymOrdered : ℝ := 82051251 / 50000000

/-- Ordered sign-case estimate for the absolute coefficient sum on at most six
actions, with the four-negative/two-nonnegative case bounded by `32051251 / 100000000`. -/
lemma sum_abs_menuCoeff_four_le_sixAbsCapSymOrdered {t : Finset A}
    (ht : t.Nonempty) (hcard : t.card ≤ 6) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ sixAbsCapSymOrdered := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 4 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ sixAbsCapSymOrdered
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
    have hcap : 1 + 2 * (2 * (3 / 28 : ℝ)) ≤ sixAbsCapSymOrdered := by
      norm_num [sixAbsCapSymOrdered]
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
      have hcap : 2 * sixPositiveCap - 1 ≤ sixAbsCapSymOrdered := by
        norm_num [sixPositiveCap, sixAbsCapSymOrdered]
      linarith
    · have hn_le : n.card ≤ 4 := by omega
      by_cases hn4 : n.card = 4
      · have hp_eq : p.card = 2 := by omega
        have hneg_sum : (∑ b ∈ n, -f b) ≤ 32051251 / 100000000 := by
          exact sum_neg_menuCoeff_four_le_32051251_100000000_of_four_neg_two_pos
            ht hcard hq (f := f) (fun a _ => rfl) hn4 hp_eq
        rw [habs]
        have hcap : 1 + 2 * (32051251 / 100000000 : ℝ) ≤ sixAbsCapSymOrdered := by
          norm_num [sixAbsCapSymOrdered]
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
        have hcap : 1 + 2 * (27 / 100 : ℝ) ≤ sixAbsCapSymOrdered := by
          norm_num [sixAbsCapSymOrdered]
        linarith

/-! ## Explicit `82051251 / 50000000` cap and exact symmetric bracket -/

/-- The improved cap as a canonical six-action menu bound. -/
lemma menuMeanBound_fin_six_four_sixAbsCapSymOrdered :
    MenuMeanBound (Fin 6) 6 4 sixAbsCapSymOrdered := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_sixAbsCapSymOrdered ht hcard hq

/-- The improved cap uniformly over all action types. -/
lemma universalMenuBound_six_four_sixAbsCapSymOrdered :
    UniversalMenuBound 6 4 sixAbsCapSymOrdered := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_sixAbsCapSymOrdered ht hcard hq

/-- Upper bound for the six-action exponent-four sharp constant. -/
lemma sharpMenuConstant_six_four_le_sixAbsCapSymOrdered :
    sharpMenuConstant 6 4 ≤ sixAbsCapSymOrdered :=
  sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_six_four_sixAbsCapSymOrdered

/-- Explicit-fraction form of the canonical finite menu cap. -/
lemma menuMeanBound_fin_six_four_82051251_50000000 :
    MenuMeanBound (Fin 6) 6 4 (82051251 / 50000000) := by
  change MenuMeanBound (Fin 6) 6 4 sixAbsCapSymOrdered
  exact menuMeanBound_fin_six_four_sixAbsCapSymOrdered

/-- Explicit-fraction form of the universal cap. -/
lemma universalMenuBound_six_four_82051251_50000000 :
    UniversalMenuBound 6 4 (82051251 / 50000000) := by
  change UniversalMenuBound 6 4 sixAbsCapSymOrdered
  exact universalMenuBound_six_four_sixAbsCapSymOrdered

/-- Explicit-fraction upper bound for the sharp constant. -/
lemma sharpMenuConstant_six_four_le_82051251_50000000 :
    sharpMenuConstant 6 4 ≤ 82051251 / 50000000 := by
  change sharpMenuConstant 6 4 ≤ sixAbsCapSymOrdered
  exact sharpMenuConstant_six_four_le_sixAbsCapSymOrdered

/-- The new cap is strictly smaller than the audited `8205127 / 5000000` cap. -/
lemma sixAbsCapSymOrdered_lt_8205127_5000000 :
    sixAbsCapSymOrdered < 8205127 / 5000000 := by
  norm_num [sixAbsCapSymOrdered]

/-- The sharp constant is strictly below the audited `8205127 / 5000000` cap. -/
lemma sharpMenuConstant_six_four_lt_8205127_5000000 :
    sharpMenuConstant 6 4 < 8205127 / 5000000 :=
  sharpMenuConstant_six_four_le_sixAbsCapSymOrdered.trans_lt
    sixAbsCapSymOrdered_lt_8205127_5000000

/-- The new cap strictly improves the audited `33 / 20` cap. -/
lemma sixAbsCapSymOrdered_lt_33_20 : sixAbsCapSymOrdered < 33 / 20 := by
  norm_num [sixAbsCapSymOrdered]

/-- The sharp constant is strictly below the previous `33 / 20` cap. -/
lemma sharpMenuConstant_six_four_lt_33_20 : sharpMenuConstant 6 4 < 33 / 20 :=
  sharpMenuConstant_six_four_le_sixAbsCapSymOrdered.trans_lt sixAbsCapSymOrdered_lt_33_20

/-- The new cap strictly improves the earlier `8219 / 5000` cap. -/
lemma sixAbsCapSymOrdered_lt_8219_5000 : sixAbsCapSymOrdered < 8219 / 5000 := by
  norm_num [sixAbsCapSymOrdered]

/-- The sharp constant is strictly below the earlier `8219 / 5000` cap. -/
lemma sharpMenuConstant_six_four_lt_8219_5000 : sharpMenuConstant 6 4 < 8219 / 5000 :=
  sharpMenuConstant_six_four_le_sixAbsCapSymOrdered.trans_lt sixAbsCapSymOrdered_lt_8219_5000

/-- Exact rational bracket using the high-precision symmetric witness. -/
lemma sixAbsCapSymOrdered_lt_411_250 : sixAbsCapSymOrdered < 411 / 250 := by
  norm_num [sixAbsCapSymOrdered]

/-- The strengthened cap is strictly below the audited `411 / 250` cap. -/
lemma sharpMenuConstant_six_four_lt_411_250 : sharpMenuConstant 6 4 < 411 / 250 :=
  sharpMenuConstant_six_four_le_sixAbsCapSymOrdered.trans_lt sixAbsCapSymOrdered_lt_411_250

theorem sharpMenuConstant_six_four_bracket_82051251_50000000 :
    sixSymFourWitnessValue ≤ sharpMenuConstant 6 4 ∧
      sharpMenuConstant 6 4 ≤ sixAbsCapSymOrdered :=
  ⟨sixSymFourWitnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_six_four_le_sixAbsCapSymOrdered⟩

/-- The exact bracket has width below `1 / 10`. -/
lemma sharpMenuConstant_six_four_bracket_82051251_50000000_width_lt_one_tenth :
    0 < sixAbsCapSymOrdered - sixSymFourWitnessValue ∧
      sixAbsCapSymOrdered - sixSymFourWitnessValue < 1 / 10 := by
  constructor <;> norm_num [sixAbsCapSymOrdered, sixSymFourWitnessValue]

/-- The exact bracket has width below `47 / 500`. -/
lemma sharpMenuConstant_six_four_bracket_82051251_50000000_width_lt_47_500 :
    0 < sixAbsCapSymOrdered - sixSymFourWitnessValue ∧
      sixAbsCapSymOrdered - sixSymFourWitnessValue < 47 / 500 := by
  constructor <;> norm_num [sixAbsCapSymOrdered, sixSymFourWitnessValue]

/-- The new bracket is strictly narrower than the earlier `8219 / 5000` bracket. -/
lemma sharpMenuConstant_six_four_bracket_improves_8219_5000 :
    sixAbsCapSymOrdered - sixSymFourWitnessValue <
      8219 / 5000 - sixSymFourWitnessValue := by
  linarith [sixAbsCapSymOrdered_lt_8219_5000]


/-- The new cap strictly improves the audited `82051253 / 50000000` cap. -/
lemma sixAbsCapSymOrdered_lt_82051253_50000000 :
    sixAbsCapSymOrdered < 82051253 / 50000000 := by
  norm_num [sixAbsCapSymOrdered]

/-- The sharp constant is strictly below the audited `82051253 / 50000000` cap. -/
lemma sharpMenuConstant_six_four_lt_82051253_50000000 :
    sharpMenuConstant 6 4 < 82051253 / 50000000 :=
  sharpMenuConstant_six_four_le_sixAbsCapSymOrdered.trans_lt
    sixAbsCapSymOrdered_lt_82051253_50000000

end SafeAgents.Rough.Cap4.SixFourSymOrderedM7
