import Trial.Rules.RoughCapSixFiveOrdered

/-!
# Tightened six-action exponent-five cap: `2066951 / 1250000`

This retains the ordered case split of `RoughCapSixFiveFurther` and sharpens
only the `k = 1` ordered negative scalar bound from `9072165/100000000` to
`9072163/100000000`.  The four-negative sum is therefore
`16339020/50000000`, giving the absolute-coefficient cap
`2066951/1250000 = 1.6535608`, strictly below `41339021/25000000`.
The new boundary and derivative certificates are exact rational
square-plus-linear decompositions.
-/

namespace SafeAgents.Rough.Cap4.SixFiveTightM10

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

/-- New ordered scalar bound for four smaller entries. -/
noncomputable def furtherNegK4Cap : ℝ := 7359802 / 100000000

/-- New ordered scalar bound for three smaller entries. -/
noncomputable def furtherNegK3Cap : ℝ := 7841470 / 100000000

/-- New ordered scalar bound for two smaller entries. -/
noncomputable def furtherNegK2Cap : ℝ := 8404605 / 100000000

/-- New ordered scalar bound for one smaller entry. -/
noncomputable def furtherNegK1Cap : ℝ := 9072163 / 100000000

/-- New six-action exponent-five absolute-coefficient cap. -/
noncomputable def sixFiveFurtherAbsCap : ℝ := 2066951 / 1250000

set_option maxHeartbeats 1000000 in
lemma refine_further_boundary_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ((9072163/100000000 : ℝ)) * u ^ 9 + ((-372783511/100000000 : ℝ)) * u ^ 5 + ((509072163/100000000 : ℝ)) * u ^ 4 + ((-190927837/50000000 : ℝ)) * u + ((309072163/50000000 : ℝ)) := by
  have hcert :
      ((9072163/100000000 : ℝ)) * u ^ 9 + ((-372783511/100000000 : ℝ)) * u ^ 5 + ((509072163/100000000 : ℝ)) * u ^ 4 + ((-190927837/50000000 : ℝ)) * u + ((309072163/50000000 : ℝ)) =
        (((9072163/100000000 : ℝ)) * u ^ 7 + ((783975782963553/2500000000000000 : ℝ)) * u ^ 6 + ((203243050727808558424929/250000000000000000000000 : ℝ)) * u ^ 5 + ((5854452050234504347544921057433/3125000000000000000000000000000 : ℝ)) * u ^ 4 + ((39936193885053367714902899531154191923/125000000000000000000000000000000000000 : ℝ)) * u ^ 3 + ((9360135043064166703264772029273021613705868339/15625000000000000000000000000000000000000000000 : ℝ)) * u ^ 2 + ((1744297767066587530235875153175009982353362144105137021/1562500000000000000000000000000000000000000000000000000 : ℝ)) * u + ((20209065372063480299388748566037028365052345616877705071067593/9765625000000000000000000000000000000000000000000000000000000 : ℝ))) * (u - ((86415531/50000000 : ℝ))) ^ 2 +
        (((1825643783470376022858819408708230667603502085011999289073881947/3906250000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * u + ((36358722543836363117414241489662362729402027207120104451450888146520127/24414062500000000000000000000000000000000000000000000000000000000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 1000000 in
lemma refine_further_deriv_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ((9072163/50000000 : ℝ)) * u ^ 5 + ((-372783511/100000000 : ℝ)) * u + ((509072163/100000000 : ℝ)) := by
  have hcert :
      ((9072163/50000000 : ℝ)) * u ^ 5 + ((-372783511/100000000 : ℝ)) * u + ((509072163/100000000 : ℝ)) =
        (((9072163/50000000 : ℝ)) * u ^ 3 + ((807422507/1562500000 : ℝ)) * u ^ 2 + ((215581809369/195312500000 : ℝ)) * u + ((6395593677947/3051757812500 : ℝ))) * (u - ((178/125 : ℝ))) ^ 2 +
        (((12330921746181/4882812500000000 : ℝ)) * u + ((2566818139722578503/3051757812500000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

lemma refine_further_cleared_poly_nonneg_k1 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ ((9072163/100000000 : ℝ)) * u * X ^ 2 +
      ((((9072163/100000000 : ℝ)) - 4) * u + (((9072163/100000000 : ℝ)) + 5)) * X +
      (((9072163/100000000 : ℝ)) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_further_boundary_poly_nonneg_k1 hu
  have hD := refine_further_deriv_poly_nonneg_k1 hu
  have hprod : 0 ≤ (((9072163/50000000 : ℝ)) * u ^ 5 + ((-372783511/100000000 : ℝ)) * u + ((509072163/100000000 : ℝ))) * v := mul_nonneg hD hv
  have hsq : 0 ≤ ((9072163/100000000 : ℝ)) * u * v ^ 2 := by positivity
  have hid : ((9072163/100000000 : ℝ)) * u * X ^ 2 +
      ((((9072163/100000000 : ℝ)) - 4) * u + (((9072163/100000000 : ℝ)) + 5)) * X +
      (((9072163/100000000 : ℝ)) + 1) =
      (((9072163/100000000 : ℝ)) * u ^ 9 + ((-372783511/100000000 : ℝ)) * u ^ 5 + ((509072163/100000000 : ℝ)) * u ^ 4 + ((-190927837/50000000 : ℝ)) * u + ((309072163/50000000 : ℝ))) +
        (((9072163/50000000 : ℝ)) * u ^ 5 + ((-372783511/100000000 : ℝ)) * u + ((509072163/100000000 : ℝ))) * v +
        ((9072163/100000000 : ℝ)) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_further_negative_five_k1_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ ((9072163/100000000 : ℝ)) := by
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
  have hpoly := refine_further_cleared_poly_nonneg_k1 hu hX
  have hdiff : ((9072163/100000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      ((9072163/100000000 : ℝ)) * u * X ^ 2 +
      ((((9072163/100000000 : ℝ)) - 4) * u + (((9072163/100000000 : ℝ)) + 5)) * X +
      (((9072163/100000000 : ℝ)) + 1) := by ring
  have hnonneg : 0 ≤ ((9072163/100000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

set_option maxHeartbeats 1000000 in
lemma refine_further_boundary_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ((1680921/20000000 : ℝ)) * u ^ 9 + ((-14319079/4000000 : ℝ)) * u ^ 5 + ((101680921/20000000 : ℝ)) * u ^ 4 + ((-74957237/10000000 : ℝ)) * u + ((225042763/20000000 : ℝ)) := by
  have hcert :
      ((1680921/20000000 : ℝ)) * u ^ 9 + ((-14319079/4000000 : ℝ)) * u ^ 5 + ((101680921/20000000 : ℝ)) * u ^ 4 + ((-74957237/10000000 : ℝ)) * u + ((225042763/20000000 : ℝ)) =
        (((1680921/20000000 : ℝ)) * u ^ 7 + ((58782138511437/200000000000000 : ℝ)) * u ^ 6 + ((6166868891478715929267/8000000000000000000000 : ℝ)) * u ^ 5 + ((71885540002727439117835018533/40000000000000000000000000000 : ℝ)) * u ^ 4 + ((222798855346759083256196811597661001/640000000000000000000000000000000000 : ℝ)) * u ^ 3 + ((25826308872211845359025811917026269832561591/32000000000000000000000000000000000000000000 : ℝ)) * u ^ 2 + ((2250284483706879944837692865254498057179616987774663/1280000000000000000000000000000000000000000000000000 : ℝ)) * u ^ 1 + ((11777379874308090273321151419520607456526924349575222388373/3200000000000000000000000000000000000000000000000000000000 : ℝ))) * (u - (34970197/20000000 : ℝ)) ^ 2 +
        ((249881048657107928524093851995229739322778681539161928875329/512000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u + (6112749844597689053196592585596983092713753657686138236925528492243/1280000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 1000000 in
lemma refine_further_deriv_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ((1680921/10000000 : ℝ)) * u ^ 5 + ((-14319079/4000000 : ℝ)) * u + ((101680921/20000000 : ℝ)) := by
  have hcert :
      ((1680921/10000000 : ℝ)) * u ^ 5 + ((-14319079/4000000 : ℝ)) * u + ((101680921/20000000 : ℝ)) =
        (((1680921/10000000 : ℝ)) * u ^ 3 + ((2415483477/5000000000 : ℝ)) * u ^ 2 + ((10413149269347/10000000000000 : ℝ)) * u ^ 1 + ((4987898500017213/2500000000000000 : ℝ))) * (u - (1437/1000 : ℝ)) ^ 2 +
        ((8070644524735081/2000000000000000000 : ℝ) * u + (2410259347317955688603/2500000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma refine_further_cleared_poly_nonneg_k2 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (1680921/20000000 : ℝ) * u * X ^ 2 +
      (((1680921/20000000 : ℝ) - 4) * u + ((1680921/20000000 : ℝ) + 5)) * X +
      ((1680921/20000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_further_boundary_poly_nonneg_k2 hu
  have hD := refine_further_deriv_poly_nonneg_k2 hu
  have hprod : 0 ≤ (((1680921/10000000 : ℝ)) * u ^ 5 + ((-14319079/4000000 : ℝ)) * u + ((101680921/20000000 : ℝ))) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (1680921/20000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (1680921/20000000 : ℝ) * u * X ^ 2 +
      (((1680921/20000000 : ℝ) - 4) * u + ((1680921/20000000 : ℝ) + 5)) * X +
      ((1680921/20000000 : ℝ) + 1) =
      (((1680921/20000000 : ℝ)) * u ^ 9 + ((-14319079/4000000 : ℝ)) * u ^ 5 + ((101680921/20000000 : ℝ)) * u ^ 4 + ((-74957237/10000000 : ℝ)) * u + ((225042763/20000000 : ℝ))) +
        (((1680921/10000000 : ℝ)) * u ^ 5 + ((-14319079/4000000 : ℝ)) * u + ((101680921/20000000 : ℝ))) * v +
        (1680921/20000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_further_negative_five_k2_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (1680921/20000000 : ℝ) := by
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
  have hpoly := refine_further_cleared_poly_nonneg_k2 hu hX
  have hdiff : (1680921/20000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (1680921/20000000 : ℝ) * u * X ^ 2 +
        (((1680921/20000000 : ℝ) - 4) * u + ((1680921/20000000 : ℝ) + 5)) * X +
        ((1680921/20000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (1680921/20000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

set_option maxHeartbeats 1000000 in
lemma refine_further_boundary_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ((784147/10000000 : ℝ)) * u ^ 9 + ((-34510971/10000000 : ℝ)) * u ^ 5 + ((50784147/10000000 : ℝ)) * u ^ 4 + ((-27647559/2500000 : ℝ)) * u + ((40784147/2500000 : ℝ)) := by
  have hcert :
      ((784147/10000000 : ℝ)) * u ^ 9 + ((-34510971/10000000 : ℝ)) * u ^ 5 + ((50784147/10000000 : ℝ)) * u ^ 4 + ((-27647559/2500000 : ℝ)) * u + ((40784147/2500000 : ℝ)) =
        (((784147/10000000 : ℝ)) * u ^ 7 + ((13865167279509/50000000000000 : ℝ)) * u ^ 6 + ((735485299397053119369/1000000000000000000000 : ℝ)) * u ^ 5 + ((4334912844895961835851798181/2500000000000000000000000000 : ℝ)) * u ^ 4 + ((7627323681785128099370610111320307/20000000000000000000000000000000000 : ℝ)) * u ^ 3 + ((502932024908655965785415772855055909101087/500000000000000000000000000000000000000000 : ℝ)) * u ^ 2 + ((23647741923597056191934898563022987442733098357941/10000000000000000000000000000000000000000000000000 : ℝ)) * u ^ 1 + ((65223801759925579046656563812413188777903986714437713861/12500000000000000000000000000000000000000000000000000000 : ℝ))) * (u - (17681847/10000000 : ℝ)) ^ 2 +
        ((497773442266331883689900151087777137463972483127679831403/1000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u + (1024978137743406928801337050361043011140452282347364861794039851/1250000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 1000000 in
lemma refine_further_deriv_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ((784147/5000000 : ℝ)) * u ^ 5 + ((-34510971/10000000 : ℝ)) * u + ((50784147/10000000 : ℝ)) := by
  have hcert :
      ((784147/5000000 : ℝ)) * u ^ 5 + ((-34510971/10000000 : ℝ)) * u + ((50784147/10000000 : ℝ)) =
        (((784147/5000000 : ℝ)) * u ^ 3 + ((1136229003/2500000000 : ℝ)) * u ^ 2 + ((4939187476041/5000000000000 : ℝ)) * u ^ 1 + ((2385627550927803/1250000000000000 : ℝ))) * (u - (1449/1000 : ℝ)) ^ 2 +
        ((5677221294386547/1000000000000000000 : ℝ) * u + (1339152383444433893397/1250000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma refine_further_cleared_poly_nonneg_k3 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ (784147/10000000 : ℝ) * u * X ^ 2 +
      (((784147/10000000 : ℝ) - 4) * u + ((784147/10000000 : ℝ) + 5)) * X +
      ((784147/10000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_further_boundary_poly_nonneg_k3 hu
  have hD := refine_further_deriv_poly_nonneg_k3 hu
  have hprod : 0 ≤ (((784147/5000000 : ℝ)) * u ^ 5 + ((-34510971/10000000 : ℝ)) * u + ((50784147/10000000 : ℝ))) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (784147/10000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (784147/10000000 : ℝ) * u * X ^ 2 +
      (((784147/10000000 : ℝ) - 4) * u + ((784147/10000000 : ℝ) + 5)) * X +
      ((784147/10000000 : ℝ) + 1) =
      (((784147/10000000 : ℝ)) * u ^ 9 + ((-34510971/10000000 : ℝ)) * u ^ 5 + ((50784147/10000000 : ℝ)) * u ^ 4 + ((-27647559/2500000 : ℝ)) * u + ((40784147/2500000 : ℝ))) +
        (((784147/5000000 : ℝ)) * u ^ 5 + ((-34510971/10000000 : ℝ)) * u + ((50784147/10000000 : ℝ))) * v +
        (784147/10000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_further_negative_five_k3_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (784147/10000000 : ℝ) := by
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
  have hpoly := refine_further_cleared_poly_nonneg_k3 hu hX
  have hdiff : (784147/10000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (784147/10000000 : ℝ) * u * X ^ 2 +
        (((784147/10000000 : ℝ) - 4) * u + ((784147/10000000 : ℝ) + 5)) * X +
        ((784147/10000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (784147/10000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

set_option maxHeartbeats 1000000 in
lemma refine_further_boundary_poly_nonneg_k4 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ((3679901/50000000 : ℝ)) * u ^ 9 + ((-166880891/50000000 : ℝ)) * u ^ 5 + ((253679901/50000000 : ℝ)) * u ^ 4 + ((-36320099/2500000 : ℝ)) * u + ((213679901/10000000 : ℝ)) := by
  have hcert :
      ((3679901/50000000 : ℝ)) * u ^ 9 + ((-166880891/50000000 : ℝ)) * u ^ 5 + ((253679901/50000000 : ℝ)) * u ^ 4 + ((-36320099/2500000 : ℝ)) * u + ((213679901/10000000 : ℝ)) =
        (((3679901/50000000 : ℝ)) * u ^ 7 + ((657639748065161/2500000000000000 : ℝ)) * u ^ 6 + ((352582885981341697434063/500000000000000000000000 : ℝ)) * u ^ 5 + ((21003510720248265740107287694481/12500000000000000000000000000000 : ℝ)) * u ^ 4 + ((415946066242585803477671659170482250541/1000000000000000000000000000000000000000 : ℝ)) * u ^ 3 + ((298462464322064082520578662662957290916900126603/250000000000000000000000000000000000000000000000 : ℝ)) * u ^ 2 + ((146932579244391426543620832926445002714107158284657478227/50000000000000000000000000000000000000000000000000000000 : ℝ)) * u ^ 1 + ((4181574363068487013572778752953108097455216106596819269575316321/625000000000000000000000000000000000000000000000000000000000000 : ℝ))) * (u - (178711261/100000000 : ℝ)) ^ 2 +
        ((226285751161969592394799130060433243052936851912294133427798117029/500000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u + (8667995777401718653476322819941930577408957271264850445801771783591315159/6250000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 1000000 in
lemma refine_further_deriv_poly_nonneg_k4 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ((3679901/25000000 : ℝ)) * u ^ 5 + ((-166880891/50000000 : ℝ)) * u + ((253679901/50000000 : ℝ)) := by
  have hcert :
      ((3679901/25000000 : ℝ)) * u ^ 5 + ((-166880891/50000000 : ℝ)) * u + ((253679901/50000000 : ℝ)) =
        (((3679901/25000000 : ℝ)) * u ^ 3 + ((268632773/625000000 : ℝ)) * u ^ 2 + ((58830577287/62500000000 : ℝ)) * u ^ 1 + ((1431544047317/781250000000 : ℝ))) * (u - (73/50 : ℝ)) ^ 2 +
        ((202158579141/31250000000000 : ℝ) * u + (2280672904660207/1953125000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma refine_further_cleared_poly_nonneg_k4 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 4 ≤ X) :
    0 ≤ (3679901/50000000 : ℝ) * u * X ^ 2 +
      (((3679901/50000000 : ℝ) - 4) * u + ((3679901/50000000 : ℝ) + 5)) * X +
      ((3679901/50000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 4)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_further_boundary_poly_nonneg_k4 hu
  have hD := refine_further_deriv_poly_nonneg_k4 hu
  have hprod : 0 ≤ (((3679901/25000000 : ℝ)) * u ^ 5 + ((-166880891/50000000 : ℝ)) * u + ((253679901/50000000 : ℝ))) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (3679901/50000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (3679901/50000000 : ℝ) * u * X ^ 2 +
      (((3679901/50000000 : ℝ) - 4) * u + ((3679901/50000000 : ℝ) + 5)) * X +
      ((3679901/50000000 : ℝ) + 1) =
      (((3679901/50000000 : ℝ)) * u ^ 9 + ((-166880891/50000000 : ℝ)) * u ^ 5 + ((253679901/50000000 : ℝ)) * u ^ 4 + ((-36320099/2500000 : ℝ)) * u + ((213679901/10000000 : ℝ))) +
        (((3679901/25000000 : ℝ)) * u ^ 5 + ((-166880891/50000000 : ℝ)) * u + ((253679901/50000000 : ℝ))) * v +
        (3679901/50000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_further_negative_five_k4_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 4 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (3679901/50000000 : ℝ) := by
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
  have hpoly := refine_further_cleared_poly_nonneg_k4 hu hX
  have hdiff : (3679901/50000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (3679901/50000000 : ℝ) * u * X ^ 2 +
        (((3679901/50000000 : ℝ) - 4) * u + ((3679901/50000000 : ℝ) + 5)) * X +
        ((3679901/50000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (3679901/50000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

variable {A : Type} [DecidableEq A]

/-- In the four-negative/two-nonnegative case, order the negative entries by
`q`.  The largest uses the new `k = 4` scalar bound, the next the new `k = 3`
bound, the next the new `k = 2` bound, and the smallest the new `k = 1`
bound; their sum is `16339020 / 50000000`. -/
lemma sum_neg_menuCoeff_five_le_further_of_four_neg_two_pos
    {t : Finset A} (ht : t.Nonempty) (hcard : t.card ≤ 6) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a)
    (hn4 : (t.filter fun a => f a < 0).card = 4)
    (hp2 : (t.filter fun a => ¬ f a < 0).card = 2) :
    (∑ x ∈ (t.filter fun a => f a < 0), -f x) ≤ 16339020 / 50000000 := by
  classical
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ x ∈ n, -f x) ≤ 16339020 / 50000000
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
  have hbound3 : -f a3 ≤ 3679901 / 50000000 := by
    rw [hf a3 ha3t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha3t (r := t.erase a3) (k := 4) (C := 3679901 / 50000000)
      (by intro d hd; exact hd) (by rw [ha3card]) hsmall3 ?_
    intro u X Y hu hY0 hX hY
    exact refine_further_negative_five_k4_le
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
  have hbound2 : -f a2 ≤ 784147 / 10000000 := by
    rw [hf a2 ha2t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha2t (r := (t.erase a3).erase a2) (k := 3)
      (C := 784147 / 10000000) hr2 (by rw [hr2card]) hr2q ?_
    intro u X Y hu hY0 hX hY
    exact refine_further_negative_five_k3_le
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
  have hbound1 : -f a1 ≤ 1680921 / 20000000 := by
    rw [hf a1 ha1t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha1t (r := ((t.erase a3).erase a2).erase a1) (k := 2)
      (C := 1680921 / 20000000) hr1 (by rw [hr1card]) hr1q ?_
    intro u X Y hu hY0 hX hY
    exact refine_further_negative_five_k2_le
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
  have hbound0 : -f a0 ≤ 9072163 / 100000000 := by
    rw [hf a0 ha0t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha0t (r := p) (k := 1) (C := 9072163 / 100000000)
      hr0 (by rw [hp2']) hr0q ?_
    intro u X Y hu hY0 hX hY
    exact refine_further_negative_five_k1_le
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
  have hconst : (9072163 / 100000000 : ℝ) + 1680921 / 20000000 +
      784147 / 10000000 + 3679901 / 50000000 = 16339020 / 50000000 := by
    norm_num
  linarith [hbound0, hbound1, hbound2, hbound3]

/-- The further refined six-action exponent-five absolute-coefficient cap
`2066951 / 1250000`. -/
lemma sum_abs_menuCoeff_five_le_further {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 6) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ sixFiveFurtherAbsCap := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ sixFiveFurtherAbsCap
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
        sixFiveFurtherAbsCap := by
      norm_num [SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFivePositiveCap,
        sixFiveFurtherAbsCap]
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
      have hcap : (1 : ℝ) ≤ sixFiveFurtherAbsCap := by
        norm_num [sixFiveFurtherAbsCap]
      linarith
    · by_cases hn1 : n.card = 1
      · obtain ⟨x, hnx⟩ := Finset.card_eq_one.1 hn1
        have hx : x ∈ n := by rw [hnx]; simp
        obtain ⟨b, c, hb, hc, hbc⟩ := hp_two
        have hneg_sum := SafeAgents.Rough.Cap4.SixFiveOrderedM4.sum_neg_menuCoeff_five_le_refined_of_ordered_one
          ht hq hf hn1 hn_mem hp_mem hx hb hc hbc
        rw [habs]
        have hcap : 1 + 2 * (453609/5000000 : ℝ) ≤ sixFiveFurtherAbsCap := by
          norm_num [sixFiveFurtherAbsCap]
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
          have hcap : 1 + 2 * (873843/5000000 : ℝ) ≤ sixFiveFurtherAbsCap := by
            norm_num [sixFiveFurtherAbsCap]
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
            have hcap : 1 + 2 * (506367/2000000 : ℝ) ≤ sixFiveFurtherAbsCap := by
              norm_num [sixFiveFurtherAbsCap]
            linarith
          · have hn4 : n.card = 4 := by omega
            have hp2eq : p.card = 2 := by omega
            have hneg_sum := sum_neg_menuCoeff_five_le_further_of_four_neg_two_pos
              ht hcard hq hf (by simpa [n] using hn4) (by simpa [p] using hp2eq)
            rw [habs]
            have hcap : 1 + 2 * (16339020/50000000 : ℝ) = sixFiveFurtherAbsCap := by
              norm_num [sixFiveFurtherAbsCap]
            linarith

/-- The canonical finite six-action menu bound with cap `2066951 / 1250000`. -/
lemma menuMeanBound_fin_six_five_further :
    MenuMeanBound (Fin 6) 6 5 (2066951 / 1250000 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_further ht hcard hq

/-- The same refined cap uniformly over all action types. -/
lemma universalMenuBound_six_five_further :
    UniversalMenuBound 6 5 (2066951 / 1250000 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_further ht hcard hq

/-- Upper bound for the six-action exponent-five sharp constant. -/
lemma sharpMenuConstant_six_five_le_further :
    sharpMenuConstant 6 5 ≤ (2066951 / 1250000 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_six_five_further

/-- The new cap strictly improves the previous audited cap `1033477 / 625000`. -/
lemma sharpMenuConstant_six_five_lt_ordered :
    sharpMenuConstant 6 5 < (1033477 / 625000 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_six_five_le_further
  norm_num

/-- Exact rational bracket using the audited symmetric six-action witness. -/
theorem sharpMenuConstant_six_five_bracket_further :
    SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue ≤ sharpMenuConstant 6 5 ∧
      sharpMenuConstant 6 5 ≤ (2066951 / 1250000 : ℝ) :=
  ⟨SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_six_five_le_further⟩

/-- The further refined bracket still has width below `1/8`. -/
lemma sharpMenuConstant_six_five_bracket_further_width :
    0 < (2066951 / 1250000 : ℝ) -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue ∧
      (2066951 / 1250000 : ℝ) -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue < 1 / 8 := by
  constructor <;>
    norm_num [SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue]

/-- The further cap is strictly smaller than the audited `1033477 / 625000`. -/
lemma sixFiveFurtherAbsCap_lt_ordered :
    (2066951 / 1250000 : ℝ) < 1033477 / 625000 := by
  norm_num

/-- The new cap itself is strictly below `9 / 5`. -/
lemma sixFiveFurtherAbsCap_lt_nine_fifths :
    (2066951 / 1250000 : ℝ) < 9 / 5 := by
  norm_num

/-- The tightened cap strictly improves the latest previous cap. -/
lemma sixFiveTightAbsCap_lt_previous :
    (2066951 / 1250000 : ℝ) < 41339021 / 25000000 := by
  norm_num

/-- The sharp six-action exponent-five constant is strictly below the latest previous cap. -/
lemma sharpMenuConstant_six_five_lt_previous :
    sharpMenuConstant 6 5 < (41339021 / 25000000 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_six_five_le_further
  norm_num

end SafeAgents.Rough.Cap4.SixFiveTightM10
