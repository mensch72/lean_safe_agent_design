import Trial.Rules.RoughCapSixFiveTightenM22M3

/-!
# Six-action exponent-five tightening M10 (swarm m10)

The first ordered scalar bound is lowered by `10^-15`, from
`362886473651 / 4000000000000` to
`90721618412749 / 1000000000000000`, using a newly solved exact
square-plus-linear certificate.  The other three scalar bounds are unchanged.
The four-negative sum is therefore `326780355828488 / 1000000000000000`,
and the absolute-coefficient cap is
`826780355828488 / 500000000000000`, strictly below the M4 cap by
`1 / 500000000000000`.
-/

namespace SafeAgents.Rough.Cap4.SixFiveTightenM10

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

noncomputable def sixFiveTightenM10NegativeSum : ℝ := 326780355828488 / 1000000000000000

noncomputable def sixFiveTightenM10AbsCap : ℝ := 826780355828488 / 500000000000000

lemma sixFiveTightenM10AbsCap_eq :
    sixFiveTightenM10AbsCap = 1 + 2 * sixFiveTightenM10NegativeSum := by
  norm_num [sixFiveTightenM10AbsCap, sixFiveTightenM10NegativeSum]

variable {A : Type} [DecidableEq A]

set_option maxHeartbeats 20000000 in
lemma tightenM10_boundary_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (90721618412749 / 1000000000000000 : ℝ) * u ^ 9 +
      (-3727835144761753 / 1000000000000000 : ℝ) * u ^ 5 +
      (5090721618412749 / 1000000000000000 : ℝ) * u ^ 4 +
      (-1909278381587251 / 500000000000000 : ℝ) * u +
      (3090721618412749 / 500000000000000 : ℝ) := by
  have hcert :
      (90721618412749 / 1000000000000000 : ℝ) * u ^ 9 +
      (-3727835144761753 / 1000000000000000 : ℝ) * u ^ 5 +
      (5090721618412749 / 1000000000000000 : ℝ) * u ^ 4 +
      (-1909278381587251 / 500000000000000 : ℝ) * u +
      (3090721618412749 / 500000000000000 : ℝ) =
        ((34665014904724973031618945886512312877274327030541953228039975675861851 / 16751170232116242817357348949500722328899799003228003429250000000000000 : ℝ) +
          (99005211159350718587382117276490467787757859414706882716961781 / 88686451594172098852200852560337290821143481251125000000000000 : ℝ) * u +
          (4500407082940767369922648058405007170400353290162689301 / 7512584816347391352657541009299676893293000000000000000 : ℝ) * u ^ 2 +
          (25414915349311612769519674733600763150950299687 / 79548411296627762022361560503761000000000000000 : ℝ) * u ^ 3 +
          (49312827480500779383478241791395685481 / 26322289092696127485156156250000000000 : ℝ) * u ^ 4 +
          (1812723037787163450717949047087 / 2229747901902642250000000000000 : ℝ) * u ^ 5 +
          (7403899146668738648561 / 23610103250000000000000 : ℝ) * u ^ 6 +
          (90721618412749 / 1000000000000000 : ℝ) * u ^ 7) * (u - (163222378 / 94440413 : ℝ)) ^ 2 +
        ((1768593183511178111744753299270044257254290086026891155416925492790044430209 / 298807093435801513587674422922236536965285014770823099740899774261087486500000000000000 : ℝ) + (228653411013050017963772000908826339437476991610614613575177548829 / 126558994796349106854360928270077148843169508278547278161902902420000000000000 : ℝ) * u) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 20000000 in
lemma tightenM10_deriv_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (90721618412749 / 500000000000000 : ℝ) * u ^ 5 +
      (-3727835144761753 / 1000000000000000 : ℝ) * u +
      (5090721618412749 / 1000000000000000 : ℝ) := by
  have hcert :
      (90721618412749 / 500000000000000 : ℝ) * u ^ 5 +
      (-3727835144761753 / 1000000000000000 : ℝ) * u +
      (5090721618412749 / 1000000000000000 : ℝ) =
        ((90721618412749 / 42875000000000 : ℝ) +
          (272164855238247 / 245000000000000 : ℝ) * u +
          (90721618412749 / 175000000000000 : ℝ) * u ^ 2 +
          (90721618412749 / 500000000000000 : ℝ) * u ^ 3) * (u - (10 / 7 : ℝ)) ^ 2 +
        ((12982463510463872443 / 16807000000000000000 : ℝ) + (121629658701931047 / 2401000000000000000 : ℝ) * u) := by
    ring
  rw [hcert]
  positivity

lemma tightenM10_cleared_poly_nonneg_k1 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ (90721618412749 / 1000000000000000 : ℝ) * u * X ^ 2 +
      (((90721618412749 / 1000000000000000 : ℝ) - 4) * u + ((90721618412749 / 1000000000000000 : ℝ) + 5)) * X +
      ((90721618412749 / 1000000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := tightenM10_boundary_poly_nonneg_k1 hu
  have hD := tightenM10_deriv_poly_nonneg_k1 hu
  have hprod : 0 ≤ ((90721618412749 / 500000000000000 : ℝ) * u ^ 5 +
      (-3727835144761753 / 1000000000000000 : ℝ) * u +
      (5090721618412749 / 1000000000000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (90721618412749 / 1000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (90721618412749 / 1000000000000000 : ℝ) * u * X ^ 2 +
      (((90721618412749 / 1000000000000000 : ℝ) - 4) * u + ((90721618412749 / 1000000000000000 : ℝ) + 5)) * X +
      ((90721618412749 / 1000000000000000 : ℝ) + 1) =
      ((90721618412749 / 1000000000000000 : ℝ) * u ^ 9 +
      (-3727835144761753 / 1000000000000000 : ℝ) * u ^ 5 +
      (5090721618412749 / 1000000000000000 : ℝ) * u ^ 4 +
      (-1909278381587251 / 500000000000000 : ℝ) * u +
      (3090721618412749 / 500000000000000 : ℝ)) +
        ((90721618412749 / 500000000000000 : ℝ) * u ^ 5 +
      (-3727835144761753 / 1000000000000000 : ℝ) * u +
      (5090721618412749 / 1000000000000000 : ℝ)) * v +
        (90721618412749 / 1000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma tightenM10_negative_five_k1_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ ((90721618412749 / 1000000000000000 : ℝ)) := by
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
  have hpoly := tightenM10_cleared_poly_nonneg_k1 hu hX
  have hdiff : ((90721618412749 / 1000000000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (90721618412749 / 1000000000000000 : ℝ) * u * X ^ 2 +
        (((90721618412749 / 1000000000000000 : ℝ) - 4) * u + ((90721618412749 / 1000000000000000 : ℝ) + 5)) * X +
        ((90721618412749 / 1000000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ ((90721618412749 / 1000000000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

set_option maxHeartbeats 20000000 in
lemma tightenM10_boundary_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (8404602812439 / 100000000000000 : ℝ) * u ^ 9 +
      (-71595397187561 / 20000000000000 : ℝ) * u ^ 5 +
      (508404602812439 / 100000000000000 : ℝ) * u ^ 4 +
      (-374786191562683 / 50000000000000 : ℝ) * u +
      (1125213808437317 / 100000000000000 : ℝ) := by
  have hcert :
      (8404602812439 / 100000000000000 : ℝ) * u ^ 9 +
      (-71595397187561 / 20000000000000 : ℝ) * u ^ 5 +
      (508404602812439 / 100000000000000 : ℝ) * u ^ 4 +
      (-374786191562683 / 50000000000000 : ℝ) * u +
      (1125213808437317 / 100000000000000 : ℝ) =
        ((199389365255491538809280755211034531474503809056377192008287230239357 / 54175535026768041487379283879785158516049515303461948724000000000000 : ℝ) +
          (226297395051120237010855755865143864876897000676172799000487 / 128721729175760516123258410611556592227090478315000000000000 : ℝ) * u +
          (38704319424293956205484624093502060717768948283112503 / 47956400637992071065296561147755233114020000000000000 : ℝ) * u ^ 2 +
          (111067553211540157807114904858300886381557999 / 319045972945718762707638516213610000000000000 : ℝ) * u ^ 3 +
          (19072672506286467073726521500224612401 / 10612799490652334547565525000000000000 : ℝ) * u ^ 4 +
          (435412962288616223901299742837 / 564841546759548100000000000000 : ℝ) * u ^ 5 +
          (1104456579412593621441 / 3757797050000000000000 : ℝ) * u ^ 6 +
          (8404602812439 / 100000000000000 : ℝ) * u ^ 7) * (u - (131410919 / 75155941 : ℝ)) ^ 2 +
        ((2134990288315711385248710778164920786925837911016084014887067235672171853 / 1912537062565358539574285577968177258394494974726395945256395867475726525000000000000 : ℝ) + (16308448872876026730856931679885145730527204199614356492452767671 / 25447583213220077166943935649321152913174155782659895712787308025000000000000 : ℝ) * u) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 20000000 in
lemma tightenM10_deriv_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (8404602812439 / 50000000000000 : ℝ) * u ^ 5 +
      (-71595397187561 / 20000000000000 : ℝ) * u +
      (508404602812439 / 100000000000000 : ℝ) := by
  have hcert :
      (8404602812439 / 50000000000000 : ℝ) * u ^ 5 +
      (-71595397187561 / 20000000000000 : ℝ) * u +
      (508404602812439 / 100000000000000 : ℝ) =
        ((6126955450268031 / 3051757812500000 : ℝ) +
          (2042318483422677 / 1953125000000000 : ℝ) * u +
          (75641425311951 / 156250000000000 : ℝ) * u ^ 2 +
          (8404602812439 / 50000000000000 : ℝ) * u ^ 3) * (u - (36 / 25 : ℝ)) ^ 2 +
        ((899335156403972103263 / 976562500000000000000 : ℝ) + (266058688444071223 / 7812500000000000000 : ℝ) * u) := by
    ring
  rw [hcert]
  positivity

lemma tightenM10_cleared_poly_nonneg_k2 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (8404602812439 / 100000000000000 : ℝ) * u * X ^ 2 +
      (((8404602812439 / 100000000000000 : ℝ) - 4) * u + ((8404602812439 / 100000000000000 : ℝ) + 5)) * X +
      ((8404602812439 / 100000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := tightenM10_boundary_poly_nonneg_k2 hu
  have hD := tightenM10_deriv_poly_nonneg_k2 hu
  have hprod : 0 ≤ ((8404602812439 / 50000000000000 : ℝ) * u ^ 5 +
      (-71595397187561 / 20000000000000 : ℝ) * u +
      (508404602812439 / 100000000000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (8404602812439 / 100000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (8404602812439 / 100000000000000 : ℝ) * u * X ^ 2 +
      (((8404602812439 / 100000000000000 : ℝ) - 4) * u + ((8404602812439 / 100000000000000 : ℝ) + 5)) * X +
      ((8404602812439 / 100000000000000 : ℝ) + 1) =
      ((8404602812439 / 100000000000000 : ℝ) * u ^ 9 +
      (-71595397187561 / 20000000000000 : ℝ) * u ^ 5 +
      (508404602812439 / 100000000000000 : ℝ) * u ^ 4 +
      (-374786191562683 / 50000000000000 : ℝ) * u +
      (1125213808437317 / 100000000000000 : ℝ)) +
        ((8404602812439 / 50000000000000 : ℝ) * u ^ 5 +
      (-71595397187561 / 20000000000000 : ℝ) * u +
      (508404602812439 / 100000000000000 : ℝ)) * v +
        (8404602812439 / 100000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma tightenM10_negative_five_k2_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ ((8404602812439 / 100000000000000 : ℝ)) := by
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
  have hpoly := tightenM10_cleared_poly_nonneg_k2 hu hX
  have hdiff : ((8404602812439 / 100000000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (8404602812439 / 100000000000000 : ℝ) * u * X ^ 2 +
        (((8404602812439 / 100000000000000 : ℝ) - 4) * u + ((8404602812439 / 100000000000000 : ℝ) + 5)) * X +
        ((8404602812439 / 100000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ ((8404602812439 / 100000000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

set_option maxHeartbeats 20000000 in
lemma tightenM10_boundary_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (3920734738383 / 50000000000000 : ℝ) * u ^ 9 +
      (-172554856831319 / 50000000000000 : ℝ) * u ^ 5 +
      (253920734738383 / 50000000000000 : ℝ) * u ^ 4 +
      (-138237795784851 / 12500000000000 : ℝ) * u +
      (203920734738383 / 12500000000000 : ℝ) := by
  have hcert :
      (3920734738383 / 50000000000000 : ℝ) * u ^ 9 +
      (-172554856831319 / 50000000000000 : ℝ) * u ^ 5 +
      (253920734738383 / 50000000000000 : ℝ) * u ^ 4 +
      (-138237795784851 / 12500000000000 : ℝ) * u +
      (203920734738383 / 12500000000000 : ℝ) =
        ((1151030496331061438557572764142207894878539494408505670611991169 / 220592497878077961866959234152143818099674246496850000000000000 : ℝ) +
          (5863391633316313193908046723895959774751619002199045911 / 2479471981273144953748398254420953555748645000000000000 : ℝ) * u +
          (2803283554913588270900623318332650009420129606899 / 2786940337978524247833336785252949650000000000000 : ℝ) * u ^ 2 +
          (29866099801754410966992765691779856051069 / 78313412150998354338749676012500000000000 : ℝ) * u ^ 3 +
          (15263178544340159047680625857711441 / 8802471210676339372212500000000000 : ℝ) * u ^ 4 +
          (2910764466612447782144829741 / 3957610697150450000000000000 : ℝ) * u ^ 5 +
          (61677482005181026449 / 222418825000000000000 : ℝ) * u ^ 6 +
          (3920734738383 / 50000000000000 : ℝ) * u ^ 7) * (u - (15731103 / 8896753 : ℝ)) ^ 2 +
        ((24941083994563299529587002023581407380766738156610155008689850687 / 3492076917253677139961571141225344467087532190337777308759604330000000000000 : ℝ) + (503227525109306521413696791652026070155361722952199405959 / 98127848363714187073687758366039398505486557577179486402500000000000 : ℝ) * u) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 20000000 in
lemma tightenM10_deriv_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (3920734738383 / 25000000000000 : ℝ) * u ^ 5 +
      (-172554856831319 / 50000000000000 : ℝ) * u +
      (253920734738383 / 50000000000000 : ℝ) := by
  have hcert :
      (3920734738383 / 25000000000000 : ℝ) * u ^ 5 +
      (-172554856831319 / 50000000000000 : ℝ) * u +
      (253920734738383 / 50000000000000 : ℝ) =
        ((105859837936341 / 50000000000000 : ℝ) +
          (105859837936341 / 100000000000000 : ℝ) * u +
          (11762204215149 / 25000000000000 : ℝ) * u ^ 2 +
          (3920734738383 / 25000000000000 : ℝ) * u ^ 3) * (u - (3 / 2 : ℝ)) ^ 2 +
        ((62944397526463 / 200000000000000 : ℝ) + (207458714394563 / 400000000000000 : ℝ) * u) := by
    ring
  rw [hcert]
  positivity

lemma tightenM10_cleared_poly_nonneg_k3 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ (3920734738383 / 50000000000000 : ℝ) * u * X ^ 2 +
      (((3920734738383 / 50000000000000 : ℝ) - 4) * u + ((3920734738383 / 50000000000000 : ℝ) + 5)) * X +
      ((3920734738383 / 50000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := tightenM10_boundary_poly_nonneg_k3 hu
  have hD := tightenM10_deriv_poly_nonneg_k3 hu
  have hprod : 0 ≤ ((3920734738383 / 25000000000000 : ℝ) * u ^ 5 +
      (-172554856831319 / 50000000000000 : ℝ) * u +
      (253920734738383 / 50000000000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (3920734738383 / 50000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (3920734738383 / 50000000000000 : ℝ) * u * X ^ 2 +
      (((3920734738383 / 50000000000000 : ℝ) - 4) * u + ((3920734738383 / 50000000000000 : ℝ) + 5)) * X +
      ((3920734738383 / 50000000000000 : ℝ) + 1) =
      ((3920734738383 / 50000000000000 : ℝ) * u ^ 9 +
      (-172554856831319 / 50000000000000 : ℝ) * u ^ 5 +
      (253920734738383 / 50000000000000 : ℝ) * u ^ 4 +
      (-138237795784851 / 12500000000000 : ℝ) * u +
      (203920734738383 / 12500000000000 : ℝ)) +
        ((3920734738383 / 25000000000000 : ℝ) * u ^ 5 +
      (-172554856831319 / 50000000000000 : ℝ) * u +
      (253920734738383 / 50000000000000 : ℝ)) * v +
        (3920734738383 / 50000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma tightenM10_negative_five_k3_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ ((3920734738383 / 50000000000000 : ℝ)) := by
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
  have hpoly := tightenM10_cleared_poly_nonneg_k3 hu hX
  have hdiff : ((3920734738383 / 50000000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (3920734738383 / 50000000000000 : ℝ) * u * X ^ 2 +
        (((3920734738383 / 50000000000000 : ℝ) - 4) * u + ((3920734738383 / 50000000000000 : ℝ) + 5)) * X +
        ((3920734738383 / 50000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ ((3920734738383 / 50000000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

set_option maxHeartbeats 20000000 in
lemma tightenM10_boundary_poly_nonneg_k4 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (73598014523689 / 1000000000000000 : ℝ) * u ^ 9 +
      (-3337617869286799 / 1000000000000000 : ℝ) * u ^ 5 +
      (5073598014523689 / 1000000000000000 : ℝ) * u ^ 4 +
      (-726401985476311 / 50000000000000 : ℝ) * u +
      (4273598014523689 / 200000000000000 : ℝ) := by
  have hcert :
      (73598014523689 / 1000000000000000 : ℝ) * u ^ 9 +
      (-3337617869286799 / 1000000000000000 : ℝ) * u ^ 5 +
      (5073598014523689 / 1000000000000000 : ℝ) * u ^ 4 +
      (-726401985476311 / 50000000000000 : ℝ) * u +
      (4273598014523689 / 200000000000000 : ℝ) =
        ((19392999597001022696045065049046126088172812785224412270980275563307 / 2898579279068896169502836987299896139944181254703460250000000000000 : ℝ) +
          (9714803289255289648484219420166090150467139056281084022303 / 3305870935573245094281974603252387274155121257812500000000 : ℝ) * u +
          (9833204245537909041755386019336161857160325026207 / 8236548901064357026296394537610636587200000000000 : ℝ) * u ^ 2 +
          (234441480280284827616033688276045781487731201 / 563634077247728904922964550081000000000000000 : ℝ) * u ^ 3 +
          (1080139493157908047471284717021495613 / 642832689699781553342531250000000000 : ℝ) * u ^ 4 +
          (44117266569353334096216428881 / 62562972567186750000000000000 : ℝ) * u ^ 5 +
          (1801927641642895122997 / 6849980250000000000000 : ℝ) * u ^ 6 +
          (73598014523689 / 1000000000000000 : ℝ) * u ^ 7) * (u - (48966746 / 27399921 : ℝ)) ^ 2 +
        ((18356097564769702839103770744898775999663455194343633436813343903256397 / 8704499324169758305725287463589007251807452496964294361121959981681000000000000000 : ℝ) + (10182627700761834171015398018742696119198792861705572724015617 / 8824538139858300955731149191988350838075056754283965475182250000000000000 : ℝ) * u) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 20000000 in
lemma tightenM10_deriv_poly_nonneg_k4 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (73598014523689 / 500000000000000 : ℝ) * u ^ 5 +
      (-3337617869286799 / 1000000000000000 : ℝ) * u +
      (5073598014523689 / 1000000000000000 : ℝ) := by
  have hcert :
      (73598014523689 / 500000000000000 : ℝ) * u ^ 5 +
      (-3337617869286799 / 1000000000000000 : ℝ) * u +
      (5073598014523689 / 1000000000000000 : ℝ) =
        ((1987146392139603 / 1000000000000000 : ℝ) +
          (1987146392139603 / 2000000000000000 : ℝ) * u +
          (220794043571067 / 500000000000000 : ℝ) * u ^ 2 +
          (73598014523689 / 500000000000000 : ℝ) * u ^ 3) * (u - (3 / 2 : ℝ)) ^ 2 +
        ((2410074528838329 / 4000000000000000 : ℝ) + (3106252927799653 / 8000000000000000 : ℝ) * u) := by
    ring
  rw [hcert]
  positivity

lemma tightenM10_cleared_poly_nonneg_k4 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 4 ≤ X) :
    0 ≤ (73598014523689 / 1000000000000000 : ℝ) * u * X ^ 2 +
      (((73598014523689 / 1000000000000000 : ℝ) - 4) * u + ((73598014523689 / 1000000000000000 : ℝ) + 5)) * X +
      ((73598014523689 / 1000000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 4)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := tightenM10_boundary_poly_nonneg_k4 hu
  have hD := tightenM10_deriv_poly_nonneg_k4 hu
  have hprod : 0 ≤ ((73598014523689 / 500000000000000 : ℝ) * u ^ 5 +
      (-3337617869286799 / 1000000000000000 : ℝ) * u +
      (5073598014523689 / 1000000000000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (73598014523689 / 1000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (73598014523689 / 1000000000000000 : ℝ) * u * X ^ 2 +
      (((73598014523689 / 1000000000000000 : ℝ) - 4) * u + ((73598014523689 / 1000000000000000 : ℝ) + 5)) * X +
      ((73598014523689 / 1000000000000000 : ℝ) + 1) =
      ((73598014523689 / 1000000000000000 : ℝ) * u ^ 9 +
      (-3337617869286799 / 1000000000000000 : ℝ) * u ^ 5 +
      (5073598014523689 / 1000000000000000 : ℝ) * u ^ 4 +
      (-726401985476311 / 50000000000000 : ℝ) * u +
      (4273598014523689 / 200000000000000 : ℝ)) +
        ((73598014523689 / 500000000000000 : ℝ) * u ^ 5 +
      (-3337617869286799 / 1000000000000000 : ℝ) * u +
      (5073598014523689 / 1000000000000000 : ℝ)) * v +
        (73598014523689 / 1000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma tightenM10_negative_five_k4_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 4 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ ((73598014523689 / 1000000000000000 : ℝ)) := by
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
  have hpoly := tightenM10_cleared_poly_nonneg_k4 hu hX
  have hdiff : ((73598014523689 / 1000000000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (73598014523689 / 1000000000000000 : ℝ) * u * X ^ 2 +
        (((73598014523689 / 1000000000000000 : ℝ) - 4) * u + ((73598014523689 / 1000000000000000 : ℝ) + 5)) * X +
        ((73598014523689 / 1000000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ ((73598014523689 / 1000000000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

set_option maxHeartbeats 4000000 in
lemma sum_neg_menuCoeff_five_le_tightenM10_of_four_neg_two_pos
    {t : Finset A} (ht : t.Nonempty) (hcard : t.card ≤ 6) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a)
    (hn4 : (t.filter fun a => f a < 0).card = 4)
    (hp2 : (t.filter fun a => ¬ f a < 0).card = 2) :
    (∑ x ∈ (t.filter fun a => f a < 0), -f x) ≤ 326780355828488 / 1000000000000000 := by
  classical
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ x ∈ n, -f x) ≤ 326780355828488 / 1000000000000000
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
  have hbound3 : -f a3 ≤ 73598014523689 / 1000000000000000 := by
    rw [hf a3 ha3t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha3t (r := t.erase a3) (k := 4) (C := 73598014523689 / 1000000000000000)
      (by intro d hd; exact hd) (by rw [ha3card]) hsmall3 ?_
    intro u X Y hu hY0 hX hY
    exact tightenM10_negative_five_k4_le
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
  have hbound2 : -f a2 ≤ 3920734738383 / 50000000000000 := by
    rw [hf a2 ha2t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha2t (r := (t.erase a3).erase a2) (k := 3)
      (C := 3920734738383 / 50000000000000) hr2 (by rw [hr2card]) hr2q ?_
    intro u X Y hu hY0 hX hY
    exact tightenM10_negative_five_k3_le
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
  have hbound1 : -f a1 ≤ 8404602812439 / 100000000000000 := by
    rw [hf a1 ha1t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha1t (r := ((t.erase a3).erase a2).erase a1) (k := 2)
      (C := 8404602812439 / 100000000000000) hr1 (by rw [hr1card]) hr1q ?_
    intro u X Y hu hY0 hX hY
    exact tightenM10_negative_five_k2_le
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
  have hbound0 : -f a0 ≤ 90721618412749 / 1000000000000000 := by
    rw [hf a0 ha0t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha0t (r := p) (k := 1) (C := 90721618412749 / 1000000000000000)
      hr0 (by rw [hp2']) hr0q ?_
    intro u X Y hu hY0 hX hY
    exact tightenM10_negative_five_k1_le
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
  have hconst : (90721618412749 / 1000000000000000 : ℝ) + 8404602812439 / 100000000000000 +
      3920734738383 / 50000000000000 + 73598014523689 / 1000000000000000 = 326780355828488 / 1000000000000000 := by
    norm_num
  linarith [hbound0, hbound1, hbound2, hbound3]



lemma sum_abs_menuCoeff_five_le_tightenM10 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 6) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ sixFiveTightenM10AbsCap := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ sixFiveTightenM10AbsCap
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
        sixFiveTightenM10AbsCap := by
      norm_num [SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFivePositiveCap,
        sixFiveTightenM10AbsCap]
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
      have hcap : (1 : ℝ) ≤ sixFiveTightenM10AbsCap := by
        norm_num [sixFiveTightenM10AbsCap]
      linarith
    · by_cases hn1 : n.card = 1
      · obtain ⟨x, hnx⟩ := Finset.card_eq_one.1 hn1
        have hx : x ∈ n := by rw [hnx]; simp
        obtain ⟨b, c, hb, hc, hbc⟩ := hp_two
        have hneg_sum := SafeAgents.Rough.Cap4.SixFiveOrderedM4.sum_neg_menuCoeff_five_le_refined_of_ordered_one
          ht hq hf hn1 hn_mem hp_mem hx hb hc hbc
        rw [habs]
        have hcap : 1 + 2 * (453609/5000000 : ℝ) ≤ sixFiveTightenM10AbsCap := by
          norm_num [sixFiveTightenM10AbsCap]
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
          have hcap : 1 + 2 * (873843/5000000 : ℝ) ≤ sixFiveTightenM10AbsCap := by
            norm_num [sixFiveTightenM10AbsCap]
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
            have hcap : 1 + 2 * (506367/2000000 : ℝ) ≤ sixFiveTightenM10AbsCap := by
              norm_num [sixFiveTightenM10AbsCap]
            linarith
          · have hn4 : n.card = 4 := by omega
            have hp2eq : p.card = 2 := by omega
            have hneg_sum := sum_neg_menuCoeff_five_le_tightenM10_of_four_neg_two_pos
              ht hcard hq hf (by simpa [n] using hn4) (by simpa [p] using hp2eq)
            rw [habs]
            have hcap : 1 + 2 * (326780355828488 / 1000000000000000 : ℝ) = sixFiveTightenM10AbsCap := by
              norm_num [sixFiveTightenM10AbsCap]
            linarith







/-- The canonical finite six-action menu bound with the tightened cap. -/
lemma menuMeanBound_fin_six_five_tightenM10 :
    MenuMeanBound (Fin 6) 6 5 (826780355828488 / 500000000000000 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_tightenM10 ht hcard hq

/-- The tightened cap uniformly over all action types. -/
lemma universalMenuBound_six_five_tightenM10 :
    UniversalMenuBound 6 5 (826780355828488 / 500000000000000 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_tightenM10 ht hcard hq

lemma sharpMenuConstant_six_five_le_tightenM10 :
    sharpMenuConstant 6 5 ≤ (826780355828488 / 500000000000000 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_six_five_tightenM10

lemma sixFiveTightenM10AbsCap_lt_tightenM6 :
    (826780355828488 / 500000000000000 : ℝ) <
      826780355854399 / 500000000000000 := by
  norm_num

lemma sixFiveTightenM10_gap_tightenM6 :
    (826780355854399 / 500000000000000 : ℝ) -
        826780355828488 / 500000000000000 =
      25911 / 500000000000000 := by
  norm_num

lemma sixFiveTightenM10AbsCap_lt_M20M9 :
    (826780355828488 / 500000000000000 : ℝ) <
      826780355884399 / 500000000000000 := by
  norm_num

lemma sharpMenuConstant_six_five_lt_tightenM6_cap :
    sharpMenuConstant 6 5 < (826780355854399 / 500000000000000 : ℝ) :=
  sharpMenuConstant_six_five_le_tightenM10.trans_lt (by norm_num)

lemma sharpMenuConstant_six_five_lt_M20M9_cap :
    sharpMenuConstant 6 5 < (826780355884399 / 500000000000000 : ℝ) :=
  sharpMenuConstant_six_five_le_tightenM10.trans_lt (by norm_num)

/-- Exact rational bracket using the audited symmetric six-action witness. -/
theorem sharpMenuConstant_six_five_bracket_tightenM10 :
    SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue ≤ sharpMenuConstant 6 5 ∧
      sharpMenuConstant 6 5 ≤ (826780355828488 / 500000000000000 : ℝ) :=
  ⟨SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_six_five_le_tightenM10⟩

lemma sharpMenuConstant_six_five_bracket_tightenM10_width :
    0 < (826780355828488 / 500000000000000 : ℝ) -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue ∧
      (826780355828488 / 500000000000000 : ℝ) -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue < 1 / 8 := by
  constructor <;> norm_num [SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue]

lemma sharpMenuConstant_six_five_bracket_tightenM10_width_eq :
    (826780355828488 / 500000000000000 : ℝ) -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue =
      4863542059841897 / 48562500000000000 := by
  norm_num [SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue]

lemma sixFiveTightenM10AbsCap_lt_M22M3 :
    (826780355828488 / 500000000000000 : ℝ) <
      826780355828599 / 500000000000000 := by
  norm_num

lemma sixFiveTightenM10_gap_M22M3 :
    (826780355828599 / 500000000000000 : ℝ) -
        826780355828488 / 500000000000000 =
      111 / 500000000000000 := by
  norm_num

lemma sharpMenuConstant_six_five_lt_M22M3_cap :
    sharpMenuConstant 6 5 < (826780355828599 / 500000000000000 : ℝ) :=
  sharpMenuConstant_six_five_le_tightenM10.trans_lt (by norm_num)

lemma sixFiveTightenM10AbsCap_lt_tightenM4 :
    (826780355828488 / 500000000000000 : ℝ) <
      826780355828489 / 500000000000000 := by
  norm_num

lemma sixFiveTightenM10_gap_tightenM4 :
    (826780355828489 / 500000000000000 : ℝ) -
        826780355828488 / 500000000000000 =
      1 / 500000000000000 := by
  norm_num

lemma sharpMenuConstant_six_five_lt_tightenM4_cap :
    sharpMenuConstant 6 5 < (826780355828489 / 500000000000000 : ℝ) :=
  sharpMenuConstant_six_five_le_tightenM10.trans_lt (by norm_num)

end SafeAgents.Rough.Cap4.SixFiveTightenM10
