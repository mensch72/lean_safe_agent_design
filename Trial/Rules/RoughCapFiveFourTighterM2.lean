import Trial.Rules.RoughCapFiveFourSharperCap

/-!
# Sharper five-action exponent-four cap `936 / 625`

We sharpen the three ordered negative scalar bounds from
`56 / 625`, `413 / 5000`, `48 / 625` to
`1791 / 20000`, `1651 / 20000`, `767 / 10000`.
Their sum is `311 / 1250`, so the aggregate cap improves from
`749 / 500` to `1 + 2 * (311 / 1250) = 936 / 625 = 1.4976`.
-/

namespace SafeAgents.Rough.Cap4.FiveFourTighterM2

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveFourMaxRatioM9
open SafeAgents.Rough.Cap4.FiveFourThreeHalvesM7
open SafeAgents.Rough.Cap4.FiveFourSharperCap

variable {A : Type} [DecidableEq A]


lemma two_boundary_poly_nonneg_m2 {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ 1791 * u ^ 7 - 54627 * u ^ 4 + 81791 * u ^ 3 - 56418 * u + 103582 := by
  by_cases h2 : 2 ≤ u
  · let s : ℝ := u - 2
    have hs : 0 ≤ s := by dsimp [s]; linarith
    have hid : 1791 * u ^ 7 - 54627 * u ^ 4 + 81791 * u ^ 3 - 56418 * u + 103582 =
        (1791) * s ^ 7 +
            (25074) * s ^ 6 +
            (150444) * s ^ 5 +
            (446853) * s ^ 4 +
            (647735) * s ^ 3 +
            (383250) * (s - (491 / 18250)) ^ 2 +
            ((229799 / 18250)) := by
      dsimp [s]
      ring
    rw [hid]
    positivity
  · push_neg at h2
    by_cases hm : u ≤ 3 / 2
    · have ha : 0 ≤ u - 1 := by linarith
      have hb : 0 ≤ 3 / 2 - u := by linarith
      have hid : 1791 * u ^ 7 - 54627 * u ^ 4 + 81791 * u ^ 3 - 56418 * u + 103582 =
          (9743232) * ((3 / 2) - u) ^ 7 +
              (67113600) * (u - 1) * ((3 / 2) - u) ^ 6 +
              (196640832) * (u - 1) ^ 2 * ((3 / 2) - u) ^ 5 +
              (316328768) * (u - 1) ^ 3 * ((3 / 2) - u) ^ 4 +
              (300230096) * (u - 1) ^ 4 * ((3 / 2) - u) ^ 3 +
              (167180316) * (u - 1) ^ 5 * ((3 / 2) - u) ^ 2 +
              (50285306) * (u - 1) ^ 6 * ((3 / 2) - u) +
              (6278573) * (u - 1) ^ 7 := by
        ring
      rw [hid]
      positivity
    · push_neg at hm
      have ha : 0 ≤ u - 3 / 2 := by linarith
      have hb : 0 ≤ 2 - u := by linarith
      have hid : 1791 * u ^ 7 - 54627 * u ^ 4 + 81791 * u ^ 3 - 56418 * u + 103582 =
          (6278573) * (2 - u) ^ 7 +
              (37614716) * (u - (3 / 2)) * (2 - u) ^ 6 +
              (91156776) * (u - (3 / 2)) ^ 2 * (2 - u) ^ 5 +
              (112455144) * (u - (3 / 2)) ^ 3 * (2 - u) ^ 4 +
              (72052560) * (u - (3 / 2)) ^ 4 * (2 - u) ^ 3 +
              (20962368) * (u - (3 / 2)) ^ 5 * (2 - u) ^ 2 +
              (1579648) * (u - (3 / 2)) ^ 6 * (2 - u) +
              (37120) * (u - (3 / 2)) ^ 7 := by
        ring
      rw [hid]
      positivity

lemma two_deriv_poly_nonneg_m2 {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ 3582 * u ^ 4 - 54627 * u + 81791 := by
  have hu0 : 0 ≤ u := by linarith
  have hid : 3582 * u ^ 4 - 54627 * u + 81791 =
      (3582 * u ^ 2 + (57312 / 5) * u + (687744 / 25)) * (u - 8 / 5) ^ 2 +
        (507561 / 125) * u + (7103759 / 625) := by
    ring
  rw [hid]
  positivity

lemma two_cleared_poly_nonneg_m2 {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 1 ≤ X) :
    0 ≤ 1791 * u * X ^ 2 + (81791 - 58209 * u) * X + 21791 := by
  let v : ℝ := X - (u ^ 3 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := two_boundary_poly_nonneg_m2 hu
  have hD := two_deriv_poly_nonneg_m2 hu
  have hprod : 0 ≤ (3582 * u ^ 4 - 54627 * u + 81791) * v := mul_nonneg hD hv
  have hsq : 0 ≤ 1791 * u * v ^ 2 := by positivity
  have hid : 1791 * u * X ^ 2 + (81791 - 58209 * u) * X + 21791 =
      (1791 * u ^ 7 - 54627 * u ^ 4 + 81791 * u ^ 3 - 56418 * u + 103582) +
        (3582 * u ^ 4 - 54627 * u + 81791) * v + 1791 * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma normalized_neg_four_two_max_le_1791_20000 {u X Y : ℝ}
    (hu : 1 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 + 1 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ 1791 / 20000 := by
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
  have hpoly := two_cleared_poly_nonneg_m2 hu hX
  nlinarith [hpoly]



lemma three_boundary_poly_nonneg_m2 {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ 1651 * u ^ 7 - 51745 * u ^ 4 + 81651 * u ^ 3 - 110094 * u + 184953 := by
  by_cases h2 : 2 ≤ u
  · by_cases hT : (33 : ℝ) / 16 ≤ u
    · let s : ℝ := u - 33 / 16
      have hs : 0 ≤ s := by dsimp [s]; linarith
      have hid : 1651 * u ^ 7 - 51745 * u ^ 4 + 81651 * u ^ 3 - 110094 * u + 184953 =
          (1651) * s ^ 7 +
              ((381381 / 16)) * s ^ 6 +
              ((37756719 / 256)) * s ^ 5 +
              ((1864672025 / 4096)) * s ^ 4 +
              ((45902452281 / 65536)) * s ^ 3 +
              ((501755028687 / 1048576)) * (s + (31123515127 / 5352053639328)) ^ 2 +
              ((458549734571639715971 / 59861706633727967232)) := by
        dsimp [s]
        ring
      rw [hid]
      positivity
    · push_neg at hT
      by_cases hmid : (131 : ℝ) / 64 ≤ u
      · have ha : 0 ≤ u - 131 / 64 := by linarith
        have hb : 0 ≤ 33 / 16 - u := by linarith
        have hid : 1651 * u ^ 7 - 51745 * u ^ 4 + 81651 * u ^ 3 - 110094 * u + 184953 =
            (224577337788145) * ((33 / 16) - u) ^ 7 +
                (961671558355956) * (u - (131 / 64)) * ((33 / 16) - u) ^ 6 +
                (1533159338439120) * (u - (131 / 64)) ^ 2 * ((33 / 16) - u) ^ 5 +
                (1112209821809216) * (u - (131 / 64)) ^ 3 * ((33 / 16) - u) ^ 4 +
                (490586588676864) * (u - (131 / 64)) ^ 4 * ((33 / 16) - u) ^ 3 +
                (421145532767232) * (u - (131 / 64)) ^ 5 * ((33 / 16) - u) ^ 2 +
                (351561881677824) * (u - (131 / 64)) ^ 6 * ((33 / 16) - u) +
                (104858233651200) * (u - (131 / 64)) ^ 7 := by
          ring
        rw [hid]
        positivity
      · push_neg at hmid
        have ha : 0 ≤ u - 2 := by linarith
        have hb : 0 ≤ 131 / 64 - u := by linarith
        have hid : 1651 * u ^ 7 - 51745 * u ^ 4 + 81651 * u ^ 3 - 110094 * u + 184953 =
            ((6073702231834624 / 2187)) * ((131 / 64) - u) ^ 7 +
                ((32934908737355776 / 2187)) * (u - 2) * ((131 / 64) - u) ^ 6 +
                ((24505483515658240 / 729)) * (u - 2) ^ 2 * ((131 / 64) - u) ^ 5 +
                ((86406480508485632 / 2187)) * (u - 2) ^ 3 * ((131 / 64) - u) ^ 4 +
                ((56588730359349248 / 2187)) * (u - 2) ^ 4 * ((131 / 64) - u) ^ 3 +
                ((6672022447046656 / 729)) * (u - 2) ^ 5 * ((131 / 64) - u) ^ 2 +
                ((3403150783000192 / 2187)) * (u - 2) ^ 6 * ((131 / 64) - u) +
                ((224577337788145 / 2187)) * (u - 2) ^ 7 := by
          ring
        rw [hid]
        positivity
  · push_neg at h2
    by_cases hm : u ≤ 3 / 2
    · have ha : 0 ≤ u - 1 := by linarith
      have hb : 0 ≤ 3 / 2 - u := by linarith
      have hid : 1651 * u ^ 7 - 51745 * u ^ 4 + 81651 * u ^ 3 - 110094 * u + 184953 =
          (13621248) * ((3 / 2) - u) ^ 7 +
              (91472640) * (u - 1) * ((3 / 2) - u) ^ 6 +
              (261802560) * (u - 1) ^ 2 * ((3 / 2) - u) ^ 5 +
              (412586176) * (u - 1) ^ 3 * ((3 / 2) - u) ^ 4 +
              (385076544) * (u - 1) ^ 4 * ((3 / 2) - u) ^ 3 +
              (211833468) * (u - 1) ^ 5 * ((3 / 2) - u) ^ 2 +
              (63279426) * (u - 1) ^ 6 * ((3 / 2) - u) +
              (7889145) * (u - 1) ^ 7 := by
        ring
      rw [hid]
      positivity
    · push_neg at hm
      have ha : 0 ≤ u - 3 / 2 := by linarith
      have hb : 0 ≤ 2 - u := by linarith
      have hid : 1651 * u ^ 7 - 51745 * u ^ 4 + 81651 * u ^ 3 - 110094 * u + 184953 =
          (7889145) * (2 - u) ^ 7 +
              (47168604) * (u - (3 / 2)) * (2 - u) ^ 6 +
              (115168536) * (u - (3 / 2)) ^ 2 * (2 - u) ^ 5 +
              (145453176) * (u - (3 / 2)) ^ 3 * (2 - u) ^ 4 +
              (98525584) * (u - (3 / 2)) ^ 4 * (2 - u) ^ 3 +
              (32998080) * (u - (3 / 2)) ^ 5 * (2 - u) ^ 2 +
              (4211712) * (u - (3 / 2)) ^ 6 * (2 - u) +
              (176768) * (u - (3 / 2)) ^ 7 := by
        ring
      rw [hid]
      positivity

lemma three_deriv_poly_nonneg_m2 {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ 3302 * u ^ 4 - 51745 * u + 81651 := by
  have hu0 : 0 ≤ u := by linarith
  have hid : 3302 * u ^ 4 - 51745 * u + 81651 =
      (3302 * u ^ 2 + (52832 / 5) * u + (633984 / 25)) * (u - 8 / 5) ^ 2 +
        (294371 / 125) * u + (10456899 / 625) := by
    ring
  rw [hid]
  positivity

lemma three_cleared_poly_nonneg_m2 {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 2 ≤ X) :
    0 ≤ 1651 * u * X ^ 2 + (81651 - 58349 * u) * X + 21651 := by
  let v : ℝ := X - (u ^ 3 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := three_boundary_poly_nonneg_m2 hu
  have hD := three_deriv_poly_nonneg_m2 hu
  have hprod : 0 ≤ (3302 * u ^ 4 - 51745 * u + 81651) * v := mul_nonneg hD hv
  have hsq : 0 ≤ 1651 * u * v ^ 2 := by positivity
  have hid : 1651 * u * X ^ 2 + (81651 - 58349 * u) * X + 21651 =
      (1651 * u ^ 7 - 51745 * u ^ 4 + 81651 * u ^ 3 - 110094 * u + 184953) +
        (3302 * u ^ 4 - 51745 * u + 81651) * v + 1651 * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma normalized_neg_four_three_max_le_1651_20000 {u X Y : ℝ}
    (hu : 1 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 + 2 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ 1651 / 20000 := by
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
  have hpoly := three_cleared_poly_nonneg_m2 hu hX
  nlinarith [hpoly]



lemma four_boundary_poly_nonneg_m2 {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ 767 * u ^ 7 - 24631 * u ^ 4 + 40767 * u ^ 3 - 80796 * u + 133068 := by
  by_cases h2 : 2 ≤ u
  · by_cases hT : (33 : ℝ) / 16 ≤ u
    · let s : ℝ := u - 33 / 16
      have hs : 0 ≤ s := by dsimp [s]; linarith
      have hid : 767 * u ^ 7 - 24631 * u ^ 4 + 40767 * u ^ 3 - 80796 * u + 133068 =
          (767) * s ^ 7 +
              ((177177 / 16)) * s ^ 6 +
              ((17540523 / 256)) * s ^ 5 +
              ((863840189 / 4096)) * s ^ 4 +
              ((21190463325 / 65536)) * s ^ 3 +
              ((235646724555 / 1048576)) * (s - (65235857773 / 2513565061920)) ^ 2 +
              ((266865166668164397131 / 28113749315923476480)) := by
        dsimp [s]
        ring
      rw [hid]
      positivity
    · push_neg at hT
      have ha : 0 ≤ u - 2 := by linarith
      have hb : 0 ≤ 33 / 16 - u := by linarith
      have hid : 767 * u ^ 7 - 24631 * u ^ 4 + 40767 * u ^ 3 - 80796 * u + 133068 =
          (454192791552) * ((33 / 16) - u) ^ 7 +
              (2572551192576) * (u - 2) * ((33 / 16) - u) ^ 6 +
              (6074344144896) * (u - 2) ^ 2 * ((33 / 16) - u) ^ 5 +
              (7698107531264) * (u - 2) ^ 3 * ((33 / 16) - u) ^ 4 +
              (5604043591680) * (u - 2) ^ 4 * ((33 / 16) - u) ^ 3 +
              (2316724263936) * (u - 2) ^ 5 * ((33 / 16) - u) ^ 2 +
              (497984939808) * (u - 2) ^ 6 * ((33 / 16) - u) +
              (43182480927) * (u - 2) ^ 7 := by
        ring
      rw [hid]
      positivity
  · push_neg at h2
    by_cases hm : u ≤ 3 / 2
    · have ha : 0 ≤ u - 1 := by linarith
      have hb : 0 ≤ 3 / 2 - u := by linarith
      have hid : 767 * u ^ 7 - 24631 * u ^ 4 + 40767 * u ^ 3 - 80796 * u + 133068 =
          (8854400) * ((3 / 2) - u) ^ 7 +
              (58675200) * (u - 1) * ((3 / 2) - u) ^ 6 +
              (165808704) * (u - 1) ^ 2 * ((3 / 2) - u) ^ 5 +
              (258324928) * (u - 1) ^ 3 * ((3 / 2) - u) ^ 4 +
              (238830384) * (u - 1) ^ 4 * ((3 / 2) - u) ^ 3 +
              (130507452) * (u - 1) ^ 5 * ((3 / 2) - u) ^ 2 +
              (38861082) * (u - 1) ^ 6 * ((3 / 2) - u) +
              (4847757) * (u - 1) ^ 7 := by
        ring
      rw [hid]
      positivity
    · push_neg at hm
      have ha : 0 ≤ u - 3 / 2 := by linarith
      have hb : 0 ≤ 2 - u := by linarith
      have hid : 767 * u ^ 7 - 24631 * u ^ 4 + 40767 * u ^ 3 - 80796 * u + 133068 =
          (4847757) * (2 - u) ^ 7 +
              (29007516) * (u - (3 / 2)) * (2 - u) ^ 6 +
              (71386056) * (u - (3 / 2)) ^ 2 * (2 - u) ^ 5 +
              (91951176) * (u - (3 / 2)) ^ 3 * (2 - u) ^ 4 +
              (64950736) * (u - (3 / 2)) ^ 4 * (2 - u) ^ 3 +
              (23840832) * (u - (3 / 2)) ^ 5 * (2 - u) ^ 2 +
              (3830784) * (u - (3 / 2)) ^ 6 * (2 - u) +
              (216576) * (u - (3 / 2)) ^ 7 := by
        ring
      rw [hid]
      positivity

lemma four_deriv_poly_nonneg_m2 {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ 1534 * u ^ 4 - 24631 * u + 40767 := by
  have hu0 : 0 ≤ u := by linarith
  have hid : 1534 * u ^ 4 - 24631 * u + 40767 =
      (1534 * u ^ 2 + (24544 / 5) * u + (294528 / 25)) * (u - 8 / 5) ^ 2 +
        (62757 / 125) * u + (6629583 / 625) := by
    ring
  rw [hid]
  positivity

lemma four_cleared_poly_nonneg_m2 {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 3 ≤ X) :
    0 ≤ 767 * u * X ^ 2 + (40767 - 29233 * u) * X + 10767 := by
  let v : ℝ := X - (u ^ 3 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := four_boundary_poly_nonneg_m2 hu
  have hD := four_deriv_poly_nonneg_m2 hu
  have hprod : 0 ≤ (1534 * u ^ 4 - 24631 * u + 40767) * v := mul_nonneg hD hv
  have hsq : 0 ≤ 767 * u * v ^ 2 := by positivity
  have hid : 767 * u * X ^ 2 + (40767 - 29233 * u) * X + 10767 =
      (767 * u ^ 7 - 24631 * u ^ 4 + 40767 * u ^ 3 - 80796 * u + 133068) +
        (1534 * u ^ 4 - 24631 * u + 40767) * v + 767 * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma normalized_neg_four_four_max_le_767_10000 {u X Y : ℝ}
    (hu : 1 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 + 3 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ 767 / 10000 := by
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
  have hpoly := four_cleared_poly_nonneg_m2 hu hX
  nlinarith [hpoly]

/-- Order three negative entries by `q`.  Together with two nonnegative
entries `b`, `c`, this gives negative-mass bounds `1791/20000`, `1651/20000`,
and `767/10000`, whose sum is `311/1250`. -/
lemma sum_neg_menuCoeff_four_le_311_1250_of_ordered_three {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 4 q a) {n p : Finset A}
    (hn_card : n.card = 3) (hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0)
    (hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a) {x y z b c : A}
    (hx : x ∈ n) (hy : y ∈ n) (hz : z ∈ n) (hb : b ∈ p) (hc : c ∈ p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hbc : b ≠ c)
    (hxyq : q x ≤ q y) (hyzq : q y ≤ q z) :
    (∑ a ∈ n, -f a) ≤ 311 / 1250 := by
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
  have hx_bound_menu : -menuCoeff t 4 q x ≤ 1791 / 20000 := by
    refine neg_menuCoeff_four_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := 1791 / 20000) ?_ ?_ ?_ ?_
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
      exact normalized_neg_four_two_max_le_1791_20000 hu hY0 hX hY
  have hcard_bcx : ({b, c, x} : Finset A).card = 3 :=
    Finset.card_triple_eq_three_iff.2 ⟨hbc, hbx, hcx⟩
  have hy_bound_menu : -menuCoeff t 4 q y ≤ 1651 / 20000 := by
    refine neg_menuCoeff_four_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := 1651 / 20000) ?_ ?_ ?_ ?_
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
      exact normalized_neg_four_three_max_le_1651_20000 hu hY0 hX hY
  have hcard_bcxy : ({b, c, x, y} : Finset A).card = 4 := by
    simp [hbc, hbx, hby, hcx, hcy, hxy]
  have hxzq : q x ≤ q z := hxyq.trans hyzq
  have hz_bound_menu : -menuCoeff t 4 q z ≤ 767 / 10000 := by
    refine neg_menuCoeff_four_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := 767 / 10000) ?_ ?_ ?_ ?_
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
      exact normalized_neg_four_four_max_le_767_10000 hu hY0 hX hY
  have hx_bound : -f x ≤ 1791 / 20000 := by rwa [hf x hx_t]
  have hy_bound : -f y ≤ 1651 / 20000 := by rwa [hf y hy_t]
  have hz_bound : -f z ≤ 767 / 10000 := by rwa [hf z hz_t]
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
  have hconst : (1791 / 20000 : ℝ) + 1651 / 20000 + 767 / 10000 = 311 / 1250 := by norm_num
  linarith

/-- The five-action exponent-four absolute-coefficient cap `936 / 625`. -/
lemma sum_abs_menuCoeff_four_le_936_625 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ 936 / 625 := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 4 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ 936 / 625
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
    have hcap : 1 + 2 * (2 * (3 / 28 : ℝ)) ≤ 936 / 625 := by norm_num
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
          (∑ a ∈ n, -f a) ≤ 311 / 1250 := by
        exact sum_neg_menuCoeff_four_le_311_1250_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ 311 / 1250 := by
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
      have hcap : 1 + 2 * (311 / 1250 : ℝ) = 936 / 625 := by norm_num
      linarith

/-- The canonical finite five-action menu bound with cap `936 / 625`. -/
lemma menuMeanBound_fin_five_four_936_625 :
    MenuMeanBound (Fin 5) 5 4 (936 / 625) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_936_625 ht hcard hq

/-- The `936 / 625` cap uniformly over all action types. -/
lemma universalMenuBound_five_four_936_625 :
    UniversalMenuBound 5 4 (936 / 625) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_936_625 ht hcard hq

/-- Upper bound for the five-action exponent-four sharp constant. -/
lemma sharpMenuConstant_five_four_le_936_625 :
    sharpMenuConstant 5 4 ≤ 936 / 625 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_four_936_625

/-- The new cap `936 / 625` is strictly below the previous `749 / 500`. -/
lemma cap_936_625_lt_749_500_m2 : (936 / 625 : ℝ) < 749 / 500 := by
  norm_num

/-- The five-action exponent-four sharp constant is strictly below `749 / 500`. -/
lemma sharpMenuConstant_five_four_lt_749_500_m2 :
    sharpMenuConstant 5 4 < 749 / 500 := by
  apply lt_of_le_of_lt sharpMenuConstant_five_four_le_936_625
  norm_num

/-- Exact rational bracket using the audited symmetric witness. -/
theorem sharpMenuConstant_five_four_bracket_936_625 :
    SafeAgents.Rough.Cap4.FiveFourSymmetricMax.fiveSymFourWitnessValue ≤
      sharpMenuConstant 5 4 ∧ sharpMenuConstant 5 4 ≤ (936 / 625 : ℝ) :=
  ⟨SafeAgents.Rough.Cap4.FiveFourSymmetricMax.fiveSymFourWitnessValue_le_sharpMenuConstant
      (by norm_num), sharpMenuConstant_five_four_le_936_625⟩

/-- The exact symmetric-witness bracket has width below `1 / 50`. -/
lemma sharpMenuConstant_five_four_bracket_936_625_width :
    0 < (936 / 625 : ℝ) -
      SafeAgents.Rough.Cap4.FiveFourSymmetricMax.fiveSymFourWitnessValue ∧
    (936 / 625 : ℝ) - SafeAgents.Rough.Cap4.FiveFourSymmetricMax.fiveSymFourWitnessValue < 1 / 50 := by
  constructor <;>
    norm_num [SafeAgents.Rough.Cap4.FiveFourSymmetricMax.fiveSymFourWitnessValue]

end SafeAgents.Rough.Cap4.FiveFourTighterM2
