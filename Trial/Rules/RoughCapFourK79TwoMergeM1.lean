import Trial.Rules.RoughCapFourTenTwoMerge

/-!
# Seventy-nine-entry exponent-two cap by merging negative coefficients

For at most seventy-nine entries there are at most seventy-eight negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `156 / (78 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a bracket of width below `10⁻⁶⁰`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The maximizing critical point is the positive root
near `2.17554` of `X⁴ - 312X³ - 468X² - 312X + 6084 = 0`;
`scalarCenterSeventyNine` is the least multiple of `8·10⁻⁶²` above that root,
and `SeventyNinePosCap` is the least multiple of `10⁻⁶¹` above the envelope
value at that center, so both residual coefficients in the certificate are
nonnegative.
-/

namespace SafeAgents.Rough.Cap4.SeventyNineTwoMergeM1

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 79` -/

/-- Positive scalar cap for the seventy-nine-entry envelope. -/
noncomputable def SeventyNinePosCap : ℝ := (15706772603031095165189494083200585617430764030990723326460807 / 10000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for seventy-nine entries at exponent two. -/
noncomputable def SeventyNineCap : ℝ := (10706772603031095165189494083200585617430764030990723326460807 / 5000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterSeventyNine : ℝ := (27194262674781738990182602377413876041712451681745025794940823 / 12500000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearSeventyNine : ℝ := (587801428708837271848210154395570926538290047126642610973650363101775821611594526721344225046731568688626136237226593824161 / 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffSeventyNine : ℝ := (15062732133262801485397245436553855286323830115670766931535550922981731381565239725199060659800826479836978554843270787873509 / 1562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantSeventyNine : ℝ := (6556445367030614973370355402161420184746047408069707102858573913258584666416775982323207704239200946200717407988755893507109751970566082576963912533822137440236352795197944416445214031 / 9765625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 78` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_seventyNine_le_seventyNinePosCap {X : ℝ} (hX : 0 ≤ X) :
    156 / (78 + X ^ 2) - 1 / (1 + X) ≤ SeventyNinePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 78 + X ^ 2 := by positivity
  have hden : 0 < (78 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 156 / (78 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 156 * X + 78) / ((78 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ SeventyNinePosCap * X + scalarSquareLinearSeventyNine := by
    have hmul : 0 ≤ SeventyNinePosCap * X :=
      mul_nonneg (by norm_num [SeventyNinePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearSeventyNine := by
      norm_num [scalarSquareLinearSeventyNine]
    linarith
  have hprod : 0 ≤ (SeventyNinePosCap * X + scalarSquareLinearSeventyNine) *
      (X - scalarCenterSeventyNine) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffSeventyNine * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffSeventyNine]) hX
  have hconst : 0 ≤ scalarConstantSeventyNine := by
    norm_num [scalarConstantSeventyNine]
  have hid : SeventyNinePosCap * ((78 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 156 * X + 78) =
      (SeventyNinePosCap * X + scalarSquareLinearSeventyNine) *
          (X - scalarCenterSeventyNine) ^ 2 +
        scalarLinearCoeffSeventyNine * X + scalarConstantSeventyNine := by
    simp only [SeventyNinePosCap, scalarSquareLinearSeventyNine, scalarCenterSeventyNine,
      scalarLinearCoeffSeventyNine, scalarConstantSeventyNine]
    ring_nf
  have hP : 0 ≤ SeventyNinePosCap * ((78 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 156 * X + 78) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the seventy-nine-entry scalar envelope. -/
lemma normalized_seventyNine_le_seventyNinePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 78 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ SeventyNinePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 78 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 156 / (78 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_seventyNine_le_seventyNinePosCap hX)

/-- Seventy-nine-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_seventyNineCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 79) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ SeventyNineCap := by
  classical
  let Z1 : ℝ := ∑ b ∈ t, q b ^ (-1 : ℝ)
  let p : A → ℝ := fun a => q a ^ (-1 : ℝ) / Z1
  have hZ1 : 0 < Z1 := by
    dsimp [Z1]
    exact sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hp : ∀ a ∈ t, 0 < p a := by
    intro a ha
    dsimp [p]
    exact div_pos (Real.rpow_pos_of_pos (hq a ha) _) hZ1
  have hpsum : (∑ a ∈ t, p a) = 1 := by
    dsimp [p, Z1]
    rw [← Finset.sum_div]
    exact div_self hZ1.ne'
  have hbound := SafeAgents.Rough.Cap4.TenTwoMergeM7.sum_abs_normalized_two_le_of_scalar_of_card_le
    (A := A) (t := t) 79 (by norm_num) ht hcard hp hpsum
    (c := SeventyNinePosCap)
    (fun hX hXY => normalized_seventyNine_le_seventyNinePosCap_of_sq_sum_le hX hXY)
  have hsumEq : (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) =
      ∑ a ∈ t, |2 * ((p a) ^ 2 / (∑ b ∈ t, (p b) ^ 2)) - p a| := by
    apply sum_congr rfl
    intro a ha
    rw [SafeAgents.Rough.Cap4.FiveTwoMergedPositive.M10.menuCoeff_two_eq_normalized_p
      ht hq ha]
    dsimp [p, Z1]
    ring_nf
  rw [hsumEq]
  calc
    (∑ a ∈ t, |2 * ((p a) ^ 2 / (∑ b ∈ t, (p b) ^ 2)) - p a|) ≤
        2 * SeventyNinePosCap - 1 := hbound
    _ = SeventyNineCap := by norm_num [SeventyNinePosCap, SeventyNineCap]

/-- The seventy-nine-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_seventyNine_two_seventyNineCap :
    MenuMeanBound (Fin 79) 79 2 SeventyNineCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_seventyNineCap ht hcard hq

/-- The seventy-nine-entry cap uniformly over all action types. -/
lemma universalMenuBound_seventyNine_two_seventyNineCap :
    UniversalMenuBound 79 2 SeventyNineCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_seventyNineCap ht hcard hq

/-- Upper bound for the sharp seventy-nine-entry exponent-two constant. -/
lemma sharpMenuConstant_seventyNine_two_le_seventyNineCap :
    sharpMenuConstant 79 2 ≤ SeventyNineCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_seventyNine_two_seventyNineCap


/-! ## A matching symmetric seventy-nine-entry witness -/

/-- The symmetric seventy-nine-entry menu `(1, r, ..., r)`. -/
noncomputable def SeventyNineQOfTwo (r : ℝ) : Fin 79 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma SeventyNineQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < SeventyNineQOfTwo r i := by
  intro i
  by_cases h : i = 0
  · simp [SeventyNineQOfTwo, h]
  · simp [SeventyNineQOfTwo, h, hr]

lemma sum_univ_seventyNine_rpow_neg_two (r : ℝ) :
    (∑ b : Fin 79, (SeventyNineQOfTwo r b) ^ (-2 : ℝ)) =
      1 + 78 * r ^ (-2 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [SeventyNineQOfTwo, Finset.sum_const, nsmul_eq_mul]

lemma sum_univ_seventyNine_rpow_neg_one (r : ℝ) :
    (∑ b : Fin 79, (SeventyNineQOfTwo r b) ^ (-1 : ℝ)) =
      1 + 78 * r ^ (-1 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [SeventyNineQOfTwo, Finset.sum_const, nsmul_eq_mul]

noncomputable def symDenSeventyNine (r : ℝ) : ℝ := (r ^ 2 + 78) * (r + 78)
noncomputable def symZeroSeventyNine (r : ℝ) : ℝ :=
  (r ^ 3 + 156 * r ^ 2 - 78 * r) / symDenSeventyNine r
noncomputable def symOtherSeventyNine (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 78) / symDenSeventyNine r
noncomputable def symValueSeventyNine (r : ℝ) : ℝ :=
  (r ^ 3 + 234 * r ^ 2 - 234 * r - 6084) / symDenSeventyNine r

lemma symDenSeventyNine_pos {r : ℝ} (hr : 0 < r) : 0 < symDenSeventyNine r := by
  unfold symDenSeventyNine
  positivity

lemma menuCoeff_SeventyNineQOfTwo_zero {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 79)) 2 (SeventyNineQOfTwo r) 0 =
      symZeroSeventyNine r := by
  unfold menuCoeff menuDenWeight menuNumWeight symZeroSeventyNine symDenSeventyNine
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_seventyNine_rpow_neg_two, sum_univ_seventyNine_rpow_neg_one]
  simp [SeventyNineQOfTwo]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

lemma menuCoeff_SeventyNineQOfTwo_succ {r : ℝ} (hr : 0 < r) (j : Fin 78) :
    menuCoeff (Finset.univ : Finset (Fin 79)) 2 (SeventyNineQOfTwo r) j.succ =
      symOtherSeventyNine r := by
  unfold menuCoeff menuDenWeight menuNumWeight symOtherSeventyNine symDenSeventyNine
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_seventyNine_rpow_neg_two, sum_univ_seventyNine_rpow_neg_one]
  simp [SeventyNineQOfTwo, Fin.succ_ne_zero]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

/-- In the one-positive/seventy-eight-negative sign regime, the absolute sum is
`symValueSeventyNine`. -/
lemma coeffSum_SeventyNineQOfTwo_of_ten_le {r : ℝ} (hr : 10 ≤ r) :
    (∑ a : Fin 79, |menuCoeff (Finset.univ : Finset (Fin 79)) 2
      (SeventyNineQOfTwo r) a|) = symValueSeventyNine r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenSeventyNine_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 156 * r ^ 2 - 78 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 156 * r - 78) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 78 ≤ 0 := by
    have hnon : 0 ≤ (r - 10) * (r + 8) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroSeventyNine r := div_nonneg hzeroNum hD.le
  have hother : symOtherSeventyNine r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  rw [Fin.sum_univ_succ]
  have h0 : |menuCoeff (Finset.univ : Finset (Fin 79)) 2
      (SeventyNineQOfTwo r) 0| = symZeroSeventyNine r := by
    rw [menuCoeff_SeventyNineQOfTwo_zero hr0]
    exact abs_of_nonneg hzero
  have hsucc : ∀ j : Fin 78,
      |menuCoeff (Finset.univ : Finset (Fin 79)) 2 (SeventyNineQOfTwo r) j.succ| =
        -symOtherSeventyNine r := by
    intro j
    rw [menuCoeff_SeventyNineQOfTwo_succ hr0 j]
    exact abs_of_nonpos hother
  rw [h0, Finset.sum_congr rfl (fun j _ => hsucc j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold symValueSeventyNine symZeroSeventyNine symOtherSeventyNine
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 79. -/
theorem SeventyNineQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 79 ≤ K)
    {r : ℝ} (hr : 10 ≤ r) :
    symValueSeventyNine r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h79 : MenuMeanBound (Fin 79) 79 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 79))) (by exact ⟨0, by simp⟩) (by simp)
    (q := SeventyNineQOfTwo r) (fun a _ => SeventyNineQOfTwo_pos (by linarith) a) h79
  rwa [coeffSum_SeventyNineQOfTwo_of_ten_le hr] at hle

/-- The rational symmetric ratio `78 / scalarCenterSeventyNine`. -/
noncomputable def witnessRSeventyNine : ℝ := (325000000000000000000000000000000000000000000000000000000000000 / 9064754224927246330060867459137958680570817227248341931646941)

/-- Exact absolute-coefficient-sum value at `witnessRSeventyNine`. -/
noncomputable def witnessValueSeventyNine : ℝ := (366263588459335668437396015373295929376514460357905052749527474518239051933388415620058033318186447616882621380511845426574035873878085776883672079054719079467435414271635764909432259411 / 171042947318992362976740627356334961512331019705570626887890511725648652052910426116591968108258665293793427525804303974114889126121914223116327920945280920532564585728364235090567740589)

lemma witnessRSeventyNine_eq_78_div_scalarCenterSeventyNine :
    witnessRSeventyNine = 78 / scalarCenterSeventyNine := by
  norm_num [witnessRSeventyNine, scalarCenterSeventyNine]

lemma witnessRSeventyNine_ten_le : 10 ≤ witnessRSeventyNine := by
  norm_num [witnessRSeventyNine]

lemma symValueSeventyNine_witnessRSeventyNine :
    symValueSeventyNine witnessRSeventyNine = witnessValueSeventyNine := by
  norm_num [symValueSeventyNine, symDenSeventyNine, witnessRSeventyNine,
    witnessValueSeventyNine]

lemma coeffSum_witnessRSeventyNine :
    (∑ a : Fin 79, |menuCoeff (Finset.univ : Finset (Fin 79)) 2
      (SeventyNineQOfTwo witnessRSeventyNine) a|) = witnessValueSeventyNine := by
  rw [coeffSum_SeventyNineQOfTwo_of_ten_le witnessRSeventyNine_ten_le]
  exact symValueSeventyNine_witnessRSeventyNine

theorem witnessValueSeventyNine_le_sharpMenuConstant {K : ℕ} (hK : 79 ≤ K) :
    witnessValueSeventyNine ≤ sharpMenuConstant K 2 := by
  have h := SeventyNineQOfTwo_le_sharpMenuConstant hK
    (r := witnessRSeventyNine) witnessRSeventyNine_ten_le
  rwa [symValueSeventyNine_witnessRSeventyNine] at h

/-- Rational bracket for the seventy-nine-entry sharp constant. -/
theorem sharpMenuConstant_seventyNine_two_bracket :
    witnessValueSeventyNine ≤ sharpMenuConstant 79 2 ∧
      sharpMenuConstant 79 2 ≤ SeventyNineCap :=
  ⟨witnessValueSeventyNine_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_seventyNine_two_le_seventyNineCap⟩

lemma seventyNine_two_bracket_width_lt_1e60 :
    0 < SeventyNineCap - witnessValueSeventyNine ∧
      SeventyNineCap - witnessValueSeventyNine < 1 / 10 ^ 60 := by
  constructor <;> norm_num [SeventyNineCap, witnessValueSeventyNine]

lemma seventyNine_two_bracket_width_lt_1e59 :
    0 < SeventyNineCap - witnessValueSeventyNine ∧
      SeventyNineCap - witnessValueSeventyNine < 1 / 10 ^ 59 := by
  rcases seventyNine_two_bracket_width_lt_1e60 with ⟨hpos, hlt⟩
  refine ⟨hpos, ?_⟩
  have hle : (1 : ℝ) / 10 ^ 60 ≤ 1 / 10 ^ 59 := by norm_num
  linarith

lemma seventyNine_two_bracket_width_lt_1e50 :
    0 < SeventyNineCap - witnessValueSeventyNine ∧
      SeventyNineCap - witnessValueSeventyNine < 1 / 10 ^ 50 := by
  rcases seventyNine_two_bracket_width_lt_1e59 with ⟨hpos, hlt⟩
  refine ⟨hpos, ?_⟩
  have hle : (1 : ℝ) / 10 ^ 59 ≤ 1 / 10 ^ 50 := by norm_num
  linarith

end SafeAgents.Rough.Cap4.SeventyNineTwoMergeM1
