import Trial.Rules.RoughCapFourK72TwoMergeM1

/-!
# Seventy-three-entry exponent-two cap by merging negative coefficients

For at most seventy-three entries there are at most seventy-two negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `144 / (72 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a bracket of width below `10⁻⁵⁹`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The maximizing critical point is a root of
`X⁴ - 288X³ - 432X² - 288X + 5184 = 0`; `scalarCenterSeventyThree` is a
truncation of its positive root near `2.10`, and the cap is rounded upward.
-/

namespace SafeAgents.Rough.Cap4.SeventyThreeTwoMergeM1

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 73` -/

/-- Positive scalar cap for the seventy-three-entry envelope. -/
noncomputable def SeventyThreePosCap : ℝ := (780995244393899423515687010901529598075356153421834512268187 / 500000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for seventy-three entries at exponent two. -/
noncomputable def SeventyThreeCap : ℝ := (530995244393899423515687010901529598075356153421834512268187 / 250000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterSeventyThree : ℝ := (2104478787159232230161193905578793820355737655225455052237649 / 1000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearSeventyThree : ℝ := (2284085546896151335268263058908906094203936464429982560380994633896074044352847274739235582337943566884849288036746372363 / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffSeventyThree : ℝ := (30025441377253700650487135945860941754335969955483386531249343419297163559356848658000558562089901826825528668799565083761 / 500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantSeventyThree : ℝ := (14173355915296683249559573998942335761471341330497057042343020148056684711575094794088325708936990224042700175800605952081826084719247988219189594862791418289342164465577182279094037 / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 72` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_seventyThree_le_seventyThreePosCap {X : ℝ} (hX : 0 ≤ X) :
    144 / (72 + X ^ 2) - 1 / (1 + X) ≤ SeventyThreePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 72 + X ^ 2 := by positivity
  have hden : 0 < (72 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 144 / (72 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 144 * X + 72) / ((72 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ SeventyThreePosCap * X + scalarSquareLinearSeventyThree := by
    have hmul : 0 ≤ SeventyThreePosCap * X :=
      mul_nonneg (by norm_num [SeventyThreePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearSeventyThree := by
      norm_num [scalarSquareLinearSeventyThree]
    linarith
  have hprod : 0 ≤ (SeventyThreePosCap * X + scalarSquareLinearSeventyThree) *
      (X - scalarCenterSeventyThree) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffSeventyThree * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffSeventyThree]) hX
  have hconst : 0 ≤ scalarConstantSeventyThree := by
    norm_num [scalarConstantSeventyThree]
  have hid : SeventyThreePosCap * ((72 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 144 * X + 72) =
      (SeventyThreePosCap * X + scalarSquareLinearSeventyThree) *
          (X - scalarCenterSeventyThree) ^ 2 +
        scalarLinearCoeffSeventyThree * X + scalarConstantSeventyThree := by
    simp only [SeventyThreePosCap, scalarSquareLinearSeventyThree, scalarCenterSeventyThree,
      scalarLinearCoeffSeventyThree, scalarConstantSeventyThree]
    ring_nf
  have hP : 0 ≤ SeventyThreePosCap * ((72 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 144 * X + 72) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the seventy-three-entry scalar envelope. -/
lemma normalized_seventyThree_le_seventyThreePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 72 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ SeventyThreePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 72 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 144 / (72 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_seventyThree_le_seventyThreePosCap hX)

/-- Seventy-three-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_seventyThreeCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 73) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ SeventyThreeCap := by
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
    (A := A) (t := t) 73 (by norm_num) ht hcard hp hpsum
    (c := SeventyThreePosCap)
    (fun hX hXY => normalized_seventyThree_le_seventyThreePosCap_of_sq_sum_le hX hXY)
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
        2 * SeventyThreePosCap - 1 := hbound
    _ = SeventyThreeCap := by norm_num [SeventyThreePosCap, SeventyThreeCap]

/-- The seventy-three-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_seventyThree_two_seventyThreeCap :
    MenuMeanBound (Fin 73) 73 2 SeventyThreeCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_seventyThreeCap ht hcard hq

/-- The seventy-three-entry cap uniformly over all action types. -/
lemma universalMenuBound_seventyThree_two_seventyThreeCap :
    UniversalMenuBound 73 2 SeventyThreeCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_seventyThreeCap ht hcard hq

/-- Upper bound for the sharp seventy-three-entry exponent-two constant. -/
lemma sharpMenuConstant_seventyThree_two_le_seventyThreeCap :
    sharpMenuConstant 73 2 ≤ SeventyThreeCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_seventyThree_two_seventyThreeCap


/-! ## A matching symmetric seventy-three-entry witness -/

/-- The symmetric seventy-three-entry menu `(1, r, ..., r)`. -/
noncomputable def SeventyThreeQOfTwo (r : ℝ) : Fin 73 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma SeventyThreeQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < SeventyThreeQOfTwo r i := by
  intro i
  by_cases h : i = 0
  · simp [SeventyThreeQOfTwo, h]
  · simp [SeventyThreeQOfTwo, h, hr]

lemma sum_univ_seventyThree_rpow_neg_two (r : ℝ) :
    (∑ b : Fin 73, (SeventyThreeQOfTwo r b) ^ (-2 : ℝ)) =
      1 + 72 * r ^ (-2 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [SeventyThreeQOfTwo, Finset.sum_const, nsmul_eq_mul]

lemma sum_univ_seventyThree_rpow_neg_one (r : ℝ) :
    (∑ b : Fin 73, (SeventyThreeQOfTwo r b) ^ (-1 : ℝ)) =
      1 + 72 * r ^ (-1 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [SeventyThreeQOfTwo, Finset.sum_const, nsmul_eq_mul]

noncomputable def symDenSeventyThree (r : ℝ) : ℝ := (r ^ 2 + 72) * (r + 72)
noncomputable def symZeroSeventyThree (r : ℝ) : ℝ :=
  (r ^ 3 + 144 * r ^ 2 - 72 * r) / symDenSeventyThree r
noncomputable def symOtherSeventyThree (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 72) / symDenSeventyThree r
noncomputable def symValueSeventyThree (r : ℝ) : ℝ :=
  (r ^ 3 + 216 * r ^ 2 - 216 * r - 5184) / symDenSeventyThree r

lemma symDenSeventyThree_pos {r : ℝ} (hr : 0 < r) : 0 < symDenSeventyThree r := by
  unfold symDenSeventyThree
  positivity

lemma menuCoeff_SeventyThreeQOfTwo_zero {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 73)) 2 (SeventyThreeQOfTwo r) 0 =
      symZeroSeventyThree r := by
  unfold menuCoeff menuDenWeight menuNumWeight symZeroSeventyThree symDenSeventyThree
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_seventyThree_rpow_neg_two, sum_univ_seventyThree_rpow_neg_one]
  simp [SeventyThreeQOfTwo]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

lemma menuCoeff_SeventyThreeQOfTwo_succ {r : ℝ} (hr : 0 < r) (j : Fin 72) :
    menuCoeff (Finset.univ : Finset (Fin 73)) 2 (SeventyThreeQOfTwo r) j.succ =
      symOtherSeventyThree r := by
  unfold menuCoeff menuDenWeight menuNumWeight symOtherSeventyThree symDenSeventyThree
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_seventyThree_rpow_neg_two, sum_univ_seventyThree_rpow_neg_one]
  simp [SeventyThreeQOfTwo, Fin.succ_ne_zero]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

/-- In the one-positive/seventy-two-negative sign regime, the absolute sum is
`symValueSeventyThree`. -/
lemma coeffSum_SeventyThreeQOfTwo_of_ten_le {r : ℝ} (hr : 10 ≤ r) :
    (∑ a : Fin 73, |menuCoeff (Finset.univ : Finset (Fin 73)) 2
      (SeventyThreeQOfTwo r) a|) = symValueSeventyThree r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenSeventyThree_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 144 * r ^ 2 - 72 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 144 * r - 72) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 72 ≤ 0 := by
    have hnon : 0 ≤ (r - 10) * (r + 8) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroSeventyThree r := div_nonneg hzeroNum hD.le
  have hother : symOtherSeventyThree r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  rw [Fin.sum_univ_succ]
  have h0 : |menuCoeff (Finset.univ : Finset (Fin 73)) 2
      (SeventyThreeQOfTwo r) 0| = symZeroSeventyThree r := by
    rw [menuCoeff_SeventyThreeQOfTwo_zero hr0]
    exact abs_of_nonneg hzero
  have hsucc : ∀ j : Fin 72,
      |menuCoeff (Finset.univ : Finset (Fin 73)) 2 (SeventyThreeQOfTwo r) j.succ| =
        -symOtherSeventyThree r := by
    intro j
    rw [menuCoeff_SeventyThreeQOfTwo_succ hr0 j]
    exact abs_of_nonpos hother
  rw [h0, Finset.sum_congr rfl (fun j _ => hsucc j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold symValueSeventyThree symZeroSeventyThree symOtherSeventyThree
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 73. -/
theorem SeventyThreeQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 73 ≤ K)
    {r : ℝ} (hr : 10 ≤ r) :
    symValueSeventyThree r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h73 : MenuMeanBound (Fin 73) 73 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 73))) (by exact ⟨0, by simp⟩) (by simp)
    (q := SeventyThreeQOfTwo r) (fun a _ => SeventyThreeQOfTwo_pos (by linarith) a) h73
  rwa [coeffSum_SeventyThreeQOfTwo_of_ten_le hr] at hle

/-- The rational symmetric ratio `72 / scalarCenterSeventyThree`. -/
noncomputable def witnessRSeventyThree : ℝ := (72000000000000000000000000000000000000000000000000000000000000 / 2104478787159232230161193905578793820355737655225455052237649)

/-- Exact absolute-coefficient-sum value at `witnessRSeventyThree`. -/
noncomputable def witnessValueSeventyThree : ℝ := (503960544310558723396921850206115435386505220609008176134977540721551760597652973015302293072311807760235890511098026022783743099384845996421714882823245160669435069332366557853729551 / 237271684460093772749127548134795959807763019265993175274452809082341599194553049540998003821106117246712767410178027882814256900615154003578285117176754839330564930667633442146270449)

lemma witnessRSeventyThree_eq_72_div_scalarCenterSeventyThree :
    witnessRSeventyThree = 72 / scalarCenterSeventyThree := by
  norm_num [witnessRSeventyThree, scalarCenterSeventyThree]

lemma witnessRSeventyThree_ten_le : 10 ≤ witnessRSeventyThree := by
  norm_num [witnessRSeventyThree]

lemma symValueSeventyThree_witnessRSeventyThree :
    symValueSeventyThree witnessRSeventyThree = witnessValueSeventyThree := by
  norm_num [symValueSeventyThree, symDenSeventyThree, witnessRSeventyThree,
    witnessValueSeventyThree]

lemma coeffSum_witnessRSeventyThree :
    (∑ a : Fin 73, |menuCoeff (Finset.univ : Finset (Fin 73)) 2
      (SeventyThreeQOfTwo witnessRSeventyThree) a|) = witnessValueSeventyThree := by
  rw [coeffSum_SeventyThreeQOfTwo_of_ten_le witnessRSeventyThree_ten_le]
  exact symValueSeventyThree_witnessRSeventyThree

theorem witnessValueSeventyThree_le_sharpMenuConstant {K : ℕ} (hK : 73 ≤ K) :
    witnessValueSeventyThree ≤ sharpMenuConstant K 2 := by
  have h := SeventyThreeQOfTwo_le_sharpMenuConstant hK
    (r := witnessRSeventyThree) witnessRSeventyThree_ten_le
  rwa [symValueSeventyThree_witnessRSeventyThree] at h

/-- Rational bracket for the seventy-three-entry sharp constant. -/
theorem sharpMenuConstant_seventyThree_two_bracket :
    witnessValueSeventyThree ≤ sharpMenuConstant 73 2 ∧
      sharpMenuConstant 73 2 ≤ SeventyThreeCap :=
  ⟨witnessValueSeventyThree_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_seventyThree_two_le_seventyThreeCap⟩

lemma seventyThree_two_bracket_width_lt_1e59 :
    0 < SeventyThreeCap - witnessValueSeventyThree ∧
      SeventyThreeCap - witnessValueSeventyThree < 1 / 10 ^ 59 := by
  constructor <;> norm_num [SeventyThreeCap, witnessValueSeventyThree]

lemma seventyThree_two_bracket_width_lt_1e50 :
    0 < SeventyThreeCap - witnessValueSeventyThree ∧
      SeventyThreeCap - witnessValueSeventyThree < 1 / 10 ^ 50 := by
  rcases seventyThree_two_bracket_width_lt_1e59 with ⟨hpos, hlt⟩
  refine ⟨hpos, ?_⟩
  have hle : (1 : ℝ) / 10 ^ 59 ≤ 1 / 10 ^ 50 := by norm_num
  linarith

end SafeAgents.Rough.Cap4.SeventyThreeTwoMergeM1
