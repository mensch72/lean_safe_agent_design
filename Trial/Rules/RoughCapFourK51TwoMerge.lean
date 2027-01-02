import Trial.Rules.RoughCapFourK50TwoMerge

/-!
# Fifty-one-entry exponent-two cap by merging negative coefficients

For at most fifty-one entries there are at most fifty negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `100 / (50 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁵⁰`.

The maximizing critical point satisfies
`X⁴ - 200X³ - 300X² - 200X + 2500 = 0`.  The rational center used below is a
70-decimal truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.FiftyOneTwoMerge

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 51` -/

/-- Positive scalar cap for the forty-three-entry envelope. -/
noncomputable def FiftyOnePosCap : ℝ := (3042290343447542468186394521453043448587562494853619893501749849923543 / 2000000000000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for fiftyone entries at exponent two. -/
noncomputable def FiftyOneCap : ℝ := (2042290343447542468186394521453043448587562494853619893501749849923543 / 1000000000000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterFiftyOne : ℝ := (1127358531012787123345434426187106390552425998981821548531049625863371 / 625000000000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearFiftyOne : ℝ := (5005467704830766115677264038517626797818368524305542038142424959842594871416649029676639751880402317378188336912523525622767058499714243453 / 625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffFiftyOne : ℝ := (877506690952966750250613988779465508897519801429182664085463108155937378680655469507402598326247670773374255521633260964702493423627780189 / 781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantFiftyOne : ℝ := (1193238327027286955004279054196232206511515134102293919287319291249223527599471148653629963353833326676833647126188680057405133047645160044904559885501393412797503072379358866373523978497877389799393555147627 / 244140625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 50` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_fiftyone_le_fortyThreePosCap {X : ℝ} (hX : 0 ≤ X) :
    100 / (50 + X ^ 2) - 1 / (1 + X) ≤ FiftyOnePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 50 + X ^ 2 := by positivity
  have hden : 0 < (50 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 100 / (50 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 100 * X + 50) / ((50 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ FiftyOnePosCap * X + scalarSquareLinearFiftyOne := by
    have hmul : 0 ≤ FiftyOnePosCap * X :=
      mul_nonneg (by norm_num [FiftyOnePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearFiftyOne := by
      norm_num [scalarSquareLinearFiftyOne]
    linarith
  have hprod : 0 ≤ (FiftyOnePosCap * X + scalarSquareLinearFiftyOne) *
      (X - scalarCenterFiftyOne) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffFiftyOne * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffFiftyOne]) hX
  have hconst : 0 ≤ scalarConstantFiftyOne := by
    norm_num [scalarConstantFiftyOne]
  have hid : FiftyOnePosCap * ((50 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 100 * X + 50) =
      (FiftyOnePosCap * X + scalarSquareLinearFiftyOne) *
          (X - scalarCenterFiftyOne) ^ 2 +
        scalarLinearCoeffFiftyOne * X + scalarConstantFiftyOne := by
    simp only [FiftyOnePosCap, scalarSquareLinearFiftyOne, scalarCenterFiftyOne,
      scalarLinearCoeffFiftyOne, scalarConstantFiftyOne]
    ring_nf
  have hP : 0 ≤ FiftyOnePosCap * ((50 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 100 * X + 50) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the forty-three-entry scalar envelope. -/
lemma normalized_fiftyone_le_fortyThreePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 50 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ FiftyOnePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 50 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 100 / (50 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_fiftyone_le_fortyThreePosCap hX)

/-- FiftyOne-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_fortyThreeCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 51) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ FiftyOneCap := by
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
    (A := A) (t := t) 51 (by norm_num) ht hcard hp hpsum
    (c := FiftyOnePosCap)
    (fun hX hXY => normalized_fiftyone_le_fortyThreePosCap_of_sq_sum_le hX hXY)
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
        2 * FiftyOnePosCap - 1 := hbound
    _ = FiftyOneCap := by norm_num [FiftyOnePosCap, FiftyOneCap]

/-- The forty-three-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_fiftyone_two_fortyThreeCap :
    MenuMeanBound (Fin 51) 51 2 FiftyOneCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- The forty-three-entry cap uniformly over all action types. -/
lemma universalMenuBound_fiftyone_two_fortyThreeCap :
    UniversalMenuBound 51 2 FiftyOneCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- Upper bound for the sharp forty-three-entry exponent-two constant. -/
lemma sharpMenuConstant_fiftyone_two_le_fortyThreeCap :
    sharpMenuConstant 51 2 ≤ FiftyOneCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_fiftyone_two_fortyThreeCap


/-! ## A matching symmetric forty-three-entry witness -/

/-- Expansion of a finite sum over `Fin 51`. -/
lemma sum_univ_fiftyone {M : Type} [AddCommMonoid M] (f : Fin 51 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.FiftyTwoMerge.sum_univ_fifty
      (fun i : Fin 50 => f i.castSucc)]
  rfl

/-- The symmetric forty-three-entry menu `(1, r, ..., r)`. -/
noncomputable def FiftyOneQOfTwo (r : ℝ) : Fin 51 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma FiftyOneQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < FiftyOneQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [FiftyOneQOfTwo, hr]

noncomputable def symDenFiftyOne (r : ℝ) : ℝ := (r ^ 2 + 50) * (r + 50)
noncomputable def symZeroFiftyOne (r : ℝ) : ℝ :=
  (r ^ 3 + 100 * r ^ 2 - 50 * r) / symDenFiftyOne r
noncomputable def symOtherFiftyOne (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 50) / symDenFiftyOne r
noncomputable def symValueFiftyOne (r : ℝ) : ℝ :=
  (r ^ 3 + 150 * r ^ 2 - 150 * r - 2500) / symDenFiftyOne r

lemma symDenFiftyOne_pos {r : ℝ} (hr : 0 < r) : 0 < symDenFiftyOne r := by
  unfold symDenFiftyOne
  positivity

set_option maxHeartbeats 8000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_FiftyOneQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 51) :
    menuCoeff (Finset.univ : Finset (Fin 51)) 2 (FiftyOneQOfTwo r) a =
      if a = 0 then symZeroFiftyOne r else symOtherFiftyOne r := by
  fin_cases a <;>
    norm_num [FiftyOneQOfTwo, symZeroFiftyOne, symOtherFiftyOne,
      symDenFiftyOne, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_fiftyone, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/50-negative sign regime, the absolute sum is
`symValueFiftyOne`. -/
lemma coeffSum_FiftyOneQOfTwo_of_nine_le {r : ℝ} (hr : 9 ≤ r) :
    (∑ a : Fin 51, |menuCoeff (Finset.univ : Finset (Fin 51)) 2
      (FiftyOneQOfTwo r) a|) = symValueFiftyOne r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenFiftyOne_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 100 * r ^ 2 - 50 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 100 * r - 50) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 50 ≤ 0 := by
    have hnon : 0 ≤ (r - 8) * (r + 6) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroFiftyOne r := div_nonneg hzeroNum hD.le
  have hother : symOtherFiftyOne r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 51)) 2
      (FiftyOneQOfTwo r) 0| = symZeroFiftyOne r := by
    rw [menuCoeff_FiftyOneQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 51)),
      |menuCoeff (Finset.univ : Finset (Fin 51)) 2 (FiftyOneQOfTwo r) a| =
        -symOtherFiftyOne r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_FiftyOneQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 51, |menuCoeff (Finset.univ : Finset (Fin 51)) 2
      (FiftyOneQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 51)) 2 (FiftyOneQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 51)),
          |menuCoeff (Finset.univ : Finset (Fin 51)) 2 (FiftyOneQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 51))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 51)).card : ℝ) = 50 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueFiftyOne symZeroFiftyOne symOtherFiftyOne
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 51. -/
theorem FiftyOneQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 51 ≤ K)
    {r : ℝ} (hr : 9 ≤ r) :
    symValueFiftyOne r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h42 : MenuMeanBound (Fin 51) 51 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 51))) (by exact ⟨0, by simp⟩) (by simp)
    (q := FiftyOneQOfTwo r) (fun a _ => FiftyOneQOfTwo_pos (by linarith) a) h42
  rwa [coeffSum_FiftyOneQOfTwo_of_nine_le hr] at hle

/-- The rational symmetric ratio `50 / scalarCenterFiftyOne`. -/
noncomputable def witnessRFiftyOne : ℝ := (31250000000000000000000000000000000000000000000000000000000000000000000 / 1127358531012787123345434426187106390552425998981821548531049625863371)

/-- Exact absolute-coefficient-sum value at `witnessRFiftyOne`. -/
noncomputable def witnessValueFiftyOne : ℝ := (74447385859251571498638006013043223907984921329328457011095597093355004430327680668236620855622845931331867911548076258514735509797433172046278812938369643649115926236714282513966423459258958134820014824386189 / 36452890304313285879997792244012338182299243154811247786661651828308137110251085020251760230618780865728773452976272230777461593556117473402471187061630356350884073763285717486033576540741041865179985175613811)

lemma witnessRFiftyOne_eq_41_div_scalarCenterFiftyOne :
    witnessRFiftyOne = 50 / scalarCenterFiftyOne := by
  norm_num [witnessRFiftyOne, scalarCenterFiftyOne]

lemma witnessRFiftyOne_nine_le : 9 ≤ witnessRFiftyOne := by
  norm_num [witnessRFiftyOne]

lemma symValueFiftyOne_witnessRFiftyOne :
    symValueFiftyOne witnessRFiftyOne = witnessValueFiftyOne := by
  norm_num [symValueFiftyOne, symDenFiftyOne, witnessRFiftyOne,
    witnessValueFiftyOne]

lemma coeffSum_witnessRFiftyOne :
    (∑ a : Fin 51, |menuCoeff (Finset.univ : Finset (Fin 51)) 2
      (FiftyOneQOfTwo witnessRFiftyOne) a|) = witnessValueFiftyOne := by
  rw [coeffSum_FiftyOneQOfTwo_of_nine_le witnessRFiftyOne_nine_le]
  exact symValueFiftyOne_witnessRFiftyOne

theorem witnessValueFiftyOne_le_sharpMenuConstant {K : ℕ} (hK : 51 ≤ K) :
    witnessValueFiftyOne ≤ sharpMenuConstant K 2 := by
  have h := FiftyOneQOfTwo_le_sharpMenuConstant hK
    (r := witnessRFiftyOne) witnessRFiftyOne_nine_le
  rwa [symValueFiftyOne_witnessRFiftyOne] at h

/-- Near-optimal exact rational bracket for the forty-three-entry sharp constant. -/
theorem sharpMenuConstant_fiftyone_two_bracket :
    witnessValueFiftyOne ≤ sharpMenuConstant 51 2 ∧
      sharpMenuConstant 51 2 ≤ FiftyOneCap :=
  ⟨witnessValueFiftyOne_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_fiftyone_two_le_fortyThreeCap⟩

lemma fiftyone_two_bracket_width_lt_1e50 :
    0 < FiftyOneCap - witnessValueFiftyOne ∧
      FiftyOneCap - witnessValueFiftyOne < 1 / 10 ^ 51 := by
  constructor <;> norm_num [FiftyOneCap, witnessValueFiftyOne]

end SafeAgents.Rough.Cap4.FiftyOneTwoMerge
