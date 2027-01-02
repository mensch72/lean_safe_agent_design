import Trial.Rules.RoughCapFourK52TwoMerge

/-!
# Fifty-three-entry exponent-two cap by merging negative coefficients

For at most fifty-three entries there are at most fifty-two negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `104 / (52 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁵⁰`.

The maximizing critical point satisfies
`X⁴ - 208X³ - 312X² - 208X + 2704 = 0`.  The rational center used below is a
70-decimal truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.FiftyThreeTwoMerge

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 53` -/

/-- Positive scalar cap for the forty-three-entry envelope. -/
noncomputable def FiftyThreePosCap : ℝ := (1907042390811559283705914715656433153539851599905362965004259805914419 / 1250000000000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for fiftythree entries at exponent two. -/
noncomputable def FiftyThreeCap : ℝ := (1282042390811559283705914715656433153539851599905362965004259805914419 / 625000000000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterFiftyThree : ℝ := (917191062983989311827237222966386933731771905784282337442495942802759 / 500000000000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearFiftyThree : ℝ := (2538382835286872251984701294512030263189803975897547846763238660864837255715717866315556948962701104345470180675824200571895604323751082021 / 312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffFiftyThree : ℝ := (826030688852032916177364633560447705257443727084790207383494327868935799196245655451458424226966491625207937200419501243562195260902287817 / 312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantFiftyThree : ℝ := (282476417216741238441240762524373120491701479142280438756548943267179966736605332629622383959413135574245625327033300728286974343292262707772101160378506414032489164727177467737688056964991249338267240104299 / 78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 52` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_fiftythree_le_fortyThreePosCap {X : ℝ} (hX : 0 ≤ X) :
    104 / (52 + X ^ 2) - 1 / (1 + X) ≤ FiftyThreePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 52 + X ^ 2 := by positivity
  have hden : 0 < (52 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 104 / (52 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 104 * X + 52) / ((52 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ FiftyThreePosCap * X + scalarSquareLinearFiftyThree := by
    have hmul : 0 ≤ FiftyThreePosCap * X :=
      mul_nonneg (by norm_num [FiftyThreePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearFiftyThree := by
      norm_num [scalarSquareLinearFiftyThree]
    linarith
  have hprod : 0 ≤ (FiftyThreePosCap * X + scalarSquareLinearFiftyThree) *
      (X - scalarCenterFiftyThree) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffFiftyThree * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffFiftyThree]) hX
  have hconst : 0 ≤ scalarConstantFiftyThree := by
    norm_num [scalarConstantFiftyThree]
  have hid : FiftyThreePosCap * ((52 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 104 * X + 52) =
      (FiftyThreePosCap * X + scalarSquareLinearFiftyThree) *
          (X - scalarCenterFiftyThree) ^ 2 +
        scalarLinearCoeffFiftyThree * X + scalarConstantFiftyThree := by
    simp only [FiftyThreePosCap, scalarSquareLinearFiftyThree, scalarCenterFiftyThree,
      scalarLinearCoeffFiftyThree, scalarConstantFiftyThree]
    ring_nf
  have hP : 0 ≤ FiftyThreePosCap * ((52 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 104 * X + 52) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the forty-three-entry scalar envelope. -/
lemma normalized_fiftythree_le_fortyThreePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 52 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ FiftyThreePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 52 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 104 / (52 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_fiftythree_le_fortyThreePosCap hX)

/-- FiftyThree-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_fortyThreeCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 53) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ FiftyThreeCap := by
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
    (A := A) (t := t) 53 (by norm_num) ht hcard hp hpsum
    (c := FiftyThreePosCap)
    (fun hX hXY => normalized_fiftythree_le_fortyThreePosCap_of_sq_sum_le hX hXY)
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
        2 * FiftyThreePosCap - 1 := hbound
    _ = FiftyThreeCap := by norm_num [FiftyThreePosCap, FiftyThreeCap]

/-- The forty-three-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_fiftythree_two_fortyThreeCap :
    MenuMeanBound (Fin 53) 53 2 FiftyThreeCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- The forty-three-entry cap uniformly over all action types. -/
lemma universalMenuBound_fiftythree_two_fortyThreeCap :
    UniversalMenuBound 53 2 FiftyThreeCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- Upper bound for the sharp forty-three-entry exponent-two constant. -/
lemma sharpMenuConstant_fiftythree_two_le_fortyThreeCap :
    sharpMenuConstant 53 2 ≤ FiftyThreeCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_fiftythree_two_fortyThreeCap


/-! ## A matching symmetric forty-three-entry witness -/

/-- Expansion of a finite sum over `Fin 53`. -/
lemma sum_univ_fiftythree {M : Type} [AddCommMonoid M] (f : Fin 53 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.FiftyTwoTwoMerge.sum_univ_fiftytwo
      (fun i : Fin 52 => f i.castSucc)]
  rfl

/-- The symmetric forty-three-entry menu `(1, r, ..., r)`. -/
noncomputable def FiftyThreeQOfTwo (r : ℝ) : Fin 53 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma FiftyThreeQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < FiftyThreeQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [FiftyThreeQOfTwo, hr]

noncomputable def symDenFiftyThree (r : ℝ) : ℝ := (r ^ 2 + 52) * (r + 52)
noncomputable def symZeroFiftyThree (r : ℝ) : ℝ :=
  (r ^ 3 + 104 * r ^ 2 - 52 * r) / symDenFiftyThree r
noncomputable def symOtherFiftyThree (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 52) / symDenFiftyThree r
noncomputable def symValueFiftyThree (r : ℝ) : ℝ :=
  (r ^ 3 + 156 * r ^ 2 - 156 * r - 2704) / symDenFiftyThree r

lemma symDenFiftyThree_pos {r : ℝ} (hr : 0 < r) : 0 < symDenFiftyThree r := by
  unfold symDenFiftyThree
  positivity

set_option maxHeartbeats 8000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_FiftyThreeQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 53) :
    menuCoeff (Finset.univ : Finset (Fin 53)) 2 (FiftyThreeQOfTwo r) a =
      if a = 0 then symZeroFiftyThree r else symOtherFiftyThree r := by
  fin_cases a <;>
    norm_num [FiftyThreeQOfTwo, symZeroFiftyThree, symOtherFiftyThree,
      symDenFiftyThree, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_fiftythree, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/52-negative sign regime, the absolute sum is
`symValueFiftyThree`. -/
lemma coeffSum_FiftyThreeQOfTwo_of_nine_le {r : ℝ} (hr : 9 ≤ r) :
    (∑ a : Fin 53, |menuCoeff (Finset.univ : Finset (Fin 53)) 2
      (FiftyThreeQOfTwo r) a|) = symValueFiftyThree r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenFiftyThree_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 104 * r ^ 2 - 52 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 104 * r - 52) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 52 ≤ 0 := by
    have hnon : 0 ≤ (r - 8) * (r + 6) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroFiftyThree r := div_nonneg hzeroNum hD.le
  have hother : symOtherFiftyThree r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 53)) 2
      (FiftyThreeQOfTwo r) 0| = symZeroFiftyThree r := by
    rw [menuCoeff_FiftyThreeQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 53)),
      |menuCoeff (Finset.univ : Finset (Fin 53)) 2 (FiftyThreeQOfTwo r) a| =
        -symOtherFiftyThree r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_FiftyThreeQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 53, |menuCoeff (Finset.univ : Finset (Fin 53)) 2
      (FiftyThreeQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 53)) 2 (FiftyThreeQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 53)),
          |menuCoeff (Finset.univ : Finset (Fin 53)) 2 (FiftyThreeQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 53))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 53)).card : ℝ) = 52 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueFiftyThree symZeroFiftyThree symOtherFiftyThree
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 53. -/
theorem FiftyThreeQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 53 ≤ K)
    {r : ℝ} (hr : 9 ≤ r) :
    symValueFiftyThree r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h42 : MenuMeanBound (Fin 53) 53 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 53))) (by exact ⟨0, by simp⟩) (by simp)
    (q := FiftyThreeQOfTwo r) (fun a _ => FiftyThreeQOfTwo_pos (by linarith) a) h42
  rwa [coeffSum_FiftyThreeQOfTwo_of_nine_le hr] at hle

/-- The rational symmetric ratio `52 / scalarCenterFiftyThree`. -/
noncomputable def witnessRFiftyThree : ℝ := (26000000000000000000000000000000000000000000000000000000000000000000000 / 917191062983989311827237222966386933731771905784282337442495942802759)

/-- Exact absolute-coefficient-sum value at `witnessRFiftyThree`. -/
noncomputable def witnessValueFiftyThree : ℝ := (40237014985631996002520150248991754186450142042593623473061715428792649187940544052246987569012195140891869710797699765189757898188124289091232922578377230322857939253165151989375490323728431775904004097868521 / 19615680843517747963705004641353184031692443730147560791402315503187122065734216358724653910865210518348479230365975258277773537359497698827767077421622769677142060746834848010624509676271568224095995902131479)

lemma witnessRFiftyThree_eq_41_div_scalarCenterFiftyThree :
    witnessRFiftyThree = 52 / scalarCenterFiftyThree := by
  norm_num [witnessRFiftyThree, scalarCenterFiftyThree]

lemma witnessRFiftyThree_nine_le : 9 ≤ witnessRFiftyThree := by
  norm_num [witnessRFiftyThree]

lemma symValueFiftyThree_witnessRFiftyThree :
    symValueFiftyThree witnessRFiftyThree = witnessValueFiftyThree := by
  norm_num [symValueFiftyThree, symDenFiftyThree, witnessRFiftyThree,
    witnessValueFiftyThree]

lemma coeffSum_witnessRFiftyThree :
    (∑ a : Fin 53, |menuCoeff (Finset.univ : Finset (Fin 53)) 2
      (FiftyThreeQOfTwo witnessRFiftyThree) a|) = witnessValueFiftyThree := by
  rw [coeffSum_FiftyThreeQOfTwo_of_nine_le witnessRFiftyThree_nine_le]
  exact symValueFiftyThree_witnessRFiftyThree

theorem witnessValueFiftyThree_le_sharpMenuConstant {K : ℕ} (hK : 53 ≤ K) :
    witnessValueFiftyThree ≤ sharpMenuConstant K 2 := by
  have h := FiftyThreeQOfTwo_le_sharpMenuConstant hK
    (r := witnessRFiftyThree) witnessRFiftyThree_nine_le
  rwa [symValueFiftyThree_witnessRFiftyThree] at h

/-- Near-optimal exact rational bracket for the forty-three-entry sharp constant. -/
theorem sharpMenuConstant_fiftythree_two_bracket :
    witnessValueFiftyThree ≤ sharpMenuConstant 53 2 ∧
      sharpMenuConstant 53 2 ≤ FiftyThreeCap :=
  ⟨witnessValueFiftyThree_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_fiftythree_two_le_fortyThreeCap⟩

lemma fiftythree_two_bracket_width_lt_1e50 :
    0 < FiftyThreeCap - witnessValueFiftyThree ∧
      FiftyThreeCap - witnessValueFiftyThree < 1 / 10 ^ 53 := by
  constructor <;> norm_num [FiftyThreeCap, witnessValueFiftyThree]

end SafeAgents.Rough.Cap4.FiftyThreeTwoMerge
