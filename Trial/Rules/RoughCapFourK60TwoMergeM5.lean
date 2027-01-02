import Trial.Rules.RoughCapFourK59TwoMerge

/-!
# Sixty-entry exponent-two cap by merging negative coefficients

For at most sixty entries there are at most fifty-nine negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `118 / (59 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁵⁰`.

The maximizing critical point satisfies
`X⁴ - 236X³ - 354X² - 236X + 3481 = 0`.  The rational center used below is a
55-decimal truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.SixtyTwoMergeM5

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 60` -/

/-- Positive scalar cap for the sixty-entry envelope. -/
noncomputable def SixtyPosCap : ℝ := (192491962213288817464147442018910014852129287038790829 / 125000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for sixty entries at exponent two. -/
noncomputable def SixtyCap : ℝ := (129991962213288817464147442018910014852129287038790829 / 62500000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterSixty : ℝ := (4839312294599397536485517408438342866016311031243051547 / 2500000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearSixty : ℝ := (1328393672116942254301063545197772087217885452872387520020641283510146777290623880738876528873119858997862463 / 156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffSixty : ℝ := (21269205922808918792546632650963812025877383161514978908038358564705169976121732361130012010040745082976140783 / 781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantSixty : ℝ := (15416998392379706353716227611945862316080637017115753920994562769604821429971966173428596163933491426222125612014562825933084201709607061359930630659376115200686233 / 976562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 59` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_sixty_le_sixtyPosCap {X : ℝ} (hX : 0 ≤ X) :
    118 / (59 + X ^ 2) - 1 / (1 + X) ≤ SixtyPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 59 + X ^ 2 := by positivity
  have hden : 0 < (59 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 118 / (59 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 118 * X + 59) / ((59 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ SixtyPosCap * X + scalarSquareLinearSixty := by
    have hmul : 0 ≤ SixtyPosCap * X :=
      mul_nonneg (by norm_num [SixtyPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearSixty := by
      norm_num [scalarSquareLinearSixty]
    linarith
  have hprod : 0 ≤ (SixtyPosCap * X + scalarSquareLinearSixty) *
      (X - scalarCenterSixty) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffSixty * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffSixty]) hX
  have hconst : 0 ≤ scalarConstantSixty := by
    norm_num [scalarConstantSixty]
  have hid : SixtyPosCap * ((59 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 118 * X + 59) =
      (SixtyPosCap * X + scalarSquareLinearSixty) *
          (X - scalarCenterSixty) ^ 2 +
        scalarLinearCoeffSixty * X + scalarConstantSixty := by
    simp only [SixtyPosCap, scalarSquareLinearSixty, scalarCenterSixty,
      scalarLinearCoeffSixty, scalarConstantSixty]
    ring_nf
  have hP : 0 ≤ SixtyPosCap * ((59 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 118 * X + 59) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the sixty-entry scalar envelope. -/
lemma normalized_sixty_le_sixtyPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 59 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ SixtyPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 59 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 118 / (59 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_sixty_le_sixtyPosCap hX)

/-- Sixty-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_sixtyCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 60) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ SixtyCap := by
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
    (A := A) (t := t) 60 (by norm_num) ht hcard hp hpsum
    (c := SixtyPosCap)
    (fun hX hXY => normalized_sixty_le_sixtyPosCap_of_sq_sum_le hX hXY)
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
        2 * SixtyPosCap - 1 := hbound
    _ = SixtyCap := by norm_num [SixtyPosCap, SixtyCap]

/-- The sixty-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_sixty_two_sixtyCap :
    MenuMeanBound (Fin 60) 60 2 SixtyCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_sixtyCap ht hcard hq

/-- The sixty-entry cap uniformly over all action types. -/
lemma universalMenuBound_sixty_two_sixtyCap :
    UniversalMenuBound 60 2 SixtyCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_sixtyCap ht hcard hq

/-- Upper bound for the sharp sixty-entry exponent-two constant. -/
lemma sharpMenuConstant_sixty_two_le_sixtyCap :
    sharpMenuConstant 60 2 ≤ SixtyCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_sixty_two_sixtyCap


/-! ## A matching symmetric sixty-entry witness -/

/-- Expansion of a finite sum over `Fin 60`. -/
lemma sum_univ_sixty {M : Type} [AddCommMonoid M] (f : Fin 60 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 + f 55 + f 56 + f 57 + f 58 + f 59 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.FiftyNineTwoMerge.sum_univ_fiftynine
      (fun i : Fin 59 => f i.castSucc)]
  rfl

/-- The symmetric sixty-entry menu `(1, r, ..., r)`. -/
noncomputable def SixtyQOfTwo (r : ℝ) : Fin 60 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma SixtyQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < SixtyQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [SixtyQOfTwo, hr]

noncomputable def symDenSixty (r : ℝ) : ℝ := (r ^ 2 + 59) * (r + 59)
noncomputable def symZeroSixty (r : ℝ) : ℝ :=
  (r ^ 3 + 118 * r ^ 2 - 59 * r) / symDenSixty r
noncomputable def symOtherSixty (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 59) / symDenSixty r
noncomputable def symValueSixty (r : ℝ) : ℝ :=
  (r ^ 3 + 177 * r ^ 2 - 177 * r - 3481) / symDenSixty r

lemma symDenSixty_pos {r : ℝ} (hr : 0 < r) : 0 < symDenSixty r := by
  unfold symDenSixty
  positivity

set_option maxHeartbeats 32000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_SixtyQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 60) :
    menuCoeff (Finset.univ : Finset (Fin 60)) 2 (SixtyQOfTwo r) a =
      if a = 0 then symZeroSixty r else symOtherSixty r := by
  fin_cases a <;>
    norm_num [SixtyQOfTwo, symZeroSixty, symOtherSixty,
      symDenSixty, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_sixty, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/59-negative sign regime, the absolute sum is
`symValueSixty`. -/
lemma coeffSum_SixtyQOfTwo_of_nine_le {r : ℝ} (hr : 9 ≤ r) :
    (∑ a : Fin 60, |menuCoeff (Finset.univ : Finset (Fin 60)) 2
      (SixtyQOfTwo r) a|) = symValueSixty r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenSixty_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 118 * r ^ 2 - 59 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 118 * r - 59) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 59 ≤ 0 := by
    have hnon : 0 ≤ (r - 9) * (r + 7) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroSixty r := div_nonneg hzeroNum hD.le
  have hother : symOtherSixty r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 60)) 2
      (SixtyQOfTwo r) 0| = symZeroSixty r := by
    rw [menuCoeff_SixtyQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 60)),
      |menuCoeff (Finset.univ : Finset (Fin 60)) 2 (SixtyQOfTwo r) a| =
        -symOtherSixty r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_SixtyQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 60, |menuCoeff (Finset.univ : Finset (Fin 60)) 2
      (SixtyQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 60)) 2 (SixtyQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 60)),
          |menuCoeff (Finset.univ : Finset (Fin 60)) 2 (SixtyQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 60))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 60)).card : ℝ) = 59 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueSixty symZeroSixty symOtherSixty
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 60. -/
theorem SixtyQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 60 ≤ K)
    {r : ℝ} (hr : 9 ≤ r) :
    symValueSixty r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h60 : MenuMeanBound (Fin 60) 60 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 60))) (by exact ⟨0, by simp⟩) (by simp)
    (q := SixtyQOfTwo r) (fun a _ => SixtyQOfTwo_pos (by linarith) a) h60
  rwa [coeffSum_SixtyQOfTwo_of_nine_le hr] at hle

/-- The rational symmetric ratio `59 / scalarCenterSixty`. -/
noncomputable def witnessRSixty : ℝ := (147500000000000000000000000000000000000000000000000000000 / 4839312294599397536485517408438342866016311031243051547)

/-- Exact absolute-coefficient-sum value at `witnessRSixty`. -/
noncomputable def witnessValueSixty : ℝ := (5986390568633778994554862460704425801726376957374448617576088675085741628636279568639247488587758428705784091781617956241651511401969390081341987780254767648455355677 / 2878250348477027940906402550232338470058473406941212266792620067073284187370795851775074315373769051451720442173382043758348488598030609918658012219745232351544644323)

lemma witnessRSixty_eq_59_div_scalarCenterSixty :
    witnessRSixty = 59 / scalarCenterSixty := by
  norm_num [witnessRSixty, scalarCenterSixty]

lemma witnessRSixty_nine_le : 9 ≤ witnessRSixty := by
  norm_num [witnessRSixty]

lemma symValueSixty_witnessRSixty :
    symValueSixty witnessRSixty = witnessValueSixty := by
  norm_num [symValueSixty, symDenSixty, witnessRSixty,
    witnessValueSixty]

lemma coeffSum_witnessRSixty :
    (∑ a : Fin 60, |menuCoeff (Finset.univ : Finset (Fin 60)) 2
      (SixtyQOfTwo witnessRSixty) a|) = witnessValueSixty := by
  rw [coeffSum_SixtyQOfTwo_of_nine_le witnessRSixty_nine_le]
  exact symValueSixty_witnessRSixty

theorem witnessValueSixty_le_sharpMenuConstant {K : ℕ} (hK : 60 ≤ K) :
    witnessValueSixty ≤ sharpMenuConstant K 2 := by
  have h := SixtyQOfTwo_le_sharpMenuConstant hK
    (r := witnessRSixty) witnessRSixty_nine_le
  rwa [symValueSixty_witnessRSixty] at h

/-- Near-optimal exact rational bracket for the sixty-entry sharp constant. -/
theorem sharpMenuConstant_sixty_two_bracket :
    witnessValueSixty ≤ sharpMenuConstant 60 2 ∧
      sharpMenuConstant 60 2 ≤ SixtyCap :=
  ⟨witnessValueSixty_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_sixty_two_le_sixtyCap⟩

lemma sixty_two_bracket_width_lt_1e50 :
    0 < SixtyCap - witnessValueSixty ∧
      SixtyCap - witnessValueSixty < 1 / 10 ^ 50 := by
  constructor <;> norm_num [SixtyCap, witnessValueSixty]

end SafeAgents.Rough.Cap4.SixtyTwoMergeM5
