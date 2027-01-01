import Trial.Rules.RoughCapFourK43TwoMerge

/-!
# Forty-four-entry exponent-two cap by merging negative coefficients

For at most forty-four entries there are at most forty-three negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `86 / (43 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁵⁰`.

The maximizing critical point satisfies
`X⁴ - 172X³ - 258X² - 172X + 1849 = 0`.  The rational center used below is a
60-decimal truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.FortyFourTwoMerge

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 44` -/

/-- Positive scalar cap for the forty-three-entry envelope. -/
noncomputable def FortyFourPosCap : ℝ := (751842425536566216867244956314168356588752235099425195989421 / 500000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for fortyfour entries at exponent two. -/
noncomputable def FortyFourCap : ℝ := (501842425536566216867244956314168356588752235099425195989421 / 250000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterFortyFour : ℝ := (211219596187499544595755722939474282094845446880201699383087 / 125000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearFortyFour : ℝ := (237044005114499100504025223825870216396630626805259589621922584095098665309301974974317785473052864947595850282278322627 / 31250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffFortyFour : ℝ := (92528484397826959574590282838259323513920636871554605886124510242726522506530613607429431725433041101918728097159628647 / 7812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantFortyFour : ℝ := (16184051955315616253057680462879644100569171146761534249293138650062167131830087279415218021623707513908303321696045641580515688191704029304855760432847728710408812714979362502237 / 488281250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 43` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_fortyfour_le_fortyThreePosCap {X : ℝ} (hX : 0 ≤ X) :
    86 / (43 + X ^ 2) - 1 / (1 + X) ≤ FortyFourPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 43 + X ^ 2 := by positivity
  have hden : 0 < (43 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 86 / (43 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 86 * X + 43) / ((43 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ FortyFourPosCap * X + scalarSquareLinearFortyFour := by
    have hmul : 0 ≤ FortyFourPosCap * X :=
      mul_nonneg (by norm_num [FortyFourPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearFortyFour := by
      norm_num [scalarSquareLinearFortyFour]
    linarith
  have hprod : 0 ≤ (FortyFourPosCap * X + scalarSquareLinearFortyFour) *
      (X - scalarCenterFortyFour) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffFortyFour * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffFortyFour]) hX
  have hconst : 0 ≤ scalarConstantFortyFour := by
    norm_num [scalarConstantFortyFour]
  have hid : FortyFourPosCap * ((43 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 86 * X + 43) =
      (FortyFourPosCap * X + scalarSquareLinearFortyFour) *
          (X - scalarCenterFortyFour) ^ 2 +
        scalarLinearCoeffFortyFour * X + scalarConstantFortyFour := by
    simp only [FortyFourPosCap, scalarSquareLinearFortyFour, scalarCenterFortyFour,
      scalarLinearCoeffFortyFour, scalarConstantFortyFour]
    ring_nf
  have hP : 0 ≤ FortyFourPosCap * ((43 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 86 * X + 43) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the forty-three-entry scalar envelope. -/
lemma normalized_fortyfour_le_fortyThreePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 43 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ FortyFourPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 43 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 86 / (43 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_fortyfour_le_fortyThreePosCap hX)

/-- FortyFour-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_fortyThreeCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 44) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ FortyFourCap := by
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
    (A := A) (t := t) 44 (by norm_num) ht hcard hp hpsum
    (c := FortyFourPosCap)
    (fun hX hXY => normalized_fortyfour_le_fortyThreePosCap_of_sq_sum_le hX hXY)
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
        2 * FortyFourPosCap - 1 := hbound
    _ = FortyFourCap := by norm_num [FortyFourPosCap, FortyFourCap]

/-- The forty-three-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_fortyfour_two_fortyThreeCap :
    MenuMeanBound (Fin 44) 44 2 FortyFourCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- The forty-three-entry cap uniformly over all action types. -/
lemma universalMenuBound_fortyfour_two_fortyThreeCap :
    UniversalMenuBound 44 2 FortyFourCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- Upper bound for the sharp forty-three-entry exponent-two constant. -/
lemma sharpMenuConstant_fortyfour_two_le_fortyThreeCap :
    sharpMenuConstant 44 2 ≤ FortyFourCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_fortyfour_two_fortyThreeCap


/-! ## A matching symmetric forty-three-entry witness -/

/-- Expansion of a finite sum over `Fin 44`. -/
lemma sum_univ_fortyfour {M : Type} [AddCommMonoid M] (f : Fin 44 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.FortyThreeTwoMerge.sum_univ_fortythree
      (fun i : Fin 43 => f i.castSucc)]
  rfl

/-- The symmetric forty-three-entry menu `(1, r, ..., r)`. -/
noncomputable def FortyFourQOfTwo (r : ℝ) : Fin 44 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma FortyFourQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < FortyFourQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [FortyFourQOfTwo, hr]

noncomputable def symDenFortyFour (r : ℝ) : ℝ := (r ^ 2 + 43) * (r + 43)
noncomputable def symZeroFortyFour (r : ℝ) : ℝ :=
  (r ^ 3 + 86 * r ^ 2 - 43 * r) / symDenFortyFour r
noncomputable def symOtherFortyFour (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 43) / symDenFortyFour r
noncomputable def symValueFortyFour (r : ℝ) : ℝ :=
  (r ^ 3 + 129 * r ^ 2 - 129 * r - 1849) / symDenFortyFour r

lemma symDenFortyFour_pos {r : ℝ} (hr : 0 < r) : 0 < symDenFortyFour r := by
  unfold symDenFortyFour
  positivity

set_option maxHeartbeats 8000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_FortyFourQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 44) :
    menuCoeff (Finset.univ : Finset (Fin 44)) 2 (FortyFourQOfTwo r) a =
      if a = 0 then symZeroFortyFour r else symOtherFortyFour r := by
  fin_cases a <;>
    norm_num [FortyFourQOfTwo, symZeroFortyFour, symOtherFortyFour,
      symDenFortyFour, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_fortyfour, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/43-negative sign regime, the absolute sum is
`symValueFortyFour`. -/
lemma coeffSum_FortyFourQOfTwo_of_eight_le {r : ℝ} (hr : 8 ≤ r) :
    (∑ a : Fin 44, |menuCoeff (Finset.univ : Finset (Fin 44)) 2
      (FortyFourQOfTwo r) a|) = symValueFortyFour r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenFortyFour_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 86 * r ^ 2 - 43 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 86 * r - 43) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 43 ≤ 0 := by
    have hnon : 0 ≤ (r - 8) * (r + 6) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroFortyFour r := div_nonneg hzeroNum hD.le
  have hother : symOtherFortyFour r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 44)) 2
      (FortyFourQOfTwo r) 0| = symZeroFortyFour r := by
    rw [menuCoeff_FortyFourQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 44)),
      |menuCoeff (Finset.univ : Finset (Fin 44)) 2 (FortyFourQOfTwo r) a| =
        -symOtherFortyFour r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_FortyFourQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 44, |menuCoeff (Finset.univ : Finset (Fin 44)) 2
      (FortyFourQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 44)) 2 (FortyFourQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 44)),
          |menuCoeff (Finset.univ : Finset (Fin 44)) 2 (FortyFourQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 44))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 44)).card : ℝ) = 43 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueFortyFour symZeroFortyFour symOtherFortyFour
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 44. -/
theorem FortyFourQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 44 ≤ K)
    {r : ℝ} (hr : 8 ≤ r) :
    symValueFortyFour r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h42 : MenuMeanBound (Fin 44) 44 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 44))) (by exact ⟨0, by simp⟩) (by simp)
    (q := FortyFourQOfTwo r) (fun a _ => FortyFourQOfTwo_pos (by linarith) a) h42
  rwa [coeffSum_FortyFourQOfTwo_of_eight_le hr] at hle

/-- The rational symmetric ratio `43 / scalarCenterFortyFour`. -/
noncomputable def witnessRFortyFour : ℝ := (5375000000000000000000000000000000000000000000000000000000000 / 211219596187499544595755722939474282094845446880201699383087)

/-- Exact absolute-coefficient-sum value at `witnessRFortyFour`. -/
noncomputable def witnessValueFortyFour : ℝ := (483570437924311042137191693125257440544417106975490615073722465327519385289136302141150339226809695475651554142269201656311179838796971484920446301616337481770772804471565280560497 / 240897547376191390925263038911693900145246282928774266491386141333207752287278492251913619071261140939228881438635385951438820161203028515079553698383662518229227195528434719439503)

lemma witnessRFortyFour_eq_41_div_scalarCenterFortyFour :
    witnessRFortyFour = 43 / scalarCenterFortyFour := by
  norm_num [witnessRFortyFour, scalarCenterFortyFour]

lemma witnessRFortyFour_eight_le : 8 ≤ witnessRFortyFour := by
  norm_num [witnessRFortyFour]

lemma symValueFortyFour_witnessRFortyFour :
    symValueFortyFour witnessRFortyFour = witnessValueFortyFour := by
  norm_num [symValueFortyFour, symDenFortyFour, witnessRFortyFour,
    witnessValueFortyFour]

lemma coeffSum_witnessRFortyFour :
    (∑ a : Fin 44, |menuCoeff (Finset.univ : Finset (Fin 44)) 2
      (FortyFourQOfTwo witnessRFortyFour) a|) = witnessValueFortyFour := by
  rw [coeffSum_FortyFourQOfTwo_of_eight_le witnessRFortyFour_eight_le]
  exact symValueFortyFour_witnessRFortyFour

theorem witnessValueFortyFour_le_sharpMenuConstant {K : ℕ} (hK : 44 ≤ K) :
    witnessValueFortyFour ≤ sharpMenuConstant K 2 := by
  have h := FortyFourQOfTwo_le_sharpMenuConstant hK
    (r := witnessRFortyFour) witnessRFortyFour_eight_le
  rwa [symValueFortyFour_witnessRFortyFour] at h

/-- Near-optimal exact rational bracket for the forty-three-entry sharp constant. -/
theorem sharpMenuConstant_fortyfour_two_bracket :
    witnessValueFortyFour ≤ sharpMenuConstant 44 2 ∧
      sharpMenuConstant 44 2 ≤ FortyFourCap :=
  ⟨witnessValueFortyFour_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_fortyfour_two_le_fortyThreeCap⟩

lemma fortyfour_two_bracket_width_lt_1e50 :
    0 < FortyFourCap - witnessValueFortyFour ∧
      FortyFourCap - witnessValueFortyFour < 1 / 10 ^ 50 := by
  constructor <;> norm_num [FortyFourCap, witnessValueFortyFour]

end SafeAgents.Rough.Cap4.FortyFourTwoMerge
