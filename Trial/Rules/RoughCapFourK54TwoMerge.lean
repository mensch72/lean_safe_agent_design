import Trial.Rules.RoughCapFourK53TwoMerge

/-!
# Fifty-four-entry exponent-two cap by merging negative coefficients

For at most fifty-four entries there are at most fifty-three negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `106 / (53 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁵⁰`.

The maximizing critical point satisfies
`X⁴ - 212X³ - 318X² - 212X + 2809 = 0`.  The rational center used below is a
75-decimal truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.FiftyFourTwoMerge

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 54` -/

/-- Positive scalar cap for the forty-three-entry envelope. -/
noncomputable def FiftyFourPosCap : ℝ := (1527805981634208171453659675347059964025048160959505445244643549552306589879 / 1000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for fiftyfour entries at exponent two. -/
noncomputable def FiftyFourCap : ℝ := (1027805981634208171453659675347059964025048160959505445244643549552306589879 / 500000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterFiftyFour : ℝ := (369878726231730823782412582367286122684666312195924611987818943033388995737 / 200000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearFiftyFour : ℝ := (817883528579500872325227744260539136833207867022038692516856157512237357657822001416539023593102398085636191635251133694208921293294790884986938345823 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffFiftyFour : ℝ := (1195269889822445021406684260899058219153971934066078228406396694295536070409478700108743205191821401912510923697313112976125164919539000455097936269653 / 40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantFiftyFour : ℝ := (196629853821053484178690885936506568865526891249460835794533919385622342750197568363014237732163933905427322697510058211750245092818703484390106136750608216350537733935530132976396100750672949540390956148834836398686100176913 / 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 53` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_fiftyfour_le_fortyThreePosCap {X : ℝ} (hX : 0 ≤ X) :
    106 / (53 + X ^ 2) - 1 / (1 + X) ≤ FiftyFourPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 53 + X ^ 2 := by positivity
  have hden : 0 < (53 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 106 / (53 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 106 * X + 53) / ((53 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ FiftyFourPosCap * X + scalarSquareLinearFiftyFour := by
    have hmul : 0 ≤ FiftyFourPosCap * X :=
      mul_nonneg (by norm_num [FiftyFourPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearFiftyFour := by
      norm_num [scalarSquareLinearFiftyFour]
    linarith
  have hprod : 0 ≤ (FiftyFourPosCap * X + scalarSquareLinearFiftyFour) *
      (X - scalarCenterFiftyFour) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffFiftyFour * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffFiftyFour]) hX
  have hconst : 0 ≤ scalarConstantFiftyFour := by
    norm_num [scalarConstantFiftyFour]
  have hid : FiftyFourPosCap * ((53 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 106 * X + 53) =
      (FiftyFourPosCap * X + scalarSquareLinearFiftyFour) *
          (X - scalarCenterFiftyFour) ^ 2 +
        scalarLinearCoeffFiftyFour * X + scalarConstantFiftyFour := by
    simp only [FiftyFourPosCap, scalarSquareLinearFiftyFour, scalarCenterFiftyFour,
      scalarLinearCoeffFiftyFour, scalarConstantFiftyFour]
    ring_nf
  have hP : 0 ≤ FiftyFourPosCap * ((53 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 106 * X + 53) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the forty-three-entry scalar envelope. -/
lemma normalized_fiftyfour_le_fortyThreePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 53 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ FiftyFourPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 53 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 106 / (53 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_fiftyfour_le_fortyThreePosCap hX)

/-- FiftyFour-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_fortyThreeCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 54) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ FiftyFourCap := by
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
    (A := A) (t := t) 54 (by norm_num) ht hcard hp hpsum
    (c := FiftyFourPosCap)
    (fun hX hXY => normalized_fiftyfour_le_fortyThreePosCap_of_sq_sum_le hX hXY)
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
        2 * FiftyFourPosCap - 1 := hbound
    _ = FiftyFourCap := by norm_num [FiftyFourPosCap, FiftyFourCap]

/-- The forty-three-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_fiftyfour_two_fortyThreeCap :
    MenuMeanBound (Fin 54) 54 2 FiftyFourCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- The forty-three-entry cap uniformly over all action types. -/
lemma universalMenuBound_fiftyfour_two_fortyThreeCap :
    UniversalMenuBound 54 2 FiftyFourCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- Upper bound for the sharp forty-three-entry exponent-two constant. -/
lemma sharpMenuConstant_fiftyfour_two_le_fortyThreeCap :
    sharpMenuConstant 54 2 ≤ FiftyFourCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_fiftyfour_two_fortyThreeCap


/-! ## A matching symmetric forty-three-entry witness -/

/-- Expansion of a finite sum over `Fin 54`. -/
lemma sum_univ_fiftyfour {M : Type} [AddCommMonoid M] (f : Fin 54 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.FiftyThreeTwoMerge.sum_univ_fiftythree
      (fun i : Fin 53 => f i.castSucc)]
  rfl

/-- The symmetric forty-three-entry menu `(1, r, ..., r)`. -/
noncomputable def FiftyFourQOfTwo (r : ℝ) : Fin 54 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma FiftyFourQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < FiftyFourQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [FiftyFourQOfTwo, hr]

noncomputable def symDenFiftyFour (r : ℝ) : ℝ := (r ^ 2 + 53) * (r + 53)
noncomputable def symZeroFiftyFour (r : ℝ) : ℝ :=
  (r ^ 3 + 106 * r ^ 2 - 53 * r) / symDenFiftyFour r
noncomputable def symOtherFiftyFour (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 53) / symDenFiftyFour r
noncomputable def symValueFiftyFour (r : ℝ) : ℝ :=
  (r ^ 3 + 159 * r ^ 2 - 159 * r - 2809) / symDenFiftyFour r

lemma symDenFiftyFour_pos {r : ℝ} (hr : 0 < r) : 0 < symDenFiftyFour r := by
  unfold symDenFiftyFour
  positivity

set_option maxHeartbeats 8000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_FiftyFourQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 54) :
    menuCoeff (Finset.univ : Finset (Fin 54)) 2 (FiftyFourQOfTwo r) a =
      if a = 0 then symZeroFiftyFour r else symOtherFiftyFour r := by
  fin_cases a <;>
    norm_num [FiftyFourQOfTwo, symZeroFiftyFour, symOtherFiftyFour,
      symDenFiftyFour, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_fiftyfour, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/53-negative sign regime, the absolute sum is
`symValueFiftyFour`. -/
lemma coeffSum_FiftyFourQOfTwo_of_nine_le {r : ℝ} (hr : 9 ≤ r) :
    (∑ a : Fin 54, |menuCoeff (Finset.univ : Finset (Fin 54)) 2
      (FiftyFourQOfTwo r) a|) = symValueFiftyFour r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenFiftyFour_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 106 * r ^ 2 - 53 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 106 * r - 53) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 53 ≤ 0 := by
    have hnon : 0 ≤ (r - 8) * (r + 6) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroFiftyFour r := div_nonneg hzeroNum hD.le
  have hother : symOtherFiftyFour r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 54)) 2
      (FiftyFourQOfTwo r) 0| = symZeroFiftyFour r := by
    rw [menuCoeff_FiftyFourQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 54)),
      |menuCoeff (Finset.univ : Finset (Fin 54)) 2 (FiftyFourQOfTwo r) a| =
        -symOtherFiftyFour r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_FiftyFourQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 54, |menuCoeff (Finset.univ : Finset (Fin 54)) 2
      (FiftyFourQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 54)) 2 (FiftyFourQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 54)),
          |menuCoeff (Finset.univ : Finset (Fin 54)) 2 (FiftyFourQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 54))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 54)).card : ℝ) = 53 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueFiftyFour symZeroFiftyFour symOtherFiftyFour
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 54. -/
theorem FiftyFourQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 54 ≤ K)
    {r : ℝ} (hr : 9 ≤ r) :
    symValueFiftyFour r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h42 : MenuMeanBound (Fin 54) 54 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 54))) (by exact ⟨0, by simp⟩) (by simp)
    (q := FiftyFourQOfTwo r) (fun a _ => FiftyFourQOfTwo_pos (by linarith) a) h42
  rwa [coeffSum_FiftyFourQOfTwo_of_nine_le hr] at hle

/-- The rational symmetric ratio `53 / scalarCenterFiftyFour`. -/
noncomputable def witnessRFiftyFour : ℝ := (10600000000000000000000000000000000000000000000000000000000000000000000000000 / 369878726231730823782412582367286122684666312195924611987818943033388995737)

/-- Exact absolute-coefficient-sum value at `witnessRFiftyFour`. -/
noncomputable def witnessValueFiftyFour : ℝ := (2643739326375802369068024762256952279522122721718647791602983562956666616747918134241336193771398191921867023988326803013952554502192679472529963646933289706240326346530835288075974384394335221730123622674858588816258249219447 / 1286108163221751944684898852603378335580091364663059960030070326093073035663967989150753660404786019968201374710251962543444813270357513720139874683799110293759673653469164711924025615605664778269876377325141411183741750780553)

lemma witnessRFiftyFour_eq_41_div_scalarCenterFiftyFour :
    witnessRFiftyFour = 53 / scalarCenterFiftyFour := by
  norm_num [witnessRFiftyFour, scalarCenterFiftyFour]

lemma witnessRFiftyFour_nine_le : 9 ≤ witnessRFiftyFour := by
  norm_num [witnessRFiftyFour]

lemma symValueFiftyFour_witnessRFiftyFour :
    symValueFiftyFour witnessRFiftyFour = witnessValueFiftyFour := by
  norm_num [symValueFiftyFour, symDenFiftyFour, witnessRFiftyFour,
    witnessValueFiftyFour]

lemma coeffSum_witnessRFiftyFour :
    (∑ a : Fin 54, |menuCoeff (Finset.univ : Finset (Fin 54)) 2
      (FiftyFourQOfTwo witnessRFiftyFour) a|) = witnessValueFiftyFour := by
  rw [coeffSum_FiftyFourQOfTwo_of_nine_le witnessRFiftyFour_nine_le]
  exact symValueFiftyFour_witnessRFiftyFour

theorem witnessValueFiftyFour_le_sharpMenuConstant {K : ℕ} (hK : 54 ≤ K) :
    witnessValueFiftyFour ≤ sharpMenuConstant K 2 := by
  have h := FiftyFourQOfTwo_le_sharpMenuConstant hK
    (r := witnessRFiftyFour) witnessRFiftyFour_nine_le
  rwa [symValueFiftyFour_witnessRFiftyFour] at h

/-- Near-optimal exact rational bracket for the forty-three-entry sharp constant. -/
theorem sharpMenuConstant_fiftyfour_two_bracket :
    witnessValueFiftyFour ≤ sharpMenuConstant 54 2 ∧
      sharpMenuConstant 54 2 ≤ FiftyFourCap :=
  ⟨witnessValueFiftyFour_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_fiftyfour_two_le_fortyThreeCap⟩

lemma fiftyfour_two_bracket_width_lt_1e50 :
    0 < FiftyFourCap - witnessValueFiftyFour ∧
      FiftyFourCap - witnessValueFiftyFour < 1 / 10 ^ 54 := by
  constructor <;> norm_num [FiftyFourCap, witnessValueFiftyFour]

end SafeAgents.Rough.Cap4.FiftyFourTwoMerge
