import Trial.Rules.RoughCapFourK39TwoMerge

/-!
# Forty-entry exponent-two cap by merging negative coefficients

For at most forty entries there are at most thirty-nine negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `78 / (39 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁵⁰`.

The maximizing critical point satisfies
`X⁴ - 156X³ - 234X² - 156X + 1521 = 0`.  The rational center used below is a
50-digit truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.FortyTwoMergeM1

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 40` -/

/-- Positive scalar cap for the forty-entry envelope. -/
noncomputable def FortyPosCap : ℝ := (59688863594044251801599278479189050113382325545911 / 40000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for forty entries at exponent two. -/
noncomputable def FortyCap : ℝ := (39688863594044251801599278479189050113382325545911 / 20000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterForty : ℝ := (80948679100732027014783126071166144933378653394277 / 50000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearForty : ℝ := (7323956254812760965959784249452101355125038973058328208213554000163926852758694240787942007148151347 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffForty : ℝ := (2289946875437568292402403608817956722810167883356380160481774235092814315245630803763366041778923357 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantForty : ℝ := (723801810241985734592172229559917099496872778810689323886115842877017974644944152441571911416604852423797011402591009897039212991270904132877771524037 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 39` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_forty_le_fortyPosCap {X : ℝ} (hX : 0 ≤ X) :
    78 / (39 + X ^ 2) - 1 / (1 + X) ≤ FortyPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 39 + X ^ 2 := by positivity
  have hden : 0 < (39 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 78 / (39 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 78 * X + 39) / ((39 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ FortyPosCap * X + scalarSquareLinearForty := by
    have hmul : 0 ≤ FortyPosCap * X :=
      mul_nonneg (by norm_num [FortyPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearForty := by
      norm_num [scalarSquareLinearForty]
    linarith
  have hprod : 0 ≤ (FortyPosCap * X + scalarSquareLinearForty) *
      (X - scalarCenterForty) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffForty * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffForty]) hX
  have hconst : 0 ≤ scalarConstantForty := by
    norm_num [scalarConstantForty]
  have hid : FortyPosCap * ((39 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 78 * X + 39) =
      (FortyPosCap * X + scalarSquareLinearForty) *
          (X - scalarCenterForty) ^ 2 +
        scalarLinearCoeffForty * X + scalarConstantForty := by
    simp only [FortyPosCap, scalarSquareLinearForty, scalarCenterForty,
      scalarLinearCoeffForty, scalarConstantForty]
    ring
  have hP : 0 ≤ FortyPosCap * ((39 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 78 * X + 39) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the forty-entry scalar envelope. -/
lemma normalized_forty_le_fortyPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 39 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ FortyPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 39 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 78 / (39 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_forty_le_fortyPosCap hX)

/-- Forty-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_fortyCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 40) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ FortyCap := by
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
    (A := A) (t := t) 40 (by norm_num) ht hcard hp hpsum
    (c := FortyPosCap)
    (fun hX hXY => normalized_forty_le_fortyPosCap_of_sq_sum_le hX hXY)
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
        2 * FortyPosCap - 1 := hbound
    _ = FortyCap := by norm_num [FortyPosCap, FortyCap]

/-- The forty-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_forty_two_fortyCap :
    MenuMeanBound (Fin 40) 40 2 FortyCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyCap ht hcard hq

/-- The forty-entry cap uniformly over all action types. -/
lemma universalMenuBound_forty_two_fortyCap :
    UniversalMenuBound 40 2 FortyCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyCap ht hcard hq

/-- Upper bound for the sharp forty-entry exponent-two constant. -/
lemma sharpMenuConstant_forty_two_le_fortyCap :
    sharpMenuConstant 40 2 ≤ FortyCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_forty_two_fortyCap


/-! ## A matching symmetric forty-entry witness -/

/-- Expansion of a finite sum over `Fin 40`. -/
lemma sum_univ_forty {M : Type} [AddCommMonoid M] (f : Fin 40 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.ThirtyNineTwoMergeM10.sum_univ_thirtynine
      (fun i : Fin 39 => f i.castSucc)]
  rfl

/-- The symmetric forty-entry menu `(1, r, ..., r)`. -/
noncomputable def FortyQOfTwo (r : ℝ) : Fin 40 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma FortyQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < FortyQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [FortyQOfTwo, hr]

noncomputable def symDenForty (r : ℝ) : ℝ := (r ^ 2 + 39) * (r + 39)
noncomputable def symZeroForty (r : ℝ) : ℝ :=
  (r ^ 3 + 78 * r ^ 2 - 39 * r) / symDenForty r
noncomputable def symOtherForty (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 39) / symDenForty r
noncomputable def symValueForty (r : ℝ) : ℝ :=
  (r ^ 3 + 117 * r ^ 2 - 117 * r - 1521) / symDenForty r

lemma symDenForty_pos {r : ℝ} (hr : 0 < r) : 0 < symDenForty r := by
  unfold symDenForty
  positivity

set_option maxHeartbeats 8000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_FortyQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 40) :
    menuCoeff (Finset.univ : Finset (Fin 40)) 2 (FortyQOfTwo r) a =
      if a = 0 then symZeroForty r else symOtherForty r := by
  fin_cases a <;>
    norm_num [FortyQOfTwo, symZeroForty, symOtherForty,
      symDenForty, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_forty, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/39-negative sign regime, the absolute sum is
`symValueForty`. -/
lemma coeffSum_FortyQOfTwo_of_eight_le {r : ℝ} (hr : 8 ≤ r) :
    (∑ a : Fin 40, |menuCoeff (Finset.univ : Finset (Fin 40)) 2
      (FortyQOfTwo r) a|) = symValueForty r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenForty_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 78 * r ^ 2 - 39 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 78 * r - 39) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 39 ≤ 0 := by
    have hnon : 0 ≤ (r - 8) * (r + 6) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroForty r := div_nonneg hzeroNum hD.le
  have hother : symOtherForty r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 40)) 2
      (FortyQOfTwo r) 0| = symZeroForty r := by
    rw [menuCoeff_FortyQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 40)),
      |menuCoeff (Finset.univ : Finset (Fin 40)) 2 (FortyQOfTwo r) a| =
        -symOtherForty r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_FortyQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 40, |menuCoeff (Finset.univ : Finset (Fin 40)) 2
      (FortyQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 40)) 2 (FortyQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 40)),
          |menuCoeff (Finset.univ : Finset (Fin 40)) 2 (FortyQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 40))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 40)).card : ℝ) = 39 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueForty symZeroForty symOtherForty
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 40. -/
theorem FortyQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 40 ≤ K)
    {r : ℝ} (hr : 8 ≤ r) :
    symValueForty r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h40 : MenuMeanBound (Fin 40) 40 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 40))) (by exact ⟨0, by simp⟩) (by simp)
    (q := FortyQOfTwo r) (fun a _ => FortyQOfTwo_pos (by linarith) a) h40
  rwa [coeffSum_FortyQOfTwo_of_eight_le hr] at hle

/-- The rational symmetric ratio `39 / scalarCenterForty`. -/
noncomputable def witnessRForty : ℝ := (1950000000000000000000000000000000000000000000000000 / 80948679100732027014783126071166144933378653394277)

/-- Exact absolute-coefficient-sum value at `witnessRForty`. -/
noncomputable def witnessValueForty : ℝ := (27039153849114754165387906596556224473007314549581008355498848332867864927603253790962306166863560958616434561553432165180511976604553059286242058068067 / 13625562135355407365395016939157600415703574786147302221494019519000884540500133996248705883814803768483565438446567834819488023395446940713757941931933)

lemma witnessRForty_eq_39_div_scalarCenterForty :
    witnessRForty = 39 / scalarCenterForty := by
  norm_num [witnessRForty, scalarCenterForty]

lemma witnessRForty_eight_le : 8 ≤ witnessRForty := by
  norm_num [witnessRForty]

lemma symValueForty_witnessRForty :
    symValueForty witnessRForty = witnessValueForty := by
  norm_num [symValueForty, symDenForty, witnessRForty,
    witnessValueForty]

lemma coeffSum_witnessRForty :
    (∑ a : Fin 40, |menuCoeff (Finset.univ : Finset (Fin 40)) 2
      (FortyQOfTwo witnessRForty) a|) = witnessValueForty := by
  rw [coeffSum_FortyQOfTwo_of_eight_le witnessRForty_eight_le]
  exact symValueForty_witnessRForty

theorem witnessValueForty_le_sharpMenuConstant {K : ℕ} (hK : 40 ≤ K) :
    witnessValueForty ≤ sharpMenuConstant K 2 := by
  have h := FortyQOfTwo_le_sharpMenuConstant hK
    (r := witnessRForty) witnessRForty_eight_le
  rwa [symValueForty_witnessRForty] at h

/-- Near-optimal exact rational bracket for the forty-entry sharp constant. -/
theorem sharpMenuConstant_forty_two_bracket :
    witnessValueForty ≤ sharpMenuConstant 40 2 ∧
      sharpMenuConstant 40 2 ≤ FortyCap :=
  ⟨witnessValueForty_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_forty_two_le_fortyCap⟩

lemma forty_two_bracket_width_lt_1e50 :
    0 < FortyCap - witnessValueForty ∧
      FortyCap - witnessValueForty < 1 / 10 ^ 50 := by
  constructor <;> norm_num [FortyCap, witnessValueForty]

lemma forty_two_bracket_width_lt_1e49 :
    0 < FortyCap - witnessValueForty ∧
      FortyCap - witnessValueForty < 1 / 10 ^ 49 := by
  constructor <;> norm_num [FortyCap, witnessValueForty]

lemma forty_two_bracket_width_lt_1e48 :
    0 < FortyCap - witnessValueForty ∧
      FortyCap - witnessValueForty < 1 / 10 ^ 48 := by
  have h := forty_two_bracket_width_lt_1e49
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma forty_two_bracket_width_lt_1e47 :
    0 < FortyCap - witnessValueForty ∧
      FortyCap - witnessValueForty < 1 / 10 ^ 47 := by
  have h := forty_two_bracket_width_lt_1e48
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma forty_two_bracket_width_lt_1e46 :
    0 < FortyCap - witnessValueForty ∧
      FortyCap - witnessValueForty < 1 / 10 ^ 46 := by
  have h := forty_two_bracket_width_lt_1e47
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma forty_two_bracket_width_lt_1e43 :
    0 < FortyCap - witnessValueForty ∧
      FortyCap - witnessValueForty < 1 / 10 ^ 43 := by
  have h := forty_two_bracket_width_lt_1e46
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma forty_two_bracket_width_lt_1e34 :
    0 < FortyCap - witnessValueForty ∧
      FortyCap - witnessValueForty < 1 / 10 ^ 34 := by
  have h := forty_two_bracket_width_lt_1e43
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma forty_two_bracket_width_lt_1e20 :
    0 < FortyCap - witnessValueForty ∧
      FortyCap - witnessValueForty < 1 / 10 ^ 20 := by
  have h := forty_two_bracket_width_lt_1e34
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.FortyTwoMergeM1
