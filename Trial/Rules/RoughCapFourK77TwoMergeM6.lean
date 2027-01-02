import Trial.Rules.RoughCapFourK76TwoMergeM6

/-!
# Seventy-seven-entry exponent-two cap by merging negative coefficients

For at most seventy-seven entries there are at most seventy-six negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `152 / (76 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a bracket of width below `10⁻⁶⁰`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The maximizing critical point is the positive root
near `2.15` of `X⁴ - 304X³ - 456X² - 304X + 5776 = 0`;
`scalarCenterSeventySeven` is its sixty-two-decimal approximation rounded
upward, and the cap is rounded upward.
-/

namespace SafeAgents.Rough.Cap4.SeventySevenTwoMergeM6

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 77` -/

/-- Positive scalar cap for the seventy-seven-entry envelope. -/
noncomputable def SeventySevenPosCap : ℝ := (156786971794765204778067938660760010145837405630305457169150041 / 100000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for seventy-seven entries at exponent two. -/
noncomputable def SeventySevenCap : ℝ := (106786971794765204778067938660760010145837405630305457169150041 / 50000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterSeventySeven : ℝ := (53806783527338200499612519638153759176753401628455482197676307 / 25000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearSeventySeven : ℝ := (11646039798702376537204900503152861272383814925417343989736180942691206022871911693931616390596020685967775602119016433778587 / 1250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffSeventySeven : ℝ := (49541030129291335084497554431848472104595066461971527266190568076366770770666353726372395339397158488536655552396785401514627 / 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantSeventySeven : ℝ := (167884933247158120178088284665947203993464099912114084791536338317192845524914530846283670540714587477209624248975448049506944837204373753322966286766909708373399338431007273954109385837 / 781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 76` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_seventySeven_le_seventySevenPosCap {X : ℝ} (hX : 0 ≤ X) :
    152 / (76 + X ^ 2) - 1 / (1 + X) ≤ SeventySevenPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 76 + X ^ 2 := by positivity
  have hden : 0 < (76 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 152 / (76 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 152 * X + 76) / ((76 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ SeventySevenPosCap * X + scalarSquareLinearSeventySeven := by
    have hmul : 0 ≤ SeventySevenPosCap * X :=
      mul_nonneg (by norm_num [SeventySevenPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearSeventySeven := by
      norm_num [scalarSquareLinearSeventySeven]
    linarith
  have hprod : 0 ≤ (SeventySevenPosCap * X + scalarSquareLinearSeventySeven) *
      (X - scalarCenterSeventySeven) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffSeventySeven * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffSeventySeven]) hX
  have hconst : 0 ≤ scalarConstantSeventySeven := by
    norm_num [scalarConstantSeventySeven]
  have hid : SeventySevenPosCap * ((76 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 152 * X + 76) =
      (SeventySevenPosCap * X + scalarSquareLinearSeventySeven) *
          (X - scalarCenterSeventySeven) ^ 2 +
        scalarLinearCoeffSeventySeven * X + scalarConstantSeventySeven := by
    simp only [SeventySevenPosCap, scalarSquareLinearSeventySeven, scalarCenterSeventySeven,
      scalarLinearCoeffSeventySeven, scalarConstantSeventySeven]
    ring_nf
  have hP : 0 ≤ SeventySevenPosCap * ((76 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 152 * X + 76) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the seventy-seven-entry scalar envelope. -/
lemma normalized_seventySeven_le_seventySevenPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 76 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ SeventySevenPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 76 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 152 / (76 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_seventySeven_le_seventySevenPosCap hX)

/-- Seventy-seven-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_seventySevenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 77) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ SeventySevenCap := by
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
    (A := A) (t := t) 77 (by norm_num) ht hcard hp hpsum
    (c := SeventySevenPosCap)
    (fun hX hXY => normalized_seventySeven_le_seventySevenPosCap_of_sq_sum_le hX hXY)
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
        2 * SeventySevenPosCap - 1 := hbound
    _ = SeventySevenCap := by norm_num [SeventySevenPosCap, SeventySevenCap]

/-- The seventy-seven-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_seventySeven_two_seventySevenCap :
    MenuMeanBound (Fin 77) 77 2 SeventySevenCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_seventySevenCap ht hcard hq

/-- The seventy-seven-entry cap uniformly over all action types. -/
lemma universalMenuBound_seventySeven_two_seventySevenCap :
    UniversalMenuBound 77 2 SeventySevenCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_seventySevenCap ht hcard hq

/-- Upper bound for the sharp seventy-seven-entry exponent-two constant. -/
lemma sharpMenuConstant_seventySeven_two_le_seventySevenCap :
    sharpMenuConstant 77 2 ≤ SeventySevenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_seventySeven_two_seventySevenCap


/-! ## A matching symmetric seventy-seven-entry witness -/

/-- The symmetric seventy-seven-entry menu `(1, r, ..., r)`. -/
noncomputable def SeventySevenQOfTwo (r : ℝ) : Fin 77 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma SeventySevenQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < SeventySevenQOfTwo r i := by
  intro i
  by_cases h : i = 0
  · simp [SeventySevenQOfTwo, h]
  · simp [SeventySevenQOfTwo, h, hr]

lemma sum_univ_seventySeven_rpow_neg_two (r : ℝ) :
    (∑ b : Fin 77, (SeventySevenQOfTwo r b) ^ (-2 : ℝ)) =
      1 + 76 * r ^ (-2 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [SeventySevenQOfTwo, Finset.sum_const, nsmul_eq_mul]

lemma sum_univ_seventySeven_rpow_neg_one (r : ℝ) :
    (∑ b : Fin 77, (SeventySevenQOfTwo r b) ^ (-1 : ℝ)) =
      1 + 76 * r ^ (-1 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [SeventySevenQOfTwo, Finset.sum_const, nsmul_eq_mul]

noncomputable def symDenSeventySeven (r : ℝ) : ℝ := (r ^ 2 + 76) * (r + 76)
noncomputable def symZeroSeventySeven (r : ℝ) : ℝ :=
  (r ^ 3 + 152 * r ^ 2 - 76 * r) / symDenSeventySeven r
noncomputable def symOtherSeventySeven (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 76) / symDenSeventySeven r
noncomputable def symValueSeventySeven (r : ℝ) : ℝ :=
  (r ^ 3 + 228 * r ^ 2 - 228 * r - 5776) / symDenSeventySeven r

lemma symDenSeventySeven_pos {r : ℝ} (hr : 0 < r) : 0 < symDenSeventySeven r := by
  unfold symDenSeventySeven
  positivity

lemma menuCoeff_SeventySevenQOfTwo_zero {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 77)) 2 (SeventySevenQOfTwo r) 0 =
      symZeroSeventySeven r := by
  unfold menuCoeff menuDenWeight menuNumWeight symZeroSeventySeven symDenSeventySeven
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_seventySeven_rpow_neg_two, sum_univ_seventySeven_rpow_neg_one]
  simp [SeventySevenQOfTwo]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

lemma menuCoeff_SeventySevenQOfTwo_succ {r : ℝ} (hr : 0 < r) (j : Fin 76) :
    menuCoeff (Finset.univ : Finset (Fin 77)) 2 (SeventySevenQOfTwo r) j.succ =
      symOtherSeventySeven r := by
  unfold menuCoeff menuDenWeight menuNumWeight symOtherSeventySeven symDenSeventySeven
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_seventySeven_rpow_neg_two, sum_univ_seventySeven_rpow_neg_one]
  simp [SeventySevenQOfTwo, Fin.succ_ne_zero]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

/-- In the one-positive/seventy-six-negative sign regime, the absolute sum is
`symValueSeventySeven`. -/
lemma coeffSum_SeventySevenQOfTwo_of_ten_le {r : ℝ} (hr : 10 ≤ r) :
    (∑ a : Fin 77, |menuCoeff (Finset.univ : Finset (Fin 77)) 2
      (SeventySevenQOfTwo r) a|) = symValueSeventySeven r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenSeventySeven_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 152 * r ^ 2 - 76 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 152 * r - 76) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 76 ≤ 0 := by
    have hnon : 0 ≤ (r - 10) * (r + 8) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroSeventySeven r := div_nonneg hzeroNum hD.le
  have hother : symOtherSeventySeven r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  rw [Fin.sum_univ_succ]
  have h0 : |menuCoeff (Finset.univ : Finset (Fin 77)) 2
      (SeventySevenQOfTwo r) 0| = symZeroSeventySeven r := by
    rw [menuCoeff_SeventySevenQOfTwo_zero hr0]
    exact abs_of_nonneg hzero
  have hsucc : ∀ j : Fin 76,
      |menuCoeff (Finset.univ : Finset (Fin 77)) 2 (SeventySevenQOfTwo r) j.succ| =
        -symOtherSeventySeven r := by
    intro j
    rw [menuCoeff_SeventySevenQOfTwo_succ hr0 j]
    exact abs_of_nonpos hother
  rw [h0, Finset.sum_congr rfl (fun j _ => hsucc j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold symValueSeventySeven symZeroSeventySeven symOtherSeventySeven
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 77. -/
theorem SeventySevenQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 77 ≤ K)
    {r : ℝ} (hr : 10 ≤ r) :
    symValueSeventySeven r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h77 : MenuMeanBound (Fin 77) 77 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 77))) (by exact ⟨0, by simp⟩) (by simp)
    (q := SeventySevenQOfTwo r) (fun a _ => SeventySevenQOfTwo_pos (by linarith) a) h77
  rwa [coeffSum_SeventySevenQOfTwo_of_ten_le hr] at hle

/-- The rational symmetric ratio `76 / scalarCenterSeventySeven`. -/
noncomputable def witnessRSeventySeven : ℝ := (1900000000000000000000000000000000000000000000000000000000000000 / 53806783527338200499612519638153759176753401628455482197676307)

/-- Exact absolute-coefficient-sum value at `witnessRSeventySeven`. -/
noncomputable def witnessValueSeventySeven : ℝ := (8482049123162915917343174612919167515130820033199926362957370618045157941575495048483451519286755531086362403979477306647151331917021548201615527017447892260979917744205968686578779093557 / 3971481249353450501489610990196232251561044425903709329637651879718113794722046400605839087683204357760934814500229175894936218082978451798384472982552107739020082255794031313421220906443)

lemma witnessRSeventySeven_eq_76_div_scalarCenterSeventySeven :
    witnessRSeventySeven = 76 / scalarCenterSeventySeven := by
  norm_num [witnessRSeventySeven, scalarCenterSeventySeven]

lemma witnessRSeventySeven_ten_le : 10 ≤ witnessRSeventySeven := by
  norm_num [witnessRSeventySeven]

lemma symValueSeventySeven_witnessRSeventySeven :
    symValueSeventySeven witnessRSeventySeven = witnessValueSeventySeven := by
  norm_num [symValueSeventySeven, symDenSeventySeven, witnessRSeventySeven,
    witnessValueSeventySeven]

lemma coeffSum_witnessRSeventySeven :
    (∑ a : Fin 77, |menuCoeff (Finset.univ : Finset (Fin 77)) 2
      (SeventySevenQOfTwo witnessRSeventySeven) a|) = witnessValueSeventySeven := by
  rw [coeffSum_SeventySevenQOfTwo_of_ten_le witnessRSeventySeven_ten_le]
  exact symValueSeventySeven_witnessRSeventySeven

theorem witnessValueSeventySeven_le_sharpMenuConstant {K : ℕ} (hK : 77 ≤ K) :
    witnessValueSeventySeven ≤ sharpMenuConstant K 2 := by
  have h := SeventySevenQOfTwo_le_sharpMenuConstant hK
    (r := witnessRSeventySeven) witnessRSeventySeven_ten_le
  rwa [symValueSeventySeven_witnessRSeventySeven] at h

/-- Rational bracket for the seventy-seven-entry sharp constant. -/
theorem sharpMenuConstant_seventySeven_two_bracket :
    witnessValueSeventySeven ≤ sharpMenuConstant 77 2 ∧
      sharpMenuConstant 77 2 ≤ SeventySevenCap :=
  ⟨witnessValueSeventySeven_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_seventySeven_two_le_seventySevenCap⟩

lemma seventySeven_two_bracket_width_lt_1e60 :
    0 < SeventySevenCap - witnessValueSeventySeven ∧
      SeventySevenCap - witnessValueSeventySeven < 1 / 10 ^ 60 := by
  constructor <;> norm_num [SeventySevenCap, witnessValueSeventySeven]

lemma seventySeven_two_bracket_width_lt_1e59 :
    0 < SeventySevenCap - witnessValueSeventySeven ∧
      SeventySevenCap - witnessValueSeventySeven < 1 / 10 ^ 59 := by
  rcases seventySeven_two_bracket_width_lt_1e60 with ⟨hpos, hlt⟩
  refine ⟨hpos, ?_⟩
  have hle : (1 : ℝ) / 10 ^ 60 ≤ 1 / 10 ^ 59 := by norm_num
  linarith

lemma seventySeven_two_bracket_width_lt_1e50 :
    0 < SeventySevenCap - witnessValueSeventySeven ∧
      SeventySevenCap - witnessValueSeventySeven < 1 / 10 ^ 50 := by
  rcases seventySeven_two_bracket_width_lt_1e59 with ⟨hpos, hlt⟩
  refine ⟨hpos, ?_⟩
  have hle : (1 : ℝ) / 10 ^ 59 ≤ 1 / 10 ^ 50 := by norm_num
  linarith

end SafeAgents.Rough.Cap4.SeventySevenTwoMergeM6
