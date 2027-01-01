import Trial.Rules.RoughCapFourK36TwoMerge

/-!
# Thirty-seven-entry exponent-two cap by merging negative coefficients

For at most thirty-seven entries there are at most thirty-six negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `72 / (36 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁴⁷`.

The maximizing critical point satisfies
`X⁴ - 144X³ - 216X² - 144X + 1296 = 0`.  The rational center used below is a
48-digit truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.ThirtySevenTwoMergeM2

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 37` -/

/-- Positive scalar cap for the thirty-seven-entry envelope. -/
noncomputable def ThirtySevenPosCap : ℝ := (29654729764663730885338687341883858187386188587 / 20000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for thirty-seven entries at exponent two. -/
noncomputable def ThirtySevenCap : ℝ := (19654729764663730885338687341883858187386188587 / 10000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterThirtySeven : ℝ := (1562661580234556844226354814678856872563473400949 / 1000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearThirtySeven : ℝ := (71167671757810039146632373965698567161156420427681950388573668766414559923585034079987578769063 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffThirtySeven : ℝ := (3486492540018500364886882756896403883486042827784804053586189326842959652851166578847867028122361 / 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantThirtySeven : ℝ := (1147164909312171432201790057301264781957941373195836161673953479510220452794674493975911091181722878157832748155835531771843725958193273871493137 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 36` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_thirtyseven_le_thirtySevenPosCap {X : ℝ} (hX : 0 ≤ X) :
    72 / (36 + X ^ 2) - 1 / (1 + X) ≤ ThirtySevenPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 36 + X ^ 2 := by positivity
  have hden : 0 < (36 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 72 / (36 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 72 * X + 36) / ((36 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ ThirtySevenPosCap * X + scalarSquareLinearThirtySeven := by
    have hmul : 0 ≤ ThirtySevenPosCap * X :=
      mul_nonneg (by norm_num [ThirtySevenPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearThirtySeven := by
      norm_num [scalarSquareLinearThirtySeven]
    linarith
  have hprod : 0 ≤ (ThirtySevenPosCap * X + scalarSquareLinearThirtySeven) *
      (X - scalarCenterThirtySeven) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffThirtySeven * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffThirtySeven]) hX
  have hconst : 0 ≤ scalarConstantThirtySeven := by
    norm_num [scalarConstantThirtySeven]
  have hid : ThirtySevenPosCap * ((36 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 72 * X + 36) =
      (ThirtySevenPosCap * X + scalarSquareLinearThirtySeven) *
          (X - scalarCenterThirtySeven) ^ 2 +
        scalarLinearCoeffThirtySeven * X + scalarConstantThirtySeven := by
    simp only [ThirtySevenPosCap, scalarSquareLinearThirtySeven, scalarCenterThirtySeven,
      scalarLinearCoeffThirtySeven, scalarConstantThirtySeven]
    ring
  have hP : 0 ≤ ThirtySevenPosCap * ((36 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 72 * X + 36) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the thirty-seven-entry scalar envelope. -/
lemma normalized_thirtyseven_le_thirtySevenPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 36 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ ThirtySevenPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 36 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 72 / (36 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_thirtyseven_le_thirtySevenPosCap hX)

/-- Thirty-seven-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_thirtySevenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 37) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ ThirtySevenCap := by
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
    (A := A) (t := t) 37 (by norm_num) ht hcard hp hpsum
    (c := ThirtySevenPosCap)
    (fun hX hXY => normalized_thirtyseven_le_thirtySevenPosCap_of_sq_sum_le hX hXY)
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
        2 * ThirtySevenPosCap - 1 := hbound
    _ = ThirtySevenCap := by norm_num [ThirtySevenPosCap, ThirtySevenCap]

/-- The thirty-seven-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_thirtyseven_two_thirtySevenCap :
    MenuMeanBound (Fin 37) 37 2 ThirtySevenCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_thirtySevenCap ht hcard hq

/-- The thirty-seven-entry cap uniformly over all action types. -/
lemma universalMenuBound_thirtyseven_two_thirtySevenCap :
    UniversalMenuBound 37 2 ThirtySevenCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_thirtySevenCap ht hcard hq

/-- Upper bound for the sharp thirty-seven-entry exponent-two constant. -/
lemma sharpMenuConstant_thirtyseven_two_le_thirtySevenCap :
    sharpMenuConstant 37 2 ≤ ThirtySevenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_thirtyseven_two_thirtySevenCap


/-! ## A matching symmetric thirty-seven-entry witness -/

/-- Expansion of a finite sum over `Fin 37`. -/
lemma sum_univ_thirtyseven {M : Type} [AddCommMonoid M] (f : Fin 37 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.ThirtySixTwoMergeM7.sum_univ_thirtysix (fun i : Fin 36 => f i.castSucc)]
  rfl

/-- The symmetric thirty-seven-entry menu `(1, r, ..., r)`. -/
noncomputable def ThirtySevenQOfTwo (r : ℝ) : Fin 37 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma ThirtySevenQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < ThirtySevenQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [ThirtySevenQOfTwo, hr]

noncomputable def symDenThirtySeven (r : ℝ) : ℝ := (r ^ 2 + 36) * (r + 36)
noncomputable def symZeroThirtySeven (r : ℝ) : ℝ :=
  (r ^ 3 + 72 * r ^ 2 - 36 * r) / symDenThirtySeven r
noncomputable def symOtherThirtySeven (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 36) / symDenThirtySeven r
noncomputable def symValueThirtySeven (r : ℝ) : ℝ :=
  (r ^ 3 + 108 * r ^ 2 - 108 * r - 1296) / symDenThirtySeven r

lemma symDenThirtySeven_pos {r : ℝ} (hr : 0 < r) : 0 < symDenThirtySeven r := by
  unfold symDenThirtySeven
  positivity

set_option maxHeartbeats 8000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_ThirtySevenQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 37) :
    menuCoeff (Finset.univ : Finset (Fin 37)) 2 (ThirtySevenQOfTwo r) a =
      if a = 0 then symZeroThirtySeven r else symOtherThirtySeven r := by
  fin_cases a <;>
    norm_num [ThirtySevenQOfTwo, symZeroThirtySeven, symOtherThirtySeven,
      symDenThirtySeven, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_thirtyseven, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/36-negative sign regime, the absolute sum is
`symValueThirtySeven`. -/
lemma coeffSum_ThirtySevenQOfTwo_of_eight_le {r : ℝ} (hr : 8 ≤ r) :
    (∑ a : Fin 37, |menuCoeff (Finset.univ : Finset (Fin 37)) 2
      (ThirtySevenQOfTwo r) a|) = symValueThirtySeven r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenThirtySeven_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 72 * r ^ 2 - 36 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 72 * r - 36) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 36 ≤ 0 := by
    have hnon : 0 ≤ (r - 8) * (r + 6) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroThirtySeven r := div_nonneg hzeroNum hD.le
  have hother : symOtherThirtySeven r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 37)) 2
      (ThirtySevenQOfTwo r) 0| = symZeroThirtySeven r := by
    rw [menuCoeff_ThirtySevenQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 37)),
      |menuCoeff (Finset.univ : Finset (Fin 37)) 2 (ThirtySevenQOfTwo r) a| =
        -symOtherThirtySeven r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_ThirtySevenQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 37, |menuCoeff (Finset.univ : Finset (Fin 37)) 2
      (ThirtySevenQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 37)) 2 (ThirtySevenQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 37)),
          |menuCoeff (Finset.univ : Finset (Fin 37)) 2 (ThirtySevenQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 37))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 37)).card : ℝ) = 36 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueThirtySeven symZeroThirtySeven symOtherThirtySeven
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 37. -/
theorem ThirtySevenQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 37 ≤ K)
    {r : ℝ} (hr : 8 ≤ r) :
    symValueThirtySeven r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h37 : MenuMeanBound (Fin 37) 37 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 37))) (by exact ⟨0, by simp⟩) (by simp)
    (q := ThirtySevenQOfTwo r) (fun a _ => ThirtySevenQOfTwo_pos (by linarith) a) h37
  rwa [coeffSum_ThirtySevenQOfTwo_of_eight_le hr] at hle

/-- The rational symmetric ratio `36 / scalarCenterThirtySeven`. -/
noncomputable def witnessRThirtySeven : ℝ := (36000000000000000000000000000000000000000000000000 / 1562661580234556844226354814678856872563473400949)

/-- Exact absolute-coefficient-sum value at `witnessRThirtySeven`. -/
noncomputable def witnessValueThirtySeven : ℝ := (193625836185313805777581031928353677651605303722512016055250831717359094619210764380983566588243029629694752557141803112226978005204366556605129651 / 98513608939780055115709749589668180349315698863602839267242391896500552176516471185750368383555768370305247442858196887773021994795633443394870349)

lemma witnessRThirtySeven_eq_36_div_scalarCenterThirtySeven :
    witnessRThirtySeven = 36 / scalarCenterThirtySeven := by
  norm_num [witnessRThirtySeven, scalarCenterThirtySeven]

lemma witnessRThirtySeven_eight_le : 8 ≤ witnessRThirtySeven := by
  norm_num [witnessRThirtySeven]

lemma symValueThirtySeven_witnessRThirtySeven :
    symValueThirtySeven witnessRThirtySeven = witnessValueThirtySeven := by
  norm_num [symValueThirtySeven, symDenThirtySeven, witnessRThirtySeven,
    witnessValueThirtySeven]

lemma coeffSum_witnessRThirtySeven :
    (∑ a : Fin 37, |menuCoeff (Finset.univ : Finset (Fin 37)) 2
      (ThirtySevenQOfTwo witnessRThirtySeven) a|) = witnessValueThirtySeven := by
  rw [coeffSum_ThirtySevenQOfTwo_of_eight_le witnessRThirtySeven_eight_le]
  exact symValueThirtySeven_witnessRThirtySeven

theorem witnessValueThirtySeven_le_sharpMenuConstant {K : ℕ} (hK : 37 ≤ K) :
    witnessValueThirtySeven ≤ sharpMenuConstant K 2 := by
  have h := ThirtySevenQOfTwo_le_sharpMenuConstant hK
    (r := witnessRThirtySeven) witnessRThirtySeven_eight_le
  rwa [symValueThirtySeven_witnessRThirtySeven] at h

/-- Near-optimal exact rational bracket for the thirty-seven-entry sharp constant. -/
theorem sharpMenuConstant_thirtyseven_two_bracket :
    witnessValueThirtySeven ≤ sharpMenuConstant 37 2 ∧
      sharpMenuConstant 37 2 ≤ ThirtySevenCap :=
  ⟨witnessValueThirtySeven_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_thirtyseven_two_le_thirtySevenCap⟩

lemma thirtyseven_two_bracket_width_lt_1e47 :
    0 < ThirtySevenCap - witnessValueThirtySeven ∧
      ThirtySevenCap - witnessValueThirtySeven < 1 / 10 ^ 47 := by
  constructor <;> norm_num [ThirtySevenCap, witnessValueThirtySeven]

lemma thirtyseven_two_bracket_width_lt_1e46 :
    0 < ThirtySevenCap - witnessValueThirtySeven ∧
      ThirtySevenCap - witnessValueThirtySeven < 1 / 10 ^ 46 := by
  have h := thirtyseven_two_bracket_width_lt_1e47
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma thirtyseven_two_bracket_width_lt_1e43 :
    0 < ThirtySevenCap - witnessValueThirtySeven ∧
      ThirtySevenCap - witnessValueThirtySeven < 1 / 10 ^ 43 := by
  have h := thirtyseven_two_bracket_width_lt_1e46
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma thirtyseven_two_bracket_width_lt_1e34 :
    0 < ThirtySevenCap - witnessValueThirtySeven ∧
      ThirtySevenCap - witnessValueThirtySeven < 1 / 10 ^ 34 := by
  have h := thirtyseven_two_bracket_width_lt_1e43
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma thirtyseven_two_bracket_width_lt_1e20 :
    0 < ThirtySevenCap - witnessValueThirtySeven ∧
      ThirtySevenCap - witnessValueThirtySeven < 1 / 10 ^ 20 := by
  have h := thirtyseven_two_bracket_width_lt_1e34
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.ThirtySevenTwoMergeM2
