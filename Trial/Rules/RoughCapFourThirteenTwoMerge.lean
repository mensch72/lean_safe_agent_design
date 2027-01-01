import Trial.Rules.RoughCapFourTwelveTwoMerge

/-!
# Thirteen-entry exponent-two cap by merging negative coefficients

For at most thirteen entries there are at most twelve negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `24 / (12 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻³⁰`.

The maximizing critical point satisfies
`X⁴ - 48X³ - 72X² - 48X + 144 = 0`.  The rational center used below is a
36-digit truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.ThirteenTwoMergeM10

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 13` -/

/-- Positive scalar cap for the thirteen-entry envelope. -/
noncomputable def ThirteenPosCap : ℝ := (336852003467804730110273140648347293038412400234173028906821 / 250000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for thirteen entries at exponent two. -/
noncomputable def ThirteenCap : ℝ := (211852003467804730110273140648347293038412400234173028906821 / 125000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterThirteen : ℝ := (927443694519398167205524123717985983 / 1000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearThirteen : ℝ := (605837268336344307239967952404632534818253424591719062777665794399841831534957187094734291090043 / 125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffThirteen : ℝ := (667362530320495718355896034989185273394587180752253849547158144994601807 / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantThirteen : ℝ := (1726294043307236855867381296057932862175897396268527544062139739708562861401691159084812301492975811456418008113136430568010302509573 / 125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 12` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_thirteen_le_thirteenPosCap {X : ℝ} (hX : 0 ≤ X) :
    24 / (12 + X ^ 2) - 1 / (1 + X) ≤ ThirteenPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 12 + X ^ 2 := by positivity
  have hden : 0 < (12 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 24 / (12 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 24 * X + 12) / ((12 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ ThirteenPosCap * X + scalarSquareLinearThirteen := by
    have hmul : 0 ≤ ThirteenPosCap * X :=
      mul_nonneg (by norm_num [ThirteenPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearThirteen := by
      norm_num [scalarSquareLinearThirteen]
    linarith
  have hprod : 0 ≤ (ThirteenPosCap * X + scalarSquareLinearThirteen) *
      (X - scalarCenterThirteen) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffThirteen * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffThirteen]) hX
  have hconst : 0 ≤ scalarConstantThirteen := by
    norm_num [scalarConstantThirteen]
  have hid : ThirteenPosCap * ((12 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 24 * X + 12) =
      (ThirteenPosCap * X + scalarSquareLinearThirteen) *
          (X - scalarCenterThirteen) ^ 2 +
        scalarLinearCoeffThirteen * X + scalarConstantThirteen := by
    simp only [ThirteenPosCap, scalarSquareLinearThirteen, scalarCenterThirteen,
      scalarLinearCoeffThirteen, scalarConstantThirteen]
    ring
  have hP : 0 ≤ ThirteenPosCap * ((12 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 24 * X + 12) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the thirteen-entry scalar envelope. -/
lemma normalized_thirteen_le_thirteenPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 12 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ ThirteenPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 12 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 24 / (12 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_thirteen_le_thirteenPosCap hX)

/-- Thirteen-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_thirteenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 13) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ ThirteenCap := by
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
    (A := A) (t := t) 13 (by norm_num) ht hcard hp hpsum
    (c := ThirteenPosCap)
    (fun hX hXY => normalized_thirteen_le_thirteenPosCap_of_sq_sum_le hX hXY)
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
        2 * ThirteenPosCap - 1 := hbound
    _ = ThirteenCap := by norm_num [ThirteenPosCap, ThirteenCap]

/-- The thirteen-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_thirteen_two_thirteenCap :
    MenuMeanBound (Fin 13) 13 2 ThirteenCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_thirteenCap ht hcard hq

/-- The thirteen-entry cap uniformly over all action types. -/
lemma universalMenuBound_thirteen_two_thirteenCap :
    UniversalMenuBound 13 2 ThirteenCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_thirteenCap ht hcard hq

/-- Upper bound for the sharp thirteen-entry exponent-two constant. -/
lemma sharpMenuConstant_thirteen_two_le_thirteenCap :
    sharpMenuConstant 13 2 ≤ ThirteenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_thirteen_two_thirteenCap

lemma ThirteenPosCap_eq_explicit :
    ThirteenPosCap = (336852003467804730110273140648347293038412400234173028906821 / 250000000000000000000000000000000000000000000000000000000000) := by rfl
lemma ThirteenCap_eq_explicit :
    ThirteenCap = (211852003467804730110273140648347293038412400234173028906821 / 125000000000000000000000000000000000000000000000000000000000) := by rfl

/-! ## A matching symmetric thirteen-entry witness -/

/-- Expansion of a finite sum over `Fin 13`. -/
lemma sum_univ_thirteen {M : Type} [AddCommMonoid M] (f : Fin 13 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.TwelveTwoMergeM5.sum_univ_twelve]
  rfl

/-- The symmetric thirteen-entry menu `(1, r, ..., r)`. -/
noncomputable def ThirteenQOfTwo (r : ℝ) : Fin 13 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma ThirteenQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < ThirteenQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [ThirteenQOfTwo, hr]

noncomputable def symDenThirteenTwo (r : ℝ) : ℝ := (r ^ 2 + 12) * (r + 12)
noncomputable def symZeroThirteenTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 24 * r ^ 2 - 12 * r) / symDenThirteenTwo r
noncomputable def symOtherThirteenTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 12) / symDenThirteenTwo r
noncomputable def symValueThirteenTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 36 * r ^ 2 - 36 * r - 144) / symDenThirteenTwo r

lemma symDenThirteenTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenThirteenTwo r := by
  unfold symDenThirteenTwo
  positivity

/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_ThirteenQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 13) :
    menuCoeff (Finset.univ : Finset (Fin 13)) 2 (ThirteenQOfTwo r) a =
      if a = 0 then symZeroThirteenTwo r else symOtherThirteenTwo r := by
  fin_cases a <;>
    norm_num [ThirteenQOfTwo, symZeroThirteenTwo, symOtherThirteenTwo,
      symDenThirteenTwo, menuCoeff, menuDenWeight, menuNumWeight, sum_univ_thirteen,
      Real.rpow_neg, Real.rpow_neg_one, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/12-negative sign regime, the absolute sum is
`symValueThirteenTwo`. -/
lemma coeffSum_ThirteenQOfTwo_of_five_le {r : ℝ} (hr : 5 ≤ r) :
    (∑ a : Fin 13, |menuCoeff (Finset.univ : Finset (Fin 13)) 2
      (ThirteenQOfTwo r) a|) = symValueThirteenTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenThirteenTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 24 * r ^ 2 - 12 * r := by
    rw [show r ^ 3 + 24 * r ^ 2 - 12 * r =
      r * (r ^ 2 + 24 * r - 12) by ring]
    exact mul_nonneg hr0.le (by nlinarith)
  have hotherNum : -r ^ 2 + 2 * r + 12 ≤ 0 := by
    have hnon : 0 ≤ (r - 5) * (r + 3) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hzero : 0 ≤ symZeroThirteenTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherThirteenTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0 : menuCoeff (Finset.univ : Finset (Fin 13)) 2 (ThirteenQOfTwo r) 0 =
      symZeroThirteenTwo r := by
    simpa using menuCoeff_ThirteenQOfTwo_apply hr0 0
  have h1 : menuCoeff (Finset.univ : Finset (Fin 13)) 2 (ThirteenQOfTwo r) 1 =
      symOtherThirteenTwo r := by
    simpa using menuCoeff_ThirteenQOfTwo_apply hr0 1
  have h2 : menuCoeff (Finset.univ : Finset (Fin 13)) 2 (ThirteenQOfTwo r) 2 =
      symOtherThirteenTwo r := by
    simpa using menuCoeff_ThirteenQOfTwo_apply hr0 2
  have h3 : menuCoeff (Finset.univ : Finset (Fin 13)) 2 (ThirteenQOfTwo r) 3 =
      symOtherThirteenTwo r := by
    simpa using menuCoeff_ThirteenQOfTwo_apply hr0 3
  have h4 : menuCoeff (Finset.univ : Finset (Fin 13)) 2 (ThirteenQOfTwo r) 4 =
      symOtherThirteenTwo r := by
    simpa using menuCoeff_ThirteenQOfTwo_apply hr0 4
  have h5 : menuCoeff (Finset.univ : Finset (Fin 13)) 2 (ThirteenQOfTwo r) 5 =
      symOtherThirteenTwo r := by
    simpa using menuCoeff_ThirteenQOfTwo_apply hr0 5
  have h6 : menuCoeff (Finset.univ : Finset (Fin 13)) 2 (ThirteenQOfTwo r) 6 =
      symOtherThirteenTwo r := by
    simpa using menuCoeff_ThirteenQOfTwo_apply hr0 6
  have h7 : menuCoeff (Finset.univ : Finset (Fin 13)) 2 (ThirteenQOfTwo r) 7 =
      symOtherThirteenTwo r := by
    simpa using menuCoeff_ThirteenQOfTwo_apply hr0 7
  have h8 : menuCoeff (Finset.univ : Finset (Fin 13)) 2 (ThirteenQOfTwo r) 8 =
      symOtherThirteenTwo r := by
    simpa using menuCoeff_ThirteenQOfTwo_apply hr0 8
  have h9 : menuCoeff (Finset.univ : Finset (Fin 13)) 2 (ThirteenQOfTwo r) 9 =
      symOtherThirteenTwo r := by
    simpa using menuCoeff_ThirteenQOfTwo_apply hr0 9
  have h10 : menuCoeff (Finset.univ : Finset (Fin 13)) 2 (ThirteenQOfTwo r) 10 =
      symOtherThirteenTwo r := by
    simpa using menuCoeff_ThirteenQOfTwo_apply hr0 10
  have h11 : menuCoeff (Finset.univ : Finset (Fin 13)) 2 (ThirteenQOfTwo r) 11 =
      symOtherThirteenTwo r := by
    simpa using menuCoeff_ThirteenQOfTwo_apply hr0 11
  have h12 : menuCoeff (Finset.univ : Finset (Fin 13)) 2 (ThirteenQOfTwo r) 12 =
      symOtherThirteenTwo r := by
    simpa using menuCoeff_ThirteenQOfTwo_apply hr0 12
  rw [sum_univ_thirteen, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  simp only [abs_of_nonneg hzero, abs_of_nonpos hother]
  unfold symValueThirteenTwo symZeroThirteenTwo symOtherThirteenTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 13. -/
theorem ThirteenQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 13 ≤ K)
    {r : ℝ} (hr : 5 ≤ r) :
    symValueThirteenTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h12 : MenuMeanBound (Fin 13) 13 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 13))) (by exact ⟨0, by simp⟩) (by simp)
    (q := ThirteenQOfTwo r) (fun a _ => ThirteenQOfTwo_pos (by linarith) a) h12
  rwa [coeffSum_ThirteenQOfTwo_of_five_le hr] at hle

/-- The rational symmetric ratio `12 / scalarCenterThirteen`. -/
noncomputable def witnessRThirteen : ℝ := (12000000000000000000000000000000000000 / 927443694519398167205524123717985983)

/-- Exact absolute-coefficient-sum value at `witnessRThirteen`. -/
noncomputable def witnessValueThirteen : ℝ := (42009775213915551595228353238209503260406624383829246783405546383812855389798242447108655432943458186502142913 / 24787218510007978938697571986032420995720317899303088555633974236618192032201757552891344567056541813497857087)

lemma witnessRThirteen_eq_12_div_scalarCenterThirteen :
    witnessRThirteen = 12 / scalarCenterThirteen := by
  norm_num [witnessRThirteen, scalarCenterThirteen]

lemma witnessRThirteen_five_le : 5 ≤ witnessRThirteen := by
  norm_num [witnessRThirteen]

lemma symValueThirteenTwo_witnessRThirteen :
    symValueThirteenTwo witnessRThirteen = witnessValueThirteen := by
  norm_num [symValueThirteenTwo, symDenThirteenTwo, witnessRThirteen,
    witnessValueThirteen]

lemma coeffSum_witnessRThirteen :
    (∑ a : Fin 13, |menuCoeff (Finset.univ : Finset (Fin 13)) 2
      (ThirteenQOfTwo witnessRThirteen) a|) = witnessValueThirteen := by
  rw [coeffSum_ThirteenQOfTwo_of_five_le witnessRThirteen_five_le]
  exact symValueThirteenTwo_witnessRThirteen

theorem witnessValueThirteen_le_sharpMenuConstant {K : ℕ} (hK : 13 ≤ K) :
    witnessValueThirteen ≤ sharpMenuConstant K 2 := by
  have h := ThirteenQOfTwo_le_sharpMenuConstant hK
    (r := witnessRThirteen) witnessRThirteen_five_le
  rwa [symValueThirteenTwo_witnessRThirteen] at h

/-- Near-optimal exact rational bracket for the thirteen-entry sharp constant. -/
theorem sharpMenuConstant_thirteen_two_bracket :
    witnessValueThirteen ≤ sharpMenuConstant 13 2 ∧
      sharpMenuConstant 13 2 ≤ ThirteenCap :=
  ⟨witnessValueThirteen_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_thirteen_two_le_thirteenCap⟩

lemma thirteen_two_bracket_width_lt :
    0 < ThirteenCap - witnessValueThirteen ∧
      ThirteenCap - witnessValueThirteen < 1 / 10 ^ 30 := by
  constructor <;> norm_num [ThirteenCap, witnessValueThirteen]

lemma thirteen_two_bracket_width_lt_1e20 :
    0 < ThirteenCap - witnessValueThirteen ∧
      ThirteenCap - witnessValueThirteen < 1 / 10 ^ 20 := by
  have h := thirteen_two_bracket_width_lt
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.ThirteenTwoMergeM10
