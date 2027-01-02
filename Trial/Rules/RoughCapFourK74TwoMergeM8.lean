import Trial.Rules.RoughCapFourK73TwoMergeM1

/-!
# Seventy-four-entry exponent-two cap by merging negative coefficients

For at most seventy-four entries there are at most seventy-three negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `146 / (73 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a bracket of width below `10⁻⁵⁹`.

All constants are exact rational numbers; the certificate itself needs no
numerical approximation.  The maximizing critical point is a root of
`X⁴ - 292X³ - 438X² - 292X + 5329 = 0`; `scalarCenterSeventyFour` is a
truncation of its positive root near `2.12`, and the cap is rounded upward.
-/

namespace SafeAgents.Rough.Cap4.SeventyFourTwoMergeM8

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 74` -/

/-- Positive scalar cap for the seventy-four-entry envelope. -/
noncomputable def SeventyFourPosCap : ℝ := (97718430195752882316738309390057070294728338353797938350053 / 62500000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for seventy-four entries at exponent two. -/
noncomputable def SeventyFourCap : ℝ := (66468430195752882316738309390057070294728338353797938350053 / 31250000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterSeventyFour : ℝ := (211658945624541976218164470355096629155259777799482195063401 / 100000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearSeventyFour : ℝ := (28693901413106104175099163373465037114934039293490455987352197214425173526913353848692574472179110436725193895666710253 / 3125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffSeventyFour : ℝ := (34257218235449685172282227769484305641512229999018150546576459447990021908427267829606282318736534290302029831295251359 / 625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantSeventyFour : ℝ := (1773935957375247927825353144254371020605643570204381713057977871841278599211127673909758297448214053021136643321559261435487875415595829164471476021177936274622271365332254529347 / 31250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 73` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_seventyFour_le_seventyFourPosCap {X : ℝ} (hX : 0 ≤ X) :
    146 / (73 + X ^ 2) - 1 / (1 + X) ≤ SeventyFourPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 73 + X ^ 2 := by positivity
  have hden : 0 < (73 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 146 / (73 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 146 * X + 73) / ((73 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ SeventyFourPosCap * X + scalarSquareLinearSeventyFour := by
    have hmul : 0 ≤ SeventyFourPosCap * X :=
      mul_nonneg (by norm_num [SeventyFourPosCap]) hX
    have hq : 0 ≤ scalarSquareLinearSeventyFour := by
      norm_num [scalarSquareLinearSeventyFour]
    linarith
  have hprod : 0 ≤ (SeventyFourPosCap * X + scalarSquareLinearSeventyFour) *
      (X - scalarCenterSeventyFour) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffSeventyFour * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffSeventyFour]) hX
  have hconst : 0 ≤ scalarConstantSeventyFour := by
    norm_num [scalarConstantSeventyFour]
  have hid : SeventyFourPosCap * ((73 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 146 * X + 73) =
      (SeventyFourPosCap * X + scalarSquareLinearSeventyFour) *
          (X - scalarCenterSeventyFour) ^ 2 +
        scalarLinearCoeffSeventyFour * X + scalarConstantSeventyFour := by
    simp only [SeventyFourPosCap, scalarSquareLinearSeventyFour, scalarCenterSeventyFour,
      scalarLinearCoeffSeventyFour, scalarConstantSeventyFour]
    ring_nf
  have hP : 0 ≤ SeventyFourPosCap * ((73 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 146 * X + 73) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the seventy-four-entry scalar envelope. -/
lemma normalized_seventyFour_le_seventyFourPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 73 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ SeventyFourPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 73 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 146 / (73 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_seventyFour_le_seventyFourPosCap hX)

/-- Seventy-four-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_seventyFourCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 74) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ SeventyFourCap := by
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
    (A := A) (t := t) 74 (by norm_num) ht hcard hp hpsum
    (c := SeventyFourPosCap)
    (fun hX hXY => normalized_seventyFour_le_seventyFourPosCap_of_sq_sum_le hX hXY)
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
        2 * SeventyFourPosCap - 1 := hbound
    _ = SeventyFourCap := by norm_num [SeventyFourPosCap, SeventyFourCap]

/-- The seventy-four-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_seventyFour_two_seventyFourCap :
    MenuMeanBound (Fin 74) 74 2 SeventyFourCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_seventyFourCap ht hcard hq

/-- The seventy-four-entry cap uniformly over all action types. -/
lemma universalMenuBound_seventyFour_two_seventyFourCap :
    UniversalMenuBound 74 2 SeventyFourCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_seventyFourCap ht hcard hq

/-- Upper bound for the sharp seventy-four-entry exponent-two constant. -/
lemma sharpMenuConstant_seventyFour_two_le_seventyFourCap :
    sharpMenuConstant 74 2 ≤ SeventyFourCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_seventyFour_two_seventyFourCap


/-! ## A matching symmetric seventy-four-entry witness -/

/-- The symmetric seventy-four-entry menu `(1, r, ..., r)`. -/
noncomputable def SeventyFourQOfTwo (r : ℝ) : Fin 74 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma SeventyFourQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < SeventyFourQOfTwo r i := by
  intro i
  by_cases h : i = 0
  · simp [SeventyFourQOfTwo, h]
  · simp [SeventyFourQOfTwo, h, hr]

lemma sum_univ_seventyFour_rpow_neg_two (r : ℝ) :
    (∑ b : Fin 74, (SeventyFourQOfTwo r b) ^ (-2 : ℝ)) =
      1 + 73 * r ^ (-2 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [SeventyFourQOfTwo, Finset.sum_const, nsmul_eq_mul]

lemma sum_univ_seventyFour_rpow_neg_one (r : ℝ) :
    (∑ b : Fin 74, (SeventyFourQOfTwo r b) ^ (-1 : ℝ)) =
      1 + 73 * r ^ (-1 : ℝ) := by
  rw [Fin.sum_univ_succ]
  simp [SeventyFourQOfTwo, Finset.sum_const, nsmul_eq_mul]

noncomputable def symDenSeventyFour (r : ℝ) : ℝ := (r ^ 2 + 73) * (r + 73)
noncomputable def symZeroSeventyFour (r : ℝ) : ℝ :=
  (r ^ 3 + 146 * r ^ 2 - 73 * r) / symDenSeventyFour r
noncomputable def symOtherSeventyFour (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 73) / symDenSeventyFour r
noncomputable def symValueSeventyFour (r : ℝ) : ℝ :=
  (r ^ 3 + 219 * r ^ 2 - 219 * r - 5329) / symDenSeventyFour r

lemma symDenSeventyFour_pos {r : ℝ} (hr : 0 < r) : 0 < symDenSeventyFour r := by
  unfold symDenSeventyFour
  positivity

lemma menuCoeff_SeventyFourQOfTwo_zero {r : ℝ} (hr : 0 < r) :
    menuCoeff (Finset.univ : Finset (Fin 74)) 2 (SeventyFourQOfTwo r) 0 =
      symZeroSeventyFour r := by
  unfold menuCoeff menuDenWeight menuNumWeight symZeroSeventyFour symDenSeventyFour
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_seventyFour_rpow_neg_two, sum_univ_seventyFour_rpow_neg_one]
  simp [SeventyFourQOfTwo]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

lemma menuCoeff_SeventyFourQOfTwo_succ {r : ℝ} (hr : 0 < r) (j : Fin 73) :
    menuCoeff (Finset.univ : Finset (Fin 74)) 2 (SeventyFourQOfTwo r) j.succ =
      symOtherSeventyFour r := by
  unfold menuCoeff menuDenWeight menuNumWeight symOtherSeventyFour symDenSeventyFour
  have h12 : (1 - 2 : ℝ) = -1 := by norm_num
  have h21 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [h21, h12]
  rw [sum_univ_seventyFour_rpow_neg_two, sum_univ_seventyFour_rpow_neg_one]
  simp [SeventyFourQOfTwo, Fin.succ_ne_zero]
  rw [Real.rpow_neg_one]
  field_simp [hr.ne']
  ring

/-- In the one-positive/seventy-three-negative sign regime, the absolute sum is
`symValueSeventyFour`. -/
lemma coeffSum_SeventyFourQOfTwo_of_ten_le {r : ℝ} (hr : 10 ≤ r) :
    (∑ a : Fin 74, |menuCoeff (Finset.univ : Finset (Fin 74)) 2
      (SeventyFourQOfTwo r) a|) = symValueSeventyFour r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenSeventyFour_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 146 * r ^ 2 - 73 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 146 * r - 73) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 73 ≤ 0 := by
    have hnon : 0 ≤ (r - 10) * (r + 8) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroSeventyFour r := div_nonneg hzeroNum hD.le
  have hother : symOtherSeventyFour r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  rw [Fin.sum_univ_succ]
  have h0 : |menuCoeff (Finset.univ : Finset (Fin 74)) 2
      (SeventyFourQOfTwo r) 0| = symZeroSeventyFour r := by
    rw [menuCoeff_SeventyFourQOfTwo_zero hr0]
    exact abs_of_nonneg hzero
  have hsucc : ∀ j : Fin 73,
      |menuCoeff (Finset.univ : Finset (Fin 74)) 2 (SeventyFourQOfTwo r) j.succ| =
        -symOtherSeventyFour r := by
    intro j
    rw [menuCoeff_SeventyFourQOfTwo_succ hr0 j]
    exact abs_of_nonpos hother
  rw [h0, Finset.sum_congr rfl (fun j _ => hsucc j)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold symValueSeventyFour symZeroSeventyFour symOtherSeventyFour
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 74. -/
theorem SeventyFourQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 74 ≤ K)
    {r : ℝ} (hr : 10 ≤ r) :
    symValueSeventyFour r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h74 : MenuMeanBound (Fin 74) 74 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 74))) (by exact ⟨0, by simp⟩) (by simp)
    (q := SeventyFourQOfTwo r) (fun a _ => SeventyFourQOfTwo_pos (by linarith) a) h74
  rwa [coeffSum_SeventyFourQOfTwo_of_ten_le hr] at hle

/-- The rational symmetric ratio `73 / scalarCenterSeventyFour`. -/
noncomputable def witnessRSeventyFour : ℝ := (7300000000000000000000000000000000000000000000000000000000000 / 211658945624541976218164470355096629155259777799482195063401)

/-- Exact absolute-coefficient-sum value at `witnessRSeventyFour`. -/
noncomputable def witnessValueSeventyFour : ℝ := (513611021243798287485495975026397201445473864119506072069959359274598669122221841800476765483403784523989386196661296058331096767192187401823690835442896994156616379042123252129799 / 241473198127285719675713029746049481554915941344502780181130036402075431114275174089052663110264603382701020544456766581468903232807812598176309164557103005843383620957876747870201)

lemma witnessRSeventyFour_eq_73_div_scalarCenterSeventyFour :
    witnessRSeventyFour = 73 / scalarCenterSeventyFour := by
  norm_num [witnessRSeventyFour, scalarCenterSeventyFour]

lemma witnessRSeventyFour_ten_le : 10 ≤ witnessRSeventyFour := by
  norm_num [witnessRSeventyFour]

lemma symValueSeventyFour_witnessRSeventyFour :
    symValueSeventyFour witnessRSeventyFour = witnessValueSeventyFour := by
  norm_num [symValueSeventyFour, symDenSeventyFour, witnessRSeventyFour,
    witnessValueSeventyFour]

lemma coeffSum_witnessRSeventyFour :
    (∑ a : Fin 74, |menuCoeff (Finset.univ : Finset (Fin 74)) 2
      (SeventyFourQOfTwo witnessRSeventyFour) a|) = witnessValueSeventyFour := by
  rw [coeffSum_SeventyFourQOfTwo_of_ten_le witnessRSeventyFour_ten_le]
  exact symValueSeventyFour_witnessRSeventyFour

theorem witnessValueSeventyFour_le_sharpMenuConstant {K : ℕ} (hK : 74 ≤ K) :
    witnessValueSeventyFour ≤ sharpMenuConstant K 2 := by
  have h := SeventyFourQOfTwo_le_sharpMenuConstant hK
    (r := witnessRSeventyFour) witnessRSeventyFour_ten_le
  rwa [symValueSeventyFour_witnessRSeventyFour] at h

/-- Rational bracket for the seventy-four-entry sharp constant. -/
theorem sharpMenuConstant_seventyFour_two_bracket :
    witnessValueSeventyFour ≤ sharpMenuConstant 74 2 ∧
      sharpMenuConstant 74 2 ≤ SeventyFourCap :=
  ⟨witnessValueSeventyFour_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_seventyFour_two_le_seventyFourCap⟩

lemma seventyFour_two_bracket_width_lt_1e59 :
    0 < SeventyFourCap - witnessValueSeventyFour ∧
      SeventyFourCap - witnessValueSeventyFour < 1 / 10 ^ 59 := by
  constructor <;> norm_num [SeventyFourCap, witnessValueSeventyFour]

lemma seventyFour_two_bracket_width_lt_1e50 :
    0 < SeventyFourCap - witnessValueSeventyFour ∧
      SeventyFourCap - witnessValueSeventyFour < 1 / 10 ^ 50 := by
  rcases seventyFour_two_bracket_width_lt_1e59 with ⟨hpos, hlt⟩
  refine ⟨hpos, ?_⟩
  have hle : (1 : ℝ) / 10 ^ 59 ≤ 1 / 10 ^ 50 := by norm_num
  linarith

end SafeAgents.Rough.Cap4.SeventyFourTwoMergeM8
