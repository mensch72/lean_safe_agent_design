import Trial.Rules.RoughCapFourTwentyOneTwoMerge

/-!
# Twenty-two-entry exponent-two cap by merging negative coefficients

For at most twenty-two entries there are at most twenty-one negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `42 / (21 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻³⁰`.

The maximizing critical point satisfies
`X⁴ - 84X³ - 126X² - 84X + 441 = 0`.  The rational center used below is a
32-digit truncation from above of its relevant positive root; all subsequent
constants are exact rational numbers, and the certificate itself needs no
numerical approximation.
-/

namespace SafeAgents.Rough.Cap4.K22TwoMergeM1

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 22` -/

/-- Positive scalar cap for the twenty-two-entry envelope. -/
noncomputable def K22PosCap : ℝ := (2834358400023342779710708849451 / 2000000000000000000000000000000)

/-- Absolute-coefficient cap for twenty-two entries at exponent two. -/
noncomputable def K22Cap : ℝ := (1834358400023342779710708849451 / 1000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterK22 : ℝ := (61043817813409513789465702324261 / 50000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearK22 : ℝ := (293879017789515389933774729172093373704643499204220191833830711 / 50000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffK22 : ℝ := (5190923322539607021822040906108751272730089249648699011706538713 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantK22 : ℝ := (71133340399900973531691344195555527311383655074924344403530945245373545566359212572101508127969 / 125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 21` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_twentytwo_le_K22PosCap {X : ℝ} (hX : 0 ≤ X) :
    42 / (21 + X ^ 2) - 1 / (1 + X) ≤ K22PosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 21 + X ^ 2 := by positivity
  have hden : 0 < (21 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 42 / (21 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 42 * X + 21) / ((21 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ K22PosCap * X + scalarSquareLinearK22 := by
    have hmul : 0 ≤ K22PosCap * X :=
      mul_nonneg (by norm_num [K22PosCap]) hX
    have hq : 0 ≤ scalarSquareLinearK22 := by
      norm_num [scalarSquareLinearK22]
    linarith
  have hprod : 0 ≤ (K22PosCap * X + scalarSquareLinearK22) *
      (X - scalarCenterK22) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffK22 * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffK22]) hX
  have hconst : 0 ≤ scalarConstantK22 := by
    norm_num [scalarConstantK22]
  have hid : K22PosCap * ((21 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 42 * X + 21) =
      (K22PosCap * X + scalarSquareLinearK22) *
          (X - scalarCenterK22) ^ 2 +
        scalarLinearCoeffK22 * X + scalarConstantK22 := by
    simp only [K22PosCap, scalarSquareLinearK22, scalarCenterK22,
      scalarLinearCoeffK22, scalarConstantK22]
    ring
  have hP : 0 ≤ K22PosCap * ((21 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 42 * X + 21) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the twenty-two-entry scalar envelope. -/
lemma normalized_twentytwo_le_K22PosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 21 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ K22PosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 21 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 42 / (21 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_twentytwo_le_K22PosCap hX)

/-- Twenty-two-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_K22Cap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 22) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ K22Cap := by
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
    (A := A) (t := t) 22 (by norm_num) ht hcard hp hpsum
    (c := K22PosCap)
    (fun hX hXY => normalized_twentytwo_le_K22PosCap_of_sq_sum_le hX hXY)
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
        2 * K22PosCap - 1 := hbound
    _ = K22Cap := by norm_num [K22PosCap, K22Cap]

/-- The twenty-two-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_twentytwo_two_K22Cap :
    MenuMeanBound (Fin 22) 22 2 K22Cap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_K22Cap ht hcard hq

/-- The twenty-two-entry cap uniformly over all action types. -/
lemma universalMenuBound_twentytwo_two_K22Cap :
    UniversalMenuBound 22 2 K22Cap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_K22Cap ht hcard hq

/-- Upper bound for the sharp twenty-two-entry exponent-two constant. -/
lemma sharpMenuConstant_twentytwo_two_le_K22Cap :
    sharpMenuConstant 22 2 ≤ K22Cap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_twentytwo_two_K22Cap


/-! ## A matching symmetric twenty-two-entry witness -/

/-- Expansion of a finite sum over `Fin 22`. -/
lemma sum_univ_twentytwo {M : Type} [AddCommMonoid M] (f : Fin 22 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.TwentyOneTwoMergeM4.sum_univ_twentyone]
  rfl

/-- The symmetric twenty-two-entry menu `(1, r, ..., r)`. -/
noncomputable def TwentyTwoQOfTwo (r : ℝ) : Fin 22 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma TwentyTwoQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < TwentyTwoQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [TwentyTwoQOfTwo, hr]

noncomputable def symDenK22Two (r : ℝ) : ℝ := (r ^ 2 + 21) * (r + 21)
noncomputable def symZeroK22Two (r : ℝ) : ℝ :=
  (r ^ 3 + 42 * r ^ 2 - 21 * r) / symDenK22Two r
noncomputable def symOtherK22Two (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 21) / symDenK22Two r
noncomputable def symValueK22Two (r : ℝ) : ℝ :=
  (r ^ 3 + 63 * r ^ 2 - 63 * r - 441) / symDenK22Two r

lemma symDenK22Two_pos {r : ℝ} (hr : 0 < r) : 0 < symDenK22Two r := by
  unfold symDenK22Two
  positivity

set_option maxHeartbeats 1000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_TwentyTwoQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 22) :
    menuCoeff (Finset.univ : Finset (Fin 22)) 2 (TwentyTwoQOfTwo r) a =
      if a = 0 then symZeroK22Two r else symOtherK22Two r := by
  fin_cases a <;>
    norm_num [TwentyTwoQOfTwo, symZeroK22Two, symOtherK22Two,
      symDenK22Two, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_twentytwo, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/21-negative sign regime, the absolute sum is
`symValueK22Two`. -/
lemma coeffSum_TwentyTwoQOfTwo_of_six_le {r : ℝ} (hr : 6 ≤ r) :
    (∑ a : Fin 22, |menuCoeff (Finset.univ : Finset (Fin 22)) 2
      (TwentyTwoQOfTwo r) a|) = symValueK22Two r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenK22Two_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 42 * r ^ 2 - 21 * r := by
    rw [show r ^ 3 + 42 * r ^ 2 - 21 * r =
      r * (r ^ 2 + 42 * r - 21) by ring]
    exact mul_nonneg hr0.le (by nlinarith [sq_nonneg (r - 6), hr])
  have hotherNum : -r ^ 2 + 2 * r + 21 ≤ 0 := by
    nlinarith [sq_nonneg (r - 6), hr]
  have hzero : 0 ≤ symZeroK22Two r := div_nonneg hzeroNum hD.le
  have hother : symOtherK22Two r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0 : menuCoeff (Finset.univ : Finset (Fin 22)) 2 (TwentyTwoQOfTwo r) 0 =
      symZeroK22Two r := by
    simpa using menuCoeff_TwentyTwoQOfTwo_apply hr0 0
  have h1 : menuCoeff (Finset.univ : Finset (Fin 22)) 2 (TwentyTwoQOfTwo r) 1 =
      symOtherK22Two r := by
    simpa using menuCoeff_TwentyTwoQOfTwo_apply hr0 1
  have h2 : menuCoeff (Finset.univ : Finset (Fin 22)) 2 (TwentyTwoQOfTwo r) 2 =
      symOtherK22Two r := by
    simpa using menuCoeff_TwentyTwoQOfTwo_apply hr0 2
  have h3 : menuCoeff (Finset.univ : Finset (Fin 22)) 2 (TwentyTwoQOfTwo r) 3 =
      symOtherK22Two r := by
    simpa using menuCoeff_TwentyTwoQOfTwo_apply hr0 3
  have h4 : menuCoeff (Finset.univ : Finset (Fin 22)) 2 (TwentyTwoQOfTwo r) 4 =
      symOtherK22Two r := by
    simpa using menuCoeff_TwentyTwoQOfTwo_apply hr0 4
  have h5 : menuCoeff (Finset.univ : Finset (Fin 22)) 2 (TwentyTwoQOfTwo r) 5 =
      symOtherK22Two r := by
    simpa using menuCoeff_TwentyTwoQOfTwo_apply hr0 5
  have h6 : menuCoeff (Finset.univ : Finset (Fin 22)) 2 (TwentyTwoQOfTwo r) 6 =
      symOtherK22Two r := by
    simpa using menuCoeff_TwentyTwoQOfTwo_apply hr0 6
  have h7 : menuCoeff (Finset.univ : Finset (Fin 22)) 2 (TwentyTwoQOfTwo r) 7 =
      symOtherK22Two r := by
    simpa using menuCoeff_TwentyTwoQOfTwo_apply hr0 7
  have h8 : menuCoeff (Finset.univ : Finset (Fin 22)) 2 (TwentyTwoQOfTwo r) 8 =
      symOtherK22Two r := by
    simpa using menuCoeff_TwentyTwoQOfTwo_apply hr0 8
  have h9 : menuCoeff (Finset.univ : Finset (Fin 22)) 2 (TwentyTwoQOfTwo r) 9 =
      symOtherK22Two r := by
    simpa using menuCoeff_TwentyTwoQOfTwo_apply hr0 9
  have h10 : menuCoeff (Finset.univ : Finset (Fin 22)) 2 (TwentyTwoQOfTwo r) 10 =
      symOtherK22Two r := by
    simpa using menuCoeff_TwentyTwoQOfTwo_apply hr0 10
  have h11 : menuCoeff (Finset.univ : Finset (Fin 22)) 2 (TwentyTwoQOfTwo r) 11 =
      symOtherK22Two r := by
    simpa using menuCoeff_TwentyTwoQOfTwo_apply hr0 11
  have h12 : menuCoeff (Finset.univ : Finset (Fin 22)) 2 (TwentyTwoQOfTwo r) 12 =
      symOtherK22Two r := by
    simpa using menuCoeff_TwentyTwoQOfTwo_apply hr0 12
  have h13 : menuCoeff (Finset.univ : Finset (Fin 22)) 2 (TwentyTwoQOfTwo r) 13 =
      symOtherK22Two r := by
    simpa using menuCoeff_TwentyTwoQOfTwo_apply hr0 13
  have h14 : menuCoeff (Finset.univ : Finset (Fin 22)) 2 (TwentyTwoQOfTwo r) 14 =
      symOtherK22Two r := by
    simpa using menuCoeff_TwentyTwoQOfTwo_apply hr0 14
  have h15 : menuCoeff (Finset.univ : Finset (Fin 22)) 2 (TwentyTwoQOfTwo r) 15 =
      symOtherK22Two r := by
    simpa using menuCoeff_TwentyTwoQOfTwo_apply hr0 15
  have h16 : menuCoeff (Finset.univ : Finset (Fin 22)) 2 (TwentyTwoQOfTwo r) 16 =
      symOtherK22Two r := by
    simpa using menuCoeff_TwentyTwoQOfTwo_apply hr0 16
  have h17 : menuCoeff (Finset.univ : Finset (Fin 22)) 2 (TwentyTwoQOfTwo r) 17 =
      symOtherK22Two r := by
    simpa using menuCoeff_TwentyTwoQOfTwo_apply hr0 17
  have h18 : menuCoeff (Finset.univ : Finset (Fin 22)) 2 (TwentyTwoQOfTwo r) 18 =
      symOtherK22Two r := by
    simpa using menuCoeff_TwentyTwoQOfTwo_apply hr0 18
  have h19 : menuCoeff (Finset.univ : Finset (Fin 22)) 2 (TwentyTwoQOfTwo r) 19 =
      symOtherK22Two r := by
    simpa using menuCoeff_TwentyTwoQOfTwo_apply hr0 19
  have h20 : menuCoeff (Finset.univ : Finset (Fin 22)) 2 (TwentyTwoQOfTwo r) 20 =
      symOtherK22Two r := by
    simpa using menuCoeff_TwentyTwoQOfTwo_apply hr0 20
  have h21 : menuCoeff (Finset.univ : Finset (Fin 22)) 2 (TwentyTwoQOfTwo r) 21 =
      symOtherK22Two r := by
    simpa using menuCoeff_TwentyTwoQOfTwo_apply hr0 21
  rw [sum_univ_twentytwo, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21]
  simp only [abs_of_nonneg hzero, abs_of_nonpos hother]
  unfold symValueK22Two symZeroK22Two symOtherK22Two
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 22. -/
theorem TwentyTwoQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 22 ≤ K)
    {r : ℝ} (hr : 6 ≤ r) :
    symValueK22Two r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h22 : MenuMeanBound (Fin 22) 22 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 22))) (by exact ⟨0, by simp⟩) (by simp)
    (q := TwentyTwoQOfTwo r) (fun a _ => TwentyTwoQOfTwo_pos (by linarith) a) h22
  rwa [coeffSum_TwentyTwoQOfTwo_of_six_le hr] at hle

/-- The rational symmetric ratio `21 / scalarCenterK22`. -/
noncomputable def witnessRK22 : ℝ := (1050000000000000000000000000000000 / 61043817813409513789465702324261)

/-- Exact absolute-coefficient-sum value at `witnessRK22`. -/
noncomputable def witnessValueK22 : ℝ := (11452978661931126608496765297933634281462203317308376268682131326651533475224092810594687734608419 / 6243588309561198019962904305747943635808765549079155721558949061248466524775907189405312265391581)

lemma witnessRK22_eq_21_div_scalarCenterK22 :
    witnessRK22 = 21 / scalarCenterK22 := by
  norm_num [witnessRK22, scalarCenterK22]

lemma witnessRK22_six_le : 6 ≤ witnessRK22 := by
  norm_num [witnessRK22]

lemma symValueK22Two_witnessRK22 :
    symValueK22Two witnessRK22 = witnessValueK22 := by
  norm_num [symValueK22Two, symDenK22Two, witnessRK22,
    witnessValueK22]

lemma coeffSum_witnessRK22 :
    (∑ a : Fin 22, |menuCoeff (Finset.univ : Finset (Fin 22)) 2
      (TwentyTwoQOfTwo witnessRK22) a|) = witnessValueK22 := by
  rw [coeffSum_TwentyTwoQOfTwo_of_six_le witnessRK22_six_le]
  exact symValueK22Two_witnessRK22

theorem witnessValueK22_le_sharpMenuConstant {K : ℕ} (hK : 22 ≤ K) :
    witnessValueK22 ≤ sharpMenuConstant K 2 := by
  have h := TwentyTwoQOfTwo_le_sharpMenuConstant hK
    (r := witnessRK22) witnessRK22_six_le
  rwa [symValueK22Two_witnessRK22] at h

/-- Near-optimal exact rational bracket for the twenty-two-entry sharp constant. -/
theorem sharpMenuConstant_twentytwo_two_bracket :
    witnessValueK22 ≤ sharpMenuConstant 22 2 ∧
      sharpMenuConstant 22 2 ≤ K22Cap :=
  ⟨witnessValueK22_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_twentytwo_two_le_K22Cap⟩

lemma twentytwo_two_bracket_width_lt_1e30 :
    0 < K22Cap - witnessValueK22 ∧
      K22Cap - witnessValueK22 < 1 / 10 ^ 30 := by
  constructor <;> norm_num [K22Cap, witnessValueK22]

lemma twentytwo_two_bracket_width_lt_1e20 :
    0 < K22Cap - witnessValueK22 ∧
      K22Cap - witnessValueK22 < 1 / 10 ^ 20 := by
  have h := twentytwo_two_bracket_width_lt_1e30
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.K22TwoMergeM1
