import Trial.Rules.RoughCapFourK42TwoMerge

/-!
# Forty-three-entry exponent-two cap by merging negative coefficients

For at most forty-three entries there are at most forty-two negative coefficients.
Cauchy--Schwarz and the general normalized merge reduce the absolute
coefficient sum to `84 / (42 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁵⁰`.

The maximizing critical point satisfies
`X⁴ - 168X³ - 252X² - 168X + 1764 = 0`.  The rational center used below is a
52-decimal truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.FortyThreeTwoMerge

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 43` -/

/-- Positive scalar cap for the forty-three-entry envelope. -/
noncomputable def FortyThreePosCap : ℝ := (7504666811615979948983838512685750028202060603548973 / 5000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for fortythree entries at exponent two. -/
noncomputable def FortyThreeCap : ℝ := (5004666811615979948983838512685750028202060603548973 / 2500000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterFortyThree : ℝ := (1672484599008104440698786296300023442111270039106467 / 1000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearFortyThree : ℝ := (18803773068922971868599086207505437014908465155481805503320974554179118326355776426514912550397995508391 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffFortyThree : ℝ := (1778798793561812569468586135534302867417060870552882521693604081757734912883290435966197144355122593791 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantFortyThree : ℝ := (3127767685337375677170488631340315988243890355813666139989240597052110840403166720282331889981904854082922574254112628963549573054253373049679144985951201 / 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 42` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_fortythree_le_fortyThreePosCap {X : ℝ} (hX : 0 ≤ X) :
    84 / (42 + X ^ 2) - 1 / (1 + X) ≤ FortyThreePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 42 + X ^ 2 := by positivity
  have hden : 0 < (42 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 84 / (42 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 84 * X + 42) / ((42 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ FortyThreePosCap * X + scalarSquareLinearFortyThree := by
    have hmul : 0 ≤ FortyThreePosCap * X :=
      mul_nonneg (by norm_num [FortyThreePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearFortyThree := by
      norm_num [scalarSquareLinearFortyThree]
    linarith
  have hprod : 0 ≤ (FortyThreePosCap * X + scalarSquareLinearFortyThree) *
      (X - scalarCenterFortyThree) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffFortyThree * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffFortyThree]) hX
  have hconst : 0 ≤ scalarConstantFortyThree := by
    norm_num [scalarConstantFortyThree]
  have hid : FortyThreePosCap * ((42 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 84 * X + 42) =
      (FortyThreePosCap * X + scalarSquareLinearFortyThree) *
          (X - scalarCenterFortyThree) ^ 2 +
        scalarLinearCoeffFortyThree * X + scalarConstantFortyThree := by
    simp only [FortyThreePosCap, scalarSquareLinearFortyThree, scalarCenterFortyThree,
      scalarLinearCoeffFortyThree, scalarConstantFortyThree]
    ring_nf
  have hP : 0 ≤ FortyThreePosCap * ((42 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 84 * X + 42) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the forty-three-entry scalar envelope. -/
lemma normalized_fortythree_le_fortyThreePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 42 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ FortyThreePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 42 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 84 / (42 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_fortythree_le_fortyThreePosCap hX)

/-- FortyThree-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_fortyThreeCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 43) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ FortyThreeCap := by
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
    (A := A) (t := t) 43 (by norm_num) ht hcard hp hpsum
    (c := FortyThreePosCap)
    (fun hX hXY => normalized_fortythree_le_fortyThreePosCap_of_sq_sum_le hX hXY)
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
        2 * FortyThreePosCap - 1 := hbound
    _ = FortyThreeCap := by norm_num [FortyThreePosCap, FortyThreeCap]

/-- The forty-three-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_fortythree_two_fortyThreeCap :
    MenuMeanBound (Fin 43) 43 2 FortyThreeCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- The forty-three-entry cap uniformly over all action types. -/
lemma universalMenuBound_fortythree_two_fortyThreeCap :
    UniversalMenuBound 43 2 FortyThreeCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_fortyThreeCap ht hcard hq

/-- Upper bound for the sharp forty-three-entry exponent-two constant. -/
lemma sharpMenuConstant_fortythree_two_le_fortyThreeCap :
    sharpMenuConstant 43 2 ≤ FortyThreeCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_fortythree_two_fortyThreeCap


/-! ## A matching symmetric forty-three-entry witness -/

/-- Expansion of a finite sum over `Fin 43`. -/
lemma sum_univ_fortythree {M : Type} [AddCommMonoid M] (f : Fin 43 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.FortyTwoTwoMergeM3.sum_univ_fortytwo
      (fun i : Fin 42 => f i.castSucc)]
  rfl

/-- The symmetric forty-three-entry menu `(1, r, ..., r)`. -/
noncomputable def FortyThreeQOfTwo (r : ℝ) : Fin 43 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma FortyThreeQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < FortyThreeQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [FortyThreeQOfTwo, hr]

noncomputable def symDenFortyThree (r : ℝ) : ℝ := (r ^ 2 + 42) * (r + 42)
noncomputable def symZeroFortyThree (r : ℝ) : ℝ :=
  (r ^ 3 + 84 * r ^ 2 - 42 * r) / symDenFortyThree r
noncomputable def symOtherFortyThree (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 42) / symDenFortyThree r
noncomputable def symValueFortyThree (r : ℝ) : ℝ :=
  (r ^ 3 + 126 * r ^ 2 - 126 * r - 1764) / symDenFortyThree r

lemma symDenFortyThree_pos {r : ℝ} (hr : 0 < r) : 0 < symDenFortyThree r := by
  unfold symDenFortyThree
  positivity

set_option maxHeartbeats 8000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_FortyThreeQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 43) :
    menuCoeff (Finset.univ : Finset (Fin 43)) 2 (FortyThreeQOfTwo r) a =
      if a = 0 then symZeroFortyThree r else symOtherFortyThree r := by
  fin_cases a <;>
    norm_num [FortyThreeQOfTwo, symZeroFortyThree, symOtherFortyThree,
      symDenFortyThree, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_fortythree, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/42-negative sign regime, the absolute sum is
`symValueFortyThree`. -/
lemma coeffSum_FortyThreeQOfTwo_of_eight_le {r : ℝ} (hr : 8 ≤ r) :
    (∑ a : Fin 43, |menuCoeff (Finset.univ : Finset (Fin 43)) 2
      (FortyThreeQOfTwo r) a|) = symValueFortyThree r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenFortyThree_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 84 * r ^ 2 - 42 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 84 * r - 42) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 42 ≤ 0 := by
    have hnon : 0 ≤ (r - 8) * (r + 6) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroFortyThree r := div_nonneg hzeroNum hD.le
  have hother : symOtherFortyThree r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 43)) 2
      (FortyThreeQOfTwo r) 0| = symZeroFortyThree r := by
    rw [menuCoeff_FortyThreeQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 43)),
      |menuCoeff (Finset.univ : Finset (Fin 43)) 2 (FortyThreeQOfTwo r) a| =
        -symOtherFortyThree r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_FortyThreeQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 43, |menuCoeff (Finset.univ : Finset (Fin 43)) 2
      (FortyThreeQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 43)) 2 (FortyThreeQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 43)),
          |menuCoeff (Finset.univ : Finset (Fin 43)) 2 (FortyThreeQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 43))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 43)).card : ℝ) = 42 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueFortyThree symZeroFortyThree symOtherFortyThree
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 43. -/
theorem FortyThreeQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 43 ≤ K)
    {r : ℝ} (hr : 8 ≤ r) :
    symValueFortyThree r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h42 : MenuMeanBound (Fin 43) 43 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 43))) (by exact ⟨0, by simp⟩) (by simp)
    (q := FortyThreeQOfTwo r) (fun a _ => FortyThreeQOfTwo_pos (by linarith) a) h42
  rwa [coeffSum_FortyThreeQOfTwo_of_eight_le hr] at hle

/-- The rational symmetric ratio `42 / scalarCenterFortyThree`. -/
noncomputable def witnessRFortyThree : ℝ := (42000000000000000000000000000000000000000000000000000 / 1672484599008104440698786296300023442111270039106467)

/-- Exact absolute-coefficient-sum value at `witnessRFortyThree`. -/
noncomputable def witnessValueFortyThree : ℝ := (239663163435510668030826618972992793716290500424166160705033852566617748076708606749503124800772638976272087486623633994648201860481968409304122098496850437 / 119719839730012278195560431927276904709901249783043374822851823998163809816464915872093709808235838579549912513376366005351798139518031590695877901503149563)

lemma witnessRFortyThree_eq_41_div_scalarCenterFortyThree :
    witnessRFortyThree = 42 / scalarCenterFortyThree := by
  norm_num [witnessRFortyThree, scalarCenterFortyThree]

lemma witnessRFortyThree_eight_le : 8 ≤ witnessRFortyThree := by
  norm_num [witnessRFortyThree]

lemma symValueFortyThree_witnessRFortyThree :
    symValueFortyThree witnessRFortyThree = witnessValueFortyThree := by
  norm_num [symValueFortyThree, symDenFortyThree, witnessRFortyThree,
    witnessValueFortyThree]

lemma coeffSum_witnessRFortyThree :
    (∑ a : Fin 43, |menuCoeff (Finset.univ : Finset (Fin 43)) 2
      (FortyThreeQOfTwo witnessRFortyThree) a|) = witnessValueFortyThree := by
  rw [coeffSum_FortyThreeQOfTwo_of_eight_le witnessRFortyThree_eight_le]
  exact symValueFortyThree_witnessRFortyThree

theorem witnessValueFortyThree_le_sharpMenuConstant {K : ℕ} (hK : 43 ≤ K) :
    witnessValueFortyThree ≤ sharpMenuConstant K 2 := by
  have h := FortyThreeQOfTwo_le_sharpMenuConstant hK
    (r := witnessRFortyThree) witnessRFortyThree_eight_le
  rwa [symValueFortyThree_witnessRFortyThree] at h

/-- Near-optimal exact rational bracket for the forty-three-entry sharp constant. -/
theorem sharpMenuConstant_fortythree_two_bracket :
    witnessValueFortyThree ≤ sharpMenuConstant 43 2 ∧
      sharpMenuConstant 43 2 ≤ FortyThreeCap :=
  ⟨witnessValueFortyThree_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_fortythree_two_le_fortyThreeCap⟩

lemma fortythree_two_bracket_width_lt_1e50 :
    0 < FortyThreeCap - witnessValueFortyThree ∧
      FortyThreeCap - witnessValueFortyThree < 1 / 10 ^ 50 := by
  constructor <;> norm_num [FortyThreeCap, witnessValueFortyThree]

end SafeAgents.Rough.Cap4.FortyThreeTwoMerge
