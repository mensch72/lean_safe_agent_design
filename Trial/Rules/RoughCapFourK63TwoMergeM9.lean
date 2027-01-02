import Trial.Rules.RoughCapFourK62TwoMergeM1

/-!
# Sixty-three-entry exponent-two cap by merging negative coefficients

For at most sixty-three entries there are at most sixty-two negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `124 / (62 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a bracket of width below `10⁻⁵⁰`.

The maximizing critical point satisfies
`X⁴ - 248X³ - 372X² - 248X + 3844 = 0`.  The rational center used below is a
65-decimal truncation of its relevant positive root; the cap is
rounded upward at 64 decimal places.  All subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.SixtyThreeTwoMergeM9

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 63` -/

/-- Positive scalar cap for the sixty-three-entry envelope. -/
noncomputable def SixtyThreePosCap : ℝ := (15454867223483545622786275897155949797232456016050822817245812147 / 10000000000000000000000000000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for sixty-three entries at exponent two. -/
noncomputable def SixtyThreeCap : ℝ := (10454867223483545622786275897155949797232456016050822817245812147 / 5000000000000000000000000000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterSixtyThree : ℝ := (12354443405470418002622702699102039058769416545195273525267213183 / 6250000000000000000000000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearSixtyThree : ℝ := (270482742524973279186725840706814931072131104836348050725082194861987065345663744877338681138745666637494232099197788932219933901 / 31250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffSixtyThree : ℝ := (253426999582582428034599265074857043177564051865862326924362157385041809963515235360475190441365346401811332620767792456207450649 / 390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantSixtyThree : ℝ := (880916869339866035642311236741739979406095351893625265914002761032747888319907566751754888234962512245329867230568543135055259678420609033558492925991453109843977560643093849799883759588431411 / 1220703125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 62` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_sixtythree_le_sixtythreePosCap {X : ℝ} (hX : 0 ≤ X) :
    124 / (62 + X ^ 2) - 1 / (1 + X) ≤ SixtyThreePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 62 + X ^ 2 := by positivity
  have hden : 0 < (62 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 124 / (62 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 124 * X + 62) / ((62 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ SixtyThreePosCap * X + scalarSquareLinearSixtyThree := by
    have hmul : 0 ≤ SixtyThreePosCap * X :=
      mul_nonneg (by norm_num [SixtyThreePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearSixtyThree := by
      norm_num [scalarSquareLinearSixtyThree]
    linarith
  have hprod : 0 ≤ (SixtyThreePosCap * X + scalarSquareLinearSixtyThree) *
      (X - scalarCenterSixtyThree) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffSixtyThree * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffSixtyThree]) hX
  have hconst : 0 ≤ scalarConstantSixtyThree := by
    norm_num [scalarConstantSixtyThree]
  have hid : SixtyThreePosCap * ((62 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 124 * X + 62) =
      (SixtyThreePosCap * X + scalarSquareLinearSixtyThree) *
          (X - scalarCenterSixtyThree) ^ 2 +
        scalarLinearCoeffSixtyThree * X + scalarConstantSixtyThree := by
    simp only [SixtyThreePosCap, scalarSquareLinearSixtyThree, scalarCenterSixtyThree,
      scalarLinearCoeffSixtyThree, scalarConstantSixtyThree]
    ring_nf
  have hP : 0 ≤ SixtyThreePosCap * ((62 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 124 * X + 62) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the sixty-three-entry scalar envelope. -/
lemma normalized_sixtythree_le_sixtythreePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 62 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ SixtyThreePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 62 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 124 / (62 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_sixtythree_le_sixtythreePosCap hX)

/-- Sixty-three-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_sixtythreeCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 63) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ SixtyThreeCap := by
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
    (A := A) (t := t) 63 (by norm_num) ht hcard hp hpsum
    (c := SixtyThreePosCap)
    (fun hX hXY => normalized_sixtythree_le_sixtythreePosCap_of_sq_sum_le hX hXY)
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
        2 * SixtyThreePosCap - 1 := hbound
    _ = SixtyThreeCap := by norm_num [SixtyThreePosCap, SixtyThreeCap]

/-- The sixty-three-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_sixtythree_two_sixtythreeCap :
    MenuMeanBound (Fin 63) 63 2 SixtyThreeCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_sixtythreeCap ht hcard hq

/-- The sixty-three-entry cap uniformly over all action types. -/
lemma universalMenuBound_sixtythree_two_sixtythreeCap :
    UniversalMenuBound 63 2 SixtyThreeCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_sixtythreeCap ht hcard hq

/-- Upper bound for the sharp sixty-three-entry exponent-two constant. -/
lemma sharpMenuConstant_sixtythree_two_le_sixtythreeCap :
    sharpMenuConstant 63 2 ≤ SixtyThreeCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_sixtythree_two_sixtythreeCap


/-! ## A matching symmetric sixty-three-entry witness -/

/-- Expansion of a finite sum over `Fin 63`. -/
lemma sum_univ_sixtythree {M : Type} [AddCommMonoid M] (f : Fin 63 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 + f 55 + f 56 + f 57 + f 58 + f 59 + f 60 + f 61 + f 62 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.SixtyTwoTwoMergeM1.sum_univ_sixtytwo
      (fun i : Fin 62 => f i.castSucc)]
  rfl

/-- The symmetric sixty-three-entry menu `(1, r, ..., r)`. -/
noncomputable def SixtyThreeQOfTwo (r : ℝ) : Fin 63 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma SixtyThreeQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < SixtyThreeQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [SixtyThreeQOfTwo, hr]

noncomputable def symDenSixtyThree (r : ℝ) : ℝ := (r ^ 2 + 62) * (r + 62)
noncomputable def symZeroSixtyThree (r : ℝ) : ℝ :=
  (r ^ 3 + 124 * r ^ 2 - 62 * r) / symDenSixtyThree r
noncomputable def symOtherSixtyThree (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 62) / symDenSixtyThree r
noncomputable def symValueSixtyThree (r : ℝ) : ℝ :=
  (r ^ 3 + 186 * r ^ 2 - 186 * r - 3844) / symDenSixtyThree r

lemma symDenSixtyThree_pos {r : ℝ} (hr : 0 < r) : 0 < symDenSixtyThree r := by
  unfold symDenSixtyThree
  positivity

set_option maxHeartbeats 64000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_SixtyThreeQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 63) :
    menuCoeff (Finset.univ : Finset (Fin 63)) 2 (SixtyThreeQOfTwo r) a =
      if a = 0 then symZeroSixtyThree r else symOtherSixtyThree r := by
  fin_cases a <;>
    norm_num [SixtyThreeQOfTwo, symZeroSixtyThree, symOtherSixtyThree,
      symDenSixtyThree, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_sixtythree, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/62-negative sign regime, the absolute sum is
`symValueSixtyThree`. -/
lemma coeffSum_SixtyThreeQOfTwo_of_nine_le {r : ℝ} (hr : 9 ≤ r) :
    (∑ a : Fin 63, |menuCoeff (Finset.univ : Finset (Fin 63)) 2
      (SixtyThreeQOfTwo r) a|) = symValueSixtyThree r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenSixtyThree_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 124 * r ^ 2 - 62 * r := by
    have hfac : 0 ≤ r * (r ^ 2 + 124 * r - 62) := by
      apply mul_nonneg hr0.le
      nlinarith [sq_nonneg r, hr]
    nlinarith [hfac]
  have hotherNum : -r ^ 2 + 2 * r + 62 ≤ 0 := by
    have hnon : 0 ≤ (r - 9) * (r + 7) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroSixtyThree r := div_nonneg hzeroNum hD.le
  have hother : symOtherSixtyThree r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 63)) 2
      (SixtyThreeQOfTwo r) 0| = symZeroSixtyThree r := by
    rw [menuCoeff_SixtyThreeQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 63)),
      |menuCoeff (Finset.univ : Finset (Fin 63)) 2 (SixtyThreeQOfTwo r) a| =
        -symOtherSixtyThree r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_SixtyThreeQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 63, |menuCoeff (Finset.univ : Finset (Fin 63)) 2
      (SixtyThreeQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 63)) 2 (SixtyThreeQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 63)),
          |menuCoeff (Finset.univ : Finset (Fin 63)) 2 (SixtyThreeQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 63))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 63)).card : ℝ) = 62 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueSixtyThree symZeroSixtyThree symOtherSixtyThree
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 63. -/
theorem SixtyThreeQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 63 ≤ K)
    {r : ℝ} (hr : 9 ≤ r) :
    symValueSixtyThree r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h63 : MenuMeanBound (Fin 63) 63 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 63))) (by exact ⟨0, by simp⟩) (by simp)
    (q := SixtyThreeQOfTwo r) (fun a _ => SixtyThreeQOfTwo_pos (by linarith) a) h63
  rwa [coeffSum_SixtyThreeQOfTwo_of_nine_le hr] at hle

/-- The rational symmetric ratio `62 / scalarCenterSixtyThree`. -/
noncomputable def witnessRSixtyThree : ℝ := (387500000000000000000000000000000000000000000000000000000000000000 / 12354443405470418002622702699102039058769416545195273525267213183)

/-- Exact absolute-coefficient-sum value at `witnessRSixtyThree`. -/
noncomputable def witnessValueSixtyThree : ℝ := (1589713170729924630052367833348108086964564130208589491167206208539345363032695951791494151402534399377701657277131909008866509108497253232998916212769040724120395780605391476214643239941657151 / 760274203750353634397469994941275834797236353075853408750228569668333710941645556241107752668045506631077130338857542769869802104002746767001083787230959275879604219394608523785356760058342849)

lemma witnessRSixtyThree_eq_62_div_scalarCenterSixtyThree :
    witnessRSixtyThree = 62 / scalarCenterSixtyThree := by
  norm_num [witnessRSixtyThree, scalarCenterSixtyThree]

lemma witnessRSixtyThree_nine_le : 9 ≤ witnessRSixtyThree := by
  norm_num [witnessRSixtyThree]

lemma symValueSixtyThree_witnessRSixtyThree :
    symValueSixtyThree witnessRSixtyThree = witnessValueSixtyThree := by
  norm_num [symValueSixtyThree, symDenSixtyThree, witnessRSixtyThree,
    witnessValueSixtyThree]

lemma coeffSum_witnessRSixtyThree :
    (∑ a : Fin 63, |menuCoeff (Finset.univ : Finset (Fin 63)) 2
      (SixtyThreeQOfTwo witnessRSixtyThree) a|) = witnessValueSixtyThree := by
  rw [coeffSum_SixtyThreeQOfTwo_of_nine_le witnessRSixtyThree_nine_le]
  exact symValueSixtyThree_witnessRSixtyThree

theorem witnessValueSixtyThree_le_sharpMenuConstant {K : ℕ} (hK : 63 ≤ K) :
    witnessValueSixtyThree ≤ sharpMenuConstant K 2 := by
  have h := SixtyThreeQOfTwo_le_sharpMenuConstant hK
    (r := witnessRSixtyThree) witnessRSixtyThree_nine_le
  rwa [symValueSixtyThree_witnessRSixtyThree] at h

/-- Rational bracket for the sixty-three-entry sharp constant. -/
theorem sharpMenuConstant_sixtythree_two_bracket :
    witnessValueSixtyThree ≤ sharpMenuConstant 63 2 ∧
      sharpMenuConstant 63 2 ≤ SixtyThreeCap :=
  ⟨witnessValueSixtyThree_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_sixtythree_two_le_sixtythreeCap⟩

lemma sixtythree_two_bracket_width_lt_1e50 :
    0 < SixtyThreeCap - witnessValueSixtyThree ∧
      SixtyThreeCap - witnessValueSixtyThree < 1 / 10 ^ 50 := by
  constructor <;> norm_num [SixtyThreeCap, witnessValueSixtyThree]

end SafeAgents.Rough.Cap4.SixtyThreeTwoMergeM9
