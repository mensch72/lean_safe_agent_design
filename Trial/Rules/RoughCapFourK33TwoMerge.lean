import Trial.Rules.RoughCapFourK32TwoMerge

/-!
# Thirty-three-entry exponent-two cap by merging negative coefficients

For at most thirty-three entries there are at most thirty-two negative
coefficients.  Cauchy--Schwarz and the general normalized merge reduce the
absolute coefficient sum to `64 / (32 + X²) - 1 / (1 + X)`.  The exact
square-plus-nonnegative-linear certificate below bounds this scalar envelope.
A rational symmetric witness gives a sharp-constant bracket of width below
`10⁻⁴³`.

The maximizing critical point satisfies
`X⁴ - 128X³ - 192X² - 128X + 1024 = 0`.  The rational center used below is a
45-digit truncation of its relevant positive root; all subsequent constants
are exact rational numbers, and the certificate itself needs no numerical
approximation.
-/

namespace SafeAgents.Rough.Cap4.ThirtyThreeTwoMergeM1

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-! ## Exponent-two upper bound for `K = 33` -/

/-- Positive scalar cap for the thirty-three-entry envelope. -/
noncomputable def ThirtyThreePosCap : ℝ := (91790333485348327521825780691436756625489823 / 62500000000000000000000000000000000000000000)

/-- Absolute-coefficient cap for thirty-three entries at exponent two. -/
noncomputable def ThirtyThreeCap : ℝ := (60540333485348327521825780691436756625489823 / 31250000000000000000000000000000000000000000)

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenterThirtyThree : ℝ := (37063086274588413849540828654271057943178153 / 25000000000000000000000000000000000000000000)

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinearThirtyThree : ℝ := (5330662217707560975382610023443886044460926842335890794985233763336806667292914977436919 / 781250000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeffThirtyThree : ℝ := (224781913947059972193234890236654159113861817397940078029619175909399610075118809291821 / 39062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstantThirtyThree : ℝ := (3762178936039664132799838804584092708469149986786492353968950227264028626910120923524579998015243179644613902233367690594677071129 / 488281250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

/-- Exact square-plus-nonnegative-linear certificate for the `n = 32` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_thirtythree_le_thirtyThreePosCap {X : ℝ} (hX : 0 ≤ X) :
    64 / (32 + X ^ 2) - 1 / (1 + X) ≤ ThirtyThreePosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 32 + X ^ 2 := by positivity
  have hden : 0 < (32 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 64 / (32 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 64 * X + 32) / ((32 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ ThirtyThreePosCap * X + scalarSquareLinearThirtyThree := by
    have hmul : 0 ≤ ThirtyThreePosCap * X :=
      mul_nonneg (by norm_num [ThirtyThreePosCap]) hX
    have hq : 0 ≤ scalarSquareLinearThirtyThree := by
      norm_num [scalarSquareLinearThirtyThree]
    linarith
  have hprod : 0 ≤ (ThirtyThreePosCap * X + scalarSquareLinearThirtyThree) *
      (X - scalarCenterThirtyThree) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeffThirtyThree * X :=
    mul_nonneg (by norm_num [scalarLinearCoeffThirtyThree]) hX
  have hconst : 0 ≤ scalarConstantThirtyThree := by
    norm_num [scalarConstantThirtyThree]
  have hid : ThirtyThreePosCap * ((32 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 64 * X + 32) =
      (ThirtyThreePosCap * X + scalarSquareLinearThirtyThree) *
          (X - scalarCenterThirtyThree) ^ 2 +
        scalarLinearCoeffThirtyThree * X + scalarConstantThirtyThree := by
    simp only [ThirtyThreePosCap, scalarSquareLinearThirtyThree, scalarCenterThirtyThree,
      scalarLinearCoeffThirtyThree, scalarConstantThirtyThree]
    ring
  have hP : 0 ≤ ThirtyThreePosCap * ((32 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 64 * X + 32) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the thirty-three-entry scalar envelope. -/
lemma normalized_thirtythree_le_thirtyThreePosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 32 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ ThirtyThreePosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 32 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 64 / (32 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_thirtythree_le_thirtyThreePosCap hX)

/-- Thirty-one-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_thirtyThreeCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 33) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ ThirtyThreeCap := by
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
    (A := A) (t := t) 33 (by norm_num) ht hcard hp hpsum
    (c := ThirtyThreePosCap)
    (fun hX hXY => normalized_thirtythree_le_thirtyThreePosCap_of_sq_sum_le hX hXY)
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
        2 * ThirtyThreePosCap - 1 := hbound
    _ = ThirtyThreeCap := by norm_num [ThirtyThreePosCap, ThirtyThreeCap]

/-- The thirty-three-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_thirtythree_two_thirtyThreeCap :
    MenuMeanBound (Fin 33) 33 2 ThirtyThreeCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_thirtyThreeCap ht hcard hq

/-- The thirty-three-entry cap uniformly over all action types. -/
lemma universalMenuBound_thirtythree_two_thirtyThreeCap :
    UniversalMenuBound 33 2 ThirtyThreeCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_thirtyThreeCap ht hcard hq

/-- Upper bound for the sharp thirty-three-entry exponent-two constant. -/
lemma sharpMenuConstant_thirtythree_two_le_thirtyThreeCap :
    sharpMenuConstant 33 2 ≤ ThirtyThreeCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_thirtythree_two_thirtyThreeCap


/-! ## A matching symmetric thirty-three-entry witness -/

/-- Expansion of a finite sum over `Fin 33`. -/
lemma sum_univ_thirtythree {M : Type} [AddCommMonoid M] (f : Fin 33 → M) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 := by
  rw [Fin.sum_univ_castSucc,
    SafeAgents.Rough.Cap4.ThirtyTwoTwoMergeM1.sum_univ_thirtytwo (fun i : Fin 32 => f i.castSucc)]
  rfl

/-- The symmetric thirty-three-entry menu `(1, r, ..., r)`. -/
noncomputable def ThirtyThreeQOfTwo (r : ℝ) : Fin 33 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma ThirtyThreeQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < ThirtyThreeQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [ThirtyThreeQOfTwo, hr]

noncomputable def symDenThirtyThree (r : ℝ) : ℝ := (r ^ 2 + 32) * (r + 32)
noncomputable def symZeroThirtyThree (r : ℝ) : ℝ :=
  (r ^ 3 + 64 * r ^ 2 - 32 * r) / symDenThirtyThree r
noncomputable def symOtherThirtyThree (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 32) / symDenThirtyThree r
noncomputable def symValueThirtyThree (r : ℝ) : ℝ :=
  (r ^ 3 + 96 * r ^ 2 - 96 * r - 1024) / symDenThirtyThree r

lemma symDenThirtyThree_pos {r : ℝ} (hr : 0 < r) : 0 < symDenThirtyThree r := by
  unfold symDenThirtyThree
  positivity

set_option maxHeartbeats 8000000 in
/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_ThirtyThreeQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 33) :
    menuCoeff (Finset.univ : Finset (Fin 33)) 2 (ThirtyThreeQOfTwo r) a =
      if a = 0 then symZeroThirtyThree r else symOtherThirtyThree r := by
  fin_cases a <;>
    norm_num [ThirtyThreeQOfTwo, symZeroThirtyThree, symOtherThirtyThree,
      symDenThirtyThree, menuCoeff, menuDenWeight, menuNumWeight,
      sum_univ_thirtythree, Real.rpow_neg, Real.rpow_neg_one,
      Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- In the one-positive/32-negative sign regime, the absolute sum is
`symValueThirtyThree`. -/
lemma coeffSum_ThirtyThreeQOfTwo_of_seven_le {r : ℝ} (hr : 7 ≤ r) :
    (∑ a : Fin 33, |menuCoeff (Finset.univ : Finset (Fin 33)) 2
      (ThirtyThreeQOfTwo r) a|) = symValueThirtyThree r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenThirtyThree_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 64 * r ^ 2 - 32 * r := by
    rw [show r ^ 3 + 64 * r ^ 2 - 32 * r =
      r * ((r - 7) * (r + 71) + 465) by ring]
    have hfac : 0 ≤ (r - 7) * (r + 71) :=
      mul_nonneg (by linarith) (by linarith)
    exact mul_nonneg hr0.le (by linarith)
  have hotherNum : -r ^ 2 + 2 * r + 32 ≤ 0 := by
    have hnon : 0 ≤ (r - 7) * (r + 5) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hnon]
  have hzero : 0 ≤ symZeroThirtyThree r := div_nonneg hzeroNum hD.le
  have hother : symOtherThirtyThree r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0abs : |menuCoeff (Finset.univ : Finset (Fin 33)) 2
      (ThirtyThreeQOfTwo r) 0| = symZeroThirtyThree r := by
    rw [menuCoeff_ThirtyThreeQOfTwo_apply hr0 0]
    simp [abs_of_nonneg hzero]
  have hotherAbs : ∀ a ∈ (Finset.univ.erase (0 : Fin 33)),
      |menuCoeff (Finset.univ : Finset (Fin 33)) 2 (ThirtyThreeQOfTwo r) a| =
        -symOtherThirtyThree r := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    rw [menuCoeff_ThirtyThreeQOfTwo_apply hr0 a]
    simp [ha0, abs_of_nonpos hother]
  have hsplit : (∑ a : Fin 33, |menuCoeff (Finset.univ : Finset (Fin 33)) 2
      (ThirtyThreeQOfTwo r) a|) =
      |menuCoeff (Finset.univ : Finset (Fin 33)) 2 (ThirtyThreeQOfTwo r) 0| +
        ∑ a ∈ (Finset.univ.erase (0 : Fin 33)),
          |menuCoeff (Finset.univ : Finset (Fin 33)) 2 (ThirtyThreeQOfTwo r) a| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 33))]
  rw [hsplit, h0abs, Finset.sum_congr rfl hotherAbs, Finset.sum_const]
  simp only [nsmul_eq_mul]
  have hcard : ((Finset.univ.erase (0 : Fin 33)).card : ℝ) = 32 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    norm_num
  rw [hcard]
  unfold symValueThirtyThree symZeroThirtyThree symOtherThirtyThree
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime lower-bounds every sharp
constant with budget at least 33. -/
theorem ThirtyThreeQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 33 ≤ K)
    {r : ℝ} (hr : 7 ≤ r) :
    symValueThirtyThree r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h33 : MenuMeanBound (Fin 33) 33 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 33))) (by exact ⟨0, by simp⟩) (by simp)
    (q := ThirtyThreeQOfTwo r) (fun a _ => ThirtyThreeQOfTwo_pos (by linarith) a) h33
  rwa [coeffSum_ThirtyThreeQOfTwo_of_seven_le hr] at hle

/-- The rational symmetric ratio `32 / scalarCenterThirtyThree`. -/
noncomputable def witnessRThirtyThree : ℝ := (800000000000000000000000000000000000000000000 / 37063086274588413849540828654271057943178153)

/-- Exact absolute-coefficient-sum value at `witnessRThirtyThree`. -/
noncomputable def witnessValueThirtyThree : ℝ := (2569847211813213130752761699915650963533664027396761426727365539064200476089255273651242327548501789571722249158558401314557479012423 / 1326516071943980773729652462113247145160586188033112600866630192718451919169721211524187222451498210428277750841441598685442520987577)

lemma witnessRThirtyThree_eq_32_div_scalarCenterThirtyThree :
    witnessRThirtyThree = 32 / scalarCenterThirtyThree := by
  norm_num [witnessRThirtyThree, scalarCenterThirtyThree]

lemma witnessRThirtyThree_seven_le : 7 ≤ witnessRThirtyThree := by
  norm_num [witnessRThirtyThree]

lemma symValueThirtyThree_witnessRThirtyThree :
    symValueThirtyThree witnessRThirtyThree = witnessValueThirtyThree := by
  norm_num [symValueThirtyThree, symDenThirtyThree, witnessRThirtyThree,
    witnessValueThirtyThree]

lemma coeffSum_witnessRThirtyThree :
    (∑ a : Fin 33, |menuCoeff (Finset.univ : Finset (Fin 33)) 2
      (ThirtyThreeQOfTwo witnessRThirtyThree) a|) = witnessValueThirtyThree := by
  rw [coeffSum_ThirtyThreeQOfTwo_of_seven_le witnessRThirtyThree_seven_le]
  exact symValueThirtyThree_witnessRThirtyThree

theorem witnessValueThirtyThree_le_sharpMenuConstant {K : ℕ} (hK : 33 ≤ K) :
    witnessValueThirtyThree ≤ sharpMenuConstant K 2 := by
  have h := ThirtyThreeQOfTwo_le_sharpMenuConstant hK
    (r := witnessRThirtyThree) witnessRThirtyThree_seven_le
  rwa [symValueThirtyThree_witnessRThirtyThree] at h

/-- Near-optimal exact rational bracket for the thirty-three-entry sharp constant. -/
theorem sharpMenuConstant_thirtythree_two_bracket :
    witnessValueThirtyThree ≤ sharpMenuConstant 33 2 ∧
      sharpMenuConstant 33 2 ≤ ThirtyThreeCap :=
  ⟨witnessValueThirtyThree_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_thirtythree_two_le_thirtyThreeCap⟩

lemma thirtythree_two_bracket_width_lt_1e43 :
    0 < ThirtyThreeCap - witnessValueThirtyThree ∧
      ThirtyThreeCap - witnessValueThirtyThree < 1 / 10 ^ 43 := by
  constructor <;> norm_num [ThirtyThreeCap, witnessValueThirtyThree]

lemma thirtythree_two_bracket_width_lt_1e34 :
    0 < ThirtyThreeCap - witnessValueThirtyThree ∧
      ThirtyThreeCap - witnessValueThirtyThree < 1 / 10 ^ 34 := by
  have h := thirtythree_two_bracket_width_lt_1e43
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

lemma thirtythree_two_bracket_width_lt_1e20 :
    0 < ThirtyThreeCap - witnessValueThirtyThree ∧
      ThirtyThreeCap - witnessValueThirtyThree < 1 / 10 ^ 20 := by
  have h := thirtythree_two_bracket_width_lt_1e34
  exact ⟨h.1, lt_trans h.2 (by norm_num)⟩

end SafeAgents.Rough.Cap4.ThirtyThreeTwoMergeM1
