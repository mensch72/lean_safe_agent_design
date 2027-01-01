import Trial.Rules.RoughCapFourFiveTwoSymmetricMax

/-!
# General cardinality merge and a near-optimal seven-entry exponent-two cap

For a menu with at most `K = m + 1` entries there are at most `m` negative
coefficients.  Cauchy--Schwarz gives `R² ≤ m * C` for their normalized
weights.  Merging all nonnegative coefficients therefore reduces the absolute
coefficient sum to the scalar envelope `2 / (1 + Y) - 1 / (1 + X)`, with
`X² ≤ m * Y`.

At `m = 6` the scalar envelope is `12 / (6 + X²) - 1 / (1 + X)` after the
Cauchy comparison.  The exact square-plus-linear certificate below bounds its
maximum by `2524876071 / 2000000000`, giving the absolute-coefficient cap
`1524876071 / 1000000000`.
-/

namespace SafeAgents.Rough.Cap4.SevenTwoMergeM7

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

/-- Cauchy--Schwarz with a uniform cardinality bound. -/
lemma sq_sum_le_of_card_le (m : ℕ) {A : Type} [DecidableEq A] {N : Finset A}
    (hN : N.card ≤ m) (p : A → ℝ) :
    (∑ a ∈ N, p a) ^ 2 ≤ (m : ℝ) * (∑ a ∈ N, p a ^ 2) := by
  classical
  have hcheb : (∑ a ∈ N, p a) ^ 2 ≤
      (N.card : ℝ) * (∑ a ∈ N, p a ^ 2) := by
    exact sq_sum_le_card_mul_sum_sq
  have hcardR : (N.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hN
  have hC : 0 ≤ ∑ a ∈ N, p a ^ 2 :=
    sum_nonneg fun a _ => sq_nonneg (p a)
  exact hcheb.trans (mul_le_mul_of_nonneg_right hcardR hC)

/-- The negative-weight Cauchy bound in cardinality `K`: if the negative set
has at most `K - 1` entries, then `R² ≤ (K - 1) * C`. -/
lemma sq_sum_le_card_sub_one_mul_sum_sq (K : ℕ) {A : Type} [DecidableEq A]
    {N : Finset A} (hN : N.card + 1 ≤ K) (p : A → ℝ) :
    (∑ a ∈ N, p a) ^ 2 ≤
      ((K - 1 : ℕ) : ℝ) * (∑ a ∈ N, p a ^ 2) := by
  exact sq_sum_le_of_card_le (K - 1) (by omega) p

variable {A : Type} [DecidableEq A]

omit [DecidableEq A] in
/-- The general-`K` form of the normalized nonnegative-coefficient merge.
This is the `K = m + 1` reindexing of the repository's parameterized merge;
the scalar hypothesis contains precisely the negative-weight Cauchy bound
`X² ≤ (K - 1) * Y`. -/
lemma sum_abs_normalized_two_le_of_scalar_of_card_le
    (K : ℕ) (hK : 1 ≤ K) {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ K) {p : A → ℝ} (hp : ∀ a ∈ t, 0 < p a)
    (hpsum : ∑ a ∈ t, p a = 1) {c : ℝ}
    (hscalar : ∀ {X Y : ℝ}, 0 ≤ X →
      X ^ 2 ≤ ((K - 1 : ℕ) : ℝ) * Y →
        2 / (1 + Y) - 1 / (1 + X) ≤ c) :
    (∑ a ∈ t, |2 * ((p a) ^ 2 / (∑ b ∈ t, (p b) ^ 2)) - p a|) ≤
      2 * c - 1 := by
  refine SafeAgents.Rough.Cap4.SixTwoMergedNearOptimal.M7.sum_abs_normalized_two_le_of_scalar_of_card_le_succ
    (K - 1) ht (by omega) hp hpsum ?_
  intro X Y hX hXY
  exact hscalar hX hXY

/-- Positive scalar cap for the seven-entry envelope. -/
noncomputable def sevenPosCap : ℝ := 2524876071 / 2000000000

/-- Absolute-coefficient cap for seven entries at exponent two. -/
noncomputable def sevenCap : ℝ := 1524876071 / 1000000000

/-- Center of the square in the exact scalar certificate. -/
noncomputable def scalarCenter : ℝ :=
  318834194528840431 / 500000000000000000

/-- Linear factor multiplying the square in the scalar certificate. -/
noncomputable def scalarSquareLinear : ℝ :=
  1936235846132428323609226601 / 500000000000000000000000000

/-- Remaining nonnegative linear coefficient in the scalar certificate. -/
noncomputable def scalarLinearCoeff : ℝ :=
  118529100023432686331916395748515093 /
    500000000000000000000000000000000000000000000

/-- Remaining positive constant in the scalar certificate. -/
noncomputable def scalarConstant : ℝ :=
  17701442064385978224044538119751648530966222869291639 /
    125000000000000000000000000000000000000000000000000000000000000

/-- Exact square-plus-nonnegative-linear certificate for the `m = 6` scalar
envelope.  Every coefficient on the right is nonnegative on `X ≥ 0`. -/
lemma normalized_seven_le_sevenPosCap {X : ℝ} (hX : 0 ≤ X) :
    12 / (6 + X ^ 2) - 1 / (1 + X) ≤ sevenPosCap := by
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 6 + X ^ 2 := by positivity
  have hden : 0 < (6 + X ^ 2) * (1 + X) := mul_pos hXsqden hXden
  have hg : 12 / (6 + X ^ 2) - 1 / (1 + X) =
      (-X ^ 2 + 12 * X + 6) / ((6 + X ^ 2) * (1 + X)) := by
    field_simp [hXden.ne', hXsqden.ne']
    ring
  rw [hg, div_le_iff₀ hden]
  have hfac : 0 ≤ sevenPosCap * X + scalarSquareLinear := by
    have hmul : 0 ≤ sevenPosCap * X :=
      mul_nonneg (by norm_num [sevenPosCap]) hX
    have hq : 0 ≤ scalarSquareLinear := by norm_num [scalarSquareLinear]
    linarith
  have hprod : 0 ≤ (sevenPosCap * X + scalarSquareLinear) *
      (X - scalarCenter) ^ 2 := mul_nonneg hfac (sq_nonneg _)
  have hlin : 0 ≤ scalarLinearCoeff * X :=
    mul_nonneg (by norm_num [scalarLinearCoeff]) hX
  have hconst : 0 ≤ scalarConstant := by norm_num [scalarConstant]
  have hid : sevenPosCap * ((6 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 12 * X + 6) =
      (sevenPosCap * X + scalarSquareLinear) * (X - scalarCenter) ^ 2 +
        scalarLinearCoeff * X + scalarConstant := by
    simp only [sevenPosCap, scalarSquareLinear, scalarCenter,
      scalarLinearCoeff, scalarConstant]
    ring
  have hP : 0 ≤ sevenPosCap * ((6 + X ^ 2) * (1 + X)) -
      (-X ^ 2 + 12 * X + 6) := by
    rw [hid]
    exact add_nonneg (add_nonneg hprod hlin) hconst
  linarith

/-- Cauchy reduction for the seven-entry scalar envelope. -/
lemma normalized_seven_le_sevenPosCap_of_sq_sum_le {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ^ 2 ≤ 6 * Y) :
    2 / (1 + Y) - 1 / (1 + X) ≤ sevenPosCap := by
  have hY : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXsqden : 0 < 6 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 12 / (6 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  exact (sub_le_sub_right hcompare (1 / (1 + X))).trans
    (normalized_seven_le_sevenPosCap hX)

/-- Seven-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_sevenCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 7) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) ≤ sevenCap := by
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
  have hbound := sum_abs_normalized_two_le_of_scalar_of_card_le
    (A := A) (t := t) 7 (by norm_num) ht hcard hp hpsum
    (c := sevenPosCap)
    (fun hX hXY => normalized_seven_le_sevenPosCap_of_sq_sum_le hX hXY)
  have hsumEq : (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 2 q a|) =
      ∑ a ∈ t, |2 * ((p a) ^ 2 / (∑ b ∈ t, (p b) ^ 2)) - p a| := by
    apply sum_congr rfl
    intro a ha
    rw [SafeAgents.Rough.Cap4.FiveTwoMergedPositive.M10.menuCoeff_two_eq_normalized_p
      ht hq ha]
    dsimp [p, Z1]
    ring
  rw [hsumEq]
  calc
    (∑ a ∈ t, |2 * ((p a) ^ 2 / (∑ b ∈ t, (p b) ^ 2)) - p a|) ≤
        2 * sevenPosCap - 1 := hbound
    _ = sevenCap := by norm_num [sevenPosCap, sevenCap]

/-- The seven-entry cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_seven_two_sevenCap :
    MenuMeanBound (Fin 7) 7 2 sevenCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_sevenCap ht hcard hq

/-- The seven-entry cap uniformly over all action types. -/
lemma universalMenuBound_seven_two_sevenCap :
    UniversalMenuBound 7 2 sevenCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_sevenCap ht hcard hq

/-- Upper bound for the sharp seven-entry exponent-two constant. -/
lemma sharpMenuConstant_seven_two_le_sevenCap :
    sharpMenuConstant 7 2 ≤ sevenCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_seven_two_sevenCap

/-- Exact rational form of the positive scalar cap. -/
lemma sevenPosCap_eq_explicit :
    sevenPosCap = 2524876071 / 2000000000 := by rfl

/-- Exact rational form of the absolute-coefficient cap. -/
lemma sevenCap_eq_explicit :
    sevenCap = 1524876071 / 1000000000 := by rfl

/-! ## A matching symmetric seven-entry witness -/

/-- The symmetric seven-entry menu `(1, r, r, r, r, r, r)`. -/
noncomputable def sevenQOfTwo (r : ℝ) : Fin 7 → ℝ :=
  fun i => if i = 0 then 1 else r

lemma sevenQOfTwo_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < sevenQOfTwo r i := by
  intro i
  fin_cases i <;> norm_num [sevenQOfTwo, hr]

/-- Common denominator of the exponent-two symmetric coefficients. -/
noncomputable def symDenSevenTwo (r : ℝ) : ℝ := (r ^ 2 + 6) * (r + 6)

/-- Distinguished exponent-two coefficient on the seven-entry symmetric menu. -/
noncomputable def symZeroSevenTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 12 * r ^ 2 - 6 * r) / symDenSevenTwo r

/-- Common value of the other six exponent-two coefficients. -/
noncomputable def symOtherSevenTwo (r : ℝ) : ℝ :=
  (-r ^ 2 + 2 * r + 6) / symDenSevenTwo r

/-- Absolute coefficient sum in the one-positive/six-negative sign regime. -/
noncomputable def symValueSevenTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 18 * r ^ 2 - 18 * r - 36) / symDenSevenTwo r

lemma symDenSevenTwo_pos {r : ℝ} (hr : 0 < r) : 0 < symDenSevenTwo r := by
  unfold symDenSevenTwo
  positivity

/-- Exact formula for the exponent-two coefficients of the symmetric menu. -/
lemma menuCoeff_sevenQOfTwo_apply {r : ℝ} (hr : 0 < r) (a : Fin 7) :
    menuCoeff (Finset.univ : Finset (Fin 7)) 2 (sevenQOfTwo r) a =
      if a = 0 then symZeroSevenTwo r else symOtherSevenTwo r := by
  fin_cases a <;>
    norm_num [sevenQOfTwo, symZeroSevenTwo, symOtherSevenTwo, symDenSevenTwo,
      menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_seven,
      Real.rpow_neg, Real.rpow_neg_one, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- On `r ≥ 4`, the distinguished coefficient is nonnegative and all six
other coefficients are nonpositive; their absolute sum is `symValueSevenTwo`. -/
lemma coeffSum_sevenQOfTwo_of_four_le {r : ℝ} (hr : 4 ≤ r) :
    (∑ a : Fin 7, |menuCoeff (Finset.univ : Finset (Fin 7)) 2
      (sevenQOfTwo r) a|) = symValueSevenTwo r := by
  have hr0 : 0 < r := by linarith
  have hD := symDenSevenTwo_pos hr0
  have hzeroNum : 0 ≤ r ^ 3 + 12 * r ^ 2 - 6 * r := by
    rw [show r ^ 3 + 12 * r ^ 2 - 6 * r = r * (r ^ 2 + 12 * r - 6) by ring]
    exact mul_nonneg hr0.le (by nlinarith)
  have hotherNum : -r ^ 2 + 2 * r + 6 ≤ 0 := by
    have hnon : 0 ≤ (r - 4) * r := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hzero : 0 ≤ symZeroSevenTwo r := div_nonneg hzeroNum hD.le
  have hother : symOtherSevenTwo r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hotherNum hD.le
  have h0 : menuCoeff (Finset.univ : Finset (Fin 7)) 2 (sevenQOfTwo r) 0 =
      symZeroSevenTwo r := by
    simpa using menuCoeff_sevenQOfTwo_apply hr0 0
  have h1 : menuCoeff (Finset.univ : Finset (Fin 7)) 2 (sevenQOfTwo r) 1 =
      symOtherSevenTwo r := by
    simpa using menuCoeff_sevenQOfTwo_apply hr0 1
  have h2 : menuCoeff (Finset.univ : Finset (Fin 7)) 2 (sevenQOfTwo r) 2 =
      symOtherSevenTwo r := by
    simpa using menuCoeff_sevenQOfTwo_apply hr0 2
  have h3 : menuCoeff (Finset.univ : Finset (Fin 7)) 2 (sevenQOfTwo r) 3 =
      symOtherSevenTwo r := by
    simpa using menuCoeff_sevenQOfTwo_apply hr0 3
  have h4 : menuCoeff (Finset.univ : Finset (Fin 7)) 2 (sevenQOfTwo r) 4 =
      symOtherSevenTwo r := by
    simpa using menuCoeff_sevenQOfTwo_apply hr0 4
  have h5 : menuCoeff (Finset.univ : Finset (Fin 7)) 2 (sevenQOfTwo r) 5 =
      symOtherSevenTwo r := by
    simpa using menuCoeff_sevenQOfTwo_apply hr0 5
  have h6 : menuCoeff (Finset.univ : Finset (Fin 7)) 2 (sevenQOfTwo r) 6 =
      symOtherSevenTwo r := by
    simpa using menuCoeff_sevenQOfTwo_apply hr0 6
  rw [Fin.sum_univ_seven, h0, h1, h2, h3, h4, h5, h6,
    abs_of_nonneg hzero, abs_of_nonpos hother]
  unfold symValueSevenTwo symZeroSevenTwo symOtherSevenTwo
  field_simp [hD.ne']
  ring

/-- Every point in the symmetric sign regime gives a lower bound for the
sharp constant at every budget at least seven. -/
theorem sevenQOfTwo_le_sharpMenuConstant {K : ℕ} (hK : 7 ≤ K)
    {r : ℝ} (hr : 4 ≤ r) :
    symValueSevenTwo r ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_lowerBound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd
  have h7 : MenuMeanBound (Fin 7) 7 2 d :=
    SafeAgents.Rough.MenuNormalize.menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (SafeAgents.Rough.MenuNormalize.menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := SafeAgents.Rough.Cap3.Bridge.coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 7))) (by exact ⟨0, by simp⟩) (by simp)
    (q := sevenQOfTwo r) (fun a _ => sevenQOfTwo_pos (by linarith) a) h7
  rwa [coeffSum_sevenQOfTwo_of_four_le hr] at hle

/-- The rational symmetric ratio `6 / scalarCenter`. -/
noncomputable def witnessR : ℝ := 3000000000000000000 / 318834194528840431

/-- Exact absolute-coefficient-sum value at `witnessR`. -/
noncomputable def witnessValue : ℝ :=
  1999859842265388754604075058871491672138339323578217009 /
    1311490081306799369971257511668242566861660676421782991

lemma witnessR_eq_six_div_scalarCenter : witnessR = 6 / scalarCenter := by
  norm_num [witnessR, scalarCenter]

lemma witnessR_four_le : 4 ≤ witnessR := by
  norm_num [witnessR]

lemma symValue_witnessR : symValueSevenTwo witnessR = witnessValue := by
  norm_num [symValueSevenTwo, symDenSevenTwo, witnessR, witnessValue]

/-- Exact rational absolute-coefficient-sum certificate at `witnessR`. -/
lemma coeffSum_witnessR :
    (∑ a : Fin 7, |menuCoeff (Finset.univ : Finset (Fin 7)) 2
      (sevenQOfTwo witnessR) a|) = witnessValue := by
  rw [coeffSum_sevenQOfTwo_of_four_le witnessR_four_le]
  exact symValue_witnessR

/-- The symmetric witness lower-bounds every sharp constant with `K ≥ 7`. -/
theorem witnessValue_le_sharpMenuConstant {K : ℕ} (hK : 7 ≤ K) :
    witnessValue ≤ sharpMenuConstant K 2 := by
  have h := sevenQOfTwo_le_sharpMenuConstant hK (r := witnessR) witnessR_four_le
  rwa [symValue_witnessR] at h

/-- Near-optimal exact rational bracket for the seven-entry sharp constant. -/
theorem sharpMenuConstant_seven_two_bracket :
    witnessValue ≤ sharpMenuConstant 7 2 ∧
      sharpMenuConstant 7 2 ≤ sevenCap :=
  ⟨witnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_seven_two_le_sevenCap⟩

/-- Exact width of the seven-entry witness/cap bracket. -/
lemma seven_two_bracket_width :
    sevenCap - witnessValue =
      73194014262971478450414708692624609219033777130708361 /
        1311490081306799369971257511668242566861660676421782991000000000 := by
  norm_num [sevenCap, witnessValue]

/-- The bracket width is positive and below `10⁻¹⁰`. -/
lemma seven_two_bracket_width_lt :
    0 < sevenCap - witnessValue ∧ sevenCap - witnessValue < 1 / 10 ^ 10 := by
  constructor <;> norm_num [sevenCap, witnessValue]

/-! ## Five/six/seven separation and explicit gaps -/

/-- The existing near-optimal universal five-entry cap. -/
noncomputable def fiveCapNearOptimal : ℝ := 11182612598799 / 7812500000000

/-- The existing near-optimal universal six-entry cap. -/
noncomputable def sixCapNearOptimal : ℝ :=
  926291500733002345204558824554588207043 /
    625000000000000000000000000000000000000

lemma sharpMenuConstant_five_two_le_fiveCapNearOptimal :
    sharpMenuConstant 5 2 ≤ fiveCapNearOptimal := by
  simpa [fiveCapNearOptimal] using
    SafeAgents.Rough.Cap4.FiveTwoNearOptimal.M9.sharpMenuConstant_five_two_le_nearOptimal

lemma sharpMenuConstant_six_two_le_sixCapNearOptimal :
    sharpMenuConstant 6 2 ≤ sixCapNearOptimal := by
  simpa [sixCapNearOptimal] using
    SafeAgents.Rough.Cap4.SixTwoMergedNearOptimal.M7.sharpMenuConstant_six_two_le_nearOptimal

lemma fiveCapNearOptimal_lt_witnessValue :
    fiveCapNearOptimal < witnessValue := by
  norm_num [fiveCapNearOptimal, witnessValue]

lemma sixCapNearOptimal_lt_witnessValue :
    sixCapNearOptimal < witnessValue := by
  norm_num [sixCapNearOptimal, witnessValue]

/-- The existing strict five/six separation at exponent two. -/
theorem sharpMenuConstant_five_two_lt_six :
    sharpMenuConstant 5 2 < sharpMenuConstant 6 2 :=
  SafeAgents.Rough.Cap4.FiveTwoNearOptimal.M9.sharpMenuConstant_five_two_lt_of_six_le_nearOptimal
    (K := 6) (by norm_num)

/-- Strict six/seven separation at exponent two. -/
theorem sharpMenuConstant_six_two_lt_seven :
    sharpMenuConstant 6 2 < sharpMenuConstant 7 2 :=
  (sharpMenuConstant_six_two_le_sixCapNearOptimal.trans_lt
    sixCapNearOptimal_lt_witnessValue).trans_le
      (witnessValue_le_sharpMenuConstant (K := 7) (by norm_num))

/-- Strict six-versus-`K` separation for every `K ≥ 7`. -/
theorem sharpMenuConstant_six_two_lt_of_seven_le {K : ℕ} (hK : 7 ≤ K) :
    sharpMenuConstant 6 2 < sharpMenuConstant K 2 :=
  (sharpMenuConstant_six_two_le_sixCapNearOptimal.trans_lt
    sixCapNearOptimal_lt_witnessValue).trans_le
      (witnessValue_le_sharpMenuConstant hK)

/-- Strict five-versus-`K` separation for every `K ≥ 7`. -/
theorem sharpMenuConstant_five_two_lt_of_seven_le {K : ℕ} (hK : 7 ≤ K) :
    sharpMenuConstant 5 2 < sharpMenuConstant K 2 :=
  (sharpMenuConstant_five_two_le_fiveCapNearOptimal.trans_lt
    fiveCapNearOptimal_lt_witnessValue).trans_le
      (witnessValue_le_sharpMenuConstant hK)

/-- The full strict five/six/seven chain. -/
theorem sharpMenuConstant_five_six_seven_chain :
    sharpMenuConstant 5 2 < sharpMenuConstant 6 2 ∧
      sharpMenuConstant 6 2 < sharpMenuConstant 7 2 :=
  ⟨sharpMenuConstant_five_two_lt_six, sharpMenuConstant_six_two_lt_seven⟩

/-- Exact five-cap/seven-witness gap. -/
lemma five_seven_gap_certificate :
    witnessValue - fiveCapNearOptimal =
      958019511277010132681156552943072612050786151176921465572774772191 /
        10246016260209370077900449309908145053606724034545179617187500000000 := by
  norm_num [witnessValue, fiveCapNearOptimal]

/-- Exact six-cap/seven-witness gap. -/
lemma six_seven_gap_certificate :
    witnessValue - sixCapNearOptimal =
      35090285805745517707414362344663851740759949858917369341571382861381206423622202192076194387 /
        819681300816749606232035944792651604288537922763614369375000000000000000000000000000000000000 := by
  norm_num [witnessValue, sixCapNearOptimal]

/-- The five-cap/seven-witness gap lower-bounds the actual sharp-constant
difference at every budget `K ≥ 7`. -/
theorem separation_gap_five_seven_le_sharpConstant_sub {K : ℕ} (hK : 7 ≤ K) :
    witnessValue - fiveCapNearOptimal ≤
      sharpMenuConstant K 2 - sharpMenuConstant 5 2 := by
  have h5 := sharpMenuConstant_five_two_le_fiveCapNearOptimal
  have h7 := witnessValue_le_sharpMenuConstant hK
  linarith

/-- The six-cap/seven-witness gap lower-bounds the actual sharp-constant
difference at every budget `K ≥ 7`. -/
theorem separation_gap_six_seven_le_sharpConstant_sub {K : ℕ} (hK : 7 ≤ K) :
    witnessValue - sixCapNearOptimal ≤
      sharpMenuConstant K 2 - sharpMenuConstant 6 2 := by
  have h6 := sharpMenuConstant_six_two_le_sixCapNearOptimal
  have h7 := witnessValue_le_sharpMenuConstant hK
  linarith

/-- The existing high-precision five/six gap, re-exported with the local name
of the five-entry cap. -/
theorem separation_gap_five_six_le_sharpConstant_sub {K : ℕ} (hK : 6 ≤ K) :
    (SafeAgents.Rough.Cap4.SixTwoMergedNearOptimal.M7.nearWitnessValue -
      fiveCapNearOptimal : ℝ) ≤
        sharpMenuConstant K 2 - sharpMenuConstant 5 2 := by
  simpa [fiveCapNearOptimal] using
    SafeAgents.Rough.Cap4.FiveSymmetricTwoMax.separation_gap_le_sharpConstant_sub_of_six_le hK

end SafeAgents.Rough.Cap4.SevenTwoMergeM7
