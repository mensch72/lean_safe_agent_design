import Trial.Power.OwnReference.SwitchSteerOwn
import Mathlib.Topology.Order.LeftRightLim

/-!
# Infinite-strength limits and floor statics for own-reference steerability

The shortfall is nonnegative and monotone on the unit interval.  Consequently a
positive shortfall at `1/2` gives a quantitative lower bound for *every* fixed
point, while a zero shortfall at `1` makes the scalar map constantly `1/2` on
the unit interval.  These two regimes are proved separately below.
-/

namespace SafeAgents.Constrained.SwitchOwn

open SafeAgents.FunctionalRules
open Filter Set
open scoped Topology

variable {κ : ℕ} {ε : ℝ}

/-- At a point of positive shortfall, the scalar policy tends to one as the
strength tends to infinity. -/
theorem tendsto_scalarNext_atTop_of_pos {x : ℝ}
    (hx : 0 < scalarShortfall κ ε x) :
    Tendsto (fun b : ℝ => scalarNext b κ ε x) atTop (𝓝 1) := by
  simpa only [scalarNext, strengthLogistic] using
    (tendsto_strengthLogistic_atTop_of_pos hx)

/-- At a point of zero shortfall, the scalar policy remains at one half for
every strength, hence also in the infinite-strength limit. -/
theorem tendsto_scalarNext_atTop_of_eq_zero {x : ℝ}
    (hx : scalarShortfall κ ε x = 0) :
    Tendsto (fun b : ℝ => scalarNext b κ ε x) atTop (𝓝 (1 / 2)) := by
  have h : (fun b : ℝ => scalarNext b κ ε x) = fun _ => (1 / 2 : ℝ) := by
    funext b
    change logistic (b * scalarShortfall κ ε x) = 1 / 2
    rw [hx, mul_zero, logistic_zero]
  rw [h]
  exact tendsto_const_nhds

/-- The least fixed point, totalized arbitrarily below zero strength.  The
value on negative strengths is irrelevant to all limits at `atTop`. -/
noncomputable def leastTotal (b : ℝ) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) : ℝ :=
  if hb : 0 ≤ b then least hb κ hε else 1 / 2

/-- The greatest fixed point, totalized arbitrarily below zero strength. -/
noncomputable def greatestTotal (b : ℝ) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) : ℝ :=
  if hb : 0 ≤ b then greatest hb κ hε else 1 / 2

theorem leastTotal_of_nonneg {b : ℝ} (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    leastTotal b κ hε = least hb κ hε := by
  rw [leastTotal, dite_eq_left hb]

theorem greatestTotal_of_nonneg {b : ℝ} (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    greatestTotal b κ hε = greatest hb κ hε := by
  rw [greatestTotal, dite_eq_left hb]

/-- Every scalar fixed point lies in the closed unit interval. -/
theorem scalarFixedPoint_mem {b x : ℝ} (hx : ScalarFixedPoint b κ ε x) :
    x ∈ Icc (0 : ℝ) 1 :=
  (fixedUnit hx).property

/-- **A uniform lower bound for all fixed points.**  If the shortfall at `1/2`
is positive, every nonnegative-strength fixed point is at least the logistic of
`b` times that shortfall. -/
theorem logistic_mul_half_shortfall_le_of_fixedPoint {b x : ℝ}
    (hb : 0 ≤ b) {ε : ℝ} (hε : 0 < ε) (hx : ScalarFixedPoint b κ ε x) :
    logistic (b * scalarShortfall κ ε (1 / 2)) ≤ x := by
  have hshort : scalarShortfall κ ε (1 / 2) ≤ scalarShortfall κ ε x :=
    scalarShortfall_monotoneOn κ hε (by norm_num) (scalarFixedPoint_mem hx)
      (half_le_of_scalarFixedPoint hb κ ε hx)
  conv_rhs => rw [hx]
  change logistic (b * scalarShortfall κ ε (1 / 2)) ≤
    logistic (b * scalarShortfall κ ε x)
  exact strictMono_logistic.monotone (mul_le_mul_of_nonneg_left hshort hb)

/-- If the shortfall at `1/2` is positive, the least fixed point tends to one. -/
theorem tendsto_leastTotal_atTop_of_half_pos {ε : ℝ} (hε : 0 < ε)
    (hpos : 0 < scalarShortfall κ ε (1 / 2)) :
    Tendsto (fun b : ℝ => leastTotal b κ hε) atTop (𝓝 1) := by
  have hlow : Tendsto (fun b : ℝ => logistic (b * scalarShortfall κ ε (1 / 2)))
      atTop (𝓝 1) :=
    tendsto_logistic_atTop.comp ((tendsto_mul_const_atTop_of_pos hpos).2 tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    rw [leastTotal_of_nonneg hb]
    exact logistic_mul_half_shortfall_le_of_fixedPoint hb hε (least_fixedPoint hb κ hε)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    rw [leastTotal_of_nonneg hb]
    exact (least_mem hb κ hε).2

/-- If the shortfall at `1/2` is positive, the greatest fixed point also tends
to one; indeed the lower bound applies to every fixed point. -/
theorem tendsto_greatestTotal_atTop_of_half_pos {ε : ℝ} (hε : 0 < ε)
    (hpos : 0 < scalarShortfall κ ε (1 / 2)) :
    Tendsto (fun b : ℝ => greatestTotal b κ hε) atTop (𝓝 1) := by
  have hlow : Tendsto (fun b : ℝ => logistic (b * scalarShortfall κ ε (1 / 2)))
      atTop (𝓝 1) :=
    tendsto_logistic_atTop.comp ((tendsto_mul_const_atTop_of_pos hpos).2 tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    rw [greatestTotal_of_nonneg hb]
    exact logistic_mul_half_shortfall_le_of_fixedPoint hb hε (greatest_fixedPoint hb κ hε)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    rw [greatestTotal_of_nonneg hb]
    exact (greatest_mem hb κ hε).2

/-- Zero shortfall at `1/2` makes `1/2` a fixed point at every real strength. -/
theorem scalarFixedPoint_half_of_shortfall_eq_zero (b : ℝ) (κ : ℕ) (ε : ℝ)
    (h : scalarShortfall κ ε (1 / 2) = 0) :
    ScalarFixedPoint b κ ε (1 / 2) := by
  change (1 / 2 : ℝ) = logistic (b * scalarShortfall κ ε (1 / 2))
  rw [h, mul_zero, logistic_zero]

/-- If the shortfall vanishes at `1/2`, the least fixed point is exactly `1/2`
for every nonnegative strength. -/
theorem least_eq_half_of_half_shortfall_eq_zero {b : ℝ} (hb : 0 ≤ b)
    {ε : ℝ} (hε : 0 < ε) (h : scalarShortfall κ ε (1 / 2) = 0) :
    least hb κ hε = 1 / 2 :=
  least_eq_half_of_fixedPoint hb κ hε (scalarFixedPoint_half_of_shortfall_eq_zero b κ ε h)

/-- In the zero-shortfall-at-`1/2` regime, the least selection has limit `1/2`. -/
theorem tendsto_leastTotal_atTop_of_half_eq_zero {ε : ℝ} (hε : 0 < ε)
    (h : scalarShortfall κ ε (1 / 2) = 0) :
    Tendsto (fun b : ℝ => leastTotal b κ hε) atTop (𝓝 (1 / 2)) := by
  refine Tendsto.congr' (f₁ := fun _ : ℝ => (1 / 2 : ℝ)) ?_ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
  rw [leastTotal_of_nonneg hb]
  exact (least_eq_half_of_half_shortfall_eq_zero hb hε h).symm

/-- If the shortfall vanishes at `1`, monotonicity forces it to vanish throughout
the unit interval. -/
theorem scalarShortfall_eq_zero_of_one_eq_zero {ε : ℝ} (hε : 0 < ε)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (h1 : scalarShortfall κ ε 1 = 0) :
    scalarShortfall κ ε x = 0 := by
  apply le_antisymm ?_ (scalarShortfall_nonneg κ ε x)
  rw [← h1]
  exact scalarShortfall_monotoneOn κ hε hx (by norm_num) hx.2

/-- **Degenerate regime.**  If the shortfall is zero at `1`, then `1/2` is the
unique scalar fixed point for every real strength. -/
theorem scalarFixedPoint_iff_half_of_one_shortfall_eq_zero {ε : ℝ} (hε : 0 < ε)
    (h1 : scalarShortfall κ ε 1 = 0) (b x : ℝ) :
    ScalarFixedPoint b κ ε x ↔ x = 1 / 2 := by
  constructor
  · intro hx
    have hzero : scalarShortfall κ ε x = 0 :=
      scalarShortfall_eq_zero_of_one_eq_zero hε (scalarFixedPoint_mem hx) h1
    rw [ScalarFixedPoint, scalarNext, hzero, mul_zero, logistic_zero] at hx
    exact hx
  · rintro rfl
    apply scalarFixedPoint_half_of_shortfall_eq_zero
    exact scalarShortfall_eq_zero_of_one_eq_zero hε (by norm_num) h1

/-- In the degenerate regime the greatest fixed point is `1/2` at every
nonnegative strength. -/
theorem greatest_eq_half_of_one_shortfall_eq_zero {b : ℝ} (hb : 0 ≤ b)
    {ε : ℝ} (hε : 0 < ε) (h1 : scalarShortfall κ ε 1 = 0) :
    greatest hb κ hε = 1 / 2 :=
  (scalarFixedPoint_iff_half_of_one_shortfall_eq_zero hε h1 b _).mp
    (greatest_fixedPoint hb κ hε)

/-- In the degenerate regime the greatest selection has limit `1/2`. -/
theorem tendsto_greatestTotal_atTop_of_one_eq_zero {ε : ℝ} (hε : 0 < ε)
    (h1 : scalarShortfall κ ε 1 = 0) :
    Tendsto (fun b : ℝ => greatestTotal b κ hε) atTop (𝓝 (1 / 2)) := by
  refine Tendsto.congr' (f₁ := fun _ : ℝ => (1 / 2 : ℝ)) ?_ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
  rw [greatestTotal_of_nonneg hb]
  exact (greatest_eq_half_of_one_shortfall_eq_zero hb hε h1).symm

/-- The least selection is also constant at `1/2` in the degenerate regime. -/
theorem tendsto_leastTotal_atTop_of_one_eq_zero {ε : ℝ} (hε : 0 < ε)
    (h1 : scalarShortfall κ ε 1 = 0) :
    Tendsto (fun b : ℝ => leastTotal b κ hε) atTop (𝓝 (1 / 2)) := by
  apply tendsto_leastTotal_atTop_of_half_eq_zero hε
  exact scalarShortfall_eq_zero_of_one_eq_zero hε (by norm_num) h1

/-- The shortfall without the outer maximum: the two `-1` terms cancel. -/
theorem scalarShortfall_eq_inv_pow_sub (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    scalarShortfall κ ε x = ε⁻¹ ^ κ - (max ε x)⁻¹ ^ κ := by
  rw [scalarShortfall_eq_sub κ hε, fullDeficit, measure_changeStop]
  ring

/-- Above the floor, the shortfall is strictly increasing when `κ` is positive. -/
theorem scalarShortfall_strictMonoOn {κ : ℕ} (hκ : 0 < κ) {ε : ℝ} (hε : 0 < ε) :
    StrictMonoOn (scalarShortfall κ ε) (Icc ε 1) := by
  intro x hx y hy hxy
  have hxε : ε ≤ x := hx.1
  have hyε : ε ≤ y := hy.1
  have hxpos : 0 < x := hε.trans_le hxε
  have hypos : 0 < y := hε.trans_le hyε
  rw [scalarShortfall_eq_of_le κ hε hxε, scalarShortfall_eq_of_le κ hε hyε]
  have hinv : y⁻¹ < x⁻¹ := (inv_lt_inv₀ hypos hxpos).2 hxy
  have hpow : y⁻¹ ^ κ < x⁻¹ ^ κ :=
    pow_lt_pow_left₀ hinv (inv_nonneg.2 hypos.le) (by omega)
  linarith

/-- Increasing the floor decreases the own-reference measure. -/
theorem measure_changeStop_antitone_floor (κ : ℕ) {ε₁ ε₂ x : ℝ}
    (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    measure changeStop κ ε₂ x ≤ measure changeStop κ ε₁ x := by
  have hε₂ : 0 < ε₂ := hε₁.trans_le hε
  have hmax : max ε₁ x ≤ max ε₂ x := max_le_max hε le_rfl
  have hpos₁ : 0 < max ε₁ x := hε₁.trans_le (le_max_left _ _)
  have hpos₂ : 0 < max ε₂ x := hε₂.trans_le (le_max_left _ _)
  simp only [measure_changeStop]
  have hinv : (max ε₂ x)⁻¹ ≤ (max ε₁ x)⁻¹ := (inv_le_inv₀ hpos₂ hpos₁).2 hmax
  have hpow : (max ε₂ x)⁻¹ ^ κ ≤ (max ε₁ x)⁻¹ ^ κ :=
    pow_le_pow_left₀ (inv_nonneg.2 hpos₂.le) hinv κ
  linarith

/-- Increasing the floor decreases the shortfall pointwise.  The middle case,
where the larger floor has reached `x` but the smaller one has not, is the kink. -/
theorem scalarShortfall_antitone_floor (κ : ℕ) {ε₁ ε₂ x : ℝ}
    (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    scalarShortfall κ ε₂ x ≤ scalarShortfall κ ε₁ x := by
  have hε₂ : 0 < ε₂ := hε₁.trans_le hε
  rcases le_total x ε₁ with hx₁ | hx₁
  · have hx₂ : x ≤ ε₂ := hx₁.trans hε
    rw [scalarShortfall_eq_zero_of_le κ hε₁ hx₁,
      scalarShortfall_eq_zero_of_le κ hε₂ hx₂]
  · have hε₁x : ε₁ ≤ x := hx₁
    rcases le_total x ε₂ with hx₂ | hx₂
    · rw [scalarShortfall_eq_zero_of_le κ hε₂ hx₂,
        scalarShortfall_eq_of_le κ hε₁ hε₁x]
      have hxpos : 0 < x := hε₁.trans_le hε₁x
      have hinv : x⁻¹ ≤ ε₁⁻¹ := (inv_le_inv₀ hxpos hε₁).2 hε₁x
      have hpow : x⁻¹ ^ κ ≤ ε₁⁻¹ ^ κ :=
        pow_le_pow_left₀ (inv_nonneg.2 hxpos.le) hinv κ
      linarith
    · have hε₂x : ε₂ ≤ x := hx₂
      rw [scalarShortfall_eq_of_le κ hε₁ hε₁x,
        scalarShortfall_eq_of_le κ hε₂ hε₂x]
      have hinv : ε₂⁻¹ ≤ ε₁⁻¹ := (inv_le_inv₀ hε₂ hε₁).2 hε
      have hpow : ε₂⁻¹ ^ κ ≤ ε₁⁻¹ ^ κ :=
        pow_le_pow_left₀ (inv_nonneg.2 hε₂.le) hinv κ
      linarith

/-- For nonnegative strength, increasing the floor decreases the scalar map. -/
theorem scalarNext_antitone_floor {b : ℝ} (hb : 0 ≤ b) (κ : ℕ)
    {ε₁ ε₂ x : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    scalarNext b κ ε₂ x ≤ scalarNext b κ ε₁ x := by
  change logistic (b * scalarShortfall κ ε₂ x) ≤
    logistic (b * scalarShortfall κ ε₁ x)
  exact strictMono_logistic.monotone
    (mul_le_mul_of_nonneg_left (scalarShortfall_antitone_floor κ hε₁ hε) hb)

/-- The order-homomorphism form of floor antitonicity. -/
theorem unitNext_antitone_floor {b : ℝ} (hb : 0 ≤ b) (κ : ℕ)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε : ε₁ ≤ ε₂) :
    unitNext hb κ hε₂ ≤ unitNext hb κ hε₁ := by
  rw [OrderHom.le_def]
  intro x
  change scalarNext b κ ε₂ x.val ≤ scalarNext b κ ε₁ x.val
  exact scalarNext_antitone_floor hb κ hε₁ hε

/-- **Floor comparative statics for the least fixed point.**  No uniqueness is
needed: a pointwise smaller monotone map has a smaller least fixed point. -/
theorem least_antitone_floor {b : ℝ} (hb : 0 ≤ b) (κ : ℕ)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε : ε₁ ≤ ε₂) :
    least hb κ hε₂ ≤ least hb κ hε₁ :=
  OrderHom.lfp.monotone' (unitNext_antitone_floor hb κ hε₁ hε₂ hε)

/-- **Floor comparative statics for the greatest fixed point.** -/
theorem greatest_antitone_floor {b : ℝ} (hb : 0 ≤ b) (κ : ℕ)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε : ε₁ ≤ ε₂) :
    greatest hb κ hε₂ ≤ greatest hb κ hε₁ :=
  OrderHom.gfp.monotone' (unitNext_antitone_floor hb κ hε₁ hε₂ hε)

/-- On the unit interval with `ε ≤ 1`, the measure is monotone in the inverse
power `κ`. -/
theorem measure_changeStop_mono_kappa {κ₁ κ₂ : ℕ} {ε x : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : x ∈ Icc (0 : ℝ) 1) (hκ : κ₁ ≤ κ₂) :
    measure changeStop κ₁ ε x ≤ measure changeStop κ₂ ε x := by
  have hpos : 0 < max ε x := hε.trans_le (le_max_left _ _)
  have hle : max ε x ≤ 1 := max_le hε1 hx.2
  have hinv : 1 ≤ (max ε x)⁻¹ := (one_le_inv₀ hpos).2 hle
  simp only [measure_changeStop]
  have hpow := pow_le_pow_right₀ hinv hκ
  linarith

/-- On the unit interval with `ε ≤ 1`, the shortfall is monotone in `κ`.
Indeed, with `A = ε⁻¹` and `B = (max ε x)⁻¹`, one has `1 ≤ B ≤ A` and the
shortfall is `A ^ κ - B ^ κ`; each successor step increases that difference. -/
theorem scalarShortfall_mono_kappa {κ₁ κ₂ : ℕ} {ε x : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : x ∈ Icc (0 : ℝ) 1) (hκ : κ₁ ≤ κ₂) :
    scalarShortfall κ₁ ε x ≤ scalarShortfall κ₂ ε x := by
  rw [scalarShortfall_eq_inv_pow_sub κ₁ hε, scalarShortfall_eq_inv_pow_sub κ₂ hε]
  let A : ℝ := ε⁻¹
  let B : ℝ := (max ε x)⁻¹
  have hεmax : ε ≤ max ε x := le_max_left _ _
  have hmax1 : max ε x ≤ 1 := max_le hε1 hx.2
  have hεpos : 0 < ε := hε
  have hmaxpos : 0 < max ε x := hε.trans_le hεmax
  have hA : 1 ≤ A := (one_le_inv₀ hεpos).2 hε1
  have hB : 1 ≤ B := (one_le_inv₀ hmaxpos).2 hmax1
  have hBA : B ≤ A := (inv_le_inv₀ hmaxpos hεpos).2 hεmax
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hstep (n : ℕ) : A ^ n - B ^ n ≤ A ^ (n + 1) - B ^ (n + 1) := by
    have hpow : B ^ n ≤ A ^ n := pow_le_pow_left₀ hB0 hBA n
    have hsub : B - 1 ≤ A - 1 := sub_le_sub_right hBA 1
    have hprod : B ^ n * (B - 1) ≤ A ^ n * (A - 1) :=
      mul_le_mul hpow hsub (by linarith) (pow_nonneg hA0 n)
    rw [pow_succ, pow_succ]
    nlinarith
  exact monotone_nat_of_le_succ hstep hκ

/-- For nonnegative strength the scalar map is monotone in `κ` on the unit
interval when `ε ≤ 1`. -/
theorem scalarNext_mono_kappa {b : ℝ} (hb : 0 ≤ b) {κ₁ κ₂ : ℕ} {ε x : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : x ∈ Icc (0 : ℝ) 1) (hκ : κ₁ ≤ κ₂) :
    scalarNext b κ₁ ε x ≤ scalarNext b κ₂ ε x := by
  change logistic (b * scalarShortfall κ₁ ε x) ≤
    logistic (b * scalarShortfall κ₂ ε x)
  exact strictMono_logistic.monotone
    (mul_le_mul_of_nonneg_left (scalarShortfall_mono_kappa hε hε1 hx hκ) hb)

/-- The order-homomorphism form of monotonicity in `κ`. -/
theorem unitNext_mono_kappa {b : ℝ} (hb : 0 ≤ b) {κ₁ κ₂ : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hκ : κ₁ ≤ κ₂) :
    unitNext hb κ₁ hε ≤ unitNext hb κ₂ hε := by
  rw [OrderHom.le_def]
  intro x
  exact scalarNext_mono_kappa hb hε hε1 x.property hκ

/-- **Power comparative statics for the least fixed point** on `0 < ε ≤ 1`. -/
theorem least_mono_kappa {b : ℝ} (hb : 0 ≤ b) {κ₁ κ₂ : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hκ : κ₁ ≤ κ₂) :
    least hb κ₁ hε ≤ least hb κ₂ hε :=
  OrderHom.lfp.monotone' (unitNext_mono_kappa hb hε hε1 hκ)

/-- **Power comparative statics for the greatest fixed point** on `0 < ε ≤ 1`. -/
theorem greatest_mono_kappa {b : ℝ} (hb : 0 ≤ b) {κ₁ κ₂ : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hκ : κ₁ ≤ κ₂) :
    greatest hb κ₁ hε ≤ greatest hb κ₂ hε :=
  OrderHom.gfp.monotone' (unitNext_mono_kappa hb hε hε1 hκ)

/-- For every `y < 1` with positive shortfall, eventually there is a fixed point
in `[y,1]`.  The proof is the intermediate value theorem applied to
`scalarNext b - id`. -/
theorem eventually_exists_scalarFixedPoint_ge {ε y : ℝ} (hε : 0 < ε)
    (hy1 : y < 1) (hyS : 0 < scalarShortfall κ ε y) :
    ∀ᶠ b : ℝ in atTop, ∃ x ∈ Icc y 1, ScalarFixedPoint b κ ε x := by
  have hlim : Tendsto (fun b : ℝ => scalarNext b κ ε y) atTop (𝓝 1) :=
    tendsto_scalarNext_atTop_of_pos hyS
  have hev : ∀ᶠ b : ℝ in atTop, y < scalarNext b κ ε y :=
    hlim.eventually (Ioi_mem_nhds hy1)
  filter_upwards [hev] with b hb
  let f : ℝ → ℝ := fun x => scalarNext b κ ε x - x
  have hf : ContinuousOn f (Icc y 1) :=
    ((continuous_scalarNext b κ hε).sub continuous_id).continuousOn
  have h0 : 0 < f y := by
    dsimp [f]
    linarith
  have h1 : f 1 < 0 := by
    dsimp [f]
    linarith [scalarNext_lt_one b κ ε 1]
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hy1.le hf
    (show (0 : ℝ) ∈ Icc (f 1) (f y) from ⟨h1.le, h0.le⟩)
  exact ⟨x, hx, (sub_eq_zero.1 hfx).symm⟩

/-- Positive shortfall at `1` persists at points arbitrarily close to `1` from
the left, above any prescribed `z < 1`. -/
theorem exists_shortfall_pos_near_one {ε z : ℝ} (hε : 0 < ε)
    (hz : z < 1) (h1 : 0 < scalarShortfall κ ε 1) :
    ∃ y ∈ Ioo (max z 0) 1, 0 < scalarShortfall κ ε y := by
  have hcont : Tendsto (scalarShortfall κ ε) (𝓝[<] (1 : ℝ))
      (𝓝 (scalarShortfall κ ε 1)) :=
    (continuous_scalarShortfall κ hε).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hevS : ∀ᶠ y in 𝓝[<] (1 : ℝ), 0 < scalarShortfall κ ε y :=
    hcont.eventually (Ioi_mem_nhds h1)
  have ha : max z 0 < (1 : ℝ) := max_lt hz zero_lt_one
  obtain ⟨y, hyS, hy⟩ := (hevS.and (Ioo_mem_nhdsLT ha)).exists
  exact ⟨y, hy, hyS⟩

/-- **Greatest-fixed-point limit in the nondegenerate regime.**  Positive
shortfall at `1` forces the greatest selection to one, even when the least
selection remains at `1/2`. -/
theorem tendsto_greatestTotal_atTop_of_one_pos {ε : ℝ} (hε : 0 < ε)
    (h1 : 0 < scalarShortfall κ ε 1) :
    Tendsto (fun b : ℝ => greatestTotal b κ hε) atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨y, hy, hyS⟩ := exists_shortfall_pos_near_one (κ := κ) hε hz h1
    have hev := eventually_exists_scalarFixedPoint_ge (κ := κ) hε hy.2 hyS
    filter_upwards [hev, eventually_ge_atTop (0 : ℝ)] with b hbfix hb
    rw [greatestTotal_of_nonneg hb]
    obtain ⟨x, hx, hfix⟩ := hbfix
    have hzy : z < y := (le_max_left z 0).trans_lt hy.1
    exact (hzy.trans_le hx.1).trans_le (le_greatest_of_fixedPoint hb κ hε hfix)
  · intro u hu
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    rw [greatestTotal_of_nonneg hb]
    exact (greatest_mem hb κ hε).2.trans_lt hu

/-- Evaluation of the shortfall at the pure-changing point when `ε ≤ 1`. -/
theorem scalarShortfall_one_eq (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    scalarShortfall κ ε 1 = ε⁻¹ ^ κ - 1 := by
  rw [scalarShortfall_eq_inv_pow_sub κ hε, max_eq_right hε1]
  simp

/-- The shortfall at `1` is positive for positive `κ` and `ε < 1`. -/
theorem scalarShortfall_one_pos_of_kappa_pos {κ : ℕ} (hκ : 0 < κ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    0 < scalarShortfall κ ε 1 := by
  rw [scalarShortfall_one_eq κ hε hε1.le]
  have hinv : 1 < ε⁻¹ := (one_lt_inv₀ hε).2 hε1
  have hpow : 1 < ε⁻¹ ^ κ := one_lt_pow₀ hinv (by omega)
  linarith

/-- The shortfall at `1/2` is positive above a strictly smaller floor. -/
theorem scalarShortfall_half_pos_of_floor_lt {κ : ℕ} (hκ : 0 < κ)
    {ε : ℝ} (hε : 0 < ε) (hεhalf : ε < 1 / 2) :
    0 < scalarShortfall κ ε (1 / 2) := by
  rw [scalarShortfall_eq_of_le κ hε hεhalf.le]
  have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
  have hinv : (1 / 2 : ℝ)⁻¹ < ε⁻¹ := (inv_lt_inv₀ hhalf hε).2 hεhalf
  have hpow : (1 / 2 : ℝ)⁻¹ ^ κ < ε⁻¹ ^ κ :=
    pow_lt_pow_left₀ hinv (inv_nonneg.2 hhalf.le) (by omega)
  linarith

/-- At `κ = 0` the shortfall vanishes identically. -/
theorem scalarShortfall_zero_kappa {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    scalarShortfall 0 ε x = 0 := by
  rw [scalarShortfall_eq_inv_pow_sub 0 hε]
  simp

/-- **Complete least-selection limit for positive `κ`.**  The limit is `1` below
the half floor and `1/2` at or above it. -/
theorem tendsto_leastTotal_atTop_of_kappa_pos {κ : ℕ} (hκ : 0 < κ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun b : ℝ => leastTotal b κ hε) atTop
      (𝓝 (if ε < 1 / 2 then (1 : ℝ) else 1 / 2)) := by
  by_cases h : ε < 1 / 2
  · simpa only [ite_eq_left h] using
      (tendsto_leastTotal_atTop_of_half_pos (κ := κ) hε
        (scalarShortfall_half_pos_of_floor_lt hκ hε h))
  · have hge : 1 / 2 ≤ ε := le_of_not_gt h
    simpa only [ite_eq_right h] using
      (tendsto_leastTotal_atTop_of_half_eq_zero (κ := κ) hε
        (scalarShortfall_eq_zero_of_le κ hε hge))

/-- **Complete greatest-selection limit for positive `κ` and `ε ≤ 1`.**  The
limit is `1` for `ε < 1` and `1/2` at `ε = 1`. -/
theorem tendsto_greatestTotal_atTop_of_kappa_pos {κ : ℕ} (hκ : 0 < κ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Tendsto (fun b : ℝ => greatestTotal b κ hε) atTop
      (𝓝 (if ε < 1 then (1 : ℝ) else 1 / 2)) := by
  by_cases h : ε < 1
  · simpa only [ite_eq_left h] using
      (tendsto_greatestTotal_atTop_of_one_pos (κ := κ) hε
        (scalarShortfall_one_pos_of_kappa_pos hκ hε h))
  · have heq : ε = 1 := le_antisymm hε1 (le_of_not_gt h)
    have hzero : scalarShortfall κ ε 1 = 0 := by
      rw [scalarShortfall_one_eq κ hε hε1, heq]
      simp
    simpa only [ite_eq_right h] using
      (tendsto_greatestTotal_atTop_of_one_eq_zero (κ := κ) hε hzero)

/-- At zero inverse power both extreme selections have limit `1/2`. -/
theorem tendsto_leastTotal_atTop_zero_kappa {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun b : ℝ => leastTotal b 0 hε) atTop (𝓝 (1 / 2)) :=
  tendsto_leastTotal_atTop_of_half_eq_zero hε (scalarShortfall_zero_kappa hε _)

/-- At zero inverse power the greatest selection has limit `1/2`. -/
theorem tendsto_greatestTotal_atTop_zero_kappa {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun b : ℝ => greatestTotal b 0 hε) atTop (𝓝 (1 / 2)) :=
  tendsto_greatestTotal_atTop_of_one_eq_zero hε (scalarShortfall_zero_kappa hε _)

/-- **The least fixed point is left-continuous at every positive strength.**
This uses only monotonicity in strength and closedness of the fixed-point graph. -/
theorem continuousWithinAt_leastTotal_left {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b) :
    ContinuousWithinAt (fun a : ℝ => leastTotal a κ hε) (Iio b) b := by
  have hbb : b / 2 < b := by linarith
  have hnonempty : (Ioo (b / 2) b).Nonempty := nonempty_Ioo.mpr hbb
  have ha0 {a : ℝ} (ha : a ∈ Ioo (b / 2) b) : 0 ≤ a := by linarith [ha.1]
  have hmono : MonotoneOn (fun a : ℝ => leastTotal a κ hε) (Ioo (b / 2) b) := by
    intro a ha c hc hac
    change leastTotal a κ hε ≤ leastTotal c κ hε
    rw [leastTotal_of_nonneg (ha0 ha), leastTotal_of_nonneg ((ha0 ha).trans hac)]
    exact least_mono_strength (ha0 ha) hac κ hε
  have hbdd : BddAbove ((fun a : ℝ => leastTotal a κ hε) '' Ioo (b / 2) b) := by
    refine ⟨1, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    change leastTotal a κ hε ≤ 1
    rw [leastTotal_of_nonneg (ha0 ha)]
    exact (least_mem (ha0 ha) κ hε).2
  have hlim : Tendsto (fun a : ℝ => leastTotal a κ hε) (𝓝[<] b)
      (𝓝 (sSup ((fun a : ℝ => leastTotal a κ hε) '' Ioo (b / 2) b))) :=
    MonotoneOn.tendsto_nhdsWithin_Ioo_left hnonempty hmono hbdd
  have hfix : ∀ᶠ a in 𝓝[<] b, ScalarFixedPoint a κ ε (leastTotal a κ hε) := by
    filter_upwards [Ioo_mem_nhdsLT hbb] with a ha
    rw [leastTotal_of_nonneg (ha0 ha)]
    exact least_fixedPoint (ha0 ha) κ hε
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[<] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfixlim : ScalarFixedPoint b κ ε
      (sSup ((fun a : ℝ => leastTotal a κ hε) '' Ioo (b / 2) b)) :=
    scalarFixedPoint_of_tendsto_of_tendsto κ hε hb_tendsto hlim hfix
  have hle : sSup ((fun a : ℝ => leastTotal a κ hε) '' Ioo (b / 2) b) ≤
      leastTotal b κ hε := by
    refine csSup_le (hnonempty.image _) ?_
    rintro z ⟨a, ha, rfl⟩
    change leastTotal a κ hε ≤ leastTotal b κ hε
    rw [leastTotal_of_nonneg (ha0 ha), leastTotal_of_nonneg hb.le]
    exact least_mono_strength (ha0 ha) ha.2.le κ hε
  have hge : leastTotal b κ hε ≤
      sSup ((fun a : ℝ => leastTotal a κ hε) '' Ioo (b / 2) b) := by
    rw [leastTotal_of_nonneg hb.le]
    exact least_le_of_fixedPoint hb.le κ hε hfixlim
  rwa [le_antisymm hle hge] at hlim

/-- **The greatest fixed point is right-continuous at every nonnegative
strength.**  No uniqueness assumption is needed. -/
theorem continuousWithinAt_greatestTotal_right {ε b : ℝ} (hε : 0 < ε) (hb : 0 ≤ b) :
    ContinuousWithinAt (fun a : ℝ => greatestTotal a κ hε) (Ioi b) b := by
  have hbc : b < b + 1 := by linarith
  have hnonempty : (Ioo b (b + 1)).Nonempty := nonempty_Ioo.mpr hbc
  have ha0 {a : ℝ} (ha : a ∈ Ioo b (b + 1)) : 0 ≤ a := hb.trans ha.1.le
  have hmono : MonotoneOn (fun a : ℝ => greatestTotal a κ hε) (Ioo b (b + 1)) := by
    intro a ha c hc hac
    change greatestTotal a κ hε ≤ greatestTotal c κ hε
    rw [greatestTotal_of_nonneg (ha0 ha), greatestTotal_of_nonneg ((ha0 ha).trans hac)]
    exact greatest_mono_strength (ha0 ha) hac κ hε
  have hbdd : BddBelow ((fun a : ℝ => greatestTotal a κ hε) '' Ioo b (b + 1)) := by
    refine ⟨0, ?_⟩
    rintro z ⟨a, ha, rfl⟩
    change 0 ≤ greatestTotal a κ hε
    rw [greatestTotal_of_nonneg (ha0 ha)]
    exact (greatest_mem (ha0 ha) κ hε).1
  have hlim : Tendsto (fun a : ℝ => greatestTotal a κ hε) (𝓝[>] b)
      (𝓝 (sInf ((fun a : ℝ => greatestTotal a κ hε) '' Ioo b (b + 1)))) :=
    MonotoneOn.tendsto_nhdsWithin_Ioo_right hnonempty hmono hbdd
  have hfix : ∀ᶠ a in 𝓝[>] b, ScalarFixedPoint a κ ε (greatestTotal a κ hε) := by
    filter_upwards [Ioo_mem_nhdsGT hbc] with a ha
    rw [greatestTotal_of_nonneg (ha0 ha)]
    exact greatest_fixedPoint (ha0 ha) κ hε
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[>] b) (𝓝 b) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfixlim : ScalarFixedPoint b κ ε
      (sInf ((fun a : ℝ => greatestTotal a κ hε) '' Ioo b (b + 1))) :=
    scalarFixedPoint_of_tendsto_of_tendsto κ hε hb_tendsto hlim hfix
  have hge : greatestTotal b κ hε ≤
      sInf ((fun a : ℝ => greatestTotal a κ hε) '' Ioo b (b + 1)) := by
    refine le_csInf (hnonempty.image _) ?_
    rintro z ⟨a, ha, rfl⟩
    change greatestTotal b κ hε ≤ greatestTotal a κ hε
    rw [greatestTotal_of_nonneg hb, greatestTotal_of_nonneg (ha0 ha)]
    exact greatest_mono_strength hb ha.1.le κ hε
  have hle : sInf ((fun a : ℝ => greatestTotal a κ hε) '' Ioo b (b + 1)) ≤
      greatestTotal b κ hε := by
    rw [greatestTotal_of_nonneg hb]
    exact le_greatest_of_fixedPoint hb κ hε hfixlim
  rwa [le_antisymm hle hge] at hlim

end SafeAgents.Constrained.SwitchOwn
