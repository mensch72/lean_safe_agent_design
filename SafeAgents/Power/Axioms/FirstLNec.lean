import SafeAgents.Power.Axioms.FirstL

/-!
# Necessity in full, and where the axioms do not select: X10

Step X10 of `notes/phase-a-ptl-findings.md`, Section 7 (the note's Section 6.4, "where the axioms
do not select"), as library theorems, under the forms of `I`, `P` and `T` that the first theorems
of the levels I, P and T conclude (`IPLogForm`, `PPLogSumForm`, `TPThirdForm`).

* **Necessity in full** (`firstL_forms_necessity_full`): each of the three forms of Proposition 6
  with `λ > 0` meets every hypothesis on `L` of `firstL_forms`: (L1a), (L2a) with its continuity
  part, (L3c), (L4a), (L4-SC) and (L5-S). `firstL_forms_necessity` gives (L1a), the raising part
  of (L2a), (L3c) and (L4a). Added here:
  * the continuity part of (L2a) (`firstLNec_contBounded`): for a smooth monotone `g`,
    `E_ℓ g = g(B) − ∫_A^B g′(t) F_ℓ(t) dt` with `F_ℓ` the distribution function of `ℓ`
    (`firstLNec_integral_cdf`), so a law `ℓ′` within `δ` of `ℓ` (`NearLaw`) has `E_ℓ′ g` between
    `E_ℓ g(· − δ) − δ G` and `E_ℓ g(· + δ) + δ G` (`firstLNec_bounds`), and both bounds tend to
    `E_ℓ g` as `δ → 0`;
  * (L4-SC) and (L5-S) (`firstLNec_sc`): each form moves by `σ d` when the law moves by `d`
    (`σ = λ`, `−λρ`, `λρ`); in the product with a static model the law of `T` is moved by
    `d = λ_T η κ ξ λ_I ld k` (`firstL_prod_law`), and at a state of a static model it is `δ_d`.
* **Where the axioms do not select** (`firstL_forms_not_selected`): with (C4a) and (C5a) as well,
  each of the three forms, for every `λ > 0` and every `ρ` of its sign, is the value of an `L`
  (the form applied to the law of `T`) that meets these six hypotheses and has neither of the
  other two forms. Every lottery is a realised law (`firstL_real`), so a spread and a branch with
  values beyond every bound are realised, and the verdicts of
  `SafeAgents/Power/Axioms/LSelect.lean` on (L-RA), (L-RAw) and (L-T4) tell the forms apart. So
  the disjunction of `firstL_forms` is not narrowed without (L-RA) or (L-T4).

**Status**: every result is proved in Lean, with the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`).
-/

namespace SafeAgents

open Set

/-! ### The continuity part of (L2a): expectations of near laws -/

/-- the unit step at `y` is monotone.

* `y`: the place of the step

The result is that `t ↦ 1` for `y ≤ t`, `0` otherwise, is monotone. -/
private theorem firstLNec_step_mono (y : ℝ) :
    Monotone fun t : ℝ => if y ≤ t then (1 : ℝ) else 0 := by
  intro t t' htt'
  dsimp only
  split_ifs with h1 h2
  · exact le_refl _
  · exact absurd (h1.trans htt') h2
  · exact zero_le_one
  · exact le_refl _

/-- the integral of `g′` against the unit step at `y`, by the fundamental theorem of calculus.

* `g`, `g'`: a function and its derivative (implicit)
* `hd`: `g` has the derivative `g′ t` at every `t`
* `hc`: `g′` is continuous
* `A`, `B`, `y`: the ends of the interval and the place of the step (implicit)
* `hAy`: `A < y`
* `hyB`: `y ≤ B`

The result is `∫_A^B g′(t) 1{y ≤ t} dt = g B − g y`. -/
private theorem firstLNec_integral_step {g g' : ℝ → ℝ} (hd : ∀ t, HasDerivAt g (g' t) t)
    (hc : Continuous g') {A B y : ℝ} (hAy : A < y) (hyB : y ≤ B) :
    ∫ t in A..B, g' t * (if y ≤ t then (1 : ℝ) else 0) = g B - g y := by
  have hf : (fun t : ℝ => g' t * (if y ≤ t then (1 : ℝ) else 0)) =
      Set.indicator (Set.Ici y) g' := by
    funext t
    by_cases h : y ≤ t <;> simp [h]
  have hs : Set.Ici y ∩ Set.Ioc A B = Set.Icc y B := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, hAy.trans_le h1, h3⟩
  rw [hf, intervalIntegral.integral_of_le (hAy.le.trans hyB),
    MeasureTheory.integral_indicator measurableSet_Ici,
    MeasureTheory.Measure.restrict_restrict measurableSet_Ici, hs,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hyB,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]

/-- **the expectation through the distribution function**: integration by parts for a finite
law, `∫_A^B g′(t) F_ℓ(t + c) dt = g B − E_ℓ g(· − c)`, where `F_ℓ` is `cdf ℓ`.

* `g`, `g'`: a function and its derivative (implicit)
* `hd`: `g` has the derivative `g′ t` at every `t`
* `hc`: `g′` is continuous
* `ℓ`: the law (implicit)
* `hm`: the masses of `ℓ` sum to `1`
* `A`, `B`, `c`: the ends of the interval and the shift (implicit)
* `hs`: every value `x` of `ℓ` has `A < x − c ≤ B`

The result is `∫_A^B g′(t) F_ℓ(t + c) dt = g B − ∑_x ℓ(x) g(x − c)`. -/
private theorem firstLNec_integral_cdf {g g' : ℝ → ℝ} (hd : ∀ t, HasDerivAt g (g' t) t)
    (hc : Continuous g') {ℓ : Meas ℝ ℝ} (hm : ∑ x ∈ ℓ.support, ℓ x = 1) {A B c : ℝ}
    (hs : ∀ x ∈ ℓ.support, A < x - c ∧ x - c ≤ B) :
    ∫ t in A..B, g' t * cdf ℓ (t + c) = g B - ∑ x ∈ ℓ.support, ℓ x * g (x - c) := by
  have hcdf : (fun t => g' t * cdf ℓ (t + c)) =
      fun t => ∑ x ∈ ℓ.support, ℓ x * (g' t * if x - c ≤ t then (1 : ℝ) else 0) := by
    funext t
    simp only [cdf, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ≤ t + c
    · have hx' : x - c ≤ t := by linarith
      simp only [hx, hx', ite_true]; ring
    · have hx' : ¬ x - c ≤ t := fun h' => hx (by linarith)
      simp only [hx, hx', ite_false]; ring
  rw [hcdf, intervalIntegral.integral_finsetSum fun x _ =>
    (((firstLNec_step_mono _).intervalIntegrable).continuousOn_mul hc.continuousOn).const_mul _]
  rw [Finset.sum_congr rfl fun x hx => by
    rw [intervalIntegral.integral_const_mul,
      firstLNec_integral_step hd hc (hs x hx).1 (hs x hx).2]]
  rw [Finset.sum_congr rfl fun x _ => mul_sub (ℓ x) (g B) (g (x - c)), Finset.sum_sub_distrib,
    ← Finset.sum_mul, hm, one_mul]


/-- **the sandwich of a near law**: for `g′ ≥ 0`, a law `ℓ′` within `δ ≤ 1` of `ℓ` (`NearLaw`),
both charging values in `[−M, M]`, has `E_ℓ′ g` between `E_ℓ g(· − δ) − δ G` and
`E_ℓ g(· + δ) + δ G`, with `G = g(M + 2) − g(−M − 2)`.

* `g`, `g'`: a function and its derivative (implicit)
* `hd`: `g` has the derivative `g′ t` at every `t`
* `hc`: `g′` is continuous
* `hpos`: `g′ ≥ 0`
* `ℓ`, `ℓ'`: the two laws (implicit)
* `hℓ`, `hℓ'`: they are lotteries on the real line
* `M`, `δ`: the bound of the values and the distance (implicit)
* `hM0`: `0 ≤ M`
* `hs`, `hs'`: the values of `ℓ`, of `ℓ′` lie in `[−M, M]`
* `hδ0`, `hδ1`: `0 ≤ δ ≤ 1`
* `hn`: `NearLaw δ ℓ ℓ'`

The result is the two bounds on `∑_x ℓ′(x) g(x)`. -/
private theorem firstLNec_bounds {g g' : ℝ → ℝ} (hd : ∀ t, HasDerivAt g (g' t) t)
    (hc : Continuous g') (hpos : ∀ t, 0 ≤ g' t) {ℓ ℓ' : Meas ℝ ℝ}
    (hℓ : ℓ ∈ finLotteries univ) (hℓ' : ℓ' ∈ finLotteries univ) {M δ : ℝ} (hM0 : 0 ≤ M)
    (hs : ∀ x ∈ ℓ.support, |x| ≤ M) (hs' : ∀ x ∈ ℓ'.support, |x| ≤ M)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hn : NearLaw δ ℓ ℓ') :
    ∑ x ∈ ℓ.support, ℓ x * g (x - δ) - δ * (g (M + 2) - g (-M - 2)) ≤
        ∑ x ∈ ℓ'.support, ℓ' x * g x ∧
      ∑ x ∈ ℓ'.support, ℓ' x * g x ≤
        ∑ x ∈ ℓ.support, ℓ x * g (x + δ) + δ * (g (M + 2) - g (-M - 2)) := by
  have hsupp : ∀ {μ : Meas ℝ ℝ}, (∀ x ∈ μ.support, |x| ≤ M) → ∀ c : ℝ, |c| ≤ 1 →
      ∀ x ∈ μ.support, -M - 2 < x - c ∧ x - c ≤ M + 2 := fun hμ c hc x hx => by
    obtain ⟨h1, h2⟩ := abs_le.1 (hμ x hx)
    obtain ⟨h3, h4⟩ := abs_le.1 hc
    constructor <;> linarith
  have habs : |δ| ≤ 1 := by rw [abs_of_nonneg hδ0]; exact hδ1
  have habs' : |-δ| ≤ 1 := by rwa [abs_neg]
  have i0 := firstLNec_integral_cdf hd hc hℓ'.2.1 (hsupp hs' 0 (by simp))
  have ip := firstLNec_integral_cdf hd hc hℓ.2.1 (hsupp hs δ habs)
  have im := firstLNec_integral_cdf hd hc hℓ.2.1 (hsupp hs (-δ) habs')
  simp only [add_zero, sub_zero] at i0
  simp only [sub_neg_eq_add] at im
  have hM : -M - 2 ≤ M + 2 := by linarith
  have hmono : Monotone (cdf ℓ) := fun _ _ h => cdf_mono hℓ.1 h
  have hmono' : Monotone (cdf ℓ') := fun _ _ h => cdf_mono hℓ'.1 h
  have hI : ∀ {F : ℝ → ℝ}, Monotone F →
      IntervalIntegrable (fun t => g' t * F t) MeasureTheory.volume (-M - 2) (M + 2) :=
    fun hF => hF.intervalIntegrable.continuousOn_mul hc.continuousOn
  have hg : ∫ t in (-M - 2)..(M + 2), g' t = g (M + 2) - g (-M - 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)
  have hsplit : ∀ (c d : ℝ), ∫ t in (-M - 2)..(M + 2), g' t * (cdf ℓ (t + c) + d) =
      (∫ t in (-M - 2)..(M + 2), g' t * cdf ℓ (t + c)) + d * (g (M + 2) - g (-M - 2)) := by
    intro c d
    have h1 : IntervalIntegrable (fun t => g' t * cdf ℓ (t + c)) MeasureTheory.volume
        (-M - 2) (M + 2) := hI fun a b hab => hmono (by linarith)
    have h2 : IntervalIntegrable (fun t => g' t * d) MeasureTheory.volume (-M - 2) (M + 2) :=
      (hc.intervalIntegrable _ _).mul_const d
    simp only [mul_add]
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_mul_const, hg, mul_comm d]
  have le1 : ∫ t in (-M - 2)..(M + 2), g' t * cdf ℓ' t ≤
      ∫ t in (-M - 2)..(M + 2), g' t * (cdf ℓ (t + δ) + δ) :=
    intervalIntegral.integral_mono_on hM (hI hmono')
      (hI fun a b hab => by have := hmono (show a + δ ≤ b + δ by linarith); linarith)
      fun t _ => mul_le_mul_of_nonneg_left (hn t).2 (hpos t)
  have le2 : ∫ t in (-M - 2)..(M + 2), g' t * (cdf ℓ (t + -δ) + -δ) ≤
      ∫ t in (-M - 2)..(M + 2), g' t * cdf ℓ' t :=
    intervalIntegral.integral_mono_on hM
      (hI fun a b hab => by have := hmono (show a + -δ ≤ b + -δ by linarith); linarith)
      (hI hmono') fun t _ => mul_le_mul_of_nonneg_left (by
        have := (hn t).1; rw [← sub_eq_add_neg, ← sub_eq_add_neg]; exact this) (hpos t)
  rw [hsplit, ip, i0] at le1
  rw [hsplit, im, i0] at le2
  constructor <;> linarith

/-- **the expectation of a smooth increasing `g` is continuous** for the weak convergence of laws
with values in a common bounded interval (`firstLNec_bounds`; the bounds tend to `E_ℓ g` as
`δ → 0`).

* `g`, `g'`: a function and its derivative (implicit)
* `hd`: `g` has the derivative `g′ t` at every `t`
* `hc`: `g′` is continuous
* `hpos`: `g′ ≥ 0`
* `ℓ`: the law (implicit)
* `hℓ`: `ℓ` is a lottery on the real line
* `R`: the bound of the values of the near laws
* `ε`: the tolerance
* `hε`: `0 < ε`

The result is a `δ > 0` such that every lottery `ℓ′` with values in `[−R, R]` and
`NearLaw δ ℓ ℓ'` has `|E_ℓ′ g − E_ℓ g| < ε`. -/
private theorem firstLNec_expect_near {g g' : ℝ → ℝ} (hd : ∀ t, HasDerivAt g (g' t) t)
    (hc : Continuous g') (hpos : ∀ t, 0 ≤ g' t) {ℓ : Meas ℝ ℝ}
    (hℓ : ℓ ∈ finLotteries univ) (R ε : ℝ) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ ℓ' ∈ finLotteries univ, BoundedLaw R ℓ' → NearLaw δ ℓ ℓ' →
      |∑ x ∈ ℓ'.support, ℓ' x * g x - ∑ x ∈ ℓ.support, ℓ x * g x| < ε := by
  have hS0 : 0 ≤ ∑ x ∈ ℓ.support, |x| := Finset.sum_nonneg fun x _ => abs_nonneg x
  have hM0 : 0 ≤ ∑ x ∈ ℓ.support, |x| + |R| := add_nonneg hS0 (abs_nonneg R)
  have hs : ∀ x ∈ ℓ.support, |x| ≤ ∑ x ∈ ℓ.support, |x| + |R| := fun x hx => by
    have := Finset.single_le_sum (f := fun x => |x|) (fun y _ => abs_nonneg y) hx
    linarith [abs_nonneg R]
  have hs' : ∀ ℓ' : Meas ℝ ℝ, BoundedLaw R ℓ' →
      ∀ x ∈ ℓ'.support, |x| ≤ ∑ x ∈ ℓ.support, |x| + |R| :=
    fun ℓ' hb x hx => by linarith [hb x hx, le_abs_self R]
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hφ : Continuous fun c : ℝ => ∑ x ∈ ℓ.support, ℓ x * g (x + c) :=
    continuous_finsetSum _ fun x _ =>
      continuous_const.mul (hgc.comp (continuous_const.add continuous_id))
  obtain ⟨η, hη, hηφ⟩ := Metric.continuous_iff.1 hφ 0 (ε / 2) (half_pos hε)
  set M := ∑ x ∈ ℓ.support, |x| + |R|
  set G := g (M + 2) - g (-M - 2)
  have hG1 : 0 < 2 * (|G| + 1) := by positivity
  refine ⟨min (min 1 (η / 2)) (ε / (2 * (|G| + 1))), by positivity, fun ℓ' hℓ' hb hn => ?_⟩
  set δ := min (min 1 (η / 2)) (ε / (2 * (|G| + 1)))
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδη : δ < η := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hη)
  have hδG : δ * |G| < ε / 2 := by
    have h1 : δ ≤ ε / (2 * (|G| + 1)) := min_le_right _ _
    rw [le_div_iff₀ hG1] at h1
    nlinarith
  have hGa : δ * G ≤ δ * |G| := mul_le_mul_of_nonneg_left (le_abs_self G) hδ0.le
  have hGb : -(δ * |G|) ≤ δ * G := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le G) hδ0.le
    linarith
  obtain ⟨b1, b2⟩ := firstLNec_bounds hd hc hpos hℓ hℓ' hM0 hs (hs' ℓ' hb) hδ0.le hδ1 hn
  have e1 := hηφ δ (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; exact hδη)
  have e2 := hηφ (-δ) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ0]; exact hδη)
  simp only [Real.dist_eq, add_zero] at e1 e2
  simp only [← sub_eq_add_neg] at e2
  rw [abs_lt] at e1 e2 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

/-- `firstLNec_expect_near` for a monotone `g` of either sense (through `−g`).

* `g`, `g'`: a function and its derivative (implicit)
* `hd`: `g` has the derivative `g′ t` at every `t`
* `hc`: `g′` is continuous
* `hsg`: `g′ ≥ 0` everywhere or `g′ ≤ 0` everywhere
* `ℓ`: the law (implicit)
* `hℓ`: `ℓ` is a lottery on the real line
* `R`: the bound of the values of the near laws
* `ε`: the tolerance
* `hε`: `0 < ε`

The result is a `δ > 0` such that every lottery `ℓ′` with values in `[−R, R]` and
`NearLaw δ ℓ ℓ'` has `|E_ℓ′ g − E_ℓ g| < ε`. -/
private theorem firstLNec_expect_near' {g g' : ℝ → ℝ} (hd : ∀ t, HasDerivAt g (g' t) t)
    (hc : Continuous g') (hsg : (∀ t, 0 ≤ g' t) ∨ ∀ t, g' t ≤ 0) {ℓ : Meas ℝ ℝ}
    (hℓ : ℓ ∈ finLotteries univ) (R ε : ℝ) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ ℓ' ∈ finLotteries univ, BoundedLaw R ℓ' → NearLaw δ ℓ ℓ' →
      |∑ x ∈ ℓ'.support, ℓ' x * g x - ∑ x ∈ ℓ.support, ℓ x * g x| < ε := by
  rcases hsg with hp | hn
  · exact firstLNec_expect_near hd hc hp hℓ R ε hε
  · obtain ⟨δ, hδ, h⟩ := firstLNec_expect_near (g := fun t => -g t) (g' := fun t => -g' t)
      (fun t => (hd t).neg) hc.neg (fun t => neg_nonneg.2 (hn t)) hℓ R ε hε
    refine ⟨δ, hδ, fun ℓ' hℓ' hb hn' => ?_⟩
    have := h ℓ' hℓ' hb hn'
    simp only [mul_neg, Finset.sum_neg_distrib] at this
    rwa [neg_sub_neg, abs_sub_comm] at this

/-- **the continuity part of (L2a) for `L = H(E g(T))`**, with `g` smooth and monotone and `H`
continuous at the expectations of the lotteries.

* `T`, `L`: the objects of the levels T and L (implicit)
* `g`, `g'`, `H`: the function of the value, its derivative and the outer function (implicit)
* `hd`: `g` has the derivative `g′ t` at every `t`
* `hc`: `g′` is continuous
* `hsg`: `g′ ≥ 0` everywhere or `g′ ≤ 0` everywhere
* `hH`: `H` is continuous at `E_ℓ g` for every lottery `ℓ`
* `hΨ`: `L` is `H(E g(T))` on the realised laws of `T`

The result is `LPContBounded T L` on the Round domain. -/
private theorem firstLNec_contBounded {T : RoundTPObject ℝ} {L : RoundLPObject ℝ}
    {g g' H : ℝ → ℝ} (hd : ∀ t, HasDerivAt g (g' t) t) (hc : Continuous g')
    (hsg : (∀ t, 0 ≤ g' t) ∨ ∀ t, g' t ≤ 0)
    (hH : ∀ ℓ ∈ finLotteries univ, ContinuousAt H (ℓ.sum fun x w => w * g x))
    (hΨ : LPOfLaw T L (roundDomain ℝ) fun ℓ => H (ℓ.sum fun x w => w * g x)) :
    LPContBounded T L (roundDomain ℝ) := by
  intro ℓ v hv R ε hε
  have hℓ := firstL_mem_of_lpAt hv
  obtain ⟨η, hη, hHη⟩ := Metric.continuousAt_iff.1 (hH ℓ hℓ) ε hε
  obtain ⟨δ, hδ, hδE⟩ := firstLNec_expect_near' hd hc hsg hℓ R η hη
  refine ⟨δ, hδ, fun ℓ' v' hv' hb hn => ?_⟩
  rw [hΨ _ _ hv, hΨ _ _ hv']
  have := hHη (x := ℓ'.sum fun x w => w * g x)
    (by rw [Real.dist_eq]; exact hδE ℓ' (firstL_mem_of_lpAt hv') hb hn)
  rwa [Real.dist_eq] at this

/-! ### (L4-SC) and (L5-S), and the three forms -/

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {P : RoundPPObject ℝ} {T : RoundTPObject ℝ}
  {L : RoundLPObject ℝ}

/-- **(L4-SC) and (L5-S) for a function `Ψ` of the law that moves by `σ d`** when the law moves by
`d`, with `Ψ δ_0 = 0`. In the product with a static model the law of `T` is moved by
`d = λ_T η κ ξ λ_I ld k` (`firstL_prod_law`), so the step of `L` is `σ d`, which depends on `k`
only; at a state of a one-human static model the law of `T` is `δ_d`, so `L = σ d` there.

* `C`, `I`, `P`, `T`, `L`: the objects of the levels C, I, P, T and L (implicit)
* `h2`, `h3`: (C2a), (C3) for `C` on the Round domain
* `hIP`, `h7`, `hPP`, `hTP`: `IPLogForm C I`, (I7-S), `PPLogSumForm I P`, `TPThirdForm P T` on
  the Round domain
* `Ψ`: the function of the law (implicit)
* `hΨ`: `L` is `Ψ` of the law of `T` (`LPOfLaw`)
* `σ`: the rate of the move (implicit)
* `hsh`: `Ψ (ℓ moved by d) = Ψ ℓ + σ d` for every lottery `ℓ` and every `d`
* `h0`: `Ψ δ_0 = 0`

The result is (L4-SC) and (L5-S) for `L` on the Round domain. -/
private theorem firstLNec_sc (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (h7 : AxiomI7S I (roundDomain ℝ))
    (hPP : PPLogSumForm I P (roundDomain ℝ)) (hTP : TPThirdForm P T (roundDomain ℝ))
    {Ψ : Meas ℝ ℝ → ℝ} (hΨ : LPOfLaw T L (roundDomain ℝ) Ψ) {σ : ℝ}
    (hsh : ∀ ℓ ∈ finLotteries univ, ∀ d : ℝ,
      Ψ (Finsupp.mapDomain (fun x => x + d) ℓ) = Ψ ℓ + σ * d)
    (h0 : Ψ (Finsupp.single 0 1) = 0) :
    AxiomL4SC L (roundDomain ℝ) ∧ AxiomL5S L (roundDomain ℝ) := by
  obtain ⟨lamI, φ, -, -, -, hφ0, hφ1, hform⟩ := hIP
  obtain ⟨κ, ξ, -, -, hP⟩ := hPP
  obtain ⟨lamT, γ, η, -, hγ, -, -, hT⟩ := hTP
  -- the step of `L` from a model to its product with a static model
  have hstep : ∀ {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
      (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ) (π₁ : St₁ → FinDist ℝ Ar₁)
      (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ) (who : List (Fin n)) (s : St₁) (t₂ : St₂) (k : ℕ),
      Adm (roundDomain ℝ) M₁ π₁ → (roundDomain ℝ) M₂ → M₂.IsStatic →
      (roundDomain ℝ) (M₁.prodStatic M₂) → who.Nodup → who ≠ [] → M₂.GoalCountIs who t₂ k →
      L.val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) who (s, t₂) - L.val M₁ π₁ who s =
        σ * (lamT * η * (κ * ξ * (lamI * Real.logb 2 k))) := by
    intro n St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ who s t₂ k hA₁ hM₂ hst hprod hnd hne hk
    have hAp : Adm (roundDomain ℝ) (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) :=
      ⟨hprod, staticPolicy_isPolicy M₂ hA₁.2⟩
    have e₁ := hΨ _ _ ⟨_, _, _, _, _, _, _, who, s, hA₁, hnd, hne, rfl, rfl⟩
    have e₂ := hΨ _ _ ⟨_, _, _, _, _, _, _, who, (s, t₂), hAp, hnd, hne, rfl, rfl⟩
    have hm := firstL_mem_of_lpAt (T := T) (L := L)
      ⟨_, _, _, _, _, _, _, who, s, hA₁, hnd, hne, rfl, rfl⟩
    rw [firstL_prod_law h2 h3 hφ0 hφ1 hform h7 hP hγ hT hA₁ hM₂ hst hprod hnd hne s t₂ hk,
      hsh _ hm] at e₂
    rw [e₁, e₂]
    ring
  refine ⟨?_, ?_⟩
  · intro n St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ who s t₂ n' St₁' Ar₁' Ah₁' Γ₁' St₂' Ar₂' Ah₂'
      Γ₂' M₁' π₁' M₂' who' s' t₂' k hA₁ hM₂ hst hprod hnd hne hA₁' hM₂' hst' hprod' hnd' hne' _
      hk hk'
    rw [hstep M₁ π₁ M₂ who s t₂ k hA₁ hM₂ hst hprod hnd hne hk,
      hstep M₁' π₁' M₂' who' s' t₂' k hA₁' hM₂' hst' hprod' hnd' hne' hk']
  · intro St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ s₁ t₂ hA₁ hA₂ hst hprod
    have hk : M₂.GoalCountIs [0] t₂ (M₂.goalCount 0 t₂) := fun h hh => by
      rw [List.mem_singleton.1 hh]
    have e := hstep M₁ π₁ M₂ [0] s₁ t₂ _ hA₁ hA₂.1 hst hprod (List.nodup_singleton _)
      (List.cons_ne_nil _ _) hk
    have hI : I.val M₂ π₂ 0 t₂ = lamI * Real.logb 2 (M₂.goalCount 0 t₂) := by
      rw [hform _ _ 0 _ hA₂, firstP_static_sum h2 h3 hφ0 hA₂ hst 0 t₂, hφ1, mul_one]
    have hPv : P.val M₂ π₂ [0] t₂ = κ * ξ * (lamI * Real.logb 2 (M₂.goalCount 0 t₂)) := by
      rw [hP _ _ ⟨_, _, _, _, _, _, _, _, t₂, hA₂, List.nodup_singleton _, List.cons_ne_nil _ _,
        rfl, rfl⟩]
      simp only [ipProfile, List.map_cons, List.map_nil, Multiset.map_coe, Multiset.sum_coe,
        List.sum_cons, List.sum_nil, add_zero, hI]
      exact firstP_negLogb_exp κ ξ _
    have hTv : T.val M₂ π₂ [0] t₂ [] =
        lamT * η * (κ * ξ * (lamI * Real.logb 2 (M₂.goalCount 0 t₂))) := by
      rw [hT _ _ ⟨_, _, _, _, _, _, _, _, t₂, [], hA₂, List.nodup_singleton _,
        List.cons_ne_nil _ _, hst t₂, rfl, rfl⟩]
      simp only [ppSeq, List.map_cons, List.map_nil, hPv, discSum_singleton]
      rw [Real.logb_rpow two_pos (by norm_num)]
      ring
    have hlaw : valueLaw (M₂.restLaw π₂ M₂.joint t₂) (T.val M₂ π₂ [0] t₂) =
        Finsupp.single (T.val M₂ π₂ [0] t₂ []) 1 := by
      rw [RoundModel.trajRestLaw_terminal (hst t₂), valueLaw, FinDist.toFinsupp_map,
        FinDist.toFinsupp_pure, Meas.map, Meas.pure, Finsupp.mapDomain_single]
    have e₂ := hΨ _ _ ⟨_, _, _, _, _, _, _, [0], t₂, hA₂, List.nodup_singleton _,
      List.cons_ne_nil _ _, hlaw, rfl⟩
    have hpt : Ψ (Finsupp.single (T.val M₂ π₂ [0] t₂ []) 1) =
        σ * T.val M₂ π₂ [0] t₂ [] := by
      have := hsh _ (single_mem_finLotteries (mem_univ 0)) (T.val M₂ π₂ [0] t₂ [])
      rwa [Finsupp.mapDomain_single, zero_add, h0, zero_add] at this
    rw [e₂, hpt, hTv]
    linarith

/-- a lottery is not the zero measure.

* `ℓ`: the law (implicit)
* `hℓ`: `ℓ` is a lottery on the real line

The result is `ℓ ≠ 0`. -/
private theorem firstLNec_ne_zero {ℓ : Meas ℝ ℝ} (hℓ : ℓ ∈ finLotteries univ) : ℓ ≠ 0 :=
  fun h0 => by
    have := hℓ.2.1
    rw [h0] at this
    simp at this

/-- the expectation of `g` under the law moved by `d` is that of `g(· + d)`.

* `ℓ`: the law
* `g`: the function of the value
* `d`: the move

The result is `E_{ℓ moved by d} g = E_ℓ g(· + d)`. -/
private theorem firstLNec_sum_shift (ℓ : Meas ℝ ℝ) (g : ℝ → ℝ) (d : ℝ) :
    ((Finsupp.mapDomain (fun x => x + d) ℓ).sum fun x w => w * g x) =
      ℓ.sum fun x w => w * g (x + d) :=
  Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

/-- **the first form `λ E T` meets the continuity part of (L2a), (L4-SC) and (L5-S)**: `g` is
the identity, and the form moves by `λ d`.

* `C`, `I`, `P`, `T`, `L`: the objects of the levels C, I, P, T and L (implicit)
* `h2`, `h3`: (C2a), (C3) for `C` on the Round domain
* `hIP`, `h7`, `hPP`, `hTP`: `IPLogForm C I`, (I7-S), `PPLogSumForm I P`, `TPThirdForm P T` on
  the Round domain
* `lam`: the factor `λ` (implicit)
* `hΨ`: `L` is `λ E T` on the realised laws of `T`

The result is `LPContBounded T L`, (L4-SC) and (L5-S) on the Round domain. -/
private theorem firstLNec_first (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (hIP : IPLogForm C I (roundDomain ℝ))
    (h7 : AxiomI7S I (roundDomain ℝ)) (hPP : PPLogSumForm I P (roundDomain ℝ))
    (hTP : TPThirdForm P T (roundDomain ℝ)) {lam : ℝ}
    (hΨ : LPOfLaw T L (roundDomain ℝ) fun ℓ => lam * ℓ.sum fun x w => w * x) :
    LPContBounded T L (roundDomain ℝ) ∧ AxiomL4SC L (roundDomain ℝ) ∧
      AxiomL5S L (roundDomain ℝ) := by
  refine ⟨firstLNec_contBounded (g := fun x => x) (g' := fun _ => 1) (H := fun y => lam * y)
    (fun t => hasDerivAt_id' t) continuous_const (Or.inl fun _ => zero_le_one)
    (fun _ _ => (continuous_const.mul continuous_id).continuousAt) hΨ, ?_⟩
  refine firstLNec_sc h2 h3 hIP h7 hPP hTP hΨ (σ := lam) (fun ℓ hℓ d => ?_) (by simp)
  have hm : ∑ x ∈ ℓ.support, ℓ x = 1 := hℓ.2.1
  rw [firstLNec_sum_shift ℓ (fun x => x) d]
  simp only [Finsupp.sum, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hm]
  ring

/-- **the forms `c ld E 2^(−ρT)` with `ρ ≠ 0` meet the continuity part of (L2a), (L4-SC) and
(L5-S)**: `g = 2^(−ρ ·)` is monotone, `ld` is continuous at `E g > 0`, and the form moves by
`−c ρ d`. The second form is `c = λ`, the third `c = −λ`.

* `C`, `I`, `P`, `T`, `L`: the objects of the levels C, I, P, T and L (implicit)
* `h2`, `h3`: (C2a), (C3) for `C` on the Round domain
* `hIP`, `h7`, `hPP`, `hTP`: `IPLogForm C I`, (I7-S), `PPLogSumForm I P`, `TPThirdForm P T` on
  the Round domain
* `c`, `ρ`: the factor and the risk parameter (implicit)
* `hρ`: `ρ ≠ 0`
* `hΨ`: `L` is `c ld E 2^(−ρT)` on the realised laws of `T`

The result is `LPContBounded T L`, (L4-SC) and (L5-S) on the Round domain. -/
private theorem firstLNec_log (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (hIP : IPLogForm C I (roundDomain ℝ))
    (h7 : AxiomI7S I (roundDomain ℝ)) (hPP : PPLogSumForm I P (roundDomain ℝ))
    (hTP : TPThirdForm P T (roundDomain ℝ)) {c ρ : ℝ} (hρ : ρ ≠ 0)
    (hΨ : LPOfLaw T L (roundDomain ℝ) fun ℓ =>
      c * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))) :
    LPContBounded T L (roundDomain ℝ) ∧ AxiomL4SC L (roundDomain ℝ) ∧
      AxiomL5S L (roundDomain ℝ) := by
  have hpow : ∀ x d : ℝ, (2 : ℝ) ^ (-(ρ * (x + d))) =
      (2 : ℝ) ^ (-(ρ * d)) * (2 : ℝ) ^ (-(ρ * x)) := fun x d => by
    rw [← Real.rpow_add two_pos]
    ring_nf
  have hl2 := Real.log_pos one_lt_two
  refine ⟨firstLNec_contBounded (g := fun x => (2 : ℝ) ^ (-(ρ * x)))
    (g' := fun t => Real.log 2 * -(ρ * 1) * (2 : ℝ) ^ (-(ρ * t)))
    (H := fun y => c * Real.logb 2 y)
    (fun t => ((hasDerivAt_id' t).const_mul ρ).neg.const_rpow two_pos)
    (continuous_const.mul (firstP_exp_continuous ρ)) ?_
    (fun ℓ hℓ => continuousAt_const.mul (Real.continuousAt_logb
      (lsel_sum_pos hℓ.1 (firstLNec_ne_zero hℓ) (lsel_exp_pos ρ)).ne')) hΨ, ?_⟩
  · rcases lt_or_gt_of_ne hρ with h | h
    · exact Or.inl fun t => mul_nonneg (mul_nonneg hl2.le (by linarith)) (lsel_exp_pos ρ t).le
    · exact Or.inr fun t => mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hl2.le (by linarith)) (lsel_exp_pos ρ t).le
  refine firstLNec_sc h2 h3 hIP h7 hPP hTP hΨ (σ := -(c * ρ)) (fun ℓ hℓ d => ?_) (by simp)
  have hE := lsel_sum_pos hℓ.1 (firstLNec_ne_zero hℓ) (lsel_exp_pos ρ)
  rw [firstLNec_sum_shift ℓ (fun x => (2 : ℝ) ^ (-(ρ * x))) d]
  have e : (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * (x + d)))) =
      (2 : ℝ) ^ (-(ρ * d)) * ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)) := by
    simp only [Finsupp.sum, Finset.mul_sum, hpow]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e, Real.logb_mul (lsel_exp_pos ρ d).ne' hE.ne', Real.logb_rpow two_pos (by norm_num)]
  ring

/-- **Necessity in full** (`notes/phase-a-ptl-findings.md`, Section 6.4, "where the axioms do not
select"): where `I`, `P` and `T` have the forms `IPLogForm`, `PPLogSumForm` and `TPThirdForm`,
each of the three forms of Proposition 6 with `λ > 0` (the conclusion of `firstL_forms_pos`)
meets every hypothesis on `L` of `firstL_forms`: (L1a), (L2a) with its continuity part, (L3c),
(L4a), (L4-SC) and (L5-S), on the Round domain (`firstL_forms_necessity`, `firstLNec_first`,
`firstLNec_log`).

* `C`, `I`, `P`, `T`, `L`: the objects of the levels C, I, P, T and L (implicit)
* `h2`, `h3`: (C2a), (C3) for `C` on the Round domain
* `hIP`, `h7`, `hPP`, `hTP`: `IPLogForm C I`, (I7-S), `PPLogSumForm I P`, `TPThirdForm P T` on
  the Round domain
* `h`: `L` is `λ E T`, or `λ ld E 2^(−ρT)` with `ρ < 0`, or `−λ ld E 2^(−ρT)` with `ρ > 0`, with
  `λ > 0`, on the realised laws of `T`

The result is (L1a), (L2a), (L3c), (L4a) for `T`, `L` and (L4-SC), (L5-S) for `L` on the Round
domain. -/
theorem firstL_forms_necessity_full (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (hIP : IPLogForm C I (roundDomain ℝ))
    (h7 : AxiomI7S I (roundDomain ℝ)) (hPP : PPLogSumForm I P (roundDomain ℝ))
    (hTP : TPThirdForm P T (roundDomain ℝ))
    (h : (∃ lam : ℝ, 0 < lam ∧ LPOfLaw T L (roundDomain ℝ) fun ℓ => lam * ℓ.sum fun x w => w * x) ∨
      (∃ lam ρ : ℝ, 0 < lam ∧ ρ < 0 ∧ LPOfLaw T L (roundDomain ℝ) fun ℓ =>
        lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))) ∨
      (∃ lam ρ : ℝ, 0 < lam ∧ 0 < ρ ∧ LPOfLaw T L (roundDomain ℝ) fun ℓ =>
        -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))))) :
    AxiomL1a T L (roundDomain ℝ) ∧ AxiomL2a T L (roundDomain ℝ) ∧
      AxiomL3c T L (roundDomain ℝ) ∧ AxiomL4a T L (roundDomain ℝ) ∧
      AxiomL4SC L (roundDomain ℝ) ∧ AxiomL5S L (roundDomain ℝ) := by
  obtain ⟨l1, l2, l3, l4⟩ := firstL_forms_necessity h
  have hrest : LPContBounded T L (roundDomain ℝ) ∧ AxiomL4SC L (roundDomain ℝ) ∧
      AxiomL5S L (roundDomain ℝ) := by
    rcases h with ⟨lam, -, hΨ⟩ | ⟨lam, ρ, -, hρ, hΨ⟩ | ⟨lam, ρ, -, hρ, hΨ⟩
    · exact firstLNec_first h2 h3 hIP h7 hPP hTP hΨ
    · exact firstLNec_log h2 h3 hIP h7 hPP hTP hρ.ne hΨ
    · exact firstLNec_log h2 h3 hIP h7 hPP hTP hρ.ne' (c := -lam) fun ℓ v hv => by
        rw [hΨ _ _ hv]
        beta_reduce
        rw [neg_mul]
  exact ⟨l1, ⟨l2, hrest.1⟩, l3, l4, hrest.2⟩

/-! ### Where the axioms do not select -/

/-- the lottery with mass `1/2` at `x` and at `y` is a lottery on the real line.

* `x`, `y`: the two values

The result is `δ_x / 2 + δ_y / 2 ∈ finLotteries univ`. -/
private theorem firstLNec_half_mem (x y : ℝ) :
    (Finsupp.single x (1 / 2) + Finsupp.single y (1 / 2) : Meas ℝ ℝ) ∈ finLotteries univ := by
  have := mix_mem_finLotteries (single_mem_finLotteries (mem_univ x))
    (single_mem_finLotteries (mem_univ y)) (α := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [Finsupp.smul_single_one, Finsupp.smul_single_one] at this
  convert this using 3
  norm_num

/-- **the three forms exclude one another** where every lottery is a realised law of `T`
(`firstL_real`): the first form meets (L-RAw) and fails (L-RA) at the realised spread
`δ_1 ↦ δ_0 / 2 + δ_2 / 2` (`FindingLRAFirst`), while the second form with (L-RAw) has `λ < 0` and
then meets (L-RA) (`FindingLRASecond`); the third form meets (L-T4) (`FindingLT4Third`), which
excludes the first and second at the realised branches `δ_0 / 2 + δ_y / 2` (`FindingLT4Forms`).

* `C`, `I`, `P`, `T`: the objects of the levels C, I, P and T (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `hIP`, `hPP`, `hTP`: `IPLogForm C I`, `PPLogSumForm I P`, `TPThirdForm P T` on the Round
  domain
* `L`: the object of long-term power

The result is that the first form excludes the second, and the third excludes the first and the
second, for `T`, `L` on the Round domain. -/
private theorem firstLNec_exclusive (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (hIP : IPLogForm C I (roundDomain ℝ))
    (hPP : PPLogSumForm I P (roundDomain ℝ)) (hTP : TPThirdForm P T (roundDomain ℝ))
    (L : RoundLPObject ℝ) :
    (LPFirstForm T L (roundDomain ℝ) → ¬ LPSecondForm T L (roundDomain ℝ)) ∧
      (LPThirdForm T L (roundDomain ℝ) →
        ¬ LPFirstForm T L (roundDomain ℝ) ∧ ¬ LPSecondForm T L (roundDomain ℝ)) := by
  have hreal := firstL_real h2 h3 h4 h5 hIP hPP hTP L
  have hspread : ∃ (ℓ ℓ' : Meas ℝ ℝ) (v v' : ℝ), LPAt T L (roundDomain ℝ) ℓ v ∧
      LPAt T L (roundDomain ℝ) ℓ' v' ∧ SpreadsLaw ℓ ℓ' := by
    obtain ⟨v, hv⟩ := hreal (0 + Finsupp.single 1 (1 / 2 + 1 / 2)) (by
      rw [zero_add]; norm_num; exact single_mem_finLotteries (mem_univ 1))
    obtain ⟨v', hv'⟩ := hreal (0 + Finsupp.single 0 (1 / 2) + Finsupp.single 2 (1 / 2)) (by
      rw [zero_add]; exact firstLNec_half_mem 0 2)
    exact ⟨_, _, v, v', hv, hv', 0, 1, 0, 2, 1 / 2, 1 / 2, fun _ => le_rfl, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, rfl, rfl⟩
  have hbr : ∃ (μ : Meas ℝ ℝ) (p y₀ v₀ : ℝ), (∀ u, 0 ≤ μ u) ∧ 0 < p ∧ p < 1 ∧
      LPAt T L (roundDomain ℝ) (μ + Finsupp.single y₀ p) v₀ ∧
      ∀ B : ℝ, ∃ y v : ℝ, B < y ∧ LPAt T L (roundDomain ℝ) (μ + Finsupp.single y p) v := by
    obtain ⟨v₀, hv₀⟩ := hreal _ (firstLNec_half_mem 0 0)
    refine ⟨Finsupp.single 0 (1 / 2), 1 / 2, 0, v₀, fun u => ?_, by norm_num, by norm_num, hv₀,
      fun B => ?_⟩
    · rw [Finsupp.single_apply]; split_ifs <;> norm_num
    · obtain ⟨v, hv⟩ := hreal _ (firstLNec_half_mem 0 (B + 1))
      exact ⟨B + 1, v, by linarith, hv⟩
  refine ⟨fun h1 ⟨lam, ρ, hl, hρ, h⟩ => ?_, fun h3' => FindingLT4Forms T L hbr
    (FindingLT4Third T L h3')⟩
  obtain ⟨hw, hn⟩ := FindingLRAFirst T L h1
  obtain ⟨hRA, hlt⟩ := FindingLRASecond T L lam ρ hl hρ h
  exact hn hspread (hRA (hlt hspread hw))

/-- the object of long-term power that is a given function `Ψ` of the law of `T`.

* `T`: the object of trajectory-specific power
* `Ψ`: the function of the law

The result is the object `L` with `L(s) = Ψ(law of T at s)`. -/
private noncomputable def firstLNecLP (T : RoundTPObject ℝ) (Ψ : Meas ℝ ℝ → ℝ) :
    RoundLPObject ℝ where
  val M πr who s := Ψ (valueLaw (M.restLaw πr M.joint s) (T.val M πr who s))

/-- `firstLNecLP T Ψ` is `Ψ` of the law of `T` on the realised laws.

* `T`: the object of trajectory-specific power
* `Ψ`: the function of the law

The result is `LPOfLaw T (firstLNecLP T Ψ) Ψ` on the Round domain. -/
private theorem firstLNecLP_ofLaw (T : RoundTPObject ℝ) (Ψ : Meas ℝ ℝ → ℝ) :
    LPOfLaw T (firstLNecLP T Ψ) (roundDomain ℝ) Ψ := by
  rintro ℓ v ⟨n, St, Ar, Ah, Γ, M, π, who, s, -, -, -, hlaw, rfl⟩
  exact congrArg Ψ hlaw

/-- **Where the axioms do not select** (`notes/phase-a-ptl-findings.md`, Section 6.4): where `C`
meets (C2a) to (C5a) and `I`, `P`, `T` have the forms `IPLogForm` (with (I7-S)), `PPLogSumForm`
and `TPThirdForm`, each of the three forms of Proposition 6, for every `λ > 0` and every `ρ` of
its sign, is the form of an `L` that meets every hypothesis on `L` of `firstL_forms` ((L1a),
(L2a), (L3c), (L4a), (L4-SC), (L5-S); `firstL_forms_necessity_full`) and has neither of the other
two forms (`firstLNec_exclusive`). So the disjunction of `firstL_forms` is not narrowed by these
hypotheses; (L-RA) (`firstL_forms_RA`) or (L-T4) (`firstL_forms_T4`) narrows it to the third
form.

* `C`, `I`, `P`, `T`: the objects of the levels C, I, P and T (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `hIP`, `h7`, `hPP`, `hTP`: `IPLogForm C I`, (I7-S), `PPLogSumForm I P`, `TPThirdForm P T` on
  the Round domain

The result is, for each of the three forms with `λ > 0` (and `ρ < 0`, `ρ > 0` for the second and
third), an `L` with (L1a), (L2a), (L3c), (L4a), (L4-SC), (L5-S), that form, and neither of the
other two forms, on the Round domain. -/
theorem firstL_forms_not_selected (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (hIP : IPLogForm C I (roundDomain ℝ))
    (h7 : AxiomI7S I (roundDomain ℝ)) (hPP : PPLogSumForm I P (roundDomain ℝ))
    (hTP : TPThirdForm P T (roundDomain ℝ)) :
    (∀ lam : ℝ, 0 < lam → ∃ L : RoundLPObject ℝ,
      (AxiomL1a T L (roundDomain ℝ) ∧ AxiomL2a T L (roundDomain ℝ) ∧
        AxiomL3c T L (roundDomain ℝ) ∧ AxiomL4a T L (roundDomain ℝ) ∧
        AxiomL4SC L (roundDomain ℝ) ∧ AxiomL5S L (roundDomain ℝ)) ∧
      (LPOfLaw T L (roundDomain ℝ) fun ℓ => lam * ℓ.sum fun x w => w * x) ∧
      ¬ LPSecondForm T L (roundDomain ℝ) ∧ ¬ LPThirdForm T L (roundDomain ℝ)) ∧
    (∀ lam ρ : ℝ, 0 < lam → ρ < 0 → ∃ L : RoundLPObject ℝ,
      (AxiomL1a T L (roundDomain ℝ) ∧ AxiomL2a T L (roundDomain ℝ) ∧
        AxiomL3c T L (roundDomain ℝ) ∧ AxiomL4a T L (roundDomain ℝ) ∧
        AxiomL4SC L (roundDomain ℝ) ∧ AxiomL5S L (roundDomain ℝ)) ∧
      (LPOfLaw T L (roundDomain ℝ) fun ℓ =>
        lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))) ∧
      ¬ LPFirstForm T L (roundDomain ℝ) ∧ ¬ LPThirdForm T L (roundDomain ℝ)) ∧
    (∀ lam ρ : ℝ, 0 < lam → 0 < ρ → ∃ L : RoundLPObject ℝ,
      (AxiomL1a T L (roundDomain ℝ) ∧ AxiomL2a T L (roundDomain ℝ) ∧
        AxiomL3c T L (roundDomain ℝ) ∧ AxiomL4a T L (roundDomain ℝ) ∧
        AxiomL4SC L (roundDomain ℝ) ∧ AxiomL5S L (roundDomain ℝ)) ∧
      (LPOfLaw T L (roundDomain ℝ) fun ℓ =>
        -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))))) ∧
      ¬ LPFirstForm T L (roundDomain ℝ) ∧ ¬ LPSecondForm T L (roundDomain ℝ)) := by
  refine ⟨fun lam hl => ?_, fun lam ρ hl hρ => ?_, fun lam ρ hl hρ => ?_⟩
  · have hΨ := firstLNecLP_ofLaw T fun ℓ => lam * ℓ.sum fun x w => w * x
    have hx := firstLNec_exclusive h2 h3 h4 h5 hIP hPP hTP (firstLNecLP T fun ℓ =>
      lam * ℓ.sum fun x w => w * x)
    have h1 : LPFirstForm T _ (roundDomain ℝ) := ⟨lam, hl.ne', hΨ⟩
    exact ⟨_, firstL_forms_necessity_full h2 h3 hIP h7 hPP hTP (Or.inl ⟨lam, hl, hΨ⟩), hΨ,
      hx.1 h1, fun h3' => (hx.2 h3').1 h1⟩
  · have hΨ := firstLNecLP_ofLaw T fun ℓ =>
      lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))
    have hx := firstLNec_exclusive h2 h3 h4 h5 hIP hPP hTP (firstLNecLP T fun ℓ =>
      lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))))
    have h2' : LPSecondForm T _ (roundDomain ℝ) := ⟨lam, ρ, hl.ne', hρ, hΨ⟩
    exact ⟨_, firstL_forms_necessity_full h2 h3 hIP h7 hPP hTP
      (Or.inr (Or.inl ⟨lam, ρ, hl, hρ, hΨ⟩)), hΨ, fun h1 => hx.1 h1 h2',
      fun h3' => (hx.2 h3').2 h2'⟩
  · have hΨ := firstLNecLP_ofLaw T fun ℓ =>
      -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))))
    have hx := firstLNec_exclusive h2 h3 h4 h5 hIP hPP hTP (firstLNecLP T fun ℓ =>
      -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))))
    have h3' : LPThirdForm T _ (roundDomain ℝ) := ⟨lam, ρ, hl.ne', hρ, hΨ⟩
    exact ⟨_, firstL_forms_necessity_full h2 h3 hIP h7 hPP hTP
      (Or.inr (Or.inr ⟨lam, ρ, hl, hρ, hΨ⟩)), hΨ, (hx.2 h3').1, (hx.2 h3').2⟩

end SafeAgents
