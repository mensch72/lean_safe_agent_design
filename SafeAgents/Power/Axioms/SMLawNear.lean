import SafeAgents.Power.Axioms.FirstGAC
import SafeAgents.Power.Axioms.L

/-!
# Expectations of near laws

The continuity of an expectation `E_ℓ g`, `g` smooth and monotone, for the nearness of laws
(`NearLaw`, the Lévy distance) among lotteries whose values are bounded by a common `R`
(`smLawNear_expect`): by integration by parts against the distribution function, a law `ℓ′`
within `δ` of `ℓ` has `E_ℓ′ g` between `E_ℓ g(· − δ) − δ G` and `E_ℓ g(· + δ) + δ G`, and both
bounds tend to `E_ℓ g` as `δ → 0`. The argument is that of
`SafeAgents/Power/Axioms/FirstLNec.lean` (the continuity part of (L2a) on the Round domain),
stated here for every reading that needs it.
-/

namespace SafeAgents

open Set

/-- the unit step at `y` is monotone.

* `y`: the place of the step

The result is that `t ↦ 1` for `y ≤ t`, `0` otherwise, is monotone. -/
private theorem smLawNear_step_mono (y : ℝ) :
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
private theorem smLawNear_integral_step {g g' : ℝ → ℝ} (hd : ∀ t, HasDerivAt g (g' t) t)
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
private theorem smLawNear_integral_cdf {g g' : ℝ → ℝ} (hd : ∀ t, HasDerivAt g (g' t) t)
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
    (((smLawNear_step_mono _).intervalIntegrable).continuousOn_mul hc.continuousOn).const_mul _]
  rw [Finset.sum_congr rfl fun x hx => by
    rw [intervalIntegral.integral_const_mul,
      smLawNear_integral_step hd hc (hs x hx).1 (hs x hx).2]]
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
private theorem smLawNear_bounds {g g' : ℝ → ℝ} (hd : ∀ t, HasDerivAt g (g' t) t)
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
  have i0 := smLawNear_integral_cdf hd hc hℓ'.2.1 (hsupp hs' 0 (by simp))
  have ip := smLawNear_integral_cdf hd hc hℓ.2.1 (hsupp hs δ habs)
  have im := smLawNear_integral_cdf hd hc hℓ.2.1 (hsupp hs (-δ) habs')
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
with values in a common bounded interval (`smLawNear_bounds`; the bounds tend to `E_ℓ g` as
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
private theorem smLawNear_expect_near {g g' : ℝ → ℝ} (hd : ∀ t, HasDerivAt g (g' t) t)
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
  obtain ⟨b1, b2⟩ := smLawNear_bounds hd hc hpos hℓ hℓ' hM0 hs (hs' ℓ' hb) hδ0.le hδ1 hn
  have e1 := hηφ δ (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; exact hδη)
  have e2 := hηφ (-δ) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ0]; exact hδη)
  simp only [Real.dist_eq, add_zero] at e1 e2
  simp only [← sub_eq_add_neg] at e2
  rw [abs_lt] at e1 e2 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

/-- `smLawNear_expect_near` for a monotone `g` of either sense (through `−g`).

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
theorem smLawNear_expect {g g' : ℝ → ℝ} (hd : ∀ t, HasDerivAt g (g' t) t)
    (hc : Continuous g') (hsg : (∀ t, 0 ≤ g' t) ∨ ∀ t, g' t ≤ 0) {ℓ : Meas ℝ ℝ}
    (hℓ : ℓ ∈ finLotteries univ) (R ε : ℝ) (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ ℓ' ∈ finLotteries univ, BoundedLaw R ℓ' → NearLaw δ ℓ ℓ' →
      |∑ x ∈ ℓ'.support, ℓ' x * g x - ∑ x ∈ ℓ.support, ℓ x * g x| < ε := by
  rcases hsg with hp | hn
  · exact smLawNear_expect_near hd hc hp hℓ R ε hε
  · obtain ⟨δ, hδ, h⟩ := smLawNear_expect_near (g := fun t => -g t) (g' := fun t => -g' t)
      (fun t => (hd t).neg) hc.neg (fun t => neg_nonneg.2 (hn t)) hℓ R ε hε
    refine ⟨δ, hδ, fun ℓ' hℓ' hb hn' => ?_⟩
    have := h ℓ' hℓ' hb hn'
    simp only [mul_neg, Finset.sum_neg_distrib] at this
    rwa [neg_sub_neg, abs_sub_comm] at this

end SafeAgents
