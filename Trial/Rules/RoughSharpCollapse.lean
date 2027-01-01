import Trial.Rules.RoughPaceCollapse
import Trial.Rules.RoughSharpCap

/-!
# The `9 / 7` two-action cap propagated through the paced iteration

The sharp scalar cap in `RoughSharpCap` was previously only a coefficient
estimate.  This file turns it into a `MenuMeanBound`, and hence into valid
level and power sequences.  In particular, exact pace collapse now holds for
`β ≥ 1 / 7`, improving the earlier threshold `β ≥ 7 / 25`, and the resulting
horizon-two upper bound is strictly smaller than the rational-cap bound
whenever the two scalar factors are separated as stated below.
-/

namespace SafeAgents.Rough.SharpCollapse

open Hierarchy Constrained OpenHier Finset
open scoped Real
open Set

/-- The better of the tilt-dependent estimate and the sharp `9 / 7` cap. -/
noncomputable def sharpFactor (s : ℝ) : ℝ :=
  min (min s 2) SharpCap.sharpCap

/-- The canonical pace associated with `sharpFactor`. -/
noncomputable def sharpPace (m : MetricPar) : ℝ :=
  meanPace m.β (sharpFactor (m.β / m.η))

lemma one_le_sharpFactor {s : ℝ} (hs : 1 ≤ s) : 1 ≤ sharpFactor s := by
  exact le_min (le_min hs (by norm_num))
    (by norm_num [SharpCap.sharpCap])

lemma sharpFactor_le_min (s : ℝ) : sharpFactor s ≤ min s 2 :=
  min_le_left _ _

/-- The absolute derivative along a two-coordinate log path has the sharp-cap
Lipschitz constant. -/
lemma sharp_abs_pairLogPathDeriv_le {s : ℝ} (hs : 1 ≤ s) (x y u v l : ℝ) :
    |pairLogPathDeriv s x y u v l| ≤ sharpFactor s * max |u| |v| := by
  unfold pairLogPathDeriv
  set A := twoCoeff s (Real.exp (x + l * u)) (Real.exp (y + l * v)) with hA
  set B := twoCoeff s (Real.exp (y + l * v)) (Real.exp (x + l * u)) with hB
  have hcoeff : |A| + |B| ≤ sharpFactor s := by
    rw [hA, hB, sharpFactor]
    exact le_min (m10_twoCoeff_bound_min hs (Real.exp_pos _) (Real.exp_pos _))
      (SharpCap.twoCoeff_bound_ninths hs (Real.exp_pos _) (Real.exp_pos _))
  have hM : 0 ≤ max |u| |v| := (abs_nonneg u).trans (le_max_left _ _)
  calc
    |u * A + v * B| ≤ |u * A| + |v * B| := abs_add_le _ _
    _ = |u| * |A| + |v| * |B| := by rw [abs_mul, abs_mul]
    _ ≤ max |u| |v| * |A| + max |u| |v| * |B| :=
      add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    _ = max |u| |v| * (|A| + |B|) := by ring
    _ ≤ max |u| |v| * sharpFactor s :=
      mul_le_mul_of_nonneg_left hcoeff hM
    _ = sharpFactor s * max |u| |v| := mul_comm _ _

/-- Finite two-action log perturbation bound with the sharp-cap factor. -/
lemma sharp_abs_pairLogTilted_sub_le {s : ℝ} (hs : 1 ≤ s) (x y u v : ℝ) :
    |pairLogTilted s (x + u) (y + v) - pairLogTilted s x y| ≤
      sharpFactor s * max |u| |v| := by
  let f : ℝ → ℝ := pairLogPath s x y u v
  let f' : ℝ → ℝ := pairLogPathDeriv s x y u v
  have hd (l : ℝ) : HasDerivAt f (f' l) l := by
    dsimp [f, f']
    rw [← m10_pairLogPathDerivRaw_eq]
    exact hasDerivAt_pairLogPath_raw s x y u v l
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := f) (f' := f') (C := sharpFactor s * max |u| |v|)
    (fun l _ => (hd l).hasDerivWithinAt) (fun l _ => by
      dsimp [f']
      exact sharp_abs_pairLogPathDeriv_le hs x y u v l)
  simpa [f, pairLogPath, Real.norm_eq_abs] using h

/-- Finite one-step error bound for two actions with the sharp-cap factor. -/
lemma sharp_pairTilted_upto {s e x y x' y' : ℝ} (hs : 1 ≤ s)
    (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
    (hxx' : Upto e x x') (hyy' : Upto e y y') :
    Upto (sharpFactor s * e) (pairTilted s x y) (pairTilted s x' y') := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hinput : ∀ {a a' : ℝ}, 0 < a → 0 < a' → Upto e a a' →
      |Real.log a' - Real.log a| ≤ Real.log 2 * e := by
    intro a a' ha ha' h
    have hb := (upto_iff ha ha').1 h
    have heq : |Real.logb 2 a - Real.logb 2 a'| =
        |Real.log a - Real.log a'| / Real.log 2 := by
      rw [Real.logb, Real.logb, ← sub_div, abs_div, abs_of_pos hlog2]
    rw [heq] at hb
    have hc := (div_le_iff₀ hlog2).1 hb
    rw [abs_sub_comm]
    simpa [mul_comm] using hc
  have hmax : max |Real.log x' - Real.log x| |Real.log y' - Real.log y| ≤
      Real.log 2 * e :=
    max_le (hinput hx hx' hxx') (hinput hy hy' hyy')
  have hlip := sharp_abs_pairLogTilted_sub_le hs (Real.log x) (Real.log y)
    (Real.log x' - Real.log x) (Real.log y' - Real.log y)
  have haddx : Real.log x + (Real.log x' - Real.log x) = Real.log x' := by ring
  have haddy : Real.log y + (Real.log y' - Real.log y) = Real.log y' := by ring
  rw [haddx, haddy, pairLogTilted_log hx' hy', pairLogTilted_log hx hy] at hlip
  have hC : 0 ≤ sharpFactor s := (one_le_sharpFactor hs).trans' zero_le_one
  have hnat : |Real.log (pairTilted s x' y') - Real.log (pairTilted s x y)| ≤
      sharpFactor s * (Real.log 2 * e) :=
    hlip.trans (mul_le_mul_of_nonneg_left hmax hC)
  rw [upto_iff (m10_pairTilted_pos hx hy) (m10_pairTilted_pos hx' hy')]
  rw [Real.logb, Real.logb, ← sub_div, abs_div, abs_of_pos hlog2,
    abs_sub_comm (Real.log (pairTilted s x y)) (Real.log (pairTilted s x' y'))]
  apply (div_le_iff₀ hlog2).2
  calc
    |Real.log (pairTilted s x' y') - Real.log (pairTilted s x y)| ≤
        sharpFactor s * (Real.log 2 * e) := hnat
    _ = sharpFactor s * e * Real.log 2 := by ring

/-- The sharp scalar estimate on every nonempty menu with at most two actions. -/
lemma sharp_tiltedMean_upto_of_card_le_two {A : Type} [DecidableEq A] {t : Finset A}
    (ht : t.Nonempty) (hcard : t.card ≤ 2) {s e : ℝ} {q q' : A → ℝ}
    (hs : 1 ≤ s) (he : 0 ≤ e) (hq : ∀ a ∈ t, 0 < q a) (hq' : ∀ a ∈ t, 0 < q' a)
    (h : ∀ a ∈ t, Upto e (q a) (q' a)) :
    Upto (sharpFactor s * e) (tiltedMean t s q) (tiltedMean t s q') := by
  have hpos : 0 < t.card := Finset.card_pos.mpr ht
  have hc : t.card = 1 ∨ t.card = 2 := by omega
  rcases hc with hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
    have ha : a ∈ ({a} : Finset A) := by simp
    rw [m10_tiltedMean_singleton (hq a ha), m10_tiltedMean_singleton (hq' a ha)]
    apply (h a ha).mono (hq a ha).le (hq' a ha).le
    simpa using mul_le_mul_of_nonneg_right (one_le_sharpFactor hs) he
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
    have ha : a ∈ ({a, b} : Finset A) := by simp
    have hb : b ∈ ({a, b} : Finset A) := by simp
    rw [m10_tiltedMean_pair hab, m10_tiltedMean_pair hab]
    exact sharp_pairTilted_upto hs (hq a ha) (hq b hb) (hq' a ha) (hq' b hb)
      (h a ha) (h b hb)

/-- The sharp scalar estimate packaged as a `MenuMeanBound`. -/
lemma sharp_menuMeanBound (Ar : Type) {s : ℝ} (hs : 1 ≤ s) :
    MenuMeanBound Ar 2 s (sharpFactor s) := by
  classical
  intro t ht hcard b q q' hq hq' h
  have hb : 0 ≤ b := by
    obtain ⟨a, ha⟩ := ht
    exact (abs_nonneg _).trans ((upto_iff (hq a ha) (hq' a ha)).1 (h a ha))
  exact sharp_tiltedMean_upto_of_card_le_two ht hcard hs hb hq hq' h

/-- Certified two-action upper bounds from the sharp `9 / 7` cap. -/
theorem sharp_evenBoundsAtMost_two {m : MetricPar} {ε₀ : ℝ}
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 ≤ m.β) (h0 : 0 ≤ ε₀)
    (hs : 1 ≤ m.β / m.η) :
    EvenBoundsAtMost m 2 ε₀ (fun n => sharpPace m ^ n * ε₀)
      (pacedPower m.β (sharpPace m) ε₀) := by
  unfold sharpPace
  exact evenBoundsAtMost_meanPace hξ hη hβ h0 (one_le_sharpFactor hs)
    (fun Ar => sharp_menuMeanBound Ar hs)

/-- The sharp-cap bounds in the high-softness regime. -/
theorem sharp_evenBoundsAtMost_two_of_high {m : MetricPar} {ε₀ : ℝ}
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hregime : m.η * (1 + m.β) ≤ m.β) (h0 : 0 ≤ ε₀) :
    EvenBoundsAtMost m 2 ε₀ (fun n => sharpPace m ^ n * ε₀)
      (pacedPower m.β (sharpPace m) ε₀) :=
  sharp_evenBoundsAtMost_two hξ hη hβ.le h0
    (m10_one_lt_ratio_of_high hη hβ hregime).le

/-- Exact least two-action bounds whenever the sharp factor is dominated by
power feedback. -/
theorem leastInf_two_eq_selfPace_of_sharpFactor_le
    {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    (hs : 1 ≤ m.β / m.η)
    (hfactor : sharpFactor (m.β / m.η) ≤ 1 + 2 * m.β) :
    LeastInfimum.leastLevelBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) ∧
      LeastInfimum.leastPowerBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) := by
  exact PaceCollapse.leastInf_two_eq_selfPace_of_meanFactor_le
    hζ hξ hη hβ hp₀ hω h0 (one_le_sharpFactor hs)
    (fun Ar => sharp_menuMeanBound Ar hs) hfactor

/-- A tilt ratio below the power-feedback pace is sufficient for sharp collapse. -/
lemma sharpFactor_le_selfPace_of_ratio_le {β η : ℝ}
    (h : β / η ≤ 1 + 2 * β) :
    sharpFactor (β / η) ≤ 1 + 2 * β := by
  exact (sharpFactor_le_min _).trans ((min_le_left _ _).trans h)

/-- Since `sharpCap = 9 / 7`, `β ≥ 1 / 7` suffices independently of the tilt. -/
lemma sharpFactor_le_selfPace_of_one_div_seven_le {β η : ℝ}
    (hβ : (1 / 7 : ℝ) ≤ β) :
    sharpFactor (β / η) ≤ 1 + 2 * β := by
  have hcap : SharpCap.sharpCap ≤ 1 + 2 * β := by
    unfold SharpCap.sharpCap
    linarith
  exact (min_le_right _ _).trans hcap

/-- **A ratio-independent exact regime improving the former `7 / 25` threshold.** -/
theorem leastInf_two_eq_selfPace_of_high_of_one_div_seven_le
    {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hregime : m.η * (1 + m.β) ≤ m.β) (h0 : 0 ≤ ε₀)
    (hβlarge : (1 / 7 : ℝ) ≤ m.β) :
    LeastInfimum.leastLevelBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) ∧
      LeastInfimum.leastPowerBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) := by
  exact leastInf_two_eq_selfPace_of_sharpFactor_le
    hζ hξ hη hβ hp₀ hω h0 (m10_one_lt_ratio_of_high hη hβ hregime).le
    (sharpFactor_le_selfPace_of_one_div_seven_le hβlarge)

/-- The exact horizon-two level and power values in the extended collapse regime. -/
theorem leastInf_two_two_of_high_of_one_div_seven_le
    {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hregime : m.η * (1 + m.β) ≤ m.β) (h0 : 0 ≤ ε₀)
    (hβlarge : (1 / 7 : ℝ) ≤ m.β) :
    LeastInfimum.leastLevelBound m 2 ε₀ 2 = (1 + 2 * m.β) ^ 2 * ε₀ ∧
      LeastInfimum.leastPowerBound m 2 ε₀ 2 = (1 + 2 * m.β) ^ 2 * ε₀ := by
  have h := leastInf_two_eq_selfPace_of_high_of_one_div_seven_le
    hζ hξ hη hβ hp₀ hω hregime h0 hβlarge
  exact ⟨by simpa using congrFun h.1 2, by simpa using congrFun h.2 2⟩

/-- This parameter choice is beyond both previous ratio-independent and
ratio-dependent collapse criteria. -/
lemma one_div_five_example_regime {m : MetricPar}
    (hβ : m.β = 1 / 5) (hη : m.η = 1 / 100) :
    m.η * (1 + m.β) ≤ m.β ∧ m.β < 7 / 25 ∧
      1 + 2 * m.β < m.β / m.η := by
  rw [hβ, hη]
  norm_num

/-- An exact horizon-two value in a high-tilt case not covered by the old
`7 / 25` threshold or by the old ratio criterion. -/
theorem leastLevelBound_two_eq_49_div_25_example
    {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    (hβeq : m.β = 1 / 5) (hηeq : m.η = 1 / 100) :
    LeastInfimum.leastLevelBound m 2 ε₀ 2 = (49 / 25 : ℝ) * ε₀ := by
  have hregime := (one_div_five_example_regime hβeq hηeq).1
  have hlarge : (1 / 7 : ℝ) ≤ m.β := by rw [hβeq]; norm_num
  have h := (leastInf_two_two_of_high_of_one_div_seven_le
    hζ hξ hη hβ hp₀ hω hregime h0 hlarge).1
  rw [hβeq] at h
  norm_num at h ⊢
  exact h

/-- The sharp factor is never larger than the previous rational factor. -/
lemma sharpFactor_le_rationalFactor (s : ℝ) :
    sharpFactor s ≤ RationalCap.rationalFactor s := by
  unfold sharpFactor RationalCap.rationalFactor
  exact min_le_min le_rfl SharpCap.sharpCap_lt_rationalCap.le

/-- The sharp canonical pace is never larger than the rational canonical pace. -/
lemma sharpPace_le_rationalPace (m : MetricPar) :
    sharpPace m ≤ RationalCap.rationalPace m := by
  unfold sharpPace RationalCap.rationalPace meanPace
  exact max_le_max le_rfl (sharpFactor_le_rationalFactor _)

/-- At horizon two, a strict scalar-factor gap gives a strictly smaller certified
upper bound than the previous rational-cap pace. -/
theorem leastLevelBound_two_lt_rational_upper_of_sharp_gap
    {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀) (hε : 0 < ε₀)
    (hs : 1 ≤ m.β / m.η)
    (hself : 1 + 2 * m.β < sharpFactor (m.β / m.η))
    (hgap : sharpFactor (m.β / m.η) < RationalCap.rationalFactor (m.β / m.η)) :
    LeastInfimum.leastLevelBound m 2 ε₀ 2 <
      RationalCap.rationalPace m ^ 2 * ε₀ := by
  have hleast := LeastInfimum.isLeastEvenBoundsAtMost_inf (m := m) (K := 2)
    (ε₀ := ε₀) hζ hξ hη hβ hp₀ hω h0 (by omega)
  have hle : LeastInfimum.leastLevelBound m 2 ε₀ 2 ≤ sharpPace m ^ 2 * ε₀ := by
    simpa using (hleast.2 _ _ (sharp_evenBoundsAtMost_two hξ hη hβ.le h0 hs) 2).1
  have hpaceSharp : sharpPace m = sharpFactor (m.β / m.η) := by
    unfold sharpPace meanPace
    exact max_eq_right hself.le
  have hpaceRational : RationalCap.rationalPace m =
      RationalCap.rationalFactor (m.β / m.η) := by
    unfold RationalCap.rationalPace meanPace
    exact max_eq_right (hself.trans hgap).le
  have hpace : sharpPace m < RationalCap.rationalPace m := by
    rw [hpaceSharp, hpaceRational]
    exact hgap
  have hsharpPos : 0 < sharpPace m := by
    rw [hpaceSharp]
    linarith
  have hrationalPos : 0 < RationalCap.rationalPace m := hsharpPos.trans hpace
  have hsum : 0 < sharpPace m + RationalCap.rationalPace m :=
    add_pos hsharpPos hrationalPos
  have hpow : sharpPace m ^ 2 < RationalCap.rationalPace m ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hpace) hsum]
  exact hle.trans_lt (mul_lt_mul_of_pos_right hpow hε)

/-- The strict-gap hypotheses are nonvacuous: `β = 1 / 10`, `η = 1 / 100`
lies in the high regime and has sharp factor `9 / 7` versus rational factor
`39 / 25`. -/
lemma sharp_gap_example {m : MetricPar} (hβ : m.β = 1 / 10) (hη : m.η = 1 / 100) :
    m.η * (1 + m.β) ≤ m.β ∧ 1 ≤ m.β / m.η ∧
      1 + 2 * m.β < sharpFactor (m.β / m.η) ∧
      sharpFactor (m.β / m.η) < RationalCap.rationalFactor (m.β / m.η) := by
  rw [hβ, hη]
  norm_num [sharpFactor, RationalCap.rationalFactor, SharpCap.sharpCap,
    RationalCap.rationalCap]

/-- The explicit new horizon-two sandwich at `β = 1 / 10`, `η = 1 / 100`.
The lower endpoint is the universal two-action lower bound and the upper
endpoint is the new sharp-cap bound. -/
theorem leastLevelBound_two_sharp_sandwich_example
    {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    (hβeq : m.β = 1 / 10) (hηeq : m.η = 1 / 100) :
    (36 / 25 : ℝ) * ε₀ ≤ LeastInfimum.leastLevelBound m 2 ε₀ 2 ∧
      LeastInfimum.leastLevelBound m 2 ε₀ 2 ≤ (81 / 49 : ℝ) * ε₀ := by
  have hregime := (sharp_gap_example hβeq hηeq).1
  have hs := (m10_one_lt_ratio_of_high hη hβ hregime).le
  have hleast := LeastInfimum.isLeastEvenBoundsAtMost_inf (m := m) (K := 2)
    (ε₀ := ε₀) hζ hξ hη hβ hp₀ hω h0 (by omega)
  have hlower := BudgetGap.evenBoundsAtMost_lower_of_two_le
    hζ hξ hη hβ hp₀ hω h0 (K := 2) (by omega) hleast.1 2
  have hupper := hleast.2 _ _ (sharp_evenBoundsAtMost_two hξ hη hβ.le h0 hs) 2
  norm_num [sharpPace, sharpFactor, SharpCap.sharpCap, meanPace, hβeq, hηeq]
    at hlower hupper ⊢
  exact ⟨hlower.1, hupper.1⟩

/-- A concrete horizon-two strict improvement in the remaining small-`β`,
large-tilt regime.  The old certified upper pace is `39 / 25`, whereas the
new one is `9 / 7`; their squares are `1521 / 625` and `81 / 49`. -/
theorem leastLevelBound_two_lt_1521_div_625_example
    {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀) (hε : 0 < ε₀)
    (hβeq : m.β = 1 / 10) (hηeq : m.η = 1 / 100) :
    LeastInfimum.leastLevelBound m 2 ε₀ 2 < (1521 / 625 : ℝ) * ε₀ := by
  obtain ⟨hregime, hs, hself, hgap⟩ := sharp_gap_example hβeq hηeq
  have h := leastLevelBound_two_lt_rational_upper_of_sharp_gap
    hζ hξ hη hβ hp₀ hω h0 hε hs hself hgap
  norm_num [RationalCap.rationalPace, RationalCap.rationalFactor,
    RationalCap.rationalCap, meanPace, hβeq, hηeq] at h ⊢
  exact h

end SafeAgents.Rough.SharpCollapse
