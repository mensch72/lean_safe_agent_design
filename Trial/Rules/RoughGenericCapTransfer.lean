import Trial.Rules.RoughSharpCollapse
import Trial.Rules.RoughBoundaryLayer

/-!
# Generic scalar-cap transfer to two-action collapse

This file isolates the reduction from an arbitrary scalar cap on `pairValue`
to exact two-action collapse.  Nothing here proves a new scalar estimate: the
cap is taken as an explicit hypothesis `CapAt C` (or, in the one-sided form in
which such estimates are usually proved, `CapUAt M`).  The generic cap
`C` produces the factor `capFactor C s = min (min s 2) C`, is propagated
through the `MenuMeanBound` / `EvenBoundsAtMost` / `PaceCollapse` chain, and
gives exact collapse whenever `C ≤ 1 + 2 β`, i.e. for `β ≥ (C - 1) / 2`.
In particular, any cap `C ≤ 6 / 5` (equivalently any one-sided cap
`pairU t w ≤ 11 / 10`) yields exact collapse throughout the high regime
`β ≥ 1 / 10`, and the exact horizon-two value `36 / 25 * ε₀` at
`β = 1 / 10`, `η = 1 / 100`.
-/

namespace SafeAgents.Rough.GenericCapTransfer

open Hierarchy Constrained OpenHier Finset
open scoped Real
open Set
open SafeAgents.Rough.BoundaryLayer
open SafeAgents.Rough.CoordinateBridge

/-- The scalar cap `pairValue t w ≤ C` on the admissible domain. -/
def CapAt (C : ℝ) : Prop :=
  ∀ t w : ℝ, 0 < t → 0 < w → w ≤ 1 → pairValue t w ≤ C

/-- The one-sided scalar cap `pairU t w ≤ M` on the admissible domain. -/
def CapUAt (M : ℝ) : Prop :=
  ∀ t w : ℝ, 0 < t → 0 < w → w ≤ 1 → pairU t w ≤ M

lemma capAt_mono {C D : ℝ} (hCD : C ≤ D) (hC : CapAt C) : CapAt D :=
  fun t w ht hw hw1 => (hC t w ht hw hw1).trans hCD

lemma capUAt_mono {M N : ℝ} (hMN : M ≤ N) (hM : CapUAt M) : CapUAt N :=
  fun t w ht hw hw1 => (hM t w ht hw hw1).trans hMN

/-- Any genuine value cap is at least one. -/
lemma one_le_of_capAt {C : ℝ} (hcap : CapAt C) : 1 ≤ C := by
  have h := hcap 1 1 zero_lt_one zero_lt_one le_rfl
  simpa [pairValue_one] using h

/-- A value cap `C ≥ 1` is equivalent to the corresponding one-sided `pairU`
cap `(C + 1) / 2`. -/
lemma capAt_iff_capUAt {C : ℝ} (hC : 1 ≤ C) :
    CapAt C ↔ CapUAt ((C + 1) / 2) := by
  constructor
  · intro h t w ht hw hw1
    exact (pairValue_le_iff_pairU_le ht hw hw1 hC).1 (h t w ht hw hw1)
  · intro h t w ht hw hw1
    exact (pairValue_le_iff_pairU_le ht hw hw1 hC).2 (h t w ht hw hw1)

/-- The canonical scalar factor produced by a cap `C` at tilt ratio `s`. -/
noncomputable def capFactor (C s : ℝ) : ℝ :=
  min (min s 2) C

lemma capFactor_le_min (C s : ℝ) : capFactor C s ≤ min s 2 :=
  min_le_left _ _

lemma capFactor_le_cap (C s : ℝ) : capFactor C s ≤ C :=
  min_le_right _ _

lemma one_le_capFactor {C s : ℝ} (hC : 1 ≤ C) (hs : 1 ≤ s) :
    1 ≤ capFactor C s :=
  le_min (le_min hs (by norm_num)) hC

/-- The `twoCoeff` absolute-sum bound transported from a scalar cap. -/
lemma cap_twoCoeff_bound {C s x y : ℝ} (hs : 1 ≤ s)
    (hx : 0 < x) (hy : 0 < y) (hcap : CapAt C) :
    |twoCoeff s x y| + |twoCoeff s y x| ≤ C := by
  have h := (pairValue_upper_bound_iff_twoCoeffValue_upper_bound C).1 hcap
    s x y hs hx hy
  simpa [twoCoeffValue] using h

/-- The absolute derivative along a two-coordinate log path is bounded by the
generic cap factor times the larger coordinate speed. -/
lemma cap_abs_pairLogPathDeriv_le {C s : ℝ} (hs : 1 ≤ s) (hcap : CapAt C)
    (x y u v l : ℝ) :
    |pairLogPathDeriv s x y u v l| ≤ capFactor C s * max |u| |v| := by
  unfold pairLogPathDeriv
  set A := twoCoeff s (Real.exp (x + l * u)) (Real.exp (y + l * v)) with hA
  set B := twoCoeff s (Real.exp (y + l * v)) (Real.exp (x + l * u)) with hB
  have hcoeff : |A| + |B| ≤ capFactor C s := by
    rw [hA, hB, capFactor]
    exact le_min
      (m10_twoCoeff_bound_min hs (Real.exp_pos _) (Real.exp_pos _))
      (cap_twoCoeff_bound hs (Real.exp_pos _) (Real.exp_pos _) hcap)
  have hM : 0 ≤ max |u| |v| := (abs_nonneg u).trans (le_max_left _ _)
  calc
    |u * A + v * B| ≤ |u * A| + |v * B| := abs_add_le _ _
    _ = |u| * |A| + |v| * |B| := by rw [abs_mul, abs_mul]
    _ ≤ max |u| |v| * |A| + max |u| |v| * |B| :=
      add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    _ = max |u| |v| * (|A| + |B|) := by ring
    _ ≤ max |u| |v| * capFactor C s :=
      mul_le_mul_of_nonneg_left hcoeff hM
    _ = capFactor C s * max |u| |v| := mul_comm _ _

/-- Finite two-action log perturbation bound with the generic cap factor. -/
lemma cap_abs_pairLogTilted_sub_le {C s : ℝ} (hs : 1 ≤ s) (hcap : CapAt C)
    (x y u v : ℝ) :
    |pairLogTilted s (x + u) (y + v) - pairLogTilted s x y| ≤
      capFactor C s * max |u| |v| := by
  let f : ℝ → ℝ := pairLogPath s x y u v
  let f' : ℝ → ℝ := pairLogPathDeriv s x y u v
  have hd (l : ℝ) : HasDerivAt f (f' l) l := by
    dsimp [f, f']
    rw [← m10_pairLogPathDerivRaw_eq]
    exact hasDerivAt_pairLogPath_raw s x y u v l
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := f) (f' := f') (C := capFactor C s * max |u| |v|)
    (fun l _ => (hd l).hasDerivWithinAt) (fun l _ => by
      dsimp [f']
      exact cap_abs_pairLogPathDeriv_le hs hcap x y u v l)
  simpa [f, pairLogPath, Real.norm_eq_abs] using h

/-- Finite one-step error bound for two actions with the generic cap factor. -/
lemma cap_pairTilted_upto {C s e x y x' y' : ℝ} (hs : 1 ≤ s) (hcap : CapAt C)
    (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
    (hxx' : Upto e x x') (hyy' : Upto e y y') :
    Upto (capFactor C s * e) (pairTilted s x y) (pairTilted s x' y') := by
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
  have hlip := cap_abs_pairLogTilted_sub_le hs hcap (Real.log x) (Real.log y)
    (Real.log x' - Real.log x) (Real.log y' - Real.log y)
  have haddx : Real.log x + (Real.log x' - Real.log x) = Real.log x' := by ring
  have haddy : Real.log y + (Real.log y' - Real.log y) = Real.log y' := by ring
  rw [haddx, haddy, pairLogTilted_log hx' hy', pairLogTilted_log hx hy] at hlip
  have hCfac : 0 ≤ capFactor C s :=
    (one_le_capFactor (one_le_of_capAt hcap) hs).trans' zero_le_one
  have hnat : |Real.log (pairTilted s x' y') - Real.log (pairTilted s x y)| ≤
      capFactor C s * (Real.log 2 * e) :=
    hlip.trans (mul_le_mul_of_nonneg_left hmax hCfac)
  rw [upto_iff (m10_pairTilted_pos hx hy) (m10_pairTilted_pos hx' hy')]
  rw [Real.logb, Real.logb, ← sub_div, abs_div, abs_of_pos hlog2,
    abs_sub_comm (Real.log (pairTilted s x y)) (Real.log (pairTilted s x' y'))]
  apply (div_le_iff₀ hlog2).2
  calc
    |Real.log (pairTilted s x' y') - Real.log (pairTilted s x y)| ≤
        capFactor C s * (Real.log 2 * e) := hnat
    _ = capFactor C s * e * Real.log 2 := by ring

/-- The generic scalar estimate on every nonempty menu with at most two actions. -/
lemma cap_tiltedMean_upto_of_card_le_two {A : Type} [DecidableEq A] {t : Finset A}
    (ht : t.Nonempty) (hcard : t.card ≤ 2) {C s e : ℝ} {q q' : A → ℝ}
    (hs : 1 ≤ s) (hcap : CapAt C) (he : 0 ≤ e)
    (hq : ∀ a ∈ t, 0 < q a) (hq' : ∀ a ∈ t, 0 < q' a)
    (h : ∀ a ∈ t, Upto e (q a) (q' a)) :
    Upto (capFactor C s * e) (tiltedMean t s q) (tiltedMean t s q') := by
  have hpos : 0 < t.card := Finset.card_pos.mpr ht
  have hc : t.card = 1 ∨ t.card = 2 := by omega
  rcases hc with hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
    have ha : a ∈ ({a} : Finset A) := by simp
    rw [m10_tiltedMean_singleton (hq a ha), m10_tiltedMean_singleton (hq' a ha)]
    apply (h a ha).mono (hq a ha).le (hq' a ha).le
    simpa using mul_le_mul_of_nonneg_right
      (one_le_capFactor (one_le_of_capAt hcap) hs) he
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
    have ha : a ∈ ({a, b} : Finset A) := by simp
    have hb : b ∈ ({a, b} : Finset A) := by simp
    rw [m10_tiltedMean_pair hab, m10_tiltedMean_pair hab]
    exact cap_pairTilted_upto hs hcap (hq a ha) (hq b hb) (hq' a ha) (hq' b hb)
      (h a ha) (h b hb)

/-- The generic scalar estimate packaged as a `MenuMeanBound`. -/
lemma cap_menuMeanBound (Ar : Type) {C s : ℝ} (hs : 1 ≤ s) (hcap : CapAt C) :
    MenuMeanBound Ar 2 s (capFactor C s) := by
  classical
  intro t ht hcard b q q' hq hq' h
  have hb : 0 ≤ b := by
    obtain ⟨a, ha⟩ := ht
    exact (abs_nonneg _).trans ((upto_iff (hq a ha) (hq' a ha)).1 (h a ha))
  exact cap_tiltedMean_upto_of_card_le_two ht hcard hs hcap hb hq hq' h

/-- The canonical pace associated with a generic cap `C`. -/
noncomputable def capPace (C : ℝ) (m : MetricPar) : ℝ :=
  meanPace m.β (capFactor C (m.β / m.η))

/-- Certified two-action upper bounds from a generic scalar cap. -/
theorem cap_evenBoundsAtMost_two {C : ℝ} {m : MetricPar} {ε₀ : ℝ}
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 ≤ m.β) (h0 : 0 ≤ ε₀)
    (hs : 1 ≤ m.β / m.η) (hcap : CapAt C) :
    EvenBoundsAtMost m 2 ε₀ (fun n => capPace C m ^ n * ε₀)
      (pacedPower m.β (capPace C m) ε₀) := by
  unfold capPace
  exact evenBoundsAtMost_meanPace hξ hη hβ h0
    (one_le_capFactor (one_le_of_capAt hcap) hs)
    (fun Ar => cap_menuMeanBound Ar hs hcap)

/-- Exact least two-action bounds whenever the generic cap factor is dominated
by power feedback. -/
theorem cap_leastInf_two_eq_selfPace_of_capFactor_le
    {C : ℝ} {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    (hs : 1 ≤ m.β / m.η) (hcap : CapAt C)
    (hfactor : capFactor C (m.β / m.η) ≤ 1 + 2 * m.β) :
    LeastInfimum.leastLevelBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) ∧
      LeastInfimum.leastPowerBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) := by
  exact PaceCollapse.leastInf_two_eq_selfPace_of_meanFactor_le
    hζ hξ hη hβ hp₀ hω h0 (one_le_capFactor (one_le_of_capAt hcap) hs)
    (fun Ar => cap_menuMeanBound Ar hs hcap) hfactor

/-- A tilt ratio below the power-feedback pace is sufficient for collapse. -/
lemma capFactor_le_selfPace_of_ratio_le {C β η : ℝ}
    (h : β / η ≤ 1 + 2 * β) :
    capFactor C (β / η) ≤ 1 + 2 * β :=
  (capFactor_le_min C _).trans ((min_le_left _ _).trans h)

/-- Exact collapse from any generic scalar cap when the tilt ratio is at most
the power-feedback pace, with no high-regime hypothesis. -/
theorem cap_leastInf_two_eq_selfPace_of_ratio_le
    {C : ℝ} {m : MetricPar} {ε₀ : ℝ}
    (hcap : CapAt C)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    (hs : 1 ≤ m.β / m.η)
    (hratio : m.β / m.η ≤ 1 + 2 * m.β) :
    LeastInfimum.leastLevelBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) ∧
      LeastInfimum.leastPowerBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) := by
  exact cap_leastInf_two_eq_selfPace_of_capFactor_le
    hζ hξ hη hβ hp₀ hω h0 hs hcap (capFactor_le_selfPace_of_ratio_le hratio)

/-- A value cap `C` gives exact collapse independently of the tilt whenever
`β ≥ (C - 1) / 2`. -/
lemma capFactor_le_selfPace_of_threshold_le {C β η : ℝ}
    (hβ : (C - 1) / 2 ≤ β) :
    capFactor C (β / η) ≤ 1 + 2 * β := by
  apply (capFactor_le_cap C _).trans
  linarith

/-- **Generic cap-to-collapse theorem.**  In the high regime, any scalar cap
`C` yields exact least two-action bounds `(1 + 2β)^n ε₀` once
`β ≥ (C - 1) / 2`. -/
theorem cap_leastInf_two_eq_selfPace_of_high_of_threshold_le
    {C : ℝ} {m : MetricPar} {ε₀ : ℝ}
    (hcap : CapAt C)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hregime : m.η * (1 + m.β) ≤ m.β) (h0 : 0 ≤ ε₀)
    (hβlarge : (C - 1) / 2 ≤ m.β) :
    LeastInfimum.leastLevelBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) ∧
      LeastInfimum.leastPowerBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) := by
  exact cap_leastInf_two_eq_selfPace_of_capFactor_le
    hζ hξ hη hβ hp₀ hω h0 (m10_one_lt_ratio_of_high hη hβ hregime).le hcap
    (capFactor_le_selfPace_of_threshold_le hβlarge)

/-- The horizon-two specialization of the generic threshold collapse. -/
theorem cap_leastLevelBound_two_eq_sq_of_high_of_threshold_le
    {C : ℝ} {m : MetricPar} {ε₀ : ℝ}
    (hcap : CapAt C)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hregime : m.η * (1 + m.β) ≤ m.β) (h0 : 0 ≤ ε₀)
    (hβlarge : (C - 1) / 2 ≤ m.β) :
    LeastInfimum.leastLevelBound m 2 ε₀ 2 = (1 + 2 * m.β) ^ 2 * ε₀ ∧
      LeastInfimum.leastPowerBound m 2 ε₀ 2 = (1 + 2 * m.β) ^ 2 * ε₀ := by
  have h := cap_leastInf_two_eq_selfPace_of_high_of_threshold_le
    hcap hζ hξ hη hβ hp₀ hω hregime h0 hβlarge
  exact ⟨by simpa using congrFun h.1 2, by simpa using congrFun h.2 2⟩

/-- The value cap `6 / 5` and the one-sided `pairU` cap `11 / 10` are
equivalent. -/
lemma capSixFifths_iff_capUelevenTenths :
    CapAt (6 / 5) ↔ CapUAt (11 / 10) := by
  have h := capAt_iff_capUAt (C := (6 / 5 : ℝ)) (by norm_num)
  norm_num at h
  exact h

/-- A cap `C ≤ 6 / 5` upgrades to the cap `6 / 5`. -/
lemma capSixFifths_of_capAt_le {C : ℝ} (hC : C ≤ 6 / 5) (hcap : CapAt C) :
    CapAt (6 / 5) :=
  capAt_mono hC hcap

/-- **Any cap `C ≤ 6 / 5` gives collapse at `β ≥ 1 / 10`** in the high regime. -/
theorem cap_leastInf_two_eq_selfPace_of_high_of_capAt_le_six_fifths
    {C : ℝ} {m : MetricPar} {ε₀ : ℝ}
    (hC : C ≤ 6 / 5) (hcap : CapAt C)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hregime : m.η * (1 + m.β) ≤ m.β) (h0 : 0 ≤ ε₀)
    (hβlarge : (1 / 10 : ℝ) ≤ m.β) :
    LeastInfimum.leastLevelBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) ∧
      LeastInfimum.leastPowerBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) := by
  have hcap65 : CapAt (6 / 5) := capSixFifths_of_capAt_le hC hcap
  have hβC : (6 / 5 - 1) / 2 ≤ m.β := by linarith
  exact cap_leastInf_two_eq_selfPace_of_high_of_threshold_le
    hcap65 hζ hξ hη hβ hp₀ hω hregime h0 hβC

/-- The same collapse stated directly from the one-sided bound
`pairU t w ≤ 11 / 10`. -/
theorem capU_leastInf_two_eq_selfPace_of_high
    {m : MetricPar} {ε₀ : ℝ}
    (hcap : CapUAt (11 / 10))
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hregime : m.η * (1 + m.β) ≤ m.β) (h0 : 0 ≤ ε₀)
    (hβlarge : (1 / 10 : ℝ) ≤ m.β) :
    LeastInfimum.leastLevelBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) ∧
      LeastInfimum.leastPowerBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) := by
  have hcap65 : CapAt (6 / 5) := capSixFifths_iff_capUelevenTenths.2 hcap
  exact cap_leastInf_two_eq_selfPace_of_high_of_capAt_le_six_fifths
    (C := 6 / 5) le_rfl hcap65 hζ hξ hη hβ hp₀ hω hregime h0 hβlarge

/-- **Conditional exact horizon-two value `36 / 25 * ε₀` at `β = 1 / 10`,
`η = 1 / 100`** from any value cap `C ≤ 6 / 5`. -/
theorem cap_leastInf_two_two_eq_36_div_25_example_of_capAt_le
    {C : ℝ} {m : MetricPar} {ε₀ : ℝ}
    (hC : C ≤ 6 / 5) (hcap : CapAt C)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    (hβeq : m.β = 1 / 10) (hηeq : m.η = 1 / 100) :
    LeastInfimum.leastLevelBound m 2 ε₀ 2 = (36 / 25 : ℝ) * ε₀ ∧
      LeastInfimum.leastPowerBound m 2 ε₀ 2 = (36 / 25 : ℝ) * ε₀ := by
  have hregime : m.η * (1 + m.β) ≤ m.β := by rw [hβeq, hηeq]; norm_num
  have hβlarge : (1 / 10 : ℝ) ≤ m.β := by rw [hβeq]
  have h := cap_leastInf_two_eq_selfPace_of_high_of_capAt_le_six_fifths
    hC hcap hζ hξ hη hβ hp₀ hω hregime h0 hβlarge
  rw [hβeq] at h
  have hlevel : LeastInfimum.leastLevelBound m 2 ε₀ 2 = (36 / 25 : ℝ) * ε₀ := by
    have := congrFun h.1 2
    norm_num at this ⊢
    exact this
  have hpower : LeastInfimum.leastPowerBound m 2 ε₀ 2 = (36 / 25 : ℝ) * ε₀ := by
    have := congrFun h.2 2
    norm_num at this ⊢
    exact this
  exact ⟨hlevel, hpower⟩

/-- The same horizon-two value stated directly from `pairU t w ≤ 11 / 10`. -/
theorem capU_leastInf_two_two_eq_36_div_25_example
    {m : MetricPar} {ε₀ : ℝ}
    (hcap : CapUAt (11 / 10))
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    (hβeq : m.β = 1 / 10) (hηeq : m.η = 1 / 100) :
    LeastInfimum.leastLevelBound m 2 ε₀ 2 = (36 / 25 : ℝ) * ε₀ ∧
      LeastInfimum.leastPowerBound m 2 ε₀ 2 = (36 / 25 : ℝ) * ε₀ := by
  have hcap65 : CapAt (6 / 5) := capSixFifths_iff_capUelevenTenths.2 hcap
  exact cap_leastInf_two_two_eq_36_div_25_example_of_capAt_le
    (C := 6 / 5) le_rfl hcap65 hζ hξ hη hβ hp₀ hω h0 hβeq hηeq

end SafeAgents.Rough.GenericCapTransfer
