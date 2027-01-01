import Trial.Rules.RoughExactCollapse

/-!
# Transfer of an arbitrary two-action scalar cap through the paced iteration

`ScalarCap C` is the explicit hypothesis that `pairValue` is bounded by `C`.
The factor `capFactor C` and all collapse theorems below are parametrized by
`C`; no scalar bound is assumed as an axiom.  In particular, a proof of
`ScalarCap (6 / 5)` gives exact collapse at `β ≥ 1 / 10` and the horizon-two
value `36 / 25 * ε₀` at `β = 1 / 10`, `η = 1 / 100`.
-/

namespace SafeAgents.Rough.GenericCollapse

open Hierarchy Constrained OpenHier Finset
open scoped Real
open Set
open SafeAgents.Rough.CoordinateBridge

/-- The global scalar upper bound with constant `C`, kept as an explicit
hypothesis until the quotient optimization is proved. -/
def ScalarCap (C : ℝ) : Prop :=
  ∀ t w : ℝ, 0 < t → 0 < w → w ≤ 1 → pairValue t w ≤ C

/-- The boundary `w = 1` shows that every scalar cap is at least one. -/
lemma one_le_of_scalarCap {C : ℝ} (hcap : ScalarCap C) : 1 ≤ C := by
  have h := hcap 1 1 zero_lt_one zero_lt_one le_rfl
  simpa only [pairValue_one] using h

/-- A proved stronger cap can be weakened to any larger constant. -/
lemma ScalarCap.mono {C D : ℝ} (hcap : ScalarCap C) (hCD : C ≤ D) :
    ScalarCap D := by
  intro t w ht hw hw1
  exact (hcap t w ht hw hw1).trans hCD

/-- The better of the tilt-dependent estimate and the scalar cap `C`. -/
noncomputable def capFactor (C s : ℝ) : ℝ :=
  min (min s 2) C

/-- The canonical pace associated with `capFactor C`. -/
noncomputable def capPace (C : ℝ) (m : MetricPar) : ℝ :=
  meanPace m.β (capFactor C (m.β / m.η))

lemma one_le_capFactor {C s : ℝ} (hs : 1 ≤ s) (hcap : ScalarCap C) :
    1 ≤ capFactor C s := by
  exact le_min (le_min hs (by norm_num)) (one_le_of_scalarCap hcap)

lemma capFactor_le_min (C s : ℝ) : capFactor C s ≤ min s 2 :=
  min_le_left _ _

/-- The scalar cap in the ordered/swapped `twoCoeff` coordinates. -/
lemma cap_twoCoeff_bound {C s x y : ℝ} (hs : 1 ≤ s)
    (hx : 0 < x) (hy : 0 < y) (hcap : ScalarCap C) :
    |twoCoeff s x y| + |twoCoeff s y x| ≤ C := by
  have h := (pairValue_upper_bound_iff_twoCoeffValue_upper_bound C).1
    hcap s x y hs hx hy
  simpa [twoCoeffValue] using h

/-- The absolute derivative along a two-coordinate log path has the
`capFactor C` Lipschitz constant. -/
lemma cap_abs_pairLogPathDeriv_le {C s : ℝ} (hs : 1 ≤ s) (hcap : ScalarCap C)
    (x y u v l : ℝ) :
    |pairLogPathDeriv s x y u v l| ≤ capFactor C s * max |u| |v| := by
  unfold pairLogPathDeriv
  set A := twoCoeff s (Real.exp (x + l * u)) (Real.exp (y + l * v)) with hA
  set B := twoCoeff s (Real.exp (y + l * v)) (Real.exp (x + l * u)) with hB
  have hcoeff : |A| + |B| ≤ capFactor C s := by
    rw [hA, hB, capFactor]
    exact le_min (m10_twoCoeff_bound_min hs (Real.exp_pos _) (Real.exp_pos _))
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

/-- Finite two-action log perturbation bound with the `capFactor C` factor. -/
lemma cap_abs_pairLogTilted_sub_le {C s : ℝ} (hs : 1 ≤ s) (hcap : ScalarCap C)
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

/-- Finite one-step error bound for two actions with the `capFactor C` factor. -/
lemma cap_pairTilted_upto {C s e x y x' y' : ℝ} (hs : 1 ≤ s)
    (hcap : ScalarCap C) (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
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
  have hC : 0 ≤ capFactor C s := (one_le_capFactor hs hcap).trans' zero_le_one
  have hnat : |Real.log (pairTilted s x' y') - Real.log (pairTilted s x y)| ≤
      capFactor C s * (Real.log 2 * e) :=
    hlip.trans (mul_le_mul_of_nonneg_left hmax hC)
  rw [upto_iff (m10_pairTilted_pos hx hy) (m10_pairTilted_pos hx' hy')]
  rw [Real.logb, Real.logb, ← sub_div, abs_div, abs_of_pos hlog2,
    abs_sub_comm (Real.log (pairTilted s x y)) (Real.log (pairTilted s x' y'))]
  apply (div_le_iff₀ hlog2).2
  calc
    |Real.log (pairTilted s x' y') - Real.log (pairTilted s x y)| ≤
        capFactor C s * (Real.log 2 * e) := hnat
    _ = capFactor C s * e * Real.log 2 := by ring

/-- The scalar estimate on every nonempty menu with at most two actions. -/
lemma cap_tiltedMean_upto_of_card_le_two {A : Type} [DecidableEq A] {t : Finset A}
    (ht : t.Nonempty) (hcard : t.card ≤ 2) {C s e : ℝ} {q q' : A → ℝ}
    (hs : 1 ≤ s) (hcap : ScalarCap C) (he : 0 ≤ e)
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
    simpa using mul_le_mul_of_nonneg_right (one_le_capFactor hs hcap) he
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
    have ha : a ∈ ({a, b} : Finset A) := by simp
    have hb : b ∈ ({a, b} : Finset A) := by simp
    rw [m10_tiltedMean_pair hab, m10_tiltedMean_pair hab]
    exact cap_pairTilted_upto hs hcap (hq a ha) (hq b hb) (hq' a ha) (hq' b hb)
      (h a ha) (h b hb)

/-- The scalar estimate packaged as a `MenuMeanBound`. -/
lemma cap_menuMeanBound (Ar : Type) {C s : ℝ} (hs : 1 ≤ s) (hcap : ScalarCap C) :
    MenuMeanBound Ar 2 s (capFactor C s) := by
  classical
  intro t ht hcard b q q' hq hq' h
  have hb : 0 ≤ b := by
    obtain ⟨a, ha⟩ := ht
    exact (abs_nonneg _).trans ((upto_iff (hq a ha) (hq' a ha)).1 (h a ha))
  exact cap_tiltedMean_upto_of_card_le_two ht hcard hs hcap hb hq hq' h

/-- Certified two-action upper bounds from an arbitrary scalar cap. -/
theorem cap_evenBoundsAtMost_two {C : ℝ} {m : MetricPar} {ε₀ : ℝ}
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 ≤ m.β) (h0 : 0 ≤ ε₀)
    (hs : 1 ≤ m.β / m.η) (hcap : ScalarCap C) :
    EvenBoundsAtMost m 2 ε₀ (fun n => capPace C m ^ n * ε₀)
      (pacedPower m.β (capPace C m) ε₀) := by
  unfold capPace
  exact evenBoundsAtMost_meanPace hξ hη hβ h0 (one_le_capFactor hs hcap)
    (fun Ar => cap_menuMeanBound Ar hs hcap)

/-- Exact least two-action bounds whenever the capped factor is dominated by
power feedback. -/
theorem leastInf_two_eq_selfPace_of_capFactor_le
    {C : ℝ} {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    (hs : 1 ≤ m.β / m.η) (hcap : ScalarCap C)
    (hfactor : capFactor C (m.β / m.η) ≤ 1 + 2 * m.β) :
    LeastInfimum.leastLevelBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) ∧
      LeastInfimum.leastPowerBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) := by
  exact PaceCollapse.leastInf_two_eq_selfPace_of_meanFactor_le
    hζ hξ hη hβ hp₀ hω h0 (one_le_capFactor hs hcap)
    (fun Ar => cap_menuMeanBound Ar hs hcap) hfactor

/-- A tilt ratio below the power-feedback pace is sufficient for collapse. -/
lemma capFactor_le_selfPace_of_ratio_le {C β η : ℝ}
    (h : β / η ≤ 1 + 2 * β) :
    capFactor C (β / η) ≤ 1 + 2 * β := by
  exact (capFactor_le_min _ _).trans ((min_le_left _ _).trans h)

/-- The ratio-independent threshold associated with a cap `C` is
`β ≥ (C - 1) / 2`. -/
lemma capFactor_le_selfPace_of_threshold_le {C β η : ℝ}
    (hβ : (C - 1) / 2 ≤ β) :
    capFactor C (β / η) ≤ 1 + 2 * β := by
  have hC : C ≤ 1 + 2 * β := by linarith
  exact (min_le_right _ _).trans hC

/-- Exact collapse at the generic cap threshold, assuming the tilt ratio is at
least one. -/
theorem leastInf_two_eq_selfPace_of_threshold_le
    {C : ℝ} {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    (hs : 1 ≤ m.β / m.η) (hβlarge : (C - 1) / 2 ≤ m.β) (hcap : ScalarCap C) :
    LeastInfimum.leastLevelBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) ∧
      LeastInfimum.leastPowerBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) := by
  exact leastInf_two_eq_selfPace_of_capFactor_le
    hζ hξ hη hβ hp₀ hω h0 hs hcap
    (capFactor_le_selfPace_of_threshold_le hβlarge)

/-- In particular, any cap `C ≤ 6 / 5` gives exact collapse for every
`β ≥ 1 / 10` with tilt ratio at least one. -/
theorem leastInf_two_eq_selfPace_of_one_div_ten_le_of_cap_le_six_fifths
    {C : ℝ} {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    (hs : 1 ≤ m.β / m.η) (hβlarge : (1 / 10 : ℝ) ≤ m.β)
    (hC : C ≤ 6 / 5) (hcap : ScalarCap C) :
    LeastInfimum.leastLevelBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) ∧
      LeastInfimum.leastPowerBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) := by
  apply leastInf_two_eq_selfPace_of_threshold_le
    hζ hξ hη hβ hp₀ hω h0 hs _ hcap
  linarith

/-- The generic cap threshold in the high-softness regime. -/
theorem leastInf_two_eq_selfPace_of_high_of_threshold_le
    {C : ℝ} {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hregime : m.η * (1 + m.β) ≤ m.β) (h0 : 0 ≤ ε₀)
    (hβlarge : (C - 1) / 2 ≤ m.β) (hcap : ScalarCap C) :
    LeastInfimum.leastLevelBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) ∧
      LeastInfimum.leastPowerBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) := by
  exact leastInf_two_eq_selfPace_of_threshold_le
    hζ hξ hη hβ hp₀ hω h0 (m10_one_lt_ratio_of_high hη hβ hregime).le hβlarge hcap

/-- The exact horizon-two level and power values at the generic threshold. -/
theorem leastInf_two_two_of_threshold_le
    {C : ℝ} {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    (hs : 1 ≤ m.β / m.η) (hβlarge : (C - 1) / 2 ≤ m.β) (hcap : ScalarCap C) :
    LeastInfimum.leastLevelBound m 2 ε₀ 2 = (1 + 2 * m.β) ^ 2 * ε₀ ∧
      LeastInfimum.leastPowerBound m 2 ε₀ 2 = (1 + 2 * m.β) ^ 2 * ε₀ := by
  have h := leastInf_two_eq_selfPace_of_threshold_le
    hζ hξ hη hβ hp₀ hω h0 hs hβlarge hcap
  exact ⟨by simpa using congrFun h.1 2, by simpa using congrFun h.2 2⟩

/-- The `6 / 5` scalar cap, as an abbreviation for use by a separate proof. -/
abbrev SixFifthsCap : Prop := ScalarCap (6 / 5)

/-- The concrete parameter choice meets the ratio and `6 / 5`-threshold
conditions. -/
lemma one_div_ten_example_regime {m : MetricPar}
    (hβ : m.β = 1 / 10) (hη : m.η = 1 / 100) :
    1 ≤ m.β / m.η ∧ (((6 / 5 : ℝ) - 1) / 2 ≤ m.β) := by
  rw [hβ, hη]
  norm_num

/-- **Conditional exact horizon-two value at `β = 1/10`, `η = 1/100`.**  The
only remaining hypothesis is the global scalar cap `pairValue ≤ 6 / 5`. -/
theorem leastInf_two_two_eq_36_div_25_example_of_sixFifthsCap
    {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    (hβeq : m.β = 1 / 10) (hηeq : m.η = 1 / 100) (hcap : SixFifthsCap) :
    LeastInfimum.leastLevelBound m 2 ε₀ 2 = (36 / 25 : ℝ) * ε₀ ∧
      LeastInfimum.leastPowerBound m 2 ε₀ 2 = (36 / 25 : ℝ) * ε₀ := by
  obtain ⟨hs, hlarge⟩ := one_div_ten_example_regime hβeq hηeq
  have h := leastInf_two_two_of_threshold_le
    (C := (6 / 5 : ℝ)) hζ hξ hη hβ hp₀ hω h0 hs hlarge hcap
  rw [hβeq] at h
  norm_num at h ⊢
  exact h

/-- The same concrete exact value from any stronger cap `C ≤ 6 / 5`. -/
theorem leastInf_two_two_eq_36_div_25_example_of_cap_le_six_fifths
    {C : ℝ} {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    (hβeq : m.β = 1 / 10) (hηeq : m.η = 1 / 100)
    (hC : C ≤ 6 / 5) (hcap : ScalarCap C) :
    LeastInfimum.leastLevelBound m 2 ε₀ 2 = (36 / 25 : ℝ) * ε₀ ∧
      LeastInfimum.leastPowerBound m 2 ε₀ 2 = (36 / 25 : ℝ) * ε₀ := by
  exact leastInf_two_two_eq_36_div_25_example_of_sixFifthsCap
    hζ hξ hη hβ hp₀ hω h0 hβeq hηeq (hcap.mono hC)

end SafeAgents.Rough.GenericCollapse
