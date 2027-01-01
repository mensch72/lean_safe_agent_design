import Trial.Rules.RoughTwoActionTilted
import Trial.Rules.RoughPairTilted
import Trial.Rules.RoughActionBudget

/-!
# Two-action tilted means: a finite perturbation estimate

This module combines the coefficient estimate in `RoughTwoActionTilted` with the
`pairU` estimate in `RoughPairTilted`.  The resulting constant `min s 2` is an
upper bound, not a claim that the exact two-action extremum has been computed.
-/

namespace SafeAgents.Rough

open scoped Real
open Set

/-- A real power of an exponential, with the exponent moved inside `exp`. -/
lemma m10_exp_rpow (x r : ℝ) : (Real.exp x) ^ r = Real.exp (r * x) := by
  rw [Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp]
  congr 1
  ring

/-- `twoCoeff` is the existing `gradFst` coefficient with exponent shifted by one. -/
lemma m10_twoCoeff_eq_gradFst (s x y : ℝ) :
    twoCoeff s x y = gradFst (s - 1) x y := by
  unfold twoCoeff twoDenWeight twoNumWeight gradFst
  have h₁ : s - 1 + 1 = s := by ring
  have h₃ : -(s - 1) = 1 - s := by ring
  rw [h₁, h₃]

/-- The two logarithmic coefficients sum to one. -/
lemma m10_twoCoeff_add_swap {s x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    twoCoeff s x y + twoCoeff s y x = 1 := by
  unfold twoCoeff
  rw [twoDenWeight_swap hx hy, twoNumWeight_swap hx hy]
  ring

/-- For ordered positive counts, the `pairU` bound gives coefficient sum at most two. -/
lemma m10_twoCoeff_bound_two_ordered {s x y : ℝ} (hs : 1 < s)
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
    |twoCoeff s x y| + |twoCoeff s y x| ≤ 2 := by
  have hgrad : twoCoeff s x y = pairU (s - 1) (x / y) := by
    rw [m10_twoCoeff_eq_gradFst]
    exact gradFst_eq_pairU (s := s - 1) (by linarith) hx hy hxy
  have hsum := m10_twoCoeff_add_swap (s := s) hx hy
  have hsecond : twoCoeff s y x = 1 - pairU (s - 1) (x / y) := by
    rw [hgrad] at hsum
    linarith
  rw [hgrad, hsecond]
  exact abs_pairU_add_abs_one_sub_pairU_le_two (s := s - 1) (w := x / y)
    (by linarith) (div_pos hx hy) ((div_le_one hy).2 hxy)

/-- For two positive counts and `s > 1`, the absolute coefficient sum is at most two. -/
lemma m10_twoCoeff_bound_two {s x y : ℝ} (hs : 1 < s) (hx : 0 < x) (hy : 0 < y) :
    |twoCoeff s x y| + |twoCoeff s y x| ≤ 2 := by
  rcases le_total x y with hxy | hyx
  · exact m10_twoCoeff_bound_two_ordered hs hx hy hxy
  · rw [add_comm]
    exact m10_twoCoeff_bound_two_ordered hs hy hx hyx

/-- The two available coefficient estimates combine to the constant `min s 2`. -/
lemma m10_twoCoeff_bound_min {s x y : ℝ} (hs : 1 ≤ s) (hx : 0 < x) (hy : 0 < y) :
    |twoCoeff s x y| + |twoCoeff s y x| ≤ min s 2 := by
  refine le_min (twoCoeff_bound hs hx hy) ?_
  by_cases h : s = 1
  · subst s
    have hbound := twoCoeff_bound (s := (1 : ℝ)) le_rfl hx hy
    linarith
  · exact m10_twoCoeff_bound_two (lt_of_le_of_ne hs (Ne.symm h)) hx hy

/-- The raw quotient derivative of `pairLogPath` equals its two-coefficient form. -/
lemma m10_pairLogPathDerivRaw_eq (s x y u v l : ℝ) :
    pairLogPathDerivRaw s x y u v l = pairLogPathDeriv s x y u v l := by
  unfold pairLogPathDerivRaw pairLogPathDeriv twoCoeff twoDenWeight twoNumWeight
  dsimp only
  simp only [m10_exp_rpow]
  have hN : Real.exp ((1 - s) * (x + l * u)) + Real.exp ((1 - s) * (y + l * v)) ≠ 0 := by
    positivity
  have hD : Real.exp (-s * (x + l * u)) + Real.exp (-s * (y + l * v)) ≠ 0 := by
    positivity
  field_simp
  ring

/-- The absolute derivative along a two-coordinate log path is bounded by `min s 2`
times the larger coordinate speed. -/
lemma m10_abs_pairLogPathDeriv_le {s : ℝ} (hs : 1 ≤ s) (x y u v l : ℝ) :
    |pairLogPathDeriv s x y u v l| ≤ min s 2 * max |u| |v| := by
  unfold pairLogPathDeriv
  set A := twoCoeff s (Real.exp (x + l * u)) (Real.exp (y + l * v)) with hA
  set B := twoCoeff s (Real.exp (y + l * v)) (Real.exp (x + l * u)) with hB
  have hcoeff : |A| + |B| ≤ min s 2 := by
    rw [hA, hB]
    exact m10_twoCoeff_bound_min hs (Real.exp_pos _) (Real.exp_pos _)
  have hM : 0 ≤ max |u| |v| := (abs_nonneg u).trans (le_max_left _ _)
  calc
    |u * A + v * B| ≤ |u * A| + |v * B| := abs_add_le _ _
    _ = |u| * |A| + |v| * |B| := by rw [abs_mul, abs_mul]
    _ ≤ max |u| |v| * |A| + max |u| |v| * |B| :=
      add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    _ = max |u| |v| * (|A| + |B|) := by ring
    _ ≤ max |u| |v| * min s 2 := mul_le_mul_of_nonneg_left hcoeff hM
    _ = min s 2 * max |u| |v| := mul_comm _ _

/-- **Finite two-action log perturbation bound.**  The logarithmic tilted mean is
`min s 2`-Lipschitz in the maximum of the two log-coordinate changes. -/
lemma m10_abs_pairLogTilted_sub_le {s : ℝ} (hs : 1 ≤ s) (x y u v : ℝ) :
    |pairLogTilted s (x + u) (y + v) - pairLogTilted s x y| ≤
      min s 2 * max |u| |v| := by
  let f : ℝ → ℝ := pairLogPath s x y u v
  let f' : ℝ → ℝ := pairLogPathDeriv s x y u v
  have hd (l : ℝ) : HasDerivAt f (f' l) l := by
    dsimp [f, f']
    rw [← m10_pairLogPathDerivRaw_eq]
    exact hasDerivAt_pairLogPath_raw s x y u v l
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := f) (f' := f') (C := min s 2 * max |u| |v|)
    (fun l _ => (hd l).hasDerivWithinAt) (fun l _ => by
      dsimp [f']
      exact m10_abs_pairLogPathDeriv_le hs x y u v l)
  simpa [f, pairLogPath, Real.norm_eq_abs] using h

/-- The two-point tilted mean of positive counts is positive. -/
lemma m10_pairTilted_pos {s x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < pairTilted s x y := by
  unfold pairTilted
  exact div_pos
    (add_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _))
    (add_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _))

/-- **Finite one-step error bound for two actions.**  If both counts have error at
most `e` bits, their tilted mean has error at most `min s 2 * e` bits.  This is an
upper bound; the exact extremal constant is not asserted here. -/
lemma m10_pairTilted_upto {s e x y x' y' : ℝ} (hs : 1 ≤ s)
    (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
    (hxx' : Upto e x x') (hyy' : Upto e y y') :
    Upto (min s 2 * e) (pairTilted s x y) (pairTilted s x' y') := by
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
  have hlip := m10_abs_pairLogTilted_sub_le hs (Real.log x) (Real.log y)
    (Real.log x' - Real.log x) (Real.log y' - Real.log y)
  have haddx : Real.log x + (Real.log x' - Real.log x) = Real.log x' := by ring
  have haddy : Real.log y + (Real.log y' - Real.log y) = Real.log y' := by ring
  rw [haddx, haddy, pairLogTilted_log hx' hy', pairLogTilted_log hx hy] at hlip
  have hmin : 0 ≤ min s 2 := le_min (zero_le_one.trans hs) (by norm_num)
  have hnat : |Real.log (pairTilted s x' y') - Real.log (pairTilted s x y)| ≤
      min s 2 * (Real.log 2 * e) :=
    hlip.trans (mul_le_mul_of_nonneg_left hmax hmin)
  rw [upto_iff (m10_pairTilted_pos hx hy) (m10_pairTilted_pos hx' hy')]
  rw [Real.logb, Real.logb, ← sub_div, abs_div, abs_of_pos hlog2,
    abs_sub_comm (Real.log (pairTilted s x y)) (Real.log (pairTilted s x' y'))]
  apply (div_le_iff₀ hlog2).2
  calc
    |Real.log (pairTilted s x' y') - Real.log (pairTilted s x y)| ≤
        min s 2 * (Real.log 2 * e) := hnat
    _ = min s 2 * e * Real.log 2 := by ring

/-- On a singleton menu the tilted mean is just the unique count. -/
lemma m10_tiltedMean_singleton {A : Type} [DecidableEq A] {a : A} {s : ℝ} {q : A → ℝ}
    (hq : 0 < q a) : tiltedMean {a} s q = q a := by
  rw [tiltedMean, Finset.sum_singleton, Finset.sum_singleton]
  have h : q a ^ (1 - s) = q a * q a ^ (-s) := by
    rw [show 1 - s = 1 + (-s) by ring, Real.rpow_add hq, Real.rpow_one]
  rw [h]
  field_simp

/-- On a two-element menu the tilted mean is `pairTilted`. -/
lemma m10_tiltedMean_pair {A : Type} [DecidableEq A] {a b : A} (hab : a ≠ b)
    (s : ℝ) (q : A → ℝ) : tiltedMean {a, b} s q = pairTilted s (q a) (q b) := by
  rw [tiltedMean, pairTilted, Finset.sum_pair hab, Finset.sum_pair hab]

/-- **Two-action menu estimate.**  Every nonempty menu with at most two elements
satisfies the finite `min s 2 * e` bit-error bound. -/
lemma m10_tiltedMean_upto_of_card_le_two {A : Type} [DecidableEq A] {t : Finset A}
    (ht : t.Nonempty) (hcard : t.card ≤ 2) {s e : ℝ} {q q' : A → ℝ}
    (hs : 1 ≤ s) (he : 0 ≤ e) (hq : ∀ a ∈ t, 0 < q a) (hq' : ∀ a ∈ t, 0 < q' a)
    (h : ∀ a ∈ t, Upto e (q a) (q' a)) :
    Upto (min s 2 * e) (tiltedMean t s q) (tiltedMean t s q') := by
  have hpos : 0 < t.card := Finset.card_pos.mpr ht
  have hc : t.card = 1 ∨ t.card = 2 := by omega
  rcases hc with hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
    have ha : a ∈ ({a} : Finset A) := by simp
    rw [m10_tiltedMean_singleton (hq a ha), m10_tiltedMean_singleton (hq' a ha)]
    apply (h a ha).mono (hq a ha).le (hq' a ha).le
    have hfactor : 1 ≤ min s 2 := le_min hs (by norm_num)
    simpa using mul_le_mul_of_nonneg_right hfactor he
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
    have ha : a ∈ ({a, b} : Finset A) := by simp
    have hb : b ∈ ({a, b} : Finset A) := by simp
    rw [m10_tiltedMean_pair hab, m10_tiltedMean_pair hab]
    exact m10_pairTilted_upto hs (hq a ha) (hq b hb) (hq' a ha) (hq' b hb)
      (h a ha) (h b hb)

/-- The explicit two-action tilted-mean factor proved in this file. -/
noncomputable def m10Factor (m : MetricPar) : ℝ := min (m.β / m.η) 2

/-- The pace obtained by combining the two-action tilted-mean factor with the
unavoidable power-feedback factor `1 + 2β`. -/
noncomputable def m10Pace (m : MetricPar) : ℝ := max (1 + 2 * m.β) (m10Factor m)

/-- In the strict high-β regime, the tilted exponent exceeds one. -/
lemma m10_one_lt_ratio_of_high {m : MetricPar} (hη : 0 < m.η) (hβ : 0 < m.β)
    (h : m.η * (1 + m.β) ≤ m.β) : 1 < m.β / m.η := by
  have hprod : 0 < m.η * m.β := mul_pos hη hβ
  have hlt : m.η < m.β := by nlinarith
  exact (lt_div_iff₀ hη).2 (by simpa using hlt)

/-- On the high-β side, the old tilted factor dominates the power-feedback factor. -/
lemma m10_powerFeedback_le_generic {m : MetricPar} (hη : 0 < m.η)
    (h : m.η * (1 + m.β) ≤ m.β) : 1 + 2 * m.β ≤ 2 * m.β / m.η - 1 := by
  rw [le_sub_iff_add_le, le_div_iff₀ hη]
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (2 : ℝ) by norm_num)]

/-- On the strict high-β side, the old tilted factor strictly dominates power feedback. -/
lemma m10_powerFeedback_lt_generic {m : MetricPar} (hη : 0 < m.η)
    (h : m.η * (1 + m.β) < m.β) : 1 + 2 * m.β < 2 * m.β / m.η - 1 := by
  rw [lt_sub_iff_add_lt, lt_div_iff₀ hη]
  nlinarith [mul_lt_mul_of_pos_left h (show 0 < (2 : ℝ) by norm_num)]

/-- The new scalar factor is strictly below the generic `2s - 1` factor when `s > 1`. -/
lemma m10Factor_lt_generic {m : MetricPar} (hs : 1 < m.β / m.η) :
    m10Factor m < 2 * m.β / m.η - 1 := by
  have h' : 2 * m.β / m.η = 2 * (m.β / m.η) := by ring
  rcases le_total (m.β / m.η) 2 with h | h
  · rw [m10Factor, min_eq_left h, h']
    linarith
  · rw [m10Factor, min_eq_right h, h']
    linarith

/-- **Strict high-β improvement.**  The explicit two-action pace is strictly smaller
than the unrestricted equal-length pace. -/
lemma m10Pace_lt_evenPace {m : MetricPar} (hη : 0 < m.η) (hβ : 0 < m.β)
    (h : m.η * (1 + m.β) < m.β) : m10Pace m < evenPace m := by
  have hs : 1 < m.β / m.η := m10_one_lt_ratio_of_high hη hβ h.le
  have hpow : 1 + 2 * m.β < 2 * m.β / m.η - 1 := m10_powerFeedback_lt_generic hη h
  rw [evenPace, max_eq_right hpow.le]
  exact max_lt hpow (m10Factor_lt_generic hs)

/-- On the non-strict high-β side, the explicit two-action pace is no larger than
the unrestricted equal-length pace. -/
lemma m10Pace_le_evenPace {m : MetricPar} (hη : 0 < m.η) (hβ : 0 < m.β)
    (h : m.η * (1 + m.β) ≤ m.β) : m10Pace m ≤ evenPace m := by
  have hs : 1 < m.β / m.η := m10_one_lt_ratio_of_high hη hβ h
  have hpow : 1 + 2 * m.β ≤ 2 * m.β / m.η - 1 := m10_powerFeedback_le_generic hη h
  rw [evenPace, max_eq_right hpow]
  exact max_le hpow (m10Factor_lt_generic hs).le

/-- **A regime-independent lower bound for every budget with at least two actions.**
Any valid `EvenBoundsAtMost` bounds must dominate `(1 + 2β)^n ε₀` for both level
and power.  The witness is the existing two-action `error_grows` family. -/
theorem m10_evenBoundsAtMost_lower_bound {m : MetricPar} {K : ℕ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hK : 2 ≤ K) {ε₀ : ℝ} (h0 : 0 ≤ ε₀)
    {E F : ℕ → ℝ} (hE : EvenBoundsAtMost m K ε₀ E F) (n : ℕ) :
    (1 + 2 * m.β) ^ n * ε₀ ≤ E n ∧ (1 + 2 * m.β) ^ n * ε₀ ≤ F n := by
  have hcard : Fintype.card Bool ≤ K := by simpa using hK
  have hBool : EvenBounds Bool m ε₀ E F :=
    (evenBoundsMenu_iff_evenBounds_of_card_le (Ar := Bool) hcard).1 (hE Bool)
  have key : ∀ B, B < (1 + 2 * m.β) ^ n * ε₀ → B < E n ∧ B < F n := fun B hB => by
    obtain ⟨N, N', k1, k2, k3, k4, k5, k6, k7, k0, p, p', k8, k9, s, k10, k11, k12⟩ :=
      error_grows hζ hξ hη hβ hp₀ hω h0 n hB
    have h1 := hBool N N' k1 (fun i x _ => ⟨1, fun a _ => k0 i x a⟩) k2 k3 k4 k5 k6 k7
      p p' k8 k9 s
    rw [k10, abs_sub_comm, abs_sub_comm (N.P p s)] at h1
    exact ⟨(k12.trans_le (le_abs_self _)).trans_le h1.1,
      (k11.trans_le (le_abs_self _)).trans_le h1.2⟩
  exact ⟨le_of_forall_lt fun B hB => (key B hB).1,
    le_of_forall_lt fun B hB => (key B hB).2⟩

end SafeAgents.Rough
