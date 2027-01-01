import Trial.Rules.RoughPacedEven
import Trial.Rules.RoughTwoActionScalar

/-!
# A dual-coefficient bound for two-action rough models

The two logarithmic coefficients of a two-point tilted mean sum to one.  Bounding
one coefficient therefore bounds the sum of their absolute values.  This file uses
Mathlib's sharp inequality `y * exp (-y) ≤ exp (-1)` to obtain a bound independent
of the tilt exponent, and transfers the resulting menu estimate through the existing
paced iteration.  These are certified upper bounds, not an exact least-bound theorem.
-/

namespace SafeAgents.Rough.DualScalar

open scoped Real
open Set

/-- The exponential constant below is strictly less than one half. -/
lemma dualScalar_exp_neg_one_lt_half : Real.exp (-1) < (1 / 2 : ℝ) := by
  rw [Real.exp_neg]
  have h : (Real.exp 1)⁻¹ < (2 : ℝ)⁻¹ :=
    (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2)).2 Real.exp_one_gt_two
  norm_num at h ⊢
  exact h

/-- A sharper upper bound for the first two-action softmax coefficient. -/
lemma dualScalar_pairU_upper {s w : ℝ} (hs : 0 < s) (hw : 0 < w) (hw1 : w ≤ 1) :
    pairU s w ≤ 1 + Real.exp (-1) := by
  have h₁ := pairU_sub_one_le hs hw hw1
  have hu : 0 ≤ s * (1 - w) := mul_nonneg hs.le (sub_nonneg.2 hw1)
  have h₂ : s * w ^ s * (1 - w) ≤ Real.exp (-1) := by
    calc
      s * w ^ s * (1 - w) = (s * (1 - w)) * w ^ s := by ring
      _ ≤ (s * (1 - w)) * Real.exp (-(s * (1 - w))) :=
        mul_le_mul_of_nonneg_left (rpow_le_exp_neg_mul_sub_one hs.le hw) hu
      _ ≤ Real.exp (-1) := Real.mul_exp_neg_le_exp_neg_one _
  linarith

/-- Since the two coefficients sum to one, the sharper one-sided bound also bounds
the sum of their absolute values. -/
lemma dualScalar_abs_pairU_add_abs_one_sub_pairU {s w : ℝ} (hs : 0 < s)
    (hw : 0 < w) (hw1 : w ≤ 1) :
    |pairU s w| + |1 - pairU s w| ≤ 1 + 2 * Real.exp (-1) := by
  have hlo := pairU_lower hs hw hw1
  have hhi := dualScalar_pairU_upper hs hw hw1
  have he := Real.exp_pos (-1)
  rw [abs_of_nonneg (by linarith : 0 ≤ pairU s w)]
  by_cases h : 1 ≤ pairU s w
  · rw [abs_of_nonpos (by linarith : 1 - pairU s w ≤ 0)]
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - pairU s w)]
    linarith

/-- Exponent-independent coefficient bound for ordered positive counts. -/
lemma dualScalar_twoCoeff_bound_ordered {s x y : ℝ} (hs : 1 < s)
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
    |twoCoeff s x y| + |twoCoeff s y x| ≤ 1 + 2 * Real.exp (-1) := by
  have hgrad : twoCoeff s x y = pairU (s - 1) (x / y) := by
    rw [m10_twoCoeff_eq_gradFst]
    exact gradFst_eq_pairU (s := s - 1) (by linarith) hx hy hxy
  have hsum := m10_twoCoeff_add_swap (s := s) hx hy
  have hsecond : twoCoeff s y x = 1 - pairU (s - 1) (x / y) := by
    rw [hgrad] at hsum
    linarith
  rw [hgrad, hsecond]
  exact dualScalar_abs_pairU_add_abs_one_sub_pairU (s := s - 1) (w := x / y)
    (by linarith) (div_pos hx hy) ((div_le_one hy).2 hxy)

/-- Exponent-independent coefficient bound for arbitrary positive counts when `s > 1`. -/
lemma dualScalar_twoCoeff_bound_of_one_lt {s x y : ℝ} (hs : 1 < s)
    (hx : 0 < x) (hy : 0 < y) :
    |twoCoeff s x y| + |twoCoeff s y x| ≤ 1 + 2 * Real.exp (-1) := by
  rcases le_total x y with hxy | hyx
  · exact dualScalar_twoCoeff_bound_ordered hs hx hy hxy
  · rw [add_comm]
    exact dualScalar_twoCoeff_bound_ordered hs hy hx hyx

/-- Exponent-independent coefficient bound, including the endpoint `s = 1`. -/
lemma dualScalar_twoCoeff_bound {s x y : ℝ} (hs : 1 ≤ s)
    (hx : 0 < x) (hy : 0 < y) :
    |twoCoeff s x y| + |twoCoeff s y x| ≤ 1 + 2 * Real.exp (-1) := by
  by_cases h : s = 1
  · subst s
    have hbound := m10_twoCoeff_bound_min (s := (1 : ℝ)) le_rfl hx hy
    have hbound' : |twoCoeff 1 x y| + |twoCoeff 1 y x| ≤ (1 : ℝ) := by
      simpa using hbound
    have he := Real.exp_pos (-1)
    linarith
  · exact dualScalar_twoCoeff_bound_of_one_lt (lt_of_le_of_ne hs (Ne.symm h)) hx hy

/-- The absolute derivative along a two-coordinate log path has an exponent-independent
Lipschitz constant. -/
lemma dualScalar_abs_pairLogPathDeriv_le {s : ℝ} (hs : 1 ≤ s) (x y u v l : ℝ) :
    |pairLogPathDeriv s x y u v l| ≤
      (1 + 2 * Real.exp (-1)) * max |u| |v| := by
  unfold pairLogPathDeriv
  set A := twoCoeff s (Real.exp (x + l * u)) (Real.exp (y + l * v)) with hA
  set B := twoCoeff s (Real.exp (y + l * v)) (Real.exp (x + l * u)) with hB
  have hcoeff : |A| + |B| ≤ 1 + 2 * Real.exp (-1) := by
    rw [hA, hB]
    exact dualScalar_twoCoeff_bound hs (Real.exp_pos _) (Real.exp_pos _)
  have hM : 0 ≤ max |u| |v| := (abs_nonneg u).trans (le_max_left _ _)
  calc
    |u * A + v * B| ≤ |u * A| + |v * B| := abs_add_le _ _
    _ = |u| * |A| + |v| * |B| := by rw [abs_mul, abs_mul]
    _ ≤ max |u| |v| * |A| + max |u| |v| * |B| :=
      add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    _ = max |u| |v| * (|A| + |B|) := by ring
    _ ≤ max |u| |v| * (1 + 2 * Real.exp (-1)) :=
      mul_le_mul_of_nonneg_left hcoeff hM
    _ = (1 + 2 * Real.exp (-1)) * max |u| |v| := mul_comm _ _

/-- Finite two-action log perturbation bound with an exponent-independent constant. -/
lemma dualScalar_abs_pairLogTilted_sub_le {s : ℝ} (hs : 1 ≤ s) (x y u v : ℝ) :
    |pairLogTilted s (x + u) (y + v) - pairLogTilted s x y| ≤
      (1 + 2 * Real.exp (-1)) * max |u| |v| := by
  let f : ℝ → ℝ := pairLogPath s x y u v
  let f' : ℝ → ℝ := pairLogPathDeriv s x y u v
  have hd (l : ℝ) : HasDerivAt f (f' l) l := by
    dsimp [f, f']
    rw [← m10_pairLogPathDerivRaw_eq]
    exact hasDerivAt_pairLogPath_raw s x y u v l
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := f) (f' := f') (C := (1 + 2 * Real.exp (-1)) * max |u| |v|)
    (fun l _ => (hd l).hasDerivWithinAt) (fun l _ => by
      dsimp [f']
      exact dualScalar_abs_pairLogPathDeriv_le hs x y u v l)
  simpa [f, pairLogPath, Real.norm_eq_abs] using h

/-- Finite one-step error bound for two actions, uniform in the tilt exponent `s ≥ 1`. -/
lemma dualScalar_pairTilted_upto {s e x y x' y' : ℝ} (hs : 1 ≤ s)
    (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
    (hxx' : Upto e x x') (hyy' : Upto e y y') :
    Upto ((1 + 2 * Real.exp (-1)) * e) (pairTilted s x y) (pairTilted s x' y') := by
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
  have hlip := dualScalar_abs_pairLogTilted_sub_le hs (Real.log x) (Real.log y)
    (Real.log x' - Real.log x) (Real.log y' - Real.log y)
  have haddx : Real.log x + (Real.log x' - Real.log x) = Real.log x' := by ring
  have haddy : Real.log y + (Real.log y' - Real.log y) = Real.log y' := by ring
  rw [haddx, haddy, pairLogTilted_log hx' hy', pairLogTilted_log hx hy] at hlip
  have hC : 0 ≤ 1 + 2 * Real.exp (-1) := by positivity
  have hnat : |Real.log (pairTilted s x' y') - Real.log (pairTilted s x y)| ≤
      (1 + 2 * Real.exp (-1)) * (Real.log 2 * e) :=
    hlip.trans (mul_le_mul_of_nonneg_left hmax hC)
  rw [upto_iff (m10_pairTilted_pos hx hy) (m10_pairTilted_pos hx' hy')]
  rw [Real.logb, Real.logb, ← sub_div, abs_div, abs_of_pos hlog2,
    abs_sub_comm (Real.log (pairTilted s x y)) (Real.log (pairTilted s x' y'))]
  apply (div_le_iff₀ hlog2).2
  calc
    |Real.log (pairTilted s x' y') - Real.log (pairTilted s x y)| ≤
        (1 + 2 * Real.exp (-1)) * (Real.log 2 * e) := hnat
    _ = (1 + 2 * Real.exp (-1)) * e * Real.log 2 := by ring

/-- The exponent-independent cap on the two-action logarithmic derivative. -/
noncomputable def dualScalarCap : ℝ := 1 + 2 * Real.exp (-1)

/-- The better of the previous two-action estimate and the new uniform cap. -/
noncomputable def dualScalarFactor (s : ℝ) : ℝ := min (min s 2) dualScalarCap

/-- The pace obtained by the paced iteration with `dualScalarFactor`. -/
noncomputable def dualScalarPace (m : MetricPar) : ℝ :=
  meanPace m.β (dualScalarFactor (m.β / m.η))

lemma dualScalar_one_le_cap : 1 ≤ dualScalarCap := by
  unfold dualScalarCap
  have := Real.exp_pos (-1)
  linarith

lemma dualScalar_cap_lt_two : dualScalarCap < 2 := by
  unfold dualScalarCap
  linarith [dualScalar_exp_neg_one_lt_half]

lemma dualScalar_one_le_factor {s : ℝ} (hs : 1 ≤ s) : 1 ≤ dualScalarFactor s := by
  exact le_min (le_min hs (by norm_num)) dualScalar_one_le_cap

lemma dualScalarFactor_le_previous (s : ℝ) : dualScalarFactor s ≤ min s 2 :=
  min_le_left _ _

lemma dualScalarFactor_lt_previous {s : ℝ} (h : dualScalarCap < min s 2) :
    dualScalarFactor s < min s 2 := by
  rw [dualScalarFactor, min_eq_right h.le]
  exact h

/-- Finite one-step error bound on a menu with at most two actions, uniform in `s ≥ 1`. -/
lemma dualScalar_tiltedMean_upto_uniform {A : Type} [DecidableEq A] {t : Finset A}
    (ht : t.Nonempty) (hcard : t.card ≤ 2) {s e : ℝ} {q q' : A → ℝ}
    (hs : 1 ≤ s) (he : 0 ≤ e) (hq : ∀ a ∈ t, 0 < q a) (hq' : ∀ a ∈ t, 0 < q' a)
    (h : ∀ a ∈ t, Upto e (q a) (q' a)) :
    Upto (dualScalarCap * e) (tiltedMean t s q) (tiltedMean t s q') := by
  have hpos : 0 < t.card := Finset.card_pos.mpr ht
  have hc : t.card = 1 ∨ t.card = 2 := by omega
  rcases hc with hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
    have ha : a ∈ ({a} : Finset A) := by simp
    rw [m10_tiltedMean_singleton (hq a ha), m10_tiltedMean_singleton (hq' a ha)]
    apply (h a ha).mono (hq a ha).le (hq' a ha).le
    simpa [dualScalarCap] using mul_le_mul_of_nonneg_right dualScalar_one_le_cap he
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
    have ha : a ∈ ({a, b} : Finset A) := by simp
    have hb : b ∈ ({a, b} : Finset A) := by simp
    rw [m10_tiltedMean_pair hab, m10_tiltedMean_pair hab]
    exact dualScalar_pairTilted_upto hs (hq a ha) (hq b hb) (hq' a ha) (hq' b hb)
      (h a ha) (h b hb)

/-- The minimum of the previous and new scalar estimates is again valid on every
nonempty menu with at most two elements. -/
lemma dualScalar_tiltedMean_upto_of_card_le_two {A : Type} [DecidableEq A] {t : Finset A}
    (ht : t.Nonempty) (hcard : t.card ≤ 2) {s e : ℝ} {q q' : A → ℝ}
    (hs : 1 ≤ s) (he : 0 ≤ e) (hq : ∀ a ∈ t, 0 < q a) (hq' : ∀ a ∈ t, 0 < q' a)
    (h : ∀ a ∈ t, Upto e (q a) (q' a)) :
    Upto (dualScalarFactor s * e) (tiltedMean t s q) (tiltedMean t s q') := by
  by_cases hle : min s 2 ≤ dualScalarCap
  · rw [dualScalarFactor, min_eq_left hle]
    exact m10_tiltedMean_upto_of_card_le_two ht hcard hs he hq hq' h
  · have hle' : dualScalarCap ≤ min s 2 := (lt_of_not_ge hle).le
    rw [dualScalarFactor, min_eq_right hle']
    exact dualScalar_tiltedMean_upto_uniform ht hcard hs he hq hq' h

/-- The scalar estimate has exactly the interface required by `RoughPacedEven`.
Nonemptiness and positivity force the input error to be nonnegative. -/
lemma dualScalar_menuMeanBound (Ar : Type) {s : ℝ} (hs : 1 ≤ s) :
    MenuMeanBound Ar 2 s (dualScalarFactor s) := by
  classical
  intro t ht hcard b q q' hq hq' h
  have hb : 0 ≤ b := by
    obtain ⟨a, ha⟩ := ht
    exact (abs_nonneg _).trans ((upto_iff (hq a ha) (hq' a ha)).1 (h a ha))
  exact dualScalar_tiltedMean_upto_of_card_le_two ht hcard hs hb hq hq' h

/-- **Certified two-action upper bounds.** For tilt exponent at least one, the paced
iteration applies with factor `dualScalarFactor`, uniformly over all action types and all
hierarchies whose menus have at most two actions. -/
theorem dualScalar_evenBoundsAtMost_two {m : MetricPar} {ε₀ : ℝ}
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 ≤ m.β) (h0 : 0 ≤ ε₀)
    (hs : 1 ≤ m.β / m.η) :
    EvenBoundsAtMost m 2 ε₀ (fun n => dualScalarPace m ^ n * ε₀)
      (pacedPower m.β (dualScalarPace m) ε₀) := by
  unfold dualScalarPace
  exact evenBoundsAtMost_meanPace hξ hη hβ h0 (dualScalar_one_le_factor hs)
    (fun Ar => dualScalar_menuMeanBound Ar hs)

/-- The high-softness regime has tilt exponent greater than one, so the certified
upper bounds apply there. -/
theorem dualScalar_evenBoundsAtMost_two_of_high {m : MetricPar} {ε₀ : ℝ}
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hregime : m.η * (1 + m.β) ≤ m.β) (h0 : 0 ≤ ε₀) :
    EvenBoundsAtMost m 2 ε₀ (fun n => dualScalarPace m ^ n * ε₀)
      (pacedPower m.β (dualScalarPace m) ε₀) :=
  dualScalar_evenBoundsAtMost_two hξ hη hβ.le h0
    (m10_one_lt_ratio_of_high hη hβ hregime).le

/-- The new factor never gives a larger pace than the previous `m10Pace`. -/
lemma dualScalarPace_le_m10Pace {m : MetricPar} : dualScalarPace m ≤ m10Pace m := by
  unfold dualScalarPace m10Pace meanPace m10Factor
  exact max_le_max le_rfl (dualScalarFactor_le_previous _)

/-- On the strict high-softness side the certified pace is strictly below the old
unrestricted `evenPace`. -/
lemma dualScalarPace_lt_evenPace_of_high {m : MetricPar} (hη : 0 < m.η)
    (hβ : 0 < m.β) (hregime : m.η * (1 + m.β) < m.β) :
    dualScalarPace m < evenPace m :=
  dualScalarPace_le_m10Pace.trans_lt (m10Pace_lt_evenPace hη hβ hregime)

/-- A explicit strict improvement over `m10Pace` itself: when the old factor is `2`,
the new exponential cap is strictly smaller, provided power feedback does not already
dominate that old factor. -/
lemma dualScalarPace_lt_m10Pace_of_cap_lt {m : MetricPar}
    (hpow : 1 + 2 * m.β < min (m.β / m.η) 2)
    (hcap : dualScalarCap < min (m.β / m.η) 2) :
    dualScalarPace m < m10Pace m := by
  rw [dualScalarPace, m10Pace, m10Factor, meanPace, max_eq_right hpow.le]
  exact max_lt hpow (dualScalarFactor_lt_previous hcap)

/-- In particular, ratio at least two and `β < 1/2` give a strict improvement over
both previous scalar pacing formulas. -/
lemma dualScalarPace_lt_m10Pace_of_ratio_ge_two {m : MetricPar}
    (hs : 2 ≤ m.β / m.η) (hβ : m.β < 1 / 2) :
    dualScalarPace m < m10Pace m := by
  apply dualScalarPace_lt_m10Pace_of_cap_lt
  · rw [min_eq_right hs]
    linarith
  · rw [min_eq_right hs]
    exact dualScalar_cap_lt_two

end SafeAgents.Rough.DualScalar
