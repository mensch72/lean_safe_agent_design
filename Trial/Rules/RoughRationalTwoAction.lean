import Trial.Rules.RoughDualScalar

/-!
# A rational cap for the two-action scalar coefficients

The exact quotient identity for `pairU` reduces the one-sided estimate to a
one-variable exponential inequality.  A degree-five truncation of the exponential
series gives the certified cap `39 / 25` for the sum of the two absolute
coefficients.  This is an upper bound, not a computation of the exact supremum.
-/

namespace SafeAgents.Rough.RationalCap

open scoped Real

/-- The quotient form of `pairU`, with `A = w ^ t` and `y = t * (1 - w)`. -/
lemma pairU_eq_quotient {t w : ℝ} (hw : 0 < w) :
    pairU t w = (1 + w ^ t * (1 + t * (1 - w))) /
      ((1 + w ^ t) * (1 + w * w ^ t)) := by
  rw [pairU, Real.rpow_add_one hw.ne' t]
  have h₁ : 1 + w ^ t ≠ 0 := by positivity
  have h₂ : 1 + w ^ t * w ≠ 0 := by positivity
  field_simp
  ring

/-- The exact excess of `pairU` over one. -/
lemma pairU_sub_one_eq_quotient {t w : ℝ} (hw : 0 < w) :
    pairU t w - 1 = w ^ t * (t * (1 - w) - w * (1 + w ^ t)) /
      ((1 + w ^ t) * (1 + w * w ^ t)) := by
  rw [pairU_eq_quotient hw]
  have h₁ : 1 + w ^ t ≠ 0 := by positivity
  have h₂ : 1 + w * w ^ t ≠ 0 := by positivity
  field_simp
  ring

/-- Monotonicity of `A ↦ y * A / (1 + A)` on positive `A`, for nonnegative `y`. -/
lemma mul_div_one_add_mono {y A B : ℝ} (hy : 0 ≤ y) (hA : 0 < A) (hB : 0 < B)
    (hAB : A ≤ B) : y * A / (1 + A) ≤ y * B / (1 + B) := by
  rw [div_le_div_iff₀ (by positivity : 0 < 1 + A) (by positivity : 0 < 1 + B)]
  nlinarith [mul_le_mul_of_nonneg_left hAB hy]

/-- The degree-five exponential series bound, expanded as a polynomial. -/
lemma polynomial_le_exp {y : ℝ} (hy : 0 ≤ y) :
    1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 ≤ Real.exp y := by
  have h := Real.sum_le_exp_of_nonneg hy 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact h

/-- The rational one-variable bound obtained from the degree-five exponential
truncation. -/
lemma rational_exponential_bound {y : ℝ} (hy : 0 ≤ y) :
    y / (2 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120) ≤
      (7 / 25 : ℝ) := by
  have hden : 0 < 2 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 := by
    positivity
  rw [div_le_iff₀ hden]
  nlinarith [sq_nonneg (y - 1), sq_nonneg (y - 2), sq_nonneg (y - 3 / 2),
    mul_nonneg hy (sq_nonneg (y - 1)), mul_nonneg hy (sq_nonneg (y - 2)),
    mul_nonneg hy (sq_nonneg (y - 3 / 2)),
    mul_nonneg (sq_nonneg y) (sq_nonneg (y - 1)),
    mul_nonneg (sq_nonneg y) (sq_nonneg (y - 2)),
    mul_nonneg (sq_nonneg y) (sq_nonneg (y - 3 / 2))]

/-- A rational, exponent-independent upper bound for `pairU - 1`. -/
lemma pairU_sub_one_le_rational {t w : ℝ} (ht : 0 < t) (hw : 0 < w) (hw1 : w ≤ 1) :
    pairU t w - 1 ≤ (7 / 25 : ℝ) := by
  let A := w ^ t
  let y := t * (1 - w)
  let Q := 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120
  have hA : 0 < A := Real.rpow_pos_of_pos hw t
  have hy : 0 ≤ y := mul_nonneg ht.le (sub_nonneg.2 hw1)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hAy : A ≤ Real.exp (-y) := by
    dsimp [A, y]
    simpa using rpow_le_exp_neg_mul_sub_one ht.le hw
  have hQE : Q ≤ Real.exp y := by
    exact polynomial_le_exp hy
  have hexp : Real.exp (-y) ≤ 1 / Q := by
    rw [Real.exp_neg]
    simpa only [one_div] using (inv_le_inv₀ (Real.exp_pos y) hQ).2 hQE
  have hfirst : y * A / (1 + A) ≤ y * Real.exp (-y) / (1 + Real.exp (-y)) :=
    mul_div_one_add_mono hy hA (Real.exp_pos _) hAy
  have hsecond : y * Real.exp (-y) / (1 + Real.exp (-y)) ≤
      y * (1 / Q) / (1 + (1 / Q)) :=
    mul_div_one_add_mono hy (Real.exp_pos _) (by positivity) hexp
  have hid : y * (1 / Q) / (1 + (1 / Q)) = y / (1 + Q) := by
    field_simp
    ring
  rw [hid] at hsecond
  have hpoly : y / (1 + Q) ≤ (7 / 25 : ℝ) := by
    dsimp [Q]
    convert rational_exponential_bound hy using 1 <;> ring
  have hmain : pairU t w - 1 ≤ y * A / (1 + A) := by
    rw [pairU_sub_one_eq_quotient hw]
    have hden : 0 < (1 + A) * (1 + w * A) := by dsimp [A]; positivity
    have hdiff : y * A / (1 + A) -
        A * (y - w * (1 + A)) / ((1 + A) * (1 + w * A)) =
        A * w * (y * A + 1 + A) / ((1 + A) * (1 + w * A)) := by
      have h₁ : 1 + A ≠ 0 := by positivity
      have h₂ : 1 + w * A ≠ 0 := by positivity
      field_simp
      ring
    have hnonneg : 0 ≤ A * w * (y * A + 1 + A) / ((1 + A) * (1 + w * A)) := by
      dsimp [A]
      positivity
    dsimp [A, y] at hdiff hnonneg ⊢
    linarith
  exact hmain.trans (hfirst.trans (hsecond.trans hpoly))

/-- The one-sided rational cap for `pairU`. -/
lemma pairU_le_rational {t w : ℝ} (ht : 0 < t) (hw : 0 < w) (hw1 : w ≤ 1) :
    pairU t w ≤ (32 / 25 : ℝ) := by
  linarith [pairU_sub_one_le_rational ht hw hw1]

/-- The sum of the two absolute scalar coefficients is at most `39 / 25`. -/
lemma abs_pairU_add_abs_one_sub_pairU_le_rational {t w : ℝ} (ht : 0 < t)
    (hw : 0 < w) (hw1 : w ≤ 1) :
    |pairU t w| + |1 - pairU t w| ≤ (39 / 25 : ℝ) := by
  have hlo := pairU_lower ht hw hw1
  have hhi := pairU_le_rational ht hw hw1
  rw [abs_of_nonneg (by linarith : 0 ≤ pairU t w)]
  by_cases h : 1 ≤ pairU t w
  · rw [abs_of_nonpos (by linarith : 1 - pairU t w ≤ 0)]
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - pairU t w)]
    linarith

/-- The rational cap for ordered positive counts. -/
lemma twoCoeff_bound_ordered_rational {s x y : ℝ} (hs : 1 < s)
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
    |twoCoeff s x y| + |twoCoeff s y x| ≤ (39 / 25 : ℝ) := by
  have hgrad : twoCoeff s x y = pairU (s - 1) (x / y) := by
    rw [m10_twoCoeff_eq_gradFst]
    exact gradFst_eq_pairU (s := s - 1) (by linarith) hx hy hxy
  have hsum := m10_twoCoeff_add_swap (s := s) hx hy
  have hsecond : twoCoeff s y x = 1 - pairU (s - 1) (x / y) := by
    rw [hgrad] at hsum
    linarith
  rw [hgrad, hsecond]
  exact abs_pairU_add_abs_one_sub_pairU_le_rational (t := s - 1) (w := x / y)
    (by linarith) (div_pos hx hy) ((div_le_one hy).2 hxy)

/-- The rational cap for arbitrary positive counts when `s > 1`. -/
lemma twoCoeff_bound_rational_of_one_lt {s x y : ℝ} (hs : 1 < s)
    (hx : 0 < x) (hy : 0 < y) :
    |twoCoeff s x y| + |twoCoeff s y x| ≤ (39 / 25 : ℝ) := by
  rcases le_total x y with hxy | hyx
  · exact twoCoeff_bound_ordered_rational hs hx hy hxy
  · rw [add_comm]
    exact twoCoeff_bound_ordered_rational hs hy hx hyx

/-- The rational cap, including the endpoint `s = 1`. -/
lemma twoCoeff_bound_rational {s x y : ℝ} (hs : 1 ≤ s)
    (hx : 0 < x) (hy : 0 < y) :
    |twoCoeff s x y| + |twoCoeff s y x| ≤ (39 / 25 : ℝ) := by
  by_cases h : s = 1
  · subst s
    have hbound := m10_twoCoeff_bound_min (s := (1 : ℝ)) le_rfl hx hy
    have hbound' : |twoCoeff 1 x y| + |twoCoeff 1 y x| ≤ (1 : ℝ) := by
      simpa using hbound
    norm_num at hbound' ⊢
    linarith
  · exact twoCoeff_bound_rational_of_one_lt (lt_of_le_of_ne hs (Ne.symm h)) hx hy

/-- The certified absolute-coefficient cap. -/
noncomputable def rationalCap : ℝ := 39 / 25

/-- The better of the tilt-dependent estimate and the rational cap. -/
noncomputable def rationalFactor (s : ℝ) : ℝ := min (min s 2) rationalCap

lemma one_le_rationalCap : 1 ≤ rationalCap := by
  norm_num [rationalCap]

lemma one_le_rationalFactor {s : ℝ} (hs : 1 ≤ s) : 1 ≤ rationalFactor s := by
  exact le_min (le_min hs (by norm_num)) one_le_rationalCap

lemma rationalFactor_le_min (s : ℝ) : rationalFactor s ≤ min s 2 :=
  min_le_left _ _



/-!
# Paced two-action bounds from the rational scalar cap

This file propagates `rationalFactor` through the logarithmic derivative estimate,
the finite two-action tilted-mean estimate, and the existing paced hierarchy
iteration.  All bounds are certified upper bounds; no least-bound claim is made.
-/


open scoped Real
open Set

/-- The absolute derivative along a two-coordinate log path has the rational-cap
Lipschitz constant. -/
lemma rational_abs_pairLogPathDeriv_le {s : ℝ} (hs : 1 ≤ s) (x y u v l : ℝ) :
    |pairLogPathDeriv s x y u v l| ≤ rationalFactor s * max |u| |v| := by
  unfold pairLogPathDeriv
  set A := twoCoeff s (Real.exp (x + l * u)) (Real.exp (y + l * v)) with hA
  set B := twoCoeff s (Real.exp (y + l * v)) (Real.exp (x + l * u)) with hB
  have hcoeff : |A| + |B| ≤ rationalFactor s := by
    rw [hA, hB, rationalFactor]
    exact le_min (m10_twoCoeff_bound_min hs (Real.exp_pos _) (Real.exp_pos _))
      (twoCoeff_bound_rational hs (Real.exp_pos _) (Real.exp_pos _))
  have hM : 0 ≤ max |u| |v| := (abs_nonneg u).trans (le_max_left _ _)
  calc
    |u * A + v * B| ≤ |u * A| + |v * B| := abs_add_le _ _
    _ = |u| * |A| + |v| * |B| := by rw [abs_mul, abs_mul]
    _ ≤ max |u| |v| * |A| + max |u| |v| * |B| :=
      add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    _ = max |u| |v| * (|A| + |B|) := by ring
    _ ≤ max |u| |v| * rationalFactor s :=
      mul_le_mul_of_nonneg_left hcoeff hM
    _ = rationalFactor s * max |u| |v| := mul_comm _ _

/-- Finite two-action log perturbation bound with the rational-cap factor. -/
lemma rational_abs_pairLogTilted_sub_le {s : ℝ} (hs : 1 ≤ s) (x y u v : ℝ) :
    |pairLogTilted s (x + u) (y + v) - pairLogTilted s x y| ≤
      rationalFactor s * max |u| |v| := by
  let f : ℝ → ℝ := pairLogPath s x y u v
  let f' : ℝ → ℝ := pairLogPathDeriv s x y u v
  have hd (l : ℝ) : HasDerivAt f (f' l) l := by
    dsimp [f, f']
    rw [← m10_pairLogPathDerivRaw_eq]
    exact hasDerivAt_pairLogPath_raw s x y u v l
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := f) (f' := f') (C := rationalFactor s * max |u| |v|)
    (fun l _ => (hd l).hasDerivWithinAt) (fun l _ => by
      dsimp [f']
      exact rational_abs_pairLogPathDeriv_le hs x y u v l)
  simpa [f, pairLogPath, Real.norm_eq_abs] using h

/-- Finite one-step error bound for two actions with the rational-cap factor. -/
lemma rational_pairTilted_upto {s e x y x' y' : ℝ} (hs : 1 ≤ s)
    (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
    (hxx' : Upto e x x') (hyy' : Upto e y y') :
    Upto (rationalFactor s * e) (pairTilted s x y) (pairTilted s x' y') := by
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
  have hlip := rational_abs_pairLogTilted_sub_le hs (Real.log x) (Real.log y)
    (Real.log x' - Real.log x) (Real.log y' - Real.log y)
  have haddx : Real.log x + (Real.log x' - Real.log x) = Real.log x' := by ring
  have haddy : Real.log y + (Real.log y' - Real.log y) = Real.log y' := by ring
  rw [haddx, haddy, pairLogTilted_log hx' hy', pairLogTilted_log hx hy] at hlip
  have hC : 0 ≤ rationalFactor s := (one_le_rationalFactor hs).trans' zero_le_one
  have hnat : |Real.log (pairTilted s x' y') - Real.log (pairTilted s x y)| ≤
      rationalFactor s * (Real.log 2 * e) :=
    hlip.trans (mul_le_mul_of_nonneg_left hmax hC)
  rw [upto_iff (m10_pairTilted_pos hx hy) (m10_pairTilted_pos hx' hy')]
  rw [Real.logb, Real.logb, ← sub_div, abs_div, abs_of_pos hlog2,
    abs_sub_comm (Real.log (pairTilted s x y)) (Real.log (pairTilted s x' y'))]
  apply (div_le_iff₀ hlog2).2
  calc
    |Real.log (pairTilted s x' y') - Real.log (pairTilted s x y)| ≤
        rationalFactor s * (Real.log 2 * e) := hnat
    _ = rationalFactor s * e * Real.log 2 := by ring

/-- The rational-cap estimate on every nonempty menu with at most two actions. -/
lemma rational_tiltedMean_upto_of_card_le_two {A : Type} [DecidableEq A] {t : Finset A}
    (ht : t.Nonempty) (hcard : t.card ≤ 2) {s e : ℝ} {q q' : A → ℝ}
    (hs : 1 ≤ s) (he : 0 ≤ e) (hq : ∀ a ∈ t, 0 < q a) (hq' : ∀ a ∈ t, 0 < q' a)
    (h : ∀ a ∈ t, Upto e (q a) (q' a)) :
    Upto (rationalFactor s * e) (tiltedMean t s q) (tiltedMean t s q') := by
  have hpos : 0 < t.card := Finset.card_pos.mpr ht
  have hc : t.card = 1 ∨ t.card = 2 := by omega
  rcases hc with hc | hc
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
    have ha : a ∈ ({a} : Finset A) := by simp
    rw [m10_tiltedMean_singleton (hq a ha), m10_tiltedMean_singleton (hq' a ha)]
    apply (h a ha).mono (hq a ha).le (hq' a ha).le
    simpa using mul_le_mul_of_nonneg_right (one_le_rationalFactor hs) he
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
    have ha : a ∈ ({a, b} : Finset A) := by simp
    have hb : b ∈ ({a, b} : Finset A) := by simp
    rw [m10_tiltedMean_pair hab, m10_tiltedMean_pair hab]
    exact rational_pairTilted_upto hs (hq a ha) (hq b hb) (hq' a ha) (hq' b hb)
      (h a ha) (h b hb)

/-- The rational scalar estimate packaged as a `MenuMeanBound`. -/
lemma rational_menuMeanBound (Ar : Type) {s : ℝ} (hs : 1 ≤ s) :
    MenuMeanBound Ar 2 s (rationalFactor s) := by
  classical
  intro t ht hcard b q q' hq hq' h
  have hb : 0 ≤ b := by
    obtain ⟨a, ha⟩ := ht
    exact (abs_nonneg _).trans ((upto_iff (hq a ha) (hq' a ha)).1 (h a ha))
  exact rational_tiltedMean_upto_of_card_le_two ht hcard hs hb hq hq' h

/-- The pace obtained from the rational two-action factor. -/
noncomputable def rationalPace (m : MetricPar) : ℝ :=
  meanPace m.β (rationalFactor (m.β / m.η))

/-- **Certified rational-cap two-action upper bounds.** -/
theorem rational_evenBoundsAtMost_two {m : MetricPar} {ε₀ : ℝ}
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 ≤ m.β) (h0 : 0 ≤ ε₀)
    (hs : 1 ≤ m.β / m.η) :
    EvenBoundsAtMost m 2 ε₀ (fun n => rationalPace m ^ n * ε₀)
      (pacedPower m.β (rationalPace m) ε₀) := by
  unfold rationalPace
  exact evenBoundsAtMost_meanPace hξ hη hβ h0 (one_le_rationalFactor hs)
    (fun Ar => rational_menuMeanBound Ar hs)

/-- The certified rational-cap bounds in the high-softness regime. -/
theorem rational_evenBoundsAtMost_two_of_high {m : MetricPar} {ε₀ : ℝ}
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hregime : m.η * (1 + m.β) ≤ m.β) (h0 : 0 ≤ ε₀) :
    EvenBoundsAtMost m 2 ε₀ (fun n => rationalPace m ^ n * ε₀)
      (pacedPower m.β (rationalPace m) ε₀) :=
  rational_evenBoundsAtMost_two hξ hη hβ.le h0
    (m10_one_lt_ratio_of_high hη hβ hregime).le


end SafeAgents.Rough.RationalCap
