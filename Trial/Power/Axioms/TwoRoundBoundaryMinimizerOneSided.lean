import Trial.Power.Axioms.TwoRoundBoundaryDerivatives

/-!
# One-sided derivatives of the packaged two-round minimiser

This file completes the regime-boundary calculation in
`TwoRoundBoundaryDerivatives`. Write `d` for the critical root at the boundary.
In the discount variable, the critical branch lies to the left and has derivative
`-R * d * a^2 / ((θ + 1) * g)`, while the constant crossing branch lies to the
right and has derivative zero.

In the exponent variable, the root derivative is
`d * (log (1-a) - log g) / (θ + 1)^2`. If `g < 1-a`, the critical branch is on
the left and the crossing branch on the right; if `1-a < g`, these sides reverse.
On the critical side the packaged minimiser has derivative
`-R * d * a^2 * (log (1-a) - log g) / (θ + 1)^2`, and on the crossing side its
derivative is zero. The final two theorems prove that the critical-side derivative
is strictly negative, respectively strictly positive, for positive stock.
-/

namespace SafeAgents.TwoRates.BoundaryMinimizerOneSided

open Set

/-- Derivative of the unconstrained critical point in the discount `g`. -/
theorem hasDerivAt_twoRoundStockCriticalPoint_g
    {a R g θ : ℝ} (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ) :
    HasDerivAt (fun x : ℝ => twoRoundStockCriticalPoint θ (x * (1 - a) ^ θ) R)
      (-R * (twoRoundStockRoot θ (g * (1 - a) ^ θ) / ((θ + 1) * g)) /
        (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ^ 2) g := by
  have hc : 0 < (1 - a) ^ θ :=
    Real.rpow_pos_of_pos (sub_pos.mpr ha1) θ
  have hC : 0 < g * (1 - a) ^ θ := mul_pos hg hc
  have hd : 0 < twoRoundStockRoot θ (g * (1 - a) ^ θ) :=
    twoRoundStockRoot_pos hC
  have hden : 1 + twoRoundStockRoot θ (g * (1 - a) ^ θ) ≠ 0 := by
    positivity
  have hroot := hasDerivAt_twoRoundStockRoot_mul_rpow
    (a := a) (g := g) (θ := θ) ha1 hg hθ
  have hden_deriv : HasDerivAt
      (fun x : ℝ => 1 + twoRoundStockRoot θ (x * (1 - a) ^ θ))
      (twoRoundStockRoot θ (g * (1 - a) ^ θ) / ((θ + 1) * g)) g := by
    convert (hasDerivAt_const g (1 : ℝ)).add hroot using 1 <;> simp
  unfold twoRoundStockCriticalPoint
  convert (hasDerivAt_const g R).div hden_deriv hden using 1 <;> ring

/-- On the closed interval to the left of a discount boundary, the packaged
minimiser is exactly the critical branch. -/
theorem twoRoundMinimizer_eq_critical_on_left_g
    {a R g θ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hθ : 0 < θ)
    (hbd : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) = 1) :
    ∀ x ∈ Icc 0 g, twoRoundMinimizer a R x θ =
      twoRoundStockCriticalPoint θ (x * (1 - a) ^ θ) R := by
  intro x hx
  have hroot : twoRoundStockRoot θ (x * (1 - a) ^ θ) ≤
      twoRoundStockRoot θ (g * (1 - a) ^ θ) :=
    twoRoundStockRoot_le_of_g_le (g := x) (h := g) ha1 hx.1 hx.2 hθ
  have hreg : a * (1 + twoRoundStockRoot θ (x * (1 - a) ^ θ)) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left
      (show 1 + twoRoundStockRoot θ (x * (1 - a) ^ θ) ≤
        1 + twoRoundStockRoot θ (g * (1 - a) ^ θ) by linarith) ha.le
    rwa [hbd] at hmul
  rw [twoRoundMinimizer, if_pos hreg]

/-- On the closed ray to the right of a discount boundary, the packaged
minimiser is exactly the constant crossing branch. -/
theorem twoRoundMinimizer_eq_cross_on_right_g
    {a R g θ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ)
    (hbd : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) = 1) :
    ∀ x ∈ Ici g, twoRoundMinimizer a R x θ = a * R := by
  intro x hx
  change g ≤ x at hx
  rcases hx.eq_or_lt with heq | hlt
  · subst x
    exact twoRoundMinimizer_eq_cross_at_boundary ha hbd
  · have hroot : twoRoundStockRoot θ (g * (1 - a) ^ θ) <
        twoRoundStockRoot θ (x * (1 - a) ^ θ) :=
      twoRoundStockRoot_lt_of_g_lt (g := g) (h := x) ha1 hg hlt hθ
    have hreg : ¬a * (1 + twoRoundStockRoot θ (x * (1 - a) ^ θ)) ≤ 1 := by
      have hmul := mul_lt_mul_of_pos_left
        (show 1 + twoRoundStockRoot θ (g * (1 - a) ^ θ) <
          1 + twoRoundStockRoot θ (x * (1 - a) ^ θ) by linarith) ha
      rw [hbd] at hmul
      exact not_le_of_gt hmul
    rw [twoRoundMinimizer, if_neg hreg]

/-- The exact left derivative of the packaged minimiser at a discount boundary.
Here `d = twoRoundStockRoot θ (g * (1-a)^θ)` and the boundary identity gives
`1 + d = 1/a`. -/
theorem hasDerivWithinAt_twoRoundMinimizer_left_g
    {a R g θ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ)
    (hbd : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) = 1) :
    HasDerivWithinAt (fun x : ℝ => twoRoundMinimizer a R x θ)
      (-R * twoRoundStockRoot θ (g * (1 - a) ^ θ) * a ^ 2 / ((θ + 1) * g))
      (Icc 0 g) g := by
  have hcrit := (hasDerivAt_twoRoundStockCriticalPoint_g
    (a := a) (R := R) (g := g) (θ := θ) ha1 hg hθ).hasDerivWithinAt
      (s := Icc 0 g)
  have heq := twoRoundMinimizer_eq_critical_on_left_g
    (a := a) (R := R) (g := g) (θ := θ) ha ha1 hθ hbd
  have h := hcrit.congr heq (heq g ⟨hg.le, le_rfl⟩)
  refine h.congr_deriv ?_
  rw [boundary_one_add_twoRoundStockRoot_eq_div ha hbd]
  field_simp [ha.ne', hg.ne', show θ + 1 ≠ 0 by linarith]

/-- The exact right derivative at a discount boundary is zero, since the
crossing branch is constant there. -/
theorem hasDerivWithinAt_twoRoundMinimizer_right_g
    {a R g θ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ)
    (hbd : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) = 1) :
    HasDerivWithinAt (fun x : ℝ => twoRoundMinimizer a R x θ) 0 (Ici g) g := by
  have heq := twoRoundMinimizer_eq_cross_on_right_g
    (a := a) (R := R) (g := g) (θ := θ) ha ha1 hg hθ hbd
  exact (hasDerivAt_const g (a * R)).hasDerivWithinAt.congr heq
    (heq g self_mem_Ici)

/-- The critical-side discount derivative is strictly negative for positive
stock, so the two one-sided derivatives genuinely differ. -/
theorem boundary_critical_g_deriv_neg
    {a R g θ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ)
    (hR : 0 < R) :
    -R * twoRoundStockRoot θ (g * (1 - a) ^ θ) * a ^ 2 / ((θ + 1) * g) < 0 := by
  have hc : 0 < (1 - a) ^ θ :=
    Real.rpow_pos_of_pos (sub_pos.mpr ha1) θ
  have hd : 0 < twoRoundStockRoot θ (g * (1 - a) ^ θ) :=
    twoRoundStockRoot_pos (mul_pos hg hc)
  have hpos : 0 < R * twoRoundStockRoot θ (g * (1 - a) ^ θ) * a ^ 2 /
      ((θ + 1) * g) := by positivity
  have heq : -R * twoRoundStockRoot θ (g * (1 - a) ^ θ) * a ^ 2 /
      ((θ + 1) * g) = -(R * twoRoundStockRoot θ (g * (1 - a) ^ θ) * a ^ 2 /
      ((θ + 1) * g)) := by ring
  rw [heq]
  exact neg_lt_zero.mpr hpos

/-- The critical root as an exponential of an affine-over-affine function.
This form is valid for every real exponent `t`. -/
theorem twoRoundStockRoot_eq_exp_theta
    {a g t : ℝ} (ha1 : a < 1) (hg : 0 < g) :
    twoRoundStockRoot t (g * (1 - a) ^ t) =
      Real.exp ((Real.log g + t * Real.log (1 - a)) / (t + 1)) := by
  have hb : 0 < 1 - a := sub_pos.mpr ha1
  have hpow : 0 < (1 - a) ^ t := Real.rpow_pos_of_pos hb t
  have hC : 0 < g * (1 - a) ^ t := mul_pos hg hpow
  unfold twoRoundStockRoot
  rw [Real.rpow_def_of_pos hC]
  congr 1
  rw [Real.log_mul hg.ne' hpow.ne', Real.log_rpow hb]
  ring

/-- Derivative of the critical root when both its base and its exponent vary
with `θ`. -/
theorem hasDerivAt_twoRoundStockRoot_theta
    {a g θ : ℝ} (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ) :
    HasDerivAt (fun t : ℝ => twoRoundStockRoot t (g * (1 - a) ^ t))
      (twoRoundStockRoot θ (g * (1 - a) ^ θ) *
        (Real.log (1 - a) - Real.log g) / (θ + 1) ^ 2) θ := by
  have hne : θ + 1 ≠ 0 := by linarith
  have hnum : HasDerivAt (fun t : ℝ => Real.log g + t * Real.log (1 - a))
      (Real.log (1 - a)) θ := by
    convert (hasDerivAt_const θ (Real.log g)).add
      ((hasDerivAt_id θ).mul_const (Real.log (1 - a))) using 1 <;> simp <;> rfl
  have hden : HasDerivAt (fun t : ℝ => t + 1) 1 θ := by
    convert (hasDerivAt_id θ).add_const 1 using 1 <;> simp
  have hquot : HasDerivAt
      (fun t : ℝ => (Real.log g + t * Real.log (1 - a)) / (t + 1))
      ((Real.log (1 - a) * (θ + 1) -
        (Real.log g + θ * Real.log (1 - a))) / (θ + 1) ^ 2) θ := by
    convert hnum.div hden hne using 1 <;> simp
  have hexp : HasDerivAt
      (fun t : ℝ => Real.exp ((Real.log g + t * Real.log (1 - a)) / (t + 1)))
      (Real.exp ((Real.log g + θ * Real.log (1 - a)) / (θ + 1)) *
        ((Real.log (1 - a) * (θ + 1) -
          (Real.log g + θ * Real.log (1 - a))) / (θ + 1) ^ 2)) θ := by
    convert hquot.exp using 1 <;> simp
  have hfun : (fun t : ℝ => twoRoundStockRoot t (g * (1 - a) ^ t)) =
      (fun t : ℝ => Real.exp ((Real.log g + t * Real.log (1 - a)) / (t + 1))) := by
    funext t
    exact twoRoundStockRoot_eq_exp_theta ha1 hg
  rw [hfun]
  refine hexp.congr_deriv ?_
  rw [← twoRoundStockRoot_eq_exp_theta (a := a) (g := g) (t := θ) ha1 hg]
  field_simp [hne]
  ring

/-- Derivative of the unconstrained critical point in the exponent `θ`. -/
theorem hasDerivAt_twoRoundStockCriticalPoint_theta
    {a R g θ : ℝ} (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ) :
    HasDerivAt (fun t : ℝ => twoRoundStockCriticalPoint t (g * (1 - a) ^ t) R)
      (-R * (twoRoundStockRoot θ (g * (1 - a) ^ θ) *
        (Real.log (1 - a) - Real.log g) / (θ + 1) ^ 2) /
        (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ^ 2) θ := by
  have hb : 0 < 1 - a := sub_pos.mpr ha1
  have hC : 0 < g * (1 - a) ^ θ :=
    mul_pos hg (Real.rpow_pos_of_pos hb θ)
  have hd : 0 < twoRoundStockRoot θ (g * (1 - a) ^ θ) :=
    twoRoundStockRoot_pos hC
  have hden : 1 + twoRoundStockRoot θ (g * (1 - a) ^ θ) ≠ 0 := by
    positivity
  have hroot := hasDerivAt_twoRoundStockRoot_theta
    (a := a) (g := g) (θ := θ) ha1 hg hθ
  have hden_deriv : HasDerivAt
      (fun t : ℝ => 1 + twoRoundStockRoot t (g * (1 - a) ^ t))
      (twoRoundStockRoot θ (g * (1 - a) ^ θ) *
        (Real.log (1 - a) - Real.log g) / (θ + 1) ^ 2) θ := by
    convert (hasDerivAt_const θ (1 : ℝ)).add hroot using 1 <;> simp
  unfold twoRoundStockCriticalPoint
  convert (hasDerivAt_const θ R).div hden_deriv hden using 1 <;> ring

/-- If `g < 1-a`, the critical root strictly increases with the exponent on
the positive half-line. -/
theorem twoRoundStockRoot_theta_lt_of_lt_of_g_lt
    {a g s t : ℝ} (ha1 : a < 1) (hg : 0 < g) (hs : 0 < s) (hst : s < t)
    (hgb : g < 1 - a) :
    twoRoundStockRoot s (g * (1 - a) ^ s) <
      twoRoundStockRoot t (g * (1 - a) ^ t) := by
  have hb : 0 < 1 - a := sub_pos.mpr ha1
  have hlog : Real.log g < Real.log (1 - a) := Real.log_lt_log hg hgb
  rw [twoRoundStockRoot_eq_exp_theta (a := a) (g := g) (t := s) ha1 hg,
    twoRoundStockRoot_eq_exp_theta (a := a) (g := g) (t := t) ha1 hg]
  apply Real.exp_lt_exp.mpr
  rw [div_lt_div_iff₀ (by linarith : 0 < s + 1) (by linarith : 0 < t + 1)]
  have hpos : 0 < (t - s) * (Real.log (1 - a) - Real.log g) :=
    mul_pos (sub_pos.mpr hst) (sub_pos.mpr hlog)
  nlinarith

/-- If `1-a < g`, the critical root strictly decreases with the exponent on
the positive half-line. -/
theorem twoRoundStockRoot_theta_lt_of_lt_of_lt_g
    {a g s t : ℝ} (ha1 : a < 1) (hg : 0 < g) (hs : 0 < s) (hst : s < t)
    (hbg : 1 - a < g) :
    twoRoundStockRoot t (g * (1 - a) ^ t) <
      twoRoundStockRoot s (g * (1 - a) ^ s) := by
  have hb : 0 < 1 - a := sub_pos.mpr ha1
  have hlog : Real.log (1 - a) < Real.log g := Real.log_lt_log hb hbg
  rw [twoRoundStockRoot_eq_exp_theta (a := a) (g := g) (t := t) ha1 hg,
    twoRoundStockRoot_eq_exp_theta (a := a) (g := g) (t := s) ha1 hg]
  apply Real.exp_lt_exp.mpr
  rw [div_lt_div_iff₀ (by linarith : 0 < t + 1) (by linarith : 0 < s + 1)]
  have hpos : 0 < (t - s) * (Real.log g - Real.log (1 - a)) :=
    mul_pos (sub_pos.mpr hst) (sub_pos.mpr hlog)
  nlinarith

/-- Weak form of the increasing root comparison, including equal exponents. -/
theorem twoRoundStockRoot_theta_le_of_le_of_g_lt
    {a g s t : ℝ} (ha1 : a < 1) (hg : 0 < g) (hs : 0 < s) (hst : s ≤ t)
    (hgb : g < 1 - a) :
    twoRoundStockRoot s (g * (1 - a) ^ s) ≤
      twoRoundStockRoot t (g * (1 - a) ^ t) := by
  rcases hst.eq_or_lt with heq | hlt
  · subst t
    exact le_rfl
  · exact (twoRoundStockRoot_theta_lt_of_lt_of_g_lt ha1 hg hs hlt hgb).le

/-- Weak form of the decreasing root comparison, including equal exponents. -/
theorem twoRoundStockRoot_theta_le_of_le_of_lt_g
    {a g s t : ℝ} (ha1 : a < 1) (hg : 0 < g) (hs : 0 < s) (hst : s ≤ t)
    (hbg : 1 - a < g) :
    twoRoundStockRoot t (g * (1 - a) ^ t) ≤
      twoRoundStockRoot s (g * (1 - a) ^ s) := by
  rcases hst.eq_or_lt with heq | hlt
  · subst t
    exact le_rfl
  · exact (twoRoundStockRoot_theta_lt_of_lt_of_lt_g ha1 hg hs hlt hbg).le

/-- A root below its boundary value puts the packaged minimiser on the
critical branch. -/
theorem twoRoundMinimizer_eq_critical_of_root_le_boundary
    {a R g s θ : ℝ} (ha : 0 < a)
    (hbd : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) = 1)
    (hroot : twoRoundStockRoot s (g * (1 - a) ^ s) ≤
      twoRoundStockRoot θ (g * (1 - a) ^ θ)) :
    twoRoundMinimizer a R g s =
      twoRoundStockCriticalPoint s (g * (1 - a) ^ s) R := by
  have hreg : a * (1 + twoRoundStockRoot s (g * (1 - a) ^ s)) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left
      (show 1 + twoRoundStockRoot s (g * (1 - a) ^ s) ≤
        1 + twoRoundStockRoot θ (g * (1 - a) ^ θ) by linarith) ha.le
    rwa [hbd] at hmul
  rw [twoRoundMinimizer, if_pos hreg]

/-- A root strictly above its boundary value puts the packaged minimiser on
the crossing branch. -/
theorem twoRoundMinimizer_eq_cross_of_boundary_root_lt
    {a R g s θ : ℝ} (ha : 0 < a)
    (hbd : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) = 1)
    (hroot : twoRoundStockRoot θ (g * (1 - a) ^ θ) <
      twoRoundStockRoot s (g * (1 - a) ^ s)) :
    twoRoundMinimizer a R g s = a * R := by
  have hreg : ¬a * (1 + twoRoundStockRoot s (g * (1 - a) ^ s)) ≤ 1 := by
    have hmul := mul_lt_mul_of_pos_left
      (show 1 + twoRoundStockRoot θ (g * (1 - a) ^ θ) <
        1 + twoRoundStockRoot s (g * (1 - a) ^ s) by linarith) ha
    rw [hbd] at hmul
    exact not_le_of_gt hmul
  rw [twoRoundMinimizer, if_neg hreg]

/-- For `g < 1-a`, the critical branch occupies the positive exponent
interval to the left of the boundary. -/
theorem twoRoundMinimizer_eq_critical_on_left_theta_of_g_lt
    {a R g θ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g)
    (hgb : g < 1 - a)
    (hbd : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) = 1) :
    ∀ s ∈ Ioc 0 θ, twoRoundMinimizer a R g s =
      twoRoundStockCriticalPoint s (g * (1 - a) ^ s) R := by
  intro s hs
  exact twoRoundMinimizer_eq_critical_of_root_le_boundary ha hbd
    (twoRoundStockRoot_theta_le_of_le_of_g_lt ha1 hg hs.1 hs.2 hgb)

/-- For `g < 1-a`, the crossing branch occupies the exponent ray to the
right of the boundary. -/
theorem twoRoundMinimizer_eq_cross_on_right_theta_of_g_lt
    {a R g θ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ)
    (hgb : g < 1 - a)
    (hbd : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) = 1) :
    ∀ s ∈ Ici θ, twoRoundMinimizer a R g s = a * R := by
  intro s hs
  change θ ≤ s at hs
  rcases hs.eq_or_lt with heq | hlt
  · subst s
    exact twoRoundMinimizer_eq_cross_at_boundary ha hbd
  · exact twoRoundMinimizer_eq_cross_of_boundary_root_lt ha hbd
      (twoRoundStockRoot_theta_lt_of_lt_of_g_lt ha1 hg hθ hlt hgb)

/-- For `1-a < g`, the crossing branch occupies the positive exponent
interval to the left of the boundary. -/
theorem twoRoundMinimizer_eq_cross_on_left_theta_of_lt_g
    {a R g θ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g)
    (hbg : 1 - a < g)
    (hbd : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) = 1) :
    ∀ s ∈ Ioc 0 θ, twoRoundMinimizer a R g s = a * R := by
  intro s hs
  rcases hs.2.eq_or_lt with heq | hlt
  · subst s
    exact twoRoundMinimizer_eq_cross_at_boundary ha hbd
  · exact twoRoundMinimizer_eq_cross_of_boundary_root_lt ha hbd
      (twoRoundStockRoot_theta_lt_of_lt_of_lt_g (s := s) (t := θ)
        ha1 hg hs.1 hlt hbg)

/-- For `1-a < g`, the critical branch occupies the exponent ray to the
right of the boundary. -/
theorem twoRoundMinimizer_eq_critical_on_right_theta_of_lt_g
    {a R g θ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ)
    (hbg : 1 - a < g)
    (hbd : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) = 1) :
    ∀ s ∈ Ici θ, twoRoundMinimizer a R g s =
      twoRoundStockCriticalPoint s (g * (1 - a) ^ s) R := by
  intro s hs
  change θ ≤ s at hs
  exact twoRoundMinimizer_eq_critical_of_root_le_boundary ha hbd
    (twoRoundStockRoot_theta_le_of_le_of_lt_g (s := θ) (t := s)
      ha1 hg hθ hs hbg)

/-- At the boundary, the general critical-point exponent derivative simplifies
using `1 + d = 1/a`. -/
theorem boundary_critical_theta_deriv_eq
    {a R g θ : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    (hbd : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) = 1) :
    -R * (twoRoundStockRoot θ (g * (1 - a) ^ θ) *
      (Real.log (1 - a) - Real.log g) / (θ + 1) ^ 2) /
      (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) ^ 2 =
    -R * twoRoundStockRoot θ (g * (1 - a) ^ θ) * a ^ 2 *
      (Real.log (1 - a) - Real.log g) / (θ + 1) ^ 2 := by
  rw [boundary_one_add_twoRoundStockRoot_eq_div ha hbd]
  field_simp [ha.ne', show θ + 1 ≠ 0 by linarith]

/-- For `g < 1-a`, the exact left exponent derivative is the critical one. -/
theorem hasDerivWithinAt_twoRoundMinimizer_left_theta_of_g_lt
    {a R g θ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ)
    (hgb : g < 1 - a)
    (hbd : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) = 1) :
    HasDerivWithinAt (fun t : ℝ => twoRoundMinimizer a R g t)
      (-R * twoRoundStockRoot θ (g * (1 - a) ^ θ) * a ^ 2 *
        (Real.log (1 - a) - Real.log g) / (θ + 1) ^ 2) (Ioc 0 θ) θ := by
  have hcrit := (hasDerivAt_twoRoundStockCriticalPoint_theta
    (a := a) (R := R) (g := g) (θ := θ) ha1 hg hθ).hasDerivWithinAt
      (s := Ioc 0 θ)
  have heq := twoRoundMinimizer_eq_critical_on_left_theta_of_g_lt
    (a := a) (R := R) (g := g) (θ := θ) ha ha1 hg hgb hbd
  have h := hcrit.congr heq (heq θ ⟨hθ, le_rfl⟩)
  exact h.congr_deriv (boundary_critical_theta_deriv_eq ha hθ hbd)

/-- For `g < 1-a`, the exact right exponent derivative is zero. -/
theorem hasDerivWithinAt_twoRoundMinimizer_right_theta_of_g_lt
    {a R g θ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ)
    (hgb : g < 1 - a)
    (hbd : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) = 1) :
    HasDerivWithinAt (fun t : ℝ => twoRoundMinimizer a R g t) 0 (Ici θ) θ := by
  have heq := twoRoundMinimizer_eq_cross_on_right_theta_of_g_lt
    (a := a) (R := R) (g := g) (θ := θ) ha ha1 hg hθ hgb hbd
  exact (hasDerivAt_const θ (a * R)).hasDerivWithinAt.congr heq
    (heq θ self_mem_Ici)

/-- For `1-a < g`, the exact left exponent derivative is zero. -/
theorem hasDerivWithinAt_twoRoundMinimizer_left_theta_of_lt_g
    {a R g θ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ)
    (hbg : 1 - a < g)
    (hbd : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) = 1) :
    HasDerivWithinAt (fun t : ℝ => twoRoundMinimizer a R g t) 0 (Ioc 0 θ) θ := by
  have heq := twoRoundMinimizer_eq_cross_on_left_theta_of_lt_g
    (a := a) (R := R) (g := g) (θ := θ) ha ha1 hg hbg hbd
  exact (hasDerivAt_const θ (a * R)).hasDerivWithinAt.congr heq
    (heq θ ⟨hθ, le_rfl⟩)

/-- For `1-a < g`, the exact right exponent derivative is the critical one. -/
theorem hasDerivWithinAt_twoRoundMinimizer_right_theta_of_lt_g
    {a R g θ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ)
    (hbg : 1 - a < g)
    (hbd : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) = 1) :
    HasDerivWithinAt (fun t : ℝ => twoRoundMinimizer a R g t)
      (-R * twoRoundStockRoot θ (g * (1 - a) ^ θ) * a ^ 2 *
        (Real.log (1 - a) - Real.log g) / (θ + 1) ^ 2) (Ici θ) θ := by
  have hcrit := (hasDerivAt_twoRoundStockCriticalPoint_theta
    (a := a) (R := R) (g := g) (θ := θ) ha1 hg hθ).hasDerivWithinAt
      (s := Ici θ)
  have heq := twoRoundMinimizer_eq_critical_on_right_theta_of_lt_g
    (a := a) (R := R) (g := g) (θ := θ) ha ha1 hg hθ hbg hbd
  have h := hcrit.congr heq (heq θ self_mem_Ici)
  exact h.congr_deriv (boundary_critical_theta_deriv_eq ha hθ hbd)

/-- When `g < 1-a`, the nonzero critical-side exponent derivative is strictly
negative for positive stock. -/
theorem boundary_critical_theta_deriv_neg_of_g_lt
    {a R g θ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ)
    (hR : 0 < R) (hgb : g < 1 - a) :
    -R * twoRoundStockRoot θ (g * (1 - a) ^ θ) * a ^ 2 *
      (Real.log (1 - a) - Real.log g) / (θ + 1) ^ 2 < 0 := by
  have hb : 0 < 1 - a := sub_pos.mpr ha1
  have hd : 0 < twoRoundStockRoot θ (g * (1 - a) ^ θ) :=
    twoRoundStockRoot_pos (mul_pos hg (Real.rpow_pos_of_pos hb θ))
  have hlog : 0 < Real.log (1 - a) - Real.log g :=
    sub_pos.mpr (Real.log_lt_log hg hgb)
  have hpos : 0 < R * twoRoundStockRoot θ (g * (1 - a) ^ θ) * a ^ 2 *
      (Real.log (1 - a) - Real.log g) / (θ + 1) ^ 2 := by positivity
  have heq : -R * twoRoundStockRoot θ (g * (1 - a) ^ θ) * a ^ 2 *
      (Real.log (1 - a) - Real.log g) / (θ + 1) ^ 2 =
      -(R * twoRoundStockRoot θ (g * (1 - a) ^ θ) * a ^ 2 *
        (Real.log (1 - a) - Real.log g) / (θ + 1) ^ 2) := by ring
  rw [heq]
  exact neg_lt_zero.mpr hpos

/-- When `1-a < g`, the nonzero critical-side exponent derivative is strictly
positive for positive stock. -/
theorem boundary_critical_theta_deriv_pos_of_lt_g
    {a R g θ : ℝ} (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ)
    (hR : 0 < R) (hbg : 1 - a < g) :
    0 < -R * twoRoundStockRoot θ (g * (1 - a) ^ θ) * a ^ 2 *
      (Real.log (1 - a) - Real.log g) / (θ + 1) ^ 2 := by
  have hb : 0 < 1 - a := sub_pos.mpr ha1
  have hd : 0 < twoRoundStockRoot θ (g * (1 - a) ^ θ) :=
    twoRoundStockRoot_pos (mul_pos hg (Real.rpow_pos_of_pos hb θ))
  have hlog : 0 < Real.log g - Real.log (1 - a) :=
    sub_pos.mpr (Real.log_lt_log hb hbg)
  have hpos : 0 < R * twoRoundStockRoot θ (g * (1 - a) ^ θ) * a ^ 2 *
      (Real.log g - Real.log (1 - a)) / (θ + 1) ^ 2 := by positivity
  have heq : -R * twoRoundStockRoot θ (g * (1 - a) ^ θ) * a ^ 2 *
      (Real.log (1 - a) - Real.log g) / (θ + 1) ^ 2 =
      R * twoRoundStockRoot θ (g * (1 - a) ^ θ) * a ^ 2 *
        (Real.log g - Real.log (1 - a)) / (θ + 1) ^ 2 := by ring
  rw [heq]
  exact hpos

end SafeAgents.TwoRates.BoundaryMinimizerOneSided
