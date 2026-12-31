import Trial.Power.Axioms.TwoRoundMinimumValueAStatics

/-!
# One-sided derivatives of the two-round minimiser at the regime boundary

At a critical/crossing boundary `a * (1 + d) = 1`, the minimiser has a kink in
`g` and `θ`: the critical branch has a nonzero derivative while the crossing
branch is locally constant (or, for `θ`, the branches reverse according to
whether `g` or `1 - a` is larger).  This file records those exact one-sided
derivatives.
-/

namespace SafeAgents.TwoRates

open Set

/-- At a regime boundary, the critical denominator is `1 / a`. -/
theorem boundary_one_add_twoRoundStockRoot_eq_div
    {a g θ : ℝ} (ha : 0 < a)
    (hbd : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) = 1) :
    1 + twoRoundStockRoot θ (g * (1 - a) ^ θ) = 1 / a := by
  rw [eq_div_iff ha.ne']
  simpa [mul_comm] using hbd

/-- At a regime boundary, the critical point equals the crossing point `a * R`. -/
theorem boundary_criticalPoint_eq_cross
    {a R g θ : ℝ} (ha : 0 < a)
    (hbd : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) = 1) :
    twoRoundStockCriticalPoint θ (g * (1 - a) ^ θ) R = a * R := by
  unfold twoRoundStockCriticalPoint
  rw [boundary_one_add_twoRoundStockRoot_eq_div ha hbd]
  field_simp [ha.ne']

/-- At a regime boundary, the piecewise minimiser takes the crossing value `a * R`. -/
theorem twoRoundMinimizer_eq_cross_at_boundary
    {a R g θ : ℝ} (ha : 0 < a)
    (hbd : a * (1 + twoRoundStockRoot θ (g * (1 - a) ^ θ)) = 1) :
    twoRoundMinimizer a R g θ = a * R := by
  rw [twoRoundMinimizer, if_pos (le_of_eq hbd)]
  exact boundary_criticalPoint_eq_cross ha hbd

/-- Differentiating the critical root `x ↦ (x * c ^ θ) ^ (θ + 1)⁻¹` at `g`. -/
theorem hasDerivAt_twoRoundStockRoot_mul_rpow
    {a g θ : ℝ} (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ) :
    HasDerivAt (fun x : ℝ => twoRoundStockRoot θ (x * (1 - a) ^ θ))
      (twoRoundStockRoot θ (g * (1 - a) ^ θ) / ((θ + 1) * g)) g := by
  have hc : 0 < (1 - a) ^ θ :=
    Real.rpow_pos_of_pos (sub_pos.mpr ha1) θ
  have hC : 0 < g * (1 - a) ^ θ := mul_pos hg hc
  have hq : θ + 1 ≠ 0 := by linarith
  have hbase : HasDerivAt (fun x : ℝ => x * (1 - a) ^ θ) ((1 - a) ^ θ) g := by
    simpa using (hasDerivAt_id g).mul_const ((1 - a) ^ θ)
  have hroot := hbase.rpow_const (p := (θ + 1)⁻¹) (Or.inl hC.ne')
  refine hroot.congr_deriv ?_
  unfold twoRoundStockRoot
  rw [Real.rpow_sub_one hC.ne']
  field_simp [hC.ne', hg.ne', hq]

end SafeAgents.TwoRates
