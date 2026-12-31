import Trial.Rules.WideOwnNearTie

/-!
# Explicit gap estimates for the scalar own-level equation

The fixed-point residual of `OwnGridCounter.F` factors as
`-(p - 1/2)^2 * (p - 3/4)`.  Thus the root `3/4` has a linear stability
estimate away from the double root `1/2`, while the estimate at `1/2` is
naturally quadratic in the root error.  All constants below are explicit.
-/

namespace SafeAgents.OwnGridCounter

/-- A uniform additive perturbation of a scalar own-level equation. -/
def UniformError (f g : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ p, |g p - f p| ≤ ε

/-- The residual of the own-level fixed-point equation, in factored form. -/
theorem F_sub_self (p : ℝ) :
    F p - p = -((p - 1 / 2) ^ 2 * (p - 3 / 4)) := by
  unfold F
  ring

/-- The absolute residual is the squared distance from the double root times
the distance from the simple root. -/
theorem abs_F_sub_self (p : ℝ) :
    |F p - p| = (p - 1 / 2) ^ 2 * |p - 3 / 4| := by
  rw [F_sub_self, abs_neg, abs_mul, abs_pow, sq_abs]

/-- The scalar own-level equation has exactly the two expected solutions. -/
theorem fixed_point_iff (p : ℝ) : F p = p ↔ p = 1 / 2 ∨ p = 3 / 4 := by
  constructor
  · intro h
    have hfactor : (p - 1 / 2) ^ 2 * (p - 3 / 4) = 0 := by
      have h' := F_sub_self p
      rw [h, sub_self] at h'
      exact neg_eq_zero.mp h'.symm
    rcases mul_eq_zero.mp hfactor with hlow | hhigh
    · left
      have hs : p - 1 / 2 = 0 := (sq_eq_zero_iff).1 hlow
      linarith
    · right
      linarith
  · rintro (rfl | rfl) <;> norm_num [F]

/-- A residual gap `δ * |p-r| ≤ |f p-p|` turns a residual error `ε` into
the root error `ε / δ`. -/
theorem abs_sub_le_of_residual_gap {f : ℝ → ℝ} {r p ε δ : ℝ}
    (hδ : 0 < δ) (hgap : δ * |p - r| ≤ |f p - p|)
    (herr : |f p - p| ≤ ε) : |p - r| ≤ ε / δ := by
  apply (le_div_iff₀ hδ).2
  simpa [mul_comm] using hgap.trans herr

/-- A uniform equation perturbation `ε` and a residual gap `δ` give the
fixed-point error bound `ε / δ`, with constant one. -/
theorem abs_sub_le_of_perturbed_fixed {f g : ℝ → ℝ} {r p ε δ : ℝ}
    (hδ : 0 < δ) (hfix : g p = p) (hgap : δ * |p - r| ≤ |f p - p|)
    (herr : UniformError f g ε) : |p - r| ≤ ε / δ := by
  apply abs_sub_le_of_residual_gap hδ hgap
  have heq : f p - p = -(g p - f p) := by
    rw [hfix]
    ring
  rw [heq, abs_neg]
  exact herr p

/-- **Explicit stability at the simple root.** If `p` stays at least `δ`
away from the double root `1/2` and its residual is at most `ε`, then its
distance from `3/4` is at most `ε / δ^2`. -/
theorem high_root_error_of_gap {p ε δ : ℝ} (hδ : 0 < δ)
    (hgap : δ ≤ |p - 1 / 2|) (herr : |F p - p| ≤ ε) :
    |p - 3 / 4| ≤ ε / δ ^ 2 := by
  have hfactor : 0 ≤ (|p - 1 / 2| - δ) * (|p - 1 / 2| + δ) :=
    mul_nonneg (sub_nonneg.mpr hgap) (add_nonneg (abs_nonneg _) hδ.le)
  have hsquare : δ ^ 2 ≤ (p - 1 / 2) ^ 2 := by
    have habs := sq_abs (p - 1 / 2)
    nlinarith
  have hgap' : δ ^ 2 * |p - 3 / 4| ≤ |F p - p| := by
    rw [abs_F_sub_self]
    exact mul_le_mul_of_nonneg_right hsquare (abs_nonneg _)
  exact abs_sub_le_of_residual_gap (pow_pos hδ 2) hgap' herr

/-- On the whole region `p ≥ 5/8`, the simple-root error is at most `64 ε`. -/
theorem high_root_error_64 {p ε : ℝ} (hp : 5 / 8 ≤ p)
    (herr : |F p - p| ≤ ε) : |p - 3 / 4| ≤ 64 * ε := by
  have hgap : (1 / 8 : ℝ) ≤ |p - 1 / 2| := by
    rw [abs_of_nonneg (by linarith : 0 ≤ p - 1 / 2)]
    linarith
  have h := high_root_error_of_gap (p := p) (ε := ε) (δ := 1 / 8)
    (by norm_num) hgap herr
  calc
    |p - 3 / 4| ≤ ε / (1 / 8 : ℝ) ^ 2 := h
    _ = 64 * ε := by ring

/-- The same simple-root bound for a perturbed fixed-point equation `g p = p`,
when `g` differs from `F` by at most `ε` uniformly. -/
theorem high_root_error_of_perturbed {g : ℝ → ℝ} {p ε δ : ℝ}
    (hδ : 0 < δ) (hgap : δ ≤ |p - 1 / 2|) (hfix : g p = p)
    (herr : UniformError F g ε) : |p - 3 / 4| ≤ ε / δ ^ 2 := by
  apply high_root_error_of_gap hδ hgap
  have heq : F p - p = -(g p - F p) := by
    rw [hfix]
    ring
  rw [heq, abs_neg]
  exact herr p

/-- **Quadratic stability at the double root.** If `p` stays at least `δ`
away from `3/4` and its residual is at most `ε`, then the squared distance
from `1/2` is at most `ε / δ`. -/
theorem low_root_sq_error_of_gap {p ε δ : ℝ} (hδ : 0 < δ)
    (hgap : δ ≤ |p - 3 / 4|) (herr : |F p - p| ≤ ε) :
    |p - 1 / 2| ^ 2 ≤ ε / δ := by
  have hgap' : δ * |p - 1 / 2| ^ 2 ≤ |F p - p| := by
    rw [abs_F_sub_self]
    calc
      δ * |p - 1 / 2| ^ 2 = (p - 1 / 2) ^ 2 * δ := by rw [sq_abs]; ring
      _ ≤ (p - 1 / 2) ^ 2 * |p - 3 / 4| :=
        mul_le_mul_of_nonneg_left hgap (sq_nonneg _)
  apply (le_div_iff₀ hδ).2
  simpa [mul_comm] using hgap'.trans herr

/-- On `p ≤ 5/8`, the squared error at the double root is at most `8 ε`.
In particular, the natural root-error scale is `sqrt ε`, not `ε`. -/
theorem low_root_sq_error_8 {p ε : ℝ} (hp : p ≤ 5 / 8)
    (herr : |F p - p| ≤ ε) : |p - 1 / 2| ^ 2 ≤ 8 * ε := by
  have hgap : (1 / 8 : ℝ) ≤ |p - 3 / 4| := by
    rw [abs_of_nonpos (by linarith : p - 3 / 4 ≤ 0)]
    linarith
  have h := low_root_sq_error_of_gap (p := p) (ε := ε) (δ := 1 / 8)
    (by norm_num) hgap herr
  calc
    |p - 1 / 2| ^ 2 ≤ ε / (1 / 8 : ℝ) := h
    _ = 8 * ε := by ring

/-- The metric on Boolean probability laws is exactly the distance between
their coordinates of `true`. -/
theorem dist_eq_coord (q q' : Choice) : dist q q' = |coord q - coord q'| := by
  rw [Subtype.dist_eq]
  apply le_antisymm
  · rw [dist_pi_le_iff (by norm_num)]
    intro b
    cases b
    · rw [coord_false, coord_false, Real.dist_eq]
      have heq : (1 - coord q) - (1 - coord q') = -(coord q - coord q') := by ring
      rw [heq, abs_neg]
    · simp [coord, Real.dist_eq]
  · calc
      |coord q - coord q'| = dist (q.1 true) (q'.1 true) := (Real.dist_eq _ _).symm
      _ ≤ dist (q.1) (q'.1) := dist_le_pi_dist _ _ true

/-- A perturbed own-level solution staying away from the double root is close
to the continuum behaviour `high`, with the explicit bound `η / δ^2`. -/
theorem dist_high_of_perturbed {g : ℝ → ℝ} {q : Choice} {η δ : ℝ}
    (hδ : 0 < δ) (hgap : δ ≤ |coord q - 1 / 2|)
    (hfix : g (coord q) = coord q) (herr : UniformError F g η) :
    dist q high ≤ η / δ ^ 2 := by
  rw [dist_eq_coord, coord_high]
  exact high_root_error_of_perturbed hδ hgap hfix herr

/-- **Continuum pick and explicit perturbed-solution error bound.** The
continuum pick is uniquely `high`; any solution of an `η`-perturbed own-level
equation whose coordinate stays `δ` away from `1/2` is within `η / δ^2` of
that pick.  In particular, this applies to a grid pick satisfying these
solution and gap hypotheses. -/
theorem picked_continuum_high_and_perturbed_solution_close
    {g : ℝ → ℝ} {q : Choice} {ε η δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hgap : δ ≤ |coord q - 1 / 2|) (hfix : g (coord q) = coord q)
    (herr : UniformError F g η) :
    (∀ q', Picked ε 0 q' ↔ q' = high) ∧ dist q high ≤ η / δ ^ 2 :=
  ⟨picked_continuum hε, dist_high_of_perturbed hδ hgap hfix herr⟩

end SafeAgents.OwnGridCounter
