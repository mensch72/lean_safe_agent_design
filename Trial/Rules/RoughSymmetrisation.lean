import Trial.Rules.RoughBoundedDifferences
import Trial.Rules.RoughBernstein

/-!
# Symmetrisation by two independent finite draws

The nested expectation `independentCopyMean` is the expectation over two
independent copies of the same finite product law.  This file records the
algebraic identities obtained by expanding a difference of the two copies.
-/

namespace SafeAgents.Events.Symmetrisation

open SafeAgents SafeAgents.Constrained Finset

variable {J Ξ : Type} [Fintype J] [DecidableEq J]
variable {t : J → Finset Ξ} {w : J → Ξ → ℝ}

/-- Expectation of a function of two independent copies of the finite draw. -/
def independentCopyMean (t : J → Finset Ξ) (w : J → Ξ → ℝ)
    (F : (J → Ξ) → (J → Ξ) → ℝ) : ℝ :=
  drawMean t w (fun θ => drawMean t w (fun η => F θ η))

/-- Congruence for the two-copy expectation. -/
theorem independentCopyMean_congr {F G : (J → Ξ) → (J → Ξ) → ℝ}
    (h : ∀ θ η, F θ η = G θ η) :
    independentCopyMean t w F = independentCopyMean t w G := by
  unfold independentCopyMean
  apply drawMean_congr
  intro θ _
  apply drawMean_congr
  intro η _
  exact h θ η

/-- The two-copy expectation of a constant is that constant. -/
theorem independentCopyMean_const (hw : w ∈ lawsOf t) (c : ℝ) :
    independentCopyMean t w (fun _ _ => c) = c := by
  unfold independentCopyMean
  simp only [drawMean_const hw]

/-- Addition commutes with the two-copy expectation. -/
theorem independentCopyMean_add (F G : (J → Ξ) → (J → Ξ) → ℝ) :
    independentCopyMean t w (fun θ η => F θ η + G θ η) =
      independentCopyMean t w F + independentCopyMean t w G := by
  unfold independentCopyMean
  simp only [drawMean_add]

/-- Subtraction commutes with the two-copy expectation. -/
theorem independentCopyMean_sub (F G : (J → Ξ) → (J → Ξ) → ℝ) :
    independentCopyMean t w (fun θ η => F θ η - G θ η) =
      independentCopyMean t w F - independentCopyMean t w G := by
  unfold independentCopyMean
  simp only [SafeAgents.Events.BlockProduct.drawMean_sub]

/-- A constant factor on the left commutes with the two-copy expectation. -/
theorem independentCopyMean_mul_left (c : ℝ) (F : (J → Ξ) → (J → Ξ) → ℝ) :
    independentCopyMean t w (fun θ η => c * F θ η) =
      c * independentCopyMean t w F := by
  unfold independentCopyMean
  simp only [drawMean_mul]

/-- A constant factor on the right commutes with the two-copy expectation. -/
theorem independentCopyMean_mul_right (c : ℝ) (F : (J → Ξ) → (J → Ξ) → ℝ) :
    independentCopyMean t w (fun θ η => F θ η * c) =
      independentCopyMean t w F * c := by
  calc
    _ = independentCopyMean t w (fun θ η => c * F θ η) := by
      apply independentCopyMean_congr
      intro θ η
      ring
    _ = c * independentCopyMean t w F := independentCopyMean_mul_left c F
    _ = independentCopyMean t w F * c := mul_comm _ _

/-- The first marginal of the two-copy expectation is the original mean. -/
theorem independentCopyMean_fst (hw : w ∈ lawsOf t) (f : (J → Ξ) → ℝ) :
    independentCopyMean t w (fun θ _ => f θ) = drawMean t w f := by
  unfold independentCopyMean
  simp only [drawMean_const hw]

/-- The second marginal of the two-copy expectation is the original mean. -/
theorem independentCopyMean_snd (hw : w ∈ lawsOf t) (f : (J → Ξ) → ℝ) :
    independentCopyMean t w (fun _ η => f η) = drawMean t w f := by
  unfold independentCopyMean
  simp only [drawMean_const hw]

/-- A product of a function of the first copy and a function of the second
copy factorises. -/
theorem independentCopyMean_mul (F G : (J → Ξ) → ℝ) :
    independentCopyMean t w (fun θ η => F θ * G η) =
      drawMean t w F * drawMean t w G := by
  unfold independentCopyMean
  calc
    drawMean t w (fun θ => drawMean t w (fun η => F θ * G η)) =
        drawMean t w (fun θ => F θ * drawMean t w G) := by
      apply drawMean_congr
      intro θ _
      exact drawMean_mul _ _
    _ = drawMean t w (fun θ => drawMean t w G * F θ) := by
      apply drawMean_congr
      intro θ _
      ring
    _ = drawMean t w G * drawMean t w F := drawMean_mul _ _
    _ = drawMean t w F * drawMean t w G := mul_comm _ _

/-- Monotonicity of the two-copy expectation on the supported draws. -/
theorem independentCopyMean_mono (hw : w ∈ lawsOf t)
    {F G : (J → Ξ) → (J → Ξ) → ℝ}
    (h : ∀ θ ∈ Fintype.piFinset t, ∀ η ∈ Fintype.piFinset t, F θ η ≤ G θ η) :
    independentCopyMean t w F ≤ independentCopyMean t w G := by
  unfold independentCopyMean
  apply drawMean_mono hw
  intro θ hθ
  apply drawMean_mono hw
  intro η hη
  exact h θ hθ η hη

/-- Centring a function makes its finite-product mean zero. -/
theorem drawMean_centered (hw : w ∈ lawsOf t) (f : (J → Ξ) → ℝ) :
    drawMean t w (fun θ => f θ - drawMean t w f) = 0 := by
  rw [SafeAgents.Events.BlockProduct.drawMean_sub, drawMean_const hw, sub_self]

/-- **Symmetrised variance identity.**  The variance is one half of the
expected squared difference of two independent copies. -/
theorem drawMean_variance_eq_half_independentCopyMean_sq_sub
    (hw : w ∈ lawsOf t) (f : (J → Ξ) → ℝ) :
    drawMean t w (fun θ => (f θ - drawMean t w f) ^ 2) =
      (1 / 2 : ℝ) * independentCopyMean t w (fun θ η => (f θ - f η) ^ 2) := by
  let m := drawMean t w f
  have hcenter : drawMean t w (fun θ => f θ - m) = 0 := by
    dsimp [m]
    exact drawMean_centered hw f
  have hcross : independentCopyMean t w
      (fun θ η => (f θ - m) * (f η - m)) = 0 := by
    rw [independentCopyMean_mul, hcenter, zero_mul]
  have hexpand : (fun θ η => (f θ - f η) ^ 2) =
      (fun θ η => (f θ - m) ^ 2 + (f η - m) ^ 2 -
        2 * ((f θ - m) * (f η - m))) := by
    funext θ η
    dsimp [m]
    ring
  rw [hexpand]
  rw [independentCopyMean_sub, independentCopyMean_add]
  rw [independentCopyMean_mul_left]
  have hfirst : independentCopyMean t w (fun θ _ => (f θ - m) ^ 2) =
      drawMean t w (fun θ => (f θ - m) ^ 2) := independentCopyMean_fst hw _
  have hsecond : independentCopyMean t w (fun _ η => (f η - m) ^ 2) =
      drawMean t w (fun η => (f η - m) ^ 2) := independentCopyMean_snd hw _
  rw [hfirst, hsecond, hcross]
  dsimp [m]
  ring

/-- The two independent copies may be interchanged. -/
theorem independentCopyMean_comm (F : (J → Ξ) → (J → Ξ) → ℝ) :
    independentCopyMean t w F = independentCopyMean t w (fun θ η => F η θ) := by
  classical
  unfold independentCopyMean drawMean
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro θ _
  apply Finset.sum_congr rfl
  intro η _
  ring

/-- The exponential of a difference of independent copies factorises into
centered one-copy exponential moments. -/
theorem independentCopyMean_exp_sub (f : (J → Ξ) → ℝ) (lam : ℝ) :
    independentCopyMean t w (fun θ η => Real.exp (lam * (f θ - f η))) =
      drawMean t w (fun θ => Real.exp (lam * (f θ - drawMean t w f))) *
        drawMean t w (fun η => Real.exp ((-lam) * (f η - drawMean t w f))) := by
  have hexpand : (fun θ η => Real.exp (lam * (f θ - f η))) =
      (fun θ η => Real.exp (lam * (f θ - drawMean t w f)) *
        Real.exp ((-lam) * (f η - drawMean t w f))) := by
    funext θ η
    calc
      Real.exp (lam * (f θ - f η)) =
          Real.exp (lam * (f θ - drawMean t w f) +
            (-lam) * (f η - drawMean t w f)) := by
        congr 1
        ring
      _ = _ := Real.exp_add _ _
  rw [hexpand]
  exact independentCopyMean_mul _ _

/-- The two-copy mean of the affine function `1 + lam * (f θ - f η)` is one. -/
theorem independentCopyMean_one_add_mul_sub (hw : w ∈ lawsOf t)
    (f : (J → Ξ) → ℝ) (lam : ℝ) :
    independentCopyMean t w (fun θ η => 1 + lam * (f θ - f η)) = 1 := by
  rw [independentCopyMean_add, independentCopyMean_const hw,
    independentCopyMean_mul_left, independentCopyMean_sub,
    independentCopyMean_fst hw, independentCopyMean_snd hw]
  ring

/-- The symmetrised exponential moment is at least one. -/
theorem one_le_independentCopyMean_exp_sub (hw : w ∈ lawsOf t)
    (f : (J → Ξ) → ℝ) (lam : ℝ) :
    1 ≤ independentCopyMean t w (fun θ η => Real.exp (lam * (f θ - f η))) := by
  have h := independentCopyMean_mono (t := t) (w := w) hw
    (F := fun θ η => 1 + lam * (f θ - f η))
    (G := fun θ η => Real.exp (lam * (f θ - f η))) (by
      intro θ _ η _
      simpa [add_comm] using Real.add_one_le_exp (lam * (f θ - f η)))
  rwa [independentCopyMean_one_add_mul_sub hw f lam] at h

/-- The product of the centered MGFs at `lam` and `-lam` is at least one. -/
theorem one_le_centered_exp_mul_centered_exp_neg (hw : w ∈ lawsOf t)
    (f : (J → Ξ) → ℝ) (lam : ℝ) :
    1 ≤ drawMean t w (fun θ => Real.exp (lam * (f θ - drawMean t w f))) *
      drawMean t w (fun η => Real.exp ((-lam) * (f η - drawMean t w f))) := by
  rw [← independentCopyMean_exp_sub (t := t) (w := w) f lam]
  exact one_le_independentCopyMean_exp_sub hw f lam

/-- A finite-product exponential moment is nonnegative. -/
theorem drawMean_exp_nonneg (hw : w ∈ lawsOf t) (g : (J → Ξ) → ℝ) :
    0 ≤ drawMean t w (fun θ => Real.exp (g θ)) := by
  have h := drawMean_mono (t := t) (w := w) hw
    (F := fun _ => (0 : ℝ)) (G := fun θ => Real.exp (g θ)) (by
      intro θ _
      exact (Real.exp_pos _).le)
  rwa [drawMean_const hw] at h

/-- A centered exponential moment is at least one, by `1 + x ≤ exp x`. -/
theorem one_le_drawMean_centered_exp (hw : w ∈ lawsOf t)
    (f : (J → Ξ) → ℝ) (lam : ℝ) :
    1 ≤ drawMean t w (fun θ => Real.exp (lam * (f θ - drawMean t w f))) := by
  have h := drawMean_mono (t := t) (w := w) hw
    (F := fun θ => 1 + lam * (f θ - drawMean t w f))
    (G := fun θ => Real.exp (lam * (f θ - drawMean t w f))) (by
      intro θ _
      simpa [add_comm] using Real.add_one_le_exp (lam * (f θ - drawMean t w f)))
  have haffine : drawMean t w
      (fun θ => 1 + lam * (f θ - drawMean t w f)) = 1 := by
    rw [drawMean_add, drawMean_const hw, drawMean_mul, drawMean_centered hw]
    ring
  rwa [haffine] at h

/-- **Symmetrisation reduces a centered MGF bound to a two-copy bound.**
The centered MGF at `lam` is at most the exponential moment of the difference
of two independent copies. -/
theorem centered_exp_le_independentCopyMean_exp_sub (hw : w ∈ lawsOf t)
    (f : (J → Ξ) → ℝ) (lam : ℝ) :
    drawMean t w (fun θ => Real.exp (lam * (f θ - drawMean t w f))) ≤
      independentCopyMean t w (fun θ η => Real.exp (lam * (f θ - f η))) := by
  have hneg : 1 ≤ drawMean t w
      (fun η => Real.exp ((-lam) * (f η - drawMean t w f))) :=
    one_le_drawMean_centered_exp hw f (-lam)
  have hnonneg : 0 ≤ drawMean t w
      (fun θ => Real.exp (lam * (f θ - drawMean t w f))) :=
    drawMean_exp_nonneg hw _
  calc
    drawMean t w (fun θ => Real.exp (lam * (f θ - drawMean t w f))) =
        drawMean t w (fun θ => Real.exp (lam * (f θ - drawMean t w f))) * 1 :=
      (mul_one _).symm
    _ ≤ drawMean t w (fun θ => Real.exp (lam * (f θ - drawMean t w f))) *
        drawMean t w (fun η => Real.exp ((-lam) * (f η - drawMean t w f))) :=
      mul_le_mul_of_nonneg_left hneg hnonneg
    _ = independentCopyMean t w (fun θ η => Real.exp (lam * (f θ - f η))) :=
      (independentCopyMean_exp_sub (t := t) (w := w) f lam).symm

/-- Any upper bound for the symmetrised exponential moment gives the same
upper bound for the direct centered exponential moment. -/
theorem drawMean_centered_exp_le_of_independentCopyMean_exp_le
    (hw : w ∈ lawsOf t) (f : (J → Ξ) → ℝ) (lam : ℝ) {B : ℝ}
    (h : independentCopyMean t w (fun θ η => Real.exp (lam * (f θ - f η))) ≤ B) :
    drawMean t w (fun θ => Real.exp (lam * (f θ - drawMean t w f))) ≤ B :=
  (centered_exp_le_independentCopyMean_exp_sub hw f lam).trans h

end SafeAgents.Events.Symmetrisation
