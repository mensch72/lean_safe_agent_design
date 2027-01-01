import Trial.Rules.RoughLatentApart

/-!
# Random finite block partitions

A latent value chooses the block map.  Conditional on that value, one error is
drawn independently for each block and every part inherits its block's error.
The finite mixture expectation is `randomBlockMean`.

The main exact identity is `randomBlock_variance_decomposition`: the second
moment about the mixed mean is the mixed within-partition variance plus the
variation of the conditional means.  If all conditional means agree, the
latter vanishes and conditional second-moment bounds average directly
(`RandomBlockLaws.square_of_conditional` and
`RandomBlockLaws.rare_of_conditional`).  Thus a fixed-partition block bound can
be applied after averaging over a random partition without assuming that the
partition itself is independent of the terminal value.
-/

namespace SafeAgents.Events.RandomBlocks

open SafeAgents SafeAgents.Constrained Finset

variable {J β Ξ Λ : Type} [Fintype β] [DecidableEq β] [Fintype Λ]

/-- The part errors induced by one error per block. -/
def inducedErrors (block : J → β) (θ : β → Ξ) : J → Ξ :=
  fun j => θ (block j)

/-- Expectation conditional on one realised block map. -/
def blockDrawMean (t : β → Finset Ξ) (w : β → Ξ → ℝ) (block : J → β)
    (f : (J → Ξ) → ℝ) : ℝ :=
  drawMean t w (fun θ => f (inducedErrors block θ))

/-- Expectation after drawing a latent partition and then its independent
block errors.  The terminal function may itself depend on the latent value. -/
def randomBlockMean (q : Λ → ℝ) (t : Λ → β → Finset Ξ)
    (w : Λ → β → Ξ → ℝ) (block : Λ → J → β)
    (f : Λ → (J → Ξ) → ℝ) : ℝ :=
  ∑ l, q l * blockDrawMean (t l) (w l) (block l) (f l)

/-- Chances for the latent value and for every conditional block product. -/
structure RandomBlockLaws (q : Λ → ℝ) (t : Λ → β → Finset Ξ)
    (w : Λ → β → Ξ → ℝ) : Prop where
  weights_nonneg : ∀ l, 0 ≤ q l
  weights_sum : ∑ l, q l = 1
  laws : ∀ l, w l ∈ lawsOf (t l)

variable {t : β → Finset Ξ} {w : β → Ξ → ℝ}

/-- Subtraction commutes with a finite product expectation. -/
theorem drawMean_sub (F G : (β → Ξ) → ℝ) :
    drawMean t w (fun θ => F θ - G θ) = drawMean t w F - drawMean t w G := by
  unfold drawMean
  simp only [mul_sub, Finset.sum_sub_distrib]

/-- The parallel-axis identity for one finite product law and an arbitrary
centre `a`. -/
theorem drawMean_sq_sub_eq (hw : w ∈ lawsOf t) (f : (β → Ξ) → ℝ) (a : ℝ) :
    drawMean t w (fun θ => (f θ - a) ^ 2) =
      drawMean t w (fun θ => (f θ - drawMean t w f) ^ 2) +
        (drawMean t w f - a) ^ 2 := by
  let m := drawMean t w f
  change drawMean t w (fun θ => (f θ - a) ^ 2) =
    drawMean t w (fun θ => (f θ - m) ^ 2) + (m - a) ^ 2
  have hcenter : drawMean t w (fun θ => f θ - m) = 0 := by
    rw [drawMean_sub, drawMean_const hw]
    exact sub_self m
  calc
    _ = drawMean t w (fun θ => (f θ - m) ^ 2 +
        (2 * (m - a) * (f θ - m) + (m - a) ^ 2)) := by
      apply drawMean_congr
      intro θ _
      ring
    _ = drawMean t w (fun θ => (f θ - m) ^ 2) +
        drawMean t w (fun θ => 2 * (m - a) * (f θ - m) + (m - a) ^ 2) := by
      rw [drawMean_add]
    _ = drawMean t w (fun θ => (f θ - m) ^ 2) + (m - a) ^ 2 := by
      rw [drawMean_add, drawMean_mul, drawMean_const hw, hcenter]
      ring

variable {q : Λ → ℝ} {t : Λ → β → Finset Ξ} {w : Λ → β → Ξ → ℝ}
  {block : Λ → J → β} {f : Λ → (J → Ξ) → ℝ}

/-- Second moments about an arbitrary common centre split into conditional
second moments about the conditional means and a between-partition term. -/
theorem randomBlock_sq_decomposition (hw : ∀ l, w l ∈ lawsOf (t l)) (M : ℝ) :
    randomBlockMean q t w block (fun l η => (f l η - M) ^ 2) =
      randomBlockMean q t w block (fun l η =>
        (f l η - blockDrawMean (t l) (w l) (block l) (f l)) ^ 2) +
      ∑ l, q l * (blockDrawMean (t l) (w l) (block l) (f l) - M) ^ 2 := by
  simp only [randomBlockMean]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [← mul_add]
  congr 1
  exact drawMean_sq_sub_eq (hw l) (fun θ => f l (inducedErrors (block l) θ)) M

/-- **Law of total variance for a random finite block partition.** -/
theorem randomBlock_variance_decomposition (hw : ∀ l, w l ∈ lawsOf (t l)) :
    randomBlockMean q t w block (fun l η =>
      (f l η - randomBlockMean q t w block f) ^ 2) =
    randomBlockMean q t w block (fun l η =>
      (f l η - blockDrawMean (t l) (w l) (block l) (f l)) ^ 2) +
    ∑ l, q l * (blockDrawMean (t l) (w l) (block l) (f l) -
      randomBlockMean q t w block f) ^ 2 :=
  randomBlock_sq_decomposition hw (randomBlockMean q t w block f)

namespace RandomBlockLaws

variable {q : Λ → ℝ} {t : Λ → β → Finset Ξ} {w : Λ → β → Ξ → ℝ}
  {block : Λ → J → β} {f : Λ → (J → Ξ) → ℝ}

/-- Conditional mean-rightness implies mean-rightness after mixing over the
random partition. -/
theorem randomBlockMean_eq (h : RandomBlockLaws q t w) {E₀ : ℝ}
    (hmean : ∀ l, blockDrawMean (t l) (w l) (block l) (f l) = E₀) :
    randomBlockMean q t w block f = E₀ := by
  unfold randomBlockMean
  calc
    _ = ∑ l, q l * E₀ := by
      apply Finset.sum_congr rfl
      intro l _
      rw [hmean l]
    _ = E₀ := by rw [← Finset.sum_mul, h.weights_sum, one_mul]

/-- When all conditional means agree, the between-partition variance is zero. -/
theorem between_eq_zero (h : RandomBlockLaws q t w) {E₀ : ℝ}
    (hmean : ∀ l, blockDrawMean (t l) (w l) (block l) (f l) = E₀) :
    ∑ l, q l * (blockDrawMean (t l) (w l) (block l) (f l) -
      randomBlockMean q t w block f) ^ 2 = 0 := by
  have hM := h.randomBlockMean_eq hmean
  apply Finset.sum_eq_zero
  intro l _
  rw [hmean l, hM, sub_self]
  ring

/-- Conditional second-moment bounds average over the random partition.  The
centre `E₀` is explicit; conditional mean-rightness is needed only to identify
it with the mixed mean, not for this numerical inequality. -/
theorem square_of_conditional (h : RandomBlockLaws q t w) {E₀ : ℝ} {v : Λ → ℝ}
    (hsquare : ∀ l, drawMean (t l) (w l) (fun θ =>
      (f l (inducedErrors (block l) θ) - E₀) ^ 2) ≤ v l) :
    randomBlockMean q t w block (fun l η => (f l η - E₀) ^ 2) ≤
      ∑ l, q l * v l := by
  simp only [randomBlockMean, blockDrawMean]
  apply Finset.sum_le_sum
  intro l _
  exact mul_le_mul_of_nonneg_left (hsquare l) (h.weights_nonneg l)

/-- Chebyshev's inequality for one finite product law, with an explicit centre
and second-moment bound. -/
theorem drawMean_rare_of_square {t : β → Finset Ξ} {w : β → Ξ → ℝ}
    (hw : w ∈ lawsOf t) {g : (β → Ξ) → ℝ} {E₀ v a : ℝ} (ha : 0 < a)
    (hsquare : drawMean t w (fun θ => (g θ - E₀) ^ 2) ≤ v) :
    drawMean t w (fun θ => if E₀ + a ≤ g θ then 1 else 0) ≤ v / a ^ 2 := by
  have hpoint : drawMean t w (fun θ => if E₀ + a ≤ g θ then 1 else 0) ≤
      drawMean t w fun θ => (a ^ 2)⁻¹ * (g θ - E₀) ^ 2 := by
    refine drawMean_mono hw fun θ _ => ?_
    split_ifs with hθ
    · rw [← div_eq_inv_mul, one_le_div (by positivity)]
      exact pow_le_pow_left₀ ha.le (by linarith) 2
    · positivity
  rw [drawMean_mul] at hpoint
  refine hpoint.trans ?_
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hsquare (by positivity)

/-- **Rare-event bound for a random block partition.**  Conditional bounds are
averaged with the latent weights, then divided by `a²`. -/
theorem rare_of_conditional (h : RandomBlockLaws q t w) {E₀ : ℝ} {v : Λ → ℝ}
    {a : ℝ} (ha : 0 < a)
    (hsquare : ∀ l, drawMean (t l) (w l) (fun θ =>
      (f l (inducedErrors (block l) θ) - E₀) ^ 2) ≤ v l) :
    randomBlockMean q t w block
      (fun l η => if E₀ + a ≤ f l η then 1 else 0) ≤
        (∑ l, q l * v l) / a ^ 2 := by
  calc
    _ ≤ ∑ l, q l * (v l / a ^ 2) := by
      simp only [randomBlockMean, blockDrawMean]
      apply Finset.sum_le_sum
      intro l _
      exact mul_le_mul_of_nonneg_left
        (drawMean_rare_of_square (h.laws l) ha (hsquare l)) (h.weights_nonneg l)
    _ = (∑ l, q l * v l) / a ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro l _
      ring

/-- With one constant conditional bound, the latent weights sum it to that
same bound. -/
theorem square_of_conditional_const (h : RandomBlockLaws q t w) {E₀ v : ℝ}
    (hsquare : ∀ l, drawMean (t l) (w l) (fun θ =>
      (f l (inducedErrors (block l) θ) - E₀) ^ 2) ≤ v) :
    randomBlockMean q t w block (fun l η => (f l η - E₀) ^ 2) ≤ v := by
  refine (h.square_of_conditional hsquare).trans_eq ?_
  rw [← Finset.sum_mul, h.weights_sum, one_mul]

/-- Constant conditional bound for the mixed rare-event chance. -/
theorem rare_of_conditional_const (h : RandomBlockLaws q t w) {E₀ v a : ℝ}
    (ha : 0 < a)
    (hsquare : ∀ l, drawMean (t l) (w l) (fun θ =>
      (f l (inducedErrors (block l) θ) - E₀) ^ 2) ≤ v) :
    randomBlockMean q t w block
      (fun l η => if E₀ + a ≤ f l η then 1 else 0) ≤ v / a ^ 2 := by
  refine (h.rare_of_conditional ha hsquare).trans_eq ?_
  rw [← Finset.sum_mul, h.weights_sum, one_mul]

end RandomBlockLaws

end SafeAgents.Events.RandomBlocks
