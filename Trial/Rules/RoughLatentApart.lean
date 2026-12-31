import Trial.Rules.RoughApart

/-!
# Independent errors conditional on a finite latent shock

`LatentApart` mixes finitely many `Apart` models.  Conditional on the latent
value `l`, the errors are independent and the common model `E₀` is right on
average.  The latent value itself is drawn once, with weights `q`; consequently
errors in different conditional models need not be independent unconditionally.

The main bounds are `LatentApart.square_drawn` and `LatentApart.rare_drawn`.
They are weighted versions of the corresponding `Apart` bounds.  In particular,
conditional mean-rightness is essential: the separate common-shock construction
in `CommonShock.lean` has only unconditional mean-rightness and quadratic error.
-/

namespace SafeAgents.Events

open Hierarchy Constrained Finset

variable {H A Ar ι J Ξ Λ : Type} {St : ι → Type}

section LatentDraws

variable [Fintype Λ] [Fintype J] [DecidableEq J]

/-- The mean after drawing a latent value with weights `q` and then drawing
independent part errors from the conditional law `(t l, w l)`. -/
def latentMean (q : Λ → ℝ) (t : Λ → J → Finset Ξ) (w : Λ → J → Ξ → ℝ)
    (F : Λ → (J → Ξ) → ℝ) : ℝ :=
  ∑ l, q l * drawMean (t l) (w l) (F l)

/-- A finite mixture of independent-error models, all centred at the same
model `E₀`.  The weights are chances, and each conditional model is an `Apart`.
The conditional supports, weights and error laws may all depend on `l`. -/
structure LatentApart [Preorder J] (N : OpenHier H A Ar ι St) (q : Λ → ℝ)
    (t : Λ → J → Finset Ξ) (w : Λ → J → Ξ → ℝ) (part : Sit ι St → J)
    (L : Λ → Ξ → Events ι St) (E₀ : Events ι St) (n : Sit ι St → ℕ) : Prop where
  /-- Every latent weight is nonnegative. -/
  weights_nonneg : ∀ l, 0 ≤ q l
  /-- The latent weights sum to one. -/
  weights_sum : ∑ l, q l = 1
  /-- Conditional on each latent value, the part errors are independent and
  mean-right relative to the common model. -/
  apart : ∀ l, Apart N (t l) (w l) part (L l) E₀ n

variable {N : OpenHier H A Ar ι St} {q : Λ → ℝ} {t : Λ → J → Finset Ξ}
  {w : Λ → J → Ξ → ℝ} {part : Sit ι St → J} {L : Λ → Ξ → Events ι St}
  {E₀ : Events ι St} {n : Sit ι St → ℕ}

/-- Conditional mean-rightness implies mean-rightness after mixing over the
latent value. -/
theorem LatentApart.mean_drawn [Preorder J] [DecidableEq Ξ]
    (h : LatentApart N q t w part L E₀ n) (e : Sit ι St → ℝ)
    (s : Sit ι St) (past : List (Sit ι St)) :
    latentMean q t w (fun l θ => N.endIn (drawn part (L l) θ) n e s past) =
      N.endIn E₀ n e s past := by
  unfold latentMean
  calc
    _ = ∑ l, q l * N.endIn E₀ n e s past := by
      apply Finset.sum_congr rfl
      intro l _
      exact congrArg (fun x => q l * x) ((h.apart l).mean_drawn e s past)
    _ = N.endIn E₀ n e s past := by
      rw [← Finset.sum_mul, h.weights_sum, one_mul]

/-- **Conditional independence gives the weighted `n * c(l)^2` bound.**
If, conditional on `l`, every one-step discrepancy is at most `c l`, then the
mean square over the latent value and the subsequent independent draws is at
most the latent mean of `n s * c l ^ 2`. -/
theorem LatentApart.square_drawn [Preorder J] [DecidableEq Ξ]
    (h : LatentApart N q t w part L E₀ n) (e : Sit ι St → ℝ) {c : Λ → ℝ}
    (hc : ∀ l past s, N.ended s = false → ∀ x ∈ t l (part s),
      |Meas.expect (L l x past s) (fun s' => N.endIn E₀ n e s' (s :: past)) -
        Meas.expect (E₀ past s) fun s' => N.endIn E₀ n e s' (s :: past)| ≤ c l)
    (s : Sit ι St) (past : List (Sit ι St)) :
    latentMean q t w (fun l θ =>
      (N.endIn (drawn part (L l) θ) n e s past - N.endIn E₀ n e s past) ^ 2) ≤
        ∑ l, q l * (n s * c l ^ 2) := by
  unfold latentMean
  apply Finset.sum_le_sum
  intro l _
  exact mul_le_mul_of_nonneg_left
    ((h.apart l).square_drawn e (hc l) s past) (h.weights_nonneg l)

/-- **The weighted rare-event bound.**  For `a > 0`, the mixed chance that a
single drawn world exceeds the common model by at least `a` is at most the
latent mean of `n s * c l ^ 2`, divided by `a ^ 2`. -/
theorem LatentApart.rare_drawn [Preorder J] [DecidableEq Ξ]
    (h : LatentApart N q t w part L E₀ n) (e : Sit ι St → ℝ) {c : Λ → ℝ}
    (hc : ∀ l past s, N.ended s = false → ∀ x ∈ t l (part s),
      |Meas.expect (L l x past s) (fun s' => N.endIn E₀ n e s' (s :: past)) -
        Meas.expect (E₀ past s) fun s' => N.endIn E₀ n e s' (s :: past)| ≤ c l)
    {a : ℝ} (ha : 0 < a) (s : Sit ι St) (past : List (Sit ι St)) :
    latentMean q t w (fun l θ =>
      if N.endIn E₀ n e s past + a ≤ N.endIn (drawn part (L l) θ) n e s past
      then 1 else 0) ≤ (∑ l, q l * (n s * c l ^ 2)) / a ^ 2 := by
  calc
    _ ≤ ∑ l, q l * (n s * c l ^ 2 / a ^ 2) := by
      unfold latentMean
      apply Finset.sum_le_sum
      intro l _
      exact mul_le_mul_of_nonneg_left
        ((h.apart l).rare_drawn e (hc l) ha s past) (h.weights_nonneg l)
    _ = (∑ l, q l * (n s * c l ^ 2)) / a ^ 2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro l _
      ring

/-- With one common step bound `c`, the latent mean-square bound simplifies to
`n s * c ^ 2`; the latent weights sum to one. -/
theorem LatentApart.square_drawn_const [Preorder J] [DecidableEq Ξ]
    (h : LatentApart N q t w part L E₀ n) (e : Sit ι St → ℝ) {c : ℝ}
    (hc : ∀ l past s, N.ended s = false → ∀ x ∈ t l (part s),
      |Meas.expect (L l x past s) (fun s' => N.endIn E₀ n e s' (s :: past)) -
        Meas.expect (E₀ past s) fun s' => N.endIn E₀ n e s' (s :: past)| ≤ c)
    (s : Sit ι St) (past : List (Sit ι St)) :
    latentMean q t w (fun l θ =>
      (N.endIn (drawn part (L l) θ) n e s past - N.endIn E₀ n e s past) ^ 2) ≤
        n s * c ^ 2 := by
  refine (h.square_drawn e (c := fun _ => c) hc s past).trans_eq ?_
  rw [← Finset.sum_mul, h.weights_sum, one_mul]

/-- With one common step bound `c`, the mixed rare-event bound simplifies to
`n s * c ^ 2 / a ^ 2`. -/
theorem LatentApart.rare_drawn_const [Preorder J] [DecidableEq Ξ]
    (h : LatentApart N q t w part L E₀ n) (e : Sit ι St → ℝ) {c : ℝ}
    (hc : ∀ l past s, N.ended s = false → ∀ x ∈ t l (part s),
      |Meas.expect (L l x past s) (fun s' => N.endIn E₀ n e s' (s :: past)) -
        Meas.expect (E₀ past s) fun s' => N.endIn E₀ n e s' (s :: past)| ≤ c)
    {a : ℝ} (ha : 0 < a) (s : Sit ι St) (past : List (Sit ι St)) :
    latentMean q t w (fun l θ =>
      if N.endIn E₀ n e s past + a ≤ N.endIn (drawn part (L l) θ) n e s past
      then 1 else 0) ≤ n s * c ^ 2 / a ^ 2 := by
  refine (h.rare_drawn e (c := fun _ => c) hc ha s past).trans_eq ?_
  rw [← Finset.sum_mul, h.weights_sum, one_mul]

end LatentDraws

end SafeAgents.Events
