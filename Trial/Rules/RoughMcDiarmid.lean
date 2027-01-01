import Trial.Rules.RoughBoundedDifferences
import Trial.Rules.RoughAzuma

/-!
# The direct McDiarmid exponential-moment bound
-/

namespace SafeAgents.Events.McDiarmid

open SafeAgents SafeAgents.Constrained Finset
open SafeAgents.Events.RangeBounds
open SafeAgents.Events.BlockProduct
open MeasureTheory ProbabilityTheory

set_option linter.style.haveILetI false

variable {Ξ : Type}

/-- A centered finite-law random variable supported in `[a, b]` has MGF at most
`exp (lam^2 * (b - a)^2 / 8)`.  This is Hoeffding's lemma for the project's
finitely supported measures. -/
theorem expect_exp_le_of_mem_Icc_centered {α : Type} {μ : Meas ℝ α}
    (hμ : Meas.IsProb μ) {X : α → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hmean : Meas.expect μ X = 0)
    (hbound : ∀ x ∈ μ.support, a ≤ X x ∧ X x ≤ b) (lam : ℝ) :
    Meas.expect μ (fun x => Real.exp (lam * X x)) ≤
      Real.exp (lam ^ 2 * (b - a) ^ 2 / 8) := by
  letI : MeasurableSpace α := ⊤
  letI : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  letI : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  letI : IsProbabilityMeasure μ.toMeasure := Meas.isProbabilityMeasure_toMeasure hμ
  have hX : AEMeasurable X μ.toMeasure :=
    (measurable_from_top (f := X)).aemeasurable
  have hb : ∀ᵐ x ∂μ.toMeasure, X x ∈ Set.Icc a b := by
    rw [Meas.ae_toMeasure_iff hμ.1]
    exact hbound
  have hc : ∫ x, X x ∂μ.toMeasure = 0 := by
    rw [Meas.integral_toMeasure hμ.1, hmean]
  have h := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    hX hb hc).mgf_le lam
  rw [ProbabilityTheory.mgf, Meas.integral_toMeasure hμ.1] at h
  refine h.trans (Real.exp_le_exp.2 ?_)
  have hnorm : ‖b - a‖ = b - a := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)]
  have hco : ((‖b - a‖₊ / 2) ^ 2 : NNReal) * lam ^ 2 / 2 =
      lam ^ 2 * (b - a) ^ 2 / 8 := by
    push_cast [hnorm]
    ring
  exact hco.le


/-- **Finite-law Hoeffding lemma in range form.**  A function `g` on a finite
support `u` whose values lie in `[lo, hi]`, under any finite law `w` on `u`,
has centered exponential moment at most `exp (lam^2 * (hi - lo)^2 / 8)`. -/
theorem weighted_exp_le_range {u : Finset Ξ} {w : Ξ → ℝ} (hw : w ∈ lawsOn u.toList)
    {g : Ξ → ℝ} {lo hi : ℝ} (hab : lo ≤ hi)
    (hlo : ∀ x ∈ u, lo ≤ g x) (hhi : ∀ x ∈ u, g x ≤ hi) (lam : ℝ) :
    ∑ x ∈ u, w x * Real.exp (lam * (g x - ∑ y ∈ u, w y * g y)) ≤
      Real.exp (lam ^ 2 * (hi - lo) ^ 2 / 8) := by
  let m : ℝ := ∑ y ∈ u, w y * g y
  let X : Ξ → ℝ := fun x => g x - m
  have hmean : Meas.expect (axisLaw u w hw) X = 0 := by
    rw [expect_axisLaw hw]
    simp only [X, mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, laws_sum hw, one_mul]
    change m - m = 0
    ring
  have hbound : ∀ x ∈ (axisLaw u w hw).support, lo - m ≤ X x ∧ X x ≤ hi - m := by
    intro x hx
    have hxu : x ∈ u := Finsupp.support_onFinset_subset hx
    exact ⟨sub_le_sub_right (hlo x hxu) m, sub_le_sub_right (hhi x hxu) m⟩
  have h := expect_exp_le_of_mem_Icc_centered (axisLaw_isProb hw) (μ := axisLaw u w hw)
    (X := X) (a := lo - m) (b := hi - m) (by linarith) hmean hbound lam
  rw [expect_axisLaw hw] at h
  have hdiff : (hi - m) - (lo - m) = hi - lo := by ring
  rw [hdiff] at h
  exact h

/-- **Finite-law Hoeffding lemma in pairwise-range form.**  If all pairwise
differences of `g` on the support are at most `c`, the centered exponential
moment is at most `exp (lam^2 * c^2 / 8)`. -/
theorem weighted_exp_le_pairwise {u : Finset Ξ} {w : Ξ → ℝ} (hw : w ∈ lawsOn u.toList)
    {g : Ξ → ℝ} {c : ℝ} (hpair : ∀ x ∈ u, ∀ y ∈ u, |g x - g y| ≤ c) (lam : ℝ) :
    ∑ x ∈ u, w x * Real.exp (lam * (g x - ∑ y ∈ u, w y * g y)) ≤
      Real.exp (lam ^ 2 * c ^ 2 / 8) := by
  obtain ⟨xmin, hxmin, hmin⟩ := u.exists_min_image g (laws_nonempty hw)
  obtain ⟨xmax, hxmax, hmax⟩ := u.exists_max_image g (laws_nonempty hw)
  have hrange : g xmin ≤ g xmax := hmin xmax hxmax
  have hd := hpair xmax hxmax xmin hxmin
  have hd_nonneg : 0 ≤ g xmax - g xmin := sub_nonneg.2 hrange
  have hle : g xmax - g xmin ≤ c := by
    rwa [abs_of_nonneg hd_nonneg] at hd
  have hc : 0 ≤ c := hd_nonneg.trans hle
  refine (weighted_exp_le_range hw hrange (fun x hx => hmin x hx)
    (fun x hx => hmax x hx) lam).trans ?_
  apply Real.exp_le_exp.2
  have hsq : (g xmax - g xmin) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hd_nonneg hle 2
  have hmul : lam ^ 2 * (g xmax - g xmin) ^ 2 ≤ lam ^ 2 * c ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (sq_nonneg lam)
  have hdiv : lam ^ 2 * (g xmax - g xmin) ^ 2 / 8 ≤ lam ^ 2 * c ^ 2 / 8 := by
    gcongr
  exact hdiv


variable {J : Type} [Fintype J] [DecidableEq J]
variable {t : J → Finset Ξ} {w : J → Ξ → ℝ}

/-- **Direct McDiarmid exponential-moment bound for coordinates used.**  If `f`
uses only the coordinates in `s` and changing coordinate `j` changes `f` by at
most `c j`, then the centred exponential moment is at most
`exp (lam^2 * ∑_{j ∈ s} c j^2 / 8)`.  The proof conditions on one coordinate at
a time: the conditional MGFs are bounded by induction, and the conditional
means form a one-coordinate variable handled by the finite Hoeffding lemma. -/
theorem drawMean_exp_le_sum_sq_of_usesOnly [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) (s : Finset J) (lam : ℝ) :
    ∀ (f : (J → Ξ) → ℝ) (c : J → ℝ), UsesOnly f s → CoordinateInfluence f c →
      drawMean t w (fun θ => Real.exp (lam * (f θ - drawMean t w f))) ≤
        Real.exp (lam ^ 2 * (∑ j ∈ s, c j ^ 2) / 8) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro f c hf hInf
      obtain ⟨θ₀, hθ₀⟩ := laws_nonempty (joint_mem hw)
      have hconst : ∀ θ ∈ Fintype.piFinset t, f θ = f θ₀ := by
        intro θ hθ
        exact hf θ θ₀ (by simp)
      have hmean : drawMean t w f = f θ₀ := by
        rw [drawMean_congr hconst]
        exact drawMean_const hw _
      have hone : drawMean t w (fun θ => Real.exp (lam * (f θ - drawMean t w f))) = 1 := by
        calc
          _ = drawMean t w (fun _ => 1) := by
            apply drawMean_congr
            intro θ hθ
            rw [hconst θ hθ, hmean, sub_self, mul_zero, Real.exp_zero]
          _ = 1 := drawMean_const hw 1
      rw [hone]
      simp
  | @insert i s hi ih =>
      intro f c hf hInf
      obtain ⟨θ₀, hθ₀⟩ := laws_nonempty (joint_mem hw)
      have hc : ∀ j, 0 ≤ c j := fun j => coordinateInfluence_nonneg hw hInf j
      let F : Ξ → (J → Ξ) → ℝ := fun x θ => f (Function.update θ i x)
      let m : Ξ → ℝ := fun x => drawMean t w (F x)
      let μ : ℝ := drawMean t w f
      let A : ℝ := lam ^ 2 * (∑ j ∈ s, c j ^ 2) / 8
      have hμ : μ = ∑ x ∈ t i, w i x * m x := by
        simpa only [μ, m, F] using drawMean_split hw i f
      have hsplit : drawMean t w (fun θ => Real.exp (lam * (f θ - μ))) =
          ∑ x ∈ t i, w i x * drawMean t w (fun θ => Real.exp (lam * (F x θ - μ))) := by
        simpa only [F] using drawMean_split hw i (fun θ => Real.exp (lam * (f θ - μ)))
      have hcond (x : Ξ) :
          drawMean t w (fun θ => Real.exp (lam * (F x θ - m x))) ≤ Real.exp A := by
        dsimp [A, m]
        exact ih (F x) c (usesOnly_update_insert hi hf x)
          (coordinateInfluence_update hInf hc i x)
      have hfactor (x : Ξ) :
          drawMean t w (fun θ => Real.exp (lam * (F x θ - μ))) =
            Real.exp (lam * (m x - μ)) *
              drawMean t w (fun θ => Real.exp (lam * (F x θ - m x))) := by
        have hfun : (fun θ => Real.exp (lam * (F x θ - μ))) =
            (fun θ => Real.exp (lam * (m x - μ)) *
              Real.exp (lam * (F x θ - m x))) := by
          funext θ
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hfun, drawMean_mul]
      have hbound_sum : drawMean t w (fun θ => Real.exp (lam * (f θ - μ))) ≤
          Real.exp A * ∑ x ∈ t i, w i x * Real.exp (lam * (m x - μ)) := by
        rw [hsplit]
        calc
          ∑ x ∈ t i, w i x * drawMean t w (fun θ => Real.exp (lam * (F x θ - μ))) =
              ∑ x ∈ t i, w i x * (Real.exp (lam * (m x - μ)) *
                drawMean t w (fun θ => Real.exp (lam * (F x θ - m x)))) := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [hfactor x]
          _ ≤ ∑ x ∈ t i, w i x * (Real.exp (lam * (m x - μ)) * Real.exp A) := by
            apply Finset.sum_le_sum
            intro x hx
            apply mul_le_mul_of_nonneg_left _ ((hw i).1 x)
            exact mul_le_mul_of_nonneg_left (hcond x) (Real.exp_pos _).le
          _ = Real.exp A * ∑ x ∈ t i, w i x * Real.exp (lam * (m x - μ)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x hx
            ring
      have hmpair : ∀ x ∈ t i, ∀ y ∈ t i, |m x - m y| ≤ c i := by
        intro x hx y hy
        have hpoint : ∀ θ ∈ Fintype.piFinset t, |F x θ - F y θ| ≤ c i := by
          intro θ hθ
          dsimp [F]
          apply hInf i
          intro k hki
          rw [Function.update_of_ne hki, Function.update_of_ne hki]
        have hlo : drawMean t w (fun _ => -c i) ≤
            drawMean t w (fun θ => F x θ - F y θ) := by
          apply drawMean_mono hw
          intro θ hθ
          exact (abs_le.mp (hpoint θ hθ)).1
        have hhi : drawMean t w (fun θ => F x θ - F y θ) ≤
            drawMean t w (fun _ => c i) := by
          apply drawMean_mono hw
          intro θ hθ
          exact (abs_le.mp (hpoint θ hθ)).2
        have hsub : drawMean t w (fun θ => F x θ - F y θ) = m x - m y := by
          rw [drawMean_sub]
        rw [drawMean_const hw, hsub] at hlo
        rw [drawMean_const hw, hsub] at hhi
        exact abs_le.mpr ⟨hlo, hhi⟩
      have hexp := weighted_exp_le_pairwise (hw i) (g := m) (c := c i) hmpair lam
      rw [← hμ] at hexp
      change drawMean t w (fun θ => Real.exp (lam * (f θ - μ))) ≤
        Real.exp (lam ^ 2 * (∑ j ∈ insert i s, c j ^ 2) / 8)
      calc
        drawMean t w (fun θ => Real.exp (lam * (f θ - μ))) ≤
            Real.exp A * ∑ x ∈ t i, w i x * Real.exp (lam * (m x - μ)) := hbound_sum
        _ ≤ Real.exp A * Real.exp (lam ^ 2 * c i ^ 2 / 8) :=
            mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
        _ = Real.exp (lam ^ 2 * (∑ j ∈ insert i s, c j ^ 2) / 8) := by
            rw [← Real.exp_add]
            congr 1
            dsimp [A]
            rw [Finset.sum_insert hi]
            ring

/-- **Direct McDiarmid exponential-moment bound.**  For arbitrary `f` with
coordinate influences `c`, the centred exponential moment is at most
`exp (lam^2 * ∑ j, c j^2 / 8)`. -/
theorem drawMean_exp_le_sum_sq [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) {f : (J → Ξ) → ℝ} {c : J → ℝ}
    (hInf : CoordinateInfluence f c) (lam : ℝ) :
    drawMean t w (fun θ => Real.exp (lam * (f θ - drawMean t w f))) ≤
      Real.exp (lam ^ 2 * (∑ j, c j ^ 2) / 8) := by
  exact drawMean_exp_le_sum_sq_of_usesOnly hw Finset.univ lam f c (fun θ θ' hθ => by
    have heq : θ = θ' := funext fun j => hθ j (Finset.mem_univ j)
    rw [heq]) hInf

end SafeAgents.Events.McDiarmid
