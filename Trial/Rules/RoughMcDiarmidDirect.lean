import Trial.Rules.RoughBoundedDifferences
import Trial.Rules.Ledger

namespace SafeAgents.Events.McDiarmidDirect

open SafeAgents SafeAgents.Constrained Finset
open SafeAgents.Events.RangeBounds
open SafeAgents.Events.BlockProduct

/-- Hoeffding's lemma for a finite supported law, with a pairwise range bound.
The centred exponential moment is at most `exp (lam² * c² / 8)`. -/
theorem weighted_exp_le_exp_sq_div_eight {Ξ : Type} {u : Finset Ξ} {w : Ξ → ℝ}
    (hw : w ∈ lawsOn u.toList) {f : Ξ → ℝ} {c : ℝ}
    (hpair : ∀ x ∈ u, ∀ y ∈ u, |f x - f y| ≤ c) (lam : ℝ) :
    (∑ x ∈ u, w x * Real.exp (lam * (f x - ∑ y ∈ u, w y * f y))) ≤
      Real.exp (lam ^ 2 * c ^ 2 / 8) := by
  classical
  let _ : Fintype ↥u := ⟨u.attach, fun x => by simp⟩
  let p : ↥u → ℝ := fun x => w x
  let X : ↥u → ℝ := fun x => f x
  have hp : IsLaw p := by
    constructor
    · intro x
      exact hw.1 x
    · dsimp [p]
      rw [Finset.sum_attach]
      exact laws_sum hw
  have hX : ∀ a b : ↥u, X a - X b ≤ c := by
    intro a b
    exact (abs_le.mp (hpair a a.property b b.property)).2
  have h := SafeAgents.Ledger.exp_mean_le_eighth hp hX (-lam)
  dsimp [p, X] at h
  change (∑ a ∈ u.attach, w a * Real.exp ((-lam) *
    ((∑ b ∈ u.attach, w b * f b) - f a))) ≤ Real.exp ((-lam) ^ 2 * c ^ 2 / 8) at h
  rw [Finset.sum_attach u (fun x => w x * Real.exp ((-lam) *
    ((∑ b ∈ u.attach, w b * f b) - f x)))] at h
  rw [Finset.sum_attach u (fun x => w x * f x)] at h
  calc
    (∑ x ∈ u, w x * Real.exp (lam * (f x - ∑ y ∈ u, w y * f y))) =
        ∑ x ∈ u, w x * Real.exp ((-lam) * ((∑ y ∈ u, w y * f y) - f x)) := by
      apply Finset.sum_congr rfl
      intro x _
      congr 2
      ring
    _ ≤ Real.exp ((-lam) ^ 2 * c ^ 2 / 8) := h
    _ = Real.exp (lam ^ 2 * c ^ 2 / 8) := by ring_nf

variable {J Ξ : Type} [Fintype J] [DecidableEq J]
  {t : J → Finset Ξ} {w : J → Ξ → ℝ}

/-- **Direct McDiarmid exponential-moment bound on a finite set of coordinates.**
If `f` uses only `s` and has coordinate influences `c`, its centred MGF is at most
`exp (lam² * (∑ j ∈ s, c j²) / 8)`.  The only probabilistic hypothesis is the
independent finite product law `hw`. -/
theorem drawMean_exp_le_sum_sq_div_eight_of_usesOnly [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) (s : Finset J) :
    ∀ (f : (J → Ξ) → ℝ) (c : J → ℝ), UsesOnly f s → CoordinateInfluence f c →
      ∀ lam : ℝ, drawMean t w (fun θ => Real.exp (lam * (f θ - drawMean t w f))) ≤
        Real.exp (lam ^ 2 * (∑ j ∈ s, c j ^ 2) / 8) := by
  induction s using Finset.induction_on with
  | empty =>
      intro f c hf hInf lam
      obtain ⟨θ₀, hθ₀⟩ := laws_nonempty (joint_mem hw)
      have hconst : ∀ θ ∈ Fintype.piFinset t, f θ = f θ₀ := by
        intro θ hθ
        exact hf θ θ₀ (by simp)
      have hmean : drawMean t w f = f θ₀ := by
        rw [drawMean_congr hconst]
        exact drawMean_const hw _
      have hone : drawMean t w
          (fun θ => Real.exp (lam * (f θ - drawMean t w f))) = 1 := by
        calc
          _ = drawMean t w (fun _ => 1) := by
            apply drawMean_congr
            intro θ hθ
            rw [hconst θ hθ, hmean]
            simp
          _ = 1 := drawMean_const hw 1
      rw [hone]
      simp
  | @insert i s hi ih =>
      intro f c hf hInf lam
      have hc : ∀ j, 0 ≤ c j := fun j => coordinateInfluence_nonneg hw hInf j
      let F : Ξ → (J → Ξ) → ℝ := fun x θ => f (Function.update θ i x)
      let m : Ξ → ℝ := fun x => drawMean t w (F x)
      let μ : ℝ := drawMean t w f
      let A : ℝ := lam ^ 2 * (∑ j ∈ s, c j ^ 2) / 8
      have hμ : μ = ∑ x ∈ t i, w i x * m x := by
        simpa only [μ, m, F] using drawMean_split hw i f
      have hsplit : drawMean t w (fun θ => Real.exp (lam * (f θ - μ))) =
          ∑ x ∈ t i, w i x * drawMean t w (fun θ => Real.exp (lam * (F x θ - μ))) := by
        simpa only [F] using
          drawMean_split hw i (fun θ => Real.exp (lam * (f θ - μ)))
      have hcond (x : Ξ) : drawMean t w
          (fun θ => Real.exp (lam * (F x θ - m x))) ≤ Real.exp A := by
        dsimp [A, m]
        exact ih (F x) c (usesOnly_update_insert hi hf x)
          (coordinateInfluence_update hInf hc i x) lam
      have hdecomp (x : Ξ) : drawMean t w (fun θ => Real.exp (lam * (F x θ - μ))) =
          Real.exp (lam * (m x - μ)) *
            drawMean t w (fun θ => Real.exp (lam * (F x θ - m x))) := by
        calc
          _ = drawMean t w (fun θ => Real.exp (lam * (m x - μ)) *
              Real.exp (lam * (F x θ - m x))) := by
            apply drawMean_congr
            intro θ _
            rw [← Real.exp_add]
            congr 1
            ring
          _ = _ := drawMean_mul _ _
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
      have hmgf : (∑ x ∈ t i, w i x * Real.exp (lam * (m x - μ))) ≤
          Real.exp (lam ^ 2 * c i ^ 2 / 8) := by
        have h := weighted_exp_le_exp_sq_div_eight (hw i) (f := m) (c := c i) hmpair lam
        rwa [← hμ] at h
      change drawMean t w (fun θ => Real.exp (lam * (f θ - μ))) ≤
        Real.exp (lam ^ 2 * (∑ j ∈ insert i s, c j ^ 2) / 8)
      rw [hsplit]
      calc
        _ = ∑ x ∈ t i, w i x * (Real.exp (lam * (m x - μ)) *
            drawMean t w (fun θ => Real.exp (lam * (F x θ - m x)))) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [hdecomp x]
        _ ≤ ∑ x ∈ t i, w i x * (Real.exp (lam * (m x - μ)) * Real.exp A) := by
          apply Finset.sum_le_sum
          intro x hx
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hcond x) (Real.exp_pos _).le) ((hw i).1 x)
        _ = Real.exp A * ∑ x ∈ t i, w i x * Real.exp (lam * (m x - μ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
        _ ≤ Real.exp A * Real.exp (lam ^ 2 * c i ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
        _ = Real.exp (lam ^ 2 * (∑ j ∈ insert i s, c j ^ 2) / 8) := by
          rw [Finset.sum_insert hi, ← Real.exp_add]
          congr 1
          dsimp [A]
          ring

/-- **Direct McDiarmid bound for an arbitrary function of independent finite draws.** -/
theorem drawMean_exp_le_sum_sq_div_eight [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) {f : (J → Ξ) → ℝ} {c : J → ℝ}
    (hInf : CoordinateInfluence f c) (lam : ℝ) :
    drawMean t w (fun θ => Real.exp (lam * (f θ - drawMean t w f))) ≤
      Real.exp (lam ^ 2 * (∑ j, c j ^ 2) / 8) := by
  apply drawMean_exp_le_sum_sq_div_eight_of_usesOnly hw Finset.univ f c _ hInf lam
  intro θ θ' hθ
  have heq : θ = θ' := funext fun j => hθ j (Finset.mem_univ j)
  rw [heq]

/-- **Chernoff tail bound with an arbitrary nonnegative exponential strength.** -/
theorem drawMean_rare_exp_le_sum_sq_div_eight [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) {f : (J → Ξ) → ℝ} {c : J → ℝ}
    (hInf : CoordinateInfluence f c) {a lam : ℝ} (hlam : 0 ≤ lam) :
    drawMean t w (fun θ => if drawMean t w f + a ≤ f θ then 1 else 0) ≤
      Real.exp (lam ^ 2 * (∑ j, c j ^ 2) / 8 - lam * a) := by
  let μ : ℝ := drawMean t w f
  let S : ℝ := ∑ j, c j ^ 2
  have hmgf : drawMean t w (fun θ => Real.exp (lam * (f θ - μ))) ≤
      Real.exp (lam ^ 2 * S / 8) := by
    dsimp [μ, S]
    exact drawMean_exp_le_sum_sq_div_eight hw hInf lam
  change drawMean t w (fun θ => if μ + a ≤ f θ then 1 else 0) ≤
    Real.exp (lam ^ 2 * S / 8 - lam * a)
  have hpoint : ∀ θ ∈ Fintype.piFinset t,
      (if μ + a ≤ f θ then (1 : ℝ) else 0) ≤
        Real.exp (-(lam * a)) * Real.exp (lam * (f θ - μ)) := by
    intro θ _
    split_ifs with hθ
    · have he : (1 : ℝ) ≤ Real.exp (lam * (f θ - μ - a)) :=
        Real.one_le_exp_iff.2 (mul_nonneg hlam (by linarith))
      have heq : Real.exp (-(lam * a)) * Real.exp (lam * (f θ - μ)) =
          Real.exp (lam * (f θ - μ - a)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [heq]
      exact he
    · positivity
  calc
    _ ≤ drawMean t w (fun θ => Real.exp (-(lam * a)) *
        Real.exp (lam * (f θ - μ))) := drawMean_mono hw hpoint
    _ = Real.exp (-(lam * a)) *
        drawMean t w (fun θ => Real.exp (lam * (f θ - μ))) := drawMean_mul _ _
    _ ≤ Real.exp (-(lam * a)) * Real.exp (lam ^ 2 * S / 8) :=
      mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (lam ^ 2 * S / 8 - lam * a) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- **Optimised one-sided McDiarmid tail bound.**  The positive denominator
hypothesis rules out the degenerate zero-total-influence case. -/
theorem drawMean_rare_le_exp_neg_two_sq_div_sum_sq [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) {f : (J → Ξ) → ℝ} {c : J → ℝ}
    (hInf : CoordinateInfluence f c) {a : ℝ} (ha : 0 < a)
    (hS : 0 < ∑ j, c j ^ 2) :
    drawMean t w (fun θ => if drawMean t w f + a ≤ f θ then 1 else 0) ≤
      Real.exp (-2 * a ^ 2 / (∑ j, c j ^ 2)) := by
  let S : ℝ := ∑ j, c j ^ 2
  have hS' : 0 < S := hS
  have hlam : 0 ≤ 4 * a / S := div_nonneg (by positivity) hS'.le
  have h := drawMean_rare_exp_le_sum_sq_div_eight hw hInf (a := a)
    (lam := 4 * a / S) hlam
  change drawMean t w (fun θ => if drawMean t w f + a ≤ f θ then 1 else 0) ≤
    Real.exp (-2 * a ^ 2 / S)
  have hexp : (4 * a / S) ^ 2 * S / 8 - (4 * a / S) * a = -2 * a ^ 2 / S := by
    field_simp [ne_of_gt hS']
    ring
  rwa [hexp] at h

end SafeAgents.Events.McDiarmidDirect
