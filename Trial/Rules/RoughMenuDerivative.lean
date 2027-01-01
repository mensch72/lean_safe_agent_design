import Trial.Rules.RoughMenuCoeff

namespace SafeAgents.Rough.MenuDerivative

open SafeAgents.Rough
open scoped Real
open Finset

variable {A : Type} [DecidableEq A]

/-- The quotient and softmax-coefficient forms of the finite-menu log-path
 derivative are definitionally the same calculation after rewriting real powers
 of exponentials. -/
theorem menuPathDerivRaw_eq (t : Finset A) (s : ℝ) (x u : A → ℝ) (l : ℝ) :
    menuPathDerivRaw t s x u l = menuPathDeriv t s x u l := by
  have hpow (a : A) (r : ℝ) :
      Real.exp (x a + l * u a) ^ r = Real.exp (r * (x a + l * u a)) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  simp only [menuPathDerivRaw, menuPathDeriv, menuCoeff, menuDenWeight,
    menuNumWeight, hpow]
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro a ha
  ring

/-- The finite-menu log path has derivative given by its softmax coefficients. -/
theorem hasDerivAt_menuLogPath {t : Finset A} (ht : t.Nonempty) (s : ℝ)
    (x u : A → ℝ) (l : ℝ) :
    HasDerivAt (menuLogPath t s x u) (menuPathDeriv t s x u l) l := by
  rw [← menuPathDerivRaw_eq t s x u l]
  exact hasDerivAt_menuLogPath_raw ht s x u l

/-- The exponential-coordinate logarithm is exactly the logarithm of the
 tilted mean. -/
theorem menuLogTilted_eq_log_tiltedMean_exp {t : Finset A} (ht : t.Nonempty)
    (s : ℝ) (x : A → ℝ) :
    menuLogTilted t s x = Real.log (tiltedMean t s (fun a => Real.exp (x a))) := by
  have hpow (a : A) (r : ℝ) :
      Real.exp (x a) ^ r = Real.exp (r * x a) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    ring
  have hN : 0 < ∑ a ∈ t, Real.exp ((1 - s) * x a) :=
    sum_pos (fun a _ => Real.exp_pos _) ht
  have hD : 0 < ∑ a ∈ t, Real.exp (-s * x a) :=
    sum_pos (fun a _ => Real.exp_pos _) ht
  simp only [menuLogTilted, tiltedMean, hpow]
  rw [Real.log_div hN.ne' hD.ne']

/-- In logarithmic coordinates, `menuLogTilted` is the log tilted mean of the
 original positive counts. -/
theorem menuLogTilted_log_eq_log_tiltedMean {t : Finset A} (ht : t.Nonempty)
    {s : ℝ} {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    menuLogTilted t s (fun a => Real.log (q a)) = Real.log (tiltedMean t s q) := by
  have hpow (a : A) (ha : a ∈ t) (r : ℝ) :
      q a ^ r = Real.exp (r * Real.log (q a)) := by
    rw [Real.rpow_def_of_pos (hq a ha)]
    congr 1
    ring
  have hN : 0 < ∑ a ∈ t, Real.exp ((1 - s) * Real.log (q a)) :=
    sum_pos (fun a _ => Real.exp_pos _) ht
  have hD : 0 < ∑ a ∈ t, Real.exp (-s * Real.log (q a)) :=
    sum_pos (fun a _ => Real.exp_pos _) ht
  unfold menuLogTilted tiltedMean
  rw [sum_congr rfl (fun a ha => hpow a ha (1 - s)),
    sum_congr rfl (fun a ha => hpow a ha (-s))]
  rw [Real.log_div hN.ne' hD.ne']

/-- The affine log path is the logarithm of the tilted mean along the
 corresponding exponential path. -/
theorem menuLogPath_eq_log_tiltedMean_exp {t : Finset A} (ht : t.Nonempty)
    (s : ℝ) (x u : A → ℝ) (l : ℝ) :
    menuLogPath t s x u l =
      Real.log (tiltedMean t s (fun a => Real.exp (x a + l * u a))) := by
  exact menuLogTilted_eq_log_tiltedMean_exp ht s (fun a => x a + l * u a)

/-- Differentiate the log tilted mean directly along an exponential affine
 path, with the derivative expressed by `menuCoeff`. -/
theorem hasDerivAt_log_tiltedMean_exp {t : Finset A} (ht : t.Nonempty) (s : ℝ)
    (x u : A → ℝ) (l : ℝ) :
    HasDerivAt
      (fun l : ℝ => Real.log (tiltedMean t s (fun a => Real.exp (x a + l * u a))))
      (menuPathDeriv t s x u l) l := by
  have h := hasDerivAt_menuLogPath ht s x u l
  unfold menuLogPath at h
  simpa only [menuLogTilted_eq_log_tiltedMean_exp ht] using h

end SafeAgents.Rough.MenuDerivative
