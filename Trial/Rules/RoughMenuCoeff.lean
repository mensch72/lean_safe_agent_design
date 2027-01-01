import Trial.Rules.RoughTwoActionTilted
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace SafeAgents.Rough

open scoped Real
open Finset Set

variable {A : Type} [DecidableEq A]

/-- The denominator softmax weight of one action in a finite menu. -/
noncomputable def menuDenWeight (t : Finset A) (s : ℝ) (q : A → ℝ) (a : A) : ℝ :=
  q a ^ (-s) / ∑ b ∈ t, q b ^ (-s)

/-- The numerator softmax weight of one action in a finite menu. -/
noncomputable def menuNumWeight (t : Finset A) (s : ℝ) (q : A → ℝ) (a : A) : ℝ :=
  q a ^ (1 - s) / ∑ b ∈ t, q b ^ (1 - s)

/-- The coefficient of `log (q a)` in the derivative of `log (tiltedMean t s q)`. -/
noncomputable def menuCoeff (t : Finset A) (s : ℝ) (q : A → ℝ) (a : A) : ℝ :=
  s * menuDenWeight t s q a - (s - 1) * menuNumWeight t s q a

/-- Both softmax weights sum to one. -/
theorem sum_menuDenWeight {t : Finset A} (ht : t.Nonempty) {s : ℝ} {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) : ∑ a ∈ t, menuDenWeight t s q a = 1 := by
  have hZ : 0 < ∑ b ∈ t, q b ^ (-s) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  simp only [menuDenWeight]
  rw [← sum_div]
  exact div_self hZ.ne'

theorem sum_menuNumWeight {t : Finset A} (ht : t.Nonempty) {s : ℝ} {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) : ∑ a ∈ t, menuNumWeight t s q a = 1 := by
  have hZ : 0 < ∑ b ∈ t, q b ^ (1 - s) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  simp only [menuNumWeight]
  rw [← sum_div]
  exact div_self hZ.ne'

/-- The coefficients sum to one. -/
theorem sum_menuCoeff {t : Finset A} (ht : t.Nonempty) {s : ℝ} {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) : ∑ a ∈ t, menuCoeff t s q a = 1 := by
  simp only [menuCoeff]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum,
    sum_menuDenWeight ht hq, sum_menuNumWeight ht hq]
  ring

/-- At a smallest count, every negative-power softmax weight is at least the reciprocal
of the menu size. -/
theorem one_div_card_le_weight_of_min {t : Finset A} (ht : t.Nonempty) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {r : ℝ} (hr : r ≤ 0) :
    1 / (t.card : ℝ) ≤ q a₀ ^ r / ∑ b ∈ t, q b ^ r := by
  have hK : 0 < (t.card : ℝ) := by exact_mod_cast card_pos.2 ht
  have hZ : 0 < ∑ b ∈ t, q b ^ r :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hpow : ∀ b ∈ t, q b ^ r ≤ q a₀ ^ r := fun b hb =>
    Real.rpow_le_rpow_of_nonpos (hq a₀ ha₀) (hmin b hb) hr
  have hZle : (∑ b ∈ t, q b ^ r) ≤ (t.card : ℝ) * q a₀ ^ r := by
    calc
      (∑ b ∈ t, q b ^ r) ≤ ∑ _b ∈ t, q a₀ ^ r := sum_le_sum hpow
      _ = (t.card : ℝ) * q a₀ ^ r := by simp [nsmul_eq_mul]
  apply (le_div_iff₀ hZ).2
  calc
    1 / (t.card : ℝ) * (∑ b ∈ t, q b ^ r)
        ≤ 1 / (t.card : ℝ) * ((t.card : ℝ) * q a₀ ^ r) :=
      mul_le_mul_of_nonneg_left hZle (by positivity)
    _ = q a₀ ^ r := by field_simp

/-- The absolute coefficient sum has a finite-menu improvement over the generic
`|1-s| + s` estimate. -/
theorem sum_abs_menuCoeff_le {t : Finset A} (ht : t.Nonempty) {s : ℝ} (hs : 1 ≤ s)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t s q a|) ≤
      2 * s - 1 - 2 * (s - 1) / (t.card : ℝ) := by
  obtain ⟨a₀, ha₀, hmin⟩ := exists_min_image t q ht
  have hK : 0 < (t.card : ℝ) := by exact_mod_cast card_pos.2 ht
  have hD : 1 / (t.card : ℝ) ≤ menuDenWeight t s q a₀ := by
    exact one_div_card_le_weight_of_min ht hq ha₀ hmin (neg_nonpos.2 (zero_le_one.trans hs))
  have hN : 1 / (t.card : ℝ) ≤ menuNumWeight t s q a₀ := by
    exact one_div_card_le_weight_of_min ht hq ha₀ hmin (by linarith)
  have hmin_lower : (s - 1) / (t.card : ℝ) ≤
      min (s * menuDenWeight t s q a₀) ((s - 1) * menuNumWeight t s q a₀) := by
    apply le_min
    · calc
        (s - 1) / (t.card : ℝ) = (s - 1) * (1 / (t.card : ℝ)) := by ring
        _ ≤ s * (1 / (t.card : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
        _ ≤ s * menuDenWeight t s q a₀ :=
          mul_le_mul_of_nonneg_left hD (zero_le_one.trans hs)
    · calc
        (s - 1) / (t.card : ℝ) = (s - 1) * (1 / (t.card : ℝ)) := by ring
        _ ≤ (s - 1) * menuNumWeight t s q a₀ :=
          mul_le_mul_of_nonneg_left hN (sub_nonneg.2 hs)
  have hsum_min : (s - 1) / (t.card : ℝ) ≤
      ∑ a ∈ t, min (s * menuDenWeight t s q a) ((s - 1) * menuNumWeight t s q a) := by
    apply le_trans hmin_lower
    exact single_le_sum (s := t)
      (f := fun a => min (s * menuDenWeight t s q a)
        ((s - 1) * menuNumWeight t s q a)) (fun a ha =>
      le_min (mul_nonneg (zero_le_one.trans hs)
        (div_nonneg (Real.rpow_pos_of_pos (hq a ha) _).le
          (sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht).le))
        (mul_nonneg (sub_nonneg.2 hs)
          (div_nonneg (Real.rpow_pos_of_pos (hq a ha) _).le
            (sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht).le))) ha₀
  have habs : ∀ a ∈ t, |menuCoeff t s q a| =
      s * menuDenWeight t s q a + (s - 1) * menuNumWeight t s q a -
        2 * min (s * menuDenWeight t s q a) ((s - 1) * menuNumWeight t s q a) := by
    intro a ha
    rw [menuCoeff]
    rcases le_total (s * menuDenWeight t s q a) ((s - 1) * menuNumWeight t s q a) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]
      ring
  rw [sum_congr rfl habs, sum_sub_distrib, sum_add_distrib]
  simp only [← mul_sum]
  rw [sum_menuDenWeight ht hq, sum_menuNumWeight ht hq]
  have hsum := mul_le_mul_of_nonneg_left hsum_min (by norm_num : (0 : ℝ) ≤ 2)
  have htwo : 2 * (s - 1) / (t.card : ℝ) = 2 * ((s - 1) / (t.card : ℝ)) := by ring
  rw [htwo]
  linarith

/-- The logarithm of a finite tilted mean, with log-coordinates as input. -/
noncomputable def menuLogTilted (t : Finset A) (s : ℝ) (x : A → ℝ) : ℝ :=
  Real.log (∑ a ∈ t, Real.exp ((1 - s) * x a)) -
    Real.log (∑ a ∈ t, Real.exp (-s * x a))

/-- An affine path in the log-coordinates of a finite menu. -/
noncomputable def menuLogPath (t : Finset A) (s : ℝ) (x u : A → ℝ) (l : ℝ) : ℝ :=
  menuLogTilted t s (fun a => x a + l * u a)

/-- The raw derivative of `menuLogPath`. -/
noncomputable def menuPathDerivRaw (t : Finset A) (s : ℝ) (x u : A → ℝ) (l : ℝ) : ℝ :=
  (∑ a ∈ t, Real.exp ((1 - s) * (x a + l * u a)) * ((1 - s) * u a)) /
      (∑ a ∈ t, Real.exp ((1 - s) * (x a + l * u a))) -
    (∑ a ∈ t, Real.exp (-s * (x a + l * u a)) * (-s * u a)) /
      (∑ a ∈ t, Real.exp (-s * (x a + l * u a)))

/-- The derivative written using the finite-menu coefficients. -/
noncomputable def menuPathDeriv (t : Finset A) (s : ℝ) (x u : A → ℝ) (l : ℝ) : ℝ :=
  ∑ a ∈ t, u a * menuCoeff t s (fun b => Real.exp (x b + l * u b)) a

theorem hasDerivAt_menuLogPath_raw {t : Finset A} (ht : t.Nonempty) (s : ℝ)
    (x u : A → ℝ) (l : ℝ) :
    HasDerivAt (menuLogPath t s x u) (menuPathDerivRaw t s x u l) l := by
  have hX (a : A) : HasDerivAt (fun l : ℝ => x a + l * u a) (u a) l := by
    simpa using ((hasDerivAt_id l).mul_const (u a)).const_add (x a)
  have hNterm (a : A) : HasDerivAt
      (fun l : ℝ => Real.exp ((1 - s) * (x a + l * u a)))
      (Real.exp ((1 - s) * (x a + l * u a)) * ((1 - s) * u a)) l := by
    convert ((hX a).const_mul (1 - s)).exp using 1 <;> ring
  have hDterm (a : A) : HasDerivAt
      (fun l : ℝ => Real.exp (-s * (x a + l * u a)))
      (Real.exp (-s * (x a + l * u a)) * (-s * u a)) l := by
    convert ((hX a).const_mul (-s)).exp using 1 <;> ring
  have hNsum : HasDerivAt
      (∑ a ∈ t, (fun l : ℝ => Real.exp ((1 - s) * (x a + l * u a))))
      (∑ a ∈ t, Real.exp ((1 - s) * (x a + l * u a)) * ((1 - s) * u a)) l := by
    exact HasDerivAt.sum (u := t) (fun a _ => hNterm a)
  have hDsum : HasDerivAt
      (∑ a ∈ t, (fun l : ℝ => Real.exp (-s * (x a + l * u a))))
      (∑ a ∈ t, Real.exp (-s * (x a + l * u a)) * (-s * u a)) l := by
    exact HasDerivAt.sum (u := t) (fun a _ => hDterm a)
  have hNpos : 0 < ∑ a ∈ t, Real.exp ((1 - s) * (x a + l * u a)) :=
    sum_pos (fun a _ => Real.exp_pos _) ht
  have hDpos : 0 < ∑ a ∈ t, Real.exp (-s * (x a + l * u a)) :=
    sum_pos (fun a _ => Real.exp_pos _) ht
  have hN := hNsum.log (by simpa only [Finset.sum_apply] using hNpos.ne')
  have hD := hDsum.log (by simpa only [Finset.sum_apply] using hDpos.ne')
  unfold menuLogPath menuLogTilted menuPathDerivRaw
  dsimp only
  simpa only [Finset.sum_apply, Pi.sub_def] using hN.sub hD

end SafeAgents.Rough
