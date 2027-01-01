import Trial.Rules.RoughMenuCoeff
import Trial.Rules.RoughPaceCollapse

/-!
# Finite-menu coefficient caps and their paced consequences

The starting point is `SafeAgents.Rough.sum_abs_menuCoeff_le`.  This file turns
that coefficient estimate into a genuine `MenuMeanBound`, with the cardinality
of the menu visible in the constant, and then propagates it through the paced
iteration.
-/

namespace SafeAgents.Rough.FiniteMenuCap

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough

variable {A : Type} [DecidableEq A]

/-- The finite-cardinality coefficient bound, as a menu-mean error factor. -/
noncomputable def cardFactor (k : ℕ) (s : ℝ) : ℝ :=
  2 * s - 1 - 2 * (s - 1) / (k : ℝ)

lemma one_le_cardFactor {k : ℕ} (hk : 0 < k) {s : ℝ} (hs : 1 ≤ s) :
    1 ≤ cardFactor k s := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := zero_lt_one.trans_le hkR
  have hs0 : 0 ≤ s - 1 := by linarith
  have hprod : 0 ≤ (s - 1) * ((k : ℝ) - 1) :=
    mul_nonneg hs0 (by linarith)
  have hdiv : 2 * (s - 1) / (k : ℝ) ≤ 2 * (s - 1) := by
    rw [div_le_iff₀ hkpos]
    nlinarith
  unfold cardFactor
  linarith

lemma cardFactor_mono {k K : ℕ} (hk : 0 < k) (hkm : k ≤ K) {s : ℝ}
    (hs : 1 ≤ s) : cardFactor k s ≤ cardFactor K s := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkmR : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkm
  have ha : 0 ≤ 2 * (s - 1) := by linarith
  have hdiv : 2 * (s - 1) / (K : ℝ) ≤ 2 * (s - 1) / (k : ℝ) :=
    div_le_div_of_nonneg_left ha hkR hkmR
  unfold cardFactor
  linarith

@[simp] lemma cardFactor_one (s : ℝ) : cardFactor 1 s = 1 := by
  norm_num [cardFactor]
  ring

@[simp] lemma cardFactor_two (s : ℝ) : cardFactor 2 s = s := by
  norm_num [cardFactor]
  ring

/-- The algebraic identity between a quotient derivative and its weighted-coefficient form. -/
lemma weighted_deriv_algebra (t : Finset A) (u f g : A → ℝ) (s : ℝ) :
    (∑ a ∈ t, g a * ((1 - s) * u a)) / (∑ a ∈ t, g a) -
        (∑ a ∈ t, f a * ((-s) * u a)) / (∑ a ∈ t, f a) =
      ∑ a ∈ t, u a * (s * (f a / (∑ b ∈ t, f b)) -
        (s - 1) * (g a / (∑ b ∈ t, g b))) := by
  have hterm (a : A) : u a * (s * (f a / (∑ b ∈ t, f b)) -
      (s - 1) * (g a / (∑ b ∈ t, g b))) =
      s * (u a * f a / (∑ b ∈ t, f b)) -
        (s - 1) * (u a * g a / (∑ b ∈ t, g b)) := by ring
  rw [sum_congr rfl (fun a _ => hterm a), sum_sub_distrib]
  rw [← mul_sum, ← mul_sum, ← sum_div, ← sum_div]
  have hfirst : (∑ a ∈ t, g a * ((1 - s) * u a)) =
      (1 - s) * ∑ a ∈ t, u a * g a := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a ha
    ring
  have hsecond : (∑ a ∈ t, f a * ((-s) * u a)) =
      (-s) * ∑ a ∈ t, u a * f a := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a ha
    ring
  rw [hfirst, hsecond]
  ring

/-- The quotient and coefficient forms of the finite-menu path derivative agree. -/
lemma menuPathDerivRaw_eq (t : Finset A) (s : ℝ) (x u : A → ℝ) (l : ℝ) :
    menuPathDerivRaw t s x u l = menuPathDeriv t s x u l := by
  simp only [menuPathDerivRaw, menuPathDeriv, menuCoeff, menuDenWeight,
    menuNumWeight, m10_exp_rpow]
  apply weighted_deriv_algebra

/-- The coefficient form of the path derivative is bounded by the cardinality factor
times any common bound on the coordinate speeds. -/
lemma abs_menuPathDeriv_le {t : Finset A} (ht : t.Nonempty) {s : ℝ} (hs : 1 ≤ s)
    (x u : A → ℝ) (l : ℝ) {M : ℝ} (hM : ∀ a ∈ t, |u a| ≤ M) :
    |menuPathDeriv t s x u l| ≤ cardFactor t.card s * M := by
  have hM0 : 0 ≤ M := by
    obtain ⟨a₀, ha₀⟩ := ht
    exact (abs_nonneg (u a₀)).trans (hM a₀ ha₀)
  have hcoeff : (∑ a ∈ t, |menuCoeff t s (fun b => Real.exp (x b + l * u b)) a|) ≤
      cardFactor t.card s := by
    simpa only [cardFactor] using
      (sum_abs_menuCoeff_le ht hs (q := fun b => Real.exp (x b + l * u b))
        (fun a _ => Real.exp_pos _))
  unfold menuPathDeriv
  calc
    |∑ a ∈ t, u a * menuCoeff t s (fun b => Real.exp (x b + l * u b)) a| ≤
        ∑ a ∈ t, |u a * menuCoeff t s (fun b => Real.exp (x b + l * u b)) a| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a ∈ t, |u a| * |menuCoeff t s (fun b => Real.exp (x b + l * u b)) a| := by
      apply sum_congr rfl
      intro a ha
      rw [abs_mul]
    _ ≤ ∑ a ∈ t, M * |menuCoeff t s (fun b => Real.exp (x b + l * u b)) a| := by
      apply sum_le_sum
      intro a ha
      exact mul_le_mul_of_nonneg_right (hM a ha) (abs_nonneg _)
    _ = M * ∑ a ∈ t, |menuCoeff t s (fun b => Real.exp (x b + l * u b)) a| := by
      rw [Finset.mul_sum]
    _ ≤ M * cardFactor t.card s := mul_le_mul_of_nonneg_left hcoeff hM0
    _ = cardFactor t.card s * M := mul_comm _ _

/-- A finite-menu logarithmic perturbation estimate with the exact cardinality factor. -/
lemma abs_menuLogTilted_sub_le {t : Finset A} (ht : t.Nonempty) {s : ℝ} (hs : 1 ≤ s)
    (x u : A → ℝ) {M : ℝ} (hM : ∀ a ∈ t, |u a| ≤ M) :
    |menuLogTilted t s (fun a => x a + u a) - menuLogTilted t s x| ≤
      cardFactor t.card s * M := by
  let f : ℝ → ℝ := menuLogPath t s x u
  let f' : ℝ → ℝ := menuPathDeriv t s x u
  have hd (l : ℝ) : HasDerivAt f (f' l) l := by
    dsimp [f, f']
    rw [← menuPathDerivRaw_eq]
    exact hasDerivAt_menuLogPath_raw ht s x u l
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := f) (f' := f') (C := cardFactor t.card s * M)
    (fun l _ => (hd l).hasDerivWithinAt) (fun l _ => by
      dsimp [f']
      exact abs_menuPathDeriv_le ht hs x u l hM)
  simpa [f, menuLogPath, Real.norm_eq_abs] using h

/-- In logarithmic coordinates, `menuLogTilted` is the log of `tiltedMean`. -/
lemma menuLogTilted_log {t : Finset A} (ht : t.Nonempty) {s : ℝ} {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) :
    menuLogTilted t s (fun a => Real.log (q a)) = Real.log (tiltedMean t s q) := by
  have hpow (r : ℝ) : (∑ a ∈ t, q a ^ r) =
      ∑ a ∈ t, Real.exp (r * Real.log (q a)) := by
    apply sum_congr rfl
    intro a ha
    rw [Real.rpow_def_of_pos (hq a ha)]
    congr 1
    ring
  have hN : (∑ a ∈ t, Real.exp ((1 - s) * Real.log (q a))) ≠ 0 :=
    (sum_pos (fun a _ => Real.exp_pos _) ht).ne'
  have hD : (∑ a ∈ t, Real.exp (-s * Real.log (q a))) ≠ 0 :=
    (sum_pos (fun a _ => Real.exp_pos _) ht).ne'
  rw [menuLogTilted, tiltedMean, hpow (1 - s), hpow (-s), Real.log_div hN hD]

lemma tiltedMean_pos_of_positive {t : Finset A} (ht : t.Nonempty) {s : ℝ} {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) : 0 < tiltedMean t s q := by
  unfold tiltedMean
  exact div_pos
    (sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht)
    (sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht)

/-- Natural-log distance is at most `log 2` times the bit error. -/
lemma abs_log_sub_le_of_upto {e a a' : ℝ} (ha : 0 < a) (ha' : 0 < a')
    (h : Upto e a a') : |Real.log a' - Real.log a| ≤ Real.log 2 * e := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hb := (upto_iff ha ha').1 h
  have heq : |Real.logb 2 a - Real.logb 2 a'| =
      |Real.log a - Real.log a'| / Real.log 2 := by
    rw [Real.logb, Real.logb, ← sub_div, abs_div, abs_of_pos hlog2]
  rw [heq] at hb
  have hc := (div_le_iff₀ hlog2).1 hb
  rw [abs_sub_comm]
  simpa [mul_comm] using hc

/-- Convert a natural-log estimate back to the bit-error predicate. -/
lemma upto_of_abs_log_sub_le {c e x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : |Real.log y - Real.log x| ≤ c * (Real.log 2 * e)) : Upto (c * e) x y := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [upto_iff hx hy]
  rw [Real.logb, Real.logb, ← sub_div, abs_div, abs_of_pos hlog2,
    abs_sub_comm (Real.log x) (Real.log y)]
  apply (div_le_iff₀ hlog2).2
  calc
    |Real.log y - Real.log x| ≤ c * (Real.log 2 * e) := h
    _ = c * e * Real.log 2 := by ring

/-- The one-step menu-mean estimate with the factor at the actual menu cardinality. -/
lemma tiltedMean_upto_cardFactor {t : Finset A} (ht : t.Nonempty) {s e : ℝ}
    (hs : 1 ≤ s) {q q' : A → ℝ} (hq : ∀ a ∈ t, 0 < q a)
    (hq' : ∀ a ∈ t, 0 < q' a) (h : ∀ a ∈ t, Upto e (q a) (q' a)) :
    Upto (cardFactor t.card s * e) (tiltedMean t s q) (tiltedMean t s q') := by
  have hinput : ∀ a ∈ t, |Real.log (q' a) - Real.log (q a)| ≤ Real.log 2 * e :=
    fun a ha => abs_log_sub_le_of_upto (hq a ha) (hq' a ha) (h a ha)
  have hlip := abs_menuLogTilted_sub_le ht hs (fun a => Real.log (q a))
    (fun a => Real.log (q' a) - Real.log (q a)) hinput
  have hadd : (fun a => Real.log (q a) + (Real.log (q' a) - Real.log (q a))) =
      (fun a => Real.log (q' a)) := by
    funext a
    ring
  rw [hadd, menuLogTilted_log ht hq', menuLogTilted_log ht hq] at hlip
  exact upto_of_abs_log_sub_le (tiltedMean_pos_of_positive ht hq)
    (tiltedMean_pos_of_positive ht hq') hlip

/-- The same estimate with any larger action budget in the factor. -/
lemma tiltedMean_upto_of_card_le {K : ℕ} {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ K) {s e : ℝ} (hs : 1 ≤ s) {q q' : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) (hq' : ∀ a ∈ t, 0 < q' a)
    (h : ∀ a ∈ t, Upto e (q a) (q' a)) :
    Upto (cardFactor K s * e) (tiltedMean t s q) (tiltedMean t s q') := by
  have hk : 0 < t.card := card_pos.2 ht
  have hfactor : cardFactor t.card s ≤ cardFactor K s := cardFactor_mono hk hcard hs
  have he : 0 ≤ e := by
    obtain ⟨a, ha⟩ := ht
    exact (abs_nonneg _).trans ((upto_iff (hq a ha) (hq' a ha)).1 (h a ha))
  exact (tiltedMean_upto_cardFactor ht hs hq hq' h).mono
    (tiltedMean_pos_of_positive ht hq).le (tiltedMean_pos_of_positive ht hq').le
    (mul_le_mul_of_nonneg_right hfactor he)

/-- **Finite-menu coefficient cap packaged as a `MenuMeanBound`.** -/
lemma menuMeanBound_cardFactor (Ar : Type) {K : ℕ} {s : ℝ}
    (hs : 1 ≤ s) : MenuMeanBound Ar K s (cardFactor K s) := by
  classical
  intro t ht hcard b q q' hq hq' h
  exact tiltedMean_upto_of_card_le ht hcard hs hq hq' h

end SafeAgents.Rough.FiniteMenuCap
