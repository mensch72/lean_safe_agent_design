import Trial.Rules.RoughMenuDerivative
import Trial.Rules.RoughFiniteMenuCap
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Second-order curvature of finite-menu tilted means

The second derivative along an affine path in logarithmic coordinates is a
difference of two weighted variances.  This file proves that formula and gives
exact rational curvature witnesses on three-action menus.
-/

namespace SafeAgents.Rough.Cap3.M7SecondOrder

open scoped Real
open Finset Set
open SafeAgents.Rough

variable {A : Type} [DecidableEq A]

/-- The derivative of `log (∑ a ∈ t, exp (r * (x a + l * u a)))` in `l`. -/
noncomputable def menuMomentDeriv (t : Finset A) (r : ℝ) (x u : A → ℝ) (l : ℝ) : ℝ :=
  (∑ a ∈ t, Real.exp (r * (x a + l * u a)) * (r * u a)) /
    ∑ a ∈ t, Real.exp (r * (x a + l * u a))

/-- The variance of `u` under the exponential weights with exponent `r`. -/
noncomputable def menuWeightedVar (t : Finset A) (r : ℝ) (x u : A → ℝ) (l : ℝ) : ℝ :=
  (∑ a ∈ t, Real.exp (r * (x a + l * u a)) * u a ^ 2) /
      (∑ a ∈ t, Real.exp (r * (x a + l * u a))) -
    ((∑ a ∈ t, Real.exp (r * (x a + l * u a)) * u a) /
      (∑ a ∈ t, Real.exp (r * (x a + l * u a)))) ^ 2

/-- The second derivative of the finite-menu logarithmic path, as a difference
of the numerator-weight and denominator-weight variances. -/
noncomputable def menuPathSecondRaw (t : Finset A) (s : ℝ) (x u : A → ℝ) (l : ℝ) : ℝ :=
  (s - 1) ^ 2 * menuWeightedVar t (1 - s) x u l -
    s ^ 2 * menuWeightedVar t (-s) x u l

lemma menuWeightedVar_nonneg {t : Finset A} (ht : t.Nonempty) (r : ℝ)
    (x u : A → ℝ) (l : ℝ) : 0 ≤ menuWeightedVar t r x u l := by
  let w : A → ℝ := fun a => Real.exp (r * (x a + l * u a))
  have hw : ∀ a ∈ t, 0 < w a := fun a _ => Real.exp_pos _
  have hW : 0 < ∑ a ∈ t, w a := sum_pos hw ht
  have h := Finset.sq_sum_div_le_sum_sq_div t (fun a => w a * u a) hw
  have hterm : ∀ a ∈ t, (w a * u a) ^ 2 / w a = w a * u a ^ 2 := by
    intro a ha
    field_simp [(hw a ha).ne']
  rw [sum_congr rfl hterm] at h
  have h' := div_le_div_of_nonneg_right h hW.le
  change 0 ≤ (∑ a ∈ t, w a * u a ^ 2) / (∑ a ∈ t, w a) -
    ((∑ a ∈ t, w a * u a) / (∑ a ∈ t, w a)) ^ 2
  rw [sub_nonneg, div_pow]
  calc
    (∑ a ∈ t, w a * u a) ^ 2 / (∑ a ∈ t, w a) ^ 2 =
        ((∑ a ∈ t, w a * u a) ^ 2 / (∑ a ∈ t, w a)) / (∑ a ∈ t, w a) := by
          field_simp [hW.ne']
    _ ≤ (∑ a ∈ t, w a * u a ^ 2) / (∑ a ∈ t, w a) := h'

lemma hasDerivAt_menuMomentDeriv {t : Finset A} (ht : t.Nonempty) (r : ℝ)
    (x u : A → ℝ) (l : ℝ) :
    HasDerivAt (menuMomentDeriv t r x u) (r ^ 2 * menuWeightedVar t r x u l) l := by
  have hX (a : A) : HasDerivAt (fun l : ℝ => x a + l * u a) (u a) l := by
    simpa using ((hasDerivAt_id l).mul_const (u a)).const_add (x a)
  have hterm (a : A) : HasDerivAt
      (fun l : ℝ => Real.exp (r * (x a + l * u a)))
      (Real.exp (r * (x a + l * u a)) * (r * u a)) l := by
    convert (hX a).const_mul r |>.exp using 1 <;> ring
  have hN : HasDerivAt
      (fun l : ℝ => ∑ a ∈ t, Real.exp (r * (x a + l * u a)) * (r * u a))
      (∑ a ∈ t, Real.exp (r * (x a + l * u a)) * (r * u a) * (r * u a)) l := by
    have h := HasDerivAt.sum (u := t) (fun a _ => (hterm a).mul_const (r * u a))
    convert h using 1
    ext l
    simp
  have hD : HasDerivAt
      (fun l : ℝ => ∑ a ∈ t, Real.exp (r * (x a + l * u a)))
      (∑ a ∈ t, Real.exp (r * (x a + l * u a)) * (r * u a)) l := by
    have h := HasDerivAt.sum (u := t) (fun a _ => hterm a)
    convert h using 1
    ext l
    simp
  have hDpos : 0 < ∑ a ∈ t, Real.exp (r * (x a + l * u a)) :=
    sum_pos (fun a _ => Real.exp_pos _) ht
  have hdiv := hN.div hD hDpos.ne'
  have hNderiv : (∑ a ∈ t, Real.exp (r * (x a + l * u a)) * (r * u a) * (r * u a)) =
      r ^ 2 * ∑ a ∈ t, Real.exp (r * (x a + l * u a)) * u a ^ 2 := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro a ha
    ring
  have hNscale : (∑ a ∈ t, Real.exp (r * (x a + l * u a)) * (r * u a)) =
      r * ∑ a ∈ t, Real.exp (r * (x a + l * u a)) * u a := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro a ha
    ring
  unfold menuMomentDeriv menuWeightedVar
  convert hdiv using 1
  rw [hNderiv, hNscale]
  field_simp [hDpos.ne']

lemma menuPathDerivRaw_eq_moment (t : Finset A) (s : ℝ) (x u : A → ℝ) (l : ℝ) :
    menuPathDerivRaw t s x u l =
      menuMomentDeriv t (1 - s) x u l - menuMomentDeriv t (-s) x u l := by
  rfl

lemma hasDerivAt_menuPathDerivRaw {t : Finset A} (ht : t.Nonempty) (s : ℝ)
    (x u : A → ℝ) (l : ℝ) :
    HasDerivAt (menuPathDerivRaw t s x u) (menuPathSecondRaw t s x u l) l := by
  have heq : menuPathDerivRaw t s x u =
      (fun l => menuMomentDeriv t (1 - s) x u l - menuMomentDeriv t (-s) x u l) := by
    funext l
    exact menuPathDerivRaw_eq_moment t s x u l
  rw [heq]
  have h := (hasDerivAt_menuMomentDeriv ht (1 - s) x u l).sub
    (hasDerivAt_menuMomentDeriv ht (-s) x u l)
  convert h using 1
  unfold menuPathSecondRaw
  ring

/-- The genuine second derivative of a finite-menu log path is the difference
of its two exponential-weight variances. -/
lemma hasDerivAt_deriv_menuLogPath {t : Finset A} (ht : t.Nonempty) (s : ℝ)
    (x u : A → ℝ) (l : ℝ) :
    HasDerivAt (deriv (menuLogPath t s x u)) (menuPathSecondRaw t s x u l) l := by
  have heq : deriv (menuLogPath t s x u) = menuPathDerivRaw t s x u := by
    funext y
    exact (hasDerivAt_menuLogPath_raw ht s x u y).deriv
  rw [heq]
  exact hasDerivAt_menuPathDerivRaw ht s x u l

lemma deriv_deriv_menuLogPath {t : Finset A} (ht : t.Nonempty) (s : ℝ)
    (x u : A → ℝ) (l : ℝ) :
    deriv (deriv (menuLogPath t s x u)) l = menuPathSecondRaw t s x u l :=
  (hasDerivAt_deriv_menuLogPath ht s x u l).deriv

/-- A positive derivative of the first derivative rules out global concavity. -/
lemma not_concaveOn_univ_of_hasDerivAt_deriv_pos {f f' : ℝ → ℝ} {c x : ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (h' : HasDerivAt f' c x) (hc : 0 < c) :
    ¬ ConcaveOn ℝ univ f := by
  intro hconc
  have hdiff : ∀ y ∈ (univ : Set ℝ), DifferentiableAt ℝ f y :=
    fun y _ => (hf y).differentiableAt
  have hanti := hconc.antitoneOn_deriv hdiff
  have heq : deriv f = f' := by
    funext y
    exact (hf y).deriv
  rw [heq] at hanti
  have hanti' : Antitone f' := by
    intro a b hab
    exact hanti (mem_univ a) (mem_univ b) hab
  have hnonpos := h'.nonpos_of_antitone hanti'
  linarith

/-- A negative derivative of the first derivative rules out global convexity. -/
lemma not_convexOn_univ_of_hasDerivAt_deriv_neg {f f' : ℝ → ℝ} {c x : ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (h' : HasDerivAt f' c x) (hc : c < 0) :
    ¬ ConvexOn ℝ univ f := by
  intro hconv
  have hdiff : ∀ y ∈ (univ : Set ℝ), DifferentiableAt ℝ f y :=
    fun y _ => (hf y).differentiableAt
  have hmono := hconv.monotoneOn_deriv hdiff
  have heq : deriv f = f' := by
    funext y
    exact (hf y).deriv
  rw [heq] at hmono
  have hmono' : Monotone f' := by
    intro a b hab
    exact hmono (mem_univ a) (mem_univ b) hab
  have hnonneg := h'.nonneg_of_monotone hmono'
  linarith

/-- At exponent one every affine logarithmic path is concave: its second
derivative is minus a single weighted variance. -/
lemma concaveOn_menuLogPath_one {t : Finset A} (ht : t.Nonempty) (x u : A → ℝ) :
    ConcaveOn ℝ univ (menuLogPath t 1 x u) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_univ)
    (f' := menuPathDerivRaw t 1 x u) (f'' := menuPathSecondRaw t 1 x u) ?_ ?_ ?_ ?_
  · exact (continuous_iff_continuousAt.mpr (fun l =>
      (hasDerivAt_menuLogPath_raw ht 1 x u l).continuousAt)).continuousOn
  · intro l _
    exact (hasDerivAt_menuLogPath_raw ht 1 x u l).hasDerivWithinAt
  · intro l _
    exact (hasDerivAt_menuPathDerivRaw ht 1 x u l).hasDerivWithinAt
  · intro l _
    have hvar := menuWeightedVar_nonneg (t := t) ht (-1) x u l
    simpa [menuPathSecondRaw] using (neg_nonpos.mpr hvar)

/-- Variance under the uniform weights on a finite menu. -/
noncomputable def menuUniformVar (t : Finset A) (u : A → ℝ) : ℝ :=
  (∑ a ∈ t, u a ^ 2) / (t.card : ℝ) - ((∑ a ∈ t, u a) / (t.card : ℝ)) ^ 2

/-- At a constant log-coordinate vector and at path parameter zero, both
exponential weights are constant, so their variance is the uniform variance. -/
lemma menuWeightedVar_uniform {t : Finset A} (ht : t.Nonempty) (r c : ℝ) (u : A → ℝ) :
    menuWeightedVar t r (fun _ => c) u 0 = menuUniformVar t u := by
  have hW : 0 < Real.exp (r * c) := Real.exp_pos _
  have hcard : 0 < (t.card : ℝ) := by exact_mod_cast card_pos.2 ht
  simp only [menuWeightedVar, menuUniformVar, zero_mul, add_zero]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_const, nsmul_eq_mul]
  field_simp [hW.ne', hcard.ne'] <;> ring

lemma menuUniformVar_nonneg {t : Finset A} (ht : t.Nonempty) (u : A → ℝ) :
    0 ≤ menuUniformVar t u := by
  rw [← menuWeightedVar_uniform ht 0 0 u]
  exact menuWeightedVar_nonneg ht 0 (fun _ => 0) u 0

/-- At a uniform menu the two weighted variances coincide, giving the exact
second-derivative factor `(s - 1)^2 - s^2 = 1 - 2s`. -/
lemma menuPathSecondRaw_uniform {t : Finset A} (ht : t.Nonempty) (s c : ℝ) (u : A → ℝ) :
    menuPathSecondRaw t s (fun _ => c) u 0 =
      ((s - 1) ^ 2 - s ^ 2) * menuUniformVar t u := by
  unfold menuPathSecondRaw
  rw [menuWeightedVar_uniform ht (1 - s) c u, menuWeightedVar_uniform ht (-s) c u]
  ring

lemma menuPathSecondRaw_uniform_nonpos {t : Finset A} (ht : t.Nonempty)
    {s : ℝ} (hs : 1 / 2 ≤ s) (c : ℝ) (u : A → ℝ) :
    menuPathSecondRaw t s (fun _ => c) u 0 ≤ 0 := by
  rw [menuPathSecondRaw_uniform ht s c u]
  have hv := menuUniformVar_nonneg ht u
  nlinarith [mul_nonneg (show 0 ≤ 2 * s - 1 by linarith) hv]

/-- A nonconstant direction on three actions, used at a uniform menu. -/
def uniformTripleDirection : Fin 3 → ℝ
  | 0 => 1
  | 1 => -1
  | _ => 0

/-- Exact negative curvature at the uniform three-action menu when `s = 3`. -/
lemma uniformTriple_secondDeriv :
    menuPathSecondRaw (Finset.univ : Finset (Fin 3)) 3 (fun _ => 0)
      uniformTripleDirection 0 = -10 / 3 := by
  rw [menuPathSecondRaw_uniform (by exact ⟨0, Finset.mem_univ 0⟩) 3 0
    uniformTripleDirection]
  norm_num [menuUniformVar, Fin.sum_univ_three, uniformTripleDirection]

/-- Log-coordinates of the positive triple `(1, 3, 3)`. -/
noncomputable def witnessTripleLogQ : Fin 3 → ℝ
  | 0 => 0
  | _ => Real.log 3

/-- The direction perturbing only the first coordinate. -/
def witnessTripleDirection : Fin 3 → ℝ
  | 0 => 1
  | _ => 0

/-- At `s = 3` and `q = (1,3,3)`, perturbation of the first log-coordinate has
strictly positive second derivative.  The numerator weights are `(9,1,1)/11`,
the denominator weights are `(27,1,1)/29`, and the two variances are `18/121`
and `54/841`. -/
lemma witnessTriple_secondDeriv :
    menuPathSecondRaw (Finset.univ : Finset (Fin 3)) 3 witnessTripleLogQ
      witnessTripleDirection 0 = 1746 / 101761 := by
  have hpow (r : ℝ) : Real.exp (r * Real.log 3) = (3 : ℝ) ^ r := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    congr 1
    ring
  have hpowNeg (r : ℝ) : Real.exp (-(r * Real.log 3)) = (3 : ℝ) ^ (-r) := by
    rw [show -(r * Real.log 3) = (-r) * Real.log 3 by ring]
    exact hpow (-r)
  have h2 : Real.exp (-(2 * Real.log 3)) = (1 / 9 : ℝ) := by
    rw [show -(2 * Real.log 3) = (-2 : ℝ) * Real.log 3 by ring, hpow]
    norm_num [Real.rpow_neg, Real.rpow_natCast]
  have h3 : Real.exp (-(3 * Real.log 3)) = (1 / 27 : ℝ) := by
    rw [show -(3 * Real.log 3) = (-3 : ℝ) * Real.log 3 by ring, hpow]
    norm_num [Real.rpow_neg, Real.rpow_natCast]
  unfold menuPathSecondRaw menuWeightedVar
  norm_num [Fin.sum_univ_three, witnessTripleLogQ, witnessTripleDirection, h2, h3]

lemma witnessTriple_secondDeriv_pos :
    0 < menuPathSecondRaw (Finset.univ : Finset (Fin 3)) 3 witnessTripleLogQ
      witnessTripleDirection 0 := by
  rw [witnessTriple_secondDeriv]
  norm_num

/-- The positive curvature witness is a genuine obstruction to concavity of
the corresponding logarithmic path, not just a formal sign computation. -/
lemma not_concaveOn_witnessTriple_path :
    ¬ ConcaveOn ℝ univ (menuLogPath (Finset.univ : Finset (Fin 3)) 3
      witnessTripleLogQ witnessTripleDirection) := by
  refine not_concaveOn_univ_of_hasDerivAt_deriv_pos
    (f' := menuPathDerivRaw (Finset.univ : Finset (Fin 3)) 3
      witnessTripleLogQ witnessTripleDirection) (x := 0)
    (c := menuPathSecondRaw (Finset.univ : Finset (Fin 3)) 3
      witnessTripleLogQ witnessTripleDirection 0) ?_ ?_ witnessTriple_secondDeriv_pos
  · intro y
    exact hasDerivAt_menuLogPath_raw (by exact ⟨0, Finset.mem_univ 0⟩) 3
      witnessTripleLogQ witnessTripleDirection y
  · exact hasDerivAt_menuPathDerivRaw (by exact ⟨0, Finset.mem_univ 0⟩) 3
      witnessTripleLogQ witnessTripleDirection 0

/-- The negative uniform-menu curvature witness likewise rules out global
convexity of its logarithmic path. -/
lemma not_convexOn_uniformTriple_path :
    ¬ ConvexOn ℝ univ (menuLogPath (Finset.univ : Finset (Fin 3)) 3
      (fun _ => 0) uniformTripleDirection) := by
  refine not_convexOn_univ_of_hasDerivAt_deriv_neg
    (f' := menuPathDerivRaw (Finset.univ : Finset (Fin 3)) 3
      (fun _ => 0) uniformTripleDirection) (x := 0)
    (c := menuPathSecondRaw (Finset.univ : Finset (Fin 3)) 3
      (fun _ => 0) uniformTripleDirection 0) ?_ ?_ ?_
  · intro y
    exact hasDerivAt_menuLogPath_raw (by exact ⟨0, Finset.mem_univ 0⟩) 3
      (fun _ => 0) uniformTripleDirection y
  · exact hasDerivAt_menuPathDerivRaw (by exact ⟨0, Finset.mem_univ 0⟩) 3
      (fun _ => 0) uniformTripleDirection 0
  · rw [uniformTriple_secondDeriv]
    norm_num

end SafeAgents.Rough.Cap3.M7SecondOrder
