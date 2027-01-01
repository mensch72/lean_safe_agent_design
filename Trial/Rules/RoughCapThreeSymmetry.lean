import Trial.Rules.RoughStructuralMenus
import Trial.Rules.RoughMenuNormalize
import Trial.Rules.RoughTripleBounds

/-!
# Coefficient-level symmetry and normalization for three-action menus

Relabeling and homogeneity of `tiltedMean` are already available in
`RoughStructuralMenus`, and reindexing of menu coefficients in `RoughMenuNormalize`.
This file adds the corresponding common-rescaling laws for the softmax weights and
log-path coefficients. Thus coefficient calculations may be normalized by the
smallest count without changing their absolute sum.
-/

namespace SafeAgents.Rough.Cap3.Symmetry

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.MenuNormalize SafeAgents.Rough.SupportMultiplicity
open SafeAgents.Rough.TripleBounds SafeAgents.Rough.TripleMenu

variable {A : Type} [DecidableEq A]

omit [DecidableEq A] in
/-- A common positive factor comes out of every real-power sum. -/
lemma sum_rpow_const_mul {t : Finset A} {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    (∑ a ∈ t, (r * q a) ^ x) = r ^ x * ∑ a ∈ t, q a ^ x := by
  rw [Finset.mul_sum]
  exact sum_congr rfl fun a ha => Real.mul_rpow hr.le (hq a ha).le

omit [DecidableEq A] in
/-- The denominator softmax weights are invariant under common positive rescaling. -/
lemma menuDenWeight_const_mul {t : Finset A} (ht : t.Nonempty) {s : ℝ} {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {r : ℝ} (hr : 0 < r) {a : A} (ha : a ∈ t) :
    menuDenWeight t s (fun b => r * q b) a = menuDenWeight t s q a := by
  have hD : 0 < ∑ b ∈ t, q b ^ (-s) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hrpow : r ^ (-s) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  simp only [menuDenWeight]
  rw [sum_rpow_const_mul hq hr (-s), Real.mul_rpow hr.le (hq a ha).le]
  field_simp [hD.ne', hrpow]

omit [DecidableEq A] in
/-- The numerator softmax weights are invariant under common positive rescaling. -/
lemma menuNumWeight_const_mul {t : Finset A} (ht : t.Nonempty) {s : ℝ} {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {r : ℝ} (hr : 0 < r) {a : A} (ha : a ∈ t) :
    menuNumWeight t s (fun b => r * q b) a = menuNumWeight t s q a := by
  have hD : 0 < ∑ b ∈ t, q b ^ (1 - s) :=
    sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht
  have hrpow : r ^ (1 - s) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  simp only [menuNumWeight]
  rw [sum_rpow_const_mul hq hr (1 - s), Real.mul_rpow hr.le (hq a ha).le]
  field_simp [hD.ne', hrpow]

omit [DecidableEq A] in
/-- Log-path coefficients are invariant under common positive rescaling. -/
lemma menuCoeff_const_mul {t : Finset A} (ht : t.Nonempty) {s : ℝ} {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {r : ℝ} (hr : 0 < r) {a : A} (ha : a ∈ t) :
    menuCoeff t s (fun b => r * q b) a = menuCoeff t s q a := by
  simp only [menuCoeff]
  rw [menuDenWeight_const_mul ht hq hr ha, menuNumWeight_const_mul ht hq hr ha]

omit [DecidableEq A] in
/-- The absolute coefficient sum is invariant under common positive rescaling. -/
lemma sum_abs_menuCoeff_const_mul {t : Finset A} (ht : t.Nonempty) {s : ℝ} {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {r : ℝ} (hr : 0 < r) :
    (∑ a ∈ t, |menuCoeff t s (fun b => r * q b) a|) =
      ∑ a ∈ t, |menuCoeff t s q a| := by
  apply sum_congr rfl
  intro a ha
  rw [menuCoeff_const_mul ht hq hr ha]

omit [DecidableEq A] in
/-- Every positive finite menu can be rescaled so that its smallest count is one. -/
lemma exists_min_normalized_scaling {t : Finset A} (ht : t.Nonempty) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) :
    ∃ r : ℝ, 0 < r ∧ (∀ a ∈ t, 1 ≤ r * q a) ∧ ∃ a ∈ t, r * q a = 1 := by
  obtain ⟨a₀, ha₀, hmin⟩ := exists_min_image t q ht
  refine ⟨(q a₀)⁻¹, inv_pos.2 (hq a₀ ha₀), ?_, ⟨a₀, ha₀, ?_⟩⟩
  · intro a ha
    rw [inv_mul_eq_div, le_div_iff₀ (hq a₀ ha₀)]
    simpa using hmin a ha
  · exact inv_mul_cancel₀ (hq a₀ ha₀).ne'

omit [DecidableEq A] in
/-- Normalizing by the smallest count preserves the absolute coefficient sum. -/
lemma exists_normalized_abs_menuCoeffSum {t : Finset A} (ht : t.Nonempty) (s : ℝ)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    ∃ r : ℝ, 0 < r ∧ (∀ a ∈ t, 1 ≤ r * q a) ∧ (∃ a ∈ t, r * q a = 1) ∧
      (∑ a ∈ t, |menuCoeff t s (fun b => r * q b) a|) =
        ∑ a ∈ t, |menuCoeff t s q a| := by
  obtain ⟨r, hr, hlower, a, ha, haq⟩ := exists_min_normalized_scaling ht hq
  exact ⟨r, hr, hlower, ⟨a, ha, haq⟩, sum_abs_menuCoeff_const_mul ht hq hr⟩

/-- Common positive rescaling leaves the tilted-mean error predicate unchanged. -/
lemma upto_tiltedMean_const_mul_iff {t : Finset A} (ht : t.Nonempty) {s e : ℝ}
    {q q' : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) (hq' : ∀ a ∈ t, 0 < q' a)
    {r : ℝ} (hr : 0 < r) :
    Upto e (tiltedMean t s (fun a => r * q a)) (tiltedMean t s (fun a => r * q' a)) ↔
      Upto e (tiltedMean t s q) (tiltedMean t s q') := by
  constructor
  · intro h
    have h' := h.const_mul (inv_nonneg.2 hr.le)
    rw [tiltedMean_const_mul ht hr hq, tiltedMean_const_mul ht hr hq'] at h'
    simpa only [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] using h'
  · intro h
    rw [tiltedMean_const_mul ht hr hq, tiltedMean_const_mul ht hr hq']
    exact h.const_mul hr.le

/-- The rational three-action coefficient witness, named for reuse. -/
def ratioWitnessQ : Fin 3 → ℝ := fun i => if i = 0 then 1 else 3

lemma ratioWitnessQ_pos (i : Fin 3) : 0 < ratioWitnessQ i := by
  fin_cases i <;> norm_num [ratioWitnessQ]

lemma ratioWitnessQ_coeffSum :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 3 ratioWitnessQ a|) =
      419 / 319 := by
  unfold ratioWitnessQ
  exact witness_coeffSum

/-- A common factor of two gives another exact rational coefficient witness. -/
def scaledRatioWitnessQ : Fin 3 → ℝ := fun i => 2 * ratioWitnessQ i

lemma scaledRatioWitnessQ_coeffSum :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 3 scaledRatioWitnessQ a|) =
      419 / 319 := by
  have h := sum_abs_menuCoeff_const_mul
    (t := (Finset.univ : Finset (Fin 3))) (s := 3) (q := ratioWitnessQ)
    (by exact ⟨0, by simp⟩) (fun a _ => ratioWitnessQ_pos a) (r := 2) (by norm_num)
  unfold scaledRatioWitnessQ
  exact h.trans ratioWitnessQ_coeffSum

/-- Swapping the first two actions gives the same exact rational witness. -/
def swappedRatioWitnessQ : Fin 3 → ℝ :=
  fun i => ratioWitnessQ (Equiv.swap 0 1 i)

lemma swappedRatioWitnessQ_coeffSum :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 3 swappedRatioWitnessQ a|) =
      419 / 319 := by
  norm_num [menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_three,
    swappedRatioWitnessQ, ratioWitnessQ, Equiv.swap_apply_def,
    Real.rpow_neg, Real.rpow_natCast]

end SafeAgents.Rough.Cap3.Symmetry
