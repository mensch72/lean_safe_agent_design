import Trial.Power.RoughNumbers
import Mathlib

/-!
# The exact uniform soft-rule probability bound

The usual estimate `softRule_upto` allows an error of `2 * β * e` bits.  This file shows that
this constant is exact, uniformly over all finite menus and all pairs of action values.  The
lower bound uses two actions: the distinguished action initially has weight `x`, and its value is
raised by `e` while the other action's value is lowered by `e`.  As `x` tends to zero, the ratio
of the two probabilities tends to `2 ^ (2 * β * e)`.
-/

namespace SafeAgents.Rough.SoftRuleSharp

open Filter Topology Finset
open SafeAgents.Rough

/-- A numerical bound valid for every soft-rule probability on every finite menu. -/
def UniversalSoftRuleBound (β e C : ℝ) : Prop :=
  ∀ (A : Type) (t : Finset A) (Q Q' : A → ℝ) (a : A),
    t.Nonempty → a ∈ t → (∀ b ∈ t, |Q b - Q' b| ≤ e) →
      Upto C (softRule t β Q a) (softRule t β Q' a)

/-- The standard `2βe` estimate, and every larger error, is universally valid. -/
theorem universalSoftRuleBound_of_le {β e C : ℝ} (hβ : 0 ≤ β)
    (hC : 2 * (β * e) ≤ C) : UniversalSoftRuleBound β e C := by
  intro A t Q Q' a _ ha h
  exact (softRule_upto hβ h ha).mono (softRule_nonneg _ _ _ _)
    (softRule_nonneg _ _ _ _) hC

/-- Initial action values for the two-action lower-bound family.  The first action has weight
`x`; the second has weight one. -/
noncomputable def initialQ (β x : ℝ) (b : Bool) : ℝ :=
  if b then Real.logb 2 x / β else 0

/-- Final action values: raise the first value by `e` and lower the second by `e`. -/
noncomputable def finalQ (β e x : ℝ) (b : Bool) : ℝ :=
  if b then Real.logb 2 x / β + e else -e

/-- The exact ratio of final to initial probability of the first action, after cancellation. -/
noncomputable def probabilityRatio (β e x : ℝ) : ℝ :=
  let r := (2 : ℝ) ^ (β * e)
  r * (x + 1) / (x * r + r⁻¹)

theorem initial_sub_final (β e x : ℝ) (he : 0 ≤ e) (b : Bool) :
    |initialQ β x b - finalQ β e x b| = e := by
  cases b <;> simp [initialQ, finalQ, abs_of_nonneg he]

theorem initial_weight_true {β x : ℝ} (hβ : β ≠ 0) (hx : 0 < x) :
    (2 : ℝ) ^ (β * initialQ β x true) = x := by
  simp only [initialQ, ↓reduceIte]
  rw [show β * (Real.logb 2 x / β) = Real.logb 2 x by field_simp,
    Real.rpow_logb two_pos (by norm_num) hx]

theorem initial_weight_false (β x : ℝ) :
    (2 : ℝ) ^ (β * initialQ β x false) = 1 := by
  simp [initialQ]

theorem final_weight_true {β e x : ℝ} (hβ : β ≠ 0) (hx : 0 < x) :
    (2 : ℝ) ^ (β * finalQ β e x true) = x * (2 : ℝ) ^ (β * e) := by
  simp only [finalQ, ↓reduceIte]
  rw [show β * (Real.logb 2 x / β + e) = Real.logb 2 x + β * e by field_simp,
    Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) hx]

theorem final_weight_false (β e x : ℝ) :
    (2 : ℝ) ^ (β * finalQ β e x false) = ((2 : ℝ) ^ (β * e))⁻¹ := by
  simp only [finalQ, Bool.false_eq_true, ↓reduceIte]
  rw [show β * -e = -(β * e) by ring, Real.rpow_neg two_pos.le]

theorem initial_probability {β x : ℝ} (hβ : β ≠ 0) (hx : 0 < x) :
    softRule Finset.univ β (initialQ β x) true = x / (x + 1) := by
  simp only [softRule, Finset.mem_univ, ↓reduceIte, Fintype.sum_bool]
  rw [initial_weight_true hβ hx, initial_weight_false]

theorem final_probability {β e x : ℝ} (hβ : β ≠ 0) (hx : 0 < x) :
    softRule Finset.univ β (finalQ β e x) true =
      x * (2 : ℝ) ^ (β * e) / (x * (2 : ℝ) ^ (β * e) + ((2 : ℝ) ^ (β * e))⁻¹) := by
  simp only [softRule, Finset.mem_univ, ↓reduceIte, Fintype.sum_bool]
  rw [final_weight_true hβ hx, final_weight_false]

theorem probabilityRatio_eq {β e x : ℝ} (hβ : β ≠ 0) (hx : 0 < x) :
    softRule Finset.univ β (finalQ β e x) true /
        softRule Finset.univ β (initialQ β x) true = probabilityRatio β e x := by
  rw [initial_probability hβ hx, final_probability hβ hx]
  unfold probabilityRatio
  dsimp only
  have hr : 0 < (2 : ℝ) ^ (β * e) := Real.rpow_pos_of_pos two_pos _
  have hd : x * (2 : ℝ) ^ (β * e) + ((2 : ℝ) ^ (β * e))⁻¹ ≠ 0 := by positivity
  field_simp [hx.ne', hd]

theorem tendsto_probabilityRatio (β e : ℝ) :
    Tendsto (probabilityRatio β e) (𝓝 0) (𝓝 ((2 : ℝ) ^ (2 * (β * e)))) := by
  let r : ℝ := (2 : ℝ) ^ (β * e)
  have hr : 0 < r := Real.rpow_pos_of_pos two_pos _
  change Tendsto (fun x : ℝ => r * (x + 1) / (x * r + r⁻¹)) (𝓝 0)
    (𝓝 ((2 : ℝ) ^ (2 * (β * e))))
  have hnum : Tendsto (fun x : ℝ => r * (x + 1)) (𝓝 0) (𝓝 (r * (0 + 1))) :=
    tendsto_const_nhds.mul (tendsto_id.add tendsto_const_nhds)
  have hden : Tendsto (fun x : ℝ => x * r + r⁻¹) (𝓝 0) (𝓝 (0 * r + r⁻¹)) :=
    (tendsto_id.mul tendsto_const_nhds).add tendsto_const_nhds
  have hlim := hnum.div hden (by simp [hr.ne'])
  have hval : r * (0 + 1) / (0 * r + r⁻¹) = (2 : ℝ) ^ (2 * (β * e)) := by
    simp only [zero_add, mul_one, zero_mul]
    rw [div_eq_mul_inv, inv_inv]
    dsimp [r]
    rw [← Real.rpow_add two_pos]
    congr 1
    ring
  rwa [hval] at hlim

/-- No universal error smaller than `2βe` can work when `β > 0`. -/
theorem two_mul_beta_mul_le_of_universalSoftRuleBound {β e C : ℝ}
    (hβ : 0 < β) (he : 0 ≤ e) (hF : UniversalSoftRuleBound β e C) :
    2 * (β * e) ≤ C := by
  have hratio : ∀ x : ℝ, 0 < x → probabilityRatio β e x ≤ (2 : ℝ) ^ C := by
    intro x hx
    have herr : ∀ b ∈ (Finset.univ : Finset Bool),
        |initialQ β x b - finalQ β e x b| ≤ e := by
      intro b _
      rw [initial_sub_final β e x he b]
    have h := hF Bool Finset.univ (initialQ β x) (finalQ β e x) true
      Finset.univ_nonempty (Finset.mem_univ true) herr
    have hp : 0 < softRule Finset.univ β (initialQ β x) true := by
      rw [initial_probability hβ.ne' hx]
      positivity
    rw [← probabilityRatio_eq hβ.ne' hx]
    exact (div_le_iff₀ hp).2 h.2
  have hlim : Tendsto (probabilityRatio β e) (𝓝[>] (0 : ℝ))
      (𝓝 ((2 : ℝ) ^ (2 * (β * e)))) :=
    (tendsto_probabilityRatio β e).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hle : (2 : ℝ) ^ (2 * (β * e)) ≤ (2 : ℝ) ^ C := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hratio x hx
  have hlog := (Real.logb_le_logb one_lt_two (Real.rpow_pos_of_pos two_pos _)
    (Real.rpow_pos_of_pos two_pos _)).2 hle
  simpa only [Real.logb_rpow two_pos (by norm_num)] using hlog

/-- **The exact least universal soft-rule probability error.**  For positive softness and a
nonnegative action-value error, a numerical bound is valid on every finite menu exactly when it
is at least `2βe`.  The upper bound is `softRule_upto`; the reverse inequality is the two-action
limit above. -/
theorem universalSoftRuleBound_iff {β e C : ℝ} (hβ : 0 < β) (he : 0 ≤ e) :
    UniversalSoftRuleBound β e C ↔ 2 * (β * e) ≤ C := by
  constructor
  · exact two_mul_beta_mul_le_of_universalSoftRuleBound hβ he
  · exact universalSoftRuleBound_of_le hβ.le

/-- At zero softness every nonnegative error is valid, and no negative error is valid. -/
theorem zero_le_of_universalSoftRuleBound_of_beta_eq_zero {β e C : ℝ}
    (hβ : β = 0) (he : 0 ≤ e) (hF : UniversalSoftRuleBound β e C) : 0 ≤ C := by
  subst β
  let Q : Bool → ℝ := fun _ => 0
  have herr : ∀ b ∈ (Finset.univ : Finset Bool), |Q b - Q b| ≤ e := by
    intro b _
    simpa using he
  have h := hF Bool Finset.univ Q Q true Finset.univ_nonempty
    (Finset.mem_univ true) herr
  have hp : softRule Finset.univ 0 Q true = 1 / 2 := by
    norm_num [softRule, Q, Fintype.sum_bool]
  rw [hp] at h
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ C := by
    nlinarith [h.1]
  have hlog := (Real.logb_le_logb one_lt_two zero_lt_one
    (Real.rpow_pos_of_pos two_pos C)).2 h1
  simpa using hlog

/-- **Reduction to the uniform rule at `β = 0`.**  The exact least universal probability error
is then zero, independently of the action-value error. -/
theorem universalSoftRuleBound_iff_of_beta_eq_zero {β e C : ℝ}
    (hβ : β = 0) (he : 0 ≤ e) :
    UniversalSoftRuleBound β e C ↔ 0 ≤ C := by
  constructor
  · exact zero_le_of_universalSoftRuleBound_of_beta_eq_zero hβ he
  · intro hC
    apply universalSoftRuleBound_of_le (β := β) (e := e) (C := C) (hβ ▸ le_rfl)
    simpa [hβ] using hC

end SafeAgents.Rough.SoftRuleSharp
