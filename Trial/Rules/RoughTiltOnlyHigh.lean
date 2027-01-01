import Trial.Rules.RoughActionBudgetGap

/-!
# The exact least high-regime pace depending only on the tilt

For fixed `s = β / η`, the high-β condition is `1 + β ≤ s`.  The two-action
lower bound therefore approaches `2 * s - 1` at the boundary `β = s - 1`.
This file proves that `2 * s - 1` is also sufficient uniformly on the whole
fixed-tilt high-regime family.  Consequently, no pace depending only on `s`
can improve the unrestricted equal-length pace uniformly in `β`; any strict
pointwise improvement must use `β` as well as `s`.
-/

namespace SafeAgents.Rough.TiltOnly

/-- Metric parameters with unit remaining constants and prescribed tilt `s = β / η`. -/
noncomputable def tiltPar (s β : ℝ) : MetricPar where
  ζ := 1
  ξ := 1
  η := β / s
  β := β
  p₀ := 1
  ωH := 1
  ωr := 1

lemma tiltPar_eta_pos {s β : ℝ} (hs : 0 < s) (hβ : 0 < β) :
    0 < (tiltPar s β).η := by
  exact div_pos hβ hs

lemma tiltPar_ratio {s β : ℝ} (hs : s ≠ 0) (hβ : β ≠ 0) :
    (tiltPar s β).β / (tiltPar s β).η = s := by
  simp only [tiltPar]
  field_simp

lemma tiltPar_high_iff {s β : ℝ} (hs : 0 < s) (hβ : 0 < β) :
    (tiltPar s β).η * (1 + (tiltPar s β).β) ≤ (tiltPar s β).β ↔ 1 + β ≤ s := by
  simp only [tiltPar]
  rw [show β / s * (1 + β) = β * (1 + β) / s by ring, div_le_iff₀ hs]
  constructor
  · intro h
    exact le_of_mul_le_mul_left h hβ
  · intro h
    exact mul_le_mul_of_nonneg_left h hβ.le

lemma tiltPar_evenPace {s β : ℝ} (hs : 0 < s) (hβ : 0 < β) (hhigh : 1 + β ≤ s) :
    evenPace (tiltPar s β) = 2 * s - 1 := by
  have hratio : 2 * (tiltPar s β).β / (tiltPar s β).η = 2 * s := by
    simp only [tiltPar]
    field_simp
  unfold evenPace
  rw [hratio, max_eq_right (by simp only [tiltPar]; linarith)]

/-- A single exponential sequence, with unit initial error, valid for both level and power
throughout the fixed-tilt high-regime family. -/
def TiltOnlyHighBound (s C : ℝ) : Prop :=
  ∀ β : ℝ, 0 < β → 1 + β ≤ s →
    EvenBoundsAtMost (tiltPar s β) 2 1
      (fun n => C ^ n * 1) (fun n => C ^ n * 1)

/-- The one-step two-action lower bound on a fixed-tilt model. -/
lemma tiltPar_lower_one {s β C : ℝ} (hs : 0 < s) (hβ : 0 < β)
    (h : EvenBoundsAtMost (tiltPar s β) 2 1
      (fun n => C ^ n * 1) (fun n => C ^ n * 1)) :
    1 + 2 * β ≤ C := by
  have hlower := SafeAgents.Rough.BudgetGap.evenBoundsAtMost_lower_of_two_le
    (m := tiltPar s β) (K := 2) (ε₀ := (1 : ℝ))
    (by norm_num [tiltPar]) (by norm_num [tiltPar]) (tiltPar_eta_pos hs hβ) hβ
    (by norm_num [tiltPar]) (by norm_num [tiltPar]) (by norm_num) (by norm_num) h 1
  have h1 := hlower.1
  simp only [tiltPar, pow_one, mul_one] at h1
  linarith

/-- **Exact least tilt-only high-regime pace.**  A constant `C` gives a uniform exponential
bound on the whole fixed-tilt family exactly when `2 * s - 1 ≤ C`.  The lower-bound direction
uses the existing two-action `error_grows` witnesses at the boundary `β = s - 1`; the converse
uses the unrestricted equal-length upper bound. -/
theorem tiltOnlyHighBound_iff {s C : ℝ} (hs : 1 < s) :
    TiltOnlyHighBound s C ↔ 2 * s - 1 ≤ C := by
  have hs0 : 0 < s := by linarith
  constructor
  · intro h
    have hβ : 0 < s - 1 := by linarith
    have hhigh : 1 + (s - 1) ≤ s := by linarith
    have hb := h (s - 1) hβ hhigh
    have h1 := tiltPar_lower_one hs0 hβ hb
    linarith
  · intro hC β hβ hhigh
    refine SafeAgents.Rough.BudgetGap.evenBoundsAtMost_of_upper_le
      (m := tiltPar s β) (K := 2) (ε₀ := (1 : ℝ))
      (by norm_num [tiltPar]) (tiltPar_eta_pos hs0 hβ) hβ.le (by norm_num) ?_
    have hpace : evenPace (tiltPar s β) = 2 * s - 1 :=
      tiltPar_evenPace hs0 hβ hhigh
    have hpow : ∀ n : ℕ, (2 * s - 1) ^ n * 1 ≤ C ^ n * 1 := fun n =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hC n) zero_le_one
    intro n
    constructor
    · rw [hpace]
      exact hpow n
    · calc
        evenPower (tiltPar s β) 1 n ≤ evenPace (tiltPar s β) ^ n * 1 :=
          evenPower_le hβ.le zero_le_one n
        _ = (2 * s - 1) ^ n * 1 := by rw [hpace]
        _ ≤ C ^ n * 1 := hpow n

/-- The same uniformity requirement restricted to the strict high-β regime. -/
def StrictTiltOnlyHighBound (s C : ℝ) : Prop :=
  ∀ β : ℝ, 0 < β → 1 + β < s →
    EvenBoundsAtMost (tiltPar s β) 2 1
      (fun n => C ^ n * 1) (fun n => C ^ n * 1)

/-- **The strict high-regime has the same exact tilt-only threshold.**  If `C < 2 * s - 1`,
an interior `β`, arbitrarily close to the boundary, makes the two-action lower bound exceed `C`.
Thus excluding the boundary does not permit any smaller uniform constant. -/
theorem strictTiltOnlyHighBound_iff {s C : ℝ} (hs : 1 < s) :
    StrictTiltOnlyHighBound s C ↔ 2 * s - 1 ≤ C := by
  have hs0 : 0 < s := by linarith
  constructor
  · intro h
    apply le_of_forall_lt
    intro B hB
    let b : ℝ := max 0 ((B - 1) / 2)
    have hb0 : 0 ≤ b := by
      dsimp [b]
      exact le_max_left _ _
    have hbB : (B - 1) / 2 ≤ b := by
      dsimp [b]
      exact le_max_right _ _
    have hblt : b < s - 1 := by
      dsimp [b]
      exact max_lt (by linarith) (by linarith)
    let β : ℝ := (b + (s - 1)) / 2
    have hbβ : b < β := by
      dsimp [β]
      linarith
    have hβlt : β < s - 1 := by
      dsimp [β]
      linarith
    have hβ : 0 < β := hb0.trans_lt hbβ
    have hhigh : 1 + β < s := by linarith
    have hBβ : B < 1 + 2 * β := by
      have := hbB.trans_lt hbβ
      linarith
    have h1 := tiltPar_lower_one hs0 hβ (h β hβ hhigh)
    linarith
  · intro hC β hβ hhigh
    exact (tiltOnlyHighBound_iff hs).2 hC β hβ hhigh.le

/-- The least element of the set of all uniform tilt-only high-regime exponential paces. -/
theorem isLeast_tiltOnlyHighBound {s : ℝ} (hs : 1 < s) :
    IsLeast {C : ℝ | TiltOnlyHighBound s C} (2 * s - 1) := by
  constructor
  · exact (tiltOnlyHighBound_iff hs).2 le_rfl
  · intro C hC
    exact (tiltOnlyHighBound_iff hs).1 hC

/-- The strict high-regime family has the same least uniform tilt-only pace. -/
theorem isLeast_strictTiltOnlyHighBound {s : ℝ} (hs : 1 < s) :
    IsLeast {C : ℝ | StrictTiltOnlyHighBound s C} (2 * s - 1) := by
  constructor
  · exact (strictTiltOnlyHighBound_iff hs).2 le_rfl
  · intro C hC
    exact (strictTiltOnlyHighBound_iff hs).1 hC

/-- No strictly smaller tilt-only exponential pace is valid uniformly in the high regime. -/
theorem not_tiltOnlyHighBound_of_lt {s C : ℝ} (hs : 1 < s) (hC : C < 2 * s - 1) :
    ¬ TiltOnlyHighBound s C := by
  rw [tiltOnlyHighBound_iff hs]
  exact not_le_of_gt hC

end SafeAgents.Rough.TiltOnly
