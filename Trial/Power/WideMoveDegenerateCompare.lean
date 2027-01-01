import Trial.Power.WideMoveDirectChoice
import Trial.Power.WideMoveDurationZero

/-!
# Comparison and uniqueness for degenerate present-stay Move rules

When `β = 0`, the soft rule ignores all action values.  When `η = 0`, both the
ordinary and the stay-inclusive action values vanish.  In either case a Move
behaviour is therefore exactly a behaviour which is uniform at every nonterminal
state, for completely arbitrary durations.  This gives uniqueness away from
terminal states without any `Fits`, continuity, or compactness hypothesis.
-/

namespace SafeAgents.WideOpen.MoveDegenerateCompare

open MeasureTheory
open SafeAgents.WideOpen.DirectChoice (uniformLaw)

variable {H A Ar J S Y : Type} [MeasurableSpace Y]

/-- At zero sharpness the soft rule on the full menu is the reference uniform law,
independently of its scores. -/
theorem softRule_eq_uniformLaw_of_beta_eq_zero {Ar : Type} [Fintype Ar]
    (Q : Ar → ℝ) (b : Ar) :
    softRule Finset.univ 0 Q b = uniformLaw Ar b := by
  simp [softRule, DirectChoice.uniformLaw]

/-- A zero score function gives the reference uniform law at every sharpness. -/
theorem softRule_eq_uniformLaw_of_zero_scores {Ar : Type} [Fintype Ar]
    (β : ℝ) (b : Ar) :
    softRule Finset.univ β (fun _ => 0) b = uniformLaw Ar b := by
  simp [softRule, DirectChoice.uniformLaw]

variable (O : WideOpen H A Ar J S Y) [Fintype Ar] [Fintype H] [Fintype A]
variable {φ φ' : S → Ar → ℝ} {m : MetricPar}

/-- At zero sharpness the stay-inclusive soft rule is uniform for arbitrary durations. -/
theorem widePiMove_eq_uniformLaw_of_beta_eq_zero
    (hβ : m.β = 0) (Vbar : H → S → ℝ) (VLbar : S → ℝ) (x : S) (b : Ar) :
    (O.under φ).widePiMove m Vbar VLbar x b = uniformLaw Ar b := by
  rw [WideModel.widePiMove, hβ]
  exact softRule_eq_uniformLaw_of_beta_eq_zero _ _

/-- At zero sharpness the ordinary soft rule is the same uniform law. -/
theorem widePi_eq_uniformLaw_of_beta_eq_zero
    (hβ : m.β = 0) (Vbar : H → S → ℝ) (VLbar : S → ℝ) (x : S) (b : Ar) :
    (O.under φ).widePi m Vbar VLbar x b = uniformLaw Ar b := by
  rw [WideModel.widePi, hβ]
  exact softRule_eq_uniformLaw_of_beta_eq_zero _ _

/-- At zero `η` the stay-inclusive soft rule is uniform for arbitrary durations. -/
theorem widePiMove_eq_uniformLaw_of_eta_eq_zero
    (hη : m.η = 0) (Vbar : H → S → ℝ) (VLbar : S → ℝ) (x : S) (b : Ar) :
    (O.under φ).widePiMove m Vbar VLbar x b = uniformLaw Ar b := by
  rw [WideModel.widePiMove]
  have hQ : (O.under φ).wideQMove m Vbar VLbar x = fun _ => 0 := by
    funext c
    simp [WideModel.wideQMove, levelL, hη]
  rw [hQ]
  exact softRule_eq_uniformLaw_of_zero_scores _ _

/-- At zero `η` the ordinary soft rule is the same uniform law. -/
theorem widePi_eq_uniformLaw_of_eta_eq_zero
    (hη : m.η = 0) (Vbar : H → S → ℝ) (VLbar : S → ℝ) (x : S) (b : Ar) :
    (O.under φ).widePi m Vbar VLbar x b = uniformLaw Ar b := by
  rw [WideModel.widePi]
  have hQ : (O.under φ).wideQ m Vbar VLbar x = fun _ => 0 := by
    funext c
    simp [WideModel.wideQ, levelL, hη]
  rw [hQ]
  exact softRule_eq_uniformLaw_of_zero_scores _ _

/-- **Zero-sharpness characterization.**  No condition on durations or on the model's
analytic soundness is needed. -/
theorem followsMove_iff_uniform_of_beta_eq_zero
    (hβ : m.β = 0) (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    O.FollowsMove m Vbar VLbar φ ↔
      IsBehaviour φ ∧ ∀ x ∉ O.terminal, φ x = uniformLaw Ar := by
  constructor
  · rintro ⟨hφ, hmove⟩
    refine ⟨hφ, fun x hx => ?_⟩
    funext b
    rw [hmove x hx b]
    exact widePiMove_eq_uniformLaw_of_beta_eq_zero O hβ Vbar VLbar x b
  · rintro ⟨hφ, huniform⟩
    refine ⟨hφ, fun x hx b => ?_⟩
    rw [huniform x hx]
    exact (widePiMove_eq_uniformLaw_of_beta_eq_zero O hβ Vbar VLbar x b).symm

/-- **Zero-`η` characterization.**  Again the durations are unrestricted. -/
theorem followsMove_iff_uniform_of_eta_eq_zero
    (hη : m.η = 0) (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    O.FollowsMove m Vbar VLbar φ ↔
      IsBehaviour φ ∧ ∀ x ∉ O.terminal, φ x = uniformLaw Ar := by
  constructor
  · rintro ⟨hφ, hmove⟩
    refine ⟨hφ, fun x hx => ?_⟩
    funext b
    rw [hmove x hx b]
    exact widePiMove_eq_uniformLaw_of_eta_eq_zero O hη Vbar VLbar x b
  · rintro ⟨hφ, huniform⟩
    refine ⟨hφ, fun x hx b => ?_⟩
    rw [huniform x hx]
    exact (widePiMove_eq_uniformLaw_of_eta_eq_zero O hη Vbar VLbar x b).symm

/-- With zero sharpness, counting the present stay gives exactly the ordinary rule. -/
theorem followsMove_iff_follows_of_beta_eq_zero
    (hβ : m.β = 0) (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    O.FollowsMove m Vbar VLbar φ ↔ O.Follows m Vbar VLbar φ := by
  have hπ : ∀ x, (O.under φ).widePiMove m Vbar VLbar x =
      (O.under φ).widePi m Vbar VLbar x := by
    intro x
    funext b
    rw [widePiMove_eq_uniformLaw_of_beta_eq_zero O hβ Vbar VLbar x b,
      widePi_eq_uniformLaw_of_beta_eq_zero O hβ Vbar VLbar x b]
  constructor
  · rintro ⟨hφ, hmove⟩
    refine ⟨hφ, fun x hx b => ?_⟩
    rw [hmove x hx b]
    exact congrFun (hπ x) b
  · rintro ⟨hφ, hfollow⟩
    refine ⟨hφ, fun x hx b => ?_⟩
    rw [hfollow x hx b]
    exact (congrFun (hπ x) b).symm

/-- With zero `η`, counting the present stay gives exactly the ordinary rule. -/
theorem followsMove_iff_follows_of_eta_eq_zero
    (hη : m.η = 0) (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    O.FollowsMove m Vbar VLbar φ ↔ O.Follows m Vbar VLbar φ := by
  have hπ : ∀ x, (O.under φ).widePiMove m Vbar VLbar x =
      (O.under φ).widePi m Vbar VLbar x := by
    intro x
    funext b
    rw [widePiMove_eq_uniformLaw_of_eta_eq_zero O hη Vbar VLbar x b,
      widePi_eq_uniformLaw_of_eta_eq_zero O hη Vbar VLbar x b]
  constructor
  · rintro ⟨hφ, hmove⟩
    refine ⟨hφ, fun x hx b => ?_⟩
    rw [hmove x hx b]
    exact congrFun (hπ x) b
  · rintro ⟨hφ, hfollow⟩
    refine ⟨hφ, fun x hx b => ?_⟩
    rw [hfollow x hx b]
    exact (congrFun (hπ x) b).symm

/-- Zero-sharpness Move behaviours agree at every nonterminal state, without any
soundness or topology assumption. -/
theorem followsMove_unique_of_beta_eq_zero
    (hβ : m.β = 0) (Vbar : H → S → ℝ) (VLbar : S → ℝ)
    (hφ : O.FollowsMove m Vbar VLbar φ) (hφ' : O.FollowsMove m Vbar VLbar φ')
    {x : S} (hx : x ∉ O.terminal) : φ x = φ' x := by
  have h₁ := (followsMove_iff_uniform_of_beta_eq_zero O hβ Vbar VLbar).1 hφ
  have h₂ := (followsMove_iff_uniform_of_beta_eq_zero O hβ Vbar VLbar).1 hφ'
  exact (h₁.2 x hx).trans (h₂.2 x hx).symm

/-- Zero-`η` Move behaviours agree at every nonterminal state, without any soundness
or topology assumption. -/
theorem followsMove_unique_of_eta_eq_zero
    (hη : m.η = 0) (Vbar : H → S → ℝ) (VLbar : S → ℝ)
    (hφ : O.FollowsMove m Vbar VLbar φ) (hφ' : O.FollowsMove m Vbar VLbar φ')
    {x : S} (hx : x ∉ O.terminal) : φ x = φ' x := by
  have h₁ := (followsMove_iff_uniform_of_eta_eq_zero O hη Vbar VLbar).1 hφ
  have h₂ := (followsMove_iff_uniform_of_eta_eq_zero O hη Vbar VLbar).1 hφ'
  exact (h₁.2 x hx).trans (h₂.2 x hx).symm

/-- Zero durations give uniqueness away from terminal states by transfer to the
ordinary continuum rule. -/
theorem followsMove_unique_of_dur_eq_zero [Nonempty Ar]
    (hO : O.Fits) (hζ : 0 < m.ζ) (hdur : ∀ b x y, O.dur b x y = 0)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ)
    (hφ : O.FollowsMove m Vbar VLbar φ) (hφ' : O.FollowsMove m Vbar VLbar φ')
    {x : S} (hx : x ∉ O.terminal) : φ x = φ' x := by
  exact SafeAgents.WideOpen.follows_unique (O := O) (m := m) (Vbar := Vbar) (VLbar := VLbar)
    hO hζ ((O.followsMove_iff_follows_of_dur_eq_zero hdur m Vbar VLbar).1 hφ)
    ((O.followsMove_iff_follows_of_dur_eq_zero hdur m Vbar VLbar).1 hφ') hx

/-- Zero robot discount gives uniqueness away from terminal states for arbitrary
durations, by transfer to the ordinary continuum rule. -/
theorem followsMove_unique_of_omegaR_eq_zero [Nonempty Ar]
    (hO : O.Fits) (hζ : 0 < m.ζ) (hω : m.ωr = 0)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ)
    (hφ : O.FollowsMove m Vbar VLbar φ) (hφ' : O.FollowsMove m Vbar VLbar φ')
    {x : S} (hx : x ∉ O.terminal) : φ x = φ' x := by
  exact SafeAgents.WideOpen.follows_unique (O := O) (m := m) (Vbar := Vbar) (VLbar := VLbar)
    hO hζ ((DurationZero.followsMove_iff_follows_of_omegaR_eq_zero O hω Vbar VLbar).1 hφ)
    ((DurationZero.followsMove_iff_follows_of_omegaR_eq_zero O hω Vbar VLbar).1 hφ') hx

/-- Positive-duration existence with uniqueness of the nonterminal part at zero
sharpness.  Terminal states remain intentionally unconstrained. -/
theorem exists_followsMove_and_unique_of_beta_eq_zero [Nonempty Ar]
    (hβ : m.β = 0) (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    ∃ φ, O.FollowsMove m Vbar VLbar φ ∧
      ∀ φ', O.FollowsMove m Vbar VLbar φ' →
        ∀ x ∉ O.terminal, φ' x = φ x := by
  obtain ⟨φ, hφ⟩ := DirectChoice.exists_followsMove_of_beta_eq_zero O hβ Vbar VLbar
  refine ⟨φ, hφ, fun φ' hφ' x hx => ?_⟩
  exact followsMove_unique_of_beta_eq_zero O hβ Vbar VLbar hφ' hφ hx

/-- Positive-duration existence with uniqueness of the nonterminal part at zero `η`. -/
theorem exists_followsMove_and_unique_of_eta_eq_zero [Nonempty Ar]
    (hη : m.η = 0) (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    ∃ φ, O.FollowsMove m Vbar VLbar φ ∧
      ∀ φ', O.FollowsMove m Vbar VLbar φ' →
        ∀ x ∉ O.terminal, φ' x = φ x := by
  obtain ⟨φ, hφ⟩ := DirectChoice.exists_followsMove_of_eta_eq_zero O hη Vbar VLbar
  refine ⟨φ, hφ, fun φ' hφ' x hx => ?_⟩
  exact followsMove_unique_of_eta_eq_zero O hη Vbar VLbar hφ' hφ hx

end SafeAgents.WideOpen.MoveDegenerateCompare
