import Trial.Levels.BracketInfo

/-!
# Exact information-policy values in the hidden-state example

The five-state example in `Trial/Levels/BracketInfo.lean` has state-wise values `0` and `1`,
but every legal policy on the hidden information state has root value `1/2`.  This file makes
the resulting least elements explicit.  In particular, restricting both sides of the minimax
game to information policies can either raise or lower the cap; no universal equality or order
with the state-policy value follows in the non-separating case.
-/

namespace SafeAgents.HiddenInfo

/-- The information-policy value is the closed value `V` used in the finite example. -/
theorem infoValue_eq_V (τ : InfoPolicy sig ℚ) :
    form.infoValue base boundary player τ R = V τ := by
  rfl

/-- With no minimising mover and hidden maximisers, the closed minimax value is `V τ`. -/
theorem muValue_nobody_player (α τ : InfoPolicy sig ℚ) :
    form.muValue base (form.liftInfo nobody α) (form.liftInfo player τ)
      boundary nobody player R = V τ := by
  rfl

/-- With hidden minimisers and no maximising mover, the closed minimax value is `V α`. -/
theorem muValue_player_nobody (α τ : InfoPolicy sig ℚ) :
    form.muValue base (form.liftInfo player α) (form.liftInfo nobody τ)
      boundary player nobody R = V α := by
  rfl

/-- **The exact hidden-information guaranteed likelihood at the root is `1/2`**.  It is
attained by either pure information policy, while the state-wise value is `0`. -/
theorem isLeast_infoGammaValues_root :
    IsLeast (form.infoGammaValues base bad player R .root) (1 / 2) := by
  constructor
  · refine ⟨pureInfo false, closedPolicy_pure false, ?_⟩
    change (1 / 2 : ℚ) = V (pureInfo false) .root
    exact (V_root_eq_half (pureInfo false) (closedPolicy_pure false)).symm
  · rintro c ⟨τ, hτ, rfl⟩
    change (1 / 2 : ℚ) ≤ V τ .root
    rw [V_root_eq_half τ hτ]

/-- The deciding mover's constant information map does not separate `left` from `right`. -/
theorem not_infoSeparates_player : ¬ form.InfoSeparates player := by
  intro h
  have heq : (.left : St) = .right := h .left .right (by intro i hi; rfl)
  cases heq

/-- **The hidden-information γ gap is strict and attained**: the state-wise value is `0`, the
least legal information-policy value is `1/2`, and the information does not separate states. -/
theorem infoGamma_gap_root :
    ¬ form.InfoSeparates player ∧
      form.coarseGamma base bad player R .root = 0 ∧
      IsLeast (form.infoGammaValues base bad player R .root) (1 / 2) := by
  exact ⟨not_infoSeparates_player, state_values.1, isLeast_infoGammaValues_root⟩

/-- **Hiding the maximisers lowers the exact root cap from `1` to `1/2`**. -/
theorem isLeast_infoMuCaps_nobody_player_root :
    IsLeast (form.infoMuCaps base bad nobody player R .root) (1 / 2) := by
  constructor
  · refine ⟨pureInfo false, ?_⟩
    constructor
    · exact base_policy
    · intro τ hτ
      change V τ .root ≤ (1 / 2 : ℚ)
      rw [V_root_eq_half τ hτ]
  · rintro c ⟨α, hα, hcap⟩
    have h := hcap (pureInfo false) (closedPolicy_pure false)
    change V (pureInfo false) .root ≤ c at h
    rwa [V_root_eq_half (pureInfo false) (closedPolicy_pure false)] at h

/-- **Hiding the minimisers raises the exact root cap from `0` to `1/2`**. -/
theorem isLeast_infoMuCaps_player_nobody_root :
    IsLeast (form.infoMuCaps base bad player nobody R .root) (1 / 2) := by
  constructor
  · refine ⟨pureInfo false, ?_⟩
    constructor
    · exact closedPolicy_pure false
    · intro τ hτ
      change V (pureInfo false) .root ≤ (1 / 2 : ℚ)
      rw [V_root_eq_half (pureInfo false) (closedPolicy_pure false)]
  · rintro c ⟨α, hα, hcap⟩
    have hlegal : (closedPolicy α).IsPolicyAtDraws form := hα
    have h := hcap (pureInfo false) hlegal
    change V α .root ≤ c at h
    rwa [V_root_eq_half α hlegal] at h

/-- **Non-separating information gives no universal minimax comparison**.  The same checked
model has state-policy caps `1` and `0`, but information-policy caps `1/2` in both orientations. -/
theorem infoMuCaps_gap_directions :
    form.coarseMu base bad nobody player R .root = 1 ∧
      form.coarseMu base bad player nobody R .root = 0 ∧
      IsLeast (form.infoMuCaps base bad nobody player R .root) (1 / 2) ∧
      IsLeast (form.infoMuCaps base bad player nobody R .root) (1 / 2) := by
  exact ⟨(state_values).2.2.2.1, (state_values).2.2.2.2,
    isLeast_infoMuCaps_nobody_player_root, isLeast_infoMuCaps_player_nobody_root⟩

end SafeAgents.HiddenInfo
