import Trial.Rules.EndlessRuleContinuation
import Trial.Rules.EndlessRoomDifferent

/-!
# Why the positive-exponent rule is not a value-reparameterisation of the zero-exponent rule

At `β = 0`, `ruleOf` is independent of the long-term values.  In the one-room model with two
actions, the positive-exponent rule is not: changing only the value outside changes the probability
of staying.  Consequently no zero-exponent auxiliary model can identify the positive-exponent rule
for **all** value functions with its own rule by transforming only the value argument.  This does not
rule out a correspondence restricted to steady solutions, or one that also changes the policy or
situation representation.
-/

namespace SafeAgents.OpenHier.EndlessRoomDifferent

open Hierarchy Constrained

variable (m : MetricPar) (d : Bool → ℝ) (y : Finset (Option Unit × Bool))
variable (aim : Bool → Meas ℝ ℝ) (e v : ℝ)

/-- Changing only the outside value from `1` to `2` changes the probability of staying whenever
`β / η` is nonzero.  This is the value-dependence that a zero-exponent auxiliary rule cannot have. -/
theorem ruleOf_vals_one_ne_vals_two (hβ : m.β ≠ 0) (hη : m.η ≠ 0) :
    (roomData m d y aim e v).ruleOf (vals 1 1) home true ≠
      (roomData m d y aim e v).ruleOf (vals 2 1) home true := by
  intro hrule
  have e0 := rule_home (m := m) (d := d) (y := y) (aim := aim) (e := e) (v := v)
    (W := vals 1 1) (by norm_num [home, vals]) (by norm_num [away, vals]) true
  have e1 := rule_home (m := m) (d := d) (y := y) (aim := aim) (e := e) (v := v)
    (W := vals 2 1) (by norm_num [home, vals]) (by norm_num [away, vals]) true
  rw [e0, e1] at hrule
  simp only [home, away, vals, Real.one_rpow] at hrule
  norm_num at hrule
  have hpos : 0 < (1 : ℝ) + 2 ^ (-(m.β / m.η)) := by positivity
  field_simp [hpos.ne'] at hrule
  have hpow : (2 : ℝ) ^ (-(m.β / m.η)) = 1 := by linarith
  have hexp : -(m.β / m.η) = 0 := by
    exact (Real.rpow_right_inj (x := (2 : ℝ)) (y := -(m.β / m.η)) (z := 0)
      (by norm_num) (by norm_num)).1 (by simpa using hpow)
  have hdiv : m.β / m.η = 0 := by linarith
  exact hβ (div_eq_zero_iff.mp hdiv |>.resolve_right hη)

/-- No zero-exponent auxiliary model with the same situation and action types can represent the
positive-exponent room rule for all value functions by transforming only the value argument.  The
auxiliary model's durations, edge data, menu and other parameters are arbitrary. -/
theorem no_zero_beta_value_only_reduction {M : OpenHier Unit Unit Bool Unit Room}
    (hM : M.par.β = 0) (hβ : m.β ≠ 0) (hη : m.η ≠ 0) :
    ¬ ∃ φ : (Sit Unit Room → ℝ) → (Sit Unit Room → ℝ),
      ∀ (W : Sit Unit Room → ℝ) (a : Bool),
        (roomData m d y aim e v).ruleOf W home a = M.ruleOf (φ W) home a := by
  rintro ⟨φ, hφ⟩
  apply ruleOf_vals_one_ne_vals_two m d y aim e v hβ hη
  calc
    (roomData m d y aim e v).ruleOf (vals 1 1) home true =
        M.ruleOf (φ (vals 1 1)) home true := hφ _ _
    _ = M.ruleOf (φ (vals 2 1)) home true :=
      ruleOf_eq_of_beta_eq_zero hM _ _ _ _
    _ = (roomData m d y aim e v).ruleOf (vals 2 1) home true := (hφ _ _).symm

/-- In particular, merely resetting `β` to zero in the same room data cannot give a value-only
reduction to `steady_exactly_one_of_beta_eq_zero`. -/
theorem no_value_only_reduction_to_beta_zero (hβ : m.β ≠ 0) (hη : m.η ≠ 0) :
    ¬ ∃ φ : (Sit Unit Room → ℝ) → (Sit Unit Room → ℝ),
      ∀ (W : Sit Unit Room → ℝ) (a : Bool),
        (roomData m d y aim e v).ruleOf W home a =
          (roomData {m with β := 0} d y aim e v).ruleOf (φ W) home a :=
  no_zero_beta_value_only_reduction (m := m) (d := d) (y := y) (aim := aim) (e := e) (v := v)
    (M := roomData {m with β := 0} d y aim e v) (by simp [roomData]) hβ hη

end SafeAgents.OpenHier.EndlessRoomDifferent
