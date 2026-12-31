import Trial.Power.Axioms.TwoRatesReleaseBackward

/-!
# Wait dominance in the finite-horizon release/wait recursion

In `AssetRelease`, the current loss is fixed before an action is chosen.  A
release with a nonnegative bonus lowers every subsequent count and clears the
availability flag.  Consequently, for a positive loss exponent, waiting is
strictly better whenever the robot discount is positive.  This file proves the
order properties of the value function, the resulting all-wait policy, and its
explicit geometric-sum value.
-/

namespace SafeAgents.TwoRates.AssetRelease

open AssetReleaseAction

/-- With no asset available, waiting is the only action and the value recursion
has a direct one-step form. -/
theorem value_unavailable_succ (a g θ Δ x : ℝ) (K : ℕ) :
    value a g θ Δ (K + 1) ⟨x, false⟩ =
      x ^ (-θ) + g * value a g θ Δ K ⟨x / a, false⟩ := by
  simp [value, menu, bestTagged, next, bonus]

/-- Adding a release option cannot increase the optimal loss. -/
theorem value_available_le_unavailable (a g θ Δ : ℝ) (ha : 0 < a) (hg : 0 ≤ g)
    (K : ℕ) (x : ℝ) (hx : 0 < x) :
    value a g θ Δ K ⟨x, true⟩ ≤ value a g θ Δ K ⟨x, false⟩ := by
  induction K generalizing x with
  | zero => exact le_rfl
  | succ K ih =>
      calc
        value a g θ Δ (K + 1) ⟨x, true⟩ =
            actionCost a g θ Δ K ⟨x, true⟩
              (policy a g θ Δ (K + 1) ⟨x, true⟩) :=
          value_succ_eq_actionCost_policy _ _ _ _ _ _
        _ ≤ actionCost a g θ Δ K ⟨x, true⟩ .wait :=
          actionCost_policy_le _ _ _ _ _ _ (wait_mem_menu _ _)
        _ ≤ actionCost a g θ Δ K ⟨x, false⟩ .wait := by
          simp only [actionCost, next, bonus, sub_zero]
          exact add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (ih (x / a) (div_pos hx ha)) hg)
        _ = value a g θ Δ (K + 1) ⟨x, false⟩ := by
          rw [value_unavailable_succ]
          simp [actionCost, next, bonus]

/-- The optimal loss is antitone in a positive current count, for either
availability flag. -/
theorem value_antitone_count (a g θ Δ : ℝ) (ha : 0 < a) (hg : 0 ≤ g)
    (hθ : 0 ≤ θ) (K : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (available : Bool) :
    value a g θ Δ K ⟨y, available⟩ ≤ value a g θ Δ K ⟨x, available⟩ := by
  induction K generalizing x y available with
  | zero => exact Real.rpow_le_rpow_of_nonpos hx hxy (neg_nonpos.mpr hθ)
  | succ K ih =>
      have hy : 0 < y := hx.trans_le hxy
      obtain ⟨act, hact, hpolicy, hvalue, _⟩ :=
        policy_spec a g θ Δ K ⟨x, available⟩
      have hactY : act ∈ menu Δ ⟨y, available⟩ := by
        rw [mem_menu_iff] at hact ⊢
        rcases hact with rfl | ⟨rfl, hav, hΔx⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨rfl, hav, hΔx.trans_le hxy⟩
      have hnextX : 0 < (next a Δ ⟨x, available⟩ act).count :=
        next_count_pos ha hx hact
      have hnextY : 0 < (next a Δ ⟨y, available⟩ act).count :=
        next_count_pos ha hy hactY
      have hcount : (next a Δ ⟨x, available⟩ act).count ≤
          (next a Δ ⟨y, available⟩ act).count := by
        cases act <;> simp only [next, bonus, sub_zero] <;> gcongr
      have hcont : value a g θ Δ K (next a Δ ⟨y, available⟩ act) ≤
          value a g θ Δ K (next a Δ ⟨x, available⟩ act) := by
        cases act with
        | wait => exact ih hnextX hcount available
        | release => exact ih hnextX hcount false
      calc
        value a g θ Δ (K + 1) ⟨y, available⟩ ≤
            actionCost a g θ Δ K ⟨y, available⟩ act := by
          rw [value_succ_eq_actionCost_policy]
          exact actionCost_policy_le _ _ _ _ _ _ hactY
        _ ≤ actionCost a g θ Δ K ⟨x, available⟩ act := by
          simp only [actionCost]
          exact add_le_add
            (Real.rpow_le_rpow_of_nonpos hx hxy (neg_nonpos.mpr hθ))
            (mul_le_mul_of_nonneg_left hcont hg)
        _ = value a g θ Δ (K + 1) ⟨x, available⟩ := hvalue.symm

/-- Strict antitonicity in the count when the loss exponent is positive. -/
theorem value_strictAnti_count (a g θ Δ : ℝ) (ha : 0 < a) (hg : 0 ≤ g)
    (hθ : 0 < θ) (K : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x < y) (available : Bool) :
    value a g θ Δ K ⟨y, available⟩ < value a g θ Δ K ⟨x, available⟩ := by
  cases K with
  | zero => exact Real.rpow_lt_rpow_of_neg hx hxy (neg_lt_zero.mpr hθ)
  | succ K =>
      have hy : 0 < y := hx.trans hxy
      obtain ⟨act, hact, _, hvalue, _⟩ := policy_spec a g θ Δ K ⟨x, available⟩
      have hactY : act ∈ menu Δ ⟨y, available⟩ := by
        rw [mem_menu_iff] at hact ⊢
        rcases hact with rfl | ⟨rfl, hav, hΔx⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨rfl, hav, hΔx.trans hxy⟩
      have hnextX : 0 < (next a Δ ⟨x, available⟩ act).count :=
        next_count_pos ha hx hact
      have hcount : (next a Δ ⟨x, available⟩ act).count ≤
          (next a Δ ⟨y, available⟩ act).count := by
        cases act <;> simp only [next, bonus, sub_zero] <;> gcongr
      have hcont : value a g θ Δ K (next a Δ ⟨y, available⟩ act) ≤
          value a g θ Δ K (next a Δ ⟨x, available⟩ act) := by
        cases act with
        | wait =>
            exact value_antitone_count a g θ Δ ha hg hθ.le K hnextX hcount available
        | release =>
            exact value_antitone_count a g θ Δ ha hg hθ.le K hnextX hcount false
      calc
        value a g θ Δ (K + 1) ⟨y, available⟩ ≤
            actionCost a g θ Δ K ⟨y, available⟩ act := by
          rw [value_succ_eq_actionCost_policy]
          exact actionCost_policy_le _ _ _ _ _ _ hactY
        _ < actionCost a g θ Δ K ⟨x, available⟩ act := by
          simp only [actionCost]
          exact add_lt_add_of_lt_of_le
            (Real.rpow_lt_rpow_of_neg hx hxy (neg_lt_zero.mpr hθ))
            (mul_le_mul_of_nonneg_left hcont hg)
        _ = value a g θ Δ (K + 1) ⟨x, available⟩ := hvalue.symm

/-- Waiting is weakly better than releasing a nonnegative bonus. -/
theorem actionCost_wait_le_release (a g θ Δ : ℝ) (ha : 0 < a) (hg : 0 ≤ g)
    (hθ : 0 ≤ θ) (hΔ : 0 ≤ Δ) (K : ℕ) {x : ℝ} (hx : 0 < x) (hΔx : Δ < x) :
    actionCost a g θ Δ K ⟨x, true⟩ .wait ≤
      actionCost a g θ Δ K ⟨x, true⟩ .release := by
  have hwait : 0 < x / a := div_pos hx ha
  have hrelease : 0 < (x - Δ) / a := div_pos (sub_pos.mpr hΔx) ha
  have hcount : (x - Δ) / a ≤ x / a := by gcongr; linarith
  have hcont : value a g θ Δ K ⟨x / a, true⟩ ≤
      value a g θ Δ K ⟨(x - Δ) / a, false⟩ :=
    (value_available_le_unavailable a g θ Δ ha hg K (x / a) hwait).trans
      (value_antitone_count a g θ Δ ha hg hθ K hrelease hcount false)
  simp only [actionCost, next, bonus, sub_zero]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcont hg)

/-- Waiting is strictly better than releasing a positive bonus when current
and future losses both matter. -/
theorem actionCost_wait_lt_release (a g θ Δ : ℝ) (ha : 0 < a) (hg : 0 < g)
    (hθ : 0 < θ) (hΔ : 0 < Δ) (K : ℕ) {x : ℝ} (hx : 0 < x) (hΔx : Δ < x) :
    actionCost a g θ Δ K ⟨x, true⟩ .wait <
      actionCost a g θ Δ K ⟨x, true⟩ .release := by
  have hwait : 0 < x / a := div_pos hx ha
  have hrelease : 0 < (x - Δ) / a := div_pos (sub_pos.mpr hΔx) ha
  have hcount : (x - Δ) / a < x / a := by
    apply (div_lt_div_iff_of_pos_right ha).mpr
    linarith
  have hcont : value a g θ Δ K ⟨x / a, true⟩ <
      value a g θ Δ K ⟨(x - Δ) / a, false⟩ :=
    (value_available_le_unavailable a g θ Δ ha hg.le K (x / a) hwait).trans_lt
      (value_strictAnti_count a g θ Δ ha hg.le hθ K hrelease hcount false)
  simp only [actionCost, next, bonus, sub_zero]
  exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hcont hg)

/-- At an unavailable state the structural policy is definitionally the sole
menu action, waiting. -/
theorem policy_unavailable_eq_wait (a g θ Δ x : ℝ) (K : ℕ) :
    policy a g θ Δ (K + 1) ⟨x, false⟩ = .wait := by
  simp [policy, menu, bestTagged]

/-- At an available state, strict wait-dominance forces the selected action to
be waiting, including when release is admissible. -/
theorem policy_available_eq_wait (a g θ Δ : ℝ) (ha : 0 < a) (hg : 0 < g)
    (hθ : 0 < θ) (hΔ : 0 < Δ) (K : ℕ) {x : ℝ} (hx : 0 < x) :
    policy a g θ Δ (K + 1) ⟨x, true⟩ = .wait := by
  obtain ⟨act, hact, hpolicy, _, _⟩ := policy_spec a g θ Δ K ⟨x, true⟩
  cases act with
  | wait => exact hpolicy
  | release =>
      exfalso
      have hΔx : Δ < x := by
        rcases mem_menu_iff.mp hact with h | h
        · cases h
        · exact h.2.2
      have hlt := actionCost_wait_lt_release a g θ Δ ha hg hθ hΔ K hx hΔx
      have hle := actionCost_policy_le a g θ Δ K ⟨x, true⟩
        (wait_mem_menu Δ ⟨x, true⟩)
      rw [hpolicy] at hle
      exact (not_lt_of_ge hle) hlt

/-- Every one-step policy at a positive state waits. -/
theorem policy_eq_wait (a g θ Δ : ℝ) (ha : 0 < a) (hg : 0 < g)
    (hθ : 0 < θ) (hΔ : 0 < Δ) (K : ℕ) (x : ℝ) (available : Bool) (hx : 0 < x) :
    policy a g θ Δ (K + 1) ⟨x, available⟩ = .wait := by
  cases available with
  | false => exact policy_unavailable_eq_wait _ _ _ _ _ _
  | true => exact policy_available_eq_wait a g θ Δ ha hg hθ hΔ K hx

/-- The complete backward-induction action list consists exclusively of waits;
in particular the asset remains closed for the whole finite horizon. -/
theorem actions_eq_replicate_wait (a g θ Δ : ℝ) (ha : 0 < a) (hg : 0 < g)
    (hθ : 0 < θ) (hΔ : 0 < Δ) (K : ℕ) (x : ℝ) (available : Bool) (hx : 0 < x) :
    actions a g θ Δ K ⟨x, available⟩ = List.replicate K .wait := by
  induction K generalizing x available with
  | zero => rfl
  | succ K ih =>
      rw [actions, policy_eq_wait a g θ Δ ha hg hθ hΔ K x available hx]
      simp only [next, bonus, sub_zero]
      rw [ih (x / a) available (div_pos hx ha), List.replicate_succ]

/-- The negative-power loss after dividing a positive count by `a`. -/
theorem div_rpow_neg_eq {x a θ : ℝ} (hx : 0 < x) (ha : 0 < a) :
    (x / a) ^ (-θ) = a ^ θ * x ^ (-θ) := by
  rw [Real.div_rpow hx.le ha.le, Real.rpow_neg ha.le]
  simp [mul_comm]

/-- Explicit value of the all-wait optimum.  There are `K + 1` loss moments,
including the terminal one, and their common ratio is `g * a ^ θ`. -/
theorem value_eq_geomSum_mul (a g θ Δ : ℝ) (ha : 0 < a) (hg : 0 < g)
    (hθ : 0 < θ) (hΔ : 0 < Δ) (K : ℕ) (x : ℝ) (available : Bool) (hx : 0 < x) :
    value a g θ Δ K ⟨x, available⟩ =
      geomSum (g * a ^ θ) (K + 1) * x ^ (-θ) := by
  induction K generalizing x available with
  | zero => simp [value, geomSum]
  | succ K ih =>
      rw [value_succ_eq_actionCost_policy,
        policy_eq_wait a g θ Δ ha hg hθ hΔ K x available hx]
      simp only [actionCost, next, bonus, sub_zero]
      rw [ih (x / a) available (div_pos hx ha), div_rpow_neg_eq hx ha]
      have hgeom : geomSum (g * a ^ θ) (K + 1 + 1) =
          1 + (g * a ^ θ) * geomSum (g * a ^ θ) (K + 1) :=
        geomSum_succ_eq _ _
      rw [hgeom]
      ring

/-- The all-wait list is feasible at every positive state. -/
theorem feasible_replicate_wait (a g θ Δ : ℝ) (ha : 0 < a) (hg : 0 < g)
    (hθ : 0 < θ) (hΔ : 0 < Δ) (K : ℕ) (x : ℝ) (available : Bool) (hx : 0 < x) :
    Feasible a Δ ⟨x, available⟩ (List.replicate K .wait) := by
  rw [← actions_eq_replicate_wait a g θ Δ ha hg hθ hΔ K x available hx]
  exact actions_feasible a g θ Δ ha K ⟨x, available⟩ hx

/-- The terminal-inclusive cost of the all-wait list is the explicit geometric
sum. -/
theorem pathCost_replicate_wait_eq_geomSum_mul (a g θ Δ : ℝ) (ha : 0 < a)
    (hg : 0 < g) (hθ : 0 < θ) (hΔ : 0 < Δ) (K : ℕ) (x : ℝ) (available : Bool)
    (hx : 0 < x) :
    pathCost a g θ Δ ⟨x, available⟩ (List.replicate K .wait) =
      geomSum (g * a ^ θ) (K + 1) * x ^ (-θ) := by
  have h := pathCost_actions a g θ Δ K ⟨x, available⟩
  rw [actions_eq_replicate_wait a g θ Δ ha hg hθ hΔ K x available hx] at h
  rw [h, value_eq_geomSum_mul a g θ Δ ha hg hθ hΔ K x available hx]

/-- Global optimality of waiting throughout the horizon: every other feasible
action list of the same length has at least the all-wait cost. -/
theorem pathCost_replicate_wait_le (a g θ Δ : ℝ) (ha : 0 < a) (hg : 0 < g)
    (hθ : 0 < θ) (hΔ : 0 < Δ) (K : ℕ) (x : ℝ) (available : Bool) (hx : 0 < x)
    (as : List AssetReleaseAction) (hlen : as.length = K)
    (hfeas : Feasible a Δ ⟨x, available⟩ as) :
    pathCost a g θ Δ ⟨x, available⟩ (List.replicate K .wait) ≤
      pathCost a g θ Δ ⟨x, available⟩ as := by
  rw [pathCost_replicate_wait_eq_geomSum_mul a g θ Δ ha hg hθ hΔ K x available hx,
    ← value_eq_geomSum_mul a g θ Δ ha hg hθ hΔ K x available hx]
  exact value_le_pathCost a g θ Δ ha hg.le K ⟨x, available⟩ hx as hlen hfeas

end SafeAgents.TwoRates.AssetRelease
