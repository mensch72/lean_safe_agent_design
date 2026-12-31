import Trial.Power.WideMoveBridge

/-!
# Audit: the unrestricted `levelL` continuity required by `WideRule.Ok`

`WideRule.Ok.score_cont` is a global `Continuous` condition.  The logarithmic
level used by `WideMoveBridge.rule` does not satisfy that condition at zero.
-/

namespace SafeAgents

open scoped Topology

/-- For nonzero `η`, `levelL η` is not continuous at zero.  Indeed, multiplying
it by `-η` recovers `Real.logb 2`, whose continuity at a point is equivalent to
that point being nonzero. -/
theorem not_continuousAt_levelL_zero {η : ℝ} (hη : η ≠ 0) :
    ¬ ContinuousAt (levelL η) 0 := by
  intro h
  have h' : ContinuousAt (fun x : ℝ => -η * levelL η x) 0 :=
    continuousAt_const.mul h
  have heq : (fun x : ℝ => -η * levelL η x) = Real.logb 2 := by
    funext x
    unfold levelL
    field_simp
  rw [heq] at h'
  exact (Real.continuousAt_logb_iff (b := 2) (x := 0) (by norm_num) (by norm_num)).1 h' rfl

/-- In particular, `levelL η` is not a global continuous function when `η ≠ 0`. -/
theorem not_continuous_levelL {η : ℝ} (hη : η ≠ 0) : ¬ Continuous (levelL η) :=
  fun h => not_continuousAt_levelL_zero hη h.continuousAt

/-- The exact scalar shape of the Move bridge score is not globally continuous
when both `η` and `β` are nonzero.  Vary only the `(true, b)` mean through zero;
all other inputs are fixed at zero. -/
theorem not_continuous_moveScore {Ar : Type} (η β : ℝ) (hη : η ≠ 0) (hβ : β ≠ 0)
    (b : Ar) : ¬ Continuous fun v : (Unit → ℝ) × (Bool × Ar → ℝ) × (Ar → ℝ) =>
      Real.log 2 * (β * levelL η (v.1 () * v.2.1 (false, b) + v.2.1 (true, b))) := by
  classical
  intro h
  let f : ℝ → (Unit → ℝ) × (Bool × Ar → ℝ) × (Ar → ℝ) := fun x =>
    (fun _ => 0, fun i => if i = (true, b) then x else 0, fun _ => 0)
  have hf : Continuous f := by
    dsimp [f]
    apply Continuous.prodMk
    · exact continuous_const
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      by_cases hi : i = (true, b)
      · subst i
        have e : (fun a : ℝ => (if (true, b) = (true, b) then a else 0)) = id := by
          funext a
          simp
        rw [e]
        exact continuous_id
      · have e : (fun a : ℝ => (if i = (true, b) then a else 0)) = fun _ => (0 : ℝ) := by
          funext a
          simp [hi]
        rw [e]
        exact continuous_const
    · exact continuous_const
  have hcomp : Continuous (fun x : ℝ => Real.log 2 * (β * levelL η x)) := by
    simpa [f, Function.comp_def] using h.comp hf
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hc : Real.log 2 * β ≠ 0 := mul_ne_zero hlog hβ
  have hs : Continuous (fun x : ℝ => (Real.log 2 * β)⁻¹ *
      (Real.log 2 * (β * levelL η x))) := continuous_const.mul hcomp
  have heq : (fun x : ℝ => (Real.log 2 * β)⁻¹ *
      (Real.log 2 * (β * levelL η x))) = levelL η := by
    funext x
    rw [show Real.log 2 * (β * levelL η x) =
      (Real.log 2 * β) * levelL η x by ring, inv_mul_cancel_left₀ hc]
  rw [heq] at hs
  exact not_continuous_levelL hη hs

/-- The bridge rule itself fails the global `score_cont` condition when `η ≠ 0`
and `β ≠ 0`. -/
theorem not_continuous_rule_score {H A Ar J S Y : Type} [MeasurableSpace Y]
    (O : WideOpen H A Ar J S Y) (m : MetricPar) [Fintype Ar]
    (hη : m.η ≠ 0) (hβ : m.β ≠ 0) (b : Ar) :
    ¬ Continuous fun v : (Unit → ℝ) × (Bool × Ar → ℝ) × (Ar → ℝ) =>
      (WideMoveBridge.rule O m).score v.1 v.2.1 v.2.2 b := by
  change ¬ Continuous fun v : (Unit → ℝ) × (Bool × Ar → ℝ) × (Ar → ℝ) =>
    Real.log 2 * (m.β * levelL m.η (v.1 () * v.2.1 (false, b) + v.2.1 (true, b)))
  exact not_continuous_moveScore m.η m.β hη hβ b

/-- Consequently the bridge rule cannot satisfy `WideRule.Ok` under those
parameter hypotheses: its `score_cont` field is globally quantified over all
real inputs, including a zero continuation mean. -/
theorem not_rule_ok_of_ne_zero {H A Ar J S Y : Type} [MeasurableSpace Y]
    [TopologicalSpace J] [TopologicalSpace S] [MeasurableSpace S] [TopologicalSpace Y]
    (O : WideOpen H A Ar J S Y) (m : MetricPar) [Fintype Ar]
    (hη : m.η ≠ 0) (hβ : m.β ≠ 0) (b : Ar) : ¬ (WideMoveBridge.rule O m).Ok := by
  intro h
  exact not_continuous_rule_score O m hη hβ b (h.score_cont b)

end SafeAgents
