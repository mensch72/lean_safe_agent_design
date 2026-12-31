import Trial.Power.WideMoveAlgebra

/-!
# Direct witnesses for degenerate stay-inclusive Move rules

These are the cases in which the present-law fixed point disappears: zero sharpness
makes the soft rule independent of its scores, and zero `η` makes every `levelL`
score zero.  No continuity or measurability assumption is needed.
-/

namespace SafeAgents.WideOpen.DirectChoice

open MeasureTheory

variable {H A Ar J S Y : Type} [MeasurableSpace Y]

/-- The uniform law, written as a zero-score soft rule so that its probability
proofs are the existing `softRule` lemmas. -/
noncomputable def uniformLaw (Ar : Type) [Fintype Ar] : Ar → ℝ :=
  softRule Finset.univ 0 (fun _ => 0)

/-- The explicit uniform law is a behaviour at every state. -/
theorem uniformLaw_isBehaviour (S : Type) (Ar : Type) [Fintype Ar] [Nonempty Ar] :
    IsBehaviour (fun _ : S => uniformLaw Ar) := by
  constructor
  · intro x b
    exact softRule_nonneg _ _ _ b
  · intro x
    simpa [uniformLaw] using
      (softRule_sum (t := (Finset.univ : Finset Ar)) Finset.univ_nonempty 0 (fun _ => 0))

variable (O : WideOpen H A Ar J S Y) [Fintype Ar] [Fintype H] [Fintype A]

/-- Zero sharpness gives a following behaviour for arbitrary durations. -/
theorem exists_followsMove_of_beta_eq_zero [Nonempty Ar] {m : MetricPar}
    (hβ : m.β = 0) (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    ∃ φ, O.FollowsMove m Vbar VLbar φ := by
  let φ : S → Ar → ℝ := fun _ => uniformLaw Ar
  have hφ : IsBehaviour φ := uniformLaw_isBehaviour S Ar
  refine ⟨φ, hφ, fun x hx b => ?_⟩
  simp [φ, uniformLaw, WideModel.widePiMove, hβ, softRule]

/-- Zero `η` makes all stay-inclusive action levels zero, hence also gives a
following behaviour for arbitrary durations. -/
theorem exists_followsMove_of_eta_eq_zero [Nonempty Ar] {m : MetricPar}
    (hη : m.η = 0) (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    ∃ φ, O.FollowsMove m Vbar VLbar φ := by
  let φ : S → Ar → ℝ := fun _ => uniformLaw Ar
  have hφ : IsBehaviour φ := uniformLaw_isBehaviour S Ar
  refine ⟨φ, hφ, fun x hx b => ?_⟩
  simp [φ, uniformLaw, WideModel.widePiMove, WideModel.wideQMove, levelL, hη, softRule]

end SafeAgents.WideOpen.DirectChoice
