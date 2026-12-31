import Trial.GoalFree.RevealCherry
import Trial.Power.TrajCountRound
import SafeAgents.Power.Axioms.CountWeighted

/-!
# `HumanModel.trajCount` and RevealingGoals on the stochastic cherry

The bridge `HumanModel.ReadsRound.trajCount_eq_n2Count` identifies the trajectory count with
`n2Count` on a Round model with singleton goals and equal masses.  On the one-round cherry,
`cherry_n2Count_eq_capabilitySum` identifies that count with the sum of the powers of the
RevealingGoals capabilities.  The theorems below compose the two comparisons, with the record
explicitly constrained to read the same cherry model.
-/

open Finset
open scoped Classical

noncomputable section

namespace SafeAgents
namespace GoalFree

open SafeAgents RevealingGoals

/-- States of the event-game image of the one-round cherry. -/
abbrev CherryImageState := RoundState (Fin 3) Unit (TreeAct (Fin 3))

/-- Goal families used for the trajectory-count record on the cherry image. -/
abbrev CherryTrajGoalFamily := GoalSet CherryImageState CherryImageState CherryImageState ℝ

/-- A waiting-time discount which is one at no wait and `γ` at every positive wait. -/
noncomputable def cherryWaitDiscount (γ : ℝ) : WaitLaw ℝ → ℝ :=
  fun w => if w = WaitLaw.none then 1 else γ

@[simp] theorem cherryWaitDiscount_none (γ : ℝ) :
    cherryWaitDiscount γ WaitLaw.none = 1 := by
  simp [cherryWaitDiscount]

@[simp] theorem cherryWaitDiscount_fixed (γ : ℝ) :
    cherryWaitDiscount γ (WaitLaw.fixed 1) = γ := by
  simp [cherryWaitDiscount, WaitLaw.none, WaitLaw.fixed, FinDist.pure]

/-- Every state of the cherry has unit mass. -/
theorem cherryHalf_mass_eq_one : ∀ s, cherryHalf.mass s = 1 :=
  FinTree.weightedModel_mass cherryTree (fun _ => 1 / 2) fun _ => 1

/-- **Comparison for every trajectory-count record reading the cherry.**  At the root,
`H.trajCount` is exactly the sum of the `ζ`-th powers of the three RevealingGoals capabilities. -/
theorem cherry_trajCount_eq_capabilitySum_of_readsRound (γ ζ : ℝ) (hγ : 0 ≤ γ) (hζ : 0 < ζ)
    (πh : Fin 1 → Fin 3 → FinDist ℝ (TreeAct (Fin 3)))
    (H : HumanModel cherryHalf.toRoundForm.sig CherryTrajGoalFamily
      CherryImageState CherryImageState ℝ)
    (hH : HumanModel.ReadsRound cherryHalf H 0) :
    H.trajCount cherryHalf.toWorld
        (cherryHalf.toRoundForm.toGame.weight (cherryWaitDiscount γ))
        (cherryHalf.toRoundForm.toProfile (unitPolicy (K := ℝ)) πh)
        (.human 0) (goalContributionReal ζ) 1 (.round 0) =
      ∑ g : Fin 3, (cherryGame.capability cherrySat γ g) ^ ζ := by
  calc
    H.trajCount cherryHalf.toWorld
        (cherryHalf.toRoundForm.toGame.weight (cherryWaitDiscount γ))
        (cherryHalf.toRoundForm.toProfile (unitPolicy (K := ℝ)) πh)
        (.human 0) (goalContributionReal ζ) 1 (.round 0) =
        (n2Count (cherryWaitDiscount γ (WaitLaw.fixed 1)) ζ).val
          cherryHalf (unitPolicy (K := ℝ)) 0 0 :=
      hH.trajCount_eq_n2Count cherryHalf_wf cherryHalf_singletonDag.2.1
        one_pos hζ cherryHalf_mass_eq_one (cherryWaitDiscount_none γ)
        (by rw [cherryWaitDiscount_fixed]; exact hγ) cherryHalf_policy πh 0
    _ = (n2Count γ ζ).val cherryHalf (unitPolicy (K := ℝ)) 0 0 := by
      rw [cherryWaitDiscount_fixed]
    _ = ∑ g : Fin 3, (cherryGame.capability cherrySat γ g) ^ ζ :=
      cherry_n2Count_eq_capabilitySum γ ζ

/-- **A record on which the comparison holds.**  For every nonnegative round discount `γ`,
positive real exponent `ζ`, and human policy `πh`, there is a trajectory-count record `H` on the
event-game image of `cherryHalf` which reads that same Round model and satisfies the comparison. -/
theorem exists_cherry_trajCount_eq_capabilitySum (γ ζ : ℝ) (hγ : 0 ≤ γ) (hζ : 0 < ζ)
    (πh : Fin 1 → Fin 3 → FinDist ℝ (TreeAct (Fin 3))) :
    ∃ H : HumanModel cherryHalf.toRoundForm.sig CherryTrajGoalFamily
        CherryImageState CherryImageState ℝ,
      HumanModel.ReadsRound cherryHalf H 0 ∧
        H.trajCount cherryHalf.toWorld
            (cherryHalf.toRoundForm.toGame.weight (cherryWaitDiscount γ))
            (cherryHalf.toRoundForm.toProfile (unitPolicy (K := ℝ)) πh)
            (.human 0) (goalContributionReal ζ) 1 (.round 0) =
          ∑ g : Fin 3, (cherryGame.capability cherrySat γ g) ^ ζ := by
  obtain ⟨H, _hHg, hH⟩ := cherryHalf.exists_readsRound cherryHalf_singletonDag.2.1
    (fun _ => GoalSet.statePoints cherryHalf.toWorld 1)
  exact ⟨H, hH 0, cherry_trajCount_eq_capabilitySum_of_readsRound γ ζ hγ hζ πh H (hH 0)⟩

/-- The same trajectory-count comparison in closed form: the root capability is `1` and each
leaf capability is `γ / 2`. -/
theorem exists_cherry_trajCount_eq_closedForm (γ ζ : ℝ) (hγ : 0 ≤ γ) (hζ : 0 < ζ)
    (πh : Fin 1 → Fin 3 → FinDist ℝ (TreeAct (Fin 3))) :
    ∃ H : HumanModel cherryHalf.toRoundForm.sig CherryTrajGoalFamily
        CherryImageState CherryImageState ℝ,
      HumanModel.ReadsRound cherryHalf H 0 ∧
        H.trajCount cherryHalf.toWorld
            (cherryHalf.toRoundForm.toGame.weight (cherryWaitDiscount γ))
            (cherryHalf.toRoundForm.toProfile (unitPolicy (K := ℝ)) πh)
            (.human 0) (goalContributionReal ζ) 1 (.round 0) =
          1 + (γ / 2) ^ ζ + (γ / 2) ^ ζ := by
  obtain ⟨H, hH, hcount⟩ := exists_cherry_trajCount_eq_capabilitySum γ ζ hγ hζ πh
  refine ⟨H, hH, hcount.trans ?_⟩
  rw [Fin.sum_univ_three, cherryGame_capability_zero, cherryGame_capability_one,
    cherryGame_capability_two, Real.one_rpow]

/-- **Power comparison for every record reading the cherry.**  The RevealingGoals individual power
is `logb 2` of the actual `HumanModel.trajCount`, not merely of the intermediate `n2Count`. -/
theorem cherry_indPower_eq_logb_trajCount_of_readsRound (γ ζ : ℝ) (hγ : 0 ≤ γ) (hζ : 0 < ζ)
    (πh : Fin 1 → Fin 3 → FinDist ℝ (TreeAct (Fin 3)))
    (H : HumanModel cherryHalf.toRoundForm.sig CherryTrajGoalFamily
      CherryImageState CherryImageState ℝ)
    (hH : HumanModel.ReadsRound cherryHalf H 0) :
    RevealingGoals.indPower ζ (cherryGame.capability cherrySat γ) =
      Real.logb 2 (H.trajCount cherryHalf.toWorld
        (cherryHalf.toRoundForm.toGame.weight (cherryWaitDiscount γ))
        (cherryHalf.toRoundForm.toProfile (unitPolicy (K := ℝ)) πh)
        (.human 0) (goalContributionReal ζ) 1 (.round 0)) := by
  unfold RevealingGoals.indPower
  rw [cherry_trajCount_eq_capabilitySum_of_readsRound γ ζ hγ hζ πh H hH]

/-- The power comparison on an explicitly exhibited record reading the same cherry model. -/
theorem exists_cherry_indPower_eq_logb_trajCount (γ ζ : ℝ) (hγ : 0 ≤ γ) (hζ : 0 < ζ)
    (πh : Fin 1 → Fin 3 → FinDist ℝ (TreeAct (Fin 3))) :
    ∃ H : HumanModel cherryHalf.toRoundForm.sig CherryTrajGoalFamily
        CherryImageState CherryImageState ℝ,
      HumanModel.ReadsRound cherryHalf H 0 ∧
        RevealingGoals.indPower ζ (cherryGame.capability cherrySat γ) =
          Real.logb 2 (H.trajCount cherryHalf.toWorld
            (cherryHalf.toRoundForm.toGame.weight (cherryWaitDiscount γ))
            (cherryHalf.toRoundForm.toProfile (unitPolicy (K := ℝ)) πh)
            (.human 0) (goalContributionReal ζ) 1 (.round 0)) := by
  obtain ⟨H, hH, _hcount⟩ := exists_cherry_trajCount_eq_capabilitySum γ ζ hγ hζ πh
  exact ⟨H, hH, cherry_indPower_eq_logb_trajCount_of_readsRound γ ζ hγ hζ πh H hH⟩

end GoalFree
end SafeAgents
