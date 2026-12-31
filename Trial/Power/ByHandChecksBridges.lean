import Trial.Rules.RoughApart

namespace SafeAgents.ByHandChecksRemaining

open Hierarchy Constrained Finset
open Pile (One sit)
open TwoBridges (Walk model world bothWeak found)

/-- The equal prior weights on the two correlated bridge worlds. -/
noncomputable def bridgePrior : Bool → ℝ := fun _ => 1 / 2

/-- The move law of a bridge world, viewed as an `Events` law for Bayes' forecast. -/
noncomputable def bridgeEvent (weak : Bool) : Events Unit (One Walk) :=
  fun past s => (world weak).asWorld.move past s ()

/-- On a one-state situation, the bridge world's event law is the pure `found` transition. -/
theorem bridgeEvent_sit (weak : Bool) (past : List (Sit Unit (One Walk))) (s : Walk) :
    bridgeEvent weak past (sit s) = Meas.pure (sit (found weak s)) := by
  simp [bridgeEvent, OpenHier.asWorld, world, Pile.plain, Meas.map, Meas.pure, sit]

/-- X179: the independent model and the equal average over the two worlds. -/
theorem x179_together {p : Sit Unit (One Walk) → Unit → ℝ} (hp : ∀ s, p s () = 1) :
    model.endMean bothWeak p (sit .start) = 1 / 4 ∧
      1 / 2 * (world false).endMean bothWeak p (sit .start) +
        1 / 2 * (world true).endMean bothWeak p (sit .start) = 1 / 2 :=
  TwoBridges.together hp

/-- X179: after a weak first bridge, the independent model still assigns chance `1/2`
to a weak second bridge (equivalently, to finishing in `across true`). -/
theorem x179_independent_after_weak :
    model.after bothWeak (sit (.between true)) () = 1 / 2 := by
  unfold TwoBridges.model
  rw [Pile.after_sit]
  rw [Meas.expect_add, Meas.expect_smul, Meas.expect_smul, Meas.expect_pure, Meas.expect_pure]
  norm_num [found, bothWeak, sit, smul_eq_mul]

/-- The likelihood of the observed first weak bridge is zero in the sound-only world and
one in the weak-only world. -/
theorem bridgeLikelihood_first_weak (weak : Bool) :
    Events.likely (bridgeEvent weak) [sit .start] (sit (.between true)) =
      if weak then 1 else 0 := by
  cases weak
  · have hne : sit (Walk.between false) ≠ sit (Walk.between true) := by
      simp [sit]
    simp [Events.likely, bridgeEvent_sit, Meas.pure, found, hne]
  · simp [Events.likely, bridgeEvent_sit, Meas.pure, found]

/-- The total likelihood of the observed first weak bridge under the equal prior is `1/2`. -/
theorem bridgeLikelihoodAll_first_weak :
    Events.likelyAll bridgePrior bridgeEvent [sit .start] (sit (.between true)) = 1 / 2 := by
  norm_num [Events.likelyAll, bridgePrior, Fintype.sum_bool, bridgeLikelihood_first_weak]

/-- X179, Bayes' rule: after a weak first bridge, the posterior weight of the weak-only
world is `1` (and hence that of the sound-only world is `0`). -/
theorem x179_posterior_weak_world :
    (Events.likelyAll bridgePrior bridgeEvent [sit .start] (sit (.between true)))⁻¹ *
      (bridgePrior true *
        Events.likely (bridgeEvent true) [sit .start] (sit (.between true))) = 1 := by
  rw [bridgeLikelihoodAll_first_weak, bridgeLikelihood_first_weak]
  norm_num [bridgePrior]

/-- X179, Bayes' rule: after a weak first bridge, the forecast assigns probability `1`
to another weak bridge. This is the forecast's value, not the independent model's `1/2`. -/
theorem x179_forecast_second_weak :
    Events.forecast bridgePrior bridgeEvent [sit .start] (sit (.between true))
      (sit (.across true)) = 1 := by
  classical
  rw [Events.forecast, if_neg (by rw [bridgeLikelihoodAll_first_weak]; norm_num)]
  simp only [Fintype.sum_bool, bridgePrior, bridgeLikelihoodAll_first_weak,
    bridgeLikelihood_first_weak]
  have hstep :
      (bridgeEvent true [[⟨(), Walk.start⟩]] [⟨(), Walk.between true⟩])
        [⟨(), Walk.across true⟩] = 1 := by
    change (bridgeEvent true [[⟨(), Walk.start⟩]] (sit (.between true)))
      (sit (.across true)) = 1
    rw [bridgeEvent_sit]
    simp [Meas.pure, found, sit]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  norm_num
  exact hstep

end SafeAgents.ByHandChecksRemaining
