import Trial.Power.SMSplitGoalSit

/-!
# Trial: Splitting a wait with the goals kept: the repaired claims follow from weak coverage

* `SMSplitGoal.aimSitWorld` proves `AimSitWorld` (the matchers of `splitWorld` carry the
  situation, so the equality is by cases on the refined states, not `rfl`).
* `SplitExposureBy.instPathStepEnd`: the exposure gives the claim with P at the end state, for
  every class and split condition (the proof of `TimedSit.instPath_stepPath_iff`).
* The repairs of round 1 and their variants then follow from `GoalSplitCoverage` alone, which is
  proved in `Trial/Power/SMSplitGoalGac.lean` (`goalSplitCoverage`); the claims without the
  hypothesis are in `Trial/Power/SMSplitGoalVerdict.lean`.
-/

namespace SafeAgents

open TimedSit

namespace SMSplitGoal

open SMSplitExposure

/-- **`AimSitWorld` holds**: the split world does not read the record.

It has no parameters; the result is `AimSitWorld`. -/
theorem aimSitWorld : AimSitWorld := by
  intro σ T h g
  unfold splitWorld
  congr 1
  congr 1
  all_goals first
    | (funext a; cases a <;> rfl)
    | (funext a b; cases b <;> rfl)
    | (funext m; rcases m with ⟨s, e, y, a, d⟩; cases s <;> cases y <;> cases d <;> rfl)

end SMSplitGoal

/-- **The exposure gives the claim with P at the end state**, for every class of situations
and split condition: the values that the splits show are those of the step path, by the
constancy.

* `A`: the class of situations (implicit)
* `Q`: the split condition (implicit)
* `h`: the exposure

The result is `InstPathStepEndBy A Q`. -/
theorem SplitExposureBy.instPathStepEnd {A : TimedSit ℝ → Prop} {Q : SplitCond}
    (h : SplitExposureBy A Q) : InstPathStepEndBy A Q := by
  intro P σ x hist qs y hA ha hp he hC hP
  have hm := startSeq_timeMono hA.2 x hist hp.2.1
  have hl : σ.W.startSeq x hist = x :: (hist.filter fun m => σ.W.wp m.e m.y).map Move.dst :=
    rfl
  obtain ⟨a₀, w₀, ha₀, hw₀⟩ := σ.time_endState hA.2 x hist hp.2.1
  have hy : y = σ.ppv P w₀ := by
    obtain ⟨qs', hq'⟩ := eventPairs_append_singleton (σ.ppv P) σ.t a₀ w₀
    rw [← ha₀, he] at hq'
    exact (Prod.mk.inj (List.cons.inj (List.append_inj' hq' rfl).2).1).1
  rw [hl] at hm he ha₀
  have core := stepPath_eventPairs (σ.ppv P) σ.t _ x qs y hm he
  have hend : ∀ u, σ.t (EventGameForm.endState x hist) - σ.t x ≤ u → stepPath qs y u = y := by
    intro u hu
    rw [show u = (σ.t x + u) - σ.t x by ring, core (σ.t x + u) a₀ [] w₀ ha₀ (by linarith)
      (by simp), hy]
  refine ⟨fun u hu => stepPath_neg qs y hu, fun u hu hD => ⟨?_, fun p₀ hv => ?_⟩,
    fun u hu => by rw [hend u hu, hP]⟩
  · obtain ⟨σ', ι, new, hist', a, b, z, h1, h2, h3, h4, h5, h6, h7⟩ :=
      h σ x hist hA ha hp u hu hD
    exact ⟨σ'.ppv P z, σ', ι, new, hist', a, b, z, h1, h2, h3, h4, h5, h6, h7, rfl⟩
  · obtain ⟨a, b, w, hd, hw, hb, rfl⟩ := hC u p₀ hu hD hv
    rw [hl] at hd
    rw [show u = (σ.t x + u) - σ.t x by ring]
    exact core (σ.t x + u) a b w hd (by linarith) fun z hz => by
      have := hb z hz; linarith

/-- The value of round 1 is the value by `goalUnit`.

* `P`, `σ`, `x`, `hist`, `u`, `p₀`: the aggregate, the situation, the start state, the play,
  the age and the value

The result is `GoalInstValue P σ x hist u p₀ ↔ InstValueBy goalUnit P σ x hist u p₀`. -/
theorem goalInstValue_iff (P : PPObject ℝ) (σ : TimedSit ℝ) (x : σ.X)
    (hist : List (Move σ.S σ.X)) (u p₀ : ℝ) :
    GoalInstValue P σ x hist u p₀ ↔ InstValueBy goalUnit P σ x hist u p₀ := by
  constructor
  · rintro ⟨σ', ι, new, μ, γ, hist', a, b, y, h1, h2, h3, h4⟩
    exact ⟨σ', ι, new, hist', a, b, y, h1, ⟨h2, μ, γ, h3⟩, h4⟩
  · rintro ⟨σ', ι, new, hist', a, b, y, h1, ⟨h2, μ, γ, h3⟩, h4⟩
    exact ⟨σ', ι, new, μ, γ, hist', a, b, y, h1, h2, h3, h4⟩

/-- **The path repair of round 1 follows from the claim by `goalUnit` on the class of unit
weights.**

* `h`: the claim with P at the end state for unit weights and `goalUnit`

The result is `SMGoalInstPathStepEndClaimUnit`. -/
theorem smGoalInstPathStepEndClaimUnit_of_by
    (h : InstPathStepEndBy (fun σ => σ.Unit) goalUnit) : SMGoalInstPathStepEndClaimUnit := by
  intro P σ x hist qs y hA hU hp he hC hP
  have h' := h P σ x hist qs y hA hU hp he
    (fun u p₀ hu hD hv => hC u p₀ hu hD ((goalInstValue_iff P σ x hist u p₀).2 hv)) hP
  refine ⟨h'.1, fun u hu hD => ⟨?_, fun p₀ hv => ?_⟩, h'.2.2⟩
  · obtain ⟨p₀, hv⟩ := (h'.2.1 u hu hD).1
    exact ⟨p₀, (goalInstValue_iff P σ x hist u p₀).2 hv⟩
  · exact (h'.2.1 u hu hD).2 p₀ ((goalInstValue_iff P σ x hist u p₀).1 hv)

namespace SMSplitGoal

/-- **Weak coverage gives the first repair of the exposure** (`SMGoalSplitExposureUnit`).

* `hC`: the weak coverage of the split with the record

The result is `SMGoalSplitExposureUnit`. -/
theorem smGoalSplitExposureUnit_of_cover (hC : GoalSplitCoverage) : SMGoalSplitExposureUnit :=
  smGoalSplitExposureUnit_of_coverage aimSitWorld hC

/-- **Weak coverage gives the first repair of the claim with P at the end state**
(`SMGoalInstPathStepEndClaimUnit`).

* `hC`: the weak coverage of the split with the record

The result is `SMGoalInstPathStepEndClaimUnit`. -/
theorem smGoalInstPathStepEndClaimUnit_of_cover (hC : GoalSplitCoverage) :
    SMGoalInstPathStepEndClaimUnit :=
  smGoalInstPathStepEndClaimUnit_of_by
    (smGoalSplitExposureUnit_iff.1 (smGoalSplitExposureUnit_of_cover hC)).instPathStepEnd

/-- **Weak coverage gives the strict variants**, exposure and claim with P at the end state,
with general weights and with unit weights.

* `hC`: the weak coverage of the split with the record

The result is the conjunction of the four claims. -/
theorem strict_of_cover (hC : GoalSplitCoverage) :
    SMGoalStrictSplitExposureW ∧ SMGoalStrictInstPathStepEndClaimW ∧
      SMGoalStrictSplitExposureUnit ∧ SMGoalStrictInstPathStepEndClaimUnit :=
  ⟨exposure_strictW_of_coverage aimSitWorld hC,
    (exposure_strictW_of_coverage aimSitWorld hC).instPathStepEnd,
    exposure_strictUnit_of_coverage aimSitWorld hC,
    (exposure_strictUnit_of_coverage aimSitWorld hC).instPathStepEnd⟩

/-- **Weak coverage gives the second repair** (no condition on the weights), exposure and
claim with P at the end state.

* `hC`: the weak coverage of the split with the record

The result is `SMGoalSplitExposureW ∧ SMGoalInstPathStepEndClaimW`. -/
theorem goalW_of_cover (hC : GoalSplitCoverage) :
    SMGoalSplitExposureW ∧ SMGoalInstPathStepEndClaimW :=
  ⟨smGoalSplitExposureW_of_coverage aimSitWorld hC,
    (smGoalSplitExposureW_of_coverage aimSitWorld hC).instPathStepEnd⟩

end SMSplitGoal

end SafeAgents
