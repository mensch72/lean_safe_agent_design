import Trial.Power.UncertainIndependentHierarchy
import Trial.Power.UncertainCorrelatedWait
import Trial.Power.RandNeededCountFan

/-!
# Observed random-wait hierarchy steps and the exact mean-discount condition

For a finite observation type `S`, `observedNext σ (J s)` is the joint law of
the random wait and the next observed situation.  The situation-only discount
and transition row are its two marginals.  The count recursion implies the
mean-discount `TimeRule` exactly when the wait discount and the continuation
powerlessness are uncorrelated under `J s`.  Full independence is sufficient,
but stronger than necessary.
-/

namespace SafeAgents.Uncertain.RandomWaitObserved

open Finset WholeLow WholeMetric
open SafeAgents.Uncertain.IndependentHierarchy

variable {H A Ar ι : Type} {St : ι → Type}

/-- Lift a joint wait/observation law to a joint wait/situation law. -/
noncomputable def observedNext {S : Type} (σ : S → Sit ι St)
    (J : Meas ℝ (RandTime × S)) : Meas ℝ (RandTime × Sit ι St) :=
  Meas.map (fun m => (m.1, σ m.2)) J

/-- The landing marginal of an observed joint law. -/
noncomputable def landingMarginal {S : Type} (J : Meas ℝ (RandTime × S)) :
    Meas ℝ S :=
  Meas.map Prod.snd J

/-- The mean exponential wait discount of each observed joint law. -/
noncomputable def observedMeanDiscount {S : Type} (ω : ℝ)
    (J : S → Meas ℝ (RandTime × S)) : S → ℝ :=
  fun s => Meas.expect (J s) fun m => RandTime.disc ω m.1

/-- The situation transition row given by the landing marginals. -/
noncomputable def observedTransition {S : Type}
    (J : S → Meas ℝ (RandTime × S)) : S → S → ℝ :=
  fun s s' => landingMarginal (J s) s'

/-- The exact extra condition beyond the two marginals: the random discount
and the continuation powerlessness have zero covariance. -/
def DiscountContinuationUncorrelated {S : Type} (η ω : ℝ)
    (J : S → Meas ℝ (RandTime × S)) (L : S → ℝ) (s : S) : Prop :=
  Meas.expect (J s) (fun m => RandTime.disc ω m.1 * lowOf η (L m.2)) =
    observedMeanDiscount ω J s * Meas.expect (J s) (fun m => lowOf η (L m.2))

/-- Expectation of a function of the landing is the transition-row sum. -/
theorem expect_landingMarginal {S : Type} [Fintype S]
    (J : Meas ℝ (RandTime × S)) (f : S → ℝ) :
    Meas.expect J (fun m => f m.2) = ∑ s', landingMarginal J s' * f s' := by
  rw [← expect_eq_finset_sum (landingMarginal J) f]
  rw [landingMarginal, Meas.expect_map]

/-- For one probability law, the count-step expectation equals the factorized
mean-discount expression iff discount and continuation are uncorrelated. -/
theorem expect_observedStep_iff {S : Type} [Fintype S]
    {J : Meas ℝ (RandTime × S)} (hJ : Meas.IsProb J)
    (η κ ω p : ℝ) (L : S → ℝ) :
    (Meas.expect J (fun m =>
        κ * (1 - RandTime.disc ω m.1) * lowOf η p +
          RandTime.disc ω m.1 * lowOf η (L m.2)) =
      κ * (1 - Meas.expect J (fun m => RandTime.disc ω m.1)) * lowOf η p +
        Meas.expect J (fun m => RandTime.disc ω m.1) *
          ∑ s', landingMarginal J s' * lowOf η (L s')) ↔
    Meas.expect J (fun m => RandTime.disc ω m.1 * lowOf η (L m.2)) =
      Meas.expect J (fun m => RandTime.disc ω m.1) *
        Meas.expect J (fun m => lowOf η (L m.2)) := by
  have hlanding := expect_landingMarginal J (fun s => lowOf η (L s))
  have himm : Meas.expect J (fun m =>
      κ * (1 - RandTime.disc ω m.1) * lowOf η p) =
      κ * lowOf η p - (κ * lowOf η p) *
        Meas.expect J (fun m => RandTime.disc ω m.1) := by
    have hfun : (fun m : RandTime × S =>
        κ * (1 - RandTime.disc ω m.1) * lowOf η p) =
        (fun m => κ * lowOf η p -
          (κ * lowOf η p) * RandTime.disc ω m.1) := by
      funext m
      ring
    rw [hfun, expect_sub_fun, expect_const, hJ.2, expect_mul_left]
    ring
  rw [Meas.expect_add_fun, himm, ← hlanding]
  constructor <;> intro h <;> linear_combination h

/-- Powerlessness of the actual count-derived hierarchy value at an off-edge
observed situation is expectation under the displayed observed joint law. -/
theorem lowOf_randomL_observedStep {S : Type} [Fintype H]
    (σ : S → Sit ι St) {Hy : Hierarchy ℝ RandTime H A Ar ι St}
    (hT : Hy.Timed) (n : Numbers) (hn : n.Ok) (p₀ : ℝ)
    (Vbar : H → Sit ι St → ℝ) (Lbar : Sit ι St → ℝ)
    (J : S → Meas ℝ (RandTime × S))
    (hJ : ∀ s, ¬ Hy.IsEdge (σ s) → Hy.nextLaw (σ s) = observedNext σ (J s))
    (s : S) (hs : ¬ Hy.IsEdge (σ s)) :
    lowOf n.η (randomL n p₀ Hy Vbar Lbar (σ s)) =
      Meas.expect (J s) (fun m =>
        n.κ * (1 - RandTime.disc n.ωr m.1) *
            lowOf n.η (randomP n p₀ Hy Vbar (σ s)) +
          RandTime.disc n.ωr m.1 *
            lowOf n.η (randomL n p₀ Hy Vbar Lbar (σ m.2))) := by
  have hstep := randomL_step hT n hn p₀ Vbar Lbar hs
  have hmove : IsMoveLaw (Hy.nextData (randomL n p₀ Hy Vbar Lbar) (σ s)) :=
    hT.isMoveLaw_nextData le_rfl _ hs
  have hlow := congrArg (lowOf n.η) hstep
  rw [lowOf_lowRuleUnit hn.η_pos.ne' hn.κ_pos
    (RandTime.isDisc_disc hn.ωr_pos) _ hmove] at hlow
  apply hlow.trans
  simp only [Hierarchy.nextData, hJ s hs, observedNext, Meas.map_map,
    Meas.expect_map, Function.comp_def]

/-- At an off-edge observation, the actual hierarchy count satisfies its
situation-only `TimeRule` equation iff discount and continuation are
uncorrelated.  No independence assumption is hidden in this equivalence. -/
theorem timeRuleAt_randomL_observed_iff {S : Type} [Fintype S] [Fintype H]
    (σ : S → Sit ι St) {Hy : Hierarchy ℝ RandTime H A Ar ι St}
    (hT : Hy.Timed) (n : Numbers) (hn : n.Ok) (p₀ : ℝ)
    (Vbar : H → Sit ι St → ℝ) (Lbar : Sit ι St → ℝ)
    (J : S → Meas ℝ (RandTime × S)) (hJprob : ∀ s, Meas.IsProb (J s))
    (hJ : ∀ s, ¬ Hy.IsEdge (σ s) → Hy.nextLaw (σ s) = observedNext σ (J s))
    (s : S) (hs : ¬ Hy.IsEdge (σ s)) :
    (lowOf n.η (randomL n p₀ Hy Vbar Lbar (σ s)) =
      n.κ * (1 - observedMeanDiscount n.ωr J s) *
          lowOf n.η (randomP n p₀ Hy Vbar (σ s)) +
        observedMeanDiscount n.ωr J s *
          ∑ s', observedTransition J s s' *
            lowOf n.η (randomL n p₀ Hy Vbar Lbar (σ s'))) ↔
      DiscountContinuationUncorrelated n.η n.ωr J
        (fun s => randomL n p₀ Hy Vbar Lbar (σ s)) s := by
  rw [lowOf_randomL_observedStep σ hT n hn p₀ Vbar Lbar J hJ s hs]
  simpa only [observedMeanDiscount, observedTransition,
    DiscountContinuationUncorrelated] using
    (expect_observedStep_iff (hJprob s) n.η n.κ n.ωr
      (randomP n p₀ Hy Vbar (σ s))
      (fun s' => randomL n p₀ Hy Vbar Lbar (σ s')))

/-- **Exact sufficient condition for a random-wait hierarchy.**  If every
observed off-edge joint law has uncorrelated wait discount and continuation
powerlessness, and the edge equations are supplied separately, then the
count-derived metric powers obey `TimeRule` with the marginal mean discounts
and landing transition rows. -/
theorem timeRule_randomL_of_observedUncorrelated {S : Type} [Fintype S] [Fintype H]
    (σ : S → Sit ι St) {Hy : Hierarchy ℝ RandTime H A Ar ι St}
    (hT : Hy.Timed) (n : Numbers) (hn : n.Ok) (p₀ : ℝ)
    (Vbar : H → Sit ι St → ℝ) (Lbar : Sit ι St → ℝ)
    (J : S → Meas ℝ (RandTime × S)) (hJprob : ∀ s, Meas.IsProb (J s))
    (hJ : ∀ s, ¬ Hy.IsEdge (σ s) → Hy.nextLaw (σ s) = observedNext σ (J s))
    (hedge : ∀ s, Hy.IsEdge (σ s) →
      lowOf n.η (randomL n p₀ Hy Vbar Lbar (σ s)) =
        n.κ * (1 - observedMeanDiscount n.ωr J s) *
            lowOf n.η (randomP n p₀ Hy Vbar (σ s)) +
          observedMeanDiscount n.ωr J s *
            ∑ s', observedTransition J s s' *
              lowOf n.η (randomL n p₀ Hy Vbar Lbar (σ s')))
    (hU : ∀ s, ¬ Hy.IsEdge (σ s) → DiscountContinuationUncorrelated n.η n.ωr J
      (fun s => randomL n p₀ Hy Vbar Lbar (σ s)) s) :
    TimeRule n.η n.κ (observedMeanDiscount n.ωr J) (observedTransition J)
      (fun s => randomP n p₀ Hy Vbar (σ s))
      (fun s => randomL n p₀ Hy Vbar Lbar (σ s)) := by
  intro s
  by_cases hs : Hy.IsEdge (σ s)
  · exact hedge s hs
  · exact (timeRuleAt_randomL_observed_iff σ hT n hn p₀ Vbar Lbar J hJprob hJ s hs).2
      (hU s hs)

/-- **The covariance condition is also necessary.**  Thus counts plus the two
marginals do not generally imply `TimeRule`: any off-edge failure of this
condition is a counterexample. -/
theorem observedUncorrelated_of_timeRule_randomL {S : Type} [Fintype S] [Fintype H]
    (σ : S → Sit ι St) {Hy : Hierarchy ℝ RandTime H A Ar ι St}
    (hT : Hy.Timed) (n : Numbers) (hn : n.Ok) (p₀ : ℝ)
    (Vbar : H → Sit ι St → ℝ) (Lbar : Sit ι St → ℝ)
    (J : S → Meas ℝ (RandTime × S)) (hJprob : ∀ s, Meas.IsProb (J s))
    (hJ : ∀ s, ¬ Hy.IsEdge (σ s) → Hy.nextLaw (σ s) = observedNext σ (J s))
    (h : TimeRule n.η n.κ (observedMeanDiscount n.ωr J) (observedTransition J)
      (fun s => randomP n p₀ Hy Vbar (σ s))
      (fun s => randomL n p₀ Hy Vbar Lbar (σ s)))
    (s : S) (hs : ¬ Hy.IsEdge (σ s)) :
    DiscountContinuationUncorrelated n.η n.ωr J
      (fun s => randomL n p₀ Hy Vbar Lbar (σ s)) s :=
  (timeRuleAt_randomL_observed_iff σ hT n hn p₀ Vbar Lbar J hJprob hJ s hs).1 (h s)

end SafeAgents.Uncertain.RandomWaitObserved
