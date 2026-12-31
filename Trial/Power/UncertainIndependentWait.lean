import Trial.Power.UncertainHierarchyModelDiscount
import Trial.Power.UncertainRandomCountBridge
import Trial.Power.UncertainTimeRuleFixedPoint

/-!
# Independent random waits and model-dependent discounts

The joint law of a move is the product of its finite wait law and its finite
landing law.  Expectation over that product splits the random-wait kernel into
an immediate term and a transition term, with the mean wait discount as their
common factor.  Applying `lowOf` to the resulting `lowRuleUnit` fixed-point
equation therefore gives `Uncertain.TimeRule`.

The finite product lemmas below were adapted from the m8 swarm draft after
checking their statements against the repository APIs.  The new results are the
mean-discount bounds and the model-dependent belief lift at the end of the file.
-/

namespace SafeAgents

open Finset WholeLow

namespace Uncertain

namespace IndependentModelDiscount

open RandomCountBridge

/-- The finite landing multiset associated with a transition row and continuation powers. -/
noncomputable def transitionPairs {S : Type} [Fintype S]
    (T : S → S → ℝ) (L : S → ℝ) (s : S) : Multiset (ℝ × ℝ) :=
  Finset.univ.val.map fun s' => (T s s', L s')

/-- The mean exponential discount of a finite random wait. -/
noncomputable def meanDiscount (ω : ℝ) (D : Multiset (ℝ × ℝ)) : ℝ :=
  waitMean (expFactor ω) D

/-- One count-derived long-term-power step on an independent random-wait move. -/
noncomputable def independentCountStep {S : Type} [Fintype S]
    (η κ ω : ℝ) (D : S → Multiset (ℝ × ℝ)) (T : S → S → ℝ)
    (P L : S → ℝ) (s : S) : ℝ :=
  lowRuleUnit η κ (RandTime.disc ω) (P s)
    (independentRandMove (D s) (transitionPairs T L s))

/-- Expectation over the landing multiset is the transition-row sum. -/
theorem expect_transitionPairs {S : Type} [Fintype S]
    (T : S → S → ℝ) (L : S → ℝ) (s : S) (f : ℝ → ℝ) :
    Meas.expect (pairsLaw (transitionPairs T L s)) f =
      ∑ s', T s s' * f (L s') := by
  rw [expect_pairsLaw]
  simpa [transitionPairs, Multiset.map_map, Function.comp_def] using
    (Finset.sum_map_val (Finset.univ : Finset S) (fun s' => T s s' * f (L s')))

/-- A transition row gives a probability law on the landing multiset. -/
theorem isProb_pairsLaw_transitionPairs {S : Type} [Fintype S]
    (T : S → S → ℝ) (L : S → ℝ) (s : S) (hT : IsLaw (T s)) :
    Meas.IsProb (pairsLaw (transitionPairs T L s)) := by
  apply isProb_pairsLaw
  · intro p hp
    rw [transitionPairs] at hp
    obtain ⟨s', _, rfl⟩ := Multiset.mem_map.1 hp
    exact hT.1 s'
  · rw [transitionPairs, Multiset.map_map]
    simpa [Function.comp_def] using
      (Finset.sum_map_val (Finset.univ : Finset S) (fun s' => T s s')).symm.trans hT.2

/-- The mean discount under `waitRand` is the corresponding finite wait mean. -/
theorem expect_waitRand_disc (ω : ℝ) (D : Multiset (ℝ × ℝ)) :
    Meas.expect (waitRand D) (RandTime.disc ω) =
      waitMean (fun d => RandTime.disc ω (RandTime.sure d)) D := by
  rw [waitRand, Meas.expect_map]
  simpa [waitMean, Function.comp_def] using
    (expect_pairsLaw D (fun d => RandTime.disc ω (RandTime.sure d)))

/-- On a nonnegative finite wait, the random-duration discount is `expFactor`. -/
theorem waitMean_disc_sure {ω : ℝ} {D : Multiset (ℝ × ℝ)} (hD : IsWait D) :
    waitMean (fun d => RandTime.disc ω (RandTime.sure d)) D =
      waitMean (expFactor ω) D := by
  unfold waitMean
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro p hp
  change p.1 * RandTime.disc ω (RandTime.sure p.2) = p.1 * expFactor ω p.2
  rw [RandTime.disc_sure ω (hD.1 p hp).2]

/-- **Scalar product-expectation identity**, with the discount written as a
random-duration expectation. -/
theorem expect_independentRandMove_kernel_disc {η κ ω p : ℝ}
    {D N : Multiset (ℝ × ℝ)} (hD : IsWait D) (hN : Meas.IsProb (pairsLaw N)) :
    Meas.expect (independentRandMove D N)
        (fun m => κ * (1 - RandTime.disc ω m.1) * lowOf η p +
          RandTime.disc ω m.1 * lowOf η m.2) =
      κ * (1 - waitMean (fun d => RandTime.disc ω (RandTime.sure d)) D) * lowOf η p +
        waitMean (fun d => RandTime.disc ω (RandTime.sure d)) D *
          Meas.expect (pairsLaw N) (lowOf η) := by
  rw [expect_independentRandMove]
  have hinner (d : ℝ) :
      Meas.expect (pairsLaw N)
          (fun x => κ * (1 - RandTime.disc ω (RandTime.sure d)) * lowOf η p +
            RandTime.disc ω (RandTime.sure d) * lowOf η x) =
        κ * lowOf η p +
          (Meas.expect (pairsLaw N) (lowOf η) - κ * lowOf η p) *
            RandTime.disc ω (RandTime.sure d) := by
    rw [expect_const_add hN (RandTime.disc ω (RandTime.sure d))
      (κ * (1 - RandTime.disc ω (RandTime.sure d)) * lowOf η p) (lowOf η)]
    ring
  simp_rw [hinner]
  rw [waitMean_affine, hD.2]
  ring

/-- **Scalar product-expectation identity** in exponential coordinates.  The
wait and landing laws are independent, and `meanDiscount ω D = E[exp (-ω * D)]`. -/
theorem expect_independentRandMove_kernel {η κ ω p : ℝ}
    {D N : Multiset (ℝ × ℝ)} (hD : IsWait D) (hN : Meas.IsProb (pairsLaw N)) :
    Meas.expect (independentRandMove D N)
        (fun m => κ * (1 - RandTime.disc ω m.1) * lowOf η p +
          RandTime.disc ω m.1 * lowOf η m.2) =
      κ * (1 - meanDiscount ω D) * lowOf η p +
        meanDiscount ω D * Meas.expect (pairsLaw N) (lowOf η) := by
  unfold meanDiscount
  rw [← waitMean_disc_sure hD]
  exact expect_independentRandMove_kernel_disc hD hN

/-- The powerlessness of one independent count step is the `TimeRule` right-hand side. -/
theorem lowOf_independentCountStep {S : Type} [Fintype S] {η κ ω : ℝ}
    (hη : η ≠ 0) (hκ : 0 < κ) (hω : 0 ≤ ω)
    (D : S → Multiset (ℝ × ℝ)) (hD : ∀ s, IsWait (D s))
    (T : S → S → ℝ) (hT : ∀ s, IsLaw (T s)) (P L : S → ℝ) (s : S) :
    lowOf η (independentCountStep η κ ω D T P L s) =
      κ * (1 - meanDiscount ω (D s)) * lowOf η (P s) +
        meanDiscount ω (D s) * ∑ s', T s s' * lowOf η (L s') := by
  have hN : Meas.IsProb (pairsLaw (transitionPairs T L s)) :=
    isProb_pairsLaw_transitionPairs T L s (hT s)
  have hmove : IsMoveLaw (independentRandMove (D s) (transitionPairs T L s)) :=
    isMoveLaw_independentRandMove (hD s) hN
  have hpos : 0 < Meas.expect (independentRandMove (D s) (transitionPairs T L s))
      (fun m => κ * (1 - RandTime.disc ω m.1) * lowOf η (P s) +
        RandTime.disc ω m.1 * lowOf η m.2) := by
    apply expect_pos_on hmove.prob
    intro m _
    have hq := RandTime.disc_mem hω m.1
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg hκ.le (sub_nonneg.2 hq.2)) (lowOf_pos η (P s)).le)
      (mul_pos hq.1 (lowOf_pos η m.2))
  unfold independentCountStep
  rw [lowRuleUnit, lowOf_levelL hη hpos]
  rw [expect_independentRandMove_kernel (hD s) hN]
  rw [expect_transitionPairs T L s (lowOf η)]

/-- **Independent random waits give `TimeRule`.**  If every long-term power is
computed by the count rule on the product of its wait law and transition law,
then the mean exponential wait discount satisfies `TimeRule`; no `TimeRule` is
assumed separately. -/
theorem timeRule_of_independentCountStep {S : Type} [Fintype S] {η κ ω : ℝ}
    (hη : η ≠ 0) (hκ : 0 < κ) (hω : 0 ≤ ω)
    (D : S → Multiset (ℝ × ℝ)) (hD : ∀ s, IsWait (D s))
    (T : S → S → ℝ) (hT : ∀ s, IsLaw (T s)) (P L : S → ℝ)
    (hL : ∀ s, L s = independentCountStep η κ ω D T P L s) :
    TimeRule η κ (fun s => meanDiscount ω (D s)) T P L := by
  intro s
  rw [hL s]
  exact lowOf_independentCountStep hη hκ hω D hD T hT P L s

/-- The mean exponential discount of a lawful finite wait lies in `(0, 1]`. -/
theorem meanDiscount_pos_le_one {ω : ℝ} (hω : 0 ≤ ω)
    {D : Multiset (ℝ × ℝ)} (hD : IsWait D) :
    0 < meanDiscount ω D ∧ meanDiscount ω D ≤ 1 := by
  unfold meanDiscount
  exact waitMean_pos_le_one (f := expFactor ω) hD
    (fun d _ => expFactor_pos ω d)
    (fun d hd => expFactor_le_one hω hd)

/-- A `TimeRule` fixed point is also a fixed point of the independent count step.
This uses injectivity of `lowOf`, so the two recursions are equivalent rather than
merely having the same right-hand side after applying `lowOf`. -/
theorem eq_independentCountStep_of_timeRule {S : Type} [Fintype S] {η κ ω : ℝ}
    (hη : η ≠ 0) (hκ : 0 < κ) (hω : 0 ≤ ω)
    (D : S → Multiset (ℝ × ℝ)) (hD : ∀ s, IsWait (D s))
    (T : S → S → ℝ) (hT : ∀ s, IsLaw (T s)) (P L : S → ℝ)
    (h : TimeRule η κ (fun s => meanDiscount ω (D s)) T P L) :
    ∀ s, L s = independentCountStep η κ ω D T P L s := by
  intro s
  apply lowOf_inj hη
  rw [lowOf_independentCountStep hη hκ hω D hD T hT P L s]
  exact h s

/-- The independent count-step recursion and `TimeRule` are equivalent for a
finite situation type. -/
theorem timeRule_iff_independentCountStep {S : Type} [Fintype S] {η κ ω : ℝ}
    (hη : η ≠ 0) (hκ : 0 < κ) (hω : 0 ≤ ω)
    (D : S → Multiset (ℝ × ℝ)) (hD : ∀ s, IsWait (D s))
    (T : S → S → ℝ) (hT : ∀ s, IsLaw (T s)) (P L : S → ℝ) :
    TimeRule η κ (fun s => meanDiscount ω (D s)) T P L ↔
      ∀ s, L s = independentCountStep η κ ω D T P L s := by
  constructor
  · exact eq_independentCountStep_of_timeRule hη hκ hω D hD T hT P L
  · exact timeRule_of_independentCountStep hη hκ hω D hD T hT P L

/-- **Existence and uniqueness of the independent count-step fixed point.**
Under strict mean discounts, the contraction fixed-point theorem gives a long-term
power satisfying the count recursion, without assuming `TimeRule` separately. -/
theorem exists_unique_independentCountStep {S : Type} [Fintype S] [Nonempty S]
    {η κ ω : ℝ} (hη : η ≠ 0) (hκ : 0 < κ) (hω : 0 ≤ ω)
    (D : S → Multiset (ℝ × ℝ)) (hD : ∀ s, IsWait (D s))
    (T : S → S → ℝ) (hT : ∀ s, IsLaw (T s)) (P : S → ℝ)
    (ha₁ : ∀ s, meanDiscount ω (D s) < 1) :
    ∃! L : S → ℝ, ∀ s, L s = independentCountStep η κ ω D T P L s := by
  have ha₀ : ∀ s, 0 ≤ meanDiscount ω (D s) := fun s =>
    (meanDiscount_pos_le_one hω (hD s)).1.le
  obtain ⟨L, htime, hunique⟩ := FixedPoint.exists_unique_timeRule hη hκ
    (fun s => meanDiscount ω (D s)) T P ha₀ ha₁ hT
  refine ⟨L, (timeRule_iff_independentCountStep hη hκ hω D hD T hT P L).1 htime, ?_⟩
  intro L' hL'
  apply hunique L'
  exact (timeRule_iff_independentCountStep hη hκ hω D hD T hT P L').2 hL'

/-- The model- and situation-dependent mean exponential discount. -/
noncomputable def modelMeanDiscount {M S : Type} (ω : ℝ)
    (D : M → S → Multiset (ℝ × ℝ)) : M → S → ℝ :=
  fun m s => meanDiscount ω (D m s)

/-- **Beliefs with independent random waits and model-dependent discounts.**
Each model's long-term power is assumed only to satisfy its independent
count-step equation; `TimeRule` is derived, not assumed.  The conclusion is the
survival-belief/discount-weighted-posterior rule. -/
theorem beliefs_timeRule_modelDiscount_of_independentCountStep
    {M S H : Type} [Fintype M] [Fintype S] [Fintype H]
    {η κ ξ ω : ℝ} (hη : η ≠ 0) (hκ : 0 < κ) (hω : 0 ≤ ω)
    (D : M → S → Multiset (ℝ × ℝ)) (hD : ∀ m s, IsWait (D m s))
    (T : M → S → S → ℝ) (hT : ∀ m s, IsLaw (T m s))
    (w : H → ℝ) (I : M → S → H → ℝ) (L : M → S → ℝ)
    (hL : ∀ m s, L m s = independentCountStep η κ ω (D m) (T m)
      (fun s => levelP ξ w (I m s)) (L m) s)
    {p : M → ℝ} (hp : IsLaw p) (s : S) :
    lowOf η (levelP η p fun m => L m s) =
      κ * survivalMass p (modelMeanDiscount ω D) s *
          lowOf η (levelP η (survivalBelief p (modelMeanDiscount ω D) s)
            fun m => levelP ξ w (I m s)) +
        ∑ s', waitChance p (modelMeanDiscount ω D) T s s' *
          lowOf η (levelP η (waitBelief p (modelMeanDiscount ω D) T s s')
            fun m => L m s') := by
  have ha₀ : ∀ m s, 0 ≤ modelMeanDiscount ω D m s := fun m s =>
    (meanDiscount_pos_le_one hω (hD m s)).1.le
  have ha₁ : ∀ m s, modelMeanDiscount ω D m s ≤ 1 := fun m s =>
    (meanDiscount_pos_le_one hω (hD m s)).2
  have htime : ∀ m, TimeRule η κ (modelMeanDiscount ω D m) (T m)
      (fun s => levelP ξ w (I m s)) (L m) := by
    intro m
    change TimeRule η κ (fun s => meanDiscount ω (D m s)) (T m)
      (fun s => levelP ξ w (I m s)) (L m)
    apply timeRule_of_independentCountStep hη hκ hω (D m) (hD m) (T m) (hT m)
      (fun s => levelP ξ w (I m s)) (L m)
    exact hL m
  exact beliefs_timeRule_modelDiscount hη κ ξ (modelMeanDiscount ω D)
    ha₀ ha₁ hT w I L htime hp s

end IndependentModelDiscount

end Uncertain

end SafeAgents
