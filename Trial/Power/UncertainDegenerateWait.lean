import Trial.Power.UncertainIndependentHierarchy

/-!
# Mean-discount steps when the wait discount is degenerate

The independent-wait theorem factors a product law.  This file isolates a
different sufficient condition: the discount is constant on the support of the
joint wait--landing law.  No independence is needed.  In particular, at rate
zero every random wait has discount one, so the count step gives `TimeRule`
for an arbitrary joint law.
-/

namespace SafeAgents.Uncertain.DegenerateWaitTimeRule

open Finset WholeLow

/-- A finite joint law of a random wait and a landing situation. -/
structure IsJointLaw {S : Type} (J : Meas ℝ (RandTime × S)) : Prop where
  prob : Meas.IsProb J
  wait_nonneg : ∀ m ∈ J.support, 0 ≤ m.1

/-- Replace each landing situation by its continuation power. -/
noncomputable def valueData {S : Type} (L : S → ℝ)
    (J : Meas ℝ (RandTime × S)) : Meas ℝ (RandTime × ℝ) :=
  Meas.map (fun m => (m.1, L m.2)) J

/-- Represent a finite observed joint law in a larger situation type. -/
noncomputable def observedJoint {S X : Type} (σ : S → X)
    (J : Meas ℝ (RandTime × S)) : Meas ℝ (RandTime × X) :=
  Meas.map (fun m => (m.1, σ m.2)) J

/-- The landing marginal of a joint wait--situation law. -/
noncomputable def landingLaw {S : Type} (J : Meas ℝ (RandTime × S)) : Meas ℝ S :=
  Meas.map Prod.snd J

/-- The situation-only transition kernel represented by joint laws. -/
noncomputable def jointTransition {S : Type} (J : S → Meas ℝ (RandTime × S)) :
    S → S → ℝ :=
  fun s s' => landingLaw (J s) s'

/-- The mean wait discount under a joint law (equivalently, under its wait
marginal). -/
noncomputable def meanDiscount {S : Type} (ω : ℝ)
    (J : Meas ℝ (RandTime × S)) : ℝ :=
  Meas.expect J fun m => RandTime.disc ω m.1

/-- One count-derived long-term-power step on an arbitrary joint law. -/
noncomputable def countStep {S : Type} (η κ ω p : ℝ) (L : S → ℝ)
    (J : Meas ℝ (RandTime × S)) : ℝ :=
  lowRuleUnit η κ (RandTime.disc ω) p (valueData L J)

/-- Mapping landing situations to their values preserves the move-law
predicates. -/
theorem isMoveLaw_valueData {S : Type} (L : S → ℝ) {J : Meas ℝ (RandTime × S)}
    (hJ : IsJointLaw J) : IsMoveLaw (valueData L J) := by
  refine ⟨hJ.prob.map _, ?_⟩
  intro m hm
  obtain ⟨n, hn, rfl⟩ := WholeLow.exists_of_mem_support_map hm
  exact hJ.wait_nonneg n hn

/-- The landing marginals are probability transition rows. -/
theorem isLaw_jointTransition {S : Type} [Fintype S]
    (J : S → Meas ℝ (RandTime × S)) (hJ : ∀ s, IsJointLaw (J s)) :
    ∀ s, IsLaw (jointTransition J s) := by
  intro s
  exact IndependentHierarchy.isLaw_transitionOf
    (fun t => landingLaw (J t)) (fun t => (hJ t).prob.map Prod.snd) s

/-- Expectation after replacing landings by continuation powers. -/
theorem expect_valueData {S : Type} (L : S → ℝ) (J : Meas ℝ (RandTime × S))
    (F : RandTime × ℝ → ℝ) :
    Meas.expect (valueData L J) F =
      Meas.expect J fun m => F (m.1, L m.2) := by
  exact Meas.expect_map _ _ _

/-- The continuation expectation is the sum over the landing marginal. -/
theorem expect_eq_landingSum {S : Type} [Fintype S]
    (J : Meas ℝ (RandTime × S)) (f : S → ℝ) :
    Meas.expect J (fun m => f m.2) = ∑ s', landingLaw J s' * f s' := by
  rw [← Meas.expect_map]
  exact IndependentHierarchy.expect_eq_finset_sum _ _

/-- A constant expectation under a probability law. -/
theorem expect_const_of_isProb {X : Type} {d : Meas ℝ X}
    (hd : Meas.IsProb d) (c : ℝ) : Meas.expect d (fun _ => c) = c := by
  have h := WholeLow.expect_const_add hd c 0 (fun _ : X => (1 : ℝ))
  simp only [zero_add, mul_one] at h
  rw [← Meas.mass_eq_expect, hd.2, mul_one] at h
  exact h

/-- Powerlessness of the unit count rule, using only a nonnegative rate.
Unlike the helper in `UncertainIndependentHierarchy`, this also covers rate
zero, where `IsDisc` is unavailable. -/
theorem lowOf_lowRuleUnit_of_nonneg_rate {η κ ω p : ℝ}
    (hη : η ≠ 0) (hκ : 0 < κ) (hω : 0 ≤ ω)
    {lam : Meas ℝ (RandTime × ℝ)} (hlam : IsMoveLaw lam) :
    lowOf η (lowRuleUnit η κ (RandTime.disc ω) p lam) =
      Meas.expect lam fun m =>
        κ * (1 - RandTime.disc ω m.1) * lowOf η p +
          RandTime.disc ω m.1 * lowOf η m.2 := by
  have hpos : 0 < Meas.expect lam fun m =>
      κ * (1 - RandTime.disc ω m.1) * lowOf η p +
        RandTime.disc ω m.1 * lowOf η m.2 := by
    apply expect_pos_on hlam.prob
    intro m _
    have hd := RandTime.disc_mem hω m.1
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg hκ.le (sub_nonneg.2 hd.2)) (lowOf_pos η p).le)
      (mul_pos hd.1 (lowOf_pos η m.2))
  rw [lowRuleUnit, lowOf_levelL hη hpos]

/-- If the wait discount is constant on the joint support, the count kernel
factors even though the wait and landing need not be independent. -/
theorem expect_jointKernel_of_const {S : Type} {η κ ω p a : ℝ}
    (L : S → ℝ) {J : Meas ℝ (RandTime × S)} (hJ : Meas.IsProb J)
    (hconst : ∀ m ∈ J.support, RandTime.disc ω m.1 = a) :
    Meas.expect J (fun m =>
        κ * (1 - RandTime.disc ω m.1) * lowOf η p +
          RandTime.disc ω m.1 * lowOf η (L m.2)) =
      κ * (1 - a) * lowOf η p +
        a * Meas.expect J (fun m => lowOf η (L m.2)) := by
  calc
    _ = Meas.expect J (fun m =>
        κ * (1 - a) * lowOf η p + a * lowOf η (L m.2)) := by
      apply Meas.expect_congr
      intro m hm
      rw [hconst m hm]
    _ = _ := by
      exact WholeLow.expect_const_add hJ a (κ * (1 - a) * lowOf η p)
        (fun m => lowOf η (L m.2))

/-- A support-constant discount has that constant as its mean. -/
theorem meanDiscount_eq_of_const {S : Type} {ω a : ℝ}
    {J : Meas ℝ (RandTime × S)} (hJ : Meas.IsProb J)
    (hconst : ∀ m ∈ J.support, RandTime.disc ω m.1 = a) :
    meanDiscount ω J = a := by
  unfold meanDiscount
  calc
    _ = Meas.expect J (fun _ => a) := Meas.expect_congr hconst
    _ = a := expect_const_of_isProb hJ a

/-- Powerlessness of a count step whose discount is constant on the joint
support. -/
theorem lowOf_countStep_of_const {S : Type} [Fintype S] {η κ ω p a : ℝ}
    (hη : η ≠ 0) (hκ : 0 < κ) (hω : 0 ≤ ω)
    (L : S → ℝ) {J : Meas ℝ (RandTime × S)} (hJ : IsJointLaw J)
    (hconst : ∀ m ∈ J.support, RandTime.disc ω m.1 = a) :
    lowOf η (countStep η κ ω p L J) =
      κ * (1 - a) * lowOf η p +
        a * ∑ s', landingLaw J s' * lowOf η (L s') := by
  unfold countStep
  rw [lowOf_lowRuleUnit_of_nonneg_rate hη hκ hω (isMoveLaw_valueData L hJ)]
  rw [expect_valueData]
  rw [expect_jointKernel_of_const L hJ.prob hconst]
  rw [expect_eq_landingSum J (fun s => lowOf η (L s))]

/-- **A degenerate-discount count recursion gives `TimeRule`.**  The joint
laws may be arbitrarily correlated; the only factorization hypothesis is that
`RandTime.disc ω` equals `a s` on each joint support. -/
theorem timeRule_of_jointCountStep_of_const {S : Type} [Fintype S]
    {η κ ω : ℝ} (hη : η ≠ 0) (hκ : 0 < κ) (hω : 0 ≤ ω)
    (J : S → Meas ℝ (RandTime × S)) (hJ : ∀ s, IsJointLaw (J s))
    (a P L : S → ℝ)
    (hconst : ∀ s m, m ∈ (J s).support → RandTime.disc ω m.1 = a s)
    (hL : ∀ s, L s = countStep η κ ω (P s) L (J s)) :
    TimeRule η κ a (jointTransition J) P L := by
  intro s
  rw [hL s]
  exact lowOf_countStep_of_const hη hκ hω L (hJ s) (hconst s)

/-- At rate zero every random duration has discount one. -/
theorem disc_zero_rate (d : RandTime) : RandTime.disc 0 d = 1 := by
  unfold RandTime.disc laplace expFactor
  simp [d.mass]

/-- The mean discount of every joint law is one at rate zero. -/
theorem meanDiscount_zero_rate {S : Type} (J : Meas ℝ (RandTime × S))
    (hJ : Meas.IsProb J) : meanDiscount 0 J = 1 := by
  unfold meanDiscount
  simp_rw [disc_zero_rate]
  exact expect_const_of_isProb hJ 1

/-- **Zero-rate counts give `TimeRule` without independence.**  This applies
to arbitrary finite joint wait--landing laws, including correlated ones. -/
theorem timeRule_of_jointCountStep_zero_rate {S : Type} [Fintype S]
    {η κ : ℝ} (hη : η ≠ 0) (hκ : 0 < κ)
    (J : S → Meas ℝ (RandTime × S)) (hJ : ∀ s, IsJointLaw (J s))
    (P L : S → ℝ)
    (hL : ∀ s, L s = countStep η κ 0 (P s) L (J s)) :
    TimeRule η κ (fun _ => 1) (jointTransition J) P L := by
  apply timeRule_of_jointCountStep_of_const hη hκ le_rfl J hJ
    (fun _ => 1) P L
  · intro s m _
    exact disc_zero_rate m.1
  · exact hL

/-- The same zero-rate theorem with the discount written as the actual mean
of the joint wait law. -/
theorem timeRule_of_jointCountStep_zero_rate_meanDiscount {S : Type} [Fintype S]
    {η κ : ℝ} (hη : η ≠ 0) (hκ : 0 < κ)
    (J : S → Meas ℝ (RandTime × S)) (hJ : ∀ s, IsJointLaw (J s))
    (P L : S → ℝ)
    (hL : ∀ s, L s = countStep η κ 0 (P s) L (J s)) :
    TimeRule η κ (fun s => meanDiscount 0 (J s)) (jointTransition J) P L := by
  have h := timeRule_of_jointCountStep_zero_rate hη hκ J hJ P L hL
  simpa only [meanDiscount_zero_rate _ (hJ _).prob] using h

end SafeAgents.Uncertain.DegenerateWaitTimeRule
