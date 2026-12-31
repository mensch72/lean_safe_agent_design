import Trial.Power.UncertainLearning
import SafeAgents.Power.RandMetricIff

/-!
# Independent random waits on finite hierarchies

The joint law of a wait and a landing is written as a product of finite laws.
We factor the one-move expectation, apply the existing `longUnit_rule` to the
random-duration `timeMetric`, and lift the resulting `TimeRule` to beliefs.
-/

namespace SafeAgents.Uncertain.IndependentHierarchy

open Finset WholeLow WholeAgg WholeMetric

variable {D S X : Type}

/-- The product of a wait law and a landing law, with landings described in `X`. -/
noncomputable def independentNext (wait : Meas ℝ D) (landing : Meas ℝ S) (σ : S → X) :
    Meas ℝ (D × X) :=
  Meas.bind wait fun d => Meas.map (fun s => (d, σ s)) landing

/-- Expectation under `independentNext` is the iterated expectation. -/
theorem expect_independentNext (wait : Meas ℝ D) (landing : Meas ℝ S) (σ : S → X)
    (F : D × X → ℝ) :
    Meas.expect (independentNext wait landing σ) F =
      Meas.expect wait fun d => Meas.expect landing fun s => F (d, σ s) := by
  rw [independentNext, Meas.expect_bind]
  exact Meas.expect_congr fun d _ => Meas.expect_map _ _ _

/-- A finite-measure expectation is the sum over a finite outcome type. -/
theorem expect_eq_finset_sum {S : Type} [Fintype S] (d : Meas ℝ S) (f : S → ℝ) :
    Meas.expect d f = ∑ s, d s * f s := by
  rw [Meas.expect, Finsupp.sum]
  simp only [smul_eq_mul]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro s _ hs
  rw [Finsupp.notMem_support_iff.mp hs, zero_mul]

/-- The mass of a finite measure is the sum over a finite outcome type. -/
theorem mass_eq_finset_sum {S : Type} [Fintype S] (d : Meas ℝ S) :
    Meas.mass d = ∑ s, d s := by
  rw [Meas.mass_eq_expect, expect_eq_finset_sum]
  simp

/-- The mean discount of a family of random waits. -/
noncomputable def meanWaitDiscount (ω : ℝ) {S : Type} (W : S → Meas ℝ RandTime) : S → ℝ :=
  fun s => Meas.expect (W s) (RandTime.disc ω)

/-- The transition function represented by a finite-measure kernel. -/
def transitionOf {S : Type} (N : S → Meas ℝ S) : S → S → ℝ :=
  fun s s' => N s s'

/-- A probability finite measure gives an `IsLaw` transition row. -/
theorem isLaw_transitionOf {S : Type} [Fintype S] (N : S → Meas ℝ S)
    (hN : ∀ s, Meas.IsProb (N s)) (s : S) : IsLaw (transitionOf N s) := by
  constructor
  · intro s'
    exact (Meas.nonNeg_iff (N s)).mp (hN s).1 s'
  · simp only [transitionOf]
    rw [← mass_eq_finset_sum]
    exact (hN s).2

/-- **Factorization for an independent wait and landing.** The immediate term uses
only the mean wait discount, and the continuation term factors through the landing law. -/
theorem expect_independentNext_lowRule {S X D : Type} [Fintype S]
    (wait : Meas ℝ D) (landing : Meas ℝ S) (σ : S → X)
    (hwait : Meas.IsProb wait) (hlanding : Meas.IsProb landing)
    (a : D → ℝ) (κ η p : ℝ) (v : X → ℝ) :
    Meas.expect (independentNext wait landing σ)
        (fun m => κ * (1 - a m.1) * lowOf η p + a m.1 * lowOf η (v m.2)) =
      κ * (1 - Meas.expect wait a) * lowOf η p +
        Meas.expect wait a * ∑ s, landing s * lowOf η (v (σ s)) := by
  rw [expect_independentNext]
  have hinner : ∀ d, Meas.expect landing
      (fun s => κ * (1 - a d) * lowOf η p + a d * lowOf η (v (σ s))) =
      κ * (1 - a d) * lowOf η p + a d *
        Meas.expect landing (fun s => lowOf η (v (σ s))) := by
    intro d
    exact expect_const_add hlanding (a d) (κ * (1 - a d) * lowOf η p)
      (fun s => lowOf η (v (σ s)))
  simp_rw [hinner]
  let C := Meas.expect landing (fun s => lowOf η (v (σ s)))
  have houter : (fun d => κ * (1 - a d) * lowOf η p + a d * C) =
      (fun d => κ * lowOf η p + (C - κ * lowOf η p) * a d) := by
    funext d
    ring
  rw [houter, expect_const_add hwait (C - κ * lowOf η p) (κ * lowOf η p) a]
  have hC : C = ∑ s, landing s * lowOf η (v (σ s)) := by
    exact expect_eq_finset_sum _ _
  rw [hC]
  ring

/-- The expectation in `lowRuleUnit` is strictly positive on every move law. -/
theorem lowRuleUnit_expect_pos {D : Type} [AddCommMonoid D] [PartialOrder D]
    {κ : ℝ} (hκ : 0 < κ) {a : D → ℝ} (ha : IsDisc a) (η p : ℝ)
    {lam : Meas ℝ (D × ℝ)} (hlam : IsMoveLaw lam) :
    0 < Meas.expect lam fun m =>
      κ * (1 - a m.1) * lowOf η p + a m.1 * lowOf η m.2 := by
  apply expect_pos_on hlam.prob
  intro m hm
  have ha0 : 0 < a m.1 := ha.pos' (hlam.wait_nonneg m hm)
  have ha1 : a m.1 ≤ 1 := ha.le_one (hlam.wait_nonneg m hm)
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg hκ.le (sub_nonneg.mpr ha1)) (lowOf_pos η p).le)
    (mul_pos ha0 (lowOf_pos η m.2))

/-- Powerlessness of the unit one-move rule is its defining expectation. -/
theorem lowOf_lowRuleUnit {D : Type} [AddCommMonoid D] [PartialOrder D]
    {η κ : ℝ} (hη : η ≠ 0) (hκ : 0 < κ) {a : D → ℝ} (ha : IsDisc a)
    (p : ℝ) {lam : Meas ℝ (D × ℝ)} (hlam : IsMoveLaw lam) :
    lowOf η (lowRuleUnit η κ a p lam) =
      Meas.expect lam fun m =>
        κ * (1 - a m.1) * lowOf η p + a m.1 * lowOf η m.2 := by
  rw [lowRuleUnit, lowOf_levelL hη (lowRuleUnit_expect_pos hκ ha η p hlam)]

variable {H A Ar ι : Type} {St : ι → Type}

/-- The individual powers of the existing random-duration metric. -/
noncomputable def randomI [Fintype H] (n : Numbers) (p₀ : ℝ)
    (Hy : Hierarchy ℝ RandTime H A Ar ι St) (Vbar : H → Sit ι St → ℝ) :
    H → Sit ι St → ℝ :=
  (timeMetric n p₀ : TimeMetric A Ar).I H ι St Hy Vbar

/-- The aggregate present power of the existing random-duration metric. -/
noncomputable def randomP [Fintype H] (n : Numbers) (p₀ : ℝ)
    (Hy : Hierarchy ℝ RandTime H A Ar ι St) (Vbar : H → Sit ι St → ℝ) :
    Sit ι St → ℝ :=
  (timeMetric n p₀ : TimeMetric A Ar).P H ι St Hy Vbar

/-- The count-derived long-term power of the existing random-duration metric. -/
noncomputable def randomL [Fintype H] (n : Numbers) (p₀ : ℝ)
    (Hy : Hierarchy ℝ RandTime H A Ar ι St) (Vbar : H → Sit ι St → ℝ)
    (Lbar : Sit ι St → ℝ) : Sit ι St → ℝ :=
  (timeMetric n p₀ : TimeMetric A Ar).L H ι St Hy Vbar Lbar

/-- At an edge, the count-derived long-term power is the supplied continuation. -/
theorem randomL_edge [Fintype H] {Hy : Hierarchy ℝ RandTime H A Ar ι St}
    (hT : Hy.Timed) (n : Numbers) (hn : n.Ok) (p₀ : ℝ)
    (Vbar : H → Sit ι St → ℝ) (Lbar : Sit ι St → ℝ)
    {s : Sit ι St} (hs : Hy.IsEdge s) :
    randomL n p₀ Hy Vbar Lbar s = Lbar s := by
  exact (longUnit_rule hT hn.η_pos hn.κ_pos (RandTime.isDisc_disc hn.ωr_pos)
    (randomP n p₀ Hy Vbar) Lbar).1 s hs

/-- Off an edge, the count-derived long-term power is the unit one-move rule. -/
theorem randomL_step [Fintype H] {Hy : Hierarchy ℝ RandTime H A Ar ι St}
    (hT : Hy.Timed) (n : Numbers) (hn : n.Ok) (p₀ : ℝ)
    (Vbar : H → Sit ι St → ℝ) (Lbar : Sit ι St → ℝ)
    {s : Sit ι St} (hs : ¬ Hy.IsEdge s) :
    randomL n p₀ Hy Vbar Lbar s =
      lowRuleUnit n.η n.κ (RandTime.disc n.ωr) (randomP n p₀ Hy Vbar s)
        (Hy.nextData (randomL n p₀ Hy Vbar Lbar) s) := by
  exact (longUnit_rule hT hn.η_pos hn.κ_pos (RandTime.isDisc_disc hn.ωr_pos)
    (randomP n p₀ Hy Vbar) Lbar).2 s hs

/-- **Independent random waits give `TimeRule` for the count-derived metric.**
Off the edge, `nextLaw` is assumed to be the product of the wait law `W s` and
the landing law `N s`. At an edge there is no such next law, so the required
continuation equation is an explicit hypothesis (`hedge`). -/
theorem timeRule_randomL_of_independent {S : Type} [Fintype S] [Fintype H]
    (σ : S → Sit ι St) {Hy : Hierarchy ℝ RandTime H A Ar ι St} (hT : Hy.Timed)
    (n : Numbers) (hn : n.Ok) (p₀ : ℝ)
    (Vbar : H → Sit ι St → ℝ) (Lbar : Sit ι St → ℝ)
    (W : S → Meas ℝ RandTime) (N : S → Meas ℝ S)
    (hW : ∀ s, Meas.IsProb (W s)) (hN : ∀ s, Meas.IsProb (N s))
    (hprod : ∀ s, ¬ Hy.IsEdge (σ s) →
      Hy.nextLaw (σ s) = independentNext (W s) (N s) σ)
    (hedge : ∀ s, Hy.IsEdge (σ s) →
      lowOf n.η (Lbar (σ s)) =
        n.κ * (1 - meanWaitDiscount n.ωr W s) * lowOf n.η (randomP n p₀ Hy Vbar (σ s)) +
          meanWaitDiscount n.ωr W s *
            ∑ s', transitionOf N s s' * lowOf n.η (randomL n p₀ Hy Vbar Lbar (σ s'))) :
    TimeRule n.η n.κ (meanWaitDiscount n.ωr W) (transitionOf N)
      (fun s => randomP n p₀ Hy Vbar (σ s))
      (fun s => randomL n p₀ Hy Vbar Lbar (σ s)) := by
  intro s
  dsimp only
  by_cases hs : Hy.IsEdge (σ s)
  · have he := randomL_edge hT n hn p₀ Vbar Lbar hs
    rw [he]
    exact hedge s hs
  · have hstep := randomL_step hT n hn p₀ Vbar Lbar hs
    have hmove : IsMoveLaw (Hy.nextData (randomL n p₀ Hy Vbar Lbar) (σ s)) :=
      hT.isMoveLaw_nextData le_rfl _ hs
    have hlow := congrArg (lowOf n.η) hstep
    rw [lowOf_lowRuleUnit hn.η_pos.ne' hn.κ_pos
      (RandTime.isDisc_disc hn.ωr_pos) _ hmove] at hlow
    rw [hlow]
    have hdata :
        Meas.expect (Hy.nextData (randomL n p₀ Hy Vbar Lbar) (σ s))
          (fun m => n.κ * (1 - RandTime.disc n.ωr m.1) *
              lowOf n.η (randomP n p₀ Hy Vbar (σ s)) +
            RandTime.disc n.ωr m.1 * lowOf n.η m.2) =
        Meas.expect (independentNext (W s) (N s) σ)
          (fun m => n.κ * (1 - RandTime.disc n.ωr m.1) *
              lowOf n.η (randomP n p₀ Hy Vbar (σ s)) +
            RandTime.disc n.ωr m.1 * lowOf n.η (randomL n p₀ Hy Vbar Lbar m.2)) := by
      rw [Hierarchy.nextData, hprod s hs, Meas.expect_map]
    rw [hdata]
    simpa only [meanWaitDiscount, transitionOf] using
      (expect_independentNext_lowRule (W s) (N s) σ (hW s) (hN s)
        (RandTime.disc n.ωr) n.κ n.η (randomP n p₀ Hy Vbar (σ s))
        (randomL n p₀ Hy Vbar Lbar))

/-- **Edge-free finite observations.** If every observed situation is off the edge,
no continuation hypothesis is needed. -/
theorem timeRule_randomL_of_independent_noEdge {S : Type} [Fintype S] [Fintype H]
    (σ : S → Sit ι St) {Hy : Hierarchy ℝ RandTime H A Ar ι St} (hT : Hy.Timed)
    (n : Numbers) (hn : n.Ok) (p₀ : ℝ)
    (Vbar : H → Sit ι St → ℝ) (Lbar : Sit ι St → ℝ)
    (W : S → Meas ℝ RandTime) (N : S → Meas ℝ S)
    (hW : ∀ s, Meas.IsProb (W s)) (hN : ∀ s, Meas.IsProb (N s))
    (hEdge : ∀ s, ¬ Hy.IsEdge (σ s))
    (hprod : ∀ s, Hy.nextLaw (σ s) = independentNext (W s) (N s) σ) :
    TimeRule n.η n.κ (meanWaitDiscount n.ωr W) (transitionOf N)
      (fun s => randomP n p₀ Hy Vbar (σ s))
      (fun s => randomL n p₀ Hy Vbar Lbar (σ s)) := by
  apply timeRule_randomL_of_independent σ hT n hn p₀ Vbar Lbar W N hW hN
    (fun s _ => hprod s)
  intro s hs
  exact (hEdge s hs).elim

end SafeAgents.Uncertain.IndependentHierarchy
