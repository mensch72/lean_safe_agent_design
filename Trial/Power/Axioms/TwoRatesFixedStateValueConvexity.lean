import Trial.Power.Axioms.TwoRatesFixedStateStructure
import Mathlib.Analysis.Convex.Continuous

/-!
# Convexity of the fixed-state least-loss value in the initial count

The feasible plans at two initial counts can be mixed at the same weights.  The
mixed plan has the mixed initial count and no larger stock use, while convexity
of the loss bounds its value by the corresponding mixture of the two values.
-/

namespace SafeAgents.TwoRates

open Finset Set

/-- The least loss from a fixed initial count, with value zero at states where
no least-loss plan exists.  On every feasible state under the standard
hypotheses, the next theorem identifies it with every least-loss plan. -/
noncomputable def roundFixedStateValue (K : ℕ) (a R x g θ : ℝ) : ℝ := by
  classical
  exact if h : ∃ V : ℕ → ℝ, RoundLeastLossFrom K a R x g θ V then
    roundLoss g θ K h.choose
  else 0

/-- On a state admitting a least-loss plan, the fixed-state value is its loss. -/
theorem roundFixedStateValue_eq {K : ℕ} {a R x g θ : ℝ} {V : ℕ → ℝ}
    (hV : RoundLeastLossFrom K a R x g θ V) :
    roundFixedStateValue K a R x g θ = roundLoss g θ K V := by
  classical
  let h : ∃ W : ℕ → ℝ, RoundLeastLossFrom K a R x g θ W := ⟨V, hV⟩
  have hchoose : RoundLeastLossFrom K a R x g θ h.choose := Classical.choose_spec h
  rw [roundFixedStateValue, dif_pos h]
  exact le_antisymm (hchoose.2 V hV.1) (hV.2 h.choose hchoose.1)

/-- A convex combination of feasible plans with different fixed initial counts
is feasible at the corresponding convex combination of those counts. -/
theorem roundPlanFrom_roundMix_initial {K : ℕ} {a R x y l μ : ℝ} {V W : ℕ → ℝ}
    (hl : 0 ≤ l) (hμ : 0 ≤ μ) (hlμ : l + μ = 1)
    (hV : RoundPlanFrom K a R x V) (hW : RoundPlanFrom K a R y W) :
    RoundPlanFrom K a R (l * x + μ * y) (roundMix l μ V W) := by
  refine ⟨roundPlan_roundMix hl hμ hlμ hV.1 hW.1, ?_⟩
  simp only [roundMix_apply, hV.2, hW.2]

/-- **Convexity of the fixed-state value in the initial count.**  This is the
value-level form of mixing two optimal plans; the stock bound stays fixed. -/
theorem roundFixedStateValue_mix_le {K : ℕ} {a R x y g θ l μ : ℝ}
    (ha : 0 < a) (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ)
    (hl : 0 ≤ l) (hμ : 0 ≤ μ) (hlμ : l + μ = 1)
    {V W : ℕ → ℝ}
    (hV : RoundLeastLossFrom K a R x g θ V)
    (hW : RoundLeastLossFrom K a R y g θ W) :
    roundFixedStateValue K a R (l * x + μ * y) g θ ≤
      l * roundFixedStateValue K a R x g θ +
        μ * roundFixedStateValue K a R y g θ := by
  let M := roundMix l μ V W
  have hM : RoundPlanFrom K a R (l * x + μ * y) M :=
    roundPlanFrom_roundMix_initial hl hμ hlμ hV.1 hW.1
  obtain ⟨Z, hZ⟩ := exists_roundLeastLossFrom_of_feasible ha hg hg1 hθ hM
  rw [roundFixedStateValue_eq hZ, roundFixedStateValue_eq hV,
    roundFixedStateValue_eq hW]
  exact (hZ.2 M hM).trans (roundLoss_roundMix_le hθ hg.le hl hμ hlμ
    hV.1.1.2.1 hW.1.1.2.1)

/-- **Strict value convexity.**  At positive horizon and positive discount,
different initial counts give a strict inequality for nontrivial weights: the
date-zero loss terms already differ. -/
theorem roundFixedStateValue_mix_lt {K : ℕ} {a R x y g θ l μ : ℝ}
    (ha : 0 < a) (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hK : 0 < K)
    (hxy : x ≠ y) (hl : 0 < l) (hμ : 0 < μ) (hlμ : l + μ = 1)
    {V W : ℕ → ℝ}
    (hV : RoundLeastLossFrom K a R x g θ V)
    (hW : RoundLeastLossFrom K a R y g θ W) :
    roundFixedStateValue K a R (l * x + μ * y) g θ <
      l * roundFixedStateValue K a R x g θ +
        μ * roundFixedStateValue K a R y g θ := by
  let M := roundMix l μ V W
  have hM : RoundPlanFrom K a R (l * x + μ * y) M :=
    roundPlanFrom_roundMix_initial hl.le hμ.le hlμ hV.1 hW.1
  obtain ⟨Z, hZ⟩ := exists_roundLeastLossFrom_of_feasible ha hg hg1 hθ hM
  rw [roundFixedStateValue_eq hZ, roundFixedStateValue_eq hV,
    roundFixedStateValue_eq hW]
  apply (hZ.2 M hM).trans_lt
  apply roundLoss_roundMix_lt hθ hg hl hμ hlμ hV.1.1.2.1 hW.1.1.2.1
  refine ⟨0, hK, ?_⟩
  simpa only [hV.1.2, hW.1.2] using hxy

/-- The fixed-state value is positive at every positive-horizon least-loss plan. -/
theorem roundFixedStateValue_pos {K : ℕ} {a R x g θ : ℝ} {V : ℕ → ℝ}
    (hg : 0 < g) (hK : 0 < K) (hV : RoundLeastLossFrom K a R x g θ V) :
    0 < roundFixedStateValue K a R x g θ := by
  rw [roundFixedStateValue_eq hV]
  exact roundLoss_pos hg hK hV.1.1.2.1

/-- On any convex set of feasible initial counts, the fixed-state value is
convex.  Feasibility supplies optimal plans at the two endpoints; mixing them
supplies feasibility at the intermediate count. -/
theorem convexOn_roundFixedStateValue_of_feasible {K : ℕ} {a R g θ : ℝ}
    {s : Set ℝ} (hs : Convex ℝ s)
    (hfeas : ∀ x ∈ s, ∃ V : ℕ → ℝ, RoundPlanFrom K a R x V)
    (ha : 0 < a) (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) :
    ConvexOn ℝ s (fun x => roundFixedStateValue K a R x g θ) := by
  refine ⟨hs, ?_⟩
  intro x hx y hy l μ hl hμ hlμ
  obtain ⟨U, hU⟩ := hfeas x hx
  obtain ⟨W, hWplan⟩ := hfeas y hy
  obtain ⟨V, hV⟩ := exists_roundLeastLossFrom_of_feasible ha hg hg1 hθ hU
  obtain ⟨Z, hZ⟩ := exists_roundLeastLossFrom_of_feasible ha hg hg1 hθ hWplan
  simpa only [smul_eq_mul] using
    (roundFixedStateValue_mix_le ha hg hg1 hθ hl hμ hlμ hV hZ)

/-- On any convex set of feasible initial counts, the positive-horizon value is
strictly convex when the discount is positive. -/
theorem strictConvexOn_roundFixedStateValue_of_feasible {K : ℕ} {a R g θ : ℝ}
    {s : Set ℝ} (hs : Convex ℝ s)
    (hfeas : ∀ x ∈ s, ∃ V : ℕ → ℝ, RoundPlanFrom K a R x V)
    (ha : 0 < a) (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hK : 0 < K) :
    StrictConvexOn ℝ s (fun x => roundFixedStateValue K a R x g θ) := by
  refine ⟨hs, ?_⟩
  intro x hx y hy hxy l μ hl hμ hlμ
  obtain ⟨U, hU⟩ := hfeas x hx
  obtain ⟨W, hWplan⟩ := hfeas y hy
  obtain ⟨V, hV⟩ := exists_roundLeastLossFrom_of_feasible ha hg hg1 hθ hU
  obtain ⟨Z, hZ⟩ := exists_roundLeastLossFrom_of_feasible ha hg hg1 hθ hWplan
  simpa only [smul_eq_mul] using
    (roundFixedStateValue_mix_lt ha hg hg1 hθ hK hxy hl hμ hlμ hV hZ)

/-- A convex value function is locally Lipschitz on every open convex feasible
domain.  This is the quantitative regularity statement in the initial count. -/
theorem locallyLipschitzOn_roundFixedStateValue_of_feasible {K : ℕ} {a R g θ : ℝ}
    {s : Set ℝ} (hsopen : IsOpen s) (hs : Convex ℝ s)
    (hfeas : ∀ x ∈ s, ∃ V : ℕ → ℝ, RoundPlanFrom K a R x V)
    (ha : 0 < a) (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) :
    LocallyLipschitzOn s (fun x => roundFixedStateValue K a R x g θ) :=
  (convexOn_roundFixedStateValue_of_feasible hs hfeas ha hg hg1 hθ).locallyLipschitzOn hsopen

/-- The fixed-state least-loss value is continuous in the initial count on
every open convex feasible domain. -/
theorem continuousOn_roundFixedStateValue_of_feasible {K : ℕ} {a R g θ : ℝ}
    {s : Set ℝ} (hsopen : IsOpen s) (hs : Convex ℝ s)
    (hfeas : ∀ x ∈ s, ∃ V : ℕ → ℝ, RoundPlanFrom K a R x V)
    (ha : 0 < a) (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) :
    ContinuousOn (fun x => roundFixedStateValue K a R x g θ) s :=
  (locallyLipschitzOn_roundFixedStateValue_of_feasible
    hsopen hs hfeas ha hg hg1 hθ).continuousOn

/-- Pointwise continuity at every member of an open convex feasible domain. -/
theorem continuousAt_roundFixedStateValue_of_feasible {K : ℕ} {a R g θ x : ℝ}
    {s : Set ℝ} (hsopen : IsOpen s) (hs : Convex ℝ s)
    (hfeas : ∀ y ∈ s, ∃ V : ℕ → ℝ, RoundPlanFrom K a R y V)
    (ha : 0 < a) (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hx : x ∈ s) :
    ContinuousAt (fun y => roundFixedStateValue K a R y g θ) x :=
  (continuousOn_roundFixedStateValue_of_feasible
    hsopen hs hfeas ha hg hg1 hθ).continuousAt (hsopen.mem_nhds hx)

/-- For `a < 1` and at least two rounds, the sharp feasibility theorem identifies
`Ioo 0 R` as an open feasible domain, so the value is continuous there. -/
theorem continuousOn_roundFixedStateValue_Ioo_of_lt_one {K : ℕ} {a R g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ)
    (hK : 2 ≤ K) :
    ContinuousOn (fun x => roundFixedStateValue K a R x g θ) (Ioo 0 R) := by
  refine continuousOn_roundFixedStateValue_of_feasible
    (s := Ioo (0 : ℝ) R) isOpen_Ioo (convex_Ioo _ _) ?_ ha hg hg1 hθ
  intro x hx
  exact (exists_roundPlanFrom_ge_two_iff_of_lt_one ha1 hK).2 ⟨hx.1, hx.2⟩

end SafeAgents.TwoRates
