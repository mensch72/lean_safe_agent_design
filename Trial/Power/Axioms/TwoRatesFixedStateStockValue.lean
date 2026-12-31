import Trial.Power.Axioms.TwoRatesFixedStateValueConvexity

/-!
# Fixed-state least-loss value as a function of the stock bound

For a fixed initial count, mixing optimal plans at two stock bounds gives a
feasible plan at the correspondingly mixed bound.  Convexity of the loss therefore
gives convexity of the value in the stock bound.  Enlarging the stock also preserves
feasibility, giving antitonicity and regularity on every feasible stock domain.
-/

namespace SafeAgents.TwoRates

open Finset Set

/-- A convex combination of fixed-state plans at two stock bounds is feasible at
the same convex combination of those bounds, with the initial count unchanged. -/
theorem roundPlanFrom_roundMix_stock {K : ℕ} {a R S x l μ : ℝ} {V W : ℕ → ℝ}
    (hl : 0 ≤ l) (hμ : 0 ≤ μ) (hlμ : l + μ = 1)
    (hV : RoundPlanFrom K a R x V) (hW : RoundPlanFrom K a S x W) :
    RoundPlanFrom K a (l * R + μ * S) x (roundMix l μ V W) := by
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [roundMix_apply, hV.1.1, hW.1.1, mul_zero, add_zero]
    · intro t ht
      have hVt : 0 < V t := hV.1.2.1 t ht
      have hWt : 0 < W t := hW.1.2.1 t ht
      by_cases hl0 : l = 0
      · have hμ1 : μ = 1 := by linarith
        subst l
        subst μ
        simpa using hWt
      by_cases hμ0 : μ = 0
      · have hl1 : l = 1 := by linarith
        subst l
        subst μ
        simpa using hVt
      have hlpos : 0 < l := lt_of_le_of_ne hl (Ne.symm hl0)
      have hμpos : 0 < μ := lt_of_le_of_ne hμ (Ne.symm hμ0)
      exact add_pos (mul_pos hlpos hVt) (mul_pos hμpos hWt)
    · intro t ht
      have h₁ := mul_le_mul_of_nonneg_left (hV.1.2.2.1 t ht) hl
      have h₂ := mul_le_mul_of_nonneg_left (hW.1.2.2.1 t ht) hμ
      simp only [roundMix_apply]
      nlinarith
    · change roundTotalUse a K (roundMix l μ V W) ≤ l * R + μ * S
      rw [roundTotalUse_roundMix]
      exact add_le_add
        (mul_le_mul_of_nonneg_left hV.1.2.2.2 hl)
        (mul_le_mul_of_nonneg_left hW.1.2.2.2 hμ)
  · simp only [roundMix_apply, hV.2, hW.2]
    rw [← add_mul, hlμ, one_mul]

/-- **Convexity of the fixed-state value in the stock bound.**  The initial count
stays fixed while the stock bounds and their optimal plans are mixed. -/
theorem roundFixedStateValue_stock_mix_le {K : ℕ} {a R S x g θ l μ : ℝ}
    (ha : 0 < a) (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ)
    (hl : 0 ≤ l) (hμ : 0 ≤ μ) (hlμ : l + μ = 1)
    {V W : ℕ → ℝ}
    (hV : RoundLeastLossFrom K a R x g θ V)
    (hW : RoundLeastLossFrom K a S x g θ W) :
    roundFixedStateValue K a (l * R + μ * S) x g θ ≤
      l * roundFixedStateValue K a R x g θ +
        μ * roundFixedStateValue K a S x g θ := by
  let M := roundMix l μ V W
  have hM : RoundPlanFrom K a (l * R + μ * S) x M :=
    roundPlanFrom_roundMix_stock hl hμ hlμ hV.1 hW.1
  obtain ⟨Z, hZ⟩ := exists_roundLeastLossFrom_of_feasible ha hg hg1 hθ hM
  rw [roundFixedStateValue_eq hZ, roundFixedStateValue_eq hV,
    roundFixedStateValue_eq hW]
  exact (hZ.2 M hM).trans (roundLoss_roundMix_le hθ hg.le hl hμ hlμ
    hV.1.1.2.1 hW.1.1.2.1)

/-- The value at a larger stock bound is no larger, expressed directly using
`roundFixedStateValue`. -/
theorem roundFixedStateValue_le_of_stock_le {K : ℕ} {a R S x g θ : ℝ}
    {V W : ℕ → ℝ} (hRS : R ≤ S)
    (hV : RoundLeastLossFrom K a R x g θ V)
    (hW : RoundLeastLossFrom K a S x g θ W) :
    roundFixedStateValue K a S x g θ ≤ roundFixedStateValue K a R x g θ := by
  rw [roundFixedStateValue_eq hV, roundFixedStateValue_eq hW]
  exact roundLeastLossFrom_loss_le_of_stock_le hRS hV hW

/-- On any set of feasible stock bounds, the fixed-state value is antitone. -/
theorem antitoneOn_roundFixedStateValue_stock_of_feasible {K : ℕ} {a x g θ : ℝ}
    {s : Set ℝ} (hfeas : ∀ R ∈ s, ∃ V : ℕ → ℝ, RoundPlanFrom K a R x V)
    (ha : 0 < a) (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) :
    AntitoneOn (fun R => roundFixedStateValue K a R x g θ) s := by
  intro R hR S hS hRS
  obtain ⟨U, hU⟩ := hfeas R hR
  obtain ⟨W, hWplan⟩ := hfeas S hS
  obtain ⟨V, hV⟩ := exists_roundLeastLossFrom_of_feasible ha hg hg1 hθ hU
  obtain ⟨Z, hZ⟩ := exists_roundLeastLossFrom_of_feasible ha hg hg1 hθ hWplan
  exact roundFixedStateValue_le_of_stock_le hRS hV hZ

/-- On any convex set of feasible stock bounds, the fixed-state value is convex. -/
theorem convexOn_roundFixedStateValue_stock_of_feasible {K : ℕ} {a x g θ : ℝ}
    {s : Set ℝ} (hs : Convex ℝ s)
    (hfeas : ∀ R ∈ s, ∃ V : ℕ → ℝ, RoundPlanFrom K a R x V)
    (ha : 0 < a) (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) :
    ConvexOn ℝ s (fun R => roundFixedStateValue K a R x g θ) := by
  refine ⟨hs, ?_⟩
  intro R hR S hS l μ hl hμ hlμ
  obtain ⟨U, hU⟩ := hfeas R hR
  obtain ⟨W, hWplan⟩ := hfeas S hS
  obtain ⟨V, hV⟩ := exists_roundLeastLossFrom_of_feasible ha hg hg1 hθ hU
  obtain ⟨Z, hZ⟩ := exists_roundLeastLossFrom_of_feasible ha hg hg1 hθ hWplan
  simpa only [smul_eq_mul] using
    (roundFixedStateValue_stock_mix_le ha hg hg1 hθ hl hμ hlμ hV hZ)

/-- A convex fixed-state value is locally Lipschitz on every open convex feasible
stock domain. -/
theorem locallyLipschitzOn_roundFixedStateValue_stock_of_feasible {K : ℕ} {a x g θ : ℝ}
    {s : Set ℝ} (hsopen : IsOpen s) (hs : Convex ℝ s)
    (hfeas : ∀ R ∈ s, ∃ V : ℕ → ℝ, RoundPlanFrom K a R x V)
    (ha : 0 < a) (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) :
    LocallyLipschitzOn s (fun R => roundFixedStateValue K a R x g θ) :=
  (convexOn_roundFixedStateValue_stock_of_feasible hs hfeas ha hg hg1 hθ).locallyLipschitzOn hsopen

/-- The fixed-state least-loss value is continuous in the stock bound on every
open convex feasible domain. -/
theorem continuousOn_roundFixedStateValue_stock_of_feasible {K : ℕ} {a x g θ : ℝ}
    {s : Set ℝ} (hsopen : IsOpen s) (hs : Convex ℝ s)
    (hfeas : ∀ R ∈ s, ∃ V : ℕ → ℝ, RoundPlanFrom K a R x V)
    (ha : 0 < a) (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) :
    ContinuousOn (fun R => roundFixedStateValue K a R x g θ) s :=
  (locallyLipschitzOn_roundFixedStateValue_stock_of_feasible
    hsopen hs hfeas ha hg hg1 hθ).continuousOn

/-- Pointwise continuity in the stock bound at every member of an open convex
feasible domain. -/
theorem continuousAt_roundFixedStateValue_stock_of_feasible {K : ℕ} {a R x g θ : ℝ}
    {s : Set ℝ} (hsopen : IsOpen s) (hs : Convex ℝ s)
    (hfeas : ∀ S ∈ s, ∃ V : ℕ → ℝ, RoundPlanFrom K a S x V)
    (ha : 0 < a) (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : R ∈ s) :
    ContinuousAt (fun S => roundFixedStateValue K a S x g θ) R :=
  (continuousOn_roundFixedStateValue_stock_of_feasible
    hsopen hs hfeas ha hg hg1 hθ).continuousAt (hsopen.mem_nhds hR)

/-- For `a < 1` and at least two rounds, the sharp feasibility theorem gives the
open feasible stock domain `Ioi x`; the value is convex there. -/
theorem convexOn_roundFixedStateValue_stock_Ioi_of_lt_one {K : ℕ} {a x g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ)
    (hK : 2 ≤ K) (hx : 0 < x) :
    ConvexOn ℝ (Ioi x) (fun R => roundFixedStateValue K a R x g θ) := by
  refine convexOn_roundFixedStateValue_stock_of_feasible
    (convex_Ioi x) ?_ ha hg hg1 hθ
  intro R hR
  exact (exists_roundPlanFrom_ge_two_iff_of_lt_one ha1 hK).2 ⟨hx, hR⟩

/-- On the sharp feasible stock domain `Ioi x`, the fixed-state value is antitone. -/
theorem antitoneOn_roundFixedStateValue_stock_Ioi_of_lt_one {K : ℕ} {a x g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ)
    (hK : 2 ≤ K) (hx : 0 < x) :
    AntitoneOn (fun R => roundFixedStateValue K a R x g θ) (Ioi x) := by
  refine antitoneOn_roundFixedStateValue_stock_of_feasible ?_ ha hg hg1 hθ
  intro R hR
  exact (exists_roundPlanFrom_ge_two_iff_of_lt_one ha1 hK).2 ⟨hx, hR⟩

/-- For `a < 1` and at least two rounds, the fixed-state value is continuous in
the stock bound throughout the sharp feasible domain `Ioi x`. -/
theorem continuousOn_roundFixedStateValue_stock_Ioi_of_lt_one {K : ℕ} {a x g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ)
    (hK : 2 ≤ K) (hx : 0 < x) :
    ContinuousOn (fun R => roundFixedStateValue K a R x g θ) (Ioi x) := by
  refine continuousOn_roundFixedStateValue_stock_of_feasible
    (s := Ioi x) isOpen_Ioi (convex_Ioi x) ?_ ha hg hg1 hθ
  intro R hR
  exact (exists_roundPlanFrom_ge_two_iff_of_lt_one ha1 hK).2 ⟨hx, hR⟩

end SafeAgents.TwoRates
