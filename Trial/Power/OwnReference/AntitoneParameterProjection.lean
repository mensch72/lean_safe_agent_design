import Trial.Power.OwnReference.MonotoneParameterProjection

/-!
# Projection of an antitone-parameter zero set

Negating the residual turns an antitone parameter dependence into a monotone
one and reverses the endpoint signs.  The zero set itself is unchanged, so the
monotone projection theorem applies directly.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MonotoneParameterProjection

open Set Filter Function
open scoped Topology

/-- A compact zero set with antitone parameter residual and opposite endpoint
signs on `[c,d]` has a component projecting onto `[a,b]`.  This is the
order-dual of `fst_connectedComponentIn_of_isCompact_of_monotone_of_endpoint_signs`:
the residual is nonnegative at the left parameter endpoint and nonpositive at
the right one. -/
theorem fst_connectedComponentIn_of_isCompact_of_antitone_of_endpoint_signs
    {S : Set (ℝ × ℝ)} {g : ℝ → ℝ → ℝ} {a b c d e : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hde : d ≤ e)
    (hS : IsCompact S)
    (hbase : S ⊆ Set.Icc a b ×ˢ Set.Icc c e)
    (hzero : ∀ p ∈ S, g p.1 p.2 = 0)
    (hofzero : ∀ t x : ℝ, t ∈ Set.Icc a b → x ∈ Set.Icc c e →
      g t x = 0 → (t, x) ∈ S)
    (hgcont : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2)
      (Set.Icc a b ×ˢ Set.Icc c e))
    (hg_anti : ∀ x ∈ Set.Icc c d, ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b,
      t₁ ≤ t₂ → g t₂ x ≤ g t₁ x)
    (hac : g a c = 0) (hbd : g b d = 0)
    (ha_pos : ∀ x ∈ Set.Icc c d, 0 ≤ g a x)
    (hb_neg : ∀ x ∈ Set.Icc c d, g b x ≤ 0) :
    Prod.fst '' connectedComponentIn S (a, c) = Set.Icc a b := by
  refine fst_connectedComponentIn_of_isCompact_of_monotone_of_endpoint_signs
    (g := fun t x => -g t x) hab hcd hde hS hbase ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp
    exact neg_eq_zero.mpr (hzero p hp)
  · intro t x ht hx htx
    apply hofzero t x ht hx
    exact neg_eq_zero.mp htx
  · exact hgcont.neg
  · intro x hx t₁ ht₁ t₂ ht₂ ht
    exact neg_le_neg (hg_anti x hx t₁ ht₁ t₂ ht₂ ht)
  · rw [hac, neg_zero]
  · rw [hbd, neg_zero]
  · intro x hx
    exact neg_nonpos.mpr (ha_pos x hx)
  · intro x hx
    exact neg_nonneg.mpr (hb_neg x hx)

end SafeAgents.StockChain.OwnFixedPoint.MonotoneParameterProjection
