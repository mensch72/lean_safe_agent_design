import Trial.Power.Axioms.TwoRatesReleaseWaitDominance

/-!
# Strict global optimality of waiting in the finite-horizon release problem

The preceding module shows that backward induction selects only waits and that
this list weakly minimises the terminal-inclusive cost.  Here the same
one-step strict wait-dominance estimate is propagated through an arbitrary
feasible list, giving strict optimality unless the list is exactly the all-wait
list.
-/

namespace SafeAgents.TwoRates.AssetRelease

open AssetReleaseAction

/-- Every feasible action list other than the all-wait list has strictly larger
value than the backward-induction optimum. -/
theorem value_lt_pathCost_of_ne_replicate_wait
    (a g θ Δ : ℝ) (ha : 0 < a) (hg : 0 < g)
    (hθ : 0 < θ) (hΔ : 0 < Δ) (K : ℕ)
    (s : AssetReleaseState) (hs : 0 < s.count)
    (as : List AssetReleaseAction) (hlen : as.length = K)
    (hfeas : Feasible a Δ s as)
    (hne : as ≠ List.replicate K .wait) :
    value a g θ Δ K s < pathCost a g θ Δ s as := by
  induction K generalizing s as with
  | zero =>
      cases as with
      | nil => exact (hne rfl).elim
      | cons act as => simp at hlen
  | succ K ih =>
      cases as with
      | nil => simp at hlen
      | cons act as =>
          change act ∈ menu Δ s ∧ Feasible a Δ (next a Δ s act) as at hfeas
          have hact : act ∈ menu Δ s := hfeas.1
          have hnext : 0 < (next a Δ s act).count :=
            next_count_pos ha hs hact
          have hlenTail : as.length = K := by
            simp only [List.length_cons] at hlen
            omega
          have hweak : value a g θ Δ K (next a Δ s act) ≤
              pathCost a g θ Δ (next a Δ s act) as :=
            value_le_pathCost a g θ Δ ha hg.le K (next a Δ s act) hnext
              as hlenTail hfeas.2
          have hpolicy : policy a g θ Δ (K + 1) s = .wait := by
            rcases s with ⟨x, available⟩
            exact policy_eq_wait a g θ Δ ha hg hθ hΔ K x available hs
          have hvalue : value a g θ Δ (K + 1) s =
              actionCost a g θ Δ K s .wait := by
            rw [value_succ_eq_actionCost_policy, hpolicy]
          have hrelease_lt (hr : .release ∈ menu Δ s) :
              actionCost a g θ Δ K s .wait <
                actionCost a g θ Δ K s .release := by
            rcases mem_menu_iff.mp hr with h | h
            · cases h
            · rcases h with ⟨_, hav, hΔx⟩
              rcases s with ⟨x, available⟩
              cases available with
              | false => cases hav
              | true =>
                  exact actionCost_wait_lt_release a g θ Δ ha hg hθ hΔ K hs hΔx
          cases act with
          | release =>
              calc
                value a g θ Δ (K + 1) s = actionCost a g θ Δ K s .wait := hvalue
                _ < actionCost a g θ Δ K s .release := hrelease_lt hact
                _ = s.count ^ (-θ) + g * value a g θ Δ K (next a Δ s .release) := rfl
                _ ≤ s.count ^ (-θ) + g *
                    pathCost a g θ Δ (next a Δ s .release) as :=
                  add_le_add le_rfl (mul_le_mul_of_nonneg_left hweak hg.le)
                _ = pathCost a g θ Δ s (.release :: as) := rfl
          | wait =>
              have hneTail : as ≠ List.replicate K .wait := by
                intro htail
                apply hne
                rw [List.replicate_succ, htail]
              have hstrictTail : value a g θ Δ K (next a Δ s .wait) <
                  pathCost a g θ Δ (next a Δ s .wait) as :=
                ih (next a Δ s .wait) hnext as hlenTail hfeas.2 hneTail
              calc
                value a g θ Δ (K + 1) s = actionCost a g θ Δ K s .wait := hvalue
                _ = s.count ^ (-θ) + g * value a g θ Δ K (next a Δ s .wait) := rfl
                _ < s.count ^ (-θ) + g *
                    pathCost a g θ Δ (next a Δ s .wait) as :=
                  add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hstrictTail hg)
                _ = pathCost a g θ Δ s (.wait :: as) := rfl

/-- The all-wait list strictly beats every other feasible list of the same
length. -/
theorem pathCost_replicate_wait_lt_of_ne
    (a g θ Δ : ℝ) (ha : 0 < a) (hg : 0 < g)
    (hθ : 0 < θ) (hΔ : 0 < Δ) (K : ℕ) (x : ℝ) (available : Bool) (hx : 0 < x)
    (as : List AssetReleaseAction) (hlen : as.length = K)
    (hfeas : Feasible a Δ ⟨x, available⟩ as)
    (hne : as ≠ List.replicate K .wait) :
    pathCost a g θ Δ ⟨x, available⟩ (List.replicate K .wait) <
      pathCost a g θ Δ ⟨x, available⟩ as := by
  rw [pathCost_replicate_wait_eq_geomSum_mul a g θ Δ ha hg hθ hΔ K x available hx,
    ← value_eq_geomSum_mul a g θ Δ ha hg hθ hΔ K x available hx]
  exact value_lt_pathCost_of_ne_replicate_wait a g θ Δ ha hg hθ hΔ K
    ⟨x, available⟩ hx as hlen hfeas hne

/-- Consequently the all-wait list is the unique global minimiser among
feasible action lists of its length. -/
theorem eq_replicate_wait_of_pathCost_le
    (a g θ Δ : ℝ) (ha : 0 < a) (hg : 0 < g)
    (hθ : 0 < θ) (hΔ : 0 < Δ) (K : ℕ) (x : ℝ) (available : Bool) (hx : 0 < x)
    (as : List AssetReleaseAction) (hlen : as.length = K)
    (hfeas : Feasible a Δ ⟨x, available⟩ as)
    (hcost : pathCost a g θ Δ ⟨x, available⟩ as ≤
      pathCost a g θ Δ ⟨x, available⟩ (List.replicate K .wait)) :
    as = List.replicate K .wait := by
  by_contra hne
  exact (not_lt_of_ge hcost)
    (pathCost_replicate_wait_lt_of_ne a g θ Δ ha hg hθ hΔ K x available hx
      as hlen hfeas hne)

end SafeAgents.TwoRates.AssetRelease
