import Trial.Rules.RoughActionBudget

/-!
# Copy-chain growth with an explicit exact menu budget

The unrestricted lower-bound construction in `RoughEvenGrows` hides the index of the
selected copy world.  This file strengthens that construction: the index can be chosen
above any prescribed bound, and both selected hierarchies have exact menu cardinality
`j + 3`.  Thus the copy-chain approach to the unrestricted equal-length cap is explicit
about requiring arbitrarily large, but finite, action menus.
-/

namespace SafeAgents.Rough.ExplicitMenuGrowth

open Hierarchy Constrained OpenHier Filter Topology

/-- **Copy-chain growth with arbitrarily large exact finite menus.**

For every target below the unrestricted equal-length long-term and power bounds, and every
`J`, there are two lawful equal-time hierarchies whose errors exceed those targets.  Both
hierarchies have menu cardinality exactly `j + 3` for some `j ≥ J`: they obey that budget and
do not obey the budget `j + 2`.  In particular, the witnesses are not silently two-action
hierarchies, and no fixed menu bound bounds all the witnesses produced by this construction.
-/
theorem copies_grow_exact_menu {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : m.η < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀) (n J : ℕ) {B B' : ℝ}
    (hB : B < (2 * m.β / m.η - 1) ^ n * ε₀)
    (hB' : B' < (1 + 2 * m.β / (2 * m.β / m.η - 1 - 1) *
      ((2 * m.β / m.η - 1) ^ n - 1)) * ε₀) :
    ∃ N N' : OpenHier Unit Unit ℕ Unit PlaceSt, ∃ j : ℕ,
      J ≤ j ∧ N.par = m ∧ EvenMoves N ∧ EvenMoves N' ∧ Near N N' 0 ε₀ ∧
      N.Ok ∧ N'.Ok ∧ N.Sound ∧ N'.Sound ∧
      (∀ s, Upto (m.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) ∧
      MenuCardLe (j + 3) N ∧ ¬ MenuCardLe (j + 2) N ∧
      MenuCardLe (j + 3) N' ∧ ¬ MenuCardLe (j + 2) N' ∧
      ∃ p p', N.Consistent p ∧ N'.Consistent p' ∧
        ∃ s, N.base.rank s = n ∧ B < N'.L p' s - N.L p s ∧
          B' < N.P p s - N'.P p' s := by
  have hc : ∀ σ : Bool, 0 ≤ cond σ 0 ε₀ := fun σ => by cases σ <;> simp [h0]
  have hc' : ∀ σ : Bool, 0 ≤ cond σ ε₀ 0 := fun σ => by cases σ <;> simp [h0]
  have hu : ∀ σ : Bool, cond σ ε₀ 0 - cond σ 0 ε₀ = cond σ ε₀ (-ε₀) := fun σ => by
    cases σ <;> simp
  have hn : (n : ℝ) * (1 + m.η) < n * (1 + m.η) + 1 := lt_add_one _
  have hn0 : 0 ≤ (n : ℝ) * (1 + m.η) + 1 := by positivity
  obtain ⟨p, hp⟩ := copyAt_policy (m := m) (n * (1 + m.η) + 1)
    (fun σ => cond σ ε₀ 0) (fun σ => cond σ 0 ε₀)
  obtain ⟨p', hp'⟩ := copyAt_policy (m := m) (n * (1 + m.η) + 1)
    (fun σ => cond σ 0 ε₀) (fun σ => cond σ ε₀ 0)
  obtain ⟨h1, h2⟩ := copy_apart hζ hξ hη hβ hp₀ hω hn hc' hc hp hp' true
  rw [mixBits_sub hu] at h1
  rw [lotBits_sub hη hβ hu hu] at h2
  have hev : ∀ᶠ j in atTop,
      J ≤ j ∧
        B < (copyAt m (n * (1 + m.η) + 1) (fun σ => cond σ 0 ε₀)
          (fun σ => cond σ ε₀ 0) j).L (p' j) (sit ⟨n, true, 0⟩) -
        (copyAt m (n * (1 + m.η) + 1) (fun σ => cond σ ε₀ 0)
          (fun σ => cond σ 0 ε₀) j).L (p j) (sit ⟨n, true, 0⟩) ∧
        B' < (copyAt m (n * (1 + m.η) + 1) (fun σ => cond σ ε₀ 0)
          (fun σ => cond σ 0 ε₀) j).P (p j) (sit ⟨n, true, 0⟩) -
        (copyAt m (n * (1 + m.η) + 1) (fun σ => cond σ 0 ε₀)
          (fun σ => cond σ ε₀ 0) j).P (p' j) (sit ⟨n, true, 0⟩) :=
    (eventually_ge_atTop J).and ((h1.eventually (lt_mem_nhds hB)).and
      (h2.eventually (lt_mem_nhds hB')))
  obtain ⟨j, hjJ, hj1, hj2⟩ := hev.exists
  obtain ⟨k1, k2, k3, k4⟩ := copy_pair (m := m) hζ hη hβ hp₀ hω hn0 h0 j
  let N := copyAt m (n * (1 + m.η) + 1) (fun σ => cond σ ε₀ 0)
    (fun σ => cond σ 0 ε₀) j
  let N' := copyAt m (n * (1 + m.η) + 1) (fun σ => cond σ 0 ε₀)
    (fun σ => cond σ ε₀ 0) j
  have hEven : EvenMoves N := fun i x _ => ⟨1, fun a _ => copying_time i x a⟩
  have hEven' : EvenMoves N' := fun i x _ => ⟨1, fun a _ => copying_time i x a⟩
  have hcard : MenuCardLe (j + 3) N := copyAt_menuCardLe _ _ _ _ _
  have hcard' : MenuCardLe (j + 3) N' := copyAt_menuCardLe _ _ _ _ _
  have hnot : ¬ MenuCardLe (j + 2) N := by
    intro h
    have hle := (copyAt_menuCardLe_iff _ _ _ _ j (j + 2)).1 h
    omega
  have hnot' : ¬ MenuCardLe (j + 2) N' := by
    intro h
    have hle := (copyAt_menuCardLe_iff _ _ _ _ j (j + 2)).1 h
    omega
  have hrank : N.base.rank (sit ⟨n, true, 0⟩) = n := copying_rank _
  refine ⟨N, N', j, hjJ, rfl, hEven, hEven', k1, copying_ok, copying_ok, k2, k3, k4,
    hcard, hnot, hcard', hnot', p j, p' j, hp j, hp' j, sit ⟨n, true, 0⟩, hrank, ?_, ?_⟩
  · exact hj1
  · exact hj2

end SafeAgents.Rough.ExplicitMenuGrowth
