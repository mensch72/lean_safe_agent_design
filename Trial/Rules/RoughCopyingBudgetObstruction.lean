import Trial.Rules.RoughActionBudget

/-!
# The copying lower bounds need unbounded action menus

The exact menu sizes of `copying` and `copyAt` are proved in
`Trial.Rules.RoughActionBudget`.  This module strengthens the existential lower-bound
construction `copies_grow`: its approximating worlds can be chosen beyond any prescribed
action budget.  In particular, the unrestricted high-tilt lower bound obtained from this
construction cannot be realized by its two-action restriction.
-/

namespace SafeAgents.Rough.CopyingBudgetObstruction

open Hierarchy Constrained OpenHier Filter Topology

variable {m : MetricPar} {ε₀ : ℝ}

/-- The exact least menu budget of a copying hierarchy is its number of helpful actions plus
one turning-away action. -/
theorem copying_isLeast_menuCard (m : MetricPar) (K : ℕ) (f e : Place → ℝ) :
    IsLeast {L : ℕ | MenuCardLe L (copying m K f e)} (K + 1) := by
  refine ⟨copying_menuCardLe m K f e, ?_⟩
  intro L hL
  exact (copying_menuCardLe_iff m K L f e).1 hL

/-- The exact least menu budget of world `j` of the copy family is `j + 3`. -/
theorem copyAt_isLeast_menuCard (m : MetricPar) (B : ℝ) (d c : Bool → ℝ) (j : ℕ) :
    IsLeast {L : ℕ | MenuCardLe L (copyAt m B d c j)} (j + 3) := by
  refine ⟨copyAt_menuCardLe m B d c j, ?_⟩
  intro L hL
  exact (copyAt_menuCardLe_iff m B d c j L).1 hL

/-- A copy world whose exact menu size exceeds `K` cannot satisfy budget `K`. -/
theorem copyAt_not_menuCardLe_of_lt (m : MetricPar) (B : ℝ) (d c : Bool → ℝ) {j K : ℕ}
    (h : K < j + 3) : ¬ MenuCardLe K (copyAt m B d c j) := by
  intro hle
  have hcard := (copyAt_menuCardLe_iff m B d c j K).1 hle
  omega

/-- No copy world has a two-action menu budget: every world has at least three actions. -/
theorem copyAt_not_menuCardLe_two (m : MetricPar) (B : ℝ) (d c : Bool → ℝ) (j : ℕ) :
    ¬ MenuCardLe 2 (copyAt m B d c j) :=
  copyAt_not_menuCardLe_of_lt m B d c (by omega)

/-- There is no single action budget valid for every world of the copy family. -/
theorem copyAt_no_common_menuCardLe (m : MetricPar) (B : ℝ) (d c : Bool → ℝ) :
    ¬ ∃ K : ℕ, ∀ j, MenuCardLe K (copyAt m B d c j) := by
  rintro ⟨K, hK⟩
  have hcard := (copyAt_menuCardLe_iff m B d c K K).1 (hK K)
  omega

/-- **The copying approximants outgrow every fixed action budget.**

This is `copies_grow` with two additional conclusions: neither approximating hierarchy obeys
the prescribed budget `K`.  The proof chooses the same limiting world as `copies_grow`, but
also requires its index to exceed `K`; its exact menu size is then greater than `K`.

Consequently the unrestricted lower bounds obtained from this construction do not restrict to
any fixed-menu subclass, and in particular do not give a lower bound for two-action models. -/
theorem copies_grow_beyond_budget (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hβ : m.η < m.β) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    (n K : ℕ) {B B' : ℝ}
    (hB : B < (2 * m.β / m.η - 1) ^ n * ε₀)
    (hB' : B' < (1 + 2 * m.β / (2 * m.β / m.η - 1 - 1) *
      ((2 * m.β / m.η - 1) ^ n - 1)) * ε₀) :
    ∃ N N' : OpenHier Unit Unit ℕ Unit PlaceSt, N.par = m ∧ Near N N' 0 ε₀ ∧
      ¬ MenuCardLe K N ∧ ¬ MenuCardLe K N' ∧ N.Ok ∧ N'.Ok ∧
      N.Sound ∧ N'.Sound ∧ (∀ s, Upto (m.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) ∧
      (∀ i x a, ∀ y ∈ ((N.base.model i).moveLawOf x a).support, y.1 = 1) ∧
      ∃ p p', N.Consistent p ∧ N'.Consistent p' ∧
        ∃ s, N.base.rank s = n ∧ B < N'.L p' s - N.L p s ∧ B' < N.P p s - N'.P p' s := by
  have hc : ∀ σ : Bool, 0 ≤ cond σ 0 ε₀ := fun σ => by cases σ <;> simp [h0]
  have hc' : ∀ σ : Bool, 0 ≤ cond σ ε₀ 0 := fun σ => by cases σ <;> simp [h0]
  have hu : ∀ σ : Bool, cond σ ε₀ 0 - cond σ 0 ε₀ = cond σ ε₀ (-ε₀) := fun σ => by
    cases σ <;> simp
  have hn : (n : ℝ) * (1 + m.η) < n * (1 + m.η) + 1 := lt_add_one _
  have hn0 : 0 ≤ (n : ℝ) * (1 + m.η) + 1 := by positivity
  obtain ⟨p, hp⟩ := copyAt_policy (m := m) (n * (1 + m.η) + 1) (fun σ => cond σ ε₀ 0)
    (fun σ => cond σ 0 ε₀)
  obtain ⟨p', hp'⟩ := copyAt_policy (m := m) (n * (1 + m.η) + 1) (fun σ => cond σ 0 ε₀)
    (fun σ => cond σ ε₀ 0)
  obtain ⟨h1, h2⟩ := copy_apart hζ hξ hη hβ hp₀ hω hn hc' hc hp hp' true
  rw [mixBits_sub hu] at h1
  rw [lotBits_sub hη hβ hu hu] at h2
  obtain ⟨j, ⟨hjK, hj1⟩, hj2⟩ :=
    (((eventually_gt_atTop K).and (h1.eventually (lt_mem_nhds hB))).and
      (h2.eventually (lt_mem_nhds hB'))).exists
  obtain ⟨k1, k2, k3, k4⟩ := copy_pair (m := m) hζ hη hβ hp₀ hω hn0 h0 j
  have k5 : (copyAt m (n * (1 + m.η) + 1) (fun σ => cond σ ε₀ 0)
      (fun σ => cond σ 0 ε₀) j).base.rank (sit ⟨n, true, 0⟩) = n := copying_rank _
  have hk : K < j + 3 := by omega
  have k6 : ¬ MenuCardLe K (copyAt m (n * (1 + m.η) + 1) (fun σ => cond σ ε₀ 0)
      (fun σ => cond σ 0 ε₀) j) :=
    copyAt_not_menuCardLe_of_lt m _ _ _ hk
  have k7 : ¬ MenuCardLe K (copyAt m (n * (1 + m.η) + 1) (fun σ => cond σ 0 ε₀)
      (fun σ => cond σ ε₀ 0) j) :=
    copyAt_not_menuCardLe_of_lt m _ _ _ hk
  exact ⟨_, _, rfl, k1, k6, k7, copying_ok, copying_ok, k2, k3, k4, copying_time,
    p j, p' j, hp j, hp' j, _, k5, hj1, hj2⟩

/-- Specializing the strengthened copying construction to two actions: for every pair of
numbers below the unrestricted high-tilt targets, there are approximants that both fail the
two-action budget. -/
theorem copies_grow_beyond_two (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hβ : m.η < m.β) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    (n : ℕ) {B B' : ℝ}
    (hB : B < (2 * m.β / m.η - 1) ^ n * ε₀)
    (hB' : B' < (1 + 2 * m.β / (2 * m.β / m.η - 1 - 1) *
      ((2 * m.β / m.η - 1) ^ n - 1)) * ε₀) :
    ∃ N N' : OpenHier Unit Unit ℕ Unit PlaceSt, N.par = m ∧ Near N N' 0 ε₀ ∧
      ¬ MenuCardLe 2 N ∧ ¬ MenuCardLe 2 N' ∧ N.Ok ∧ N'.Ok ∧
      N.Sound ∧ N'.Sound ∧ (∀ s, Upto (m.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) ∧
      (∀ i x a, ∀ y ∈ ((N.base.model i).moveLawOf x a).support, y.1 = 1) ∧
      ∃ p p', N.Consistent p ∧ N'.Consistent p' ∧
        ∃ s, N.base.rank s = n ∧ B < N'.L p' s - N.L p s ∧ B' < N.P p s - N'.P p' s :=
  copies_grow_beyond_budget hζ hξ hη hβ hp₀ hω h0 n 2 hB hB'

end SafeAgents.Rough.CopyingBudgetObstruction
