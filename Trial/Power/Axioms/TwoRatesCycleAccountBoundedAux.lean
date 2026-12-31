import Trial.Power.Axioms.TwoRatesCycleAccountUnbounded

/-!
# Bounded cyclic accounts: algebraic audit lemmas

This file is in a fresh namespace and only adds lemmas about the affine transfer of a
closed play.  In particular, a product-one cycle with zero gain is the identity transfer.
-/

namespace SafeAgents.TwoRates.CycleAccountBounded

open SafeAgents.TwoRates.FiniteHeightAccount
open SafeAgents.TwoRates.CycleAccountUnbounded

universe u

variable {σ : Type u}
variable {step : σ → σ → Prop}

/-- The transfer through a closed play is multiplication by its product plus its gain. -/
theorem transfer_cycle_eq_prod_mul_add_cycleGain (u : σ → ℝ) (ρ : σ → σ → ℝ)
    {v : σ} (c : FinitePlay step v v) (x : ℝ) :
    transfer u ρ c x = prod ρ c * x + cycleGain u ρ c := by
  rw [transfer_eq_account_add_prod_mul_sub]
  unfold cycleGain
  ring

/-- A product-one, zero-gain closed play does not change any incoming account. -/
theorem transfer_cycle_eq_id_of_prod_eq_one_of_cycleGain_eq_zero
    (u : σ → ℝ) (ρ : σ → σ → ℝ) {v : σ} (c : FinitePlay step v v)
    (hP : prod ρ c = 1) (hg : cycleGain u ρ c = 0) (x : ℝ) :
    transfer u ρ c x = x := by
  rw [transfer_cycle_eq_prod_mul_add_cycleGain, hP, hg]
  ring

/-- A closed play with product at most one is nonexpansive up to its nonnegative gain. -/
theorem transfer_cycle_le_add_cycleGain_of_prod_le_one
    (u : σ → ℝ) (ρ : σ → σ → ℝ) (hρ : ∀ s t, 0 ≤ ρ s t)
    {v : σ} (c : FinitePlay step v v) (hP : prod ρ c ≤ 1)
    {x : ℝ} (hx : 0 ≤ x) :
    transfer u ρ c x ≤ x + cycleGain u ρ c := by
  rw [transfer_cycle_eq_prod_mul_add_cycleGain]
  have hprod : 0 ≤ prod ρ c := prod_nonneg ρ hρ c
  have hmul : prod ρ c * x ≤ x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hP) hx]
  linarith

/-- In the critical case the base increment of a positive-length unit-gain-zero cycle
must vanish.  This rules out a hidden positive reward at the base of such a cycle. -/
theorem increment_eq_zero_of_unit_cycle_of_cycleGain_eq_zero
    (u : σ → ℝ) (ρ : σ → σ → ℝ) (hu : ∀ s, 0 ≤ u s) (hρ : ∀ s t, 0 ≤ ρ s t)
    {v : σ} (c : FinitePlay step v v) (hc : IsCycle c)
    (_hP : prod ρ c = 1) (hg : cycleGain u ρ c = 0) : u v = 0 := by
  by_contra hne
  have hpos : 0 < u v := lt_of_le_of_ne (hu v) (Ne.symm hne)
  have hgain := cycleGain_pos_of_base_increment u ρ hu hρ c hc hpos
  rw [hg] at hgain
  exact (lt_irrefl 0 hgain)

/-- Positivity of the whole product forces every edge factor on a play to be positive. -/
theorem edgeFactorsPos_of_prod_pos (ρ : σ → σ → ℝ) (hρ : ∀ s t, 0 ≤ ρ s t)
    {s t : σ} (p : FinitePlay step s t) :
    0 < prod ρ p → EdgeFactorsPos ρ p := by
  induction p with
  | start => intro _; simp
  | @extend t v p h ih =>
      intro hP
      rw [prod_extend] at hP
      rw [edgeFactorsPos_extend]
      have hρ0 : 0 ≤ ρ t v := hρ t v
      have hp0 : 0 ≤ prod ρ p := prod_nonneg ρ hρ p
      have hρpos : 0 < ρ t v := by
        by_contra hn
        have hz : ρ t v = 0 := le_antisymm (le_of_not_gt hn) hρ0
        rw [hz, zero_mul] at hP
        exact lt_irrefl 0 hP
      have hppos : 0 < prod ρ p := by
        by_contra hn
        have hz : prod ρ p = 0 := le_antisymm (le_of_not_gt hn) hp0
        rw [hz, mul_zero] at hP
        exact lt_irrefl 0 hP
      exact ⟨hρpos, ih hppos⟩

/-- A unit-product cycle has positive factors on every edge. -/
theorem edgeFactorsPos_of_prod_eq_one (ρ : σ → σ → ℝ) (hρ : ∀ s t, 0 ≤ ρ s t)
    {v : σ} (c : FinitePlay step v v) (hP : prod ρ c = 1) :
    EdgeFactorsPos ρ c := by
  apply edgeFactorsPos_of_prod_pos ρ hρ c
  rw [hP]
  exact zero_lt_one

/-- In the critical case, every vertex visited by a product-one zero-gain cycle has
zero increment.  This is the precise zero-reward consequence of the gain hypothesis. -/
theorem increment_eq_zero_of_visits_of_unit_cycle_of_cycleGain_eq_zero
    (u : σ → ℝ) (ρ : σ → σ → ℝ) (hu : ∀ s, 0 ≤ u s) (hρ : ∀ s t, 0 ≤ ρ s t)
    {v w : σ} (c : FinitePlay step v v) (hc : IsCycle c)
    (hP : prod ρ c = 1) (hg : cycleGain u ρ c = 0) (hw : Visits w c) : u w = 0 := by
  by_contra hne
  have hpos : 0 < u w := lt_of_le_of_ne (hu w) (Ne.symm hne)
  have hfactors : EdgeFactorsPos ρ c := edgeFactorsPos_of_prod_eq_one ρ hρ c hP
  have hgain := cycleGain_pos_of_visits u ρ hu c hc hfactors hw hpos
  rw [hg] at hgain
  exact lt_irrefl 0 hgain

end SafeAgents.TwoRates.CycleAccountBounded
