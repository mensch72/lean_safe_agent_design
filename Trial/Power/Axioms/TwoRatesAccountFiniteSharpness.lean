import Trial.Power.Axioms.TwoRatesAccountFinite

/-!
# Sharpness of the finite-play account bounds

The upper bounds in `TwoRatesAccountFinite` are attained by a canonical chain
with constant increments and constant edge factors.  This file constructs that
chain for every horizon, proves that its account equals the finite-horizon
bound, and shows that the contracting uniform bound is the limit of these
explicit accounts.
-/

namespace SafeAgents.TwoRates.FiniteHeightAccount.Sharpness

open Filter
open scoped Topology

/-- The transition relation used for the canonical chain.  Its edges are
unconstrained; the particular play constructed below visits `0, 1, …, N`. -/
abbrev chainStep (_ _ : ℕ) : Prop := True

/-- The canonical `N`-edge play `0 → 1 → ⋯ → N`. -/
def constantPlay : (N : ℕ) → FinitePlay chainStep 0 N
  | 0 => .start 0
  | N + 1 => (constantPlay N).extend (by trivial)

@[simp] theorem constantPlay_length (N : ℕ) : (constantPlay N).length = N := by
  induction N with
  | zero => rfl
  | succ N ih => simp [constantPlay, ih]

/-- Constant increments `M` and constant factors `R` attain the finite-horizon
bound at every `N`, without any inequality or nonnegativity hypothesis. -/
theorem constantPlay_account (M R : ℝ) (N : ℕ) :
    (constantPlay N).account (fun _ => M) (fun _ _ => R) = horizonBound M R N := by
  induction N with
  | zero =>
      norm_num [constantPlay, horizonBound, SafeAgents.TwoRates.geomSum]
  | succ N ih =>
      rw [constantPlay, FinitePlay.account_extend, ih]
      simp only [horizonBound]
      have hgeom : SafeAgents.TwoRates.geomSum R (N + 1 + 1) =
          1 + R * SafeAgents.TwoRates.geomSum R (N + 1) :=
        SafeAgents.TwoRates.geomSum_succ_eq R (N + 1)
      rw [hgeom]
      ring

/-- Consequently no smaller constant bounds every `N`-edge account when the
increments and factors are allowed to attain `M` and `R`. -/
theorem horizonBound_le_of_forall_account_le {M R B : ℝ} {N : ℕ}
    (h : ∀ {s t : ℕ} (p : FinitePlay chainStep s t), p.length = N →
      p.account (fun _ => M) (fun _ _ => R) ≤ B) :
    horizonBound M R N ≤ B := by
  rw [← constantPlay_account M R N]
  exact h (constantPlay N) (constantPlay_length N)

/-- In the contracting regime, the canonical accounts converge to the uniform
bound `M * (1 / (1 - R))`. -/
theorem tendsto_constantPlay_account {M R : ℝ} (hR : 0 ≤ R) (hR1 : R < 1) :
    Tendsto (fun N : ℕ =>
      (constantPlay N).account (fun _ => M) (fun _ _ => R)) atTop
      (nhds (M * (1 / (1 - R)))) := by
  have hgeom := (SafeAgents.TwoRates.geomSum_tendsto_inv hR hR1).const_mul M
  have hshift := hgeom.comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun N : ℕ => M * SafeAgents.TwoRates.geomSum R (N + 1)) atTop
    (nhds (M * (1 / (1 - R)))) at hshift
  simpa only [constantPlay_account, horizonBound] using hshift

/-- The uniform contracting constant is least possible: every bound valid for
all canonical chain accounts is at least `M * (1 / (1 - R))`. -/
theorem mul_inv_le_of_forall_constantPlay_account_le {M R B : ℝ}
    (hR : 0 ≤ R) (hR1 : R < 1)
    (h : ∀ N : ℕ,
      (constantPlay N).account (fun _ => M) (fun _ _ => R) ≤ B) :
    M * (1 / (1 - R)) ≤ B := by
  apply le_of_tendsto (tendsto_constantPlay_account (M := M) hR hR1)
  filter_upwards with N
  exact h N

/-- The same minimality statement for a bound on every play in the canonical
chain relation, not just on the distinguished play of each length. -/
theorem mul_inv_le_of_forall_chain_account_le {M R B : ℝ}
    (hR : 0 ≤ R) (hR1 : R < 1)
    (h : ∀ {s t : ℕ} (p : FinitePlay chainStep s t),
      p.account (fun _ => M) (fun _ _ => R) ≤ B) :
    M * (1 / (1 - R)) ≤ B := by
  exact mul_inv_le_of_forall_constantPlay_account_le hR hR1
    (fun N => h (constantPlay N))

end SafeAgents.TwoRates.FiniteHeightAccount.Sharpness
