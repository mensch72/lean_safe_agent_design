import Trial.Rules.WideOwnNearTie

/-!
# Sharp failure of grid convergence for the own-level pick without a gap

This module turns the one-state perturbation in `WideOwnNearTie` into an explicit sequence.
Along `mesh n = 1 / (n + 1)`, both the continuum parameter and the grid perturbation tend to
zero, the certified uniform level error is at most `mesh n`, and the unique picks are always
`high` and `low`, respectively.  Their distance is constantly `1 / 4`.

The result concerns the same fixed-point and lexicographic-selection model as
`WideOwnNearTie`; it does not claim to instantiate the full `WideProposal` model on a
`SimpleFunc` grid.  It proves that a uniform level-error estimate alone cannot yield a vanishing
pick-error bound or convergence when the selection gap is allowed to vanish.
-/

namespace SafeAgents.OwnGridCounter.Sharp

open Filter
open scoped Topology

noncomputable section

/-- The common continuum parameter and certified grid-level error at stage `n`. -/
def mesh (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- The unique continuum pick at every stage of the near-tie family. -/
def continuumPick (_ : ℕ) : Choice := high

/-- The unique perturbed (grid) pick at every stage of the near-tie family. -/
def gridPick (_ : ℕ) : Choice := low

/-- Every mesh size is positive. -/
theorem mesh_pos (n : ℕ) : 0 < mesh n := by
  unfold mesh
  positivity

/-- The mesh sizes tend to zero. -/
theorem mesh_tendsto_zero : Tendsto mesh atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)
  exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- The continuum pick is unique at every stage. -/
theorem picked_continuum_family (n : ℕ) (q : Choice) :
    Picked (mesh n) 0 q ↔ q = continuumPick n := by
  simpa only [continuumPick] using
    (picked_continuum (ε := mesh n) (mesh_pos n) q)

/-- The perturbed pick is unique and is the other fixed point at every stage. -/
theorem picked_grid_family (n : ℕ) (q : Choice) :
    Picked (mesh n) (mesh n) q ↔ q = gridPick n := by
  simpa only [gridPick] using
    (picked_grid (ε := mesh n) (δ := mesh n) (mesh_pos n)
      (by linarith [mesh_pos n]) q)

/-- The uniform level error is certified by the mesh size at every stage. -/
theorem level_error_family (n : ℕ) (q : Choice) :
    |level (mesh n) (mesh n) q - level (mesh n) 0 q| ≤ mesh n :=
  level_error (mesh_pos n).le (mesh n) q

/-- The two picks remain at distance `1 / 4` at every stage. -/
theorem dist_picks_family (n : ℕ) :
    dist (gridPick n) (continuumPick n) = 1 / 4 := by
  simpa only [gridPick, continuumPick] using dist_picks

/-- The original arbitrary-`η` near-tie theorem, packaged with the fixed pick distance. -/
theorem exists_near_tie_pick_flip_with_distance {η : ℝ} (hη : 0 < η) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ δ < η ∧
      (∀ q, |level ε δ q - level ε 0 q| ≤ δ) ∧
      (∀ q, Picked ε 0 q ↔ q = high) ∧
      (∀ q, Picked ε δ q ↔ q = low) ∧
      dist low high = 1 / 4 := by
  obtain ⟨ε, δ, hε, hδ, hδη, hlevel, hcontinuum, hgrid⟩ :=
    exists_near_tie_pick_flip hη
  exact ⟨ε, δ, hε, hδ, hδη, hlevel, hcontinuum, hgrid, dist_picks⟩

/-- The two own-level solutions are distinct, so the unique-solution gap hypothesis fails. -/
theorem own_level_solutions_not_unique :
    ∃ q₁ q₂ : Choice, Solution q₁ ∧ Solution q₂ ∧ q₁ ≠ q₂ := by
  refine ⟨low, high, solution_low, solution_high, ?_⟩
  intro h
  have hd := dist_picks
  rw [h, dist_self] at hd
  norm_num at hd

/-- The continuum selection gap is exactly `mesh n / 4`, hence tends to zero. -/
theorem continuum_selection_gap (n : ℕ) :
    level (mesh n) 0 high - level (mesh n) 0 low = mesh n / 4 := by
  rw [level_high, level_low]
  ring

/-- The continuum selection gap tends to zero along the explicit family. -/
theorem continuum_selection_gap_tendsto_zero :
    Tendsto (fun n => level (mesh n) 0 high - level (mesh n) 0 low) atTop (𝓝 0) := by
  rw [show (fun n => level (mesh n) 0 high - level (mesh n) 0 low) =
    (fun n => mesh n / 4) from funext fun n => continuum_selection_gap n]
  simpa only [zero_div] using mesh_tendsto_zero.div_const 4

/-- Any laws picked by the perturbed rule in this family must equal `low`. -/
theorem eq_low_of_picked_grid_family {q : ℕ → Choice}
    (hq : ∀ n, Picked (mesh n) (mesh n) (q n)) (n : ℕ) : q n = low := by
  simpa only [gridPick] using (picked_grid_family n (q n)).1 (hq n)

/-- Any laws picked by the continuum rule in this family must equal `high`. -/
theorem eq_high_of_picked_continuum_family {p : ℕ → Choice}
    (hp : ∀ n, Picked (mesh n) 0 (p n)) (n : ℕ) : p n = high := by
  simpa only [continuumPick] using (picked_continuum_family n (p n)).1 (hp n)

/-- Every pair of picks from this family has pick error exactly `1 / 4`. -/
theorem dist_picked_family {q p : ℕ → Choice}
    (hq : ∀ n, Picked (mesh n) (mesh n) (q n))
    (hp : ∀ n, Picked (mesh n) 0 (p n)) (n : ℕ) :
    dist (q n) (p n) = 1 / 4 := by
  rw [eq_low_of_picked_grid_family hq n, eq_high_of_picked_continuum_family hp n]
  exact dist_picks

/-- Despite mesh and certified level error tending to zero, pick error does not tend to zero. -/
theorem pick_error_not_tendsto_zero {q p : ℕ → Choice}
    (hq : ∀ n, Picked (mesh n) (mesh n) (q n))
    (hp : ∀ n, Picked (mesh n) 0 (p n)) :
    ¬ Tendsto (fun n => dist (q n) (p n)) atTop (𝓝 0) := by
  have he : (fun n => dist (q n) (p n)) = fun _ => (1 / 4 : ℝ) :=
    funext fun n => dist_picked_family hq hp n
  rw [he]
  intro h
  have hzero : (1 / 4 : ℝ) = 0 := tendsto_const_nhds_iff.mp h
  norm_num at hzero

/-- The explicit grid picks do not converge to the continuum pick. -/
theorem gridPick_not_tendsto_continuumPick :
    ¬ Tendsto gridPick atTop (𝓝 (continuumPick 0)) := by
  have h := pick_error_not_tendsto_zero
    (q := gridPick) (p := continuumPick)
    (fun n => (picked_grid_family n (gridPick n)).2 rfl)
    (fun n => (picked_continuum_family n (continuumPick n)).2 rfl)
  intro hlim
  apply h
  have hd := tendsto_iff_dist_tendsto_zero.1 hlim
  simpa only [continuumPick] using hd

/-- **No vanishing bound in the certified level error can bound the pick error.**

Suppose `B δ` tends to `0` as `δ` tends to `0`.  It cannot be a universal bound for all
perturbations with uniform level error at most `δ` and unique continuum and perturbed picks:
the explicit family above would force `1 / 4 ≤ B (mesh n)` for every `n`, while the right-hand
side tends to zero. -/
theorem no_vanishing_level_error_bound (B : ℝ → ℝ)
    (hB : Tendsto B (𝓝 0) (𝓝 0)) :
    ¬ ∀ ε δ : ℝ, ∀ qc qg : Choice, 0 < ε → 0 < δ →
      (∀ q, |level ε δ q - level ε 0 q| ≤ δ) →
      (∀ q, Picked ε 0 q ↔ q = qc) →
      (∀ q, Picked ε δ q ↔ q = qg) →
      dist qg qc ≤ B δ := by
  intro h
  have hle : ∀ n, (1 / 4 : ℝ) ≤ B (mesh n) := by
    intro n
    rw [← dist_picks]
    exact h (mesh n) (mesh n) high low (mesh_pos n) (mesh_pos n)
      (level_error_family n)
      (by simpa only [continuumPick] using picked_continuum_family n)
      (by simpa only [gridPick] using picked_grid_family n)
  have hlim : Tendsto (fun n => B (mesh n)) atTop (𝓝 0) :=
    hB.comp mesh_tendsto_zero
  have hquarter : (1 / 4 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hle)
  norm_num at hquarter

end

end SafeAgents.OwnGridCounter.Sharp
