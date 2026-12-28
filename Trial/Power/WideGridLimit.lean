import Trial.Power.WideGrid

/-!
# On ever finer grids the power of people tends to that of the continuum

`WideModel.lean` defines the metric for a model whose states fill a continuum, and `WideGrid.lean`
the finite model that has one state per cell of a grid. Here the cells get smaller and smaller. The
states form a compact metric space, and chances have continuous densities (`WideModel.Ok`).

* `tendsto_gridV`: the counts `V_h` on the grids tend to the count of the continuum, uniformly in
  the state.
* `tendsto_gridI`, `tendsto_gridP`, `tendsto_gridLow`: so do the powers `I_h`, the power of all `P`
  and the lack of power `2^(−η P)`.

So here a coarse description is not a lower bound, and nothing grows with the number of cells: it is
an approximation. The reason is that nobody can aim at a point: the chance to land in a small cell
falls with its volume.
-/

namespace SafeAgents

open MeasureTheory Filter Set WideGrid
open scoped Topology

/-- Enough steps from any start reach the solution that reads lower ranks only.

* `X`, `β`: the states and the values (implicit)
* `rank`: the rank (implicit)
* `F`, `h`: the step; it reads lower ranks only
* `v`, `hv`: the solution
* `u`: any start
* `k`: the number of steps
* `x`: a state with a rank below `k`

The result is an equality. -/
theorem iterate_eq_of_rankLocal {X β : Type} {rank : X → ℕ} {F : X → (X → β) → β}
    (h : RankLocal rank F) {v : X → β} (hv : ∀ x, v x = F x v) (u : X → β) :
    ∀ (k : ℕ) (x : X), rank x < k → ((fun (u : X → β) x => F x u)^[k] u) x = v x := by
  intro k
  induction k with
  | zero => exact fun x hx => absurd hx (Nat.not_lt_zero _)
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply', hv x]
    exact h x _ _ fun y hy => ih y (by omega)

/-- **Solutions tend to the solution** if one step carries uniform limits over, and all steps read
lower ranks only.

* `X`: the states (implicit)
* `ι`, `l`: the index and how it runs (implicit)
* `rank`: the rank (implicit)
* `K`, `hK`: a bound of the ranks
* `F`, `Fn`: one step in the limit, and one step at each index (implicit)
* `hl`, `hln`: the steps read lower ranks only
* `v`, `hv`: the solution
* `vn`, `hvn`: the solutions at each index
* `C`, `hC`: a class of functions; the step in the limit does not lead out of it
* `hF`: one step carries uniform limits over
* `u`, `hu`: the start; it lies in the class

The result says that the solution lies in the class, and gives a uniform limit. -/
theorem tendstoUniformly_solution {X ι : Type} {l : Filter ι} {rank : X → ℕ} {K : ℕ}
    (hK : ∀ x, rank x < K) {F : X → (X → ℝ) → ℝ} {Fn : ι → X → (X → ℝ) → ℝ}
    (hl : RankLocal rank F) (hln : ∀ᶠ n in l, RankLocal rank (Fn n)) {v : X → ℝ}
    (hv : ∀ x, v x = F x v) {vn : ι → X → ℝ} (hvn : ∀ᶠ n in l, ∀ x, vn n x = Fn n x (vn n))
    {C : (X → ℝ) → Prop} (hC : ∀ u, C u → C fun x => F x u)
    (hF : ∀ u (un : ι → X → ℝ), C u → TendstoUniformly un u l →
      TendstoUniformly (fun n x => Fn n x (un n)) (fun x => F x u) l)
    {u : X → ℝ} (hu : C u) : C v ∧ TendstoUniformly vn v l := by
  obtain ⟨h1, h2⟩ := tendstoUniformly_iterate (F := fun u x => F x u)
    (Fn := fun n u x => Fn n x u) hC hF hu K
  have e : (fun (u : X → ℝ) x => F x u)^[K] u = v :=
    funext fun x => iterate_eq_of_rankLocal hl hv u K x (hK x)
  rw [e] at h1 h2
  refine ⟨h1, tendstoUniformly_congr_real h2 ?_⟩
  filter_upwards [hln, hvn] with n hn hvn
  exact fun x => iterate_eq_of_rankLocal hn hvn u K x (hK x)

namespace WideModel

variable {H A Ar J S : Type} [MeasurableSpace S] {W : WideModel H A Ar J S} [Fintype Ar]
  [TopologicalSpace J]

section Rank

variable [TopologicalSpace S]

/-- On a compact space the ranks are bounded.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `[Fintype Ar]`, `[TopologicalSpace J]`, `[TopologicalSpace S]`: as in `WideModel.Ok`
* `W`: the model (implicit)
* `[CompactSpace S]`: the space of the states is compact
* `hW`: the conditions on the data

The result is a bound. -/
theorem exists_rank_lt [CompactSpace S] (hW : W.Ok) : ∃ K, ∀ x, W.rank x < K := by
  obtain ⟨K, hK⟩ := (isCompact_range hW.rank_cont).bddAbove
  exact ⟨K + 1, fun x => Nat.lt_succ_of_le (hK (mem_range_self x))⟩

end Rank

variable [PseudoMetricSpace S] [CompactSpace S] {ι : Type} {l : Filter ι}
  {r : ι → SimpleFunc S S} {m : MetricPar}

/-- Cells that are small enough do not mix states of different ranks.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`,
  `hW`: as in `exists_rank_lt`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `ι`, `l`: the index and how it runs (implicit)
* `r`: the grids (implicit)
* `hr`: the grids become ever finer

The result holds for all indices that are far enough. -/
theorem eventually_rank_eq (hW : W.Ok) (hr : TendstoUniformly (fun n z => r n z) id l) :
    ∀ᶠ n in l, ∀ z, W.rank (r n z) = W.rank z := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hW.rank_cont) 1 one_pos
  filter_upwards [Metric.tendstoUniformly_iff.1 hr δ hδ] with n hn z
  have h1 := h (hn z)
  by_contra hne
  exact absurd h1 (not_lt.2 (Nat.pairwise_one_le_dist (Ne.symm hne)))

/-- The chances per volume hardly differ between near landings, whatever the state and the way to
aim.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`,
  `hW`: as in `exists_rank_lt`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `[CompactSpace J]`: the ways to aim form a compact space
* `h`: the player
* `a`: the own action, or none
* `ε`, `hε`: the error that is allowed

The result is a distance. -/
theorem aim_uniform [CompactSpace J] (hW : W.Ok) (h : H) (a : Option A) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ j x y y', dist y y' < δ → |W.aim h a j x y - W.aim h a j x y'| < ε := by
  let f : C((S × S) × J, ℝ) := ⟨fun p => W.aim h a p.2 p.1.1 p.1.2,
    (hW.aim_cont h a).comp (continuous_snd.prodMk continuous_fst)⟩
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous f.curry.continuous) ε hε
  refine ⟨δ, hδ, fun j x y y' hy => ?_⟩
  have h2 : dist (x, y) (x, y') < δ := by
    rw [Prod.dist_eq, dist_self]
    exact max_lt hδ hy
  exact (ContinuousMap.dist_apply_le_dist (f := f.curry (x, y)) (g := f.curry (x, y'))
    j).trans_lt (h1 h2)

omit [CompactSpace S] in
/-- The greatest chance per volume is continuous in the state and the landing.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`,
  `hW`: as in `exists_rank_lt`
* `[PseudoMetricSpace S]`: the distances between states
* `[CompactSpace J]`: the ways to aim form a compact space
* `h`: the player
* `a`: the own action, or none

The result is a continuity. -/
theorem continuous_reach [CompactSpace J] (hW : W.Ok) (h : H) (a : Option A) :
    Continuous fun p : S × S => W.reach h a p.1 p.2 := by
  have h1 := (isCompact_univ (X := J)).continuous_sSup
    (f := fun (p : S × S) (j : J) => W.aim h a j p.1 p.2)
    ((hW.aim_cont h a).comp (continuous_snd.prodMk continuous_fst))
  simp only [image_univ, sSup_range] at h1
  exact h1

omit [PseudoMetricSpace S] [CompactSpace S] in
/-- The greatest chance per volume is not negative.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `[Fintype Ar]`, `[TopologicalSpace J]`, `[TopologicalSpace S]`: as in `WideModel.Ok`
* `W`: the model (implicit)
* `hW`: the conditions on the data
* `h`: the player
* `a`: the own action, or none
* `x`: the state
* `y`: the landing

The result is an inequality. -/
theorem reach_nonneg [TopologicalSpace S] (hW : W.Ok) (h : H) (a : Option A) (x y : S) :
    0 ≤ W.reach h a x y :=
  Real.iSup_nonneg fun j => hW.aim_nonneg h a j x y

omit [CompactSpace S] in
/-- No way to aim has a greater chance per volume than the greatest one.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`,
  `hW`, `h`, `a`, `x`, `y`: as in `reach_nonneg`
* `[PseudoMetricSpace S]`: the distances between states
* `[CompactSpace J]`: the ways to aim form a compact space
* `j`: the way to aim

The result is an inequality. -/
theorem aim_le_reach [CompactSpace J] (hW : W.Ok) (h : H) (a : Option A) (j : J) (x y : S) :
    W.aim h a j x y ≤ W.reach h a x y := by
  have hc : Continuous fun j => W.aim h a j x y :=
    (hW.aim_cont h a).comp (f := fun j : J => (j, x, y)) (continuous_id.prodMk continuous_const)
  exact le_ciSup (isCompact_range hc).bddAbove j

/-- **In a small cell the chance per volume is nearly the greatest density.**

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`,
  `hW`, `h`, `a`: as in `reach_nonneg`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `ι`, `l`: the index and how it runs (implicit)
* `r`: the grids (implicit)
* `[CompactSpace J]`: the ways to aim form a compact space
* `[Nonempty J]`: there is a way to aim
* `[BorelSpace S]`: the measurable sets are the Borel sets
* `hr`: the grids become ever finer
* `ε`, `hε`: the error that is allowed

The result holds for all indices that are far enough. -/
theorem eventually_cellMean [CompactSpace J] [Nonempty J] [BorelSpace S] (hW : W.Ok)
    (hr : TendstoUniformly (fun n z => r n z) id l) (h : H) (a : Option A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ x z, W.vol.real (r n ⁻¹' {r n z}) ≠ 0 →
      |W.cellChance (r n) h a x (r n z) / W.vol.real (r n ⁻¹' {r n z}) - W.reach h a x z| ≤ ε := by
  have := hW.vol_fin
  obtain ⟨δ, hδ, h1⟩ := aim_uniform hW h a hε
  filter_upwards [Metric.tendstoUniformly_iff.1 hr (δ / 2) (half_pos hδ)] with n hn x z hv
  set c : Set S := r n ⁻¹' {r n z} with hc
  have hcm : MeasurableSet c := (r n).measurableSet_fiber _
  have hv0 : 0 < W.vol.real c := lt_of_le_of_ne measureReal_nonneg (Ne.symm hv)
  -- all points of the cell are near `z`
  have hnear : ∀ z' ∈ c, dist z' z < δ := fun z' hz' => by
    have e : r n z' = r n z := hz'
    have h2 := hn z'
    have h3 := hn z
    rw [id, e] at h2
    rw [id, dist_comm] at h3
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  have hint : ∀ j, IntegrableOn (W.aim h a j x) c W.vol := fun j =>
    (integrable_aim hW h a j x).integrableOn
  have hconst : ∀ t : ℝ, ∫ _ in c, t ∂W.vol = W.vol.real c * t := fun t => by
    rw [setIntegral_const, smul_eq_mul]
  have hup : ∀ j, ∫ z' in c, W.aim h a j x z' ∂W.vol ≤ W.vol.real c * (W.reach h a x z + ε) :=
    fun j => by
      rw [← hconst]
      refine setIntegral_mono_on (hint j) (integrable_const _).integrableOn hcm fun z' hz' => ?_
      have h2 := (abs_lt.1 (h1 j x z' z (hnear z' hz'))).2
      have h3 := aim_le_reach hW h a j x z
      linarith
  have hlow : ∀ j, W.vol.real c * (W.aim h a j x z - ε) ≤ ∫ z' in c, W.aim h a j x z' ∂W.vol :=
    fun j => by
      rw [← hconst]
      refine setIntegral_mono_on (integrable_const _).integrableOn (hint j) hcm fun z' hz' => ?_
      have h2 := (abs_lt.1 (h1 j x z' z (hnear z' hz'))).1
      linarith
  have hR := reach_nonneg hW h a x z
  have h2 : W.cellChance (r n) h a x (r n z) ≤ W.vol.real c * (W.reach h a x z + ε) :=
    Real.iSup_le hup (mul_nonneg hv0.le (by linarith))
  have hbdd : BddAbove (range fun j => ∫ z' in c, W.aim h a j x z' ∂W.vol) :=
    ⟨_, by rintro _ ⟨j, rfl⟩; exact hup j⟩
  have h3 : W.reach h a x z ≤ W.cellChance (r n) h a x (r n z) / W.vol.real c + ε := by
    refine ciSup_le fun j => ?_
    have h4 : W.vol.real c * (W.aim h a j x z - ε) ≤ W.cellChance (r n) h a x (r n z) :=
      (hlow j).trans (le_ciSup hbdd j)
    rw [mul_comm, ← le_div_iff₀ hv0] at h4
    linarith
  rw [abs_le]
  constructor
  · linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hv0]
    linarith [mul_comm (W.vol.real c) (W.reach h a x z + ε), add_comm ε (W.reach h a x z)]

omit [PseudoMetricSpace S] [CompactSpace S] [Fintype Ar] [TopologicalSpace J] in
/-- Almost every state lies in a cell that has a volume.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `[MeasurableSingletonClass S]`: single states are measurable
* `W`: the model
* `[MeasureTheory.IsFiniteMeasure W.vol]`: the measure of the states is finite
* `r`: the grid

The result holds almost everywhere. -/
theorem ae_cell_ne_zero [MeasurableSingletonClass S] (W : WideModel H A Ar J S)
    [IsFiniteMeasure W.vol] (r : SimpleFunc S S) :
    ∀ᵐ z ∂W.vol, W.vol.real (r ⁻¹' {r z}) ≠ 0 := by
  have h1 : ∀ y ∈ r.range, ∀ᵐ z ∂W.vol, r z = y → W.vol.real (r ⁻¹' {y}) ≠ 0 := fun y _ => by
    by_cases hy : W.vol.real (r ⁻¹' {y}) = 0
    · have h2 : W.vol (r ⁻¹' {y}) = 0 := (measureReal_eq_zero_iff).1 hy
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with z hz e
      exact absurd e hz
    · exact Eventually.of_forall fun _ _ => hy
  filter_upwards [(ae_ball_iff r.range.countable_toSet).2 h1] with z hz
  exact hz (r z) (r.mem_range_self z) rfl

variable [Fintype A]

omit [CompactSpace S] in
/-- What a landing adds per volume is continuous in the state and the landing.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`,
  `hW`, `h`: as in `reach_nonneg`
* `[PseudoMetricSpace S]`: the distances between states
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many own actions
* `[CompactSpace J]`: the ways to aim form a compact space
* `hζ`: `ζ` is positive

The result is a continuity. -/
theorem continuous_countDens [CompactSpace J] (hW : W.Ok) (hζ : 0 < m.ζ) (h : H) :
    Continuous fun p : S × S => W.countDens m h p.1 p.2 :=
  continuous_finsetSum _ fun a _ => continuous_const.mul
    ((continuous_reach hW h a).rpow_const fun _ => Or.inr hζ.le)

/-- It is bounded.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`,
  `hW`, `h`: as in `reach_nonneg`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many own actions
* `[CompactSpace J]`: the ways to aim form a compact space
* `hζ`: `ζ` is positive

The result is a bound. -/
theorem exists_countDens_le [CompactSpace J] (hW : W.Ok) (hζ : 0 < m.ζ) (h : H) :
    ∃ B, ∀ x y, |W.countDens m h x y| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_countDens (m := m) hW hζ h).continuousOn
  exact ⟨B, fun x y => hB (x, y) (mem_univ _)⟩

/-- **What a small cell adds per volume is nearly what its points add.**

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`,
  `hW`, `h`: as in `reach_nonneg`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `ι`, `l`: the index and how it runs (implicit)
* `r`: the grids (implicit)
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many own actions
* `[CompactSpace J]`: the ways to aim form a compact space
* `[Nonempty J]`: there is a way to aim
* `[BorelSpace S]`: the measurable sets are the Borel sets
* `[MeasurableSingletonClass S]`: single states are measurable
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `hr`: the grids become ever finer
* `ε`, `hε`: the error that is allowed

The result holds for all indices that are far enough. -/
theorem eventually_gridDens [CompactSpace J] [Nonempty J] [BorelSpace S]
    [MeasurableSingletonClass S] (hW : W.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hr : TendstoUniformly (fun n z => r n z) id l) (h : H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ x, ∀ᵐ z ∂W.vol, |W.gridDens m (r n) h x z - W.countDens m h x z| ≤ ε := by
  have := hW.vol_fin
  have hc0 : ∀ a : Option A, 0 ≤ (a.elim 1 (W.actW h) / m.p₀) ^ (1 - m.ζ) := fun a =>
    Real.rpow_nonneg (div_nonneg (by
      cases a with
      | none => exact zero_le_one
      | some a => exact (hW.actW_pos h a).le) hp.le) _
  set C : ℝ := ∑ a : Option A, (a.elim 1 (W.actW h) / m.p₀) ^ (1 - m.ζ) with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun a _ => hc0 a
  have hε1 : 0 < ε / (C + 1) := div_pos hε (by linarith)
  -- one action after the other
  have key : ∀ a : Option A, ∀ᶠ n in l, ∀ x z, W.vol.real (r n ⁻¹' {r n z}) ≠ 0 →
      |(W.cellChance (r n) h a x (r n z) / W.vol.real (r n ⁻¹' {r n z})) ^ m.ζ -
        W.reach h a x z ^ m.ζ| ≤ ε / (C + 1) := fun a => by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_reach hW h a).continuousOn
    have hB' : ∀ x z, W.reach h a x z ≤ B := fun x z =>
      (le_abs_self _).trans (hB (x, z) (mem_univ _))
    obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_Icc (a := (0 : ℝ)) (b := B + 1)).uniformContinuousOn_of_continuous
        ((continuous_id.rpow_const fun _ => Or.inr hζ.le).continuousOn (s := Icc 0 (B + 1))))
      _ hε1
    have hδ' : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) one_pos
    filter_upwards [eventually_cellMean hW hr h a hδ'] with n hn x z hv
    have h2 := hn x z hv
    have h3 := reach_nonneg hW h a x z
    have h4 := hB' x z
    have h5 := (abs_le.1 (h2.trans (min_le_right _ _))).2
    refine (h1 _ ⟨div_nonneg (cellChance_nonneg hW _ _ _ _ _) measureReal_nonneg, by linarith⟩ _
      ⟨h3, by linarith⟩ ?_).le
    rw [Real.dist_eq]
    exact (h2.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  filter_upwards [eventually_all.2 key] with n hn x
  filter_upwards [ae_cell_ne_zero W (r n)] with z hz
  rw [gridDens, countDens, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a : Option A, |(a.elim 1 (W.actW h) / m.p₀) ^ (1 - m.ζ) *
          (W.cellChance (r n) h a x (r n z) / W.vol.real (r n ⁻¹' {r n z})) ^ m.ζ -
          (a.elim 1 (W.actW h) / m.p₀) ^ (1 - m.ζ) * W.reach h a x z ^ m.ζ|
      ≤ ∑ a : Option A, (a.elim 1 (W.actW h) / m.p₀) ^ (1 - m.ζ) * (ε / (C + 1)) :=
        Finset.sum_le_sum fun a _ => by
          rw [← mul_sub, abs_mul, abs_of_nonneg (hc0 a)]
          exact mul_le_mul_of_nonneg_left (hn a x z hz) (hc0 a)
    _ = C * (ε / (C + 1)) := by rw [← Finset.sum_mul]
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith

/-! ## The counts -/

open Classical in
/-- One step of the count on a grid, written with an integral.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `[Fintype A]`: finitely many own actions
* `W`: the model
* `m`: the parameters of the metric
* `Vbar`: the counts where the model ends
* `r`: the grid
* `h`: the player
* `x`: the state
* `u`: the counts at the next states

The result is a real. -/
noncomputable def gridStep (W : WideModel H A Ar J S) (m : MetricPar) (Vbar : H → S → ℝ)
    (r : SimpleFunc S S) (h : H) (x : S) (u : S → ℝ) : ℝ :=
  if x ∈ W.terminal then Vbar h x else 1 + ∫ z, W.gridDens m r h x z * u (r z) ∂W.vol

omit [PseudoMetricSpace S] [CompactSpace S] in
/-- A cell whose rank is not lower adds nothing.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `hW`, `h`, `x`: as in `reach_nonneg`
* `[Fintype Ar]`, `[TopologicalSpace J]`, `[TopologicalSpace S]`: as in `WideModel.Ok`
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many own actions
* `[MeasurableSingletonClass S]`: single states are measurable
* `hζ`: `ζ` is positive
* `r`: the grid (implicit)
* `hr`: the point of a cell has the rank of its states
* `z`: a state in the cell (implicit)
* `hx`: the model goes on there
* `hz`: the rank of the cell's point is not lower

The result is an equality. -/
theorem gridDens_eq_zero [TopologicalSpace S] [MeasurableSingletonClass S] (hW : W.Ok)
    (hζ : 0 < m.ζ) {r : SimpleFunc S S} (hr : ∀ z, W.rank (r z) = W.rank z) (h : H) {x z : S}
    (hx : x ∉ W.terminal) (hz : W.rank x ≤ W.rank (r z)) : W.gridDens m r h x z = 0 :=
  Finset.sum_eq_zero fun a _ => by
    rw [cellChance_eq_zero hW hr h a hx hz, zero_div, Real.zero_rpow hζ.ne', mul_zero]

omit [PseudoMetricSpace S] [CompactSpace S] in
/-- One step on a grid reads the counts at states of a lower rank only.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `[Fintype Ar]`, `[TopologicalSpace J]`, `[TopologicalSpace S]`: as in `WideModel.Ok`
* `W`: the model (implicit)
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many own actions
* `[MeasurableSingletonClass S]`: single states are measurable
* `hW`: the conditions on the data
* `hζ`: `ζ` is positive
* `r`: the grid (implicit)
* `hr`: the point of a cell has the rank of its states
* `Vbar`: the counts where the model ends
* `h`: the player

The result is that the step reads lower ranks only. -/
theorem gridStep_local [TopologicalSpace S] [MeasurableSingletonClass S] (hW : W.Ok)
    (hζ : 0 < m.ζ) {r : SimpleFunc S S} (hr : ∀ z, W.rank (r z) = W.rank z) (Vbar : H → S → ℝ)
    (h : H) : RankLocal W.rank (W.gridStep m Vbar r h) := fun x v v' hv => by
  unfold gridStep
  split_ifs with hx
  · rfl
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show W.gridDens m r h x z * v (r z) = W.gridDens m r h x z * v' (r z)
    rcases lt_or_ge (W.rank (r z)) (W.rank x) with hz | hz
    · rw [hv _ hz]
    · rw [gridDens_eq_zero hW hζ hr h hx hz, zero_mul, zero_mul]

omit [PseudoMetricSpace S] [CompactSpace S] in
/-- The count on a grid meets its equation.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `m`, `[Fintype A]`,
  `[MeasurableSingletonClass S]`, `hW`, `hζ`, `r`, `hr`, `Vbar`, `h`: as in `gridStep_local`
* `[Fintype Ar]`, `[TopologicalSpace J]`, `[TopologicalSpace S]`: as in `WideModel.Ok`
* `hp`: the reference chance `p₀` is positive
* `x`: the state

The result is an equality. -/
theorem gridV_eq [TopologicalSpace S] [MeasurableSingletonClass S] (hW : W.Ok) (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) {r : SimpleFunc S S} (hr : ∀ z, W.rank (r z) = W.rank z) (Vbar : H → S → ℝ)
    (h : H) (x : S) : W.gridV m r Vbar h x = W.gridStep m Vbar r h x (W.gridV m r Vbar h) := by
  by_cases hx : x ∈ W.terminal
  · rw [gridStep, ite_eq_left hx, gridV_end W m r Vbar h hx]
  · rw [gridStep, ite_eq_right hx, ← gridV_move hW hζ hp hr Vbar h hx]

variable [CompactSpace J] [Nonempty J] [BorelSpace S] [MeasurableSingletonClass S]
  [l.IsCountablyGenerated]

/-- **On ever finer grids the counts tend to the count of the continuum**, uniformly in the state.
That count is bounded, measurable, and continuous outside of the frontier of the states where the
model ends.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideModel` (all but the instance implicit)
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `W`: the model (implicit)
* `[Fintype Ar]`, `[TopologicalSpace J]`: as in `WideModel.Ok`
* `ι`, `l`: the index and how it runs (implicit)
* `r`: the grids (implicit)
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many own actions
* `[CompactSpace J]`: the ways to aim form a compact space
* `[Nonempty J]`: there is a way to aim
* `[BorelSpace S]`: the measurable sets are the Borel sets
* `[MeasurableSingletonClass S]`: single states are measurable
* `[l.IsCountablyGenerated]`: it runs as in a sequence
* `hW`: the conditions on the data
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `hr`: the grids become ever finer
* `Vbar`: the counts where the model ends (implicit)
* `hV`: the counts where the model ends are continuous
* `h`: the player

The result says that the limit is tame, and gives a uniform limit. -/
theorem tendsto_gridV (hW : W.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hr : TendstoUniformly (fun n z => r n z) id l) {Vbar : H → S → ℝ}
    (hV : ∀ h, Continuous (Vbar h)) (h : H) :
    Tame (frontier W.terminal) (W.wideV m Vbar h) ∧
      TendstoUniformly (fun n => W.gridV m (r n) Vbar h) (W.wideV m Vbar h) l := by
  classical
  have := hW.vol_fin
  obtain ⟨K, hK⟩ := exists_rank_lt hW
  obtain ⟨B, hB⟩ := exists_countDens_le (m := m) hW hζ h
  have hcont := continuous_countDens (m := m) hW hζ h
  have hKm : ∀ x, AEStronglyMeasurable (W.countDens m h x) W.vol := fun x =>
    (hcont.comp (f := fun y => (x, y))
      (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable
  have hrz : ∀ z, Tendsto (fun n => r n z) l (𝓝 z) := fun z => hr.tendsto_at z
  refine tendstoUniformly_solution hK (F := W.countStep m Vbar h)
    (Fn := fun n => W.gridStep m Vbar (r n) h) (C := Tame (frontier W.terminal))
    (countStep_local hW hζ Vbar h)
    ((eventually_rank_eq hW hr).mono fun n hn => gridStep_local hW hζ hn Vbar h)
    (wideV_eq hW hζ Vbar h)
    ((eventually_rank_eq hW hr).mono fun n hn => gridV_eq hW hζ hp hn Vbar h)
    (fun u hu => ?_) (fun u un hu hun => ?_) (Tame.of_continuous continuous_const _)
      (u := fun _ => 0)
  · obtain ⟨M, hM⟩ := hu.bdd
    exact Tame.ite hW.end_meas (Tame.of_continuous (hV h) _) (Tame.of_continuous
      (continuous_const.add (continuous_integral_mul hKm hB (fun z => hcont.comp
        (f := fun x => (x, z)) (continuous_id.prodMk continuous_const)) hu.meas hM)) _)
  · have h1 := tendsto_integral_grid hW.end_null hrz (k := fun n x z => W.gridDens m (r n) h x z)
      (K := fun x z => W.countDens m h x z)
      (fun n x => ((r n).map fun y => ∑ a : Option A,
        (a.elim 1 (W.actW h) / m.p₀) ^ (1 - m.ζ) *
          (W.cellChance (r n) h a x y / W.vol.real (r n ⁻¹' {y})) ^
            m.ζ).measurable.aestronglyMeasurable) hKm hB
      (fun ε hε => eventually_gridDens hW hζ hp hr h hε) hu hun
    rw [Metric.tendstoUniformly_iff] at h1 ⊢
    intro ε hε
    filter_upwards [h1 ε hε] with n hn x
    show dist (W.countStep m Vbar h x u) (W.gridStep m Vbar (r n) h x (un n)) < ε
    unfold countStep gridStep
    split_ifs with hx
    · rwa [dist_self]
    · rw [dist_add_left]
      exact hn x

/-! ## The powers -/

omit [PseudoMetricSpace S] [CompactSpace S] [CompactSpace J] [Nonempty J] [BorelSpace S]
  [MeasurableSingletonClass S] in
/-- Every count is at least 1.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `m`, `[Fintype A]`, `hW`, `hζ`, `hp`,
  `Vbar`, `h`: as in `tendsto_gridV`
* `[Fintype Ar]`, `[TopologicalSpace J]`, `[TopologicalSpace S]`: as in `WideModel.Ok`
* `h1`: the counts where the model ends are at least 1
* `x`: the state

The result is an inequality. -/
theorem one_le_wideV [TopologicalSpace S] (hW : W.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    {Vbar : H → S → ℝ} (h1 : ∀ h x, 1 ≤ Vbar h x) (h : H) (x : S) : 1 ≤ W.wideV m Vbar h x := by
  by_cases hx : x ∈ W.terminal
  · rw [wideV_end hW hζ Vbar h hx]
    exact h1 h x
  induction hn : W.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [wideV_move hW hζ Vbar h hx]
    refine le_add_of_nonneg_right (integral_nonneg fun y => ?_)
    rcases lt_or_ge (W.rank y) (W.rank x) with hy | hy
    · refine mul_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (div_nonneg ?_
        hp.le) _) (Real.rpow_nonneg (reach_nonneg hW h a x y) _)) (zero_le_one.trans ?_)
      · cases a with
        | none => exact zero_le_one
        | some a => exact (hW.actW_pos h a).le
      · by_cases hy' : y ∈ W.terminal
        · rw [wideV_end hW hζ Vbar h hy']
          exact h1 h y
        · exact ih _ (hn ▸ hy) y hy' rfl
    · show 0 ≤ W.countDens m h x y * _
      rw [countDens_eq_zero hW hζ h hx hy, zero_mul]

omit [CompactSpace J] [Nonempty J] in
/-- Every count on a grid is at least 1.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`, `m`,
  `[Fintype A]`, `[BorelSpace S]`, `[MeasurableSingletonClass S]`, `hW`, `hp`, `Vbar`, `h`: as in
  `tendsto_gridV`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `[Nonempty Ar]`: the robot has an action
* `r`: the grid
* `h1`: the counts where the model ends are at least 1
* `x`: the state

The result is an inequality. -/
theorem one_le_gridV [Nonempty Ar] (hW : W.Ok) (hp : 0 < m.p₀) (r : SimpleFunc S S)
    {Vbar : H → S → ℝ} (h1 : ∀ h x, 1 ≤ Vbar h x) (h : H) (x : S) : 1 ≤ W.gridV m r Vbar h x :=
  (W.gridHier r).one_le_metricV (Hierarchy.single_lawful (onGrid_rankLaw W r) _)
    (Hierarchy.single_sound (onGrid_sound hW r) hW.humans_pos) hp.le (fun h s => by
      rcases s with _ | ⟨ix, _ | ⟨jy, up⟩⟩
      · exact le_rfl
      · exact h1 h ix.2
      · exact le_rfl) h _

/-- **What depends continuously on the counts of all players tends to its value for the continuum.**

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`, `ι`,
  `l`, `r`, `m`, `[Fintype A]`, `[CompactSpace J]`, `[Nonempty J]`, `[BorelSpace S]`,
  `[MeasurableSingletonClass S]`, `[l.IsCountablyGenerated]`, `hW`, `hζ`, `hp`, `hr`, `Vbar`, `hV`:
  as in `tendsto_gridV`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `[Fintype H]`: finitely many players
* `[Nonempty Ar]`: the robot has an action
* `h1`: the counts where the model ends are at least 1
* `g`, `hg`: the function; it is continuous where the counts are large enough

The result is a uniform limit. -/
theorem tendsto_of_counts [Fintype H] [Nonempty Ar] (hW : W.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hr : TendstoUniformly (fun n z => r n z) id l) {Vbar : H → S → ℝ}
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) {g : (H → ℝ) → ℝ}
    (hg : ContinuousOn g {v | ∀ h, 1 ≤ v h}) :
    Tame (frontier W.terminal) (fun x => g fun h => W.wideV m Vbar h x) ∧
      TendstoUniformly (fun n x => g fun h => W.gridV m (r n) Vbar h x)
        (fun x => g fun h => W.wideV m Vbar h x) l := by
  have hlim := fun h => tendsto_gridV hW hζ hp hr hV h
  exact tendsto_comp_ge hg (fun h => (hlim h).1) (fun h => (hlim h).2)
    (fun h x => one_le_wideV hW hζ hp h1 h x)
    (Eventually.of_forall fun n h x => one_le_gridV hW hp (r n) h1 h x)

/-- The level of a count is continuous in the counts.

* `H`: the persons (implicit)
* `ζ`: the exponent of the counts
* `h`: the person

The result is a continuity. -/
theorem continuousOn_levelI (ζ : ℝ) (h : H) :
    ContinuousOn (fun v : H → ℝ => levelI ζ (v h)) {v | ∀ h, 1 ≤ v h} :=
  continuousOn_const.mul ((continuous_apply h).continuousOn.logb fun _ hv =>
    (one_pos.trans_le (hv h)).ne')

/-- The power of all is continuous in the counts.

* `H`: the persons (implicit)
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is a player
* `ζ`, `ξ`: the exponents of the counts and of the persons
* `ω`, `hω`: the weights of the persons; they are positive

The result is a continuity. -/
theorem continuousOn_levelP [Fintype H] [Nonempty H] (ζ ξ : ℝ) {ω : H → ℝ} (hω : ∀ h, 0 < ω h) :
    ContinuousOn (fun v : H → ℝ => levelP ξ ω fun h => levelI ζ (v h)) {v | ∀ h, 1 ≤ v h} := by
  refine continuousOn_const.mul (ContinuousOn.logb (continuousOn_finsetSum _ fun h _ =>
    continuousOn_const.mul ((Real.continuous_const_rpow two_ne_zero).comp_continuousOn
      ((continuousOn_const.mul (continuousOn_levelI ζ h)).neg))) fun v _ => ?_)
  exact (Finset.sum_pos (fun h _ => mul_pos (hω h) (Real.rpow_pos_of_pos two_pos _))
    Finset.univ_nonempty).ne'

/-- **On ever finer grids the power of each person tends to that in the continuum.**

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`, `ι`,
  `l`, `r`, `m`, `[Fintype A]`, `[CompactSpace J]`, `[Nonempty J]`, `[BorelSpace S]`,
  `[MeasurableSingletonClass S]`, `[l.IsCountablyGenerated]`, `hW`, `hζ`, `hp`, `hr`, `Vbar`, `hV`,
  `h`: as in `tendsto_gridV`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `[Fintype H]`: finitely many players
* `[Nonempty Ar]`: the robot has an action
* `h1`: the counts where the model ends are at least 1

The result is a uniform limit. -/
theorem tendsto_gridI [Fintype H] [Nonempty Ar] (hW : W.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hr : TendstoUniformly (fun n z => r n z) id l) {Vbar : H → S → ℝ}
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (h : H) :
    TendstoUniformly (fun n x => (W.gridHier (r n)).metricI m (Hierarchy.singleBar Vbar) h
      [⟨(), x⟩]) (W.wideI m Vbar h) l :=
  (tendsto_of_counts hW hζ hp hr hV h1 (continuousOn_levelI m.ζ h)).2

/-- **On ever finer grids the power of all tends to that in the continuum.**

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`, `ι`,
  `l`, `r`, `m`, `[Fintype A]`, `[CompactSpace J]`, `[Nonempty J]`, `[BorelSpace S]`,
  `[MeasurableSingletonClass S]`, `[l.IsCountablyGenerated]`, `hW`, `hζ`, `hp`, `hr`, `Vbar`, `hV`:
  as in `tendsto_gridV`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is a player
* `[Nonempty Ar]`: the robot has an action
* `h1`: the counts where the model ends are at least 1

The result is a uniform limit. -/
theorem tendsto_gridP [Fintype H] [Nonempty H] [Nonempty Ar] (hW : W.Ok) (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) (hr : TendstoUniformly (fun n z => r n z) id l) {Vbar : H → S → ℝ}
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) :
    TendstoUniformly (fun n x => (W.gridHier (r n)).metricP m (Hierarchy.singleBar Vbar)
      [⟨(), x⟩]) (W.wideP m Vbar) l :=
  (tendsto_of_counts hW hζ hp hr hV h1 (continuousOn_levelP m.ζ m.ξ hW.humans_pos)).2

/-- The lack of power on ever finer grids tends to that in the continuum, which is bounded,
measurable, and continuous outside of the frontier of the states where the model ends.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `W`, `[Fintype Ar]`, `[TopologicalSpace J]`, `ι`,
  `l`, `r`, `m`, `[Fintype A]`, `[CompactSpace J]`, `[Nonempty J]`, `[BorelSpace S]`,
  `[MeasurableSingletonClass S]`, `[l.IsCountablyGenerated]`, `hW`, `hζ`, `hp`, `hr`, `Vbar`, `hV`:
  as in `tendsto_gridV`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is a player
* `[Nonempty Ar]`: the robot has an action
* `h1`: the counts where the model ends are at least 1

The result says that the limit is tame, and gives a uniform limit. -/
theorem tendsto_gridLow [Fintype H] [Nonempty H] [Nonempty Ar] (hW : W.Ok) (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) (hr : TendstoUniformly (fun n z => r n z) id l) {Vbar : H → S → ℝ}
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) :
    Tame (frontier W.terminal) (W.wideLow m Vbar) ∧
      TendstoUniformly (fun n => W.gridLow m (r n) Vbar) (W.wideLow m Vbar) l :=
  tendsto_of_counts (g := fun v => (2 : ℝ) ^ (-(m.η * levelP m.ξ W.humans fun h =>
    levelI m.ζ (v h)))) hW hζ hp hr hV h1 ((Real.continuous_const_rpow
      two_ne_zero).comp_continuousOn ((continuousOn_const.mul
        (continuousOn_levelP m.ζ m.ξ hW.humans_pos)).neg))

end WideModel

end SafeAgents
