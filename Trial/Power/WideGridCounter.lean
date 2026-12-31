import Trial.Power.WideGridNoZero

namespace SafeAgents.WideModel.NoZero

open MeasureTheory Filter Set Rough SafeAgents.WideGrid

/-- A finite discrete metric, used only to meet the compact-metric hypotheses of `WideError`. -/
local instance finPseudoMetric (N : ℕ) : PseudoMetricSpace (Fin N) :=
  PseudoMetricSpace.ofDistTopology (fun x y => if x = y then 0 else 1)
    (by intro x; simp) (by intro x y; by_cases h : x = y <;> simp [h, eq_comm])
    (by intro x y z; by_cases hxy : x = y <;> by_cases hyz : y = z <;>
      by_cases hxz : x = z <;> subst_vars <;> simp_all)
    (by
      intro s
      constructor
      · intro hs x hx
        refine ⟨1, zero_lt_one, ?_⟩
        intro y hxy
        by_contra hy
        have hne : x ≠ y := fun h => hy (h ▸ hx)
        simp [hne] at hxy
      · intro h
        exact isOpen_discrete s)

/-- The one-move model used in the counterexample. -/
noncomputable def counterModel (N : ℕ) : WideModel Unit Empty Unit Unit Bool (Fin (N + 1)) where
  terminal := {true}
  border := ∅
  next := fun _ _ => true
  vol := fun _ => Measure.count
  actW := fun _ a => Empty.elim a
  humans := fun _ => 1
  aim := fun _ _ _ _ y => if y = 0 then 1 else 0
  move := fun _ _ _ => (N + 1 : ℝ)⁻¹
  dur := fun _ _ _ => 0
  robot := fun _ _ => 1
  rank := fun x => if x = false then 1 else 0

/-- One cell, represented by the unique point at which the density is nonzero. -/
def counterGrid (N : ℕ) : SimpleFunc (Fin (N + 1)) (Fin (N + 1)) :=
  SimpleFunc.const _ 0

/-- The parameters have `ζ = 1/2` and `p₀ = 1`. -/
noncomputable def counterPar : MetricPar where
  ζ := 1 / 2
  ξ := 1
  η := 1
  β := 0
  p₀ := 1
  ωH := 0
  ωr := 0

/-- The terminal count is one. -/
def counterBar : Unit → Bool → ℝ := fun _ _ => 1

/-- The finite one-move model is sound. -/
theorem counterModel_ok (N : ℕ) : (counterModel N).Ok where
  lands :=
    { steady := WideGrid.Steady.const Measure.count
      next_meas := fun _ => measurable_const
      next_cont := fun _ => Eventually.of_forall fun _ => continuousAt_const
      next_null := fun _ => Eventually.of_forall fun _ => by simp [counterModel] }
  end_border := by
    have h : frontier ({true} : Set Bool) = ∅ := (isClopen_discrete _).frontier_eq
    change frontier ({true} : Set Bool) ⊆ (∅ : Set Bool)
    rw [h]
  end_meas := MeasurableSet.of_discrete
  actW_pos := fun _ a => Empty.elim a
  humans_pos := by intro h; norm_num [counterModel]
  aim_nonneg := by
    intro h o j x y
    dsimp [counterModel]
    split_ifs <;> norm_num
  aim_cont := by
    intro h o
    exact continuous_of_discreteTopology
  aim_le := by
    intro h o j x hx
    simp [counterModel, integral_count]
  aim_rank := by
    intro h o j x hx y hy
    cases x <;> simp_all [counterModel]
  move_nonneg := by
    intro b x y
    dsimp [counterModel]
    positivity
  move_cont := by
    intro b
    exact continuous_of_discreteTopology
  move_prob := by
    intro b x hx
    have hxfalse : x = false := by cases x <;> simp_all [counterModel]
    subst x
    simp [counterModel, integral_count, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity : (N + 1 : ℝ) ≠ 0)
  move_rank := by
    intro b x hx y hy
    cases x <;> simp_all [counterModel]
  dur_nonneg := by intro b x y; rfl
  dur_cont := by intro b; exact continuous_of_discreteTopology
  robot_nonneg := by intro x b; norm_num [counterModel]
  robot_sum := by intro x; simp [counterModel]
  robot_meas := by intro b; exact measurable_of_countable _
  robot_cont := by
    intro b x hx
    exact continuous_of_discreteTopology.continuousAt
  rank_lt := ⟨2, by intro x; cases x <;> simp [counterModel]⟩

/-- All retained variation bounds hold with value zero. -/
theorem counterModel_varies (N : ℕ) :
    SafeAgents.WideModel.VariesNoZero (counterModel N) (counterGrid N) (fun x' x => x' = x) 0 0 0 0 0 0 where
  land_nonneg := le_rfl
  start_nonneg := le_rfl
  vol_nonneg := le_rfl
  act_nonneg := le_rfl
  dur_nonneg := le_rfl
  refl := fun _ => rfl
  step := by
    intro x' x hn z
    cases hn
    rfl
  rank_eq := by
    intro x' x hn
    cases hn
    rfl
  end_iff := by
    intro x' x hn
    cases hn
    rfl
  start := by
    intro x' x hn hx h o j y
    cases hn
    apply upto_self le_rfl
    dsimp [counterModel]
    split_ifs <;> norm_num
  vol := by
    intro x' x hn hx
    cases hn
    exact nearVol_self le_rfl _
  act := by
    intro x' x hn hx c y
    cases hn
    apply upto_self le_rfl
    change 0 ≤ 1 * (N + 1 : ℝ)⁻¹
    positivity
  dur_land := by
    intro c x y
    change NearDur 0 0 0 0
    exact ⟨upto_zero_zero _, by norm_num⟩
  dur_start := by
    intro x' x hn c y
    cases hn
    change NearDur 0 0 0 0
    exact ⟨upto_zero_zero _, by norm_num⟩

theorem counterModel_keeps (N : ℕ) : (counterModel N).Keeps (counterGrid N) := by
  intro x z
  rfl

theorem counterReach (N : ℕ) (o : Option Empty) (x : Bool) (y : Fin (N + 1)) :
    (counterModel N).reach () o x y = if y = 0 then 1 else 0 := by
  simp [WideModel.reach, counterModel]

theorem counterCellChance (N : ℕ) (o : Option Empty) (x : Bool) :
    (counterModel N).cellChance (counterGrid N) () o x 0 = 1 := by
  classical
  have hcell : counterGrid N ⁻¹' {0} = (univ : Set (Fin (N + 1))) := by
    ext z
    simp [counterGrid]
  simp only [WideModel.cellChance, hcell, Measure.restrict_univ]
  simp [counterModel, integral_count]

theorem counterCellVol (N : ℕ) (x : Bool) (z : Fin (N + 1)) :
    ((counterModel N).vol x).real (counterGrid N ⁻¹' {counterGrid N z}) = N + 1 := by
  classical
  have hcell : counterGrid N ⁻¹' {counterGrid N z} = (univ : Set (Fin (N + 1))) := by
    ext w
    simp [counterGrid]
  rw [hcell]
  change (Measure.count : Measure (Fin (N + 1))).real univ = (N + 1 : ℝ)
  simpa using (Measure.count_real_univ (α := Fin (N + 1)))

theorem counterCountDens (N : ℕ) (x : Bool) (y : Fin (N + 1)) :
    (counterModel N).countDens counterPar () x y = if y = 0 then 1 else 0 := by
  classical
  have e : (counterModel N).countDens counterPar () x y =
      (1 / counterPar.p₀) ^ (1 - counterPar.ζ) *
        (counterModel N).reach () none x y ^ counterPar.ζ := by
    rw [WideModel.countDens, Fintype.sum_option, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rfl
  rw [e, counterReach]
  by_cases hy : y = 0 <;> norm_num [counterPar, hy]

theorem counterGridDens (N : ℕ) (x : Bool) (z : Fin (N + 1)) :
    (counterModel N).gridDens counterPar (counterGrid N) () x z =
      ((N + 1 : ℝ)⁻¹) ^ (1 / 2 : ℝ) := by
  classical
  have e : (counterModel N).gridDens counterPar (counterGrid N) () x z =
      (1 / counterPar.p₀) ^ (1 - counterPar.ζ) *
        ((counterModel N).cellChance (counterGrid N) () none x (counterGrid N z) /
          ((counterModel N).vol x).real (counterGrid N ⁻¹' {counterGrid N z})) ^ counterPar.ζ := by
    rw [WideModel.gridDens, Fintype.sum_option, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rfl
  rw [e]
  have hgrid : counterGrid N z = 0 := by simp [counterGrid]
  rw [counterCellVol, hgrid, counterCellChance]
  norm_num [counterPar]

open MeasureTheory Filter Set Rough SafeAgents.WideGrid in
theorem counterWideV_false (N : ℕ) :
    (counterModel N).wideV counterPar counterBar () false = 2 := by
  have hOk := counterModel_ok N
  have hζ : 0 < counterPar.ζ := by norm_num [counterPar]
  rw [WideModel.wideV_move hOk.fits hζ counterBar () (by simp [counterModel])]
  have hw : ∀ y : Fin (N + 1),
      (counterModel N).wideV counterPar counterBar () ((counterModel N).next false y) = 1 := by
    intro y
    have hx : (counterModel N).next false y ∈ (counterModel N).terminal := by
      change true ∈ ({true} : Set Bool)
      simp
    rw [WideModel.wideV_end hOk.fits hζ counterBar () hx]
    rfl
  have e : ∀ y : Fin (N + 1),
      (counterModel N).countDens counterPar () false y *
        (counterModel N).wideV counterPar counterBar () ((counterModel N).next false y) =
      (if y = 0 then (1 : ℝ) else 0) := by
    intro y
    rw [counterCountDens N false y, hw y, mul_one]
  simp only [e]
  change 1 + ∫ y : Fin (N + 1), (if y = 0 then (1 : ℝ) else 0) ∂(Measure.count) = 2
  rw [integral_count]
  simp
  norm_num

open MeasureTheory Filter Set Rough SafeAgents.WideGrid in
theorem counterGridV_false (N : ℕ) :
    (counterModel N).gridV counterPar (counterGrid N) counterBar () false =
      1 + Real.sqrt (N + 1) := by
  have hOk := counterModel_ok N
  have hζ : 0 < counterPar.ζ := by norm_num [counterPar]
  have hp : 0 < counterPar.p₀ := by norm_num [counterPar]
  rw [WideModel.gridV_move (r := counterGrid N) hOk.fits hζ hp (counterModel_keeps N) counterBar ()
    (by simp [counterModel])]
  have e : ∀ z : Fin (N + 1),
      (counterModel N).gridDens counterPar (counterGrid N) () false z *
        (counterModel N).gridV counterPar (counterGrid N) counterBar ()
          ((counterModel N).next false (counterGrid N z)) =
      ((N + 1 : ℝ)⁻¹) ^ (1 / 2 : ℝ) := by
    intro z
    rw [counterGridDens N false z]
    have hx : (counterModel N).next false (counterGrid N z) ∈ (counterModel N).terminal := by
      change true ∈ ({true} : Set Bool)
      simp
    rw [WideModel.gridV_end (counterModel N) counterPar (counterGrid N) counterBar () hx]
    simp [counterBar]
  simp only [e]
  change 1 + ∫ z : Fin (N + 1), ((N + 1 : ℝ)⁻¹) ^ (1 / 2 : ℝ) ∂(Measure.count) =
    1 + Real.sqrt (N + 1)
  rw [integral_count]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have hc : ((N + 1 : ℝ)⁻¹) ^ (1 / 2 : ℝ) = (Real.sqrt (N + 1))⁻¹ := by
    rw [Real.inv_rpow (le_of_lt hpos), Real.sqrt_eq_rpow]
  rw [hc, Nat.cast_add, Nat.cast_one]
  have hs : Real.sqrt (N + 1) ≠ 0 := by positivity
  field_simp
  rw [mul_add, mul_one, Real.mul_self_sqrt (le_of_lt hpos)]

open MeasureTheory Filter Set Rough SafeAgents.WideGrid in
/-- Without zero-uniformity the relative bound fails: for every number of bits `T` there is
a finite one-move model whose grid count exceeds `2 ^ T` times the continuum count. -/
theorem counter_gap (T : ℝ) : ∃ N : ℕ,
    2 ^ T * (counterModel N).wideV counterPar counterBar () false <
      (counterModel N).gridV counterPar (counterGrid N) counterBar () false := by
  obtain ⟨m, hm⟩ := exists_nat_gt (((2 : ℝ) ^ (T + 1)) ^ 2)
  refine ⟨m, ?_⟩
  rw [counterWideV_false, counterGridV_false]
  have hB : (0 : ℝ) ≤ 2 ^ (T + 1) := by positivity
  have hlt : 2 ^ (T + 1) < Real.sqrt (m + 1) := by
    rw [Real.lt_sqrt hB]
    push_cast
    linarith
  have hp : (2 : ℝ) ^ T * 2 = 2 ^ (T + 1) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
  linarith

end SafeAgents.WideModel.NoZero
