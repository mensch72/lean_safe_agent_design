import Trial.Power.WideOwnError

namespace SafeAgents.SharpCell

open MeasureTheory Filter Set Rough SafeAgents.WideGrid

/-- A finite discrete metric, used only to meet the compact-metric hypotheses. -/
local instance sharpFinPseudoMetric (N : ℕ) : PseudoMetricSpace (Fin N) :=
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

/-- The large density at the distinguished landing. -/
noncomputable def high (N : ℕ) : ℝ := (N + 1 : ℝ) / (N + 2 : ℝ)

/-- The small density at each of the other landings. -/
noncomputable def low (N : ℕ) : ℝ := 1 / ((N + 1 : ℝ) * (N + 2 : ℝ))

/-- A positive density of total mass one, with ratio `(N + 1)^2` inside one cell. -/
noncomputable def density (N : ℕ) (y : Fin (N + 2)) : ℝ := if y = 0 then high N else low N

/-- The one-cell grid. -/
def grid (N : ℕ) : SimpleFunc (Fin (N + 2)) (Fin (N + 2)) :=
  SimpleFunc.const _ 0

/-- A one-move positive-density model with one robot action. -/
noncomputable def model (N : ℕ) :
    WideOpen Unit Empty Unit Unit Bool (Fin (N + 2)) where
  terminal := {true}
  border := ∅
  next := fun _ _ => true
  vol := fun _ => Measure.count
  actW := fun _ a => Empty.elim a
  humans := fun _ => 1
  aimIf := fun _ _ _ _ _ y => density N y
  move := fun _ _ _ => (N + 2 : ℝ)⁻¹
  dur := fun _ _ _ => 0
  rank := fun x => if x = false then 1 else 0

/-- The parameters have `ζ = 1/2`, `β = 1`, and positive discount rate. -/
noncomputable def par : MetricPar where
  ζ := 1 / 2
  ξ := 1
  η := 1
  β := 1
  p₀ := 1
  ωH := 0
  ωr := 1

/-- The only behaviour with one robot action. -/
def behaviour (N : ℕ) : Bool → Unit → ℝ := fun _ _ => 1

/-- Terminal values are one. -/
def bar : Unit → Bool → ℝ := fun _ _ => 1

/-- Terminal long-term values are one. -/
def barL : Bool → ℝ := fun _ => 1

/-- The within-cell variation bound, `log₂ ((N + 1)^2)`. -/
noncomputable def variation (N : ℕ) : ℝ := Real.logb 2 ((N + 1 : ℝ) ^ 2)

/-- The densities add up to one. -/
theorem density_sum (N : ℕ) : ∑ y : Fin (N + 2), density N y = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [density, Fin.succ_ne_zero, if_false, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  simp only [ite_true]
  dsimp [high, low]
  push_cast
  field_simp
  ring

/-- The finite one-move model is sound. -/
theorem model_ok (N : ℕ) : (model N).Ok where
  lands :=
    { steady := WideGrid.Steady.const Measure.count
      next_meas := fun _ => measurable_const
      next_cont := fun _ => Eventually.of_forall fun _ => continuousAt_const
      next_null := fun _ => Eventually.of_forall fun _ => by simp [model] }
  end_border := by
    have h : frontier ({true} : Set Bool) = ∅ := (isClopen_discrete _).frontier_eq
    change frontier ({true} : Set Bool) ⊆ (∅ : Set Bool)
    rw [h]
  end_meas := MeasurableSet.of_discrete
  actW_pos := fun _ a => Empty.elim a
  humans_pos := by intro h; norm_num [model]
  aim_nonneg := by
    intro h o j b x y
    dsimp [model, density, high, low]
    split_ifs <;> positivity
  aim_cont := by
    intro h o b
    exact continuous_of_discreteTopology
  aim_le := by
    intro h o j b x hx
    change (∫ y : Fin (N + 2), density N y ∂(Measure.count)) ≤ 1
    rw [integral_count, density_sum]
  aim_rank := by
    intro h o j b x hx y hy
    cases x <;> simp_all [model]
  move_nonneg := by
    intro b x y
    dsimp [model]
    positivity
  move_cont := by
    intro b
    exact continuous_of_discreteTopology
  move_prob := by
    intro b x hx
    have hxfalse : x = false := by cases x <;> simp_all [model]
    subst x
    simp [model, integral_count, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity : (N + 2 : ℝ) ≠ 0)
  move_rank := by
    intro b x hx y hy
    cases x <;> simp_all [model]
  dur_nonneg := by intro b x y; rfl
  dur_cont := by intro b; exact continuous_of_discreteTopology
  rank_lt := ⟨2, by intro x; cases x <;> simp [model]⟩

/-- The one-action behaviour is a behaviour. -/
theorem behaviour_ok (N : ℕ) : WideOpen.IsBehaviour (behaviour N) where
  nonneg := by intro x b; norm_num [behaviour]
  sum_one := by intro x; simp [behaviour]

/-- The one-action behaviour follows its own rule on the continuum. -/
theorem follows (N : ℕ) : (model N).Follows par bar barL (behaviour N) := by
  refine ⟨behaviour_ok N, ?_⟩
  intro x hx b
  cases b
  simp [behaviour, WideModel.widePi, softRule]
  exact (div_self (Real.rpow_pos_of_pos two_pos _).ne').symm

/-- The one-action behaviour follows its own rule on the grid. -/
theorem followsOn (N : ℕ) : (model N).FollowsOn par (grid N) bar barL (behaviour N) := by
  refine ⟨behaviour_ok N, ?_⟩
  intro x hx b
  cases b
  simp [behaviour, Hierarchy.metricPi, Hierarchy.menuAt, Hierarchy.single,
    WideModel.onGrid, softRule]
  exact (div_self (Real.rpow_pos_of_pos two_pos _).ne').symm


/-- The exponential of the variation bound is the density ratio. -/
theorem two_pow_variation (N : ℕ) : (2 : ℝ) ^ variation N = (N + 1 : ℝ) ^ 2 := by
  rw [variation, Real.rpow_logb two_pos (by norm_num) (by positivity)]

/-- One is at most the squared density ratio. -/
theorem one_le_ratio (N : ℕ) : 1 ≤ (N + 1 : ℝ) ^ 2 := by
  have h : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith [sq_nonneg (N : ℝ)]

/-- The large and small densities have exactly the advertised ratio. -/
theorem high_eq_ratio_mul_low (N : ℕ) : high N = (N + 1 : ℝ) ^ 2 * low N := by
  dsimp [high, low]
  field_simp

/-- The small density is at most the large one. -/
theorem low_le_high (N : ℕ) : low N ≤ high N := by
  rw [high_eq_ratio_mul_low]
  have h1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have hlow : 0 ≤ low N := by
    unfold low
    positivity
  have h := mul_le_mul_of_nonneg_right (one_le_ratio N) hlow
  simpa using h

/-- Every density lies between the small and large values. -/
theorem density_bounds (N : ℕ) (y : Fin (N + 2)) :
    low N ≤ density N y ∧ density N y ≤ high N := by
  unfold density
  split_ifs
  · exact ⟨low_le_high N, le_rfl⟩
  · exact ⟨le_rfl, low_le_high N⟩

/-- All variation conditions hold: within the cell by `variation`, and between equal near states
by zero bits. -/
theorem model_varies (N : ℕ) :
    (model N).Varies (grid N) (fun x' x => x' = x) par.ωr (variation N) 0 0 0 0 where
  land_nonneg := by
    rw [variation]
    exact Real.logb_nonneg one_lt_two (by nlinarith [one_le_ratio N])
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
  land := by
    intro h o j c x z z' hz
    change density N z ≤ (2 : ℝ) ^ variation N * density N z'
    rw [two_pow_variation]
    calc density N z ≤ high N := (density_bounds N z).2
      _ = (N + 1 : ℝ) ^ 2 * low N := high_eq_ratio_mul_low N
      _ ≤ (N + 1 : ℝ) ^ 2 * density N z' :=
        mul_le_mul_of_nonneg_left (density_bounds N z').1 (by positivity)
  start := by
    intro x' x hn hx h o j c y
    rw [hn]
    exact upto_self le_rfl ((model_ok N).aim_nonneg h o j c x y)
  vol := by
    intro x' x hn hx
    cases hn
    exact nearVol_self le_rfl _
  act := by
    intro x' x hn hx c y
    rw [hn]
    exact upto_self le_rfl ((model_ok N).move_nonneg c x y)
  dur_land := by
    intro c x y
    change NearDur par.ωr 0 0 0
    exact ⟨upto_zero_zero _, by norm_num [par]⟩
  dur_start := by
    intro x' x hn c y
    cases hn
    change NearDur par.ωr 0 0 0
    exact ⟨upto_zero_zero _, by norm_num [par]⟩

/-- The grid keeps the rank. -/
theorem model_keeps (N : ℕ) : (model N).Keeps (grid N) :=
  (model_varies N).keeps

end SafeAgents.SharpCell
