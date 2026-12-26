import Trial.Steer.StrategicJointEx

/-!
# Trial: noise in another robot, and the range of Proposition 8(c) (plan task 4.5, part (A))

The third example after Proposition 8 of the steerability note, and what the examples show
together (`Trial/Steer/StrategicJoint.lean`, `Trial/Steer/StrategicJointEx.lean`).

* **Noise in another robot** (`noiseFleet`), a product fleet of a deterministic and an open-loop
  uniform robot with `k` behaviours each: `S⁺_1 = log₂ k` and `S⁺_R = (2 − ζ′₊) log₂ k`
  (`noiseFleet_values`).
* **The range of Proposition 8(c)**: `S⁺_r ≥ 0` holds in all settings iff `ζ′₊ ≤ 1`
  (`prop8c_nonneg_iff`), and so does `S⁺_R ≥ S⁺_r` (`prop8c_iff`).
* **No determination** (`attSteer_not_determine_joint`): the robots' values do not determine
  `S⁺_R`.  The converse is `prop7b_transfer_values` (`Trial/Steer/StrategicFreeRobot.lean`).
-/

namespace SafeAgents

namespace Steerability

open StratSetting

variable {K : Type}

variable {Str Ω : Type}

/-! ### Noise in another robot -/

/-- a deterministic robot with `m + 1` behaviours that the overseer selects.

* `K`: the scalars
* `[One K]`: the weight 1 of the sure outcomes
* `m`: the number of behaviours is `m + 1`

The result is a setting with one robot; in contrast to `freeRobot`, its cells cover the outcomes. -/
def detRobot (K : Type) [One K] (m : ℕ) : StratSetting K (Fin (m + 1)) (Fin (m + 1)) where
  strats := List.finRange (m + 1)
  law σ := FinDist.pure σ
  robots := [singleCells m]

/-- an open-loop robot that is uniform over `m + 1` behaviours.

* `K`: the scalars
* `[Field K]`: the arithmetic of the weights
* `m`: the number of behaviours is `m + 1`

The result is a setting with one robot and one strategy. -/
def uniformRobot (K : Type) [Field K] (m : ℕ) : StratSetting K (Fin (m + 1)) (Fin (m + 1)) where
  strats := [0]
  law _ := FinDist.ofFn (List.finRange (m + 1)) fun _ => 1 / ((m : K) + 1)
  robots := [singleCells m]

section NoiseField

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the deterministic robot satisfies the laws of a setting, and it brings about each of its
behaviours for sure.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `m`: the number of behaviours is `m + 1`

The result is `(detRobot K m).WF` and `p({j}) = 1` for every behaviour `j`. -/
theorem detRobot_spec (m : ℕ) :
    (detRobot K m).WF ∧ ∀ j : Fin (m + 1), ((detRobot K m).attCap fun b => j == b) = 1 := by
  refine ⟨⟨?_, fun _ _ => FinDist.isProb_pure _, fun cells hc ω => ?_⟩, fun j => ?_⟩
  · exact List.ne_nil_of_mem (List.mem_finRange (0 : Fin (m + 1)))
  · rw [List.mem_singleton.1 hc]
    exact countP_singleCells m ω
  · exact cap_eq_one_of_pure _ _ (fun _ _ => rfl) _ j (List.mem_finRange j) (by simp)

/-- the uniform robot satisfies the laws of a setting, and each of its behaviours has capability
`1/(m + 1)`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `m`: the number of behaviours is `m + 1`

The result is `(uniformRobot K m).WF` and `p({j}) = 1/(m + 1)` for every behaviour `j`. -/
theorem uniformRobot_spec (m : ℕ) :
    (uniformRobot K m).WF ∧
      ∀ j : Fin (m + 1), ((uniformRobot K m).attCap fun b => j == b) = 1 / ((m : K) + 1) := by
  have hm : (0 : K) < (m : K) + 1 := by positivity
  refine ⟨⟨by simp [uniformRobot], fun σ _ => ⟨fun p hp => ?_, ?_⟩, fun cells hc ω => ?_⟩,
    fun j => ?_⟩
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hp
    exact (one_div_pos.2 hm).le
  · simp only [uniformRobot, FinDist.ofFn, FinDist.mass, List.map_map]
    rw [← Fin.sum_univ_def]
    simp only [Function.comp_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact mul_one_div_cancel hm.ne'
  · rw [List.mem_singleton.1 hc]
    exact countP_singleCells m ω
  · show ((uniformRobot K m).prob 0 fun b => j == b) = _
    rw [prob, mass_filter_ind]
    simp only [uniformRobot, FinDist.ofFn, FinDist.expect, List.map_map]
    rw [← Fin.sum_univ_def]
    simp

end NoiseField

/-- **Noise in another robot** (the third example after Prop. 8): the product fleet of a
deterministic robot and an open-loop robot that is uniform over the same number `m + 1` of
behaviours.

* `m`: the number of behaviours of each robot is `m + 1`

The result is a setting over ℝ with two robots. -/
noncomputable def noiseFleet (m : ℕ) : StratSetting ℝ (List (Fin (m + 1))) (List (Fin (m + 1))) :=
  StratSetting.prod [detRobot ℝ m, uniformRobot ℝ m]

/-- the values of the two components of the noise example.

* `ζp`: the parameter `ζ′₊`
* `m`: the number of behaviours of each robot is `k = m + 1`

The result is `S⁺ = log₂ k` for the deterministic and `S⁺ = (1 − ζ′₊) log₂ k` for the uniform
robot. -/
theorem noise_components (ζp : ℝ) (m : ℕ) :
    attSteer ζp (detRobot ℝ m) 0 = Real.logb 2 (m + 1) ∧
      attSteer ζp (uniformRobot ℝ m) 0 = (1 - ζp) * Real.logb 2 (m + 1) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  constructor
  · show Real.logb 2 (((singleCells m).map (detRobot ℝ m).attCap).map fun x => x ^ ζp).sum = _
    rw [List.map_map, sum_singleCells]
    simp only [Function.comp_apply, (detRobot_spec m).2, Real.one_rpow]
    simp
  · show Real.logb 2 (((singleCells m).map (uniformRobot ℝ m).attCap).map fun x => x ^ ζp).sum = _
    rw [List.map_map, sum_singleCells]
    simp only [Function.comp_apply, (uniformRobot_spec m).2, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [Real.logb_mul hm.ne' (Real.rpow_pos_of_pos (one_div_pos.2 hm) _).ne',
      Real.logb_rpow_eq_mul_logb_of_pos (one_div_pos.2 hm), one_div, Real.logb_inv]
    ring

/-- the two components of the noise example satisfy the laws of a setting and have one robot.

* `s`: an element of `Steerability.StratSetting ℝ (Fin (m + 1)) (Fin (m + 1))`
* `m`: the number of behaviours of each robot is `m + 1`

The result is that proposition for each of them. -/
theorem noise_components_wf (m : ℕ) :
    ∀ s ∈ [detRobot ℝ m, uniformRobot ℝ m], s.WF ∧ s.robots.length = 1 := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact ⟨(detRobot_spec m).1, rfl⟩
  · exact ⟨(uniformRobot_spec m).1, rfl⟩

/-- **the attainment steerability of a robot of a product fleet** is that of its component.

* `Str`, `Ω`: the strategies and the outcomes of the components
* `ζp`: the parameter `ζ′₊`
* `ss`: the component settings, each read through its first robot
* `hss`: the hypothesis that every component satisfies the laws of a setting at the outcomes that
  occur
* `i`, `s`: a position and the component there
* `hi`: the hypothesis that `s` is the component at position `i`

The result is `attSteer ζ′₊ (prod ss) i = attSteer ζ′₊ s 0`. -/
theorem attSteer_prod (ζp : ℝ) (ss : List (StratSetting ℝ Str Ω)) (hss : ∀ s ∈ ss, s.WFSupp)
    (i : ℕ) (s : StratSetting ℝ Str Ω) (hi : ss[i]? = some s) :
    attSteer ζp (StratSetting.prod ss) i = attSteer ζp s 0 := by
  have h := congrArg (fun l => l[i]?) (attCaps_prod ss (fun s hs => (hss s hs).strats_ne)
    fun s hs σ hσ => ((hss s hs).law_prob σ hσ).2)
  simp only [List.getElem?_map, hi, Option.map_some, Option.map_eq_some_iff] at h
  obtain ⟨cells, hc, h1⟩ := h
  rw [attSteer, attSteer, List.getD_eq_getElem?_getD, hc, Option.getD_some, h1, getD_zero_eq_headD]

/-- **The values of the noise example**, for `k = m + 1`: `S⁺_1 = log₂ k` and
`S⁺_R = (2 − ζ′₊) log₂ k`.

* `ζp`: the parameter `ζ′₊`
* `hζ`: the hypothesis `0 < ζ′₊`
* `m`: the number of behaviours of each robot is `m + 1`

The result is that the fleet satisfies the laws of a setting at the outcomes that occur, and these
two values. -/
theorem noiseFleet_values (ζp : ℝ) (hζ : 0 < ζp) (m : ℕ) :
    (noiseFleet m).WFSupp ∧ attSteer ζp (noiseFleet m) 0 = Real.logb 2 (m + 1) ∧
      jointAttSteer ζp (noiseFleet m) = (2 - ζp) * Real.logb 2 (m + 1) := by
  have hss := noise_components_wf m
  obtain ⟨h1, h2⟩ := noise_components ζp m
  refine ⟨wfSupp_prod _ fun s hs => ⟨(hss s hs).1.supp, (hss s hs).2⟩, ?_, ?_⟩
  · rw [← h1]
    exact attSteer_prod ζp _ (fun s hs => (hss s hs).1.supp) 0 _ rfl
  · rw [noiseFleet, prop8a_prod ζp hζ _ hss]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1, h2]
    ring

/-! ### How far Proposition 8(c) reaches -/

/-- **`S⁺_r ≥ 0` holds in all settings iff `ζ′₊ ≤ 1`.**  For `ζ′₊ > 1` the shared coin has
`S⁺_1 < 0`: an unpredictable robot that the overseer does not influence has negative steerability.

* `ζp`: the parameter `ζ′₊`
* `h0`: the hypothesis `0 < ζ′₊`

The result is that equivalence, over all settings that satisfy their laws at the outcomes that
occur; the counterexample satisfies `WF`. -/
theorem prop8c_nonneg_iff (ζp : ℝ) (h0 : 0 < ζp) :
    (∀ (Str Ω : Type) (s : StratSetting ℝ Str Ω), s.WFSupp → ∀ i < s.robots.length,
      0 ≤ attSteer ζp s i) ↔ ζp ≤ 1 := by
  refine ⟨fun h => ?_, fun h Str Ω s hs i hi => (prop8c ζp h0 h s hs i hi).1⟩
  have h1 := h _ _ (sharedCoin ℝ) sharedCoin_wf.supp 0 (by simp [sharedCoin])
  rw [(sharedCoin_values ζp).1] at h1
  linarith

/-- **`S⁺_R ≥ S⁺_r` holds in all settings iff `ζ′₊ ≤ 1`.**  For `ζ′₊ > 1` the noise of another
robot lowers `S⁺_R` below `S⁺_1`.

* `ζp`: the parameter `ζ′₊`
* `h0`: the hypothesis `0 < ζ′₊`

The result is that equivalence, over all settings that satisfy their laws at the outcomes that
occur; the counterexample is a product fleet. -/
theorem prop8c_iff (ζp : ℝ) (h0 : 0 < ζp) :
    (∀ (Str Ω : Type) (s : StratSetting ℝ Str Ω), s.WFSupp → ∀ i < s.robots.length,
      attSteer ζp s i ≤ jointAttSteer ζp s) ↔ ζp ≤ 1 := by
  refine ⟨fun h => ?_, fun h Str Ω s hs i hi => (prop8c ζp h0 h s hs i hi).2⟩
  obtain ⟨h1, h2, h3⟩ := noiseFleet_values ζp h0 1
  have h4 := h _ _ (noiseFleet 1) h1 0 (by simp [noiseFleet, StratSetting.prod])
  have h5 : Real.logb 2 (((1 : ℕ) : ℝ) + 1) = 1 := by
    rw [Nat.cast_one, one_add_one_eq_two, Real.logb_self_eq_one one_lt_two]
  rw [h2, h3, h5] at h4
  linarith

/-- **The robots' attainment steerabilities do not determine that of the fleet** (the text after
the examples): the bottleneck and the product fleet of two deterministic robots with two behaviours
have the same values `S⁺_1 = S⁺_2 = 1`, hence the same F⁺, and different `S⁺_R`.

* `ζp`: the parameter `ζ′₊`
* `hζ`: the hypothesis `0 < ζ′₊`

The result is these four values and the strict inequality between the two `S⁺_R`.  That `S⁺_R` does
not determine the robots' values is `prop7b_transfer_values`. -/
theorem attSteer_not_determine_joint (ζp : ℝ) (hζ : 0 < ζp) :
    (∀ i < 2, attSteer ζp (bottleneck ℝ 1) i = 1 ∧
      attSteer ζp (StratSetting.prod [detRobot ℝ 1, detRobot ℝ 1]) i = 1) ∧
      jointAttSteer ζp (bottleneck ℝ 1)
        < jointAttSteer ζp (StratSetting.prod [detRobot ℝ 1, detRobot ℝ 1]) := by
  have h5 : Real.logb 2 (((1 : ℕ) : ℝ) + 1) = 1 := by
    rw [Nat.cast_one, one_add_one_eq_two, Real.logb_self_eq_one one_lt_two]
  obtain ⟨h1, h2, -⟩ := bottleneck_values ζp hζ.ne' 1
  have h3 := (noise_components ζp 1).1
  rw [h5] at h1 h2 h3
  have hss : ∀ s ∈ [detRobot ℝ 1, detRobot ℝ 1], s.WF ∧ s.robots.length = 1 := by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hs
    subst hs
    exact ⟨(detRobot_spec 1).1, rfl⟩
  have h4 : ∀ i < 2, attSteer ζp (StratSetting.prod [detRobot ℝ 1, detRobot ℝ 1]) i = 1 := by
    intro i hi
    rw [← h3]
    refine attSteer_prod ζp _ (fun s hs => (hss s hs).1.supp) i _ ?_
    interval_cases i <;> rfl
  refine ⟨fun i hi => ⟨?_, h4 i hi⟩, ?_⟩
  · interval_cases i
    · exact h1
    · exact h2
  · have h6 := (bottleneck_lt_iff ζp hζ.ne' 1).2 le_rfl
    rw [h1, h2] at h6
    rw [prop8a_prod ζp hζ _ hss]
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h3, add_zero] using h6

end Steerability

end SafeAgents
