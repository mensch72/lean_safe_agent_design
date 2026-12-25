import Trial.Steer.StrategicJointEx
import Trial.Steer.StrategicJointPrevMono
import Trial.Steer.StrategicJointPrevSim

/-!
# Trial: the prevention values of the bottleneck and the shared coin (plan task 4.5, part (A))

The text after Proposition 9 of the steerability note, on the settings of
`Trial/Steer/StrategicJointEx.lean`.

* **Command bottleneck** with `k ≥ 2` behaviours: every cell of either robot is prevented for sure
  (`bottleneck_prevCap_eq_one`), so `S_1 = S_2 = S^∪_R = S_R = 0` (`bottleneck_prev_values`).  To
  keep both robots out of their default behaviours at once has `q^∧ = 0` (`bottleneck_sim_zero`),
  which the note writes as `S^∧_R = −∞`.
* **Shared coin**: the capabilities of the robots' own goals and of the simultaneous goals are 1/2,
  those of the joint-cell goals are 1 (`sharedCoin_prevCaps`).  So the note's sentence that all
  capabilities equal 1/2 (`SharedCoinAllHalf`) holds for `S_1`, `S_2` and `S^∧_R`, not for `S_R`,
  which is 0 (`not_SharedCoinAllHalf`, `sharedCoin_prev_values`).
* For `ζ′ → 0`, `S_1`, `S_2` and `S^∧_R` tend to −1 (`sharedCoin_prev_limits`).  So the bound
  `S^∧_R ≤ ∑_r S_r` of Prop. 9(c) needs the independence.  It fails here for every `ζ′ > 0`
  (`sharedCoin_sim_not_le`).
-/

namespace SafeAgents

namespace Steerability

open StratSetting Filter Topology

variable {K : Type}

/-! ### Equal capabilities -/

/-- the functional is 0 on goals that can be reached for sure.

* `ζ'`: the parameter of the functional
* `caps`: the capabilities
* `h`: the hypothesis that all are 1

The result is `steer ζ′ caps = 0`. -/
theorem steer_eq_zero_of_one (ζ' : ℝ) (caps : List ℝ) (h : ∀ x ∈ caps, x = 1) :
    steer ζ' caps = 0 := by
  have h1 : (caps.map fun x => x ^ (-1 / ζ') - 1) = caps.map fun _ => 0 :=
    List.map_congr_left fun x hx => by rw [h x hx, Real.one_rpow, sub_self]
  rw [steer, h1]
  simp

/-- the functional on `n` equal capabilities.

* `ζ'`: the parameter of the functional
* `n`: the number of goals
* `x`: the common capability

The result is `steer ζ′ (x, …, x) = −ζ′ log₂(1 + n (x^(−1/ζ′) − 1))`. -/
theorem steer_replicate (ζ' : ℝ) (n : ℕ) (x : ℝ) :
    steer ζ' (List.replicate n x) = -ζ' * Real.logb 2 (1 + n * (x ^ (-1 / ζ') - 1)) := by
  rw [steer, List.map_replicate, List.sum_replicate, nsmul_eq_mul]

/-! ### The command bottleneck -/

section BottleneckField

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- in the bottleneck with at least two behaviours every cell of either robot can be prevented for
sure: the overseer addresses the robot and chooses another behaviour.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `m`: the number of behaviours of each robot is `m + 1`
* `hm`: the hypothesis `1 ≤ m`, that is `k ≥ 2`
* `cells`: a robot
* `hc`: the hypothesis that it is one of the two
* `c`: a cell
* `hcc`: the hypothesis that it is a cell of this robot

The result is `q(c) = 1`. -/
theorem bottleneck_prevCap_eq_one (m : ℕ) (hm : 1 ≤ m)
    (cells : List (Fin (m + 1) × Fin (m + 1) → Bool)) (hc : cells ∈ (bottleneck K m).robots)
    (c : Fin (m + 1) × Fin (m + 1) → Bool) (hcc : c ∈ cells) :
    (bottleneck K m).prevCap c = 1 := by
  have : Nontrivial (Fin (m + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  simp only [bottleneck, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hcc
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
    obtain ⟨i, hi⟩ := exists_ne j
    exact cap_eq_one_of_pure _ _ (fun _ _ => rfl) _ (false, i) (mem_bottleneck_strats m _)
      (by simp [hi.symm])
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hcc
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
    obtain ⟨i, hi⟩ := exists_ne j
    exact cap_eq_one_of_pure _ _ (fun _ _ => rfl) _ (true, i) (mem_bottleneck_strats m _)
      (by simp [hi.symm])

omit [IsStrictOrderedRing K] in
/-- **in the bottleneck both robots cannot be kept out of their default behaviours at once.**

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the scalars
* `m`: the number of behaviours of each robot is `m + 1`

The result is that `b_1 ≠ 0 ∧ b_2 ≠ 0` is one of the simultaneous goals and has capability 0. -/
theorem bottleneck_sim_zero (m : ℕ) :
    (fun ω : Fin (m + 1) × Fin (m + 1) => !(0 == ω.1) && !(0 == ω.2))
        ∈ simGoals (bottleneck K m) ∧
      ((bottleneck K m).cap fun ω => !(0 == ω.1) && !(0 == ω.2)) = 0 := by
  constructor
  · refine List.mem_map.2 ⟨[(fun b => (0 : Fin (m + 1)) == b) ∘ Prod.fst,
      (fun b => (0 : Fin (m + 1)) == b) ∘ Prod.snd], List.mem_sections.2 ?_, ?_⟩
    · have h : (fun b => (0 : Fin (m + 1)) == b) ∈ singleCells m :=
        List.mem_map.2 ⟨0, List.mem_finRange 0, rfl⟩
      exact .cons (List.mem_map.2 ⟨_, h, rfl⟩) (.cons (List.mem_map.2 ⟨_, h, rfl⟩) .nil)
    · funext ω
      simp
  · refine cap_eq_zero_of_pure _ _ (fun _ _ => rfl) _ fun σ _ hσ => ?_
    obtain ⟨r, j⟩ := σ
    cases r <;> simp at hσ

end BottleneckField

/-- **The prevention values of the command bottleneck**, for `k ≥ 2`:
`S_1 = S_2 = S^∪_R = S_R = 0`.

* `ζ'`: the parameter of the functional
* `m`: the number of behaviours of each robot is `m + 1`
* `hm`: the hypothesis `1 ≤ m`, that is `k ≥ 2`

The result is these four values. -/
theorem bottleneck_prev_values (ζ' : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    steerR ζ' (bottleneck ℝ m) 0 = 0 ∧ steerR ζ' (bottleneck ℝ m) 1 = 0 ∧
      unionSteer ζ' (bottleneck ℝ m) = 0 ∧ jointSteer ζ' (bottleneck ℝ m) = 0 := by
  have key : ∀ cells ∈ (bottleneck ℝ m).robots, ∀ c ∈ cells, (bottleneck ℝ m).prevCap c = 1 :=
    fun cells hc c hcc => bottleneck_prevCap_eq_one m hm cells hc c hcc
  have h : ∀ i < 2, steerR ζ' (bottleneck ℝ m) i = 0 := fun i hi =>
    steer_eq_zero_of_one _ _ fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      exact key _ (getD_mem_of_lt_length _ _ i hi) c hc
  refine ⟨h 0 (by norm_num), h 1 (by norm_num), ?_, ?_⟩
  · refine steer_eq_zero_of_one _ _ fun x hx => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    obtain ⟨cells, h1, h2⟩ := List.mem_flatten.1 hc
    exact key cells h1 c h2
  · refine steer_eq_zero_of_one _ _ fun x hx => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    obtain ⟨cs, hcs, rfl⟩ := List.mem_map.1 hg
    obtain ⟨c, hc, hci⟩ := exists_mem_of_mem_sections _ cs hcs 0
      (show 0 < (bottleneck ℝ m).robots.length by simp [bottleneck])
    refine le_antisymm (cap_mem_unit _ (bottleneck_wf m).supp _).2 ?_
    rw [← key _ (getD_mem_of_lt_length _ _ 0 (by simp [bottleneck])) c hci]
    exact prop9b_cap _ (bottleneck_wf m).supp cs c hc

/-! ### The shared coin -/

/-- **the prevention capabilities of the shared coin** are 1/2 for the robots' own goals and for the
simultaneous goals, and 1 for the joint-cell goals: each pair of outputs is excluded by one of the
two commands.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars

The result is the four lists of capabilities. -/
theorem sharedCoin_prevCaps [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (((sharedCoin K).robots.getD 0 []).map (sharedCoin K).prevCap) = List.replicate 2 (1 / 2) ∧
      (((sharedCoin K).robots.getD 1 []).map (sharedCoin K).prevCap)
        = List.replicate 2 (1 / 2) ∧
      ((simGoals (sharedCoin K)).map (sharedCoin K).cap) = List.replicate 4 (1 / 2) ∧
      ((jointCells (sharedCoin K)).map (sharedCoin K).prevCap) = List.replicate 4 1 := by
  have h : (2 : K)⁻¹ + 2⁻¹ = 1 := by norm_num
  have h1 : (2 : K)⁻¹ ≤ 1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [sharedCoin, cellsOf, jointCells, simGoals, conjCells, List.sections, prevCap, cap, prob,
      maxD, FinDist.filter, FinDist.mass, List.replicate, h, h1]

/-- **the note's sentence on the shared coin, read literally** (the text after Proposition 9): "all
capabilities equal 1/2", for the three goal sets of that text, those of the single robots, the
joint-cell goals and the simultaneous goals.

The definition has no arguments.  The result is this closed statement, which is false
(`not_SharedCoinAllHalf`). -/
def SharedCoinAllHalf : Prop :=
  (∀ cells ∈ (sharedCoin ℚ).robots, ∀ c ∈ cells, (sharedCoin ℚ).prevCap c = 1 / 2) ∧
    (∀ g ∈ jointCells (sharedCoin ℚ), (sharedCoin ℚ).prevCap g = 1 / 2) ∧
    ∀ g ∈ simGoals (sharedCoin ℚ), (sharedCoin ℚ).cap g = 1 / 2

/-- **not all capabilities of the shared coin equal 1/2**: every joint cell can be prevented with
certainty.

The result is the negation of `SharedCoinAllHalf`; the theorem has no arguments.  The other two
thirds of the sentence are true (`sharedCoin_prevCaps`). -/
theorem not_SharedCoinAllHalf : ¬ SharedCoinAllHalf := by
  rintro ⟨-, h, -⟩
  have h1 : (1 : ℚ) ∈ (jointCells (sharedCoin ℚ)).map (sharedCoin ℚ).prevCap := by
    rw [(sharedCoin_prevCaps (K := ℚ)).2.2.2]
    simp
  obtain ⟨g, hg, h2⟩ := List.mem_map.1 h1
  have h3 := h g hg
  rw [h2] at h3
  norm_num at h3

/-- **The prevention values of the shared coin.**

* `ζ'`: the parameter of the functional

The result is `S_1 = S_2 = −ζ′ log₂(1 + 2 u)`, `S^∧_R = −ζ′ log₂(1 + 4 u)` with
`u = (1/2)^(−1/ζ′) − 1`, and `S_R = 0`. -/
theorem sharedCoin_prev_values (ζ' : ℝ) :
    steerR ζ' (sharedCoin ℝ) 0 = -ζ' * Real.logb 2 (1 + 2 * ((1 / 2) ^ (-1 / ζ') - 1)) ∧
      steerR ζ' (sharedCoin ℝ) 1 = -ζ' * Real.logb 2 (1 + 2 * ((1 / 2) ^ (-1 / ζ') - 1)) ∧
      simSteer ζ' (sharedCoin ℝ) = -ζ' * Real.logb 2 (1 + 4 * ((1 / 2) ^ (-1 / ζ') - 1)) ∧
      jointSteer ζ' (sharedCoin ℝ) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := sharedCoin_prevCaps (K := ℝ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [steerR, h1, steer_replicate]
    norm_num
  · rw [steerR, h2, steer_replicate]
    norm_num
  · rw [simSteer, h3, steer_replicate]
    norm_num
  · rw [jointSteer, h4]
    exact steer_eq_zero_of_one _ _ fun x hx => List.eq_of_mem_replicate hx

/-- **the shared coin for `ζ′ → 0`**: `S_1`, `S_2` and `S^∧_R` tend to −1, so that the limit of
`S^∧_R` exceeds the sum of the limits of `S_1` and `S_2`.  The hypothesis of Prop. 9(c) that the
behaviours are independent is needed.

The result is the three limits; the theorem has no arguments. -/
theorem sharedCoin_prev_limits :
    Tendsto (fun ζ' => steerR ζ' (sharedCoin ℝ) 0) (𝓝[>] 0) (𝓝 (-1)) ∧
      Tendsto (fun ζ' => steerR ζ' (sharedCoin ℝ) 1) (𝓝[>] 0) (𝓝 (-1)) ∧
      Tendsto (fun ζ' => simSteer ζ' (sharedCoin ℝ)) (𝓝[>] 0) (𝓝 (-1)) := by
  obtain ⟨h1, h2, h3, -⟩ := sharedCoin_prevCaps (K := ℝ)
  have key : ∀ n : ℕ, Tendsto (fun ζ' => steer ζ' (List.replicate (n + 1) (1 / 2))) (𝓝[>] 0)
      (𝓝 (-1)) := by
    intro n
    have h : steerMin (List.replicate (n + 1) (1 / 2)) = -1 := by
      have h4 := List.eq_of_mem_replicate (minD_attained 1 (List.replicate (n + 1) (1 / 2 : ℝ))
        (by simp))
      rw [steerMin, steerMinCount, h4, one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
    rw [← h]
    refine steer_tendsto_steerMin _ (by simp) fun x hx => ?_
    rw [List.eq_of_mem_replicate hx]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp only [steerR, h1]
    exact key 1
  · simp only [steerR, h2]
    exact key 1
  · simp only [simSteer, h3]
    exact key 3

/-- **The bound of Prop. 9(c) fails for the shared coin, for every `ζ′ > 0`**:
`S_1 + S_2 < S^∧_R`.

* `ζ'`: the parameter of the functional
* `hζ`: the hypothesis `0 < ζ′`

The result is that strict inequality. -/
theorem sharedCoin_sim_not_le (ζ' : ℝ) (hζ : 0 < ζ') :
    steerR ζ' (sharedCoin ℝ) 0 + steerR ζ' (sharedCoin ℝ) 1 < simSteer ζ' (sharedCoin ℝ) := by
  obtain ⟨h1, h2, h3, -⟩ := sharedCoin_prev_values ζ'
  have hu : 0 < (1 / 2 : ℝ) ^ (-1 / ζ') - 1 := by
    have h4 : -1 / ζ' < 0 := div_neg_of_neg_of_pos (by norm_num) hζ
    linarith [Real.one_lt_rpow_of_pos_of_lt_one_of_neg (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) h4]
  rw [h1, h2, h3]
  generalize (1 / 2 : ℝ) ^ (-1 / ζ') - 1 = u at *
  have h5 : Real.logb 2 (1 + 4 * u) < Real.logb 2 (1 + 2 * u) + Real.logb 2 (1 + 2 * u) := by
    rw [← Real.logb_mul (by positivity) (by positivity)]
    exact Real.logb_lt_logb one_lt_two (by positivity) (by nlinarith)
  nlinarith

end Steerability

end SafeAgents
