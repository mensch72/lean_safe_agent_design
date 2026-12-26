import Trial.Steer.StrategicProdCoord
import Trial.Steer.StrategicProp7b

/-!
# Trial: A robot whose behaviour the overseer selects freely: its values, alone and in a fleet

The free robot with `k` behaviours (`freeRobot`, `Trial/Steer/Strategic.lean`) is the deterministic
robot whose behaviour the overseer selects freely.

* Its attainment capabilities are all 1 (`freeRobot_attCaps`), so S_r⁺ = log₂ k for every `ζ′₊`
  (`freeRobot_attSteer`; at count level `freeRobot_attSteerCount`).
* It never satisfies `StratSetting.WF` (`freeRobot_not_wf`): no cell holds at an outcome `≥ k`.
  Hence `prop8a_prod` and `prop7b_prod` do not apply to it; `prop8a_prod_of_pos` and
  `prop7b_prod_of_pos` do, for `k ≥ 1` (`prop8a_freeRobots`), and not for `k = 0`
  (`prop8a_prod_needs_pos`).
* **Prop. 7(b), the violation of (sP6)** (`prop7b_transfer`): the free robots with 4 and 1 and
  those with 2 and 2 behaviours have the values S_r⁺ (2, 0) and (1, 1) in their product fleets
  (`prop7b_transfer_values`), which differ by a transfer, and every function as in Prop. 7(b) is
  equal on the two fleets.
* **Prop. 7(b), the comparison with F⁺** (`prop7b_two`): on two free robots with two behaviours
  each such a function has the value 2 and F⁺ = 1 − 1/ξ′.
-/

namespace SafeAgents

namespace Steerability

open StratSetting

variable {K : Type}

/-! ### The free robots -/

section Field

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the probability of the cell `j` of the free robot under the strategy `σ`.

* `K`: the scalars
* `[Field K]`: the field operations of the scalars
* `k`: the number of behaviours
* `σ`, `j`: the strategy and the cell

The result is 1 if `σ = j` and 0 otherwise. -/
theorem freeRobot_prob (k σ j : ℕ) :
    ((freeRobot K k).prob σ fun ω => ω == j) = if σ = j then 1 else 0 := by
  by_cases h : σ = j <;>
    simp [prob, freeRobot, FinDist.pure, FinDist.filter, FinDist.mass, h]

/-- **the attainment capabilities of the free robot** are all 1.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `k`: the number of behaviours

The result is that the list of `p(c)` over its `k` cells is `[1, …, 1]`. -/
theorem freeRobot_attCaps (k : ℕ) :
    ((freeRobot K k).robots.headD []).map (freeRobot K k).attCap = List.replicate k 1 := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp [freeRobot], fun x hx => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
  have hmem : (1 : K) ∈ (freeRobot K k).strats.map fun σ =>
      (freeRobot K k).prob σ fun ω => ω == j :=
    List.mem_map.2 ⟨j, hj, by rw [freeRobot_prob, ite_eq_left rfl]⟩
  refine le_antisymm ?_ (member_le_maxD _ _ _ hmem)
  obtain ⟨σ, -, h⟩ := List.mem_map.1 (maxD_attained (0 : K) _ (List.ne_nil_of_mem hmem))
  unfold attCap cap
  rw [← h, freeRobot_prob]
  split
  · exact le_rfl
  · exact zero_le_one

/-- `2^(S_r⁺)` of the free robot with `k` behaviours is `k`, for every `ζ′₊`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `n`: the natural exponent `ζ′₊`
* `k`: the number of behaviours

The result is `attSteerCount n (freeRobot K k) 0 = k`. -/
theorem freeRobot_attSteerCount (n k : ℕ) : attSteerCount n (freeRobot K k) 0 = k := by
  show attCount n (((freeRobot K k).robots.headD []).map (freeRobot K k).attCap) = k
  rw [freeRobot_attCaps]
  simp [attCount]

omit [IsStrictOrderedRing K] in
/-- **the free robot never satisfies the laws of a setting**: at the outcome `k` none of its cells
holds, so its cells are no partition of the outcomes.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order in which `WF` is stated
* `k`: the number of behaviours

The result is that `freeRobot K k` does not satisfy `StratSetting.WF`. -/
theorem freeRobot_not_wf (k : ℕ) : ¬ (freeRobot K k).WF := by
  intro h
  have h1 := h.partition _ (List.mem_singleton.2 rfl) k
  have h0 : ((List.range k).map fun j (ω : ℕ) => ω == j).countP (fun c => c k) = 0 := by
    rw [List.countP_eq_zero]
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
    have := List.mem_range.1 hj
    simp only [beq_iff_eq]
    omega
  exact absurd (h0.symm.trans h1) (by norm_num)

end Field

/-- S_r⁺ of the free robot with `k` behaviours is `log₂ k`, for every `ζ′₊`.

* `ζp`: the parameter `ζ′₊`
* `k`: the number of behaviours

The result is `attSteer ζ′₊ (freeRobot ℝ k) 0 = log₂ k` (0 for `k = 0`, where the note has −∞). -/
theorem freeRobot_attSteer (ζp : ℝ) (k : ℕ) :
    attSteer ζp (freeRobot ℝ k) 0 = Real.logb 2 k := by
  show steerAtt ζp (((freeRobot ℝ k).robots.headD []).map (freeRobot ℝ k).attCap) = _
  rw [freeRobot_attCaps]
  simp [steerAtt]

/-- the free robots meet the first hypothesis of `prop8a_prod_of_pos`.

* `ks`: the numbers of behaviours
* `s`: the component
* `hs`: the hypothesis that `s` is one of the free robots
* `c`, `σ`: an event and a strategy

The result is `0 ≤ P_σ(c)`. -/
theorem freeRobot_prob_nonneg (ks : List ℕ) (s : StratSetting ℝ ℕ ℕ)
    (hs : s ∈ ks.map (freeRobot ℝ)) (c : ℕ → Bool) (σ : ℕ) : 0 ≤ s.prob σ c := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hs
  exact prob_nonneg_of_nonNeg _ σ (FinDist.isProb_pure σ).1 c

/-- the free robots with at least one behaviour have a strategy.

* `ks`: the numbers of behaviours
* `hk`: the hypothesis that every robot has a behaviour
* `s`: the component
* `hs`: the hypothesis that `s` is one of the free robots

The result is `s.strats ≠ []`. -/
theorem freeRobot_strats_ne (ks : List ℕ) (hk : ∀ k ∈ ks, 0 < k) (s : StratSetting ℝ ℕ ℕ)
    (hs : s ∈ ks.map (freeRobot ℝ)) : s.strats ≠ [] := by
  obtain ⟨k, hk', rfl⟩ := List.mem_map.1 hs
  have h := hk k hk'
  simp only [freeRobot, ne_eq, List.range_eq_nil]
  omega

/-- the laws of the free robots have mass 1.

* `ks`: the numbers of behaviours
* `s`: the component
* `hs`: the hypothesis that `s` is one of the free robots
* `σ`: the strategy

The result is `(s.law σ).mass = 1`. -/
theorem freeRobot_mass (ks : List ℕ) (s : StratSetting ℝ ℕ ℕ) (hs : s ∈ ks.map (freeRobot ℝ))
    (σ : ℕ) : (s.law σ).mass = 1 := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hs
  exact FinDist.mass_pure σ

/-- **Prop. 8(a) for free robots**, an instance of `prop8a_prod_of_pos` that `prop8a_prod` does not
cover (`freeRobot_not_wf`): S_R⁺ of a product fleet of deterministic robots with `k_r ≥ 1` freely
selectable behaviours is `∑_r log₂ k_r`.

* `ζp`: the parameter `ζ′₊`
* `ks`: the numbers of behaviours
* `hk`: the hypothesis that every robot has a behaviour

The result is `jointAttSteer ζ′₊ (prod (freeRobot k)_k) = ∑_k log₂ k`. -/
theorem prop8a_freeRobots (ζp : ℝ) (ks : List ℕ) (hk : ∀ k ∈ ks, 0 < k) :
    jointAttSteer ζp (StratSetting.prod (ks.map (freeRobot ℝ)))
      = (ks.map fun k : ℕ => Real.logb 2 k).sum := by
  rw [prop8a_prod_of_pos ζp (ks.map (freeRobot ℝ))
    (fun s hs c _ σ _ => freeRobot_prob_nonneg ks s hs c σ) ?_, List.map_map]
  · exact congrArg List.sum (List.map_congr_left fun k _ => freeRobot_attSteer ζp k)
  · intro s hs
    obtain ⟨k, hk', rfl⟩ := List.mem_map.1 hs
    have h : (((freeRobot ℝ k).robots.headD []).map fun c => (freeRobot ℝ k).attCap c ^ ζp)
        = (((freeRobot ℝ k).robots.headD []).map (freeRobot ℝ k).attCap).map fun x => x ^ ζp := by
      rw [List.map_map]
      rfl
    rw [h, freeRobot_attCaps]
    simpa using hk k hk'

/-- **the hypothesis `hpos` of `prop8a_prod_of_pos` cannot be dropped**: with a free robot that has
no behaviour the equation fails, because `log₂ 0 = 0` in Lean.

* `ζp`: the parameter `ζ′₊`

The result: for the free robots with 0 and with 2 behaviours, S_R⁺ is 0 and the sum of the S_r⁺ is
1. -/
theorem prop8a_prod_needs_pos (ζp : ℝ) :
    jointAttSteer ζp (StratSetting.prod [freeRobot ℝ 0, freeRobot ℝ 2]) = 0 ∧
      ([freeRobot ℝ 0, freeRobot ℝ 2].map fun s => attSteer ζp s 0).sum = 1 := by
  constructor
  · have h : jointCells (StratSetting.prod [freeRobot ℝ 0, freeRobot ℝ 2]) = [] := by
      rw [jointCells_prod]
      simp [freeRobot, List.sections]
    unfold jointAttSteer
    rw [h]
    simp [steerAtt]
  · simp [freeRobot_attSteer]


/-! ### Proposition 7(b) on free robots -/

/-- a function as in Prop. 7(b) on a product fleet of free robots.

* `ζp`: the parameter `ζ′₊`
* `F`: the function of settings
* `h1`: the hypothesis that `F` is `attSteer ζ′₊ · 0` on settings with one robot
* `hc`: the hypothesis that `F` is invariant under coalition merges
* `ks`: the numbers of behaviours
* `hk`: the hypothesis that every robot has a behaviour

The result is `F (prod (freeRobot k)_k) = ∑_k log₂ k`. -/
theorem prop7b_freeRobots (ζp : ℝ) (F : StratSetting ℝ (List ℕ) (List ℕ) → ℝ)
    (h1 : ∀ s : StratSetting ℝ (List ℕ) (List ℕ), s.robots.length = 1 → F s = attSteer ζp s 0)
    (hc : ∀ (s : StratSetting ℝ (List ℕ) (List ℕ)) blocks, blocks.flatten.Perm s.robots →
      F (coalition s blocks) = F s) (ks : List ℕ) (hk : ∀ k ∈ ks, 0 < k) :
    F (StratSetting.prod (ks.map (freeRobot ℝ))) = (ks.map fun k : ℕ => Real.logb 2 k).sum := by
  rw [prop7b_joint ζp F h1 hc, prop8a_freeRobots ζp ks hk]

/-- `log₂` of the numbers of behaviours 1, 2 and 4.

It has no parameters; the result is `log₂ 1 = 0`, `log₂ 2 = 1` and `log₂ 4 = 2`. -/
theorem logb_two_one_two_four :
    Real.logb 2 ((1 : ℕ) : ℝ) = 0 ∧ Real.logb 2 ((2 : ℕ) : ℝ) = 1 ∧
      Real.logb 2 ((4 : ℕ) : ℝ) = 2 := by
  refine ⟨by simp, by simp, ?_⟩
  rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
    Real.logb_rpow (by norm_num) (by norm_num)]

/-- **the values of the robots in the two product fleets of `prop7b_transfer`**: S_r⁺ is (2, 0) for
the free robots with 4 and 1 behaviours, and (1, 1) for those with 2 and 2.

* `ζp`: the parameter `ζ′₊`

The result is the two lists of values of `steerAtt ζ′₊` on the robots' lists of `p(c)`, taken in
the product fleets. -/
theorem prop7b_transfer_values (ζp : ℝ) :
    ((StratSetting.prod [freeRobot ℝ 4, freeRobot ℝ 1]).robots.map fun cells =>
        steerAtt ζp (cells.map (StratSetting.prod [freeRobot ℝ 4, freeRobot ℝ 1]).attCap))
      = [2, 0] ∧
    ((StratSetting.prod [freeRobot ℝ 2, freeRobot ℝ 2]).robots.map fun cells =>
        steerAtt ζp (cells.map (StratSetting.prod [freeRobot ℝ 2, freeRobot ℝ 2]).attCap))
      = [1, 1] := by
  have h : ∀ ks : List ℕ, (∀ k ∈ ks, 0 < k) →
      ((StratSetting.prod (ks.map (freeRobot ℝ))).robots.map fun cells =>
        steerAtt ζp (cells.map (StratSetting.prod (ks.map (freeRobot ℝ))).attCap))
      = ks.map fun k : ℕ => Real.logb 2 k := by
    intro ks hk
    have h1 := congrArg (List.map (steerAtt ζp)) (attCaps_prod (ks.map (freeRobot ℝ))
      (fun s hs => freeRobot_strats_ne ks hk s hs) (fun s hs σ _ => freeRobot_mass ks s hs σ))
    rw [List.map_map, List.map_map, List.map_map] at h1
    exact h1.trans (List.map_congr_left fun k _ => freeRobot_attSteer ζp k)
  obtain ⟨e1, e2, e4⟩ := logb_two_one_two_four
  constructor
  · refine (h [4, 1] (by simp)).trans ?_
    simp only [List.map_cons, List.map_nil, e1, e4]
  · refine (h [2, 2] (by simp)).trans ?_
    simp only [List.map_cons, List.map_nil, e2]

/-- **Prop. 7(b), the violation of (sP6) in the reading of Table 1**: two product fleets of
deterministic robots, with 4 and 1 and with 2 and 2 freely selectable behaviours, whose values
S_r⁺ (2, 0) and (1, 1) differ by a transfer from the more to the less steerable robot, and on
which such a function is equal.

* `ζp`: the parameter `ζ′₊`
* `hζ`: the hypothesis `0 < ζ′₊`
* `F`: the function of settings
* `h1`: the hypothesis that `F` is `attSteer ζ′₊ · 0` on settings with one robot
* `hc`: the hypothesis that `F` is invariant under coalition merges

The result is the values 2, 0 and 1 of `attSteer` on the free robots with 4, 1 and 2 behaviours,
`Transfer [2, 0] [1, 1]`, and the equality of `F` on the two product fleets. -/
theorem prop7b_transfer (ζp : ℝ) (hζ : 0 < ζp) (F : StratSetting ℝ (List ℕ) (List ℕ) → ℝ)
    (h1 : ∀ s : StratSetting ℝ (List ℕ) (List ℕ), s.robots.length = 1 → F s = attSteer ζp s 0)
    (hc : ∀ (s : StratSetting ℝ (List ℕ) (List ℕ)) blocks, blocks.flatten.Perm s.robots →
      F (coalition s blocks) = F s) :
    attSteer ζp (freeRobot ℝ 4) 0 = 2 ∧ attSteer ζp (freeRobot ℝ 1) 0 = 0 ∧
      attSteer ζp (freeRobot ℝ 2) 0 = 1 ∧ Transfer [2, 0] [1, 1] ∧
      F (StratSetting.prod [freeRobot ℝ 4, freeRobot ℝ 1])
        = F (StratSetting.prod [freeRobot ℝ 2, freeRobot ℝ 2]) := by
  have _ := hζ
  obtain ⟨e1, e2, e4⟩ := logb_two_one_two_four
  refine ⟨by rw [freeRobot_attSteer, e4], by rw [freeRobot_attSteer, e1],
    by rw [freeRobot_attSteer, e2], ?_, ?_⟩
  · exact ⟨1, 0, 1, by simp, by simp, one_pos, by norm_num, by norm_num⟩
  · refine (prop7b_freeRobots ζp F h1 hc [4, 1] (by simp)).trans
      (Eq.trans ?_ (prop7b_freeRobots ζp F h1 hc [2, 2] (by simp)).symm)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e1, e2, e4]
    norm_num

/-- **Prop. 7(b), two robots with two freely selectable behaviours each**: such a function has the
value 2, and F⁺ = 1 − 1/ξ′.

* `ζp`: the parameter `ζ′₊`
* `ξ'`: the parameter of the aggregate
* `hζ`: the hypothesis `0 < ζ′₊`
* `hξ`: the hypothesis `0 < ξ′`
* `F`: the function of settings
* `h1`: the hypothesis that `F` is `attSteer ζ′₊ · 0` on settings with one robot
* `hc`: the hypothesis that `F` is invariant under coalition merges

The result is `F (prod [freeRobot 2, freeRobot 2]) = 2` and `fleetAttSteer ξ′ ζ′₊` of it is
`1 − 1/ξ′`. -/
theorem prop7b_two (ζp ξ' : ℝ) (hζ : 0 < ζp) (hξ : 0 < ξ')
    (F : StratSetting ℝ (List ℕ) (List ℕ) → ℝ)
    (h1 : ∀ s : StratSetting ℝ (List ℕ) (List ℕ), s.robots.length = 1 → F s = attSteer ζp s 0)
    (hc : ∀ (s : StratSetting ℝ (List ℕ) (List ℕ)) blocks, blocks.flatten.Perm s.robots →
      F (coalition s blocks) = F s) :
    F (StratSetting.prod [freeRobot ℝ 2, freeRobot ℝ 2]) = 2 ∧
      fleetAttSteer ξ' ζp (StratSetting.prod [freeRobot ℝ 2, freeRobot ℝ 2]) = 1 - 1 / ξ' := by
  have _ := hζ
  obtain ⟨-, e2, -⟩ := logb_two_one_two_four
  constructor
  · refine (prop7b_freeRobots ζp F h1 hc [2, 2] (by simp)).trans ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e2]
    norm_num
  · have hF := (prop7b_transfer_values ζp).2
    unfold fleetAttSteer
    rw [hF]
    have hsum : ([1, 1].map fun v : ℝ => (2 : ℝ) ^ (-ξ' * v)).sum = (2 : ℝ) ^ (1 - ξ') := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mul_one, add_zero]
      rw [← two_mul, show (1 : ℝ) - ξ' = 1 + -ξ' by ring, Real.rpow_add (by norm_num),
        Real.rpow_one]
    unfold fleet
    rw [hsum, Real.logb_rpow (by norm_num) (by norm_num)]
    field_simp
    ring

end Steerability

end SafeAgents
