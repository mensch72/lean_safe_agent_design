import Trial.Steer.StrategicNull

/-!
# Trial: The null axiom (robots that ignore the overseer count alike), for prevention goals

Proposition 5 of the steerability note, the prevention counterpart of Proposition 4
(`Trial/Steer/StrategicNull.lean`).  The goals are a partition of the robot's behaviour, so the
lists of capabilities have entries in `[0, 1]` and `∑ (1 − q) ≤ 1` (`PartPrevCaps`).

* **`μ_r`** (`immovable`), the probability mass that the overseer cannot move:
  `μ_r = ∑_c min_σ P_σ(b_r ∈ c)` (`immovable_eq_sum_min`), `0 ≤ μ_r ≤ 1` (`immovable_mem_unit`), and
  `μ_r = 1` iff the robot is open-loop (`immovable_eq_one_iff`).
* **Proposition 5** (`prop5`, `prop5_setting`): under (sN) the form `Φ(∑ φ(q))` has
  `φ(x) = −α (1 − x)` with `α > 0`, so the steerability is a function of `μ_r`.  The continuity of
  `φ` is not needed.
* **(sI5′) fails** (`not_sI5prime_of_sN`), directly from (sN), without the sum form.
* **The standard steerability violates (sN)** for every `ζ′ ∈ (0, ∞]` (`steer_not_sN`,
  `steerInf_not_sN`), and so does its limit for `ζ′ → 0`, `log₂ min_c q(c)` (`steerMin_not_sN`).
* **Two cells**: `2^{S⁺_r} = 2 − μ_r` at `ζ′₊ = 1` (`attSteer_two_cells`).

The last claim of the proposition, the value `log₂(1 − μ_r)` under (sI7′), is in
`Trial/Steer/StrategicNullPrevAdd.lean`.
-/

namespace SafeAgents

namespace Steerability

open StratSetting

variable {K : Type}

variable {Str Ω : Type}

/-! ### The probability mass that the overseer cannot move -/

section Field

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **`μ_r`, the probability mass that the overseer cannot move** (before Prop. 5):
`μ_r = ∑_c (1 − q(c))` over the cells of robot `i`.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the scalars
* `s`: the setting
* `i`: the index of the robot

The result is that scalar. -/
def immovable {K : Type} [Field K] [LinearOrder K] (s : StratSetting K Str Ω) (i : ℕ) : K :=
  ((s.robots.getD i []).map fun c => 1 - s.prevCap c).sum

/-- the least probability of an event is 1 minus the capability to prevent it.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `c`: the event

The result is `1 − q(c) = min_σ P_σ(c)`. -/
theorem one_sub_prevCap_eq_min (s : StratSetting K Str Ω) (hs : s.WFSupp) (c : Ω → Bool) :
    1 - s.prevCap c = minD 1 (s.strats.map fun σ => s.prob σ c) := by
  have hne : (s.strats.map fun σ => s.prob σ c) ≠ [] := by simpa using hs.strats_ne
  apply le_antisymm
  · obtain ⟨σ, hσ, h⟩ := List.mem_map.1 (minD_attained 1 _ hne)
    rw [← h]
    have h1 := prob_le_cap s (fun ω => !c ω) σ hσ
    rw [prob_not s hs σ hσ] at h1
    rw [StratSetting.prevCap]
    linarith
  · obtain ⟨σ, hσ, h⟩ := exists_cap_eq_prob s hs.strats_ne fun ω => !c ω
    rw [StratSetting.prevCap, h, prob_not s hs σ hσ, sub_sub_cancel]
    exact minD_le_member 1 _ _ (List.mem_map.2 ⟨σ, hσ, rfl⟩)

/-- **`μ_r = ∑_c min_σ P_σ(b_r ∈ c)`.**

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot

The result is that equation. -/
theorem immovable_eq_sum_min (s : StratSetting K Str Ω) (hs : s.WFSupp) (i : ℕ) :
    immovable s i
      = ((s.robots.getD i []).map fun c => minD 1 (s.strats.map fun σ => s.prob σ c)).sum :=
  congrArg List.sum (List.map_congr_left fun c _ => one_sub_prevCap_eq_min s hs c)

/-- **`0 ≤ μ_r ≤ 1`.**

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot
* `hi`: the hypothesis that `s` has a robot `i`

The result is these two bounds. -/
theorem immovable_mem_unit (s : StratSetting K Str Ω) (hs : s.WFSupp) (i : ℕ)
    (hi : i < s.robots.length) : 0 ≤ immovable s i ∧ immovable s i ≤ 1 := by
  refine ⟨List.sum_nonneg fun x hx => ?_, ?_⟩
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    exact sub_nonneg.2 (cap_mem_unit s hs _).2
  · have h := (partPrevCaps_of_wfSupp s hs i hi).2
    rwa [List.map_map] at h

/-- **`μ_r = 1` iff robot `r` is open-loop** at the resolution of its cells.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot
* `hi`: the hypothesis that `s` has a robot `i`

The result is that equivalence. -/
theorem immovable_eq_one_iff (s : StratSetting K Str Ω) (hs : s.WFSupp) (i : ℕ)
    (hi : i < s.robots.length) : immovable s i = 1 ↔ OpenLoop s i := by
  constructor
  · intro h
    have key : ∀ σ ∈ s.strats, ∀ c ∈ s.robots.getD i [], 1 - s.prevCap c = s.prob σ c := by
      intro σ hσ
      refine eq_of_sum_map_le _ _ _ (fun c _ => ?_) ?_
      · rw [one_sub_prevCap_eq_min s hs]
        exact minD_le_member 1 _ _ (List.mem_map.2 ⟨σ, hσ, rfl⟩)
      · rw [sum_prob_partition s σ _ (hs.partition _ (getD_mem_of_lt_length _ _ i hi) σ hσ),
          (hs.law_prob σ hσ).2]
        exact h.ge
    intro c hc σ hσ τ hτ
    exact (key σ hσ c hc).symm.trans (key τ hτ c hc)
  · intro ho
    obtain ⟨-, h2, h3⟩ := caps_of_openLoop s hs i hi ho
    rw [← h2, immovable]
    exact congrArg List.sum (List.map_congr_left fun c hc => by rw [h3 c hc, sub_sub_cancel])

end Field

/-! ### The axiom (sN) for prevention goals -/

/-- **Axiom (sN), Null, for prevention goals**: for some `k ≥ 3`, all open-loop robots whose goal
set has `k` cells have the same steerability.

* `V`: the values of the steerability
* `S`: the steerability, a function of the list of the robot's prevention capabilities

The result is that proposition, over all settings that satisfy the laws of a setting. -/
def AxiomSNprev {V : Type} (S : List ℝ → V) : Prop :=
  ∃ k : ℕ, 3 ≤ k ∧ ∃ v : V, ∀ (Str Ω : Type) (s : StratSetting ℝ Str Ω), s.WF →
    ∀ i < s.robots.length, OpenLoop s i → (s.robots.getD i []).length = k →
      S ((s.robots.getD i []).map s.prevCap) = v

/-- **(sN) on the lists**: `S` is constant on the lists `(1 − u_1, …, 1 − u_k)` for the probability
vectors `u` of some length `k ≥ 3`.

* `V`: the values of the steerability
* `S`: the steerability, a function of the list of the robot's prevention capabilities

The result is that equivalence. -/
theorem axiomSNprev_iff {V : Type} (S : List ℝ → V) :
    AxiomSNprev S ↔ ∃ k : ℕ, 3 ≤ k ∧ ∃ v : V, ∀ u : List ℝ, u.length = k → (∀ x ∈ u, 0 ≤ x) →
      u.sum = 1 → S (u.map fun x => 1 - x) = v := by
  constructor
  · rintro ⟨k, hk, v, h⟩
    refine ⟨k, hk, v, fun u hu h0 h1 => ?_⟩
    obtain ⟨h2, h3, h4, h5, h6⟩ := openLoopRobot_spec u h0 h1
    have h7 := h _ _ (openLoopRobot u) h2 0 (by rw [h3]; exact one_pos) h4
      (by rw [← List.length_map (f := (openLoopRobot u).attCap), h5, hu])
    rwa [h6] at h7
  · rintro ⟨k, hk, v, h⟩
    refine ⟨k, hk, v, fun Str Ω s hs i hi ho hl => ?_⟩
    obtain ⟨h1, h2, h3⟩ := caps_of_openLoop s hs.supp i hi ho
    rw [← h _ (by rw [List.length_map, hl]) h1 h2, List.map_map]
    exact congrArg S (List.map_congr_left h3)

/-- the list `(1 − u_1, …, 1 − u_k)` of a probability vector satisfies `PartPrevCaps`.

* `u`: the vector
* `h0`: the hypothesis that its entries are `≥ 0`
* `h1`: the hypothesis that their sum is 1

The result is `PartPrevCaps (1 − u_1, …, 1 − u_k)`. -/
theorem partPrevCaps_one_sub (u : List ℝ) (h0 : ∀ x ∈ u, 0 ≤ x) (h1 : u.sum = 1) :
    PartPrevCaps (u.map fun x => 1 - x) := by
  refine ⟨fun y hy => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have h2 := List.single_le_sum h0 x hx
    rw [h1] at h2
    exact ⟨by linarith, by linarith [h0 x hx]⟩
  · rw [List.map_map]
    simp only [Function.comp_def, sub_sub_cancel, List.map_id']
    exact h1.le

/-! ### Proposition 5 -/

/-- **the sums `∑ φ(q)` that occur** for the prevention capabilities of partitions: the part of the
domain of `Φ` that the form `Φ(∑ φ(q))` uses.

* `φ`: the inner function

The result is that set of real numbers. -/
def prevSums (φ : ℝ → ℝ) : Set ℝ := {t | ∃ l, PartPrevCaps l ∧ (l.map φ).sum = t}

/-- **Proposition 5**: let the prevention steerability have the form `Φ(∑_c φ(q(c)))` with `φ`
strictly increasing on `[0, 1]`, `φ(1) = 0` and `Φ` injective.  If (sN) holds, then
`φ(x) = −α (1 − x)` with `α > 0`, and the steerability is a function of `∑ (1 − q) = μ_r`.

* `V`: the values of the steerability
* `S`: the steerability, a function of the list of the capabilities
* `φ`, `Φ`: the inner and the outer function
* `hφ`, `h1`: the hypotheses on `φ`; the note also assumes that `φ` is continuous, which is not
  needed
* `hΦ`: the hypothesis on `Φ`, on the sums that occur; the note assumes that `Φ` is strictly
  increasing
* `hS`: the form, for the capabilities of a partition
* `hN`: the axiom (sN)

The result is `α` with these properties, the last one as `S l = Φ(−α ∑ (1 − q))`. -/
theorem prop5 {V : Type} (S : List ℝ → V) (φ : ℝ → ℝ) (Φ : ℝ → V)
    (hφ : StrictMonoOn φ (Set.Icc 0 1)) (h1 : φ 1 = 0) (hΦ : Set.InjOn Φ (prevSums φ))
    (hS : ∀ l, PartPrevCaps l → S l = Φ (l.map φ).sum) (hN : AxiomSNprev S) :
    ∃ α : ℝ, 0 < α ∧ (∀ x ∈ Set.Icc (0 : ℝ) 1, φ x = -α * (1 - x)) ∧
      ∀ l, PartPrevCaps l → S l = Φ (-α * (l.map fun x => 1 - x).sum) := by
  obtain ⟨k, hk, v, h⟩ := (axiomSNprev_iff S).1 hN
  have h0 : φ 0 < 0 := h1 ▸ hφ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ one_pos
  have key : ∀ u : List ℝ, u.length = k → (∀ x ∈ u, 0 ≤ x) → u.sum = 1 →
      Φ (u.map fun x => φ (1 - x)).sum = v ∧ (u.map fun x => φ (1 - x)).sum ∈ prevSums φ := by
    intro u hu hu0 hu1
    have h2 := partPrevCaps_one_sub u hu0 hu1
    have h3 : (u.map fun x => 1 - x).map φ = u.map fun x => φ (1 - x) := List.map_map ..
    rw [← h3]
    exact ⟨(hS _ h2).symm.trans (h u hu hu0 hu1), _, h2, rfl⟩
  have hlin : ∀ x ∈ Set.Icc (0 : ℝ) 1, φ x = φ 0 * (1 - x) := by
    intro x hx
    have h2 := additive_unitInterval_linear (fun x => -φ (1 - x)) (fun x hx y hy hxy =>
      neg_le_neg (hφ.monotoneOn ⟨by linarith [hy.2], by linarith [hy.1]⟩
        ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith))) (fun x y hx hy hxy => ?_) (1 - x)
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · simp only [sub_sub_cancel, sub_self] at h2
      linarith
    have hz : 0 ≤ 1 - (x + y) := by linarith
    have hlen : (List.replicate (k - 3) (0 : ℝ)).length + 1 + 1 + 1 = k := by
      rw [List.length_replicate]
      omega
    obtain ⟨h3, h4⟩ := key (x :: y :: (1 - (x + y)) :: List.replicate (k - 3) 0)
      (by simpa using hlen) (by simp [hx, hy, hz]) (by simp; ring)
    obtain ⟨h5, h6⟩ := key ((x + y) :: 0 :: (1 - (x + y)) :: List.replicate (k - 3) 0)
      (by simpa using hlen) (by simp [add_nonneg hx hy, hz]) (by simp)
    have h7 := hΦ h4 h6 (h3.trans h5.symm)
    simp only [List.map_cons, List.sum_cons, sub_zero, h1, zero_add] at h7
    linarith
  refine ⟨-φ 0, by linarith, fun x hx => by rw [hlin x hx, neg_neg], fun l hl => ?_⟩
  rw [hS l hl, neg_neg, ← List.sum_map_mul_left]
  exact congrArg Φ (congrArg List.sum (List.map_congr_left fun x hx => hlin x (hl.1 x hx)))

/-- **Proposition 5 on settings**: under the hypotheses of `prop5` the prevention steerability of a
robot is a function of `μ_r`.

* `V`: the values of the steerability
* `S`, `φ`, `Φ`, `hφ`, `h1`, `hΦ`, `hS`, `hN`: as in `prop5`

The result is a function `Ψ` with `S [q(c) | c cell of i] = Ψ(μ_i)` for every robot `i` of every
setting that satisfies its laws at the outcomes that occur. -/
theorem prop5_setting {V : Type} (S : List ℝ → V) (φ : ℝ → ℝ) (Φ : ℝ → V)
    (hφ : StrictMonoOn φ (Set.Icc 0 1)) (h1 : φ 1 = 0) (hΦ : Set.InjOn Φ (prevSums φ))
    (hS : ∀ l, PartPrevCaps l → S l = Φ (l.map φ).sum) (hN : AxiomSNprev S) :
    ∃ Ψ : ℝ → V, ∀ (Str Ω : Type) (s : StratSetting ℝ Str Ω), s.WFSupp →
      ∀ i < s.robots.length, S ((s.robots.getD i []).map s.prevCap) = Ψ (immovable s i) := by
  obtain ⟨α, -, -, h⟩ := prop5 S φ Φ hφ h1 hΦ hS hN
  refine ⟨fun m => Φ (-α * m), fun Str Ω s hs i hi => ?_⟩
  rw [h _ (partPrevCaps_of_wfSupp s hs i hi), List.map_map]
  rfl

/-- **Axiom (sI5′), Weakest-Goal Preference**, on the prevention capabilities of a partition: moving
capability `δ` from a more attainable goal to a less attainable one, with the order kept, raises the
steerability.

* `V`: the values of the steerability
* `[Preorder V]`: their order
* `S`: the steerability, a function of the list of the capabilities

The result is that proposition; the two goals stand in front, and both lists are capabilities of a
partition. -/
def AxiomSI5primeCaps {V : Type} [Preorder V] (S : List ℝ → V) : Prop :=
  ∀ (l : List ℝ) (x y δ : ℝ), x + δ ≤ y - δ → 0 < δ → PartPrevCaps (x :: y :: l) →
    PartPrevCaps ((x + δ) :: (y - δ) :: l) → S (x :: y :: l) < S ((x + δ) :: (y - δ) :: l)

/-- **(sN) contradicts (sI5′)**, for every steerability that is a function of the capabilities.  The
robot with cell probabilities 3/4 and 1/4 and the one with 5/8 and 3/8 are both open-loop.

* `V`: the values of the steerability
* `[Preorder V]`: their order
* `S`: the steerability, a function of the list of the capabilities
* `hN`: the axiom (sN)

The result is `¬ AxiomSI5primeCaps S`. -/
theorem not_sI5prime_of_sN {V : Type} [Preorder V] (S : List ℝ → V) (hN : AxiomSNprev S) :
    ¬ AxiomSI5primeCaps S := by
  obtain ⟨k, hk, v, h⟩ := (axiomSNprev_iff S).1 hN
  intro h5
  have hlen : (List.replicate (k - 2) (0 : ℝ)).length + 1 + 1 = k := by
    rw [List.length_replicate]
    omega
  have h1 := h (3 / 4 :: 1 / 4 :: List.replicate (k - 2) 0) (by simpa using hlen)
    (by simp; norm_num) (by simp; norm_num)
  have h2 := h (5 / 8 :: 3 / 8 :: List.replicate (k - 2) 0) (by simpa using hlen)
    (by simp; norm_num) (by simp; norm_num)
  have h3 := h5 (List.replicate (k - 2) 1) (1 / 4) (3 / 4) (1 / 8) (by norm_num) (by norm_num)
    ⟨by simp; norm_num, by simp; norm_num⟩ ⟨by simp; norm_num, by simp; norm_num⟩
  simp only [List.map_cons, List.map_replicate, sub_zero] at h1 h2
  norm_num at h1 h2 h3
  rw [h1, h2] at h3
  exact lt_irrefl _ h3

/-! ### The standard steerability violates (sN) -/

/-- the functional on two capabilities and further goals of capability 1.

* `ζ'`: the parameter of the functional
* `x`, `y`: the two capabilities
* `n`: the number of the further goals

The result is `steer ζ′ (x, y, 1, …, 1) = −ζ′ log₂(x^(−1/ζ′) + y^(−1/ζ′) − 1)`. -/
theorem steer_pair_ones (ζ' x y : ℝ) (n : ℕ) :
    steer ζ' (x :: y :: List.replicate n 1)
      = -ζ' * Real.logb 2 (x ^ (-1 / ζ') + y ^ (-1 / ζ') - 1) := by
  rw [steer, List.map_cons, List.map_cons, List.map_replicate, List.sum_cons, List.sum_cons,
    List.sum_replicate, Real.one_rpow, sub_self, smul_zero, add_zero]
  congr 2
  ring

/-- **the standard prevention steerability violates (sN)**, for every `ζ′ > 0` and every number
`k ≥ 3` of cells, also among robots with positive capabilities.

* `ζ'`: the parameter of the functional
* `hζ`: the hypothesis `0 < ζ′`

The result is `¬ AxiomSNprev (steer ζ′)`.  The proof compares the open-loop robots with cell
probabilities `(1/2, 1/2, 0, …)` and `(1/4, 3/4, 0, …)`. -/
theorem steer_not_sN (ζ' : ℝ) (hζ : 0 < ζ') : ¬ AxiomSNprev (steer ζ') := by
  rw [axiomSNprev_iff]
  rintro ⟨k, hk, v, h⟩
  have hlen : (List.replicate (k - 2) (0 : ℝ)).length + 1 + 1 = k := by
    rw [List.length_replicate]
    omega
  have h1 := h (1 / 2 :: 1 / 2 :: List.replicate (k - 2) 0) (by simpa using hlen) (by simp)
    (by simp; norm_num)
  have h2 := h (1 / 4 :: 3 / 4 :: List.replicate (k - 2) 0) (by simpa using hlen)
    (by simp; norm_num) (by simp; norm_num)
  have he : -1 / ζ' < 0 := div_neg_of_neg_of_pos (by norm_num) hζ
  simp only [List.map_cons, List.map_replicate, sub_zero, steer_pair_ones] at h1 h2
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num, ← h1]
    at h2
  generalize -1 / ζ' = e at he h2
  have hge : ∀ x : ℝ, 0 < x → x ≤ 1 → 1 ≤ x ^ e := fun x hx hx1 =>
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx1 he.le
  have hA := hge (3 / 4) (by norm_num) (by norm_num)
  have hB := hge (1 / 4) (by norm_num) (by norm_num)
  have hC := hge (1 / 2) (by norm_num) (by norm_num)
  have h3 : (1 / 2 : ℝ) ^ e * (1 / 2) ^ e < (3 / 4) ^ e * (1 / 4) ^ e := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num), ← Real.mul_rpow (by norm_num) (by norm_num)]
    exact Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) he
  have h4 : (1 / 2 : ℝ) ^ e + (1 / 2) ^ e < (3 / 4) ^ e + (1 / 4) ^ e := by
    nlinarith [sq_nonneg ((3 / 4 : ℝ) ^ e - (1 / 4) ^ e)]
  have h5 := mul_left_cancel₀ (neg_ne_zero.2 hζ.ne') h2
  have h6 := Real.logb_injOn_pos one_lt_two (Set.mem_Ioi.2 (by linarith))
    (Set.mem_Ioi.2 (by linarith)) h5
  linarith

/-- **the member `ζ′ = ∞` of the family violates (sN), too**: `S = ∑ log₂ q`.

The result is `¬ AxiomSNprev steerInf`; the theorem has no arguments. -/
theorem steerInf_not_sN : ¬ AxiomSNprev steerInf := by
  rw [axiomSNprev_iff]
  rintro ⟨k, hk, v, h⟩
  have hlen : (List.replicate (k - 2) (0 : ℝ)).length + 1 + 1 = k := by
    rw [List.length_replicate]
    omega
  have h1 := h (1 / 2 :: 1 / 2 :: List.replicate (k - 2) 0) (by simpa using hlen) (by simp)
    (by simp; norm_num)
  have h2 := h (1 / 4 :: 3 / 4 :: List.replicate (k - 2) 0) (by simpa using hlen)
    (by simp; norm_num) (by simp; norm_num)
  simp only [List.map_cons, List.map_replicate, sub_zero, steerInf, List.sum_cons,
    List.sum_replicate, Real.logb_one, smul_zero, add_zero] at h1 h2
  rw [← h1, ← Real.logb_mul (by norm_num) (by norm_num),
    ← Real.logb_mul (by norm_num) (by norm_num)] at h2
  have h6 := Real.logb_injOn_pos one_lt_two (Set.mem_Ioi.2 (by norm_num))
    (Set.mem_Ioi.2 (by norm_num)) h2
  norm_num at h6

/-- **the limit `ζ′ → 0` of the family violates (sN), too**: `S = log₂ min q`.

The result is `¬ AxiomSNprev steerMin`; the theorem has no arguments. -/
theorem steerMin_not_sN : ¬ AxiomSNprev steerMin := by
  rw [axiomSNprev_iff]
  rintro ⟨k, hk, v, h⟩
  have hlen : (List.replicate (k - 2) (0 : ℝ)).length + 1 + 1 = k := by
    rw [List.length_replicate]
    omega
  have h1 := h (1 / 2 :: 1 / 2 :: List.replicate (k - 2) 0) (by simpa using hlen) (by simp)
    (by simp; norm_num)
  have h2 := h (1 / 4 :: 3 / 4 :: List.replicate (k - 2) 0) (by simpa using hlen)
    (by simp; norm_num) (by simp; norm_num)
  simp only [List.map_cons, List.map_replicate, sub_zero, steerMin, steerMinCount] at h1 h2
  rw [← h1] at h2
  have h3 := minD_attained (1 : ℝ) ((1 - 1 / 2) :: (1 - 1 / 2) :: List.replicate (k - 2) 1)
    (by simp)
  have h4 := minD_attained (1 : ℝ) ((1 - 1 / 4) :: (1 - 3 / 4) :: List.replicate (k - 2) 1)
    (by simp)
  have h5 := minD_le_member (1 : ℝ) ((1 - 1 / 4) :: (1 - 3 / 4) :: List.replicate (k - 2) 1)
    (1 - 3 / 4) (by simp)
  have h6 : (1 / 2 : ℝ) ≤ minD 1 ((1 - 1 / 2) :: (1 - 1 / 2) :: List.replicate (k - 2) 1) := by
    simp only [List.mem_cons, List.mem_replicate] at h3
    rcases h3 with h3 | h3 | ⟨-, h3⟩ <;> rw [h3] <;> norm_num
  have h7 : (0 : ℝ) < minD 1 ((1 - 1 / 4) :: (1 - 3 / 4) :: List.replicate (k - 2) 1) := by
    simp only [List.mem_cons, List.mem_replicate] at h4
    rcases h4 with h4 | h4 | ⟨-, h4⟩ <;> rw [h4] <;> norm_num
  exact (Real.logb_lt_logb one_lt_two h7 (h5.trans_lt (by norm_num; linarith))).ne h2

/-- **the two measures that (sN) allows carry the same information for two cells**:
`2^{S⁺_r} = 2 − μ_r` at `ζ′₊ = 1`.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot
* `hi`: the hypothesis that `s` has a robot `i`
* `c₁`, `c₂`: the two cells
* `hc`: the hypothesis that these are the cells of robot `i`

The result is `2 ^ attSteer 1 s i = 2 − immovable s i`. -/
theorem attSteer_two_cells (s : StratSetting ℝ Str Ω) (hs : s.WFSupp) (i : ℕ)
    (hi : i < s.robots.length) (c₁ c₂ : Ω → Bool) (hc : s.robots.getD i [] = [c₁, c₂]) :
    (2 : ℝ) ^ attSteer 1 s i = 2 - immovable s i := by
  have hsum : ∀ σ ∈ s.strats, s.prob σ c₁ + s.prob σ c₂ = 1 := by
    intro σ hσ
    have h := (sum_prob_partition s σ _ (hs.partition _ (getD_mem_of_lt_length _ [] i hi)
      σ hσ)).trans (hs.law_prob σ hσ).2
    rw [hc] at h
    simpa using h
  have h1 : s.attCap c₁ = s.prevCap c₂ := congrArg (maxD 0) (List.map_congr_left fun σ hσ => by
    rw [prob_not s hs σ hσ]
    linarith [hsum σ hσ])
  have h2 : s.attCap c₂ = s.prevCap c₁ := congrArg (maxD 0) (List.map_congr_left fun σ hσ => by
    rw [prob_not s hs σ hσ]
    linarith [hsum σ hσ])
  have h3 := one_le_sum_attCap s hs _ (getD_mem_of_lt_length s.robots [] i hi)
  rw [attSteer, steerAtt_one, Real.rpow_logb two_pos (by norm_num) (one_pos.trans_le h3), immovable,
    hc]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1, h2]
  ring

end Steerability

end SafeAgents
