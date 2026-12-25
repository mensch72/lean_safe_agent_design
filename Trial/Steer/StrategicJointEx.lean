import Trial.Steer.StrategicJoint

/-!
# Trial: the command bottleneck and the shared coin (plan task 4.5, part (A))

The first two examples after Proposition 8 of the steerability note: settings of two robots, with
singleton cells, that show how sharp Proposition 8(b) is (`Trial/Steer/StrategicJoint.lean`).  Both
satisfy the laws of a setting (`StratSetting.WF`).  The third example is in
`Trial/Steer/StrategicJointNoise.lean`.

* **Command bottleneck** (`bottleneck`): `S⁺_1 = S⁺_2 = log₂ k` and `S⁺_R = log₂(2k − 1)`
  (`bottleneck_values`).  The behaviours are deterministic, hence independent under every pure
  strategy, so Proposition 8(b) applies, and the inequality is strict iff `k ≥ 2`
  (`bottleneck_lt_iff`; the note does not state this condition).
* **Shared coin** (`sharedCoin`): `S⁺_1 = S⁺_2 = 1 − ζ′₊` and `S⁺_R = 2 − ζ′₊`
  (`sharedCoin_values`; the note has the values for `ζ′₊ = 1` and `2`).  So the bound of (b) fails
  for every `ζ′₊ > 0` (`sharedCoin_not_le`); the behaviours are dependent
  (`not_cellsIndep_sharedCoin`).
-/

namespace SafeAgents

namespace Steerability

open StratSetting

variable {K : Type}

variable {Str Ω : Type}

/-! ### Deterministic robots -/

section Pure

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the probability of an event under a strategy with a sure outcome is 1 or 0.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`: the arithmetic of the scalars
* `s`: the setting
* `σ`: the strategy
* `ω`: its outcome
* `h`: the hypothesis that the law of `σ` is the point mass at `ω`
* `g`: the event

The result is `P_σ(g) = 1` if `g` holds at `ω`, and `0` otherwise. -/
theorem prob_of_pure (s : StratSetting K Str Ω) (σ : Str) (ω : Ω) (h : s.law σ = FinDist.pure ω)
    (g : Ω → Bool) : s.prob σ g = if g ω = true then 1 else 0 := by
  rw [prob, h]
  by_cases hg : g ω = true <;> simp [FinDist.filter, FinDist.pure, FinDist.mass, hg]

/-- with sure outcomes an event that some strategy brings about has capability 1.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `s`: the setting
* `out`: the outcome of each strategy
* `h`: the hypothesis that every listed strategy has the sure outcome `out σ`
* `g`: the event
* `σ`: a strategy
* `hσ`: the hypothesis that it is listed
* `hg`: the hypothesis that `g` holds at its outcome

The result is `p(g) = 1`. -/
theorem cap_eq_one_of_pure (s : StratSetting K Str Ω) (out : Str → Ω)
    (h : ∀ σ ∈ s.strats, s.law σ = FinDist.pure (out σ)) (g : Ω → Bool) (σ : Str)
    (hσ : σ ∈ s.strats) (hg : g (out σ) = true) : s.cap g = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨τ, hτ, h1⟩ := exists_cap_eq_prob s (List.ne_nil_of_mem hσ) g
    rw [h1, prob_of_pure s τ _ (h τ hτ)]
    split_ifs
    · exact le_rfl
    · exact zero_le_one
  · have h1 := prob_le_cap s g σ hσ
    rwa [prob_of_pure s σ _ (h σ hσ), ite_eq_left hg] at h1

omit [IsStrictOrderedRing K] in
/-- with sure outcomes an event that no strategy brings about has capability 0.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the scalars
* `s`: the setting
* `out`: the outcome of each strategy
* `h`: the hypothesis that every listed strategy has the sure outcome `out σ`
* `g`: the event
* `hg`: the hypothesis that `g` holds at the outcome of no listed strategy

The result is `p(g) = 0`. -/
theorem cap_eq_zero_of_pure (s : StratSetting K Str Ω) (out : Str → Ω)
    (h : ∀ σ ∈ s.strats, s.law σ = FinDist.pure (out σ)) (g : Ω → Bool)
    (hg : ∀ σ ∈ s.strats, ¬ g (out σ) = true) : s.cap g = 0 := by
  rcases eq_or_ne s.strats [] with h0 | h0
  · simp [cap, h0, maxD]
  · obtain ⟨τ, hτ, h1⟩ := exists_cap_eq_prob s h0 g
    rw [h1, prob_of_pure s τ _ (h τ hτ), ite_eq_right (hg τ hτ)]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **deterministic behaviours are independent under every pure strategy.**

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`: the arithmetic of the scalars
* `s`: the setting
* `out`: the outcome of each strategy
* `h`: the hypothesis that every listed strategy has the sure outcome `out σ`

The result is `CellsIndep s`. -/
theorem cellsIndep_of_pure (s : StratSetting K Str Ω) (out : Str → Ω)
    (h : ∀ σ ∈ s.strats, s.law σ = FinDist.pure (out σ)) : CellsIndep s := by
  intro σ hσ cs hcs
  have h1 := prob_of_pure s σ _ (h σ hσ)
  clear hcs
  rw [h1]
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, List.prod_cons, ← ih, h1 c]
    by_cases hc : c (out σ) = true <;> simp [hc]

end Pure

/-! ### Singleton cells -/

/-- the behaviours `0, …, m` as singleton cells.

* `m`: the number of behaviours is `m + 1`

The result is the list of the indicators of the single behaviours. -/
def singleCells (m : ℕ) : List (Fin (m + 1) → Bool) := (List.finRange (m + 1)).map fun j b => j == b

/-- the singleton cells are a partition.

* `m`: the number of behaviours is `m + 1`
* `b`: a behaviour

The result is that exactly one cell of `singleCells m` contains `b`. -/
theorem countP_singleCells (m : ℕ) (b : Fin (m + 1)) :
    (singleCells m).countP (fun c => c b) = 1 := by
  rw [singleCells, List.countP_map]
  exact List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange b)

/-- cells read through a behaviour map are a partition if they are one of the behaviours.

* `Ω`, `Bh`: the outcomes and the behaviours
* `β`: the behaviour map
* `part`: the cells of behaviours
* `h`: the hypothesis that exactly one of them contains each behaviour
* `ω`: an outcome

The result is that exactly one event of `cellsOf β part` holds at `ω`. -/
theorem countP_cellsOf {Bh : Type} (β : Ω → Bh) (part : List (Bh → Bool))
    (h : ∀ b, part.countP (fun c => c b) = 1) (ω : Ω) :
    (cellsOf β part).countP (fun c => c ω) = 1 := by
  rw [cellsOf, List.countP_map]
  exact h (β ω)

/-- a sum over the singleton cells is a sum over the behaviours.

* `V`: the values
* `[AddCommMonoid V]`: the sums of the values
* `m`: the number of behaviours is `m + 1`
* `f`: the summand, a function of the cell

The result is `∑_{c ∈ singleCells m} f c = ∑_j f {j}`. -/
theorem sum_singleCells {V : Type} [AddCommMonoid V] (m : ℕ) (f : (Fin (m + 1) → Bool) → V) :
    ((singleCells m).map f).sum = ∑ j : Fin (m + 1), f fun b => j == b := by
  rw [singleCells, List.map_map, Fin.sum_univ_def]
  rfl

/-- the sum over the joint cells of two robots.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `V`: the values
* `[AddCommMonoid V]`: the sums of the values
* `s`: the setting
* `l₁`, `l₂`: the two robots
* `h`: the hypothesis that these are the robots of `s`
* `g`: the summand, a function of the event

The result is `∑_{e ∈ jointCells s} g e = ∑_{d ∈ l₂} ∑_{c ∈ l₁} g (c ∧ d)`. -/
theorem sum_jointCells_pair {V : Type} [AddCommMonoid V] (s : StratSetting K Str Ω)
    (l₁ l₂ : List (Ω → Bool)) (h : s.robots = [l₁, l₂]) (g : (Ω → Bool) → V) :
    ((jointCells s).map g).sum
      = (l₂.map fun d => (l₁.map fun c => g fun ω => c ω && d ω).sum).sum := by
  rw [jointCells, h, sum_conjCells_cons, sum_conjCells_cons, sum_conjCells_nil]
  simp only [Bool.and_true]

/-! ### The command bottleneck -/

/-- **The command bottleneck** (the first example after Prop. 8): two deterministic robots have
`k = m + 1` behaviours each.  The overseer addresses one robot and chooses its behaviour; the other
robot shows its default behaviour 0.

* `K`: the scalars
* `[One K]`: the weight 1 of the sure outcomes
* `m`: the number of behaviours of each robot is `m + 1`

The result is a setting whose strategies are the pairs `(r, j)`: address the first robot (`false`)
or the second (`true`) and choose `j`.  The outcomes are the pairs of behaviours. -/
def bottleneck (K : Type) [One K] (m : ℕ) :
    StratSetting K (Bool × Fin (m + 1)) (Fin (m + 1) × Fin (m + 1)) where
  strats := [false, true].product (List.finRange (m + 1))
  law σ := FinDist.pure (if σ.1 = true then (0, σ.2) else (σ.2, 0))
  robots := [cellsOf Prod.fst (singleCells m), cellsOf Prod.snd (singleCells m)]

/-- every address and command is a listed strategy of the bottleneck.

* `K`: the scalars
* `[One K]`: the weight 1 of the sure outcomes
* `m`: the number of behaviours of each robot is `m + 1`
* `σ`: the strategy

The result is `σ ∈ (bottleneck K m).strats`. -/
theorem mem_bottleneck_strats [One K] (m : ℕ) (σ : Bool × Fin (m + 1)) :
    σ ∈ (bottleneck K m).strats := by
  obtain ⟨r, j⟩ := σ
  exact List.mem_product.2 ⟨by cases r <;> simp, List.mem_finRange j⟩

section BottleneckField

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the command bottleneck satisfies the laws of a setting.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `m`: the number of behaviours of each robot is `m + 1`

The result is `(bottleneck K m).WF`. -/
theorem bottleneck_wf (m : ℕ) : (bottleneck K m).WF where
  strats_ne := List.ne_nil_of_mem (mem_bottleneck_strats m (false, 0))
  law_prob _ _ := FinDist.isProb_pure _
  partition := by
    intro cells hc ω
    simp only [bottleneck, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact countP_cellsOf _ _ (countP_singleCells m) ω

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the behaviours of the bottleneck are independent under every pure strategy, although it is not
a product fleet.

* `K`: the scalars
* `[Field K]`: the arithmetic of the scalars
* `m`: the number of behaviours of each robot is `m + 1`

The result is `CellsIndep (bottleneck K m)`. -/
theorem cellsIndep_bottleneck (m : ℕ) : CellsIndep (bottleneck K m) :=
  cellsIndep_of_pure _ _ fun _ _ => rfl

/-- the attainment capabilities of the bottleneck: every behaviour of either robot can be brought
about for sure, and a pair of behaviours iff one of the two is the default.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `m`: the number of behaviours of each robot is `m + 1`
* `i`, `j`: a behaviour of the first and one of the second robot

The result is `p(b_1 = i) = 1`, `p(b_2 = j) = 1`, and `p(b = (i, j)) = 1` if `i = 0 ∨ j = 0` and `0`
otherwise. -/
theorem bottleneck_caps (m : ℕ) (i j : Fin (m + 1)) :
    ((bottleneck K m).attCap fun ω => i == ω.1) = 1 ∧
      ((bottleneck K m).attCap fun ω => j == ω.2) = 1 ∧
      ((bottleneck K m).attCap fun ω => i == ω.1 && j == ω.2)
        = if i = 0 ∨ j = 0 then 1 else 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact cap_eq_one_of_pure _ _ (fun _ _ => rfl) _ (false, i) (mem_bottleneck_strats m _)
      (by simp)
  · exact cap_eq_one_of_pure _ _ (fun _ _ => rfl) _ (true, j) (mem_bottleneck_strats m _)
      (by simp)
  · split_ifs with h
    · rcases h with rfl | rfl
      · exact cap_eq_one_of_pure _ _ (fun _ _ => rfl) _ (true, j) (mem_bottleneck_strats m _)
          (by simp)
      · exact cap_eq_one_of_pure _ _ (fun _ _ => rfl) _ (false, i) (mem_bottleneck_strats m _)
          (by simp)
    · refine cap_eq_zero_of_pure _ _ (fun _ _ => rfl) _ fun σ _ hσ => h ?_
      obtain ⟨r, l⟩ := σ
      cases r <;> simp at hσ
      · exact Or.inr hσ.2
      · exact Or.inl hσ.1

end BottleneckField

/-- **The values of the command bottleneck**, for `k = m + 1` behaviours of each robot and every
`ζ′₊ ≠ 0`: `S⁺_1 = S⁺_2 = log₂ k` and `S⁺_R = log₂(2k − 1)`.

* `ζp`: the parameter `ζ′₊`
* `hζ`: the hypothesis `ζ′₊ ≠ 0`
* `m`: the number of behaviours of each robot is `m + 1`, so that `2k − 1 = 2m + 1`

The result is these three values. -/
theorem bottleneck_values (ζp : ℝ) (hζ : ζp ≠ 0) (m : ℕ) :
    attSteer ζp (bottleneck ℝ m) 0 = Real.logb 2 (m + 1) ∧
      attSteer ζp (bottleneck ℝ m) 1 = Real.logb 2 (m + 1) ∧
      jointAttSteer ζp (bottleneck ℝ m) = Real.logb 2 (2 * m + 1) := by
  have h0 : ∑ _j : Fin (m + 1), (1 : ℝ) = m + 1 := by simp
  refine ⟨?_, ?_, ?_⟩
  · show Real.logb 2 (((cellsOf Prod.fst (singleCells m)).map (bottleneck ℝ m).attCap).map
      fun x => x ^ ζp).sum = _
    rw [cellsOf, List.map_map, List.map_map, sum_singleCells]
    refine congrArg _ ((Finset.sum_congr rfl fun j _ => ?_).trans h0)
    exact (congrArg (· ^ ζp) (bottleneck_caps m j j).1).trans (Real.one_rpow ζp)
  · show Real.logb 2 (((cellsOf Prod.snd (singleCells m)).map (bottleneck ℝ m).attCap).map
      fun x => x ^ ζp).sum = _
    rw [cellsOf, List.map_map, List.map_map, sum_singleCells]
    refine congrArg _ ((Finset.sum_congr rfl fun j _ => ?_).trans h0)
    exact (congrArg (· ^ ζp) (bottleneck_caps m j j).2.1).trans (Real.one_rpow ζp)
  · unfold jointAttSteer steerAtt
    rw [List.map_map, sum_jointCells_pair _ _ _ rfl, cellsOf, cellsOf, List.map_map,
      sum_singleCells]
    refine congrArg _ ?_
    have h1 : ∀ j i : Fin (m + 1),
        ((bottleneck ℝ m).attCap fun ω => i == ω.1 && j == ω.2) ^ ζp
          = if i = 0 ∨ j = 0 then 1 else 0 := by
      intro j i
      rw [(bottleneck_caps m i j).2.2]
      split_ifs
      · exact Real.one_rpow ζp
      · exact Real.zero_rpow hζ
    have h2 : ∀ j : Fin (m + 1), (∑ i : Fin (m + 1), if i = 0 ∨ j = 0 then (1 : ℝ) else 0)
        = if j = 0 then (m : ℝ) + 1 else 1 := by
      intro j
      by_cases hj : j = 0 <;> simp [hj]
    calc _ = ∑ j : Fin (m + 1), ∑ i : Fin (m + 1), if i = 0 ∨ j = 0 then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            show ((List.map (fun c => c ∘ Prod.fst) (singleCells m)).map _).sum = _
            rw [List.map_map, sum_singleCells]
            exact Finset.sum_congr rfl fun i _ => h1 j i
      _ = 2 * m + 1 := by
            simp only [h2]
            rw [Fin.sum_univ_succ]
            simp
            ring

/-- **The inequality of Prop. 8(b) is strict in the bottleneck iff `k ≥ 2`.**  The note states
`log₂(2k − 1) < 2 log₂ k` without the condition; for `k = 1` both sides are 0.

* `ζp`: the parameter `ζ′₊`
* `hζ`: the hypothesis `ζ′₊ ≠ 0`
* `m`: the number of behaviours of each robot is `k = m + 1`

The result is `S⁺_R < S⁺_1 + S⁺_2 ↔ 2 ≤ m + 1`. -/
theorem bottleneck_lt_iff (ζp : ℝ) (hζ : ζp ≠ 0) (m : ℕ) :
    jointAttSteer ζp (bottleneck ℝ m)
      < attSteer ζp (bottleneck ℝ m) 0 + attSteer ζp (bottleneck ℝ m) 1 ↔ 2 ≤ m + 1 := by
  obtain ⟨h1, h2, h3⟩ := bottleneck_values ζp hζ m
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [h1, h2, h3, ← Real.logb_mul (by positivity) (by positivity),
    Real.logb_lt_logb_iff one_lt_two (by positivity) (by positivity)]
  constructor
  · intro h
    by_contra h4
    have h5 : m = 0 := by omega
    subst h5
    norm_num at h
  · intro h
    have h4 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_succ_iff.1 h
    nlinarith

/-! ### The shared coin -/

/-- **The shared coin** (the second example after Prop. 8): robot 1 outputs a fair coin `b_1`, robot
2 outputs `b_2 = b_1 ⊕ x` for the overseer's command `x`.

* `K`: the scalars
* `[Field K]`: the arithmetic of the weights

The result is a setting whose strategies are the commands `x`, whose outcomes are the pairs
`(b_1, b_2)`, and whose robots have the singleton cells 0 (`false`) and 1 (`true`). -/
def sharedCoin (K : Type) [Field K] : StratSetting K Bool (Bool × Bool) where
  strats := [false, true]
  law x := ⟨[((false, x), 1 / 2), ((true, !x), 1 / 2)]⟩
  robots := [cellsOf Prod.fst [fun b => !b, fun b => b], cellsOf Prod.snd [fun b => !b, fun b => b]]

/-- the attainment functional on `n` equal capabilities.

* `ζp`: the parameter `ζ′₊`
* `n`: the number of cells
* `hn`: the hypothesis `n ≠ 0`
* `x`: the common capability
* `hx`: the hypothesis `0 < x`

The result is `steerAtt ζ′₊ (x, …, x) = log₂ n + ζ′₊ log₂ x`. -/
theorem steerAtt_replicate (ζp : ℝ) (n : ℕ) (hn : n ≠ 0) (x : ℝ) (hx : 0 < x) :
    steerAtt ζp (List.replicate n x) = Real.logb 2 n + ζp * Real.logb 2 x := by
  rw [steerAtt, List.map_replicate, List.sum_replicate, nsmul_eq_mul,
    Real.logb_mul (Nat.cast_ne_zero.2 hn) (Real.rpow_pos_of_pos hx _).ne',
    Real.logb_rpow_eq_mul_logb_of_pos hx]

section CoinField

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the shared coin satisfies the laws of a setting.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars

The result is `(sharedCoin K).WF`. -/
theorem sharedCoin_wf : (sharedCoin K).WF where
  strats_ne := by simp [sharedCoin]
  law_prob x _ := by
    refine ⟨fun p hp => ?_, ?_⟩
    · simp only [sharedCoin, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> positivity
    · simp only [sharedCoin, FinDist.mass, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]
      norm_num
  partition := by
    intro cells hc ω
    simp only [sharedCoin, List.mem_cons, List.not_mem_nil, or_false] at hc
    have h : ∀ b : Bool, [fun b : Bool => !b, fun b => b].countP (fun c => c b) = 1 := by decide
    rcases hc with rfl | rfl <;> exact countP_cellsOf _ _ h ω

/-- the attainment capabilities of the shared coin are all 1/2, for the cells of either robot and
for the joint cells.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars

The result is the three lists of capabilities. -/
theorem sharedCoin_caps :
    (((sharedCoin K).robots.getD 0 []).map (sharedCoin K).attCap) = List.replicate 2 (1 / 2) ∧
      (((sharedCoin K).robots.getD 1 []).map (sharedCoin K).attCap) = List.replicate 2 (1 / 2) ∧
      ((jointCells (sharedCoin K)).map (sharedCoin K).attCap) = List.replicate 4 (1 / 2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [sharedCoin, cellsOf, jointCells, conjCells, List.sections, attCap, cap, prob, maxD,
      FinDist.filter, FinDist.mass, List.replicate]

/-- **the behaviours of the shared coin are dependent**: under the command 0 both outputs are 0 with
probability 1/2, not 1/4.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars

The result is `¬ CellsIndep (sharedCoin K)`. -/
theorem not_cellsIndep_sharedCoin : ¬ CellsIndep (sharedCoin K) := by
  intro h
  have h1 := h false (by simp [sharedCoin])
    [(fun b => !b) ∘ Prod.fst, (fun b => !b) ∘ Prod.snd]
    (by simp [sharedCoin, cellsOf, List.sections])
  simp [sharedCoin, prob, FinDist.filter, FinDist.mass] at h1

end CoinField

/-- **The values of the shared coin**: `S⁺_1 = S⁺_2 = 1 − ζ′₊` and `S⁺_R = 2 − ζ′₊`.  For
`ζ′₊ = 1` these are 0, 0 and 1, for `ζ′₊ = 2` they are −1, −1 and 0, as in the note.

* `ζp`: the parameter `ζ′₊`

The result is these three values. -/
theorem sharedCoin_values (ζp : ℝ) :
    attSteer ζp (sharedCoin ℝ) 0 = 1 - ζp ∧ attSteer ζp (sharedCoin ℝ) 1 = 1 - ζp ∧
      jointAttSteer ζp (sharedCoin ℝ) = 2 - ζp := by
  obtain ⟨h1, h2, h3⟩ := sharedCoin_caps (K := ℝ)
  have h4 : Real.logb 2 (1 / 2) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
  have h5 : Real.logb 2 ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ (2 : ℝ) by norm_num, Real.logb_rpow two_pos (by norm_num)]
  have h6 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [attSteer, h1, steerAtt_replicate _ _ two_ne_zero _ (by norm_num), h4, h6]
    ring
  · rw [attSteer, h2, steerAtt_replicate _ _ two_ne_zero _ (by norm_num), h4, h6]
    ring
  · rw [jointAttSteer, h3, steerAtt_replicate _ _ four_ne_zero _ (by norm_num), h4, h5]
    ring

/-- **Without independence the bound of Prop. 8(b) fails, for every `ζ′₊ > 0`.**

* `ζp`: the parameter `ζ′₊`
* `hζ`: the hypothesis `0 < ζ′₊`

The result is `S⁺_1 + S⁺_2 < S⁺_R` in the shared coin. -/
theorem sharedCoin_not_le (ζp : ℝ) (hζ : 0 < ζp) :
    attSteer ζp (sharedCoin ℝ) 0 + attSteer ζp (sharedCoin ℝ) 1
      < jointAttSteer ζp (sharedCoin ℝ) := by
  obtain ⟨h1, h2, h3⟩ := sharedCoin_values ζp
  rw [h1, h2, h3]
  linarith

end Steerability

end SafeAgents
