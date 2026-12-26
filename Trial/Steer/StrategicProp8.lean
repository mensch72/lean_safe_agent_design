import Trial.Steer.StrategicProdLaw

/-!
# Trial: In a fleet of independent robots the joint attainment steerability is the sum

On a product fleet the joint attainment steerability S_R⁺ is the sum of the robots' S_r⁺.  The
definitions are those of `Trial/Steer/Strategic.lean`; the product law is in
`Trial/Steer/StrategicProdLaw.lean`.

* **Without logarithms** (`sum_jointCells_prod`; `prop8a_prod_count` for `ζ′₊ = n` natural):
  `2^(S_R⁺) = ∏_r 2^(S_r⁺)`.  The only hypothesis is that the probabilities of the cells are
  non-negative.
* **With logarithms** (`prop8a_prod_of_pos`): in addition the attainment sum `∑_c p(c)^ζ′₊` of
  every component must be positive.  By `attSum_pos_iff` this says that some listed strategy gives
  some cell of the robot a positive probability.  It cannot be dropped (`prop8a_prod_needs_pos`
  in `Trial/Steer/StrategicFreeRobot.lean`), because `log₂ 0 = 0` in Lean, where the note has −∞.
* **To which settings the form applies.**  To components that satisfy their laws
  (`StratSetting.WF`): this is `prop8a_prod`, the statement of the specification.  To the free
  robots with at least one behaviour (`prop8a_freeRobots`, `Trial/Steer/StrategicFreeRobot.lean`),
  which never satisfy `WF` (`freeRobot_not_wf`), because their cells do not cover the outcomes.
  In general to every setting whose laws are non-negative and give some cell a positive
  probability: the masses need not be 1, and the cells need neither be disjoint nor cover the
  outcomes.
-/

namespace SafeAgents

namespace Steerability

open StratSetting

variable {K : Type}

variable {Str Ω : Type}

/-! ### The capabilities of non-negative laws -/

section Field

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- under a non-negative law every event has a non-negative probability.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `s`: the setting
* `σ`: the strategy
* `h`: the hypothesis that the weights of the law of `σ` are `≥ 0`
* `g`: the event

The result is `0 ≤ P_σ(g)`. -/
theorem prob_nonneg_of_nonNeg (s : StratSetting K Str Ω) (σ : Str) (h : (s.law σ).NonNeg)
    (g : Ω → Bool) : 0 ≤ s.prob σ g := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  exact h p (List.mem_of_mem_filter hp)

omit [IsStrictOrderedRing K] in
/-- the capability of an event with non-negative probabilities is non-negative.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the scalars
* `s`: the setting
* `g`: the event
* `h`: the hypothesis `0 ≤ P_σ(g)` for every listed strategy `σ`

The result is `0 ≤ p(g)`. -/
theorem cap_nonneg_of_prob (s : StratSetting K Str Ω) (g : Ω → Bool)
    (h : ∀ σ ∈ s.strats, 0 ≤ s.prob σ g) : 0 ≤ s.cap g := by
  rcases eq_or_ne s.strats [] with h0 | h0
  · simp [cap, h0, maxD]
  · obtain ⟨σ, hσ, hx⟩ := List.mem_map.1
      (maxD_attained (0 : K) (s.strats.map fun σ => s.prob σ g) (by simpa using h0))
    unfold cap
    rw [← hx]
    exact h σ hσ

/-- in a setting that satisfies its laws, some cell of each robot has a positive probability.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws
* `cells`: the robot
* `hcells`: the hypothesis that `cells` is a robot of `s`

The result is a cell `c` of the robot and a listed strategy `σ` with `0 < P_σ(c)`. -/
theorem exists_prob_pos_of_wf (s : StratSetting K Str Ω) (hs : s.WF) (cells : List (Ω → Bool))
    (hcells : cells ∈ s.robots) : ∃ c ∈ cells, ∃ σ ∈ s.strats, 0 < s.prob σ c := by
  obtain ⟨σ, hσ⟩ := List.exists_mem_of_ne_nil _ hs.strats_ne
  obtain ⟨hn, hm⟩ := hs.law_prob σ hσ
  have h1 : ∃ p ∈ (s.law σ).entries, p.2 ≠ 0 := by
    by_contra h
    push Not at h
    refine one_ne_zero (hm.symm.trans (List.sum_eq_zero fun x hx => ?_) : (1 : K) = 0)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact h p hp
  obtain ⟨p, hp, hp0⟩ := h1
  obtain ⟨c, hc, hcp⟩ := List.countP_pos_iff.1
    (lt_of_lt_of_eq one_pos (hs.partition cells hcells p.1).symm)
  refine ⟨c, hc, σ, hσ, lt_of_lt_of_le (lt_of_le_of_ne (hn p hp) hp0.symm) ?_⟩
  refine List.single_le_sum (fun x hx => ?_) _
    (List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, hcp⟩, rfl⟩)
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  exact hn q (List.mem_of_mem_filter hq)

/-! ### Proposition 8(a) without logarithms -/

/-- **Prop. 8(a) without logarithms.**  On a product fleet the sum over the joint cells of a
multiplicative function of the attainment capabilities is the product over the components of the
sums over their cells.

* `K`: the scalars
* `L`: the values of the function, a commutative semiring
* `Str`, `Ω`: the strategies and the outcomes of the components
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[CommSemiring L]`: the arithmetic
* `f`: the function, for example `x ↦ x^ζ′₊`
* `h1`: the hypothesis `f 1 = 1`
* `hf`: the hypothesis that `f` is multiplicative on the non-negative scalars
* `ss`: the component settings, each read through its first robot
* `h0`: the hypothesis that the probabilities of the components' cells under their listed
  strategies are `≥ 0`

The result is `∑_{g ∈ jointCells (prod ss)} f(p(g)) = ∏_{s ∈ ss} ∑_{c cell of s} f(p_s(c))`. -/
theorem sum_jointCells_prod {L : Type} [CommSemiring L] (f : K → L) (h1 : f 1 = 1)
    (hf : ∀ x y, 0 ≤ x → 0 ≤ y → f (x * y) = f x * f y) (ss : List (StratSetting K Str Ω))
    (h0 : ∀ s ∈ ss, ∀ c ∈ s.robots.headD [], ∀ σ ∈ s.strats, 0 ≤ s.prob σ c) :
    ((jointCells (StratSetting.prod ss)).map fun g => f ((StratSetting.prod ss).attCap g)).sum
      = (ss.map fun s => ((s.robots.headD []).map fun c => f (s.attCap c)).sum).prod := by
  rw [jointCells_prod, List.map_map,
    ← sum_sections_prod (fun (s : StratSetting K Str Ω) c => f (s.attCap c))]
  refine congrArg List.sum (List.map_congr_left fun cs hcs => ?_)
  have hlen : cs.length = ss.length := by simpa using List.mem_sections_length hcs
  have hmem : ∀ p ∈ ss.zip cs, ∀ σ ∈ p.1.strats, 0 ≤ p.1.prob σ p.2 := fun p hp =>
    h0 p.1 (List.of_mem_zip hp).1 p.2 (mem_of_mem_zip_sections _ ss cs hcs p hp)
  have hprod : ∀ l : List K, (∀ x ∈ l, 0 ≤ x) → f l.prod = (l.map f).prod := by
    intro l
    induction l with
    | nil => intro _; simpa using h1
    | cons x l ih =>
      intro hl
      have hl' : ∀ y ∈ l, 0 ≤ y := fun y hy => hl y (by simp [hy])
      rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih hl',
        hf _ _ (hl x (by simp)) (List.prod_nonneg hl')]
  show f ((StratSetting.prod ss).cap (prodEvent cs)) = _
  rw [cap_prodEvent ss cs hlen hmem, hprod, List.map_zipWith]
  · rfl
  · intro x hx
    rw [← List.map_uncurry_zip_eq_zipWith] at hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact cap_nonneg_of_prob p.1 p.2 (hmem p hp)

/-- **Prop. 8(a) at count level** (`ζ′₊ = n` natural): `2^(S_R⁺)` of a product fleet is the
product of the components' `2^(S_r⁺)`.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of the components
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `n`: the natural exponent `ζ′₊`
* `ss`: the component settings, each read through its first robot
* `h0`: the hypothesis that the probabilities of the components' cells under their listed
  strategies are `≥ 0`

The result is `attCount n (p(g))_g = ∏_s attSteerCount n s 0`, with `g` over the joint cells of
`prod ss`. -/
theorem prop8a_prod_count (n : ℕ) (ss : List (StratSetting K Str Ω))
    (h0 : ∀ s ∈ ss, ∀ c ∈ s.robots.headD [], ∀ σ ∈ s.strats, 0 ≤ s.prob σ c) :
    attCount n ((jointCells (StratSetting.prod ss)).map (StratSetting.prod ss).attCap)
      = (ss.map fun s => attSteerCount n s 0).prod := by
  have h := sum_jointCells_prod (fun x : K => x ^ n) (one_pow n)
    (fun x y _ _ => mul_pow x y n) ss h0
  unfold attCount
  rw [List.map_map]
  refine h.trans (congrArg List.prod (List.map_congr_left fun s _ => ?_))
  unfold attSteerCount attCount
  rw [List.map_map]
  cases s.robots <;> rfl

end Field

/-! ### Proposition 8(a) with logarithms -/

/-- **when the attainment sum of a robot is positive**: exactly if some listed strategy gives some
cell of the robot a positive probability.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `ζp`: the parameter `ζ′₊`
* `hζ`: the hypothesis `ζ′₊ ≠ 0`
* `s`: the setting
* `cells`: the robot, a list of cells
* `h0`: the hypothesis that the probabilities of the cells under the listed strategies are `≥ 0`

The result is `0 < ∑_c p(c)^ζ′₊ ↔ ∃ c σ, 0 < P_σ(c)`, with `c` over the cells and `σ` over the
listed strategies. -/
theorem attSum_pos_iff (ζp : ℝ) (hζ : ζp ≠ 0) (s : StratSetting ℝ Str Ω) (cells : List (Ω → Bool))
    (h0 : ∀ c ∈ cells, ∀ σ ∈ s.strats, 0 ≤ s.prob σ c) :
    0 < (cells.map fun c => s.attCap c ^ ζp).sum ↔ ∃ c ∈ cells, ∃ σ ∈ s.strats, 0 < s.prob σ c := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    refine h.ne' (List.sum_eq_zero fun x hx => ?_)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    have hcap : s.attCap c = 0 := by
      refine le_antisymm ?_ (cap_nonneg_of_prob s c (h0 c hc))
      rcases eq_or_ne s.strats [] with h1 | h1
      · simp [attCap, cap, h1, maxD]
      · obtain ⟨σ, hσ, hx⟩ := List.mem_map.1
          (maxD_attained (0 : ℝ) (s.strats.map fun σ => s.prob σ c) (by simpa using h1))
        unfold attCap cap
        rw [← hx]
        exact hne c hc σ hσ
    show s.attCap c ^ ζp = 0
    rw [hcap, Real.zero_rpow hζ]
  · rintro ⟨c, hc, σ, hσ, hpos⟩
    have hcap : 0 < s.attCap c :=
      lt_of_lt_of_le hpos (member_le_maxD _ _ _ (List.mem_map.2 ⟨σ, hσ, rfl⟩))
    refine lt_of_lt_of_le (Real.rpow_pos_of_pos hcap ζp)
      (List.single_le_sum (fun x hx => ?_) _ (List.mem_map.2 ⟨c, hc, rfl⟩))
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hx
    exact Real.rpow_nonneg (cap_nonneg_of_prob s c' (h0 c' hc')) ζp

/-- **Prop. 8(a) under the hypotheses that its proof uses**: S_R⁺ of a product fleet is the sum of
the robots' S_r⁺.

* `Str`, `Ω`: the strategies and the outcomes of the components
* `ζp`: the parameter `ζ′₊`, any real number
* `ss`: the component settings, each read through its first robot
* `h0`: the hypothesis that the probabilities of the components' cells under their listed
  strategies are `≥ 0`
* `hpos`: the hypothesis that the attainment sum of every component is positive; for `ζ′₊ ≠ 0`
  this says that some listed strategy gives some cell a positive probability (`attSum_pos_iff`),
  so that the component has a strategy and a cell

The result is `jointAttSteer ζ′₊ (prod ss) = ∑_s attSteer ζ′₊ s 0`.

The form applies to all components that satisfy `StratSetting.WF` (`prop8a_prod`), and beyond them
to settings whose cells do not cover the outcomes, whose cells overlap, or whose laws are
non-negative with another mass than 1.  The free robots with at least one behaviour are of the
first kind (`prop8a_freeRobots` in `Trial/Steer/StrategicFreeRobot.lean`). -/
theorem prop8a_prod_of_pos (ζp : ℝ) (ss : List (StratSetting ℝ Str Ω))
    (h0 : ∀ s ∈ ss, ∀ c ∈ s.robots.headD [], ∀ σ ∈ s.strats, 0 ≤ s.prob σ c)
    (hpos : ∀ s ∈ ss, 0 < ((s.robots.headD []).map fun c => s.attCap c ^ ζp).sum) :
    jointAttSteer ζp (StratSetting.prod ss) = (ss.map fun s => attSteer ζp s 0).sum := by
  have h := sum_jointCells_prod (fun x : ℝ => x ^ ζp) (Real.one_rpow ζp)
    (fun x y hx hy => Real.mul_rpow hx hy) ss h0
  have hlog : ∀ l : List (StratSetting ℝ Str Ω),
      (∀ s ∈ l, 0 < ((s.robots.headD []).map fun c => s.attCap c ^ ζp).sum) →
      0 < (l.map fun s => ((s.robots.headD []).map fun c => s.attCap c ^ ζp).sum).prod ∧
      Real.logb 2 (l.map fun s => ((s.robots.headD []).map fun c => s.attCap c ^ ζp).sum).prod
        = (l.map fun s => attSteer ζp s 0).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons s l ih =>
      intro hl
      obtain ⟨h1, h2⟩ := ih fun t ht => hl t (by simp [ht])
      have hs := hl s (by simp)
      refine ⟨by rw [List.map_cons, List.prod_cons]; exact mul_pos hs h1, ?_⟩
      rw [List.map_cons, List.prod_cons, Real.logb_mul hs.ne' h1.ne', h2, List.map_cons,
        List.sum_cons]
      congr 1
      unfold attSteer steerAtt
      rw [List.map_map]
      cases s.robots <;> rfl
  unfold jointAttSteer steerAtt
  rw [List.map_map]
  exact (congrArg (Real.logb 2) h).trans (hlog ss hpos).2

/-- **Prop. 8(a)** on product fleets, entering only as a lemma of Prop. 7(b) (question C30):
S_R⁺ is the sum of the robots' S_r⁺.

* `Str`, `Ω`: the strategies and the outcomes of the components
* `ζp`: the parameter `ζ′₊`
* `hζ`: the hypothesis `0 < ζ′₊`
* `ss`: the component settings
* `hss`: the hypothesis that every component satisfies its laws and has one robot

The result is `jointAttSteer ζ′₊ (prod ss) = ∑_s attSteer ζ′₊ s 0`. -/
theorem prop8a_prod (ζp : ℝ) (hζ : 0 < ζp) (ss : List (StratSetting ℝ Str Ω))
    (hss : ∀ s ∈ ss, s.WF ∧ s.robots.length = 1) :
    jointAttSteer ζp (StratSetting.prod ss) = (ss.map fun s => attSteer ζp s 0).sum := by
  have h0 : ∀ s ∈ ss, ∀ c ∈ s.robots.headD [], ∀ σ ∈ s.strats, 0 ≤ s.prob σ c :=
    fun s hs c _ σ hσ => prob_nonneg_of_nonNeg s σ ((hss s hs).1.law_prob σ hσ).1 c
  refine prop8a_prod_of_pos ζp ss h0 fun s hs =>
    (attSum_pos_iff ζp hζ.ne' s _ (h0 s hs)).2 (exists_prob_pos_of_wf s (hss s hs).1 _ ?_)
  have h1 := (hss s hs).2
  cases hr : s.robots with
  | nil => simp [hr] at h1
  | cons a l => simp

end Steerability

end SafeAgents
