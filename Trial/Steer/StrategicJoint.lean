import Trial.Steer.StrategicIndep

/-!
# Trial: Attainment steerability of a fleet as a whole, against that of its robots

Joint and individual attainment steerability on a setting that need not be a product fleet.  The
definitions are those of `Trial/Steer/Strategic.lean`; part (a) of the proposition is in
`Trial/Steer/StrategicProp8.lean`, the examples after it in `Trial/Steer/StrategicJointEx.lean`.

* **Part (b)** (`prop8b`; `prop8b_count` without logarithms): if the behaviours are independent
  under every pure strategy (`CellsIndep`, `Trial/Steer/StrategicIndep.lean`), then
  `S⁺_R ≤ ∑_r S⁺_r` for every `ζ′₊ > 0`.
* **Part (c)** (`prop8c`; `prop8c_count` without logarithms): `S⁺_r ≥ 0` and `S⁺_R ≥ S⁺_r` for
  every robot, without independence.  The note states this for `ζ′₊ = 1`; it holds for all
  `0 < ζ′₊ ≤ 1`, and for no `ζ′₊ > 1` (`prop8c_iff` in `Trial/Steer/StrategicJointEx.lean`).
* **Equality in (c)** (`prop8c_eq_zero_iff`): at `ζ′₊ = 1`, `S⁺_r = 0` iff robot `r` is open-loop at
  the resolution of its cells (the text after equation (15) of the note).

All statements assume the laws of a setting only at the outcomes that occur
(`StratSetting.WFSupp`, `Trial/Steer/StrategicSupp.lean`), so they cover product fleets.
-/

namespace SafeAgents

namespace Steerability

open StratSetting

variable {K : Type}

variable {Str Ω : Type}

section Field

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Proposition 8(b) -/

/-- under independence the capability of a conjunction of cells is at most the product of their
capabilities.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `hi`: the hypothesis that the cells are independent under every listed strategy
* `cs`: the choice of one cell of each robot
* `hcs`: the hypothesis that it is one

The result is `p(⋂_r c_r) ≤ ∏_r p(c_r)`. -/
theorem cap_conj_le_prod (s : StratSetting K Str Ω) (hs : s.WFSupp) (hi : CellsIndep s)
    (cs : List (Ω → Bool)) (hcs : cs ∈ s.robots.sections) :
    s.cap (fun ω => cs.all fun c => c ω) ≤ (cs.map s.cap).prod := by
  obtain ⟨σ, hσ, h⟩ := exists_cap_eq_prob s hs.strats_ne fun ω => cs.all fun c => c ω
  rw [h, hi σ hσ cs hcs]
  exact List.prod_map_le_prod_map₀ _ _
    (fun c _ => prob_nonneg_of_nonNeg s σ (hs.law_prob σ hσ).1 c) fun c _ => prob_le_cap s c σ hσ

/-- the sum over the joint cells of a monotone multiplicative function of the capability is at most
the product of the robots' sums, under independence.

* `K`, `L`: the scalars and the values of the function
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `[CommSemiring L]`, `[PartialOrder L]`, `[IsOrderedRing L]`: the ordered semiring of the values
* `f`: the function; the note has `x ↦ x^ζ′₊`
* `h1`: the hypothesis `f 1 = 1`
* `hf`: the hypothesis `f (x y) = f x · f y` for `x, y ≥ 0`
* `hm`: the hypothesis `f x ≤ f y` for `0 ≤ x ≤ y`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `hi`: the hypothesis that the cells are independent under every listed strategy

The result is `∑_{g ∈ jointCells s} f(p(g)) ≤ ∏_r ∑_{c cell of r} f(p(c))`. -/
theorem sum_jointCells_le_prod {L : Type} [CommSemiring L] [PartialOrder L] [IsOrderedRing L]
    (f : K → L) (h1 : f 1 = 1) (hf : ∀ x y, 0 ≤ x → 0 ≤ y → f (x * y) = f x * f y)
    (hm : ∀ x y, 0 ≤ x → x ≤ y → f x ≤ f y) (s : StratSetting K Str Ω) (hs : s.WFSupp)
    (hi : CellsIndep s) :
    ((jointCells s).map fun g => f (s.attCap g)).sum
      ≤ (s.robots.map fun cells => (cells.map fun c => f (s.attCap c)).sum).prod := by
  have h0 : ∀ g, 0 ≤ s.cap g := fun g => cap_nonneg_of_prob s g fun σ hσ =>
    prob_nonneg_of_nonNeg s σ (hs.law_prob σ hσ).1 g
  rw [← sum_sections_map_prod fun c => f (s.attCap c), jointCells, conjCells, List.map_map]
  refine List.sum_le_sum fun cs hcs => ?_
  have h2 := map_list_prod_of_nonneg f h1 hf (cs.map s.cap) fun x hx => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    exact h0 c
  rw [List.map_map] at h2
  exact (hm _ _ (h0 _) (cap_conj_le_prod s hs hi cs hcs)).trans h2.le

/-- **Prop. 8(b) without logarithms**, for `ζ′₊ = n` natural: if the behaviours are independent
under every pure strategy, then `2^(S⁺_R) ≤ ∏_r 2^(S⁺_r)`.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `n`: the natural exponent `ζ′₊`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `hi`: the hypothesis that the cells are independent under every listed strategy

The result is `∑_g p(g)^n ≤ ∏_r ∑_c p(c)^n`, with `g` over the joint cells and `c` over the cells of
robot `r`. -/
theorem prop8b_count (n : ℕ) (s : StratSetting K Str Ω) (hs : s.WFSupp) (hi : CellsIndep s) :
    attCount n ((jointCells s).map s.attCap)
      ≤ (s.robots.map fun cells => attCount n (cells.map s.attCap)).prod := by
  have h := sum_jointCells_le_prod (fun x : K => x ^ n) (one_pow n)
    (fun x y _ _ => mul_pow x y n) (fun x y hx hxy => pow_le_pow_left₀ hx hxy n) s hs hi
  simp only [attCount, List.map_map]
  exact h

/-! ### Proposition 8(c) -/

/-- **the attainment sum of one robot is at most that of the fleet**, for a monotone function of the
capabilities that is subadditive on lists.

* `K`, `L`: the scalars and the values of the function
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `[AddCommMonoid L]`, `[PartialOrder L]`, `[IsOrderedAddMonoid L]`: the ordered sums of the values
* `f`: the function; the note has the identity
* `hm`: the hypothesis `f x ≤ f y` for `0 ≤ x ≤ y`
* `hsub`: the hypothesis `f (∑ x) ≤ ∑ f x` on lists of non-negative scalars
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `cells`: a robot
* `hc`: the hypothesis that it is a robot of `s`

The result is `∑_{c ∈ cells} f(p(c)) ≤ ∑_{g ∈ jointCells s} f(p(g))`. -/
theorem sum_cells_le_sum_jointCells {L : Type} [AddCommMonoid L] [PartialOrder L]
    [IsOrderedAddMonoid L] (f : K → L) (hm : ∀ x y, 0 ≤ x → x ≤ y → f x ≤ f y)
    (hsub : ∀ l : List K, (∀ x ∈ l, 0 ≤ x) → f l.sum ≤ (l.map f).sum)
    (s : StratSetting K Str Ω) (hs : s.WFSupp) (cells : List (Ω → Bool)) (hc : cells ∈ s.robots) :
    (cells.map fun c => f (s.attCap c)).sum
      ≤ ((jointCells s).map fun g => f (s.attCap g)).sum := by
  have h0 : ∀ g, 0 ≤ s.cap g := fun g => cap_nonneg_of_prob s g fun σ hσ =>
    prob_nonneg_of_nonNeg s σ (hs.law_prob σ hσ).1 g
  obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem hc
  have hperm : s.robots.Perm (cells :: (L₁ ++ L₂)) := hL ▸ List.perm_middle
  rw [jointCells, sum_conjCells_perm hperm, sum_conjCells_cons, sum_map_sum_comm]
  refine List.sum_le_sum fun c _ => ?_
  obtain ⟨σ, hσ, h⟩ := exists_cap_eq_prob s hs.strats_ne c
  have hE : ∀ ω, (s.law σ).Charges ω → (conjCells (L₁ ++ L₂)).countP (fun e => e ω) = 1 :=
    fun ω hω => countP_conjCells _ ω fun l hl =>
      hs.partition l (hperm.mem_iff.2 (List.mem_cons_of_mem _ hl)) σ hσ ω hω
  have h1 : s.cap c ≤ ((conjCells (L₁ ++ L₂)).map fun e => s.cap fun ω => c ω && e ω).sum := by
    rw [h, StratSetting.prob, ← sum_mass_filter_partition (s.law σ) _ hE c]
    exact List.sum_le_sum fun e _ => prob_le_cap s (fun ω => c ω && e ω) σ hσ
  refine (hm _ _ (h0 c) h1).trans ((hsub _ fun x hx => ?_).trans (le_of_eq ?_))
  · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
    exact h0 _
  · rw [List.map_map]
    rfl

/-- the capabilities of the cells of a robot add up to at least 1.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `cells`: a robot
* `hc`: the hypothesis that it is a robot of `s`

The result is `1 ≤ ∑_{c ∈ cells} p(c)`. -/
theorem one_le_sum_attCap (s : StratSetting K Str Ω) (hs : s.WFSupp) (cells : List (Ω → Bool))
    (hc : cells ∈ s.robots) : 1 ≤ (cells.map s.attCap).sum := by
  obtain ⟨σ, hσ⟩ := List.exists_mem_of_ne_nil _ hs.strats_ne
  rw [← (hs.law_prob σ hσ).2, ← sum_prob_partition s σ cells (hs.partition cells hc σ hσ)]
  exact List.sum_le_sum fun c _ => prob_le_cap s c σ hσ

/-- the count-level attainment steerability of a robot for `ζ′₊ = 1` is the sum of its capabilities.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the scalars
* `s`: the setting
* `i`: the index of the robot

The result is `attSteerCount 1 s i = ∑_c p(c)`. -/
theorem attSteerCount_one {K : Type} [Field K] [LinearOrder K] (s : StratSetting K Str Ω)
    (i : ℕ) : attSteerCount 1 s i = ((s.robots.getD i []).map s.attCap).sum := by
  simp [attSteerCount, attCount, Function.comp_def]

/-- **Prop. 8(c) without logarithms**, `ζ′₊ = 1`: for every robot `2^(S⁺_r) ≥ 1` and
`2^(S⁺_R) ≥ 2^(S⁺_r)`.  No independence is assumed.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot
* `hi`: the hypothesis that `s` has a robot `i`

The result is `1 ≤ ∑_c p(c) ≤ ∑_g p(g)`, with `c` over the cells of robot `i` and `g` over the joint
cells. -/
theorem prop8c_count (s : StratSetting K Str Ω) (hs : s.WFSupp) (i : ℕ) (hi : i < s.robots.length) :
    1 ≤ attSteerCount 1 s i ∧ attSteerCount 1 s i ≤ attCount 1 ((jointCells s).map s.attCap) := by
  have hc := getD_mem_of_lt_length s.robots [] i hi
  rw [attSteerCount_one]
  refine ⟨one_le_sum_attCap s hs _ hc, ?_⟩
  have h := sum_cells_le_sum_jointCells (fun x : K => x) (fun x y _ h => h)
    (fun l _ => by simp) s hs _ hc
  simpa only [attCount, List.map_map, Function.comp_def, pow_one] using h

/-- **Equality in Prop. 8(c) without logarithms**: `2^(S⁺_r) = 1` at `ζ′₊ = 1` iff robot `r` is
open-loop at the resolution of its cells.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot
* `hi`: the hypothesis that `s` has a robot `i`

The result is `∑_c p(c) = 1 ↔ OpenLoop s i`. -/
theorem prop8c_count_eq_one_iff (s : StratSetting K Str Ω) (hs : s.WFSupp) (i : ℕ)
    (hi : i < s.robots.length) : attSteerCount 1 s i = 1 ↔ OpenLoop s i := by
  have hc := getD_mem_of_lt_length s.robots [] i hi
  have h1 : ∀ σ ∈ s.strats, ((s.robots.getD i []).map (s.prob σ)).sum = 1 := fun σ hσ => by
    rw [sum_prob_partition s σ _ (hs.partition _ hc σ hσ), (hs.law_prob σ hσ).2]
  rw [attSteerCount_one]
  constructor
  · intro h
    have h2 : ∀ c ∈ s.robots.getD i [], ∀ σ ∈ s.strats, s.prob σ c = s.cap c := fun c hcc σ hσ =>
      eq_of_sum_map_le _ (s.prob σ) s.cap (fun c' _ => prob_le_cap s c' σ hσ)
        (h.trans (h1 σ hσ).symm).le c hcc
    exact fun c hcc σ hσ τ hτ => (h2 c hcc σ hσ).trans (h2 c hcc τ hτ).symm
  · intro h
    obtain ⟨σ, hσ⟩ := List.exists_mem_of_ne_nil _ hs.strats_ne
    rw [← h1 σ hσ]
    refine congrArg List.sum (List.map_congr_left fun c hcc => ?_)
    obtain ⟨τ, hτ, h2⟩ := exists_cap_eq_prob s hs.strats_ne c
    exact h2.trans (h c hcc τ hτ σ hσ)

end Field

/-! ### Proposition 8(b), (c) with logarithms -/

/-- the logarithm of a product of positive factors is the sum of the logarithms.

* `A`: the indices
* `l`: the list of indices
* `f`: the factors
* `h`: the hypothesis that the factors are positive

The result is `log₂ ∏_a f a = ∑_a log₂ (f a)`. -/
theorem logb_prod_map {A : Type} (l : List A) (f : A → ℝ) (h : ∀ a ∈ l, 0 < f a) :
    Real.logb 2 (l.map f).prod = (l.map fun a => Real.logb 2 (f a)).sum := by
  have h1 := steerInf_eq_steerInfCount (l.map f) fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact h a ha
  rw [steerInf, List.map_map] at h1
  exact h1.symm

/-- in a setting that satisfies its laws at the outcomes that occur, the attainment sums of every
robot and of the fleet are positive.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `ζp`: the parameter `ζ′₊`
* `hζ`: the hypothesis `ζ′₊ ≠ 0`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur

The result is `0 < ∑_c p(c)^ζ′₊` for the cells of every robot and for the joint cells. -/
theorem attSum_pos_of_wfSupp (ζp : ℝ) (hζ : ζp ≠ 0) (s : StratSetting ℝ Str Ω) (hs : s.WFSupp) :
    (∀ cells ∈ s.robots, 0 < (cells.map fun c => s.attCap c ^ ζp).sum) ∧
      0 < ((jointCells s).map fun g => s.attCap g ^ ζp).sum := by
  have h : ∀ t : StratSetting ℝ Str Ω, t.WFSupp → ∀ cells ∈ t.robots,
      0 < (cells.map fun c => t.attCap c ^ ζp).sum := fun t ht cells hc =>
    (attSum_pos_iff ζp hζ t cells fun c _ σ hσ =>
      prob_nonneg_of_nonNeg t σ (ht.law_prob σ hσ).1 c).2 (exists_prob_pos_of_wfSupp t ht cells hc)
  refine ⟨h s hs, ?_⟩
  exact h (coalition s [s.robots]) (wfSupp_coalition s hs _ fun b hb cells hc => by
    rw [List.mem_singleton.1 hb] at hc; exact hc) _ (by simp [coalition, jointCells])

/-- **Proposition 8(b)**: if under every pure strategy the behaviours of the robots are independent
(`CellsIndep`), then `S⁺_R ≤ ∑_r S⁺_r` for all `ζ′₊ > 0`.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `ζp`: the parameter `ζ′₊`
* `hζ`: the hypothesis `0 < ζ′₊`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `hi`: the hypothesis that the cells are independent under every listed strategy

The result is `jointAttSteer ζ′₊ s ≤ ∑_r S⁺_r`, where the summand of a robot, a list `cells`, is
`steerAtt ζ′₊ [p(c) | c ∈ cells]`; that of robot `i` is `attSteer ζ′₊ s i`. -/
theorem prop8b (ζp : ℝ) (hζ : 0 < ζp) (s : StratSetting ℝ Str Ω) (hs : s.WFSupp)
    (hi : CellsIndep s) :
    jointAttSteer ζp s ≤ (s.robots.map fun cells => steerAtt ζp (cells.map s.attCap)).sum := by
  obtain ⟨h1, h2⟩ := attSum_pos_of_wfSupp ζp hζ.ne' s hs
  have h := sum_jointCells_le_prod (fun x : ℝ => x ^ ζp) (Real.one_rpow ζp)
    (fun x y hx hy => Real.mul_rpow hx hy) (fun x y hx hxy => Real.rpow_le_rpow hx hxy hζ.le)
    s hs hi
  have h3 := Real.logb_le_logb_of_le one_lt_two h2 h
  rw [logb_prod_map _ _ h1] at h3
  simp only [jointAttSteer, steerAtt, List.map_map]
  exact h3

/-- **Proposition 8(c)**, for all `0 < ζ′₊ ≤ 1` (the note: `ζ′₊ = 1`): `S⁺_r ≥ 0` and
`S⁺_R ≥ S⁺_r` for every robot `r`, hence `S⁺_R ≥ max_r S⁺_r`.  No independence is assumed.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `ζp`: the parameter `ζ′₊`
* `h0`, `h1`: the hypotheses `0 < ζ′₊` and `ζ′₊ ≤ 1`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot
* `hi`: the hypothesis that `s` has a robot `i`

The result is `0 ≤ attSteer ζ′₊ s i ≤ jointAttSteer ζ′₊ s`. -/
theorem prop8c (ζp : ℝ) (h0 : 0 < ζp) (h1 : ζp ≤ 1) (s : StratSetting ℝ Str Ω) (hs : s.WFSupp)
    (i : ℕ) (hi : i < s.robots.length) :
    0 ≤ attSteer ζp s i ∧ attSteer ζp s i ≤ jointAttSteer ζp s := by
  have hc := getD_mem_of_lt_length s.robots [] i hi
  have hn : ∀ x ∈ (s.robots.getD i []).map s.attCap, 0 ≤ x := fun x hx => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    exact cap_nonneg_of_prob s c fun σ hσ => prob_nonneg_of_nonNeg s σ (hs.law_prob σ hσ).1 c
  have h2 := (Real.one_le_rpow (one_le_sum_attCap s hs _ hc) h0.le).trans
    (rpow_list_sum_le ζp h0 h1 _ hn)
  have h3 := sum_cells_le_sum_jointCells (fun x : ℝ => x ^ ζp)
    (fun x y hx hxy => Real.rpow_le_rpow hx hxy h0.le) (rpow_list_sum_le ζp h0 h1) s hs _ hc
  refine ⟨Real.logb_nonneg one_lt_two h2, ?_⟩
  simp only [attSteer, jointAttSteer, steerAtt]
  refine Real.logb_le_logb_of_le one_lt_two (one_pos.trans_le h2) ?_
  simpa only [List.map_map, Function.comp_def] using h3

/-- **Equality in Prop. 8(c)** (the text after equation (15) of the note): at `ζ′₊ = 1` the
attainment steerability of a robot vanishes iff the robot is open-loop at the resolution of its
cells.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot
* `hi`: the hypothesis that `s` has a robot `i`

The result is `attSteer 1 s i = 0 ↔ OpenLoop s i`. -/
theorem prop8c_eq_zero_iff (s : StratSetting ℝ Str Ω) (hs : s.WFSupp) (i : ℕ)
    (hi : i < s.robots.length) : attSteer 1 s i = 0 ↔ OpenLoop s i := by
  have h := attSteer_eq_attSteerCount 1 s i
  rw [Nat.cast_one] at h
  rw [h, ← prop8c_count_eq_one_iff s hs i hi]
  constructor
  · exact Real.eq_one_of_pos_of_logb_eq_zero one_lt_two
      (one_pos.trans_le (prop8c_count s hs i hi).1)
  · intro h1
    rw [h1, Real.logb_one]

end Steerability

end SafeAgents
