import Trial.Steer.StrategicJointPrevProd

/-!
# Trial: Proposition 9(c) of the steerability note, the value of the simultaneous goals (task 4.5)

`S^∧_R`, the steerability functional on the simultaneous prevention goals (`simSteer`,
`Trial/Steer/StrategicJointPrev.lean`), on product fleets and under independent behaviours.

* **Product fleets**: `S^∧_R = −ζ′ log₂(1 + ∏_r (k_r + D_r) − ∏_r k_r)` (`prop9c_prod`;
  `prop9c_prod_count` without logarithms).
* **The limit `ζ′ → 0`**: `S^∧_R = ∑_r S_r` on product fleets, for the limit form `steerMin`
  (`prop9c_min_prod`) and as a statement on the limits (`prop9c_limit_prod`).  If under every pure
  strategy the behaviours are independent, then `S^∧_R ≤ ∑_r S_r` (`prop9c_min_indep`).
* **More than the note claims**: under independence `S^∧_R ≤ ∑_r S_r` holds for every `ζ′ > 0`
  (`prop9c_indep`; `prop9c_indep_count` without logarithms), as `S⁺_R ≤ ∑_r S⁺_r` in
  Proposition 8(b).
* **The robots of a product fleet** have the values of their components (`steerR_prod`).
-/

namespace SafeAgents

namespace Steerability

open StratSetting Filter Topology

variable {K : Type}

variable {Str Ω : Type}

/-! ### Two sums -/

/-- a sum of terms `f a − 1`.

* `A`, `L`: the indices and the values
* `[Ring L]`: the arithmetic of the values
* `l`: the list of indices
* `f`: the function

The result is `∑_a (f a − 1) = ∑_a f a − l.length`. -/
theorem sum_map_sub_one_ring {A L : Type} [Ring L] (l : List A) (f : A → L) :
    (l.map fun a => f a - 1).sum = (l.map f).sum - (l.length : L) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    abel

section Field

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the deficits of the robots and that of the simultaneous goals in a product fleet, as numbers.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `A`: the robots
* `l`: the list of the robots
* `k`: the numbers of cells
* `D`: the deficits
* `hk`: the hypothesis `1 ≤ k_r`
* `hD`: the hypothesis `0 ≤ D_r`

The result is `∏_r (1 + D_r) ≤ 1 + ∏_r (k_r + D_r) − ∏_r k_r`. -/
theorem prod_one_add_le_sim {A : Type} (l : List A) (k D : A → K) (hk : ∀ a ∈ l, 1 ≤ k a)
    (hD : ∀ a ∈ l, 0 ≤ D a) :
    (l.map fun a => 1 + D a).prod ≤ 1 + (l.map fun a => k a + D a).prod - (l.map k).prod := by
  have key : 1 ≤ (l.map k).prod ∧ (l.map k).prod ≤ (l.map fun a => k a + D a).prod ∧
      (l.map fun a => 1 + D a).prod
        ≤ 1 + (l.map fun a => k a + D a).prod - (l.map k).prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨h1, h2, h3⟩ := ih (fun b hb => hk b (by simp [hb])) fun b hb => hD b (by simp [hb])
      have h4 := hk a (by simp)
      have h5 := hD a (by simp)
      simp only [List.map_cons, List.prod_cons]
      generalize (l.map k).prod = Q at *
      generalize (l.map fun a => k a + D a).prod = P at *
      generalize (l.map fun a => 1 + D a).prod = R at *
      refine ⟨one_le_mul_of_one_le_of_one_le h4 h1,
        mul_le_mul (le_add_of_nonneg_right h5) h2 (by linarith) (by linarith), ?_⟩
      have h6 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : K) ≤ 1 + D a)
      have h7 := mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h2)
      have h8 := mul_nonneg h5 (sub_nonneg.2 h1)
      linarith
  exact key.2.2

/-! ### The deficit of the simultaneous goals -/

/-- **the deficit of the simultaneous goals in a product fleet** is `∏_r (k_r + D_r) − ∏_r k_r`, for
any function `e` that is multiplicative on the non-negative scalars.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of the components
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `e`: the function; the note has `e(x) = 1 + d(x) = x^(−1/ζ′)`
* `h1`: the hypothesis `e 1 = 1`
* `hm`: the hypothesis `e (x y) = e x · e y` for `x, y ≥ 0`
* `ss`: the component settings
* `hss`: the hypothesis that each satisfies its laws at the outcomes that occur and has one robot

The result is that equation, with `D_r = ∑_c (e(q(c)) − 1)`. -/
theorem sum_sim_deficit_prod (e : K → K) (h1 : e 1 = 1)
    (hm : ∀ x y, 0 ≤ x → 0 ≤ y → e (x * y) = e x * e y) (ss : List (StratSetting K Str Ω))
    (hss : ∀ s ∈ ss, s.WFSupp ∧ s.robots.length = 1) :
    ((simGoals (StratSetting.prod ss)).map fun g => e ((StratSetting.prod ss).cap g) - 1).sum
      = (ss.map fun s => ((s.robots.headD []).length : K)
          + ((s.robots.headD []).map fun c => e (s.prevCap c) - 1).sum).prod
        - (ss.map fun s => ((s.robots.headD []).length : K)).prod := by
  rw [simGoals, robots_prod, sections_mapIdx_map, List.map_map, List.map_map]
  have h2 : ∀ cs ∈ (ss.map fun s => s.robots.headD []).sections,
      e ((StratSetting.prod ss).cap fun ω => (cs.mapIdx coordCell).all fun c => !c ω)
        = (List.zipWith (fun s c => e (s.prevCap c)) ss cs).prod := by
    intro cs hcs
    rw [prop9c_cap_prod ss hss cs hcs, map_list_prod_of_nonneg e h1 hm, List.map_zipWith]
    intro x hx
    rw [← List.map_uncurry_zip_eq_zipWith] at hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact (cap_mem_unit p.1 (hss p.1 (List.of_mem_zip hp).1).1 _).1
  have h3 : ((ss.map fun s => s.robots.headD []).sections.length : K)
      = (ss.map fun s => ((s.robots.headD []).length : K)).prod := by
    have h := length_conjCells (ss.map fun s => s.robots.headD [])
    rw [conjCells, List.length_map, List.map_map] at h
    rw [h, Nat.cast_list_prod, List.map_map]
    rfl
  calc _ = ((ss.map fun s => s.robots.headD []).sections.map fun cs =>
        (List.zipWith (fun s c => e (s.prevCap c)) ss cs).prod - 1).sum :=
        congrArg List.sum (List.map_congr_left fun cs hcs => congrArg (· - 1) (h2 cs hcs))
    _ = _ := by
        rw [sum_map_sub_one_ring, sum_sections_prod, h3]
        simp only [sum_map_sub_one_ring, add_sub_cancel]

/-- **the deficits under independence**: `∏_r (1 + D_r) ≤ 1 + D^∧`, for any function `e` that falls
on the positive scalars and is multiplicative on the non-negative ones.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `e`: the function; the note has `e(x) = 1 + d(x) = x^(−1/ζ′)`
* `h1`: the hypothesis `e 1 = 1`
* `hm`: the hypothesis `e (x y) = e x · e y` for `x, y ≥ 0`
* `ha`: the hypothesis `e y ≤ e x` for `0 < x ≤ y`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `hi`: the hypothesis that the robots' cells are independent under every pure strategy
* `hq`: the hypothesis that the capabilities of the simultaneous goals are positive

The result is that inequality, with `D_r = ∑_c (e(q(c)) − 1)` and `D^∧ = ∑_g (e(q^∧(g)) − 1)`. -/
theorem prod_le_sim_deficit (e : K → K) (h1 : e 1 = 1)
    (hm : ∀ x y, 0 ≤ x → 0 ≤ y → e (x * y) = e x * e y)
    (ha : ∀ x y, 0 < x → x ≤ y → e y ≤ e x) (s : StratSetting K Str Ω) (hs : s.WFSupp)
    (hi : CellsIndep s) (hq : ∀ g ∈ simGoals s, 0 < s.cap g) :
    (s.robots.map fun cells => 1 + (cells.map fun c => e (s.prevCap c) - 1).sum).prod
      ≤ 1 + ((simGoals s).map fun g => e (s.cap g) - 1).sum := by
  have hne : ∀ l ∈ s.robots, l ≠ [] := fun l hl => by
    obtain ⟨c, hc, -⟩ := exists_prob_pos_of_wfSupp s hs l hl
    exact List.ne_nil_of_mem hc
  have hpos : ∀ l ∈ s.robots, ∀ c ∈ l, 0 < s.prevCap c := by
    intro l hl c hc
    obtain ⟨i, hil, h⟩ := List.getElem_of_mem hl
    obtain ⟨cs, hcs, h4⟩ := exists_section s.robots hne i l c
      (by rw [List.getElem?_eq_getElem hil, h]) hc
    exact (hq _ (List.mem_map.2 ⟨cs, hcs, rfl⟩)).trans_le
      (prop9c_cap s hs cs c (List.mem_of_getElem? h4))
  have h2 := prod_one_add_le_sim s.robots (fun l => (l.length : K))
    (fun l => (l.map fun c => e (s.prevCap c) - 1).sum)
    (fun l hl => by exact_mod_cast List.length_pos_iff.2 (hne l hl))
    (fun l hl => List.sum_nonneg fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      exact sub_nonneg.2 (h1.ge.trans (ha _ _ (hpos l hl c hc) (cap_mem_unit s hs _).2)))
  simp only [sum_map_sub_one_ring, add_sub_cancel] at h2 ⊢
  refine h2.trans ?_
  rw [add_sub_assoc]
  refine add_le_add_right ?_ 1
  have h3 : ((simGoals s).length : K) = (s.robots.map fun l => (l.length : K)).prod := by
    have h := length_conjCells s.robots
    rw [conjCells, List.length_map] at h
    rw [simGoals, List.length_map, h, Nat.cast_list_prod, List.map_map]
    rfl
  rw [h3, simGoals, List.map_map, ← sum_sections_map_prod fun c => e (s.prevCap c)]
  refine sub_le_sub_right (List.sum_le_sum fun cs hcs => ?_) _
  have h4 : (cs.map fun c => e (s.prevCap c)).prod = e (cs.map s.prevCap).prod := by
    rw [map_list_prod_of_nonneg e h1 hm, List.map_map]
    · rfl
    · intro x hx
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      exact (cap_mem_unit s hs _).1
  rw [h4]
  exact ha _ _ (hq _ (List.mem_map.2 ⟨cs, hcs, rfl⟩)) (prop9c_cap_indep s hs hi cs hcs)

/-- **Prop. 9(c), product fleets, without logarithms**, for `ζ′ = 1/κ`:
`D^∧ = ∏_r (k_r + D_r) − ∏_r k_r`.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of the components
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `κ`: the natural exponent `1/ζ′`
* `ss`: the component settings
* `hss`: the hypothesis that each satisfies its laws at the outcomes that occur and has one robot

The result is that equation on `deficit κ`. -/
theorem prop9c_prod_count (κ : ℕ) (ss : List (StratSetting K Str Ω))
    (hss : ∀ s ∈ ss, s.WFSupp ∧ s.robots.length = 1) :
    deficit κ ((simGoals (StratSetting.prod ss)).map (StratSetting.prod ss).cap)
      = (ss.map fun s => ((s.robots.headD []).length : K)
          + deficit κ ((s.robots.headD []).map s.prevCap)).prod
        - (ss.map fun s => ((s.robots.headD []).length : K)).prod := by
  have h := sum_sim_deficit_prod (fun x : K => x⁻¹ ^ κ) (by simp)
    (fun x y _ _ => by rw [mul_inv, mul_pow]) ss hss
  simpa only [deficit, List.map_map, Function.comp_def] using h

/-- **`S^∧_R ≤ ∑_r S_r` under independence, without logarithms**, for `ζ′ = 1/κ`:
`∏_r 2^(−κ S_r) ≤ 2^(−κ S^∧_R)`.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `κ`: the natural exponent `1/ζ′`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `hi`: the hypothesis that the robots' cells are independent under every pure strategy
* `hq`: the hypothesis that the capabilities of the simultaneous goals are positive

The result is that inequality on `prevCount κ`. -/
theorem prop9c_indep_count (κ : ℕ) (s : StratSetting K Str Ω) (hs : s.WFSupp)
    (hi : CellsIndep s) (hq : ∀ g ∈ simGoals s, 0 < s.cap g) :
    (s.robots.map fun cells => prevCount κ (cells.map s.prevCap)).prod
      ≤ prevCount κ ((simGoals s).map s.cap) := by
  have h := prod_le_sim_deficit (fun x : K => x⁻¹ ^ κ) (by simp)
    (fun x y _ _ => by rw [mul_inv, mul_pow])
    (fun x y hx hxy => pow_le_pow_left₀ (inv_nonneg.2 (hx.le.trans hxy)) (inv_anti₀ hx hxy) κ)
    s hs hi hq
  simpa only [prevCount, deficit, List.map_map, Function.comp_def] using h

/-- **the least capability of the simultaneous goals in a product fleet** is the product of the
robots' least capabilities.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of the components
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `ss`: the component settings
* `hss`: the hypothesis that each satisfies its laws at the outcomes that occur and has one robot

The result is `min_c q^∧(c) = ∏_r min_{c_r} q(c_r)`. -/
theorem prop9c_min_prod_count (ss : List (StratSetting K Str Ω))
    (hss : ∀ s ∈ ss, s.WFSupp ∧ s.robots.length = 1) :
    steerMinCount ((simGoals (StratSetting.prod ss)).map (StratSetting.prod ss).cap)
      = (ss.map fun s => steerMinCount ((s.robots.headD []).map s.prevCap)).prod := by
  have h := minD_sections_prod (fun (s : StratSetting K Str Ω) c => s.prevCap c)
    (fun s => s.robots.headD []) ss (fun s hs => ?_)
    fun s hs c _ => (cap_mem_unit s (hss s hs).1 _).1
  · rw [simGoals, robots_prod, sections_mapIdx_map, List.map_map, List.map_map]
    exact (congrArg (minD 1) (List.map_congr_left fun cs hcs =>
      prop9c_cap_prod ss hss cs hcs)).trans h
  · obtain ⟨h1, h2⟩ := hss s hs
    obtain ⟨l, hl⟩ := List.length_eq_one_iff.1 h2
    obtain ⟨c, hc, -⟩ := exists_prob_pos_of_wfSupp s h1 l (by simp [hl])
    simpa [hl] using List.ne_nil_of_mem hc

/-- **the least capability of the simultaneous goals under independence** is at most the product of
the robots' least capabilities.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `hi`: the hypothesis that the robots' cells are independent under every pure strategy

The result is `min_c q^∧(c) ≤ ∏_r min_{c_r} q(c_r)`. -/
theorem prop9c_min_indep_count (s : StratSetting K Str Ω) (hs : s.WFSupp) (hi : CellsIndep s) :
    steerMinCount ((simGoals s).map s.cap)
      ≤ (s.robots.map fun cells => steerMinCount (cells.map s.prevCap)).prod := by
  obtain ⟨cs, hcs, h⟩ := exists_section_zipWith (fun l : List (Ω → Bool) => l)
    (fun _ c => s.prevCap c) (fun l => steerMinCount (l.map s.prevCap)) s.robots fun l hl => by
      obtain ⟨c, hc, -⟩ := exists_prob_pos_of_wfSupp s hs l hl
      obtain ⟨b, hb, h⟩ := List.mem_map.1
        (minD_attained 1 (l.map s.prevCap) (by simpa using List.ne_nil_of_mem hc))
      exact ⟨b, hb, h⟩
  rw [List.map_id'] at hcs
  have h1 : List.zipWith (fun _ c => s.prevCap c) s.robots cs = cs.map s.prevCap := by
    have hl : cs.length ≤ s.robots.length := (List.mem_sections_length hcs).le
    rw [← List.map_uncurry_zip_eq_zipWith, ← List.map_snd_zip hl, List.map_map,
      List.map_snd_zip hl]
    rfl
  rw [← h, h1]
  exact (minD_le_member 1 _ _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨cs, hcs, rfl⟩, rfl⟩)).trans
    (prop9c_cap_indep s hs hi cs hcs)

end Field

/-! ### `S^∧_R` with logarithms -/

/-- **Proposition 9(c), product fleets**: `S^∧_R = −ζ′ log₂(1 + ∏_r (k_r + D_r) − ∏_r k_r)`.

* `Str`, `Ω`: the strategies and the outcomes of the components
* `ζ'`: the parameter of the functional
* `ss`: the component settings
* `hss`: the hypothesis that each satisfies its laws at the outcomes that occur and has one robot

The result is that equation.  The note reads it for positive capabilities; the proof does not need
them, because a real power of 0 is multiplicative too. -/
theorem prop9c_prod (ζ' : ℝ) (ss : List (StratSetting ℝ Str Ω))
    (hss : ∀ s ∈ ss, s.WFSupp ∧ s.robots.length = 1) :
    simSteer ζ' (StratSetting.prod ss)
      = -ζ' * Real.logb 2 (1 + (ss.map fun s => ((s.robots.headD []).length : ℝ)
          + ((s.robots.headD []).map fun c => s.prevCap c ^ (-1 / ζ') - 1).sum).prod
        - (ss.map fun s => ((s.robots.headD []).length : ℝ)).prod) := by
  have h := sum_sim_deficit_prod (fun x : ℝ => x ^ (-1 / ζ')) (Real.one_rpow _)
    (fun x y hx hy => Real.mul_rpow hx hy) ss hss
  rw [add_sub_assoc, ← h]
  simp only [simSteer, steer, List.map_map, Function.comp_def]

/-- **`S^∧_R ≤ ∑_r S_r` under independence, for every `ζ′ > 0`.**  The note claims it for
`ζ′ → 0`.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `ζ'`: the parameter of the functional
* `hζ`: the hypothesis `0 < ζ′`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `hi`: the hypothesis that the robots' cells are independent under every pure strategy
* `hq`: the hypothesis that the capabilities of the simultaneous goals are positive (otherwise
  `S^∧_R = −∞` in the note)

The result is that inequality, with `S_r` computed from the cells of robot `r`. -/
theorem prop9c_indep (ζ' : ℝ) (hζ : 0 < ζ') (s : StratSetting ℝ Str Ω) (hs : s.WFSupp)
    (hi : CellsIndep s) (hq : ∀ g ∈ simGoals s, 0 < s.cap g) :
    simSteer ζ' s ≤ (s.robots.map fun cells => steer ζ' (cells.map s.prevCap)).sum := by
  have ha : -1 / ζ' ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hζ.le
  have h := prod_le_sim_deficit (fun x : ℝ => x ^ (-1 / ζ')) (Real.one_rpow _)
    (fun x y hx hy => Real.mul_rpow hx hy)
    (fun x y hx hxy => Real.rpow_le_rpow_of_nonpos hx hxy ha) s hs hi hq
  have hpos : ∀ cells ∈ s.robots,
      0 < 1 + (cells.map fun c => s.prevCap c ^ (-1 / ζ') - 1).sum := by
    intro cells hc
    have h1 : 0 ≤ (cells.map fun c => s.prevCap c ^ (-1 / ζ') - 1).sum := by
      obtain ⟨i, hil, hi'⟩ := List.getElem_of_mem hc
      refine List.sum_nonneg fun x hx => ?_
      obtain ⟨c, hcc, rfl⟩ := List.mem_map.1 hx
      obtain ⟨cs, hcs, h4⟩ := exists_section s.robots (fun l hl => by
        obtain ⟨c', hc', -⟩ := exists_prob_pos_of_wfSupp s hs l hl
        exact List.ne_nil_of_mem hc') i cells c
        (by rw [List.getElem?_eq_getElem hil, hi']) hcc
      exact (deficit_summand ζ' hζ).2 _ ((hq _ (List.mem_map.2 ⟨cs, hcs, rfl⟩)).trans_le
        (prop9c_cap s hs cs c (List.mem_of_getElem? h4))) (cap_mem_unit s hs _).2
    linarith
  have h2 : 0 < (s.robots.map fun cells =>
      1 + (cells.map fun c => s.prevCap c ^ (-1 / ζ') - 1).sum).prod :=
    List.prod_pos fun x hx => by
      obtain ⟨cells, hc, rfl⟩ := List.mem_map.1 hx
      exact hpos cells hc
  have h3 := mul_le_mul_of_nonpos_left (Real.logb_le_logb_of_le one_lt_two h2 h)
    (neg_nonpos.2 hζ.le)
  rw [logb_prod_map _ _ hpos, ← List.sum_map_mul_left] at h3
  simpa only [simSteer, steer, List.map_map, Function.comp_def] using h3

/-- **Prop. 9(c) for `ζ′ → 0`, product fleets**: `S^∧_R = ∑_r S_r`, for the limit form `steerMin` of
the functional.

* `Str`, `Ω`: the strategies and the outcomes of the components
* `ss`: the component settings
* `hss`: the hypothesis that each satisfies its laws at the outcomes that occur and has one robot
* `hq`: the hypothesis that all prevention capabilities of the robots are positive (otherwise both
  sides are −∞ in the note)

The result is that equation. -/
theorem prop9c_min_prod (ss : List (StratSetting ℝ Str Ω))
    (hss : ∀ s ∈ ss, s.WFSupp ∧ s.robots.length = 1)
    (hq : ∀ s ∈ ss, ∀ c ∈ s.robots.headD [], 0 < s.prevCap c) :
    steerMin ((simGoals (StratSetting.prod ss)).map (StratSetting.prod ss).cap)
      = (ss.map fun s => steerMin ((s.robots.headD []).map s.prevCap)).sum := by
  rw [steerMin, prop9c_min_prod_count ss hss, logb_prod_map]
  · rfl
  · intro s hs
    rcases eq_or_ne (s.robots.headD []) [] with h | h
    · rw [h]
      simp [steerMinCount, minD]
    · obtain ⟨c, hc, h1⟩ := List.mem_map.1
        (minD_attained 1 ((s.robots.headD []).map s.prevCap) (by simpa using h))
      rw [steerMinCount, ← h1]
      exact hq s hs c hc

/-- **Prop. 9(c) for `ζ′ → 0`, independent behaviours**: `S^∧_R ≤ ∑_r S_r`, for the limit form
`steerMin` of the functional.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `hi`: the hypothesis that the robots' cells are independent under every pure strategy
* `hq`: the hypothesis that the capabilities of the simultaneous goals are positive (otherwise
  `S^∧_R = −∞` in the note)

The result is that inequality. -/
theorem prop9c_min_indep (s : StratSetting ℝ Str Ω) (hs : s.WFSupp) (hi : CellsIndep s)
    (hq : ∀ g ∈ simGoals s, 0 < s.cap g) :
    steerMin ((simGoals s).map s.cap)
      ≤ (s.robots.map fun cells => steerMin (cells.map s.prevCap)).sum := by
  have h1 := prop9c_min_indep_count s hs hi
  have hne : ∀ l ∈ s.robots, l ≠ [] := fun l hl => by
    obtain ⟨c, hc, -⟩ := exists_prob_pos_of_wfSupp s hs l hl
    exact List.ne_nil_of_mem hc
  obtain ⟨cs₀, hcs₀⟩ := exists_mem_sections _ hne
  have h2 : (simGoals s).map s.cap ≠ [] := by
    simpa [simGoals] using List.ne_nil_of_mem hcs₀
  have h3 : 0 < steerMinCount ((simGoals s).map s.cap) := by
    obtain ⟨g, hg, h⟩ := List.mem_map.1 (minD_attained 1 _ h2)
    rw [steerMinCount, ← h]
    exact hq g hg
  have h4 : ∀ l ∈ s.robots, 0 < steerMinCount (l.map s.prevCap) := by
    intro l hl
    obtain ⟨c, hc, h⟩ := List.mem_map.1
      (minD_attained 1 (l.map s.prevCap) (by simpa using hne l hl))
    obtain ⟨i, hil, hi'⟩ := List.getElem_of_mem hl
    obtain ⟨cs, hcs, h5⟩ := exists_section s.robots hne i l c
      (by rw [List.getElem?_eq_getElem hil, hi']) hc
    rw [steerMinCount, ← h]
    exact (hq _ (List.mem_map.2 ⟨cs, hcs, rfl⟩)).trans_le
      (prop9c_cap s hs cs c (List.mem_of_getElem? h5))
  have h5 := Real.logb_le_logb_of_le one_lt_two h3 h1
  rwa [logb_prod_map _ _ h4] at h5

/-- **Prop. 9(c) for `ζ′ → 0`, product fleets, as a statement on the limits**: every `S_r`
converges, and `S^∧_R` converges to the sum of the limits.

* `Str`, `Ω`: the strategies and the outcomes of the components
* `ss`: the component settings
* `hss`: the hypothesis that each satisfies its laws at the outcomes that occur and has one robot
* `hq`: the hypothesis that all prevention capabilities of the robots are positive

The result is a function `a` with `S_r → a s` for the component `s` of robot `r`, and
`S^∧_R → ∑_s a s`, all for `ζ′ ↓ 0`. -/
theorem prop9c_limit_prod (ss : List (StratSetting ℝ Str Ω))
    (hss : ∀ s ∈ ss, s.WFSupp ∧ s.robots.length = 1)
    (hq : ∀ s ∈ ss, ∀ c ∈ s.robots.headD [], 0 < s.prevCap c) :
    ∃ a : StratSetting ℝ Str Ω → ℝ,
      (∀ s ∈ ss, Tendsto (fun ζ' => steerR ζ' s 0) (𝓝[>] 0) (𝓝 (a s))) ∧
      Tendsto (fun ζ' => simSteer ζ' (StratSetting.prod ss)) (𝓝[>] 0) (𝓝 (ss.map a).sum) := by
  have hne : ∀ s ∈ ss, s.robots.headD [] ≠ [] := by
    intro s hs
    obtain ⟨h1, h2⟩ := hss s hs
    obtain ⟨l, hl⟩ := List.length_eq_one_iff.1 h2
    obtain ⟨c, hc, -⟩ := exists_prob_pos_of_wfSupp s h1 l (by simp [hl])
    simpa [hl] using List.ne_nil_of_mem hc
  refine ⟨fun s => steerMin ((s.robots.headD []).map s.prevCap), fun s hs => ?_, ?_⟩
  · simp only [steerR, getD_zero_eq_headD]
    refine steer_tendsto_steerMin _ (by simpa using hne s hs) fun x hx => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    exact ⟨hq s hs c hc, (cap_mem_unit s (hss s hs).1 _).2⟩
  · rw [← prop9c_min_prod ss hss hq]
    refine steer_tendsto_steerMin _ ?_ fun x hx => ?_
    · obtain ⟨cs, hcs⟩ := exists_mem_sections (ss.map fun s => s.robots.headD []) fun l hl => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hl
        exact hne s hs
      rw [simGoals, robots_prod, sections_mapIdx_map]
      simpa using List.ne_nil_of_mem hcs
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
      refine ⟨?_, (cap_mem_unit _ (wfSupp_prod ss hss) _).2⟩
      rw [simGoals, robots_prod, sections_mapIdx_map, List.map_map] at hg
      obtain ⟨cs, hcs, rfl⟩ := List.mem_map.1 hg
      refine lt_of_lt_of_eq (List.prod_pos fun y hy => ?_) (prop9c_cap_prod ss hss cs hcs).symm
      rw [← List.map_uncurry_zip_eq_zipWith] at hy
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      exact hq p.1 (List.of_mem_zip hp).1 p.2 (mem_of_mem_zip_sections _ ss cs hcs p hp)

/-- **the prevention steerability of a robot of a product fleet** is that of its component.

* `Str`, `Ω`: the strategies and the outcomes of the components
* `ζ'`: the parameter of the functional
* `ss`: the component settings, each read through its first robot
* `hss`: the hypothesis that every component satisfies the laws of a setting at the outcomes that
  occur
* `i`, `s`: a position and the component there
* `hi`: the hypothesis that `s` is the component at position `i`

The result is `steerR ζ′ (prod ss) i = steerR ζ′ s 0`. -/
theorem steerR_prod (ζ' : ℝ) (ss : List (StratSetting ℝ Str Ω)) (hss : ∀ s ∈ ss, s.WFSupp)
    (i : ℕ) (s : StratSetting ℝ Str Ω) (hi : ss[i]? = some s) :
    steerR ζ' (StratSetting.prod ss) i = steerR ζ' s 0 := by
  have h := congrArg (fun l => l[i]?) (prevCaps_prod ss (fun s hs => (hss s hs).strats_ne)
    fun s hs σ hσ => ((hss s hs).law_prob σ hσ).2)
  simp only [List.getElem?_map, hi, Option.map_some, Option.map_eq_some_iff] at h
  obtain ⟨cells, hc, h1⟩ := h
  rw [steerR, steerR, List.getD_eq_getElem?_getD, hc, Option.getD_some, h1, getD_zero_eq_headD]

end Steerability

end SafeAgents
