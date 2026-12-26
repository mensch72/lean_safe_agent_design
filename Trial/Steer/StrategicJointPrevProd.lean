import Trial.Steer.StrategicJointPrev

/-!
# Trial: Proposition 9(b), (c) of the steerability note, product fleets and independence (task 4.5)

The claims of Proposition 9 on product fleets and on independent behaviours, for the goal sets of
`Trial/Steer/StrategicJointPrev.lean`.  A component `s` of a product fleet is read through its first
robot, with the cells `s.robots.headD []`.

* **Complements of independent cells** (`prob_sim_of_cellsIndep`).  If the robots' cells are
  independent under every pure strategy (`CellsIndep`), then so are their complements:
  `P_σ(b_r ∉ c_r for all r) = ∏_r P_σ(b_r ∉ c_r)`.  Hence `q^∧(c) ≤ ∏_r q(c_r)`
  (`prop9c_cap_indep`).
* **Capabilities in product fleets**: `q(c) = 1 − ∏_r (1 − q(c_r))` (`prop9b_cap_prod`) and
  `q^∧(c) = ∏_r q(c_r)` (`prop9c_cap_prod`).

The consequences for `S^∧_R` are in `Trial/Steer/StrategicJointPrevSim.lean`.
-/

namespace SafeAgents

namespace Steerability

open StratSetting Filter Topology

variable {K : Type}

variable {Str Ω : Type}

/-! ### One best member of each list -/

/-- a section that takes a best member of every list.

* `A`, `B`, `C`: the indices, the members and the values
* `opts`: the list of members for each index
* `f`: the value of a member
* `best`: the value wanted for each index
* `as`: the indices
* `h`: the hypothesis that each index has a member with the value wanted

The result is a section with the wanted value at every index. -/
theorem exists_section_zipWith {A B C : Type} (opts : A → List B) (f : A → B → C) (best : A → C)
    (as : List A) (h : ∀ a ∈ as, ∃ b ∈ opts a, f a b = best a) :
    ∃ bs ∈ (as.map opts).sections, List.zipWith f as bs = as.map best := by
  induction as with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons a as ih =>
    obtain ⟨b, hb, h1⟩ := h a (by simp)
    obtain ⟨bs, hbs, h2⟩ := ih fun a' ha' => h a' (by simp [ha'])
    refine ⟨b :: bs, ?_, ?_⟩
    · rw [List.map_cons, List.sections]
      exact List.mem_flatMap.2 ⟨bs, hbs, List.mem_map.2 ⟨b, hb, rfl⟩⟩
    · rw [List.zipWith_cons_cons, h1, h2, List.map_cons]

section Field

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- a product of lower bounds is at most the product along any section.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `A`, `B`: the indices and the members
* `opts`: the list of members for each index
* `m`: the lower bounds
* `ψ`: the value of a member
* `as`: the indices
* `h0`: the hypothesis `0 ≤ m a`
* `h`: the hypothesis `m a ≤ ψ a b` for every member `b` of `a`
* `bs`: a section
* `hbs`: the hypothesis that it is one

The result is `∏_a m a ≤ ∏_a ψ a (b_a)`. -/
theorem prod_map_le_prod_zipWith {A B : Type} (opts : A → List B) (m : A → K) (ψ : A → B → K)
    (as : List A) (h0 : ∀ a ∈ as, 0 ≤ m a) (h : ∀ a ∈ as, ∀ b ∈ opts a, m a ≤ ψ a b)
    (bs : List B) (hbs : bs ∈ (as.map opts).sections) :
    (as.map m).prod ≤ (List.zipWith ψ as bs).prod := by
  induction as generalizing bs with
  | nil =>
    obtain rfl : bs = [] := by simpa using hbs
    simp
  | cons a as ih =>
    rw [List.map_cons, List.sections] at hbs
    obtain ⟨bs', hbs', h1⟩ := List.mem_flatMap.1 hbs
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h1
    rw [List.map_cons, List.prod_cons, List.zipWith_cons_cons, List.prod_cons]
    have h2 := h a (by simp) b hb
    have h3 := ih (fun a' ha' => h0 a' (by simp [ha'])) (fun a' ha' => h a' (by simp [ha']))
      bs' hbs'
    refine mul_le_mul h2 h3 (List.prod_nonneg fun x hx => ?_) ((h0 a (by simp)).trans h2)
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hx
    exact h0 a' (by simp [ha'])

/-- **the least product along the sections is the product of the minima**, for non-negative values.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `A`, `B`: the indices and the members
* `ψ`: the value of a member
* `opts`: the list of members for each index
* `as`: the indices
* `hne`: the hypothesis that every index has a member
* `h0`: the hypothesis `0 ≤ ψ a b`

The result is `min_{b} ∏_a ψ a (b_a) = ∏_a min_{b ∈ opts a} ψ a b`. -/
theorem minD_sections_prod {A B : Type} (ψ : A → B → K) (opts : A → List B) (as : List A)
    (hne : ∀ a ∈ as, opts a ≠ []) (h0 : ∀ a ∈ as, ∀ b ∈ opts a, 0 ≤ ψ a b) :
    minD 1 ((as.map opts).sections.map fun bs => (List.zipWith ψ as bs).prod)
      = (as.map fun a => minD 1 ((opts a).map (ψ a))).prod := by
  have h1 : ∀ a ∈ as, ∃ b ∈ opts a, ψ a b = minD 1 ((opts a).map (ψ a)) := by
    intro a ha
    obtain ⟨b, hb, h⟩ := List.mem_map.1
      (minD_attained 1 ((opts a).map (ψ a)) (by simpa using hne a ha))
    exact ⟨b, hb, h⟩
  obtain ⟨bs, hbs, h2⟩ := exists_section_zipWith opts ψ _ as h1
  have h3 : (as.map fun a => minD 1 ((opts a).map (ψ a))).prod
      ∈ (as.map opts).sections.map fun bs => (List.zipWith ψ as bs).prod :=
    List.mem_map.2 ⟨bs, hbs, congrArg List.prod h2⟩
  refine le_antisymm (minD_le_member 1 _ _ h3) ?_
  obtain ⟨cs, hcs, h4⟩ := List.mem_map.1 (minD_attained 1 _ (List.ne_nil_of_mem h3))
  rw [← h4]
  refine prod_map_le_prod_zipWith opts _ ψ as (fun a ha => ?_)
    (fun a _ b hb => minD_le_member 1 _ _ (List.mem_map.2 ⟨b, hb, rfl⟩)) cs hcs
  obtain ⟨b, hb, h⟩ := h1 a ha
  rw [← h]
  exact h0 a ha b hb

/-! ### Complements of independent cells -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the probability of an event outside a cell.

* `K`: the scalars
* `Ω`: the outcomes
* `[Field K]`: the arithmetic of the scalars
* `d`: the weighted list of outcomes
* `g`, `c`: the event and the cell

The result is `d(g ∧ ¬c) = d(g) − d(g ∧ c)`. -/
theorem mass_filter_and_not (d : FinDist K Ω) (g c : Ω → Bool) :
    (d.filter fun ω => g ω && !c ω).mass
      = (d.filter g).mass - (d.filter fun ω => g ω && c ω).mass := by
  have h := sum_mass_filter_partition d [c, fun ω => !c ω]
    (fun ω _ => by cases h : c ω <;> simp [h]) g
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  rw [← h]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the step for `prob_sim_of_cellsIndep`: independence extends to the complements, one robot after
the other, in the presence of a further event `E`.

* `cs`: an element of `List (Ω → Bool)`
* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`: the arithmetic of the scalars
* `s`: the setting
* `σ`: the strategy
* `hm`: the hypothesis that its law has mass 1
* `L`: the robots
* `hL`: the hypothesis that the cells of each are a partition at the outcomes that `σ` charges
* `E`: the further event
* `m`: a scalar, the probability of `E` in the application
* `h`: the hypothesis `P_σ(⋂_r c_r ∧ E) = ∏_r P_σ(c_r) · m` for every choice of cells

The result is `P_σ(⋂_r ¬c_r ∧ E) = ∏_r (1 − P_σ(c_r)) · m` for every choice of cells. -/
theorem prob_compl_sections (s : StratSetting K Str Ω) (σ : Str) (hm : (s.law σ).mass = 1)
    (L : List (List (Ω → Bool)))
    (hL : ∀ l ∈ L, ∀ ω, (s.law σ).Charges ω → l.countP (fun c => c ω) = 1) (E : Ω → Bool) (m : K)
    (h : ∀ cs ∈ L.sections, s.prob σ (fun ω => (cs.all fun c => c ω) && E ω)
      = (cs.map (s.prob σ)).prod * m) :
    ∀ cs ∈ L.sections, s.prob σ (fun ω => (cs.all fun c => !c ω) && E ω)
      = (cs.map fun c => 1 - s.prob σ c).prod * m := by
  induction L generalizing E m with
  | nil =>
    intro cs hcs
    obtain rfl : cs = [] := by simpa using hcs
    simpa using h [] (by simp)
  | cons l L ih =>
    intro cs hcs
    rw [List.sections] at hcs
    obtain ⟨cs', hcs', h1⟩ := List.mem_flatMap.1 hcs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h1
    set Q := (cs'.map fun c => 1 - s.prob σ c).prod with hQ
    have h2 : ∀ e ∈ l, s.prob σ (fun ω => ((cs'.all fun c => !c ω) && E ω) && e ω)
        = Q * (s.prob σ e * m) := by
      intro e he
      rw [← ih (fun l' hl' => hL l' (by simp [hl'])) (fun ω => E ω && e ω) (s.prob σ e * m)
        (fun ds hds => ?_) cs' hcs']
      · exact congrArg (s.prob σ) (funext fun ω => Bool.and_assoc _ _ _)
      · have h3 := h (e :: ds) (List.mem_flatMap.2 ⟨ds, hds, List.mem_map.2 ⟨e, he, rfl⟩⟩)
        rw [List.map_cons, List.prod_cons] at h3
        rw [mul_left_comm, ← mul_assoc, ← h3]
        refine congrArg (s.prob σ) (funext fun ω => ?_)
        rw [List.all_cons]
        cases e ω <;> cases E ω <;> simp
    have h4 : s.prob σ (fun ω => (cs'.all fun c => !c ω) && E ω) = Q * m := by
      have h5 := sum_mass_filter_partition (s.law σ) l (hL l (by simp))
        fun ω => (cs'.all fun c => !c ω) && E ω
      rw [StratSetting.prob, ← h5]
      refine (congrArg List.sum (List.map_congr_left h2)).trans ?_
      rw [List.sum_map_mul_left, List.sum_map_mul_right, sum_prob_partition s σ l (hL l (by simp)),
        hm, one_mul]
    have h6 := mass_filter_and_not (s.law σ) (fun ω => (cs'.all fun c => !c ω) && E ω) c
    rw [List.map_cons, List.prod_cons, ← hQ]
    calc s.prob σ (fun ω => ((c :: cs').all fun c => !c ω) && E ω)
        = ((s.law σ).filter fun ω => ((cs'.all fun c => !c ω) && E ω) && !c ω).mass := by
          refine congrArg (s.prob σ) (funext fun ω => ?_)
          rw [List.all_cons]
          cases c ω <;> cases E ω <;> simp
      _ = Q * m - Q * (s.prob σ c * m) := by
          rw [h6]
          exact congrArg₂ (· - ·) h4 (h2 c hc)
      _ = (1 - s.prob σ c) * Q * m := by ring

omit [IsStrictOrderedRing K] in
/-- **independence extends to the complements**: if the robots' cells are independent under every
pure strategy, then `P_σ(b_r ∉ c_r for all r) = ∏_r (1 − P_σ(b_r ∈ c_r))`.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the scalars
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `hi`: the hypothesis that the robots' cells are independent
* `σ`: the strategy
* `hσ`: the hypothesis that `s` lists it
* `cs`: the cells `c_r`, one of each robot
* `hcs`: the hypothesis that `cs` is such a choice

The result is that equation. -/
theorem prob_sim_of_cellsIndep (s : StratSetting K Str Ω) (hs : s.WFSupp) (hi : CellsIndep s)
    (σ : Str) (hσ : σ ∈ s.strats) (cs : List (Ω → Bool)) (hcs : cs ∈ s.robots.sections) :
    (s.prob σ fun ω => cs.all fun c => !c ω) = (cs.map fun c => 1 - s.prob σ c).prod := by
  have h := prob_compl_sections s σ (hs.law_prob σ hσ).2 s.robots
    (fun l hl ω hω => hs.partition l hl σ hσ ω hω) (fun _ => true) 1
    (fun ds hds => by simpa using hi σ hσ ds hds) cs hcs
  simpa using h

omit [IsStrictOrderedRing K] in
/-- the probability that a cell is avoided.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the scalars
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `σ`: the strategy
* `hσ`: the hypothesis that `s` lists it
* `c`: the cell

The result is `P_σ(¬c) = 1 − P_σ(c)`. -/
theorem prob_not (s : StratSetting K Str Ω) (hs : s.WFSupp) (σ : Str) (hσ : σ ∈ s.strats)
    (c : Ω → Bool) : (s.prob σ fun ω => !c ω) = 1 - s.prob σ c := by
  rw [← (hs.law_prob σ hσ).2]
  exact mass_filter_not (s.law σ) c

/-- **Prop. 9(c), the capabilities under independence**: `q^∧(c) ≤ ∏_r q(c_r)`.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `hi`: the hypothesis that the robots' cells are independent
* `cs`: the cells `c_r`, one of each robot
* `hcs`: the hypothesis that `cs` is such a choice

The result is that inequality. -/
theorem prop9c_cap_indep (s : StratSetting K Str Ω) (hs : s.WFSupp) (hi : CellsIndep s)
    (cs : List (Ω → Bool)) (hcs : cs ∈ s.robots.sections) :
    s.cap (fun ω => cs.all fun c => !c ω) ≤ (cs.map s.prevCap).prod := by
  obtain ⟨σ, hσ, h⟩ := exists_cap_eq_prob s hs.strats_ne fun ω => cs.all fun c => !c ω
  rw [h, prob_sim_of_cellsIndep s hs hi σ hσ cs hcs]
  refine List.prod_map_le_prod_map₀ _ _ (fun c _ => ?_) fun c _ => ?_
  · rw [← prob_not s hs σ hσ]
    exact prob_nonneg_of_nonNeg s σ (hs.law_prob σ hσ).1 _
  · rw [← prob_not s hs σ hσ]
    exact prob_le_cap s _ σ hσ

/-! ### Capabilities in product fleets -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the robots of a product fleet, as the components' cells read at their coordinates.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of the components
* `[Field K]`: the arithmetic of the scalars
* `ss`: the component settings

The result is that description of `(prod ss).robots`. -/
theorem robots_prod (ss : List (StratSetting K Str Ω)) :
    (StratSetting.prod ss).robots
      = (ss.map fun s => s.robots.headD []).mapIdx fun i l => l.map (coordCell i) := by
  rw [List.mapIdx_eq_zipIdx_map, List.zipIdx_map, List.map_map]
  show (ss.mapIdx fun i s => (s.robots.headD []).map (coordCell i)) = _
  rw [List.mapIdx_eq_zipIdx_map]
  rfl

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- the strategies of the components along a list of cells.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of the components
* `ss`: the component settings
* `cs`: the cells
* `h`: the hypothesis that there are as many cells as components

The result is that the pairs of a component and its cell list the same strategies as `ss`. -/
theorem map_strats_zip (ss : List (StratSetting K Str Ω)) (cs : List (Ω → Bool))
    (h : cs.length = ss.length) :
    (ss.zip cs).map (fun p => p.1.strats) = ss.map StratSetting.strats := by
  rw [show (fun p : StratSetting K Str Ω × (Ω → Bool) => p.1.strats)
    = StratSetting.strats ∘ Prod.fst from rfl, ← List.map_map, List.map_fst_zip h.ge]

/-- the probability of a simultaneous goal in a product fleet.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of the components
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `ss`: the component settings
* `hss`: the hypothesis that each satisfies its laws at the outcomes that occur and has one robot
* `cs`: the cells `c_r`, one of each component
* `hcs`: the hypothesis that `cs` is such a choice
* `σs`: the strategies `σ_r`, one of each component
* `hσs`: the hypothesis that `σs` is such a choice

The result is `P_σ(b_r ∉ c_r for all r) = ∏_r P_{σ_r}(b_r ∉ c_r)`. -/
theorem prob_sim_prod (ss : List (StratSetting K Str Ω))
    (hss : ∀ s ∈ ss, s.WFSupp ∧ s.robots.length = 1) (cs : List (Ω → Bool))
    (hcs : cs ∈ (ss.map fun s => s.robots.headD []).sections) (σs : List Str)
    (hσs : σs ∈ (ss.map StratSetting.strats).sections) :
    ((StratSetting.prod ss).prob σs fun ω => (cs.mapIdx coordCell).all fun c => !c ω)
      = (List.zipWith (fun (p : StratSetting K Str Ω × (Ω → Bool)) σ =>
          p.1.prob σ fun ω => !p.2 ω) (ss.zip cs) σs).prod := by
  have hm : ∀ s ∈ ss, ∀ σ ∈ s.strats, (s.law σ).mass = 1 := fun s hs σ hσ =>
    ((hss s hs).1.law_prob σ hσ).2
  have hWF := wfSupp_prod ss hss
  have hlen : cs.length = ss.length := by simpa using List.mem_sections_length hcs
  have hσl : σs.length = ss.length := by simpa using List.mem_sections_length hσs
  have hmem : cs.mapIdx coordCell ∈ (StratSetting.prod ss).robots.sections := by
    rw [robots_prod, sections_mapIdx_map]
    exact List.mem_map.2 ⟨cs, hcs, rfl⟩
  refine (prob_sim_of_cellsIndep _ hWF (cellsIndep_prod ss hm) σs hσs _ hmem).trans
    (congrArg List.prod (List.ext_getElem? fun i => ?_))
  rw [List.getElem?_map, List.getElem?_mapIdx, List.getElem?_zipWith, List.zip_eq_zipWith,
    List.getElem?_zipWith]
  cases hs : ss[i]? with
  | none =>
    have : cs[i]? = none := by
      rw [List.getElem?_eq_none_iff] at hs ⊢
      omega
    simp [this]
  | some s =>
    obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 hs
    have hσi : σs[i]? = some σs[i] := List.getElem?_eq_getElem (by omega)
    have hci : cs[i]? = some cs[i] := List.getElem?_eq_getElem (by omega)
    rw [hσi, hci]
    exact congrArg some ((prob_not _ hWF σs hσs _).symm.trans
      (prob_not_coordCell ss hm i s hs _ σs hσs _ hσi))

/-- **Prop. 9(c), product fleets**: `q^∧(c) = ∏_r q(c_r)`.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of the components
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `ss`: the component settings
* `hss`: the hypothesis that each satisfies its laws at the outcomes that occur and has one robot
* `cs`: the cells `c_r`, one of each component
* `hcs`: the hypothesis that `cs` is such a choice

The result is that equation; the goal is stated as `simGoals (prod ss)` lists it. -/
theorem prop9c_cap_prod (ss : List (StratSetting K Str Ω))
    (hss : ∀ s ∈ ss, s.WFSupp ∧ s.robots.length = 1) (cs : List (Ω → Bool))
    (hcs : cs ∈ (ss.map fun s => s.robots.headD []).sections) :
    ((StratSetting.prod ss).cap fun ω => (cs.mapIdx coordCell).all fun c => !c ω)
      = (List.zipWith (fun s c => s.prevCap c) ss cs).prod := by
  have hlen : cs.length = ss.length := by simpa using List.mem_sections_length hcs
  have hmax := maxD_sections_prod
    (fun (p : StratSetting K Str Ω × (Ω → Bool)) σ => p.1.prob σ fun ω => !p.2 ω)
    (fun p => p.1.strats) (ss.zip cs) fun p hp σ hσ =>
      prob_nonneg_of_nonNeg p.1 σ ((hss p.1 (List.of_mem_zip hp).1).1.law_prob σ hσ).1 _
  rw [map_strats_zip ss cs hlen] at hmax
  rw [← List.map_uncurry_zip_eq_zipWith]
  exact (congrArg (maxD 0) (List.map_congr_left fun σs hσ =>
    prob_sim_prod ss hss cs hcs σs hσ)).trans hmax

/-- **Prop. 9(b), product fleets**: `q(c) = 1 − ∏_r (1 − q(c_r))`.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of the components
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `ss`: the component settings
* `hss`: the hypothesis that each satisfies its laws at the outcomes that occur and has one robot
* `cs`: the cells `c_r`, one of each component
* `hcs`: the hypothesis that `cs` is such a choice

The result is that equation; `prodEvent cs` is the joint cell as `jointCells (prod ss)` lists it
(`jointCells_prod`). -/
theorem prop9b_cap_prod (ss : List (StratSetting K Str Ω))
    (hss : ∀ s ∈ ss, s.WFSupp ∧ s.robots.length = 1) (cs : List (Ω → Bool))
    (hcs : cs ∈ (ss.map fun s => s.robots.headD []).sections) :
    (StratSetting.prod ss).prevCap (prodEvent cs)
      = 1 - (List.zipWith (fun s c => 1 - s.prevCap c) ss cs).prod := by
  have hWF := wfSupp_prod ss hss
  have hlen : cs.length = ss.length := by simpa using List.mem_sections_length hcs
  have h1 := map_strats_zip ss cs hlen
  have hW : ∀ p ∈ ss.zip cs, p.1.WFSupp := fun p hp => (hss p.1 (List.of_mem_zip hp).1).1
  have h2 : ∀ p ∈ ss.zip cs, ∀ σ ∈ p.1.strats,
      p.1.prob σ p.2 = 1 - p.1.prob σ fun ω => !p.2 ω := fun p hp σ hσ => by
    rw [prob_not _ (hW p hp) σ hσ, sub_sub_cancel]
  have hP : ∀ σs ∈ (ss.map StratSetting.strats).sections,
      ((StratSetting.prod ss).prob σs fun ω => !prodEvent cs ω)
        = 1 - (List.zipWith (fun (p : StratSetting K Str Ω × (Ω → Bool)) σ => p.1.prob σ p.2)
            (ss.zip cs) σs).prod := by
    intro σs hσs
    have hσl : σs.length = ss.length := by simpa using List.mem_sections_length hσs
    rw [prob_not _ hWF σs hσs]
    refine congrArg (1 - ·) ((mass_seqLaw_prodEvent _ _ ?_).trans ?_)
    · rw [List.length_zipWith, hσl, min_self, hlen]
    · rw [zipWith_zipWith_eq_zip]
      rfl
  rw [← List.map_uncurry_zip_eq_zipWith]
  apply le_antisymm
  · obtain ⟨σs, hσs, h⟩ := exists_cap_eq_prob _ hWF.strats_ne fun ω => !prodEvent cs ω
    rw [StratSetting.prevCap, h, hP σs hσs]
    refine sub_le_sub_left (prod_map_le_prod_zipWith (fun p => p.1.strats) _ _ (ss.zip cs)
      (fun p hp => sub_nonneg.2 (cap_mem_unit p.1 (hW p hp) _).2) (fun p hp σ hσ => ?_) σs
      (by rw [h1]; exact hσs)) 1
    rw [h2 p hp σ hσ]
    exact sub_le_sub_left (prob_le_cap p.1 _ σ hσ) 1
  · obtain ⟨σs, hσs, h⟩ := exists_section_zipWith (fun p => p.1.strats)
      (fun (p : StratSetting K Str Ω × (Ω → Bool)) σ => p.1.prob σ p.2)
      (fun p => 1 - p.1.prevCap p.2) (ss.zip cs) fun p hp => by
        obtain ⟨σ, hσ, h⟩ := exists_cap_eq_prob p.1 (hW p hp).strats_ne fun ω => !p.2 ω
        exact ⟨σ, hσ, by rw [h2 p hp σ hσ, ← h]; rfl⟩
    rw [h1] at hσs
    refine le_trans (le_of_eq ?_) (prob_le_cap (StratSetting.prod ss) _ σs hσs)
    rw [hP σs hσs, h]
    rfl

end Field

end Steerability

end SafeAgents
