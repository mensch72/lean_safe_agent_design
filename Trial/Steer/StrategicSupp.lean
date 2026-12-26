import Trial.Steer.StrategicProdCoord
import Trial.Steer.StrategicProp7b

/-!
# Trial: the laws of a strategic setting at the outcomes that occur (plan task 4.5, part (A))

Lemmas for Propositions 8 and 9 of the steerability note on settings that need not be product
fleets.  The definitions are those of `Trial/Steer/Strategic.lean`.

* **The laws at the outcomes that occur** (`StratSetting.WFSupp`).  `StratSetting.WF` asks that the
  cells of a robot are a partition of the whole type of outcomes.  No product fleet with a robot
  satisfies this, because its outcomes are lists and no cell holds at the empty list.
  Propositions 8(b), (c) and 9(b), (c) need the partition only at the outcomes that some strategy
  charges.  So they are stated for `WFSupp`, which follows from `WF` (`StratSetting.WF.supp`) and
  holds for product fleets of such robots (`wfSupp_prod`) and for coalition merges
  (`wfSupp_coalition`).
* **Capabilities and partitions.**  The probabilities of the parts `g ∧ e` of an event over a
  partition `E` add up (`sum_mass_filter_partition`), and the joint cells of robots whose cells are
  partitions are a partition (`countP_conjCells`).
-/

namespace SafeAgents

namespace Steerability

open StratSetting

variable {K : Type}

variable {Str Ω : Type}

/-! ### Lists -/

section Lists

/-- the sum of a constant over the members of a list that pass a test.

* `A`: the members
* `V`: the values
* `[AddCommMonoid V]`: the sums of the values
* `E`: the list
* `p`: the test
* `a`: the constant

The result is `∑_{e ∈ E, p e} a = (E.countP p) • a`. -/
theorem sum_map_ite_countP {A V : Type} [AddCommMonoid V] (E : List A) (p : A → Bool) (a : V) :
    (E.map fun e => if p e = true then a else 0).sum = E.countP p • a := by
  induction E with
  | nil => simp
  | cons e E ih =>
    by_cases h : p e = true
    · simp [h, ih, add_smul, add_comm]
    · simp [h, ih]

/-- the order of summation over two lists does not matter.

* `A`, `B`: the members of the two lists
* `V`: the values
* `[AddCommMonoid V]`: the sums of the values
* `l`, `m`: the two lists
* `f`: the summand

The result is `∑_a ∑_b f a b = ∑_b ∑_a f a b`. -/
theorem sum_map_sum_comm {A B V : Type} [AddCommMonoid V] (l : List A) (m : List B)
    (f : A → B → V) :
    (l.map fun a => (m.map fun b => f a b).sum).sum
      = (m.map fun b => (l.map fun a => f a b).sum).sum := by
  have h := Multiset.sum_map_sum_map (l : Multiset A) (m : Multiset B) (f := f)
  simpa only [Multiset.map_coe, Multiset.sum_coe] using h

/-- the sum over the sections of the products of one factor per member is the product of the sums.

* `A`: the members
* `L`: the values
* `[CommSemiring L]`: the sums and products of the values
* `h`: the factor of a member
* `ls`: the list of lists

The result is `∑_{as ∈ ls.sections} ∏_{a ∈ as} h a = ∏_{l ∈ ls} ∑_{a ∈ l} h a`. -/
theorem sum_sections_map_prod {A L : Type} [CommSemiring L] (h : A → L) (ls : List (List A)) :
    (ls.sections.map fun as => (as.map h).prod).sum
      = (ls.map fun l => (l.map h).sum).prod := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    rw [List.sections, List.map_cons, List.prod_cons, ← ih, ← List.sum_map_mul_left,
      List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun as _ => ?_)
    simp only [Function.comp_def, List.map_map, List.map_cons, List.prod_cons]
    rw [List.sum_map_mul_right]

/-- a function that is multiplicative on the non-negative scalars takes products of lists of them
to products.

* `K`, `L`: the scalars and the values
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `[CommMonoid L]`: the products of the values
* `f`: the function
* `h1`: the hypothesis `f 1 = 1`
* `hf`: the hypothesis `f (x y) = f x · f y` for `x, y ≥ 0`
* `l`: the list
* `hl`: the hypothesis that its members are `≥ 0`

The result is `f (∏ x) = ∏ f x`. -/
theorem map_list_prod_of_nonneg {L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [CommMonoid L] (f : K → L) (h1 : f 1 = 1)
    (hf : ∀ x y, 0 ≤ x → 0 ≤ y → f (x * y) = f x * f y) (l : List K) (hl : ∀ x ∈ l, 0 ≤ x) :
    f l.prod = (l.map f).prod := by
  induction l with
  | nil => simpa using h1
  | cons a l ih =>
    have h2 : ∀ x ∈ l, 0 ≤ x := fun x hx => hl x (by simp [hx])
    rw [List.prod_cons, List.map_cons, List.prod_cons, hf a l.prod (hl a (by simp))
      (List.prod_nonneg h2), ih h2]

/-- a real power with exponent in `(0, 1]` is subadditive on lists of non-negative reals.

* `p`: the exponent
* `h0`, `h1`: the hypotheses `0 < p` and `p ≤ 1`
* `l`: the list
* `hl`: the hypothesis that its members are `≥ 0`

The result is `(∑ x)^p ≤ ∑ x^p`. -/
theorem rpow_list_sum_le (p : ℝ) (h0 : 0 < p) (h1 : p ≤ 1) (l : List ℝ) (hl : ∀ x ∈ l, 0 ≤ x) :
    l.sum ^ p ≤ (l.map fun x => x ^ p).sum := by
  induction l with
  | nil => simp [Real.zero_rpow h0.ne']
  | cons a l ih =>
    have h2 : ∀ x ∈ l, 0 ≤ x := fun x hx => hl x (by simp [hx])
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    exact (Real.rpow_add_le_add_rpow (hl a (by simp)) (List.sum_nonneg h2) h0.le h1).trans
      (add_le_add_right (ih h2) _)

/-- if a list has the same sum under two functions, one below the other, they agree on the list.

* `a`: an action
* `A`: the members
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `l`: the list
* `f`, `g`: the two functions
* `h`: the hypothesis `f a ≤ g a` on the list
* `hs`: the hypothesis `∑ g ≤ ∑ f`

The result is `f a = g a` for every member `a`. -/
theorem eq_of_sum_map_le {A : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (l : List A)
    (f g : A → K) (h : ∀ a ∈ l, f a ≤ g a) (hs : (l.map g).sum ≤ (l.map f).sum) :
    ∀ a ∈ l, f a = g a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 : ∀ b ∈ l, f b ≤ g b := fun b hb => h b (by simp [hb])
    have h2 := h a (by simp)
    have h3 := List.sum_le_sum h1
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons] at hs
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact le_antisymm h2 (by linarith)
    · exact ih h1 (by linarith) b hb

/-- the entry of a list at a position within its length is a member.

* `A`: the members
* `l`: the list
* `d`: the default entry
* `i`: the position
* `hi`: the hypothesis that `i` is within the length

The result is `l.getD i d ∈ l`. -/
theorem getD_mem_of_lt_length {A : Type} (l : List A) (d : A) (i : ℕ) (hi : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem l d hi]
  exact List.getElem_mem hi

end Lists

/-! ### The laws of a setting at the outcomes that occur -/

/-- **the laws of a setting at the outcomes that occur**: as `StratSetting.WF`, but the cells of a
robot have to be a partition only at the outcomes that some listed strategy charges, that is gives
a positive weight.  Product fleets satisfy this and not `WF`.

* `K`, `Str`, `Ω`: the scalars, the strategies and the outcomes of `s`
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and the order in which `IsProb` is stated
* `s`: the setting

The result is a proposition, the conjunction of its three fields. -/
structure StratSetting.WFSupp [Semiring K] [PartialOrder K] (s : StratSetting K Str Ω) : Prop where
  /-- the list of the overseer's strategies is not empty -/
  strats_ne : s.strats ≠ []
  /-- the law of every listed strategy is a probability -/
  law_prob : ∀ σ ∈ s.strats, (s.law σ).IsProb
  /-- for every robot and every outcome `ω` that a listed strategy charges, exactly one cell of the
  robot holds at `ω` -/
  partition : ∀ cells ∈ s.robots, ∀ σ ∈ s.strats, ∀ ω, (s.law σ).Charges ω →
    cells.countP (fun c => c ω) = 1

/-- a setting that satisfies its laws satisfies them at the outcomes that occur.

* `K`, `Str`, `Ω`: the scalars, the strategies and the outcomes of `s`
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and the order in which `IsProb` is stated
* `s`: the setting (implicit)
* `hs`: the hypothesis `s.WF`

The result is `s.WFSupp`. -/
theorem StratSetting.WF.supp [Semiring K] [PartialOrder K] {s : StratSetting K Str Ω}
    (hs : s.WF) : s.WFSupp where
  strats_ne := hs.strats_ne
  law_prob := hs.law_prob
  partition cells hc _ _ ω _ := hs.partition cells hc ω

/-! ### Capabilities and partitions -/

section Field

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
/-- the probability of an event under a listed strategy is at most its capability.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the scalars
* `s`: the setting
* `g`: the event
* `σ`: the strategy
* `hσ`: the hypothesis that `σ` is listed

The result is `P_σ(g) ≤ p(g)`. -/
theorem prob_le_cap (s : StratSetting K Str Ω) (g : Ω → Bool) (σ : Str) (hσ : σ ∈ s.strats) :
    s.prob σ g ≤ s.cap g :=
  member_le_maxD 0 _ _ (List.mem_map.2 ⟨σ, hσ, rfl⟩)

omit [IsStrictOrderedRing K] in
/-- the capability of an event is its probability under some listed strategy.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the scalars
* `s`: the setting
* `hne`: the hypothesis that there is a strategy
* `g`: the event

The result is a listed `σ` with `p(g) = P_σ(g)`. -/
theorem exists_cap_eq_prob (s : StratSetting K Str Ω) (hne : s.strats ≠ []) (g : Ω → Bool) :
    ∃ σ ∈ s.strats, s.cap g = s.prob σ g := by
  obtain ⟨σ, hσ, hx⟩ := List.mem_map.1
    (maxD_attained (0 : K) (s.strats.map fun σ => s.prob σ g) (by simpa using hne))
  exact ⟨σ, hσ, hx.symm⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **the masses of the parts of an event add up**: if exactly one event of `E` holds at every
charged outcome, the masses of `g ∧ e` over `e ∈ E` add up to the mass of `g`.

* `K`: the scalars
* `Ω`: the outcomes
* `[Field K]`: the arithmetic of the masses
* `d`: the weighted list of outcomes
* `E`: the list of events
* `hE`: the hypothesis that at every outcome which `d` charges exactly one of them holds
* `g`: the event

The result is `∑_{e ∈ E} d(g ∧ e) = d(g)`. -/
theorem sum_mass_filter_partition (d : FinDist K Ω) (E : List (Ω → Bool))
    (hE : ∀ ω, d.Charges ω → E.countP (fun e => e ω) = 1) (g : Ω → Bool) :
    (E.map fun e => (d.filter fun ω => g ω && e ω).mass).sum = (d.filter g).mass := by
  obtain ⟨l⟩ := d
  have hE' : ∀ p ∈ l, p.2 ≠ 0 → E.countP (fun e => e p.1) = 1 := fun p hp h0 =>
    hE p.1 ⟨p.2, hp, h0⟩
  simp only [FinDist.mass, FinDist.filter]
  clear hE
  induction l with
  | nil => simp
  | cons p l ih =>
    have h : ∀ e : Ω → Bool, (((p :: l).filter fun q => g q.1 && e q.1).map Prod.snd).sum
        = (if e p.1 = true then (if g p.1 = true then p.2 else 0) else 0)
          + ((l.filter fun q => g q.1 && e q.1).map Prod.snd).sum := by
      intro e
      by_cases hg : g p.1 = true <;> by_cases he : e p.1 = true <;> simp [hg, he]
    have h1 : E.countP (fun e => e p.1) • (if g p.1 = true then p.2 else 0)
        = if g p.1 = true then p.2 else 0 := by
      rcases eq_or_ne p.2 0 with h0 | h0
      · simp [h0]
      · rw [hE' p (by simp) h0, one_smul]
    simp only [h]
    rw [List.sum_map_add, ih fun q hq => hE' q (by simp [hq]),
      sum_map_ite_countP E (fun e => e p.1), h1]
    by_cases hg : g p.1 = true <;> simp [hg]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the probabilities of the cells of a partition add up to the mass of the law.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`: the arithmetic of the masses
* `s`: the setting
* `σ`: the strategy
* `E`: the list of cells
* `hE`: the hypothesis that at every outcome which `σ` charges exactly one of them holds

The result is `∑_{e ∈ E} P_σ(e) = mass (law σ)`. -/
theorem sum_prob_partition (s : StratSetting K Str Ω) (σ : Str) (E : List (Ω → Bool))
    (hE : ∀ ω, (s.law σ).Charges ω → E.countP (fun e => e ω) = 1) :
    (E.map (s.prob σ)).sum = (s.law σ).mass := by
  have h := sum_mass_filter_partition (s.law σ) E hE fun _ => true
  simp only [Bool.true_and] at h
  refine h.trans ?_
  simp [FinDist.filter]

/-- at an outcome at which exactly one cell of each robot holds, exactly one conjunction of one
cell of each robot holds.

* `Ω`: the outcomes
* `L`: the robots, each a list of cells
* `ω`: the outcome
* `h`: the hypothesis that exactly one cell of each robot holds at `ω`

The result is that exactly one event of `conjCells L` holds at `ω`. -/
theorem countP_conjCells (L : List (List (Ω → Bool))) (ω : Ω)
    (h : ∀ cells ∈ L, cells.countP (fun c => c ω) = 1) :
    (conjCells L).countP (fun e => e ω) = 1 := by
  have key : ∀ E : List (Ω → Bool), E.countP (fun e => e ω)
      = (E.map fun e => if e ω = true then 1 else 0).sum := fun E => by
    rw [sum_map_ite_countP E (fun e => e ω) 1]
    simp
  rw [key]
  induction L with
  | nil =>
    rw [sum_conjCells_nil (V := ℕ) fun e => if e ω = true then 1 else 0]
    simp
  | cons l L ih =>
    rw [sum_conjCells_cons l L fun e => if e ω = true then 1 else 0]
    have h1 : ∀ e : Ω → Bool, (l.map fun c => if (c ω && e ω) = true then 1 else 0).sum
        = if e ω = true then 1 else 0 := by
      intro e
      by_cases he : e ω = true
      · simp only [he, Bool.and_true, ite_true]
        rw [← key, h l (by simp)]
      · simp [he]
    simp only [h1]
    exact ih fun cells hc => h cells (by simp [hc])

omit [IsStrictOrderedRing K] in
/-- **coalition merges keep the laws of a setting**: if every block consists of robots of `s`, the
merged setting satisfies `WFSupp` as well.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the scalars
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `blocks`: the grouping of robots into blocks
* `h`: the hypothesis that every member of a block is a robot of `s`

The result is `(coalition s blocks).WFSupp`. -/
theorem wfSupp_coalition (s : StratSetting K Str Ω) (hs : s.WFSupp)
    (blocks : List (List (List (Ω → Bool)))) (h : ∀ b ∈ blocks, ∀ cells ∈ b, cells ∈ s.robots) :
    (coalition s blocks).WFSupp where
  strats_ne := hs.strats_ne
  law_prob := hs.law_prob
  partition := by
    intro cells hc σ hσ ω hω
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
    exact countP_conjCells b ω fun cells hcells =>
      hs.partition cells (h b hb cells hcells) σ hσ ω hω

/-- in a setting that satisfies its laws at the outcomes that occur, some cell of each robot has a
positive probability under some strategy.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `cells`: the robot
* `hc`: the hypothesis that `cells` is a robot of `s`

The result is a cell `c` of the robot and a listed strategy `σ` with `0 < P_σ(c)`. -/
theorem exists_prob_pos_of_wfSupp (s : StratSetting K Str Ω) (hs : s.WFSupp)
    (cells : List (Ω → Bool)) (hc : cells ∈ s.robots) :
    ∃ c ∈ cells, ∃ σ ∈ s.strats, 0 < s.prob σ c := by
  obtain ⟨σ, hσ⟩ := List.exists_mem_of_ne_nil _ hs.strats_ne
  by_contra h
  push Not at h
  have h1 := sum_prob_partition s σ cells (hs.partition cells hc σ hσ)
  have h2 : (cells.map (s.prob σ)).sum ≤ 0 :=
    (List.sum_le_sum (g := fun _ => 0) fun c hcc => h c hcc σ hσ).trans_eq (by simp)
  rw [h1, (hs.law_prob σ hσ).2] at h2
  exact absurd h2 (not_le.2 one_pos)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- an outcome that the product law charges has a charged outcome at every coordinate.

* `K`: the scalars
* `Ω`: the outcomes of each draw
* `[Field K]`: the arithmetic of the weights
* `ds`: the laws
* `ω`: the list of outcomes
* `h`: the hypothesis that the product law charges `ω`
* `i`, `d`: a position and the law there
* `hi`: the hypothesis that `d` is the law at position `i`

The result is an outcome `a` with `ω[i] = a` that `d` charges. -/
theorem charges_seqLaw (ds : List (FinDist K Ω)) (ω : List Ω) (h : (seqLaw ds).Charges ω) (i : ℕ)
    (d : FinDist K Ω) (hi : ds[i]? = some d) : ∃ a, ω[i]? = some a ∧ d.Charges a := by
  induction ds generalizing ω i with
  | nil => simp at hi
  | cons e ds ih =>
    obtain ⟨a, ha, h1⟩ := FinDist.Charges.of_bind h
    obtain ⟨ω', hω', rfl⟩ := FinDist.charges_map_iff.1 h1
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      exact ⟨a, by simp, hi ▸ ha⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at hi ⊢
      exact ih ω' hω' i hi

/-- the product of probabilities is a probability.

* `K`: the scalars
* `Ω`: the outcomes of each draw
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `ds`: the laws
* `h`: the hypothesis that they are probabilities

The result is `(seqLaw ds).IsProb`. -/
theorem isProb_seqLaw (ds : List (FinDist K Ω)) (h : ∀ d ∈ ds, d.IsProb) : (seqLaw ds).IsProb := by
  induction ds with
  | nil => exact FinDist.isProb_pure _
  | cons d ds ih =>
    exact (h d (by simp)).bind fun _ _ _ => (ih fun e he => h e (by simp [he])).map _

/-- **product fleets satisfy the laws of a setting at the outcomes that occur.**

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of the components
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `ss`: the component settings
* `hss`: the hypothesis that every component satisfies these laws and has one robot

The result is `(StratSetting.prod ss).WFSupp`. -/
theorem wfSupp_prod (ss : List (StratSetting K Str Ω))
    (hss : ∀ s ∈ ss, s.WFSupp ∧ s.robots.length = 1) : (StratSetting.prod ss).WFSupp where
  strats_ne := by
    obtain ⟨σs, hσs⟩ := exists_mem_sections (ss.map StratSetting.strats) fun l hl => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hl
      exact (hss s hs).1.strats_ne
    exact List.ne_nil_of_mem hσs
  law_prob σs hσs := by
    refine isProb_seqLaw _ fun d hd => ?_
    rw [← List.map_uncurry_zip_eq_zipWith] at hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hd
    exact (hss p.1 (List.of_mem_zip hp).1).1.law_prob _
      (mem_of_mem_zip_sections StratSetting.strats ss σs hσs p hp)
  partition := by
    intro cells hc σs hσs ω hω
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hc
    have hσl : σs.length = ss.length := by simpa using List.mem_sections_length hσs
    have h1 : (List.zipWith (fun s σ => s.law σ) ss σs)[i]?
        = some (ss[i].law (σs[i]'(by omega))) := by
      rw [List.getElem?_zipWith, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem (by omega : i < σs.length)]
    obtain ⟨a, ha, h2⟩ := charges_seqLaw _ ω hω i _ h1
    have h3 : σs[i]'(by omega) ∈ ss[i].strats :=
      mem_of_mem_zip_sections StratSetting.strats ss σs hσs (ss[i], σs[i]'(by omega))
        (List.mem_iff_getElem.2 ⟨i, by simp [hσl, hi], by simp⟩)
    obtain ⟨h4, h5⟩ := hss ss[i] (List.getElem_mem hi)
    have h6 : ss[i].robots.headD [] ∈ ss[i].robots := by
      rw [← getD_zero_eq_headD]
      exact getD_mem_of_lt_length _ _ 0 (by omega)
    rw [List.countP_map]
    simpa only [Function.comp_def, ha, Option.any_some] using h4.partition _ h6 _ h3 a h2

end Field

end Steerability

end SafeAgents
