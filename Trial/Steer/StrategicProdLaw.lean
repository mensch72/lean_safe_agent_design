import SafeAgents.Steer.StrategicLists

/-!
# The product law of a product fleet (plan task 4.5, part (A))

Devices of the proof of Proposition 8(a) of the steerability note
(`Trial/Steer/StrategicProp8.lean`); the definitions are those of `SafeAgents/Steer/Strategic.lean`.
Nothing here carries a modelling choice.

* **Sections.**  For a choice of one member per position (`List.sections`): the sum of the
  products is the product of the sums (`sum_sections_prod`), and the maximum of the products of
  non-negative values is the product of the maxima (`maxD_sections_prod`), also when a list is
  empty, since `maxD 0 [] = 0`.
* **Product events.**  `prodEvent cs` is the event that coordinate `i` passes the cell `cs[i]`, for
  every `i`.  Its mass under `seqLaw` is the product of the masses (`mass_seqLaw_prodEvent`), and
  its capability in a product fleet is the product of the capabilities (`cap_prodEvent`).  The
  joint cells of a product fleet are the product events of the choices of one cell per component
  (`jointCells_prod`).

The marginals of the product law are in `Trial/Steer/StrategicProdCoord.lean`.
-/

namespace SafeAgents

namespace Steerability

open StratSetting

variable {K : Type}

variable {Str Ω : Type}

/-! ### Sums and maxima over the sections of a list of lists -/

section Sections

variable {S A B : Type}

/-- the sections of a list of lists whose members are mapped by a function that depends on the
position.

* `A`, `B`: the members before and after
* `g`: the function at each position
* `ls`: the list of lists

The result is that these sections are the sections of `ls`, mapped position by position. -/
theorem sections_mapIdx_map (g : ℕ → A → B) (ls : List (List A)) :
    (ls.mapIdx fun i l => l.map (g i)).sections = ls.sections.map fun cs => cs.mapIdx g := by
  induction ls generalizing g with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.mapIdx_cons, List.sections, ih fun i => g (i + 1), List.flatMap_map,
      List.map_flatMap, List.map_map, Function.comp_def]

/-- a member of the sections takes its member at each position from the list there.

* `as`: a list of actions
* `S`: the positions' data
* `A`: the members
* `opts`: the list of each datum
* `ss`: the data

The result: for every section `as` of the lists `opts s` and every pair `p = (s, a)` of
`ss.zip as`, `a ∈ opts s`. -/
theorem mem_of_mem_zip_sections (opts : S → List A) (ss : List S) :
    ∀ as ∈ (ss.map opts).sections, ∀ p ∈ ss.zip as, p.2 ∈ opts p.1 := by
  induction ss with
  | nil => intro as _ p hp; simp at hp
  | cons s ss ih =>
    intro as has p hp
    rw [List.map_cons, List.sections] at has
    obtain ⟨as', has', h1⟩ := List.mem_flatMap.1 has
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h1
    rw [List.zip_cons_cons] at hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ha
    · exact ih as' has' p hp

/-- **the sum over the sections of the products is the product of the sums.**

* `K`: the values, a commutative semiring
* `S`: the positions' data
* `A`: the members
* `[CommSemiring K]`: the sums and products of the values
* `φ`: the factor of a member at a position
* `opts`: the list of each datum
* `ss`: the data

The result is `∑_{as} ∏_i φ(ss[i], as[i]) = ∏_{s ∈ ss} ∑_{a ∈ opts s} φ(s, a)`, with `as` over the
sections of the lists `opts s`. -/
theorem sum_sections_prod [CommSemiring K] (φ : S → A → K) (opts : S → List A) (ss : List S) :
    ((ss.map opts).sections.map fun as => (List.zipWith φ ss as).prod).sum
      = (ss.map fun s => ((opts s).map (φ s)).sum).prod := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    rw [List.map_cons, List.sections, List.map_cons, List.prod_cons, ← ih,
      ← List.sum_map_mul_left, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun as _ => ?_)
    simp only [Function.comp_def, List.map_map, List.zipWith_cons_cons, List.prod_cons]
    rw [List.sum_map_mul_right]

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **the maximum over the sections of the products is the product of the maxima**, for
non-negative factors and with 0 as the maximum of the empty list.

* `K`: the values
* `S`: the positions' data
* `A`: the members
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the values
* `ψ`: the factor of a member at a position
* `opts`: the list of each datum
* `ss`: the data
* `h`: the hypothesis that every factor of a listed member is `≥ 0`

The result is `max_{as} ∏_i ψ(ss[i], as[i]) = ∏_{s ∈ ss} max_{a ∈ opts s} ψ(s, a)`, with `as` over
the sections of the lists `opts s`.  No list needs to be non-empty: if one is empty, both sides
are 0. -/
theorem maxD_sections_prod (ψ : S → A → K) (opts : S → List A) (ss : List S)
    (h : ∀ s ∈ ss, ∀ a ∈ opts s, 0 ≤ ψ s a) :
    maxD 0 ((ss.map opts).sections.map fun as => (List.zipWith ψ ss as).prod)
      = (ss.map fun s => maxD 0 ((opts s).map (ψ s))).prod := by
  induction ss with
  | nil => simp [maxD]
  | cons s ss ih =>
    have hs := h s (by simp)
    have hss : ∀ s' ∈ ss, ∀ a ∈ opts s', 0 ≤ ψ s' a := fun s' hs' => h s' (by simp [hs'])
    have hnn : ∀ as ∈ (ss.map opts).sections, 0 ≤ (List.zipWith ψ ss as).prod := by
      intro as has
      rw [← List.map_uncurry_zip_eq_zipWith]
      refine List.prod_nonneg fun x hx => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact hss p.1 (List.of_mem_zip hp).1 p.2 (mem_of_mem_zip_sections opts ss as has p hp)
    rw [List.map_cons, List.sections, List.map_cons, List.prod_cons, ← ih hss, List.map_flatMap]
    have hmem : ∀ x, x ∈ ((ss.map opts).sections.flatMap fun as =>
        ((opts s).map fun a => a :: as).map fun as => (List.zipWith ψ (s :: ss) as).prod) ↔
        ∃ a ∈ opts s, ∃ as ∈ (ss.map opts).sections, x = ψ s a * (List.zipWith ψ ss as).prod := by
      intro x
      simp only [List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨as, has, _, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨a, ha, as, has, by rw [List.zipWith_cons_cons, List.prod_cons]⟩
      · rintro ⟨a, ha, as, has, rfl⟩
        exact ⟨as, has, _, ⟨a, ha, rfl⟩, by rw [List.zipWith_cons_cons, List.prod_cons]⟩
    generalize ((ss.map opts).sections.flatMap fun as =>
      ((opts s).map fun a => a :: as).map fun as => (List.zipWith ψ (s :: ss) as).prod) = Q
      at hmem ⊢
    generalize (ss.map opts).sections = P at hnn hmem ⊢
    rcases eq_or_ne (opts s) [] with h1 | h1
    · have hQ : Q = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
        obtain ⟨a, ha, -⟩ := (hmem x).1 hx
        simp [h1] at ha
      simp [hQ, h1, maxD]
    rcases eq_or_ne P [] with h2 | h2
    · have hQ : Q = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
        obtain ⟨a, -, as, has, -⟩ := (hmem x).1 hx
        simp [h2] at has
      simp [hQ, h2, maxD]
    obtain ⟨a, ha, hMa⟩ := List.mem_map.1
      (maxD_attained (0 : K) ((opts s).map (ψ s)) (by simpa using h1))
    obtain ⟨as, has, hMas⟩ := List.mem_map.1
      (maxD_attained (0 : K) (P.map fun as => (List.zipWith ψ ss as).prod) (by simpa using h2))
    apply le_antisymm
    · obtain ⟨b, hb, bs, hbs, hx⟩ := (hmem _).1 (maxD_attained (0 : K) _
        (List.ne_nil_of_mem ((hmem _).2 ⟨a, ha, as, has, rfl⟩)))
      rw [hx]
      exact mul_le_mul (member_le_maxD _ _ _ (List.mem_map.2 ⟨b, hb, rfl⟩))
        (member_le_maxD _ _ _ (List.mem_map.2 ⟨bs, hbs, rfl⟩)) (hnn bs hbs)
        (hMa ▸ hs a ha)
    · rw [← hMa, ← hMas]
      exact member_le_maxD _ _ _ ((hmem _).2 ⟨a, ha, as, has, rfl⟩)

end Sections

/-! ### Product events under the product law -/

/-- the event that coordinate `i` of a list of outcomes exists and passes the cell `c`: the form
in which `StratSetting.prod` reads the cells of robot `i`.

* `Ω`: the outcomes
* `i`: the coordinate
* `c`: the cell, an event on the outcomes
* `ω`: the list of outcomes

The result is the truth value of `c (ω[i])`, and `false` if `ω` has no coordinate `i`. -/
def coordCell (i : ℕ) (c : Ω → Bool) (ω : List Ω) : Bool := ω[i]?.any c

/-- the product event of a list of cells: coordinate `i` passes the cell `cs[i]`, for every `i`.
Mathematically `c_1 × … × c_n`.

* `Ω`: the outcomes
* `cs`: the cells, one per coordinate
* `ω`: the list of outcomes

The result is the truth value of `∀ i < cs.length, cs[i] (ω[i])`. -/
def prodEvent (cs : List (Ω → Bool)) (ω : List Ω) : Bool :=
  (cs.mapIdx coordCell).all fun c => c ω

/-- the product event of `c :: cs` at `a :: ω`.

* `Ω`: the outcomes
* `c`, `cs`: the first cell and the others
* `a`, `ω`: the first outcome and the others

The result is the conjunction of `c a` and `prodEvent cs ω`. -/
theorem prodEvent_cons (c : Ω → Bool) (cs : List (Ω → Bool)) (a : Ω) (ω : List Ω) :
    prodEvent (c :: cs) (a :: ω) = (c a && prodEvent cs ω) := by
  simp only [prodEvent, List.mapIdx_cons, List.all_cons]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_mapIdx, forall_exists_index]
  constructor
  · rintro h _ i hi rfl
    exact h _ i hi rfl
  · rintro h _ i hi rfl
    exact h _ i hi rfl

/-- the mass of an event as the expectation of its indicator.

* `K`: the scalars
* `Ω`: the outcomes
* `[Semiring K]`: the arithmetic of the weights
* `d`: the weighted list of outcomes
* `g`: the event

The result is `d(g) = E_d 1[g]`. -/
theorem mass_filter_ind [Semiring K] (d : FinDist K Ω) (g : Ω → Bool) :
    (d.filter g).mass = d.expect fun ω => if g ω = true then (1 : K) else 0 := by
  obtain ⟨l⟩ := d
  simp only [FinDist.mass, FinDist.filter, FinDist.expect]
  induction l with
  | nil => rfl
  | cons p l ih =>
    by_cases hp : g p.1 = true
    · simp only [hp, List.filter_cons, ite_true, List.map_cons, List.sum_cons, smul_eq_mul,
        mul_one] at ih ⊢
      rw [ih]
    · simp only [hp, List.filter_cons, ite_false, Bool.false_eq_true, List.map_cons, List.sum_cons,
        smul_eq_mul, mul_zero, zero_add] at ih ⊢
      rw [ih]

/-- **the mass of a product event under the product law** is the product of the masses.

* `K`: the scalars
* `Ω`: the outcomes
* `[CommSemiring K]`: the arithmetic of the weights
* `ds`: the laws, one per coordinate
* `cs`: the cells, one per coordinate
* `h`: the hypothesis that there are as many cells as laws

The result is `(P_1 ⊗ … ⊗ P_n)(c_1 × … × c_n) = P_1(c_1) ⋯ P_n(c_n)`.  It is algebra: the weights
need not be non-negative and the masses need not be 1. -/
theorem mass_seqLaw_prodEvent [CommSemiring K] (ds : List (FinDist K Ω)) (cs : List (Ω → Bool))
    (h : cs.length = ds.length) :
    ((seqLaw ds).filter (prodEvent cs)).mass
      = (List.zipWith (fun d c => (d.filter c).mass) ds cs).prod := by
  induction ds generalizing cs with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.1 h
    simp [seqLaw, FinDist.pure, FinDist.filter, FinDist.mass, prodEvent]
  | cons d ds ih =>
    cases cs with
    | nil => simp at h
    | cons c cs =>
      rw [List.zipWith_cons_cons, List.prod_cons, ← ih cs (by simpa using h), mass_filter_ind,
        seqLaw, FinDist.expect_bind, mass_filter_ind d, ← FinDist.expect_mul_const]
      congr 1
      funext a
      rw [FinDist.expect_map, mass_filter_ind, ← FinDist.expect_const_mul]
      congr 1
      funext ω
      rw [prodEvent_cons]
      by_cases h1 : c a = true <;> by_cases h2 : prodEvent cs ω = true <;> simp [h1, h2]

/-- three lists combined position by position, in two groupings.

* `as`, `bs`: a list
* `cs`: an element of `List γ`
* `α`, `β`, `γ`: the members of the three lists
* `δ`, `ε`: the intermediate and the final values
* `f`: the outer function
* `g`: the inner function

The leading ∀ binds the lists `as`, `bs`, `cs`.  The result is that combining `f (g a b) c` equals
combining the pairs `(a, c)` with `b`. -/
theorem zipWith_zipWith_eq_zip {α β γ δ ε : Type} (f : δ → γ → ε) (g : α → β → δ) :
    ∀ (as : List α) (bs : List β) (cs : List γ),
      List.zipWith f (List.zipWith g as bs) cs
        = List.zipWith (fun p b => f (g p.1 b) p.2) (as.zip cs) bs
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | _ :: _, _ :: _, [] => by simp
  | a :: as, b :: bs, c :: cs => by
      simp only [List.zipWith_cons_cons, List.zip_cons_cons, zipWith_zipWith_eq_zip f g as bs cs]

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **the capability of a product event in a product fleet** is the product of the capabilities.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of the components
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `ss`: the component settings
* `cs`: the cells, one per component
* `hlen`: the hypothesis that there are as many cells as components
* `h0`: the hypothesis that the probability of the cell of each component is `≥ 0` under every
  listed strategy of the component

The result is `p(c_1 × … × c_n) = p_1(c_1) ⋯ p_n(c_n)`. -/
theorem cap_prodEvent (ss : List (StratSetting K Str Ω)) (cs : List (Ω → Bool))
    (hlen : cs.length = ss.length)
    (h0 : ∀ p ∈ ss.zip cs, ∀ σ ∈ p.1.strats, 0 ≤ p.1.prob σ p.2) :
    (StratSetting.prod ss).cap (prodEvent cs)
      = (List.zipWith (fun s c => s.cap c) ss cs).prod := by
  have hmax := maxD_sections_prod
    (fun (p : StratSetting K Str Ω × (Ω → Bool)) σ => p.1.prob σ p.2) (fun p => p.1.strats)
    (ss.zip cs) h0
  have h1 : (ss.zip cs).map (fun p => p.1.strats) = ss.map StratSetting.strats := by
    rw [show (fun p : StratSetting K Str Ω × (Ω → Bool) => p.1.strats)
      = StratSetting.strats ∘ Prod.fst from rfl, ← List.map_map, List.map_fst_zip hlen.ge]
  rw [h1] at hmax
  rw [← List.map_uncurry_zip_eq_zipWith]
  refine Eq.trans (congrArg (maxD 0) (List.map_congr_left fun σs hσ => ?_)) hmax
  have hσl : σs.length = ss.length := by simpa using List.mem_sections_length hσ
  have hl : cs.length = (List.zipWith (fun s σ => s.law σ) ss σs).length := by
    rw [List.length_zipWith, hσl, min_self, hlen]
  show ((seqLaw (List.zipWith (fun s σ => s.law σ) ss σs)).filter (prodEvent cs)).mass = _
  rw [mass_seqLaw_prodEvent _ _ hl, zipWith_zipWith_eq_zip]
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **the joint cells of a product fleet** are the product events of the choices of one cell per
component.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of the components
* `[Field K]`: the field operations of the scalars
* `ss`: the component settings

The result is that `jointCells (prod ss)` lists the events `prodEvent cs` for the sections `cs` of
the components' lists of cells. -/
theorem jointCells_prod (ss : List (StratSetting K Str Ω)) :
    jointCells (StratSetting.prod ss)
      = (ss.map fun s => s.robots.headD []).sections.map prodEvent := by
  have h : (StratSetting.prod ss).robots
      = (ss.map fun s => s.robots.headD []).mapIdx fun i l => l.map (coordCell i) := by
    rw [List.mapIdx_eq_zipIdx_map, List.zipIdx_map, List.map_map]
    show (ss.mapIdx fun i s => (s.robots.headD []).map (coordCell i)) = _
    rw [List.mapIdx_eq_zipIdx_map]
    rfl
  rw [jointCells, conjCells, h, sections_mapIdx_map, List.map_map]
  rfl

end Steerability

end SafeAgents
