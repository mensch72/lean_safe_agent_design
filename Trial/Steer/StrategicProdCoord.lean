import Trial.Steer.StrategicProdLaw

/-!
# Trial: the robots of a product fleet keep their capabilities (plan task 4.5, part (A))

In a product fleet (`StratSetting.prod`) robot `i` reads coordinate `i` of the outcome.  If every
component has a strategy and its laws have mass 1, then robot `i` of the fleet has the attainment
capabilities `p(c)` and the prevention capabilities `q(c)` that it has in component `i` alone
(`attCaps_prod`, `prevCaps_prod`).  So the fleet aggregates of a product fleet are those of the
components' values: `fleetAttSteer_prod`, `fleetSteer_prod`.  The cells need not partition the
outcomes, and the weights need not be non-negative.

The proofs: the marginal of the product law at a coordinate is the law there
(`mass_seqLaw_coordCell`), and every strategy of component `i` occurs in a strategy of the fleet
(`exists_section`).
-/

namespace SafeAgents

namespace Steerability

open StratSetting

variable {K : Type}

variable {Str Ω : Type}

/-! ### Sections through a given member -/

/-- lists that are not empty have a section.

* `A`: the members
* `L`: the list of lists
* `hne`: the hypothesis that no list of `L` is empty

The result is a member of `L.sections`. -/
theorem exists_mem_sections {A : Type} (L : List (List A)) (hne : ∀ l ∈ L, l ≠ []) :
    ∃ s, s ∈ L.sections := by
  induction L with
  | nil => exact ⟨[], by simp⟩
  | cons l L ih =>
    obtain ⟨s, hs⟩ := ih fun l' hl' => hne l' (by simp [hl'])
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l (hne l (by simp))
    exact ⟨a :: s, List.mem_flatMap.2 ⟨s, hs, List.mem_map.2 ⟨a, ha, rfl⟩⟩⟩

/-- lists that are not empty have a section through each member.

* `A`: the members
* `L`: the list of lists
* `hne`: the hypothesis that no list of `L` is empty
* `i`, `l`, `a`: a position, the list there, and a member of it
* `hl`: the hypothesis that `l` is the list at position `i`
* `ha`: the hypothesis `a ∈ l`

The result is a section of `L` with the member `a` at position `i`. -/
theorem exists_section {A : Type} (L : List (List A)) (hne : ∀ l ∈ L, l ≠ []) (i : ℕ) (l : List A)
    (a : A) (hl : L[i]? = some l) (ha : a ∈ l) : ∃ s ∈ L.sections, s[i]? = some a := by
  induction L generalizing i with
  | nil => simp at hl
  | cons m L ih =>
    have hne' : ∀ l' ∈ L, l' ≠ [] := fun l' hl' => hne l' (by simp [hl'])
    cases i with
    | zero =>
      obtain rfl : m = l := by simpa using hl
      obtain ⟨s, hs⟩ := exists_mem_sections L hne'
      exact ⟨a :: s, List.mem_flatMap.2 ⟨s, hs, List.mem_map.2 ⟨a, ha, rfl⟩⟩, by simp⟩
    | succ i =>
      obtain ⟨s, hs, hsi⟩ := ih hne' i (by simpa using hl)
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil m (hne m (by simp))
      exact ⟨b :: s, List.mem_flatMap.2 ⟨s, hs, List.mem_map.2 ⟨b, hb, rfl⟩⟩, by simpa using hsi⟩

/-! ### The marginals of the product law -/

/-- the expectation of a constant under a law of mass 1.

* `K`: the scalars
* `A`: the points
* `[Semiring K]`: the arithmetic of the weights
* `d`: the law
* `hd`: the hypothesis that `d` has mass 1
* `k`: the constant

The result is `E_d k = k`. -/
theorem expect_const_eq {A : Type} [Semiring K] (d : FinDist K A) (hd : d.mass = 1) (k : K) :
    (d.expect fun _ => k) = k := by
  have h := FinDist.expect_mul_const d (fun _ => (1 : K)) k
  rw [← FinDist.mass_eq_expect, hd] at h
  simpa using h

/-- the mass of the product law is the product of the masses.

* `K`: the scalars
* `Ω`: the outcomes
* `[CommSemiring K]`: the arithmetic of the weights
* `ds`: the laws

The result is `(seqLaw ds).mass = ∏_d d.mass`. -/
theorem mass_seqLaw [CommSemiring K] (ds : List (FinDist K Ω)) :
    (seqLaw ds).mass = (ds.map FinDist.mass).prod := by
  induction ds with
  | nil => simp [seqLaw, FinDist.mass_pure]
  | cons d ds ih =>
    rw [seqLaw, FinDist.mass_bind, List.map_cons, List.prod_cons, ← ih,
      FinDist.mass_eq_expect d, ← FinDist.expect_mul_const]
    congr 1
    funext a
    rw [FinDist.mass_eq_expect, FinDist.expect_map, one_mul, FinDist.mass_eq_expect]

/-- **the marginal of the product law at a coordinate** is the law there, for laws of mass 1.

* `K`: the scalars
* `Ω`: the outcomes
* `[CommSemiring K]`: the arithmetic of the weights
* `ds`: the laws
* `h`: the hypothesis that every law has mass 1
* `i`, `d`: the coordinate and its law
* `hi`: the hypothesis that `d` is the law at coordinate `i`
* `c`: the cell

The result is `(P_1 ⊗ … ⊗ P_n)(ω_i ∈ c) = P_i(c)`. -/
theorem mass_seqLaw_coordCell [CommSemiring K] (ds : List (FinDist K Ω))
    (h : ∀ d ∈ ds, d.mass = 1) (i : ℕ) (d : FinDist K Ω) (hi : ds[i]? = some d) (c : Ω → Bool) :
    ((seqLaw ds).filter (coordCell i c)).mass = (d.filter c).mass := by
  induction ds generalizing i with
  | nil => simp at hi
  | cons e ds ih =>
    have h' : ∀ d ∈ ds, d.mass = 1 := fun d hd => h d (by simp [hd])
    rw [mass_filter_ind, seqLaw, FinDist.expect_bind]
    cases i with
    | zero =>
      obtain rfl : e = d := by simpa using hi
      have hm : (seqLaw ds).mass = 1 := by
        rw [mass_seqLaw]
        exact List.prod_eq_one fun x hx => by
          obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
          exact h' d hd
      rw [mass_filter_ind]
      congr 1
      funext a
      rw [FinDist.expect_map]
      exact expect_const_eq _ hm (if c a = true then (1 : K) else 0)
    | succ i =>
      have h1 : ∀ a, (((seqLaw ds).map (a :: ·)).expect fun ω =>
          if coordCell (i + 1) c ω = true then (1 : K) else 0) = (d.filter c).mass := by
        intro a
        rw [← ih h' i (by simpa using hi), FinDist.expect_map, mass_filter_ind]
        rfl
      simp only [h1]
      exact expect_const_eq _ (h e (by simp)) _

/-! ### The capabilities of the robots of a product fleet -/

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
/-- an event of the fleet whose probability is read off one component has the capability that the
component gives it.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of the components
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the scalars
* `ss`: the component settings
* `hne`: the hypothesis that every component has a strategy
* `i`, `s`: a position and the component there
* `hi`: the hypothesis that `s` is the component at position `i`
* `g`, `c`: an event of the fleet and one of the component
* `h`: the hypothesis that `P_σs(g) = P_σ(c)` for every strategy `σs` of the fleet with the
  strategy `σ` at position `i`

The result is `(prod ss).cap g = s.cap c`. -/
theorem cap_eq_of_coord (ss : List (StratSetting K Str Ω)) (hne : ∀ s ∈ ss, s.strats ≠ []) (i : ℕ)
    (s : StratSetting K Str Ω) (hi : ss[i]? = some s) (g : List Ω → Bool) (c : Ω → Bool)
    (h : ∀ σs ∈ (StratSetting.prod ss).strats, ∀ σ, σs[i]? = some σ →
      (StratSetting.prod ss).prob σs g = s.prob σ c) :
    (StratSetting.prod ss).cap g = s.cap c := by
  have hL : ∀ l ∈ ss.map StratSetting.strats, l ≠ [] := by
    intro l hl
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hl
    exact hne t ht
  have hLi : (ss.map StratSetting.strats)[i]? = some s.strats := by
    rw [List.getElem?_map, hi]
    rfl
  have hs : s.strats ≠ [] := hne s (List.mem_of_getElem? hi)
  obtain ⟨σs₀, hσs₀⟩ := exists_mem_sections _ hL
  apply le_antisymm
  · obtain ⟨σs, hσs, hx⟩ := List.mem_map.1
      (maxD_attained (0 : K) ((StratSetting.prod ss).strats.map fun σs =>
        (StratSetting.prod ss).prob σs g) (List.ne_nil_of_mem (List.mem_map.2 ⟨σs₀, hσs₀, rfl⟩)))
    have hσ := List.mem_sections.1 hσs
    have hlt : i < σs.length := by
      rw [hσ.length_eq, List.length_map]
      exact (List.getElem?_eq_some_iff.1 hi).1
    have hmem : σs[i] ∈ s.strats := by
      have h1 := (List.forall₂_iff_get.1 hσ).2 i hlt (by rw [← hσ.length_eq]; exact hlt)
      have h2 : (ss.map StratSetting.strats)[i]'(by rw [← hσ.length_eq]; exact hlt)
          = s.strats := (List.getElem?_eq_some_iff.1 hLi).2
      simp only [List.get_eq_getElem] at h1
      rwa [h2] at h1
    unfold cap
    rw [← hx, h σs hσs _ (List.getElem?_eq_getElem hlt)]
    exact member_le_maxD _ _ _ (List.mem_map.2 ⟨_, hmem, rfl⟩)
  · obtain ⟨σ, hσ, hx⟩ := List.mem_map.1
      (maxD_attained (0 : K) (s.strats.map fun σ => s.prob σ c) (by simpa using hs))
    obtain ⟨σs, hσs, hσi⟩ := exists_section _ hL i _ σ hLi hσ
    unfold cap
    rw [← hx, ← h σs hσs σ hσi]
    exact member_le_maxD _ _ _ (List.mem_map.2 ⟨σs, hσs, rfl⟩)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the probability that robot `i` of a product fleet shows the cell `c` is the one in component
`i`, for laws of mass 1.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of the components
* `[Field K]`: the field operations of the scalars
* `ss`: the component settings
* `hm`: the hypothesis that the laws of the listed strategies have mass 1
* `i`, `s`: a position and the component there
* `hi`: the hypothesis that `s` is the component at position `i`
* `c`: the cell
* `σs`: the strategy of the fleet
* `hσs`: the hypothesis that `σs` is a listed strategy of the fleet
* `σ`: the strategy of component `i` in it
* `hσ`: the hypothesis that `σ` is the member of `σs` at position `i`

The result is `P_σs(ω_i ∈ c) = P_σ(c)`, the latter in component `i`. -/
theorem prob_coordCell (ss : List (StratSetting K Str Ω))
    (hm : ∀ s ∈ ss, ∀ σ ∈ s.strats, (s.law σ).mass = 1) (i : ℕ) (s : StratSetting K Str Ω)
    (hi : ss[i]? = some s) (c : Ω → Bool) (σs : List Str)
    (hσs : σs ∈ (StratSetting.prod ss).strats) (σ : Str) (hσ : σs[i]? = some σ) :
    (StratSetting.prod ss).prob σs (coordCell i c) = s.prob σ c := by
  refine mass_seqLaw_coordCell _ ?_ i (s.law σ)
    (List.getElem?_zipWith_eq_some.2 ⟨s, σ, hi, hσ, rfl⟩) c
  intro d hd
  rw [← List.map_uncurry_zip_eq_zipWith] at hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hd
  exact hm p.1 (List.of_mem_zip hp).1 p.2
    (mem_of_mem_zip_sections StratSetting.strats ss σs hσs p hp)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the probability that robot `i` of a product fleet avoids the cell `c` is the one in component
`i`, for laws of mass 1.

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of the components
* `[Field K]`: the field operations of the scalars
* `ss`: the component settings
* `hm`: the hypothesis that the laws of the listed strategies have mass 1
* `i`, `s`: a position and the component there
* `hi`: the hypothesis that `s` is the component at position `i`
* `c`: the cell
* `σs`: the strategy of the fleet
* `hσs`: the hypothesis that `σs` is a listed strategy of the fleet
* `σ`: the strategy of component `i` in it
* `hσ`: the hypothesis that `σ` is the member of `σs` at position `i`

The result is `P_σs(ω_i ∉ c) = P_σ(¬c)`, the latter in component `i`. -/
theorem prob_not_coordCell (ss : List (StratSetting K Str Ω))
    (hm : ∀ s ∈ ss, ∀ σ ∈ s.strats, (s.law σ).mass = 1) (i : ℕ) (s : StratSetting K Str Ω)
    (hi : ss[i]? = some s) (c : Ω → Bool) (σs : List Str)
    (hσs : σs ∈ (StratSetting.prod ss).strats) (σ : Str) (hσ : σs[i]? = some σ) :
    ((StratSetting.prod ss).prob σs fun ω => !coordCell i c ω) = s.prob σ fun ω => !c ω := by
  have hmem : ∀ d ∈ List.zipWith (fun s σ => StratSetting.law s σ) ss σs, d.mass = 1 := by
    intro d hd
    rw [← List.map_uncurry_zip_eq_zipWith] at hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hd
    exact hm p.1 (List.of_mem_zip hp).1 p.2
      (mem_of_mem_zip_sections StratSetting.strats ss σs hσs p hp)
  have h1 : ((StratSetting.prod ss).law σs).mass = 1 := by
    show (seqLaw (List.zipWith (fun s σ => StratSetting.law s σ) ss σs)).mass = 1
    rw [mass_seqLaw]
    exact List.prod_eq_one fun x hx => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
      exact hmem d hd
  have h2 : (s.law σ).mass = 1 := by
    refine hmem _ (List.mem_of_getElem? (i := i) ?_)
    exact List.getElem?_zipWith_eq_some.2 ⟨s, σ, hi, hσ, rfl⟩
  have h3 := prob_coordCell ss hm i s hi c σs hσs σ hσ
  unfold prob at h3 ⊢
  rw [mass_filter_not, mass_filter_not, h1, h2, h3]

omit [IsStrictOrderedRing K] in
/-- **the attainment capabilities of the robots of a product fleet are those of the components.**

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of the components
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the scalars
* `ss`: the component settings, each read through its first robot
* `hne`: the hypothesis that every component has a strategy
* `hm`: the hypothesis that the laws of the listed strategies have mass 1

The result is that the list of the robots' lists of `p(c)` in `prod ss` is the list of the
components' lists of `p(c)`. -/
theorem attCaps_prod (ss : List (StratSetting K Str Ω)) (hne : ∀ s ∈ ss, s.strats ≠ [])
    (hm : ∀ s ∈ ss, ∀ σ ∈ s.strats, (s.law σ).mass = 1) :
    ((StratSetting.prod ss).robots.map fun cells => cells.map (StratSetting.prod ss).attCap)
      = ss.map fun s => (s.robots.headD []).map s.attCap := by
  refine List.ext_getElem? fun i => ?_
  show ((ss.mapIdx fun i s => (s.robots.headD []).map (coordCell i)).map _)[i]? = _
  rw [List.getElem?_map, List.getElem?_mapIdx, List.getElem?_map]
  cases hi : ss[i]? with
  | none => rfl
  | some s =>
    simp only [Option.map_some, List.map_map]
    exact congrArg some (List.map_congr_left fun c _ => cap_eq_of_coord ss hne i s hi _ _
      fun σs hσs σ hσ => prob_coordCell ss hm i s hi c σs hσs σ hσ)

omit [IsStrictOrderedRing K] in
/-- **the prevention capabilities of the robots of a product fleet are those of the components.**

* `K`: the scalars
* `Str`, `Ω`: the strategies and the outcomes of the components
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the scalars
* `ss`: the component settings, each read through its first robot
* `hne`: the hypothesis that every component has a strategy
* `hm`: the hypothesis that the laws of the listed strategies have mass 1

The result is that the list of the robots' lists of `q(c)` in `prod ss` is the list of the
components' lists of `q(c)`. -/
theorem prevCaps_prod (ss : List (StratSetting K Str Ω)) (hne : ∀ s ∈ ss, s.strats ≠ [])
    (hm : ∀ s ∈ ss, ∀ σ ∈ s.strats, (s.law σ).mass = 1) :
    ((StratSetting.prod ss).robots.map fun cells => cells.map (StratSetting.prod ss).prevCap)
      = ss.map fun s => (s.robots.headD []).map s.prevCap := by
  refine List.ext_getElem? fun i => ?_
  show ((ss.mapIdx fun i s => (s.robots.headD []).map (coordCell i)).map _)[i]? = _
  rw [List.getElem?_map, List.getElem?_mapIdx, List.getElem?_map]
  cases hi : ss[i]? with
  | none => rfl
  | some s =>
    simp only [Option.map_some, List.map_map]
    exact congrArg some (List.map_congr_left fun c _ => cap_eq_of_coord ss hne i s hi _ _
      fun σs hσs σ hσ => prob_not_coordCell ss hm i s hi c σs hσs σ hσ)

/-! ### The fleet aggregates of a product fleet -/

/-- the first member of a list, in the two forms that `StratSetting.prod` and the robots' values
use.

* `l`: a list of actions
* `A`: the members
* `d`: the value for the empty list

The leading ∀ binds the list `l`.  The result is `l.getD 0 d = l.headD d`. -/
theorem getD_zero_eq_headD {A : Type} (d : A) : ∀ l : List A, l.getD 0 d = l.headD d
  | [] => rfl
  | _ :: _ => rfl

/-- **F⁺ of a product fleet** is the aggregate (5) of the components' values S_r⁺.

* `Str`, `Ω`: the strategies and the outcomes of the components
* `ξ'`: the parameter of the aggregate
* `ζp`: the parameter `ζ′₊`
* `ss`: the component settings, each read through its first robot
* `hne`: the hypothesis that every component has a strategy
* `hm`: the hypothesis that the laws of the listed strategies have mass 1

The result is `fleetAttSteer ξ′ ζ′₊ (prod ss) = fleet ξ′ (attSteer ζ′₊ s 0)_s`. -/
theorem fleetAttSteer_prod (ξ' ζp : ℝ) (ss : List (StratSetting ℝ Str Ω))
    (hne : ∀ s ∈ ss, s.strats ≠ []) (hm : ∀ s ∈ ss, ∀ σ ∈ s.strats, (s.law σ).mass = 1) :
    fleetAttSteer ξ' ζp (StratSetting.prod ss) = fleet ξ' (ss.map fun s => attSteer ζp s 0) := by
  have h := congrArg (List.map (steerAtt ζp)) (attCaps_prod ss hne hm)
  rw [List.map_map, List.map_map] at h
  refine congrArg (fleet ξ') (h.trans (List.map_congr_left fun s _ => ?_))
  rw [attSteer, getD_zero_eq_headD]
  rfl

/-- **F of a product fleet** is the aggregate (5) of the components' values S_r.

* `Str`, `Ω`: the strategies and the outcomes of the components
* `ξ'`: the parameter of the aggregate
* `ζ'`: the parameter of the robots' functional
* `ss`: the component settings, each read through its first robot
* `hne`: the hypothesis that every component has a strategy
* `hm`: the hypothesis that the laws of the listed strategies have mass 1

The result is `fleetSteer ξ′ ζ′ (prod ss) = fleet ξ′ (steerR ζ′ s 0)_s`. -/
theorem fleetSteer_prod (ξ' ζ' : ℝ) (ss : List (StratSetting ℝ Str Ω))
    (hne : ∀ s ∈ ss, s.strats ≠ []) (hm : ∀ s ∈ ss, ∀ σ ∈ s.strats, (s.law σ).mass = 1) :
    fleetSteer ξ' ζ' (StratSetting.prod ss) = fleet ξ' (ss.map fun s => steerR ζ' s 0) := by
  have h := congrArg (List.map (steer ζ')) (prevCaps_prod ss hne hm)
  rw [List.map_map, List.map_map] at h
  refine congrArg (fleet ξ') (h.trans (List.map_congr_left fun s _ => ?_))
  rw [steerR, getD_zero_eq_headD]
  rfl

end Steerability

end SafeAgents
