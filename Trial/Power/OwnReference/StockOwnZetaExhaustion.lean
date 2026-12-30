import Trial.Power.OwnReference.CompactExhaustion
import Trial.Power.OwnReference.StockOwnZetaGeneralProjection
import Trial.Power.OwnReference.StockOwnZetaSlice
import Trial.Power.OwnReference.StockOwnParameterEndpoints
import Trial.Power.OwnReference.StockOwnNoDiscount

/-!
# General-strength projection of unbounded `ζ` slices

The compact positive-`ζ` projection theorem has a common basepoint on every
interval `[a,b]` with fixed left endpoint `a`.  Compact exhaustion therefore
gives the full half-line `[a,∞)`, without any uniqueness assumption.  If one
positive fibre has a unique fixed point, that point is also a common basepoint
for intervals on both sides, and the same argument covers all of `(0,∞)`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.GeneralZetaExhaustion

open Set Filter Function
open scoped Topology

open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.GeneralBetaEtaZeta
open SafeAgents.StockChain.OwnFixedPoint.GeneralZetaStrengthProjection
open SafeAgents.StockChain.OwnFixedPoint.CompactExhaustion
open SafeAgents.StockChain.OwnFixedPoint.ParameterEndpoints
open SafeAgents.StockChain.OwnFixedPoint.NoDiscount
open SafeAgents.StockChain.OwnFixedPoint.ZetaSlice

/-- The raw own-reference fixed-point slice over all positive `ζ`. -/
noncomputable def stockOwnSζPositive (β γh γr η : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ioi 0 ∧ p.2 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧
    stockOwnFixedPoint γh p.1 γr η β p.2}

/-- The least fixed point at the left endpoint belongs to its compact slice. -/
theorem mem_stockOwnSζIcc_least_left
    (γh γr η β : ℝ) (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (a, stockOwnLeast γh a γr η β) ∈ stockOwnSζIcc β γh γr η a b := by
  have hθ : 0 < η / a := div_pos hη ha
  exact ⟨⟨le_rfl, hab⟩, stockOwnLeast_mem hγh hθ hγr hβ,
    stockOwnLeast_fixedPoint hγh hθ hγr hβ⟩

/-- The least fixed point at `a` belongs to the full slice over `[a,∞)`. -/
theorem mem_stockOwnSζIci_least_left
    (γh γr η β : ℝ) (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) {a : ℝ} (ha : 0 < a) :
    (a, stockOwnLeast γh a γr η β) ∈ stockOwnSζIci β γh η γr a := by
  have hθ : 0 < η / a := div_pos hη ha
  exact ⟨Set.mem_Ici.mpr le_rfl, stockOwnLeast_mem hγh hθ hγr hβ,
    stockOwnLeast_fixedPoint hγh hθ hγr hβ⟩

/-- A compact positive `ζ` slice starting at `a` lies in the full half-line
slice starting at `a`. -/
theorem stockOwnSζIcc_subset_stockOwnSζIci
    {β γh γr η a b : ℝ} :
    stockOwnSζIcc β γh γr η a b ⊆ stockOwnSζIci β γh η γr a := by
  intro q hq
  exact ⟨hq.1.1, hq.2.1, hq.2.2⟩

/-- A compact positive `ζ` slice lies in the full positive slice. -/
theorem stockOwnSζIcc_subset_stockOwnSζPositive
    {β γh γr η a b : ℝ} (ha : 0 < a) :
    stockOwnSζIcc β γh γr η a b ⊆ stockOwnSζPositive β γh γr η := by
  intro q hq
  exact ⟨ha.trans_le hq.1.1, hq.2.1, hq.2.2⟩

/-- The component through the least fixed point at `a` projects onto the whole
unbounded slice `ζ ≥ a`, at arbitrary nonnegative strength. -/
theorem fst_connectedComponentIn_stockOwnSζIci_least_left_of_general
    (γh γr η β : ℝ) (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) {a : ℝ} (ha : 0 < a) :
    Prod.fst '' connectedComponentIn (stockOwnSζIci β γh η γr a)
      (a, stockOwnLeast γh a γr η β) = Set.Ici a := by
  apply image_connectedComponentIn_eq_of_compact_exhaustion
    (S := stockOwnSζIci β γh η γr a)
    (T := fun t : Set.Ici a => stockOwnSζIcc β γh γr η a t.1)
    (p := (a, stockOwnLeast γh a γr η β)) (f := Prod.fst) (A := Set.Ici a)
  · rintro r ⟨q, hq, rfl⟩
    exact hq.1
  · intro t
    exact mem_stockOwnSζIcc_least_left γh γr η β hγh hη hγr hβ ha t.2
  · intro t
    exact stockOwnSζIcc_subset_stockOwnSζIci
  · intro r hr
    refine ⟨⟨r, hr⟩, ?_⟩
    change r ∈ Prod.fst '' connectedComponentIn
      (stockOwnSζIcc β γh γr η a r) (a, stockOwnLeast γh a γr η β)
    rw [fst_connectedComponentIn_stockOwnSζIcc_least_left_of_general
      γh γr η β hγh hη hγr hβ ha hr]
    exact ⟨hr, le_rfl⟩

/-- Every positive `a` has a component in the full `ζ ≥ a` slice projecting
onto `[a,∞)`, with no small-strength or uniqueness hypothesis. -/
theorem exists_stockOwnSζIci_component_projection_of_general
    (γh γr η β : ℝ) (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) {a : ℝ} (ha : 0 < a) :
    ∃ p : ℝ × ℝ, p ∈ stockOwnSζIci β γh η γr a ∧
      Prod.fst '' connectedComponentIn (stockOwnSζIci β γh η γr a) p =
        Set.Ici a := by
  refine ⟨(a, stockOwnLeast γh a γr η β),
    mem_stockOwnSζIci_least_left γh γr η β hγh hη hγr hβ ha, ?_⟩
  exact fst_connectedComponentIn_stockOwnSζIci_least_left_of_general
    γh γr η β hγh hη hγr hβ ha

/-- If the right endpoint of a compact `ζ` interval has a unique fixed point,
that point lies in the component through the least fixed point at the left
endpoint. -/
theorem mem_connectedComponentIn_stockOwnSζIcc_of_unique_right
    (γh γr η β : ℝ) (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hunique : ∀ y : ℝ, stockOwnFixedPoint γh b γr η β y ↔ y = x) :
    (b, x) ∈ connectedComponentIn (stockOwnSζIcc β γh γr η a b)
      (a, stockOwnLeast γh a γr η β) := by
  have hproj := fst_connectedComponentIn_stockOwnSζIcc_least_left_of_general
    γh γr η β hγh hη hγr hβ ha hab
  have hbmem : b ∈ Prod.fst '' connectedComponentIn
      (stockOwnSζIcc β γh γr η a b) (a, stockOwnLeast γh a γr η β) := by
    rw [hproj]
    exact ⟨hab, le_rfl⟩
  rcases hbmem with ⟨q, hq, hqb⟩
  have hqS : q ∈ stockOwnSζIcc β γh γr η a b :=
    connectedComponentIn_subset _ _ hq
  have hqfix : stockOwnFixedPoint γh b γr η β q.2 := by
    have hfix := hqS.2.2
    rwa [hqb] at hfix
  have hqx : q.2 = x := (hunique q.2).1 hqfix
  have hqp : q = (b, x) := Prod.ext hqb hqx
  rwa [hqp] at hq

/-- At a unique left endpoint, the component through that unique fixed point
projects onto the whole compact interval. -/
theorem fst_connectedComponentIn_stockOwnSζIcc_of_unique_left
    (γh γr η β : ℝ) (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hunique : ∀ y : ℝ, stockOwnFixedPoint γh a γr η β y ↔ y = x) :
    Prod.fst '' connectedComponentIn (stockOwnSζIcc β γh γr η a b) (a, x) =
      Set.Icc a b := by
  have hleast : stockOwnLeast γh a γr η β = x :=
    (hunique _).1 (stockOwnLeast_fixedPoint hγh (div_pos hη ha) hγr hβ)
  simpa only [hleast] using
    (fst_connectedComponentIn_stockOwnSζIcc_least_left_of_general
      γh γr η β hγh hη hγr hβ ha hab)

/-- At a unique right endpoint, the component through that unique fixed point
projects onto the whole compact interval. -/
theorem fst_connectedComponentIn_stockOwnSζIcc_of_unique_right
    (γh γr η β : ℝ) (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hunique : ∀ y : ℝ, stockOwnFixedPoint γh b γr η β y ↔ y = x) :
    Prod.fst '' connectedComponentIn (stockOwnSζIcc β γh γr η a b) (b, x) =
      Set.Icc a b := by
  have hmem := mem_connectedComponentIn_stockOwnSζIcc_of_unique_right
    γh γr η β hγh hη hγr hβ ha hab hunique
  have hproj := fst_connectedComponentIn_stockOwnSζIcc_least_left_of_general
    γh γr η β hγh hη hγr hβ ha hab
  rwa [connectedComponentIn_eq hmem] at hproj

/-- A fixed point at a positive parameter belongs to the full positive slice. -/
theorem mem_stockOwnSζPositive_of_fixedPoint
    (γh γr η β : ℝ) (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) {a x : ℝ} (ha : 0 < a)
    (hx : stockOwnFixedPoint γh a γr η β x) :
    (a, x) ∈ stockOwnSζPositive β γh γr η := by
  refine ⟨ha, ?_, hx⟩
  exact ⟨stockOwnFixedPoint_ge_half hγh (div_pos hη ha) hγr hβ hx,
    (stockOwnFixedPoint_bounds hx).2.le⟩

/-- If one positive `ζ` fibre has a unique fixed point, the component through
that point projects onto the entire positive half-line.  On either side of the
basepoint, compact exhaustion uses the general compact projection theorem. -/
theorem fst_connectedComponentIn_stockOwnSζPositive_of_unique
    (γh γr η β : ℝ) (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) {Z x : ℝ} (hZ : 0 < Z)
    (hunique : ∀ y : ℝ, stockOwnFixedPoint γh Z γr η β y ↔ y = x) :
    Prod.fst '' connectedComponentIn (stockOwnSζPositive β γh γr η) (Z, x) =
      Set.Ioi 0 := by
  have hxfix : stockOwnFixedPoint γh Z γr η β x := (hunique x).2 rfl
  have hxmem : x ∈ Set.Icc (1 / 2 : ℝ) 1 :=
    ⟨stockOwnFixedPoint_ge_half hγh (div_pos hη hZ) hγr hβ hxfix,
      (stockOwnFixedPoint_bounds hxfix).2.le⟩
  let T : (Set.Ioc 0 Z ⊕ Set.Ici Z) → Set (ℝ × ℝ) := fun i => match i with
    | Sum.inl a => stockOwnSζIcc β γh γr η a.1 Z
    | Sum.inr b => stockOwnSζIcc β γh γr η Z b.1
  have hp : ∀ i, (Z, x) ∈ T i := by
    intro i
    cases i with
    | inl a =>
        change (Z, x) ∈ stockOwnSζIcc β γh γr η a.1 Z
        exact ⟨⟨a.2.2, le_rfl⟩, hxmem, hxfix⟩
    | inr b =>
        change (Z, x) ∈ stockOwnSζIcc β γh γr η Z b.1
        exact ⟨⟨le_rfl, b.2⟩, hxmem, hxfix⟩
  have hTS : ∀ i, T i ⊆ stockOwnSζPositive β γh γr η := by
    intro i q hq
    cases i with
    | inl a =>
        change q ∈ stockOwnSζIcc β γh γr η a.1 Z at hq
        exact ⟨a.2.1.trans_le hq.1.1, hq.2.1, hq.2.2⟩
    | inr b =>
        change q ∈ stockOwnSζIcc β γh γr η Z b.1 at hq
        exact ⟨hZ.trans_le hq.1.1, hq.2.1, hq.2.2⟩
  have hexhaust : ∀ r ∈ Set.Ioi (0 : ℝ), ∃ i,
      r ∈ Prod.fst '' connectedComponentIn (T i) (Z, x) := by
    intro r hr
    rcases le_total r Z with hrZ | hZr
    · let a : Set.Ioc 0 Z := ⟨r, hr, hrZ⟩
      refine ⟨Sum.inl a, ?_⟩
      change r ∈ Prod.fst '' connectedComponentIn
        (stockOwnSζIcc β γh γr η r Z) (Z, x)
      rw [fst_connectedComponentIn_stockOwnSζIcc_of_unique_right
        γh γr η β hγh hη hγr hβ hr hrZ hunique]
      exact ⟨le_rfl, hrZ⟩
    · let b : Set.Ici Z := ⟨r, hZr⟩
      refine ⟨Sum.inr b, ?_⟩
      change r ∈ Prod.fst '' connectedComponentIn
        (stockOwnSζIcc β γh γr η Z r) (Z, x)
      rw [fst_connectedComponentIn_stockOwnSζIcc_of_unique_left
        γh γr η β hγh hη hγr hβ hZ hZr hunique]
      exact ⟨hZr, le_rfl⟩
  apply image_connectedComponentIn_eq_of_compact_exhaustion
    (S := stockOwnSζPositive β γh γr η) (T := T)
    (p := (Z, x)) (f := Prod.fst) (A := Set.Ioi 0)
  · rintro r ⟨q, hq, rfl⟩
    exact hq.1
  · exact hp
  · exact hTS
  · exact hexhaust

/-- A unique positive fibre yields a component of the full positive slice with
projection `(0,∞)`. -/
theorem exists_stockOwnSζPositive_component_projection_of_unique
    (γh γr η β : ℝ) (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr)
    (hβ : 0 ≤ β) {Z x : ℝ} (hZ : 0 < Z)
    (hunique : ∀ y : ℝ, stockOwnFixedPoint γh Z γr η β y ↔ y = x) :
    ∃ p : ℝ × ℝ, p ∈ stockOwnSζPositive β γh γr η ∧
      Prod.fst '' connectedComponentIn (stockOwnSζPositive β γh γr η) p =
        Set.Ioi 0 := by
  have hxfix : stockOwnFixedPoint γh Z γr η β x := (hunique x).2 rfl
  refine ⟨(Z, x), mem_stockOwnSζPositive_of_fixedPoint
    γh γr η β hγh hη hγr hβ hZ hxfix, ?_⟩
  exact fst_connectedComponentIn_stockOwnSζPositive_of_unique
    γh γr η β hγh hη hγr hβ hZ hunique

/-- At zero strength, the midpoint component projects onto the whole positive
`ζ` half-line for every positive `γh` and nonnegative `γr`. -/
theorem fst_connectedComponentIn_stockOwnSζPositive_zero_beta
    (γh γr η : ℝ) (hγh : 0 < γh) (hη : 0 < η) (hγr : 0 ≤ γr)
    {e : ℝ} (he : 0 < e) :
    Prod.fst '' connectedComponentIn (stockOwnSζPositive 0 γh γr η)
      (e, 1 / 2) = Set.Ioi 0 := by
  apply fst_connectedComponentIn_stockOwnSζPositive_of_unique
    γh γr η 0 hγh hη hγr (le_refl 0) he
  intro y
  exact SafeAgents.StockChain.OwnFixedPoint.BetaStatics.stockOwnFixedPoint_zero_beta_iff
    γh e γr η y

/-- In the no-discount regime, every point of the explicit logistic branch has
full positive-`ζ` component projection. -/
theorem fst_connectedComponentIn_stockOwnSζPositive_zero_discount
    (γh η β : ℝ) (hγh : 0 < γh) (hη : 0 < η) (hβ : 0 ≤ β)
    {e : ℝ} (he : 0 < e) :
    Prod.fst '' connectedComponentIn (stockOwnSζPositive β γh 0 η)
      (e, stockLogistic (β * stockHoldAfter γh e 0 η)) = Set.Ioi 0 := by
  apply fst_connectedComponentIn_stockOwnSζPositive_of_unique
    γh 0 η β hγh hη (le_refl 0) hβ he
  intro y
  exact stockOwnFixedPoint_zero_discount_iff hγh (div_pos hη he)

/-- For `0 < γh ≤ 1` and positive robot discount, the explicit large-`ζ`
uniqueness endpoint gives a component projecting onto all positive `ζ`. -/
theorem exists_stockOwnSζPositive_component_projection_of_large_zeta_unique
    (γh γr η β : ℝ) (hγh : 0 < γh) (hγh1 : γh ≤ 1) (hη : 0 < η)
    (hγr : 0 < γr) (hβ : 0 ≤ β) :
    ∃ p : ℝ × ℝ, p ∈ stockOwnSζPositive β γh γr η ∧
      Prod.fst '' connectedComponentIn (stockOwnSζPositive β γh γr η) p =
        Set.Ioi 0 := by
  obtain ⟨Z, hZ, hunique⟩ := exists_large_zeta_unique_half hγh hγh1 hη hγr
  have hu : ∀ y : ℝ, stockOwnFixedPoint γh Z γr η β y ↔ y = 1 / 2 :=
    hunique Z le_rfl β
  exact exists_stockOwnSζPositive_component_projection_of_unique
    γh γr η β hγh hη hγr.le hβ hZ hu

end SafeAgents.StockChain.OwnFixedPoint.GeneralZetaExhaustion
