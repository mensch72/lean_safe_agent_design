import Trial.Rules.EndlessChainGeneralRecursion
import Trial.Rules.EndlessChainGeneralProductContraction
import Trial.Rules.EndlessChainGeneralLadder
import Trial.Rules.EndlessChainGeneralStatics

/-!
# Coherence between the scalar, product and uniform finite-chain layers

The existing arbitrary finite chain development contains several presentations
of the same scalar fixed point equations:

* `GeneralChainRecursion.NestedFixedPoints` (backward scalar recursion),
* `GeneralChainProductContraction.generalChainProductMap` fixed points,
* `GeneralChainLadder.UniformNestedFixedPoints` (uniform probability/discount),
* `GeneralChainStatics.GeneralChainFixedPoints` (a list-based recursion).

This file proves that these presentations agree.  In particular it transports
existence and uniqueness statements between the scalar and product layers and
records the constant-reading ladder as a fixed point of the product map.
-/

namespace SafeAgents.OpenHier.GeneralChainScalarCoherence

open Set Function
open SafeAgents.OpenHier.GeneralChainRecursion
open SafeAgents.OpenHier.GeneralChainProductContraction
open SafeAgents.OpenHier.GeneralChainLadder
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel

/-! ### Relating the two `GeneralChainData` structures -/

/-- Pack scalar chain data, a reading law and an edge value into the data
structure used by the product contraction layer. -/
noncomputable def toProductData {n : ℕ}
    (φ : ℝ → ℝ) (D : GeneralChainRecursion.GeneralChainData n) (v : ℝ) :
    GeneralChainProductContraction.GeneralChainData n where
  φ := φ
  d₀ := D.d₀
  d₁ := D.d₁
  d₂ := D.d₂
  v := v

/-- The scalar room map is the product layer's room map at the packed data. -/
theorem roomMap_eq_generalChainRoomMap {n : ℕ} (φ : ℝ → ℝ)
    (D : GeneralChainRecursion.GeneralChainData n) (v : ℝ)
    (i : Fin n) (z x : ℝ) :
    GeneralChainRecursion.roomMap φ D i z x =
      GeneralChainProductContraction.generalChainRoomMap
        (toProductData φ D v) i z x := rfl

/-- **Nested scalar fixed points are exactly fixed points of the product map.** -/
theorem nestedFixedPoints_iff_isFixedPt {n : ℕ} (φ : ℝ → ℝ)
    (D : GeneralChainRecursion.GeneralChainData n) (v : ℝ)
    (w : GeneralChainRecursion.ChainValues n) :
    GeneralChainRecursion.NestedFixedPoints φ D v w ↔
      IsFixedPt (GeneralChainProductContraction.generalChainProductMap
        (toProductData φ D v)) w := by
  rw [GeneralChainProductContraction.isFixedPt_generalChainProductMap_iff]
  constructor
  · rintro ⟨hedge, hrooms⟩
    refine ⟨?_, ?_⟩
    · simpa [GeneralChainRecursion.edgeIndex, toProductData] using hedge
    · intro i
      have h := hrooms i
      simpa [GeneralChainRecursion.roomMap, GeneralChainRecursion.roomIndex,
        GeneralChainRecursion.nextIndex, toProductData,
        GeneralChainProductContraction.generalChainRoomMap] using h
  · rintro ⟨hedge, hrooms⟩
    refine ⟨?_, ?_⟩
    · simpa [GeneralChainRecursion.edgeIndex, toProductData] using hedge
    · intro i
      have h := hrooms i
      simpa [GeneralChainRecursion.roomMap, GeneralChainRecursion.roomIndex,
        GeneralChainRecursion.nextIndex, toProductData,
        GeneralChainProductContraction.generalChainRoomMap] using h

/-- A nested fixed point is a product fixed point. -/
theorem isFixedPt_of_nestedFixedPoints {n : ℕ} {φ : ℝ → ℝ}
    {D : GeneralChainRecursion.GeneralChainData n} {v : ℝ}
    {w : GeneralChainRecursion.ChainValues n}
    (hw : GeneralChainRecursion.NestedFixedPoints φ D v w) :
    IsFixedPt (GeneralChainProductContraction.generalChainProductMap
      (toProductData φ D v)) w :=
  (nestedFixedPoints_iff_isFixedPt φ D v w).1 hw

/-- A product fixed point is a nested scalar fixed point. -/
theorem nestedFixedPoints_of_isFixedPt {n : ℕ} {φ : ℝ → ℝ}
    {D : GeneralChainRecursion.GeneralChainData n} {v : ℝ}
    {w : GeneralChainRecursion.ChainValues n}
    (hw : IsFixedPt (GeneralChainProductContraction.generalChainProductMap
      (toProductData φ D v)) w) :
    GeneralChainRecursion.NestedFixedPoints φ D v w :=
  (nestedFixedPoints_iff_isFixedPt φ D v w).2 hw

/-- `PositiveValues` is coordinatewise positivity on `Fin (n+1)`. -/
theorem positiveValues_iff {n : ℕ} {w : GeneralChainRecursion.ChainValues n} :
    GeneralChainRecursion.PositiveValues w ↔ ∀ i, 0 < w i := Iff.rfl

/-- Every product fixed point is positive in all coordinates, including the
edge, as soon as the reading law maps into `[0,1]` and all data are
nonnegative. -/
theorem positiveValues_of_isFixedPt {n : ℕ} {φ : ℝ → ℝ}
    {D : GeneralChainRecursion.GeneralChainData n} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (hd₀ : ∀ i, 0 ≤ D.d₀ i) (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    {w : GeneralChainRecursion.ChainValues n}
    (hw : IsFixedPt (GeneralChainProductContraction.generalChainProductMap
      (toProductData φ D v)) w) :
    GeneralChainRecursion.PositiveValues w := by
  intro i
  exact GeneralChainProductContraction.generalChainProductMap_fixedPoint_pos
    (D := toProductData φ D v) hφ hv hd₀ hd₁ hd₂ hw i

/-- Every product fixed point lies in the common product interval. -/
theorem mem_generalChainDomain_of_isFixedPt {n : ℕ} {φ : ℝ → ℝ}
    {D : GeneralChainRecursion.GeneralChainData n} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (hd₀ : ∀ i, 0 ≤ D.d₀ i) (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    {w : GeneralChainRecursion.ChainValues n}
    (hw : IsFixedPt (GeneralChainProductContraction.generalChainProductMap
      (toProductData φ D v)) w) :
    w ∈ GeneralChainProductContraction.generalChainDomain (n := n) v :=
  GeneralChainProductContraction.generalChainProductMap_fixedPoint_mem_domain
    (D := toProductData φ D v) hφ hv hd₀ hd₁ hd₂ hw

/-! ### Existence and uniqueness transfers -/

/-- Existence of a positive nested fixed point is equivalent to existence of a
product fixed point in the common product interval. -/
theorem exists_positive_nestedFixedPoints_iff_exists_productFixedPoint {n : ℕ}
    {φ : ℝ → ℝ} {D : GeneralChainRecursion.GeneralChainData n} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (hd₀ : ∀ i, 0 ≤ D.d₀ i) (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i) :
    (∃ w : GeneralChainRecursion.ChainValues n,
        GeneralChainRecursion.PositiveValues w ∧
        GeneralChainRecursion.NestedFixedPoints φ D v w) ↔
      ∃ w ∈ GeneralChainProductContraction.generalChainDomain (n := n) v,
        IsFixedPt (GeneralChainProductContraction.generalChainProductMap
          (toProductData φ D v)) w := by
  constructor
  · rintro ⟨w, _hpos, hnest⟩
    refine ⟨w, ?_, isFixedPt_of_nestedFixedPoints hnest⟩
    exact mem_generalChainDomain_of_isFixedPt hφ hv hd₀ hd₁ hd₂
      (isFixedPt_of_nestedFixedPoints hnest)
  · rintro ⟨w, _hmem, hfix⟩
    exact ⟨w, positiveValues_of_isFixedPt hφ hv hd₀ hd₁ hd₂ hfix,
      nestedFixedPoints_of_isFixedPt hfix⟩

/-- A product contraction gives uniqueness of nested scalar fixed points. -/
theorem nestedFixedPoints_unique_of_productContraction {n : ℕ}
    {φ : ℝ → ℝ} {D : GeneralChainRecursion.GeneralChainData n} {v K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (hd₀ : ∀ i, 0 ≤ D.d₀ i) (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    (hcont : GeneralChainProductContractionOn (toProductData φ D v) K)
    {w w' : GeneralChainRecursion.ChainValues n}
    (hw : GeneralChainRecursion.NestedFixedPoints φ D v w)
    (hw' : GeneralChainRecursion.NestedFixedPoints φ D v w') : w = w' :=
  GeneralChainProductContraction.generalChainProductMap_fixedPoint_unique_global
    (D := toProductData φ D v) hφ hv hd₀ hd₁ hd₂ hcont
    (isFixedPt_of_nestedFixedPoints hw) (isFixedPt_of_nestedFixedPoints hw')

/-- A product contraction gives existence and uniqueness of a positive nested
scalar fixed point. -/
theorem exists_unique_nestedFixedPoints_of_productContraction {n : ℕ}
    {φ : ℝ → ℝ} {D : GeneralChainRecursion.GeneralChainData n} {v K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (hd₀ : ∀ i, 0 ≤ D.d₀ i) (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    (hcont : GeneralChainProductContractionOn (toProductData φ D v) K) :
    ∃ w : GeneralChainRecursion.ChainValues n,
      GeneralChainRecursion.PositiveValues w ∧
      GeneralChainRecursion.NestedFixedPoints φ D v w ∧
      ∀ w' : GeneralChainRecursion.ChainValues n,
        GeneralChainRecursion.PositiveValues w' →
        GeneralChainRecursion.NestedFixedPoints φ D v w' → w' = w := by
  obtain ⟨w, hfix, huniq⟩ :=
    GeneralChainProductContraction.generalChainProductMap_exists_unique
      (D := toProductData φ D v) hφ hv hd₀ hd₁ hd₂ hcont
  refine ⟨w, positiveValues_of_isFixedPt hφ hv hd₀ hd₁ hd₂ hfix,
    nestedFixedPoints_of_isFixedPt hfix, ?_⟩
  intro w' _ hw'
  exact huniq w' (isFixedPt_of_nestedFixedPoints hw')

/-- Room-local uniqueness of the scalar equations gives uniqueness of fixed
points of the product map. -/
theorem generalChainProductMap_fixedPoint_unique_of_roomUnique {n : ℕ}
    {φ : ℝ → ℝ} {D : GeneralChainRecursion.GeneralChainData n} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (hd₀ : ∀ i, 0 ≤ D.d₀ i) (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    (huniq : GeneralChainRecursion.RoomUnique φ D)
    {w w' : GeneralChainRecursion.ChainValues n}
    (hw : IsFixedPt (GeneralChainProductContraction.generalChainProductMap
      (toProductData φ D v)) w)
    (hw' : IsFixedPt (GeneralChainProductContraction.generalChainProductMap
      (toProductData φ D v)) w') : w = w' :=
  GeneralChainRecursion.nestedFixedPoints_unique huniq
    (positiveValues_of_isFixedPt hφ hv hd₀ hd₁ hd₂ hw)
    (positiveValues_of_isFixedPt hφ hv hd₀ hd₁ hd₂ hw')
    (nestedFixedPoints_of_isFixedPt hw) (nestedFixedPoints_of_isFixedPt hw')

/-- Room-local contraction gives uniqueness of fixed points of the product map. -/
theorem generalChainProductMap_fixedPoint_unique_of_contractionOn {n : ℕ}
    {φ : ℝ → ℝ} {D : GeneralChainRecursion.GeneralChainData n} {v K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (hd₀ : ∀ i, 0 ≤ D.d₀ i) (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hcontract : ∀ (i : Fin n) (z : ℝ), ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ),
      dist (GeneralChainRecursion.roomMap φ D i z x)
          (GeneralChainRecursion.roomMap φ D i z y) ≤ K * dist x y)
    {w w' : GeneralChainRecursion.ChainValues n}
    (hw : IsFixedPt (GeneralChainProductContraction.generalChainProductMap
      (toProductData φ D v)) w)
    (hw' : IsFixedPt (GeneralChainProductContraction.generalChainProductMap
      (toProductData φ D v)) w') : w = w' :=
  generalChainProductMap_fixedPoint_unique_of_roomUnique hφ hv hd₀ hd₁ hd₂
    (GeneralChainRecursion.roomUnique_of_contractionOn hK0 hK1 hcontract) hw hw'

/-- Strict monotonicity of `x - roomMap … x` gives uniqueness of fixed points of
the product map. -/
theorem generalChainProductMap_fixedPoint_unique_of_strictMono_sub {n : ℕ}
    {φ : ℝ → ℝ} {D : GeneralChainRecursion.GeneralChainData n} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (hd₀ : ∀ i, 0 ≤ D.d₀ i) (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    (hmono : ∀ (i : Fin n) (z : ℝ),
      StrictMonoOn (fun x => x - GeneralChainRecursion.roomMap φ D i z x)
        (Ioi (0 : ℝ)))
    {w w' : GeneralChainRecursion.ChainValues n}
    (hw : IsFixedPt (GeneralChainProductContraction.generalChainProductMap
      (toProductData φ D v)) w)
    (hw' : IsFixedPt (GeneralChainProductContraction.generalChainProductMap
      (toProductData φ D v)) w') : w = w' :=
  generalChainProductMap_fixedPoint_unique_of_roomUnique hφ hv hd₀ hd₁ hd₂
    (GeneralChainRecursion.roomUnique_of_strictMono_sub hmono) hw hw'

/-- Separate room-local Lipschitz bounds give uniqueness of nested scalar fixed
points through the product contraction theorem. -/
theorem nestedFixedPoints_unique_of_roomLipschitz {n : ℕ}
    {φ : ℝ → ℝ} {D : GeneralChainRecursion.GeneralChainData n} {v K : ℝ}
    {a b : Fin n → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (hd₀ : ∀ i, 0 ≤ D.d₀ i) (hd₁ : ∀ i, 0 ≤ D.d₁ i) (hd₂ : ∀ i, 0 ≤ D.d₂ i)
    (hLip : GeneralChainRoomLipschitz (toProductData φ D v) a b)
    (hK0 : 0 ≤ K) (hK1 : K < 1) (hsum : ∀ i, a i + b i ≤ K)
    {w w' : GeneralChainRecursion.ChainValues n}
    (hw : GeneralChainRecursion.NestedFixedPoints φ D v w)
    (hw' : GeneralChainRecursion.NestedFixedPoints φ D v w') : w = w' :=
  nestedFixedPoints_unique_of_productContraction hφ hv hd₀ hd₁ hd₂
    (GeneralChainProductContraction.generalChainProductContractionOn_of_roomLipschitz
      hLip hK0 hK1 hsum) hw hw'

/-! ### The uniform probability/discount ladder -/

/-- The uniform nested predicate of the ladder layer is the scalar nested
predicate for uniform durations and a constant reading probability. -/
theorem uniformNestedFixedPoints_iff_nestedFixedPoints (n : ℕ) (q d v : ℝ)
    (w : Fin (n + 1) → ℝ) :
    UniformNestedFixedPoints n q (expFactor 1 d) v w ↔
      GeneralChainRecursion.NestedFixedPoints (constantProbability q)
        (GeneralChainRecursion.GeneralChainData.uniform n d) v w := by
  unfold UniformNestedFixedPoints GeneralChainRecursion.NestedFixedPoints
    GeneralChainRecursion.roomMap GeneralChainRecursion.GeneralChainData.uniform
    GeneralChainRecursion.edgeIndex GeneralChainRecursion.roomIndex
    GeneralChainRecursion.nextIndex
  rfl

/-- The explicit ladder value is a nested scalar fixed point for uniform
durations. -/
theorem ladderValue_nestedFixedPoints {n : ℕ} {q d v : ℝ} (hd : 0 ≤ d) :
    GeneralChainRecursion.NestedFixedPoints (constantProbability q)
      (GeneralChainRecursion.GeneralChainData.uniform n d) v
      (ladderValue n (expFactor 1 d) v) :=
  (uniformNestedFixedPoints_iff_nestedFixedPoints n q d v _).1
    (ladderValue_nested (q := q) (v := v) (expFactor_one_le_one hd))

/-- The explicit ladder value is a fixed point of the product map for uniform
durations. -/
theorem ladderValue_isFixedPt {n : ℕ} {q d v : ℝ} (hd : 0 ≤ d) :
    IsFixedPt (GeneralChainProductContraction.generalChainProductMap
      (toProductData (constantProbability q)
        (GeneralChainRecursion.GeneralChainData.uniform n d) v))
      (ladderValue n (expFactor 1 d) v) :=
  isFixedPt_of_nestedFixedPoints (ladderValue_nestedFixedPoints hd)

/-- Every nested scalar fixed point for uniform durations is the explicit
ladder value. -/
theorem eq_ladderValue_of_nestedFixedPoints {n : ℕ} {q d v : ℝ}
    {w : Fin (n + 1) → ℝ} (hd : 0 ≤ d)
    (hw : GeneralChainRecursion.NestedFixedPoints (constantProbability q)
      (GeneralChainRecursion.GeneralChainData.uniform n d) v w) :
    w = ladderValue n (expFactor 1 d) v :=
  eq_ladderValue_of_uniformNested (q := q) (v := v) (expFactor_one_le_one hd)
    ((uniformNestedFixedPoints_iff_nestedFixedPoints n q d v w).2 hw)

end SafeAgents.OpenHier.GeneralChainScalarCoherence
