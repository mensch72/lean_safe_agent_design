import Mathlib

/-!
# Least-value selection for finite and compact families of behaviours

This file isolates the selection principle behind the sentence
`three_policyHarm_fits_and_unique_least_pick` of `Trial/Rules/EndlessHarm.lean`:
among a finite nonempty family of real values there is a least one, all least picks
take the same value, and pairwise distinct values give a unique pick.  We also
state the principle for behaviours that fit a predicate (`PicksLeastFit`), for
compact families under continuity, and for the tie case in which several
behaviours attain the same least value.
-/

namespace SafeAgents.LeastValueSelection

open Finset

/-! ## Finite least-value selection -/

section FinsetCase

variable {ι : Type*}

/-- `i` picks a least value of `W` on the finite set `s`. -/
def PicksLeastOn (s : Finset ι) (W : ι → ℝ) (i : ι) : Prop :=
  i ∈ s ∧ ∀ j ∈ s, W i ≤ W j

/-- A nonempty finite set has an element taking a least value. -/
theorem exists_picksLeastOn (s : Finset ι) (hs : s.Nonempty) (W : ι → ℝ) :
    ∃ i, PicksLeastOn s W i := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s W hs
  exact ⟨i, hi, fun j hj => hmin j hj⟩

/-- The least value of `W` on a nonempty finite set `s`. -/
noncomputable def leastOn (s : Finset ι) (hs : s.Nonempty) (W : ι → ℝ) : ℝ :=
  s.inf' hs W

theorem leastOn_le (s : Finset ι) (hs : s.Nonempty) (W : ι → ℝ) {i : ι} (hi : i ∈ s) :
    leastOn s hs W ≤ W i := by
  unfold leastOn
  exact Finset.inf'_le W hi

theorem le_leastOn (s : Finset ι) (hs : s.Nonempty) (W : ι → ℝ) {a : ℝ}
    (ha : ∀ i ∈ s, a ≤ W i) : a ≤ leastOn s hs W := by
  unfold leastOn
  exact Finset.le_inf' hs W ha

/-- The least value on a nonempty finite set is attained. -/
theorem exists_eq_leastOn (s : Finset ι) (hs : s.Nonempty) (W : ι → ℝ) :
    ∃ i ∈ s, W i = leastOn s hs W := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s W hs
  refine ⟨i, hi, le_antisymm ?_ (leastOn_le s hs W hi)⟩
  exact le_leastOn s hs W (fun j hj => hmin j hj)

/-- A member of `s` picks a least value exactly when it equals the least value. -/
theorem picksLeastOn_iff (s : Finset ι) (hs : s.Nonempty) (W : ι → ℝ) {i : ι} (hi : i ∈ s) :
    PicksLeastOn s W i ↔ W i = leastOn s hs W := by
  constructor
  · rintro ⟨-, h⟩
    exact le_antisymm (le_leastOn s hs W h) (leastOn_le s hs W hi)
  · intro h
    refine ⟨hi, fun j hj => ?_⟩
    rw [h]
    exact leastOn_le s hs W hj

/-- Two least picks on a finite set have the same value. -/
theorem value_eq_of_picksLeastOn (s : Finset ι) (hs : s.Nonempty) (W : ι → ℝ)
    (i j : ι) (hi : PicksLeastOn s W i) (hj : PicksLeastOn s W j) : W i = W j := by
  have ei : W i = leastOn s hs W := (picksLeastOn_iff s hs W hi.1).1 hi
  have ej : W j = leastOn s hs W := (picksLeastOn_iff s hs W hj.1).1 hj
  rw [ei, ej]

/-- The least value among the values on a finite nonempty set is unique. -/
theorem exists_unique_leastOn_value (s : Finset ι) (hs : s.Nonempty) (W : ι → ℝ) :
    ∃! v : ℝ, (∃ i ∈ s, W i = v) ∧ ∀ j ∈ s, v ≤ W j := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s W hs
  refine ⟨W i, ⟨⟨i, hi, rfl⟩, hmin⟩, ?_⟩
  rintro v ⟨⟨j, hj, hv⟩, hle⟩
  have h1 : v ≤ W i := hle i hi
  have h2 : W i ≤ v := by
    have := hmin j hj
    rwa [hv] at this
  exact le_antisymm h1 h2

/-- On a finite set with pairwise distinct values the least pick is unique. -/
theorem exists_unique_picksLeastOn_of_injOn (s : Finset ι) (hs : s.Nonempty)
    {W : ι → ℝ} (hW : Set.InjOn W (s : Set ι)) :
    ∃! i, PicksLeastOn s W i := by
  obtain ⟨i, hi⟩ := exists_picksLeastOn s hs W
  refine ⟨i, hi, ?_⟩
  intro j hj
  have hEq : W i = W j := value_eq_of_picksLeastOn s hs W i j hi hj
  exact (hW (by simpa using hi.1) (by simpa using hj.1) hEq).symm

end FinsetCase

section FintypeCase

variable {ι : Type*}

/-- `i` picks a least value of a real-valued family `W`. -/
def PicksLeastValue (W : ι → ℝ) (i : ι) : Prop := ∀ j, W i ≤ W j

variable [Fintype ι] [Nonempty ι]

/-- The least value of a finite nonempty real-valued family. -/
noncomputable def leastValue (W : ι → ℝ) : ℝ :=
  leastOn Finset.univ Finset.univ_nonempty W

theorem leastValue_le (W : ι → ℝ) (i : ι) : leastValue W ≤ W i :=
  leastOn_le Finset.univ Finset.univ_nonempty W (Finset.mem_univ i)

theorem le_leastValue (W : ι → ℝ) {a : ℝ} (ha : ∀ i, a ≤ W i) : a ≤ leastValue W :=
  le_leastOn Finset.univ Finset.univ_nonempty W (fun i _ => ha i)

theorem exists_eq_leastValue (W : ι → ℝ) : ∃ i, W i = leastValue W := by
  obtain ⟨i, -, hi⟩ := exists_eq_leastOn Finset.univ Finset.univ_nonempty W
  exact ⟨i, hi⟩

theorem exists_picksLeastValue (W : ι → ℝ) : ∃ i, PicksLeastValue W i := by
  obtain ⟨i, hi⟩ := exists_picksLeastOn Finset.univ Finset.univ_nonempty W
  exact ⟨i, fun j => hi.2 j (Finset.mem_univ j)⟩

theorem picksLeastValue_iff (W : ι → ℝ) (i : ι) :
    PicksLeastValue W i ↔ W i = leastValue W := by
  have h := picksLeastOn_iff Finset.univ Finset.univ_nonempty W (Finset.mem_univ i)
  simpa [PicksLeastValue, PicksLeastOn, leastValue] using h

theorem value_eq_of_picksLeastValue (W : ι → ℝ) (i j : ι)
    (hi : PicksLeastValue W i) (hj : PicksLeastValue W j) : W i = W j := by
  rw [(picksLeastValue_iff W i).1 hi, (picksLeastValue_iff W j).1 hj]

theorem exists_unique_picksLeastValue (W : ι → ℝ) (hW : Function.Injective W) :
    ∃! i, PicksLeastValue W i := by
  obtain ⟨i, hi⟩ := exists_picksLeastValue W
  refine ⟨i, hi, ?_⟩
  intro j hj
  exact (hW (value_eq_of_picksLeastValue W i j hi hj)).symm

/-- Pairwise distinct values give a unique least pick. -/
theorem exists_unique_picksLeastValue_of_pairwiseDistinct (W : ι → ℝ)
    (hW : ∀ i j, i ≠ j → W i ≠ W j) : ∃! i, PicksLeastValue W i := by
  refine exists_unique_picksLeastValue W ?_
  intro i j hij
  by_contra hne
  exact hW i j hne hij

/-- The set of least-value indices of a finite nonempty family. -/
noncomputable def leastValueSet (W : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i => W i = leastValue W

theorem mem_leastValueSet (W : ι → ℝ) (i : ι) :
    i ∈ leastValueSet W ↔ W i = leastValue W := by
  simp [leastValueSet]

theorem leastValueSet_nonempty (W : ι → ℝ) : (leastValueSet W).Nonempty := by
  obtain ⟨i, hi⟩ := exists_eq_leastValue W
  exact ⟨i, (mem_leastValueSet W i).2 hi⟩

theorem picksLeastValue_of_mem_leastValueSet (W : ι → ℝ) {i : ι}
    (hi : i ∈ leastValueSet W) : PicksLeastValue W i :=
  (picksLeastValue_iff W i).2 ((mem_leastValueSet W i).1 hi)

theorem mem_leastValueSet_of_picksLeastValue (W : ι → ℝ) {i : ι}
    (hi : PicksLeastValue W i) : i ∈ leastValueSet W :=
  (mem_leastValueSet W i).2 ((picksLeastValue_iff W i).1 hi)

theorem leastValueSet_value (W : ι → ℝ) {i : ι} (hi : i ∈ leastValueSet W) :
    W i = leastValue W :=
  (mem_leastValueSet W i).1 hi

theorem leastValueSet_picks_iff (W : ι → ℝ) (i : ι) :
    i ∈ leastValueSet W ↔ PicksLeastValue W i := by
  rw [mem_leastValueSet, picksLeastValue_iff]

theorem leastValueSet_values_eq (W : ι → ℝ) {i j : ι}
    (hi : i ∈ leastValueSet W) (hj : j ∈ leastValueSet W) : W i = W j := by
  rw [leastValueSet_value W hi, leastValueSet_value W hj]

theorem card_leastValueSet_pos (W : ι → ℝ) : 0 < (leastValueSet W).card :=
  Finset.card_pos.2 (leastValueSet_nonempty W)

theorem card_leastValueSet_eq_one_iff (W : ι → ℝ) :
    (leastValueSet W).card = 1 ↔ ∃! i, PicksLeastValue W i := by
  constructor
  · intro hcard
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hcard
    refine ⟨i, ?_, ?_⟩
    · exact picksLeastValue_of_mem_leastValueSet W (by rw [hi]; simp)
    · intro j hj
      have hjm : j ∈ leastValueSet W := mem_leastValueSet_of_picksLeastValue W hj
      rw [hi] at hjm
      simpa using hjm
  · rintro ⟨i, hi, huniq⟩
    have hset : leastValueSet W = {i} := by
      ext j
      simp only [leastValueSet_picks_iff, Finset.mem_singleton]
      constructor
      · intro hj
        exact huniq j hj
      · rintro rfl
        exact hi
    rw [hset]
    simp

/-- A canonical least-value pick. -/
noncomputable def leastPick (W : ι → ℝ) : ι :=
  Classical.choose (exists_picksLeastValue W)

theorem leastPick_spec (W : ι → ℝ) : PicksLeastValue W (leastPick W) :=
  Classical.choose_spec (exists_picksLeastValue W)

theorem leastPick_value (W : ι → ℝ) : W (leastPick W) = leastValue W :=
  (picksLeastValue_iff W (leastPick W)).1 (leastPick_spec W)

theorem leastPick_mem_leastValueSet (W : ι → ℝ) : leastPick W ∈ leastValueSet W :=
  mem_leastValueSet_of_picksLeastValue W (leastPick_spec W)

theorem picksLeastValue_iff_eq_leastPick (W : ι → ℝ) (hW : Function.Injective W) (i : ι) :
    PicksLeastValue W i ↔ i = leastPick W := by
  constructor
  · intro hi
    exact hW (value_eq_of_picksLeastValue W i (leastPick W) hi (leastPick_spec W))
  · rintro rfl
    exact leastPick_spec W

end FintypeCase

/-! ## Behaviours that fit: finite, compact, and ties -/

section Fitting

variable {B : Type*}

/-- A behaviour is a least-value fit when it fits and no fitting behaviour has a lower value. -/
def PicksLeastFit (Fits : B → Prop) (harm : B → ℝ) (b : B) : Prop :=
  Fits b ∧ ∀ b', Fits b' → harm b ≤ harm b'

/-- A finite nonempty family of fitting behaviours has a least-value fit. -/
theorem exists_picksLeastFit [Fintype B] (Fits : B → Prop) (harm : B → ℝ)
    (hne : ∃ b, Fits b) : ∃ b, PicksLeastFit Fits harm b := by
  classical
  let s : Finset B := Finset.univ.filter Fits
  have hs : s.Nonempty := by
    obtain ⟨b, hb⟩ := hne
    exact ⟨b, by simp [s, hb]⟩
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image s harm hs
  refine ⟨b, ?_, fun b' hb' => ?_⟩
  · exact (Finset.mem_filter.1 hb).2
  · have hb's : b' ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ b', hb'⟩
    exact hmin b' hb's

/-- The least value among fitting behaviours is unique. -/
theorem exists_unique_leastFit_value [Fintype B] (Fits : B → Prop) (harm : B → ℝ)
    (hne : ∃ b, Fits b) :
    ∃! v : ℝ, (∃ b, Fits b ∧ harm b = v) ∧ ∀ b', Fits b' → v ≤ harm b' := by
  obtain ⟨b, hb, hmin⟩ := exists_picksLeastFit Fits harm hne
  refine ⟨harm b, ⟨⟨b, hb, rfl⟩, hmin⟩, ?_⟩
  rintro v ⟨⟨b', hb', hv⟩, hle⟩
  have h1 : v ≤ harm b := hle b hb
  have h2 : harm b ≤ v := by
    have := hmin b' hb'
    rwa [hv] at this
  exact le_antisymm h1 h2

/-- Pairwise distinct values on fitting behaviours give a unique fitting least pick. -/
theorem exists_unique_picksLeastFit_of_injOn [Fintype B] (Fits : B → Prop) (harm : B → ℝ)
    (hne : ∃ b, Fits b) (hinj : ∀ b b', Fits b → Fits b' → harm b = harm b' → b = b') :
    ∃! b, PicksLeastFit Fits harm b := by
  obtain ⟨b, hb⟩ := exists_picksLeastFit Fits harm hne
  refine ⟨b, hb, ?_⟩
  intro b' hb'
  exact (hinj b b' hb.1 hb'.1 (le_antisymm (hb.2 b' hb'.1) (hb'.2 b hb.1))).symm

/-- Behaviours that fit and attain a specified value `v`. -/
def LeastFitsAt (Fits : B → Prop) (harm : B → ℝ) (v : ℝ) : Set B :=
  {b | Fits b ∧ harm b = v}

/-- The tie case: when several behaviours fit with the same least value `v`, the set of
least-value fits is nonempty, consists precisely of the fitting minimisers, all its members
have value `v`, and every fitting minimiser belongs to it. -/
theorem tie_spec {Fits : B → Prop} {harm : B → ℝ} {v : ℝ}
    (hmin : (∃ b, Fits b ∧ harm b = v) ∧ ∀ b, Fits b → v ≤ harm b) :
    (LeastFitsAt Fits harm v).Nonempty ∧
      (∀ b ∈ LeastFitsAt Fits harm v, Fits b) ∧
      (∀ b ∈ LeastFitsAt Fits harm v, harm b = v) ∧
      (∀ b ∈ LeastFitsAt Fits harm v, ∀ b', Fits b' → harm b ≤ harm b') ∧
      (∀ b, Fits b → (∀ b', Fits b' → harm b ≤ harm b') → b ∈ LeastFitsAt Fits harm v) := by
  obtain ⟨⟨b₀, hb₀, hb₀v⟩, hle⟩ := hmin
  refine ⟨⟨b₀, hb₀, hb₀v⟩, ?_, ?_, ?_, ?_⟩
  · intro b hb
    exact hb.1
  · intro b hb
    exact hb.2
  · intro b hb b' hb'
    rw [hb.2]
    exact hle b' hb'
  · intro b hb hbmin
    refine ⟨hb, le_antisymm ?_ ?_⟩
    · have := hbmin b₀ hb₀
      rwa [hb₀v] at this
    · exact hle b hb

/-- For a finite fitting family, the least value exists, and the tie set at that
value is nonempty and consists exactly of the fitting minimisers. -/
theorem finite_tie_spec [Fintype B] (Fits : B → Prop) (harm : B → ℝ)
    (hne : ∃ b, Fits b) :
    ∃ v : ℝ, ((∃ b, Fits b ∧ harm b = v) ∧ ∀ b, Fits b → v ≤ harm b) ∧
      (LeastFitsAt Fits harm v).Nonempty ∧
      (∀ b, b ∈ LeastFitsAt Fits harm v ↔ PicksLeastFit Fits harm b) := by
  obtain ⟨v, hmin⟩ := exists_unique_leastFit_value Fits harm hne
  obtain ⟨⟨hlow, hbound⟩, _hvuniq⟩ := hmin
  obtain ⟨b₀, hb₀⟩ := hlow
  obtain ⟨hb₀fits, hb₀v⟩ := hb₀
  refine ⟨v, ⟨⟨b₀, hb₀fits, hb₀v⟩, hbound⟩, ⟨b₀, hb₀fits, hb₀v⟩, ?_⟩
  intro b
  constructor
  · intro hb
    refine ⟨hb.1, fun b' hb' => ?_⟩
    rw [hb.2]
    exact hbound b' hb'
  · intro hb
    refine ⟨hb.1, le_antisymm ?_ ?_⟩
    · have := hb.2 b₀ hb₀fits
      rwa [hb₀v] at this
    · exact hbound b hb.1

end Fitting

/-! ## Finite families and compact families of fitting behaviours -/

section FiniteFamily

variable {B : Type*}

/-- A nonempty finite family of fitting behaviours has a member of least value. -/
theorem exists_picksLeastFit_of_finset (s : Finset B) (hs : s.Nonempty)
    (Fits : B → Prop) (harm : B → ℝ) (hfit : ∀ b ∈ s, Fits b) :
    ∃ b ∈ s, Fits b ∧ ∀ b' ∈ s, Fits b' → harm b ≤ harm b' := by
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image s harm hs
  exact ⟨b, hb, hfit b hb, fun b' hb' _ => hmin b' hb'⟩

/-- On a finite family, all least-value fitting members have the same value. -/
theorem value_eq_of_picksLeastFit_of_finset (s : Finset B) (Fits : B → Prop)
    (harm : B → ℝ) (hfit : ∀ b ∈ s, Fits b) {b b' : B} (hb : b ∈ s) (hb' : b' ∈ s)
    (hmin : ∀ c ∈ s, Fits c → harm b ≤ harm c)
    (hmin' : ∀ c ∈ s, Fits c → harm b' ≤ harm c) : harm b = harm b' :=
  le_antisymm (hmin b' hb' (hfit b' hb')) (hmin' b hb (hfit b hb))

/-- Pairwise distinct values on a finite family give a unique least-value fit. -/
theorem exists_unique_picksLeastFit_of_finset (s : Finset B) (hs : s.Nonempty)
    (Fits : B → Prop) (harm : B → ℝ) (hfit : ∀ b ∈ s, Fits b)
    (hinj : Set.InjOn harm (s : Set B)) :
    ∃! b, b ∈ s ∧ Fits b ∧ ∀ b' ∈ s, Fits b' → harm b ≤ harm b' := by
  obtain ⟨b, hb, hbF, hmin⟩ := exists_picksLeastFit_of_finset s hs Fits harm hfit
  refine ⟨b, ⟨hb, hbF, hmin⟩, ?_⟩
  rintro b' ⟨hb', hb'F, hmin'⟩
  have hEq : harm b = harm b' :=
    value_eq_of_picksLeastFit_of_finset s Fits harm hfit hb hb' hmin hmin'
  exact (hinj (by simpa using hb) (by simpa using hb') hEq).symm

end FiniteFamily

section CompactCase

variable {B : Type*} [TopologicalSpace B]

/-- A nonempty compact family of fitting behaviours with continuous value has a
least-value fit. -/
theorem exists_picksLeastFit_of_compact {Fits : B → Prop}
    (hcomp : IsCompact {b | Fits b}) (hne : ∃ b, Fits b)
    {harm : B → ℝ} (hcont : ContinuousOn harm {b | Fits b}) :
    ∃ b, PicksLeastFit Fits harm b := by
  obtain ⟨b, hb, hmin⟩ := hcomp.exists_isMinOn hne hcont
  exact ⟨b, hb, fun b' hb' => hmin hb'⟩

/-- The least value on a nonempty compact fitting family is unique. -/
theorem exists_unique_leastFit_value_of_compact {Fits : B → Prop}
    (hcomp : IsCompact {b | Fits b}) (hne : ∃ b, Fits b)
    {harm : B → ℝ} (hcont : ContinuousOn harm {b | Fits b}) :
    ∃! v : ℝ, (∃ b, Fits b ∧ harm b = v) ∧ ∀ b', Fits b' → v ≤ harm b' := by
  obtain ⟨b, hb, hmin⟩ := exists_picksLeastFit_of_compact hcomp hne hcont
  refine ⟨harm b, ⟨⟨b, hb, rfl⟩, hmin⟩, ?_⟩
  rintro v ⟨⟨b', hb', hv⟩, hle⟩
  have h1 : v ≤ harm b := hle b hb
  have h2 : harm b ≤ v := by
    have := hmin b' hb'
    rwa [hv] at this
  exact le_antisymm h1 h2

/-- Pairwise distinct values on a compact fitting family give a unique least-value fit. -/
theorem exists_unique_picksLeastFit_of_compact {Fits : B → Prop}
    (hcomp : IsCompact {b | Fits b}) (hne : ∃ b, Fits b)
    {harm : B → ℝ} (hcont : ContinuousOn harm {b | Fits b})
    (hinj : ∀ b b', Fits b → Fits b' → harm b = harm b' → b = b') :
    ∃! b, PicksLeastFit Fits harm b := by
  obtain ⟨b, hb⟩ := exists_picksLeastFit_of_compact hcomp hne hcont
  refine ⟨b, hb, ?_⟩
  intro b' hb'
  exact (hinj b b' hb.1 hb'.1 (le_antisymm (hb.2 b' hb'.1) (hb'.2 b hb.1))).symm

/-- Tie behaviour on a compact fitting family: the set of least-value fits is
nonempty and is exactly the set of fitting minimisers. -/
theorem compact_tie_spec {Fits : B → Prop}
    (hcomp : IsCompact {b | Fits b}) (hne : ∃ b, Fits b)
    {harm : B → ℝ} (hcont : ContinuousOn harm {b | Fits b}) :
    ∃ v : ℝ, ((∃ b, Fits b ∧ harm b = v) ∧ ∀ b, Fits b → v ≤ harm b) ∧
      (LeastFitsAt Fits harm v).Nonempty ∧
      (∀ b, b ∈ LeastFitsAt Fits harm v ↔ PicksLeastFit Fits harm b) := by
  obtain ⟨v, hmin⟩ := exists_unique_leastFit_value_of_compact hcomp hne hcont
  obtain ⟨⟨hlow, hbound⟩, _hvuniq⟩ := hmin
  obtain ⟨b₀, hb₀⟩ := hlow
  obtain ⟨hb₀fits, hb₀v⟩ := hb₀
  refine ⟨v, ⟨⟨b₀, hb₀fits, hb₀v⟩, hbound⟩, ⟨b₀, hb₀fits, hb₀v⟩, ?_⟩
  intro b
  constructor
  · intro hb
    refine ⟨hb.1, fun b' hb' => ?_⟩
    rw [hb.2]
    exact hbound b' hb'
  · intro hb
    refine ⟨hb.1, le_antisymm ?_ ?_⟩
    · have := hb.2 b₀ hb₀fits
      rwa [hb₀v] at this
    · exact hbound b hb.1

end CompactCase

/-! ## Least value with a least tie-break cost -/

section TieBreak

variable {B : Type*}

/-- Among a finite family of fitting behaviours, choose a least-value fit and, among
the fitting behaviours with that least value, one with least tie-break cost. -/
theorem exists_picksLeastFit_with_tiebreak [Fintype B] (Fits : B → Prop)
    (harm : B → ℝ) (tie : B → ℕ) (hne : ∃ b, Fits b) :
    ∃ b, PicksLeastFit Fits harm b ∧
      ∀ b', Fits b' → harm b' = harm b → tie b ≤ tie b' := by
  classical
  obtain ⟨v, hmin⟩ := exists_unique_leastFit_value Fits harm hne
  obtain ⟨⟨hlow, hbound⟩, _hvuniq⟩ := hmin
  obtain ⟨b₀, hb₀⟩ := hlow
  obtain ⟨hb₀fits, hb₀v⟩ := hb₀
  let Q : ℕ → Prop := fun n => ∃ b, Fits b ∧ harm b = v ∧ tie b = n
  have hQ : ∃ n, Q n := ⟨tie b₀, b₀, hb₀fits, hb₀v, rfl⟩
  have hspec := Nat.find_spec hQ
  obtain ⟨b, hb, hbv, hbt⟩ := hspec
  have hfind_le : ∀ b', Fits b' → harm b' = v → Nat.find hQ ≤ tie b' := by
    intro b' hb' hb'v
    exact Nat.find_min' hQ ⟨b', hb', hb'v, rfl⟩
  refine ⟨b, ⟨hb, fun b' hb' => ?_⟩, ?_⟩
  · rw [hbv]
    exact hbound b' hb'
  · intro b' hb' hb'eq
    have hb'v : harm b' = v := by rw [hb'eq, hbv]
    have := hfind_le b' hb' hb'v
    omega

end TieBreak

end SafeAgents.LeastValueSelection
