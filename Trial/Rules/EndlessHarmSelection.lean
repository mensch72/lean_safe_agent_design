import Trial.Rules.EndlessHarm
import Mathlib.Topology.Order.Compact

/-!
# Least-value selection among behaviours that fit

A least-value sentence selects a nonempty set of behaviours and determines their common
value, but it need not select a unique behaviour.  The finite results below use
`Finset.exists_min_image`; the compact result uses the extreme value theorem.  A secondary
criterion gives a genuine one-behaviour selection when the least-value behaviours are tied.
-/

namespace SafeAgents.OpenHier.FittingSelection

open Set

variable {ι B S α β : Type*}

/-- `i` belongs to `s` and has least `W`-value in `s`. -/
def PicksLeastValueOn [LinearOrder α] (s : Set ι) (W : ι → α) (i : ι) : Prop :=
  i ∈ s ∧ ∀ j ∈ s, W i ≤ W j

/-- Generalisation of `EndlessHarm.PicksLeastValue` from `Fin 3` and a fixed state to an
arbitrary index type and linearly ordered value type. -/
def PicksLeastValue [LinearOrder α] (W : ι → α) (i : ι) : Prop :=
  ∀ j, W i ≤ W j

/-- Least-value selection for values attached to a chosen state. -/
def PicksLeastValueAt [LinearOrder α] (W : ι → S → α) (s : S) (i : ι) : Prop :=
  PicksLeastValue (fun i => W i s) i

/-- A finite nonempty family has a least-value member. -/
theorem exists_picksLeastValue [Fintype ι] [Nonempty ι] [LinearOrder α]
    (W : ι → α) : ∃ i, PicksLeastValue W i := by
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ W Finset.univ_nonempty
  exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩

/-- A nonempty finite set has a least-value member. -/
theorem exists_picksLeastValueOn_finset [LinearOrder α]
    (s : Finset ι) (W : ι → α) (hs : s.Nonempty) :
    ∃ i, PicksLeastValueOn (s : Set ι) W i := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s W hs
  refine ⟨i, ?_, ?_⟩
  · simpa using hi
  · intro j hj
    exact hmin j (by simpa using hj)

/-- All least-value picks have the same value, including when there are ties. -/
theorem picksLeastValue_value_unique [LinearOrder α] {W : ι → α} {i j : ι}
    (hi : PicksLeastValue W i) (hj : PicksLeastValue W j) : W i = W j :=
  le_antisymm (hi j) (hj i)

/-- The same common-value statement for picks restricted to a set. -/
theorem picksLeastValueOn_value_unique [LinearOrder α] {s : Set ι} {W : ι → α} {i j : ι}
    (hi : PicksLeastValueOn s W i) (hj : PicksLeastValueOn s W j) : W i = W j :=
  le_antisymm (hi.2 j hj.1) (hj.2 i hi.1)

/-- Pairwise-distinct values, expressed as injectivity, make the least-value pick unique. -/
theorem picksLeastValue_unique_of_injective [LinearOrder α] {W : ι → α}
    (hW : Function.Injective W) {i j : ι}
    (hi : PicksLeastValue W i) (hj : PicksLeastValue W j) : i = j :=
  hW (picksLeastValue_value_unique hi hj)

/-- Existence and strict uniqueness of a least-value pick for pairwise-distinct values. -/
theorem existsUnique_picksLeastValue_of_injective [Fintype ι] [Nonempty ι] [LinearOrder α]
    {W : ι → α} (hW : Function.Injective W) : ∃! i, PicksLeastValue W i := by
  obtain ⟨i, hi⟩ := exists_picksLeastValue W
  refine ⟨i, hi, ?_⟩
  intro j hj
  exact picksLeastValue_unique_of_injective hW hj hi

/-- A fitting behaviour of least harm among all fitting behaviours. -/
def PicksLeastFitting [LinearOrder α] (Fits : B → Prop) (harm : B → α) (b : B) : Prop :=
  Fits b ∧ ∀ b', Fits b' → harm b ≤ harm b'

/-- The set selected by the least-value sentence in the presence of indifference. -/
def LeastFittingBehaviours [LinearOrder α] (Fits : B → Prop) (harm : B → α) : Set B :=
  {b | PicksLeastFitting Fits harm b}

/-- Least-harm selection in an indexed family; non-fitting indices are ignored. -/
def PicksLeastFittingIndex [LinearOrder α] (family : ι → B) (Fits : B → Prop)
    (harm : B → α) (i : ι) : Prop :=
  Fits (family i) ∧ ∀ j, Fits (family j) → harm (family i) ≤ harm (family j)

/-- Every finite indexed family with at least one fitting member has a least-harm fitting pick. -/
theorem exists_picksLeastFittingIndex [Fintype ι] [LinearOrder α]
    (family : ι → B) (Fits : B → Prop) (harm : B → α)
    (h : ∃ i, Fits (family i)) : ∃ i, PicksLeastFittingIndex family Fits harm i := by
  classical
  let s : Finset ι := Finset.univ.filter fun i => Fits (family i)
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := h
    refine ⟨i, ?_⟩
    simp [s, hi]
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s (fun i => harm (family i)) hs
  have hiFit : Fits (family i) := by
    have hi' : i ∈ (Finset.univ.filter fun i => Fits (family i)) := by
      simpa [s] using hi
    exact (Finset.mem_filter.1 hi').2
  refine ⟨i, hiFit, ?_⟩
  intro j hj
  apply hmin j
  simp [s, hj]

/-- The `Finset` form of least-harm selection among fitting behaviours. -/
theorem exists_picksLeastFitting_finset [LinearOrder α]
    (s : Finset B) (Fits : B → Prop) (harm : B → α)
    (h : ∃ b, b ∈ s ∧ Fits b) :
    ∃ b, b ∈ s ∧ Fits b ∧ ∀ b' ∈ s, Fits b' → harm b ≤ harm b' := by
  classical
  let t : Finset B := s.filter Fits
  have ht : t.Nonempty := by
    obtain ⟨b, hbs, hb⟩ := h
    refine ⟨b, ?_⟩
    simp [t, hbs, hb]
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image t harm ht
  have hb' : b ∈ s ∧ Fits b := by
    have hb'' : b ∈ s.filter Fits := by simpa [t] using hb
    exact Finset.mem_filter.1 hb''
  refine ⟨b, hb'.1, hb'.2, ?_⟩
  intro b' hbs hfit
  apply hmin b'
  simp [t, hbs, hfit]

/-- On a compact nonempty fitting set, continuous real-valued harm attains its minimum at a
fitting behaviour. -/
theorem exists_picksLeastFitting_of_compact [TopologicalSpace B]
    {Fits : B → Prop} {harm : B → ℝ}
    (hcompact : IsCompact {b | Fits b}) (hnonempty : ∃ b, Fits b)
    (hcont : ContinuousOn harm {b | Fits b}) :
    ∃ b, PicksLeastFitting Fits harm b := by
  obtain ⟨b, hb, hmin⟩ := hcompact.exists_isMinOn hnonempty hcont
  exact ⟨b, hb, fun b' hb' => hmin hb'⟩

/-- In the compact case the set of least-value fitting behaviours is nonempty. -/
theorem leastFittingBehaviours_nonempty_of_compact [TopologicalSpace B]
    {Fits : B → Prop} {harm : B → ℝ}
    (hcompact : IsCompact {b | Fits b}) (hnonempty : ∃ b, Fits b)
    (hcont : ContinuousOn harm {b | Fits b}) :
    (LeastFittingBehaviours Fits harm).Nonempty := by
  obtain ⟨b, hb⟩ := exists_picksLeastFitting_of_compact hcompact hnonempty hcont
  exact ⟨b, hb⟩

/-- Indifference does not change the selected value: all least-harm fitting behaviours have
the same harm. -/
theorem picksLeastFitting_value_unique [LinearOrder α]
    {Fits : B → Prop} {harm : B → α} {b b' : B}
    (hb : PicksLeastFitting Fits harm b) (hb' : PicksLeastFitting Fits harm b') :
    harm b = harm b' :=
  le_antisymm (hb.2 b' hb'.1) (hb'.2 b hb.1)

/-- If harm is injective on the fitting set, the least-harm fitting behaviour is unique. -/
theorem picksLeastFitting_unique_of_injOn [LinearOrder α]
    {Fits : B → Prop} {harm : B → α}
    (hinj : Set.InjOn harm {b | Fits b}) {b b' : B}
    (hb : PicksLeastFitting Fits harm b) (hb' : PicksLeastFitting Fits harm b') : b = b' :=
  hinj hb.1 hb'.1 (picksLeastFitting_value_unique hb hb')

/-- All least-harm picks in an indexed family have the same value. -/
theorem picksLeastFittingIndex_value_unique [LinearOrder α]
    {family : ι → B} {Fits : B → Prop} {harm : B → α} {i j : ι}
    (hi : PicksLeastFittingIndex family Fits harm i)
    (hj : PicksLeastFittingIndex family Fits harm j) :
    harm (family i) = harm (family j) :=
  le_antisymm (hi.2 j hj.1) (hj.2 i hi.1)

/-- Pairwise-distinct harm values on the fitting indices give strict uniqueness. -/
theorem picksLeastFittingIndex_unique_of_injOn [LinearOrder α]
    {family : ι → B} {Fits : B → Prop} {harm : B → α}
    (hinj : Set.InjOn (fun i => harm (family i)) {i | Fits (family i)}) {i j : ι}
    (hi : PicksLeastFittingIndex family Fits harm i)
    (hj : PicksLeastFittingIndex family Fits harm j) : i = j :=
  hinj hi.1 hj.1 (picksLeastFittingIndex_value_unique hi hj)

/-- Existence and strict uniqueness for a finite family with pairwise-distinct harm values. -/
theorem existsUnique_picksLeastFittingIndex_of_injective [Fintype ι] [LinearOrder α]
    (family : ι → B) (Fits : B → Prop) (harm : B → α)
    (h : ∃ i, Fits (family i)) (hinj : Function.Injective (fun i => harm (family i))) :
    ∃! i, PicksLeastFittingIndex family Fits harm i := by
  obtain ⟨i, hi⟩ := exists_picksLeastFittingIndex family Fits harm h
  refine ⟨i, hi, ?_⟩
  intro j hj
  apply picksLeastFittingIndex_unique_of_injOn (hinj.injOn) hj hi

/-- A secondary criterion applied only to the least-harm fitting behaviours.  The first
conjunct says that the pick itself fits and has least harm; the second compares the secondary
values of all behaviours tied at that least harm. -/
def PicksLeastThenFittingIndex [LinearOrder α] [LinearOrder β]
    (family : ι → B) (Fits : B → Prop) (harm : B → α) (tie : B → β) (i : ι) : Prop :=
  PicksLeastFittingIndex family Fits harm i ∧
    ∀ j, PicksLeastFittingIndex family Fits harm j → tie (family i) ≤ tie (family j)

/-- A finite family has a least-harm pick, with ties broken by a secondary criterion. -/
theorem exists_picksLeastThenFittingIndex [Fintype ι] [LinearOrder α] [LinearOrder β]
    (family : ι → B) (Fits : B → Prop) (harm : B → α) (tie : B → β)
    (h : ∃ i, Fits (family i)) : ∃ i, PicksLeastThenFittingIndex family Fits harm tie i := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_picksLeastFittingIndex family Fits harm h
  let s : Finset ι := Finset.univ.filter fun i => PicksLeastFittingIndex family Fits harm i
  have hs : s.Nonempty := by
    refine ⟨i₀, ?_⟩
    simp [s, hi₀]
  obtain ⟨i, hiMem, hmin⟩ := Finset.exists_min_image s (fun i => tie (family i)) hs
  have hiFit : PicksLeastFittingIndex family Fits harm i := by
    have hi' : i ∈ (Finset.univ.filter fun i => PicksLeastFittingIndex family Fits harm i) := by
      simpa [s] using hiMem
    exact (Finset.mem_filter.1 hi').2
  refine ⟨i, hiFit, ?_⟩
  intro j hj
  apply hmin j
  simp [s, hj]

/-- All picks after the secondary tie-break have the same secondary value. -/
theorem picksLeastThenFittingIndex_tie_unique [LinearOrder α] [LinearOrder β]
    {family : ι → B} {Fits : B → Prop} {harm : B → α} {tie : B → β} {i j : ι}
    (hi : PicksLeastThenFittingIndex family Fits harm tie i)
    (hj : PicksLeastThenFittingIndex family Fits harm tie j) :
    tie (family i) = tie (family j) :=
  le_antisymm (hi.2 j hj.1) (hj.2 i hi.1)

/-- The secondary criterion selects exactly one behaviour when its values are pairwise distinct
on the least-harm fitting indices. -/
theorem picksLeastThenFittingIndex_unique [LinearOrder α] [LinearOrder β]
    {family : ι → B} {Fits : B → Prop} {harm : B → α} {tie : B → β}
    (hinj : Set.InjOn (fun i => tie (family i))
      {i | PicksLeastFittingIndex family Fits harm i}) {i j : ι}
    (hi : PicksLeastThenFittingIndex family Fits harm tie i)
    (hj : PicksLeastThenFittingIndex family Fits harm tie j) : i = j :=
  hinj hi.1 hj.1 (picksLeastThenFittingIndex_tie_unique hi hj)

/-- Existence and uniqueness of a finite least-value pick with a strictly distinguishing
secondary tie-break. -/
theorem existsUnique_picksLeastThenFittingIndex [Fintype ι] [LinearOrder α] [LinearOrder β]
    (family : ι → B) (Fits : B → Prop) (harm : B → α) (tie : B → β)
    (h : ∃ i, Fits (family i))
    (hinj : Set.InjOn (fun i => tie (family i))
      {i | PicksLeastFittingIndex family Fits harm i}) :
    ∃! i, PicksLeastThenFittingIndex family Fits harm tie i := by
  obtain ⟨i, hi⟩ := exists_picksLeastThenFittingIndex family Fits harm tie h
  refine ⟨i, hi, ?_⟩
  intro j hj
  exact picksLeastThenFittingIndex_unique hinj hj hi

/-- A canonical one-behaviour choice for the finite least-value rule with secondary tie-break. -/
noncomputable def leastThenFittingChoice [Fintype ι] [LinearOrder α] [LinearOrder β]
    (family : ι → B) (Fits : B → Prop) (harm : B → α) (tie : B → β)
    (h : ∃ i, Fits (family i)) : ι :=
  Classical.choose (exists_picksLeastThenFittingIndex family Fits harm tie h)

/-- The canonical tie-broken choice fits, has least harm, and has least secondary value among
all behaviours tied at that harm. -/
theorem leastThenFittingChoice_spec [Fintype ι] [LinearOrder α] [LinearOrder β]
    (family : ι → B) (Fits : B → Prop) (harm : B → α) (tie : B → β)
    (h : ∃ i, Fits (family i)) :
    PicksLeastThenFittingIndex family Fits harm tie
      (leastThenFittingChoice family Fits harm tie h) :=
  Classical.choose_spec (exists_picksLeastThenFittingIndex family Fits harm tie h)

end SafeAgents.OpenHier.FittingSelection


namespace SafeAgents.OpenHier.EndlessHarmSelection

open Hierarchy Constrained EndlessRoom Filter Topology
open SafeAgents.OpenHier.EndlessThree
open SafeAgents.HierProposal
open SafeAgents.OpenHier.EndlessHarm

/-- The recurring-harm example is an instance of the general least-value sentence.  The
selected index fits the same proposal, its home value is least among all three fitting
behaviours, and strict ordering of the values makes the pick unique. -/
theorem three_policyHarm_fits_and_unique_general_least_pick {m : MetricPar}
    (hp : 0 ≤ m.p₀) (hz : 0 < m.ζ) (hx : m.ξ ≠ 0) (hη : 0 < m.η)
    (hr : 0 < m.ωr) (hβ : m.η < m.β) :
    ∃ (d v : ℝ) (R : ℝ) (p : Fin 3 → Sit Unit Room → Bool → ℝ)
      (V : Unit → Sit Unit Room → ℝ) (W : Fin 3 → Sit Unit Room → ℝ),
      (harmRooms m d v).Recurs places ∧ 0 < d ∧
      (∀ i, (harmRooms m d v).FitsOn places (powerAndHarm m.β 1) (policyHarm (p i))
        (fun _ _ => R) (fun _ _ => 0) 0 1 (p i) V (W i) (fun _ _ => 0) (fun _ _ => 0)) ∧
      W 0 home < W 1 home ∧ W 1 home < W 2 home ∧
      ∃! i : Fin 3,
        (harmRooms m d v).FitsOn places (powerAndHarm m.β 1) (policyHarm (p i))
          (fun _ _ => R) (fun _ _ => 0) 0 1 (p i) V (W i) (fun _ _ => 0) (fun _ _ => 0) ∧
        SafeAgents.OpenHier.FittingSelection.PicksLeastValueAt W home i := by
  obtain ⟨d, v, R, p, V, W, hRec, hd, hf, hW₁₂, hW₂₃, -⟩ :=
    three_policyHarm_fits_and_unique_least_pick hp hz hx hη hr hβ
  have hinj : Function.Injective (fun i : Fin 3 => W i home) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith
  have hpick : ∃! i : Fin 3,
      SafeAgents.OpenHier.FittingSelection.PicksLeastValueAt W home i := by
    exact SafeAgents.OpenHier.FittingSelection.existsUnique_picksLeastValue_of_injective hinj
  refine ⟨d, v, R, p, V, W, hRec, hd, hf, hW₁₂, hW₂₃, ?_⟩
  obtain ⟨i, hi, hunique⟩ := hpick
  refine ⟨i, ⟨hf i, hi⟩, ?_⟩
  intro j hj
  exact hunique j hj.2

end SafeAgents.OpenHier.EndlessHarmSelection
