import Trial.Rules.EndlessHarm

/-!
# A general least-value selection sentence: invariance, symmetry, and ties

The open sentence in `notes/proposed-rule.md` asks for a general sentence that picks one
of several behaviours that fit a rule or proposal.  `Trial/Rules/EndlessHarm.lean` gives the
concrete `Fin 3` instance `PicksLeastValue` and proves
`three_policyHarm_fits_and_unique_least_pick`.

This file states the general sentence `PicksLeast Fits value b`: `b` fits and its value is
least among all fitting behaviours.  For a finite nonempty fit family it proves existence of
such a behaviour, uniqueness of the selected value (even when behaviours tie), and the exact
relation between unique selection and strict minimality.  It then records the invariance
properties of the sentence: it is unchanged by strictly increasing relabellings of the value
space, and it is equivariant under permutations preserving the fit predicate and the value.
Consequently a tie between two distinct fitting behaviours of equal value is an exact symmetry
obstruction to any symmetric selection sentence choosing one of them, while distinct values
(i.e. injectivity on the fit family) force a unique pick.  Finally these results are applied
to the recurring-harm example of `EndlessHarm.lean`.
-/

namespace SafeAgents.OpenHier.SelectionSymmetry

section Abstract

variable {B : Type*}

/-- The general least-value selection sentence for behaviours: `b` fits the rule or
proposal and its value is at most the value of every fitting behaviour. -/
def PicksLeast (Fits : B → Prop) (value : B → ℝ) (b : B) : Prop :=
  Fits b ∧ ∀ c, Fits c → value b ≤ value c

/-- The strict version of `PicksLeast`: `b` fits and is the unique strict minimiser. -/
def PicksStrictLeast (Fits : B → Prop) (value : B → ℝ) (b : B) : Prop :=
  Fits b ∧ ∀ c, Fits c → c ≠ b → value b < value c

/-- Every behaviour selected by `PicksLeast` fits. -/
theorem picksLeast_fits {Fits : B → Prop} {value : B → ℝ} {b : B}
    (h : PicksLeast Fits value b) : Fits b := h.1

/-- A least fitting behaviour has value at most that of every fitting behaviour. -/
theorem picksLeast_le {Fits : B → Prop} {value : B → ℝ} {b c : B}
    (h : PicksLeast Fits value b) (hc : Fits c) : value b ≤ value c := h.2 c hc

/-- All behaviours selected by `PicksLeast` have the same value. -/
theorem picksLeast_value_eq {Fits : B → Prop} {value : B → ℝ} {b c : B}
    (hb : PicksLeast Fits value b) (hc : PicksLeast Fits value c) :
    value b = value c :=
  le_antisymm (hb.2 c hc.1) (hc.2 b hb.1)

/-- If `b` is selected and another fitting behaviour has the same value as `b`, then it is
selected too. -/
theorem picksLeast_of_fits_of_value_eq {Fits : B → Prop} {value : B → ℝ} {b c : B}
    (hb : PicksLeast Fits value b) (hc : Fits c) (hval : value c = value b) :
    PicksLeast Fits value c := by
  refine ⟨hc, fun d hd => ?_⟩
  rw [hval]
  exact hb.2 d hd

/-- A tie between two distinct fitting behaviours of equal value obstructs unique selection,
provided one of them is selected. -/
theorem not_existsUnique_picksLeast_of_tie {Fits : B → Prop} {value : B → ℝ} {b c : B}
    (hb : PicksLeast Fits value b) (hc : Fits c) (hne : c ≠ b)
    (hval : value c = value b) : ¬ ∃! x, PicksLeast Fits value x := by
  intro huniq
  have hc' : PicksLeast Fits value c :=
    picksLeast_of_fits_of_value_eq hb hc hval
  exact hne (huniq.unique hc' hb)

/-- Unique selection is equivalent to existence of a strict least fitting behaviour. -/
theorem existsUnique_picksLeast_iff_exists_picksStrictLeast {Fits : B → Prop}
    {value : B → ℝ} :
    (∃! x, PicksLeast Fits value x) ↔ ∃ b, PicksStrictLeast Fits value b := by
  constructor
  · rintro ⟨b, hb, huniq⟩
    refine ⟨b, hb.1, fun c hc hne => ?_⟩
    have hle : value b ≤ value c := hb.2 c hc
    have hneval : value b ≠ value c := by
      intro heq
      have hc' : PicksLeast Fits value c :=
        picksLeast_of_fits_of_value_eq hb hc heq.symm
      exact hne (huniq c hc')
    exact lt_of_le_of_ne hle hneval
  · rintro ⟨b, hb, hstrict⟩
    have hb' : PicksLeast Fits value b := by
      refine ⟨hb, fun c hc => ?_⟩
      by_cases hcb : c = b
      · subst hcb
        exact le_rfl
      · exact (hstrict c hc hcb).le
    refine ⟨b, hb', fun x hx => ?_⟩
    by_contra hxb
    have hlt : value b < value x := hstrict x hx.1 hxb
    exact absurd hlt (not_lt_of_ge (hx.2 b hb))

/-- If the value is injective on the fitting behaviours, a least fitting behaviour is the
unique selected behaviour.  Pairwise distinct fitting values therefore dispense with ties. -/
theorem existsUnique_picksLeast_of_injOn {Fits : B → Prop} {value : B → ℝ} {b : B}
    (hb : PicksLeast Fits value b) (hinj : Set.InjOn value {c | Fits c}) :
    ∃! x, PicksLeast Fits value x := by
  refine ⟨b, hb, fun x hx => ?_⟩
  have hval : value x = value b := picksLeast_value_eq hx hb
  exact hinj hx.1 hb.1 hval

/-- Even when several fitting behaviours tie, the least fitting *value* is unique. -/
theorem existsUnique_leastValue_of_picksLeast {Fits : B → Prop} {value : B → ℝ} {b : B}
    (hb : PicksLeast Fits value b) :
    ∃! v : ℝ, (∃ c, Fits c ∧ value c = v) ∧ ∀ d, Fits d → v ≤ value d := by
  refine ⟨value b, ⟨⟨b, hb.1, rfl⟩, fun d hd => hb.2 d hd⟩, ?_⟩
  rintro v ⟨⟨c, hc, rfl⟩, hvmin⟩
  exact le_antisymm (hvmin b hb.1) (hb.2 c hc)

/-- A finite nonempty family of fitting behaviours has a least-value member. -/
theorem exists_picksLeast_of_finset {s : Finset B} (hs : s.Nonempty)
    {Fits : B → Prop} {value : B → ℝ} (hFits : ∀ b, Fits b ↔ b ∈ s) :
    ∃ b, PicksLeast Fits value b := by
  obtain ⟨b, hbs, hmin⟩ := s.exists_min_image value hs
  exact ⟨b, (hFits b).2 hbs, fun c hc => hmin c ((hFits c).1 hc)⟩

/-- A finite type with at least one fitting behaviour has a least fitting behaviour. -/
theorem exists_picksLeast_of_fintype [Fintype B] (Fits : B → Prop) (value : B → ℝ)
    (h : ∃ b, Fits b) : ∃ b, PicksLeast Fits value b := by
  classical
  let s : Finset B := Finset.univ.filter Fits
  have hs : s.Nonempty := by
    obtain ⟨b, hb⟩ := h
    exact ⟨b, by simp [s, hb]⟩
  refine exists_picksLeast_of_finset hs ?_
  intro b
  simp [s]

/-- **Finite selection principle.**  For a finite nonempty family of fitting behaviours and a
real value functional there is a least-value fitting behaviour; all least-value fitting
behaviours have one common value; that value is the unique least value; and unique selection
of a behaviour is equivalent to existence of a strict least fitting behaviour. -/
theorem finite_selection_principle {s : Finset B} (hs : s.Nonempty)
    {Fits : B → Prop} {value : B → ℝ} (hFits : ∀ b, Fits b ↔ b ∈ s) :
    (∃ b, PicksLeast Fits value b) ∧
      (∃! v : ℝ, (∃ c, Fits c ∧ value c = v) ∧ ∀ d, Fits d → v ≤ value d) ∧
      (∀ b c, PicksLeast Fits value b → PicksLeast Fits value c →
        value b = value c) ∧
      ((∃! b, PicksLeast Fits value b) ↔ ∃ b, PicksStrictLeast Fits value b) := by
  obtain ⟨b, hb⟩ := exists_picksLeast_of_finset hs hFits
  refine ⟨⟨b, hb⟩, existsUnique_leastValue_of_picksLeast hb, ?_, ?_⟩
  · intro b' c' hb' hc'
    exact picksLeast_value_eq hb' hc'
  · exact existsUnique_picksLeast_iff_exists_picksStrictLeast

section Symmetry

/-- A permutation of behaviours preserves the fit predicate. -/
def PreservesFit (Fits : B → Prop) (σ : B ≃ B) : Prop :=
  ∀ b, Fits (σ b) ↔ Fits b

/-- A permutation of behaviours preserves the value functional. -/
def PreservesValue (value : B → ℝ) (σ : B ≃ B) : Prop :=
  ∀ b, value (σ b) = value b

/-- An automorphism of the fitting-value structure. -/
def FitValueSymmetry (Fits : B → Prop) (value : B → ℝ) (σ : B ≃ B) : Prop :=
  PreservesFit Fits σ ∧ PreservesValue value σ

/-- The inverse of a fit-preserving permutation also preserves the fit predicate. -/
theorem preservesFit_symm {Fits : B → Prop} {σ : B ≃ B} (h : PreservesFit Fits σ) :
    PreservesFit Fits σ.symm := by
  intro b
  simpa [σ.apply_symm_apply] using (h (σ.symm b)).symm

/-- The inverse of a value-preserving permutation also preserves the value. -/
theorem preservesValue_symm {value : B → ℝ} {σ : B ≃ B} (h : PreservesValue value σ) :
    PreservesValue value σ.symm := by
  intro b
  simpa [σ.apply_symm_apply] using (h (σ.symm b)).symm

/-- `FitValueSymmetry` is closed under inverses. -/
theorem fitValueSymmetry_symm {Fits : B → Prop} {value : B → ℝ} {σ : B ≃ B}
    (h : FitValueSymmetry Fits value σ) : FitValueSymmetry Fits value σ.symm :=
  ⟨preservesFit_symm h.1, preservesValue_symm h.2⟩

/-- The least-value sentence is equivariant under a fit-and-value preserving permutation. -/
theorem picksLeast_equivariant {Fits : B → Prop} {value : B → ℝ} {σ : B ≃ B}
    (hσ : FitValueSymmetry Fits value σ) {b : B} (hb : PicksLeast Fits value b) :
    PicksLeast Fits value (σ b) := by
  refine ⟨(hσ.1 b).2 hb.1, fun c hc => ?_⟩
  have hc' : Fits (σ.symm c) := by
    have hcσ : Fits (σ (σ.symm c)) := by
      simpa [σ.apply_symm_apply] using hc
    exact (hσ.1 (σ.symm c)).1 hcσ
  calc
    value (σ b) = value b := hσ.2 b
    _ ≤ value (σ.symm c) := hb.2 (σ.symm c) hc'
    _ = value c := by
      have h := hσ.2 (σ.symm c)
      simpa [σ.apply_symm_apply] using h.symm

/-- Equivariance can be read in either direction. -/
theorem picksLeast_equivariant_iff {Fits : B → Prop} {value : B → ℝ} {σ : B ≃ B}
    (hσ : FitValueSymmetry Fits value σ) {b : B} :
    PicksLeast Fits value (σ b) ↔ PicksLeast Fits value b := by
  constructor
  · intro hb
    have h := picksLeast_equivariant (fitValueSymmetry_symm hσ) hb
    simpa [σ.symm_apply_apply] using h
  · exact picksLeast_equivariant hσ

/-- A non-fixed point under a fitting-value symmetry obstructs unique selection. -/
theorem not_existsUnique_of_nontrivial_symmetry {Fits : B → Prop} {value : B → ℝ}
    {σ : B ≃ B} (hσ : FitValueSymmetry Fits value σ) {b : B}
    (hb : PicksLeast Fits value b) (hne : σ b ≠ b) :
    ¬ ∃! x, PicksLeast Fits value x := by
  intro huniq
  have hb' : PicksLeast Fits value (σ b) := picksLeast_equivariant hσ hb
  exact hne (huniq.unique hb' hb)

/-- Any selected behaviour is fixed by every fitting-value symmetry when selection is
unique. -/
theorem eq_of_existsUnique_picksLeast_of_symmetry {Fits : B → Prop} {value : B → ℝ}
    {σ : B ≃ B} (hσ : FitValueSymmetry Fits value σ) {b : B}
    (hb : PicksLeast Fits value b)
    (huniq : ∃! x, PicksLeast Fits value x) : σ b = b := by
  have hb' : PicksLeast Fits value (σ b) := picksLeast_equivariant hσ hb
  exact huniq.unique hb' hb

section Swap

variable [DecidableEq B]

/-- The transposition of two fitting behaviours. -/
theorem swap_preservesFit {Fits : B → Prop} {b c : B} (hb : Fits b) (hc : Fits c) :
    PreservesFit Fits (Equiv.swap b c) := by
  intro x
  rw [Equiv.swap_apply_def]
  by_cases hxb : x = b
  · subst hxb
    simp [hb, hc]
  · by_cases hxc : x = c
    · subst hxc
      simp [hxb, hb, hc]
    · simp [hxb, hxc]

/-- The transposition of two behaviours of equal value preserves the value. -/
theorem swap_preservesValue {value : B → ℝ} {b c : B} (hval : value b = value c) :
    PreservesValue value (Equiv.swap b c) := by
  intro x
  rw [Equiv.swap_apply_def]
  by_cases hxb : x = b
  · subst hxb
    simp [hval]
  · by_cases hxc : x = c
    · subst hxc
      simp [hxb, hval]
    · simp [hxb, hxc]

/-- Two distinct fitting behaviours with equal value are related by a fitting-value symmetry
swapping them. -/
theorem swap_fitValueSymmetry {Fits : B → Prop} {value : B → ℝ} {b c : B}
    (hb : Fits b) (hc : Fits c) (hval : value b = value c) :
    FitValueSymmetry Fits value (Equiv.swap b c) :=
  ⟨swap_preservesFit hb hc, swap_preservesValue hval⟩

/-- **Symmetry obstruction to unique selection.**  A selected fitting behaviour and another
fitting behaviour of the same value are swapped by a fitting-value symmetry; hence unique
selection is impossible. -/
theorem not_existsUnique_picksLeast_of_tie_symmetry {Fits : B → Prop} {value : B → ℝ}
    {b c : B} (hb : PicksLeast Fits value b) (hc : Fits c) (hne : c ≠ b)
    (hval : value c = value b) : ¬ ∃! x, PicksLeast Fits value x := by
  have hσ : FitValueSymmetry Fits value (Equiv.swap b c) :=
    swap_fitValueSymmetry hb.1 hc hval.symm
  refine not_existsUnique_of_nontrivial_symmetry hσ hb ?_
  rw [Equiv.swap_apply_left]
  exact hne

/-- A selection sentence is symmetric when every fitting-value automorphism preserves it. -/
def SymmetricSelector (Fits : B → Prop) (value : B → ℝ) (S : B → Prop) : Prop :=
  ∀ σ : B ≃ B, FitValueSymmetry Fits value σ → ∀ b, S b → S (σ b)

/-- The least-value sentence itself is a symmetric selection sentence: every fitting-value
automorphism preserves it. -/
theorem picksLeast_symmetric (Fits : B → Prop) (value : B → ℝ) :
    SymmetricSelector Fits value (PicksLeast Fits value) := fun σ hσ b hb =>
  picksLeast_equivariant hσ hb

/-- **No symmetric selector distinguishes tied fitting behaviours.**  If a symmetric sentence
selects a fitting behaviour `b`, and another fitting behaviour `c` has the same value, then the
symmetric sentence selects `c` too (since the swap of `b` and `c` is a symmetry).  Thus unique
selection implies that the selected behaviour is not tied with any other fitting behaviour. -/
theorem symmetricSelector_selects_tied {Fits : B → Prop} {value : B → ℝ} {S : B → Prop}
    (hS : ∀ b, S b → PicksLeast Fits value b) (hsym : SymmetricSelector Fits value S)
    {b c : B} (hb : S b) (hc : Fits c) (hval : value c = value b) : S c := by
  have hσ : FitValueSymmetry Fits value (Equiv.swap b c) :=
    swap_fitValueSymmetry (hS b hb).1 hc hval.symm
  have hb' : S (Equiv.swap b c b) := hsym _ hσ b hb
  simpa [Equiv.swap_apply_left] using hb'

/-- A symmetric selection sentence can be unique only if the selected fitting behaviour has a
value strictly below every other fitting behaviour. -/
theorem symmetricSelector_unique_strict {Fits : B → Prop} {value : B → ℝ} {S : B → Prop}
    (hS : ∀ b, S b → PicksLeast Fits value b) (hsym : SymmetricSelector Fits value S)
    {b : B} (hb : S b) (huniq : ∃! x, S x) :
    ∀ c, Fits c → c ≠ b → value b < value c := by
  intro c hc hcb
  have hle : value b ≤ value c := (hS b hb).2 c hc
  refine lt_of_le_of_ne hle ?_
  intro hval
  have hsc : S c :=
    symmetricSelector_selects_tied hS hsym hb hc hval.symm
  exact hcb (huniq.unique hsc hb)

end Swap

/-- A strictly increasing relabelling of the value space preserves least-value selection. -/
theorem picksLeast_of_monotone {Fits : B → Prop} {value : B → ℝ} {f : ℝ → ℝ}
    (hf : Monotone f) {b : B} (hb : PicksLeast Fits value b) :
    PicksLeast Fits (fun x => f (value x)) b :=
  ⟨hb.1, fun c hc => hf (hb.2 c hc)⟩

/-- Least-value selection is invariant under strictly increasing transformations of the
value scale. -/
theorem picksLeast_strictMono_iff {Fits : B → Prop} {value : B → ℝ} {f : ℝ → ℝ}
    (hf : StrictMono f) {b : B} :
    PicksLeast Fits (fun x => f (value x)) b ↔ PicksLeast Fits value b := by
  constructor
  · intro hb
    refine ⟨hb.1, fun c hc => ?_⟩
    by_contra hnot
    have hlt : value c < value b := lt_of_not_ge hnot
    exact absurd (hf hlt) (not_lt_of_ge (hb.2 c hc))
  · intro hb
    exact picksLeast_of_monotone hf.monotone hb

/-- Positive affine rescalings of harm leave the selected set unchanged. -/
theorem picksLeast_affine_pos_iff {Fits : B → Prop} {value : B → ℝ} {a c : ℝ}
    (ha : 0 < a) {b : B} :
    PicksLeast Fits (fun x => a * value x + c) b ↔ PicksLeast Fits value b := by
  have hf : StrictMono (fun t : ℝ => a * t + c) := by
    intro x y hxy
    have h : a * x < a * y := mul_lt_mul_of_pos_left hxy ha
    linarith
  exact picksLeast_strictMono_iff hf

end Symmetry

/-- **General finite selection principle with invariance.**  For a finite nonempty family of
fitting behaviours and a real value functional: a least-value fitting behaviour exists; the
least fitting value is unique even under ties; all least-value behaviours have the same
value; unique selection is equivalent to a strict least fitting behaviour; the sentence is
equivariant under every fit-and-value preserving permutation of behaviours; and it is
invariant under every strictly increasing rescaling of the value scale. -/
theorem finite_selection_principle_with_invariance {s : Finset B} (hs : s.Nonempty)
    {Fits : B → Prop} {value : B → ℝ} (hFits : ∀ b, Fits b ↔ b ∈ s) :
    (∃ b, PicksLeast Fits value b) ∧
      (∃! v : ℝ, (∃ c, Fits c ∧ value c = v) ∧ ∀ d, Fits d → v ≤ value d) ∧
      (∀ b c, PicksLeast Fits value b → PicksLeast Fits value c →
        value b = value c) ∧
      ((∃! b, PicksLeast Fits value b) ↔ ∃ b, PicksStrictLeast Fits value b) ∧
      (∀ σ : B ≃ B, FitValueSymmetry Fits value σ → ∀ b,
        PicksLeast Fits value b ↔ PicksLeast Fits value (σ b)) ∧
      (∀ f : ℝ → ℝ, StrictMono f → ∀ b,
        PicksLeast Fits (fun x => f (value x)) b ↔ PicksLeast Fits value b) := by
  obtain ⟨b, hb⟩ := exists_picksLeast_of_finset hs hFits
  refine ⟨⟨b, hb⟩, existsUnique_leastValue_of_picksLeast hb, ?_, ?_, ?_, ?_⟩
  · intro b' c' hb' hc'
    exact picksLeast_value_eq hb' hc'
  · exact existsUnique_picksLeast_iff_exists_picksStrictLeast
  · intro σ hσ b'
    exact (picksLeast_equivariant_iff hσ).symm
  · intro f hf b'
    exact picksLeast_strictMono_iff hf

end Abstract

section RecurringHarm

open SafeAgents.OpenHier.EndlessRoom
open SafeAgents.OpenHier.EndlessHarm

/-- `PicksLeastValue` is the general least-value sentence with no extra fit restriction and
value `fun j => W j home`. -/
theorem picksLeastValue_iff_general (W : Fin 3 → Sit Unit Room → ℝ) (i : Fin 3) :
    PicksLeastValue W i ↔
      PicksLeast (fun _ : Fin 3 => True) (fun j : Fin 3 => W j home) i := by
  simp [PicksLeastValue, PicksLeast]

/-- Under unique selection, the selected behaviour has strictly least value among all
behaviours in the `Fin 3` family. -/
theorem picksLeastValue_strict_of_existsUnique {W : Fin 3 → Sit Unit Room → ℝ}
    {i : Fin 3} (huniq : ∃! j, PicksLeastValue W j) (hi : PicksLeastValue W i) :
    ∀ j : Fin 3, j ≠ i → W i home < W j home := by
  intro j hji
  have hle : W i home ≤ W j home := hi j
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hpx : PicksLeastValue W j := by
    intro k
    rw [← heq]
    exact hi k
  exact hji (huniq.unique hpx hi)

/-- Conversely, a strict least value gives unique selection. -/
theorem existsUnique_picksLeastValue_of_strict {W : Fin 3 → Sit Unit Room → ℝ}
    {i : Fin 3} (hi : PicksLeastValue W i)
    (hstrict : ∀ j : Fin 3, j ≠ i → W i home < W j home) :
    ∃! j : Fin 3, PicksLeastValue W j := by
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra hji
  have hlt : W i home < W j home := hstrict j hji
  exact absurd hlt (not_lt_of_ge (hj i))

/-- Pairwise distinct values on the fitting family force a unique least-value pick. -/
theorem picksLeastValue_existsUnique_of_injective {W : Fin 3 → Sit Unit Room → ℝ}
    (hex : ∃ i : Fin 3, PicksLeastValue W i)
    (hinj : Function.Injective (fun i : Fin 3 => W i home)) :
    ∃! i : Fin 3, PicksLeastValue W i := by
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, fun j hj => ?_⟩
  apply hinj
  exact le_antisymm (hj i) (hi j)

/-- Even if several `Fin 3` behaviours tie, their least value is uniquely selected. -/
theorem picksLeastValue_leastValue_unique {W : Fin 3 → Sit Unit Room → ℝ}
    (hex : ∃ i : Fin 3, PicksLeastValue W i) :
    ∃! v : ℝ, (∃ i : Fin 3, W i home = v) ∧ ∀ j : Fin 3, v ≤ W j home := by
  obtain ⟨i, hi⟩ := hex
  refine ⟨W i home, ⟨⟨i, rfl⟩, fun j => hi j⟩, ?_⟩
  rintro v ⟨⟨k, rfl⟩, hvmin⟩
  exact le_antisymm (hvmin i) (hi k)

/-- **The recurring-harm example read through the general sentence.**  For the three steady
policies fitting one recurring proposal, `PicksLeast (fun _ => True) (fun j => W j home)`
selects exactly one of them, and the selected value is strictly below the other two. -/
theorem three_policyHarm_general_least_pick {m : MetricPar}
    (hp : 0 ≤ m.p₀) (hz : 0 < m.ζ) (hx : m.ξ ≠ 0) (hη : 0 < m.η)
    (hr : 0 < m.ωr) (hβ : m.η < m.β) :
    ∃ (d v : ℝ) (R : ℝ) (p : Fin 3 → Sit Unit Room → Bool → ℝ)
      (V : Unit → Sit Unit Room → ℝ) (W : Fin 3 → Sit Unit Room → ℝ),
      (harmRooms m d v).Recurs places ∧ 0 < d ∧
      (∀ i, (harmRooms m d v).FitsOn places (powerAndHarm m.β 1) (policyHarm (p i))
        (fun _ _ => R) (fun _ _ => 0) 0 1 (p i) V (W i) (fun _ _ => 0) (fun _ _ => 0)) ∧
      W 0 home < W 1 home ∧ W 1 home < W 2 home ∧
      ∃! i : Fin 3,
        PicksLeast
          (fun j : Fin 3 => (harmRooms m d v).FitsOn places (powerAndHarm m.β 1)
            (policyHarm (p j)) (fun _ _ => R) (fun _ _ => 0) 0 1 (p j) V (W j)
            (fun _ _ => 0) (fun _ _ => 0))
          (fun j : Fin 3 => W j home) i := by
  obtain ⟨d, v, R, p, V, W, hRec, hd, hf, h01, h12, hpick⟩ :=
    three_policyHarm_fits_and_unique_least_pick hp hz hx hη hr hβ
  have hiff : ∀ i : Fin 3,
      PicksLeast
          (fun j : Fin 3 => (harmRooms m d v).FitsOn places (powerAndHarm m.β 1)
            (policyHarm (p j)) (fun _ _ => R) (fun _ _ => 0) 0 1 (p j) V (W j)
            (fun _ _ => 0) (fun _ _ => 0))
          (fun j : Fin 3 => W j home) i ↔ PicksLeastValue W i := by
    intro i
    constructor
    · intro hi j
      exact hi.2 j (hf j)
    · intro hi
      exact ⟨hf i, fun j _ => hi j⟩
  obtain ⟨i, hi, huniq⟩ := hpick
  refine ⟨d, v, R, p, V, W, hRec, hd, hf, h01, h12, i, (hiff i).2 hi, ?_⟩
  intro j hj
  exact huniq j ((hiff j).1 hj)

/-- **Strict least pick in the recurring-harm example.**  The same family of three steady
policies fitting one recurring proposal has a unique least-value pick, and that pick is
strictly below every other member of the family. -/
theorem three_policyHarm_strict_least_pick {m : MetricPar}
    (hp : 0 ≤ m.p₀) (hz : 0 < m.ζ) (hx : m.ξ ≠ 0) (hη : 0 < m.η)
    (hr : 0 < m.ωr) (hβ : m.η < m.β) :
    ∃ (d v : ℝ) (R : ℝ) (p : Fin 3 → Sit Unit Room → Bool → ℝ)
      (V : Unit → Sit Unit Room → ℝ) (W : Fin 3 → Sit Unit Room → ℝ),
      (harmRooms m d v).Recurs places ∧ 0 < d ∧
      (∀ i, (harmRooms m d v).FitsOn places (powerAndHarm m.β 1) (policyHarm (p i))
        (fun _ _ => R) (fun _ _ => 0) 0 1 (p i) V (W i) (fun _ _ => 0) (fun _ _ => 0)) ∧
      W 0 home < W 1 home ∧ W 1 home < W 2 home ∧
      ∃ i : Fin 3, PicksLeastValue W i ∧
        ∀ j : Fin 3, j ≠ i → W i home < W j home := by
  obtain ⟨d, v, R, p, V, W, hRec, hd, hf, h01, h12, huniq⟩ :=
    three_policyHarm_fits_and_unique_least_pick hp hz hx hη hr hβ
  obtain ⟨i, hi⟩ := huniq.exists
  refine ⟨d, v, R, p, V, W, hRec, hd, hf, h01, h12, i, hi, ?_⟩
  exact picksLeastValue_strict_of_existsUnique huniq hi

end RecurringHarm

end SafeAgents.OpenHier.SelectionSymmetry
