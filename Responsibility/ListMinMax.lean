import Mathlib

set_option linter.unusedSectionVars false

/-!
# Minima and maxima of a function over a list

The responsibility functions are defined as nested minima and maxima over finite lists of
strategies, scenarios and information-equivalent positions.  We use plain lists (rather than
`Finset.inf'`/`Finset.sup'`) so that all definitions reduce inside the kernel and concrete
values can be established by `decide +kernel`.

`lmin f l` / `lmax f l` are the minimum / maximum of `f` over `l`; on the empty list they
return `0` (all lists we apply them to are nonempty, which the lemmas assume explicitly).
-/

namespace Responsibility

variable {α : Type*} {K : Type*} [LinearOrder K] [Zero K] (f : α → K)

/-- minimum of `f` over a list (`0` on the empty list) -/
def lmin : List α → K
  | [] => 0
  | a :: l => l.foldr (fun b m => min (f b) m) (f a)

/-- maximum of `f` over a list (`0` on the empty list) -/
def lmax : List α → K
  | [] => 0
  | a :: l => l.foldr (fun b m => max (f b) m) (f a)

section foldr

theorem foldr_min_le_init (l : List α) (x : K) :
    l.foldr (fun b m => min (f b) m) x ≤ x := by
  induction l with
  | nil => simp
  | cons b l ih => exact (min_le_right _ _).trans ih

theorem foldr_min_le_of_mem {l : List α} {b : α} (hb : b ∈ l) (x : K) :
    l.foldr (fun b m => min (f b) m) x ≤ f b := by
  induction l with
  | nil => simp at hb
  | cons c l ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hb)

theorem le_foldr_min {l : List α} {x y : K} (hx : y ≤ x) (h : ∀ b ∈ l, y ≤ f b) :
    y ≤ l.foldr (fun b m => min (f b) m) x := by
  induction l with
  | nil => simpa
  | cons c l ih =>
    exact le_min (h c List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem foldr_min_eq_init_or_mem (l : List α) (x : K) :
    l.foldr (fun b m => min (f b) m) x = x ∨
      ∃ b ∈ l, l.foldr (fun b m => min (f b) m) x = f b := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldr_cons]
    rcases le_total (f c) (l.foldr (fun b m => min (f b) m) x) with h | h
    · exact Or.inr ⟨c, List.mem_cons_self, min_eq_left h⟩
    · rw [min_eq_right h]
      rcases ih with h' | ⟨b, hb, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, h'⟩

theorem init_le_foldr_max (l : List α) (x : K) :
    x ≤ l.foldr (fun b m => max (f b) m) x := by
  induction l with
  | nil => simp
  | cons b l ih => exact ih.trans (le_max_right _ _)

theorem le_foldr_max_of_mem {l : List α} {b : α} (hb : b ∈ l) (x : K) :
    f b ≤ l.foldr (fun b m => max (f b) m) x := by
  induction l with
  | nil => simp at hb
  | cons c l ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact le_max_left _ _
    · exact (ih hb).trans (le_max_right _ _)

theorem foldr_max_le {l : List α} {x y : K} (hx : x ≤ y) (h : ∀ b ∈ l, f b ≤ y) :
    l.foldr (fun b m => max (f b) m) x ≤ y := by
  induction l with
  | nil => simpa
  | cons c l ih =>
    exact max_le (h c List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem foldr_max_eq_init_or_mem (l : List α) (x : K) :
    l.foldr (fun b m => max (f b) m) x = x ∨
      ∃ b ∈ l, l.foldr (fun b m => max (f b) m) x = f b := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.foldr_cons]
    rcases le_total (l.foldr (fun b m => max (f b) m) x) (f c) with h | h
    · exact Or.inr ⟨c, List.mem_cons_self, max_eq_left h⟩
    · rw [max_eq_right h]
      rcases ih with h' | ⟨b, hb, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, h'⟩

end foldr

/-! ### `lmin` -/

theorem lmin_le {l : List α} {a : α} (ha : a ∈ l) : lmin f l ≤ f a := by
  cases l with
  | nil => simp at ha
  | cons b l =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact foldr_min_le_init f l (f a)
    · exact foldr_min_le_of_mem f ha _

theorem le_lmin {l : List α} (hl : l ≠ []) {y : K} (h : ∀ a ∈ l, y ≤ f a) : y ≤ lmin f l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l =>
    exact le_foldr_min f (h b List.mem_cons_self) fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem exists_lmin_eq {l : List α} (hl : l ≠ []) : ∃ a ∈ l, lmin f l = f a := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l =>
    rcases foldr_min_eq_init_or_mem f l (f b) with h | ⟨a, ha, h⟩
    · exact ⟨b, List.mem_cons_self, h⟩
    · exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem lmin_eq_iff {l : List α} (hl : l ≠ []) {x : K} :
    lmin f l = x ↔ (∀ a ∈ l, x ≤ f a) ∧ ∃ a ∈ l, f a = x := by
  constructor
  · rintro rfl
    obtain ⟨a, ha, h⟩ := exists_lmin_eq f hl
    exact ⟨fun b hb => lmin_le f hb, a, ha, h.symm⟩
  · rintro ⟨h1, a, ha, rfl⟩
    exact le_antisymm (lmin_le f ha) (le_lmin f hl h1)

theorem lmin_mono {g : α → K} {l : List α} (hl : l ≠ []) (h : ∀ a ∈ l, f a ≤ g a) :
    lmin f l ≤ lmin g l := by
  obtain ⟨a, ha, hg⟩ := exists_lmin_eq g hl
  rw [hg]
  exact (lmin_le f ha).trans (h a ha)

theorem lmin_congr {g : α → K} {l : List α} (h : ∀ a ∈ l, f a = g a) :
    lmin f l = lmin g l := by
  rcases eq_or_ne l [] with rfl | hl
  · rfl
  · exact le_antisymm (lmin_mono f hl fun a ha => (h a ha).le)
      (lmin_mono g hl fun a ha => (h a ha).ge)

/-! ### `lmax` -/

/-- (the value `x` is `f a`; stated with an auto-proved equation so that `le_lmax _ _` elaborates
against an expected type `t ≤ lmax f l` by first matching `lmax f l`) -/
theorem le_lmax {l : List α} {a : α} (ha : a ∈ l) {x : K} (hx : f a = x := by rfl) :
    x ≤ lmax f l := by
  subst hx
  cases l with
  | nil => simp at ha
  | cons b l =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact init_le_foldr_max f l (f a)
    · exact le_foldr_max_of_mem f ha _

theorem lmax_le {l : List α} (hl : l ≠ []) {y : K} (h : ∀ a ∈ l, f a ≤ y) : lmax f l ≤ y := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l =>
    exact foldr_max_le f (h b List.mem_cons_self) fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem exists_lmax_eq {l : List α} (hl : l ≠ []) : ∃ a ∈ l, lmax f l = f a := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l =>
    rcases foldr_max_eq_init_or_mem f l (f b) with h | ⟨a, ha, h⟩
    · exact ⟨b, List.mem_cons_self, h⟩
    · exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem lmax_eq_iff {l : List α} (hl : l ≠ []) {x : K} :
    lmax f l = x ↔ (∀ a ∈ l, f a ≤ x) ∧ ∃ a ∈ l, f a = x := by
  constructor
  · rintro rfl
    obtain ⟨a, ha, h⟩ := exists_lmax_eq f hl
    exact ⟨fun b hb => le_lmax f hb, a, ha, h.symm⟩
  · rintro ⟨h1, a, ha, rfl⟩
    exact le_antisymm (lmax_le f hl h1) (le_lmax f ha)

theorem lmax_mono {g : α → K} {l : List α} (hl : l ≠ []) (h : ∀ a ∈ l, f a ≤ g a) :
    lmax f l ≤ lmax g l := by
  obtain ⟨a, ha, hf⟩ := exists_lmax_eq f hl
  rw [hf]
  exact (h a ha).trans (le_lmax g ha)

theorem lmax_congr {g : α → K} {l : List α} (h : ∀ a ∈ l, f a = g a) :
    lmax f l = lmax g l := by
  rcases eq_or_ne l [] with rfl | hl
  · rfl
  · exact le_antisymm (lmax_mono f hl fun a ha => (h a ha).le)
      (lmax_mono g hl fun a ha => (h a ha).ge)

theorem lmin_le_lmax {l : List α} (hl : l ≠ []) : lmin f l ≤ lmax f l := by
  obtain ⟨a, ha, h⟩ := exists_lmin_eq f hl
  rw [h]
  exact le_lmax f ha

theorem lmin_nonneg {l : List α} (hl : l ≠ []) (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ lmin f l :=
  le_lmin f hl h

theorem lmax_nonneg {l : List α} (hl : l ≠ []) (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ lmax f l :=
  (lmin_nonneg f hl h).trans (lmin_le_lmax f hl)

theorem lmax_le_one [One K] {l : List α} (hl : l ≠ []) (h : ∀ a ∈ l, f a ≤ 1) : lmax f l ≤ 1 :=
  lmax_le f hl h

theorem lmin_le_one [One K] {l : List α} (hl : l ≠ []) (h : ∀ a ∈ l, f a ≤ 1) : lmin f l ≤ 1 :=
  (lmin_le_lmax f hl).trans (lmax_le_one f hl h)

end Responsibility
