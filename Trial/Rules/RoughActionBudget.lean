import Trial.Rules.RoughEvenGrows

/-!
# Action budgets for equal-length rough models

This file formalises the budget side of the question left open in
`notes/weighted-metric.md` §7.4: what changes for equal-length error bounds when the robot has only
`K` actions.

The existing `EvenBounds` in `Trial.Rules.RoughEven` quantifies over an arbitrary action type `Ar`
without counting the size of the robot's finite menus.  We introduce the menu-size budget
`MenuCardLe K N` (every robot menu of `N` has at most `K` elements), prove its basic closure
properties, and define `EvenBoundsMenu Ar m K ε₀ E F` and `EvenBoundsAtMost m K ε₀ E F` for bounds
restricted to hierarchies obeying that budget.

What is proved here:

* `situationMenuCardLe_iff`: menu budgets can be read either at states or at settled situations.
* `menuCardLe_of_card_le`: a finite action type of cardinality at most `K` gives a `K`-action menu
  budget for free.
* `evenBoundsMenu_iff_evenBounds_of_card_le`: for a finite action type with at most `K` elements,
  the menu-restricted and unrestricted `EvenBounds` predicates coincide.
* `evenBoundsAtMost_two_iff`: in the regime `β ≤ η (1 + β)`, for every budget `K ≥ 2`, the least
  bounds over all hierarchies with at most `K` actions are still `(1 + 2β)^n ε₀`; this is a direct
  transfer from `evenBounds_two` and `evenBounds_of`, not a re-proof of either.
* `copying_menuCard` and `copyAt_menuCard`: in the `copies_grow` construction, `copying m K f e`
  has exactly `K + 1` actions available (`K` helpful actions plus one turning away), and
  `copyAt m B d c j` has exactly `j + 3` actions.  Thus the specific copy chain used for the lower
  bound in `evenBounds_iff` indeed has unbounded menu sizes as the world number grows.
* `not_moves_of_menuCardLe_zero`: with a zero-action budget there is no situation in which the
  robot moves.

No claim is made about the exact least bound for a fixed budget `K ≥ 2` in the regime
`β ≥ η (1 + β)`.  That remains the open question of the note; in particular `evenBounds_iff` only
gives the unrestricted least bound, and the copy construction proved here to require unbounded
menus does not settle bounded-menu sharpness.
-/

namespace SafeAgents
namespace Rough

open Hierarchy Constrained OpenHier Finset

variable {H A Ar ι : Type} {St : ι → Type}

/-- **The menu-size budget of a hierarchy**: at every state of every model, the robot has at most
`K` actions in its menu.

* `K`: the allowed number of actions
* `N`: the hierarchy

The result is a proposition. -/
def MenuCardLe (K : ℕ) (N : OpenHier H A Ar ι St) : Prop :=
  ∀ (i : ι) (x : St i), ((N.base.model i).robotMenu x).card ≤ K

/-- The budget predicate is monotone in the budget. -/
theorem menuCardLe_mono {N : OpenHier H A Ar ι St} {K K' : ℕ} (h : MenuCardLe K N)
    (hK : K ≤ K') : MenuCardLe K' N :=
  fun i x => (h i x).trans hK

/-- A menu budget at states gives a menu budget at all situations. -/
theorem menuCardLe_menuAt {N : OpenHier H A Ar ι St} {K : ℕ} (h : MenuCardLe K N)
    (s : Sit ι St) : (N.base.menuAt s).card ≤ K := by
  cases s with
  | nil => simp [Hierarchy.menuAt]
  | cons ix up => exact h ix.1 ix.2

/-- Reading the menu budget at situations or at states is equivalent. -/
theorem situationMenuCardLe_iff {N : OpenHier H A Ar ι St} {K : ℕ} :
    (∀ s : Sit ι St, (N.base.menuAt s).card ≤ K) ↔ MenuCardLe K N := by
  constructor
  · intro h i x
    simpa [Hierarchy.menuAt] using h [⟨i, x⟩]
  · intro h s
    exact menuCardLe_menuAt h s

/-- A finite action type of cardinality at most `K` automatically gives a menu budget `K`. -/
theorem menuCardLe_of_card_le {Ar : Type} [Fintype Ar] {K : ℕ} (h : Fintype.card Ar ≤ K)
    (N : OpenHier H A Ar ι St) : MenuCardLe K N :=
  fun i x => (Finset.card_le_univ ((N.base.model i).robotMenu x)).trans h

/-- **No action, no move.** If every robot menu has at most zero elements and the hierarchy is
well formed, then there is no situation in which the robot is to move. -/
theorem not_moves_of_menuCardLe_zero {N : OpenHier H A Ar ι St} (hN : N.Ok)
    (h0 : MenuCardLe 0 N) (s : Sit ι St) : ¬ N.Moves s := by
  intro hM
  obtain ⟨a, ha⟩ := hN.menu s hM.1 hM.2
  have hle := menuCardLe_menuAt h0 s
  have hpos : 0 < (N.base.menuAt s).card := Finset.card_pos.mpr ⟨a, ha⟩
  omega

/-- Two lists of numbers bound the errors of the long-term level and of the power, for robots
with at most `K` actions in every menu, for each pair of hierarchies with one person and one model
like this: all moves of a situation take equally long, both have the same chances and times, their
values at the edge differ by at most `ε₀` bits, and in both the robot follows the soft rule.

* `Ar`: the actions of the robot
* `m`: the numbers of the metric
* `K`: the menu-size budget
* `ε₀`: how much the values at the edge differ, in bits
* `E`: the bounds for the long-term level, for each number of moves left
* `F`: the bounds for the power, for each number of moves left

The result is a proposition on the two lists. -/
def EvenBoundsMenu (Ar : Type) (m : MetricPar) (K : ℕ) (ε₀ : ℝ) (E F : ℕ → ℝ) : Prop :=
  ∀ N N' : OpenHier Unit Unit Ar Unit PlaceSt, N.par = m → EvenMoves N → MenuCardLe K N →
    Near N N' 0 ε₀ → N.Ok → N'.Ok → N.Sound → N'.Sound →
      (∀ s, Upto (m.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) →
        ∀ p p', N.Consistent p → N'.Consistent p' → ∀ s,
          |N.L p s - N'.L p' s| ≤ E (N.base.rank s) ∧ |N.P p s - N'.P p' s| ≤ F (N.base.rank s)

/-- An unrestricted `EvenBounds` bound is in particular a bound for every action budget. -/
theorem evenBounds_imp_menu {Ar : Type} {m : MetricPar} {K : ℕ} {ε₀ : ℝ} {E F : ℕ → ℝ}
    (h : EvenBounds Ar m ε₀ E F) : EvenBoundsMenu Ar m K ε₀ E F := by
  intro N N' h1 hN _ hNear hNok hN'ok hS hS' hL p p' hc hc' s
  exact h N N' h1 hN hNear hNok hN'ok hS hS' hL p p' hc hc' s

/-- A menu budget can be decreased: a bound valid for budget `K'` is valid for every smaller
budget `K ≤ K'`. -/
theorem evenBoundsMenu_mono_budget {Ar : Type} {m : MetricPar} {K K' : ℕ} {ε₀ : ℝ}
    {E F : ℕ → ℝ} (hK : K ≤ K') (h : EvenBoundsMenu Ar m K' ε₀ E F) :
    EvenBoundsMenu Ar m K ε₀ E F := by
  intro N N' h1 hN hbudget hNear hNok hN'ok hS hS' hL p p' hc hc' s
  exact h N N' h1 hN (menuCardLe_mono hbudget hK) hNear hNok hN'ok hS hS' hL p p' hc hc' s

/-- Increasing the two bounds preserves validity of `EvenBoundsMenu`. -/
theorem evenBoundsMenu_mono_bounds {Ar : Type} {m : MetricPar} {K : ℕ} {ε₀ : ℝ}
    {E E' F F' : ℕ → ℝ} (hE : ∀ n, E n ≤ E' n) (hF : ∀ n, F n ≤ F' n)
    (h : EvenBoundsMenu Ar m K ε₀ E F) : EvenBoundsMenu Ar m K ε₀ E' F' := by
  intro N N' h1 hN hbudget hNear hNok hN'ok hS hS' hL p p' hc hc' s
  obtain ⟨hLb, hPb⟩ := h N N' h1 hN hbudget hNear hNok hN'ok hS hS' hL p p' hc hc' s
  exact ⟨hLb.trans (hE _), hPb.trans (hF _)⟩

/-- For a finite action type with at most `K` elements, restricting to menus of size at most `K`
does not restrict the hierarchies at all. -/
theorem evenBoundsMenu_iff_evenBounds_of_card_le {Ar : Type} [Fintype Ar] {m : MetricPar}
    {K : ℕ} (hcard : Fintype.card Ar ≤ K) {ε₀ : ℝ} {E F : ℕ → ℝ} :
    EvenBoundsMenu Ar m K ε₀ E F ↔ EvenBounds Ar m ε₀ E F := by
  constructor
  · intro h N N' h1 hN hNear hNok hN'ok hS hS' hL p p' hc hc' s
    exact h N N' h1 hN (menuCardLe_of_card_le hcard N) hNear hNok hN'ok hS hS' hL p p' hc hc' s
  · intro h
    exact evenBounds_imp_menu h

/-- Bounds valid for every hierarchy whose robot menus have at most `K` actions, whatever the
action type is. -/
def EvenBoundsAtMost (m : MetricPar) (K : ℕ) (ε₀ : ℝ) (E F : ℕ → ℝ) : Prop :=
  ∀ Ar : Type, EvenBoundsMenu Ar m K ε₀ E F

/-- Unrestricted bounds give bounds for every action budget. -/
theorem evenBoundsAtMost_of_forall {m : MetricPar} {K : ℕ} {ε₀ : ℝ} {E F : ℕ → ℝ}
    (h : ∀ Ar : Type, EvenBounds Ar m ε₀ E F) : EvenBoundsAtMost m K ε₀ E F :=
  fun Ar => evenBounds_imp_menu (h Ar)

/-- The `K`-budget predicate is monotone in `K`. -/
theorem evenBoundsAtMost_mono_budget {m : MetricPar} {K K' : ℕ} {ε₀ : ℝ} {E F : ℕ → ℝ}
    (hK : K ≤ K') (h : EvenBoundsAtMost m K' ε₀ E F) : EvenBoundsAtMost m K ε₀ E F :=
  fun Ar => evenBoundsMenu_mono_budget hK (h Ar)

/-- All `K`-action budgets together cover every hierarchy whose robot menus have a common finite
bound. -/
theorem evenBoundsAtMost_all_of_menuBounded {m : MetricPar} {ε₀ : ℝ} {E F : ℕ → ℝ}
    (h : ∀ K, EvenBoundsAtMost m K ε₀ E F) {Ar : Type}
    {N N' : OpenHier Unit Unit Ar Unit PlaceSt} (h1 : N.par = m) (hN : EvenMoves N)
    (hbound : ∃ K, MenuCardLe K N) (hNear : Near N N' 0 ε₀) (hNok : N.Ok) (hN'ok : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound)
    (hL : ∀ s, Upto (m.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) (p p' : Sit Unit PlaceSt → Ar → ℝ)
    (hc : N.Consistent p) (hc' : N'.Consistent p') (s : Sit Unit PlaceSt) :
    |N.L p s - N'.L p' s| ≤ E (N.base.rank s) ∧ |N.P p s - N'.P p' s| ≤ F (N.base.rank s) := by
  obtain ⟨K, hK⟩ := hbound
  exact h K Ar N N' h1 hN hK hNear hNok hN'ok hS hS' hL p p' hc hc' s

/-- **Two actions suffice for the least bounds whenever `β ≤ η (1 + β)`**: for every budget
`K ≥ 2`, the least bounds over all hierarchies with at most `K` actions are still
`(1 + 2β)^n ε₀` for both the long-term level and the power.

This is a transfer theorem: the lower-bound failure for smaller `E` or `F` comes from
`evenBounds_two` (which already uses only two actions), while the upper bounds come from
`evenBounds_of`. -/
theorem evenBoundsAtMost_two_iff {m : MetricPar} {K : ℕ} (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hβ : 0 < m.β) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (h : m.β ≤ m.η * (1 + m.β)) {ε₀ : ℝ} (h0 : 0 ≤ ε₀) (hK : 2 ≤ K) {E F : ℕ → ℝ} :
    EvenBoundsAtMost m K ε₀ E F ↔
      ∀ n, (1 + 2 * m.β) ^ n * ε₀ ≤ E n ∧ (1 + 2 * m.β) ^ n * ε₀ ≤ F n := by
  constructor
  · intro hE n
    have hcard : Fintype.card Bool ≤ K := by simpa using hK
    have hBool : EvenBounds Bool m ε₀ E F :=
      (evenBoundsMenu_iff_evenBounds_of_card_le (Ar := Bool) hcard).1 (hE Bool)
    exact (evenBounds_two hζ hξ hη hβ hp₀ hω h h0).1 hBool n
  · intro hle Ar N N' h1 hN _ hNear hNok hN'ok hS hS' hL p p' hc hc' s
    obtain ⟨hLb, hPb⟩ :=
      evenBounds_of hξ hη hβ.le h0 Ar N N' h1 hN hNear hNok hN'ok hS hS' hL p p' hc hc' s
    rw [evenPace_eq hη h] at hLb
    rw [evenPower_eq hη hβ h] at hPb
    exact ⟨hLb.trans (hle _).1, hPb.trans (hle _).2⟩

/-- In the copying construction of `RoughEvenGrows`, every state has exactly `K + 1` robot
actions: the turning-away action and `K` helpful actions. -/
theorem copying_menuCard (m : MetricPar) (K : ℕ) (f e : Place → ℝ) :
    ∀ (i : Unit) (x : Place), (((copying m K f e).base.model i).robotMenu x).card = K + 1 := by
  intro i x
  simp [copying]

/-- The copying hierarchy has a menu budget of `K + 1` actions. -/
theorem copying_menuCardLe (m : MetricPar) (K : ℕ) (f e : Place → ℝ) :
    MenuCardLe (K + 1) (copying m K f e) := by
  intro i x
  rw [copying_menuCard]

/-- The copying hierarchy with `K` helpful actions does not have a budget of `K` actions. -/
theorem copying_not_menuCardLe (m : MetricPar) (K : ℕ) (f e : Place → ℝ) :
    ¬ MenuCardLe K (copying m K f e) := by
  intro h
  have hc := h () ⟨0, true, 0⟩
  rw [copying_menuCard] at hc
  omega

/-- The exact menu budget of the copying hierarchy is `L` iff `K + 1 ≤ L`. -/
theorem copying_menuCardLe_iff (m : MetricPar) (K L : ℕ) (f e : Place → ℝ) :
    MenuCardLe L (copying m K f e) ↔ K + 1 ≤ L := by
  constructor
  · intro h
    have hc := h () ⟨0, true, 0⟩
    rw [copying_menuCard] at hc
    exact hc
  · intro h i x
    rw [copying_menuCard]
    exact h

/-- In the world `j` of the copy example, the robot has exactly `j + 3` actions. -/
theorem copyAt_menuCard (m : MetricPar) (B : ℝ) (d c : Bool → ℝ) (j : ℕ) :
    ∀ (i : Unit) (x : Place), (((copyAt m B d c j).base.model i).robotMenu x).card = j + 3 := by
  intro i x
  simp [copyAt, copying]

/-- The world `j` of the copy example has a menu budget of `j + 3` actions. -/
theorem copyAt_menuCardLe (m : MetricPar) (B : ℝ) (d c : Bool → ℝ) (j : ℕ) :
    MenuCardLe (j + 3) (copyAt m B d c j) := by
  intro i x
  rw [copyAt_menuCard]

/-- No fixed budget `j` bounds the menus of world `j` of the copy example. -/
theorem copyAt_not_menuCardLe (m : MetricPar) (B : ℝ) (d c : Bool → ℝ) (j : ℕ) :
    ¬ MenuCardLe j (copyAt m B d c j) := by
  intro h
  have hc := h () ⟨0, true, 0⟩
  rw [copyAt_menuCard] at hc
  omega

/-- The exact menu budget of world `j` of the copy example is `L` iff `j + 3 ≤ L`. -/
theorem copyAt_menuCardLe_iff (m : MetricPar) (B : ℝ) (d c : Bool → ℝ) (j L : ℕ) :
    MenuCardLe L (copyAt m B d c j) ↔ j + 3 ≤ L := by
  constructor
  · intro h
    have hc := h () ⟨0, true, 0⟩
    rw [copyAt_menuCard] at hc
    exact hc
  · intro h i x
    rw [copyAt_menuCard]
    exact h

end Rough
end SafeAgents
