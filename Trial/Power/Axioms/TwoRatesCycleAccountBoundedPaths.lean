import Mathlib
import Trial.Power.Axioms.TwoRatesCycleAccount
import Trial.Power.Axioms.TwoRatesCycleAccountUnbounded
import Trial.Power.Axioms.TwoRatesCycleErasure

/-!
# Bounded two-rate accounts on finite cyclic graphs

This file uses a Floyd--Warshall induction on the allowed intermediate vertices.
A path has an affine transfer `x ↦ offset + product * x`.  When a new intermediate
vertex is allowed, a path splits into a prefix, a list of positive loops, and a
suffix.  A scalar geometric-series estimate bounds the loop composition.
-/

namespace SafeAgents.TwoRates.CycleAccountBounded

open SafeAgents.TwoRates.FiniteHeightAccount
open SafeAgents.TwoRates.CycleAccount

universe u v

/-! ### Indexed paths and their affine transfers -/

section Paths

variable {σ : Type u} [Quiver.{v} σ]

/-- The product of the edge weights along a path. -/
noncomputable def pathProd (w : ∀ {s t : σ}, (s ⟶ t) → ℝ) {s t : σ}
    (p : Quiver.Path s t) : ℝ :=
  Quiver.Path.weight w p

@[simp] theorem pathProd_nil (w : ∀ {s t : σ}, (s ⟶ t) → ℝ) (s : σ) :
    pathProd w (Quiver.Path.nil : Quiver.Path s s) = 1 := by
  exact Quiver.Path.weight_nil w s

@[simp] theorem pathProd_cons (w : ∀ {s t : σ}, (s ⟶ t) → ℝ) {s t r : σ}
    (p : Quiver.Path s t) (e : t ⟶ r) :
    pathProd w (p.cons e) = pathProd w p * w e := by
  exact Quiver.Path.weight_cons w p e

theorem pathProd_comp (w : ∀ {s t : σ}, (s ⟶ t) → ℝ) {s t r : σ}
    (p : Quiver.Path s t) (q : Quiver.Path t r) :
    pathProd w (p.comp q) = pathProd w p * pathProd w q := by
  exact Quiver.Path.weight_comp w p q

theorem pathProd_nonneg (w : ∀ {s t : σ}, (s ⟶ t) → ℝ)
    (hw : ∀ {s t : σ} (e : s ⟶ t), 0 ≤ w e) {s t : σ}
    (p : Quiver.Path s t) : 0 ≤ pathProd w p := by
  exact Quiver.Path.weight_nonneg (fun e => hw e) p

/-- Transfer an incoming account through a path. -/
noncomputable def pathTransfer (u : σ → ℝ) (w : ∀ {s t : σ}, (s ⟶ t) → ℝ)
    {s t : σ} (p : Quiver.Path s t) (x : ℝ) : ℝ :=
  Quiver.Path.recOn p (motive := fun _ _ => ℝ) x
    (fun {t r} _ e ih => u r + w e * ih)

@[simp] theorem pathTransfer_nil (u : σ → ℝ) (w : ∀ {s t : σ}, (s ⟶ t) → ℝ)
    (s : σ) (x : ℝ) :
    pathTransfer u w (Quiver.Path.nil : Quiver.Path s s) x = x := by
  rfl

@[simp] theorem pathTransfer_cons (u : σ → ℝ) (w : ∀ {s t : σ}, (s ⟶ t) → ℝ)
    {s t r : σ} (p : Quiver.Path s t) (e : t ⟶ r) (x : ℝ) :
    pathTransfer u w (p.cons e) x = u r + w e * pathTransfer u w p x := by
  rfl

/-- The constant term of a path transfer. -/
noncomputable def pathOffset (u : σ → ℝ) (w : ∀ {s t : σ}, (s ⟶ t) → ℝ)
    {s t : σ} (p : Quiver.Path s t) : ℝ :=
  pathTransfer u w p 0

@[simp] theorem pathOffset_nil (u : σ → ℝ) (w : ∀ {s t : σ}, (s ⟶ t) → ℝ)
    (s : σ) : pathOffset u w (Quiver.Path.nil : Quiver.Path s s) = 0 := by
  rfl

@[simp] theorem pathOffset_cons (u : σ → ℝ) (w : ∀ {s t : σ}, (s ⟶ t) → ℝ)
    {s t r : σ} (p : Quiver.Path s t) (e : t ⟶ r) :
    pathOffset u w (p.cons e) = u r + w e * pathOffset u w p := by
  rfl

theorem pathTransfer_comp (u : σ → ℝ) (w : ∀ {s t : σ}, (s ⟶ t) → ℝ)
    {s t r : σ} (p : Quiver.Path s t) (q : Quiver.Path t r) (x : ℝ) :
    pathTransfer u w (p.comp q) x = pathTransfer u w q (pathTransfer u w p x) := by
  induction q with
  | nil => rfl
  | cons q e ih => simp only [Quiver.Path.comp_cons, pathTransfer_cons, ih]

theorem pathTransfer_eq_offset_add_prod (u : σ → ℝ) (w : ∀ {s t : σ}, (s ⟶ t) → ℝ)
    {s t : σ} (p : Quiver.Path s t) (x : ℝ) :
    pathTransfer u w p x = pathOffset u w p + pathProd w p * x := by
  induction p with
  | nil => simp [pathOffset]
  | cons p e ih =>
      simp only [pathTransfer_cons, pathOffset_cons, pathProd_cons, ih]
      ring

theorem pathOffset_comp (u : σ → ℝ) (w : ∀ {s t : σ}, (s ⟶ t) → ℝ)
    {s t r : σ} (p : Quiver.Path s t) (q : Quiver.Path t r) :
    pathOffset u w (p.comp q) =
      pathOffset u w q + pathProd w q * pathOffset u w p := by
  unfold pathOffset
  rw [pathTransfer_comp]
  simp only [pathTransfer_eq_offset_add_prod]
  ring

theorem pathOffset_nonneg (u : σ → ℝ) (w : ∀ {s t : σ}, (s ⟶ t) → ℝ)
    (hu : ∀ s, 0 ≤ u s) (hw : ∀ {s t : σ} (e : s ⟶ t), 0 ≤ w e)
    {s t : σ} (p : Quiver.Path s t) : 0 ≤ pathOffset u w p := by
  induction p with
  | nil => simp
  | cons p e ih => exact add_nonneg (hu _) (mul_nonneg (hw e) ih)

/-- The account starts with the increment at the source. -/
noncomputable def pathAccount (u : σ → ℝ) (w : ∀ {s t : σ}, (s ⟶ t) → ℝ)
    {s t : σ} (p : Quiver.Path s t) : ℝ :=
  pathTransfer u w p (u s)

theorem pathAccount_eq_offset_add_prod (u : σ → ℝ) (w : ∀ {s t : σ}, (s ⟶ t) → ℝ)
    {s t : σ} (p : Quiver.Path s t) :
    pathAccount u w p = pathOffset u w p + pathProd w p * u s := by
  exact pathTransfer_eq_offset_add_prod u w p (u s)

end Paths

/-! ### Target and internal vertices -/

section Internal

variable {σ : Type u} [Quiver.{v} σ] [DecidableEq σ]

/-- All targets of edges, in order.  Equivalently, all vertices except the source. -/
def pathTargets {s t : σ} (p : Quiver.Path s t) : List σ :=
  p.vertices.tail

/-- Vertices strictly between the source and target. -/
def pathInternal {s t : σ} (p : Quiver.Path s t) : List σ :=
  (pathTargets p).dropLast

/-- All internal vertices belong to `W`. -/
def PathInternalSubset (W : Finset σ) {s t : σ} (p : Quiver.Path s t) : Prop :=
  ∀ x ∈ pathInternal p, x ∈ W

@[simp] theorem pathTargets_nil (s : σ) :
    pathTargets (Quiver.Path.nil : Quiver.Path s s) = [] := by
  rfl

@[simp] theorem pathInternal_nil (s : σ) :
    pathInternal (Quiver.Path.nil : Quiver.Path s s) = [] := by
  rfl

theorem pathTargets_cons {s t r : σ} (p : Quiver.Path s t) (e : t ⟶ r) :
    pathTargets (p.cons e) = pathTargets p ++ [r] := by
  simp only [pathTargets, Quiver.Path.vertices_cons, List.concat_eq_append,
    List.tail_append_of_ne_nil (Quiver.Path.vertices_ne_nil p)]

theorem pathTargets_comp {s t r : σ} (p : Quiver.Path s t) (q : Quiver.Path t r) :
    pathTargets (p.comp q) = pathTargets p ++ pathTargets q := by
  induction q with
  | nil => simp
  | cons q e ih =>
      rw [Quiver.Path.comp_cons, pathTargets_cons, pathTargets_cons, ih,
        List.append_assoc]

theorem pathTargets_ne_nil_of_length_pos {s t : σ} {p : Quiver.Path s t}
    (hp : 0 < p.length) : pathTargets p ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  simp only [pathTargets, List.length_tail, Quiver.Path.vertices_length,
    List.length_nil] at hlen
  omega

theorem pathInternal_comp_of_length_pos {s t r : σ} (p : Quiver.Path s t)
    (q : Quiver.Path t r) (hq : 0 < q.length) :
    pathInternal (p.comp q) = pathTargets p ++ pathInternal q := by
  rw [pathInternal, pathTargets_comp,
    List.dropLast_append_of_ne_nil (pathTargets_ne_nil_of_length_pos hq)]
  rfl

theorem mem_pathInternal_comp_left {s t r : σ} (p : Quiver.Path s t)
    (q : Quiver.Path t r) {x : σ} (hx : x ∈ pathInternal p) :
    x ∈ pathInternal (p.comp q) := by
  by_cases hq : q.length = 0
  · have hst : t = r := Quiver.Path.eq_of_length_zero q hq
    subst r
    have : q = Quiver.Path.nil := Quiver.Path.eq_nil_of_length_zero q hq
    subst q
    simpa using hx
  · have hqpos : 0 < q.length := Nat.pos_of_ne_zero hq
    rw [pathInternal_comp_of_length_pos p q hqpos]
    exact List.mem_append_left _ (List.dropLast_subset _ hx)

theorem mem_pathInternal_comp_right {s t r : σ} (p : Quiver.Path s t)
    (q : Quiver.Path t r) {x : σ} (hx : x ∈ pathInternal q) :
    x ∈ pathInternal (p.comp q) := by
  by_cases hq : q.length = 0
  · have hlen : (pathInternal q).length = 0 := by
      simp [pathInternal, pathTargets, List.length_dropLast, List.length_tail, hq]
    have hnil : pathInternal q = [] := List.length_eq_zero_iff.mp hlen
    rw [hnil] at hx
    simp at hx
  · have hqpos : 0 < q.length := Nat.pos_of_ne_zero hq
    rw [pathInternal_comp_of_length_pos p q hqpos]
    exact List.mem_append_right _ hx

theorem pathInternalSubset_of_comp_left {W : Finset σ} {s t r : σ}
    {p : Quiver.Path s t} {q : Quiver.Path t r}
    (h : PathInternalSubset W (p.comp q)) : PathInternalSubset W p := by
  intro x hx
  exact h x (mem_pathInternal_comp_left p q hx)

theorem pathInternalSubset_of_comp_right {W : Finset σ} {s t r : σ}
    {p : Quiver.Path s t} {q : Quiver.Path t r}
    (h : PathInternalSubset W (p.comp q)) : PathInternalSubset W q := by
  intro x hx
  exact h x (mem_pathInternal_comp_right p q hx)

theorem pathInternalSubset_insert_of_notMem {W : Finset σ} {v : σ} {s t : σ}
    {p : Quiver.Path s t} (h : PathInternalSubset (insert v W) p)
    (hv : v ∉ pathInternal p) : PathInternalSubset W p := by
  intro x hx
  have hx' := h x hx
  have hxv : x ≠ v := by
    intro hxv
    subst x
    exact hv hx
  simpa [Finset.mem_insert, hxv] using hx'

end Internal

end SafeAgents.TwoRates.CycleAccountBounded
