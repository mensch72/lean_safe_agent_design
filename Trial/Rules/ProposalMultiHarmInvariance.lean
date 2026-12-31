import Trial.Rules.ProposalInvarianceReach

/-!
# Finite harm families: invariance of summed degrees and path readings

This module lifts the single-harm transport theorems in
`Trial/Rules/ProposalInvarianceRelabel.lean` and
`Trial/Rules/ProposalInvarianceReach.lean` to finite lists of Boolean harm
predicates.  It is independent of the unfinished `ProposalMultiHarm.lean` and
uses no `withHarmful` transport.
-/

namespace Responsibility.Question10.MultiHarm

open Responsibility

set_option linter.unusedSectionVars false

/-- The sum of a finite real family. -/
def familySum : List ℝ → ℝ
  | [] => 0
  | x :: xs => x + familySum xs

/-- The sum of the values assigned to a finite family, indexed by `α`. -/
def degreeSum {α : Type} (harms : List α) (d : α → ℝ) : ℝ :=
  familySum (harms.map d)

@[simp] theorem familySum_nil : familySum [] = 0 := rfl

@[simp] theorem familySum_cons (x : ℝ) (xs : List ℝ) :
    familySum (x :: xs) = x + familySum xs := rfl

@[simp] theorem degreeSum_nil {α : Type} (d : α → ℝ) :
    degreeSum ([] : List α) d = 0 := rfl

@[simp] theorem degreeSum_cons {α : Type} (x : α) (xs : List α) (d : α → ℝ) :
    degreeSum (x :: xs) d = d x + degreeSum xs d := rfl

/-- Pointwise equality on a family gives equality of its sum. -/
theorem degreeSum_congr {α : Type} (harms : List α) {d d' : α → ℝ}
    (h : ∀ harm ∈ harms, d harm = d' harm) :
    degreeSum harms d = degreeSum harms d' := by
  induction harms with
  | nil => rfl
  | cons harm harms ih =>
    rw [degreeSum_cons, degreeSum_cons, h harm List.mem_cons_self]
    congr 1
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- Pointwise equality along a pairwise correspondence gives equality of sums. -/
theorem degreeSum_congr_forall₂ {α β : Type} {r : α → β → Prop}
    {harms : List α} {harms' : List β} (hharms : List.Forall₂ r harms harms')
    {d : α → ℝ} {d' : β → ℝ} (h : ∀ {a b}, r a b → d' b = d a) :
    degreeSum harms' d' = degreeSum harms d := by
  induction hharms with
  | nil => rfl
  | cons hab habs ih =>
    rw [degreeSum_cons, degreeSum_cons, h hab, ih]

variable {S : Sig} {O : Type} {I : Type} [DecidableEq I]

/-- **Adjoining a dummy agent preserves all four summed backward degrees over a
finite harm family.** -/
theorem backward_degreeSums_dummy_agent (ag : OwnerMap S I) (G : Group I)
    (harms : List (O → Bool)) (T : GTree S O ℝ) (p : Path T) :
    degreeSum harms (fun ε => Rb_lbods (Responsibility.Question10.dummyOwner ag)
        (Responsibility.Question10.dummyGroup G) (fun o => ε o = true) T p) =
      degreeSum harms (fun ε => Rb_lbods ag G (fun o => ε o = true) T p) ∧
    degreeSum harms (fun ε => Rb_quwods ownerInfo (Responsibility.Question10.dummyOwner ag)
        (Responsibility.Question10.dummyGroup G) (fun o => ε o = true) T p) =
      degreeSum harms (fun ε => Rb_quwods ownerInfo ag G (fun o => ε o = true) T p) ∧
    degreeSum harms (fun ε => Rb_odquws ownerInfo (Responsibility.Question10.dummyOwner ag)
        (Responsibility.Question10.dummyGroup G) (fun o => ε o = true) T p) =
      degreeSum harms (fun ε => Rb_odquws ownerInfo ag G (fun o => ε o = true) T p) ∧
    degreeSum harms (fun ε => Rb_odquwns ownerInfo (Responsibility.Question10.dummyOwner ag)
        (Responsibility.Question10.dummyGroup G) (fun o => ε o = true) T p) =
      degreeSum harms (fun ε => Rb_odquwns ownerInfo ag G (fun o => ε o = true) T p) := by
  have hd : ∀ ε ∈ harms,
      Rb_lbods (Responsibility.Question10.dummyOwner ag)
          (Responsibility.Question10.dummyGroup G) (fun o => ε o = true) T p =
        Rb_lbods ag G (fun o => ε o = true) T p ∧
      Rb_quwods ownerInfo (Responsibility.Question10.dummyOwner ag)
          (Responsibility.Question10.dummyGroup G) (fun o => ε o = true) T p =
        Rb_quwods ownerInfo ag G (fun o => ε o = true) T p ∧
      Rb_odquws ownerInfo (Responsibility.Question10.dummyOwner ag)
          (Responsibility.Question10.dummyGroup G) (fun o => ε o = true) T p =
        Rb_odquws ownerInfo ag G (fun o => ε o = true) T p ∧
      Rb_odquwns ownerInfo (Responsibility.Question10.dummyOwner ag)
          (Responsibility.Question10.dummyGroup G) (fun o => ε o = true) T p =
        Rb_odquwns ownerInfo ag G (fun o => ε o = true) T p := by
    intro ε _
    exact Responsibility.Question10.backward_degrees_dummy_agent ag G
      (fun o => ε o = true) T p
  exact ⟨degreeSum_congr harms fun ε hε => (hd ε hε).1,
    degreeSum_congr harms fun ε hε => (hd ε hε).2.1,
    degreeSum_congr harms fun ε hε => (hd ε hε).2.2.1,
    degreeSum_congr harms fun ε hε => (hd ε hε).2.2.2⟩

variable {S' : Sig} {O' : Type} {I' : Type} [DecidableEq I']
variable {T : GTree S O ℝ} {T' : GTree S' O' ℝ}
variable {ag : OwnerMap S I} {ag' : OwnerMap S' I}

/-- Transport every Boolean harm predicate in a family along an outcome
equivalence. -/
def relabelHarms (eO : O ≃ O') (harms : List (O → Bool)) : List (O' → Bool) :=
  harms.map fun ε o' => ε (eO.symm o')

/-- The canonically transported harm family satisfies the correspondence required
by `backward_degreeSums_relabel`. -/
theorem forall₂_relabelHarms (eO : O ≃ O') (harms : List (O → Bool)) :
    List.Forall₂ (fun ε ε' => ∀ o, ε' (eO o) = ε o)
      harms (relabelHarms eO harms) := by
  induction harms with
  | nil => exact List.Forall₂.nil
  | cons ε harms ih =>
    change List.Forall₂ (fun ε ε' => ∀ o, ε' (eO o) = ε o) (ε :: harms)
      ((fun o' => ε (eO.symm o')) :: harms.map (fun ε o' => ε (eO.symm o')))
    apply List.Forall₂.cons
    · intro o
      exact congrArg ε (eO.symm_apply_apply o)
    · exact ih

/-- **Simultaneous tree, outcome and agent relabelling preserves all four summed
backward degrees.**  Corresponding Boolean harm predicates must agree after
transport along `eO`; the pairwise correspondence also handles families of
different lengths by ruling them out through `List.Forall₂`. -/
theorem backward_degreeSums_relabel {φ : SigHom S S'} {eO : O ≃ O'}
    (hf : Function.Bijective φ.f) (eI : I ≃ I')
    (hag : ∀ y, ag' (φ.f y) = ag y) (h : TIso φ eO T T')
    (harms : List (O → Bool)) (harms' : List (O' → Bool))
    (hharms : List.Forall₂ (fun ε ε' => ∀ o, ε' (eO o) = ε o) harms harms')
    (G : Group I) (q : Path T') :
    degreeSum harms' (fun ε' => Rb_lbods (eI ∘ ag') (G.image eI)
        (fun o => ε' o = true) T' q) =
      degreeSum harms (fun ε => Rb_lbods ag G (fun o => ε o = true) T (h.back q)) ∧
    degreeSum harms' (fun ε' => Rb_quwods ownerInfo (eI ∘ ag') (G.image eI)
        (fun o => ε' o = true) T' q) =
      degreeSum harms (fun ε => Rb_quwods ownerInfo ag G
        (fun o => ε o = true) T (h.back q)) ∧
    degreeSum harms' (fun ε' => Rb_odquws ownerInfo (eI ∘ ag') (G.image eI)
        (fun o => ε' o = true) T' q) =
      degreeSum harms (fun ε => Rb_odquws ownerInfo ag G
        (fun o => ε o = true) T (h.back q)) ∧
    degreeSum harms' (fun ε' => Rb_odquwns ownerInfo (eI ∘ ag') (G.image eI)
        (fun o => ε' o = true) T' q) =
      degreeSum harms (fun ε => Rb_odquwns ownerInfo ag G
        (fun o => ε o = true) T (h.back q)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply degreeSum_congr_forall₂ hharms
    intro ε ε' hε
    exact (Responsibility.Question10.backward_degrees_relabel hf eI hag h
      (fun o => by rw [hε o]) G q).1
  · apply degreeSum_congr_forall₂ hharms
    intro ε ε' hε
    exact (Responsibility.Question10.backward_degrees_relabel hf eI hag h
      (fun o => by rw [hε o]) G q).2.1
  · apply degreeSum_congr_forall₂ hharms
    intro ε ε' hε
    exact (Responsibility.Question10.backward_degrees_relabel hf eI hag h
      (fun o => by rw [hε o]) G q).2.2.1
  · apply degreeSum_congr_forall₂ hharms
    intro ε ε' hε
    exact (Responsibility.Question10.backward_degrees_relabel hf eI hag h
      (fun o => by rw [hε o]) G q).2.2.2

/-- **A path sum of summed harm readings is invariant under relabelling.**
At every corresponding step, each pair of readings related by `r` must have the
same value after transport.  The finite sums over harms are then interchanged
with the path sum by the single-reading theorem. -/
theorem contributionSum_family_relabel {α β : Type} {r : α → β → Prop}
    {φ : SigHom S S'} {eO : O ≃ O'} (eI : I ≃ I')
    (hag : ∀ y, ag' (φ.f y) = ag y) (h : TIso φ eO T T')
    (harms : List α) (harms' : List β) (hharms : List.Forall₂ r harms harms')
    (G : Group I)
    (Δ : α → (q : Path T) → Step q.subtree → ℝ)
    (Δ' : β → (q : Path T') → Step q.subtree → ℝ)
    (hΔ : ∀ {a b}, r a b → ∀ (x : Path T') (s : Step x.subtree),
      Δ' b x s = Δ a (h.back x) ((h.atPos x).stepBack s)) (q : Path T') :
    pathSum (eI ∘ ag') (G.image eI) T'
        (fun x s => degreeSum harms' (fun b => Δ' b x s)) q =
      pathSum ag G T
        (fun x s => degreeSum harms (fun a => Δ a x s)) (h.back q) := by
  apply Responsibility.Question10.Relabel.contributionSum_relabel eI hag h G
  intro x s
  apply degreeSum_congr_forall₂ hharms
  intro a b hab
  exact hΔ hab x s

/-- **Plan-reachability lifts to pairwise corresponding finite path families.**
The input relation says that each old path is the pullback of the corresponding
new path; the output relates their plan-reachability propositions. -/
theorem planReachable_family_relabel {φ : SigHom S S'} {eO : O ≃ O'}
    (hf : Function.Bijective φ.f) (eI : I ≃ I')
    (hag : ∀ y, ag' (φ.f y) = ag y) (h : TIso φ eO T T')
    (G : Group I) {paths : List (Path T)} {paths' : List (Path T')}
    (hpaths : List.Forall₂ (fun p q => h.back q = p) paths paths') :
    List.Forall₂ (fun q p =>
      Responsibility.Question10.Relabel.PlanReachable (eI ∘ ag') (G.image eI) q ↔
        Responsibility.Question10.Relabel.PlanReachable ag G p) paths' paths := by
  induction hpaths with
  | nil => exact List.Forall₂.nil
  | cons hp hps ih =>
    apply List.Forall₂.cons
    · rw [← hp]
      exact Responsibility.Question10.Relabel.planReachable_relabel hf eI hag h G _
    · exact ih

end Responsibility.Question10.MultiHarm
