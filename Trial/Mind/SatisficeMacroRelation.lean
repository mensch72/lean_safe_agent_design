import Trial.Mind.SatisficeMacro

/-!
# Macro soundness from an explicit micro/macro relation

`Trial/Mind/SatisficeMacro.lean` reduces a macro aspiration guarantee to the one-step condition
`SetSpec.MacroSound P p W`: at every micro state `x`, the macro set `W (p x)` lies in one step of
the micro set-valued recursion applied to `W ∘ p`.  That file leaves open the derivation of this
condition from a relation between a macro model and a refinement.

This file supplies an explicit relation.  A micro model `(G, P)` on the states `X` refines a macro
model `(H, Q)` on the states `Y` along a map `p : X → Y` when:

* the macro pre-event draw is the push-forward of the micro draw;
* terminal continuation sets of the macro model lie in those of the micro model;
* the free movers are the same;
* at a macro state `p y` the macro state policy is the micro state policy at `y`;
* every macro menu action is a micro menu action;
* the macro landing law is the push-forward of the micro landing law;
* the contribution `cm` and factor `κ` agree on every corresponding micro and macro move.

Under this relation, every stage of the macro recursion is contained in the corresponding stage of
the micro recursion; hence the macro feasibility sets are sound as macro sets for the micro model
(`SetSpec.macroSound_of_refines`), lie inside the micro feasibility sets
(`SetSpec.MacroRefines.subset_feas`), and inherit the aspiration guarantee
(`SetSpec.MacroRefines.guarantee`).  No rank law is needed to define the relation; the rank laws of
the two forms are used only where the defining equation or the guarantee reads them.

The relation is one-sided: the micro menu may be strictly larger and the micro policy may charge
actions outside the macro menu.  Both only enlarge the micro sets, which is the direction needed
for `𝒱^in_macro ⊆ 𝒱_micro`.
-/

namespace SafeAgents
namespace Aspiration

open Pointwise EventGameForm

variable {S : GameSig} {X Y K D V : Type}
  [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]

/-! ### Weighted Minkowski sums and push-forwards -/

/-- A weighted Minkowski sum over the push-forward of a weighted list is contained in the sum over
the original list when the set at the image contains the set at each charged preimage. -/
theorem FinDist.setSum_map_subset {α β : Type} (d : FinDist K α) (f : α → β) (F : β → Set V)
    (G : α → Set V) (h : ∀ a, d.Charges a → F (f a) ⊆ G a) :
    (d.map f).setSum F ⊆ d.setSum G := by
  have hfilter : (d.entries.map fun q : α × K => (f q.1, q.2)).filter
        (fun q : β × K => q.2 ≠ 0) =
      (d.entries.filter fun q : α × K => q.2 ≠ 0).map fun q => (f q.1, q.2) := by
    induction d.entries with
    | nil => rfl
    | cons q l ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases hq : q.2 = 0
      · simp only [hq, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        exact ih
      · simp only [hq, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
        exact congrArg (List.cons (f q.1, q.2)) ih
  unfold FinDist.setSum FinDist.map
  rw [hfilter, List.map_map]
  apply list_sum_mono
  intro q hq
  obtain ⟨hq1, hq2⟩ := List.mem_filter.1 hq
  apply Set.smul_set_mono
  exact h q.1 ⟨q.2, hq1, by simpa using hq2⟩

/-! ### The micro/macro relation -/

/-- **an explicit refinement relation between a micro model and a macro model**.  The forms `G`
and `H` share the signature `S` and the weights `K`; `p` maps micro states to macro states.  The
relation says that the macro draw and landing laws are push-forwards, macro menus are contained in
micro menus, policies agree at mapped states, contributions and factors agree on corresponding
moves, and macro continuations are contained in micro continuations. -/
structure SetSpec.MacroRefines {G : EventGameForm S X K D} {H : EventGameForm S Y K D}
    (P : SetSpec G V) (Q : SetSpec H V) (p : X → Y) : Prop where
  /-- the macro draw is the image of the micro draw -/
  pre_map : ∀ x, H.pre (p x) = (G.pre x).map fun q => (q.1, p q.2)
  /-- macro terminal continuations lie in micro continuations -/
  cont_subset : ∀ x, Q.cont (p x) ⊆ P.cont x
  /-- the free movers are the same in both models -/
  free_eq : ∀ m, Q.free m = P.free m
  /-- the macro policy at the image state is the micro policy -/
  σ_eq : ∀ e y, P.σ e y = Q.σ e (p y)
  /-- every macro menu action is a micro menu action -/
  menu_subset : ∀ e y, H.menuAt e (p y) ⊆ G.menuAt e y
  /-- the macro landing law is the image of the micro landing law -/
  land_map : ∀ e y a, H.land e (p y) a = (G.land e y a).map p
  /-- the contributions agree on corresponding moves -/
  cm_eq : ∀ x e y a x', Q.cm ⟨p x, e, p y, a, p x'⟩ = P.cm ⟨x, e, y, a, x'⟩
  /-- the factors agree on corresponding moves -/
  κ_eq : ∀ x e y a x', Q.κ ⟨p x, e, p y, a, p x'⟩ = P.κ ⟨x, e, y, a, x'⟩

namespace SetSpec.MacroRefines

variable {G : EventGameForm S X K D} {H : EventGameForm S Y K D}
  {P : SetSpec G V} {Q : SetSpec H V} {p : X → Y}

/-- the land stage of the macro recursion is contained in the land stage of the micro recursion. -/
theorem land_subset (hrel : P.MacroRefines Q p) (W : Y → Set V) (x : X) (e : S.E) (y : X)
    (a : S.A) :
    Q.stages.land (p x) e (p y) a W ⊆
      P.stages.land x e y a (fun x' => W (p x')) := by
  simp only [SetSpec.stages]
  rw [hrel.land_map e y a]
  apply FinDist.setSum_map_subset (G.land e y a) p
    (fun ym => {Q.cm ⟨p x, e, p y, a, ym⟩} + Q.κ ⟨p x, e, p y, a, ym⟩ • W ym)
    (fun x' => {P.cm ⟨x, e, y, a, x'⟩} + P.κ ⟨x, e, y, a, x'⟩ • W (p x'))
  intro x' _
  rw [hrel.cm_eq x e y a x', hrel.κ_eq x e y a x']

/-- the action stage of the macro recursion is contained in the action stage of the micro
recursion. -/
theorem act_subset (hrel : P.MacroRefines Q p) (W : Y → Set V) (x : X) (e : S.E) (y : X) :
    Q.stages.act (p x) e (p y) (fun a => Q.stages.land (p x) e (p y) a W) ⊆
      P.stages.act x e y (fun a => P.stages.land x e y a (fun x' => W (p x'))) := by
  simp only [SetSpec.stages]
  by_cases hfree : P.free (S.owner e) = true
  · have hfreeQ : Q.free (S.owner e) = true := by
      rw [hrel.free_eq (S.owner e)]; exact hfree
    simp only [hfreeQ, hfree, ↓reduceIte]
    refine convexHull_mono ?_
    intro v hv
    simp only [Set.mem_iUnion, exists_prop] at hv ⊢
    obtain ⟨a, ha, hv⟩ := hv
    exact ⟨a, hrel.menu_subset e y ha, hrel.land_subset W x e y a hv⟩
  · have hfreeQ : Q.free (S.owner e) = false := by
      have hq : Q.free (S.owner e) = P.free (S.owner e) := hrel.free_eq (S.owner e)
      rw [hq]
      simpa using hfree
    simp only [hfree, Bool.false_eq_true, ↓reduceIte]
    rw [hfreeQ]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hrel.σ_eq e y]
    apply setSum_mono
    intro a _
    exact hrel.land_subset W x e y a

/-- the one-step operator of the macro recursion is contained in the one-step operator of the
micro recursion on the pull-back of the macro sets. -/
theorem step_subset (hrel : P.MacroRefines Q p) (W : Y → Set V) (x : X) :
    Q.stages.step (p x) W ⊆ P.stages.step x (fun x' => W (p x')) := by
  let qQ : S.E × Y → Set V := fun q =>
    Q.stages.act (p x) q.1 q.2 fun a => Q.stages.land (p x) q.1 q.2 a W
  let qP : S.E × X → Set V := fun q =>
    P.stages.act x q.1 q.2 fun a => P.stages.land x q.1 q.2 a (fun x' => W (p x'))
  have hterm : H.isTerminal (p x) = G.isTerminal x := by
    unfold EventGameForm.isTerminal
    rw [hrel.pre_map x]
    simp [FinDist.map]
  have hcont : (if H.isTerminal (p x) then Q.cont (p x) else 0) ⊆
      (if G.isTerminal x then P.cont x else 0) := by
    rw [hterm]
    by_cases ht : G.isTerminal x = true
    · simp only [ht, ↓reduceIte]
      exact hrel.cont_subset x
    · simp [ht]
  have hsum : (H.pre (p x)).setSum qQ ⊆ (G.pre x).setSum qP := by
    rw [hrel.pre_map x]
    apply FinDist.setSum_map_subset (G.pre x) (fun q : S.E × X => (q.1, p q.2)) qQ qP
    intro q _
    exact hrel.act_subset W x q.1 q.2
  simp only [Staged.step, SetSpec.stages]
  exact Set.add_subset_add hcont hsum

end SetSpec.MacroRefines

/-- **macro soundness from an explicit micro/macro relation**: if the micro model refines the
macro model along `p`, the macro feasibility family is macro sound for the micro model. -/
theorem SetSpec.macroSound_of_refines {G : EventGameForm S X K D} {H : EventGameForm S Y K D}
    {P : SetSpec G V} {Q : SetSpec H V} {p : X → Y}
    (hrel : P.MacroRefines Q p) (hH : H.RankLaw) (hσQ : Q.σ.OnMenu H) :
    P.MacroSound p Q.feas := by
  intro x
  rw [Q.feas_eq hH hσQ (p x)]
  exact hrel.step_subset Q.feas x

/-- **the macro feasibility sets lie inside the micro feasibility sets** under the explicit
refinement relation. -/
theorem SetSpec.MacroRefines.subset_feas {G : EventGameForm S X K D} {H : EventGameForm S Y K D}
    {P : SetSpec G V} {Q : SetSpec H V} {p : X → Y}
    (hrel : P.MacroRefines Q p) (hH : H.RankLaw) (hσQ : Q.σ.OnMenu H)
    (hG : G.RankLaw) (hσP : P.σ.OnMenu G) (x : X) :
    Q.feas (p x) ⊆ P.feas x :=
  (SetSpec.macroSound_of_refines hrel hH hσQ).subset_feas hG hσP x

/-- **an aspiration met in the macro model is guaranteed in the micro model** under the explicit
refinement relation. -/
theorem SetSpec.MacroRefines.guarantee [IsStrictOrderedRing K] [WaitWF D]
    {G : EventGameForm S X K D} {H : EventGameForm S Y K D}
    {P : SetSpec G V} {Q : SetSpec H V} {p : X → Y}
    (hrel : P.MacroRefines Q p) (hH : H.RankLaw) (hσQ : Q.σ.OnMenu H)
    (hG : G.WF) (hσP : P.σ.IsPolicyAtDraws G)
    (contV : X → V) (hcont : ∀ x, P.cont x = {contV x}) (x₀ : X) (A : Set V)
    (hmeet : (A ∩ Q.feas (p x₀)).Nonempty) :
    ∃ pol : List (Move S X) → StatePolicy S X K, (∀ h, (pol h).IsPolicyAtDraws G) ∧
      (AspRule.ofHistory x₀ (fun _ => Set.univ) pol).value P contV (x₀, []) ∈ A :=
  SetSpec.MacroSound.guarantee (SetSpec.macroSound_of_refines hrel hH hσQ)
    hG hσP contV hcont x₀ A hmeet

end Aspiration
end SafeAgents
