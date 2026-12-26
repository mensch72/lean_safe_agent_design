import Trial.Aspiration.RuleGuarantee

/-!
# Trial: macro aspirations under refinement (plan task 9.2, the part left open; Section 5.11)

A macro model gives a set of vectors to each macro state.  When is an aspiration that is feasible
there also feasible in the micro model?

* `SetSpec.subset_feas_of_step`: a family of sets on the micro states that lies, state by state, in
  one step of the set-valued recursion applied to the family itself, lies in the feasibility sets.
* `SetSpec.MacroSound`: the soundness condition for macro sets `W` read through a map `p` from the
  micro states to the macro states, one micro step at a time.
* `SetSpec.MacroSound.subset_feas` (`𝒱^in_macro ⊆ 𝒱_micro`) and `SetSpec.MacroSound.guarantee`: an
  aspiration that meets the macro set of the start is met by a behaviour with memory in the micro
  model.

Open: a relation between two models (a macro form and its refinement) from which the condition
follows for the feasibility sets of the macro form.
-/

namespace SafeAgents
namespace Aspiration

open EventGameForm

variable {S : GameSig} {X Y K D V : Type} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
  {G : EventGameForm S X K D}

/-- **sets that support themselves in one step are feasible.**

* `hG`, `hσ`, `hv`: `G.RankLaw`; `P.σ.OnMenu G`; `∀ (x : X), v x ⊆ P.stages.step x v`
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic
* `G`: the form, with `hG`: the rank law
* `P`: the data of the set-valued recursion, with `hσ`: its policy is on the menus
* `v`: the family of sets, with `hv`: each lies in one step of the recursion applied to `v`
* `x`: the state

The result is `v x ⊆ P.feas x`. -/
theorem SetSpec.subset_feas_of_step (P : SetSpec G V) (hG : G.RankLaw) (hσ : P.σ.OnMenu G)
    (v : X → Set V) (hv : ∀ x, v x ⊆ P.stages.step x v) (x : X) : v x ⊆ P.feas x :=
  SelfSupporting.subset_feas (P := P) (F := ⟨v, fun x e y => P.stages.act x e y fun a =>
    P.stages.land x e y a v, fun x e y a => P.stages.land x e y a v⟩)
    ⟨hv, fun _ _ _ => subset_rfl, fun _ _ _ _ _ => subset_rfl⟩ hG hσ x

/-- **the soundness condition for macro sets**: the macro set of every micro state lies in one micro
step of the set-valued recursion with the macro sets at the landing states.  A macro move that takes
several micro moves is covered by giving the micro states between them points of `Y` of their own.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Y`: the macro states
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic
* `G`: the micro form
* `P`: the data of the set-valued recursion
* `p`: the map from the micro states to the macro states
* `W`: the macro sets

The result is a proposition. -/
def SetSpec.MacroSound (P : SetSpec G V) (p : X → Y) (W : Y → Set V) : Prop :=
  ∀ x, W (p x) ⊆ P.stages.step x fun x' => W (p x')

/-- **sound macro sets lie inside the micro feasibility sets** (`𝒱^in_macro ⊆ 𝒱_micro`).

* `hW`, `hG`, `hσ`: `P.MacroSound p W`; `G.RankLaw`; `P.σ.OnMenu G`
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Y`: the macro states
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic
* `G`: the micro form, with `hG`: the rank law
* `P`: the data of the set-valued recursion, with `hσ`: its policy is on the menus
* `p`: the map from the micro states to the macro states
* `W`: the macro sets, with `hW`: they are sound
* `x`: the micro state

The result is `W (p x) ⊆ P.feas x`. -/
theorem SetSpec.MacroSound.subset_feas {P : SetSpec G V} {p : X → Y} {W : Y → Set V}
    (hW : P.MacroSound p W) (hG : G.RankLaw) (hσ : P.σ.OnMenu G) (x : X) : W (p x) ⊆ P.feas x :=
  P.subset_feas_of_step hG hσ (fun x => W (p x)) hW x

/-- **an aspiration that meets the macro set of the start is met in the micro model** by a behaviour
with memory.

* `hW`, `hG`, `hσ`, `hcont`: `P.MacroSound p W`; `G.WF`; `P.σ.IsPolicyAtDraws G`; `∀ (x : X), P.cont
  x = {contV x}`
* `hmeet`: `(A ∩ W (p x₀)).Nonempty`
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Y`: the macro states
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  arithmetic
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `G`: the micro form, with `hG`: it is well formed
* `P`: the data of the set-valued recursion, with `hσ`: its policy is a policy at the draws
* `contV`: the continuation value at terminal states, with `hcont`: the continuation sets are its
  singletons
* `p`: the map from the micro states to the macro states
* `W`: the macro sets, with `hW`: they are sound
* `x₀`: the start state
* `A`: the aspiration, with `hmeet`: it meets the macro set of the start

The result is a behaviour on the menus with its value at the start in `A`. -/
theorem SetSpec.MacroSound.guarantee [IsStrictOrderedRing K] [WaitWF D] {P : SetSpec G V}
    {p : X → Y} {W : Y → Set V} (hW : P.MacroSound p W) (hG : G.WF) (hσ : P.σ.IsPolicyAtDraws G)
    (contV : X → V) (hcont : ∀ x, P.cont x = {contV x}) (x₀ : X) (A : Set V)
    (hmeet : (A ∩ W (p x₀)).Nonempty) :
    ∃ pol : List (Move S X) → StatePolicy S X K, (∀ h, (pol h).IsPolicyAtDraws G) ∧
      (AspRule.ofHistory x₀ (fun _ => Set.univ) pol).value P contV (x₀, []) ∈ A :=
  Aspiration.guarantee hG P hσ contV hcont x₀ A
    (hmeet.mono (Set.inter_subset_inter_right _ (hW.subset_feas hG.rank_lt hσ.onMenu x₀)))

end Aspiration
end SafeAgents
