import SafeAgents.Power.Axioms.SMLevels

/-!
# (P4a) on the SemiMarkov domain with the laws of the models

A variant of the reading `AxiomP4aSM` (`notes/phase-a-g-semimarkov.md`, Section 3.4) that also
asks the laws of the models (`SemiMarkovModel.WF`) of the old model and of the model with the new
human. The lemma of the operations that the old humans keep their capabilities
(`SemiMarkovModel.domQB_addHuman_old`) reads them: the rank law of both forms, and the joint laws
of the believed behaviour at the start of a round, which the chain rule of a round needs.
Admissibility of the situations does not give them: it reads the image of a model as an event
game form, at the charged draws only.

The variant is weaker than the reading (`axiomP4aSMWF_of_axiomP4aSM`); it stands beside it.
-/

namespace SafeAgents

variable {K : Type} [Field K] [LinearOrder K]

/-- **(P4a) with the laws of the models**: `AxiomP4aSM` with `M.WF` asked of the old model and
`(M.addHuman menu goals' target' cond' joint').WF` asked of the model with the new human.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `[DecidableEq K]`: decidable equality of the scalars, which `SemiMarkovModel.sit` needs
* `I`: the individual power object (level I)
* `P`: the aggregate object (level P) that the axiom constrains

The result is the proposition that `P` meets (P4a) on the well-formed models of the SemiMarkov
domain. -/
def AxiomP4aSMWF [DecidableEq K] (I : IPObject K) (P : PPObject K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]
    (M : SemiMarkovModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (s : St),
    M.WF → (M.sit πr πh).Adm → (M.sit πr πh).Unit → (M.sit πr πh).humans ≠ [] →
    ∀ ε : K, 0 < ε → ∃ B : K, ∀ {Γ' : Type} (menu : St → List Ah) (goals' : List Γ')
      (target' : Γ' → St → Bool) (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist K (List Ah))
      (joint' : St → FinDist K (List Ah)) (πh' : Fin (n + 1) → St → FinDist K Ah),
      let σ' := (M.addHuman menu goals' target' cond' joint').sit πr πh'
      (M.addHuman menu goals' target' cond' joint').WF →
      σ'.Adm → σ'.Unit → (∀ h : Fin n, πh' h.castSucc = πh h) →
      M.toRoundModel.KeepsOldBehaviour goals' cond' joint' →
      B < σ'.ipv I (RoundMover.human (Fin.last n)) (RoundState.round s) →
      |σ'.ppv P (RoundState.round s) - (M.sit πr πh).ppv P (RoundState.round s)| < ε

/-- **(P4a) gives (P4a) with the laws of the models**: the variant asks more of the models, so it
asks less of the aggregate.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `[DecidableEq K]`: decidable equality of the scalars
* `I`: the individual power object (implicit)
* `P`: the aggregate object (implicit)
* `h`: (P4a) for `I` and `P`

The result is `AxiomP4aSMWF I P`. -/
theorem axiomP4aSMWF_of_axiomP4aSM [DecidableEq K] {I : IPObject K} {P : PPObject K}
    (h : AxiomP4aSM I P) : AxiomP4aSMWF I P := by
  intro n St Ar Ah Γ _ _ _ M πr πh s _ hA hU hne ε hε
  obtain ⟨B, hB⟩ := h M πr πh s hA hU hne ε hε
  exact ⟨B, fun menu goals' target' cond' joint' πh' _ => hB menu goals' target' cond' joint' πh'⟩

end SafeAgents
