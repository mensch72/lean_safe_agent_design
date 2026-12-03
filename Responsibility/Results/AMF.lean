import Responsibility.Results.Prop2

set_option linter.unusedSectionVars false

/-!
# (AMF): ambiguity monotonicity of forward responsibility

Removing a possibility of an ambiguity node removes scenarios.  The influence `R_f^3` is a
maximum over scenarios of the class of the node, so it cannot increase (all decision positions
of the new tree, not only those outside the branch of the ambiguity node, are covered).
The other variants can increase: `R_f^1` because removing a good possibility raises the
guaranteed likelihood of an action, `R_f^2` and `R_f^4` because removing a bad possibility
from one action lowers `μ` (resp. the minimal risk) of the node without lowering the value
of the other action.  Variant 0 has no forward responsibility (`0`), so it trivially satisfies
(AMF).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the derivation with no local steps -/
def Ctx.refl (L : GTree S O K → GTree S O K → Type) : (T : GTree S O K) → Ctx (SigHom.id S) L T T
  | .outcome o => .outcome o
  | .decision y child => .decision y fun b => Ctx.refl L (child b)
  | .ambiguity ι child => .ambiguity ι fun i => Ctx.refl L (child i)
  | .chance ι p child => .chance ι p fun i => Ctx.refl L (child i)

section AMF
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem AMF.root {t t' : GTree S O K} (l : AMF t t') : Dom ag G ε t t' := by
  cases l with
  | remove ι child =>
    rintro τ' ⟨i, r'⟩
    exact ⟨τ', Res.extendAmb (some i) (r' i), fun _ h => absurd rfl h,
      fun σ => (like_extendAmb ε σ τ' (child := child) (some i) (r' i)).trans rfl⟩

theorem AMF.pos {t t' : GTree S O K} (l : AMF t t') (q' : Path t') :
    Dom ag G ε (AMF.bk l q').subtree q'.subtree := by
  cases l with
  | remove ι child =>
    cases q' with
    | here => exact AMF.root ag G ε (.remove ι child)
    | cons s q => cases s; exact DomM.of_eq _ rfl

theorem AMF.lab {t t' : GTree S O K} (l : AMF t t') (q' : Path t') (y : S.Y)
    (hy : q'.subtree.label? = some y) : (AMF.bk l q').subtree.label? = some y := by
  cases l with
  | remove ι child =>
    cases q' with
    | here => simp [GTree.label?] at hy
    | cons s q => cases s; exact hy

end AMF

theorem odquws_AMF : (odquws (ownerInfos K)).AMF := by
  intro I O _ S ag T T' hT _ h ε _ G q hq
  obtain ⟨y, hy⟩ := GTree.label?_of_isDecision hq
  have hpos := Ctx.domM_at ag G ε AMF.bk (fun _ => False) h
    (fun l _ _ _ => AMF.root ag G ε l) (fun l _ _ _ q' _ => AMF.pos ag G ε l q') hT (UniqM.false T)
  have hlab := Ctx.back_label AMF.bk h fun l _ => AMF.lab l
  exact influence_le_of_clsDom (clsDom_ownerInfo _ hpos hlab q hy).toClsSim

theorem clbodm_AMF : (clbodm K).AMF := by
  unfold RF.AMF
  intros
  exact le_rfl

/-! ### Counterexamples for variants 1, 2 and 4 -/

namespace Examples.AMFfail

/-- one label, actions `none` and `some 0` -/
abbrev Sg : Sig where
  Y := Fin 1
  ys := [0]
  mem_ys := fun y => by fin_cases y; simp
  act := fun _ => .opt (.fin 0)

def ag : Fin 1 → Unit := fun _ => ()
def ε : Fin 2 → Prop := fun o => o = 1
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 1))

/-- an ambiguity node between the outcomes `o₁` (possibility `none`) and `o₂` -/
def amb (o₁ o₂ : Fin 2) : GTree Sg (Fin 2) K :=
  .ambiguity (.opt (.fin 0)) fun j => Option.elim j (.outcome o₁) fun _ => .outcome o₂
/-- the same node with the possibility `none` removed -/
def amb' (o₁ o₂ : Fin 2) : GTree Sg (Fin 2) K :=
  .ambiguity (.fin 0) fun i => (fun j => Option.elim j (.outcome o₁) fun _ => .outcome o₂) (some i)

/-- example 1 (variant 1): action `none` leads to an ambiguity between good and bad, action
`some 0` to a good outcome; the good possibility is removed -/
abbrev T1 : GTree Sg (Fin 2) K := .decision 0 fun a => Option.elim a (amb 0 1) fun _ => .outcome 0
abbrev T1' : GTree Sg (Fin 2) K := .decision 0 fun a => Option.elim a (amb' 0 1) fun _ => .outcome 0

def h1 : (Ctx (K := K)) (SigHom.id Sg) (AMF (K := K)) (T1 (K := K)) (T1' (K := K)) :=
  @Ctx.decision Sg Sg (Fin 2) _ (SigHom.id Sg) AMF 0 _ _ fun (a : Option (Fin 1)) => match a with
    | none => .here (.remove (.fin 0) _)
    | some _ => Ctx.refl AMF _

/-- example 2 (variants 2 and 4): both actions lead to an ambiguity between bad and good; the
bad possibility of action `some 0` is removed -/
abbrev T2 : GTree Sg (Fin 2) K := .decision 0 fun a => Option.elim a (amb 1 0) fun _ => amb 1 0
abbrev T2' : GTree Sg (Fin 2) K := .decision 0 fun a => Option.elim a (amb 1 0) fun _ => amb' 1 0

def h2 : (Ctx (K := K)) (SigHom.id Sg) (AMF (K := K)) (T2 (K := K)) (T2' (K := K)) :=
  @Ctx.decision Sg Sg (Fin 2) _ (SigHom.id Sg) AMF 0 _ _ fun (a : Option (Fin 1)) => match a with
    | none => Ctx.refl AMF _
    | some _ => .here (.remove (.fin 0) _)

theorem wf1 : (T1 (K := K)).WF := rfl
theorem wf1' : (T1' (K := K)).WF := rfl
theorem wf2 : (T2 (K := K)).WF := rfl
theorem wf2' : (T2' (K := K)).WF := rfl

theorem Rf_lbods_T1 : (Rf_lbods (K := ℚ)) ag {()} ε T1 (h1.back AMF.bk .here) = 0 := by decide +kernel
theorem Rf_lbods_T1' : (Rf_lbods (K := ℚ)) ag {()} ε T1' .here = 1 := by decide +kernel
theorem Rf_quwods_T2 : (Rf_quwods (K := ℚ)) ownerInfo ag {()} ε T2 (h2.back AMF.bk .here) = 0 := by decide +kernel
theorem Rf_quwods_T2' : (Rf_quwods (K := ℚ)) ownerInfo ag {()} ε T2' .here = 1 := by decide +kernel
theorem Rf_odquwns_T2 : (Rf_odquwns (K := ℚ)) ownerInfo ag {()} ε T2 (h2.back AMF.bk .here) = 0 := by decide +kernel
theorem Rf_odquwns_T2' : (Rf_odquwns (K := ℚ)) ownerInfo ag {()} ε T2' .here = 1 := by decide +kernel

end Examples.AMFfail

open Examples.AMFfail in
theorem lbods_not_AMF : ¬ (lbods ℚ).AMF := by
  intro hax
  have := hax Sg ag wf1 wf1' h1 ε {()} .here rfl
  have h : Rf_lbods ag {()} ε T1' .here ≤ Rf_lbods ag {()} ε T1 (h1.back AMF.bk .here) := this
  rw [Rf_lbods_T1', Rf_lbods_T1] at h
  norm_num at h

open Examples.AMFfail in
theorem quwods_not_AMF : ¬ (quwods (ownerInfos ℚ)).AMF := by
  intro hax
  have := hax Sg ag wf2 wf2' h2 ε {()} .here rfl
  have h : Rf_quwods ownerInfo ag {()} ε T2' .here ≤ Rf_quwods ownerInfo ag {()} ε T2 (h2.back AMF.bk .here) :=
    this
  rw [Rf_quwods_T2', Rf_quwods_T2] at h
  norm_num at h

open Examples.AMFfail in
theorem odquwns_not_AMF : ¬ (odquwns (ownerInfos ℚ)).AMF := by
  intro hax
  have := hax Sg ag wf2 wf2' h2 ε {()} .here rfl
  have h : Rf_odquwns ownerInfo ag {()} ε T2' .here ≤ Rf_odquwns ownerInfo ag {()} ε T2 (h2.back AMF.bk .here) :=
    this
  rw [Rf_odquwns_T2', Rf_odquwns_T2] at h
  norm_num at h

end Responsibility
