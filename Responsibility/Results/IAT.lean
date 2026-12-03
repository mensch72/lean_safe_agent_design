import Responsibility.Results.Prop2

set_option linter.unusedSectionVars false

/-!
# (IAT): independence of ambiguity timing

* Chance case (`IATchn`): an ambiguity node directly below a chance node is pulled before
  it.  All variants `R⁰`–`R⁴` are invariant (the copies of the chance node are not decision
  nodes, so the values are never compared there).
* Decision case (`IATdec`): an ambiguity node directly below a complete-information decision
  node is pulled before it; the copies of the decision node share its label.  `R²`, `R³`,
  `R⁴` are invariant because their values at a decision node only depend on the union of the
  scenarios of its information class, and the class of a copy consists of all copies.  `R⁰`
  and `R¹` are not invariant (Fig. iat of the paper).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem Corr.map_right' {α β β' : Type} {K : α → β → Prop} {K' : α → β' → Prop} {Z : α → Prop}
    {Z' : β → Prop} {Z₁' : β' → Prop} {l : List α} {l' : List β} (h : Corr K Z Z' l l') (F : β → β')
    (hK : ∀ a b, K a b → K' a (F b)) (hZ' : ∀ b, Z' b → Z₁' (F b)) : Corr K' Z Z₁' l (l'.map F) := by
  induction h with
  | nil => exact .nil
  | keep hab _ ih => exact .keep (hK _ _ hab) ih
  | skip ha _ ih => exact .skip ha ih
  | skip' hb _ ih => exact .skip' (hZ' _ hb) ih

/-! ### The chance case -/

section IATchn
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem IATchn.root {t t' : GTree S O K} (l : IATchn t t') : Dom ag G ε t t' := by
  cases l with
  | pull ι κ p inner other =>
    rintro τ' ⟨k, r'⟩
    let r : (j : Option ι.T) → Res (Option.elim j (.ambiguity κ inner) other) := fun j =>
      match j with
      | none => (k, fun k' => r' k' none)
      | some i => r' k (some i)
    refine ⟨τ', r, fun _ h => absurd rfl h, fun σ => ?_⟩
    simp only [like, Ix.elems, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    rfl

theorem IATchn.root' {t t' : GTree S O K} (l : IATchn t t') : Dom ag G ε t' t := by
  cases l with
  | pull ι κ p inner other =>
    intro τ r
    let r' : (k : κ.T) → (j : Option ι.T) → Res (Option.elim j (inner k) other) := fun k j =>
      match j with
      | none => (r none).2 k
      | some i => r (some i)
    refine ⟨τ, ((r none).1, r'), fun _ h => absurd rfl h, fun σ => ?_⟩
    simp only [like, Ix.elems, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    rfl

theorem IATchn.localSpec (P : S.Y → Prop) :
    LocalSpec (K := K) ag G ε IATchn IATchn.bk (fun _ => False) (fun _ => False) (fun _ => True) P where
  root l _ _ _ := IATchn.root ag G ε l
  root' l _ _ _ := IATchn.root' ag G ε l
  pos l _ _ _ q' hd := by
    cases l with
    | pull ι κ p inner other =>
      cases q' with
      | here => simp [GTree.isDecision] at hd
      | cons s q =>
        cases s with
        | amb k =>
          cases q with
          | here =>
            change (GTree.chance (.opt ι) p fun j => Option.elim j (inner k) other).isDecision = true at hd
            simp [GTree.isDecision] at hd
          | cons s q =>
            cases s with
            | chn j => cases j <;> exact DomM.of_eq _ rfl
  pos' l _ _ _ q' hd := by
    cases l with
    | pull ι κ p inner other =>
      cases q' with
      | here => simp [GTree.isDecision] at hd
      | cons s q =>
        cases s with
        | amb k =>
          cases q with
          | here =>
            change (GTree.chance (.opt ι) p fun j => Option.elim j (inner k) other).isDecision = true at hd
            simp [GTree.isDecision] at hd
          | cons s q =>
            cases s with
            | chn j => cases j <;> exact DomM.of_eq _ rfl
  lab l _ q' y hy := by
    cases l with
    | pull ι κ p inner other =>
      cases q' with
      | here => simp [GTree.label?] at hy
      | cons s q =>
        cases s with
        | amb k =>
          cases q with
          | here =>
            change (GTree.chance (.opt ι) p fun j => Option.elim j (inner k) other).label? = some y at hy
            simp [GTree.label?] at hy
          | cons s q =>
            cases s with
            | chn j => cases j <;> exact hy
  surj l _ q y _ hy := by
    cases l with
    | pull ι κ p inner other =>
      cases q with
      | here => simp [GTree.label?] at hy
      | cons s q =>
        cases s with
        | chn j =>
          cases j with
          | none =>
            cases q with
            | here =>
              change (GTree.ambiguity κ inner).label? = some y at hy
              simp [GTree.label?] at hy
            | cons s q =>
              cases s with
              | amb k => exact ⟨.cons (.amb k) (.cons (.chn none) q), rfl, hy⟩
          | some i => exact ⟨.cons (.amb κ.default) (.cons (.chn (some i)) q), rfl, hy⟩
  corr l _ _ _ _ Kt hrefl q' := by
    cases l with
    | pull ι κ p inner other =>
      cases q' with
      | here => exact .nil
      | cons s q =>
        cases s with
        | amb k =>
          cases q with
          | here => exact .skip' rfl .nil
          | cons s q =>
            cases s with
            | chn j =>
              cases j with
              | none =>
                refine .skip (Or.inl rfl) (.skip (Or.inl rfl) (.skip' rfl (.skip' rfl ?_)))
                refine (Corr.map_refl (K := fun a b =>
                    PrefixCorr ag G (IATchn.bk (.pull ι κ p inner other)) Kt
                      ⟨.cons (.chn none) a.1, a.2⟩ ⟨.cons (.amb k) b.1, b.2⟩)
                  (Z := ZeroPrefix ag G) (Z' := ZeroPrefix' ag G) q.prefixes _ _
                  fun x _ => ⟨rfl, rfl, rfl, hrefl _⟩).map _ _ (fun a b h => h) ?_ ?_
                · exact fun x hx => hx
                · exact fun x hx => hx
              | some i =>
                refine .skip (Or.inl rfl) (.skip' rfl (.skip' rfl ?_))
                refine (Corr.map_refl (K := fun a b =>
                    PrefixCorr ag G (IATchn.bk (.pull ι κ p inner other)) Kt
                      a ⟨.cons (.amb k) b.1, b.2⟩)
                  (Z := ZeroPrefix ag G) (Z' := ZeroPrefix' ag G) q.prefixes _ _
                  fun x _ => ⟨rfl, rfl, rfl, hrefl _⟩).map_right' _ (fun a b h => h) ?_
                exact fun x hx => hx
  step l _ _ _ _ q' s' s y a hs hs' := by
    cases l with
    | pull ι κ p inner other =>
      cases q' with
      | here => exact (Step.actAt_amb_ne s' hs').elim
      | cons s₀ q =>
        cases s₀ with
        | amb k =>
          cases q with
          | here => exact (Step.actAt_chn_ne s' hs').elim
          | cons s₀ q =>
            cases s₀ with
            | chn j => cases j <;> exact step_equiv_of_eq ag G ε hs hs'

theorem IATchn.certain_root {t t' : GTree S O K} (l : IATchn t t') : t.certain ε = t'.certain ε := by
  cases l with
  | pull ι κ p inner other =>
    simp only [GTree.certain]
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    constructor
    · intro h k _
      rw [List.all_eq_true]
      intro j _
      cases j with
      | none =>
        have := h none (Ix.mem_elems _ _)
        simp only [Option.elim, GTree.certain, List.all_eq_true] at this
        exact this k (Ix.mem_elems _ _)
      | some i => exact h (some i) (Ix.mem_elems _ _)
    · intro h j _
      cases j with
      | none =>
        simp only [Option.elim, GTree.certain, List.all_eq_true]
        intro k _
        have := h k (Ix.mem_elems _ _)
        rw [List.all_eq_true] at this
        exact this none (Ix.mem_elems _ _)
      | some i =>
        have := h κ.default (Ix.mem_elems _ _)
        rw [List.all_eq_true] at this
        exact this (some i) (Ix.mem_elems _ _)

theorem IATchn.localSpec_clbodm : LocalSpec_clbodm (K := K) ag G ε IATchn IATchn.bk (fun _ => True) where
  root l _ _ := IATchn.certain_root ε l
  pos l _ _ q' hd := by
    cases l with
    | pull ι κ p inner other =>
      cases q' with
      | here => simp [GTree.isDecision] at hd
      | cons s q =>
        cases s with
        | amb k =>
          cases q with
          | here =>
            change (GTree.chance (.opt ι) p fun j => Option.elim j (inner k) other).isDecision = true at hd
            simp [GTree.isDecision] at hd
          | cons s q =>
            cases s with
            | chn j => cases j <;> rfl
  corr l _ hwf Kt hrefl q' :=
    (IATchn.localSpec ag G ε fun _ => True).corr l trivial hwf (UniqM.false _) (UniqM.false _)
      Kt hrefl q'

end IATchn

theorem clbodm_IATchn : (clbodm K).IATchn := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  exact ⟨fun _ => (Ctx.simSpec_clbodm IATchn.bk h hT (fun _ _ => trivial)
    (IATchn.localSpec_clbodm ag G ε)).Rb_clbodm_eq q', fun _ => rfl⟩

theorem lbods_IATchn : (lbods K).IATchn := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpec_lbods IATchn.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (IATchn.localSpec ag G ε (Occ · T')).toLocalSpec_lbods
  exact ⟨fun _ => hs.Rb_lbods_eq q', fun hd => hs.Rf_lbods_eq q' hd⟩

theorem quwods_IATchn : (quwods (ownerInfos K)).IATchn := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM IATchn.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (IATchn.localSpec ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => hs.Rb_quwods_eq q', fun hd => hs.Rf_quwods_eq q' hd⟩

theorem odquws_IATchn : (odquws (ownerInfos K)).IATchn := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM IATchn.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (IATchn.localSpec ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => hs.Rb_odquws_eq q', fun hd => hs.Rf_odquws_eq q' hd⟩

theorem odquwns_IATchn : (odquwns (ownerInfos K)).IATchn := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM IATchn.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (IATchn.localSpec ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => hs.Rb_odquwns_eq q', fun hd => hs.Rf_odquwns_eq q' hd⟩

/-! ### The decision case -/

section IATdec
variable {ι κ : Ix} (ag : (S.addLabel (Ix.opt ι)).Y → I) (G : Group I) (ε : Event O)
  [DecidablePred ε]

theorem IATdec.root {t t' : GTree (S.addLabel (Ix.opt ι)) O K} (l : IATdec ι κ t t') : Dom ag G ε t t' := by
  cases l with
  | pull inner other =>
    rintro τ' ⟨k, r'⟩
    let r : (a : Option ι.T) → Res (Option.elim a (.ambiguity κ inner) other) := fun a =>
      match a with
      | none => (k, fun k' => r' k' none)
      | some i => r' k (some i)
    refine ⟨τ', r, fun _ h => absurd rfl h, fun σ => ?_⟩
    simp only [like]
    generalize (if ag none ∈ G then σ none else τ' none) = a
    cases a <;> rfl

theorem IATdec.root' {t t' : GTree (S.addLabel (Ix.opt ι)) O K} (l : IATdec ι κ t t') : Dom ag G ε t' t := by
  cases l with
  | pull inner other =>
    intro τ r
    let r' : (k : κ.T) → (a : Option ι.T) → Res (Option.elim a (inner k) other) := fun k a =>
      match a with
      | none => (r none).2 k
      | some i => r (some i)
    refine ⟨τ, ((r none).1, r'), fun _ h => absurd rfl h, fun σ => ?_⟩
    simp only [like]
    generalize (if ag none ∈ G then σ none else τ none) = a
    cases a <;> rfl

/-- a single copy is simulated by the original node -/
theorem IATdec.copy_dom (inner : κ.T → GTree (S.addLabel (Ix.opt ι)) O K)
    (other : ι.T → GTree (S.addLabel (Ix.opt ι)) O K) (k : κ.T) :
    Dom ag G ε (.decision none fun a => Option.elim a (.ambiguity κ inner) other)
      (.decision none fun a => Option.elim a (inner k) other) := by
  refine DomM.decision (UniqM.false _) fun a => ?_
  cases a with
  | none =>
    intro τ' r'
    exact ⟨τ', Res.extendAmb k r', fun _ h => absurd rfl h, fun σ => like_extendAmb ε σ τ' k r'⟩
  | some i => exact DomM.refl _ _

theorem IATdec.localSpecIM (P : (S.addLabel (Ix.opt ι)).Y → Prop) :
    LocalSpecIM (K := K) ag G ε (IATdec ι κ) IATdec.bk (fun _ => False) (fun _ => False) (fun _ => True) P where
  root l _ _ _ := IATdec.root ag G ε l
  root' l _ _ _ := IATdec.root' ag G ε l
  pos l _ _ _ q' _ := by
    cases l with
    | pull inner other =>
      cases q' with
      | here => exact IATdec.root ag G ε (.pull inner other)
      | cons s q =>
        cases s with
        | amb k =>
          cases q with
          | here => exact IATdec.copy_dom ag G ε inner other k
          | cons s q =>
            cases s with
            | dec a => cases a <;> exact DomM.of_eq _ rfl
  cls' l _ _ _ q' y hy τ r := by
    cases l with
    | pull inner other =>
      cases q' with
      | here => simp [GTree.label?] at hy
      | cons s q =>
        cases s with
        | amb k =>
          cases q with
          | here =>
            let r' : (a : (S.addLabel (Ix.opt ι)).Act none) →
                Res (Option.elim a (inner (r none).1) other) := fun a =>
              match a with
              | none => (r none).2 (r none).1
              | some i => r (some i)
            refine ⟨.cons (.amb (r none).1) .here, hy, τ, r', fun _ h => absurd rfl h, fun σ => ?_⟩
            change like ag G ε σ τ (Option.elim
                (if ag none ∈ G then σ none else τ none : (S.addLabel (Ix.opt ι)).Act none)
                (inner (r none).1) other)
                (r' (if ag none ∈ G then σ none else τ none : (S.addLabel (Ix.opt ι)).Act none)) =
              like ag G ε σ τ (Option.elim
                (if ag none ∈ G then σ none else τ none : (S.addLabel (Ix.opt ι)).Act none)
                (.ambiguity κ inner) other)
                (r (if ag none ∈ G then σ none else τ none : (S.addLabel (Ix.opt ι)).Act none))
            generalize (if ag none ∈ G then σ none else τ none : (S.addLabel (Ix.opt ι)).Act none) = a
            cases a <;> rfl
          | cons s q =>
            cases s with
            | dec a =>
              cases a with
              | none => exact ⟨.cons (.amb k) (.cons (.dec none) q), hy, τ, r,
                  fun _ h => absurd rfl h, fun σ => rfl⟩
              | some i => exact ⟨.cons (.amb k) (.cons (.dec (some i)) q), hy, τ, r,
                  fun _ h => absurd rfl h, fun σ => rfl⟩
  lab l _ q' y hy := by
    cases l with
    | pull inner other =>
      cases q' with
      | here => simp [GTree.label?] at hy
      | cons s q =>
        cases s with
        | amb k =>
          cases q with
          | here => exact hy
          | cons s q =>
            cases s with
            | dec a => cases a <;> exact hy
  surj l _ q y _ hy := by
    cases l with
    | pull inner other =>
      cases q with
      | here => exact ⟨.cons (.amb κ.default) .here, rfl, hy⟩
      | cons s q =>
        cases s with
        | dec a =>
          cases a with
          | none =>
            cases q with
            | here =>
              change (GTree.ambiguity κ inner).label? = some y at hy
              simp [GTree.label?] at hy
            | cons s q =>
              cases s with
              | amb k => exact ⟨.cons (.amb k) (.cons (.dec none) q), rfl, hy⟩
          | some i => exact ⟨.cons (.amb κ.default) (.cons (.dec (some i)) q), rfl, hy⟩
  corr l _ _ _ _ q' := by
    cases l with
    | pull inner other =>
      cases q' with
      | here => exact .nil
      | cons s q =>
        cases s with
        | amb k =>
          cases q with
          | here => exact .skip' rfl .nil
          | cons s q =>
            cases s with
            | dec a =>
              refine .skip' rfl (.keep ⟨rfl, rfl, rfl, trivial⟩ ?_)
              cases a with
              | none =>
                refine .skip (Or.inl rfl) ?_
                refine (Corr.map_refl (K := fun a b =>
                    PrefixCorr ag G (IATdec.bk (.pull inner other)) (fun _ _ => True)
                      ⟨.cons (.dec none) a.1, a.2⟩ ⟨.cons (.amb k) b.1, b.2⟩)
                  (Z := ZeroPrefix ag G) (Z' := ZeroPrefix' ag G) q.prefixes _ _ ?_).map _ _
                  (fun a b h => h) (fun x hx => hx) (fun x hx => hx)
                exact fun x _ => ⟨rfl, rfl, rfl, trivial⟩
              | some i =>
                refine (Corr.map_refl (K := fun a b =>
                    PrefixCorr ag G (IATdec.bk (.pull inner other)) (fun _ _ => True)
                      a ⟨.cons (.amb k) b.1, b.2⟩)
                  (Z := ZeroPrefix ag G) (Z' := ZeroPrefix' ag G) q.prefixes _ _ ?_).map_right' _
                  (fun a b h => h) (fun x hx => hx)
                exact fun x _ => ⟨rfl, rfl, rfl, trivial⟩

end IATdec

theorem IATdec.simSpecIM {ι κ : Ix} {ag : (S.addLabel (Ix.opt ι)).Y → I} {G : Group I} {ε : Event O}
    [DecidablePred ε] {T T' : GTree (S.addLabel (.opt ι)) O K} (hT : T.WF)
    (h : Ctx (SigHom.id _) (IATdec ι κ) T T') :
    SimSpecIM (K := K) ag G ε (h.back IATdec.bk) (fun _ => False) (fun _ => False) :=
  Ctx.simSpecIM IATdec.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ _ => trivial) (IATdec.localSpecIM ag G ε fun _ => True)

/-- variants 2–4 satisfy the decision case of (IAT); the complete-information condition is not
even needed -/
theorem quwods_IATdec : (quwods (ownerInfos K)).IATdec := by
  intro I O _ S ι κ ag T T' hT _ h ε _ G _ q'
  have hs := IATdec.simSpecIM (ag := ag) (G := G) (ε := ε) hT h
  exact ⟨fun _ => hs.Rb_quwods_eq q', fun hd => hs.Rf_quwods_eq q' hd⟩

theorem odquws_IATdec : (odquws (ownerInfos K)).IATdec := by
  intro I O _ S ι κ ag T T' hT _ h ε _ G _ q'
  have hs := IATdec.simSpecIM (ag := ag) (G := G) (ε := ε) hT h
  exact ⟨fun _ => hs.Rb_odquws_eq q', fun hd => hs.Rf_odquws_eq q' hd⟩

theorem odquwns_IATdec : (odquwns (ownerInfos K)).IATdec := by
  intro I O _ S ι κ ag T T' hT _ h ε _ G _ q'
  have hs := IATdec.simSpecIM (ag := ag) (G := G) (ε := ε) hT h
  exact ⟨fun _ => hs.Rb_odquwns_eq q', fun hd => hs.Rf_odquwns_eq q' hd⟩

theorem quwods_IAT : (quwods (ownerInfos K)).IAT := ⟨quwods_IATchn, quwods_IATdec⟩
theorem odquws_IAT : (odquws (ownerInfos K)).IAT := ⟨odquws_IATchn, odquws_IATdec⟩
theorem odquwns_IAT : (odquwns (ownerInfos K)).IAT := ⟨odquwns_IATchn, odquwns_IATdec⟩

/-! ### Variants 0 and 1 fail the decision case (Fig. iat of the paper) -/

namespace Examples.IATfail

/-- the empty signature -/
def Sg0 : Sig where
  Y := Fin 0
  ys := []
  mem_ys := fun y => y.elim0
  act := fun y => y.elim0

/-- the signature with one label `none` of shape `.opt (.fin 0)` (actions `none`, `some 0`) -/
abbrev Sg : Sig := Sg0.addLabel (.opt (.fin 0))

def ag : Option (Fin 0) → Unit := fun _ => ()

/-- outcomes `0`, `1` below the ambiguity node, `2` below the other action -/
def inner : (Ix.fin 1).T → GTree Sg (Fin 3) K := fun k => .outcome k.castSucc
def other : (Ix.fin 0).T → GTree Sg (Fin 3) K := fun _ => .outcome 2

/-- decision node first, then the ambiguity node -/
def T : GTree Sg (Fin 3) K := .decision none fun a => Option.elim a (.ambiguity (.fin 1) inner) other
/-- the ambiguity node pulled before the decision node -/
def T' : GTree Sg (Fin 3) K :=
  .ambiguity (.fin 1) fun k => .decision none fun a => Option.elim a (inner k) other

def ε : Fin 3 → Prop := fun o => o = 0

instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 0))

def h : (Ctx (K := K)) (SigHom.id Sg) ((IATdec (K := K)) (.fin 0) (.fin 1)) (T (K := K)) (T' (K := K)) := .here (.pull inner other)

/-- the bad outcome in the first copy -/
def v : (Path (K := K)) (T' (K := K)) := .cons (.amb 0) (.cons (.dec none) .here)

theorem wf : (T (K := K)).WF := rfl
theorem wf' : (T' (K := K)).WF := rfl
theorem count : (T (K := K)).countLabel none = 1 := rfl

theorem Rb_clbodm_T' : (Rb_clbodm (K := ℚ)) ag {()} ε T' (v (K := ℚ)) = 1 := by decide +kernel
theorem Rb_clbodm_T : (Rb_clbodm (K := ℚ)) ag {()} ε T (h.back IATdec.bk v) = 0 := by decide +kernel
theorem Rb_lbods_T' : (Rb_lbods (K := ℚ)) ag {()} ε T' (v (K := ℚ)) = 1 := by decide +kernel
theorem Rb_lbods_T : (Rb_lbods (K := ℚ)) ag {()} ε T (h.back IATdec.bk v) = 0 := by decide +kernel

end Examples.IATfail

theorem clbodm_not_IATdec : ¬ (clbodm ℚ).IATdec := by
  intro hax
  have := (hax Examples.IATfail.Sg0 (.fin 0) (.fin 1) Examples.IATfail.ag Examples.IATfail.wf
    Examples.IATfail.wf' Examples.IATfail.h Examples.IATfail.ε {()} Examples.IATfail.count
    Examples.IATfail.v).1 rfl
  have h1 : Rb_clbodm Examples.IATfail.ag {()} Examples.IATfail.ε Examples.IATfail.T' Examples.IATfail.v =
      Rb_clbodm Examples.IATfail.ag {()} Examples.IATfail.ε Examples.IATfail.T
        (Examples.IATfail.h.back IATdec.bk Examples.IATfail.v) := this
  rw [Examples.IATfail.Rb_clbodm_T', Examples.IATfail.Rb_clbodm_T] at h1
  norm_num at h1

theorem lbods_not_IATdec : ¬ (lbods ℚ).IATdec := by
  intro hax
  have := (hax Examples.IATfail.Sg0 (.fin 0) (.fin 1) Examples.IATfail.ag Examples.IATfail.wf
    Examples.IATfail.wf' Examples.IATfail.h Examples.IATfail.ε {()} Examples.IATfail.count
    Examples.IATfail.v).1 rfl
  have h1 : Rb_lbods Examples.IATfail.ag {()} Examples.IATfail.ε Examples.IATfail.T' Examples.IATfail.v =
      Rb_lbods Examples.IATfail.ag {()} Examples.IATfail.ε Examples.IATfail.T
        (Examples.IATfail.h.back IATdec.bk Examples.IATfail.v) := this
  rw [Examples.IATfail.Rb_lbods_T', Examples.IATfail.Rb_lbods_T] at h1
  norm_num at h1

theorem clbodm_not_IAT : ¬ (clbodm ℚ).IAT := fun h => clbodm_not_IATdec h.2
theorem lbods_not_IAT : ¬ (lbods ℚ).IAT := fun h => lbods_not_IATdec h.2

end Responsibility
