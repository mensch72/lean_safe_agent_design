import Responsibility.Results.Sim
import Responsibility.Axioms.Axioms

set_option linter.unusedSectionVars false

/-!
# Proposition 2: the simple invariance axioms

For each of the local rewrites (Reindex), (IST), (IZP), (ICPs), (INA), (INP), (IOAci) we prove
the local simulation facts (`LocalSpec`) and derive the invariance of `R¹`–`R⁴` from the
generic theorems of `Results/Sim.lean`.  (IZP) needs the side condition that no information
set straddles the removed branch for `R²`–`R⁴` (axiom `IZP'`); for `R¹` it holds as stated.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Helpers -/

theorem Ix.elems_nodup : (a : Ix) → a.elems.Nodup
  | .fin n => List.nodup_finRange _
  | .sum a b => by
      simp only [Ix.elems]
      refine List.Nodup.append ((Ix.elems_nodup a).map Sum.inl_injective)
        ((Ix.elems_nodup b).map Sum.inr_injective) ?_
      intro x hx hy
      simp only [List.mem_map] at hx hy
      obtain ⟨_, _, rfl⟩ := hx
      obtain ⟨_, _, h⟩ := hy
      cases h
  | .opt a => by
      simp only [Ix.elems]
      refine List.nodup_cons.2 ⟨?_, (Ix.elems_nodup a).map (Option.some_injective _)⟩
      simp

/-- the enumeration of a shape, mapped along a bijection, is a permutation of the
enumeration of the other shape -/
theorem Ix.perm_map_equiv {ι ι' : Ix} (e : ι'.T ≃ ι.T) : (ι'.elems.map e).Perm ι.elems := by
  refine List.perm_of_nodup_nodup_toFinset_eq ((Ix.elems_nodup ι').map e.injective)
    (Ix.elems_nodup ι) ?_
  ext x
  simp only [List.mem_toFinset, List.mem_map, Ix.mem_elems, true_and, iff_true]
  exact ⟨e.symm x, e.apply_symm_apply x⟩

theorem Ix.sum_map_equiv {ι ι' : Ix} (e : ι'.T ≃ ι.T) (f : ι.T → K) :
    (ι'.elems.map fun j => f (e j)).sum = (ι.elems.map f).sum := by
  have : (ι'.elems.map fun j => f (e j)) = (ι'.elems.map e).map f := by
    rw [List.map_map]; rfl
  rw [this]
  exact ((Ix.perm_map_equiv e).map f).sum_eq

/-- a decision node with an action set of one element has one step -/
theorem Fin.one_eq_zero' (i : Fin (0 + 1)) : i = 0 := Fin.fin_one_eq_zero i

section helpers
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem like_cast (σ τ : Profile S) {t₁ t₂ : GTree S O K} (h : t₁ = t₂) (r : Res t₁) :
    like ag G ε σ τ t₂ (h ▸ r) = like ag G ε σ τ t₁ r := by
  subst h; rfl

/-- corresponding steps at equal subtrees have equal targets -/
theorem step_equiv_of_eq {M M' : S.Y → Prop} {t : GTree S O K} {s s' : Step t} {y : S.Y}
    {a : S.Act y} (hs : s.actAt = some ⟨y, a⟩) (hs' : s'.actAt = some ⟨y, a⟩) :
    DomM ag G ε M s.target s'.target ∧ DomM ag G ε M' s'.target s.target := by
  cases Step.eq_of_actAt_some hs hs'
  exact ⟨DomM.refl _ _, DomM.refl _ _⟩

variable {ag G}

theorem Corr.map_refl {α β : Type} {K : α → β → Prop} {Z : α → Prop} {Z' : β → Prop}
    {γ : Type} (l : List γ) (f : γ → α) (g : γ → β) (hK : ∀ x ∈ l, K (f x) (g x)) :
    Corr K Z Z' (l.map f) (l.map g) := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    exact .keep (hK x List.mem_cons_self) (ih fun x' hx' => hK x' (List.mem_cons_of_mem _ hx'))

theorem Corr.map_left {α β : Type} {K : α → β → Prop} {Z : α → Prop} {Z' : β → Prop}
    (l : List β) (f : β → α) (hK : ∀ x ∈ l, K (f x) x) : Corr K Z Z' (l.map f) l := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    exact .keep (hK x List.mem_cons_self) (ih fun x' hx' => hK x' (List.mem_cons_of_mem _ hx'))

theorem Corr.map_left' {α α' β : Type} {K : α → β → Prop} {K' : α' → β → Prop} {Z : α → Prop}
    {Z₁ : α' → Prop} {Z' : β → Prop} {l : List α} {l' : List β} (h : Corr K Z Z' l l') (F : α → α')
    (hK : ∀ a b, K a b → K' (F a) b) (hZ : ∀ a, Z a → Z₁ (F a)) : Corr K' Z₁ Z' (l.map F) l' := by
  induction h with
  | nil => exact .nil
  | keep hab _ ih => exact .keep (hK _ _ hab) ih
  | skip ha _ ih => exact .skip (hZ _ ha) ih
  | skip' hb _ ih => exact .skip' hb ih

/-- the resolution of an ambiguity node choosing `i` and resolving the branch by `r` -/
def Res.extendAmb {ι : Ix} {child : ι.T → GTree S O K} (i : ι.T) (r : Res (child i)) :
    Res (.ambiguity ι child) :=
  (i, fun j => if h : j = i then h ▸ r else Res.default (child j))

theorem like_extendAmb (σ τ : Profile S) {ι : Ix} {child : ι.T → GTree S O K} (i : ι.T)
    (r : Res (child i)) :
    like ag G ε σ τ (.ambiguity ι child) (Res.extendAmb i r) = like ag G ε σ τ (child i) r := by
  simp [Res.extendAmb, like]

/-- transport of a resolution along an equality of trees -/
def Res.castT {t₁ t₂ : GTree S O K} (h : t₁ = t₂) (r : Res t₁) : Res t₂ := h ▸ r

theorem like_castT (σ τ : Profile S) {t₁ t₂ : GTree S O K} (h : t₁ = t₂) (r : Res t₁) :
    like ag G ε σ τ t₂ (Res.castT h r) = like ag G ε σ τ t₁ r := by
  subst h; rfl

theorem Path.cons_amb_cast {ι : Ix} {child : ι.T → GTree S O K} {i i' : ι.T} (h : i' = i)
    (hc : child i = child i') (q : Path (child i)) :
    (Path.cons (t := .ambiguity ι child) (.amb i') (Path.cast hc q)) = .cons (.amb i) q := by
  subst h; rfl

theorem Path.cons_chn_cast {ι : Ix} {p : ι.T → K} {child : ι.T → GTree S O K} {i i' : ι.T}
    (h : i' = i) (hc : child i = child i') (q : Path (child i)) :
    (Path.cons (t := .chance ι p child) (.chn i') (Path.cast hc q)) = .cons (.chn i) q := by
  subst h; rfl

theorem Step.actAt_amb_ne {ι : Ix} {child : ι.T → GTree S O K} (s : Step (.ambiguity ι child))
    {y : S.Y} {a : S.Act y} (h : s.actAt = some ⟨y, a⟩) : False := by
  cases s; simp [Step.actAt] at h

theorem Step.actAt_chn_ne {ι : Ix} {p : ι.T → K} {child : ι.T → GTree S O K}
    (s : Step (.chance ι p child)) {y : S.Y} {a : S.Act y} (h : s.actAt = some ⟨y, a⟩) : False := by
  cases s; simp [Step.actAt] at h

end helpers

/-! ### (IST) -/

section IST
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem IST.subtree_bk {t t' : GTree S O K} (l : IST t t') (q : Path t') :
    (IST.bk l q).subtree = q.subtree := by
  cases l <;> rfl

/-- the probability at a sure-thing chance node is one -/
theorem IST.prob_eq_one (p : Fin 1 → K) {u : GTree S O K}
    (hwf : (GTree.chance (.fin 0) p fun _ => u).WF) : p 0 = 1 := by
  have h := hwf.chance.2.1
  simpa [Ix.elems, List.finRange_succ] using h

theorem IST.root {t t' : GTree S O K} (l : IST t t') (hwf : t.WF) : Dom ag G ε t t' := by
  cases l with
  | amb u =>
    intro τ' r'
    exact ⟨τ', (0, fun _ => r'), fun _ h => absurd rfl h, fun _ => rfl⟩
  | chn p u =>
    intro τ' r'
    refine ⟨τ', fun _ => r', fun _ h => absurd rfl h, fun σ => ?_⟩
    simp [like, Ix.elems, List.finRange_succ, IST.prob_eq_one p hwf]
  | dec y hy child =>
    intro τ' r'
    refine ⟨τ', Res.extendDec (S.act y).default r', fun _ h => absurd rfl h, fun σ => ?_⟩
    simp only [like]
    rw [hy (if ag y ∈ G then σ y else τ' y) (S.act y).default, Res.extendDec_self]

theorem IST.root' {t t' : GTree S O K} (l : IST t t') (hwf : t.WF) : Dom ag G ε t' t := by
  cases l with
  | amb u =>
    rintro τ ⟨i, r⟩
    exact ⟨τ, r i, fun _ h => absurd rfl h, fun _ => rfl⟩
  | chn p u =>
    intro τ r
    refine ⟨τ, r 0, fun _ h => absurd rfl h, fun σ => ?_⟩
    simp [like, Ix.elems, List.finRange_succ, IST.prob_eq_one p hwf]
  | dec y hy child =>
    intro τ r
    refine ⟨τ, r (S.act y).default, fun _ h => absurd rfl h, fun σ => ?_⟩
    simp only [like]
    rw [hy (if ag y ∈ G then σ y else τ y) (S.act y).default]

theorem IST.localSpec (P : S.Y → Prop) :
    LocalSpec (K := K) ag G ε IST IST.bk (fun _ => False) (fun _ => False)
      (fun l => ∀ y ∈ l.label?, ¬ P y) P where
  root l _ hwf _ := IST.root ag G ε l hwf
  root' l _ hwf _ := IST.root' ag G ε l hwf
  pos l _ _ _ q' _ := DomM.of_eq _ (IST.subtree_bk l q')
  pos' l _ _ _ q' _ := DomM.of_eq _ (IST.subtree_bk l q').symm
  lab l _ q' y hy := by rw [IST.subtree_bk]; exact hy
  surj l hgood q y hP hy := by
    cases l with
    | amb u =>
      cases q with
      | here => simp [GTree.label?] at hy
      | cons s q =>
        cases s with
        | amb i =>
          obtain rfl := Fin.one_eq_zero' i
          exact ⟨q, rfl, hy⟩
    | chn p u =>
      cases q with
      | here => simp [GTree.label?] at hy
      | cons s q =>
        cases s with
        | chn i =>
          obtain rfl := Fin.one_eq_zero' i
          exact ⟨q, rfl, hy⟩
    | dec y₀ hy₀ child =>
      cases q with
      | here =>
        exfalso
        simp only [Path.subtree_here, GTree.label?, Option.some.injEq] at hy
        subst hy
        exact hgood _ rfl hP
      | cons s q =>
        cases s with
        | dec a =>
          obtain rfl := hy₀ a (S.act y₀).default
          exact ⟨q, rfl, hy⟩
  corr l _ _ _ _ Kt hrefl q' := by
    cases l with
    | amb u =>
      refine .skip (Or.inl rfl) ?_
      exact Corr.map_left q'.prefixes _ fun x _ => ⟨rfl, rfl, rfl, hrefl _⟩
    | chn p u =>
      refine .skip (Or.inl rfl) ?_
      exact Corr.map_left q'.prefixes _ fun x _ => ⟨rfl, rfl, rfl, hrefl _⟩
    | dec y hy child =>
      refine .skip (Or.inr ⟨y, (S.act y).default, rfl, fun b => hy b _⟩) ?_
      exact Corr.map_left q'.prefixes _ fun x _ => ⟨rfl, rfl, rfl, hrefl _⟩
  step l _ _ _ _ q' s' s y a hs hs' := by
    cases l with
    | amb u => exact step_equiv_of_eq ag G ε hs hs'
    | chn p u => exact step_equiv_of_eq ag G ε hs hs'
    | dec y₀ hy₀ child => exact step_equiv_of_eq ag G ε hs hs'

end IST

/-- the derivation-level specification for (IST) -/
theorem IST.simSpec_lbods {ag : OwnerMap S I} {G : Group I} {ε : Event O} [DecidablePred ε]
    {T T' : GTree S O K} (hT : T.WF) (h : Ctx (SigHom.id S) IST T T')
    (hcond : ∀ l ∈ h.locals, ∀ y ∈ l.2.2.label?, T'.countLabel y = 0) :
    SimSpec_lbods ag G ε (h.back IST.bk) (fun _ => False) (fun _ => False) :=
  Ctx.simSpec_lbods IST.bk h hT (UniqM.false T) (UniqM.false T')
    (fun x hx y hy hocc => (occ_iff_countLabel_ne_zero y T').1 hocc (hcond x hx y hy))
    (IST.localSpec ag G ε (Occ · T')).toLocalSpec_lbods

theorem IST.simSpecIM {ag : OwnerMap S I} {G : Group I} {ε : Event O} [DecidablePred ε]
    {T T' : GTree S O K} (hT : T.WF) (h : Ctx (SigHom.id S) IST T T')
    (hcond : ∀ l ∈ h.locals, ∀ y ∈ l.2.2.label?, T'.countLabel y = 0) :
    SimSpecIM ag G ε (h.back IST.bk) (fun _ => False) (fun _ => False) :=
  Ctx.simSpecIM IST.bk h hT (UniqM.false T) (UniqM.false T')
    (fun x hx y hy hocc => (occ_iff_countLabel_ne_zero y T').1 hocc (hcond x hx y hy))
    (fun _ h => h) (IST.localSpec ag G ε (Occ · T')).toLocalSpecIM

theorem lbods_IST : (lbods K).IST := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q'
  have hs := IST.simSpec_lbods (ag := ag) (G := G) (ε := ε) hT h hcond
  exact ⟨fun _ => hs.Rb_lbods_eq q', fun hd => hs.Rf_lbods_eq q' hd⟩

theorem quwods_IST : (quwods (ownerInfos K)).IST := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q'
  have hs := IST.simSpecIM (ag := ag) (G := G) (ε := ε) hT h hcond
  exact ⟨fun _ => hs.Rb_quwods_eq q', fun hd => hs.Rf_quwods_eq q' hd⟩

theorem odquws_IST : (odquws (ownerInfos K)).IST := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q'
  have hs := IST.simSpecIM (ag := ag) (G := G) (ε := ε) hT h hcond
  exact ⟨fun _ => hs.Rb_odquws_eq q', fun hd => hs.Rf_odquws_eq q' hd⟩

theorem odquwns_IST : (odquwns (ownerInfos K)).IST := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q'
  have hs := IST.simSpecIM (ag := ag) (G := G) (ε := ε) hT h hcond
  exact ⟨fun _ => hs.Rb_odquwns_eq q', fun hd => hs.Rf_odquwns_eq q' hd⟩


/-! ### (Reindex) -/

section Reindex
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem Reindex.root {t t' : GTree S O K} (l : Reindex t t') : Dom ag G ε t t' := by
  cases l with
  | amb ι ι' e child =>
    rintro τ' ⟨j, r'⟩
    refine ⟨τ', (e j, Function.update (fun i => Res.default (child i)) (e j) (r' j)),
      fun _ h => absurd rfl h, fun σ => ?_⟩
    simp only [like, Function.update_self]
  | chn ι ι' e p child =>
    intro τ' r'
    refine ⟨τ', fun i => Res.castT (congrArg child (e.apply_symm_apply i)) (r' (e.symm i)),
      fun _ h => absurd rfl h, fun σ => ?_⟩
    simp only [like]
    rw [← Ix.sum_map_equiv e.symm]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [like_castT]
    congr 1
    rw [Equiv.apply_symm_apply]

theorem Reindex.root' {t t' : GTree S O K} (l : Reindex t t') : Dom ag G ε t' t := by
  cases l with
  | amb ι ι' e child =>
    rintro τ ⟨i, r⟩
    refine ⟨τ, (e.symm i, fun j => r (e j)), fun _ h => absurd rfl h, fun σ => ?_⟩
    show like ag G ε σ τ (child (e (e.symm i))) (r (e (e.symm i))) = like ag G ε σ τ (child i) (r i)
    rw [Equiv.apply_symm_apply]
  | chn ι ι' e p child =>
    intro τ r
    refine ⟨τ, fun j => r (e j), fun _ h => absurd rfl h, fun σ => ?_⟩
    simp only [like]
    exact Ix.sum_map_equiv e fun i => p i * like ag G ε σ τ (child i) (r i)

theorem Reindex.localSpec (P : S.Y → Prop) :
    LocalSpec (K := K) ag G ε Reindex Reindex.bk (fun _ => False) (fun _ => False) (fun _ => True) P where
  root l _ _ _ := Reindex.root ag G ε l
  root' l _ _ _ := Reindex.root' ag G ε l
  pos l _ _ _ q' _ := by
    cases l with
    | amb ι ι' e child =>
      cases q' with
      | here => exact Reindex.root ag G ε (.amb ι ι' e child)
      | cons s q => cases s; exact DomM.of_eq _ rfl
    | chn ι ι' e p child =>
      cases q' with
      | here => exact Reindex.root ag G ε (.chn ι ι' e p child)
      | cons s q => cases s; exact DomM.of_eq _ rfl
  pos' l _ _ _ q' _ := by
    cases l with
    | amb ι ι' e child =>
      cases q' with
      | here => exact Reindex.root' ag G ε (.amb ι ι' e child)
      | cons s q => cases s; exact DomM.of_eq _ rfl
    | chn ι ι' e p child =>
      cases q' with
      | here => exact Reindex.root' ag G ε (.chn ι ι' e p child)
      | cons s q => cases s; exact DomM.of_eq _ rfl
  lab l _ q' y hy := by
    cases l with
    | amb ι ι' e child =>
      cases q' with
      | here => simp [GTree.label?] at hy
      | cons s q => cases s; exact hy
    | chn ι ι' e p child =>
      cases q' with
      | here => simp [GTree.label?] at hy
      | cons s q => cases s; exact hy
  surj l _ q y _ hy := by
    cases l with
    | amb ι ι' e child =>
      cases q with
      | here => simp [GTree.label?] at hy
      | cons s q =>
        cases s with
        | amb i =>
          have hc : child i = child (e (e.symm i)) := congrArg child (e.apply_symm_apply i).symm
          refine ⟨.cons (.amb (e.symm i)) (Path.cast hc q),
            Path.cons_amb_cast (e.apply_symm_apply i) hc q, ?_⟩
          show (Path.cast hc q).subtree.label? = some y
          rw [Path.subtree_cast hc q]; exact hy
    | chn ι ι' e p child =>
      cases q with
      | here => simp [GTree.label?] at hy
      | cons s q =>
        cases s with
        | chn i =>
          have hc : child i = child (e (e.symm i)) := congrArg child (e.apply_symm_apply i).symm
          refine ⟨.cons (.chn (e.symm i)) (Path.cast hc q),
            Path.cons_chn_cast (e.apply_symm_apply i) hc q, ?_⟩
          show (Path.cast hc q).subtree.label? = some y
          rw [Path.subtree_cast hc q]; exact hy
  corr l _ _ _ _ Kt hrefl q' := by
    cases l with
    | amb ι ι' e child =>
      cases q' with
      | here => exact .nil
      | cons s q =>
        cases s
        refine .skip (Or.inl rfl) (.skip' rfl ?_)
        exact Corr.map_refl q.prefixes _ _ fun x _ => ⟨rfl, rfl, rfl, hrefl _⟩
    | chn ι ι' e p child =>
      cases q' with
      | here => exact .nil
      | cons s q =>
        cases s
        refine .skip (Or.inl rfl) (.skip' rfl ?_)
        exact Corr.map_refl q.prefixes _ _ fun x _ => ⟨rfl, rfl, rfl, hrefl _⟩
  step l _ _ _ _ q' s' s y a hs hs' := by
    cases l with
    | amb ι ι' e child =>
      cases q' with
      | here => exact (Step.actAt_amb_ne s' hs').elim
      | cons s₀ q => cases s₀; exact step_equiv_of_eq ag G ε hs hs'
    | chn ι ι' e p child =>
      cases q' with
      | here => exact (Step.actAt_chn_ne s' hs').elim
      | cons s₀ q => cases s₀; exact step_equiv_of_eq ag G ε hs hs'

end Reindex

theorem lbods_Reindex : (lbods K).Reindex := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpec_lbods Reindex.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (Reindex.localSpec ag G ε (Occ · T')).toLocalSpec_lbods
  exact ⟨fun _ => hs.Rb_lbods_eq q', fun hd => hs.Rf_lbods_eq q' hd⟩

theorem quwods_Reindex : (quwods (ownerInfos K)).Reindex := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM Reindex.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (Reindex.localSpec ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => hs.Rb_quwods_eq q', fun hd => hs.Rf_quwods_eq q' hd⟩

theorem odquws_Reindex : (odquws (ownerInfos K)).Reindex := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM Reindex.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (Reindex.localSpec ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => hs.Rb_odquws_eq q', fun hd => hs.Rf_odquws_eq q' hd⟩

theorem odquwns_Reindex : (odquwns (ownerInfos K)).Reindex := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM Reindex.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (Reindex.localSpec ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => hs.Rb_odquwns_eq q', fun hd => hs.Rf_odquwns_eq q' hd⟩

/-! ### (IZP) -/

section IZP
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem IZP.root {t t' : GTree S O K} (l : IZP t t') : Dom ag G ε t t' := by
  cases l with
  | zero ι p child h =>
    intro τ' r'
    refine ⟨τ', fun j => match j with | none => Res.default (child none) | some i => r' i,
      fun _ h => absurd rfl h, fun σ => ?_⟩
    simp only [like, Ix.elems, List.map_cons, List.sum_cons, List.map_map, h, zero_mul, zero_add]
    rfl

theorem IZP.root' {t t' : GTree S O K} (l : IZP t t') : Dom ag G ε t' t := by
  cases l with
  | zero ι p child h =>
    intro τ r
    refine ⟨τ, fun i => r (some i), fun _ h => absurd rfl h, fun σ => ?_⟩
    simp only [like, Ix.elems, List.map_cons, List.sum_cons, List.map_map, h, zero_mul, zero_add]
    rfl

theorem IZP.pos {t t' : GTree S O K} (l : IZP t t') (q' : Path t') :
    Dom ag G ε (IZP.bk l q').subtree q'.subtree := by
  cases l with
  | zero ι p child h =>
    cases q' with
    | here => exact IZP.root ag G ε (.zero ι p child h)
    | cons s q => cases s; exact DomM.of_eq _ rfl

theorem IZP.pos' {t t' : GTree S O K} (l : IZP t t') (q' : Path t') :
    Dom ag G ε q'.subtree (IZP.bk l q').subtree := by
  cases l with
  | zero ι p child h =>
    cases q' with
    | here => exact IZP.root' ag G ε (.zero ι p child h)
    | cons s q => cases s; exact DomM.of_eq _ rfl

theorem IZP.lab {t t' : GTree S O K} (l : IZP t t') (q' : Path t') (y : S.Y)
    (hy : q'.subtree.label? = some y) : (IZP.bk l q').subtree.label? = some y := by
  cases l; cases q' with
  | here => simp [GTree.label?] at hy
  | cons s q => cases s; exact hy

theorem IZP.corr {t t' : GTree S O K} (l : IZP t t') (Kt : GTree S O K → GTree S O K → Prop)
    (hrefl : ∀ t, Kt t t) (q' : Path t') :
    Corr (PrefixCorr ag G (IZP.bk l) Kt)
      (ZeroPrefix ag G) (ZeroPrefix' ag G) (IZP.bk l q').prefixes q'.prefixes := by
  cases l; cases q' with
  | here => exact .nil
  | cons s q =>
    cases s
    refine .skip (Or.inl rfl) (.skip' rfl ?_)
    exact Corr.map_refl q.prefixes _ _ fun x _ => ⟨rfl, rfl, rfl, hrefl _⟩

theorem IZP.step {t t' : GTree S O K} (l : IZP t t') (q' : Path t') (s' : Step q'.subtree)
    (s : Step (IZP.bk l q').subtree) (y : S.Y) (a : S.Act y) (hs : s.actAt = some ⟨y, a⟩)
    (hs' : s'.actAt = some ⟨y, a⟩) :
    Dom ag G ε s.target s'.target ∧ Dom ag G ε s'.target s.target := by
  cases l; cases q' with
  | here => exact (Step.actAt_chn_ne s' hs').elim
  | cons s₀ q => cases s₀; exact step_equiv_of_eq ag G ε hs hs'

theorem IZP.localSpec_lbods :
    LocalSpec_lbods (K := K) ag G ε IZP IZP.bk (fun _ => False) (fun _ => False) (fun _ => True) where
  root l _ _ _ := IZP.root ag G ε l
  root' l _ _ _ := IZP.root' ag G ε l
  pos l _ _ _ q' _ := IZP.pos ag G ε l q'
  pos' l _ _ _ q' _ := IZP.pos' ag G ε l q'
  lab l _ := IZP.lab l
  corr l _ _ _ _ Kt hrefl := IZP.corr ag G l Kt hrefl
  step l _ _ _ _ := IZP.step ag G ε l

theorem IZP.localSpec (P : S.Y → Prop) :
    LocalSpec (K := K) ag G ε IZP IZP.bk (fun _ => False) (fun _ => False)
      (fun l => ∀ y, l.removed.countLabel y ≠ 0 → ¬ P y) P where
  root l _ _ _ := IZP.root ag G ε l
  root' l _ _ _ := IZP.root' ag G ε l
  pos l _ _ _ q' _ := IZP.pos ag G ε l q'
  pos' l _ _ _ q' _ := IZP.pos' ag G ε l q'
  lab l _ := IZP.lab l
  corr l _ _ _ _ Kt hrefl := IZP.corr ag G l Kt hrefl
  step l _ _ _ _ := IZP.step ag G ε l
  surj l hgood q y hP hy := by
    cases l with
    | zero ι p child h =>
      cases q with
      | here => simp [GTree.label?] at hy
      | cons s q =>
        cases s with
        | chn j =>
          cases j with
          | none =>
            exact absurd hP (hgood y ((occ_iff_countLabel_ne_zero y _).1 ⟨q, hy⟩))
          | some i => exact ⟨.cons (.chn i) q, rfl, hy⟩

end IZP

/-- variant 1 satisfies (IZP) as stated in the paper -/
theorem lbods_IZP : (lbods K).IZP := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpec_lbods IZP.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (IZP.localSpec_lbods ag G ε)
  exact ⟨fun _ => hs.Rb_lbods_eq q', fun hd => hs.Rf_lbods_eq q' hd⟩

theorem IZP'.simSpecIM {ag : OwnerMap S I} {G : Group I} {ε : Event O} [DecidablePred ε]
    {T T' : GTree S O K} (hT : T.WF) (h : Ctx (SigHom.id S) IZP T T')
    (hcond : ∀ l ∈ h.locals, ∀ y, l.2.2.removed.countLabel y ≠ 0 → T'.countLabel y = 0) :
    SimSpecIM ag G ε (h.back IZP.bk) (fun _ => False) (fun _ => False) :=
  Ctx.simSpecIM IZP.bk h hT (UniqM.false T) (UniqM.false T')
    (fun x hx y hy hocc => (occ_iff_countLabel_ne_zero y T').1 hocc (hcond x hx y hy))
    (fun _ h => h) (IZP.localSpec ag G ε (Occ · T')).toLocalSpecIM

theorem quwods_IZP' : (quwods (ownerInfos K)).IZP' := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q'
  have hs := IZP'.simSpecIM (ag := ag) (G := G) (ε := ε) hT h hcond
  exact ⟨fun _ => hs.Rb_quwods_eq q', fun hd => hs.Rf_quwods_eq q' hd⟩

theorem odquws_IZP' : (odquws (ownerInfos K)).IZP' := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q'
  have hs := IZP'.simSpecIM (ag := ag) (G := G) (ε := ε) hT h hcond
  exact ⟨fun _ => hs.Rb_odquws_eq q', fun hd => hs.Rf_odquws_eq q' hd⟩

theorem odquwns_IZP' : (odquwns (ownerInfos K)).IZP' := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q'
  have hs := IZP'.simSpecIM (ag := ag) (G := G) (ε := ε) hT h hcond
  exact ⟨fun _ => hs.Rb_odquwns_eq q', fun hd => hs.Rf_odquwns_eq q' hd⟩

/-! ### (ICPs) -/

section ICP
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem ICP.root {t t' : GTree S O K} (l : ICP t t') : Dom ag G ε t t' := by
  cases l with
  | clone ι child i₀ =>
    rintro τ' ⟨j, r'⟩
    cases j with
    | none =>
      exact ⟨τ', Res.extendAmb i₀ (r' none), fun _ h => absurd rfl h, fun σ =>
        (like_extendAmb ε σ τ' i₀ (r' none)).trans rfl⟩
    | some j =>
      exact ⟨τ', Res.extendAmb j (r' (some j)), fun _ h => absurd rfl h, fun σ =>
        (like_extendAmb ε σ τ' j (r' (some j))).trans rfl⟩

theorem ICP.root' {t t' : GTree S O K} (l : ICP t t') : Dom ag G ε t' t := by
  cases l with
  | clone ι child i₀ =>
    rintro τ ⟨i, r⟩
    refine ⟨τ, (some i, fun j => match j with | none => Res.default (child i₀) | some j => r j),
      fun _ h => absurd rfl h, fun σ => rfl⟩

theorem ICP.localSpec (P : S.Y → Prop) :
    LocalSpec (K := K) ag G ε ICP ICP.bk (fun _ => False) (fun _ => False) (fun _ => True) P where
  root l _ _ _ := ICP.root ag G ε l
  root' l _ _ _ := ICP.root' ag G ε l
  pos l _ _ _ q' _ := by
    cases l with
    | clone ι child i₀ =>
      cases q' with
      | here => exact ICP.root ag G ε (.clone ι child i₀)
      | cons s q =>
        cases s with
        | amb j => cases j <;> exact DomM.of_eq _ rfl
  pos' l _ _ _ q' _ := by
    cases l with
    | clone ι child i₀ =>
      cases q' with
      | here => exact ICP.root' ag G ε (.clone ι child i₀)
      | cons s q =>
        cases s with
        | amb j => cases j <;> exact DomM.of_eq _ rfl
  lab l _ q' y hy := by
    cases l; cases q' with
    | here => simp [GTree.label?] at hy
    | cons s q =>
      cases s with
      | amb j => cases j <;> exact hy
  surj l _ q y _ hy := by
    cases l; cases q with
    | here => simp [GTree.label?] at hy
    | cons s q =>
      cases s with
      | amb j => exact ⟨.cons (.amb (some j)) q, rfl, hy⟩
  corr l _ _ _ _ Kt hrefl q' := by
    cases l; cases q' with
    | here => exact .nil
    | cons s q =>
      cases s with
      | amb j =>
        cases j
        · refine .skip (Or.inl rfl) (.skip' rfl ?_)
          exact Corr.map_refl q.prefixes _ _ fun x _ => ⟨rfl, rfl, rfl, hrefl _⟩
        · refine .skip (Or.inl rfl) (.skip' rfl ?_)
          exact Corr.map_refl q.prefixes _ _ fun x _ => ⟨rfl, rfl, rfl, hrefl _⟩
  step l _ _ _ _ q' s' s y a hs hs' := by
    cases l; cases q' with
    | here => exact (Step.actAt_amb_ne s' hs').elim
    | cons s₀ q =>
      cases s₀ with
      | amb j => cases j <;> exact step_equiv_of_eq ag G ε hs hs'

end ICP

theorem lbods_ICPs : (lbods K).ICPs := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpec_lbods ICP.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (ICP.localSpec ag G ε (Occ · T')).toLocalSpec_lbods
  exact ⟨fun _ => hs.Rb_lbods_eq q', fun hd => hs.Rf_lbods_eq q' hd⟩

theorem quwods_ICPs : (quwods (ownerInfos K)).ICPs := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM ICP.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (ICP.localSpec ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => hs.Rb_quwods_eq q', fun hd => hs.Rf_quwods_eq q' hd⟩

theorem odquws_ICPs : (odquws (ownerInfos K)).ICPs := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM ICP.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (ICP.localSpec ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => hs.Rb_odquws_eq q', fun hd => hs.Rf_odquws_eq q' hd⟩

theorem odquwns_ICPs : (odquwns (ownerInfos K)).ICPs := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM ICP.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (ICP.localSpec ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => hs.Rb_odquwns_eq q', fun hd => hs.Rf_odquwns_eq q' hd⟩

/-! ### (INA) -/

section INA
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem INA.root {t t' : GTree S O K} (l : INA t t') : Dom ag G ε t t' := by
  cases l with
  | flat ι κ inner other =>
    rintro τ' ⟨j, r'⟩
    let k₀ : κ.T := match j with | .inl k => k | .inr _ => κ.default
    let r₀ : (j : Option ι.T) → Res (Option.elim j (.ambiguity κ inner) other) := fun j =>
      match j with
      | none => (k₀, fun k => r' (.inl k))
      | some i => r' (.inr i)
    cases j with
    | inl k => exact ⟨τ', (none, r₀), fun _ h => absurd rfl h, fun σ => rfl⟩
    | inr i => exact ⟨τ', (some i, r₀), fun _ h => absurd rfl h, fun σ => rfl⟩

theorem INA.root' {t t' : GTree S O K} (l : INA t t') : Dom ag G ε t' t := by
  cases l with
  | flat ι κ inner other =>
    rintro τ ⟨j, r⟩
    let r' : (j : κ.T ⊕ ι.T) → Res (Sum.elim inner other j) := fun j =>
      match j with
      | .inl k => (r none).2 k
      | .inr i => r (some i)
    cases j with
    | none => exact ⟨τ, (.inl (r none).1, r'), fun _ h => absurd rfl h, fun σ => rfl⟩
    | some i => exact ⟨τ, (.inr i, r'), fun _ h => absurd rfl h, fun σ => rfl⟩

theorem INA.localSpec (P : S.Y → Prop) :
    LocalSpec (K := K) ag G ε INA INA.bk (fun _ => False) (fun _ => False) (fun _ => True) P where
  root l _ _ _ := INA.root ag G ε l
  root' l _ _ _ := INA.root' ag G ε l
  pos l _ _ _ q' _ := by
    cases l with
    | flat ι κ inner other =>
      cases q' with
      | here => exact INA.root ag G ε (.flat ι κ inner other)
      | cons s q =>
        cases s with
        | amb j => cases j <;> exact DomM.of_eq _ rfl
  pos' l _ _ _ q' _ := by
    cases l with
    | flat ι κ inner other =>
      cases q' with
      | here => exact INA.root' ag G ε (.flat ι κ inner other)
      | cons s q =>
        cases s with
        | amb j => cases j <;> exact DomM.of_eq _ rfl
  lab l _ q' y hy := by
    cases l; cases q' with
    | here => simp [GTree.label?] at hy
    | cons s q =>
      cases s with
      | amb j => cases j <;> exact hy
  surj l _ q y _ hy := by
    cases l with
    | flat ι κ inner other =>
      cases q with
      | here => simp [GTree.label?] at hy
      | cons s q =>
        cases s with
        | amb j =>
          cases j with
          | none =>
            cases q with
            | here =>
              change (GTree.ambiguity κ inner).label? = some y at hy
              simp [GTree.label?] at hy
            | cons s q =>
              cases s with
              | amb k => exact ⟨.cons (.amb (.inl k)) q, rfl, hy⟩
          | some i => exact ⟨.cons (.amb (.inr i)) q, rfl, hy⟩
  corr l _ _ _ _ Kt hrefl q' := by
    cases l with
    | flat ι κ inner other =>
      cases q' with
      | here => exact .nil
      | cons s q =>
       cases s with
       | amb j =>
        cases j with
        | inl k =>
          refine .skip (Or.inl rfl) (.skip (Or.inl rfl) (.skip' rfl ?_))
          refine (Corr.map_refl (K := fun a b => PrefixCorr ag G (INA.bk (.flat ι κ inner other))
              Kt ⟨.cons (.amb none) a.1, a.2⟩ b)
            (Z := ZeroPrefix ag G) q.prefixes _ _ fun x _ =>
            ⟨rfl, rfl, rfl, hrefl _⟩).map_left' _ (fun a b h => h) ?_
          exact fun x hx => hx
        | inr i =>
          refine .skip (Or.inl rfl) (.skip' rfl ?_)
          exact Corr.map_refl q.prefixes _ _ fun x _ => ⟨rfl, rfl, rfl, hrefl _⟩
  step l _ _ _ _ q' s' s y a hs hs' := by
    cases l; cases q' with
    | here => exact (Step.actAt_amb_ne s' hs').elim
    | cons s₀ q =>
      cases s₀ with
      | amb j => cases j <;> exact step_equiv_of_eq ag G ε hs hs'

end INA

theorem lbods_INA : (lbods K).INA := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpec_lbods INA.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (INA.localSpec ag G ε (Occ · T')).toLocalSpec_lbods
  exact ⟨fun _ => hs.Rb_lbods_eq q', fun hd => hs.Rf_lbods_eq q' hd⟩

theorem quwods_INA : (quwods (ownerInfos K)).INA := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM INA.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (INA.localSpec ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => hs.Rb_quwods_eq q', fun hd => hs.Rf_quwods_eq q' hd⟩

theorem odquws_INA : (odquws (ownerInfos K)).INA := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM INA.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (INA.localSpec ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => hs.Rb_odquws_eq q', fun hd => hs.Rf_odquws_eq q' hd⟩

theorem odquwns_INA : (odquwns (ownerInfos K)).INA := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM INA.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (INA.localSpec ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => hs.Rb_odquwns_eq q', fun hd => hs.Rf_odquwns_eq q' hd⟩

/-! ### (INP) -/

section INP
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

/-- the likelihood at a chance node with an inner chance node -/
theorem INP.like_eq (σ τ : Profile S) {ι κ : Ix} (p : (Ix.opt ι).T → K) (p' : κ.T → K)
    (inner : κ.T → GTree S O K) (other : ι.T → GTree S O K)
    (r : (j : Option ι.T) → Res (Option.elim j (.chance κ p' inner) other))
    (r' : (j : κ.T ⊕ ι.T) → Res (Sum.elim inner other j))
    (h1 : ∀ k, like ag G ε σ τ (inner k) (r' (.inl k)) = like ag G ε σ τ (inner k) ((r none) k))
    (h2 : ∀ i, like ag G ε σ τ (other i) (r' (.inr i)) = like ag G ε σ τ (other i) (r (some i))) :
    like ag G ε σ τ (.chance (.opt ι) p fun j => Option.elim j (.chance κ p' inner) other) r =
      like ag G ε σ τ (.chance (.sum κ ι)
        (fun j => Sum.elim (fun k => p none * p' k) (fun i => p (some i)) j)
        fun j => Sum.elim inner other j) r' := by
  simp only [like, Ix.elems, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
    List.map_map, Function.comp_def, Option.elim, Sum.elim_inl, Sum.elim_inr, h1, h2]
  rw [← List.sum_map_mul_left]
  simp only [mul_assoc]

theorem INP.root {t t' : GTree S O K} (l : INP t t') : Dom ag G ε t t' := by
  cases l with
  | flat ι κ p p' inner other =>
    intro τ' r'
    let r : (j : Option ι.T) → Res (Option.elim j (.chance κ p' inner) other) := fun j =>
      match j with
      | none => fun k => r' (.inl k)
      | some i => r' (.inr i)
    exact ⟨τ', r, fun _ h => absurd rfl h, fun σ =>
      INP.like_eq ag G ε σ τ' p p' inner other r r' (fun _ => rfl) (fun _ => rfl)⟩

theorem INP.root' {t t' : GTree S O K} (l : INP t t') : Dom ag G ε t' t := by
  cases l with
  | flat ι κ p p' inner other =>
    intro τ r
    let r' : (j : κ.T ⊕ ι.T) → Res (Sum.elim inner other j) := fun j =>
      match j with
      | .inl k => (r none) k
      | .inr i => r (some i)
    exact ⟨τ, r', fun _ h => absurd rfl h, fun σ =>
      (INP.like_eq ag G ε σ τ p p' inner other r r' (fun _ => rfl) (fun _ => rfl)).symm⟩

theorem INP.localSpec (P : S.Y → Prop) :
    LocalSpec (K := K) ag G ε INP INP.bk (fun _ => False) (fun _ => False) (fun _ => True) P where
  root l _ _ _ := INP.root ag G ε l
  root' l _ _ _ := INP.root' ag G ε l
  pos l _ _ _ q' _ := by
    cases l with
    | flat ι κ p p' inner other =>
      cases q' with
      | here => exact INP.root ag G ε (.flat ι κ p p' inner other)
      | cons s q =>
        cases s with
        | chn j => cases j <;> exact DomM.of_eq _ rfl
  pos' l _ _ _ q' _ := by
    cases l with
    | flat ι κ p p' inner other =>
      cases q' with
      | here => exact INP.root' ag G ε (.flat ι κ p p' inner other)
      | cons s q =>
        cases s with
        | chn j => cases j <;> exact DomM.of_eq _ rfl
  lab l _ q' y hy := by
    cases l; cases q' with
    | here => simp [GTree.label?] at hy
    | cons s q =>
      cases s with
      | chn j => cases j <;> exact hy
  surj l _ q y _ hy := by
    cases l with
    | flat ι κ p p' inner other =>
      cases q with
      | here => simp [GTree.label?] at hy
      | cons s q =>
        cases s with
        | chn j =>
          cases j with
          | none =>
            cases q with
            | here =>
              change (GTree.chance κ p' inner).label? = some y at hy
              simp [GTree.label?] at hy
            | cons s q =>
              cases s with
              | chn k => exact ⟨.cons (.chn (.inl k)) q, rfl, hy⟩
          | some i => exact ⟨.cons (.chn (.inr i)) q, rfl, hy⟩
  corr l _ _ _ _ Kt hrefl q' := by
    cases l with
    | flat ι κ p p' inner other =>
      cases q' with
      | here => exact .nil
      | cons s q =>
       cases s with
       | chn j =>
        cases j with
        | inl k =>
          refine .skip (Or.inl rfl) (.skip (Or.inl rfl) (.skip' rfl ?_))
          refine (Corr.map_refl (K := fun a b => PrefixCorr ag G (INP.bk (.flat ι κ p p' inner other))
              Kt ⟨.cons (.chn none) a.1, a.2⟩ b)
            (Z := ZeroPrefix ag G) q.prefixes _ _ fun x _ =>
            ⟨rfl, rfl, rfl, hrefl _⟩).map_left' _ (fun a b h => h) ?_
          exact fun x hx => hx
        | inr i =>
          refine .skip (Or.inl rfl) (.skip' rfl ?_)
          exact Corr.map_refl q.prefixes _ _ fun x _ => ⟨rfl, rfl, rfl, hrefl _⟩
  step l _ _ _ _ q' s' s y a hs hs' := by
    cases l; cases q' with
    | here => exact (Step.actAt_chn_ne s' hs').elim
    | cons s₀ q =>
      cases s₀ with
      | chn j => cases j <;> exact step_equiv_of_eq ag G ε hs hs'

end INP

theorem lbods_INP : (lbods K).INP := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpec_lbods INP.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (INP.localSpec ag G ε (Occ · T')).toLocalSpec_lbods
  exact ⟨fun _ => hs.Rb_lbods_eq q', fun hd => hs.Rf_lbods_eq q' hd⟩

theorem quwods_INP : (quwods (ownerInfos K)).INP := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM INP.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (INP.localSpec ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => hs.Rb_quwods_eq q', fun hd => hs.Rf_quwods_eq q' hd⟩

theorem odquws_INP : (odquws (ownerInfos K)).INP := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM INP.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (INP.localSpec ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => hs.Rb_odquws_eq q', fun hd => hs.Rf_odquws_eq q' hd⟩

theorem odquwns_INP : (odquwns (ownerInfos K)).INP := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM INP.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (INP.localSpec ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => hs.Rb_odquwns_eq q', fun hd => hs.Rf_odquwns_eq q' hd⟩

/-! ### (IOAci) -/

section IOA
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem IOA.root {t t' : GTree S O K} (l : IOA t t') (M : S.Y → Prop) (hM : M l.label)
    (hG : ag l.label ∉ G) (hwf : t.WF) : DomM ag G ε M t t' := by
  cases l with
  | toAmb y child =>
    rintro τ' ⟨i, r'⟩
    refine ⟨Function.update τ' y i, r', fun y' hy' => ?_, fun σ => ?_⟩
    · by_cases h : y' = y
      · subst h; exact ⟨hM, Occ.decision_self⟩
      · exact absurd (Function.update_of_ne h i τ') hy'
    · have hG' : ag y ∉ G := hG
      simp only [like]
      rw [ite_eq_right hG', Function.update_self]
      refine like_congr_labels ag G ε (child i) (fun y' hy' => ⟨rfl, ?_⟩) (r' i)
      have hne : y' ≠ y := by
        rintro rfl
        exact (occ_iff_countLabel_ne_zero y' (child i)).1 hy' (hwf.countLabel_child i)
      exact Function.update_of_ne hne i τ'

theorem IOA.root' {t t' : GTree S O K} (l : IOA t t') (hG : ag l.label ∉ G) : Dom ag G ε t' t := by
  cases l with
  | toAmb y child =>
    intro τ r
    have hG' : ag y ∉ G := hG
    refine ⟨τ, (τ y, r), fun _ h => absurd rfl h, fun σ => ?_⟩
    simp only [like]
    rw [ite_eq_right hG']

theorem IOA.localSpec (M P : S.Y → Prop) :
    LocalSpec (K := K) ag G ε IOA IOA.bk M (fun _ => False)
      (fun l => M l.label ∧ ag l.label ∉ G ∧ ¬ P l.label) P where
  root l hg hwf _ := IOA.root ag G ε l M hg.1 hg.2.1 hwf
  root' l hg _ _ := IOA.root' ag G ε l hg.2.1
  pos l hg hwf _ q' _ := by
    cases l with
    | toAmb y child =>
      cases q' with
      | here => exact IOA.root ag G ε (.toAmb y child) M hg.1 hg.2.1 hwf
      | cons s q => cases s; exact DomM.of_eq _ rfl
  pos' l hg _ _ q' _ := by
    cases l with
    | toAmb y child =>
      cases q' with
      | here => exact IOA.root' ag G ε (.toAmb y child) hg.2.1
      | cons s q => cases s; exact DomM.of_eq _ rfl
  lab l _ q' y hy := by
    cases l; cases q' with
    | here => simp [GTree.label?] at hy
    | cons s q => cases s; exact hy
  surj l hg q y hP hy := by
    cases l with
    | toAmb y₀ child =>
      cases q with
      | here =>
        simp only [Path.subtree_here, GTree.label?, Option.some.injEq] at hy
        subst hy
        exact absurd hP hg.2.2
      | cons s q =>
        cases s with
        | dec a => exact ⟨.cons (.amb a) q, rfl, hy⟩
  corr l hg _ _ _ Kt hrefl q' := by
    cases l with
    | toAmb y child =>
      cases q' with
      | here => exact .nil
      | cons s q =>
        cases s
        have hG' : ag y ∉ G := hg.2.1
        refine .skip (Or.inl (by simp [GTree.isGdec, hG'])) (.skip' rfl ?_)
        exact Corr.map_refl q.prefixes _ _ fun x _ => ⟨rfl, rfl, rfl, hrefl _⟩
  step l _ _ _ _ q' s' s y a hs hs' := by
    cases l; cases q' with
    | here => exact (Step.actAt_amb_ne s' hs').elim
    | cons s₀ q => cases s₀; exact step_equiv_of_eq ag G ε hs hs'

end IOA

theorem IOA.uniq {T T' : GTree S O K} (h : Ctx (SigHom.id S) IOA T T')
    (hcond : ∀ l ∈ h.locals, T.countLabel l.2.2.label = 1) :
    UniqM (fun y => ∃ x ∈ h.locals, x.2.2.label = y) T :=
  UniqM.of_countLabel fun y ⟨x, hx, hxy⟩ => hxy ▸ (hcond x hx).le

theorem IOA.simSpec_lbods {ag : OwnerMap S I} {G : Group I} {ε : Event O} [DecidablePred ε]
    {T T' : GTree S O K} (hT : T.WF) (h : Ctx (SigHom.id S) IOA T T')
    (hcond : ∀ l ∈ h.locals, ag l.2.2.label ∉ G ∧ T.countLabel l.2.2.label = 1 ∧
      T'.countLabel l.2.2.label = 0) :
    SimSpec_lbods ag G ε (h.back IOA.bk) (fun y => ∃ x ∈ h.locals, x.2.2.label = y) (fun _ => False) :=
  Ctx.simSpec_lbods IOA.bk h hT (IOA.uniq h fun x hx => (hcond x hx).2.1) (UniqM.false T')
    (fun x hx => ⟨⟨x, hx, rfl⟩, (hcond x hx).1, fun hocc =>
      (occ_iff_countLabel_ne_zero _ T').1 hocc (hcond x hx).2.2⟩)
    (IOA.localSpec ag G ε _ (Occ · T')).toLocalSpec_lbods

theorem IOA.simSpecIM {ag : OwnerMap S I} {G : Group I} {ε : Event O} [DecidablePred ε]
    {T T' : GTree S O K} (hT : T.WF) (h : Ctx (SigHom.id S) IOA T T')
    (hcond : ∀ l ∈ h.locals, ag l.2.2.label ∉ G ∧ T.countLabel l.2.2.label = 1 ∧
      T'.countLabel l.2.2.label = 0) :
    SimSpecIM ag G ε (h.back IOA.bk) (fun y => ∃ x ∈ h.locals, x.2.2.label = y) (fun _ => False) :=
  Ctx.simSpecIM IOA.bk h hT (IOA.uniq h fun x hx => (hcond x hx).2.1) (UniqM.false T')
    (fun x hx => ⟨⟨x, hx, rfl⟩, (hcond x hx).1, fun hocc =>
      (occ_iff_countLabel_ne_zero _ T').1 hocc (hcond x hx).2.2⟩)
    (fun _ h => h) (IOA.localSpec ag G ε _ (Occ · T')).toLocalSpecIM

theorem lbods_IOAci : (lbods K).IOAci := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q'
  have hs := IOA.simSpec_lbods (ag := ag) (G := G) (ε := ε) hT h hcond
  exact ⟨fun _ => hs.Rb_lbods_eq q', fun hd => hs.Rf_lbods_eq q' hd⟩

theorem quwods_IOAci : (quwods (ownerInfos K)).IOAci := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q'
  have hs := IOA.simSpecIM (ag := ag) (G := G) (ε := ε) hT h hcond
  exact ⟨fun _ => hs.Rb_quwods_eq q', fun hd => hs.Rf_quwods_eq q' hd⟩

theorem odquws_IOAci : (odquws (ownerInfos K)).IOAci := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q'
  have hs := IOA.simSpecIM (ag := ag) (G := G) (ε := ε) hT h hcond
  exact ⟨fun _ => hs.Rb_odquws_eq q', fun hd => hs.Rf_odquws_eq q' hd⟩

theorem odquwns_IOAci : (odquwns (ownerInfos K)).IOAci := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q'
  have hs := IOA.simSpecIM (ag := ag) (G := G) (ε := ε) hT h hcond
  exact ⟨fun _ => hs.Rb_odquwns_eq q', fun hd => hs.Rf_odquwns_eq q' hd⟩


/-! ### Variant 0 -/

section clbodm
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem IST.certain_root {t t' : GTree S O K} (l : IST t t') : t.certain ε = t'.certain ε := by
  cases l with
  | amb u => simp [GTree.certain, Ix.elems, List.finRange_succ]
  | chn p u => simp [GTree.certain, Ix.elems, List.finRange_succ]
  | dec y hy child => exact GTree.certain_decision_of_forall_eq (ε := ε) _ fun b => hy b _

theorem IST.localSpec_clbodm : LocalSpec_clbodm (K := K) ag G ε IST IST.bk (fun _ => True) where
  root l _ _ := IST.certain_root ε l
  pos l _ _ q' _ := by rw [IST.subtree_bk]
  corr l _ hwf Kt hrefl q' :=
    (IST.localSpec ag G ε fun _ => False).corr l (fun _ _ h => h) hwf (UniqM.false _)
      (UniqM.false _) Kt hrefl q'

theorem Reindex.certain_root {t t' : GTree S O K} (l : Reindex t t') : t.certain ε = t'.certain ε := by
  cases l with
  | amb ι ι' e child =>
    simp only [GTree.certain]
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact ⟨fun h j _ => h (e j) (Ix.mem_elems _ _),
      fun h i _ => by simpa using h (e.symm i) (Ix.mem_elems _ _)⟩
  | chn ι ι' e p child =>
    simp only [GTree.certain]
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact ⟨fun h j _ => h (e j) (Ix.mem_elems _ _),
      fun h i _ => by simpa using h (e.symm i) (Ix.mem_elems _ _)⟩

theorem Reindex.localSpec_clbodm : LocalSpec_clbodm (K := K) ag G ε Reindex Reindex.bk (fun _ => True) where
  root l _ _ := Reindex.certain_root ε l
  pos l _ _ q' _ := by
    cases l with
    | amb ι ι' e child =>
      cases q' with
      | here => exact Reindex.certain_root ε (.amb ι ι' e child)
      | cons s q => cases s; rfl
    | chn ι ι' e p child =>
      cases q' with
      | here => exact Reindex.certain_root ε (.chn ι ι' e p child)
      | cons s q => cases s; rfl
  corr l _ hwf Kt hrefl q' :=
    (Reindex.localSpec ag G ε fun _ => True).corr l trivial hwf (UniqM.false _) (UniqM.false _)
      Kt hrefl q'

theorem ICP.certain_root {t t' : GTree S O K} (l : ICP t t') : t.certain ε = t'.certain ε := by
  cases l with
  | clone ι child i₀ =>
    simp only [GTree.certain]
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine ⟨fun h j _ => ?_, fun h i _ => h (some i) (Ix.mem_elems _ _)⟩
    cases j <;> exact h _ (Ix.mem_elems _ _)

theorem ICP.localSpec_clbodm : LocalSpec_clbodm (K := K) ag G ε ICP ICP.bk (fun _ => True) where
  root l _ _ := ICP.certain_root ε l
  pos l _ _ q' _ := by
    cases l with
    | clone ι child i₀ =>
      cases q' with
      | here => exact ICP.certain_root ε (.clone ι child i₀)
      | cons s q =>
        cases s with
        | amb j => cases j <;> rfl
  corr l _ hwf Kt hrefl q' :=
    (ICP.localSpec ag G ε fun _ => True).corr l trivial hwf (UniqM.false _) (UniqM.false _)
      Kt hrefl q'

theorem INA.certain_root {t t' : GTree S O K} (l : INA t t') : t.certain ε = t'.certain ε := by
  cases l with
  | flat ι κ inner other =>
    simp only [GTree.certain]
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    constructor
    · intro h j _
      cases j with
      | inl k =>
        have := h none (Ix.mem_elems _ _)
        simp only [Option.elim, GTree.certain, List.all_eq_true] at this
        exact this k (Ix.mem_elems _ _)
      | inr i => exact h (some i) (Ix.mem_elems _ _)
    · intro h j _
      cases j with
      | none =>
        simp only [Option.elim, GTree.certain, List.all_eq_true]
        exact fun k _ => h (.inl k) (Ix.mem_elems _ _)
      | some i => exact h (.inr i) (Ix.mem_elems _ _)

theorem INA.localSpec_clbodm : LocalSpec_clbodm (K := K) ag G ε INA INA.bk (fun _ => True) where
  root l _ _ := INA.certain_root ε l
  pos l _ _ q' _ := by
    cases l with
    | flat ι κ inner other =>
      cases q' with
      | here => exact INA.certain_root ε (.flat ι κ inner other)
      | cons s q =>
        cases s with
        | amb j => cases j <;> rfl
  corr l _ hwf Kt hrefl q' :=
    (INA.localSpec ag G ε fun _ => True).corr l trivial hwf (UniqM.false _) (UniqM.false _)
      Kt hrefl q'

theorem INP.certain_root {t t' : GTree S O K} (l : INP t t') : t.certain ε = t'.certain ε := by
  cases l with
  | flat ι κ p p' inner other =>
    simp only [GTree.certain]
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    constructor
    · intro h j _
      cases j with
      | inl k =>
        have := h none (Ix.mem_elems _ _)
        simp only [Option.elim, GTree.certain, List.all_eq_true] at this
        exact this k (Ix.mem_elems _ _)
      | inr i => exact h (some i) (Ix.mem_elems _ _)
    · intro h j _
      cases j with
      | none =>
        simp only [Option.elim, GTree.certain, List.all_eq_true]
        exact fun k _ => h (.inl k) (Ix.mem_elems _ _)
      | some i => exact h (.inr i) (Ix.mem_elems _ _)

theorem INP.localSpec_clbodm : LocalSpec_clbodm (K := K) ag G ε INP INP.bk (fun _ => True) where
  root l _ _ := INP.certain_root ε l
  pos l _ _ q' _ := by
    cases l with
    | flat ι κ p p' inner other =>
      cases q' with
      | here => exact INP.certain_root ε (.flat ι κ p p' inner other)
      | cons s q =>
        cases s with
        | chn j => cases j <;> rfl
  corr l _ hwf Kt hrefl q' :=
    (INP.localSpec ag G ε fun _ => True).corr l trivial hwf (UniqM.false _) (UniqM.false _)
      Kt hrefl q'

theorem IOA.corr {t t' : GTree S O K} (l : IOA t t') (hG : ag l.label ∉ G)
    (Kt : GTree S O K → GTree S O K → Prop) (hrefl : ∀ t, Kt t t) (q' : Path t') :
    Corr (PrefixCorr ag G (IOA.bk l) Kt) (ZeroPrefix ag G) (ZeroPrefix' ag G)
      (IOA.bk l q').prefixes q'.prefixes := by
  cases l with
  | toAmb y child =>
    cases q' with
    | here => exact .nil
    | cons s q =>
      cases s
      have hG' : ag y ∉ G := hG
      refine .skip (Or.inl (by simp [GTree.isGdec, hG'])) (.skip' rfl ?_)
      exact Corr.map_refl q.prefixes _ _ fun x _ => ⟨rfl, rfl, rfl, hrefl _⟩

theorem IOA.localSpec_clbodm : LocalSpec_clbodm (K := K) ag G ε IOA IOA.bk (fun l => ag l.label ∉ G) where
  root l _ _ := by cases l; rfl
  pos l _ _ q' _ := by
    cases l with
    | toAmb y child =>
      cases q' with
      | here => rfl
      | cons s q => cases s; rfl
  corr l hg _ Kt hrefl q' := IOA.corr ag G l hg Kt hrefl q'

end clbodm

theorem clbodm_IST : (clbodm K).IST := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  exact ⟨fun _ => (Ctx.simSpec_clbodm IST.bk h hT (fun _ _ => trivial) (IST.localSpec_clbodm ag G ε)).Rb_clbodm_eq q',
    fun _ => rfl⟩

theorem clbodm_Reindex : (clbodm K).Reindex := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  exact ⟨fun _ => (Ctx.simSpec_clbodm Reindex.bk h hT (fun _ _ => trivial)
    (Reindex.localSpec_clbodm ag G ε)).Rb_clbodm_eq q', fun _ => rfl⟩

theorem clbodm_ICPs : (clbodm K).ICPs := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  exact ⟨fun _ => (Ctx.simSpec_clbodm ICP.bk h hT (fun _ _ => trivial) (ICP.localSpec_clbodm ag G ε)).Rb_clbodm_eq q',
    fun _ => rfl⟩

theorem clbodm_INA : (clbodm K).INA := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  exact ⟨fun _ => (Ctx.simSpec_clbodm INA.bk h hT (fun _ _ => trivial) (INA.localSpec_clbodm ag G ε)).Rb_clbodm_eq q',
    fun _ => rfl⟩

theorem clbodm_INP : (clbodm K).INP := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  exact ⟨fun _ => (Ctx.simSpec_clbodm INP.bk h hT (fun _ _ => trivial) (INP.localSpec_clbodm ag G ε)).Rb_clbodm_eq q',
    fun _ => rfl⟩

/-- variant 0 satisfies (IOAci) even without the complete-information condition -/
theorem clbodm_IOA : (clbodm K).IOA := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q'
  exact ⟨fun _ => (Ctx.simSpec_clbodm IOA.bk h hT (fun x hx => hcond x hx) (IOA.localSpec_clbodm ag G ε)).Rb_clbodm_eq q',
    fun _ => rfl⟩

theorem clbodm_IOAci : (clbodm K).IOAci := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q'
  exact ⟨fun _ => (Ctx.simSpec_clbodm IOA.bk h hT (fun x hx => (hcond x hx).1)
    (IOA.localSpec_clbodm ag G ε)).Rb_clbodm_eq q', fun _ => rfl⟩

end Responsibility
