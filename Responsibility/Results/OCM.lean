import Responsibility.Results.Prop2
import Responsibility.Results.CastCtx
import Responsibility.Results.JFR

/-!
# (OCM) others as chance do not raise responsibility

**The axiom (new).**  For a group `G` and a decision node `v` whose owner is outside `G`, let
`T'` be `T` with `v` replaced by a chance node over the same successors, with a distribution
that is strictly positive on every successor.  Then at every outcome of `T'`, with the
corresponding outcome of `T`,

  `R_b(T', ε, G, q') ≤ R_b(T, ε, G, q)`.

* `Responsibility.OCM` is the local rewrite "decision node → chance node over the same
  actions" (`OCM.toChn`), `OCM.bk` its back-map (the chance branch `a` goes back to the action
  `a`); positions are matched exactly as for (IOA), whose rewrite turns the node into an
  ambiguity node instead.  `AmbChn` is the rewrite "ambiguity node → chance node".
* `RF.OCM`: every foreign decision node (any number of them at once);
  `RF.OCMci`: complete-information nodes only (the label occurs once in `T` and not in `T'`,
  as in (IOAci)); `RF.OCMamb`: the same statement for ambiguity nodes (no owner, no label).
* **Relation to (IOAci).**  `RF.OCMci_of_IOAci_OCMamb`: with (IOAci), the ambiguity form gives
  (OCMci): `T → T_amb` by (IOAci) (equality), `T_amb → T'` by (OCMamb) (inequality).  Likewise
  `RF.OCM_of_IOA_OCMamb`.  The converse (from (OCMci) to the ambiguity form) is *not* proved:
  it would have to manufacture a decision node of an outsider with a fresh label for every
  ambiguity node, which changes the signature and needs an agent outside `G`.
* `RF.IsCast.ocm`, `RF.IsCast.not_ocm`, …: the axioms are carried along order embeddings of
  fields, so that a counterexample over `ℚ` refutes them over every ordered field.

Verdicts and the two-key result are in `Results/OCMVerdicts.lean`.
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section rewrites
variable {S : Sig} {O : Type}

/-- (OCM) a decision node becomes a chance node over the same successors -/
inductive OCM : GTree S O K → GTree S O K → Type
  | toChn (y : S.Y) (p : S.Act y → K) (child : S.Act y → GTree S O K) :
      OCM (.decision y child) (.chance (S.act y) p child)

def OCM.bk : {t t' : GTree S O K} → OCM t t' → Path t' → Path t
  | _, _, .toChn _ _ _, .here => .here
  | _, _, .toChn _ _ _, .cons (.chn a) q => .cons (.dec a) q

/-- the label of the converted node -/
def OCM.label : {t t' : GTree S O K} → OCM t t' → S.Y
  | _, _, .toChn y _ _ => y

/-- the new chance node gives every successor positive probability -/
def OCM.posB : {t t' : GTree S O K} → OCM t t' → Bool
  | _, _, .toChn y p _ => (S.act y).elems.all fun a => decide (0 < p a)

/-- the new chance node gives every successor positive probability -/
def OCM.Pos {t t' : GTree S O K} (l : OCM t t') : Prop := l.posB = true

instance {t t' : GTree S O K} (l : OCM t t') : Decidable l.Pos := inferInstanceAs (Decidable (_ = true))

theorem OCM.pos_iff {y : S.Y} {p : S.Act y → K} {child : S.Act y → GTree S O K} :
    (OCM.toChn y p child).Pos ↔ ∀ a, 0 < p a := by
  simp only [OCM.Pos, OCM.posB, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h a => h a (Ix.mem_elems _ a), fun h a _ => h a⟩

/-- an ambiguity node becomes a chance node over the same successors -/
inductive AmbChn : GTree S O K → GTree S O K → Type
  | toChn (ι : Ix) (p : ι.T → K) (child : ι.T → GTree S O K) :
      AmbChn (.ambiguity ι child) (.chance ι p child)

def AmbChn.bk : {t t' : GTree S O K} → AmbChn t t' → Path t' → Path t
  | _, _, .toChn _ _ _, .here => .here
  | _, _, .toChn _ _ _, .cons (.chn a) q => .cons (.amb a) q

def AmbChn.posB : {t t' : GTree S O K} → AmbChn t t' → Bool
  | _, _, .toChn ι p _ => ι.elems.all fun a => decide (0 < p a)

/-- the new chance node gives every successor positive probability -/
def AmbChn.Pos {t t' : GTree S O K} (l : AmbChn t t') : Prop := l.posB = true

instance {t t' : GTree S O K} (l : AmbChn t t') : Decidable l.Pos :=
  inferInstanceAs (Decidable (_ = true))

end rewrites

/-! ### The axioms -/

namespace RF

variable (R : RF K)

/-- (OCM) others as chance do not raise responsibility: turning decision nodes of agents
outside the group into chance nodes over the same successors, with positive probabilities,
does not increase backward responsibility at any outcome -/
def OCM : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) {T T' : GTree S O K}, T.WF → T'.WF →
    ∀ (h : Ctx (SigHom.id S) Responsibility.OCM T T') (ε : Event O) [DecidablePred ε]
    (G : Group I), (∀ l ∈ h.locals, ag l.2.2.label ∉ G ∧ l.2.2.Pos) → ∀ q : Path T',
      q.subtree.isOutcome = true → R.Rb S ag T' ε G q ≤ R.Rb S ag T ε G (h.back OCM.bk q)

/-- (OCMci) (OCM) for complete-information nodes: the label of a converted node occurs once in
the old tree and not in the new one (as in (IOAci)) -/
def OCMci : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) {T T' : GTree S O K}, T.WF → T'.WF →
    ∀ (h : Ctx (SigHom.id S) Responsibility.OCM T T') (ε : Event O) [DecidablePred ε]
    (G : Group I), (∀ l ∈ h.locals, ag l.2.2.label ∉ G ∧ l.2.2.Pos ∧
      T.countLabel l.2.2.label = 1 ∧ T'.countLabel l.2.2.label = 0) → ∀ q : Path T',
      q.subtree.isOutcome = true → R.Rb S ag T' ε G q ≤ R.Rb S ag T ε G (h.back OCM.bk q)

/-- (OCMamb) the ambiguity form: turning ambiguity nodes into chance nodes over the same
successors, with positive probabilities, does not increase backward responsibility -/
def OCMamb : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) {T T' : GTree S O K}, T.WF → T'.WF →
    ∀ (h : Ctx (SigHom.id S) AmbChn T T') (ε : Event O) [DecidablePred ε]
    (G : Group I), (∀ l ∈ h.locals, l.2.2.Pos) → ∀ q : Path T',
      q.subtree.isOutcome = true → R.Rb S ag T' ε G q ≤ R.Rb S ag T ε G (h.back AmbChn.bk q)

/-- (OCM) implies (OCMci) -/
theorem OCMci_of_OCM (h : R.OCM) : R.OCMci :=
  fun S ag _ _ hT hT' d ε _ G hc q hq =>
    h S ag hT hT' d ε G (fun l hl => ⟨(hc l hl).1, (hc l hl).2.1⟩) q hq

end RF

/-! ### Splitting a conversion into "decision → ambiguity" and "ambiguity → chance" -/

namespace OCMsplit

variable {S : Sig} {O : Type}

theorem countLabel_ambiguity (z : S.Y) (ι : Ix) (child : ι.T → GTree S O K) :
    (GTree.ambiguity ι child).countLabel z = (ι.elems.map fun i => (child i).countLabel z).sum := by
  unfold GTree.countLabel
  simp only [positionsWithLabel, List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun a _ => List.length_map _)

theorem countLabel_chance (z : S.Y) (ι : Ix) (p : ι.T → K) (child : ι.T → GTree S O K) :
    (GTree.chance ι p child).countLabel z = (ι.elems.map fun i => (child i).countLabel z).sum := by
  unfold GTree.countLabel
  simp only [positionsWithLabel, List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun a _ => List.length_map _)

theorem countLabel_decision (z y : S.Y) (child : S.Act y → GTree S O K) :
    (GTree.decision y child).countLabel z =
      (if y = z then 1 else 0) + ((S.act y).elems.map fun a => (child a).countLabel z).sum := by
  unfold GTree.countLabel
  simp only [positionsWithLabel, List.length_append, List.length_flatMap]
  congr 1
  · split_ifs <;> rfl
  · exact congrArg List.sum (List.map_congr_left fun a _ => List.length_map _)

/-- the intermediate tree: the converted nodes become ambiguity nodes -/
def mid : {T T' : GTree S O K} → Ctx (SigHom.id S) OCM T T' → GTree S O K
  | _, _, .outcome o => .outcome o
  | _, _, .here (.toChn y _ child) => .ambiguity (S.act y) child
  | _, _, .decision y h => .decision y fun b => mid (h b)
  | _, _, .ambiguity ι h => .ambiguity ι fun i => mid (h i)
  | _, _, .chance ι p h => .chance ι p fun i => mid (h i)

/-- the first half: decision → ambiguity -/
def ioaPart : {T T' : GTree S O K} → (h : Ctx (SigHom.id S) OCM T T') →
    Ctx (SigHom.id S) IOA T (mid h)
  | _, _, .outcome o => .outcome o
  | _, _, .here (.toChn y _ child) => .here (.toAmb y child)
  | _, _, .decision y h => .decision y fun b => ioaPart (h b)
  | _, _, .ambiguity ι h => .ambiguity ι fun i => ioaPart (h i)
  | _, _, .chance ι p h => .chance ι p fun i => ioaPart (h i)

/-- the second half: ambiguity → chance -/
def acPart : {T T' : GTree S O K} → (h : Ctx (SigHom.id S) OCM T T') →
    Ctx (SigHom.id S) AmbChn (mid h) T'
  | _, _, .outcome o => .outcome o
  | _, _, .here (.toChn y p child) => .here (.toChn (S.act y) p child)
  | _, _, .decision y h => .decision y fun b => acPart (h b)
  | _, _, .ambiguity ι h => .ambiguity ι fun i => acPart (h i)
  | _, _, .chance ι p h => .chance ι p fun i => acPart (h i)

theorem back_comp : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) OCM T T') (q : Path T'),
    (ioaPart h).back IOA.bk ((acPart h).back AmbChn.bk q) = h.back OCM.bk q
  | _, _, .outcome _, .here => rfl
  | _, _, .here (.toChn _ _ _), .here => rfl
  | _, _, .here (.toChn _ _ _), .cons (.chn _) _ => rfl
  | _, _, .decision _ _, .here => rfl
  | _, _, .decision _ h, .cons (.dec b) q => congrArg (Path.cons _) (back_comp (h b) q)
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .ambiguity _ h, .cons (.amb i) q => congrArg (Path.cons _) (back_comp (h i) q)
  | _, _, .chance _ _ _, .here => rfl
  | _, _, .chance _ _ h, .cons (.chn i) q => congrArg (Path.cons _) (back_comp (h i) q)

theorem back_isOutcome : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) OCM T T') (q : Path T'),
    ((acPart h).back AmbChn.bk q).subtree.isOutcome = q.subtree.isOutcome
  | _, _, .outcome _, .here => rfl
  | _, _, .here (.toChn _ _ _), .here => rfl
  | _, _, .here (.toChn _ _ _), .cons (.chn _) _ => rfl
  | _, _, .decision _ _, .here => rfl
  | _, _, .decision _ h, .cons (.dec b) q => back_isOutcome (h b) q
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .ambiguity _ h, .cons (.amb i) q => back_isOutcome (h i) q
  | _, _, .chance _ _ _, .here => rfl
  | _, _, .chance _ _ h, .cons (.chn i) q => back_isOutcome (h i) q

theorem countLabel_mid (z : S.Y) : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) OCM T T'),
    (mid h).countLabel z = T'.countLabel z
  | _, _, .outcome _ => rfl
  | _, _, .here (.toChn y p child) => by
      show (GTree.ambiguity (S.act y) child).countLabel z = (GTree.chance (S.act y) p child).countLabel z
      rw [countLabel_ambiguity, countLabel_chance]
  | _, _, .decision y h => by
      show (GTree.decision y fun b => mid (h b)).countLabel z = _
      rw [countLabel_decision, countLabel_decision]
      exact congrArg₂ (· + ·) rfl
        (congrArg List.sum (List.map_congr_left fun b _ => countLabel_mid z (h b)))
  | _, _, .ambiguity ι h => by
      show (GTree.ambiguity ι fun i => mid (h i)).countLabel z = (GTree.ambiguity ι _).countLabel z
      rw [countLabel_ambiguity, countLabel_ambiguity]
      exact congrArg List.sum (List.map_congr_left fun i _ => countLabel_mid z (h i))
  | _, _, .chance ι p h => by
      show (GTree.chance ι p fun i => mid (h i)).countLabel z = (GTree.chance ι p _).countLabel z
      rw [countLabel_chance, countLabel_chance]
      exact congrArg List.sum (List.map_congr_left fun i _ => countLabel_mid z (h i))

theorem wf_mid : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) OCM T T'), T'.WF → (mid h).WF
  | _, _, .outcome _, _ => GTree.wf_outcome _
  | _, _, .here (.toChn y p child), hT' => by
      show (GTree.ambiguity (S.act y) child).WF
      exact GTree.wf_ambiguity_iff.2 (GTree.wf_chance_iff.1 hT').2.2
  | _, _, .decision y h, hT' => by
      obtain ⟨h1, h2⟩ := GTree.wf_decision_iff.1 hT'
      show (GTree.decision y fun b => mid (h b)).WF
      exact GTree.wf_decision_iff.2 ⟨fun b => (countLabel_mid y (h b)).trans (h1 b),
        fun b => wf_mid (h b) (h2 b)⟩
  | _, _, .ambiguity ι h, hT' => by
      show (GTree.ambiguity ι fun i => mid (h i)).WF
      exact GTree.wf_ambiguity_iff.2 fun i => wf_mid (h i) (GTree.wf_ambiguity_iff.1 hT' i)
  | _, _, .chance ι p h, hT' => by
      obtain ⟨h1, h2, h3⟩ := GTree.wf_chance_iff.1 hT'
      show (GTree.chance ι p fun i => mid (h i)).WF
      exact GTree.wf_chance_iff.2 ⟨h1, h2, fun i => wf_mid (h i) (h3 i)⟩

theorem ioaPart_locals : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) OCM T T'),
    ∀ l ∈ (ioaPart h).locals, ∃ l' ∈ h.locals, l.2.2.label = l'.2.2.label
  | _, _, .outcome _ => by simp [ioaPart, Ctx.locals]
  | _, _, .here (.toChn y p child) => by
      intro l hl
      have e : (ioaPart (Ctx.here (OCM.toChn y p child))).locals =
        [⟨_, _, IOA.toAmb y child⟩] := rfl
      rw [e, List.mem_singleton] at hl
      subst hl
      exact ⟨_, List.mem_singleton_self _, rfl⟩
  | _, _, .decision y h => by
      intro l hl
      simp only [ioaPart, Ctx.locals, List.mem_flatMap] at hl ⊢
      obtain ⟨b, hb, hl⟩ := hl
      obtain ⟨l', hl', e⟩ := ioaPart_locals (h b) l hl
      exact ⟨l', ⟨b, hb, hl'⟩, e⟩
  | _, _, .ambiguity ι h => by
      intro l hl
      simp only [ioaPart, Ctx.locals, List.mem_flatMap] at hl ⊢
      obtain ⟨b, hb, hl⟩ := hl
      obtain ⟨l', hl', e⟩ := ioaPart_locals (h b) l hl
      exact ⟨l', ⟨b, hb, hl'⟩, e⟩
  | _, _, .chance ι p h => by
      intro l hl
      simp only [ioaPart, Ctx.locals, List.mem_flatMap] at hl ⊢
      obtain ⟨b, hb, hl⟩ := hl
      obtain ⟨l', hl', e⟩ := ioaPart_locals (h b) l hl
      exact ⟨l', ⟨b, hb, hl'⟩, e⟩

theorem acPart_locals : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) OCM T T'),
    ∀ l ∈ (acPart h).locals, ∃ l' ∈ h.locals, l.2.2.posB = l'.2.2.posB
  | _, _, .outcome _ => by simp [acPart, Ctx.locals]
  | _, _, .here (.toChn y p child) => by
      intro l hl
      have e : (acPart (Ctx.here (OCM.toChn y p child))).locals =
        [⟨_, _, AmbChn.toChn (S.act y) p child⟩] := rfl
      rw [e, List.mem_singleton] at hl
      subst hl
      exact ⟨_, List.mem_singleton_self _, rfl⟩
  | _, _, .decision y h => by
      intro l hl
      simp only [acPart, Ctx.locals, List.mem_flatMap] at hl ⊢
      obtain ⟨b, hb, hl⟩ := hl
      obtain ⟨l', hl', e⟩ := acPart_locals (h b) l hl
      exact ⟨l', ⟨b, hb, hl'⟩, e⟩
  | _, _, .ambiguity ι h => by
      intro l hl
      simp only [acPart, Ctx.locals, List.mem_flatMap] at hl ⊢
      obtain ⟨b, hb, hl⟩ := hl
      obtain ⟨l', hl', e⟩ := acPart_locals (h b) l hl
      exact ⟨l', ⟨b, hb, hl'⟩, e⟩
  | _, _, .chance ι p h => by
      intro l hl
      simp only [acPart, Ctx.locals, List.mem_flatMap] at hl ⊢
      obtain ⟨b, hb, hl⟩ := hl
      obtain ⟨l', hl', e⟩ := acPart_locals (h b) l hl
      exact ⟨l', ⟨b, hb, hl'⟩, e⟩

end OCMsplit

namespace RF

variable (R : RF K)

open OCMsplit in
/-- **Relation to (IOAci).**  With (IOAci), the ambiguity form (OCMamb) gives (OCMci): the
conversion of a complete-information decision node of an outsider into a chance node factors
as (IOAci)'s conversion into an ambiguity node (no change) followed by (OCMamb)'s conversion of
that ambiguity node into the chance node (no increase).  The converse is not proved. -/
theorem OCMci_of_IOAci_OCMamb (h1 : R.IOAci) (h2 : R.OCMamb) : R.OCMci := by
  intro I O _ S ag T T' hT hT' h ε _ G hc q hq
  have hm := wf_mid h hT'
  have e1 := h2 S ag hm hT' (acPart h) ε G (fun l hl => by
    obtain ⟨l', hl', e⟩ := acPart_locals h l hl
    show l.2.2.posB = true
    rw [e]; exact (hc l' hl').2.1) q hq
  have e2 := (h1 S ag hT hm (ioaPart h) ε G (fun l hl => by
    obtain ⟨l', hl', e⟩ := ioaPart_locals h l hl
    have hc' := hc l' hl'
    have e' : l.2.2.label = l'.2.2.label := e
    rw [e', countLabel_mid]
    exact ⟨hc'.1, hc'.2.2.1, hc'.2.2.2⟩) ((acPart h).back AmbChn.bk q)).1
    ((back_isOutcome h q).trans hq)
  rw [e2, back_comp] at e1
  exact e1

open OCMsplit in
/-- the same without the complete-information condition: (IOA) and (OCMamb) give (OCM) -/
theorem OCM_of_IOA_OCMamb (h1 : R.IOA) (h2 : R.OCMamb) : R.OCM := by
  intro I O _ S ag T T' hT hT' h ε _ G hc q hq
  have hm := wf_mid h hT'
  have e1 := h2 S ag hm hT' (acPart h) ε G (fun l hl => by
    obtain ⟨l', hl', e⟩ := acPart_locals h l hl
    show l.2.2.posB = true
    rw [e]; exact (hc l' hl').2) q hq
  have e2 := (h1 S ag hT hm (ioaPart h) ε G (fun l hl => by
    obtain ⟨l', hl', e⟩ := ioaPart_locals h l hl
    have e' : l.2.2.label = l'.2.2.label := e
    rw [e']
    exact (hc l' hl').1) ((acPart h).back AmbChn.bk q)).1
    ((back_isOutcome h q).trans hq)
  rw [e2, back_comp] at e1
  exact e1

/-- a monotone transformation of the values keeps (OCM) (e.g. the cap `min(·, 1)`) -/
theorem cap_OCM (h : R.OCM) : R.cap.OCM := fun S ag _ _ hT hT' d ε _ G hc q hq =>
  min_le_min_right 1 (h S ag hT hT' d ε G hc q hq)

theorem cap_OCMci (h : R.OCMci) : R.cap.OCMci := fun S ag _ _ hT hT' d ε _ G hc q hq =>
  min_le_min_right 1 (h S ag hT hT' d ε G hc q hq)

end RF

/-! ### Variant 0 (strict causation) has (OCM) and (OCMamb), with equality -/

namespace clbodm

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} (ag : OwnerMap S I) (G : Group I)
  (ε : Event O) [DecidablePred ε]

theorem OCM.corr {t t' : GTree S O K} (l : Responsibility.OCM t t') (hG : ag l.label ∉ G)
    (Kt : GTree S O K → GTree S O K → Prop) (hrefl : ∀ t, Kt t t) (q' : Path t') :
    Corr (PrefixCorr ag G (OCM.bk l) Kt) (ZeroPrefix ag G) (ZeroPrefix' ag G)
      (OCM.bk l q').prefixes q'.prefixes := by
  cases l with
  | toChn y p child =>
    cases q' with
    | here => exact .nil
    | cons s q =>
      cases s
      have hG' : ag y ∉ G := hG
      refine .skip (Or.inl (by simp [GTree.isGdec, hG'])) (.skip' rfl ?_)
      exact Corr.map_refl q.prefixes _ _ fun x _ => ⟨rfl, rfl, rfl, hrefl _⟩

theorem OCM.localSpec_clbodm : LocalSpec_clbodm (K := K) ag G ε Responsibility.OCM OCM.bk
    (fun l => ag l.label ∉ G) where
  root l _ _ := by cases l; rfl
  pos l _ _ q' _ := by
    cases l with
    | toChn y p child =>
      cases q' with
      | here => rfl
      | cons s q => cases s; rfl
  corr l hg _ Kt hrefl q' := OCM.corr ag G l hg Kt hrefl q'

theorem AmbChn.corr {t t' : GTree S O K} (l : AmbChn t t')
    (Kt : GTree S O K → GTree S O K → Prop) (hrefl : ∀ t, Kt t t) (q' : Path t') :
    Corr (PrefixCorr ag G (AmbChn.bk l) Kt) (ZeroPrefix ag G) (ZeroPrefix' ag G)
      (AmbChn.bk l q').prefixes q'.prefixes := by
  cases l with
  | toChn ι p child =>
    cases q' with
    | here => exact .nil
    | cons s q =>
      cases s
      refine .skip (Or.inl rfl) (.skip' rfl ?_)
      exact Corr.map_refl q.prefixes _ _ fun x _ => ⟨rfl, rfl, rfl, hrefl _⟩

theorem AmbChn.localSpec_clbodm : LocalSpec_clbodm (K := K) ag G ε AmbChn AmbChn.bk (fun _ => True) where
  root l _ _ := by cases l; rfl
  pos l _ _ q' _ := by
    cases l with
    | toChn ι p child =>
      cases q' with
      | here => rfl
      | cons s q => cases s; rfl
  corr l _ _ Kt hrefl q' := AmbChn.corr ag G l Kt hrefl q'

end clbodm

/-- variant 0 has (OCM): strict causation does not see whether an outsider's node is a decision
or a chance node with positive probabilities (equality) -/
theorem clbodm_OCM : (clbodm K).OCM := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q' _
  exact le_of_eq ((Ctx.simSpec_clbodm OCM.bk h hT (fun x hx => (hcond x hx).1)
    (clbodm.OCM.localSpec_clbodm ag G ε)).Rb_clbodm_eq q')

theorem clbodm_OCMci : (clbodm K).OCMci := RF.OCMci_of_OCM _ clbodm_OCM

theorem clbodm_OCMamb : (clbodm K).OCMamb := by
  intro I O _ S ag T T' hT _ h ε _ G _ q' _
  exact le_of_eq ((Ctx.simSpec_clbodm AmbChn.bk h hT (fun _ _ => trivial)
    (clbodm.AmbChn.localSpec_clbodm ag G ε)).Rb_clbodm_eq q')

/-! ### Carrying the axioms along order embeddings of fields -/

open GTree.SameShape

section cast
variable {L : Type} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
variable {S : Sig} {O : Type} (κ : K →+* L)

/-- (OCM) steps carried -/
def OCM.castP : {t t' : GTree S O K} → OCM t t' → OCM (t.mapP κ) (t'.mapP κ)
  | _, _, .toChn y p child => .toChn y (fun a => κ (p a)) fun a => (child a).mapP κ

def OCM.localCast : LocalCast κ (OCM (S := S) (O := O) (K := K)) (OCM (S := S) (O := O) (K := L)) :=
  ⟨fun {_ t'} _ => t'.mapP κ, OCM.castP κ, fun {_ t'} _ => ofMapP κ t', fun {_ t'} _ => ofMapP_isMap κ t'⟩

theorem OCM.castP_bk : ∀ {t t' : GTree S O K} (l : OCM t t') (q : Path t'),
    OCM.bk (OCM.castP κ l) ((ofMapP κ t').transport q) = (ofMapP κ t).transport (OCM.bk l q)
  | _, _, .toChn _ _ _, .here => rfl
  | _, _, .toChn _ _ _, .cons (.chn _) _ => rfl

theorem OCM.castP_label : ∀ {t t' : GTree S O K} (l : OCM t t'), (OCM.castP κ l).label = l.label
  | _, _, .toChn _ _ _ => rfl

theorem OCM.castP_posB (hκ : StrictMono κ) : ∀ {t t' : GTree S O K} (l : OCM t t'),
    (OCM.castP κ l).posB = l.posB
  | _, _, .toChn y p _ => by
      show ((S.act y).elems.all fun a => decide (0 < κ (p a))) =
        (S.act y).elems.all fun a => decide (0 < p a)
      congr 1
      funext a
      have : (0 < κ (p a)) ↔ 0 < p a := by
        rw [← map_zero κ]; exact hκ.lt_iff_lt
      simp only [this]

end cast

namespace RF.IsCast

variable {L : Type} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
variable {κ : K →+* L} {R : RF K} {R' : RF L} (hc : R.IsCast κ R') (hκ : StrictMono κ)
include hc hκ

/-- (OCM) over `L` gives (OCM) over `K` -/
theorem ocm (h : R'.OCM) : R.OCM := by
  intro I O _ S ag T T' hT hT' d ε _ G hd q hq
  have hT₂ := (Ctx.isMapC (OCM.localCast κ) d).wf κ hκ hT'
  have e := h S ag (wf hκ hT) hT₂ (Ctx.mapC (OCM.localCast κ) d) ε G (fun l' hl' => by
      obtain ⟨l, hl, rfl⟩ := Ctx.mem_localsC _ d hl'
      show ag (OCM.castP κ l.2.2).label ∉ G ∧ (OCM.castP κ l.2.2).posB = true
      rw [OCM.castP_label, OCM.castP_posB κ hκ]
      exact hd l hl)
    ((Ctx.shapeC (OCM.localCast κ) d).transport q) ((isOutcome_transport _ q).trans hq)
  rw [Ctx.backC (OCM.localCast κ) (fun l q => OCM.castP_bk κ l q),
    (hc S ag T' _ _ (Ctx.isMapC (OCM.localCast κ) d) ε G q).1, hc.rb hκ _ _ hT] at e
  exact hκ.le_iff_le.1 e

theorem ocmci (h : R'.OCMci) : R.OCMci := by
  intro I O _ S ag T T' hT hT' d ε _ G hd q hq
  have hT₂ := (Ctx.isMapC (OCM.localCast κ) d).wf κ hκ hT'
  have e := h S ag (wf hκ hT) hT₂ (Ctx.mapC (OCM.localCast κ) d) ε G (fun l' hl' => by
      obtain ⟨l, hl, rfl⟩ := Ctx.mem_localsC _ d hl'
      show ag (OCM.castP κ l.2.2).label ∉ G ∧ (OCM.castP κ l.2.2).posB = true ∧
        (T.mapP κ).countLabel (OCM.castP κ l.2.2).label = 1 ∧
        (Ctx.tgtC (OCM.localCast κ) d).countLabel (OCM.castP κ l.2.2).label = 0
      rw [OCM.castP_label, OCM.castP_posB κ hκ, (ofMapP κ T).countLabel_eq,
        (Ctx.shapeC _ d).countLabel_eq]
      exact hd l hl)
    ((Ctx.shapeC (OCM.localCast κ) d).transport q) ((isOutcome_transport _ q).trans hq)
  rw [Ctx.backC (OCM.localCast κ) (fun l q => OCM.castP_bk κ l q),
    (hc S ag T' _ _ (Ctx.isMapC (OCM.localCast κ) d) ε G q).1, hc.rb hκ _ _ hT] at e
  exact hκ.le_iff_le.1 e

theorem not_ocm (h : ¬ R.OCM) : ¬ R'.OCM := fun h' => h (hc.ocm hκ h')
theorem not_ocmci (h : ¬ R.OCMci) : ¬ R'.OCMci := fun h' => h (hc.ocmci hκ h')

end RF.IsCast

end Responsibility
