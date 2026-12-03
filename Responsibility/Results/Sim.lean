import Responsibility.Results.FIU

set_option linter.unusedSectionVars false

/-!
# Simulation between trees

The invariance axioms of Proposition 2 (and (IAT), (IOAci), (AMF) of Table 1) compare
responsibility in a tree `T` with responsibility in a tree `T'` obtained by a local rewrite.
All value functions (`γ`, `λ`, `μ`, `ρ`, influence) are built from the likelihoods
`like σ τ t r`, minimised or maximised over the group's profile `σ`, the others' profile `τ`
and the resolution `r`.  We therefore compare trees by *simulation*:

* `DomM M t t'` — every scenario `(τ', r')` of `t'` is matched by a scenario `(τ, r)` of `t`
  inducing the same likelihood as a function of `σ`; the others' profile may only be changed
  at labels in `M` that occur in `t` (this is needed for (IOAci), where a decision node of
  another agent becomes an ambiguity node; `M = ∅` otherwise).

`DomM` is a congruence for the tree constructors (when the labels in `M` occur at most once,
so that the profile changes for different children can be combined), hence it lifts along
context derivations `Ctx`.  Its consequences: `γ` is monotone (`gammaT_le_of_domM`), and the
class-based values `λ`, `μ`, `ρ`, influence are monotone under the class-wise version
`ClsDom`.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Occurrence of labels -/

/-- the label `y` occurs (at a decision node) in `t` -/
def Occ (y : S.Y) (t : GTree S O K) : Prop := ∃ q : Path t, q.subtree.label? = some y

theorem occ_iff_countLabel_ne_zero (y : S.Y) (t : GTree S O K) : Occ y t ↔ t.countLabel y ≠ 0 := by
  unfold Occ GTree.countLabel
  rw [Ne, List.length_eq_zero_iff, ← Ne]
  constructor
  · rintro ⟨q, hq⟩
    exact List.ne_nil_of_mem ((mem_positionsWithLabel y q).2 hq)
  · intro h
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨q, (mem_positionsWithLabel y q).1 hq⟩

theorem Occ.decision_self {y : S.Y} {child : S.Act y → GTree S O K} :
    Occ y (.decision y child) := ⟨.here, rfl⟩

theorem Occ.of_step {t : GTree S O K} (s : Step t) {y : S.Y} (h : Occ y s.target) : Occ y t :=
  let ⟨q, hq⟩ := h; ⟨.cons s q, hq⟩

/-- labels in `M` occur at most once in `t` -/
def UniqM (M : S.Y → Prop) (t : GTree S O K) : Prop :=
  ∀ y, M y → ∀ q q' : Path t, q.subtree.label? = some y → q'.subtree.label? = some y → q = q'

theorem UniqM.step {M : S.Y → Prop} {t : GTree S O K} (h : UniqM M t) (s : Step t) :
    UniqM M s.target := fun y hy q q' hq hq' => by
  have := h y hy (.cons s q) (.cons s q') hq hq'
  exact eq_of_heq (Path.cons.inj this).2

theorem UniqM.of_countLabel {M : S.Y → Prop} {t : GTree S O K}
    (h : ∀ y, M y → t.countLabel y ≤ 1) : UniqM M t := by
  intro y hy q q' hq hq'
  have hq := (mem_positionsWithLabel y q).2 hq
  have hq' := (mem_positionsWithLabel y q').2 hq'
  have hl := h y hy
  unfold GTree.countLabel at hl
  revert hq hq' hl
  generalize positionsWithLabel y t = l
  intro hq hq' hl
  match l, hq, hq', hl with
  | [_], hq, hq', _ => rw [List.mem_singleton.1 hq, List.mem_singleton.1 hq']

theorem UniqM.mono {M M' : S.Y → Prop} {t : GTree S O K} (hM : ∀ y, M' y → M y) (h : UniqM M t) :
    UniqM M' t := fun y hy => h y (hM y hy)

theorem UniqM.false (t : GTree S O K) : UniqM (fun _ => False) t := fun _ h => h.elim

/-! ### Congruence of the likelihood in the profiles -/

/-- the likelihood only depends on the profiles at the labels occurring in the tree -/
theorem like_congr_labels (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
    {σ σ' τ τ' : Profile S} : ∀ (t : GTree S O K),
      (∀ y, Occ y t → σ y = σ' y ∧ τ y = τ' y) → ∀ r : Res t,
      like ag G ε σ τ t r = like ag G ε σ' τ' t r
  | .outcome _, _, _ => rfl
  | .decision y child, h, r => by
      obtain ⟨h1, h2⟩ := h y Occ.decision_self
      simp only [like]
      rw [h1, h2]
      generalize (if ag y ∈ G then σ' y else τ' y) = a
      exact like_congr_labels ag G ε (child a) (fun y' hy' => h y' (Occ.of_step (.dec a) hy')) (r a)
  | .ambiguity _ child, h, (i, r) => by
      simp only [like]
      exact like_congr_labels ag G ε (child i) (fun y' hy' => h y' (Occ.of_step (.amb i) hy')) (r i)
  | .chance ι p child, h, r => by
      simp only [like]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      rw [like_congr_labels ag G ε (child i) (fun y' hy' => h y' (Occ.of_step (.chn i) hy')) (r i)]

/-! ### Extending a local resolution to a global one -/

/-- replace the part of a resolution below `p` -/
def Res.extend : {t : GTree S O K} → Res t → (p : Path t) → Res p.subtree → Res t
  | _, _, .here, r' => r'
  | .decision _ _, r, .cons (.dec a) p, r' => Function.update r a ((r a).extend p r')
  | .ambiguity _ _, (i, r), .cons (.amb j) p, r' => (i, Function.update r j ((r j).extend p r'))
  | .chance _ _ _, r, .cons (.chn j) p, r' => Function.update r j ((r j).extend p r')

theorem Res.restrict_extend : ∀ {t : GTree S O K} (r : Res t) (p : Path t) (r' : Res p.subtree),
    (r.extend p r').restrict p = r'
  | _, _, .here, _ => rfl
  | .decision y child, r, .cons (.dec a) p, r' => by
      revert r p r'
      change ∀ (r : (b : S.Act y) → Res (child b)) (p : Path (child a)) (r' : Res p.subtree),
        (Function.update r a ((r a).extend p r') a).restrict p = r'
      intro r p r'
      rw [Function.update_self]
      exact Res.restrict_extend _ p r'
  | .ambiguity _ child, (_, r), .cons (.amb j) p, r' => by
      revert p r'
      change ∀ (p : Path (child j)) (r' : Res p.subtree),
        (Function.update r j ((r j).extend p r') j).restrict p = r'
      intro p r'
      rw [Function.update_self]
      exact Res.restrict_extend _ p r'
  | .chance ι _ child, r, .cons (.chn j) p, r' => by
      revert r p r'
      change ∀ (r : (i : ι.T) → Res (child i)) (p : Path (child j)) (r' : Res p.subtree),
        (Function.update r j ((r j).extend p r') j).restrict p = r'
      intro r p r'
      rw [Function.update_self]
      exact Res.restrict_extend _ p r'

section
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem likeAt_extend (σ τ : Profile S) {T : GTree S O K} (r : Res T) (q : Path T)
    (r' : Res q.subtree) : likeAt ag G ε σ τ T (r.extend q r') q = like ag G ε σ τ q.subtree r' := by
  unfold likeAt
  rw [Res.restrict_extend]

/-! ### Simulation -/

/-- `t` simulates `t'`: every scenario of `t'` is matched by a scenario of `t` with the same
likelihood function of the group's profile; the others' profile may be changed at labels in
`M` that occur in `t` -/
def DomM (M : S.Y → Prop) (t t' : GTree S O K) : Prop :=
  ∀ (τ' : Profile S) (r' : Res t'), ∃ (τ : Profile S) (r : Res t),
    (∀ y, τ y ≠ τ' y → M y ∧ Occ y t) ∧
    ∀ σ, like ag G ε σ τ t r = like ag G ε σ τ' t' r'

/-- simulation without changing the others' profile -/
abbrev Dom (t t' : GTree S O K) : Prop := DomM ag G ε (fun _ => False) t t'

/-- class-wise simulation: every position of the class of `p'` (in `T'`) is simulated by
some position of the class of `p` (in `T`) -/
def ClsDom (IM : InfoModel I S O K) (M : S.Y → Prop) (T : GTree S O K) (p : Path T)
    (T' : GTree S O K) (p' : Path T') : Prop :=
  ∀ q' ∈ IM.cls T' ag G p', ∃ q ∈ IM.cls T ag G p, DomM ag G ε M q.subtree q'.subtree

/-- scenario-wise class simulation: every scenario at a position of the class of `p'` (in
`T'`) is matched by a scenario at some position of the class of `p` (in `T`); the matching
position may depend on the scenario -/
def ClsSim (IM : InfoModel I S O K) (M : S.Y → Prop) (T : GTree S O K) (p : Path T)
    (T' : GTree S O K) (p' : Path T') : Prop :=
  ∀ q' ∈ IM.cls T' ag G p', ∀ (τ' : Profile S) (r' : Res q'.subtree),
    ∃ q ∈ IM.cls T ag G p, ∃ (τ : Profile S) (r : Res q.subtree),
      (∀ y, τ y ≠ τ' y → M y ∧ Occ y q.subtree) ∧
      ∀ σ, like ag G ε σ τ q.subtree r = like ag G ε σ τ' q'.subtree r'

variable {ag G ε}

theorem DomM.refl (M : S.Y → Prop) (t : GTree S O K) : DomM ag G ε M t t :=
  fun τ' r' => ⟨τ', r', fun _ h => absurd rfl h, fun _ => rfl⟩

theorem DomM.of_eq (M : S.Y → Prop) {t t' : GTree S O K} (h : t = t') : DomM ag G ε M t t' :=
  h ▸ DomM.refl M t

theorem DomM.mono {M M' : S.Y → Prop} (hM : ∀ y, M y → M' y) {t t' : GTree S O K}
    (h : DomM ag G ε M t t') : DomM ag G ε M' t t' := fun τ' r' =>
  let ⟨τ, r, hτ, hl⟩ := h τ' r'
  ⟨τ, r, fun y hy => ⟨hM y (hτ y hy).1, (hτ y hy).2⟩, hl⟩

theorem DomM.trans {M : S.Y → Prop} {t t' t'' : GTree S O K} (h : DomM ag G ε M t t')
    (h' : DomM ag G ε M t' t'') (hocc : ∀ y, M y → Occ y t' → Occ y t) :
    DomM ag G ε M t t'' := fun τ'' r'' =>
  let ⟨τ', r', hτ', hl'⟩ := h' τ'' r''
  let ⟨τ, r, hτ, hl⟩ := h τ' r'
  ⟨τ, r, fun y hy => by
    by_cases h1 : τ y = τ' y
    · have := hτ' y (h1 ▸ hy)
      exact ⟨this.1, hocc y this.1 this.2⟩
    · exact hτ y h1, fun σ => (hl σ).trans (hl' σ)⟩

/-- combining profile changes for a family of trees whose `M`-labels are pairwise disjoint -/
theorem exists_combine_profile {κ : Type} (t : κ → GTree S O K) (M : S.Y → Prop) (τ' : Profile S)
    (τ : κ → Profile S) (hτ : ∀ i y, τ i y ≠ τ' y → M y ∧ Occ y (t i))
    (hdisj : ∀ i j y, M y → Occ y (t i) → Occ y (t j) → i = j) :
    ∃ τ₀ : Profile S, (∀ y, τ₀ y ≠ τ' y → M y ∧ ∃ i, Occ y (t i)) ∧
      ∀ i y, Occ y (t i) → τ₀ y = τ i y := by
  classical
  refine ⟨fun y => if h : ∃ i, Occ y (t i) ∧ τ i y ≠ τ' y then τ h.choose y else τ' y, ?_, ?_⟩
  · intro y hy
    by_cases h : ∃ i, Occ y (t i) ∧ τ i y ≠ τ' y
    · exact ⟨(hτ _ y h.choose_spec.2).1, h.choose, h.choose_spec.1⟩
    · simp only [h, dite_false, ne_eq, not_true_eq_false] at hy
  · intro i y hi
    by_cases h : ∃ j, Occ y (t j) ∧ τ j y ≠ τ' y
    · have hj := h.choose_spec
      have := hdisj _ i y (hτ _ y hj.2).1 hj.1 hi
      simp only [h, dite_true]
      rw [this]
    · have : τ i y = τ' y := by
        by_contra hne
        exact h ⟨i, hi, hne⟩
      simp only [h, dite_false, this]

theorem DomM.outcome (M : S.Y → Prop) (o : O) :
    DomM ag G ε M (GTree.outcome o : GTree S O K) (.outcome o) := DomM.refl M _

theorem DomM.ambiguity {M : S.Y → Prop} {ι : Ix} {child child' : ι.T → GTree S O K}
    (h : ∀ i, DomM ag G ε M (child i) (child' i)) :
    DomM ag G ε M (.ambiguity ι child) (.ambiguity ι child') := by
  rintro τ' ⟨i, r'⟩
  obtain ⟨τ, r, hτ, hl⟩ := h i τ' (r' i)
  refine ⟨τ, (i, Function.update (fun j => Res.default (child j)) i r), ?_, fun σ => ?_⟩
  · intro y hy
    exact ⟨(hτ y hy).1, Occ.of_step (.amb i) (hτ y hy).2⟩
  · simp only [like, Function.update_self]
    exact hl σ

theorem DomM.chance {M : S.Y → Prop} {ι : Ix} {p : ι.T → K} {child child' : ι.T → GTree S O K}
    (hU : UniqM M (.chance ι p child)) (h : ∀ i, DomM ag G ε M (child i) (child' i)) :
    DomM ag G ε M (.chance ι p child) (.chance ι p child') := by
  intro τ' r'
  choose τ r hτ hl using fun i => h i τ' (r' i)
  obtain ⟨τ₀, h₁, h₂⟩ := exists_combine_profile child M τ' τ hτ (fun i j y hM hi hj => by
    obtain ⟨q, hq⟩ := hi
    obtain ⟨q', hq'⟩ := hj
    have := hU y hM (.cons (.chn i) q) (.cons (.chn j) q') hq hq'
    exact Step.chn.inj (Path.cons.inj this).1)
  refine ⟨τ₀, r, ?_, fun σ => ?_⟩
  · intro y hy
    obtain ⟨hM, i, hi⟩ := h₁ y hy
    exact ⟨hM, Occ.of_step (.chn i) hi⟩
  · simp only [like]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [like_congr_labels ag G ε (child i) (σ' := σ) (τ' := τ i) (fun y hy => ⟨rfl, h₂ i y hy⟩),
      hl i σ]

theorem DomM.decision {M : S.Y → Prop} {y : S.Y} {child child' : S.Act y → GTree S O K}
    (hU : UniqM M (.decision y child)) (h : ∀ a, DomM ag G ε M (child a) (child' a)) :
    DomM ag G ε M (.decision y child) (.decision y child') := by
  intro τ' r'
  choose τ r hτ hl using fun a => h a τ' (r' a)
  obtain ⟨τ₀, h₁, h₂⟩ := exists_combine_profile child M τ' τ hτ (fun i j y' hM hi hj => by
    obtain ⟨q, hq⟩ := hi
    obtain ⟨q', hq'⟩ := hj
    have := hU y' hM (.cons (.dec i) q) (.cons (.dec j) q') hq hq'
    exact Step.dec.inj (Path.cons.inj this).1)
  have hy : τ₀ y = τ' y := by
    by_contra hne
    obtain ⟨hM, a, q, hq⟩ := h₁ y hne
    have := hU y hM .here (.cons (.dec a) q) rfl hq
    cases this
  refine ⟨τ₀, r, ?_, fun σ => ?_⟩
  · intro y' hy'
    obtain ⟨hM, a, ha⟩ := h₁ y' hy'
    exact ⟨hM, Occ.of_step (.dec a) ha⟩
  · simp only [like]
    rw [hy]
    generalize (if ag y ∈ G then σ y else τ' y) = a
    rw [like_congr_labels ag G ε (child a) (σ' := σ) (τ' := τ a) (fun y hy => ⟨rfl, h₂ a y hy⟩),
      hl a σ]

/-! ### Lifting along context derivations (signature-preserving rewrites) -/

/-- if every local step of a derivation is a simulation, so is the whole derivation -/
theorem Ctx.domM {L : GTree S O K → GTree S O K → Type} (M : S.Y → Prop) :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t → DomM ag G ε M t t') →
      T.WF → UniqM M T → DomM ag G ε M T T'
  | _, _, .outcome o, _, _, _ => DomM.outcome M o
  | _, _, .here l, hL, hwf, hU => hL l List.mem_cons_self hwf hU
  | _, _, .decision y hc, hL, hwf, hU =>
      DomM.decision hU fun a =>
        Ctx.domM M (hc a) (fun l hl => hL l (List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, hl⟩))
          (hwf.decision a) (hU.step (.dec a))
  | _, _, .ambiguity ι hc, hL, hwf, hU =>
      DomM.ambiguity fun i =>
        Ctx.domM M (hc i) (fun l hl => hL l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
          (hwf.ambiguity i) (hU.step (.amb i))
  | _, _, .chance ι p hc, hL, hwf, hU =>
      DomM.chance hU fun i =>
        Ctx.domM M (hc i) (fun l hl => hL l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
          (hwf.chance.2.2 i) (hU.step (.chn i))

/-- the converse direction: the new tree simulates the old one -/
theorem Ctx.domM' {L : GTree S O K → GTree S O K → Type} (M : S.Y → Prop) :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t' → DomM ag G ε M t' t) →
      T.WF → UniqM M T' → DomM ag G ε M T' T
  | _, _, .outcome o, _, _, _ => DomM.outcome M o
  | _, _, .here l, hL, hwf, hU => hL l List.mem_cons_self hwf hU
  | _, _, .decision y hc, hL, hwf, hU =>
      DomM.decision hU fun a =>
        Ctx.domM' M (hc a) (fun l hl => hL l (List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, hl⟩))
          (hwf.decision a) (hU.step (.dec a))
  | _, _, .ambiguity ι hc, hL, hwf, hU =>
      DomM.ambiguity fun i =>
        Ctx.domM' M (hc i) (fun l hl => hL l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
          (hwf.ambiguity i) (hU.step (.amb i))
  | _, _, .chance ι p hc, hL, hwf, hU =>
      DomM.chance hU fun i =>
        Ctx.domM' M (hc i) (fun l hl => hL l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
          (hwf.chance.2.2 i) (hU.step (.chn i))

/-! ### Consequences for the values -/

/-- `γ` is monotone along simulation -/
theorem gammaT_le_of_domM {M : S.Y → Prop} {t t' : GTree S O K} (h : DomM ag G ε M t t') :
    gammaT ag G ε t ≤ gammaT ag G ε t' := by
  unfold gammaT
  refine le_pmin fun σ => le_pmin fun τ' => le_rmin fun r' => ?_
  obtain ⟨τ, r, -, hl⟩ := h τ' r'
  calc (pmin fun σ => pmin fun τ => rmin t fun r => like ag G ε σ τ t r)
      ≤ pmin fun τ => rmin t fun r => like ag G ε σ τ t r := pmin_le _ σ
    _ ≤ rmin t fun r => like ag G ε σ τ t r := pmin_le _ τ
    _ ≤ like ag G ε σ τ t r := rmin_le _ r
    _ = like ag G ε σ τ' t' r' := hl σ

theorem gammaT_eq_of_domM {M M' : S.Y → Prop} {t t' : GTree S O K} (h : DomM ag G ε M t t')
    (h' : DomM ag G ε M' t' t) : gammaT ag G ε t = gammaT ag G ε t' :=
  le_antisymm (gammaT_le_of_domM h) (gammaT_le_of_domM h')

variable {IM : InfoModel I S O K} {M : S.Y → Prop} {T T' : GTree S O K} {p : Path T} {p' : Path T'}

theorem ClsDom.toClsSim (h : ClsDom ag G ε IM M T p T' p') : ClsSim ag G ε IM M T p T' p' :=
  fun q' hq' τ' r' =>
    let ⟨q, hq, hd⟩ := h q' hq'
    let ⟨τ, r, hτ, hl⟩ := hd τ' r'
    ⟨q, hq, τ, r, hτ, hl⟩

theorem lam_le_of_clsDom (h : ClsSim ag G ε IM M T p T' p') (σ : Profile S) :
    lam IM ag G ε T' p' σ ≤ lam IM ag G ε T p σ := by
  unfold lam
  refine pmax_le fun τ' => rmax_le fun r' => cmax_le IM ag G fun q' hq' => ?_
  obtain ⟨q, hq, τ, r, -, hl⟩ := h q' hq' τ' (r'.restrict q')
  calc likeAt ag G ε σ τ' T' r' q' = like ag G ε σ τ q.subtree r := (hl σ).symm
    _ = likeAt ag G ε σ τ T ((Res.default T).extend q r) q := (likeAt_extend ag G ε σ τ _ q r).symm
    _ ≤ cmax IM ag G T p fun q₁ => likeAt ag G ε σ τ T ((Res.default T).extend q r) q₁ :=
        le_cmax IM ag G p _ hq
    _ ≤ rmax T fun r => cmax IM ag G T p fun q => likeAt ag G ε σ τ T r q := le_rmax _ _
    _ ≤ pmax fun τ => rmax T fun r => cmax IM ag G T p fun q => likeAt ag G ε σ τ T r q :=
        le_pmax _ _

theorem mu_le_of_clsDom (h : ClsSim ag G ε IM M T p T' p') :
    mu IM ag G ε T' p' ≤ mu IM ag G ε T p :=
  pmin_mono fun σ => lam_le_of_clsDom h σ

theorem muActDec_le_of_clsDom (h : ClsSim ag G ε IM M T p T' p') (y : S.Y) (a : S.Act y) :
    muActDec IM ag G ε T' p' y a ≤ muActDec IM ag G ε T p y a :=
  pmin_mono fun _ => lam_le_of_clsDom h _

theorem rhoDec_le_of_clsDom (h : ClsSim ag G ε IM M T p T' p') (y : S.Y) (a : S.Act y) :
    rhoDec IM ag G ε T' p' y a ≤ rhoDec IM ag G ε T p y a := by
  unfold rhoDec
  refine pmax_le fun τ' => rmax_le fun r' => cmax_le IM ag G fun q' hq' => ?_
  obtain ⟨q, hq, τ, r, -, hl⟩ := h q' hq' τ' (r'.restrict q')
  have key : ∀ σ, likeAt ag G ε σ τ' T' r' q' =
      likeAt ag G ε σ τ T ((Res.default T).extend q r) q := fun σ => by
    rw [likeAt_extend]; exact (hl σ).symm
  calc (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ' T' r' q') -
        (pmin fun σ => likeAt ag G ε σ τ' T' r' q')
      = (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T ((Res.default T).extend q r) q) -
        (pmin fun σ => likeAt ag G ε σ τ T ((Res.default T).extend q r) q) := by
        rw [pmin_congr fun σ => key _, pmin_congr key]
    _ ≤ cmax IM ag G T p fun q₁ =>
          (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T ((Res.default T).extend q r) q₁) -
            (pmin fun σ => likeAt ag G ε σ τ T ((Res.default T).extend q r) q₁) :=
        le_cmax IM ag G p _ hq
    _ ≤ rmax T fun r => cmax IM ag G T p fun q =>
          (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) -
            (pmin fun σ => likeAt ag G ε σ τ T r q) := le_rmax _ _
    _ ≤ _ := le_pmax _ _

theorem influence_le_of_clsDom (h : ClsSim ag G ε IM M T p T' p') :
    influence IM ag G ε T' p' ≤ influence IM ag G ε T p := by
  unfold influence
  refine pmax_le fun τ' => rmax_le fun r' => cmax_le IM ag G fun q' hq' => ?_
  obtain ⟨q, hq, τ, r, -, hl⟩ := h q' hq' τ' (r'.restrict q')
  have key : ∀ σ, likeAt ag G ε σ τ' T' r' q' =
      likeAt ag G ε σ τ T ((Res.default T).extend q r) q := fun σ => by
    rw [likeAt_extend]; exact (hl σ).symm
  calc (pmax fun σ => likeAt ag G ε σ τ' T' r' q') - (pmin fun σ => likeAt ag G ε σ τ' T' r' q')
      = (pmax fun σ => likeAt ag G ε σ τ T ((Res.default T).extend q r) q) -
        (pmin fun σ => likeAt ag G ε σ τ T ((Res.default T).extend q r) q) := by
        rw [pmax_congr key, pmin_congr key]
    _ ≤ cmax IM ag G T p fun q₁ =>
          (pmax fun σ => likeAt ag G ε σ τ T ((Res.default T).extend q r) q₁) -
            (pmin fun σ => likeAt ag G ε σ τ T ((Res.default T).extend q r) q₁) :=
        le_cmax IM ag G p _ hq
    _ ≤ rmax T fun r => cmax IM ag G T p fun q =>
          (pmax fun σ => likeAt ag G ε σ τ T r q) - (pmin fun σ => likeAt ag G ε σ τ T r q) :=
        le_rmax _ _
    _ ≤ _ := le_pmax _ _

variable {M' : S.Y → Prop}

theorem lam_eq_of_clsDom (h : ClsSim ag G ε IM M T p T' p') (h' : ClsSim ag G ε IM M' T' p' T p)
    (σ : Profile S) : lam IM ag G ε T' p' σ = lam IM ag G ε T p σ :=
  le_antisymm (lam_le_of_clsDom h σ) (lam_le_of_clsDom h' σ)

theorem mu_eq_of_clsDom (h : ClsSim ag G ε IM M T p T' p') (h' : ClsSim ag G ε IM M' T' p' T p) :
    mu IM ag G ε T' p' = mu IM ag G ε T p :=
  le_antisymm (mu_le_of_clsDom h) (mu_le_of_clsDom h')

theorem muActDec_eq_of_clsDom (h : ClsSim ag G ε IM M T p T' p')
    (h' : ClsSim ag G ε IM M' T' p' T p) (y : S.Y) (a : S.Act y) :
    muActDec IM ag G ε T' p' y a = muActDec IM ag G ε T p y a :=
  le_antisymm (muActDec_le_of_clsDom h y a) (muActDec_le_of_clsDom h' y a)

theorem rhoDec_eq_of_clsDom (h : ClsSim ag G ε IM M T p T' p')
    (h' : ClsSim ag G ε IM M' T' p' T p) (y : S.Y) (a : S.Act y) :
    rhoDec IM ag G ε T' p' y a = rhoDec IM ag G ε T p y a :=
  le_antisymm (rhoDec_le_of_clsDom h y a) (rhoDec_le_of_clsDom h' y a)

theorem influence_eq_of_clsDom (h : ClsSim ag G ε IM M T p T' p')
    (h' : ClsSim ag G ε IM M' T' p' T p) :
    influence IM ag G ε T' p' = influence IM ag G ε T p :=
  le_antisymm (influence_le_of_clsDom h) (influence_le_of_clsDom h')

end


/-! ### Position-level lifting -/

section positions
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
variable {L : GTree S O K → GTree S O K → Type}
  (bk : ∀ {t t' : GTree S O K}, L t t' → Path t' → Path t)

/-- the subtree at a position of the new tree is simulated by the subtree at its image,
given the corresponding facts for the local steps (at their roots and at their positions) -/
theorem Ctx.domM_at (M : S.Y → Prop) :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t → DomM ag G ε M t t') →
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t →
        ∀ q' : Path t', q'.subtree.isDecision = true → DomM ag G ε M (bk l q').subtree q'.subtree) →
      T.WF → UniqM M T → ∀ q' : Path T', q'.subtree.isDecision = true →
        DomM ag G ε M (h.back bk q').subtree q'.subtree
  | _, _, .outcome o, _, _, _, _, .here, _ => DomM.outcome M o
  | _, _, .here l, _, hpos, hwf, hU, q', hd => hpos l List.mem_cons_self hwf hU q' hd
  | _, _, .decision y hc, hroot, _, hwf, hU, .here, _ =>
      Ctx.domM M (.decision y hc) hroot hwf hU
  | _, _, .decision y hc, hroot, hpos, hwf, hU, .cons (.dec b) q', hd =>
      Ctx.domM_at M (hc b) (fun l hl => hroot l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
        (fun l hl => hpos l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
        (hwf.decision b) (hU.step (.dec b)) q' hd
  | _, _, .ambiguity ι hc, hroot, _, hwf, hU, .here, _ =>
      Ctx.domM M (.ambiguity ι hc) hroot hwf hU
  | _, _, .ambiguity ι hc, hroot, hpos, hwf, hU, .cons (.amb i) q', hd =>
      Ctx.domM_at M (hc i) (fun l hl => hroot l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (fun l hl => hpos l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (hwf.ambiguity i) (hU.step (.amb i)) q' hd
  | _, _, .chance ι p hc, hroot, _, hwf, hU, .here, _ =>
      Ctx.domM M (.chance ι p hc) hroot hwf hU
  | _, _, .chance ι p hc, hroot, hpos, hwf, hU, .cons (.chn i) q', hd =>
      Ctx.domM_at M (hc i) (fun l hl => hroot l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (fun l hl => hpos l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (hwf.chance.2.2 i) (hU.step (.chn i)) q' hd

/-- the converse direction -/
theorem Ctx.domM_at' (M : S.Y → Prop) :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t' → DomM ag G ε M t' t) →
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t' →
        ∀ q' : Path t', q'.subtree.isDecision = true → DomM ag G ε M q'.subtree (bk l q').subtree) →
      T.WF → UniqM M T' → ∀ q' : Path T', q'.subtree.isDecision = true →
        DomM ag G ε M q'.subtree (h.back bk q').subtree
  | _, _, .outcome o, _, _, _, _, .here, _ => DomM.outcome M o
  | _, _, .here l, _, hpos, hwf, hU, q', hd => hpos l List.mem_cons_self hwf hU q' hd
  | _, _, .decision y hc, hroot, _, hwf, hU, .here, _ =>
      Ctx.domM' M (.decision y hc) hroot hwf hU
  | _, _, .decision y hc, hroot, hpos, hwf, hU, .cons (.dec b) q', hd =>
      Ctx.domM_at' M (hc b) (fun l hl => hroot l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
        (fun l hl => hpos l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
        (hwf.decision b) (hU.step (.dec b)) q' hd
  | _, _, .ambiguity ι hc, hroot, _, hwf, hU, .here, _ =>
      Ctx.domM' M (.ambiguity ι hc) hroot hwf hU
  | _, _, .ambiguity ι hc, hroot, hpos, hwf, hU, .cons (.amb i) q', hd =>
      Ctx.domM_at' M (hc i) (fun l hl => hroot l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (fun l hl => hpos l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (hwf.ambiguity i) (hU.step (.amb i)) q' hd
  | _, _, .chance ι p hc, hroot, _, hwf, hU, .here, _ =>
      Ctx.domM' M (.chance ι p hc) hroot hwf hU
  | _, _, .chance ι p hc, hroot, hpos, hwf, hU, .cons (.chn i) q', hd =>
      Ctx.domM_at' M (hc i) (fun l hl => hroot l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (fun l hl => hpos l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (hwf.chance.2.2 i) (hU.step (.chn i)) q' hd

/-! ### Certainty along a derivation (for variant 0) -/

theorem GTree.isDecision_of_label {t : GTree S O K} {y : S.Y} (h : t.label? = some y) :
    t.isDecision = true := by
  cases t <;> simp_all [GTree.label?, GTree.isDecision]

section certain
variable (ε : Event O) [DecidablePred ε]

theorem Ctx.certain_eq :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → t.certain ε = t'.certain ε) →
      T.WF → T.certain ε = T'.certain ε
  | _, _, .outcome _, _, _ => rfl
  | _, _, .here l, hL, hwf => hL l List.mem_cons_self hwf
  | _, _, .decision y hc, hL, hwf => by
      simp only [GTree.certain]
      congr 1
      funext a
      exact Ctx.certain_eq (hc a) (fun l hl => hL l (List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, hl⟩))
        (hwf.decision a)
  | _, _, .ambiguity ι hc, hL, hwf => by
      simp only [GTree.certain]
      congr 1
      funext i
      exact Ctx.certain_eq (hc i) (fun l hl => hL l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (hwf.ambiguity i)
  | _, _, .chance ι p hc, hL, hwf => by
      simp only [GTree.certain]
      congr 1
      funext i
      exact Ctx.certain_eq (hc i) (fun l hl => hL l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (hwf.chance.2.2 i)

theorem Ctx.certain_at :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → t.certain ε = t'.certain ε) →
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF →
        ∀ q' : Path t', q'.subtree.isDecision = true →
          (bk l q').subtree.certain ε = q'.subtree.certain ε) →
      T.WF → ∀ q' : Path T', q'.subtree.isDecision = true →
        (h.back bk q').subtree.certain ε = q'.subtree.certain ε
  | _, _, .outcome _, _, _, _, .here, _ => rfl
  | _, _, .here l, _, hpos, hwf, q', hd => hpos l List.mem_cons_self hwf q' hd
  | _, _, .decision y hc, hroot, _, hwf, .here, _ => Ctx.certain_eq ε (.decision y hc) hroot hwf
  | _, _, .decision y hc, hroot, hpos, hwf, .cons (.dec b) q', hd =>
      Ctx.certain_at (hc b) (fun l hl => hroot l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
        (fun l hl => hpos l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩)) (hwf.decision b) q' hd
  | _, _, .ambiguity ι hc, hroot, _, hwf, .here, _ => Ctx.certain_eq ε (.ambiguity ι hc) hroot hwf
  | _, _, .ambiguity ι hc, hroot, hpos, hwf, .cons (.amb i) q', hd =>
      Ctx.certain_at (hc i) (fun l hl => hroot l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (fun l hl => hpos l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩)) (hwf.ambiguity i) q' hd
  | _, _, .chance ι p hc, hroot, _, hwf, .here, _ => Ctx.certain_eq ε (.chance ι p hc) hroot hwf
  | _, _, .chance ι p hc, hroot, hpos, hwf, .cons (.chn i) q', hd =>
      Ctx.certain_at (hc i) (fun l hl => hroot l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (fun l hl => hpos l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩)) (hwf.chance.2.2 i) q' hd

end certain

/-! ### Labels along the back map -/

/-- the back map preserves labels of decision positions, if the local back maps do -/
theorem Ctx.back_label :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → ∀ (q' : Path t') (y : S.Y),
        q'.subtree.label? = some y → (bk l q').subtree.label? = some y) →
      ∀ (q' : Path T') (y : S.Y), q'.subtree.label? = some y →
        (h.back bk q').subtree.label? = some y
  | _, _, .outcome _, _, .here, _, hy => hy
  | _, _, .here l, hl, q', y, hy => hl l List.mem_cons_self q' y hy
  | _, _, .decision _ _, _, .here, _, hy => hy
  | _, _, .decision _ hc, hl, .cons (.dec b) q', y, hy =>
      Ctx.back_label (hc b) (fun l hl' => hl l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl'⟩)) q' y hy
  | _, _, .ambiguity _ _, _, .here, _, hy => hy
  | _, _, .ambiguity _ hc, hl, .cons (.amb i) q', y, hy =>
      Ctx.back_label (hc i) (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) q' y hy
  | _, _, .chance _ _ _, _, .here, _, hy => hy
  | _, _, .chance _ _ hc, hl, .cons (.chn i) q', y, hy =>
      Ctx.back_label (hc i) (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) q' y hy

/-- every decision position of the old tree whose label satisfies `P` is the image of a
decision position of the new tree with the same label, if this holds locally -/
theorem Ctx.back_surj (P : S.Y → Prop) :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → ∀ (q : Path t) (y : S.Y), P y →
        q.subtree.label? = some y → ∃ q' : Path t', bk l q' = q ∧ q'.subtree.label? = some y) →
      ∀ (q : Path T) (y : S.Y), P y → q.subtree.label? = some y →
        ∃ q' : Path T', h.back bk q' = q ∧ q'.subtree.label? = some y
  | _, _, .outcome _, _, .here, _, _, hy => by simp [GTree.label?] at hy
  | _, _, .here l, hl, q, y, hP, hy => hl l List.mem_cons_self q y hP hy
  | _, _, .decision _ _, _, .here, _, _, hy => ⟨.here, rfl, hy⟩
  | _, _, .decision _ hc, hl, .cons (.dec b) q, y, hP, hy =>
      let ⟨q', hq', hy'⟩ := Ctx.back_surj P (hc b)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl'⟩)) q y hP hy
      ⟨.cons (.dec b) q', congrArg _ hq', hy'⟩
  | _, _, .ambiguity _ _, _, .here, _, _, hy => by simp [GTree.label?] at hy
  | _, _, .ambiguity _ hc, hl, .cons (.amb i) q, y, hP, hy =>
      let ⟨q', hq', hy'⟩ := Ctx.back_surj P (hc i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) q y hP hy
      ⟨.cons (.amb i) q', congrArg _ hq', hy'⟩
  | _, _, .chance _ _ _, _, .here, _, _, hy => by simp [GTree.label?] at hy
  | _, _, .chance _ _ hc, hl, .cons (.chn i) q, y, hP, hy =>
      let ⟨q', hq', hy'⟩ := Ctx.back_surj P (hc i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) q y hP hy
      ⟨.cons (.chn i) q', congrArg _ hq', hy'⟩

end positions

/-! ### Classes of the owner-information model along a back map -/

section classes
variable {ag : OwnerMap S I} {G : Group I} {ε : Event O} [DecidablePred ε]
variable {T T' : GTree S O K} (f : Path T' → Path T)

theorem clsDom_ownerInfo {M : S.Y → Prop}
    (hpos : ∀ q' : Path T', q'.subtree.isDecision = true → DomM ag G ε M (f q').subtree q'.subtree)
    (hlab : ∀ (q' : Path T') (y : S.Y), q'.subtree.label? = some y → (f q').subtree.label? = some y)
    (p' : Path T') {y : S.Y} (hp' : p'.subtree.label? = some y) :
    ClsDom ag G ε ownerInfo M T (f p') T' p' := fun q' hq' =>
  ⟨f q', (ownerInfo_mem_cls ag G (hlab p' y hp') (f q')).2
    (hlab q' y ((ownerInfo_mem_cls ag G hp' q').1 hq')),
    hpos q' (GTree.isDecision_of_label ((ownerInfo_mem_cls ag G hp' q').1 hq'))⟩

theorem clsDom_ownerInfo' {M : S.Y → Prop}
    (hpos : ∀ q' : Path T', q'.subtree.isDecision = true → DomM ag G ε M q'.subtree (f q').subtree)
    (hlab : ∀ (q' : Path T') (y : S.Y), q'.subtree.label? = some y → (f q').subtree.label? = some y)
    (hsurj : ∀ (q : Path T) (y : S.Y), Occ y T' → q.subtree.label? = some y →
      ∃ q' : Path T', f q' = q ∧ q'.subtree.label? = some y)
    (p' : Path T') {y : S.Y} (hp' : p'.subtree.label? = some y) :
    ClsDom ag G ε ownerInfo M T' p' T (f p') := fun q hq => by
  obtain ⟨q', hq', hy'⟩ := hsurj q y ⟨p', hp'⟩ ((ownerInfo_mem_cls ag G (hlab p' y hp') q).1 hq)
  exact ⟨q', (ownerInfo_mem_cls ag G hp' q').2 hy', hq' ▸ hpos q' (GTree.isDecision_of_label hy')⟩

end classes

/-! ### Correspondence of prefix lists -/

/-- `Corr Rl Z Z' l l'`: the lists `l` and `l'` correspond element-wise via `Rl`, except for
elements of `l` satisfying `Z` and elements of `l'` satisfying `Z'`, which may be skipped -/
inductive Corr {α β : Type} (Rl : α → β → Prop) (Z : α → Prop) (Z' : β → Prop) :
    List α → List β → Prop
  | nil : Corr Rl Z Z' [] []
  | keep {a b l l'} : Rl a b → Corr Rl Z Z' l l' → Corr Rl Z Z' (a :: l) (b :: l')
  | skip {a l l'} : Z a → Corr Rl Z Z' l l' → Corr Rl Z Z' (a :: l) l'
  | skip' {b l l'} : Z' b → Corr Rl Z Z' l l' → Corr Rl Z Z' l (b :: l')

namespace Corr

variable {α β α' β' : Type} {Rl : α → β → Prop} {Z : α → Prop} {Z' : β → Prop}

theorem sum_eq {F : α → K} {F' : β → K} {l : List α} {l' : List β} (h : Corr Rl Z Z' l l')
    (hK : ∀ a b, Rl a b → F a = F' b) (hZ : ∀ a, Z a → F a = 0) (hZ' : ∀ b, Z' b → F' b = 0) :
    (l.map F).sum = (l'.map F').sum := by
  induction h with
  | nil => rfl
  | keep hab _ ih => simp only [List.map_cons, List.sum_cons, hK _ _ hab, ih]
  | skip ha _ ih => simp only [List.map_cons, List.sum_cons, hZ _ ha, ih, zero_add]
  | skip' hb _ ih => simp only [List.map_cons, List.sum_cons, hZ' _ hb, ih, zero_add]

theorem map {Rl' : α' → β' → Prop} {Z₁ : α' → Prop} {Z₁' : β' → Prop} {l : List α} {l' : List β}
    (h : Corr Rl Z Z' l l') (f : α → α') (g : β → β') (hK : ∀ a b, Rl a b → Rl' (f a) (g b))
    (hZ : ∀ a, Z a → Z₁ (f a)) (hZ' : ∀ b, Z' b → Z₁' (g b)) :
    Corr Rl' Z₁ Z₁' (l.map f) (l'.map g) := by
  induction h with
  | nil => exact .nil
  | keep hab _ ih => exact .keep (hK _ _ hab) ih
  | skip ha _ ih => exact .skip (hZ _ ha) ih
  | skip' hb _ ih => exact .skip' (hZ' _ hb) ih

theorem refl_of_forall {l : List α} {Rl₀ : α → α → Prop} (h : ∀ a ∈ l, Rl₀ a a) :
    Corr Rl₀ Z (fun _ => False) l l := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact .keep (h a List.mem_cons_self) (ih fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

theorem mono {Rl' : α → β → Prop} {Z₁ : α → Prop} {Z₁' : β → Prop} {l : List α} {l' : List β}
    (h : Corr Rl Z Z' l l') (hK : ∀ a b, Rl a b → Rl' a b) (hZ : ∀ a, Z a → Z₁ a)
    (hZ' : ∀ b, Z' b → Z₁' b) : Corr Rl' Z₁ Z₁' l l' := by
  induction h with
  | nil => exact .nil
  | keep hab _ ih => exact .keep (hK _ _ hab) ih
  | skip ha _ ih => exact .skip (hZ _ ha) ih
  | skip' hb _ ih => exact .skip' (hZ' _ hb) ih

end Corr

section prefixes
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

/-- a prefix that contributes nothing to any path sum: not a decision of the group, or a
decision with a single available action -/
def ZeroPrefix {T : GTree S O K} (x : Σ q : Path T, Step q.subtree) : Prop :=
  x.1.subtree.isGdec ag G = false ∨
    ∃ (y : S.Y) (a : S.Act y), x.2.actAt = some ⟨y, a⟩ ∧ ∀ b : S.Act y, b = a

/-- a prefix of the new tree that is not a decision of the group -/
def ZeroPrefix' {T : GTree S O K} (x : Σ q : Path T, Step q.subtree) : Prop :=
  x.1.subtree.isGdec ag G = false

/-- the relation between corresponding prefixes of the old and the new tree: positions
correspond under `f`, the group-decision status and the actions agree, and the step targets
are related by `Kt` -/
def PrefixCorr {T T' : GTree S O K} (f : Path T' → Path T) (Kt : GTree S O K → GTree S O K → Prop)
    (x : Σ q : Path T, Step q.subtree) (x' : Σ q : Path T', Step q.subtree) : Prop :=
  x.1 = f x'.1 ∧ x.1.subtree.isGdec ag G = x'.1.subtree.isGdec ag G ∧
    x.2.actAt = x'.2.actAt ∧ Kt x.2.target x'.2.target

variable {L : GTree S O K → GTree S O K → Type}
  (bk : ∀ {t t' : GTree S O K}, L t t' → Path t' → Path t)

/-- the prefix lists along a derivation correspond, given the corresponding fact for each
local step and a relation `Kt` holding between the (well-formed) trees of all
sub-derivations -/
theorem Ctx.corr_prefixes (Kt : GTree S O K → GTree S O K → Prop) (M M' : S.Y → Prop) :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'),
      (∀ {t t'} (h₀ : Ctx (SigHom.id S) L t t'), (∀ x ∈ h₀.locals, x ∈ h.locals) → t.WF →
        UniqM M t → UniqM M' t' → Kt t t') →
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t → UniqM M' t' →
        ∀ q' : Path t', Corr (PrefixCorr ag G (bk l) Kt) (ZeroPrefix ag G) (ZeroPrefix' ag G)
          (bk l q').prefixes q'.prefixes) →
      T.WF → UniqM M T → UniqM M' T' →
      ∀ q' : Path T', Corr (PrefixCorr ag G (h.back bk) Kt) (ZeroPrefix ag G) (ZeroPrefix' ag G)
        (h.back bk q').prefixes q'.prefixes
  | _, _, .outcome _, _, _, _, _, _, .here => .nil
  | _, _, .here l, _, hl, hwf, hU, hU', q' => hl l List.mem_cons_self hwf hU hU' q'
  | _, _, .decision _ _, _, _, _, _, _, .here => .nil
  | _, _, .decision y hc, hKt, hl, hwf, hU, hU', .cons (.dec b) q' => by
      have ih := Ctx.corr_prefixes Kt M M' (hc b)
        (fun h₀ hsub => hKt h₀ fun x hx =>
          List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hsub x hx⟩)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl'⟩))
        (hwf.decision b) (hU.step (.dec b)) (hU'.step (.dec b)) q'
      refine .keep ⟨rfl, rfl, rfl, hKt (hc b) (fun x hx =>
        List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hx⟩) (hwf.decision b) (hU.step (.dec b))
        (hU'.step (.dec b))⟩ ?_
      refine ih.map _ _ (fun x x' hx => ?_) (fun x hx => hx) (fun x hx => hx)
      obtain ⟨h1, h2, h3, h4⟩ := hx
      exact ⟨congrArg _ h1, h2, h3, h4⟩
  | _, _, .ambiguity _ _, _, _, _, _, _, .here => .nil
  | _, _, .ambiguity ι hc, hKt, hl, hwf, hU, hU', .cons (.amb i) q' => by
      have ih := Ctx.corr_prefixes Kt M M' (hc i)
        (fun h₀ hsub => hKt h₀ fun x hx =>
          List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hsub x hx⟩)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩))
        (hwf.ambiguity i) (hU.step (.amb i)) (hU'.step (.amb i)) q'
      refine .keep ⟨rfl, rfl, rfl, hKt (hc i) (fun x hx =>
        List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hx⟩) (hwf.ambiguity i) (hU.step (.amb i))
        (hU'.step (.amb i))⟩ ?_
      refine ih.map _ _ (fun x x' hx => ?_) (fun x hx => hx) (fun x hx => hx)
      obtain ⟨h1, h2, h3, h4⟩ := hx
      exact ⟨congrArg _ h1, h2, h3, h4⟩
  | _, _, .chance _ _ _, _, _, _, _, _, .here => .nil
  | _, _, .chance ι p hc, hKt, hl, hwf, hU, hU', .cons (.chn i) q' => by
      have ih := Ctx.corr_prefixes Kt M M' (hc i)
        (fun h₀ hsub => hKt h₀ fun x hx =>
          List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hsub x hx⟩)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩))
        (hwf.chance.2.2 i) (hU.step (.chn i)) (hU'.step (.chn i)) q'
      refine .keep ⟨rfl, rfl, rfl, hKt (hc i) (fun x hx =>
        List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hx⟩) (hwf.chance.2.2 i) (hU.step (.chn i))
        (hU'.step (.chn i))⟩ ?_
      refine ih.map _ _ (fun x x' hx => ?_) (fun x hx => hx) (fun x hx => hx)
      obtain ⟨h1, h2, h3, h4⟩ := hx
      exact ⟨congrArg _ h1, h2, h3, h4⟩

/-- matching decision steps at corresponding positions have simulating targets -/
theorem Ctx.step_at (M M' : S.Y → Prop) :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t → DomM ag G ε M t t') →
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M' t' → DomM ag G ε M' t' t) →
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t → UniqM M' t' →
        ∀ (q' : Path t') (s' : Step q'.subtree) (s : Step (bk l q').subtree) (y : S.Y)
          (a : S.Act y), s.actAt = some ⟨y, a⟩ → s'.actAt = some ⟨y, a⟩ →
          DomM ag G ε M s.target s'.target ∧ DomM ag G ε M' s'.target s.target) →
      T.WF → UniqM M T → UniqM M' T' →
      ∀ (q' : Path T') (s' : Step q'.subtree) (s : Step (h.back bk q').subtree) (y : S.Y)
        (a : S.Act y), s.actAt = some ⟨y, a⟩ → s'.actAt = some ⟨y, a⟩ →
        DomM ag G ε M s.target s'.target ∧ DomM ag G ε M' s'.target s.target
  | _, _, .outcome _, _, _, _, _, _, _, .here, s', _, _, _, _, _ => by cases s'
  | _, _, .here l, _, _, hstep, hwf, hU, hU', q', s', s, y, a, hs, hs' =>
      hstep l List.mem_cons_self hwf hU hU' q' s' s y a hs hs'
  | _, _, .decision y₀ hc, hroot, hroot', _, hwf, hU, hU', .here, s', s, _, _, hs, hs' => by
      cases s' with
      | dec b' =>
        cases s with
        | dec b =>
          simp only [Step.actAt, Option.some.injEq, Sigma.mk.injEq] at hs hs'
          obtain ⟨rfl, hb⟩ := hs
          have hb' : b = b' := (eq_of_heq hb).trans (eq_of_heq hs'.2).symm
          subst hb'
          exact ⟨Ctx.domM M (hc b) (fun l hl => hroot l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
              (hwf.decision b) (hU.step (.dec b)),
            Ctx.domM' M' (hc b) (fun l hl => hroot' l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
              (hwf.decision b) (hU'.step (.dec b))⟩
  | _, _, .decision _ hc, hroot, hroot', hstep, hwf, hU, hU', .cons (.dec b) q', s', s, y, a, hs, hs' =>
      Ctx.step_at M M' (hc b) (fun l hl => hroot l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
        (fun l hl => hroot' l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
        (fun l hl => hstep l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
        (hwf.decision b) (hU.step (.dec b)) (hU'.step (.dec b)) q' s' s y a hs hs'
  | _, _, .ambiguity _ _, _, _, _, _, _, _, .here, s', _, _, _, _, hs' => by
      cases s'; simp [Step.actAt] at hs'
  | _, _, .ambiguity _ hc, hroot, hroot', hstep, hwf, hU, hU', .cons (.amb i) q', s', s, y, a, hs, hs' =>
      Ctx.step_at M M' (hc i) (fun l hl => hroot l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (fun l hl => hroot' l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (fun l hl => hstep l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (hwf.ambiguity i) (hU.step (.amb i)) (hU'.step (.amb i)) q' s' s y a hs hs'
  | _, _, .chance _ _ _, _, _, _, _, _, _, .here, s', _, _, _, _, hs' => by
      cases s'; simp [Step.actAt] at hs'
  | _, _, .chance _ _ hc, hroot, hroot', hstep, hwf, hU, hU', .cons (.chn i) q', s', s, y, a, hs, hs' =>
      Ctx.step_at M M' (hc i) (fun l hl => hroot l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (fun l hl => hroot' l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (fun l hl => hstep l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (hwf.chance.2.2 i) (hU.step (.chn i)) (hU'.step (.chn i)) q' s' s y a hs hs'

/-- scenario-wise class simulation in the converse direction, lifted from local facts: a
scenario at the image of a labelled position of the new tree is matched by a scenario at
some position of the new tree with the same label -/
theorem Ctx.clsSim_at' (M' : S.Y → Prop) :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M' t' → DomM ag G ε M' t' t) →
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M' t' →
        ∀ (q' : Path t') (y : S.Y), q'.subtree.label? = some y →
          ∀ (τ : Profile S) (r : Res (bk l q').subtree), ∃ q₂ : Path t', q₂.subtree.label? = some y ∧
            ∃ (τ' : Profile S) (r' : Res q₂.subtree), (∀ y, τ' y ≠ τ y → M' y ∧ Occ y q₂.subtree) ∧
              ∀ σ, like ag G ε σ τ' q₂.subtree r' = like ag G ε σ τ (bk l q').subtree r) →
      T.WF → UniqM M' T' →
      ∀ (q' : Path T') (y : S.Y), q'.subtree.label? = some y →
        ∀ (τ : Profile S) (r : Res (h.back bk q').subtree), ∃ q₂ : Path T', q₂.subtree.label? = some y ∧
          ∃ (τ' : Profile S) (r' : Res q₂.subtree), (∀ y, τ' y ≠ τ y → M' y ∧ Occ y q₂.subtree) ∧
            ∀ σ, like ag G ε σ τ' q₂.subtree r' = like ag G ε σ τ (h.back bk q').subtree r
  | _, _, .outcome _, _, _, _, _, .here, _, hy, _, _ => by simp [GTree.label?] at hy
  | _, _, .here l, _, hloc, hwf, hU', q', y, hy, τ, r => hloc l List.mem_cons_self hwf hU' q' y hy τ r
  | _, _, .decision y₀ hc, hroot', _, hwf, hU', .here, y, hy, τ, r =>
      let ⟨τ', r', hτ, hl⟩ := Ctx.domM' M' (.decision y₀ hc) hroot' hwf hU' τ r
      ⟨.here, hy, τ', r', hτ, hl⟩
  | _, _, .decision _ hc, hroot', hloc, hwf, hU', .cons (.dec b) q', y, hy, τ, r =>
      let ⟨q₂, hq₂, τ', r', hτ, hl⟩ := Ctx.clsSim_at' M' (hc b)
        (fun l hl => hroot' l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
        (fun l hl => hloc l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
        (hwf.decision b) (hU'.step (.dec b)) q' y hy τ r
      ⟨.cons (.dec b) q₂, hq₂, τ', r', fun y hy => let ⟨h1, h2⟩ := hτ y hy; ⟨h1, h2⟩, hl⟩
  | _, _, .ambiguity _ _, _, _, _, _, .here, _, hy, _, _ => by simp [GTree.label?] at hy
  | _, _, .ambiguity _ hc, hroot', hloc, hwf, hU', .cons (.amb i) q', y, hy, τ, r =>
      let ⟨q₂, hq₂, τ', r', hτ, hl⟩ := Ctx.clsSim_at' M' (hc i)
        (fun l hl => hroot' l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (fun l hl => hloc l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (hwf.ambiguity i) (hU'.step (.amb i)) q' y hy τ r
      ⟨.cons (.amb i) q₂, hq₂, τ', r', fun y hy => let ⟨h1, h2⟩ := hτ y hy; ⟨h1, h2⟩, hl⟩
  | _, _, .chance _ _ _, _, _, _, _, .here, _, hy, _, _ => by simp [GTree.label?] at hy
  | _, _, .chance _ _ hc, hroot', hloc, hwf, hU', .cons (.chn i) q', y, hy, τ, r =>
      let ⟨q₂, hq₂, τ', r', hτ, hl⟩ := Ctx.clsSim_at' M' (hc i)
        (fun l hl => hroot' l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (fun l hl => hloc l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (hwf.chance.2.2 i) (hU'.step (.chn i)) q' y hy τ r
      ⟨.cons (.chn i) q₂, hq₂, τ', r', fun y hy => let ⟨h1, h2⟩ := hτ y hy; ⟨h1, h2⟩, hl⟩

end prefixes


/-! ### Steps with a single available action contribute nothing -/

theorem lmax_zero {α : Type} (l : List α) : lmax (fun _ : α => (0 : K)) l = 0 := by
  cases l with
  | nil => rfl
  | cons a l =>
    simp only [lmax]
    induction l with
    | nil => rfl
    | cons b l ih => simp [List.foldr_cons, ih]

theorem GTree.label?_of_isDecision {t : GTree S O K} (h : t.isDecision = true) :
    ∃ y, t.label? = some y := by
  cases t <;> simp_all [GTree.isDecision, GTree.label?]

theorem Step.eq_of_actAt_some {t : GTree S O K} {s s' : Step t} {x : Σ y : S.Y, S.Act y}
    (h : s.actAt = some x) (h' : s'.actAt = some x) : s = s' := by
  cases s with
  | dec a =>
    cases s' with
    | dec a' =>
      simp only [Step.actAt, Option.some.injEq] at h h'
      rw [← h'] at h
      cases eq_of_heq (Sigma.mk.inj h).2
      rfl
  | amb _ => simp [Step.actAt] at h
  | chn _ => simp [Step.actAt] at h

theorem Step.exists_actAt_of_isGdec {ag : OwnerMap S I} {G : Group I} {t : GTree S O K}
    (h : t.isGdec ag G = true) (s : Step t) : ∃ (y : S.Y) (a : S.Act y), s.actAt = some ⟨y, a⟩ := by
  cases s with
  | dec a => exact ⟨_, a, rfl⟩
  | amb _ => simp [GTree.isGdec] at h
  | chn _ => simp [GTree.isGdec] at h

section zero
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem rmin_decision_proj {y : S.Y} {child : S.Act y → GTree S O K} (a : S.Act y)
    (f : Res (child a) → K) :
    rmin (GTree.decision y child) (fun r => f (r a)) = rmin (child a) f := by
  apply le_antisymm
  · obtain ⟨r, hr⟩ := exists_rmin_eq f
    rw [hr]
    exact (rmin_le _ (Res.extendDec a r)).trans (by rw [Res.extendDec_self])
  · exact le_rmin fun r => rmin_le f (r a)

theorem gammaT_decision_of_forall_eq {y : S.Y} {child : S.Act y → GTree S O K} (a : S.Act y)
    (h : ∀ b : S.Act y, b = a) : gammaT ag G ε (.decision y child) = gammaT ag G ε (child a) := by
  unfold gammaT
  refine pmin_congr fun σ => pmin_congr fun τ => ?_
  rw [← rmin_decision_proj a]
  refine rmin_congr fun r => ?_
  simp only [like]
  rw [h (if ag y ∈ G then σ y else τ y)]

variable {IM : InfoModel I S O K} {T : GTree S O K}

theorem muActDec_eq_mu_of_forall_eq (p : Path T) {y : S.Y} (a : S.Act y) (h : ∀ b : S.Act y, b = a) :
    muActDec IM ag G ε T p y a = mu IM ag G ε T p :=
  pmin_congr fun σ => by rw [Function.update_eq_self_iff.2 (h (σ y)).symm]

theorem rhoDec_eq_zero_of_forall_eq (p : Path T) {y : S.Y} (a : S.Act y) (h : ∀ b : S.Act y, b = a) :
    rhoDec IM ag G ε T p y a = 0 := by
  unfold rhoDec
  have h1 : ∀ τ r, (cmax IM ag G T p fun q =>
      (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) -
        (pmin fun σ => likeAt ag G ε σ τ T r q)) = 0 := fun τ r => by
    rw [cmax_congr IM ag G (g := fun _ => 0) fun q _ => by
      rw [pmin_congr fun σ => by rw [Function.update_eq_self_iff.2 (h (σ y)).symm], sub_self]]
    exact lmax_zero _
  have h2 : ∀ τ, (rmax T fun r => cmax IM ag G T p fun q =>
      (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) -
        (pmin fun σ => likeAt ag G ε σ τ T r q)) = 0 := fun τ => by
    rw [rmax_congr fun r => h1 τ r]
    exact lmax_zero _
  rw [pmax_congr h2]
  exact lmax_zero _

/-- a step of a decision node with a single action satisfies `ZeroPrefix`'s second clause -/
theorem single_of_zeroPrefix {p : Path T} {s : Step p.subtree}
    (h : ∃ (y : S.Y) (a : S.Act y), s.actAt = some ⟨y, a⟩ ∧ ∀ b : S.Act y, b = a) :
    ∀ (y : S.Y) (a : S.Act y), s.actAt = some ⟨y, a⟩ → ∀ b : S.Act y, b = a := by
  obtain ⟨y, a, hs, hall⟩ := h
  intro y' a' hs'
  rw [hs] at hs'
  obtain ⟨rfl, ha⟩ := Sigma.mk.inj (Option.some.inj hs')
  rw [← eq_of_heq ha]
  exact hall

theorem dgamma_eq_zero_of_single {p : Path T} {s : Step p.subtree}
    (h : ∃ (y : S.Y) (a : S.Act y), s.actAt = some ⟨y, a⟩ ∧ ∀ b : S.Act y, b = a) :
    dgamma ag G ε T p s = 0 := by
  have h' := single_of_zeroPrefix h
  obtain ⟨y, a, hs, -⟩ := h
  unfold dgamma dgammaT
  revert h' hs
  generalize p.subtree = t at s
  intro h' hs
  cases s with
  | dec a' =>
    rw [gammaT_decision_of_forall_eq ag G ε a' (h' _ a' rfl)]
    exact sub_self _
  | amb _ => simp [Step.actAt] at hs
  | chn _ => simp [Step.actAt] at hs

theorem dmu_eq_zero_of_single (p : Path T) (s : Step p.subtree)
    (h : ∀ (y : S.Y) (a : S.Act y), s.actAt = some ⟨y, a⟩ → ∀ b : S.Act y, b = a) :
    dmu IM ag G ε T p s = 0 := by
  unfold dmu muAct
  cases hs : s.actAt with
  | none => exact sub_self _
  | some ya =>
    obtain ⟨y, a⟩ := ya
    simp only
    rw [muActDec_eq_mu_of_forall_eq ag G ε p a (h y a hs)]
    exact sub_self _

theorem rho_eq_zero_of_single (p : Path T) (s : Step p.subtree)
    (h : ∀ (y : S.Y) (a : S.Act y), s.actAt = some ⟨y, a⟩ → ∀ b : S.Act y, b = a) :
    rho IM ag G ε T p s = 0 := by
  unfold rho
  cases hs : s.actAt with
  | none => rfl
  | some ya =>
    obtain ⟨y, a⟩ := ya
    exact rhoDec_eq_zero_of_forall_eq ag G ε p a (h y a hs)

theorem drho_eq_zero_of_single (p : Path T) (s : Step p.subtree)
    (h : ∀ (y : S.Y) (a : S.Act y), s.actAt = some ⟨y, a⟩ → ∀ b : S.Act y, b = a) :
    drho IM ag G ε T p s = 0 := by
  unfold drho
  have h0 := rho_eq_zero_of_single ag G ε (IM := IM) p s h
  have h1 := rhoMin_le IM ag G ε p s
  have h2 := rhoMin_nonneg IM ag G ε p
  rw [h0] at h1 ⊢
  linarith

end zero

/-! ### Forward responsibility only depends on the actions -/

/-- version of `stepMax_eq_lmax_act` for a fixed label -/
theorem stepMax_eq_lmax_act' {T : GTree S O K} (Δ : (q : Path T) → Step q.subtree → K)
    (p : Path T) {y : S.Y} (F : S.Act y → K) (hp : p.subtree.label? = some y)
    (hΔ : ∀ (s : Step p.subtree) (a : S.Act y), s.actAt = some ⟨y, a⟩ → Δ p s = F a) :
    stepMax T Δ p = lmax F (S.act y).elems := by
  obtain ⟨s₀, -⟩ := GTree.exists_step_of_label hp (S.act y).default
  unfold stepMax
  rw [lmax_eq_iff _ (List.ne_nil_of_mem (Step.mem_all s₀))]
  constructor
  · intro s _
    cases h : s.actAt with
    | none =>
      exfalso
      have := Step.label_of_actAt_none s h
      rw [hp] at this
      exact Option.some_ne_none y this
    | some ya =>
      obtain ⟨y', a⟩ := ya
      have hy : y' = y := by
        have h1 := Step.label_of_actAt s h
        rw [hp] at h1
        exact (Option.some.inj h1).symm
      subst hy
      rw [hΔ s a h]
      exact le_lmax _ (Ix.mem_elems _ a)
  · obtain ⟨a, -, ha⟩ := exists_lmax_eq F (Ix.elems_ne_nil _)
    obtain ⟨s, hs⟩ := GTree.exists_step_of_label hp a
    exact ⟨s, Step.mem_all _, by rw [hΔ s a hs, ha]⟩

theorem stepMax_congr_dec {T T' : GTree S O K} (Δ : (q : Path T) → Step q.subtree → K)
    (Δ' : (q : Path T') → Step q.subtree → K) (p : Path T) (p' : Path T') {y : S.Y}
    (hp : p.subtree.label? = some y) (hp' : p'.subtree.label? = some y)
    (hΔ : ∀ (s : Step p.subtree) (s' : Step p'.subtree) (a : S.Act y), s.actAt = some ⟨y, a⟩ →
      s'.actAt = some ⟨y, a⟩ → Δ p s = Δ' p' s') :
    stepMax T Δ p = stepMax T' Δ' p' := by
  choose sT hsT using fun a => GTree.exists_step_of_label hp a
  rw [stepMax_eq_lmax_act' Δ p (fun a => Δ p (sT a)) hp
      (fun s a hs => congrArg (Δ p) (Step.eq_of_actAt_some hs (hsT a))),
    stepMax_eq_lmax_act' Δ' p' (fun a => Δ p (sT a)) hp'
      (fun s' a hs' => (hΔ (sT a) s' a (hsT a) hs').symm)]

/-! ### The invariance theorems for the value-based variants -/

section master
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

/-- the data needed for the invariance of `R¹` under a position map `f : Path T' → Path T`
(from the new tree to the old one) -/
structure SimSpec_lbods {T T' : GTree S O K} (f : Path T' → Path T) (M M' : S.Y → Prop) : Prop where
  pos : ∀ q' : Path T', q'.subtree.isDecision = true → DomM ag G ε M (f q').subtree q'.subtree
  pos' : ∀ q' : Path T', q'.subtree.isDecision = true → DomM ag G ε M' q'.subtree (f q').subtree
  lab : ∀ (q' : Path T') (y : S.Y), q'.subtree.label? = some y → (f q').subtree.label? = some y
  corr : ∀ q' : Path T',
    Corr (PrefixCorr ag G f fun t t' => DomM ag G ε M t t' ∧ DomM ag G ε M' t' t)
      (ZeroPrefix ag G) (ZeroPrefix' ag G) (f q').prefixes q'.prefixes
  step : ∀ (q' : Path T') (s' : Step q'.subtree) (s : Step (f q').subtree) (y : S.Y) (a : S.Act y),
    s.actAt = some ⟨y, a⟩ → s'.actAt = some ⟨y, a⟩ →
      DomM ag G ε M s.target s'.target ∧ DomM ag G ε M' s'.target s.target

/-- the data needed for the invariance of `R²`–`R⁴` (owner-information model) -/
structure SimSpecIM {T T' : GTree S O K} (f : Path T' → Path T) (M M' : S.Y → Prop) : Prop where
  cls : ∀ (q' : Path T') (y : S.Y), q'.subtree.label? = some y →
    ClsSim ag G ε ownerInfo M T (f q') T' q' ∧ ClsSim ag G ε ownerInfo M' T' q' T (f q')
  lab : ∀ (q' : Path T') (y : S.Y), q'.subtree.label? = some y → (f q').subtree.label? = some y
  corr : ∀ q' : Path T', Corr (PrefixCorr ag G f fun _ _ => True)
    (ZeroPrefix ag G) (ZeroPrefix' ag G) (f q').prefixes q'.prefixes

/-- the data needed for the invariance of `R⁰` -/
structure SimSpec_clbodm {T T' : GTree S O K} (f : Path T' → Path T) : Prop where
  pos : ∀ q' : Path T', q'.subtree.isDecision = true →
    (f q').subtree.certain ε = q'.subtree.certain ε
  corr : ∀ q' : Path T', Corr (PrefixCorr ag G f fun t t' => t.certain ε = t'.certain ε)
    (ZeroPrefix ag G) (ZeroPrefix' ag G) (f q').prefixes q'.prefixes

variable {ag G ε} {T T' : GTree S O K} {f : Path T' → Path T} {M M' : S.Y → Prop}

theorem SimSpec_lbods.gammaT_eq (hs : SimSpec_lbods ag G ε f M M') (q' : Path T')
    (hd : q'.subtree.isDecision = true) :
    gammaT ag G ε q'.subtree = gammaT ag G ε (f q').subtree :=
  (gammaT_eq_of_domM (hs.pos q' hd) (hs.pos' q' hd)).symm

theorem SimSpec_lbods.Rb_lbods_eq (hs : SimSpec_lbods ag G ε f M M') (q' : Path T') :
    Rb_lbods ag G ε T' q' = Rb_lbods ag G ε T (f q') := by
  unfold Rb_lbods pathSum
  refine ((hs.corr q').sum_eq ?_ ?_ ?_).symm
  · rintro ⟨x1, x2⟩ ⟨x1', x2'⟩ ⟨h1, h2, -, hd, hd'⟩
    simp only at h1 h2 hd hd'
    subst h1
    simp only [h2]
    split_ifs with hg
    · unfold dgamma dgammaT
      obtain ⟨y, child, hx, -⟩ := (GTree.isGdec_eq_true_iff ag G _).1 hg
      rw [gammaT_eq_of_domM hd hd', hs.gammaT_eq x1' (by rw [hx]; rfl)]
    · rfl
  · rintro ⟨x1, x2⟩ (h | h)
    · simp [h]
    · simp only
      split_ifs
      · exact dgamma_eq_zero_of_single ag G ε h
      · rfl
  · rintro ⟨x1, x2⟩ h
    simp [ZeroPrefix'] at h
    simp [h]

theorem SimSpec_lbods.Rf_lbods_eq (hs : SimSpec_lbods ag G ε f M M') (q' : Path T') (hq' : q'.subtree.isDecision = true) :
    Rf_lbods ag G ε T' q' = Rf_lbods ag G ε T (f q') := by
  obtain ⟨y, hy⟩ := GTree.label?_of_isDecision hq'
  unfold Rf_lbods
  refine (stepMax_congr_dec _ _ (f q') q' (hs.lab q' y hy) hy fun s s' a hs1 hs2 => ?_).symm
  unfold dgamma dgammaT
  obtain ⟨hd, hd'⟩ := hs.step q' s' s y a hs1 hs2
  rw [gammaT_eq_of_domM hd hd', hs.gammaT_eq q' hq']

theorem SimSpecIM.mu_eq (hs : SimSpecIM ag G ε f M M') (q' : Path T') {y : S.Y}
    (hq' : q'.subtree.label? = some y) :
    mu ownerInfo ag G ε T' q' = mu ownerInfo ag G ε T (f q') :=
  mu_eq_of_clsDom (hs.cls q' y hq').1 (hs.cls q' y hq').2

theorem SimSpecIM.muActDec_eq (hs : SimSpecIM ag G ε f M M') (q' : Path T') {y : S.Y}
    (hq' : q'.subtree.label? = some y) (y' : S.Y) (a : S.Act y') :
    muActDec ownerInfo ag G ε T' q' y' a = muActDec ownerInfo ag G ε T (f q') y' a :=
  muActDec_eq_of_clsDom (hs.cls q' y hq').1 (hs.cls q' y hq').2 y' a

theorem SimSpecIM.rhoDec_eq (hs : SimSpecIM ag G ε f M M') (q' : Path T') {y : S.Y}
    (hq' : q'.subtree.label? = some y) (y' : S.Y) (a : S.Act y') :
    rhoDec ownerInfo ag G ε T' q' y' a = rhoDec ownerInfo ag G ε T (f q') y' a :=
  rhoDec_eq_of_clsDom (hs.cls q' y hq').1 (hs.cls q' y hq').2 y' a

theorem SimSpecIM.rhoMin_eq (hs : SimSpecIM ag G ε f M M') (q' : Path T') {y : S.Y}
    (hq' : q'.subtree.label? = some y) :
    rhoMin ownerInfo ag G ε T' q' = rhoMin ownerInfo ag G ε T (f q') := by
  rw [rhoMin_eq_lmin ag G ε q' hq', rhoMin_eq_lmin ag G ε (f q') (hs.lab q' y hq')]
  exact lmin_congr _ fun a _ => hs.rhoDec_eq q' hq' y a

theorem SimSpecIM.influence_eq (hs : SimSpecIM ag G ε f M M') (q' : Path T') {y : S.Y}
    (hq' : q'.subtree.label? = some y) :
    influence ownerInfo ag G ε T' q' = influence ownerInfo ag G ε T (f q') :=
  influence_eq_of_clsDom (hs.cls q' y hq').1 (hs.cls q' y hq').2

/-- the group-decision prefixes of the new tree carry decision steps -/
theorem SimSpecIM.pathSum_eq (hs : SimSpecIM ag G ε f M M')
    (Δ : (q : Path T) → Step q.subtree → K) (Δ' : (q : Path T') → Step q.subtree → K)
    (hΔ : ∀ (q' : Path T') (s : Step (f q').subtree) (s' : Step q'.subtree) (y : S.Y) (a : S.Act y),
      q'.subtree.isGdec ag G = true → s.actAt = some ⟨y, a⟩ → s'.actAt = some ⟨y, a⟩ →
        Δ (f q') s = Δ' q' s')
    (hZ : ∀ (q : Path T) (s : Step q.subtree),
      (∀ (y : S.Y) (a : S.Act y), s.actAt = some ⟨y, a⟩ → ∀ b : S.Act y, b = a) → Δ q s = 0)
    (q' : Path T') : pathSum ag G T' Δ' q' = pathSum ag G T Δ (f q') := by
  unfold pathSum
  refine ((hs.corr q').sum_eq ?_ ?_ ?_).symm
  · rintro ⟨x1, x2⟩ ⟨x1', x2'⟩ ⟨h1, h2, h3, -⟩
    simp only at h1 h2 h3
    subst h1
    simp only [h2]
    split_ifs with hg
    · obtain ⟨y, a, ha⟩ := Step.exists_actAt_of_isGdec hg x2'
      exact hΔ x1' x2 x2' y a hg (h3.trans ha) ha
    · rfl
  · rintro ⟨x1, x2⟩ (h | h)
    · simp [h]
    · simp only
      split_ifs
      · exact hZ x1 x2 (single_of_zeroPrefix h)
      · rfl
  · rintro ⟨x1, x2⟩ h
    simp [ZeroPrefix'] at h
    simp [h]

theorem SimSpecIM.Rb_quwods_eq (hs : SimSpecIM ag G ε f M M') (q' : Path T') :
    Rb_quwods ownerInfo ag G ε T' q' = Rb_quwods ownerInfo ag G ε T (f q') := by
  unfold Rb_quwods
  refine hs.pathSum_eq _ _ (fun q' s s' y a _ hs1 hs2 => ?_)
    (fun q s h => dmu_eq_zero_of_single ag G ε q s h) q'
  have hy := Step.label_of_actAt s' hs2
  unfold dmu muAct
  rw [hs1, hs2]
  simp only
  rw [hs.muActDec_eq q' hy y a, hs.mu_eq q' hy]

theorem SimSpecIM.Rb_odquws_eq (hs : SimSpecIM ag G ε f M M') (q' : Path T') :
    Rb_odquws ownerInfo ag G ε T' q' = Rb_odquws ownerInfo ag G ε T (f q') := by
  unfold Rb_odquws
  refine hs.pathSum_eq _ _ (fun q' s s' y a _ hs1 hs2 => ?_)
    (fun q s h => rho_eq_zero_of_single ag G ε q s h) q'
  have hy := Step.label_of_actAt s' hs2
  unfold rho
  rw [hs1, hs2]
  simp only
  rw [hs.rhoDec_eq q' hy y a]

theorem SimSpecIM.Rb_odquwns_eq (hs : SimSpecIM ag G ε f M M') (q' : Path T') :
    Rb_odquwns ownerInfo ag G ε T' q' = Rb_odquwns ownerInfo ag G ε T (f q') := by
  unfold Rb_odquwns
  refine hs.pathSum_eq _ _ (fun q' s s' y a _ hs1 hs2 => ?_)
    (fun q s h => drho_eq_zero_of_single ag G ε q s h) q'
  have hy := Step.label_of_actAt s' hs2
  unfold drho rho
  rw [hs1, hs2]
  simp only
  rw [hs.rhoDec_eq q' hy y a, hs.rhoMin_eq q' hy]

theorem SimSpecIM.Rf_quwods_eq (hs : SimSpecIM ag G ε f M M') (q' : Path T')
    (hq' : q'.subtree.isDecision = true) :
    Rf_quwods ownerInfo ag G ε T' q' = Rf_quwods ownerInfo ag G ε T (f q') := by
  obtain ⟨y, hy⟩ := GTree.label?_of_isDecision hq'
  rw [Rf_quwods_eq_lmax ag G ε q' hy, Rf_quwods_eq_lmax ag G ε (f q') (hs.lab q' y hy)]
  exact lmax_congr _ fun a _ => by rw [hs.muActDec_eq q' hy y a, hs.mu_eq q' hy]

theorem SimSpecIM.Rf_odquws_eq (hs : SimSpecIM ag G ε f M M') (q' : Path T')
    (hq' : q'.subtree.isDecision = true) :
    Rf_odquws ownerInfo ag G ε T' q' = Rf_odquws ownerInfo ag G ε T (f q') := by
  obtain ⟨y, hy⟩ := GTree.label?_of_isDecision hq'
  exact hs.influence_eq q' hy

theorem SimSpecIM.Rf_odquwns_eq (hs : SimSpecIM ag G ε f M M') (q' : Path T')
    (hq' : q'.subtree.isDecision = true) :
    Rf_odquwns ownerInfo ag G ε T' q' = Rf_odquwns ownerInfo ag G ε T (f q') := by
  obtain ⟨y, hy⟩ := GTree.label?_of_isDecision hq'
  rw [Rf_odquwns_eq_lmax ag G ε q' hy, Rf_odquwns_eq_lmax ag G ε (f q') (hs.lab q' y hy)]
  exact lmax_congr _ fun a _ => by rw [hs.rhoDec_eq q' hy y a, hs.rhoMin_eq q' hy]

theorem Corr.any_eq {α β : Type} {Rl : α → β → Prop} {Z : α → Prop} {Z' : β → Prop}
    {F : α → Bool} {F' : β → Bool} {l : List α} {l' : List β} (h : Corr Rl Z Z' l l')
    (hK : ∀ a b, Rl a b → F a = F' b) (hZ : ∀ a, Z a → F a = false)
    (hZ' : ∀ b, Z' b → F' b = false) : l.any F = l'.any F' := by
  induction h with
  | nil => rfl
  | keep hab _ ih => simp only [List.any_cons, hK _ _ hab, ih]
  | skip ha _ ih => simp only [List.any_cons, hZ _ ha, ih, Bool.false_or]
  | skip' hb _ ih => simp only [List.any_cons, hZ' _ hb, ih, Bool.false_or]

theorem GTree.certain_decision_of_forall_eq {y : S.Y} {child : S.Act y → GTree S O K} (a : S.Act y)
    (h : ∀ b : S.Act y, b = a) :
    (GTree.decision y child).certain ε = (child a).certain ε := by
  simp only [GTree.certain]
  rw [Bool.eq_iff_iff, List.all_eq_true]
  constructor
  · intro hall; exact hall a (Ix.mem_elems _ a)
  · intro ha b _; rw [h b]; exact ha

theorem Step.rb0_term_eq_false_of_single {t : GTree S O K} (s : Step t) {y : S.Y} {a : S.Act y}
    (hx : s.actAt = some ⟨y, a⟩) (hall : ∀ b : S.Act y, b = a) :
    (t.isGdec ag G && s.target.certain ε && !t.certain ε) = false := by
  cases s with
  | dec a' =>
    simp only [Step.actAt, Option.some.injEq, Sigma.mk.injEq] at hx
    obtain ⟨rfl, hx⟩ := hx
    rw [← eq_of_heq hx] at hall
    simp [Step.target, GTree.certain_decision_of_forall_eq (ε := ε) a' hall]
  | amb _ => simp [Step.actAt] at hx
  | chn _ => simp [Step.actAt] at hx

theorem SimSpec_clbodm.Rb_clbodm_eq {f : Path T' → Path T} (hs : SimSpec_clbodm ag G ε f) (q' : Path T') :
    Rb_clbodm ag G ε T' q' = Rb_clbodm ag G ε T (f q') := by
  unfold Rb_clbodm
  rw [(hs.corr q').any_eq ?_ ?_ ?_]
  · rintro ⟨x1, x2⟩ ⟨x1', x2'⟩ ⟨h1, h2, -, hc⟩
    simp only at h1 h2 hc
    subst h1
    simp only [h2, hc]
    by_cases hg : x1'.subtree.isGdec ag G = true
    · obtain ⟨y, child, hx, -⟩ := (GTree.isGdec_eq_true_iff ag G _).1 hg
      rw [hs.pos x1' (by rw [hx]; rfl)]
    · simp only [Bool.not_eq_true] at hg
      simp [hg]
  · rintro ⟨x1, x2⟩ (h | h)
    · simp [h]
    · obtain ⟨y, a, hx, hall⟩ := h
      exact Step.rb0_term_eq_false_of_single x2 hx hall
  · rintro ⟨x1, x2⟩ h
    simp only [ZeroPrefix'] at h
    simp [h]

end master


/-! ### Assembling a specification from local facts -/

section assembly
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
variable (L : GTree S O K → GTree S O K → Type)
  (bk : ∀ {t t' : GTree S O K}, L t t' → Path t' → Path t)

/-- the local obligations of a signature-preserving rewrite `L` (with back map `bk`), for
local steps satisfying `Good`, sufficient for the invariance of `R¹` -/
structure LocalSpec_lbods (M M' : S.Y → Prop) (Good : ∀ {t t' : GTree S O K}, L t t' → Prop) : Prop where
  root : ∀ {t t'} (l : L t t'), Good l → t.WF → UniqM M t → DomM ag G ε M t t'
  root' : ∀ {t t'} (l : L t t'), Good l → t.WF → UniqM M' t' → DomM ag G ε M' t' t
  pos : ∀ {t t'} (l : L t t'), Good l → t.WF → UniqM M t →
    ∀ q' : Path t', q'.subtree.isDecision = true → DomM ag G ε M (bk l q').subtree q'.subtree
  pos' : ∀ {t t'} (l : L t t'), Good l → t.WF → UniqM M' t' →
    ∀ q' : Path t', q'.subtree.isDecision = true → DomM ag G ε M' q'.subtree (bk l q').subtree
  lab : ∀ {t t'} (l : L t t'), Good l → ∀ (q' : Path t') (y : S.Y),
    q'.subtree.label? = some y → (bk l q').subtree.label? = some y
  corr : ∀ {t t'} (l : L t t'), Good l → t.WF → UniqM M t → UniqM M' t' →
    ∀ (Kt : GTree S O K → GTree S O K → Prop), (∀ t, Kt t t) →
    ∀ q' : Path t', Corr (PrefixCorr ag G (bk l) Kt)
      (ZeroPrefix ag G) (ZeroPrefix' ag G) (bk l q').prefixes q'.prefixes
  step : ∀ {t t'} (l : L t t'), Good l → t.WF → UniqM M t → UniqM M' t' →
    ∀ (q' : Path t') (s' : Step q'.subtree) (s : Step (bk l q').subtree) (y : S.Y) (a : S.Act y),
      s.actAt = some ⟨y, a⟩ → s'.actAt = some ⟨y, a⟩ →
        DomM ag G ε M s.target s'.target ∧ DomM ag G ε M' s'.target s.target

/-- the local obligations sufficient for the invariance of all of `R¹`–`R⁴`; `P` is a
predicate on labels (in applications: "occurs in the new tree") under which surjectivity
of the back map on labelled positions is required -/
structure LocalSpec (M M' : S.Y → Prop) (Good : ∀ {t t' : GTree S O K}, L t t' → Prop)
    (P : S.Y → Prop) : Prop extends LocalSpec_lbods ag G ε L bk M M' Good where
  surj : ∀ {t t'} (l : L t t'), Good l → ∀ (q : Path t) (y : S.Y), P y →
    q.subtree.label? = some y → ∃ q' : Path t', bk l q' = q ∧ q'.subtree.label? = some y

/-- the local obligations sufficient for the invariance of `R²`–`R⁴` only (the converse
position-level simulation is replaced by a scenario-wise class simulation, and step targets
need not be related) -/
structure LocalSpecIM (M M' : S.Y → Prop) (Good : ∀ {t t' : GTree S O K}, L t t' → Prop)
    (P : S.Y → Prop) : Prop where
  root : ∀ {t t'} (l : L t t'), Good l → t.WF → UniqM M t → DomM ag G ε M t t'
  root' : ∀ {t t'} (l : L t t'), Good l → t.WF → UniqM M' t' → DomM ag G ε M' t' t
  pos : ∀ {t t'} (l : L t t'), Good l → t.WF → UniqM M t →
    ∀ q' : Path t', q'.subtree.isDecision = true → DomM ag G ε M (bk l q').subtree q'.subtree
  cls' : ∀ {t t'} (l : L t t'), Good l → t.WF → UniqM M' t' →
    ∀ (q' : Path t') (y : S.Y), q'.subtree.label? = some y →
      ∀ (τ : Profile S) (r : Res (bk l q').subtree), ∃ q₂ : Path t', q₂.subtree.label? = some y ∧
        ∃ (τ' : Profile S) (r' : Res q₂.subtree), (∀ y, τ' y ≠ τ y → M' y ∧ Occ y q₂.subtree) ∧
          ∀ σ, like ag G ε σ τ' q₂.subtree r' = like ag G ε σ τ (bk l q').subtree r
  lab : ∀ {t t'} (l : L t t'), Good l → ∀ (q' : Path t') (y : S.Y),
    q'.subtree.label? = some y → (bk l q').subtree.label? = some y
  surj : ∀ {t t'} (l : L t t'), Good l → ∀ (q : Path t) (y : S.Y), P y →
    q.subtree.label? = some y → ∃ q' : Path t', bk l q' = q ∧ q'.subtree.label? = some y
  corr : ∀ {t t'} (l : L t t'), Good l → t.WF → UniqM M t → UniqM M' t' →
    ∀ q' : Path t', Corr (PrefixCorr ag G (bk l) fun _ _ => True)
      (ZeroPrefix ag G) (ZeroPrefix' ag G) (bk l q').prefixes q'.prefixes

/-- the local obligations sufficient for the invariance of `R⁰` -/
structure LocalSpec_clbodm (Good : ∀ {t t' : GTree S O K}, L t t' → Prop) : Prop where
  root : ∀ {t t'} (l : L t t'), Good l → t.WF → t.certain ε = t'.certain ε
  pos : ∀ {t t'} (l : L t t'), Good l → t.WF →
    ∀ q' : Path t', q'.subtree.isDecision = true → (bk l q').subtree.certain ε = q'.subtree.certain ε
  corr : ∀ {t t'} (l : L t t'), Good l → t.WF →
    ∀ (Kt : GTree S O K → GTree S O K → Prop), (∀ t, Kt t t) →
    ∀ q' : Path t', Corr (PrefixCorr ag G (bk l) Kt)
      (ZeroPrefix ag G) (ZeroPrefix' ag G) (bk l q').prefixes q'.prefixes

variable {ag G ε L} {M M' : S.Y → Prop} {Good : ∀ {t t' : GTree S O K}, L t t' → Prop} {P : S.Y → Prop}

theorem LocalSpec.toLocalSpecIM (ls : LocalSpec ag G ε L bk M M' Good P) :
    LocalSpecIM (K := K) ag G ε L bk M M' Good P where
  root := ls.root
  root' := ls.root'
  pos := ls.pos
  cls' l hg hwf hU' q' y hy τ r :=
    let ⟨τ', r', hτ, hl⟩ := ls.pos' l hg hwf hU' q' (GTree.isDecision_of_label hy) τ r
    ⟨q', hy, τ', r', hτ, hl⟩
  lab := ls.lab
  surj := ls.surj
  corr l hg hwf hU hU' q' := ls.corr l hg hwf hU hU' (fun _ _ => True) (fun _ => trivial) q'

variable {T T' : GTree S O K}

theorem Ctx.simSpec_lbods (h : Ctx (SigHom.id S) L T T') (hT : T.WF) (hU : UniqM M T)
    (hU' : UniqM M' T') (hgood : ∀ x ∈ h.locals, Good x.2.2)
    (ls : LocalSpec_lbods ag G ε L bk M M' Good) : SimSpec_lbods ag G ε (h.back bk) M M' where
  pos := Ctx.domM_at ag G ε bk M h (fun l hl => ls.root l (hgood _ hl))
    (fun l hl => ls.pos l (hgood _ hl)) hT hU
  pos' := Ctx.domM_at' ag G ε bk M' h (fun l hl => ls.root' l (hgood _ hl))
    (fun l hl => ls.pos' l (hgood _ hl)) hT hU'
  lab := Ctx.back_label bk h fun l hl => ls.lab l (hgood _ hl)
  corr := Ctx.corr_prefixes ag G bk _ M M' h
    (fun h₀ hsub hwf hU₀ hU₀' => ⟨Ctx.domM M h₀ (fun l hl => ls.root l (hgood _ (hsub _ hl))) hwf hU₀,
      Ctx.domM' M' h₀ (fun l hl => ls.root' l (hgood _ (hsub _ hl))) hwf hU₀'⟩)
    (fun l hl hwf hU₀ hU₀' => ls.corr l (hgood _ hl) hwf hU₀ hU₀' _
      fun t => ⟨DomM.refl _ _, DomM.refl _ _⟩) hT hU hU'
  step := Ctx.step_at ag G ε bk M M' h (fun l hl => ls.root l (hgood _ hl))
    (fun l hl => ls.root' l (hgood _ hl)) (fun l hl => ls.step l (hgood _ hl)) hT hU hU'

theorem Ctx.simSpecIM (h : Ctx (SigHom.id S) L T T') (hT : T.WF) (hU : UniqM M T)
    (hU' : UniqM M' T') (hgood : ∀ x ∈ h.locals, Good x.2.2) (hP : ∀ y, Occ y T' → P y)
    (ls : LocalSpecIM ag G ε L bk M M' Good P) : SimSpecIM ag G ε (h.back bk) M M' where
  cls q' y hy := by
    have hpos := Ctx.domM_at ag G ε bk M h (fun l hl => ls.root l (hgood _ hl))
      (fun l hl => ls.pos l (hgood _ hl)) hT hU
    have hlab := Ctx.back_label bk h fun l hl => ls.lab l (hgood _ hl)
    refine ⟨(clsDom_ownerInfo _ hpos hlab q' hy).toClsSim, fun q hq τ r => ?_⟩
    obtain ⟨q₁', hq₁', hy₁⟩ := Ctx.back_surj bk P h (fun l hl => ls.surj l (hgood _ hl)) q y
      (hP y ⟨q', hy⟩) ((ownerInfo_mem_cls ag G (hlab q' y hy) q).1 hq)
    subst hq₁'
    obtain ⟨q₂, hq₂, τ', r', hτ, hl⟩ := Ctx.clsSim_at' ag G ε bk M' h
      (fun l hl => ls.root' l (hgood _ hl)) (fun l hl => ls.cls' l (hgood _ hl)) hT hU' q₁' y hy₁ τ r
    exact ⟨q₂, (ownerInfo_mem_cls ag G hy q₂).2 hq₂, τ', r', hτ, hl⟩
  lab := Ctx.back_label bk h fun l hl => ls.lab l (hgood _ hl)
  corr := Ctx.corr_prefixes ag G bk _ M M' h (fun _ _ _ _ _ => trivial)
    (fun l hl => ls.corr l (hgood _ hl)) hT hU hU'

theorem Ctx.simSpec_clbodm (h : Ctx (SigHom.id S) L T T') (hT : T.WF) (hgood : ∀ x ∈ h.locals, Good x.2.2)
    (ls : LocalSpec_clbodm ag G ε L bk Good) : SimSpec_clbodm ag G ε (h.back bk) where
  pos := Ctx.certain_at bk ε h (fun l hl => ls.root l (hgood _ hl)) (fun l hl => ls.pos l (hgood _ hl)) hT
  corr := Ctx.corr_prefixes ag G bk _ (fun _ => False) (fun _ => False) h
    (fun h₀ hsub hwf _ _ => Ctx.certain_eq ε h₀ (fun l hl => ls.root l (hgood _ (hsub _ hl))) hwf)
    (fun l hl hwf _ _ => ls.corr l (hgood _ hl) hwf _ (fun _ => rfl)) hT (UniqM.false T)
    (UniqM.false T')


end assembly

end Responsibility
