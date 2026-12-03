import Responsibility.Results.Weighted
import Responsibility.Results.NSRatom
import Responsibility.Results.Cap
import Responsibility.Results.ClaimsDCap

/-!
# (OIM) outsider information monotonicity

**The axiom (new).**  Splitting an information set of an agent outside the group `G` never
lowers `G`'s backward responsibility: if `T'` arises from `T` by giving some of the nodes of
one information set of a non-member a fresh label (same agent, same actions), then at every
outcome `q`

  `R_b(T, ε, G, q) ≤ R_b(T', ε, G, q)`.

**Encoding.**  Information sets are labels, so a split is the inverse of a *merge* of labels.
`RF.OIM` states the axiom for an arbitrary merge: a signature morphism `φ : SigHom S S'` whose
label map may identify labels, with a renaming `h : TIso φ id T₁ T` from the *split* tree
`T₁` (over `S`) to the *coarse* tree `T` (over `S'`); positions correspond along `h.back`
(identity on paths).  The agents satisfy `ag' (φ.f y) = ag y` (merged labels have one agent),
and `φ` merges no label of a member of `G` with another label (`SigHom.GInj`).  A single split
is the case where `φ.f` identifies exactly two labels; several splits at once, and renamings
(as in (Relabel)), are included.  Both trees are well-formed.

**Where the information sets enter.**  The class of the true node (`ownerInfo`) is the
information set of the node's owner, so at an outsider's node it *is* an outsider's set.  The
backward measures evaluate the class only at the group's own decision nodes (`pathSum`
sums over `isGdec` nodes), whose labels are never merged; the atom closure's fictitious
groups own unions of the group's labels only.  So the classes, the atoms and the group's
strategies are the same in `T` and `T₁`; only the scenarios of the others change: every
profile of `S'` pulls back to a profile of `S` (`SigHom.pull`), and a profile of `S` agrees on
the group's labels with a pull-back (`SigHom.exists_pull_agree`).

**Results here (positive).**
* scenario embedding: `TIso.pmax_rmax_le` (every scenario of the coarse tree is a scenario of
  the split tree, with the same per-scenario terms at the group's nodes:
  `TIso.riskZ_eodpsuw_eqL`, `TIso.riskZ_odrsuw_eqL`), hence `eodpsuw_OIM` (eodpsuw), `odrsuw_OIM` (odrsuw);
* variant 3 (odquws) `odquws_OIM` (each step's risk is a scenario maximum, `TIso.rho_leL`);
* variant 0 `clbodm_OIM` (equality);
* inheritance: `RF.cap_OIM`, `RF.closure_OIM`, `RF.atomClosure_OIM`; hence `eodpsuw_t_OIM`
  (eodpsuw.t), `odrsuw_t_OIM` (odrsuw.t), `odrsuw_g_OIM` (odrsuw.g), `eodpsuw_v_OIM`, `eodpsuw_tv_OIM`.

**The forward form** `RF.OIMf` (at the group's decision nodes) goes through the auxiliary
`RF.OIMfL` (at every node whose information set is not split, the form that the atom closure
inherits, since its fictitious groups need not own the node): the same positive verdicts
(`eodpsuw_OIMf`, `eodpsuw_t_OIMf`, …).

Counterexamples, the cast to every ordered field and the running example are in
`Results/OIMVerdicts.lean`.
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Merges that leave the group's labels alone -/

section merge
variable {S S' : Sig} {O : Type}

/-- `φ` merges no label of a member of `G` with another label -/
def SigHom.GInj {I : Type} (φ : SigHom S S') (ag : OwnerMap S I) (G : Group I) : Prop :=
  ∀ y z, φ.f y = φ.f z → ag y ∈ G → y = z

/-- the label at the root of `t` (if any) is merged with no other label -/
def SigHom.LInj (φ : SigHom S S') (t : GTree S O K) : Prop :=
  ∀ y, t.label? = some y → ∀ z, φ.f z = φ.f y → z = y

theorem SigHom.lInj_of_isGdec {I : Type} [DecidableEq I] {φ : SigHom S S'} {ag : OwnerMap S I}
    {G : Group I} (hG : φ.GInj ag G) {t : GTree S O K} (ht : t.isGdec ag G = true) :
    φ.LInj t := by
  intro y hy z hz
  have hyG : ag y ∈ G := by
    cases t <;> simp_all [GTree.label?, GTree.isGdec]
  exact (hG y z hz.symm hyG).symm

theorem SigHom.lInj_none {φ : SigHom S S'} {t : GTree S O K} (ht : t.label? = none) : φ.LInj t :=
  fun y hy => by rw [ht] at hy; cases hy

/-- committing to an action commutes with the pull-back at a label that is not merged -/
theorem SigHom.pull_update_of (φ : SigHom S S') (σ' : Profile S') (y : S.Y) (b : S'.Act (φ.f y))
    (hy : ∀ z, φ.f z = φ.f y → z = y) :
    φ.pull (Function.update σ' (φ.f y) b) = Function.update (φ.pull σ') y (φ.actBack b) := by
  funext z
  by_cases hz : z = y
  · subst hz
    simp only [SigHom.pull, Function.update_self]
  · simp only [SigHom.pull]
    rw [Function.update_of_ne (fun e => hz (hy z e)), Function.update_of_ne hz]
    rfl

/-- every profile agrees on the group's labels with a pull-back -/
theorem SigHom.exists_pull_agree {I : Type} (φ : SigHom S S') (ag : OwnerMap S I) (G : Group I)
    (hG : φ.GInj ag G) (σ : Profile S) : ∃ σ' : Profile S', ∀ y, ag y ∈ G → φ.pull σ' y = σ y := by
  classical
  refine ⟨fun y' => if h : ∃ y, φ.f y = y' ∧ ag y ∈ G then h.choose_spec.1 ▸ φ.act (σ h.choose)
    else (S'.act y').default, fun y hyG => ?_⟩
  have hy : ∃ y₀, φ.f y₀ = φ.f y ∧ ag y₀ ∈ G := ⟨y, rfl, hyG⟩
  have key : ∀ (y₀ : S.Y) (e : φ.f y₀ = φ.f y), y₀ = y →
      φ.actBack (e ▸ φ.act (σ y₀) : S'.Act (φ.f y)) = σ y := by
    rintro y₀ e rfl
    exact φ.actBack_act _
  show φ.actBack (dite _ _ _) = σ y
  rw [dite_eq_left hy]
  exact key _ _ (hG _ _ hy.choose_spec.1 hy.choose_spec.2)

end merge

/-! ### Quantities that depend on the group's strategy only at the group's labels -/

section agree
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} (ag : OwnerMap S I) (G : Group I)

/-- two profiles agree at the group's labels -/
def AgreeG (σ₁ σ₂ : Profile S) : Prop := ∀ y, ag y ∈ G → σ₁ y = σ₂ y

theorem combine_congr_G {σ₁ σ₂ : Profile S} (τ : Profile S) (hσ : AgreeG ag G σ₁ σ₂) :
    combine ag G σ₁ τ = combine ag G σ₂ τ := by
  funext y
  unfold combine
  split_ifs with hy
  · exact hσ y hy
  · rfl

theorem AgreeG.update {σ₁ σ₂ : Profile S} (hσ : AgreeG ag G σ₁ σ₂) (y : S.Y) (a : S.Act y) :
    AgreeG ag G (Function.update σ₁ y a) (Function.update σ₂ y a) := by
  intro z hz
  by_cases e : z = y
  · subst e; simp only [Function.update_self]
  · rw [Function.update_of_ne e, Function.update_of_ne e]; exact hσ z hz

theorem like_congr_G (ε : Event O) [DecidablePred ε] {σ₁ σ₂ : Profile S} (τ : Profile S)
    (hσ : AgreeG ag G σ₁ σ₂) (t : GTree S O K) (r : Res t) :
    like ag G ε σ₁ τ t r = like ag G ε σ₂ τ t r := by
  rw [like_combine ag G ε σ₁ τ, like_combine ag G ε σ₂ τ, combine_congr_G ag G τ hσ,
    like_empty_group ag ε σ₁ σ₂]

theorem likeAt_congr_G (ε : Event O) [DecidablePred ε] {σ₁ σ₂ : Profile S} (τ : Profile S)
    (hσ : AgreeG ag G σ₁ σ₂) (T : GTree S O K) (r : Res T) (q : Path T) :
    likeAt ag G ε σ₁ τ T r q = likeAt ag G ε σ₂ τ T r q :=
  like_congr_G ag G ε τ hσ _ _

variable (IM : InfoModel I S O K) (T : GTree S O K)

theorem cellE_congr_G {h₁ h₂ : Profile S} (τ : Profile S) (r : Res T) (p : Path T)
    (hh : AgreeG ag G h₁ h₂) : cellE IM ag G T τ h₁ r p = cellE IM ag G T τ h₂ r p := by
  unfold cellE
  rw [combine_congr_G ag G τ hh]

theorem cellLike_congr_h (ε : Event O) [DecidablePred ε] {h₁ h₂ : Profile S} (τ : Profile S)
    (r : Res T) (p : Path T) (hh : AgreeG ag G h₁ h₂) (σ : Profile S) :
    cellLike IM ag G ε T τ h₁ r p σ = cellLike IM ag G ε T τ h₂ r p σ := by
  unfold cellLike cellMass
  rw [cellE_congr_G ag G IM T τ r p hh]

theorem cellLike_congr_σ (ε : Event O) [DecidablePred ε] (τ h : Profile S) (r : Res T)
    (p : Path T) {σ₁ σ₂ : Profile S} (hσ : AgreeG ag G σ₁ σ₂) :
    cellLike IM ag G ε T τ h r p σ₁ = cellLike IM ag G ε T τ h r p σ₂ := by
  unfold cellLike
  congr 1
  exact congrArg List.sum (List.map_congr_left fun q _ => by
    rw [likeAt_congr_G ag G ε τ hσ T r q])

end agree

/-! ### Minima and maxima over pulled-back profiles -/

section pull
variable {I : Type} {S S' : Sig} {φ : SigHom S S'} {ag : OwnerMap S I} {G : Group I}
  (hG : φ.GInj ag G)
include hG

theorem pmin_pull_G (F : Profile S → K)
    (hF : ∀ σ₁ σ₂ : Profile S, (∀ y, ag y ∈ G → σ₁ y = σ₂ y) → F σ₁ = F σ₂) :
    (pmin fun σ' => F (φ.pull σ')) = pmin F := by
  apply le_antisymm
  · refine le_pmin fun σ => ?_
    obtain ⟨σ', hσ'⟩ := φ.exists_pull_agree ag G hG σ
    exact (pmin_le _ σ').trans_eq (hF _ _ hσ')
  · exact le_pmin fun σ' => pmin_le F _

theorem pmax_pull_G (F : Profile S → K)
    (hF : ∀ σ₁ σ₂ : Profile S, (∀ y, ag y ∈ G → σ₁ y = σ₂ y) → F σ₁ = F σ₂) :
    (pmax fun σ' => F (φ.pull σ')) = pmax F := by
  apply le_antisymm
  · exact pmax_le fun σ' => le_pmax F _
  · refine pmax_le fun σ => ?_
    obtain ⟨σ', hσ'⟩ := φ.exists_pull_agree ag G hG σ
    exact (hF _ _ hσ').symm.le.trans (le_pmax (fun σ' => F (φ.pull σ')) σ')

end pull

/-- two lists covering each other's values have the same maximum -/
theorem lmax_eq_of_cover {α β : Type} (f : α → K) (g : β → K) (l : List α) (l' : List β)
    (h1 : ∀ b ∈ l', ∃ a ∈ l, f a = g b) (h2 : ∀ a ∈ l, ∃ b ∈ l', g b = f a) :
    lmax g l' = lmax f l := by
  rcases eq_or_ne l [] with rfl | hl
  · rcases eq_or_ne l' [] with rfl | hl'
    · rfl
    · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil l' hl'
      obtain ⟨a, ha, -⟩ := h1 b hb
      cases ha
  · have hl' : l' ≠ [] := by
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hl
      obtain ⟨b, hb, -⟩ := h2 a ha
      exact List.ne_nil_of_mem hb
    apply le_antisymm
    · exact lmax_le g hl' fun b hb => by
        obtain ⟨a, ha, e⟩ := h1 b hb
        rw [← e]; exact le_lmax f ha
    · exact lmax_le f hl fun a ha => by
        obtain ⟨b, hb, e⟩ := h2 a ha
        rw [← e]; exact le_lmax g hb

/-! ### Transport along a merge -/

namespace TIso

variable {S S' : Sig} {O : Type} {φ : SigHom S S'}

/-- **scenario embedding**: every scenario of the coarse tree is a scenario of the split tree
(the pull-back of the profile, the corresponding resolution) with the same value -/
theorem pmax_rmax_le {T : GTree S O K} {T' : GTree S' O K} (h : TIso φ id T T')
    (F' : Profile S' → Res T' → K) (F : Profile S → Res T → K)
    (hF : ∀ τ' r, F' τ' (h.resFwd r) = F (φ.pull τ') r) :
    (pmax fun τ' => rmax T' fun r' => F' τ' r') ≤ pmax fun τ => rmax T fun r => F τ r := by
  refine pmax_le fun τ' => rmax_le fun r' => ?_
  obtain ⟨r, rfl⟩ := h.resFwd_surj r'
  rw [hF]
  exact (le_rmax (F (φ.pull τ')) r).trans (le_pmax (fun τ => rmax T fun r => F τ r) (φ.pull τ'))

section sums
variable {I : Type} [DecidableEq I] {ag : OwnerMap S I} {ag' : OwnerMap S' I} (G : Group I)
  (hag : ∀ y, ag' (φ.f y) = ag y)
include hag

/-- path sums are monotone in the summands at corresponding steps of the group -/
theorem pathSum_le {T : GTree S O K} {T' : GTree S' O K} (h : TIso φ id T T')
    (Δ' : (q : Path T') → Step q.subtree → K) (Δ : (q : Path T) → Step q.subtree → K)
    (hΔ : ∀ (x : Path T') (s : Step x.subtree), x.subtree.isGdec ag' G = true →
      Δ' x s ≤ Δ (h.back x) ((h.atPos x).stepBack s)) (q : Path T') :
    pathSum ag' G T' Δ' q ≤ pathSum ag G T Δ (h.back q) := by
  have e := h.pathSum_eq G hag (fun x s => Δ (h.back x) ((h.atPos x).stepBack s)) Δ
    (fun _ _ _ => rfl) q
  rw [← e]
  unfold pathSum
  refine List.sum_le_sum fun x _ => ?_
  split_ifs with hx
  · exact hΔ x.1 x.2 hx
  · exact le_rfl

end sums

section values
variable {I : Type} [DecidableEq I] {ag : OwnerMap S I} {ag' : OwnerMap S' I} (G : Group I)
  {ε : Event O} [DecidablePred ε]
  (hG : φ.GInj ag G) (hag : ∀ y, ag' (φ.f y) = ag y)
  {T : GTree S O K} {T' : GTree S' O K}

include hag in
theorem isGdec_back (h : TIso φ id T T') (x : Path T') (hx : x.subtree.isGdec ag' G = true) :
    (h.back x).subtree.isGdec ag G = true := by
  rw [← (h.atPos x).isGdec_eq G hag]; exact hx

/-- the fine label of a decision step -/
theorem label_back_of_actAt (h : TIso φ id T T') (p : Path T') (s : Step p.subtree) {y : S.Y}
    {a : S.Act y} (hs : ((h.atPos p).stepBack s).actAt = some ⟨y, a⟩) :
    (h.back p).subtree.label? = some y :=
  Step.label_of_actAt _ hs

/-! #### Likelihood minima at a label that is not merged -/

include hag in
theorem likeAt_resFwdI (h : TIso φ id T T') (σ' τ' : Profile S') (r : Res T) (q : Path T') :
    likeAt ag' G ε σ' τ' T' (h.resFwd r) q = likeAt ag G ε (φ.pull σ') (φ.pull τ') T r (h.back q) :=
  h.likeAt_resFwd (ε := ε) (ε' := ε) G hag (fun _ => Iff.rfl) σ' τ' r q

include hG hag in
theorem pmin_update_eqL (τ' : Profile S') (r : Res T) (q : Path T') (y : S.Y) (b : S'.Act (φ.f y))
    (hy : ∀ z, φ.f z = φ.f y → z = y) (h : TIso φ id T T') :
    (pmin fun σ' => likeAt ag' G ε (Function.update σ' (φ.f y) b) τ' T' (h.resFwd r) q) =
      pmin fun σ => likeAt ag G ε (Function.update σ y (φ.actBack b)) (φ.pull τ') T r (h.back q) := by
  have e : ∀ σ', likeAt ag' G ε (Function.update σ' (φ.f y) b) τ' T' (h.resFwd r) q =
      likeAt ag G ε (Function.update (φ.pull σ') y (φ.actBack b)) (φ.pull τ') T r (h.back q) :=
    fun σ' => by
      rw [h.likeAt_resFwdI G hag, φ.pull_update_of σ' y b hy]
  rw [pmin_congr e]
  exact pmin_pull_G hG (fun σ => likeAt ag G ε (Function.update σ y (φ.actBack b)) (φ.pull τ') T r
    (h.back q)) fun σ₁ σ₂ hσ => likeAt_congr_G ag G ε _ (AgreeG.update ag G hσ _ _) _ _ _

include hG hag in
theorem pmin_eqL (τ' : Profile S') (r : Res T) (q : Path T') (h : TIso φ id T T') :
    (pmin fun σ' => likeAt ag' G ε σ' τ' T' (h.resFwd r) q) =
      pmin fun σ => likeAt ag G ε σ (φ.pull τ') T r (h.back q) := by
  rw [pmin_congr fun σ' => h.likeAt_resFwdI G hag σ' τ' r q]
  exact pmin_pull_G hG (fun σ => likeAt ag G ε σ (φ.pull τ') T r (h.back q))
    fun σ₁ σ₂ hσ => likeAt_congr_G ag G ε _ hσ _ _ _

include hG hag in
theorem pmax_eqL (τ' : Profile S') (r : Res T) (q : Path T') (h : TIso φ id T T') :
    (pmax fun σ' => likeAt ag' G ε σ' τ' T' (h.resFwd r) q) =
      pmax fun σ => likeAt ag G ε σ (φ.pull τ') T r (h.back q) := by
  rw [pmax_congr fun σ' => h.likeAt_resFwdI G hag σ' τ' r q]
  exact pmax_pull_G hG (fun σ => likeAt ag G ε σ (φ.pull τ') T r (h.back q))
    fun σ₁ σ₂ hσ => likeAt_congr_G ag G ε _ hσ _ _ _

/-! #### Classes at a node whose label is not merged -/

theorem lmax_cls_filterL (h : TIso φ id T T') (p : Path T') (hp' : φ.LInj (h.back p).subtree)
    (P' : Path T' → Bool) (P : Path T → Bool) (hP : ∀ q, P' q = P (h.back q))
    (f' : Path T' → K) (f : Path T → K) (hff : ∀ q, f' q = f (h.back q)) :
    lmax f' (((ownerInfo : InfoModel I S' O K).cls T' ag' G p).filter P') =
      lmax f (((ownerInfo : InfoModel I S O K).cls T ag G (h.back p)).filter P) := by
  have hlab : ∀ q : Path T', q.subtree.label? = (h.back q).subtree.label?.map φ.f :=
    fun q => (h.atPos q).label_eq
  refine lmax_eq_of_surj f h.back (fun q _ => hff q) (fun q hq => ?_) (fun q hq => ?_)
  · obtain ⟨hq, hPq⟩ := List.mem_filter.1 hq
    refine List.mem_filter.2 ⟨(mem_ownerInfo_cls_iff ag G _ _).2 ?_, (hP q).symm.trans hPq⟩
    rcases (mem_ownerInfo_cls_iff ag' G p q).1 hq with rfl | ⟨y', hp, hq⟩
    · exact Or.inl rfl
    · rw [hlab] at hp hq
      cases hb : (h.back p).subtree.label? with
      | none => rw [hb] at hp; cases hp
      | some y =>
        rw [hb] at hp
        cases hb' : (h.back q).subtree.label? with
        | none => rw [hb'] at hq; cases hq
        | some z =>
          rw [hb'] at hq
          have : z = y := hp' y hb z ((Option.some.inj hq).trans (Option.some.inj hp).symm)
          exact Or.inr ⟨y, rfl, this ▸ rfl⟩
  · obtain ⟨hq, hPq⟩ := List.mem_filter.1 hq
    rcases (mem_ownerInfo_cls_iff ag G _ q).1 hq with rfl | ⟨y, hp, hq⟩
    · exact ⟨p, List.mem_filter.2 ⟨(ownerInfo : InfoModel I S' O K).self_mem T' ag' G p,
        (hP p).trans hPq⟩, rfl⟩
    · obtain ⟨q', rfl⟩ := h.back_surj q
      refine ⟨q', List.mem_filter.2 ⟨(mem_ownerInfo_cls_iff ag' G p q').2
        (Or.inr ⟨φ.f y, by rw [hlab, hp]; rfl, by rw [hlab, hq]; rfl⟩), (hP q').trans hPq⟩, rfl⟩

theorem cmax_eqL (h : TIso φ id T T') (p : Path T') (hp' : φ.LInj (h.back p).subtree)
    (f' : Path T' → K) (f : Path T → K) (hff : ∀ q, f' q = f (h.back q)) :
    cmax ownerInfo ag' G T' p f' = cmax ownerInfo ag G T (h.back p) f := by
  have := lmax_cls_filterL (ag := ag) (ag' := ag') G h p hp' (fun _ => true) (fun _ => true) (fun _ => rfl) f' f hff
  unfold cmax
  simpa only [List.filter_true] using this

theorem mem_cls_backL (h : TIso φ id T T') (p x : Path T') (hp' : φ.LInj (h.back p).subtree) :
    x ∈ (ownerInfo : InfoModel I S' O K).cls T' ag' G p ↔
      h.back x ∈ (ownerInfo : InfoModel I S O K).cls T ag G (h.back p) := by
  rw [mem_ownerInfo_cls_iff, mem_ownerInfo_cls_iff, (h.atPos p).label_eq, (h.atPos x).label_eq]
  refine or_congr ⟨fun e => e ▸ rfl, fun e => h.back_inj _ _ e⟩ ?_
  constructor
  · rintro ⟨y', hp, hx⟩
    cases hb : (h.back p).subtree.label? with
    | none => rw [hb] at hp; cases hp
    | some y =>
      rw [hb] at hp
      cases hb' : (h.back x).subtree.label? with
      | none => rw [hb'] at hx; cases hx
      | some z =>
        rw [hb'] at hx
        have : z = y := hp' y hb z ((Option.some.inj hx).trans (Option.some.inj hp).symm)
        exact ⟨y, rfl, this ▸ rfl⟩
  · rintro ⟨y, hp, hx⟩
    exact ⟨φ.f y, by rw [hp]; rfl, by rw [hx]; rfl⟩

/-! #### eodpsuw (`eodpsuw`) -/

include hag in
theorem cellE_backL (h : TIso φ id T T') (τ' h' : Profile S') (r : Res T) (p : Path T')
    (hp' : φ.LInj (h.back p).subtree) :
    ((cellE ownerInfo ag' G T' τ' h' (h.resFwd r) p).map h.back).Perm
      (cellE ownerInfo ag G T (φ.pull τ') (φ.pull h') r (h.back p)) := by
  have hinj : Function.Injective h.back := fun a b e => h.back_inj a b e
  refine (List.perm_ext_iff_of_nodup ((cellE_nodup _ ag' G τ' h' _ p).map hinj)
    (cellE_nodup _ ag G _ _ r _)).2 fun x => ?_
  obtain ⟨x', rfl⟩ := h.back_surj x
  rw [List.mem_map_of_injective hinj, mem_cellE, mem_cellE, h.mem_cls_backL (ag := ag) G p x' hp',
    h.reachP_resFwd, pull_combine (φ := φ) G hag]

include hag in
theorem cellLike_eqL (h : TIso φ id T T') (τ' h' : Profile S') (r : Res T) (p : Path T')
    (hp' : φ.LInj (h.back p).subtree) (σ' : Profile S') :
    cellLike ownerInfo ag' G ε T' τ' h' (h.resFwd r) p σ' =
      cellLike ownerInfo ag G ε T (φ.pull τ') (φ.pull h') r (h.back p) (φ.pull σ') := by
  unfold cellLike cellMass
  have hp := h.cellE_backL G hag τ' h' r p hp'
  have e1 : ((cellE ownerInfo ag' G T' τ' h' (h.resFwd r) p).map fun x' =>
      x'.prob * likeAt ag' G ε σ' τ' T' (h.resFwd r) x') =
      ((cellE ownerInfo ag' G T' τ' h' (h.resFwd r) p).map h.back).map fun x =>
        x.prob * likeAt ag G ε (φ.pull σ') (φ.pull τ') T r x := by
    rw [List.map_map]
    exact List.map_congr_left fun x' _ => by
      show _ = (h.back x').prob * _
      rw [h.prob_back, h.likeAt_resFwdI G hag]
  have e2 : ((cellE ownerInfo ag' G T' τ' h' (h.resFwd r) p).map Path.prob) =
      ((cellE ownerInfo ag' G T' τ' h' (h.resFwd r) p).map h.back).map Path.prob := by
    rw [List.map_map]
    exact List.map_congr_left fun x' _ => (h.prob_back x').symm
  rw [e1, e2, (hp.map _).sum_eq, (hp.map _).sum_eq]

include hag in
theorem cellE_eq_nil_iffL (h : TIso φ id T T') (τ' h' : Profile S') (r : Res T) (p : Path T')
    (hp' : φ.LInj (h.back p).subtree) :
    cellE ownerInfo ag' G T' τ' h' (h.resFwd r) p = [] ↔
      cellE ownerInfo ag G T (φ.pull τ') (φ.pull h') r (h.back p) = [] := by
  rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff,
    ← (h.cellE_backL G hag τ' h' r p hp').length_eq, List.length_map]

include hG hag in
theorem riskZ_eodpsuw_Dec_eqL (h : TIso φ id T T') (τ' : Profile S') (r : Res T) (p : Path T') (y : S.Y)
    (b : S'.Act (φ.f y)) (hp' : φ.LInj (h.back p).subtree) (hy : ∀ z, φ.f z = φ.f y → z = y) :
    riskZ_eodpsuw_Dec ownerInfo ag' G ε T' τ' (h.resFwd r) p (φ.f y) b =
      riskZ_eodpsuw_Dec ownerInfo ag G ε T (φ.pull τ') r (h.back p) y (φ.actBack b) := by
  unfold riskZ_eodpsuw_Dec
  set F : Profile S → K := fun h₀ =>
    (pmin fun σ => cellLike ownerInfo ag G ε T (φ.pull τ') h₀ r (h.back p)
      (Function.update σ y (φ.actBack b))) -
    (pmin fun σ => cellLike ownerInfo ag G ε T (φ.pull τ') h₀ r (h.back p) σ) with hFdef
  have hFG : ∀ h₁ h₂ : Profile S, AgreeG ag G h₁ h₂ → F h₁ = F h₂ := fun h₁ h₂ hh => by
    simp only [hFdef, cellLike_congr_h ag G _ T ε _ r _ hh]
  have hval : ∀ h' : Profile S',
      ((pmin fun σ' => cellLike ownerInfo ag' G ε T' τ' h' (h.resFwd r) p
          (Function.update σ' (φ.f y) b)) -
        (pmin fun σ' => cellLike ownerInfo ag' G ε T' τ' h' (h.resFwd r) p σ')) = F (φ.pull h') := by
    intro h'
    rw [pmin_congr fun σ' => h.cellLike_eqL G hag τ' h' r p hp' _,
      pmin_congr fun σ' => h.cellLike_eqL G hag τ' h' r p hp' σ']
    simp only [φ.pull_update_of _ y b hy]
    rw [pmin_pull_G hG (fun σ => cellLike ownerInfo ag G ε T (φ.pull τ') (φ.pull h') r (h.back p)
        (Function.update σ y (φ.actBack b)))
        (fun σ₁ σ₂ hσ => cellLike_congr_σ ag G _ T ε _ _ r _ (AgreeG.update ag G hσ _ _)),
      pmin_pull_G hG (fun σ => cellLike ownerInfo ag G ε T (φ.pull τ') (φ.pull h') r (h.back p) σ)
        (fun σ₁ σ₂ hσ => cellLike_congr_σ ag G _ T ε _ _ r _ hσ)]
  rw [lmax_congr _ fun h' _ => hval h']
  refine lmax_eq_of_cover F (fun h' => F (φ.pull h')) _ _ (fun h' hh' => ?_) (fun h₀ hh₀ => ?_)
  · refine ⟨φ.pull h', ?_, rfl⟩
    rw [mem_pastsE] at hh' ⊢
    exact fun e => hh' ((h.cellE_eq_nil_iffL G hag τ' h' r p hp').2 e)
  · obtain ⟨h', hh'⟩ := φ.exists_pull_agree ag G hG h₀
    refine ⟨h', ?_, hFG _ _ hh'⟩
    rw [mem_pastsE] at hh₀ ⊢
    intro e
    rw [h.cellE_eq_nil_iffL G hag τ' h' r p hp', cellE_congr_G ag G _ T _ r _ hh'] at e
    exact hh₀ e

include hG hag in
theorem riskZ_eodpsuw_eqL (h : TIso φ id T T') (τ' : Profile S') (r : Res T) (p : Path T')
    (s : Step p.subtree) (hp' : φ.LInj (h.back p).subtree) :
    riskZ_eodpsuw ownerInfo ag' G ε T' τ' (h.resFwd r) p s =
      riskZ_eodpsuw ownerInfo ag G ε T (φ.pull τ') r (h.back p) ((h.atPos p).stepBack s) := by
  rcases (h.atPos p).actAt_stepBack s with ⟨h1, h2⟩ | ⟨y, b, h1, h2, -⟩
  · rw [riskZ_eodpsuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ h1,
      riskZ_eodpsuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ h2]
  · rw [riskZ_eodpsuw_eq_dec _ _ _ _ _ _ _ _ h1, riskZ_eodpsuw_eq_dec _ _ _ _ _ _ _ _ h2]
    exact h.riskZ_eodpsuw_Dec_eqL G hG hag τ' r p y b hp' (hp' y (h.label_back_of_actAt p s h2))

include hG hag in
theorem Rb_eodpsuw_leL (h : TIso φ id T T') (q : Path T') :
    Rb_eodpsuw ownerInfo ag' G ε T' q ≤ Rb_eodpsuw ownerInfo ag G ε T (h.back q) := by
  unfold Rb_eodpsuw
  exact h.pmax_rmax_le _ _ fun τ' r =>
    h.pathSum_eq G hag _ _ (fun x s hx => h.riskZ_eodpsuw_eqL G hG hag τ' r x s
      (SigHom.lInj_of_isGdec hG (h.isGdec_back G hag x hx))) q

/-! #### odrsuw (`odrsuw`) -/

include hG hag in
theorem riskZ_odrsuw_Dec_eqL (h : TIso φ id T T') (τ' : Profile S') (r : Res T) (p : Path T') (y : S.Y)
    (b : S'.Act (φ.f y)) (hp' : φ.LInj (h.back p).subtree) (hy : ∀ z, φ.f z = φ.f y → z = y) :
    riskZ_odrsuw_Dec ownerInfo ag' G ε τ' (h.resFwd r) p (φ.f y) b =
      riskZ_odrsuw_Dec ownerInfo ag G ε (φ.pull τ') r (h.back p) y (φ.actBack b) := by
  unfold riskZ_odrsuw_Dec
  exact h.lmax_cls_filterL G p hp' _ _ (fun q => h.reachable_resFwd G hag τ' r q) _ _
    fun q => by rw [h.pmin_update_eqL G hG hag τ' r q y b hy, h.pmin_eqL G hG hag τ' r q]

include hG hag in
theorem riskZ_odrsuw_eqL (h : TIso φ id T T') (τ' : Profile S') (r : Res T) (p : Path T')
    (s : Step p.subtree) (hp' : φ.LInj (h.back p).subtree) :
    riskZ_odrsuw ownerInfo ag' G ε T' τ' (h.resFwd r) p s =
      riskZ_odrsuw ownerInfo ag G ε T (φ.pull τ') r (h.back p) ((h.atPos p).stepBack s) := by
  rcases (h.atPos p).actAt_stepBack s with ⟨h1, h2⟩ | ⟨y, b, h1, h2, -⟩
  · rw [riskZ_odrsuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ h1,
      riskZ_odrsuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ h2]
  · rw [riskZ_odrsuw_eq_dec _ _ _ _ _ _ _ _ h1, riskZ_odrsuw_eq_dec _ _ _ _ _ _ _ _ h2]
    exact h.riskZ_odrsuw_Dec_eqL G hG hag τ' r p y b hp' (hp' y (h.label_back_of_actAt p s h2))

include hG hag in
theorem Rb_odrsuw_leL (h : TIso φ id T T') (q : Path T') :
    Rb_odrsuw ownerInfo ag' G ε T' q ≤ Rb_odrsuw ownerInfo ag G ε T (h.back q) := by
  unfold Rb_odrsuw
  exact h.pmax_rmax_le _ _ fun τ' r =>
    h.pathSum_eq G hag _ _ (fun x s hx => h.riskZ_odrsuw_eqL G hG hag τ' r x s
      (SigHom.lInj_of_isGdec hG (h.isGdec_back G hag x hx))) q

/-! #### odquws (variant 3) -/

include hG hag in
theorem rhoDec_leL (h : TIso φ id T T') (p : Path T') (y : S.Y) (b : S'.Act (φ.f y))
    (hp' : φ.LInj (h.back p).subtree) (hy : ∀ z, φ.f z = φ.f y → z = y) :
    rhoDec ownerInfo ag' G ε T' p (φ.f y) b ≤ rhoDec ownerInfo ag G ε T (h.back p) y (φ.actBack b) := by
  unfold rhoDec
  exact h.pmax_rmax_le _ _ fun τ' r => h.cmax_eqL G p hp' _ _ fun q => by
    rw [h.pmin_update_eqL G hG hag τ' r q y b hy, h.pmin_eqL G hG hag τ' r q]

include hG hag in
theorem rho_leL (h : TIso φ id T T') (p : Path T') (s : Step p.subtree)
    (hp' : φ.LInj (h.back p).subtree) :
    rho ownerInfo ag' G ε T' p s ≤ rho ownerInfo ag G ε T (h.back p) ((h.atPos p).stepBack s) := by
  unfold rho
  rcases (h.atPos p).actAt_stepBack s with ⟨h1, h2⟩ | ⟨y, b, h1, h2, -⟩
  · rw [h1, h2]
  · rw [h1, h2]
    exact h.rhoDec_leL G hG hag p y b hp' (hp' y (h.label_back_of_actAt p s h2))

include hG hag in
theorem Rb_odquws_leL (h : TIso φ id T T') (q : Path T') :
    Rb_odquws ownerInfo ag' G ε T' q ≤ Rb_odquws ownerInfo ag G ε T (h.back q) :=
  h.pathSum_le G hag _ _ (fun x s hx => h.rho_leL G hG hag x s
    (SigHom.lInj_of_isGdec hG (h.isGdec_back G hag x hx))) q

end values

end TIso

/-! ### The axiom -/

namespace RF

variable (R : RF K)

/-- (OIM) outsider information monotonicity: splitting information sets of agents outside the
group does not lower backward responsibility.  `h` renames the split tree `T₁` (over `S`) into
the coarse tree `T` (over `S'`) along a label map `φ.f` that may merge labels of one agent
(`ag' (φ.f y) = ag y`) but no label of a member of `G` (`φ.GInj ag G`); outcomes `q` of `T`
correspond to `h.back q` in `T₁`. -/
def OIM : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S S' : Sig) (φ : SigHom S S') (ag : OwnerMap S I) (ag' : OwnerMap S' I),
    (∀ y, ag' (φ.f y) = ag y) → ∀ (G : Group I), φ.GInj ag G →
    ∀ {T₁ : GTree S O K} {T : GTree S' O K} (h : TIso φ id T₁ T), T₁.WF → T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (q : Path T), q.subtree.isOutcome = true →
      R.Rb S' ag' T ε G q ≤ R.Rb S ag T₁ ε G (h.back q)

variable {R}

/-- a monotone transformation of the values keeps (OIM) (here the cap `min(·, 1)`) -/
theorem cap_OIM (hR : R.OIM) : R.cap.OIM := by
  intro I O _ S S' φ ag ag' hag G hG T₁ T h hT₁ hT ε _ q hq
  exact min_le_min_right 1 (hR S S' φ ag ag' hag G hG h hT₁ hT ε q hq)

/-- (OIM) is inherited by the subgroup closure: a merge that spares `G`'s labels spares every
subgroup's -/
theorem closure_OIM (hR : R.OIM) : R.closure.OIM := by
  intro I O _ S S' φ ag ag' hag G hG T₁ T h hT₁ hT ε _ q hq
  refine R.closure_Rb_le ag' T ε fun H hH => ?_
  exact (hR S S' φ ag ag' hag H (fun y z e hy => hG y z e (hH hy)) h hT₁ hT ε q hq).trans
    (R.le_closure_Rb ag T₁ ε hH _)

/-- (OIM) is inherited by the atom closure: a union `M'` of atoms of the coarse tree pulls back
to the union `M` of atoms of the split tree (the group's labels and their nesting are the same),
and the merge spares the fictitious group owning `M` -/
theorem atomClosure_OIM (hR : R.OIM) : R.atomClosure.OIM := by
  classical
  intro I O _ S S' φ ag ag' hag G hG T₁ T h hT₁ hT ε _ q hq
  refine R.atomClosure_Rb_le ag' T ε fun M' hM' => ?_
  obtain ⟨hM'G, hM'A⟩ := mem_atomSets.1 hM'
  set M : Finset S.Y := S.ys.toFinset.filter fun y => φ.f y ∈ M' with hMdef
  have hM : ∀ y, φ.f y ∈ M' ↔ y ∈ M := fun y => by
    simp [hMdef, S.mem_ys]
  have hMA : M ∈ atomSets ag T₁ G := by
    refine mem_atomSets.2 ⟨fun y hy => ?_, (h.atomClosed_iff hag hM).2 hM'A⟩
    have := mem_labelsOf.1 (hM'G ((hM y).2 hy))
    exact mem_labelsOf.2 (by rwa [hag y] at this)
  have hG' : φ.GInj (agFict ag M) ({none} : Finset (Option I)) := by
    intro y z e hy
    rw [agFict_mem_iff] at hy
    have hyG : ag y ∈ G := mem_labelsOf.1 ((mem_atomSets.1 hMA).1 hy)
    exact hG y z e hyG
  have := hR S S' φ (agFict ag M) (agFict ag' M') (agFict_compat hag hM) {none} hG' h hT₁ hT ε q hq
  exact this.trans (R.le_atomClosure_Rb ag T₁ ε hMA _)

end RF

/-! ### The verdicts (positive) -/

/-- strict causation is unchanged by a merge (equality) -/
theorem clbodm_OIM : (clbodm K).OIM := by
  intro I O _ S S' φ ag ag' hag G _ T₁ T h _ _ ε _ q _
  exact le_of_eq (h.Rb_clbodm_eq (ε := ε) (ε' := ε) G hag (fun _ => Iff.rfl) q)

/-- eodpsuw has (OIM): scenario embedding -/
theorem eodpsuw_OIM : (eodpsuw (ownerInfos K)).OIM := by
  intro I O _ S S' φ ag ag' hag G hG T₁ T h _ _ ε _ q _
  exact h.Rb_eodpsuw_leL G hG hag q

/-- odrsuw has (OIM) -/
theorem odrsuw_OIM : (odrsuw (ownerInfos K)).OIM := by
  intro I O _ S S' φ ag ag' hag G hG T₁ T h _ _ ε _ q _
  exact h.Rb_odrsuw_leL G hG hag q

/-- odquws (variant 3) has (OIM) -/
theorem odquws_OIM : (odquws (ownerInfos K)).OIM := by
  intro I O _ S S' φ ag ag' hag G hG T₁ T h _ _ ε _ q _
  exact h.Rb_odquws_leL G hG hag q

/-- eodpsuw.t (the atom closure of eodpsuw) has (OIM) -/
theorem eodpsuw_t_OIM : (eodpsuw_t K).OIM := RF.atomClosure_OIM eodpsuw_OIM
/-- odrsuw.t (the atom closure of odrsuw) has (OIM) -/
theorem odrsuw_t_OIM : (odrsuw_t K).OIM := RF.atomClosure_OIM odrsuw_OIM
/-- odrsuw.g (the subgroup closure of odrsuw) has (OIM) -/
theorem odrsuw_g_OIM : (odrsuw_g (ownerInfos K)).OIM := RF.closure_OIM odrsuw_OIM
/-- the caps eodpsuw.v and eodpsuw.tv have (OIM) -/
theorem eodpsuw_v_OIM : (eodpsuw_v K).OIM := RF.cap_OIM eodpsuw_OIM
theorem eodpsuw_tv_OIM : (eodpsuw_tv K).OIM := RF.cap_OIM eodpsuw_t_OIM

/-! ### The forward form -/

namespace TIso

section fwd
variable {S S' : Sig} {O : Type} {φ : SigHom S S'}
  {I : Type} [DecidableEq I] {ag : OwnerMap S I} {ag' : OwnerMap S' I} (G : Group I)
  {ε : Event O} [DecidablePred ε]
  (hG : φ.GInj ag G) (hag : ∀ y, ag' (φ.f y) = ag y)
  {T : GTree S O K} {T' : GTree S' O K}

/-- step maxima are monotone in the quantities at corresponding steps -/
theorem stepMax_le (h : TIso φ id T T') (Δ' : (q : Path T') → Step q.subtree → K)
    (Δ : (q : Path T) → Step q.subtree → K) (q : Path T')
    (hΔ : ∀ s : Step q.subtree, Δ' q s ≤ Δ (h.back q) ((h.atPos q).stepBack s)) :
    stepMax T' Δ' q ≤ stepMax T Δ (h.back q) := by
  rw [← h.stepMax_eq (fun x s => Δ (h.back x) ((h.atPos x).stepBack s)) Δ q fun _ => rfl]
  unfold stepMax
  rcases eq_or_ne (Step.all q.subtree) [] with e | e
  · simp [e, lmax]
  · exact lmax_mono _ e fun s _ => hΔ s

include hG hag in
theorem rho_eodpsuw_leL (h : TIso φ id T T') (p : Path T') (s : Step p.subtree)
    (hp' : φ.LInj (h.back p).subtree) :
    rho_eodpsuw ownerInfo ag' G ε T' p s ≤ rho_eodpsuw ownerInfo ag G ε T (h.back p) ((h.atPos p).stepBack s) := by
  unfold rho_eodpsuw
  exact h.pmax_rmax_le _ _ fun τ' r => h.riskZ_eodpsuw_eqL G hG hag τ' r p s hp'

include hG hag in
theorem Rf_eodpsuw_leL (h : TIso φ id T T') (q : Path T') (hq : φ.LInj (h.back q).subtree) :
    Rf_eodpsuw ownerInfo ag' G ε T' q ≤ Rf_eodpsuw ownerInfo ag G ε T (h.back q) :=
  h.stepMax_le _ _ q fun s => h.rho_eodpsuw_leL G hG hag q s hq

include hG hag in
theorem rho_odrsuw_leL (h : TIso φ id T T') (p : Path T') (s : Step p.subtree)
    (hp' : φ.LInj (h.back p).subtree) :
    rho_odrsuw ownerInfo ag' G ε T' p s ≤ rho_odrsuw ownerInfo ag G ε T (h.back p) ((h.atPos p).stepBack s) := by
  unfold rho_odrsuw
  exact h.pmax_rmax_le _ _ fun τ' r => h.riskZ_odrsuw_eqL G hG hag τ' r p s hp'

include hG hag in
theorem Rf_odrsuw_leL (h : TIso φ id T T') (q : Path T') (hq : φ.LInj (h.back q).subtree) :
    Rf_odrsuw ownerInfo ag' G ε T' q ≤ Rf_odrsuw ownerInfo ag G ε T (h.back q) :=
  h.stepMax_le _ _ q fun s => h.rho_odrsuw_leL G hG hag q s hq

include hG hag in
theorem Rf_odquws_leL (h : TIso φ id T T') (q : Path T') (hq : φ.LInj (h.back q).subtree) :
    Rf_odquws ownerInfo ag' G ε T' q ≤ Rf_odquws ownerInfo ag G ε T (h.back q) := by
  unfold Rf_odquws influence
  exact h.pmax_rmax_le _ _ fun τ' r => h.cmax_eqL G q hq _ _ fun q' => by
    rw [h.pmax_eqL G hG hag τ' r q', h.pmin_eqL G hG hag τ' r q']

end fwd

end TIso

namespace RF

variable (R : RF K)

/-- (OIMf) the forward form of (OIM): splitting information sets of agents outside the group
does not lower forward responsibility at the group's decision nodes -/
def OIMf : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S S' : Sig) (φ : SigHom S S') (ag : OwnerMap S I) (ag' : OwnerMap S' I),
    (∀ y, ag' (φ.f y) = ag y) → ∀ (G : Group I), φ.GInj ag G →
    ∀ {T₁ : GTree S O K} {T : GTree S' O K} (h : TIso φ id T₁ T), T₁.WF → T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (q : Path T), q.subtree.isGdec ag' G = true →
      R.Rf S' ag' T ε G q ≤ R.Rf S ag T₁ ε G (h.back q)

/-- the auxiliary strong forward form: at every node whose information set is not split (the
form inherited by the atom closure, whose fictitious groups need not own the node) -/
def OIMfL : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S S' : Sig) (φ : SigHom S S') (ag : OwnerMap S I) (ag' : OwnerMap S' I),
    (∀ y, ag' (φ.f y) = ag y) → ∀ (G : Group I), φ.GInj ag G →
    ∀ {T₁ : GTree S O K} {T : GTree S' O K} (h : TIso φ id T₁ T), T₁.WF → T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (q : Path T), φ.LInj (h.back q).subtree →
      R.Rf S' ag' T ε G q ≤ R.Rf S ag T₁ ε G (h.back q)

variable {R}

theorem OIMf_of_OIMfL (hR : R.OIMfL) : R.OIMf := by
  intro I O _ S S' φ ag ag' hag G hG T₁ T h hT₁ hT ε _ q hq
  exact hR S S' φ ag ag' hag G hG h hT₁ hT ε q
    (SigHom.lInj_of_isGdec hG (h.isGdec_back G hag q hq))

theorem cap_OIMfL (hR : R.OIMfL) : R.cap.OIMfL := by
  intro I O _ S S' φ ag ag' hag G hG T₁ T h hT₁ hT ε _ q hq
  exact min_le_min_right 1 (hR S S' φ ag ag' hag G hG h hT₁ hT ε q hq)

theorem closure_OIMfL (hR : R.OIMfL) : R.closure.OIMfL := by
  intro I O _ S S' φ ag ag' hag G hG T₁ T h hT₁ hT ε _ q hq
  refine R.closure_Rf_le ag' T ε fun H hH => ?_
  exact (hR S S' φ ag ag' hag H (fun y z e hy => hG y z e (hH hy)) h hT₁ hT ε q hq).trans
    (R.le_closure_Rf ag T₁ ε hH _)

theorem atomClosure_OIMfL (hR : R.OIMfL) : R.atomClosure.OIMfL := by
  classical
  intro I O _ S S' φ ag ag' hag G hG T₁ T h hT₁ hT ε _ q hq
  refine R.atomClosure_Rf_le ag' T ε fun M' hM' => ?_
  obtain ⟨hM'G, hM'A⟩ := mem_atomSets.1 hM'
  set M : Finset S.Y := S.ys.toFinset.filter fun y => φ.f y ∈ M' with hMdef
  have hM : ∀ y, φ.f y ∈ M' ↔ y ∈ M := fun y => by
    simp [hMdef, S.mem_ys]
  have hMA : M ∈ atomSets ag T₁ G := by
    refine mem_atomSets.2 ⟨fun y hy => ?_, (h.atomClosed_iff hag hM).2 hM'A⟩
    have := mem_labelsOf.1 (hM'G ((hM y).2 hy))
    exact mem_labelsOf.2 (by rwa [hag y] at this)
  have hG' : φ.GInj (agFict ag M) ({none} : Finset (Option I)) := by
    intro y z e hy
    rw [agFict_mem_iff] at hy
    have hyG : ag y ∈ G := mem_labelsOf.1 ((mem_atomSets.1 hMA).1 hy)
    exact hG y z e hyG
  have := hR S S' φ (agFict ag M) (agFict ag' M') (agFict_compat hag hM) {none} hG' h hT₁ hT ε q hq
  exact this.trans (R.le_atomClosure_Rf ag T₁ ε hMA _)

end RF

theorem clbodm_OIMfL : (clbodm K).OIMfL := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => le_rfl

theorem eodpsuw_OIMfL : (eodpsuw (ownerInfos K)).OIMfL := by
  intro I O _ S S' φ ag ag' hag G hG T₁ T h _ _ ε _ q hq
  exact h.Rf_eodpsuw_leL G hG hag q hq

theorem odrsuw_OIMfL : (odrsuw (ownerInfos K)).OIMfL := by
  intro I O _ S S' φ ag ag' hag G hG T₁ T h _ _ ε _ q hq
  exact h.Rf_odrsuw_leL G hG hag q hq

theorem odquws_OIMfL : (odquws (ownerInfos K)).OIMfL := by
  intro I O _ S S' φ ag ag' hag G hG T₁ T h _ _ ε _ q hq
  exact h.Rf_odquws_leL G hG hag q hq

theorem clbodm_OIMf : (clbodm K).OIMf := RF.OIMf_of_OIMfL clbodm_OIMfL
theorem odquws_OIMf : (odquws (ownerInfos K)).OIMf := RF.OIMf_of_OIMfL odquws_OIMfL
theorem odrsuw_OIMf : (odrsuw (ownerInfos K)).OIMf := RF.OIMf_of_OIMfL odrsuw_OIMfL
theorem eodpsuw_OIMf : (eodpsuw (ownerInfos K)).OIMf := RF.OIMf_of_OIMfL eodpsuw_OIMfL
theorem eodpsuw_t_OIMf : (eodpsuw_t K).OIMf := RF.OIMf_of_OIMfL (RF.atomClosure_OIMfL eodpsuw_OIMfL)
theorem odrsuw_t_OIMf : (odrsuw_t K).OIMf := RF.OIMf_of_OIMfL (RF.atomClosure_OIMfL odrsuw_OIMfL)
theorem odrsuw_g_OIMf : (odrsuw_g (ownerInfos K)).OIMf := RF.OIMf_of_OIMfL (RF.closure_OIMfL odrsuw_OIMfL)
theorem eodpsuw_v_OIMf : (eodpsuw_v K).OIMf := RF.OIMf_of_OIMfL (RF.cap_OIMfL eodpsuw_OIMfL)
theorem eodpsuw_tv_OIMf : (eodpsuw_tv K).OIMf :=
  RF.OIMf_of_OIMfL (RF.cap_OIMfL (RF.atomClosure_OIMfL eodpsuw_OIMfL))

end Responsibility
