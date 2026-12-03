import Responsibility.PRIMA.Contrib

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# The axioms on member contributions and their verdicts (PRIMA 2022, Section 3)

* (KSym) knowledge symmetry: the same action in the same information set gets the same
  contribution (`MC.KSym`);
* (AMC) avoidance of member contribution: if `a` surely avoids the event and every other
  action surely leads to it, `r(a) = 0` (`MC.AMC`); (AMC^∼) the same with the hypothesis at
  every node of the information set (`MC.AMCt`);
* (FMC) full member contribution: if `a` surely leads to the event, every other action surely
  avoids it and there is another action, `r(a) = 1` (`MC.FMC`); (FMC^∼) likewise (`MC.FMCt`).

"Surely leads to" is "every outcome below lies in the event" (`GTree.certain`), the paper's
`B(c_v(a)) ∩ V_o ⊆ ε`.  (AMC) ⇒ (AMC^∼) and (FMC) ⇒ (FMC^∼) (`MC.AMCt_of_AMC`,
`MC.FMCt_of_FMC`), as the paper notes.

Verdicts (generic ordered field `K`, the paper's information model `ownerInfos K`):

| | (KSym) | (AMC) | (AMC^∼) | (FMC) | (FMC^∼) |
|---|---|---|---|---|---|
| `r^like` (`MC.like`) | ✗ | ✓ | ✓ | ✓ | ✓ |
| `r^like`, known `γ` (`MC.likeKn`) | ✗ | ✓ | ✓ | ✗ | ✗ |
| `r^risk` (`MC.risk`) | ✓ | ✗ | ✓ | ✓ | ✓ |
| `r^negl` (`MC.negl`) | ✓ | ✓ | ✓ | ✗ | ✓ |

The counterexamples are the paper's coordination game (`PRIMAex.Coord`) and, for the known
`γ`, a tree in which the successor of the dooming action shares its information set with a
harmless node (`PRIMAex.KnownGamma`).
-/

namespace Responsibility

namespace PRIMA

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem isGdec_of_labelP {I : Type} [DecidableEq I] {S : Sig} {O : Type} (ag : OwnerMap S I)
    (G : Group I) {t : GTree S O K} {y : S.Y} (h : t.label? = some y) (hy : ag y ∈ G) :
    t.isGdec ag G = true := by
  cases t with
  | decision y' _ =>
    simp only [GTree.label?, Option.some.injEq] at h
    subst h
    simp [GTree.isGdec, hy]
  | outcome _ => simp [GTree.label?] at h
  | ambiguity _ _ => simp [GTree.label?] at h
  | chance _ _ _ => simp [GTree.label?] at h

namespace MC

variable (r : MC K)

/-- (KSym) knowledge symmetry -/
def KSym : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p p' : Path T) (s : Step p.subtree)
      (s' : Step p'.subtree) (y : S.Y) (a : S.Act y), s.actAt = some ⟨y, a⟩ →
      s'.actAt = some ⟨y, a⟩ → ag y ∈ G → r.r S ag T ε G p s = r.r S ag T ε G p' s'

/-- (AMC) avoidance of member contribution -/
def AMC : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) (s : Step p.subtree)
      (y : S.Y) (a : S.Act y), s.actAt = some ⟨y, a⟩ → ag y ∈ G →
      s.target.certain (fun o => ¬ ε o) = true →
      (∀ s' : Step p.subtree, s' ≠ s → s'.target.certain ε = true) →
      r.r S ag T ε G p s = 0

/-- (AMC^∼) avoidance of member contribution in information branches -/
def AMCt : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) (s : Step p.subtree)
      (y : S.Y) (a : S.Act y), s.actAt = some ⟨y, a⟩ → ag y ∈ G →
      (∀ (q : Path T) (sq : Step q.subtree) (b : S.Act y), sq.actAt = some ⟨y, b⟩ →
        (b = a → sq.target.certain (fun o => ¬ ε o) = true) ∧
          (b ≠ a → sq.target.certain ε = true)) →
      r.r S ag T ε G p s = 0

/-- (FMC) full member contribution -/
def FMC : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) (s : Step p.subtree)
      (y : S.Y) (a : S.Act y), s.actAt = some ⟨y, a⟩ → ag y ∈ G →
      s.target.certain ε = true →
      (∀ s' : Step p.subtree, s' ≠ s → s'.target.certain (fun o => ¬ ε o) = true) →
      (∃ s' : Step p.subtree, s' ≠ s) →
      r.r S ag T ε G p s = 1

/-- (FMC^∼) full member contribution in information branches -/
def FMCt : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) (s : Step p.subtree)
      (y : S.Y) (a : S.Act y), s.actAt = some ⟨y, a⟩ → ag y ∈ G →
      (∀ (q : Path T) (sq : Step q.subtree) (b : S.Act y), sq.actAt = some ⟨y, b⟩ →
        (b = a → sq.target.certain ε = true) ∧
          (b ≠ a → sq.target.certain (fun o => ¬ ε o) = true)) →
      (∃ b : S.Act y, b ≠ a) →
      r.r S ag T ε G p s = 1

/-! ### Relations -/

theorem AMCt_of_AMC (h : r.AMC) : r.AMCt := by
  intro I O _ S ag T hT ε _ G p s y a hs hy H
  have hlab := Step.label_of_actAt s hs
  refine h S ag T hT ε G p s y a hs hy ((H p s a hs).1 rfl) fun s' hne => ?_
  obtain ⟨b, hb⟩ := actAt_of_label hlab s'
  refine (H p s' b hb).2 fun e => hne ?_
  subst e
  exact Step.eq_of_actAt hb hs

theorem FMCt_of_FMC (h : r.FMC) : r.FMCt := by
  intro I O _ S ag T hT ε _ G p s y a hs hy H hex
  have hlab := Step.label_of_actAt s hs
  refine h S ag T hT ε G p s y a hs hy ((H p s a hs).1 rfl) (fun s' hne => ?_) ?_
  · obtain ⟨b, hb⟩ := actAt_of_label hlab s'
    refine (H p s' b hb).2 fun e => hne ?_
    subst e
    exact Step.eq_of_actAt hb hs
  · obtain ⟨b, hba⟩ := hex
    obtain ⟨sb, hsb⟩ := exists_step_of_label hlab b
    refine ⟨sb, fun e => hba ?_⟩
    subst e
    rw [hs] at hsb
    simpa using hsb.symm

/-- the axioms only depend on the values at decision steps of group members -/
theorem KSym_of_eqOn {r r' : MC K} (he : r.EqOn r') (h : r.KSym) : r'.KSym := by
  intro I O _ S ag T hT ε _ G p p' s s' y a hs hs' hy
  have hp := isGdec_of_labelP ag G (Step.label_of_actAt s hs) hy
  have hp' := isGdec_of_labelP ag G (Step.label_of_actAt s' hs') hy
  rw [← he S ag T hT ε G p hp s, ← he S ag T hT ε G p' hp' s']
  exact h S ag T hT ε G p p' s s' y a hs hs' hy

theorem AMC_of_eqOn {r r' : MC K} (he : r.EqOn r') (h : r.AMC) : r'.AMC := by
  intro I O _ S ag T hT ε _ G p s y a hs hy h1 h2
  rw [← he S ag T hT ε G p (isGdec_of_labelP ag G (Step.label_of_actAt s hs) hy) s]
  exact h S ag T hT ε G p s y a hs hy h1 h2

theorem AMCt_of_eqOn {r r' : MC K} (he : r.EqOn r') (h : r.AMCt) : r'.AMCt := by
  intro I O _ S ag T hT ε _ G p s y a hs hy h1
  rw [← he S ag T hT ε G p (isGdec_of_labelP ag G (Step.label_of_actAt s hs) hy) s]
  exact h S ag T hT ε G p s y a hs hy h1

theorem FMC_of_eqOn {r r' : MC K} (he : r.EqOn r') (h : r.FMC) : r'.FMC := by
  intro I O _ S ag T hT ε _ G p s y a hs hy h1 h2 h3
  rw [← he S ag T hT ε G p (isGdec_of_labelP ag G (Step.label_of_actAt s hs) hy) s]
  exact h S ag T hT ε G p s y a hs hy h1 h2 h3

theorem FMCt_of_eqOn {r r' : MC K} (he : r.EqOn r') (h : r.FMCt) : r'.FMCt := by
  intro I O _ S ag T hT ε _ G p s y a hs hy h1 h2
  rw [← he S ag T hT ε G p (isGdec_of_labelP ag G (Step.label_of_actAt s hs) hy) s]
  exact h S ag T hT ε G p s y a hs hy h1 h2

end MC

/-! ### Core lemmas -/

section core
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} (ag : OwnerMap S I) (G : Group I)
  (ε : Event O) [DecidablePred ε]

theorem Step.target_WF {t : GTree S O K} (ht : t.WF) (s : Step t) : s.target.WF :=
  ht.subtree (Path.cons s .here)

theorem gammaT_eq_zero_of_certain_not {t : GTree S O K} (ht : t.WF)
    (h : t.certain (fun o => ¬ ε o) = true) : gammaT ag G ε t = 0 :=
  le_antisymm ((pmin_le _ S.defaultProfile).trans ((pmin_le _ S.defaultProfile).trans
      ((rmin_le _ (Res.default t)).trans (like_eq_zero_of_certain_not ag G ε _ _ t h _).le)))
    (gammaT_nonneg ag G ε ht)

theorem gammaT_eq_one_of_certain {t : GTree S O K} (ht : t.WF) (h : t.certain ε = true) :
    gammaT ag G ε t = 1 :=
  le_antisymm (gammaT_le_one ag G ε ht)
    (le_pmin fun σ => le_pmin fun τ => le_rmin fun r => (like_eq_one_of_certain ag G ε σ τ t ht h r).ge)

/-- the guaranteed likelihood does not decrease along a decision step -/
theorem gammaT_le_target {t : GTree S O K} (ht : t.WF) (s : Step t) {y : S.Y} {a : S.Act y}
    (hs : s.actAt = some ⟨y, a⟩) : gammaT ag G ε t ≤ gammaT ag G ε s.target := by
  cases s with
  | dec a' => exact gammaT_decision_le ag G ε ht a'
  | amb _ => cases hs
  | chn _ => cases hs

variable {T : GTree S O K} (hT : T.WF)
include hT

/-- committing to an action whose target is harmless gives likelihood `0` at a group node -/
theorem likeAt_update_eq_zero {q : Path T} {y : S.Y} (hq : q.subtree.label? = some y)
    (hy : ag y ∈ G) (b : S.Act y)
    (hb : ∀ sb : Step q.subtree, sb.actAt = some ⟨y, b⟩ → sb.target.certain (fun o => ¬ ε o) = true)
    (σ τ : Profile S) (r : Res T) : likeAt ag G ε (Function.update σ y b) τ T r q = 0 := by
  obtain ⟨sb, hsb⟩ := exists_step_of_label hq b
  unfold likeAt
  rw [like_update_step ag G ε (hT.subtree q) sb hsb hy _ σ τ]
  exact like_eq_zero_of_certain_not ag G ε σ τ _ (hb sb hsb) _

/-- committing to an action whose target is doomed gives likelihood `1` at a group node -/
theorem likeAt_update_eq_one {q : Path T} {y : S.Y} (hq : q.subtree.label? = some y)
    (hy : ag y ∈ G) (a : S.Act y)
    (ha : ∀ sa : Step q.subtree, sa.actAt = some ⟨y, a⟩ → sa.target.certain ε = true)
    (σ τ : Profile S) (r : Res T) : likeAt ag G ε (Function.update σ y a) τ T r q = 1 := by
  obtain ⟨sa, hsa⟩ := exists_step_of_label hq a
  unfold likeAt
  rw [like_update_step ag G ε (hT.subtree q) sa hsa hy _ σ τ]
  exact like_eq_one_of_certain ag G ε σ τ _ (Step.target_WF (hT.subtree q) sa) (ha sa hsa) _

/-- the per-scenario risk term at a group node `q` where `a` dooms and `b` is harmless -/
theorem riskTerm_eq_one {q : Path T} {y : S.Y} (hq : q.subtree.label? = some y)
    (hy : ag y ∈ G) (a b : S.Act y)
    (ha : ∀ sa : Step q.subtree, sa.actAt = some ⟨y, a⟩ → sa.target.certain ε = true)
    (hb : ∀ sb : Step q.subtree, sb.actAt = some ⟨y, b⟩ → sb.target.certain (fun o => ¬ ε o) = true)
    (τ : Profile S) (r : Res T) :
    (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) -
      (pmin fun σ => likeAt ag G ε σ τ T r q) = 1 := by
  have h1 : (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) = 1 :=
    (pmin_congr fun σ => likeAt_update_eq_one ag G ε hT hq hy a ha σ τ r).trans
      (lmin_eq_const _ S.allProfiles_ne_nil fun _ _ => rfl)
  have h2 : (pmin fun σ => likeAt ag G ε σ τ T r q) = 0 := by
    refine le_antisymm ?_ (le_pmin fun σ => likeAt_nonneg ag G ε σ τ hT r q)
    refine (pmin_le _ (Function.update S.defaultProfile y b)).trans ?_
    rw [likeAt_update_eq_zero ag G ε hT hq hy b hb]
  rw [h1, h2, sub_zero]

/-- under the paper's information model, the risk of `a` is `1` if `a` dooms and `b` is
harmless at some node of the information set -/
theorem rho_eq_one_of {p : Path T} (s : Step p.subtree) {y : S.Y} {a : S.Act y}
    (hs : s.actAt = some ⟨y, a⟩) (hy : ag y ∈ G) {q : Path T} (hq : q.subtree.label? = some y)
    (b : S.Act y)
    (ha : ∀ sa : Step q.subtree, sa.actAt = some ⟨y, a⟩ → sa.target.certain ε = true)
    (hb : ∀ sb : Step q.subtree, sb.actAt = some ⟨y, b⟩ → sb.target.certain (fun o => ¬ ε o) = true) :
    rho ownerInfo ag G ε T p s = 1 := by
  refine le_antisymm (rho_le_one ownerInfo ag G ε hT p s) ?_
  have hlab := Step.label_of_actAt s hs
  unfold rho
  rw [hs]
  simp only
  unfold rhoDec
  refine le_trans ?_ (le_pmax _ S.defaultProfile)
  refine le_trans ?_ (le_rmax _ (Res.default T))
  refine le_trans ?_ (le_cmax ownerInfo ag G p _ ((ownerInfo_mem_cls ag G hlab q).2 hq))
  rw [riskTerm_eq_one ag G ε hT hq hy a b ha hb]

/-- the risk of `b` is `0` if `b` is harmless at every node of the information set -/
theorem rho_eq_zero_of {p : Path T} (s : Step p.subtree) {y : S.Y} {b : S.Act y}
    (hs : s.actAt = some ⟨y, b⟩) (hy : ag y ∈ G)
    (hb : ∀ (q : Path T) (sb : Step q.subtree), sb.actAt = some ⟨y, b⟩ →
      sb.target.certain (fun o => ¬ ε o) = true) :
    rho ownerInfo ag G ε T p s = 0 := by
  refine le_antisymm ?_ (rho_nonneg ownerInfo ag G ε p s)
  have hlab := Step.label_of_actAt s hs
  unfold rho
  rw [hs]
  simp only
  unfold rhoDec
  refine pmax_le fun τ => rmax_le fun r => cmax_le ownerInfo ag G fun q hq => ?_
  have hq' := (ownerInfo_mem_cls ag G hlab q).1 hq
  have h1 : (pmin fun σ => likeAt ag G ε (Function.update σ y b) τ T r q) ≤ 0 :=
    (pmin_le _ S.defaultProfile).trans
      (likeAt_update_eq_zero ag G ε hT hq' hy b (hb q) _ τ r).le
  have h2 : 0 ≤ pmin fun σ => likeAt ag G ε σ τ T r q :=
    le_pmin fun σ => likeAt_nonneg ag G ε σ τ hT r q
  linarith

omit hT in
/-- the risk under the paper's information model depends on the position only through its
label -/
theorem rho_eq_of_label {p p' : Path T} (s : Step p.subtree) (s' : Step p'.subtree) {y : S.Y}
    {a : S.Act y} (hs : s.actAt = some ⟨y, a⟩) (hs' : s'.actAt = some ⟨y, a⟩) :
    rho ownerInfo ag G ε T p s = rho ownerInfo ag G ε T p' s' := by
  have hl := Step.label_of_actAt s hs
  have hl' := Step.label_of_actAt s' hs'
  unfold rho
  rw [hs, hs']
  simp only
  unfold rhoDec
  refine pmax_congr fun τ => rmax_congr fun r => ?_
  unfold cmax
  exact lmax_eq_of_mem_iff _ (InfoModel.cls_ne_nil _ _ _ _ _) (InfoModel.cls_ne_nil _ _ _ _ _)
    fun q => (ownerInfo_mem_cls ag G hl q).trans (ownerInfo_mem_cls ag G hl' q).symm

omit hT in
/-- the minimal risk at a node with label `y`, as a minimum over the actions of `y` -/
theorem rhoMin_eq_of_label {p : Path T} {y : S.Y} (hl : p.subtree.label? = some y) :
    rhoMin ownerInfo ag G ε T p = lmin (fun b => rhoDec ownerInfo ag G ε T p y b) (S.act y).elems := by
  unfold rhoMin
  refine lmin_steps_of_label hl _ _ fun s b hs => ?_
  unfold rho
  rw [hs]

omit hT in
theorem rhoMin_eq_of_label' {p p' : Path T} {y : S.Y} (hl : p.subtree.label? = some y)
    (hl' : p'.subtree.label? = some y) :
    rhoMin ownerInfo ag G ε T p = rhoMin ownerInfo ag G ε T p' := by
  rw [rhoMin_eq_of_label ag G ε hl, rhoMin_eq_of_label ag G ε hl']
  refine lmin_congr _ fun b _ => ?_
  obtain ⟨s, hs⟩ := exists_step_of_label hl b
  obtain ⟨s', hs'⟩ := exists_step_of_label hl' b
  have e := rho_eq_of_label ag G ε s s' hs hs'
  unfold rho at e
  rw [hs, hs'] at e
  exact e

end core

/-! ### Verdicts for `r^like` -/

theorem MClike_AMC : (MC.like K).AMC := by
  intro I O _ S ag T hT ε _ G p s y a hs hy h1 h2
  show dgammaT ag G ε p.subtree s = 0
  unfold dgammaT
  have hp := hT.subtree p
  have e1 : gammaT ag G ε s.target = 0 :=
    gammaT_eq_zero_of_certain_not ag G ε (Step.target_WF hp s) h1
  have e2 : gammaT ag G ε p.subtree = 0 :=
    le_antisymm ((gammaT_le_target ag G ε hp s hs).trans e1.le) (gammaT_nonneg ag G ε hp)
  rw [e1, e2, sub_zero]

theorem MClike_FMC : (MC.like K).FMC := by
  intro I O _ S ag T hT ε _ G p s y a hs hy h1 h2 ⟨s', hne⟩
  show dgammaT ag G ε p.subtree s = 1
  unfold dgammaT
  have hp := hT.subtree p
  obtain ⟨b, hb⟩ := actAt_of_label (Step.label_of_actAt s hs) s'
  have e1 : gammaT ag G ε s.target = 1 := gammaT_eq_one_of_certain ag G ε (Step.target_WF hp s) h1
  have e2 : gammaT ag G ε p.subtree = 0 :=
    le_antisymm ((gammaT_le_target ag G ε hp s' hb).trans
      (gammaT_eq_zero_of_certain_not ag G ε (Step.target_WF hp s') (h2 s' hne)).le)
      (gammaT_nonneg ag G ε hp)
  rw [e1, e2, sub_zero]

theorem MClike_AMCt : (MC.like K).AMCt := MC.AMCt_of_AMC _ MClike_AMC
theorem MClike_FMCt : (MC.like K).FMCt := MC.FMCt_of_FMC _ MClike_FMC

/-! ### Verdicts for `r^risk` (H&H's `ρ`; the printed form by agreement) -/

theorem MCrho_KSym : (MC.rho (ownerInfos K)).KSym :=
  fun S ag T _ ε _ G p p' s s' y a hs hs' _ => rho_eq_of_label ag G ε s s' hs hs'

theorem MCrho_FMC : (MC.rho (ownerInfos K)).FMC := by
  intro I O _ S ag T hT ε _ G p s y a hs hy h1 h2 ⟨s', hne⟩
  have hlab := Step.label_of_actAt s hs
  obtain ⟨b, hb⟩ := actAt_of_label hlab s'
  refine rho_eq_one_of ag G ε hT s hs hy hlab b (fun sa hsa => ?_) (fun sb hsb => ?_)
  · rw [Step.eq_of_actAt hsa hs]; exact h1
  · rw [Step.eq_of_actAt hsb hb]; exact h2 s' hne

theorem MCrho_AMCt : (MC.rho (ownerInfos K)).AMCt := by
  intro I O _ S ag T hT ε _ G p s y a hs hy H
  exact rho_eq_zero_of ag G ε hT s hs hy fun q sb hsb => (H q sb a hsb).1 rfl

theorem MCrho_FMCt : (MC.rho (ownerInfos K)).FMCt := MC.FMCt_of_FMC _ MCrho_FMC

theorem MCrisk_eqOn : (MC.risk (ownerInfos K)).EqOn (MC.rho (ownerInfos K)) :=
  MC.risk_eqOn_rho _ MC.ownerInfos_sameLabel

theorem MCrisk_KSym : (MC.risk (ownerInfos K)).KSym := MC.KSym_of_eqOn MCrisk_eqOn.symm MCrho_KSym
theorem MCrisk_FMC : (MC.risk (ownerInfos K)).FMC := MC.FMC_of_eqOn MCrisk_eqOn.symm MCrho_FMC
theorem MCrisk_AMCt : (MC.risk (ownerInfos K)).AMCt := MC.AMCt_of_eqOn MCrisk_eqOn.symm MCrho_AMCt
theorem MCrisk_FMCt : (MC.risk (ownerInfos K)).FMCt := MC.FMCt_of_eqOn MCrisk_eqOn.symm MCrho_FMCt

/-! ### Verdicts for `r^negl` (H&H's `Δρ`; the printed form by agreement) -/

theorem MCdrho_KSym : (MC.drho (ownerInfos K)).KSym := by
  intro I O _ S ag T _ ε _ G p p' s s' y a hs hs' _
  show drho ownerInfo ag G ε T p s = drho ownerInfo ag G ε T p' s'
  unfold drho
  rw [rho_eq_of_label ag G ε s s' hs hs',
    rhoMin_eq_of_label' ag G ε (Step.label_of_actAt s hs) (Step.label_of_actAt s' hs')]

theorem MCdrho_AMC : (MC.drho (ownerInfos K)).AMC := by
  intro I O _ S ag T hT ε _ G p s y a hs hy h1 h2
  show drho ownerInfo ag G ε T p s = 0
  have hlab := Step.label_of_actAt s hs
  have hmin : rhoMin ownerInfo ag G ε T p = rho ownerInfo ag G ε T p s := by
    refine lmin_eq_of_le _ (Step.mem_all s) fun s' _ => ?_
    by_cases hne : s' = s
    · rw [hne]
    · obtain ⟨b, hb⟩ := actAt_of_label hlab s'
      rw [rho_eq_one_of ag G ε hT s' hb hy hlab a (fun sa hsa => ?_) (fun sb hsb => ?_)]
      · exact rho_le_one ownerInfo ag G ε hT p s
      · rw [Step.eq_of_actAt hsa hb]; exact h2 s' hne
      · rw [Step.eq_of_actAt hsb hs]; exact h1
  unfold drho
  rw [hmin, sub_self]

theorem MCdrho_FMCt : (MC.drho (ownerInfos K)).FMCt := by
  intro I O _ S ag T hT ε _ G p s y a hs hy H ⟨b, hba⟩
  show drho ownerInfo ag G ε T p s = 1
  have hlab := Step.label_of_actAt s hs
  obtain ⟨sb, hsb⟩ := exists_step_of_label hlab b
  have e1 : rho ownerInfo ag G ε T p s = 1 :=
    rho_eq_one_of ag G ε hT s hs hy hlab b (fun sa hsa => (H p sa a hsa).1 rfl)
      (fun sb' hsb' => (H p sb' b hsb').2 hba)
  have e2 : rhoMin ownerInfo ag G ε T p = 0 := by
    refine le_antisymm ?_ (rhoMin_nonneg ownerInfo ag G ε p)
    refine (rhoMin_le ownerInfo ag G ε p sb).trans ?_
    rw [rho_eq_zero_of ag G ε hT sb hsb hy fun q sq hsq => (H q sq b hsq).2 hba]
  unfold drho
  rw [e1, e2, sub_zero]

theorem MCdrho_AMCt : (MC.drho (ownerInfos K)).AMCt := MC.AMCt_of_AMC _ MCdrho_AMC

theorem MCnegl_eqOn : (MC.negl (ownerInfos K)).EqOn (MC.drho (ownerInfos K)) :=
  MC.negl_eqOn_drho _ MC.ownerInfos_sameLabel

theorem MCnegl_KSym : (MC.negl (ownerInfos K)).KSym := MC.KSym_of_eqOn MCnegl_eqOn.symm MCdrho_KSym
theorem MCnegl_AMC : (MC.negl (ownerInfos K)).AMC := MC.AMC_of_eqOn MCnegl_eqOn.symm MCdrho_AMC
theorem MCnegl_AMCt : (MC.negl (ownerInfos K)).AMCt := MC.AMCt_of_eqOn MCnegl_eqOn.symm MCdrho_AMCt
theorem MCnegl_FMCt : (MC.negl (ownerInfos K)).FMCt := MC.FMCt_of_eqOn MCnegl_eqOn.symm MCdrho_FMCt

/-! ### Verdicts for `r^like` with the known guaranteed likelihood -/

theorem MClikeKn_AMC : (MC.likeKn (ownerInfos K)).AMC := by
  intro I O _ S ag T hT ε _ G p s y a hs hy h1 h2
  show likeKnP ownerInfo ag G ε T p s = 0
  have hp := hT.subtree p
  have e1 : gammaT ag G ε s.target = 0 :=
    gammaT_eq_zero_of_certain_not ag G ε (Step.target_WF hp s) h1
  have e2 : gammaT ag G ε p.subtree = 0 :=
    le_antisymm ((gammaT_le_target ag G ε hp s hs).trans e1.le) (gammaT_nonneg ag G ε hp)
  have k0 : ∀ x : Path T, gamma ag G ε T x = 0 → gammaKn ownerInfo ag G ε T x = 0 := fun x hx =>
    le_antisymm ((lmin_le _ (ownerInfo.self_mem T ag G x)).trans hx.le)
      (lmin_nonneg _ (InfoModel.cls_ne_nil _ _ _ _ _) fun q _ => gamma_nonneg ag G ε hT q)
  unfold likeKnP
  rw [k0 _ ((gamma_snoc ag G ε T p s).trans e1), k0 _ e2, sub_zero]

theorem MClikeKn_AMCt : (MC.likeKn (ownerInfos K)).AMCt := MC.AMCt_of_AMC _ MClikeKn_AMC

end PRIMA

end Responsibility
