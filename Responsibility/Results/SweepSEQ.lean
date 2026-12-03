import Responsibility.Results.CalbSeq
import Responsibility.Results.SweepPCont

/-!
# Sweep: (SEQ) for the variants of Heitzig and Hiller 1–4

(SEQ) (`RF.SEQ`, `Results/CalbSeq.lean`): a subtree `u` of one member `i` (no ambiguity, its
labels nowhere else) is replaced by the lottery of a strategy `σ₀` minimising the probability of
the event in `u`; (i) backward values outside the hole are kept, (ii) inside, the value is the
value at an outcome of the lottery plus the value in `u` taken alone.  The prototype's p✓ for
lbods (1), quwods (2), odquws (3), odquwns (4) is confirmed (`lbods_SEQ` … `odquwns_SEQ`).  (Strict
causation fails it: `clbodm_not_SEQ`, `Results/SweepSEQ_clbodm.lean`.)

All four are path sums of a per-decision quantity.
* **Outside the holes** the quantity is unchanged: the guaranteed likelihood of a subtree is
  kept by the graft (`gammaT_graft`: the group's optimum over its own choices in `u` is attained
  by `σ₀`, `Graft.pmin_like_graft`); the minimax likelihood of a class (variant 2) is kept since
  a profile `σ` in the new tree plays as `σ` with `u` played by `σ₀` in the old one
  (`likeAt_graft`), which does not raise any likelihood (`likeAt_hatP_le`); the risks of
  variants 3, 4 compare optima, which the graft keeps (`Graft.optCorr_play`).  The classes of
  `ownerInfo` correspond along the graft because the labels of `u` occur nowhere else.
* **Inside the hole** every quantity is that of `u` alone: the classes of positions in `u` stay
  in `u` (hypothesis S2), the likelihoods there are those of `u` under the restricted resolution,
  and restriction is surjective (`Res.restrict_surj`).  Unlike variant 6 no reachability is
  involved, so the path to the hole need not be clean.
* The lottery has no decision node: the new path sum stops at the hole.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type}

/-! ### Generic facts -/

theorem rmax_rel {T T' : GTree S O K} (R : Res T → Res T' → Prop) (f : Res T → K) (f' : Res T' → K)
    (hf : ∀ r r', R r r' → f r = f' r') (h1 : ∀ r, ∃ r', R r r') (h2 : ∀ r', ∃ r, R r r') :
    rmax T f = rmax T' f' :=
  le_antisymm (rmax_le fun r => let ⟨r', h⟩ := h1 r; (hf r r' h).le.trans (le_rmax f' r'))
    (rmax_le fun r' => let ⟨r, h⟩ := h2 r'; (hf r r' h).ge.trans (le_rmax f r))

theorem rmin_rel {T T' : GTree S O K} (R : Res T → Res T' → Prop) (f : Res T → K) (f' : Res T' → K)
    (hf : ∀ r r', R r r' → f r = f' r') (h1 : ∀ r, ∃ r', R r r') (h2 : ∀ r', ∃ r, R r r') :
    rmin T f = rmin T' f' :=
  le_antisymm (le_rmin fun r' => let ⟨r, h⟩ := h2 r'; (rmin_le f r).trans (hf r r' h).le)
    (le_rmin fun r => let ⟨r', h⟩ := h1 r; (rmin_le f' r').trans (hf r r' h).ge)

/-- minima commute -/
theorem pmin_pmin_rmin_swap {T : GTree S O K} (f : Profile S → Profile S → Res T → K) :
    (pmin fun σ => pmin fun τ => rmin T fun r => f σ τ r) =
      pmin fun τ => rmin T fun r => pmin fun σ => f σ τ r :=
  le_antisymm (le_pmin fun τ => le_rmin fun r => le_pmin fun σ =>
      (pmin_le _ σ).trans ((pmin_le _ τ).trans (rmin_le _ r)))
    (le_pmin fun σ => le_pmin fun τ => le_rmin fun r =>
      (pmin_le _ τ).trans ((rmin_le _ r).trans (pmin_le _ σ)))

/-- a minimum over the steps of a decision node, of a function of the action -/
theorem lmin_steps_label (F : Option (Σ y : S.Y, S.Act y) → K) {t : GTree S O K} {z : S.Y}
    (ht : t.label? = some z) :
    lmin (fun s : Step t => F s.actAt) (Step.all t) = lmin (fun a => F (some ⟨z, a⟩)) (S.act z).elems := by
  cases t with
  | outcome _ => cases ht
  | ambiguity _ _ => cases ht
  | chance _ _ _ => cases ht
  | decision y child =>
    cases ht
    simp only [Step.all, lmin_map']
    rfl

theorem Step.target_wf' {t : GTree S O K} (ht : t.WF) (s : Step t) : s.target.WF :=
  ht.subtree (Path.cons s .here)

theorem Path.target_extendPrefix : ∀ {t : GTree S O K} (v : Path t)
    (x : Σ q : Path v.subtree, Step q.subtree), (v.extendPrefix x).2.target = x.2.target
  | _, .here, _ => rfl
  | _, .cons _ v, x => Path.target_extendPrefix v x

/-! ### The classes of `ownerInfo` along a graft and inside a hole -/

namespace Graft

variable {u u' : GTree S O K}

/-- the subgraft at a position not entering a hole -/
def sub : {T T' : GTree S O K} → (g : Graft u u' T T') → (x : Path T') → g.outP x = true →
    Graft u u' (g.back x).subtree x.subtree
  | _, _, .here, .here, _ => .here
  | _, _, .here, .cons _ _, h => absurd h (by simp [outP])
  | _, _, .outcome o, .here, _ => .outcome o
  | _, _, .decision y hc, .here, _ => .decision y hc
  | _, _, .decision _ hc, .cons (.dec a) q, h => (hc a).sub q h
  | _, _, .ambiguity ι hc, .here, _ => .ambiguity ι hc
  | _, _, .ambiguity _ hc, .cons (.amb i) q, h => (hc i).sub q h
  | _, _, .chance ι p hc, .here, _ => .chance ι p hc
  | _, _, .chance _ _ hc, .cons (.chn i) q, h => (hc i).sub q h

/-- the graft of the targets of corresponding decision steps at the root of a graft that is
not a hole -/
def stepG : {t t' : GTree S O K} → (g : Graft u u' t t') → g.out .here = true →
    (s : Step t) → (s' : Step t') → s.actAt = s'.actAt → s.isDec = true →
    Graft u u' s.target s'.target
  | _, _, .here, h, _, _, _, _ => absurd h (by simp [out])
  | _, _, .decision _ hc, _, .dec a, .dec b, hs, _ => by
      have hab : a = b := by
        simp only [Step.actAt, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hs
        exact hs
      subst hab
      exact hc a
  | _, _, .ambiguity _ _, _, .amb _, _, _, hd => absurd hd (by simp [Step.isDec])
  | _, _, .chance _ _ _, _, .chn _, _, _, hd => absurd hd (by simp [Step.isDec])

theorem sub_out : ∀ {T T' : GTree S O K} (g : Graft u u' T T') (x : Path T') (h : g.out x = true),
    (g.sub x (out_outP g x h)).out .here = true
  | _, _, .here, _, h => by simp [out] at h
  | _, _, .outcome _, .here, _ => rfl
  | _, _, .decision _ _, .here, _ => rfl
  | _, _, .decision _ hc, .cons (.dec a) q, h => sub_out (hc a) q h
  | _, _, .ambiguity _ _, .here, _ => rfl
  | _, _, .ambiguity _ hc, .cons (.amb i) q, h => sub_out (hc i) q h
  | _, _, .chance _ _ _, .here, _ => rfl
  | _, _, .chance _ _ hc, .cons (.chn i) q, h => sub_out (hc i) q h

end Graft

/-! ### Likelihoods along a graft by an optimal continuation -/

namespace Graft

section like
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] {u : GTree S O K} (σ₀ : Profile S)

/-- the guaranteed likelihood is kept by the graft -/
theorem gammaT_graft (hamb : u.ambFree = true) (hG : ∀ z ∈ u.decLabels, ag z ∈ G)
    (hopt : ∀ (σ : Profile S) (r : Res u), wlike ε σ₀ u r ≤ wlike ε σ u r)
    {t t' : GTree S O K} (g : Graft u (u.play σ₀) t t') (ht : t.WF)
    (hctx : ∀ z ∈ t'.decLabels, z ∉ u.decLabels) :
    gammaT ag G ε t' = gammaT ag G ε t := by
  unfold gammaT
  rw [pmin_pmin_rmin_swap, pmin_pmin_rmin_swap]
  refine pmin_congr fun τ => ?_
  exact (rmin_rel g.RelRes _ _ (fun r r' hrel =>
      (pmin_like_graft ag G ε σ₀ hamb hG hopt τ id (fun _ => rfl) g ht hctx r r' hrel).symm)
    g.relRes_fwd g.relRes_bwd).symm

end like

end Graft

/-! ### The per-decision quantities outside the holes -/

namespace Graft

section outside
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] {u : GTree S O K} (σ₀ : Profile S) {T T' : GTree S O K}
  (g : Graft u (u.play σ₀) T T')

theorem cmax_back {x : Path T'} {z : S.Y} (hx : x.subtree.label? = some z) (hz : z ∉ u.decLabels)
    (f : Path T → K) :
    cmax ownerInfo ag G T (g.back x) f = cmax ownerInfo ag G T' x fun q => f (g.back q) := by
  unfold cmax
  rw [cls_back ag G (GTree.decLabels_play σ₀ u) g x hx hz, lmax_map]
  rfl

theorem out_of_cls {x : Path T'} {z : S.Y} (hx : x.subtree.label? = some z) {q : Path T'}
    (hq : q ∈ (ownerInfo : InfoModel I S O K).cls T' ag G x) : g.out q = true :=
  out_of_label (GTree.decLabels_play σ₀ u) g q (ownerInfo_cls_label' ag G hq hx)

variable (hamb : u.ambFree = true) (hG : ∀ z ∈ u.decLabels, ag z ∈ G)
  (hopt : ∀ (σ : Profile S) (r : Res u), wlike ε σ₀ u r ≤ wlike ε σ u r) (hwf : T.WF)
  (hctx : ∀ z ∈ T'.decLabels, z ∉ u.decLabels)

include hamb hG hctx in
theorem lamL_back {x : Path T'} {z : S.Y} (hx : x.subtree.label? = some z) (hz : z ∉ u.decLabels)
    (σ : Profile S) :
    lamL ag G (lk0 ag G ε T') x σ = lamL ag G (lk0 ag G ε T) (g.back x) (hatP σ₀ u.decLabels σ) := by
  unfold lamL
  refine pmax_congr fun τ => ?_
  refine (rmax_rel g.RelRes _ _ (fun r r' hrel => ?_) g.relRes_fwd g.relRes_bwd).symm
  rw [cmax_back ag G σ₀ g hx hz]
  exact cmax_congr ownerInfo ag G fun q hq =>
    (likeAt_graft ag G ε σ₀ hamb hG σ τ g hctx q r r' (out_of_cls ag G σ₀ g hx hq) hrel).symm

include hG hopt hwf hctx in
theorem lamL_hatP_le {x : Path T'} {z : S.Y} (hx : x.subtree.label? = some z)
    (hz : z ∉ u.decLabels) (σ : Profile S) :
    lamL ag G (lk0 ag G ε T) (g.back x) (hatP σ₀ u.decLabels σ) ≤
      lamL ag G (lk0 ag G ε T) (g.back x) σ := by
  unfold lamL
  refine pmax_mono fun τ => rmax_mono fun r => ?_
  rw [cmax_back ag G σ₀ g hx hz, cmax_back ag G σ₀ g hx hz]
  exact cmax_mono ownerInfo ag G fun q hq =>
    likeAt_hatP_le ag G ε σ₀ hG hopt σ τ g hwf hctx q r (out_of_cls ag G σ₀ g hx hq)

include hamb hG hopt hwf hctx in
theorem muL_back {x : Path T'} {z : S.Y} (hx : x.subtree.label? = some z) (hz : z ∉ u.decLabels) :
    muL ag G (lk0 ag G ε T') x = muL ag G (lk0 ag G ε T) (g.back x) := by
  unfold muL
  rw [pmin_congr fun σ => lamL_back ag G ε σ₀ g hamb hG hctx hx hz σ]
  apply le_antisymm
  · exact pmin_mono fun σ => lamL_hatP_le ag G ε σ₀ g hG hopt hwf hctx hx hz σ
  · exact le_pmin fun σ => pmin_le _ _

include hamb hG hopt hwf hctx in
theorem muActL_back {x : Path T'} {z : S.Y} (hx : x.subtree.label? = some z) (hz : z ∉ u.decLabels)
    (a : S.Act z) :
    muActL ag G (lk0 ag G ε T') x (some ⟨z, a⟩) = muActL ag G (lk0 ag G ε T) (g.back x) (some ⟨z, a⟩) := by
  show (pmin fun σ => lamL ag G (lk0 ag G ε T') x (Function.update σ z a)) =
    pmin fun σ => lamL ag G (lk0 ag G ε T) (g.back x) (Function.update σ z a)
  rw [pmin_congr fun σ => lamL_back ag G ε σ₀ g hamb hG hctx hx hz _]
  simp only [hatP_update σ₀ u.decLabels _ hz a]
  apply le_antisymm
  · refine pmin_mono fun σ => ?_
    rw [← hatP_update σ₀ u.decLabels σ hz a]
    exact lamL_hatP_le ag G ε σ₀ g hG hopt hwf hctx hx hz _
  · exact le_pmin fun σ => pmin_le _ _

theorem rhoDecL_back (H : g.OptCorr ag G ε) {x : Path T'} {z : S.Y}
    (hx : x.subtree.label? = some z) (hz : z ∉ u.decLabels) (hzG : ag z ∈ G) (a : S.Act z) :
    rhoDecL ag G (lk0 ag G ε T') x z a = rhoDecL ag G (lk0 ag G ε T) (g.back x) z a := by
  unfold rhoDecL
  refine pmax_congr fun τ => ?_
  refine (rmax_rel g.RelRes _ _ (fun r r' hrel => ?_) g.relRes_fwd g.relRes_bwd).symm
  rw [cmax_back ag G σ₀ g hx hz]
  refine cmax_congr ownerInfo ag G fun q hq => ?_
  have h := H q z (ownerInfo_cls_label' ag G hq hx) hzG τ r r' hrel a
  simp only [lk0]
  rw [h.1, h.2]

end outside

end Graft

/-! ### The per-decision quantities at the group's decisions outside the holes -/

namespace Graft

section deltas
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] {u : GTree S O K} (σ₀ : Profile S) {T T' : GTree S O K}
  (g : Graft u (u.play σ₀) T T')
  (hamb : u.ambFree = true) (hG : ∀ z ∈ u.decLabels, ag z ∈ G)
  (hopt : ∀ (σ : Profile S) (r : Res u), wlike ε σ₀ u r ≤ wlike ε σ u r) (hwf : T.WF)
  (hctx : ∀ z ∈ T'.decLabels, z ∉ u.decLabels)

include hctx in
theorem gdec_data {x : Path T'} (hout : g.out x = true)
    (hg : (g.back x).subtree.isGdec ag G = true) :
    ∃ z, (g.back x).subtree.label? = some z ∧ x.subtree.label? = some z ∧ ag z ∈ G ∧
      z ∉ u.decLabels := by
  obtain ⟨z, child, he, hzG⟩ := (GTree.isGdec_eq_true_iff ag G _).1 hg
  have hlab' : (g.back x).subtree.label? = some z := by rw [he]; rfl
  have hlab : x.subtree.label? = some z := by rw [← label_back g x hout, hlab']
  exact ⟨z, hlab', hlab, hzG, hctx z (GTree.mem_decLabels_of_label x hlab)⟩

include hamb hG hopt hwf hctx in
theorem dmu_back (x : Path T') (s : Step (g.back x).subtree) (s' : Step x.subtree)
    (hout : g.out x = true) (hs : s.actAt = s'.actAt) (hg : (g.back x).subtree.isGdec ag G = true) :
    dmu ownerInfo ag G ε T (g.back x) s = dmu ownerInfo ag G ε T' x s' := by
  obtain ⟨z, -, hlab, -, hz⟩ := gdec_data ag G σ₀ g hctx hout hg
  rw [dmu_eq_L, dmu_eq_L, hs, ← muL_back ag G ε σ₀ g hamb hG hopt hwf hctx hlab hz]
  congr 1
  rcases h' : s'.actAt with _ | ⟨y, a⟩
  · exact (muL_back ag G ε σ₀ g hamb hG hopt hwf hctx hlab hz).symm
  · have hy : y = z := by
      have := Step.label_of_actAt s' h'
      rw [hlab] at this
      exact (Option.some.inj this).symm
    subst hy
    exact (muActL_back ag G ε σ₀ g hamb hG hopt hwf hctx hlab hz a).symm

theorem rhoL_back (H : g.OptCorr ag G ε) {x : Path T'} {z : S.Y} (hlab : x.subtree.label? = some z)
    (hz : z ∉ u.decLabels) (hzG : ag z ∈ G) (o : Option (Σ y : S.Y, S.Act y))
    (ho : ∀ y a, o = some ⟨y, a⟩ → y = z) :
    rhoL ag G (lk0 ag G ε T) (g.back x) o = rhoL ag G (lk0 ag G ε T') x o := by
  rcases o with _ | ⟨y, a⟩
  · rfl
  · obtain rfl := ho y a rfl
    exact (rhoDecL_back ag G ε σ₀ g H hlab hz hzG a).symm

include hctx in
theorem rho_back (H : g.OptCorr ag G ε) (x : Path T') (s : Step (g.back x).subtree)
    (s' : Step x.subtree) (hout : g.out x = true) (hs : s.actAt = s'.actAt)
    (hg : (g.back x).subtree.isGdec ag G = true) :
    rho ownerInfo ag G ε T (g.back x) s = rho ownerInfo ag G ε T' x s' := by
  obtain ⟨z, -, hlab, hzG, hz⟩ := gdec_data ag G σ₀ g hctx hout hg
  rw [rho_eq_L, rho_eq_L, hs]
  exact rhoL_back ag G ε σ₀ g H hlab hz hzG _ fun y a h' => by
    have := Step.label_of_actAt s' h'
    rw [hlab] at this
    exact (Option.some.inj this).symm

include hctx in
theorem drho_back (H : g.OptCorr ag G ε) (x : Path T') (s : Step (g.back x).subtree)
    (s' : Step x.subtree) (hout : g.out x = true) (hs : s.actAt = s'.actAt)
    (hg : (g.back x).subtree.isGdec ag G = true) :
    drho ownerInfo ag G ε T (g.back x) s = drho ownerInfo ag G ε T' x s' := by
  obtain ⟨z, hlab', hlab, hzG, hz⟩ := gdec_data ag G σ₀ g hctx hout hg
  rw [drho_eq_L, drho_eq_L, lmin_steps_label (rhoL ag G (lk0 ag G ε T) (g.back x)) hlab',
    lmin_steps_label (rhoL ag G (lk0 ag G ε T') x) hlab]
  congr 1
  · exact rho_back ag G ε σ₀ g hctx H x s s' hout hs hg
  · exact lmin_congr _ fun a _ => rhoL_back ag G ε σ₀ g H hlab hz hzG _ fun y b h => by
      cases h; rfl

include hamb hG hopt hwf hctx in
theorem dgamma_back (x : Path T') (s : Step (g.back x).subtree) (s' : Step x.subtree)
    (hout : g.out x = true) (hs : s.actAt = s'.actAt) (hg : (g.back x).subtree.isGdec ag G = true) :
    dgamma ag G ε T (g.back x) s = dgamma ag G ε T' x s' := by
  have hctxs : ∀ z ∈ x.subtree.decLabels, z ∉ u.decLabels := fun z hz =>
    hctx z (GTree.decLabels_subtree x hz)
  have hctxt : ∀ z ∈ s'.target.decLabels, z ∉ u.decLabels := fun z hz =>
    hctxs z (GTree.decLabels_subtree (t := x.subtree) (Path.cons s' .here) hz)
  show gammaT ag G ε s.target - gammaT ag G ε (g.back x).subtree =
    gammaT ag G ε s'.target - gammaT ag G ε x.subtree
  rw [gammaT_graft ag G ε σ₀ hamb hG hopt (g.sub x (out_outP g x hout)) (hwf.subtree _) hctxs,
    gammaT_graft ag G ε σ₀ hamb hG hopt
      (stepG (g.sub x (out_outP g x hout)) (sub_out g x hout) s s' hs (Step.isDec_of_isGdec hg s))
      (Step.target_wf' (hwf.subtree _) s) hctxt]

end deltas

end Graft

/-! ### Inside the hole -/

section hole
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] {T : GTree S O K} (pw : Path T)
  (hS2 : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ pw.subtree.decLabels →
    ∃ q : Path pw.subtree, x = pw.append q)

include hS2 in
theorem cmax_append (x : Path pw.subtree) {y : S.Y} (hx : x.subtree.label? = some y)
    (f : Path T → K) :
    cmax ownerInfo ag G T (pw.append x) f =
      cmax ownerInfo ag G pw.subtree x fun b => f (pw.append b) := by
  have hx' : (pw.append x).subtree.label? = some y := by rw [Path.subtree_append]; exact hx
  unfold cmax
  symm
  refine lmax_eq_of_surj _ (Path.append pw) (fun b _ => rfl) (fun b hb => ?_) (fun c hc => ?_)
  · refine (ownerInfo_mem_cls ag G hx' _).2 ?_
    rw [Path.subtree_append]; exact (ownerInfo_mem_cls ag G hx b).1 hb
  · have hc' := (ownerInfo_mem_cls ag G hx' c).1 hc
    obtain ⟨b, rfl⟩ := hS2 c y hc' (GTree.mem_decLabels_of_label x hx)
    refine ⟨b, (ownerInfo_mem_cls ag G hx b).2 ?_, rfl⟩
    rw [← Path.subtree_append pw b]; exact hc'

include hS2 in
theorem lamL_hole (x : Path pw.subtree) {y : S.Y} (hx : x.subtree.label? = some y) (σ : Profile S) :
    lamL ag G (lk0 ag G ε T) (pw.append x) σ = lamL ag G (lk0 ag G ε pw.subtree) x σ := by
  unfold lamL
  refine pmax_congr fun τ => ?_
  rw [rmax_congr fun r => cmax_append ag G pw hS2 x hx _]
  simp only [lk0, likeAt_append]
  exact rmax_comp_surj (Res.restrict_surj pw)
    (fun r' => cmax ownerInfo ag G pw.subtree x fun b => likeAt ag G ε σ τ pw.subtree r' b)

include hS2 in
theorem muL_hole (x : Path pw.subtree) {y : S.Y} (hx : x.subtree.label? = some y) :
    muL ag G (lk0 ag G ε T) (pw.append x) = muL ag G (lk0 ag G ε pw.subtree) x :=
  pmin_congr fun σ => lamL_hole ag G ε pw hS2 x hx σ

include hS2 in
theorem muActL_hole (x : Path pw.subtree) {y : S.Y} (hx : x.subtree.label? = some y)
    (o : Option (Σ y : S.Y, S.Act y)) :
    muActL ag G (lk0 ag G ε T) (pw.append x) o = muActL ag G (lk0 ag G ε pw.subtree) x o := by
  rcases o with _ | ⟨y', a⟩
  · exact muL_hole ag G ε pw hS2 x hx
  · exact pmin_congr fun σ => lamL_hole ag G ε pw hS2 x hx _

include hS2 in
theorem rhoL_hole (x : Path pw.subtree) {y : S.Y} (hx : x.subtree.label? = some y)
    (o : Option (Σ y : S.Y, S.Act y)) :
    rhoL ag G (lk0 ag G ε T) (pw.append x) o = rhoL ag G (lk0 ag G ε pw.subtree) x o := by
  rcases o with _ | ⟨y', a⟩
  · rfl
  · show rhoDecL ag G (lk0 ag G ε T) (pw.append x) y' a = rhoDecL ag G (lk0 ag G ε pw.subtree) x y' a
    unfold rhoDecL
    refine pmax_congr fun τ => ?_
    rw [rmax_congr fun r => cmax_append ag G pw hS2 x hx _]
    simp only [lk0, likeAt_append]
    exact rmax_comp_surj (Res.restrict_surj pw) (fun r' => cmax ownerInfo ag G pw.subtree x fun b =>
      (pmin fun σ => likeAt ag G ε (Function.update σ y' a) τ pw.subtree r' b) -
        pmin fun σ => likeAt ag G ε σ τ pw.subtree r' b)

theorem label_of_gdec {t : GTree S O K} (h : t.isGdec ag G = true) : ∃ y, t.label? = some y := by
  obtain ⟨z, child, he, -⟩ := (GTree.isGdec_eq_true_iff ag G _).1 h
  exact ⟨z, by rw [he]; rfl⟩

include hS2 in
theorem dmu_hole (x : Σ q : Path pw.subtree, Step q.subtree)
    (hg : x.1.subtree.isGdec ag G = true) :
    dmu ownerInfo ag G ε T (pw.extendPrefix x).1 (pw.extendPrefix x).2 =
      dmu ownerInfo ag G ε pw.subtree x.1 x.2 := by
  obtain ⟨y, hx⟩ := label_of_gdec ag G hg
  rw [dmu_eq_L, dmu_eq_L, Path.actAt_extendPrefix, Path.extendPrefix_fst,
    muActL_hole ag G ε pw hS2 x.1 hx, muL_hole ag G ε pw hS2 x.1 hx]

include hS2 in
theorem rho_hole (x : Σ q : Path pw.subtree, Step q.subtree)
    (hg : x.1.subtree.isGdec ag G = true) :
    rho ownerInfo ag G ε T (pw.extendPrefix x).1 (pw.extendPrefix x).2 =
      rho ownerInfo ag G ε pw.subtree x.1 x.2 := by
  obtain ⟨y, hx⟩ := label_of_gdec ag G hg
  rw [rho_eq_L, rho_eq_L, Path.actAt_extendPrefix, Path.extendPrefix_fst,
    rhoL_hole ag G ε pw hS2 x.1 hx]

include hS2 in
theorem drho_hole (x : Σ q : Path pw.subtree, Step q.subtree)
    (hg : x.1.subtree.isGdec ag G = true) :
    drho ownerInfo ag G ε T (pw.extendPrefix x).1 (pw.extendPrefix x).2 =
      drho ownerInfo ag G ε pw.subtree x.1 x.2 := by
  obtain ⟨y, hx⟩ := label_of_gdec ag G hg
  have hX : (pw.extendPrefix x).1.subtree.label? = some y := by
    rw [Path.subtree_extendPrefix']; exact hx
  rw [drho_eq_L, drho_eq_L, Path.actAt_extendPrefix,
    lmin_steps_label (rhoL ag G (lk0 ag G ε T) (pw.extendPrefix x).1) hX,
    lmin_steps_label (rhoL ag G (lk0 ag G ε pw.subtree) x.1) hx, Path.extendPrefix_fst,
    rhoL_hole ag G ε pw hS2 x.1 hx]
  congr 1
  exact lmin_congr _ fun a _ => rhoL_hole ag G ε pw hS2 x.1 hx _

theorem dgamma_hole (x : Σ q : Path pw.subtree, Step q.subtree) :
    dgamma ag G ε T (pw.extendPrefix x).1 (pw.extendPrefix x).2 =
      dgamma ag G ε pw.subtree x.1 x.2 := by
  show gammaT ag G ε (pw.extendPrefix x).2.target - gammaT ag G ε (pw.extendPrefix x).1.subtree =
    gammaT ag G ε x.2.target - gammaT ag G ε x.1.subtree
  rw [Path.target_extendPrefix, Path.subtree_extendPrefix']

/-- the path sum to a position in the hole splits -/
theorem pathSum_hole' (Δ : (q : Path T) → Step q.subtree → K)
    (Δu : (q : Path pw.subtree) → Step q.subtree → K)
    (h : ∀ x : Σ q : Path pw.subtree, Step q.subtree, x.1.subtree.isGdec ag G = true →
      Δ (pw.extendPrefix x).1 (pw.extendPrefix x).2 = Δu x.1 x.2) (q : Path pw.subtree) :
    pathSum ag G T Δ (pw.append q) = pathSum ag G T Δ pw + pathSum ag G pw.subtree Δu q := by
  rw [pathSum_append]
  congr 1
  unfold pathSum
  congr 1
  refine List.map_congr_left fun x _ => ?_
  have hc : (pw.extendPrefix x).1.subtree.isGdec ag G = x.1.subtree.isGdec ag G := by
    rw [Path.subtree_extendPrefix']
  by_cases h1 : x.1.subtree.isGdec ag G = true
  · rw [ite_eq_left (hc.trans h1), ite_eq_left h1]
    exact h x h1
  · rw [ite_eq_right (by rw [hc]; exact h1), ite_eq_right h1]

end hole

/-- below a position without decisions of the group the path sum does not grow -/
theorem pathSum_lottery {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) {T' : GTree S O K}
    (pw' : Path T') (hno : ∀ z ∈ pw'.subtree.decLabels, ag z ∉ G)
    (Δ' : (q : Path T') → Step q.subtree → K) (q' : Path pw'.subtree) :
    pathSum ag G T' Δ' (pw'.append q') = pathSum ag G T' Δ' pw' := by
  rw [pathSum_append, add_eq_left]
  refine List.sum_eq_zero fun v hv => ?_
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
  have : (pw'.extendPrefix x).1.subtree.isGdec ag G = false := by
    rw [Path.subtree_extendPrefix']; exact isGdec_false_of_noG ag G hno x.1
  simp [this]

/-! ### The theorem -/

/-- (SEQ) for a path sum whose term is kept outside the holes and is that of `u` inside -/
theorem seq_core {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) {u : GTree S O K}
    (σ₀ : Profile S) (D : (t : GTree S O K) → (q : Path t) → Step q.subtree → K) {T T' : GTree S O K}
    (g : Graft u (u.play σ₀) T T') {pw : Path T} {pw' : Path T'} (hp : g.IsHole pw pw')
    (hout : ∀ (x : Path T') (s : Step (g.back x).subtree) (s' : Step x.subtree), g.out x = true →
      s.actAt = s'.actAt → (g.back x).subtree.isGdec ag G = true → D T (g.back x) s = D T' x s')
    (hin : ∀ x : Σ q : Path pw.subtree, Step q.subtree, x.1.subtree.isGdec ag G = true →
      D T (pw.extendPrefix x).1 (pw.extendPrefix x).2 = D pw.subtree x.1 x.2) :
    (∀ q' : Path T', g.out q' = true → pathSum ag G T' (D T') q' = pathSum ag G T (D T) (g.back q')) ∧
    (∀ (q : Path pw.subtree) (q' : Path pw'.subtree),
      pathSum ag G T (D T) (pw.append q) =
        pathSum ag G T' (D T') (pw'.append q') + pathSum ag G pw.subtree (D pw.subtree) q) := by
  refine ⟨fun q' h => (Graft.pathSum_back ag G g (D T) (D T') q' (Graft.out_outP g q' h) hout).symm,
    fun q q' => ?_⟩
  have hA := Graft.pathSum_back ag G g (D T) (D T') pw' hp.outP hout
  rw [hp.back_eq] at hA
  have hno : ∀ z ∈ pw'.subtree.decLabels, ag z ∉ G := by
    rw [hp.subtree.2, GTree.decLabels_play]; intro z hz; cases hz
  rw [pathSum_hole' ag G pw (D T) (D pw.subtree) hin q, hA, pathSum_lottery ag G pw' hno]

section seqthm

variable {I O : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I) (G : Group I) (i : I)
  (ε : Event O) [DecidablePred ε] {T T' u : GTree S O K} (σ₀ : Profile S)

theorem hS2_sub {pw : Path T} {pw' : Path T'} {g : Graft u (u.play σ₀) T T'} (hp : g.IsHole pw pw')
    (hS2 : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ u.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q) :
    ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ pw.subtree.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q := fun x z hx hz => hS2 x z hx (hp.subtree.1 ▸ hz)

end seqthm

/-- **lbods (variant 1) satisfies (SEQ)** -/
theorem lbods_SEQ : (lbods K).SEQ := by
  intro I O _ S ag G i ε _ T T' u σ₀ g pw pw' hp hwf hi _ hown hamb hopt hctx _ _
  have hG : ∀ z ∈ u.decLabels, ag z ∈ G := fun z hz => hown z hz ▸ hi
  obtain ⟨h1, h2⟩ := seq_core ag G σ₀ (fun t => dgamma ag G ε t) g hp
    (fun x s s' hout hs hg => Graft.dgamma_back ag G ε σ₀ g hamb hG hopt hwf hctx x s s' hout hs hg)
    (fun x _ => dgamma_hole ag G ε pw x)
  exact ⟨fun q' hq _ => h1 q' hq, fun q q' _ _ => h2 q q'⟩

/-- **quwods (variant 2) satisfies (SEQ)** -/
theorem quwods_SEQ : (quwods (ownerInfos K)).SEQ := by
  intro I O _ S ag G i ε _ T T' u σ₀ g pw pw' hp hwf hi _ hown hamb hopt hctx hS2 _
  have hG : ∀ z ∈ u.decLabels, ag z ∈ G := fun z hz => hown z hz ▸ hi
  obtain ⟨h1, h2⟩ := seq_core ag G σ₀ (fun t => dmu ownerInfo ag G ε t) g hp
    (fun x s s' hout hs hg => Graft.dmu_back ag G ε σ₀ g hamb hG hopt hwf hctx x s s' hout hs hg)
    (fun x hg => dmu_hole ag G ε pw (hS2_sub σ₀ hp hS2) x hg)
  exact ⟨fun q' hq _ => h1 q' hq, fun q q' _ _ => h2 q q'⟩

/-- **odquws (variant 3) satisfies (SEQ)** -/
theorem odquws_SEQ : (odquws (ownerInfos K)).SEQ := by
  intro I O _ S ag G i ε _ T T' u σ₀ g pw pw' hp hwf hi _ hown hamb hopt hctx hS2 _
  have hG : ∀ z ∈ u.decLabels, ag z ∈ G := fun z hz => hown z hz ▸ hi
  have H := Graft.optCorr_play ag G ε σ₀ hamb hG hopt g hwf hctx
  obtain ⟨h1, h2⟩ := seq_core ag G σ₀ (fun t => rho ownerInfo ag G ε t) g hp
    (fun x s s' hout hs hg => Graft.rho_back ag G ε σ₀ g hctx H x s s' hout hs hg)
    (fun x hg => rho_hole ag G ε pw (hS2_sub σ₀ hp hS2) x hg)
  exact ⟨fun q' hq _ => h1 q' hq, fun q q' _ _ => h2 q q'⟩

/-- **odquwns (variant 4) satisfies (SEQ)** -/
theorem odquwns_SEQ : (odquwns (ownerInfos K)).SEQ := by
  intro I O _ S ag G i ε _ T T' u σ₀ g pw pw' hp hwf hi _ hown hamb hopt hctx hS2 _
  have hG : ∀ z ∈ u.decLabels, ag z ∈ G := fun z hz => hown z hz ▸ hi
  have H := Graft.optCorr_play ag G ε σ₀ hamb hG hopt g hwf hctx
  obtain ⟨h1, h2⟩ := seq_core ag G σ₀ (fun t => drho ownerInfo ag G ε t) g hp
    (fun x s s' hout hs hg => Graft.drho_back ag G ε σ₀ g hctx H x s s' hout hs hg)
    (fun x hg => drho_hole ag G ε pw (hS2_sub σ₀ hp hS2) x hg)
  exact ⟨fun q' hq _ => h1 q' hq, fun q q' _ _ => h2 q q'⟩

end Responsibility
