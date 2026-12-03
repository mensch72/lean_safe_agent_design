import Responsibility.Results.Variant_odrsuw_General
import Responsibility.Results.GlobalSim
import Responsibility.Results.Sim

set_option linter.unusedSectionVars false

/-!
# Scenario correspondences restricted to reachable positions

The invariance proofs for variant 5 transport a scenario of the new tree to a scenario of the
old tree with the same likelihoods at *all* corresponding positions.  For (IAT) this is
impossible: the copies of the pulled-over node that the scenario itself excludes have
likelihoods unrelated to anything in the old tree.  Variant 6 only looks at the class members
that are reachable under the scenario, so it suffices to relate scenarios that

* have the same likelihood at the root (for all strategies),
* have the same likelihoods at the reachable positions of the new tree and their images,
* map reachable positions to reachable positions, and
* reach every reachable labelled position of the old tree from a reachable position of the
  new tree with the same label.

A pair of scenarios with these properties is a `ScenCorr`; if every scenario of either tree
has a corresponding one of the other, both responsibility functions of variant 6 are
invariant (`Rb_odrsuw_eq_of_corr`, `Rf_odrsuw_eq_of_corr`), given the prefix correspondence of a
`SimSpecIM`.  Corresponding scenarios can be produced from a relation between the
resolutions of the two sides of a local rewrite (`ReachSpec`), lifted along derivations
(`Ctx.RelRes`), when the others' profile need not change (`ReachSpec.Rb_odrsuw_eq`,
`ReachSpec.Rf_odrsuw_eq`); (IOAci) needs a change of profile and uses `ScenCorr` directly.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]


/-- the maximum over a list is bounded by the maximum over a list into which it maps, if the
function factors through the map and the target function is nonnegative -/
theorem lmax_le_lmax_of_map {α β : Type} (f : α → K) {g : β → K} {l : List α} {l' : List β}
    (m : β → α) (hf : ∀ b ∈ l', g b = f (m b)) (hm : ∀ b ∈ l', m b ∈ l) (hnn : ∀ a ∈ l, 0 ≤ f a) :
    lmax g l' ≤ lmax f l := by
  rcases eq_or_ne l' [] with rfl | hl'
  · exact lmax_nonneg' f hnn
  · exact lmax_le g hl' fun b hb => (hf b hb).le.trans (le_lmax f (hm b hb))

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {L : GTree S O K → GTree S O K → Type}

/-! ### Pairs of scenarios corresponding on the reachable positions -/

section corr
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
variable {T T' : GTree S O K} (f : Path T' → Path T) (P : S.Y → Prop)

/-- the scenario `(τ', r')` of the new tree and the scenario `(τ, r)` of the old tree
correspond along `f` on the reachable positions: the likelihoods agree at the reachable
positions of the new tree and their images (for every strategy), reachable positions are
mapped to reachable positions, and every reachable position of the old tree carrying a label
with `P` is the image of a reachable position of the new tree with the same label -/
structure ScenCorrLe (τ : Profile S) (r : Res T) (τ' : Profile S) (r' : Res T') : Prop where
  pos : ∀ (σ : Profile S) (q' : Path T'), Path.reachable ag G τ' r' q' = true →
    likeAt ag G ε σ τ' T' r' q' = likeAt ag G ε σ τ T r (f q')
  reach : ∀ q' : Path T', Path.reachable ag G τ' r' q' = true →
    Path.reachable ag G τ r (f q') = true

/-- the two-sided version, used for invariance -/
structure ScenCorr (τ : Profile S) (r : Res T) (τ' : Profile S) (r' : Res T') : Prop
    extends ScenCorrLe ag G ε f τ r τ' r' where
  surj : ∀ (q : Path T) (y : S.Y), P y → q.subtree.label? = some y →
    Path.reachable ag G τ r q = true →
    ∃ q' : Path T', f q' = q ∧ q'.subtree.label? = some y ∧ Path.reachable ag G τ' r' q' = true

variable {ag G ε f P}

section le
variable (hlab : ∀ (q' : Path T') (y : S.Y), q'.subtree.label? = some y →
  (f q').subtree.label? = some y)
include hlab

/-- the per-scenario risk of a decision position does not exceed that of its image in a
corresponding scenario -/
theorem ScenCorrLe.riskZ_odrsuw_Dec_le {τ : Profile S} {r : Res T} {τ' : Profile S} {r' : Res T'}
    (hc : ScenCorrLe ag G ε f τ r τ' r') (q' : Path T') {z : S.Y}
    (hq' : q'.subtree.label? = some z) (y : S.Y) (a : S.Act y) :
    riskZ_odrsuw_Dec ownerInfo ag G ε τ' r' q' y a ≤ riskZ_odrsuw_Dec ownerInfo ag G ε τ r (f q') y a := by
  have hb := hlab q' z hq'
  unfold riskZ_odrsuw_Dec
  refine lmax_le_lmax_of_map _ f (fun x' hx' => ?_) (fun x' hx' => ?_)
    (fun x _ => sub_nonneg.2 (le_pmin fun σ => pmin_le (fun σ => likeAt ag G ε σ τ T r x) _))
  · have hr := (List.mem_filter.1 hx').2
    congr 1 <;> exact pmin_congr fun σ => hc.pos _ x' hr
  · obtain ⟨hm, hr⟩ := List.mem_filter.1 hx'
    exact List.mem_filter.2 ⟨(ownerInfo_mem_cls ag G hb _).2
      (hlab x' z ((ownerInfo_mem_cls ag G hq' x').1 hm)), hc.reach x' hr⟩

variable (H1 : ∀ (τ' : Profile S) (r' : Res T'), ∃ (τ : Profile S) (r : Res T),
    ScenCorrLe ag G ε f τ r τ' r')
include H1

theorem rho_odrsuw_Dec_le_of_corr (q' : Path T') {z : S.Y} (hq' : q'.subtree.label? = some z) (y : S.Y)
    (a : S.Act y) :
    rho_odrsuw_Dec ownerInfo ag G ε q' y a ≤ rho_odrsuw_Dec ownerInfo ag G ε (f q') y a := by
  unfold rho_odrsuw_Dec
  refine pmax_le fun τ' => rmax_le fun r' => ?_
  obtain ⟨τ, r, hc⟩ := H1 τ' r'
  exact (hc.riskZ_odrsuw_Dec_le hlab q' hq' y a).trans
    (le_pmax_rmax (fun τ r => riskZ_odrsuw_Dec ownerInfo ag G ε τ r (f q') y a) τ r)

/-- forward responsibility of variant 6 does not increase if every scenario of the new tree
has a corresponding scenario of the old tree -/
theorem Rf_odrsuw_le_of_corr (q' : Path T') (hd : q'.subtree.isDecision = true) :
    Rf_odrsuw ownerInfo ag G ε T' q' ≤ Rf_odrsuw ownerInfo ag G ε T (f q') := by
  obtain ⟨z, hz⟩ := GTree.label?_of_isDecision hd
  rw [Rf_odrsuw_eq_lmax ownerInfo ag G ε q' hz, Rf_odrsuw_eq_lmax ownerInfo ag G ε (f q') (hlab q' z hz)]
  exact lmax_mono _ (List.ne_nil_of_mem (Ix.mem_elems _ (S.act z).default)) fun a _ =>
    rho_odrsuw_Dec_le_of_corr hlab H1 q' hz z a

end le

variable {M M' : S.Y → Prop} (hs : SimSpecIM ag G ε f M M') (hP : ∀ y, Occ y T' → P y)
include hs hP

/-- the per-scenario risks of corresponding decision positions agree in corresponding
scenarios -/
theorem ScenCorr.riskZ_odrsuw_Dec_eq {τ : Profile S} {r : Res T} {τ' : Profile S} {r' : Res T'}
    (hc : ScenCorr ag G ε f P τ r τ' r') (q' : Path T') {z : S.Y}
    (hq' : q'.subtree.label? = some z) (y : S.Y) (a : S.Act y) :
    riskZ_odrsuw_Dec ownerInfo ag G ε τ' r' q' y a = riskZ_odrsuw_Dec ownerInfo ag G ε τ r (f q') y a := by
  have hb := hs.lab q' z hq'
  unfold riskZ_odrsuw_Dec
  refine lmax_eq_of_surj _ f (fun x' hx' => ?_) (fun x' hx' => ?_) (fun x hx => ?_)
  · have hr := (List.mem_filter.1 hx').2
    congr 1 <;> exact pmin_congr fun σ => hc.pos _ x' hr
  · obtain ⟨hm, hr⟩ := List.mem_filter.1 hx'
    exact List.mem_filter.2 ⟨(ownerInfo_mem_cls ag G hb _).2
      (hs.lab x' z ((ownerInfo_mem_cls ag G hq' x').1 hm)), hc.reach x' hr⟩
  · obtain ⟨hm, hr⟩ := List.mem_filter.1 hx
    obtain ⟨x', hx'b, hx'y, hx'r⟩ := hc.surj x z (hP z ⟨q', hq'⟩)
      ((ownerInfo_mem_cls ag G hb x).1 hm) hr
    exact ⟨x', List.mem_filter.2 ⟨(ownerInfo_mem_cls ag G hq' x').2 hx'y, hx'r⟩, hx'b⟩

/-- the path sums of the per-scenario risks agree in corresponding scenarios -/
theorem ScenCorr.pathSum_eq {τ : Profile S} {r : Res T} {τ' : Profile S} {r' : Res T'}
    (hc : ScenCorr ag G ε f P τ r τ' r') (q' : Path T') :
    pathSum ag G T' (riskZ_odrsuw ownerInfo ag G ε T' τ' r') q' =
      pathSum ag G T (riskZ_odrsuw ownerInfo ag G ε T τ r) (f q') := by
  refine hs.pathSum_eq _ _ (fun q' s s' y a _ hs1 hs2 => ?_)
    (fun q s hsing => riskZ_odrsuw_eq_zero_of_single ownerInfo ag G ε τ r q s hsing) q'
  have hy := Step.label_of_actAt s' hs2
  rw [riskZ_odrsuw_eq_dec ownerInfo ag G ε τ r _ s hs1, riskZ_odrsuw_eq_dec ownerInfo ag G ε τ' r' q' s' hs2]
  exact (hc.riskZ_odrsuw_Dec_eq hs hP q' hy y a).symm

variable (H1 : ∀ (τ' : Profile S) (r' : Res T'), ∃ (τ : Profile S) (r : Res T),
    ScenCorr ag G ε f P τ r τ' r')
  (H2 : ∀ (τ : Profile S) (r : Res T), ∃ r' : Res T', ScenCorr ag G ε f P τ r τ r')
include H1 H2

/-- backward responsibility of variant 6 is invariant if every scenario of either tree has
a corresponding scenario of the other -/
theorem Rb_odrsuw_eq_of_corr (q' : Path T') :
    Rb_odrsuw ownerInfo ag G ε T' q' = Rb_odrsuw ownerInfo ag G ε T (f q') := by
  unfold Rb_odrsuw
  apply le_antisymm
  · refine pmax_le fun τ' => rmax_le fun r' => ?_
    obtain ⟨τ, r, hc⟩ := H1 τ' r'
    rw [hc.pathSum_eq hs hP q']
    exact le_pmax_rmax (fun τ r => pathSum ag G T (riskZ_odrsuw ownerInfo ag G ε T τ r) (f q')) τ r
  · refine pmax_le fun τ => rmax_le fun r => ?_
    obtain ⟨r', hc⟩ := H2 τ r
    rw [← hc.pathSum_eq hs hP q']
    exact le_pmax_rmax (fun τ r' => pathSum ag G T' (riskZ_odrsuw ownerInfo ag G ε T' τ r') q') τ r'

theorem rho_odrsuw_Dec_eq_of_corr (q' : Path T') {z : S.Y} (hq' : q'.subtree.label? = some z) (y : S.Y)
    (a : S.Act y) :
    rho_odrsuw_Dec ownerInfo ag G ε q' y a = rho_odrsuw_Dec ownerInfo ag G ε (f q') y a := by
  unfold rho_odrsuw_Dec
  apply le_antisymm
  · refine pmax_le fun τ' => rmax_le fun r' => ?_
    obtain ⟨τ, r, hc⟩ := H1 τ' r'
    rw [hc.riskZ_odrsuw_Dec_eq hs hP q' hq' y a]
    exact le_pmax_rmax (fun τ r => riskZ_odrsuw_Dec ownerInfo ag G ε τ r (f q') y a) τ r
  · refine pmax_le fun τ => rmax_le fun r => ?_
    obtain ⟨r', hc⟩ := H2 τ r
    rw [← hc.riskZ_odrsuw_Dec_eq hs hP q' hq' y a]
    exact le_pmax_rmax (fun τ r' => riskZ_odrsuw_Dec ownerInfo ag G ε τ r' q' y a) τ r'

/-- forward responsibility of variant 6 is invariant under the same conditions -/
theorem Rf_odrsuw_eq_of_corr (q' : Path T') (hd : q'.subtree.isDecision = true) :
    Rf_odrsuw ownerInfo ag G ε T' q' = Rf_odrsuw ownerInfo ag G ε T (f q') := by
  obtain ⟨z, hz⟩ := GTree.label?_of_isDecision hd
  rw [Rf_odrsuw_eq_lmax ownerInfo ag G ε q' hz, Rf_odrsuw_eq_lmax ownerInfo ag G ε (f q') (hs.lab q' z hz)]
  exact lmax_congr _ fun a _ => rho_odrsuw_Dec_eq_of_corr hs hP H1 H2 q' hz z a

end corr

/-! ### Relations between resolutions, lifted along derivations -/

/-- a relation between resolutions of the two sides of a local rewrite, lifted along a
derivation: the resolutions agree on the context and are related at the rewritten subtrees -/
def Ctx.RelRes (Rel : ∀ {t t' : GTree S O K}, L t t' → Res t → Res t' → Prop) :
    {T T' : GTree S O K} → Ctx (SigHom.id S) L T T' → Res T → Res T' → Prop
  | _, _, .outcome _, _, _ => True
  | _, _, .here l, r, r' => Rel l r r'
  | _, _, .decision _ hc, r, r' => ∀ a, Ctx.RelRes Rel (hc a) (r a) (r' a)
  | _, _, .ambiguity _ hc, (i, r), (i', r') => i = i' ∧ ∀ j, Ctx.RelRes Rel (hc j) (r j) (r' j)
  | _, _, .chance _ _ hc, r, r' => ∀ j, Ctx.RelRes Rel (hc j) (r j) (r' j)

section spec
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
variable (bk : ∀ {t t' : GTree S O K}, L t t' → Path t' → Path t)
variable (Good : ∀ {t t' : GTree S O K}, L t t' → Prop) (P : S.Y → Prop)

/-- the local data of a one-sided scenario correspondence restricted to reachable positions,
for the local rewrites satisfying `Good` applied to well-formed subtrees: every resolution of
the new tree is related to one of the old tree, related resolutions have the same likelihood
at the root and at the reachable positions, and reachability is transported -/
structure ReachSpecLe (Rel : ∀ {t t' : GTree S O K}, L t t' → Res t → Res t' → Prop) : Prop where
  ex : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ r' : Res t', ∃ r, Rel l r r'
  root : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ {r : Res t} {r' : Res t'}, Rel l r r' →
    ∀ σ τ : Profile S, like ag G ε σ τ t' r' = like ag G ε σ τ t r
  pos : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ {r : Res t} {r' : Res t'}, Rel l r r' →
    ∀ (σ τ : Profile S) (q' : Path t'), Path.reachable ag G τ r' q' = true →
    likeAt ag G ε σ τ t' r' q' = likeAt ag G ε σ τ t r (bk l q')
  reach : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ {r : Res t} {r' : Res t'}, Rel l r r' →
    ∀ (τ : Profile S) (q' : Path t'), Path.reachable ag G τ r' q' = true →
    Path.reachable ag G τ r (bk l q') = true

/-- the two-sided version: also every resolution of the old tree is related to one of the new
tree, and every reachable position of the old tree carrying a label with `P` is hit -/
structure ReachSpec (Rel : ∀ {t t' : GTree S O K}, L t t' → Res t → Res t' → Prop) : Prop
    extends ReachSpecLe ag G ε bk Good Rel where
  ex' : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ r : Res t, ∃ r', Rel l r r'
  surj : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ {r : Res t} {r' : Res t'}, Rel l r r' →
    ∀ (τ : Profile S) (q : Path t) (y : S.Y), P y → q.subtree.label? = some y →
    Path.reachable ag G τ r q = true →
    ∃ q' : Path t', bk l q' = q ∧ q'.subtree.label? = some y ∧ Path.reachable ag G τ r' q' = true

variable {ag G ε bk Good P} {Rel : ∀ {t t' : GTree S O K}, L t t' → Res t → Res t' → Prop}

namespace ReachSpecLe

variable (hR : ReachSpecLe ag G ε bk Good Rel)
include hR

theorem relRes_ex : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ r' : Res T', ∃ r : Res T, Ctx.RelRes Rel h r r'
  | _, _, .outcome _, _, _, _ => ⟨(), trivial⟩
  | _, _, .here l, hwf, hg, r' => hR.ex l hwf (hg _ List.mem_cons_self) r'
  | _, _, .decision _ hc, hwf, hg, r' =>
      have ih := fun a => relRes_ex (hc a) (hwf.decision a)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, hx⟩)) (r' a)
      ⟨fun a => Classical.choose (ih a), fun a => Classical.choose_spec (ih a)⟩
  | _, _, .ambiguity _ hc, hwf, hg, (i, r') =>
      have ih := fun j => relRes_ex (hc j) (hwf.ambiguity j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r' j)
      ⟨(i, fun j => Classical.choose (ih j)), rfl, fun j => Classical.choose_spec (ih j)⟩
  | _, _, .chance _ _ hc, hwf, hg, r' =>
      have ih := fun j => relRes_ex (hc j) (hwf.chance.2.2 j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r' j)
      ⟨fun j => Classical.choose (ih j), fun j => Classical.choose_spec (ih j)⟩

/-- related scenarios have the same likelihood at the root -/
theorem like_rel : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ (r : Res T) (r' : Res T'),
    Ctx.RelRes Rel h r r' → ∀ σ τ : Profile S, like ag G ε σ τ T' r' = like ag G ε σ τ T r
  | _, _, .outcome _, _, _, _, _, _, _, _ => rfl
  | _, _, .here l, hwf, hg, r, r', hrel, σ, τ => hR.root l hwf (hg _ List.mem_cons_self) hrel σ τ
  | _, _, .decision y hc, hwf, hg, r, r', hrel, σ, τ => by
      show like ag G ε σ τ (.decision y _) r' = like ag G ε σ τ (.decision y _) r
      simp only [like]
      exact like_rel (hc _) (hwf.decision _)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨_, Ix.mem_elems _ _, hx⟩)) (r _) (r' _) (hrel _) σ τ
  | _, _, .ambiguity κ hc, hwf, hg, (i, r), (i', r'), hrel, σ, τ => by
      obtain ⟨rfl, hrel⟩ := hrel
      exact like_rel (hc i) (hwf.ambiguity i)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hx⟩)) (r i) (r' i) (hrel i) σ τ
  | _, _, .chance κ p hc, hwf, hg, r, r', hrel, σ, τ => by
      show like ag G ε σ τ (.chance κ p _) r' = like ag G ε σ τ (.chance κ p _) r
      simp only [like]
      congr 1
      exact List.map_congr_left fun j _ =>
        congrArg (p j * ·) (like_rel (hc j) (hwf.chance.2.2 j)
          (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j) σ τ)

/-- reachable positions are mapped to reachable positions -/
theorem reach_rel : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ (r : Res T) (r' : Res T'),
    Ctx.RelRes Rel h r r' → ∀ (τ : Profile S) (q' : Path T'),
      Path.reachable ag G τ r' q' = true → Path.reachable ag G τ r (h.back bk q') = true
  | _, _, .outcome _, _, _, _, _, _, _, .here, _ => rfl
  | _, _, .here l, hwf, hg, r, r', hrel, τ, q', hq' =>
      hR.reach l hwf (hg _ List.mem_cons_self) hrel τ q' hq'
  | _, _, .decision _ _, _, _, _, _, _, _, .here, _ => rfl
  | _, _, .decision y hc, hwf, hg, r, r', hrel, τ, .cons (.dec b) q', hq' => by
      simp only [Path.reachable, Bool.and_eq_true] at hq'
      have ih := reach_rel (hc b) (hwf.decision b)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hx⟩)) (r b) (r' b) (hrel b)
        τ q' hq'.2
      exact (Bool.and_eq_true _ _).mpr ⟨hq'.1, ih⟩
  | _, _, .ambiguity _ _, _, _, (_, _), (_, _), _, _, .here, _ => rfl
  | _, _, .ambiguity κ hc, hwf, hg, (i, r), (i', r'), hrel, τ, .cons (.amb j) q', hq' => by
      obtain ⟨rfl, hrel⟩ := hrel
      simp only [Path.reachable, Bool.and_eq_true] at hq'
      show (decide (i = j) && Path.reachable ag G τ (r j) ((hc j).back bk q')) = true
      simp only [Bool.and_eq_true]
      exact ⟨hq'.1, reach_rel (hc j) (hwf.ambiguity j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        τ q' hq'.2⟩
  | _, _, .chance _ _ _, _, _, _, _, _, _, .here, _ => rfl
  | _, _, .chance κ p hc, hwf, hg, r, r', hrel, τ, .cons (.chn j) q', hq' => by
      simp only [Path.reachable, Bool.and_eq_true] at hq'
      show (decide (0 < p j) && Path.reachable ag G τ (r j) ((hc j).back bk q')) = true
      simp only [Bool.and_eq_true]
      exact ⟨hq'.1, reach_rel (hc j) (hwf.chance.2.2 j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        τ q' hq'.2⟩

/-- related scenarios have the same likelihoods at the reachable positions -/
theorem likeAt_rel : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ (r : Res T) (r' : Res T'),
    Ctx.RelRes Rel h r r' → ∀ (σ τ : Profile S) (q' : Path T'),
      Path.reachable ag G τ r' q' = true →
      likeAt ag G ε σ τ T' r' q' = likeAt ag G ε σ τ T r (h.back bk q')
  | _, _, .outcome _, _, _, _, _, _, _, _, .here, _ => rfl
  | _, _, .here l, hwf, hg, r, r', hrel, σ, τ, q', hq' =>
      hR.pos l hwf (hg _ List.mem_cons_self) hrel σ τ q' hq'
  | _, _, .decision y hc, hwf, hg, r, r', hrel, σ, τ, .here, _ =>
      (likeAt_here ag G ε σ τ _ r').trans
        ((hR.like_rel (.decision y hc) hwf hg r r' hrel σ τ).trans
          (likeAt_here ag G ε σ τ _ r).symm)
  | _, _, .decision y hc, hwf, hg, r, r', hrel, σ, τ, .cons (.dec b) q', hq' => by
      simp only [Path.reachable, Bool.and_eq_true] at hq'
      exact likeAt_rel (hc b) (hwf.decision b)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hx⟩)) (r b) (r' b) (hrel b)
        σ τ q' hq'.2
  | _, _, .ambiguity κ hc, hwf, hg, (i, r), (i', r'), hrel, σ, τ, .here, _ =>
      (likeAt_here ag G ε σ τ (.ambiguity κ _) (i', r')).trans
        ((hR.like_rel (.ambiguity κ hc) hwf hg (i, r) (i', r') hrel σ τ).trans
          (likeAt_here ag G ε σ τ (.ambiguity κ _) (i, r)).symm)
  | _, _, .ambiguity κ hc, hwf, hg, (i, r), (i', r'), hrel, σ, τ, .cons (.amb j) q', hq' => by
      obtain ⟨rfl, hrel⟩ := hrel
      simp only [Path.reachable, Bool.and_eq_true] at hq'
      exact likeAt_rel (hc j) (hwf.ambiguity j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        σ τ q' hq'.2
  | _, _, .chance κ p hc, hwf, hg, r, r', hrel, σ, τ, .here, _ =>
      (likeAt_here ag G ε σ τ _ r').trans
        ((hR.like_rel (.chance κ p hc) hwf hg r r' hrel σ τ).trans
          (likeAt_here ag G ε σ τ _ r).symm)
  | _, _, .chance κ p hc, hwf, hg, r, r', hrel, σ, τ, .cons (.chn j) q', hq' => by
      simp only [Path.reachable, Bool.and_eq_true] at hq'
      exact likeAt_rel (hc j) (hwf.chance.2.2 j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        σ τ q' hq'.2

/-- related scenarios correspond (one-sidedly) on the reachable positions -/
theorem scenCorrLe {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T') (hwf : T.WF)
    (hg : ∀ x ∈ h.locals, Good x.2.2) {r : Res T} {r' : Res T'}
    (hrel : Ctx.RelRes Rel h r r') (τ : Profile S) :
    ScenCorrLe ag G ε (h.back bk) τ r τ r' where
  pos σ q' hq' := hR.likeAt_rel h hwf hg r r' hrel σ τ q' hq'
  reach q' hq' := hR.reach_rel h hwf hg r r' hrel τ q' hq'

variable {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T') (hwf : T.WF)
  (hg : ∀ x ∈ h.locals, Good x.2.2)
  (hlab : ∀ (q' : Path T') (y : S.Y), q'.subtree.label? = some y →
    (h.back bk q').subtree.label? = some y)
include hwf hg hlab

/-- forward responsibility of variant 6 does not increase along a derivation with a
one-sided correspondence -/
theorem Rf_odrsuw_le (q' : Path T') (hd : q'.subtree.isDecision = true) :
    Rf_odrsuw ownerInfo ag G ε T' q' ≤ Rf_odrsuw ownerInfo ag G ε T (h.back bk q') :=
  Rf_odrsuw_le_of_corr hlab
    (fun τ' r' => let ⟨r, hrel⟩ := hR.relRes_ex h hwf hg r'
      ⟨τ', r, hR.scenCorrLe h hwf hg hrel τ'⟩) q' hd

end ReachSpecLe

namespace ReachSpec

variable (hR : ReachSpec ag G ε bk Good P Rel)
include hR

theorem relRes_ex' : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ r : Res T, ∃ r' : Res T', Ctx.RelRes Rel h r r'
  | _, _, .outcome _, _, _, _ => ⟨(), trivial⟩
  | _, _, .here l, hwf, hg, r => hR.ex' l hwf (hg _ List.mem_cons_self) r
  | _, _, .decision _ hc, hwf, hg, r =>
      have ih := fun a => relRes_ex' (hc a) (hwf.decision a)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, hx⟩)) (r a)
      ⟨fun a => Classical.choose (ih a), fun a => Classical.choose_spec (ih a)⟩
  | _, _, .ambiguity _ hc, hwf, hg, (i, r) =>
      have ih := fun j => relRes_ex' (hc j) (hwf.ambiguity j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j)
      ⟨(i, fun j => Classical.choose (ih j)), rfl, fun j => Classical.choose_spec (ih j)⟩
  | _, _, .chance _ _ hc, hwf, hg, r =>
      have ih := fun j => relRes_ex' (hc j) (hwf.chance.2.2 j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j)
      ⟨fun j => Classical.choose (ih j), fun j => Classical.choose_spec (ih j)⟩

/-- every reachable position of the old tree carrying a label with `P` is the image of a
reachable position of the new tree with the same label -/
theorem surj_rel : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ (r : Res T) (r' : Res T'),
    Ctx.RelRes Rel h r r' → ∀ (τ : Profile S) (q : Path T) (y : S.Y), P y →
      q.subtree.label? = some y → Path.reachable ag G τ r q = true →
      ∃ q' : Path T', h.back bk q' = q ∧ q'.subtree.label? = some y ∧
        Path.reachable ag G τ r' q' = true
  | _, _, .outcome _, _, _, _, _, _, _, .here, _, _, hy, _ => by simp [GTree.label?] at hy
  | _, _, .here l, hwf, hg, r, r', hrel, τ, q, y, hP, hy, hq =>
      hR.surj l hwf (hg _ List.mem_cons_self) hrel τ q y hP hy hq
  | _, _, .decision _ _, _, _, _, _, _, _, .here, _, _, hy, _ => ⟨.here, rfl, hy, rfl⟩
  | _, _, .decision y₀ hc, hwf, hg, r, r', hrel, τ, .cons (.dec b) q, y, hP, hy, hq => by
      simp only [Path.reachable, Bool.and_eq_true] at hq
      obtain ⟨q', hq'b, hq'y, hq'r⟩ := surj_rel (hc b) (hwf.decision b)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hx⟩)) (r b) (r' b) (hrel b)
        τ q y hP hy hq.2
      refine ⟨.cons (.dec b) q', congrArg _ hq'b, hq'y, ?_⟩
      exact (Bool.and_eq_true _ _).mpr ⟨hq.1, hq'r⟩
  | _, _, .ambiguity _ _, _, _, (_, _), (_, _), _, _, .here, _, _, hy, _ => by
      simp [GTree.label?] at hy
  | _, _, .ambiguity κ hc, hwf, hg, (i, r), (i', r'), hrel, τ, .cons (.amb j) q, y, hP, hy, hq => by
      obtain ⟨rfl, hrel⟩ := hrel
      simp only [Path.reachable, Bool.and_eq_true] at hq
      obtain ⟨q', hq'b, hq'y, hq'r⟩ := surj_rel (hc j) (hwf.ambiguity j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        τ q y hP hy hq.2
      refine ⟨.cons (.amb j) q', congrArg _ hq'b, hq'y, ?_⟩
      show (decide (i = j) && Path.reachable ag G τ (r' j) q') = true
      simp only [Bool.and_eq_true]
      exact ⟨hq.1, hq'r⟩
  | _, _, .chance _ _ _, _, _, _, _, _, _, .here, _, _, hy, _ => by simp [GTree.label?] at hy
  | _, _, .chance κ p hc, hwf, hg, r, r', hrel, τ, .cons (.chn j) q, y, hP, hy, hq => by
      simp only [Path.reachable, Bool.and_eq_true] at hq
      obtain ⟨q', hq'b, hq'y, hq'r⟩ := surj_rel (hc j) (hwf.chance.2.2 j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        τ q y hP hy hq.2
      refine ⟨.cons (.chn j) q', congrArg _ hq'b, hq'y, ?_⟩
      show (decide (0 < p j) && Path.reachable ag G τ (r' j) q') = true
      simp only [Bool.and_eq_true]
      exact ⟨hq.1, hq'r⟩

/-! ### Invariance of variant 6 -/

/-- related scenarios correspond on the reachable positions -/
theorem scenCorr {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T') (hwf : T.WF)
    (hg : ∀ x ∈ h.locals, Good x.2.2) {r : Res T} {r' : Res T'}
    (hrel : Ctx.RelRes Rel h r r') (τ : Profile S) :
    ScenCorr ag G ε (h.back bk) P τ r τ r' where
  toScenCorrLe := hR.toReachSpecLe.scenCorrLe h hwf hg hrel τ
  surj q y hP hy hq := hR.surj_rel h hwf hg r r' hrel τ q y hP hy hq

variable {T T' : GTree S O K} {M M' : S.Y → Prop} (h : Ctx (SigHom.id S) L T T') (hwf : T.WF)
  (hg : ∀ x ∈ h.locals, Good x.2.2) (hs : SimSpecIM ag G ε (h.back bk) M M')
  (hP : ∀ y, Occ y T' → P y)
include hwf hg hs hP

theorem Rb_odrsuw_eq (q' : Path T') :
    Rb_odrsuw ownerInfo ag G ε T' q' = Rb_odrsuw ownerInfo ag G ε T (h.back bk q') :=
  Rb_odrsuw_eq_of_corr hs hP
    (fun τ' r' => let ⟨r, hrel⟩ := hR.toReachSpecLe.relRes_ex h hwf hg r'
      ⟨τ', r, hR.scenCorr h hwf hg hrel τ'⟩)
    (fun τ r => let ⟨r', hrel⟩ := hR.relRes_ex' h hwf hg r
      ⟨r', hR.scenCorr h hwf hg hrel τ⟩) q'

theorem Rf_odrsuw_eq (q' : Path T') (hd : q'.subtree.isDecision = true) :
    Rf_odrsuw ownerInfo ag G ε T' q' = Rf_odrsuw ownerInfo ag G ε T (h.back bk q') :=
  Rf_odrsuw_eq_of_corr hs hP
    (fun τ' r' => let ⟨r, hrel⟩ := hR.toReachSpecLe.relRes_ex h hwf hg r'
      ⟨τ', r, hR.scenCorr h hwf hg hrel τ'⟩)
    (fun τ r => let ⟨r', hrel⟩ := hR.relRes_ex' h hwf hg r
      ⟨r', hR.scenCorr h hwf hg hrel τ⟩) q' hd

end ReachSpec

end spec

end Responsibility
