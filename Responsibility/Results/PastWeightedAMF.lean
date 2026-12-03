import Responsibility.Results.PastWeighted

/-!
# (AMFf): (AMF) for ambiguity nodes that are not above the evaluated information set

`paper_v2/PAST_WEIGHTING.md` §4.  PLW fails (AMF) (`eodksuw_not_AMF`): removing a possibility of
an ambiguity node *above* the information set can lower `Z*` and so raise memberships.
(AMFf) (`RF.AMFf`) restricts (AMF) to removals at ambiguity nodes below which the label of the
evaluated node does not occur, i.e. that are not ancestors of any node of its information
set.

* `eodksuw_AMFf`: PLW has (AMFf).  Every position with the evaluated label lies outside the
  removed branches, so the back map of the derivation is a bijection between these positions
  of the two trees (`back_surj_of_label`), keeping probabilities; the scenarios of the new tree
  correspond to scenarios of the old tree (`Ctx.amfBk`) with equal cells, masses and
  likelihoods, and every scenario of the old tree has a scenario of the new tree with the same
  masses at the evaluated label (`Ctx.amfFwd`), so `Z*` is unchanged
  (`zStar_amf`) and PLW's terms in corresponding scenarios agree (`riskZ_eodksuw_Dec_amf`).
  The same argument gives `eodpsuw_AMFf` (eodpsuw has the full (AMF), `eodpsuw_AMF` in
  `Results/WeightedInv.lean`, not imported here).
* The atom closure: (AMFf) holds for removals that keep the nesting of each agent's labels
  (`RF.AMFfn`, `RF.atomClosure_AMFfn`, `eodksuw_t_AMFfn`, `eodpsuw_t_AMFfn`).  **Without that condition
  it fails for PLW.t and eodpsuw.t**: `eodksuw_t_not_AMFf`, `eodpsuw_t_not_AMFf` on the tree
  `Examples.AMFatomW` (the witness of `eodpsuw_t_not_AMF` of `Results/WeightedInvAMF.lean`): the
  removed ambiguity node is not above the information set `{n1, n2}`, but the removed
  possibility joins the two atoms `{w}`, `{v}` of `j`; PLW.t gives `7/20` before and
  `47/80` after the removal (eodpsuw.t `2/5` and `2/3`).  The prototype reports (AMFf) p✓ for
  PLW.t (`PAST_WEIGHTING.md` §4); this Lean witness refutes it.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type}

/-! ### The axiom -/

namespace RF

variable (R : RF K)

/-- (AMFf) removing a possibility of an ambiguity node below which the label of the evaluated
decision node does not occur (so that the node is not an ancestor of any node of the
evaluated information set) does not increase forward responsibility -/
def AMFf {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) {T T' : GTree S O K}, T.WF → T'.WF →
    ∀ (h : Ctx (SigHom.id S) Responsibility.AMF T T') (ε : Event O) [DecidablePred ε]
    (G : Group I) (q : Path T') (y : S.Y), q.subtree.label? = some y →
    (∀ l ∈ h.locals, l.1.countLabel y = 0) →
    R.Rf S ag T' ε G q ≤ R.Rf S ag T ε G (h.back AMF.bk q)

theorem AMFf_of_AMF (h : R.AMF) : R.AMFf :=
  fun S ag _ _ hT hT' d ε _ G q _ hy _ => h S ag hT hT' d ε G q (by
    cases hq : q.subtree with
    | decision _ _ => rfl
    | _ => rw [hq] at hy; simp [GTree.label?] at hy)

/-- (AMFfn) (AMFf) for removals that remove no nesting between two labels of one agent -/
def AMFfn {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) {T T' : GTree S O K}, T.WF → T'.WF →
    ∀ (h : Ctx (SigHom.id S) Responsibility.AMF T T') (ε : Event O) [DecidablePred ε]
    (G : Group I), (∀ pr : S.Y × S.Y, ag pr.1 = ag pr.2 → (pr ∈ T.nestPairs ↔ pr ∈ T'.nestPairs)) →
    ∀ (q : Path T') (y : S.Y), q.subtree.label? = some y →
    (∀ l ∈ h.locals, l.1.countLabel y = 0) →
    R.Rf S ag T' ε G q ≤ R.Rf S ag T ε G (h.back AMF.bk q)

theorem AMFfn_of_AMFf (h : R.AMFf) : R.AMFfn :=
  fun S ag _ _ hT hT' d ε _ G _ q y hy hl => h S ag hT hT' d ε G q y hy hl

/-- the atom closure of a function with (AMFf) has (AMFfn): the unions of atoms are the same
before and after such a removal -/
theorem atomClosure_AMFfn (hR : R.AMFf) : R.atomClosure.AMFfn := by
  intro I O _ S ag T T' hT hT' d ε _ G hc q y hy hl
  have hA : atomSets ag T' G = atomSets ag T G := by
    unfold atomSets
    refine Finset.filter_congr fun M _ => ?_
    constructor
    · intro h pr hpr he
      exact h pr ((hc pr he).1 hpr) he
    · intro h pr hpr he
      exact h pr ((hc pr he).2 hpr) he
  refine Finset.sup'_le ⟨∅, empty_mem_atomSets ag T' G⟩ _ fun M hM => ?_
  refine (hR S (agFict ag M) hT hT' d ε {none} q y hy hl).trans ?_
  exact Finset.le_sup' (fun M => R.Rf S (agFict ag M) T ε {none} (d.back AMF.bk q)) (hA ▸ hM)

end RF

/-! ### Resolutions along a removal -/

namespace AMF

/-- the old resolution: the possibility chosen in the new tree; the removed child resolved by
default -/
def bkResL : {t t' : GTree S O K} → AMF t t' → Res t' → Res t
  | _, _, .remove _ child, (j, rs) => (some j, fun k => match k with
      | none => Res.default (child none)
      | some i => rs i)

/-- the new resolution: the old choice if it is kept, otherwise the default -/
def fwdResL : {t t' : GTree S O K} → AMF t t' → Res t → Res t'
  | _, _, .remove ι _, (i, rs) => (i.getD ι.default, fun j => rs (some j))

theorem bk_prob : ∀ {t t' : GTree S O K} (l : AMF t t') (q : Path t'), (AMF.bk l q).prob = q.prob
  | _, _, .remove _ _, .here => rfl
  | _, _, .remove _ _, .cons (.amb _) _ => rfl

theorem bk_inj : ∀ {t t' : GTree S O K} (l : AMF t t') (q₁ q₂ : Path t'),
    AMF.bk l q₁ = AMF.bk l q₂ → q₁ = q₂
  | _, _, .remove _ _, .here, .here, _ => rfl
  | _, _, .remove _ _, .here, .cons (.amb _) _, e => by cases e
  | _, _, .remove _ _, .cons (.amb _) _, .here, e => by cases e
  | _, _, .remove _ _, .cons (.amb i) q₁, .cons (.amb j) q₂, e => by
      obtain ⟨e1, e2⟩ := Path.cons.inj e
      have hij : i = j := Option.some.inj (Step.amb.inj e1)
      subst hij
      exact congrArg _ (eq_of_heq e2)

theorem occ_of_occ : ∀ {t t' : GTree S O K} (_ : AMF t t') (y : S.Y), Occ y t' → Occ y t
  | _, _, .remove _ _, _, ⟨.here, hq⟩ => by simp [GTree.label?] at hq
  | _, _, .remove _ _, _, ⟨.cons (.amb i) q, hq⟩ => ⟨.cons (.amb (some i)) q, hq⟩

end AMF

namespace Ctx

/-- the scenario of the old tree corresponding to a scenario of the new tree -/
def amfBk : {T T' : GTree S O K} → Ctx (SigHom.id S) AMF T T' → Res T' → Res T
  | _, _, .outcome _, _ => ()
  | _, _, .here l, r' => AMF.bkResL l r'
  | _, _, .decision _ h, r' => fun a => (h a).amfBk (r' a)
  | _, _, .ambiguity _ h, (i, r') => (i, fun j => (h j).amfBk (r' j))
  | _, _, .chance _ _ h, r' => fun j => (h j).amfBk (r' j)

/-- a scenario of the new tree that agrees with a scenario of the old tree outside the removed
possibilities -/
def amfFwd : {T T' : GTree S O K} → Ctx (SigHom.id S) AMF T T' → Res T → Res T'
  | _, _, .outcome _, _ => ()
  | _, _, .here l, r => AMF.fwdResL l r
  | _, _, .decision _ h, r => fun a => (h a).amfFwd (r a)
  | _, _, .ambiguity _ h, (i, r) => (i, fun j => (h j).amfFwd (r j))
  | _, _, .chance _ _ h, r => fun j => (h j).amfFwd (r j)

theorem reachP_amfBk (π : Profile S) : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) AMF T T')
    (r' : Res T') (q' : Path T'),
    Path.reachP π (h.amfBk r') (h.back AMF.bk q') = Path.reachP π r' q'
  | _, _, .outcome _, _, .here => rfl
  | _, _, .here (.remove _ _), _, .here => rfl
  | _, _, .here (.remove _ _), (j, rs), .cons (.amb i) q => by
      show (decide (some j = some i) && Path.reachP π (rs i) q) = (decide (j = i) && Path.reachP π (rs i) q)
      simp only [Option.some.injEq]
  | _, _, .decision _ _, _, .here => rfl
  | _, _, .decision y h, r', .cons (.dec a) q' => by
      have ih := reachP_amfBk π (h a) (r' a) q'
      simp only [Ctx.back, Ctx.amfBk, Path.reachP]
      exact congrArg _ ih
  | _, _, .ambiguity _ _, _, .here => rfl
  | _, _, .ambiguity _ h, (i, r'), .cons (.amb j) q' => by
      show (decide (i = j) && Path.reachP π ((h j).amfBk (r' j)) ((h j).back AMF.bk q')) =
        (decide (i = j) && Path.reachP π (r' j) q')
      rw [reachP_amfBk π (h j) (r' j) q']
  | _, _, .chance _ _ _, _, .here => rfl
  | _, _, .chance _ p h, r', .cons (.chn j) q' => by
      show (decide (0 < p j) && Path.reachP π ((h j).amfBk (r' j)) ((h j).back AMF.bk q')) =
        (decide (0 < p j) && Path.reachP π (r' j) q')
      rw [reachP_amfBk π (h j) (r' j) q']

section like
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] (σ τ : Profile S)

theorem like_amfBk : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) AMF T T') (r' : Res T'),
    like ag G ε σ τ T (h.amfBk r') = like ag G ε σ τ T' r'
  | _, _, .outcome _, _ => rfl
  | _, _, .here (.remove _ _), (_, _) => rfl
  | _, _, .decision y h, r' => by
      show like ag G ε σ τ (.decision y _) (fun a => (h a).amfBk (r' a)) =
        like ag G ε σ τ (.decision y _) r'
      simp only [like]
      exact like_amfBk (h _) _
  | _, _, .ambiguity _ h, (i, r') => by
      show like ag G ε σ τ (.ambiguity _ _) (i, fun j => (h j).amfBk (r' j)) =
        like ag G ε σ τ (.ambiguity _ _) (i, r')
      simp only [like]
      exact like_amfBk (h i) (r' i)
  | _, _, .chance ι p h, r' => by
      show like ag G ε σ τ (.chance ι p _) (fun j => (h j).amfBk (r' j)) =
        like ag G ε σ τ (.chance ι p _) r'
      simp only [like]
      congr 1
      exact List.map_congr_left fun j _ => by rw [like_amfBk (h j) (r' j)]

theorem likeAt_amfBk : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) AMF T T') (r' : Res T')
    (q' : Path T'),
    likeAt ag G ε σ τ T (h.amfBk r') (h.back AMF.bk q') = likeAt ag G ε σ τ T' r' q'
  | _, _, h, r', .here => by
      cases h with
      | outcome _ => rfl
      | here l => cases l with | remove _ _ => obtain ⟨_, _⟩ := r'; rfl
      | decision _ _ => exact like_amfBk ag G ε σ τ _ r'
      | ambiguity _ _ => exact like_amfBk ag G ε σ τ _ r'
      | chance _ _ _ => exact like_amfBk ag G ε σ τ _ r'
  | _, _, .here (.remove _ _), (_, _), .cons (.amb _) _ => rfl
  | _, _, .decision _ h, r', .cons (.dec a) q' => likeAt_amfBk (h a) (r' a) q'
  | _, _, .ambiguity _ h, (_, r'), .cons (.amb j) q' => likeAt_amfBk (h j) (r' j) q'
  | _, _, .chance _ _ h, r', .cons (.chn j) q' => likeAt_amfBk (h j) (r' j) q'

end like

/-- the back map keeps labels -/
theorem back_label_eq : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) AMF T T') (x' : Path T'),
    (h.back AMF.bk x').subtree.label? = x'.subtree.label?
  | _, _, .outcome _, .here => rfl
  | _, _, .here (.remove _ _), .here => rfl
  | _, _, .here (.remove _ _), .cons (.amb _) _ => rfl
  | _, _, .decision _ _, .here => rfl
  | _, _, .decision _ h, .cons (.dec a) x => back_label_eq (h a) x
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .ambiguity _ h, .cons (.amb i) x => back_label_eq (h i) x
  | _, _, .chance _ _ _, .here => rfl
  | _, _, .chance _ _ h, .cons (.chn i) x => back_label_eq (h i) x

/-- outside the removed branches, the new scenario reaches what the old one reaches -/
theorem reachP_amfFwd (π : Profile S) (y : S.Y) : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) AMF T T'),
    (∀ l ∈ h.locals, l.1.countLabel y = 0) → ∀ (r : Res T) (q' : Path T'),
    q'.subtree.label? = some y →
    Path.reachP π (h.amfFwd r) q' = Path.reachP π r (h.back AMF.bk q')
  | _, _, .outcome _, _, _, .here, _ => rfl
  | _, _, .here l, hl, _, q', hy => by
      have h0 := hl ⟨_, _, l⟩ List.mem_cons_self
      exact absurd h0 ((occ_iff_countLabel_ne_zero y _).1 (AMF.occ_of_occ l y ⟨q', hy⟩))
  | _, _, .decision _ _, _, _, .here, _ => rfl
  | _, _, .decision y' h, hl, r, .cons (.dec a) q', hy => by
      have ih := reachP_amfFwd π y (h a)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, hl'⟩)) (r a) q' hy
      simp only [Ctx.back, Ctx.amfFwd]
      exact congrArg _ ih
  | _, _, .ambiguity _ _, _, _, .here, _ => rfl
  | _, _, .ambiguity _ h, hl, (i, r), .cons (.amb j) q', hy => by
      show (decide (i = j) && Path.reachP π ((h j).amfFwd (r j)) q') =
        (decide (i = j) && Path.reachP π (r j) ((h j).back AMF.bk q'))
      rw [reachP_amfFwd π y (h j) (fun l hl' => hl l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl'⟩))
        (r j) q' hy]
  | _, _, .chance _ _ _, _, _, .here, _ => rfl
  | _, _, .chance _ p h, hl, r, .cons (.chn j) q', hy => by
      show (decide (0 < p j) && Path.reachP π ((h j).amfFwd (r j)) q') =
        (decide (0 < p j) && Path.reachP π (r j) ((h j).back AMF.bk q'))
      rw [reachP_amfFwd π y (h j) (fun l hl' => hl l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl'⟩))
        (r j) q' hy]

/-- every position of the old tree with a label that does not occur in the removed branches
comes from the new tree -/
theorem back_surj_of_label (y : S.Y) : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) AMF T T'),
    (∀ l ∈ h.locals, l.1.countLabel y = 0) → ∀ (x : Path T), x.subtree.label? = some y →
    ∃ x' : Path T', h.back AMF.bk x' = x
  | _, _, .outcome _, _, .here, _ => ⟨.here, rfl⟩
  | _, _, .here l, hl, x, hy => by
      have h0 := hl ⟨_, _, l⟩ List.mem_cons_self
      exact absurd h0 ((occ_iff_countLabel_ne_zero y _).1 ⟨x, hy⟩)
  | _, _, .decision _ _, _, .here, _ => ⟨.here, rfl⟩
  | _, _, .decision _ h, hl, .cons (.dec a) x, hy => by
      obtain ⟨x', hx'⟩ := back_surj_of_label y (h a)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, hl'⟩)) x hy
      exact ⟨.cons (.dec a) x', congrArg (Path.cons (.dec a)) hx'⟩
  | _, _, .ambiguity _ _, _, .here, _ => ⟨.here, rfl⟩
  | _, _, .ambiguity _ h, hl, .cons (.amb i) x, hy => by
      obtain ⟨x', hx'⟩ := back_surj_of_label y (h i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) x hy
      exact ⟨.cons (.amb i) x', congrArg (Path.cons (.amb i)) hx'⟩
  | _, _, .chance _ _ _, _, .here, _ => ⟨.here, rfl⟩
  | _, _, .chance _ _ h, hl, .cons (.chn i) x, hy => by
      obtain ⟨x', hx'⟩ := back_surj_of_label y (h i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) x hy
      exact ⟨.cons (.chn i) x', congrArg (Path.cons (.chn i)) hx'⟩

end Ctx

/-! ### Cells along a removal away from the evaluated label -/

section cells
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
variable {T T' : GTree S O K} (h : Ctx (SigHom.id S) AMF T T') {y : S.Y}
  (hl : ∀ l ∈ h.locals, l.1.countLabel y = 0) {q' : Path T'} (hq : q'.subtree.label? = some y)
include hl hq

omit hl hq in
theorem amf_back_inj (x₁ x₂ : Path T') (e : h.back AMF.bk x₁ = h.back AMF.bk x₂) : x₁ = x₂ :=
  Ctx.back_inj' AMF.bk (fun l => AMF.bk_inj l) h x₁ x₂ e

/-- the cell of a new scenario is the image of the cell of the corresponding old scenario -/
theorem cellE_amfBk (τ π : Profile S) (r' : Res T') :
    (cellE ownerInfo ag G T τ π (h.amfBk r') (h.back AMF.bk q')).Perm
      ((cellE ownerInfo ag G T' τ π r' q').map (h.back AMF.bk)) := by
  have hinj : Function.Injective (h.back AMF.bk) := fun a b e => amf_back_inj h a b e
  refine (List.perm_ext_iff_of_nodup (cellE_nodup _ ag G τ π _ _)
    ((cellE_nodup _ ag G τ π r' q').map hinj)).2 fun x => ?_
  have hqb : (h.back AMF.bk q').subtree.label? = some y := (Ctx.back_label_eq h q').trans hq
  constructor
  · intro hx
    obtain ⟨h1, h2⟩ := (mem_cellE ownerInfo ag G).1 hx
    have hxy := (ownerInfo_mem_cls ag G hqb x).1 h1
    obtain ⟨x', rfl⟩ := Ctx.back_surj_of_label y h hl x hxy
    refine List.mem_map.2 ⟨x', (mem_cellE ownerInfo ag G).2 ⟨?_, ?_⟩, rfl⟩
    · exact (ownerInfo_mem_cls ag G hq x').2 ((Ctx.back_label_eq h x').symm.trans hxy)
    · rw [← Ctx.reachP_amfBk _ h r' x']
      exact h2
  · intro hx
    obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, h2⟩ := (mem_cellE ownerInfo ag G).1 hx'
    have hxy := (ownerInfo_mem_cls ag G hq x').1 h1
    refine (mem_cellE ownerInfo ag G).2 ⟨(ownerInfo_mem_cls ag G hqb _).2
      ((Ctx.back_label_eq h x').trans hxy), ?_⟩
    rw [Ctx.reachP_amfBk _ h r' x']
    exact h2

theorem cellSum_amfBk (τ π : Profile S) (r' : Res T') (f : Path T → K) :
    ((cellE ownerInfo ag G T τ π (h.amfBk r') (h.back AMF.bk q')).map fun x => x.prob * f x).sum =
      ((cellE ownerInfo ag G T' τ π r' q').map fun x' => x'.prob * f (h.back AMF.bk x')).sum := by
  rw [((cellE_amfBk ag G h hl hq τ π r').map _).sum_eq, List.map_map]
  congr 1
  exact List.map_congr_left fun x' _ => by
    simp only [Function.comp_apply, Ctx.back_prob AMF.bk (fun l => AMF.bk_prob l) h x']

theorem cellMass_amfBk (τ π : Profile S) (r' : Res T') :
    cellMass ownerInfo ag G T τ π (h.amfBk r') (h.back AMF.bk q') =
      cellMass ownerInfo ag G T' τ π r' q' := by
  have := cellSum_amfBk ag G h hl hq τ π r' fun _ => 1
  simp only [mul_one] at this
  exact this

theorem cellLike_amfBk (τ π : Profile S) (r' : Res T') (σ : Profile S) :
    cellLike ownerInfo ag G ε T τ π (h.amfBk r') (h.back AMF.bk q') σ =
      cellLike ownerInfo ag G ε T' τ π r' q' σ := by
  unfold cellLike
  rw [cellMass_amfBk ag G h hl hq, cellSum_amfBk ag G h hl hq]
  congr 2
  exact List.map_congr_left fun x' _ => by rw [Ctx.likeAt_amfBk]

theorem cellE_amfFwd (τ π : Profile S) (r : Res T) :
    (cellE ownerInfo ag G T τ π r (h.back AMF.bk q')).Perm
      ((cellE ownerInfo ag G T' τ π (h.amfFwd r) q').map (h.back AMF.bk)) := by
  have hinj : Function.Injective (h.back AMF.bk) := fun a b e => amf_back_inj h a b e
  refine (List.perm_ext_iff_of_nodup (cellE_nodup _ ag G τ π _ _)
    ((cellE_nodup _ ag G τ π _ q').map hinj)).2 fun x => ?_
  have hqb : (h.back AMF.bk q').subtree.label? = some y := (Ctx.back_label_eq h q').trans hq
  constructor
  · intro hx
    obtain ⟨h1, h2⟩ := (mem_cellE ownerInfo ag G).1 hx
    have hxy := (ownerInfo_mem_cls ag G hqb x).1 h1
    obtain ⟨x', rfl⟩ := Ctx.back_surj_of_label y h hl x hxy
    have hx'y : x'.subtree.label? = some y := (Ctx.back_label_eq h x').symm.trans hxy
    refine List.mem_map.2 ⟨x', (mem_cellE ownerInfo ag G).2 ⟨(ownerInfo_mem_cls ag G hq x').2 hx'y,
      ?_⟩, rfl⟩
    rw [Ctx.reachP_amfFwd _ y h hl r x' hx'y]
    exact h2
  · intro hx
    obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, h2⟩ := (mem_cellE ownerInfo ag G).1 hx'
    have hxy := (ownerInfo_mem_cls ag G hq x').1 h1
    refine (mem_cellE ownerInfo ag G).2 ⟨(ownerInfo_mem_cls ag G hqb _).2
      ((Ctx.back_label_eq h x').trans hxy), ?_⟩
    rw [← Ctx.reachP_amfFwd _ y h hl r x' hxy]
    exact h2

theorem cellMass_amfFwd (τ π : Profile S) (r : Res T) :
    cellMass ownerInfo ag G T τ π r (h.back AMF.bk q') =
      cellMass ownerInfo ag G T' τ π (h.amfFwd r) q' := by
  unfold cellMass
  rw [((cellE_amfFwd ag G h hl hq τ π r).map _).sum_eq, List.map_map]
  congr 1
  exact List.map_congr_left fun x' _ => Ctx.back_prob AMF.bk (fun l => AMF.bk_prob l) h x'

/-- `Z*` is unchanged -/
theorem zStar_amf : zStar ownerInfo ag G T (h.back AMF.bk q') = zStar ownerInfo ag G T' q' := by
  unfold zStar
  apply le_antisymm
  · refine pmax_le fun τ => rmax_le fun r => pmax_le fun π => ?_
    rw [cellMass_amfFwd ag G h hl hq]
    exact cellMass_le_zStar ownerInfo ag G τ π _ q'
  · refine pmax_le fun τ => rmax_le fun r' => pmax_le fun π => ?_
    rw [← cellMass_amfBk ag G h hl hq]
    exact cellMass_le_zStar ownerInfo ag G τ π _ _

/-- PLW's terms agree in corresponding scenarios -/
theorem riskZ_eodksuw_Dec_amf (τ : Profile S) (r' : Res T') (z : S.Y) (a : S.Act z) :
    riskZ_eodksuw_Dec ownerInfo ag G ε T τ (h.amfBk r') (h.back AMF.bk q') z a =
      riskZ_eodksuw_Dec ownerInfo ag G ε T' τ r' q' z a := by
  unfold riskZ_eodksuw_Dec membW shortW
  congr 1
  refine List.map_congr_left fun π _ => ?_
  rw [cellMass_amfBk ag G h hl hq, zStar_amf ag G h hl hq,
    pmin_congr fun σ => cellLike_amfBk ag G ε h hl hq τ π r' _,
    pmin_congr fun σ => cellLike_amfBk ag G ε h hl hq τ π r' σ]

/-- and so do eodpsuw's -/
theorem riskZ_eodpsuw_Dec_amf (τ : Profile S) (r' : Res T') (z : S.Y) (a : S.Act z) :
    riskZ_eodpsuw_Dec ownerInfo ag G ε T τ (h.amfBk r') (h.back AMF.bk q') z a =
      riskZ_eodpsuw_Dec ownerInfo ag G ε T' τ r' q' z a := by
  unfold riskZ_eodpsuw_Dec
  have e : pastsE ownerInfo ag G T τ (h.amfBk r') (h.back AMF.bk q') =
      pastsE ownerInfo ag G T' τ r' q' := by
    unfold pastsE
    refine List.filter_congr fun π _ => ?_
    rw [(cellE_amfBk ag G h hl hq τ π r').isEmpty_eq, List.isEmpty_map]
  rw [e]
  exact lmax_congr _ fun π _ => by
    rw [pmin_congr fun σ => cellLike_amfBk ag G ε h hl hq τ π r' _,
      pmin_congr fun σ => cellLike_amfBk ag G ε h hl hq τ π r' σ]

theorem Rf_eodksuw_amf : Rf_eodksuw ownerInfo ag G ε T' q' ≤ Rf_eodksuw ownerInfo ag G ε T (h.back AMF.bk q') := by
  have hqb : (h.back AMF.bk q').subtree.label? = some y := (Ctx.back_label_eq h q').trans hq
  rw [Rf_eodksuw_eq_lmax ownerInfo ag G ε q' hq, Rf_eodksuw_eq_lmax ownerInfo ag G ε _ hqb]
  refine lmax_le _ (List.ne_nil_of_mem (Ix.mem_elems _ (S.act y).default)) fun a ha => ?_
  refine le_trans ?_ (le_lmax _ ha)
  unfold rho_eodksuw_Dec
  refine pmax_le fun τ => rmax_le fun r' => ?_
  rw [← riskZ_eodksuw_Dec_amf ag G ε h hl hq τ r' y a]
  exact le_pmax_rmax (fun τ r => riskZ_eodksuw_Dec ownerInfo ag G ε T τ r (h.back AMF.bk q') y a) τ _

theorem Rf_eodpsuw_amf : Rf_eodpsuw ownerInfo ag G ε T' q' ≤ Rf_eodpsuw ownerInfo ag G ε T (h.back AMF.bk q') := by
  have hqb : (h.back AMF.bk q').subtree.label? = some y := (Ctx.back_label_eq h q').trans hq
  rw [Rf_eodpsuw_eq_lmax ownerInfo ag G ε q' hq, Rf_eodpsuw_eq_lmax ownerInfo ag G ε _ hqb]
  refine lmax_le _ (List.ne_nil_of_mem (Ix.mem_elems _ (S.act y).default)) fun a ha => ?_
  refine le_trans ?_ (le_lmax _ ha)
  unfold rho_eodpsuw_Dec
  refine pmax_le fun τ => rmax_le fun r' => ?_
  rw [← riskZ_eodpsuw_Dec_amf ag G ε h hl hq τ r' y a]
  exact le_pmax_rmax (fun τ r => riskZ_eodpsuw_Dec ownerInfo ag G ε T τ r (h.back AMF.bk q') y a) τ _

end cells

/-- **PLW has (AMFf)** -/
theorem eodksuw_AMFf : (eodksuw (ownerInfos K)).AMFf :=
  fun _ ag _ _ _ _ h ε _ G _ _ hq hl => Rf_eodksuw_amf ag G ε h hl hq

/-- eodpsuw has (AMFf) (it has the full (AMF), `eodpsuw_AMF` in `Results/WeightedInv.lean`) -/
theorem eodpsuw_AMFf : (eodpsuw (ownerInfos K)).AMFf :=
  fun _ ag _ _ _ _ h ε _ G _ _ hq hl => Rf_eodpsuw_amf ag G ε h hl hq

/-- PLW.t has (AMFf) for removals that keep the nesting of each agent's labels -/
theorem eodksuw_t_AMFfn : (eodksuw_t K).AMFfn := (eodksuw (ownerInfos K)).atomClosure_AMFfn eodksuw_AMFf

/-- so does eodpsuw.t -/
theorem eodpsuw_t_AMFfn : (eodpsuw_t K).AMFfn := (eodpsuw (ownerInfos K)).atomClosure_AMFfn eodpsuw_AMFf

end Responsibility
