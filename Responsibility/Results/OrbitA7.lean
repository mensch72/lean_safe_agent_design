import Responsibility.Results.OrbitA4
import Responsibility.Results.OrbitA5
import Responsibility.Results.OrbitA6

/-!
# Orbits of trees with one complete-information label of the group: (Norm), (OPR)

The class (`InvC`; all conditions semantic, so renamings keep it): well formed, ambiguity nodes
with at most one successor (`OrbitB.GTree.ambLe1`), the group's labels with two actions occur at
most once (`OrbitB.CIm`), the group owns at most one occurring label with two or more actions
(`OneMulti`) and its occurring labels have at most two actions (`TwoG`).  Every move keeps it:
an (IND) merge or split acts outside the group or on the group's one label with two actions
and a node with one action (`IND.invC_fwd`, `IND.invC_bwd`), (IAT) copies nothing under
`ambLe1`.  Variant 6 does not increase along any move: (OwnOnly), (IGC), (IND), (IAT), (IST),
renamings (`odrsuw_IsoInv`), (CAM), (PAM) under `CIm` (`odrsuw_PAMcim`, `Results/OrbitA5.lean`), and a
subgroup either keeps the one label with two actions (variant 6 depends on the group only through
its labels with two actions: `odrsuw_congr_ms`) or has value `0`.  So on the class variant 10 is
variant 6 (`odrsuw_h_val_eq_odrsuw_C`).

Choosing probabilities (`Examples.MinProb`) is in the class: `odrsuw_h_Norm`, `odrsuw_h_OPR`,
`odrspuw_h_Norm`, `odrspuw_h_OPR`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace OrbitA

open OrbitB ForwardF

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}

/-! ### Variant 6 sees only the group's labels with two actions -/

section congr
variable {ag ag' : OwnerMap S I} {G G' : Group I} (ε : Event O) [DecidablePred ε]

/-- the two groups agree on the occurring labels with two actions -/
def MSEq (ag ag' : OwnerMap S I) (G G' : Group I) (t : GTree S O K) : Prop :=
  ∀ y, Occ y t → 2 ≤ (S.act y).elems.length → (ag y ∈ G ↔ ag' y ∈ G')

theorem MSEq.step {t : GTree S O K} (h : MSEq ag ag' G G' t) (s : Step t) : MSEq ag ag' G G' s.target :=
  fun y hy hl => h y (Occ.of_step s hy) hl

theorem MSEq.path {t : GTree S O K} (h : MSEq ag ag' G G' t) (p : Path t) : MSEq ag ag' G G' p.subtree :=
  fun y hy hl => h y (Occ.of_path p hy) hl

theorem like_congr_ms (σ τ : Profile S) :
    ∀ (t : GTree S O K), MSEq ag ag' G G' t → ∀ r : Res t,
      like ag G ε σ τ t r = like ag' G' ε σ τ t r
  | .outcome _, _, _ => rfl
  | .decision y child, h, r => by
      have hc := fun a => like_congr_ms σ τ (child a) (h.step (.dec a)) (r a)
      simp only [like]
      by_cases hl : 2 ≤ (S.act y).elems.length
      · have e := h y ⟨.here, rfl⟩ hl
        by_cases hy : ag y ∈ G
        · rw [if_pos hy, if_pos (e.1 hy)]; exact hc _
        · rw [if_neg hy, if_neg (fun h' => hy (e.2 h'))]; exact hc _
      · have hs : ∀ a b : S.Act y, a = b := Ix.eq_of_length_le_one' (by omega)
        rw [hs (if ag y ∈ G then σ y else τ y) (if ag' y ∈ G' then σ y else τ y)]
        exact hc _
  | .ambiguity _ child, h, (i, r) => by
      simp only [like]
      exact like_congr_ms σ τ (child i) (h.step (.amb i)) (r i)
  | .chance _ _ child, h, r => by
      simp only [like]
      congr 1
      exact List.map_congr_left fun i _ => by
        rw [like_congr_ms σ τ (child i) (h.step (.chn i)) (r i)]

theorem reachable_congr_ms (τ : Profile S) :
    ∀ {t : GTree S O K}, MSEq ag ag' G G' t → ∀ (r : Res t) (q : Path t),
      Path.reachable ag G τ r q = Path.reachable ag' G' τ r q
  | _, _, _, .here => rfl
  | .decision y child, h, r, .cons (.dec a) q => by
      have ih := reachable_congr_ms τ (h.step (.dec a)) (r a) q
      show ((decide (ag y ∈ G) || decide (τ y = a)) && _) = ((decide (ag' y ∈ G') || decide (τ y = a)) && _)
      refine congrArg₂ (· && ·) ?_ ih
      by_cases hl : 2 ≤ (S.act y).elems.length
      · have e := h y ⟨.here, rfl⟩ hl
        by_cases hy : ag y ∈ G
        · simp [hy, e.1 hy]
        · simp [hy, show ag' y ∉ G' from fun h' => hy (e.2 h')]
      · have hs : τ y = a := Ix.eq_of_length_le_one' (by omega) _ _
        simp [hs]
  | .ambiguity _ child, h, (i, r), .cons (.amb j) q =>
      congrArg (decide (i = j) && ·) (reachable_congr_ms τ (h.step (.amb j)) (r j) q)
  | .chance _ p child, h, r, .cons (.chn j) q =>
      congrArg (decide (0 < p j) && ·) (reachable_congr_ms τ (h.step (.chn j)) (r j) q)

theorem riskZ_odrsuw_congr_ms {T : GTree S O K} (h : MSEq ag ag' G G' T) (τ : Profile S) (r : Res T)
    (p : Path T) (s : Step p.subtree) :
    riskZ_odrsuw ownerInfo ag G ε T τ r p s = riskZ_odrsuw ownerInfo ag' G' ε T τ r p s := by
  unfold riskZ_odrsuw
  split
  · have hf : ((ownerInfo : InfoModel I S O K).cls T ag G p).filter (fun q => Path.reachable ag G τ r q) =
        ((ownerInfo : InfoModel I S O K).cls T ag' G' p).filter (fun q => Path.reachable ag' G' τ r q) := by
      show (List.filter _ (p :: _)) = List.filter _ (p :: _)
      exact List.filter_congr fun q _ => reachable_congr_ms τ h r q
    rw [hf]
    refine lmax_congr _ fun q _ => ?_
    congr 1
    · exact pmin_congr fun σ => like_congr_ms ε _ τ _ (h.path q) _
    · exact pmin_congr fun σ => like_congr_ms ε _ τ _ (h.path q) _
  · rfl

theorem Rb_odrsuw_congr_ms {T : GTree S O K} (h : MSEq ag ag' G G' T) (p : Path T) :
    Rb_odrsuw ownerInfo ag G ε T p = Rb_odrsuw ownerInfo ag' G' ε T p := by
  unfold Rb_odrsuw
  refine pmax_congr fun τ => rmax_congr fun r => ?_
  unfold pathSum
  congr 1
  refine List.map_congr_left fun x _ => ?_
  rw [riskZ_odrsuw_congr_ms ε h τ r x.1 x.2]
  by_cases hd : x.1.subtree.isDecision = true
  · obtain ⟨y, hy⟩ := exists_label_of_isDecision hd
    have hg : ∀ (ag₀ : OwnerMap S I) (G₀ : Group I), x.1.subtree.isGdec ag₀ G₀ = decide (ag₀ y ∈ G₀) := by
      intro ag₀ G₀
      revert hy
      generalize x.1.subtree = t
      intro hy
      cases t <;> simp_all [GTree.label?, GTree.isGdec]
    rw [hg ag G, hg ag' G']
    by_cases hl : 2 ≤ (S.act y).elems.length
    · have e := h y ⟨x.1, hy⟩ hl
      by_cases hm : ag y ∈ G
      · simp [hm, e.1 hm]
      · simp [hm, show ag' y ∉ G' from fun h' => hm (e.2 h')]
    · -- a single action carries no risk
      have hz : riskZ_odrsuw ownerInfo ag' G' ε T τ r x.1 x.2 = 0 := by
        obtain ⟨a, ha⟩ : ∃ a : S.Act y, x.2.actAt = some ⟨y, a⟩ := by
          cases hs : x.2.actAt with
          | none =>
            have := Step.label_of_actAt_none x.2 hs
            rw [hy] at this; cases this
          | some e =>
            obtain ⟨y', a⟩ := e
            have := Step.label_of_actAt x.2 hs
            rw [hy] at this
            cases this
            exact ⟨a, rfl⟩
        rw [riskZ_odrsuw_eq_dec ownerInfo ag' G' ε τ r x.1 x.2 ha]
        exact riskZ_odrsuw_Dec_single ag' G' ε τ r x.1 y a (fun b => Ix.eq_of_length_le_one' (ι := S.act y) (by omega) b a)
      simp [hz]
  · have hg : ∀ (ag₀ : OwnerMap S I) (G₀ : Group I), x.1.subtree.isGdec ag₀ G₀ = false := by
      intro ag₀ G₀
      revert hd
      generalize x.1.subtree = t
      intro hd
      cases t <;> simp_all [GTree.isDecision, GTree.isGdec]
    rw [hg ag G, hg ag' G']

theorem Rf_odrsuw_congr_ms {T : GTree S O K} (h : MSEq ag ag' G G' T) (p : Path T) :
    Rf_odrsuw ownerInfo ag G ε T p = Rf_odrsuw ownerInfo ag' G' ε T p := by
  unfold Rf_odrsuw stepMax rho_odrsuw
  exact lmax_congr _ fun s _ => pmax_congr fun τ => rmax_congr fun r => riskZ_odrsuw_congr_ms ε h τ r p s

end congr

theorem Rb_odrsuw_eq_zero_of_none {ag : OwnerMap S I} {G : Group I} (ε : Event O) [DecidablePred ε]
    {T : GTree S O K} (h : ∀ y, Occ y T → 2 ≤ (S.act y).elems.length → ag y ∉ G) (p : Path T) :
    Rb_odrsuw ownerInfo ag G ε T p = 0 := by
  rw [Rb_odrsuw_congr_ms (ag' := ag) (G' := ∅) ε (fun y hy hl => ⟨fun h' => absurd h' (h y hy hl), fun h' => by simp at h'⟩) p]
  unfold Rb_odrsuw
  refine le_antisymm (pmax_le fun τ => rmax_le fun r => le_of_eq ?_) (Rb_odrsuw_nonneg ownerInfo ag ∅ ε p)
  unfold pathSum
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  have : z.1.subtree.isGdec ag ∅ = false := by
    cases hz : z.1.subtree <;> simp [GTree.isGdec]
  simp [this]

theorem Rf_odrsuw_eq_zero_of_none {ag : OwnerMap S I} {G : Group I} (ε : Event O) [DecidablePred ε]
    {T : GTree S O K} (h : ∀ y, Occ y T → 2 ≤ (S.act y).elems.length → ag y ∉ G) (p : Path T) :
    Rf_odrsuw ownerInfo ag G ε T p = 0 := by
  rw [Rf_odrsuw_congr_ms (ag' := ag) (G' := ∅) ε (fun y hy hl => ⟨fun h' => absurd h' (h y hy hl), fun h' => by simp at h'⟩) p]
  refine le_antisymm ?_ (Rf_odrsuw_nonneg ownerInfo ag ∅ ε p)
  unfold Rf_odrsuw stepMax rho_odrsuw
  refine lmax_le' _ le_rfl fun s _ => pmax_le fun τ => rmax_le fun r => ?_
  unfold riskZ_odrsuw
  split
  · refine lmax_le' _ le_rfl fun q _ => ?_
    have : ∀ σ σ' : Profile S, likeAt ag ∅ ε σ τ T r q = likeAt ag ∅ ε σ' τ T r q := fun σ σ' =>
      like_congr_mem ag ∅ ε τ (fun y hy => by simp at hy) _ _
    rw [show (pmin fun σ => likeAt ag ∅ ε (Function.update σ _ _) τ T r q) =
      pmin fun σ => likeAt ag ∅ ε σ τ T r q from pmin_congr fun σ => this _ _, sub_self]
  · exact le_rfl

/-! ### The class -/

/-- the class (all conditions semantic, so kept by renamings): well formed, ambiguity nodes with
at most one successor, complete information for the group's labels with two or more actions, at
most one such occurring label, with at most two actions -/
structure InvC (c : Config K) (v : K) : Prop where
  wf : c.T.WF
  amb : c.T.ambLe1 = true
  ci : CIm c.ag c.G c.T
  one : OneMulti c.ag c.G c.T
  two : TwoG c.ag c.G c.T
  val : c.val (odrsuw (ownerInfos K)) ≤ v
  nn : 0 ≤ v

theorem odrsuw_val_own {I' : Type} [DecidableEq I'] (S : Sig) (ag : OwnerMap S I) (ag' : OwnerMap S I')
    (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I) (G' : Group I')
    (hm : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (p : Path T) (b : Bool) :
    (Config.mk S ag' T ε G' p b).val (odrsuw (ownerInfos K)) = (Config.mk S ag T ε G p b).val (odrsuw (ownerInfos K)) := by
  cases b
  · exact (odrsuw_ownOnly S ag ag' T ε G G' hm p).1.symm
  · exact (odrsuw_ownOnly S ag ag' T ε G G' hm p).2.symm

/-! #### The class along (IND) -/

section indC
variable {y' : S.Y} {ι : Ix} {ag : Option S.Y → I} {G : Group I}
  {T : GTree (S.addLabel (.opt ι)) O K}
  {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K}

theorem IND.invC_fwd (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (Responsibility.IND y' ι) T T')
    (hag : ag none = ag (some y')) (c1 : T.countLabel none = 1) (c2 : T.countLabel (some y') = 1)
    (c3 : T'.countLabel none = 1) (c4 : T'.countLabel (some none) = 0)
    (c5 : T'.countLabel (some (some y')) = 0) (hamb : T.ambLe1 = true) (hci : CIm ag G T)
    (hone : OneMulti ag G T) (htwo : TwoG ag G T) :
    T'.ambLe1 = true ∧ CIm (fun z : Option (Option S.Y) => z.elim (ag none) ag) G T' ∧
      OneMulti (fun z : Option (Option S.Y) => z.elim (ag none) ag) G T' ∧
      TwoG (fun z : Option (Option S.Y) => z.elim (ag none) ag) G T' := by
  have hamb' : T'.ambLe1 = true := Ctx.ambLe1_fwd (fun l h => (IND.ambLe1_iff l).trans h) h hamb
  obtain ⟨h1, h2⟩ := IND.multi_fwd h hag c1 c2 c4 c5 hone htwo
  refine ⟨hamb', ?_, h1, h2⟩
  rintro (_ | x) hx hl
  · exact c3.le
  · exact (Ctx.count_le x (some x) (fun y h => Option.some.inj h)
      (fun l _ => IND.count_some_le l x) h hamb).trans (hci x hx hl)

theorem IND.invC_bwd (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (Responsibility.IND y' ι) T T')
    (hag : ag none = ag (some y')) (c1 : T.countLabel none = 1) (c2 : T.countLabel (some y') = 1)
    (c3 : T'.countLabel none = 1) (hamb' : T'.ambLe1 = true)
    (hci : CIm (fun z : Option (Option S.Y) => z.elim (ag none) ag) G T')
    (hone : OneMulti (fun z : Option (Option S.Y) => z.elim (ag none) ag) G T')
    (htwo : TwoG (fun z : Option (Option S.Y) => z.elim (ag none) ag) G T') :
    T.ambLe1 = true ∧ CIm ag G T ∧ OneMulti ag G T ∧ TwoG ag G T := by
  have hamb : T.ambLe1 = true := Ctx.ambLe1_bwd (fun l h => (IND.ambLe1_iff l).symm.trans h) h hamb'
  obtain ⟨h1, h2⟩ := IND.multi_bwd h hag c3 hone htwo
  refine ⟨hamb, fun x hx hl => ?_, h1, h2⟩
  by_cases h1 : x = none
  · subst h1; exact c1.le
  by_cases h2 : x = some y'
  · subst h2; exact c2.le
  exact (Ctx.count_ge x (some x) rfl (fun l _ => IND.count_some_ge l h1 h2) h hamb').trans
    (hci (some x) hx hl)

end indC



/-! #### The steps -/

theorem EqStep.invC_fwd {c c' : Config K} (h : EqStep c c') {v : K} (hc : InvC c v) : InvC c' v := by
  cases h with
  | own S ag ag' T ε G G' hm p b =>
    exact ⟨hc.wf, hc.amb, CIm.congr hm hc.ci, OneMulti.congr hm hc.one, TwoG.congr hm hc.two,
      (odrsuw_val_own S ag ag' T ε G G' hm p b).trans_le hc.val, hc.nn⟩
  | igc S ag T hT ε G i i' hi hi' p b =>
    have hm : ∀ y, ag y ∈ G ↔ (fun y => if ag y = i' then i else ag y) y ∈ G := fun y => by
      by_cases h : ag y = i' <;> simp [h, hi, hi']
    exact ⟨hc.wf, hc.amb, CIm.congr hm hc.ci, OneMulti.congr hm hc.one, TwoG.congr hm hc.two,
      (odrsuw_val_own S ag _ T ε G G hm p b).trans_le hc.val, hc.nn⟩
  | ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq =>
    obtain ⟨h1, h2, h3, h4⟩ := IND.invC_fwd h hag c1 c2 c3 c4 c5 hc.amb hc.ci hc.one hc.two
    exact ⟨hT', h1, h2, h3, h4,
      le_of_eq_of_le ((odrsuw_IND S y' ι ag hT hT' h ε G hag c1 c2 c3 c4 c5 q).1 hq) hc.val, hc.nn⟩
  | indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql =>
    obtain ⟨h1, h2, h3, h4⟩ := IND.invC_fwd h hag c1 c2 c3 c4 c5 hc.amb hc.ci hc.one hc.two
    exact ⟨hT', h1, h2, h3, h4,
      le_of_eq_of_le ((odrsuw_IND S y' ι ag hT hT' h ε G hag c1 c2 c3 c4 c5 q).2 hq hql) hc.val, hc.nn⟩
  | iat S ι κ ag T T' hT hT' h ε G c1 q hq =>
    have hamb' : T'.ambLe1 = true :=
      Ctx.ambLe1_fwd (fun l h => (IATdec.ambLe1_iff l).trans h) h hc.amb
    have e : ∀ z, 2 ≤ ((S.addLabel (.opt ι)).act z).elems.length → T'.countLabel z = T.countLabel z :=
      fun z _ => le_antisymm (Ctx.count_le z z (fun y h => h)
        (fun l ht => (IATdec.count_eq l (Or.inl ht) z).le) h hc.amb)
        (Ctx.count_ge z z rfl (fun l ht => (IATdec.count_eq l (Or.inr ht) z).ge) h hamb')
    exact ⟨hT', hamb', (countEq_onemulti e).2.1 hc.ci, (countEq_onemulti e).1 hc.one,
      (countEq_onemulti e).2.2 hc.two,
      le_of_eq_of_le ((odrsuw_IATdec S ι κ ag hT hT' h ε G c1 q).1 hq) hc.val, hc.nn⟩
  | iatf S ι κ ag T T' hT hT' h ε G c1 q hq =>
    have hamb' : T'.ambLe1 = true :=
      Ctx.ambLe1_fwd (fun l h => (IATdec.ambLe1_iff l).trans h) h hc.amb
    have e : ∀ z, 2 ≤ ((S.addLabel (.opt ι)).act z).elems.length → T'.countLabel z = T.countLabel z :=
      fun z _ => le_antisymm (Ctx.count_le z z (fun y h => h)
        (fun l ht => (IATdec.count_eq l (Or.inl ht) z).le) h hc.amb)
        (Ctx.count_ge z z rfl (fun l ht => (IATdec.count_eq l (Or.inr ht) z).ge) h hamb')
    exact ⟨hT', hamb', (countEq_onemulti e).2.1 hc.ci, (countEq_onemulti e).1 hc.one,
      (countEq_onemulti e).2.2 hc.two,
      le_of_eq_of_le ((odrsuw_IATdec S ι κ ag hT hT' h ε G c1 q).2 hq) hc.val, hc.nn⟩
  | iatc S ag T T' hT hT' h ε G q hq =>
    have hamb' : T'.ambLe1 = true :=
      Ctx.ambLe1_fwd (fun l h => (IATchn.ambLe1_iff l).trans h) h hc.amb
    have e : ∀ z, 2 ≤ (S.act z).elems.length → T'.countLabel z = T.countLabel z :=
      fun z _ => le_antisymm (Ctx.count_le z z (fun y h => h)
        (fun l ht => (IATchn.count_eq l (Or.inl ht) z).le) h hc.amb)
        (Ctx.count_ge z z rfl (fun l ht => (IATchn.count_eq l (Or.inr ht) z).ge) h hamb')
    exact ⟨hT', hamb', (countEq_onemulti e).2.1 hc.ci, (countEq_onemulti e).1 hc.one,
      (countEq_onemulti e).2.2 hc.two,
      le_of_eq_of_le ((odrsuw_IATchn S ag hT hT' h ε G trivial q).1 hq) hc.val, hc.nn⟩
  | reidx S ag T T' hT hT' h ε G q hq =>
    have hamb' : T'.ambLe1 = true :=
      Ctx.ambLe1_fwd (fun l h => (Reindex.ambLe1_iff l).trans h) h hc.amb
    have e : ∀ z, 2 ≤ (S.act z).elems.length → T'.countLabel z = T.countLabel z :=
      fun z _ => le_antisymm (Ctx.count_le z z (fun y h => h)
        (fun l ht => (Reindex.count_eq l (Or.inl ht) z).le) h hc.amb)
        (Ctx.count_ge z z rfl (fun l ht => (Reindex.count_eq l (Or.inr ht) z).ge) h hamb')
    exact ⟨hT', hamb', (countEq_onemulti e).2.1 hc.ci, (countEq_onemulti e).1 hc.one,
      (countEq_onemulti e).2.2 hc.two,
      le_of_eq_of_le ((odrsuw_Reindex S ag hT hT' h ε G trivial q).1 hq) hc.val, hc.nn⟩
  | iatcf S ag T T' hT hT' h ε G q hq =>
    have hamb' : T'.ambLe1 = true :=
      Ctx.ambLe1_fwd (fun l h => (IATchn.ambLe1_iff l).trans h) h hc.amb
    have e : ∀ z, 2 ≤ (S.act z).elems.length → T'.countLabel z = T.countLabel z :=
      fun z _ => le_antisymm (Ctx.count_le z z (fun y h => h)
        (fun l ht => (IATchn.count_eq l (Or.inl ht) z).le) h hc.amb)
        (Ctx.count_ge z z rfl (fun l ht => (IATchn.count_eq l (Or.inr ht) z).ge) h hamb')
    exact ⟨hT', hamb', (countEq_onemulti e).2.1 hc.ci, (countEq_onemulti e).1 hc.one,
      (countEq_onemulti e).2.2 hc.two,
      le_of_eq_of_le ((odrsuw_IATchn S ag hT hT' h ε G trivial q).2 hq) hc.val, hc.nn⟩
  | reidxf S ag T T' hT hT' h ε G q hq =>
    have hamb' : T'.ambLe1 = true :=
      Ctx.ambLe1_fwd (fun l h => (Reindex.ambLe1_iff l).trans h) h hc.amb
    have e : ∀ z, 2 ≤ (S.act z).elems.length → T'.countLabel z = T.countLabel z :=
      fun z _ => le_antisymm (Ctx.count_le z z (fun y h => h)
        (fun l ht => (Reindex.count_eq l (Or.inl ht) z).le) h hc.amb)
        (Ctx.count_ge z z rfl (fun l ht => (Reindex.count_eq l (Or.inr ht) z).ge) h hamb')
    exact ⟨hT', hamb', (countEq_onemulti e).2.1 hc.ci, (countEq_onemulti e).1 hc.one,
      (countEq_onemulti e).2.2 hc.two,
      le_of_eq_of_le ((odrsuw_Reindex S ag hT hT' h ε G trivial q).2 hq) hc.val, hc.nn⟩
  | ist S ag T T' hT hT' h hcl ε G q hq =>
    have hamb' : T'.ambLe1 = true := Ctx.ambLe1_fwd (fun l h => IST.ambLe1_fwd l h) h hc.amb
    have e : ∀ z, 2 ≤ (S.act z).elems.length → T'.countLabel z = T.countLabel z := fun z hl =>
      le_antisymm (Ctx.count_le' z z (fun y h => h) h (fun l _ => IST.count_le l z))
        (Ctx.count_ge' z z rfl h (fun l _ => IST.count_ge l hl))
    exact ⟨hT', hamb', (countEq_onemulti e).2.1 hc.ci, (countEq_onemulti e).1 hc.one,
      (countEq_onemulti e).2.2 hc.two,
      le_of_eq_of_le ((odrsuw_IST S ag hT hT' h ε G hcl q).1 hq) hc.val, hc.nn⟩
  | istf S ag T T' hT hT' h hcl ε G q hq =>
    have hamb' : T'.ambLe1 = true := Ctx.ambLe1_fwd (fun l h => IST.ambLe1_fwd l h) h hc.amb
    have e : ∀ z, 2 ≤ (S.act z).elems.length → T'.countLabel z = T.countLabel z := fun z hl =>
      le_antisymm (Ctx.count_le' z z (fun y h => h) h (fun l _ => IST.count_le l z))
        (Ctx.count_ge' z z rfl h (fun l _ => IST.count_ge l hl))
    exact ⟨hT', hamb', (countEq_onemulti e).2.1 hc.ci, (countEq_onemulti e).1 hc.one,
      (countEq_onemulti e).2.2 hc.two,
      le_of_eq_of_le ((odrsuw_IST S ag hT hT' h ε G hcl q).2 hq) hc.val, hc.nn⟩
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b =>
    exact ⟨h.wf_fwd hf hT, (TIso.ambLe1_eq h).trans hc.amb, CIm.tiso_fwd hf hag h hc.ci,
      OneMulti.tiso_fwd hf hag h hc.one, TwoG.tiso_fwd hf hag h hc.two,
      le_of_eq_of_le (val_iso _ odrsuw_IsoInv S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b) hc.val,
      hc.nn⟩

theorem EqStep.invC_bwd {c c' : Config K} (h : EqStep c c') {v : K} (hc : InvC c' v) : InvC c v := by
  cases h with
  | own S ag ag' T ε G G' hm p b =>
    have hm' : ∀ y, ag' y ∈ G' ↔ ag y ∈ G := fun y => (hm y).symm
    exact ⟨hc.wf, hc.amb, CIm.congr hm' hc.ci, OneMulti.congr hm' hc.one, TwoG.congr hm' hc.two,
      (odrsuw_val_own S ag ag' T ε G G' hm p b).symm.trans_le hc.val, hc.nn⟩
  | igc S ag T hT ε G i i' hi hi' p b =>
    have hm : ∀ y, ag y ∈ G ↔ (fun y => if ag y = i' then i else ag y) y ∈ G := fun y => by
      by_cases h : ag y = i' <;> simp [h, hi, hi']
    have hm' : ∀ y, (fun y => if ag y = i' then i else ag y) y ∈ G ↔ ag y ∈ G := fun y => (hm y).symm
    exact ⟨hc.wf, hc.amb, CIm.congr hm' hc.ci, OneMulti.congr hm' hc.one, TwoG.congr hm' hc.two,
      (odrsuw_val_own S ag _ T ε G G hm p b).symm.trans_le hc.val, hc.nn⟩
  | ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq =>
    obtain ⟨h1, h2, h3, h4⟩ := IND.invC_bwd h hag c1 c2 c3 hc.amb hc.ci hc.one hc.two
    exact ⟨hT, h1, h2, h3, h4,
      le_of_eq_of_le ((odrsuw_IND S y' ι ag hT hT' h ε G hag c1 c2 c3 c4 c5 q).1 hq).symm hc.val, hc.nn⟩
  | indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql =>
    obtain ⟨h1, h2, h3, h4⟩ := IND.invC_bwd h hag c1 c2 c3 hc.amb hc.ci hc.one hc.two
    exact ⟨hT, h1, h2, h3, h4,
      le_of_eq_of_le ((odrsuw_IND S y' ι ag hT hT' h ε G hag c1 c2 c3 c4 c5 q).2 hq hql).symm hc.val,
      hc.nn⟩
  | iat S ι κ ag T T' hT hT' h ε G c1 q hq =>
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (IATdec.ambLe1_iff l).symm.trans h) h hc.amb
    have e : ∀ z, 2 ≤ ((S.addLabel (.opt ι)).act z).elems.length → T.countLabel z = T'.countLabel z :=
      fun z _ => (le_antisymm (Ctx.count_le z z (fun y h => h)
        (fun l ht => (IATdec.count_eq l (Or.inl ht) z).le) h hamb)
        (Ctx.count_ge z z rfl (fun l ht => (IATdec.count_eq l (Or.inr ht) z).ge) h hc.amb)).symm
    exact ⟨hT, hamb, (countEq_onemulti e).2.1 hc.ci, (countEq_onemulti e).1 hc.one,
      (countEq_onemulti e).2.2 hc.two,
      le_of_eq_of_le ((odrsuw_IATdec S ι κ ag hT hT' h ε G c1 q).1 hq).symm hc.val, hc.nn⟩
  | iatf S ι κ ag T T' hT hT' h ε G c1 q hq =>
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (IATdec.ambLe1_iff l).symm.trans h) h hc.amb
    have e : ∀ z, 2 ≤ ((S.addLabel (.opt ι)).act z).elems.length → T.countLabel z = T'.countLabel z :=
      fun z _ => (le_antisymm (Ctx.count_le z z (fun y h => h)
        (fun l ht => (IATdec.count_eq l (Or.inl ht) z).le) h hamb)
        (Ctx.count_ge z z rfl (fun l ht => (IATdec.count_eq l (Or.inr ht) z).ge) h hc.amb)).symm
    exact ⟨hT, hamb, (countEq_onemulti e).2.1 hc.ci, (countEq_onemulti e).1 hc.one,
      (countEq_onemulti e).2.2 hc.two,
      le_of_eq_of_le ((odrsuw_IATdec S ι κ ag hT hT' h ε G c1 q).2 hq).symm hc.val, hc.nn⟩
  | iatc S ag T T' hT hT' h ε G q hq =>
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (IATchn.ambLe1_iff l).symm.trans h) h hc.amb
    have e : ∀ z, 2 ≤ (S.act z).elems.length → T.countLabel z = T'.countLabel z :=
      fun z _ => (le_antisymm (Ctx.count_le z z (fun y h => h)
        (fun l ht => (IATchn.count_eq l (Or.inl ht) z).le) h hamb)
        (Ctx.count_ge z z rfl (fun l ht => (IATchn.count_eq l (Or.inr ht) z).ge) h hc.amb)).symm
    exact ⟨hT, hamb, (countEq_onemulti e).2.1 hc.ci, (countEq_onemulti e).1 hc.one,
      (countEq_onemulti e).2.2 hc.two,
      le_of_eq_of_le ((odrsuw_IATchn S ag hT hT' h ε G trivial q).1 hq).symm hc.val, hc.nn⟩
  | reidx S ag T T' hT hT' h ε G q hq =>
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (Reindex.ambLe1_iff l).symm.trans h) h hc.amb
    have e : ∀ z, 2 ≤ (S.act z).elems.length → T.countLabel z = T'.countLabel z :=
      fun z _ => (le_antisymm (Ctx.count_le z z (fun y h => h)
        (fun l ht => (Reindex.count_eq l (Or.inl ht) z).le) h hamb)
        (Ctx.count_ge z z rfl (fun l ht => (Reindex.count_eq l (Or.inr ht) z).ge) h hc.amb)).symm
    exact ⟨hT, hamb, (countEq_onemulti e).2.1 hc.ci, (countEq_onemulti e).1 hc.one,
      (countEq_onemulti e).2.2 hc.two,
      le_of_eq_of_le ((odrsuw_Reindex S ag hT hT' h ε G trivial q).1 hq).symm hc.val, hc.nn⟩
  | iatcf S ag T T' hT hT' h ε G q hq =>
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (IATchn.ambLe1_iff l).symm.trans h) h hc.amb
    have e : ∀ z, 2 ≤ (S.act z).elems.length → T.countLabel z = T'.countLabel z :=
      fun z _ => (le_antisymm (Ctx.count_le z z (fun y h => h)
        (fun l ht => (IATchn.count_eq l (Or.inl ht) z).le) h hamb)
        (Ctx.count_ge z z rfl (fun l ht => (IATchn.count_eq l (Or.inr ht) z).ge) h hc.amb)).symm
    exact ⟨hT, hamb, (countEq_onemulti e).2.1 hc.ci, (countEq_onemulti e).1 hc.one,
      (countEq_onemulti e).2.2 hc.two,
      le_of_eq_of_le ((odrsuw_IATchn S ag hT hT' h ε G trivial q).2 hq).symm hc.val, hc.nn⟩
  | reidxf S ag T T' hT hT' h ε G q hq =>
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (Reindex.ambLe1_iff l).symm.trans h) h hc.amb
    have e : ∀ z, 2 ≤ (S.act z).elems.length → T.countLabel z = T'.countLabel z :=
      fun z _ => (le_antisymm (Ctx.count_le z z (fun y h => h)
        (fun l ht => (Reindex.count_eq l (Or.inl ht) z).le) h hamb)
        (Ctx.count_ge z z rfl (fun l ht => (Reindex.count_eq l (Or.inr ht) z).ge) h hc.amb)).symm
    exact ⟨hT, hamb, (countEq_onemulti e).2.1 hc.ci, (countEq_onemulti e).1 hc.one,
      (countEq_onemulti e).2.2 hc.two,
      le_of_eq_of_le ((odrsuw_Reindex S ag hT hT' h ε G trivial q).2 hq).symm hc.val, hc.nn⟩
  | ist S ag T T' hT hT' h hcl ε G q hq =>
    have hamb : T.ambLe1 = true := Ctx.ambLe1_bwd (fun l h => IST.ambLe1_bwd l h) h hc.amb
    have e : ∀ z, 2 ≤ (S.act z).elems.length → T.countLabel z = T'.countLabel z := fun z hl =>
      (le_antisymm (Ctx.count_le' z z (fun y h => h) h (fun l _ => IST.count_le l z))
        (Ctx.count_ge' z z rfl h (fun l _ => IST.count_ge l hl))).symm
    exact ⟨hT, hamb, (countEq_onemulti e).2.1 hc.ci, (countEq_onemulti e).1 hc.one,
      (countEq_onemulti e).2.2 hc.two,
      le_of_eq_of_le ((odrsuw_IST S ag hT hT' h ε G hcl q).1 hq).symm hc.val, hc.nn⟩
  | istf S ag T T' hT hT' h hcl ε G q hq =>
    have hamb : T.ambLe1 = true := Ctx.ambLe1_bwd (fun l h => IST.ambLe1_bwd l h) h hc.amb
    have e : ∀ z, 2 ≤ (S.act z).elems.length → T.countLabel z = T'.countLabel z := fun z hl =>
      (le_antisymm (Ctx.count_le' z z (fun y h => h) h (fun l _ => IST.count_le l z))
        (Ctx.count_ge' z z rfl h (fun l _ => IST.count_ge l hl))).symm
    exact ⟨hT, hamb, (countEq_onemulti e).2.1 hc.ci, (countEq_onemulti e).1 hc.one,
      (countEq_onemulti e).2.2 hc.two,
      le_of_eq_of_le ((odrsuw_IST S ag hT hT' h ε G hcl q).2 hq).symm hc.val, hc.nn⟩
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b =>
    exact ⟨hT, (TIso.ambLe1_eq h).symm.trans hc.amb, CIm.tiso_bwd hf hag h hc.ci,
      OneMulti.tiso_bwd hf hag h hc.one, TwoG.tiso_bwd hf hag h hc.two,
      le_of_eq_of_le (val_iso _ odrsuw_IsoInv S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b).symm
        hc.val, hc.nn⟩

end OrbitA

namespace OrbitA

open OrbitB ForwardF

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}

theorem CAM.invC_parts {ι : Ix} {ag : OwnerMap S I} {G : Group I} {y₀ : S.Y} {T : GTree S O K}
    {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) (CAM ι) T T') (q : Path T')
    (hl : h.locals.map (fun l => l.2.2.label) = [y₀]) (hq : h.localPositions = [q])
    (hy : ag y₀ ∈ G) (c1 : T.countLabel y₀ = 1) (hamb : T.ambLe1 = true)
    (hci : CIm ag G T) (hone : OneMulti ag G T) (htwo : TwoG ag G T) :
    T'.ambLe1 = true ∧ CIm (CAM.ag' ag y₀) G T' ∧ OneMulti (CAM.ag' ag y₀) G T' ∧
      TwoG (CAM.ag' ag y₀) G T' := by
  obtain ⟨e, child, e1, e2⟩ := CAM.setup h q hl hq
  have hlen : (S.act y₀).elems.length = ι.elems.length + 1 := by
    rw [Ix.length_elems_equiv e, OrbitB.Ix.opt_length]
  have hι : ι.elems.length ≤ 1 := by
    have := htwo y₀ hy (by rw [c1]; exact one_ne_zero); omega
  have hlocs : h.locals.length = 1 := by have := congrArg List.length hl; simpa using this
  have hqlab : q.subtree.label? = some none := by rw [e1]; rfl
  have hblab : (h.back CAM.bk q).subtree.label? = some y₀ := by rw [e2]; rfl
  have hT0 : ∀ z, T'.countLabel (some z) ≠ 0 → T.countLabel z ≠ 0 := fun z hz h0 =>
    hz (Nat.le_zero.1 ((Ctx.count_le' z (some z) (fun y h => Option.some.inj h) h
      (fun l _ => CAM.count_some_le l z)).trans h0.le))
  refine ⟨Ctx.ambLe1_fwd (fun l h => CAM.ambLe1_fwd l h) h hamb, ?_, ?_, ?_⟩
  · rintro (_ | z) hz hl'
    · exact (Ctx.count_out_le none (fun y => Option.some_ne_none y) (fun l => CAM.count_none_le l)
        h).trans hlocs.le
    · exact (Ctx.count_le' z (some z) (fun y h => Option.some.inj h) h
        (fun l _ => CAM.count_some_le l z)).trans (hci z hz hl')
  swap
  · rintro (_ | z) hz hc
    · show ι.elems.length ≤ 2
      omega
    · exact htwo z hz (hT0 z hc)
  · have hT0 : ∀ z, T'.countLabel (some z) ≠ 0 → T.countLabel z ≠ 0 := fun z hz h0 =>
      hz (Nat.le_zero.1 ((Ctx.count_le' z (some z) (fun y h => Option.some.inj h) h
        (fun l _ => CAM.count_some_le l z)).trans h0.le))
    have hmy : 2 ≤ (S.act y₀).elems.length := by have := Ix.one_le_length ι; omega
    have hns : ∀ z, ag z ∈ G → 2 ≤ (S.act z).elems.length → T'.countLabel (some z) ≠ 0 → False := by
      intro z hz hl' hc
      have := hone z y₀ hz hy hl' hmy (hT0 z hc) (by rw [c1]; exact one_ne_zero)
      subst this
      obtain ⟨p', hp'⟩ := (occ_iff_countLabel_ne_zero _ _).2 hc
      exact CAM.no_some h q hq hqlab hblab c1 p' hp'
    rintro (_ | z) (_ | z') hz hz' hl₁ hl₂ hc₁ hc₂
    · rfl
    · exact (hns z' hz' hl₂ hc₂).elim
    · exact (hns z hz hl₁ hc₁).elim
    · exact congrArg some (hone z z' hz hz' hl₁ hl₂ (hT0 z hc₁) (hT0 z' hc₂))

theorem OrbitStep.invC {c c' : Config K} (h : OrbitStep c c') {v : K} (hc : InvC c v) :
    InvC c' v := by
  cases h with
  | eq h => exact EqStep.invC_fwd h hc
  | eq' h => exact EqStep.invC_bwd h hc
  | sub S ag T hT ε G H hH p b =>
    refine ⟨hc.wf, hc.amb, fun y hy hl => hc.ci y (hH hy) hl,
      fun y y' hy hy' => hc.one y y' (hH hy) (hH hy'), fun y hy => hc.two y (hH hy), ?_, hc.nn⟩
    by_cases hex : ∃ y, ag y ∈ H ∧ 2 ≤ (S.act y).elems.length ∧ T.countLabel y ≠ 0
    · obtain ⟨y, hyH, hyl, hyc⟩ := hex
      have hms : MSEq ag ag H G T := fun z hz hl => by
        refine ⟨fun h' => hH h', fun h' => ?_⟩
        have := hc.one z y h' (hH hyH) hl hyl ((occ_iff_countLabel_ne_zero _ _).1 hz) hyc
        rw [this]; exact hyH
      refine le_of_eq_of_le ?_ hc.val
      cases b
      · exact Rb_odrsuw_congr_ms ε hms p
      · exact Rf_odrsuw_congr_ms ε hms p
    · have hn : ∀ y, Occ y T → 2 ≤ (S.act y).elems.length → ag y ∉ H := fun y hy hl hm =>
        hex ⟨y, hm, hl, (occ_iff_countLabel_ne_zero _ _).1 hy⟩
      refine le_of_eq_of_le ?_ hc.nn
      cases b
      · exact Rb_odrsuw_eq_zero_of_none ε hn p
      · exact Rf_odrsuw_eq_zero_of_none ε hn p
  | pam S ι ag y T T' hT hT' h ε G q hl hq hy c1 r hr =>
    obtain ⟨h1, h2, h3, h4⟩ := CAM.invC_parts h q hl hq hy c1 hc.amb hc.ci hc.one hc.two
    exact ⟨hT', h1, h2, h3, h4,
      (odrsuw_PAMcim S ι ag y hT hT' h ε G q hl hq hy hc.ci r hr).trans hc.val, hc.nn⟩
  | cam S ι ag y T T' hT hT' h ε G q hl hq hy c1 =>
    obtain ⟨h1, h2, h3, h4⟩ := CAM.invC_parts h q hl hq hy c1 hc.amb hc.ci hc.one hc.two
    exact ⟨hT', h1, h2, h3, h4,
      (odrsuw_CAM S ι ag y hT hT' h ε G q hl hq hy c1).trans hc.val, hc.nn⟩

theorem Deriv.invC {c c' : Config K} (h : Deriv c c') {v : K} (hc : InvC c v) : InvC c' v := by
  induction h with
  | refl => exact hc
  | tail _ hs ih => exact OrbitStep.invC hs ih

theorem val_odrsuw_nonneg (c : Config K) : 0 ≤ c.val (odrsuw (ownerInfos K)) := by
  rcases c with ⟨S, ag, T, ε, G, p, b⟩
  cases b
  · exact Rb_odrsuw_nonneg ownerInfo ag G ε p
  · exact Rf_odrsuw_nonneg ownerInfo ag G ε p

/-- **on the class, variant 10 is variant 6** -/
theorem odrsuw_h_val_eq_odrsuw_C {c : Config K} (hwf : c.T.WF) (hamb : c.T.ambLe1 = true)
    (hci : CIm c.ag c.G c.T) (hone : OneMulti c.ag c.G c.T) (htwo : TwoG c.ag c.G c.T) :
    c.val (odrsuw_h K) = c.val (odrsuw (ownerInfos K)) := by
  refine le_antisymm ?_ (odrsuw_below_odrsuw_h c)
  rw [odrsuw_h_val]
  obtain ⟨c', hd, hx⟩ := (orbitMax_spec hasMax c).1
  rw [hx]
  exact (Deriv.invC hd ⟨hwf, hamb, hci, hone, htwo, le_rfl, val_odrsuw_nonneg c⟩).val

end OrbitA

end Responsibility
