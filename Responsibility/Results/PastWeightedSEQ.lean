import Responsibility.Results.PastWeightedIND
import Responsibility.Results.WeightedSEQ

/-!
# (SEQ) for PLW and PLW.t; the consistency theorem for PLW.t

The proofs of `Results/WeightedSEQ.lean` carry over.  Outside the hole the cells of
corresponding scenarios correspond along the back map with equal probabilities, so cell masses
and `Z*` agree (`Graft.cellMass_back`, `Graft.zStar_back`).  Inside the hole every cell mass is
the subtree's multiplied by the probability `pw.prob > 0` of the path to the hole (or `0` for
own pasts that do not reach it), and so is `Z*` (`Graft.zStar_hole`), so the memberships are
the subtree's; the pairs of the own pasts that do not reach the hole are `(0, 0)` and do not
change the fuzzy maximum (`fuzzyMax_congr_mem0`).  The atom-closure argument of `eodpsuw_t_SEQ` is
repeated verbatim.

* `eodksuw_SEQ`, `eodksuw_t_SEQ`.
* **`eodksuw_t_chain_GSM_IGCminus_ASM_IND_NSRdom_CALb_SEQ_PContReach`**: PLW.t has the chain,
  (GSM), (IGC⁻), (ASM), (IND), (NSR) version (b), (CALb), (SEQ) and continuity at every position
  of positive probability with zero probabilities allowed (`RF.PContReach`, which implies
  (PCont⁺)).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type}

/-! The fuzzy maximum ignores pairs with value `0` (`fuzzyMax_congr_mem0`, `Results/PastWeighted.lean`,
over every ordered field). -/

/-! ### Outside the hole -/

namespace Graft
section cells
variable {u u' : GTree S O K}
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε]

theorem cellMass_back (hu' : u'.decLabels = []) {T T' : GTree S O K} (g : Graft u u' T T')
    (x : Path T') {z : S.Y} (hx : x.subtree.label? = some z) (hz : z ∉ u.decLabels)
    (τ π : Profile S) (r : Res T) (r' : Res T') (hrel : g.RelRes r r') :
    cellMass ownerInfo ag G T' τ π r' x = cellMass ownerInfo ag G T τ π r (g.back x) := by
  have hp := cellE_back_perm ag G hu' g x hx hz τ π r r' hrel
  have hmem : ∀ x' ∈ cellE ownerInfo ag G T' τ π r' x, g.out x' = true := fun x' hx' =>
    out_of_label hu' g x' (ownerInfo_cls_label' ag G ((mem_cellE ownerInfo ag G).1 hx').1 hx)
  unfold cellMass
  rw [← (hp.map _).sum_eq, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x' hx' => (back_prob_out g x' (hmem x' hx')).symm)

theorem zStar_back (hu' : u'.decLabels = []) {T T' : GTree S O K} (g : Graft u u' T T')
    (x : Path T') {z : S.Y} (hx : x.subtree.label? = some z) (hz : z ∉ u.decLabels) :
    zStar ownerInfo ag G T (g.back x) = zStar ownerInfo ag G T' x := by
  apply le_antisymm
  · refine zStar_le_of fun τ π r => ?_
    obtain ⟨r', hrel⟩ := g.relRes_fwd r
    exact (cellMass_back ag G hu' g x hx hz τ π r r' hrel).symm.le.trans
      (cellMass_le_zStar _ _ _ _ _ _ _)
  · refine zStar_le_of fun τ π r' => ?_
    obtain ⟨r, hrel⟩ := g.relRes_bwd r'
    exact (cellMass_back ag G hu' g x hx hz τ π r r' hrel).le.trans
      (cellMass_le_zStar _ _ _ _ _ _ _)

theorem riskZ_eodksuw_Dec_back (hu' : u'.decLabels = []) {T T' : GTree S O K} (g : Graft u u' T T')
    (x : Path T') {z : S.Y} (hx : x.subtree.label? = some z) (hz : z ∉ u.decLabels)
    (τ : Profile S) (r : Res T) (r' : Res T') (hrel : g.RelRes r r') (y : S.Y) (a : S.Act y)
    (H : ∀ π : Profile S,
      ((pmin fun σ => cellLike ownerInfo ag G ε T' τ π r' x (Function.update σ y a)) =
          pmin fun σ => cellLike ownerInfo ag G ε T τ π r (g.back x) (Function.update σ y a)) ∧
        ((pmin fun σ => cellLike ownerInfo ag G ε T' τ π r' x σ) =
          pmin fun σ => cellLike ownerInfo ag G ε T τ π r (g.back x) σ)) :
    riskZ_eodksuw_Dec ownerInfo ag G ε T τ r (g.back x) y a = riskZ_eodksuw_Dec ownerInfo ag G ε T' τ r' x y a := by
  unfold riskZ_eodksuw_Dec membW shortW
  congr 1
  refine List.map_congr_left fun π _ => ?_
  rw [cellMass_back ag G hu' g x hx hz τ π r r' hrel, zStar_back ag G hu' g x hx hz, (H π).1, (H π).2]

variable {ag G ε}

theorem riskZ_eodksuw_back {T T' : GTree S O K} (g : Graft u u' T T') (hu' : u'.decLabels = [])
    (hctx : ∀ z ∈ T'.decLabels, z ∉ u.decLabels) (H : g.OptCorrE ag G ε) (τ : Profile S)
    (r : Res T) (r' : Res T') (hrel : g.RelRes r r') (x : Path T')
    (s : Step (g.back x).subtree) (s' : Step x.subtree) (hx : g.out x = true)
    (hs : s.actAt = s'.actAt) (hg : (g.back x).subtree.isGdec ag G = true) :
    riskZ_eodksuw ownerInfo ag G ε T τ r (g.back x) s = riskZ_eodksuw ownerInfo ag G ε T' τ r' x s' := by
  obtain ⟨z, child, he, hzG⟩ := (GTree.isGdec_eq_true_iff ag G _).1 hg
  have hlab : x.subtree.label? = some z := by rw [← label_back g x hx, he]; rfl
  cases h' : s'.actAt with
  | none =>
    rw [riskZ_eodksuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ (hs.trans h'),
      riskZ_eodksuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ h']
  | some ya =>
    obtain ⟨y, a⟩ := ya
    have hy : y = z := by
      have := Step.label_of_actAt s' h'
      rw [hlab] at this
      exact (Option.some.inj this).symm
    subst hy
    rw [riskZ_eodksuw_eq_dec _ _ _ _ _ _ _ _ (hs.trans h'), riskZ_eodksuw_eq_dec _ _ _ _ _ _ _ _ h']
    exact riskZ_eodksuw_Dec_back ag G ε hu' g x hlab (hctx y (GTree.mem_decLabels_of_label x hlab))
      τ r r' hrel y a fun π => H x y hlab hzG τ r r' hrel π a

/-- **Invariance of eodpsuw along a graft**: if the optima of the weighted cell likelihoods
agree at corresponding decision positions of the group, backward responsibility at positions
not entering a hole is kept -/
theorem Rb_eodksuw_back {T T' : GTree S O K} (g : Graft u u' T T') (hu' : u'.decLabels = [])
    (hctx : ∀ z ∈ T'.decLabels, z ∉ u.decLabels) (H : g.OptCorrE ag G ε) (q : Path T')
    (hq : g.outP q = true) :
    Rb_eodksuw ownerInfo ag G ε T (g.back q) = Rb_eodksuw ownerInfo ag G ε T' q := by
  unfold Rb_eodksuw
  refine pmax_congr fun τ => le_antisymm ?_ ?_
  · refine rmax_le fun r => ?_
    obtain ⟨r', hrel⟩ := g.relRes_fwd r
    rw [pathSum_back ag G g _ _ q hq fun x s s' hx hs hg =>
      riskZ_eodksuw_back g hu' hctx H τ r r' hrel x s s' hx hs hg]
    exact le_rmax (fun r' => pathSum ag G T' (riskZ_eodksuw ownerInfo ag G ε T' τ r') q) r'
  · refine rmax_le fun r' => ?_
    obtain ⟨r, hrel⟩ := g.relRes_bwd r'
    rw [← pathSum_back ag G g _ _ q hq fun x s s' hx hs hg =>
      riskZ_eodksuw_back g hu' hctx H τ r r' hrel x s s' hx hs hg]
    exact le_rmax (fun r => pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T τ r) (g.back q)) r

end cells
end Graft

/-! ### Trees with one scenario -/

section allG
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε]

theorem riskZ_eodksuw_Dec_allG {t : GTree S O K} (hG : ∀ z ∈ t.decLabels, ag z ∈ G)
    (hamb : t.ambFree = true) (τ τ' : Profile S) (r r' : Res t) (x : Path t) (y : S.Y)
    (a : S.Act y) :
    riskZ_eodksuw_Dec ownerInfo ag G ε t τ r x y a = riskZ_eodksuw_Dec ownerInfo ag G ε t τ' r' x y a := by
  have hc : ∀ π, cellE ownerInfo ag G t τ π r x = cellE ownerInfo ag G t τ' π r' x := fun π => by
    unfold cellE
    exact List.filter_congr fun q _ => reachP_allG ag G hG hamb π τ τ' q r r'
  have hl : ∀ π σ, cellLike ownerInfo ag G ε t τ π r x σ = cellLike ownerInfo ag G ε t τ' π r' x σ :=
    fun π σ => by
      unfold cellLike cellMass
      rw [hc π]
      have e : ((cellE ownerInfo ag G t τ' π r' x).map fun q => q.prob * likeAt ag G ε σ τ t r q) =
          (cellE ownerInfo ag G t τ' π r' x).map fun q => q.prob * likeAt ag G ε σ τ' t r' q :=
        List.map_congr_left fun q _ => by rw [likeAt_allG ag G ε hG hamb σ τ τ' q r r']
      rw [e]
  unfold riskZ_eodksuw_Dec membW shortW cellMass
  simp only [hc, hl]

theorem riskZ_eodksuw_allG {t : GTree S O K} (hG : ∀ z ∈ t.decLabels, ag z ∈ G) (hamb : t.ambFree = true)
    (τ τ' : Profile S) (r r' : Res t) (x : Path t) (s : Step x.subtree) :
    riskZ_eodksuw ownerInfo ag G ε t τ r x s = riskZ_eodksuw ownerInfo ag G ε t τ' r' x s := by
  unfold riskZ_eodksuw
  split
  · exact riskZ_eodksuw_Dec_allG ag G ε hG hamb τ τ' r r' x _ _
  · rfl

theorem Rb_eodksuw_allG {t : GTree S O K} (hG : ∀ z ∈ t.decLabels, ag z ∈ G) (hamb : t.ambFree = true)
    (τ : Profile S) (r : Res t) (x : Path t) :
    Rb_eodksuw ownerInfo ag G ε t x = pathSum ag G t (riskZ_eodksuw ownerInfo ag G ε t τ r) x := by
  unfold Rb_eodksuw
  have e : ∀ τ' (r' : Res t), pathSum ag G t (riskZ_eodksuw ownerInfo ag G ε t τ' r') x =
      pathSum ag G t (riskZ_eodksuw ownerInfo ag G ε t τ r) x := fun τ' r' =>
    pathSum_congr ag G (fun q s _ => riskZ_eodksuw_allG ag G ε hG hamb τ' τ r' r q s) x
  rw [pmax_congr fun τ' => rmax_congr fun r' => e τ' r', ForwardF.rmax_const,
    ForwardF.pmax_const]

end allG

/-! ### Inside the hole -/

namespace Graft

variable {u : GTree S O K}

section seqW
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε]

theorem cellMass_hole {T : GTree S O K} (pw : Path T)
    (hS2 : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ pw.subtree.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q)
    (τ π : Profile S) (r : Res T) (x : Path pw.subtree) {y : S.Y} (hx : x.subtree.label? = some y)
    (hpw : Path.reachP (combine ag G π τ) r pw = true) :
    cellMass ownerInfo ag G T τ π r (pw.append x) =
      pw.prob * cellMass ownerInfo ag G pw.subtree τ π (r.restrict pw) x := by
  have hp := cellE_hole_perm ag G pw hS2 τ π r x hx hpw
  unfold cellMass
  rw [← (hp.map _).sum_eq, List.map_map, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun b _ => by
    simp only [Function.comp, Path.prob_append])

theorem cellMass_hole_nil {T : GTree S O K} (pw : Path T)
    (hS2 : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ pw.subtree.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q)
    (τ π : Profile S) (r : Res T) (x : Path pw.subtree) {y : S.Y} (hx : x.subtree.label? = some y)
    (hpw : Path.reachP (combine ag G π τ) r pw = false) :
    cellMass ownerInfo ag G T τ π r (pw.append x) = 0 := by
  unfold cellMass
  rw [cellE_hole_nil ag G pw hS2 τ π r x hx hpw]
  rfl

/-- the own pasts can be changed along the clean path so that they reach the hole, without
changing their cells in the subtree -/
theorem exists_md {T : GTree S O K} (hwf : T.WF) (pw : Path T) (hclean : Path.clean ag G pw = true)
    (τ : Profile S) (r : Res T) (x : Path pw.subtree) :
    ∃ md : Profile S → Profile S, ∀ π, Path.reachP (combine ag G (md π) τ) r pw = true ∧
      cellE ownerInfo ag G pw.subtree τ (md π) (r.restrict pw) x =
        cellE ownerInfo ag G pw.subtree τ π (r.restrict pw) x := by
  obtain ⟨ρ, hρ⟩ := Path.exists_follow ag G τ hwf pw r hclean
  refine ⟨fun π z => if z ∈ pw.decLabelsAlong then ρ z else π z, fun π => ⟨?_, ?_⟩⟩
  · exact hρ _ fun b hb => by simp only [ite_eq_left hb]
  · unfold cellE
    refine List.filter_congr fun q _ => Path.reachP_congr_labels (fun z hz => ?_) _ q
    obtain ⟨q', hq'⟩ := hz
    have hz' : z ∉ pw.decLabelsAlong := fun hb =>
      Path.decLabelsAlong_ne hwf pw hb (GTree.mem_decLabels_of_label q' hq') rfl
    simp only [combine, ite_eq_right hz']

theorem zStar_hole {T : GTree S O K} (hwf : T.WF) (pw : Path T) (hclean : Path.clean ag G pw = true)
    (hS2 : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ pw.subtree.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q)
    (x : Path pw.subtree) {y : S.Y} (hx : x.subtree.label? = some y) :
    zStar ownerInfo ag G T (pw.append x) = pw.prob * zStar ownerInfo ag G pw.subtree x := by
  have hp0 : 0 ≤ pw.prob := Path.prob_nonneg hwf pw
  apply le_antisymm
  · refine zStar_le_of fun τ π r => ?_
    cases hpw : Path.reachP (combine ag G π τ) r pw
    · rw [cellMass_hole_nil ag G pw hS2 τ π r x hx hpw]
      exact mul_nonneg hp0 (zStar_nonneg _ _ _ _)
    · rw [cellMass_hole ag G pw hS2 τ π r x hx hpw]
      exact mul_le_mul_of_nonneg_left (cellMass_le_zStar _ _ _ _ _ _ _) hp0
  · have hpos : 0 < pw.prob := by
      obtain ⟨ρ, hρ⟩ := Path.exists_follow ag G S.defaultProfile hwf pw (Res.default T) hclean
      exact Path.prob_pos_of_reachP _ _ pw (hρ ρ fun _ _ => rfl)
    rw [← le_div_iff₀' hpos]
    refine zStar_le_of fun τ π rs => ?_
    rw [le_div_iff₀' hpos]
    set r := (Res.default T).extend pw rs
    obtain ⟨md, hmd⟩ := exists_md ag G hwf pw hclean τ r x
    have e1 := cellMass_hole ag G pw hS2 τ (md π) r x hx (hmd π).1
    have e2 := (hmd π).2
    rw [Res.restrict_extend] at e1 e2
    have e3 : cellMass ownerInfo ag G pw.subtree τ (md π) rs x =
        cellMass ownerInfo ag G pw.subtree τ π rs x := by
      unfold cellMass
      rw [e2]
    rw [← e3, ← e1]
    exact cellMass_le_zStar _ _ _ _ _ _ _

/-- inside the hole PLW's per-scenario term is that of the subtree taken alone -/
theorem riskZ_eodksuw_Dec_hole {T : GTree S O K} (hwf : T.WF) (pw : Path T)
    (hclean : Path.clean ag G pw = true)
    (hS2 : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ pw.subtree.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q)
    (τ : Profile S) (r : Res T) (x : Path pw.subtree) {y : S.Y} (hx : x.subtree.label? = some y)
    (a : S.Act y) :
    riskZ_eodksuw_Dec ownerInfo ag G ε T τ r (pw.append x) y a =
      riskZ_eodksuw_Dec ownerInfo ag G ε pw.subtree τ (r.restrict pw) x y a := by
  have hzs := zStar_hole ag G hwf pw hclean hS2 x hx
  obtain ⟨md, hmd⟩ := exists_md ag G hwf pw hclean τ r x
  -- the pair of an own past reaching the hole is the subtree's pair
  have hreach : ∀ π, Path.reachP (combine ag G π τ) r pw = true →
      (membW ownerInfo ag G T τ π r (pw.append x), shortW ownerInfo ag G ε T τ π r (pw.append x) y a) =
        (membW ownerInfo ag G pw.subtree τ π (r.restrict pw) x,
          shortW ownerInfo ag G ε pw.subtree τ π (r.restrict pw) x y a) := fun π hpw => by
    have hpos : 0 < pw.prob := Path.prob_pos_of_reachP _ r pw hpw
    unfold membW shortW
    rw [cellMass_hole ag G pw hS2 τ π r x hx hpw, hzs, mul_div_mul_left _ _ hpos.ne',
      pmin_congr fun σ => cellLike_hole ag G ε pw hS2 τ π r x hx hpw _,
      pmin_congr fun σ => cellLike_hole ag G ε pw hS2 τ π r x hx hpw σ]
  have hnot : ∀ π, Path.reachP (combine ag G π τ) r pw = false →
      shortW ownerInfo ag G ε T τ π r (pw.append x) y a = 0 := fun π hpw => by
    have hc := cellE_hole_nil ag G pw hS2 τ π r x hx hpw
    unfold shortW
    rw [pmin_congr fun σ => cellLike_eq_zero_of_nil ownerInfo ag G ε hc _,
      pmin_congr fun σ => cellLike_eq_zero_of_nil ownerInfo ag G ε hc σ]
    simp
  have hsub : ∀ π, (membW ownerInfo ag G pw.subtree τ (md π) (r.restrict pw) x,
      shortW ownerInfo ag G ε pw.subtree τ (md π) (r.restrict pw) x y a) =
      (membW ownerInfo ag G pw.subtree τ π (r.restrict pw) x,
        shortW ownerInfo ag G ε pw.subtree τ π (r.restrict pw) x y a) := fun π => by
    unfold membW shortW cellMass
    rw [(hmd π).2, pmin_congr fun σ => cellLike_congr_cell ag G ε (hmd π).2 _,
      pmin_congr fun σ => cellLike_congr_cell ag G ε (hmd π).2 σ]
  unfold riskZ_eodksuw_Dec
  refine fuzzyMax_congr_mem0 (fun x' hx' => ?_) (fun x' hx' => ?_) (fun x' hx' => ?_)
    (fun x' hx' => ?_) (fun x' hx' => ?_) (fun x' hx' => ?_)
  · obtain ⟨π, -, rfl⟩ := List.mem_map.1 hx'
    exact ⟨membW_nonneg _ _ _ _ _ _ _, membW_le_one _ _ _ _ _ _ _⟩
  · obtain ⟨π, -, rfl⟩ := List.mem_map.1 hx'
    exact shortW_nonneg _ _ _ _ _ _ _ _ _ _
  · obtain ⟨π, -, rfl⟩ := List.mem_map.1 hx'
    exact ⟨membW_nonneg _ _ _ _ _ _ _, membW_le_one _ _ _ _ _ _ _⟩
  · obtain ⟨π, -, rfl⟩ := List.mem_map.1 hx'
    exact shortW_nonneg _ _ _ _ _ _ _ _ _ _
  · obtain ⟨π, -, rfl⟩ := List.mem_map.1 hx'
    cases hpw : Path.reachP (combine ag G π τ) r pw
    · exact Or.inl (hnot π hpw)
    · refine Or.inr ?_
      rw [hreach π hpw]
      exact List.mem_map_of_mem (Sig.mem_allProfiles _ _)
  · obtain ⟨π, -, rfl⟩ := List.mem_map.1 hx'
    refine Or.inr ?_
    rw [← hsub π, ← hreach (md π) (hmd π).1]
    exact List.mem_map_of_mem (Sig.mem_allProfiles _ _)

theorem riskZ_eodksuw_hole {T : GTree S O K} (hwf : T.WF) (pw : Path T) (hclean : Path.clean ag G pw = true)
    (hS2 : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ pw.subtree.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q)
    (τ : Profile S) (r : Res T) (x : Σ q : Path pw.subtree, Step q.subtree) :
    riskZ_eodksuw ownerInfo ag G ε T τ r (pw.extendPrefix x).1 (pw.extendPrefix x).2 =
      riskZ_eodksuw ownerInfo ag G ε pw.subtree τ (r.restrict pw) x.1 x.2 := by
  cases h : x.2.actAt with
  | none =>
    rw [riskZ_eodksuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ ((Path.actAt_extendPrefix pw x).trans h),
      riskZ_eodksuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ h]
  | some ya =>
    obtain ⟨y, a⟩ := ya
    rw [riskZ_eodksuw_eq_dec _ _ _ _ _ _ _ _ ((Path.actAt_extendPrefix pw x).trans h),
      riskZ_eodksuw_eq_dec _ _ _ _ _ _ _ _ h, Path.extendPrefix_fst]
    exact riskZ_eodksuw_Dec_hole ag G ε hwf pw hclean hS2 τ r x.1 (Step.label_of_actAt x.2 h) a

/-- the path sum to a position in the hole splits into the path sum to the hole and that of
the subtree taken alone -/
theorem pathSumW_hole {T : GTree S O K} (hwf : T.WF) (pw : Path T) (hclean : Path.clean ag G pw = true)
    (hS2 : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ pw.subtree.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q)
    (τ : Profile S) (r : Res T) (q : Path pw.subtree) :
    pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T τ r) (pw.append q) =
      pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T τ r) pw +
        pathSum ag G pw.subtree (riskZ_eodksuw ownerInfo ag G ε pw.subtree τ (r.restrict pw)) q := by
  rw [pathSum_append]
  congr 1
  unfold pathSum
  congr 1
  refine List.map_congr_left fun x _ => ?_
  have hc : (pw.extendPrefix x).1.subtree.isGdec ag G = x.1.subtree.isGdec ag G := by
    rw [Path.subtree_extendPrefix']
  by_cases h1 : x.1.subtree.isGdec ag G = true
  · rw [ite_eq_left (hc.trans h1), ite_eq_left h1]
    exact riskZ_eodksuw_hole ag G ε hwf pw hclean hS2 τ r x
  · rw [ite_eq_right (by rw [hc]; exact h1), ite_eq_right h1]

/-- **(SEQ) for eodpsuw.**  `T'` is `T` with the subtree `u` at `pw` (without ambiguity,
with decision nodes of the group only, its labels occurring nowhere else) replaced by the
lottery of an optimal strategy `σ₀`; the path to `pw` is clean.  (i) Outside the hole the
values are kept; (ii) inside, the value is the value at an outcome of the lottery plus the
value in `u` taken alone -/
theorem Rb_eodksuw_seq {T T' : GTree S O K} (σ₀ : Profile S) (g : Graft u (u.play σ₀) T T') {pw : Path T}
    {pw' : Path T'} (hp : g.IsHole pw pw') (hwf : T.WF) (hamb : u.ambFree = true)
    (hG : ∀ z ∈ u.decLabels, ag z ∈ G)
    (hopt : ∀ (σ : Profile S) (r : Res u), wlike ε σ₀ u r ≤ wlike ε σ u r)
    (hctx : ∀ z ∈ T'.decLabels, z ∉ u.decLabels)
    (hS2 : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ u.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q)
    (hclean : Path.clean ag G pw = true) :
    (∀ q' : Path T', g.out q' = true →
      Rb_eodksuw ownerInfo ag G ε T' q' = Rb_eodksuw ownerInfo ag G ε T (g.back q')) ∧
    (∀ (q : Path pw.subtree) (q' : Path pw'.subtree),
      Rb_eodksuw ownerInfo ag G ε T (pw.append q) =
        Rb_eodksuw ownerInfo ag G ε T' (pw'.append q') + Rb_eodksuw ownerInfo ag G ε pw.subtree q) := by
  have H := optCorrE_play ag G ε σ₀ hamb hG hopt g hwf hctx
  have hu' := GTree.decLabels_play σ₀ u
  refine ⟨fun q' hq => (Rb_eodksuw_back g hu' hctx H q' (out_outP g q' hq)).symm, fun q q' => ?_⟩
  obtain ⟨hs1, hs2⟩ := hp.subtree
  have hG1 : ∀ z ∈ pw.subtree.decLabels, ag z ∈ G := by rw [hs1]; exact hG
  have hamb1 : pw.subtree.ambFree = true := by rw [hs1]; exact hamb
  have hS2' : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ pw.subtree.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q := fun x z hx hz => hS2 x z hx (hs1 ▸ hz)
  have hA : ∀ τ (r : Res T) (r' : Res T'), g.RelRes r r' →
      pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T τ r) pw =
        pathSum ag G T' (riskZ_eodksuw ownerInfo ag G ε T' τ r') pw' := by
    intro τ r r' hrel
    have := pathSum_back ag G g _ _ pw' hp.outP fun x s s' hx hs hg =>
      riskZ_eodksuw_back g hu' hctx H τ r r' hrel x s s' hx hs hg
    rwa [hp.back_eq] at this
  have hno : ∀ z ∈ pw'.subtree.decLabels, ag z ∉ G := by
    rw [hs2, hu']; intro z hz; cases hz
  have hT' : ∀ τ (r' : Res T'), pathSum ag G T' (riskZ_eodksuw ownerInfo ag G ε T' τ r') (pw'.append q') =
      pathSum ag G T' (riskZ_eodksuw ownerInfo ag G ε T' τ r') pw' := by
    intro τ r'
    rw [pathSum_append, add_eq_left]
    refine List.sum_eq_zero fun v hv => ?_
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
    have : (pw'.extendPrefix x).1.subtree.isGdec ag G = false := by
      rw [Path.subtree_extendPrefix']; exact isGdec_false_of_noG ag G hno x.1
    simp [this]
  have L : Rb_eodksuw ownerInfo ag G ε T (pw.append q) =
      (pmax fun τ => rmax T fun r => pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T τ r) pw) +
        Rb_eodksuw ownerInfo ag G ε pw.subtree q := by
    rw [Rb_eodksuw.eq_1 ownerInfo ag G ε T (pw.append q), ← pmax_add_const]
    refine pmax_congr fun τ => ?_
    rw [← rmax_add_const]
    refine rmax_congr fun r => ?_
    rw [pathSumW_hole ag G ε hwf pw hclean hS2' τ r q,
      ← Rb_eodksuw_allG ag G ε hG1 hamb1 τ (r.restrict pw) q]
  have R' : Rb_eodksuw ownerInfo ag G ε T' (pw'.append q') =
      pmax fun τ => rmax T' fun r' => pathSum ag G T' (riskZ_eodksuw ownerInfo ag G ε T' τ r') pw' := by
    rw [Rb_eodksuw.eq_1 ownerInfo ag G ε T' (pw'.append q')]
    exact pmax_congr fun τ => rmax_congr fun r' => hT' τ r'
  have M : (pmax fun τ => rmax T fun r => pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T τ r) pw) =
      pmax fun τ => rmax T' fun r' => pathSum ag G T' (riskZ_eodksuw ownerInfo ag G ε T' τ r') pw' := by
    refine pmax_congr fun τ => le_antisymm ?_ ?_
    · refine rmax_le fun r => ?_
      obtain ⟨r', hrel⟩ := g.relRes_fwd r
      rw [hA τ r r' hrel]
      exact le_rmax (fun r' => pathSum ag G T' (riskZ_eodksuw ownerInfo ag G ε T' τ r') pw') r'
    · refine rmax_le fun r' => ?_
      obtain ⟨r, hrel⟩ := g.relRes_bwd r'
      rw [← hA τ r r' hrel]
      exact le_rmax (fun r => pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T τ r) pw) r
  rw [L, R', M]


end seqW

end Graft

/-- **PLW satisfies (SEQ)** -/
theorem eodksuw_SEQ : (eodksuw (ownerInfos K)).SEQ := by
  intro I O _ S ag G i ε _ T T' u σ₀ g pw pw' hp hwf hi _ hown hamb hopt hctx hS2 hclean
  have hG : ∀ z ∈ u.decLabels, ag z ∈ G := fun z hz => hown z hz ▸ hi
  obtain ⟨h1, h2⟩ := Graft.Rb_eodksuw_seq ag G ε σ₀ g hp hwf hamb hG hopt hctx hS2
    (Path.clean_mono ag {i} (Finset.singleton_subset_iff.2 hi) pw hclean)
  exact ⟨fun q' hq _ => h1 q' hq, fun q q' _ _ => h2 q q'⟩

theorem Rb_eodksuw_eq_zero_of_pathSum {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I)
    (ε : Event O) [DecidablePred ε] {T : GTree S O K} (p : Path T)
    (h : ∀ τ (r : Res T), pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T τ r) p = 0) :
    Rb_eodksuw ownerInfo ag G ε T p = 0 := by
  unfold Rb_eodksuw
  rw [pmax_congr fun τ => rmax_congr fun r => h τ r, ForwardF.rmax_const, ForwardF.pmax_const]

open Graft in
/-- **PLW.t satisfies (SEQ).**  Every union of atoms either contains the labels of the hole
and the labels along the path to it (one atom: they are nested and belong to `i`), and then
(SEQ) for PLW applies to the fictitious group, or contains none of them, and then the
fictitious group's values vanish inside the hole and do not see the replacement outside it.
The unions of atoms of `T'` lift to unions of atoms of `T` by adding or removing the labels of
the hole, which do not occur in `T'` -/
theorem eodksuw_t_SEQ : (eodksuw_t K).SEQ := by
  intro I O _ S ag G i ε _ T T' u σ₀ g pw pw' hp hwf hi hdec hown hamb hopt hctx hS2 hclean
  obtain ⟨hs1, hs2⟩ := hp.subtree
  have hu' : (u.play σ₀).decLabels = [] := GTree.decLabels_play σ₀ u
  obtain ⟨y0, hy0⟩ := GTree.label?_of_isDecision hdec
  have hy0L : y0 ∈ u.decLabels := GTree.mem_decLabels_of_label (Path.here : Path u) hy0
  have huL : u.decLabels ≠ [] := List.ne_nil_of_mem hy0L
  have hy0pw : pw.subtree.label? = some y0 := by rw [hs1]; exact hy0
  have hLpw : ∀ z, z ∈ pw.subtree.decLabels ↔ z ∈ u.decLabels := fun z => by rw [hs1]
  have hagA : ∀ b ∈ pw.decLabelsAlong, ag b = i := Path.ag_of_clean ag i pw hclean
  have hAlong' : pw'.decLabelsAlong = pw.decLabelsAlong := hp.decLabelsAlong
  -- the labels of the hole and along the path lie in one atom
  have hcase : ∀ M : Finset S.Y, T.AtomClosed ag M →
      (y0 ∈ M → (∀ z ∈ u.decLabels, z ∈ M) ∧ ∀ b ∈ pw.decLabelsAlong, b ∈ M) ∧
      (y0 ∉ M → (∀ z ∈ u.decLabels, z ∉ M) ∧ ∀ b ∈ pw.decLabelsAlong, b ∉ M) := by
    intro M hM
    have hz : ∀ z ∈ u.decLabels, (y0 ∈ M ↔ z ∈ M) := by
      intro z hz
      rcases GTree.mem_decLabels_label hy0 hz with rfl | hn
      · exact Iff.rfl
      · have hn' : (y0, z) ∈ pw.subtree.nestPairs := by rw [hs1]; exact hn
        exact hM _ (GTree.nestPairs_subtree pw hn') ((hown y0 hy0L).trans (hown z hz).symm)
    have hb : ∀ b ∈ pw.decLabelsAlong, (b ∈ M ↔ y0 ∈ M) := fun b hb =>
      hM _ (Path.decLabelsAlong_nested pw hb ((hLpw y0).2 hy0L))
        ((hagA b hb).trans (hown y0 hy0L).symm)
    exact ⟨fun h => ⟨fun z hz' => (hz z hz').1 h, fun b hb' => (hb b hb').2 h⟩,
      fun h => ⟨fun z hz' hzM => h ((hz z hz').2 hzM), fun b hb' hbM => h ((hb b hb').1 hbM)⟩⟩
  -- case A: the fictitious group owns the hole and the path
  have caseA : ∀ M : Finset S.Y, (∀ z ∈ u.decLabels, z ∈ M) → (∀ b ∈ pw.decLabelsAlong, b ∈ M) →
      (∀ q' : Path T', g.out q' = true → Rb_eodksuw ownerInfo (agFict ag M) {none} ε T' q' =
        Rb_eodksuw ownerInfo (agFict ag M) {none} ε T (g.back q')) ∧
      (∀ (q : Path pw.subtree) (q' : Path pw'.subtree),
        Rb_eodksuw ownerInfo (agFict ag M) {none} ε T (pw.append q) =
          Rb_eodksuw ownerInfo (agFict ag M) {none} ε T' (pw'.append q') +
            Rb_eodksuw ownerInfo (agFict ag M) {none} ε pw.subtree q) := fun M hL hA =>
    Graft.Rb_eodksuw_seq (agFict ag M) {none} ε σ₀ g hp hwf hamb
      (fun z hz => (agFict_mem_iff ag M z).2 (hL z hz)) hopt hctx hS2
      (Path.clean_fict ag i M pw hclean hA)
  -- case B: the fictitious group owns neither
  have caseBi : ∀ M : Finset S.Y, (∀ z ∈ u.decLabels, z ∉ M) →
      (∀ b ∈ pw.decLabelsAlong, b ∉ M) → ∀ q' : Path T', g.out q' = true →
        Rb_eodksuw ownerInfo (agFict ag M) {none} ε T' q' =
          Rb_eodksuw ownerInfo (agFict ag M) {none} ε T (g.back q') := by
    intro M _ hA q' hq
    refine (Graft.Rb_eodksuw_back g hu' hctx ?_ q' (Graft.out_outP g q' hq)).symm
    intro x z hx hzM τ r r' hrel π a
    have hzM' : z ∈ M := (agFict_mem_iff ag M z).1 hzM
    have hzu : z ∉ u.decLabels := hctx z (GTree.mem_decLabels_of_label x hx)
    have hnoL : ∀ x' : Path T', x'.subtree.label? = some z →
        ∀ z' ∈ (g.back x').subtree.decLabels, z' ∉ u.decLabels := by
      intro x' hx' z' hz' hz'L
      have hxo := Graft.out_of_label hu' g x' hx'
      have hbx : (g.back x').subtree.label? = some z := by rw [Graft.label_back g x' hxo]; exact hx'
      obtain ⟨w, hw⟩ := GTree.exists_path_of_mem_decLabels hz'
      have hw' : ((g.back x').append w).subtree.label? = some z' := by
        rw [Path.subtree_append]; exact hw
      obtain ⟨qb, hqb⟩ := hS2 _ z' hw' hz'L
      rcases Path.append_eq_append _ _ _ _ hqb with ⟨v, hv⟩ | ⟨v, hv⟩
      · cases v with
        | here =>
          have e : pw.subtree = (g.back x').subtree := by rw [hv, Path.subtree_append]; rfl
          rw [e, hbx] at hy0pw
          exact hzu ((Option.some.inj hy0pw) ▸ hy0L)
        | cons s v0 =>
          have h1 := Path.label_mem_decLabelsAlong (g.back x') s v0 hbx
          rw [← hv] at h1
          exact hA z h1 hzM'
      · have e : (g.back x').subtree.label? = v.subtree.label? := by rw [hv, Path.subtree_append]
        exact hzu ((hLpw z).1 (GTree.mem_decLabels_of_label v (e ▸ hbx)))
    have hL : ∀ (σ : Profile S) (x' : Path T'), x'.subtree.label? = some z →
        likeAt (agFict ag M) {none} ε σ τ T' r' x' =
          likeAt (agFict ag M) {none} ε (id σ) τ T r (g.back x') :=
      fun σ x' hx' => Graft.likeAt_back_of_noL _ _ ε huL _ τ g x' r r'
        (Graft.out_of_label hu' g x' hx') hrel (hnoL x' hx')
    have hle : ∀ (σ : Profile S) (x' : Path T'), x'.subtree.label? = some z →
        likeAt (agFict ag M) {none} ε (id σ) τ T r (g.back x') ≤
          likeAt (agFict ag M) {none} ε σ τ T r (g.back x') := fun _ _ _ => le_rfl
    exact ⟨Graft.pmin_cellLike_back _ _ ε hu' g x hx hzu τ π r r' hrel id
        (fun σ => Function.update σ z a) (fun _ => rfl) hL hle,
      Graft.pmin_cellLike_back _ _ ε hu' g x hx hzu τ π r r' hrel id id (fun _ => rfl) hL hle⟩
  have caseBii : ∀ M : Finset S.Y, (∀ z ∈ u.decLabels, z ∉ M) →
      (∀ b ∈ pw.decLabelsAlong, b ∉ M) → ∀ (q : Path pw.subtree) (q' : Path pw'.subtree),
        Rb_eodksuw ownerInfo (agFict ag M) {none} ε T (pw.append q) = 0 ∧
        Rb_eodksuw ownerInfo (agFict ag M) {none} ε T' (pw'.append q') = 0 ∧
        Rb_eodksuw ownerInfo (agFict ag M) {none} ε pw.subtree q = 0 := by
    intro M hL hA q q'
    have hA1 : ∀ b ∈ pw.decLabelsAlong, agFict ag M b ∉ ({none} : Finset (Option I)) :=
      fun b hb h => hA b hb ((agFict_mem_iff ag M b).1 h)
    have hL1 : ∀ z ∈ pw.subtree.decLabels, agFict ag M z ∉ ({none} : Finset (Option I)) :=
      fun z hz h => hL z ((hLpw z).1 hz) ((agFict_mem_iff ag M z).1 h)
    refine ⟨Rb_eodksuw_eq_zero_of_pathSum _ _ ε _ fun τ r => pathSum_hole_zero _ _ _ pw q hA1 hL1,
      Rb_eodksuw_eq_zero_of_pathSum _ _ ε _ fun τ r => pathSum_hole_zero _ _ _ pw' q' (by
        rw [hAlong']; exact hA1) (by rw [hs2, hu']; intro z hz; cases hz),
      Rb_eodksuw_eq_zero_of_noG _ _ ε _ hL1 q⟩
  -- unions of atoms of `T` are unions of atoms of `T'`
  have hsubAS : atomSets ag T G ⊆ atomSets ag T' G := fun M hM =>
    mem_atomSets.2 ⟨(mem_atomSets.1 hM).1,
      fun pr hpr hag => (mem_atomSets.1 hM).2 pr (Graft.nestPairs_new hu' g hpr) hag⟩
  -- nested pairs of `T` touching the hole
  have de1 : ∀ a b : S.Y, (a, b) ∈ T.nestPairs → b ∈ u.decLabels →
      a ∈ u.decLabels ∨ a ∈ pw.decLabelsAlong := by
    intro a b h hb
    obtain ⟨xa, hxa, hbx⟩ := GTree.exists_path_of_nestPairs h
    obtain ⟨w, hw⟩ := GTree.exists_path_of_mem_decLabels hbx
    have hw' : (xa.append w).subtree.label? = some b := by rw [Path.subtree_append]; exact hw
    obtain ⟨qb, hqb⟩ := hS2 _ b hw' hb
    rcases Path.append_eq_append _ _ _ _ hqb with ⟨v, hv⟩ | ⟨v, hv⟩
    · cases v with
      | here =>
        have e : pw.subtree = xa.subtree := by rw [hv, Path.subtree_append]; rfl
        rw [e, hxa] at hy0pw
        exact Or.inl ((Option.some.inj hy0pw) ▸ hy0L)
      | cons s v0 =>
        have h1 := Path.label_mem_decLabelsAlong xa s v0 hxa
        rw [← hv] at h1
        exact Or.inr h1
    · have e : xa.subtree.label? = v.subtree.label? := by rw [hv, Path.subtree_append]
      exact Or.inl ((hLpw a).1 (GTree.mem_decLabels_of_label v (e ▸ hxa)))
  have de2 : ∀ a b : S.Y, (a, b) ∈ T.nestPairs → a ∈ u.decLabels → b ∈ u.decLabels := by
    intro a b h ha
    obtain ⟨xa, hxa, hbx⟩ := GTree.exists_path_of_nestPairs h
    obtain ⟨qa, rfl⟩ := hS2 xa a hxa ha
    rw [Path.subtree_append] at hbx
    exact (hLpw b).1 (GTree.decLabels_subtree qa hbx)
  have hLG : ∀ z ∈ u.decLabels.toFinset, z ∈ labelsOf ag G := fun z hz =>
    mem_labelsOf.2 ((hown z (List.mem_toFinset.1 hz)).symm ▸ hi)
  -- lifting unions of atoms of `T'`
  have hlift : ∀ M' ∈ atomSets ag T' G,
      ((∀ b ∈ pw.decLabelsAlong, b ∈ M') → M' ∪ u.decLabels.toFinset ∈ atomSets ag T G) ∧
      ((∀ b ∈ pw.decLabelsAlong, b ∉ M') → M' \ u.decLabels.toFinset ∈ atomSets ag T G) := by
    intro M' hM'
    obtain ⟨hM'G, hM'c⟩ := mem_atomSets.1 hM'
    refine ⟨fun hA => mem_atomSets.2 ⟨Finset.union_subset hM'G hLG, ?_⟩,
      fun hA => mem_atomSets.2 ⟨Finset.sdiff_subset.trans hM'G, ?_⟩⟩
    · rintro ⟨a, b⟩ hpr hag
      simp only [Finset.mem_union, List.mem_toFinset]
      by_cases hb : b ∈ u.decLabels
      · rcases de1 a b hpr hb with ha | ha
        · exact iff_of_true (Or.inr ha) (Or.inr hb)
        · exact iff_of_true (Or.inl (hA a ha)) (Or.inr hb)
      · have ha : a ∉ u.decLabels := fun ha => hb (de2 a b hpr ha)
        simp only [ha, hb, or_false]
        exact hM'c _ (Graft.nestPairs_old g hpr ha hb) hag
    · rintro ⟨a, b⟩ hpr hag
      simp only [Finset.mem_sdiff, List.mem_toFinset]
      by_cases hb : b ∈ u.decLabels
      · rcases de1 a b hpr hb with ha | ha
        · exact iff_of_false (fun h => h.2 ha) (fun h => h.2 hb)
        · exact iff_of_false (fun h => hA a ha h.1) (fun h => h.2 hb)
      · have ha : a ∉ u.decLabels := fun ha => hb (de2 a b hpr ha)
        simp only [ha, hb, not_false_eq_true, and_true]
        exact hM'c _ (Graft.nestPairs_old g hpr ha hb) hag
  -- the labels of the hole do not occur in `T'`
  have hocc : ∀ M M' : Finset S.Y, (∀ y ∈ T'.decLabels, y ∈ M ↔ y ∈ M') → ∀ p : Path T',
      Rb_eodksuw ownerInfo (agFict ag M) {none} ε T' p = Rb_eodksuw ownerInfo (agFict ag M') {none} ε T' p :=
    fun M M' h p => (eodksuw_occOnly S (agFict ag M) (agFict ag M') T' ε {none} {none}
      (fun y hy => by rw [agFict_mem_iff, agFict_mem_iff]; exact h y hy) p).1
  have hoccU : ∀ M' : Finset S.Y, ∀ p : Path T',
      Rb_eodksuw ownerInfo (agFict ag (M' ∪ u.decLabels.toFinset)) {none} ε T' p =
        Rb_eodksuw ownerInfo (agFict ag M') {none} ε T' p := fun M' p =>
    hocc _ _ (fun y hy => by
      simp only [Finset.mem_union, List.mem_toFinset, hctx y hy, or_false]) p
  have hoccD : ∀ M' : Finset S.Y, ∀ p : Path T',
      Rb_eodksuw ownerInfo (agFict ag (M' \ u.decLabels.toFinset)) {none} ε T' p =
        Rb_eodksuw ownerInfo (agFict ag M') {none} ε T' p := fun M' p =>
    hocc _ _ (fun y hy => by
      simp only [Finset.mem_sdiff, List.mem_toFinset, hctx y hy, not_false_eq_true, and_true]) p
  -- the subtree taken alone: owning the hole is owning the group's part of it
  have hoccS : ∀ M : Finset S.Y, (∀ z ∈ u.decLabels, z ∈ M) → ∀ q : Path pw.subtree,
      Rb_eodksuw ownerInfo (agFict ag M) {none} ε pw.subtree q = Rb_eodksuw ownerInfo ag G ε pw.subtree q :=
    fun M hL q => (eodksuw_occOnly S (agFict ag M) ag pw.subtree ε {none} G (fun y hy => by
      rw [agFict_mem_iff]
      have hyL := (hLpw y).1 hy
      exact iff_of_true (hL y hyL) ((hown y hyL).symm ▸ hi)) q).1
  -- if not all labels along the path are owned, none is
  have hnone : ∀ M' ∈ atomSets ag T' G, ¬ (∀ b ∈ pw.decLabelsAlong, b ∈ M') →
      ∀ b ∈ pw.decLabelsAlong, b ∉ M' := by
    intro M' hM' hn b hb hbM
    apply hn
    intro b' hb'
    have hb1 : b ∈ pw'.decLabelsAlong := hAlong' ▸ hb
    have hb2 : b' ∈ pw'.decLabelsAlong := hAlong' ▸ hb'
    rcases Path.decLabelsAlong_pairwise pw' hb2 hb1 with e | h | h
    · exact e ▸ hbM
    · exact ((mem_atomSets.1 hM').2 _ h ((hagA b' hb').trans (hagA b hb).symm)).2 hbM
    · exact ((mem_atomSets.1 hM').2 _ h ((hagA b hb).trans (hagA b' hb').symm)).1 hbM
  refine ⟨fun q' hq _ => ?_, fun q q' _ _ => ?_⟩
  · -- (i)
    show (atomSets ag T' G).sup' ⟨∅, empty_mem_atomSets ag T' G⟩
        (fun M => Rb_eodksuw ownerInfo (agFict ag M) {none} ε T' q') =
      (atomSets ag T G).sup' ⟨∅, empty_mem_atomSets ag T G⟩
        (fun M => Rb_eodksuw ownerInfo (agFict ag M) {none} ε T (g.back q'))
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun M' hM' => ?_
      by_cases hA : ∀ b ∈ pw.decLabelsAlong, b ∈ M'
      · have hM := (hlift M' hM').1 hA
        rw [← hoccU M' q', (caseA _ (fun z hz => Finset.mem_union_right _ (List.mem_toFinset.2 hz))
          (fun b hb => Finset.mem_union_left _ (hA b hb))).1 q' hq]
        exact Finset.le_sup' (fun M => Rb_eodksuw ownerInfo (agFict ag M) {none} ε T (g.back q')) hM
      · have hA' := hnone M' hM' hA
        have hM := (hlift M' hM').2 hA'
        rw [← hoccD M' q', caseBi _ (fun z hz h => (Finset.mem_sdiff.1 h).2 (List.mem_toFinset.2 hz))
          (fun b hb h => hA' b hb (Finset.mem_sdiff.1 h).1) q' hq]
        exact Finset.le_sup' (fun M => Rb_eodksuw ownerInfo (agFict ag M) {none} ε T (g.back q')) hM
    · refine Finset.sup'_le _ _ fun M hM => ?_
      have hMT := (mem_atomSets.1 hM).2
      by_cases hy : y0 ∈ M
      · obtain ⟨hL, hA⟩ := (hcase M hMT).1 hy
        rw [← (caseA M hL hA).1 q' hq]
        exact Finset.le_sup' (fun M => Rb_eodksuw ownerInfo (agFict ag M) {none} ε T' q') (hsubAS hM)
      · obtain ⟨hL, hA⟩ := (hcase M hMT).2 hy
        rw [← caseBi M hL hA q' hq]
        exact Finset.le_sup' (fun M => Rb_eodksuw ownerInfo (agFict ag M) {none} ε T' q') (hsubAS hM)
  · -- (ii)
    have hB : (eodksuw_t K).Rb S ag pw.subtree ε G q = Rb_eodksuw ownerInfo ag G ε pw.subtree q := by
      apply le_antisymm
      · refine RF.atomClosure_Rb_le _ ag _ ε fun N hN => ?_
        show Rb_eodksuw ownerInfo (agFict ag N) {none} ε pw.subtree q ≤ _
        by_cases hy : y0 ∈ N
        · have hL : ∀ z ∈ u.decLabels, z ∈ N := by
            intro z hz
            rcases GTree.mem_decLabels_label hy0 hz with rfl | hn
            · exact hy
            · have hn' : (y0, z) ∈ pw.subtree.nestPairs := by rw [hs1]; exact hn
              exact ((mem_atomSets.1 hN).2 _ hn' ((hown y0 hy0L).trans (hown z hz).symm)).1 hy
          rw [hoccS N hL q]
        · have hL1 : ∀ z ∈ pw.subtree.decLabels, agFict ag N z ∉ ({none} : Finset (Option I)) := by
            intro z hz h
            have hzN := (agFict_mem_iff ag N z).1 h
            rcases GTree.mem_decLabels_label hy0pw hz with rfl | hn
            · exact hy hzN
            · exact hy (((mem_atomSets.1 hN).2 _ hn
                ((hown y0 hy0L).trans (hown z ((hLpw z).1 hz)).symm)).2 hzN)
          rw [Rb_eodksuw_eq_zero_of_noG _ _ ε _ hL1 q]
          exact Rb_eodksuw_nonneg ownerInfo ag G ε q
      · exact RF.le_atomClosure_Rb_self _ ag pw.subtree ε eodksuw_ownOnly q
    rw [hB]
    show (atomSets ag T G).sup' ⟨∅, empty_mem_atomSets ag T G⟩
        (fun M => Rb_eodksuw ownerInfo (agFict ag M) {none} ε T (pw.append q)) =
      (atomSets ag T' G).sup' ⟨∅, empty_mem_atomSets ag T' G⟩
        (fun M => Rb_eodksuw ownerInfo (agFict ag M) {none} ε T' (pw'.append q')) +
        Rb_eodksuw ownerInfo ag G ε pw.subtree q
    have hnn : 0 ≤ (atomSets ag T' G).sup' ⟨∅, empty_mem_atomSets ag T' G⟩
        (fun M => Rb_eodksuw ownerInfo (agFict ag M) {none} ε T' (pw'.append q')) :=
      (Rb_eodksuw_nonneg ownerInfo _ _ ε _).trans (Finset.le_sup'
        (fun M => Rb_eodksuw ownerInfo (agFict ag M) {none} ε T' (pw'.append q'))
        (empty_mem_atomSets ag T' G))
    have hB0 := Rb_eodksuw_nonneg ownerInfo ag G ε q
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun M hM => ?_
      have hMT := (mem_atomSets.1 hM).2
      by_cases hy : y0 ∈ M
      · obtain ⟨hL, hA⟩ := (hcase M hMT).1 hy
        rw [(caseA M hL hA).2 q q', hoccS M hL q]
        have := Finset.le_sup'
          (fun M => Rb_eodksuw ownerInfo (agFict ag M) {none} ε T' (pw'.append q')) (hsubAS hM)
        linarith
      · obtain ⟨hL, hA⟩ := (hcase M hMT).2 hy
        rw [(caseBii M hL hA q q').1]
        linarith
    · -- the value of the whole group is attained with the hole owned
      have hall : Rb_eodksuw ownerInfo ag G ε pw.subtree q ≤
          (atomSets ag T G).sup' ⟨∅, empty_mem_atomSets ag T G⟩
            (fun M => Rb_eodksuw ownerInfo (agFict ag M) {none} ε T (pw.append q)) := by
        have hM := RF.labelsOf_mem_atomSets ag T (G := G)
        have hL : ∀ z ∈ u.decLabels, z ∈ labelsOf ag G := fun z hz =>
          mem_labelsOf.2 ((hown z hz).symm ▸ hi)
        have hA : ∀ b ∈ pw.decLabelsAlong, b ∈ labelsOf ag G := fun b hb =>
          mem_labelsOf.2 ((hagA b hb).symm ▸ hi)
        refine le_trans ?_ (Finset.le_sup'
          (fun M => Rb_eodksuw ownerInfo (agFict ag M) {none} ε T (pw.append q)) hM)
        rw [(caseA _ hL hA).2 q q', hoccS _ hL q]
        linarith [Rb_eodksuw_nonneg ownerInfo (agFict ag (labelsOf ag G)) {none} ε (pw'.append q')]
      have key : (atomSets ag T' G).sup' ⟨∅, empty_mem_atomSets ag T' G⟩
          (fun M => Rb_eodksuw ownerInfo (agFict ag M) {none} ε T' (pw'.append q')) ≤
          (atomSets ag T G).sup' ⟨∅, empty_mem_atomSets ag T G⟩
            (fun M => Rb_eodksuw ownerInfo (agFict ag M) {none} ε T (pw.append q)) -
            Rb_eodksuw ownerInfo ag G ε pw.subtree q := by
        refine Finset.sup'_le _ _ fun M' hM' => ?_
        by_cases hA : ∀ b ∈ pw.decLabelsAlong, b ∈ M'
        · have hM := (hlift M' hM').1 hA
          have hL : ∀ z ∈ u.decLabels, z ∈ M' ∪ u.decLabels.toFinset := fun z hz =>
            Finset.mem_union_right _ (List.mem_toFinset.2 hz)
          have hA2 : ∀ b ∈ pw.decLabelsAlong, b ∈ M' ∪ u.decLabels.toFinset := fun b hb =>
            Finset.mem_union_left _ (hA b hb)
          have e := (caseA _ hL hA2).2 q q'
          rw [hoccU M', hoccS _ hL q] at e
          have := Finset.le_sup' (fun M => Rb_eodksuw ownerInfo (agFict ag M) {none} ε T (pw.append q)) hM
          linarith
        · have hA' := hnone M' hM' hA
          have hz : Rb_eodksuw ownerInfo (agFict ag M') {none} ε T' (pw'.append q') = 0 :=
            Rb_eodksuw_eq_zero_of_pathSum _ _ ε _ fun τ r => pathSum_hole_zero _ _ _ pw' q' (by
              rw [hAlong']; exact fun b hb h => hA' b hb ((agFict_mem_iff ag M' b).1 h))
              (by rw [hs2, hu']; intro z hz; cases hz)
          simp only [hz]
          linarith
      linarith


/-- **PLW.t: the chain, (GSM), (IGC⁻), (ASM), (IND), (NSR) version (b), (CALb), (SEQ) and
continuity at every position of positive probability, zero probabilities allowed** -/
theorem eodksuw_t_chain_GSM_IGCminus_ASM_IND_NSRdom_CALb_SEQ_PContReach :
    (eodksuw_t ℚ).Chain ∧ (eodksuw_t ℚ).GSM ∧ (eodksuw_t ℚ).IGCminus ∧ (eodksuw_t ℚ).ASM ∧ (eodksuw_t ℚ).IND ∧ (eodksuw_t ℚ).NSRdom ∧ (eodksuw_t ℚ).CALb ∧
      (eodksuw_t ℚ).SEQ ∧ (eodksuw_t ℚ).PContReach :=
  ⟨eodksuw_t_chain, eodksuw_t_GSM, eodksuw_t_IGCminus, eodksuw_t_ASM, eodksuw_t_IND, eodksuw_t_NSRdom, eodksuw_t_CALb, eodksuw_t_SEQ,
    eodksuw_t_PContReach⟩

/-- the same with (PCont⁺) in the form of eodpsuw.t's theorem -/
theorem eodksuw_t_chain_GSM_IGCminus_ASM_IND_NSRdom_CALb_SEQ_PContPos :
    (eodksuw_t ℚ).Chain ∧ (eodksuw_t ℚ).GSM ∧ (eodksuw_t ℚ).IGCminus ∧ (eodksuw_t ℚ).ASM ∧ (eodksuw_t ℚ).IND ∧ (eodksuw_t ℚ).NSRdom ∧ (eodksuw_t ℚ).CALb ∧
      (eodksuw_t ℚ).SEQ ∧ (eodksuw_t ℚ).PContPos :=
  ⟨eodksuw_t_chain, eodksuw_t_GSM, eodksuw_t_IGCminus, eodksuw_t_ASM, eodksuw_t_IND, eodksuw_t_NSRdom, eodksuw_t_CALb, eodksuw_t_SEQ,
    eodksuw_t_PContPos⟩

end Responsibility
