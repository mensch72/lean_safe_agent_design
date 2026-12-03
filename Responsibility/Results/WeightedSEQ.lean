import Responsibility.Results.WeightedIND

/-!
# (SEQ) for the chance-weighted class (eodpsuw, eodpsuw.t)

The variant 6 proof (`Graft.Rb_odrsuw_seq` in `Results/CalbSeq.lean`) carries over to the weighted
terms.

* Outside the hole the cells correspond along the back map of the graft (injective at the
  positions outside the holes, preserving path probabilities and, for the empty group,
  reachability), and the likelihoods of the new tree are those of the old tree with the hole's
  labels played by `σ₀` (`Graft.likeAt_graft`), which does not raise any likelihood
  (`Graft.likeAt_hatP_le`).  Cell likelihoods are nonnegative combinations of likelihoods, so
  the optima of the weighted cell likelihoods agree (`Graft.optCorrE_play`).
* Inside the hole the cell of a position under an own past reaching the hole is the cell of the
  subtree taken alone (moved by `pw.append`); the weights all carry the factor `pw.prob > 0`.
  Every own past of the subtree can be changed on the labels along `pw` (which do not occur in
  the subtree, by well-formedness) so that it reaches the hole (`Path.exists_follow`, `pw` is
  clean), without changing its cells in the subtree.

* `eodpsuw_SEQ`: eodpsuw satisfies (SEQ).
* `eodpsuw_t_SEQ`: eodpsuw.t satisfies (SEQ) (the proof of `odrsuw_t_SEQ` with the weighted lemmas).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type}

/-! ### Preliminaries -/

theorem Path.prob_append : ∀ {t : GTree S O K} (p : Path t) (q : Path p.subtree),
    (p.append q).prob = p.prob * q.prob
  | _, .here, q => (one_mul _).symm
  | .decision _ _, .cons (.dec _) p, q => Path.prob_append p q
  | .ambiguity _ _, .cons (.amb _) p, q => Path.prob_append p q
  | .chance _ pr _, .cons (.chn i) p, q => by
      exact (congrArg (pr i * ·) (Path.prob_append p q)).trans (mul_assoc _ _ _).symm

theorem Path.reachP_append (π : Profile S) : ∀ {t : GTree S O K} (p : Path t) (q : Path p.subtree)
    (r : Res t), Path.reachP π r (p.append q) = (Path.reachP π r p && Path.reachP π (r.restrict p) q)
  | _, .here, _, _ => by simp [Path.reachP, Path.append, Res.restrict]
  | .decision y _, .cons (.dec a) p, q, r =>
      (congrArg (fun b => decide (π y = a) && b) (Path.reachP_append π p q (r a))).trans
        (Bool.and_assoc _ _ _).symm
  | .ambiguity _ _, .cons (.amb i) p, q, (j, r) =>
      (congrArg (fun b => decide (j = i) && b) (Path.reachP_append π p q (r i))).trans
        (Bool.and_assoc _ _ _).symm
  | .chance _ pr _, .cons (.chn i) p, q, r =>
      (congrArg (fun b => decide (0 < pr i) && b) (Path.reachP_append π p q (r i))).trans
        (Bool.and_assoc _ _ _).symm

theorem Path.append_inj : ∀ {t : GTree S O K} (p : Path t) {q₁ q₂ : Path p.subtree},
    p.append q₁ = p.append q₂ → q₁ = q₂
  | _, .here, _, _, h => h
  | _, .cons _ p, _, _, h => Path.append_inj p (eq_of_heq (Path.cons.inj h).2)

/-- in a well-formed tree, the labels along a path do not occur in the subtree at its end -/
theorem Path.decLabelsAlong_ne : ∀ {t : GTree S O K}, t.WF → ∀ (p : Path t) {b z : S.Y},
    b ∈ p.decLabelsAlong → z ∈ p.subtree.decLabels → b ≠ z
  | _, _, .here, _, _, h, _ => by cases h
  | .decision y child, hwf, .cons (.dec a) p, b, z, hb, hz => by
      rcases List.mem_cons.1 hb with e | hb
      · subst e
        intro e'
        subst e'
        have h1 := GTree.decLabels_subtree p hz
        exact (occ_iff_countLabel_ne_zero b (child a)).1 (GTree.exists_path_of_mem_decLabels h1)
          (hwf.countLabel_child a)
      · exact Path.decLabelsAlong_ne (hwf.decision a) p hb hz
  | .ambiguity _ _, hwf, .cons (.amb i) p, _, _, hb, hz =>
      Path.decLabelsAlong_ne (hwf.ambiguity i) p hb hz
  | .chance _ _ _, hwf, .cons (.chn i) p, _, _, hb, hz =>
      Path.decLabelsAlong_ne (hwf.chance.2.2 i) p hb hz

section follow
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I)

/-- a clean path of a well-formed tree is reached by every own profile following it -/
theorem Path.exists_follow (τ : Profile S) : ∀ {t : GTree S O K}, t.WF → ∀ (p : Path t) (r : Res t),
    Path.clean ag G p = true → ∃ ρ : Profile S, ∀ π : Profile S,
      (∀ b ∈ p.decLabelsAlong, π b = ρ b) → Path.reachP (combine ag G π τ) r p = true
  | _, _, .here, _, _ => ⟨τ, fun _ _ => rfl⟩
  | .decision y child, hwf, .cons (.dec a) p, r, hc => by
      simp only [Path.clean, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨ρ, hρ⟩ := Path.exists_follow τ (hwf.decision a) p (r a) hc.2
      refine ⟨Function.update ρ y a, fun π hπ => ?_⟩
      have hy : π y = a := by
        rw [hπ y List.mem_cons_self, Function.update_self]
      have hny : ∀ b ∈ p.decLabelsAlong, b ≠ y := fun b hb e => by
        subst e
        exact (occ_iff_countLabel_ne_zero b (child a)).1
          (GTree.exists_path_of_mem_decLabels (Path.decLabelsAlong_sub p hb)) (hwf.countLabel_child a)
      show (decide (combine ag G π τ y = a) && Path.reachP (combine ag G π τ) (r a) p) = true
      rw [hρ π fun b hb => by
        rw [hπ b (List.mem_cons_of_mem _ hb), Function.update_of_ne (hny b hb)]]
      simp [combine, hc.1, hy]
  | .ambiguity _ _, _, .cons (.amb _) _, _, hc => by simp [Path.clean] at hc
  | .chance _ pr _, hwf, .cons (.chn i) p, r, hc => by
      simp only [Path.clean, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨ρ, hρ⟩ := Path.exists_follow τ (hwf.chance.2.2 i) p (r i) hc.2
      exact ⟨ρ, fun π hπ => by
        show (decide (0 < pr i) && Path.reachP (combine ag G π τ) (r i) p) = true
        rw [hρ π hπ]
        simp [hc.1]⟩

end follow

section cellgen
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε]

theorem cellLike_congr_cell {T : GTree S O K} {τ π₁ π₂ : Profile S} {r : Res T} {p : Path T}
    (h : cellE ownerInfo ag G T τ π₁ r p = cellE ownerInfo ag G T τ π₂ r p) (σ : Profile S) :
    cellLike ownerInfo ag G ε T τ π₁ r p σ = cellLike ownerInfo ag G ε T τ π₂ r p σ := by
  unfold cellLike cellMass
  rw [h]

/-- the weighted cell likelihood is monotone in the likelihoods of the members -/
theorem cellLike_mono {T : GTree S O K} (τ π : Profile S) (r : Res T) (p : Path T) (σ σ' : Profile S)
    (h : ∀ q ∈ cellE ownerInfo ag G T τ π r p, likeAt ag G ε σ τ T r q ≤ likeAt ag G ε σ' τ T r q) :
    cellLike ownerInfo ag G ε T τ π r p σ ≤ cellLike ownerInfo ag G ε T τ π r p σ' := by
  unfold cellLike cellMass
  have hpos : ∀ q ∈ cellE ownerInfo ag G T τ π r p, 0 ≤ q.prob := fun q hq =>
    (Path.prob_pos_of_reachP _ r q ((mem_cellE ownerInfo ag G).1 hq).2).le
  refine div_le_div_of_nonneg_right ?_ ?_
  · exact List.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (h q hq) (hpos q hq)
  · exact List.sum_nonneg fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      exact hpos q hq

end cellgen

/-! ### Outside the hole -/

namespace Graft

variable {u u' : GTree S O K}

theorem back_prob_out : ∀ {T T' : GTree S O K} (g : Graft u u' T T') (x : Path T'),
    g.out x = true → (g.back x).prob = x.prob
  | _, _, .here, _, h => by simp [out] at h
  | _, _, .outcome _, .here, _ => rfl
  | _, _, .decision _ _, .here, _ => rfl
  | _, _, .decision _ hc, .cons (.dec a) q, h => back_prob_out (hc a) q h
  | _, _, .ambiguity _ _, .here, _ => rfl
  | _, _, .ambiguity _ hc, .cons (.amb i) q, h => back_prob_out (hc i) q h
  | _, _, .chance _ _ _, .here, _ => rfl
  | _, _, .chance _ p hc, .cons (.chn i) q, h => congrArg (p i * ·) (back_prob_out (hc i) q h)

theorem back_inj_out : ∀ {T T' : GTree S O K} (g : Graft u u' T T') (x₁ x₂ : Path T'),
    g.out x₁ = true → g.out x₂ = true → g.back x₁ = g.back x₂ → x₁ = x₂
  | _, _, .here, _, _, h, _, _ => by simp [out] at h
  | _, _, .outcome _, .here, .here, _, _, _ => rfl
  | _, _, .decision _ _, .here, .here, _, _, _ => rfl
  | _, _, .decision _ _, .here, .cons (.dec _) _, _, _, e => by simp [back] at e
  | _, _, .decision _ _, .cons (.dec _) _, .here, _, _, e => by simp [back] at e
  | _, _, .decision _ hc, .cons (.dec a) q₁, .cons (.dec b) q₂, h1, h2, e => by
      simp only [back] at e
      obtain ⟨e1, e2⟩ := Path.cons.inj e
      have hab : a = b := Step.dec.inj e1
      subst hab
      exact congrArg _ (back_inj_out (hc a) q₁ q₂ h1 h2 (eq_of_heq e2))
  | _, _, .ambiguity _ _, .here, .here, _, _, _ => rfl
  | _, _, .ambiguity _ _, .here, .cons (.amb _) _, _, _, e => by simp [back] at e
  | _, _, .ambiguity _ _, .cons (.amb _) _, .here, _, _, e => by simp [back] at e
  | _, _, .ambiguity _ hc, .cons (.amb i) q₁, .cons (.amb j) q₂, h1, h2, e => by
      simp only [back] at e
      obtain ⟨e1, e2⟩ := Path.cons.inj e
      have hij : i = j := Step.amb.inj e1
      subst hij
      exact congrArg _ (back_inj_out (hc i) q₁ q₂ h1 h2 (eq_of_heq e2))
  | _, _, .chance _ _ _, .here, .here, _, _, _ => rfl
  | _, _, .chance _ _ _, .here, .cons (.chn _) _, _, _, e => by simp [back] at e
  | _, _, .chance _ _ _, .cons (.chn _) _, .here, _, _, e => by simp [back] at e
  | _, _, .chance _ _ hc, .cons (.chn i) q₁, .cons (.chn j) q₂, h1, h2, e => by
      simp only [back] at e
      obtain ⟨e1, e2⟩ := Path.cons.inj e
      have hij : i = j := Step.chn.inj e1
      subst hij
      exact congrArg _ (back_inj_out (hc i) q₁ q₂ h1 h2 (eq_of_heq e2))

theorem reachP_back (π : Profile S) {T T' : GTree S O K} (g : Graft u u' T T') (x : Path T')
    (r : Res T) (r' : Res T') (hx : g.out x = true) (hrel : g.RelRes r r') :
    Path.reachP π r (g.back x) = Path.reachP π r' x := by
  rw [← Path.reachable_empty (I := Unit) (fun _ => ()) π,
    ← Path.reachable_empty (I := Unit) (fun _ => ()) π]
  exact reach_back (fun _ => ()) ∅ π g x r r' hx hrel

section cells
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε]

omit [DecidableEq I] in
theorem cls_back (hu' : u'.decLabels = []) {T T' : GTree S O K} (g : Graft u u' T T') (x : Path T')
    {z : S.Y} (hx : x.subtree.label? = some z) (hz : z ∉ u.decLabels) :
    (ownerInfo : InfoModel I S O K).cls T ag G (g.back x) =
      ((ownerInfo : InfoModel I S O K).cls T' ag G x).map g.back := by
  have hx' : (g.back x).subtree.label? = some z := by
    rw [label_back g x (out_of_label hu' g x hx), hx]
  simp only [ownerInfo, hx, hx', List.map_cons, positionsWithLabel_back hz hu' g]

theorem cellE_back_perm (hu' : u'.decLabels = []) {T T' : GTree S O K} (g : Graft u u' T T')
    (x : Path T') {z : S.Y} (hx : x.subtree.label? = some z) (hz : z ∉ u.decLabels)
    (τ π : Profile S) (r : Res T) (r' : Res T') (hrel : g.RelRes r r') :
    ((cellE ownerInfo ag G T' τ π r' x).map g.back).Perm (cellE ownerInfo ag G T τ π r (g.back x)) := by
  have hmem : ∀ x' ∈ cellE ownerInfo ag G T' τ π r' x, g.out x' = true := fun x' hx' =>
    out_of_label hu' g x' (ownerInfo_cls_label' ag G ((mem_cellE ownerInfo ag G).1 hx').1 hx)
  refine (List.perm_ext_iff_of_nodup (List.Nodup.map_on (fun a ha b hb e =>
    back_inj_out g a b (hmem a ha) (hmem b hb) e) (cellE_nodup _ ag G τ π r' x))
    (cellE_nodup _ ag G τ π r _)).2 fun y => ?_
  rw [List.mem_map, mem_cellE, cls_back ag G hu' g x hx hz, List.mem_map]
  constructor
  · rintro ⟨x', hx', rfl⟩
    obtain ⟨h1, h2⟩ := (mem_cellE ownerInfo ag G).1 hx'
    exact ⟨⟨x', h1, rfl⟩, by rw [reachP_back _ g x' r r' (hmem x' hx') hrel]; exact h2⟩
  · rintro ⟨⟨x', h1, rfl⟩, h2⟩
    have ho := out_of_label hu' g x' (ownerInfo_cls_label' ag G h1 hx)
    exact ⟨x', (mem_cellE ownerInfo ag G).2 ⟨h1, by rw [← reachP_back _ g x' r r' ho hrel]; exact h2⟩,
      rfl⟩

theorem cellLike_back_of (hu' : u'.decLabels = []) {T T' : GTree S O K} (g : Graft u u' T T')
    (x : Path T') {z : S.Y} (hx : x.subtree.label? = some z) (hz : z ∉ u.decLabels)
    (τ π : Profile S) (r : Res T) (r' : Res T') (hrel : g.RelRes r r') (σ σ' : Profile S)
    (hL : ∀ x' : Path T', x'.subtree.label? = some z →
      likeAt ag G ε σ τ T' r' x' = likeAt ag G ε σ' τ T r (g.back x')) :
    cellLike ownerInfo ag G ε T' τ π r' x σ = cellLike ownerInfo ag G ε T τ π r (g.back x) σ' := by
  have hp := cellE_back_perm ag G hu' g x hx hz τ π r r' hrel
  have hmem : ∀ x' ∈ cellE ownerInfo ag G T' τ π r' x, g.out x' = true := fun x' hx' =>
    out_of_label hu' g x' (ownerInfo_cls_label' ag G ((mem_cellE ownerInfo ag G).1 hx').1 hx)
  unfold cellLike cellMass
  have e1 : ((cellE ownerInfo ag G T' τ π r' x).map fun x' =>
      x'.prob * likeAt ag G ε σ τ T' r' x') =
      ((cellE ownerInfo ag G T' τ π r' x).map g.back).map fun y =>
        y.prob * likeAt ag G ε σ' τ T r y := by
    rw [List.map_map]
    exact List.map_congr_left fun x' hx' => by
      show _ = (g.back x').prob * _
      rw [back_prob_out g x' (hmem x' hx'),
        hL x' (ownerInfo_cls_label' ag G ((mem_cellE ownerInfo ag G).1 hx').1 hx)]
  have e2 : (cellE ownerInfo ag G T' τ π r' x).map Path.prob =
      ((cellE ownerInfo ag G T' τ π r' x).map g.back).map Path.prob := by
    rw [List.map_map]
    exact List.map_congr_left fun x' hx' => (back_prob_out g x' (hmem x' hx')).symm
  rw [e1, e2, (hp.map _).sum_eq, (hp.map _).sum_eq]

/-- the optima of the weighted cell likelihoods agree outside the holes, if the new tree's
likelihoods are the old tree's under a transformed profile that never raises them -/
theorem pmin_cellLike_back (hu' : u'.decLabels = []) {T T' : GTree S O K} (g : Graft u u' T T')
    (x : Path T') {z : S.Y} (hx : x.subtree.label? = some z) (hz : z ∉ u.decLabels)
    (τ π : Profile S) (r : Res T) (r' : Res T') (hrel : g.RelRes r r')
    (Φ F : Profile S → Profile S) (hF : ∀ σ, Φ (F σ) = F (Φ σ))
    (hL : ∀ (σ : Profile S) (x' : Path T'), x'.subtree.label? = some z →
      likeAt ag G ε σ τ T' r' x' = likeAt ag G ε (Φ σ) τ T r (g.back x'))
    (hle : ∀ (σ : Profile S) (x' : Path T'), x'.subtree.label? = some z →
      likeAt ag G ε (Φ σ) τ T r (g.back x') ≤ likeAt ag G ε σ τ T r (g.back x')) :
    (pmin fun σ => cellLike ownerInfo ag G ε T' τ π r' x (F σ)) =
      pmin fun σ => cellLike ownerInfo ag G ε T τ π r (g.back x) (F σ) := by
  have hp := cellE_back_perm ag G hu' g x hx hz τ π r r' hrel
  have hmem : ∀ x' ∈ cellE ownerInfo ag G T' τ π r' x, g.out x' = true := fun x' hx' =>
    out_of_label hu' g x' (ownerInfo_cls_label' ag G ((mem_cellE ownerInfo ag G).1 hx').1 hx)
  apply le_antisymm
  · obtain ⟨σm, hm⟩ := exists_pmin_eq fun σ => cellLike ownerInfo ag G ε T τ π r (g.back x) (F σ)
    rw [hm]
    refine (pmin_le _ σm).trans ?_
    rw [cellLike_back_of ag G ε hu' g x hx hz τ π r r' hrel (F σm) (Φ (F σm)) (hL (F σm))]
    refine cellLike_mono ag G ε τ π r _ _ _ fun q hq => ?_
    obtain ⟨x', hx', rfl⟩ := List.mem_map.1 (hp.symm.subset hq)
    exact hle (F σm) x' (ownerInfo_cls_label' ag G ((mem_cellE ownerInfo ag G).1 hx').1 hx)
  · refine le_pmin fun σ => ?_
    rw [cellLike_back_of ag G ε hu' g x hx hz τ π r r' hrel (F σ) (Φ (F σ)) (hL (F σ)), hF]
    exact pmin_le (fun σ => cellLike ownerInfo ag G ε T τ π r (g.back x) (F σ)) _

/-- the optima of the weighted cell likelihoods agree at corresponding decision positions -/
def OptCorrE {T T' : GTree S O K} (g : Graft u u' T T') : Prop :=
  ∀ (x : Path T') (z : S.Y), x.subtree.label? = some z → ag z ∈ G →
    ∀ (τ : Profile S) (r : Res T) (r' : Res T'), g.RelRes r r' → ∀ (π : Profile S) (a : S.Act z),
      ((pmin fun σ => cellLike ownerInfo ag G ε T' τ π r' x (Function.update σ z a)) =
          pmin fun σ => cellLike ownerInfo ag G ε T τ π r (g.back x) (Function.update σ z a)) ∧
        ((pmin fun σ => cellLike ownerInfo ag G ε T' τ π r' x σ) =
          pmin fun σ => cellLike ownerInfo ag G ε T τ π r (g.back x) σ)

theorem riskZ_eodpsuw_Dec_back (hu' : u'.decLabels = []) {T T' : GTree S O K} (g : Graft u u' T T')
    (x : Path T') {z : S.Y} (hx : x.subtree.label? = some z) (hz : z ∉ u.decLabels)
    (τ : Profile S) (r : Res T) (r' : Res T') (hrel : g.RelRes r r') (y : S.Y) (a : S.Act y)
    (H : ∀ π : Profile S,
      ((pmin fun σ => cellLike ownerInfo ag G ε T' τ π r' x (Function.update σ y a)) =
          pmin fun σ => cellLike ownerInfo ag G ε T τ π r (g.back x) (Function.update σ y a)) ∧
        ((pmin fun σ => cellLike ownerInfo ag G ε T' τ π r' x σ) =
          pmin fun σ => cellLike ownerInfo ag G ε T τ π r (g.back x) σ)) :
    riskZ_eodpsuw_Dec ownerInfo ag G ε T τ r (g.back x) y a = riskZ_eodpsuw_Dec ownerInfo ag G ε T' τ r' x y a := by
  unfold riskZ_eodpsuw_Dec
  have hp : pastsE ownerInfo ag G T τ r (g.back x) = pastsE ownerInfo ag G T' τ r' x := by
    unfold pastsE
    refine List.filter_congr fun π _ => ?_
    rw [← (cellE_back_perm ag G hu' g x hx hz τ π r r' hrel).isEmpty_eq, List.isEmpty_map]
  rw [hp]
  exact lmax_congr _ fun π _ => by rw [(H π).1, (H π).2]

variable {ag G ε}

theorem riskZ_eodpsuw_back {T T' : GTree S O K} (g : Graft u u' T T') (hu' : u'.decLabels = [])
    (hctx : ∀ z ∈ T'.decLabels, z ∉ u.decLabels) (H : g.OptCorrE ag G ε) (τ : Profile S)
    (r : Res T) (r' : Res T') (hrel : g.RelRes r r') (x : Path T')
    (s : Step (g.back x).subtree) (s' : Step x.subtree) (hx : g.out x = true)
    (hs : s.actAt = s'.actAt) (hg : (g.back x).subtree.isGdec ag G = true) :
    riskZ_eodpsuw ownerInfo ag G ε T τ r (g.back x) s = riskZ_eodpsuw ownerInfo ag G ε T' τ r' x s' := by
  obtain ⟨z, child, he, hzG⟩ := (GTree.isGdec_eq_true_iff ag G _).1 hg
  have hlab : x.subtree.label? = some z := by rw [← label_back g x hx, he]; rfl
  cases h' : s'.actAt with
  | none =>
    rw [riskZ_eodpsuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ (hs.trans h'),
      riskZ_eodpsuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ h']
  | some ya =>
    obtain ⟨y, a⟩ := ya
    have hy : y = z := by
      have := Step.label_of_actAt s' h'
      rw [hlab] at this
      exact (Option.some.inj this).symm
    subst hy
    rw [riskZ_eodpsuw_eq_dec _ _ _ _ _ _ _ _ (hs.trans h'), riskZ_eodpsuw_eq_dec _ _ _ _ _ _ _ _ h']
    exact riskZ_eodpsuw_Dec_back ag G ε hu' g x hlab (hctx y (GTree.mem_decLabels_of_label x hlab))
      τ r r' hrel y a fun π => H x y hlab hzG τ r r' hrel π a

/-- **Invariance of eodpsuw along a graft**: if the optima of the weighted cell likelihoods
agree at corresponding decision positions of the group, backward responsibility at positions
not entering a hole is kept -/
theorem Rb_eodpsuw_back {T T' : GTree S O K} (g : Graft u u' T T') (hu' : u'.decLabels = [])
    (hctx : ∀ z ∈ T'.decLabels, z ∉ u.decLabels) (H : g.OptCorrE ag G ε) (q : Path T')
    (hq : g.outP q = true) :
    Rb_eodpsuw ownerInfo ag G ε T (g.back q) = Rb_eodpsuw ownerInfo ag G ε T' q := by
  unfold Rb_eodpsuw
  refine pmax_congr fun τ => le_antisymm ?_ ?_
  · refine rmax_le fun r => ?_
    obtain ⟨r', hrel⟩ := g.relRes_fwd r
    rw [pathSum_back ag G g _ _ q hq fun x s s' hx hs hg =>
      riskZ_eodpsuw_back g hu' hctx H τ r r' hrel x s s' hx hs hg]
    exact le_rmax (fun r' => pathSum ag G T' (riskZ_eodpsuw ownerInfo ag G ε T' τ r') q) r'
  · refine rmax_le fun r' => ?_
    obtain ⟨r, hrel⟩ := g.relRes_bwd r'
    rw [← pathSum_back ag G g _ _ q hq fun x s s' hx hs hg =>
      riskZ_eodpsuw_back g hu' hctx H τ r r' hrel x s s' hx hs hg]
    exact le_rmax (fun r => pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T τ r) (g.back q)) r

end cells

section opt
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] {u : GTree S O K} (σ₀ : Profile S)

/-- at the positions outside the holes, the new tree's likelihoods are the old tree's with the
holes played by `σ₀` -/
theorem likeAt_graft (hamb : u.ambFree = true) (hG : ∀ z ∈ u.decLabels, ag z ∈ G)
    (σ τ : Profile S) : ∀ {T T' : GTree S O K} (g : Graft u (u.play σ₀) T T'),
    (∀ z ∈ T'.decLabels, z ∉ u.decLabels) → ∀ (x : Path T') (r : Res T) (r' : Res T'),
    g.out x = true → g.RelRes r r' →
      likeAt ag G ε σ τ T' r' x = likeAt ag G ε (hatP σ₀ u.decLabels σ) τ T r (g.back x)
  | _, _, .here, _, _, _, _, h, _ => by simp [out] at h
  | _, _, .outcome _, _, .here, _, _, _, _ => rfl
  | _, _, .decision y hc, hctx, .here, r, r', _, hrel =>
      like_graft ag G ε σ₀ hamb hG σ τ (.decision y hc) hctx r r' hrel
  | _, _, .decision _ hc, hctx, .cons (.dec a) q, r, r', h, hrel =>
      likeAt_graft hamb hG σ τ (hc a)
        (fun z hz => hctx z (GTree.mem_decLabels_decision.2 (Or.inr ⟨_, hz⟩))) q (r a) (r' a) h
        (hrel a)
  | _, _, .ambiguity ι hc, hctx, .here, r, r', _, hrel =>
      like_graft ag G ε σ₀ hamb hG σ τ (.ambiguity ι hc) hctx r r' hrel
  | _, _, .ambiguity _ hc, hctx, .cons (.amb i) q, (j, r), (j', r'), h, hrel =>
      likeAt_graft hamb hG σ τ (hc i)
        (fun z hz => hctx z (GTree.mem_decLabels_ambiguity.2 ⟨i, hz⟩)) q (r i) (r' i) h (hrel.2 i)
  | _, _, .chance ι p hc, hctx, .here, r, r', _, hrel =>
      like_graft ag G ε σ₀ hamb hG σ τ (.chance ι p hc) hctx r r' hrel
  | _, _, .chance _ _ hc, hctx, .cons (.chn i) q, r, r', h, hrel =>
      likeAt_graft hamb hG σ τ (hc i)
        (fun z hz => hctx z (GTree.mem_decLabels_chance.2 ⟨i, hz⟩)) q (r i) (r' i) h (hrel i)

/-- playing the holes optimally does not raise the likelihood at a position outside them -/
theorem likeAt_hatP_le (hG : ∀ z ∈ u.decLabels, ag z ∈ G)
    (hopt : ∀ (σ : Profile S) (r : Res u), wlike ε σ₀ u r ≤ wlike ε σ u r) (σ τ : Profile S) :
    ∀ {T T' : GTree S O K} (g : Graft u (u.play σ₀) T T'), T.WF →
    (∀ z ∈ T'.decLabels, z ∉ u.decLabels) → ∀ (x : Path T') (r : Res T), g.out x = true →
      likeAt ag G ε (hatP σ₀ u.decLabels σ) τ T r (g.back x) ≤ likeAt ag G ε σ τ T r (g.back x)
  | _, _, .here, _, _, _, _, h => by simp [out] at h
  | _, _, .outcome _, _, _, .here, _, _ => le_rfl
  | _, _, .decision y hc, hwf, hctx, .here, r, _ =>
      like_hatP_le ag G ε σ₀ hG hopt σ τ (.decision y hc) hwf hctx r
  | _, _, .decision _ hc, hwf, hctx, .cons (.dec a) q, r, h =>
      likeAt_hatP_le hG hopt σ τ (hc a) (hwf.decision a)
        (fun z hz => hctx z (GTree.mem_decLabels_decision.2 (Or.inr ⟨_, hz⟩))) q (r a) h
  | _, _, .ambiguity ι hc, hwf, hctx, .here, r, _ =>
      like_hatP_le ag G ε σ₀ hG hopt σ τ (.ambiguity ι hc) hwf hctx r
  | _, _, .ambiguity _ hc, hwf, hctx, .cons (.amb i) q, (_, r), h =>
      likeAt_hatP_le hG hopt σ τ (hc i) (hwf.ambiguity i)
        (fun z hz => hctx z (GTree.mem_decLabels_ambiguity.2 ⟨i, hz⟩)) q (r i) h
  | _, _, .chance ι p hc, hwf, hctx, .here, r, _ =>
      like_hatP_le ag G ε σ₀ hG hopt σ τ (.chance ι p hc) hwf hctx r
  | _, _, .chance _ _ hc, hwf, hctx, .cons (.chn i) q, r, h =>
      likeAt_hatP_le hG hopt σ τ (hc i) (hwf.chance.2.2 i)
        (fun z hz => hctx z (GTree.mem_decLabels_chance.2 ⟨i, hz⟩)) q (r i) h

/-- hence the optima of the weighted cell likelihoods correspond -/
theorem optCorrE_play (hamb : u.ambFree = true) (hG : ∀ z ∈ u.decLabels, ag z ∈ G)
    (hopt : ∀ (σ : Profile S) (r : Res u), wlike ε σ₀ u r ≤ wlike ε σ u r)
    {T T' : GTree S O K} (g : Graft u (u.play σ₀) T T') (hwf : T.WF)
    (hctx : ∀ z ∈ T'.decLabels, z ∉ u.decLabels) : g.OptCorrE ag G ε := by
  intro x z hx _ τ r r' hrel π a
  have hz := hctx z (GTree.mem_decLabels_of_label x hx)
  have hL : ∀ (σ : Profile S) (x' : Path T'), x'.subtree.label? = some z →
      likeAt ag G ε σ τ T' r' x' = likeAt ag G ε (hatP σ₀ u.decLabels σ) τ T r (g.back x') :=
    fun σ x' hx' => likeAt_graft ag G ε σ₀ hamb hG σ τ g hctx x' r r'
      (out_of_label (GTree.decLabels_play σ₀ u) g x' hx') hrel
  have hle : ∀ (σ : Profile S) (x' : Path T'), x'.subtree.label? = some z →
      likeAt ag G ε (hatP σ₀ u.decLabels σ) τ T r (g.back x') ≤ likeAt ag G ε σ τ T r (g.back x') :=
    fun σ x' hx' => likeAt_hatP_le ag G ε σ₀ hG hopt σ τ g hwf hctx x' r
      (out_of_label (GTree.decLabels_play σ₀ u) g x' hx')
  exact ⟨pmin_cellLike_back ag G ε (GTree.decLabels_play σ₀ u) g x hx hz τ π r r' hrel
      (hatP σ₀ u.decLabels) (fun σ => Function.update σ z a) (fun σ => hatP_update σ₀ _ σ hz a)
      hL hle,
    pmin_cellLike_back ag G ε (GTree.decLabels_play σ₀ u) g x hx hz τ π r r' hrel
      (hatP σ₀ u.decLabels) id (fun _ => rfl) hL hle⟩

end opt

end Graft

/-! ### Trees with one scenario -/

section allG
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε]

theorem reachP_allG {t : GTree S O K} (hG : ∀ z ∈ t.decLabels, ag z ∈ G) (hamb : t.ambFree = true)
    (π τ τ' : Profile S) : ∀ (x : Path t) (r r' : Res t),
    Path.reachP (combine ag G π τ) r x = Path.reachP (combine ag G π τ') r' x := by
  induction t with
  | outcome o =>
    intro x r r'
    cases x with
    | here => rfl
    | cons s _ => cases s
  | decision y child ih =>
    intro x r r'
    cases x with
    | here => rfl
    | cons s x =>
      cases s with
      | dec a =>
        have hy : ag y ∈ G := hG y (GTree.mem_decLabels_decision.2 (Or.inl rfl))
        have e1 : combine ag G π τ y = combine ag G π τ' y := by simp [combine, hy]
        show (decide (combine ag G π τ y = a) && Path.reachP (combine ag G π τ) (r a) x) =
          (decide (combine ag G π τ' y = a) && Path.reachP (combine ag G π τ') (r' a) x)
        rw [e1, ih a (fun z hz => hG z (GTree.mem_decLabels_decision.2 (Or.inr ⟨a, hz⟩)))
          (GTree.ambFree_decision hamb a) x (r a) (r' a)]
  | ambiguity ι child ih => simp [GTree.ambFree] at hamb
  | chance ι p child ih =>
    intro x r r'
    cases x with
    | here => rfl
    | cons s x =>
      cases s with
      | chn i =>
        show (decide (0 < p i) && Path.reachP (combine ag G π τ) (r i) x) =
          (decide (0 < p i) && Path.reachP (combine ag G π τ') (r' i) x)
        rw [ih i (fun z hz => hG z (GTree.mem_decLabels_chance.2 ⟨i, hz⟩))
          (GTree.ambFree_chance hamb i) x (r i) (r' i)]

theorem riskZ_eodpsuw_Dec_allG {t : GTree S O K} (hG : ∀ z ∈ t.decLabels, ag z ∈ G)
    (hamb : t.ambFree = true) (τ τ' : Profile S) (r r' : Res t) (x : Path t) (y : S.Y)
    (a : S.Act y) :
    riskZ_eodpsuw_Dec ownerInfo ag G ε t τ r x y a = riskZ_eodpsuw_Dec ownerInfo ag G ε t τ' r' x y a := by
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
  unfold riskZ_eodpsuw_Dec pastsE
  simp only [hc, hl]

theorem riskZ_eodpsuw_allG {t : GTree S O K} (hG : ∀ z ∈ t.decLabels, ag z ∈ G) (hamb : t.ambFree = true)
    (τ τ' : Profile S) (r r' : Res t) (x : Path t) (s : Step x.subtree) :
    riskZ_eodpsuw ownerInfo ag G ε t τ r x s = riskZ_eodpsuw ownerInfo ag G ε t τ' r' x s := by
  unfold riskZ_eodpsuw
  split
  · exact riskZ_eodpsuw_Dec_allG ag G ε hG hamb τ τ' r r' x _ _
  · rfl

theorem Rb_eodpsuw_allG {t : GTree S O K} (hG : ∀ z ∈ t.decLabels, ag z ∈ G) (hamb : t.ambFree = true)
    (τ : Profile S) (r : Res t) (x : Path t) :
    Rb_eodpsuw ownerInfo ag G ε t x = pathSum ag G t (riskZ_eodpsuw ownerInfo ag G ε t τ r) x := by
  unfold Rb_eodpsuw
  have e : ∀ τ' (r' : Res t), pathSum ag G t (riskZ_eodpsuw ownerInfo ag G ε t τ' r') x =
      pathSum ag G t (riskZ_eodpsuw ownerInfo ag G ε t τ r) x := fun τ' r' =>
    pathSum_congr ag G (fun q s _ => riskZ_eodpsuw_allG ag G ε hG hamb τ' τ r' r q s) x
  rw [pmax_congr fun τ' => rmax_congr fun r' => e τ' r', ForwardF.rmax_const,
    ForwardF.pmax_const]

end allG

/-! ### Inside the hole, and (SEQ) -/

namespace Graft

variable {u : GTree S O K}

section seqE
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε]

theorem cellE_hole_perm {T : GTree S O K} (pw : Path T)
    (hS2 : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ pw.subtree.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q)
    (τ π : Profile S) (r : Res T) (x : Path pw.subtree) {y : S.Y} (hx : x.subtree.label? = some y)
    (hpw : Path.reachP (combine ag G π τ) r pw = true) :
    ((cellE ownerInfo ag G pw.subtree τ π (r.restrict pw) x).map pw.append).Perm
      (cellE ownerInfo ag G T τ π r (pw.append x)) := by
  have hx' : (pw.append x).subtree.label? = some y := by rw [Path.subtree_append]; exact hx
  refine (List.perm_ext_iff_of_nodup ((cellE_nodup _ ag G τ π _ x).map
    fun a b e => Path.append_inj pw e) (cellE_nodup _ ag G τ π r _)).2 fun c => ?_
  rw [List.mem_map, mem_cellE]
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_cellE ownerInfo ag G).1 hb
    refine ⟨(ownerInfo_mem_cls ag G hx' _).2 ?_, ?_⟩
    · rw [Path.subtree_append]; exact (ownerInfo_mem_cls ag G hx b).1 h1
    · rw [Path.reachP_append, hpw, h2]; rfl
  · rintro ⟨h1, h2⟩
    have hc' := (ownerInfo_mem_cls ag G hx' c).1 h1
    obtain ⟨b, rfl⟩ := hS2 c y hc' (GTree.mem_decLabels_of_label x hx)
    refine ⟨b, (mem_cellE ownerInfo ag G).2 ⟨(ownerInfo_mem_cls ag G hx b).2 ?_, ?_⟩, rfl⟩
    · rw [← Path.subtree_append pw b]; exact hc'
    · rw [Path.reachP_append] at h2
      simp only [Bool.and_eq_true] at h2
      exact h2.2

theorem cellE_hole_nil {T : GTree S O K} (pw : Path T)
    (hS2 : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ pw.subtree.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q)
    (τ π : Profile S) (r : Res T) (x : Path pw.subtree) {y : S.Y} (hx : x.subtree.label? = some y)
    (hpw : Path.reachP (combine ag G π τ) r pw = false) :
    cellE ownerInfo ag G T τ π r (pw.append x) = [] := by
  have hx' : (pw.append x).subtree.label? = some y := by rw [Path.subtree_append]; exact hx
  refine List.eq_nil_iff_forall_not_mem.2 fun c hc => ?_
  obtain ⟨h1, h2⟩ := (mem_cellE ownerInfo ag G).1 hc
  have hc' := (ownerInfo_mem_cls ag G hx' c).1 h1
  obtain ⟨b, rfl⟩ := hS2 c y hc' (GTree.mem_decLabels_of_label x hx)
  rw [Path.reachP_append, hpw] at h2
  simp at h2

theorem cellLike_hole {T : GTree S O K} (pw : Path T)
    (hS2 : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ pw.subtree.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q)
    (τ π : Profile S) (r : Res T) (x : Path pw.subtree) {y : S.Y} (hx : x.subtree.label? = some y)
    (hpw : Path.reachP (combine ag G π τ) r pw = true) (σ : Profile S) :
    cellLike ownerInfo ag G ε T τ π r (pw.append x) σ =
      cellLike ownerInfo ag G ε pw.subtree τ π (r.restrict pw) x σ := by
  have hp := cellE_hole_perm ag G pw hS2 τ π r x hx hpw
  have hpos : 0 < pw.prob := Path.prob_pos_of_reachP _ r pw hpw
  unfold cellLike cellMass
  rw [← (hp.map _).sum_eq, ← (hp.map _).sum_eq, List.map_map, List.map_map]
  have e1 : ((cellE ownerInfo ag G pw.subtree τ π (r.restrict pw) x).map
      ((fun q => q.prob * likeAt ag G ε σ τ T r q) ∘ pw.append)) =
      (cellE ownerInfo ag G pw.subtree τ π (r.restrict pw) x).map fun b =>
        pw.prob * (b.prob * likeAt ag G ε σ τ pw.subtree (r.restrict pw) b) :=
    List.map_congr_left fun b _ => by
      simp only [Function.comp, Path.prob_append, likeAt_append, mul_assoc]
  have e2 : ((cellE ownerInfo ag G pw.subtree τ π (r.restrict pw) x).map (Path.prob ∘ pw.append)) =
      (cellE ownerInfo ag G pw.subtree τ π (r.restrict pw) x).map fun b => pw.prob * b.prob :=
    List.map_congr_left fun b _ => by simp only [Function.comp, Path.prob_append]
  rw [e1, e2, List.sum_map_mul_left, List.sum_map_mul_left, mul_div_mul_left _ _ hpos.ne']

/-- inside the hole the weighted per-scenario risk is that of the subtree taken alone -/
theorem riskZ_eodpsuw_Dec_hole {T : GTree S O K} (hwf : T.WF) (pw : Path T)
    (hclean : Path.clean ag G pw = true)
    (hS2 : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ pw.subtree.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q)
    (τ : Profile S) (r : Res T) (x : Path pw.subtree) {y : S.Y} (hx : x.subtree.label? = some y)
    (a : S.Act y) :
    riskZ_eodpsuw_Dec ownerInfo ag G ε T τ r (pw.append x) y a =
      riskZ_eodpsuw_Dec ownerInfo ag G ε pw.subtree τ (r.restrict pw) x y a := by
  have h0T := riskZ_eodpsuw_Dec_nonneg ownerInfo ag G ε τ r (pw.append x) y a
  have h0u := riskZ_eodpsuw_Dec_nonneg ownerInfo ag G ε τ (r.restrict pw) x y a
  obtain ⟨ρ, hρ⟩ := Path.exists_follow ag G τ hwf pw r hclean
  have hne : ∀ π, cellE ownerInfo ag G T τ π r (pw.append x) ≠ [] →
      Path.reachP (combine ag G π τ) r pw = true := fun π hπ => by
    by_contra hc
    exact hπ (cellE_hole_nil ag G pw hS2 τ π r x hx (Bool.eq_false_iff.2 hc))
  have hpastU : ∀ π, Path.reachP (combine ag G π τ) r pw = true →
      (cellE ownerInfo ag G T τ π r (pw.append x) ≠ [] ↔
        cellE ownerInfo ag G pw.subtree τ π (r.restrict pw) x ≠ []) := fun π hpw => by
    have hp := cellE_hole_perm ag G pw hS2 τ π r x hx hpw
    constructor
    · intro h e
      rw [e, List.map_nil] at hp
      exact h hp.symm.eq_nil
    · intro h e
      rw [e] at hp
      exact h (List.map_eq_nil_iff.1 hp.eq_nil)
  let md : Profile S → Profile S := fun π z => if z ∈ pw.decLabelsAlong then ρ z else π z
  have hmd : ∀ π, Path.reachP (combine ag G (md π) τ) r pw = true := fun π =>
    hρ (md π) fun b hb => by simp only [md, if_pos hb]
  have hmdc : ∀ π, cellE ownerInfo ag G pw.subtree τ (md π) (r.restrict pw) x =
      cellE ownerInfo ag G pw.subtree τ π (r.restrict pw) x := fun π => by
    unfold cellE
    refine List.filter_congr fun q _ => Path.reachP_congr_labels (fun z hz => ?_) _ q
    obtain ⟨q', hq'⟩ := hz
    have hz' : z ∉ pw.decLabelsAlong := fun hb =>
      Path.decLabelsAlong_ne hwf pw hb (GTree.mem_decLabels_of_label q' hq') rfl
    simp only [combine, md, if_neg hz']
  unfold riskZ_eodpsuw_Dec at h0T h0u ⊢
  apply le_antisymm
  · refine lmax_le' _ h0u fun π hπ => ?_
    have hc := (mem_pastsE ownerInfo ag G).1 hπ
    have hpw := hne π hc
    have hπ' : π ∈ pastsE ownerInfo ag G pw.subtree τ (r.restrict pw) x :=
      (mem_pastsE ownerInfo ag G).2 ((hpastU π hpw).1 hc)
    refine le_trans (le_of_eq ?_) (le_lmax _ hπ')
    rw [pmin_congr fun σ => cellLike_hole ag G ε pw hS2 τ π r x hx hpw _,
      pmin_congr fun σ => cellLike_hole ag G ε pw hS2 τ π r x hx hpw σ]
  · refine lmax_le' _ h0T fun π hπ => ?_
    have hc := (mem_pastsE ownerInfo ag G).1 hπ
    have hπ' : md π ∈ pastsE ownerInfo ag G T τ r (pw.append x) :=
      (mem_pastsE ownerInfo ag G).2 ((hpastU (md π) (hmd π)).2 (by rw [hmdc]; exact hc))
    refine le_trans (le_of_eq ?_) (le_lmax _ hπ')
    rw [pmin_congr fun σ => cellLike_hole ag G ε pw hS2 τ (md π) r x hx (hmd π) _,
      pmin_congr fun σ => cellLike_hole ag G ε pw hS2 τ (md π) r x hx (hmd π) σ,
      pmin_congr fun σ => cellLike_congr_cell ag G ε (hmdc π) _,
      pmin_congr fun σ => cellLike_congr_cell ag G ε (hmdc π) σ]

theorem riskZ_eodpsuw_hole {T : GTree S O K} (hwf : T.WF) (pw : Path T) (hclean : Path.clean ag G pw = true)
    (hS2 : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ pw.subtree.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q)
    (τ : Profile S) (r : Res T) (x : Σ q : Path pw.subtree, Step q.subtree) :
    riskZ_eodpsuw ownerInfo ag G ε T τ r (pw.extendPrefix x).1 (pw.extendPrefix x).2 =
      riskZ_eodpsuw ownerInfo ag G ε pw.subtree τ (r.restrict pw) x.1 x.2 := by
  cases h : x.2.actAt with
  | none =>
    rw [riskZ_eodpsuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ ((Path.actAt_extendPrefix pw x).trans h),
      riskZ_eodpsuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ h]
  | some ya =>
    obtain ⟨y, a⟩ := ya
    rw [riskZ_eodpsuw_eq_dec _ _ _ _ _ _ _ _ ((Path.actAt_extendPrefix pw x).trans h),
      riskZ_eodpsuw_eq_dec _ _ _ _ _ _ _ _ h, Path.extendPrefix_fst]
    exact riskZ_eodpsuw_Dec_hole ag G ε hwf pw hclean hS2 τ r x.1 (Step.label_of_actAt x.2 h) a

/-- the path sum to a position in the hole splits into the path sum to the hole and that of
the subtree taken alone -/
theorem pathSumE_hole {T : GTree S O K} (hwf : T.WF) (pw : Path T) (hclean : Path.clean ag G pw = true)
    (hS2 : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ pw.subtree.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q)
    (τ : Profile S) (r : Res T) (q : Path pw.subtree) :
    pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T τ r) (pw.append q) =
      pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T τ r) pw +
        pathSum ag G pw.subtree (riskZ_eodpsuw ownerInfo ag G ε pw.subtree τ (r.restrict pw)) q := by
  rw [pathSum_append]
  congr 1
  unfold pathSum
  congr 1
  refine List.map_congr_left fun x _ => ?_
  have hc : (pw.extendPrefix x).1.subtree.isGdec ag G = x.1.subtree.isGdec ag G := by
    rw [Path.subtree_extendPrefix']
  by_cases h1 : x.1.subtree.isGdec ag G = true
  · rw [ite_eq_left (hc.trans h1), ite_eq_left h1]
    exact riskZ_eodpsuw_hole ag G ε hwf pw hclean hS2 τ r x
  · rw [ite_eq_right (by rw [hc]; exact h1), ite_eq_right h1]

/-- **(SEQ) for eodpsuw.**  `T'` is `T` with the subtree `u` at `pw` (without ambiguity,
with decision nodes of the group only, its labels occurring nowhere else) replaced by the
lottery of an optimal strategy `σ₀`; the path to `pw` is clean.  (i) Outside the hole the
values are kept; (ii) inside, the value is the value at an outcome of the lottery plus the
value in `u` taken alone -/
theorem Rb_eodpsuw_seq {T T' : GTree S O K} (σ₀ : Profile S) (g : Graft u (u.play σ₀) T T') {pw : Path T}
    {pw' : Path T'} (hp : g.IsHole pw pw') (hwf : T.WF) (hamb : u.ambFree = true)
    (hG : ∀ z ∈ u.decLabels, ag z ∈ G)
    (hopt : ∀ (σ : Profile S) (r : Res u), wlike ε σ₀ u r ≤ wlike ε σ u r)
    (hctx : ∀ z ∈ T'.decLabels, z ∉ u.decLabels)
    (hS2 : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ u.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q)
    (hclean : Path.clean ag G pw = true) :
    (∀ q' : Path T', g.out q' = true →
      Rb_eodpsuw ownerInfo ag G ε T' q' = Rb_eodpsuw ownerInfo ag G ε T (g.back q')) ∧
    (∀ (q : Path pw.subtree) (q' : Path pw'.subtree),
      Rb_eodpsuw ownerInfo ag G ε T (pw.append q) =
        Rb_eodpsuw ownerInfo ag G ε T' (pw'.append q') + Rb_eodpsuw ownerInfo ag G ε pw.subtree q) := by
  have H := optCorrE_play ag G ε σ₀ hamb hG hopt g hwf hctx
  have hu' := GTree.decLabels_play σ₀ u
  refine ⟨fun q' hq => (Rb_eodpsuw_back g hu' hctx H q' (out_outP g q' hq)).symm, fun q q' => ?_⟩
  obtain ⟨hs1, hs2⟩ := hp.subtree
  have hG1 : ∀ z ∈ pw.subtree.decLabels, ag z ∈ G := by rw [hs1]; exact hG
  have hamb1 : pw.subtree.ambFree = true := by rw [hs1]; exact hamb
  have hS2' : ∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ pw.subtree.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q := fun x z hx hz => hS2 x z hx (hs1 ▸ hz)
  have hA : ∀ τ (r : Res T) (r' : Res T'), g.RelRes r r' →
      pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T τ r) pw =
        pathSum ag G T' (riskZ_eodpsuw ownerInfo ag G ε T' τ r') pw' := by
    intro τ r r' hrel
    have := pathSum_back ag G g _ _ pw' hp.outP fun x s s' hx hs hg =>
      riskZ_eodpsuw_back g hu' hctx H τ r r' hrel x s s' hx hs hg
    rwa [hp.back_eq] at this
  have hno : ∀ z ∈ pw'.subtree.decLabels, ag z ∉ G := by
    rw [hs2, hu']; intro z hz; cases hz
  have hT' : ∀ τ (r' : Res T'), pathSum ag G T' (riskZ_eodpsuw ownerInfo ag G ε T' τ r') (pw'.append q') =
      pathSum ag G T' (riskZ_eodpsuw ownerInfo ag G ε T' τ r') pw' := by
    intro τ r'
    rw [pathSum_append, add_eq_left]
    refine List.sum_eq_zero fun v hv => ?_
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
    have : (pw'.extendPrefix x).1.subtree.isGdec ag G = false := by
      rw [Path.subtree_extendPrefix']; exact isGdec_false_of_noG ag G hno x.1
    simp [this]
  have L : Rb_eodpsuw ownerInfo ag G ε T (pw.append q) =
      (pmax fun τ => rmax T fun r => pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T τ r) pw) +
        Rb_eodpsuw ownerInfo ag G ε pw.subtree q := by
    rw [Rb_eodpsuw.eq_1 ownerInfo ag G ε T (pw.append q), ← pmax_add_const]
    refine pmax_congr fun τ => ?_
    rw [← rmax_add_const]
    refine rmax_congr fun r => ?_
    rw [pathSumE_hole ag G ε hwf pw hclean hS2' τ r q,
      ← Rb_eodpsuw_allG ag G ε hG1 hamb1 τ (r.restrict pw) q]
  have R' : Rb_eodpsuw ownerInfo ag G ε T' (pw'.append q') =
      pmax fun τ => rmax T' fun r' => pathSum ag G T' (riskZ_eodpsuw ownerInfo ag G ε T' τ r') pw' := by
    rw [Rb_eodpsuw.eq_1 ownerInfo ag G ε T' (pw'.append q')]
    exact pmax_congr fun τ => rmax_congr fun r' => hT' τ r'
  have M : (pmax fun τ => rmax T fun r => pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T τ r) pw) =
      pmax fun τ => rmax T' fun r' => pathSum ag G T' (riskZ_eodpsuw ownerInfo ag G ε T' τ r') pw' := by
    refine pmax_congr fun τ => le_antisymm ?_ ?_
    · refine rmax_le fun r => ?_
      obtain ⟨r', hrel⟩ := g.relRes_fwd r
      rw [hA τ r r' hrel]
      exact le_rmax (fun r' => pathSum ag G T' (riskZ_eodpsuw ownerInfo ag G ε T' τ r') pw') r'
    · refine rmax_le fun r' => ?_
      obtain ⟨r, hrel⟩ := g.relRes_bwd r'
      rw [← hA τ r r' hrel]
      exact le_rmax (fun r => pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T τ r) pw) r
  rw [L, R', M]


end seqE

end Graft

/-- **eodpsuw satisfies (SEQ)** -/
theorem eodpsuw_SEQ : (eodpsuw (ownerInfos K)).SEQ := by
  intro I O _ S ag G i ε _ T T' u σ₀ g pw pw' hp hwf hi _ hown hamb hopt hctx hS2 hclean
  have hG : ∀ z ∈ u.decLabels, ag z ∈ G := fun z hz => hown z hz ▸ hi
  obtain ⟨h1, h2⟩ := Graft.Rb_eodpsuw_seq ag G ε σ₀ g hp hwf hamb hG hopt hctx hS2
    (Path.clean_mono ag {i} (Finset.singleton_subset_iff.2 hi) pw hclean)
  exact ⟨fun q' hq _ => h1 q' hq, fun q q' _ _ => h2 q q'⟩

theorem Rb_eodpsuw_eq_zero_of_pathSum {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I)
    (ε : Event O) [DecidablePred ε] {T : GTree S O K} (p : Path T)
    (h : ∀ τ (r : Res T), pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T τ r) p = 0) :
    Rb_eodpsuw ownerInfo ag G ε T p = 0 := by
  unfold Rb_eodpsuw
  rw [pmax_congr fun τ => rmax_congr fun r => h τ r, ForwardF.rmax_const, ForwardF.pmax_const]

open Graft in
/-- **eodpsuw.t satisfies (SEQ).**  Every union of atoms either contains the labels of the hole
and the labels along the path to it (one atom: they are nested and belong to `i`), and then
(SEQ) for eodpsuw applies to the fictitious group, or contains none of them, and then the
fictitious group's values vanish inside the hole and do not see the replacement outside it.
The unions of atoms of `T'` lift to unions of atoms of `T` by adding or removing the labels of
the hole, which do not occur in `T'` -/
theorem eodpsuw_t_SEQ : (eodpsuw_t K).SEQ := by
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
      (∀ q' : Path T', g.out q' = true → Rb_eodpsuw ownerInfo (agFict ag M) {none} ε T' q' =
        Rb_eodpsuw ownerInfo (agFict ag M) {none} ε T (g.back q')) ∧
      (∀ (q : Path pw.subtree) (q' : Path pw'.subtree),
        Rb_eodpsuw ownerInfo (agFict ag M) {none} ε T (pw.append q) =
          Rb_eodpsuw ownerInfo (agFict ag M) {none} ε T' (pw'.append q') +
            Rb_eodpsuw ownerInfo (agFict ag M) {none} ε pw.subtree q) := fun M hL hA =>
    Graft.Rb_eodpsuw_seq (agFict ag M) {none} ε σ₀ g hp hwf hamb
      (fun z hz => (agFict_mem_iff ag M z).2 (hL z hz)) hopt hctx hS2
      (Path.clean_fict ag i M pw hclean hA)
  -- case B: the fictitious group owns neither
  have caseBi : ∀ M : Finset S.Y, (∀ z ∈ u.decLabels, z ∉ M) →
      (∀ b ∈ pw.decLabelsAlong, b ∉ M) → ∀ q' : Path T', g.out q' = true →
        Rb_eodpsuw ownerInfo (agFict ag M) {none} ε T' q' =
          Rb_eodpsuw ownerInfo (agFict ag M) {none} ε T (g.back q') := by
    intro M _ hA q' hq
    refine (Graft.Rb_eodpsuw_back g hu' hctx ?_ q' (Graft.out_outP g q' hq)).symm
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
        Rb_eodpsuw ownerInfo (agFict ag M) {none} ε T (pw.append q) = 0 ∧
        Rb_eodpsuw ownerInfo (agFict ag M) {none} ε T' (pw'.append q') = 0 ∧
        Rb_eodpsuw ownerInfo (agFict ag M) {none} ε pw.subtree q = 0 := by
    intro M hL hA q q'
    have hA1 : ∀ b ∈ pw.decLabelsAlong, agFict ag M b ∉ ({none} : Finset (Option I)) :=
      fun b hb h => hA b hb ((agFict_mem_iff ag M b).1 h)
    have hL1 : ∀ z ∈ pw.subtree.decLabels, agFict ag M z ∉ ({none} : Finset (Option I)) :=
      fun z hz h => hL z ((hLpw z).1 hz) ((agFict_mem_iff ag M z).1 h)
    refine ⟨Rb_eodpsuw_eq_zero_of_pathSum _ _ ε _ fun τ r => pathSum_hole_zero _ _ _ pw q hA1 hL1,
      Rb_eodpsuw_eq_zero_of_pathSum _ _ ε _ fun τ r => pathSum_hole_zero _ _ _ pw' q' (by
        rw [hAlong']; exact hA1) (by rw [hs2, hu']; intro z hz; cases hz),
      Rb_eodpsuw_eq_zero_of_noG _ _ ε _ hL1 q⟩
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
      Rb_eodpsuw ownerInfo (agFict ag M) {none} ε T' p = Rb_eodpsuw ownerInfo (agFict ag M') {none} ε T' p :=
    fun M M' h p => (eodpsuw_occOnly S (agFict ag M) (agFict ag M') T' ε {none} {none}
      (fun y hy => by rw [agFict_mem_iff, agFict_mem_iff]; exact h y hy) p).1
  have hoccU : ∀ M' : Finset S.Y, ∀ p : Path T',
      Rb_eodpsuw ownerInfo (agFict ag (M' ∪ u.decLabels.toFinset)) {none} ε T' p =
        Rb_eodpsuw ownerInfo (agFict ag M') {none} ε T' p := fun M' p =>
    hocc _ _ (fun y hy => by
      simp only [Finset.mem_union, List.mem_toFinset, hctx y hy, or_false]) p
  have hoccD : ∀ M' : Finset S.Y, ∀ p : Path T',
      Rb_eodpsuw ownerInfo (agFict ag (M' \ u.decLabels.toFinset)) {none} ε T' p =
        Rb_eodpsuw ownerInfo (agFict ag M') {none} ε T' p := fun M' p =>
    hocc _ _ (fun y hy => by
      simp only [Finset.mem_sdiff, List.mem_toFinset, hctx y hy, not_false_eq_true, and_true]) p
  -- the subtree taken alone: owning the hole is owning the group's part of it
  have hoccS : ∀ M : Finset S.Y, (∀ z ∈ u.decLabels, z ∈ M) → ∀ q : Path pw.subtree,
      Rb_eodpsuw ownerInfo (agFict ag M) {none} ε pw.subtree q = Rb_eodpsuw ownerInfo ag G ε pw.subtree q :=
    fun M hL q => (eodpsuw_occOnly S (agFict ag M) ag pw.subtree ε {none} G (fun y hy => by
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
        (fun M => Rb_eodpsuw ownerInfo (agFict ag M) {none} ε T' q') =
      (atomSets ag T G).sup' ⟨∅, empty_mem_atomSets ag T G⟩
        (fun M => Rb_eodpsuw ownerInfo (agFict ag M) {none} ε T (g.back q'))
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun M' hM' => ?_
      by_cases hA : ∀ b ∈ pw.decLabelsAlong, b ∈ M'
      · have hM := (hlift M' hM').1 hA
        rw [← hoccU M' q', (caseA _ (fun z hz => Finset.mem_union_right _ (List.mem_toFinset.2 hz))
          (fun b hb => Finset.mem_union_left _ (hA b hb))).1 q' hq]
        exact Finset.le_sup' (fun M => Rb_eodpsuw ownerInfo (agFict ag M) {none} ε T (g.back q')) hM
      · have hA' := hnone M' hM' hA
        have hM := (hlift M' hM').2 hA'
        rw [← hoccD M' q', caseBi _ (fun z hz h => (Finset.mem_sdiff.1 h).2 (List.mem_toFinset.2 hz))
          (fun b hb h => hA' b hb (Finset.mem_sdiff.1 h).1) q' hq]
        exact Finset.le_sup' (fun M => Rb_eodpsuw ownerInfo (agFict ag M) {none} ε T (g.back q')) hM
    · refine Finset.sup'_le _ _ fun M hM => ?_
      have hMT := (mem_atomSets.1 hM).2
      by_cases hy : y0 ∈ M
      · obtain ⟨hL, hA⟩ := (hcase M hMT).1 hy
        rw [← (caseA M hL hA).1 q' hq]
        exact Finset.le_sup' (fun M => Rb_eodpsuw ownerInfo (agFict ag M) {none} ε T' q') (hsubAS hM)
      · obtain ⟨hL, hA⟩ := (hcase M hMT).2 hy
        rw [← caseBi M hL hA q' hq]
        exact Finset.le_sup' (fun M => Rb_eodpsuw ownerInfo (agFict ag M) {none} ε T' q') (hsubAS hM)
  · -- (ii)
    have hB : (eodpsuw_t K).Rb S ag pw.subtree ε G q = Rb_eodpsuw ownerInfo ag G ε pw.subtree q := by
      apply le_antisymm
      · refine RF.atomClosure_Rb_le _ ag _ ε fun N hN => ?_
        show Rb_eodpsuw ownerInfo (agFict ag N) {none} ε pw.subtree q ≤ _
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
          rw [Rb_eodpsuw_eq_zero_of_noG _ _ ε _ hL1 q]
          exact Rb_eodpsuw_nonneg ownerInfo ag G ε q
      · exact RF.le_atomClosure_Rb_self _ ag pw.subtree ε eodpsuw_ownOnly q
    rw [hB]
    show (atomSets ag T G).sup' ⟨∅, empty_mem_atomSets ag T G⟩
        (fun M => Rb_eodpsuw ownerInfo (agFict ag M) {none} ε T (pw.append q)) =
      (atomSets ag T' G).sup' ⟨∅, empty_mem_atomSets ag T' G⟩
        (fun M => Rb_eodpsuw ownerInfo (agFict ag M) {none} ε T' (pw'.append q')) +
        Rb_eodpsuw ownerInfo ag G ε pw.subtree q
    have hnn : 0 ≤ (atomSets ag T' G).sup' ⟨∅, empty_mem_atomSets ag T' G⟩
        (fun M => Rb_eodpsuw ownerInfo (agFict ag M) {none} ε T' (pw'.append q')) :=
      (Rb_eodpsuw_nonneg ownerInfo _ _ ε _).trans (Finset.le_sup'
        (fun M => Rb_eodpsuw ownerInfo (agFict ag M) {none} ε T' (pw'.append q'))
        (empty_mem_atomSets ag T' G))
    have hB0 := Rb_eodpsuw_nonneg ownerInfo ag G ε q
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun M hM => ?_
      have hMT := (mem_atomSets.1 hM).2
      by_cases hy : y0 ∈ M
      · obtain ⟨hL, hA⟩ := (hcase M hMT).1 hy
        rw [(caseA M hL hA).2 q q', hoccS M hL q]
        have := Finset.le_sup'
          (fun M => Rb_eodpsuw ownerInfo (agFict ag M) {none} ε T' (pw'.append q')) (hsubAS hM)
        linarith
      · obtain ⟨hL, hA⟩ := (hcase M hMT).2 hy
        rw [(caseBii M hL hA q q').1]
        linarith
    · -- the value of the whole group is attained with the hole owned
      have hall : Rb_eodpsuw ownerInfo ag G ε pw.subtree q ≤
          (atomSets ag T G).sup' ⟨∅, empty_mem_atomSets ag T G⟩
            (fun M => Rb_eodpsuw ownerInfo (agFict ag M) {none} ε T (pw.append q)) := by
        have hM := RF.labelsOf_mem_atomSets ag T (G := G)
        have hL : ∀ z ∈ u.decLabels, z ∈ labelsOf ag G := fun z hz =>
          mem_labelsOf.2 ((hown z hz).symm ▸ hi)
        have hA : ∀ b ∈ pw.decLabelsAlong, b ∈ labelsOf ag G := fun b hb =>
          mem_labelsOf.2 ((hagA b hb).symm ▸ hi)
        refine le_trans ?_ (Finset.le_sup'
          (fun M => Rb_eodpsuw ownerInfo (agFict ag M) {none} ε T (pw.append q)) hM)
        rw [(caseA _ hL hA).2 q q', hoccS _ hL q]
        linarith [Rb_eodpsuw_nonneg ownerInfo (agFict ag (labelsOf ag G)) {none} ε (pw'.append q')]
      have key : (atomSets ag T' G).sup' ⟨∅, empty_mem_atomSets ag T' G⟩
          (fun M => Rb_eodpsuw ownerInfo (agFict ag M) {none} ε T' (pw'.append q')) ≤
          (atomSets ag T G).sup' ⟨∅, empty_mem_atomSets ag T G⟩
            (fun M => Rb_eodpsuw ownerInfo (agFict ag M) {none} ε T (pw.append q)) -
            Rb_eodpsuw ownerInfo ag G ε pw.subtree q := by
        refine Finset.sup'_le _ _ fun M' hM' => ?_
        by_cases hA : ∀ b ∈ pw.decLabelsAlong, b ∈ M'
        · have hM := (hlift M' hM').1 hA
          have hL : ∀ z ∈ u.decLabels, z ∈ M' ∪ u.decLabels.toFinset := fun z hz =>
            Finset.mem_union_right _ (List.mem_toFinset.2 hz)
          have hA2 : ∀ b ∈ pw.decLabelsAlong, b ∈ M' ∪ u.decLabels.toFinset := fun b hb =>
            Finset.mem_union_left _ (hA b hb)
          have e := (caseA _ hL hA2).2 q q'
          rw [hoccU M', hoccS _ hL q] at e
          have := Finset.le_sup' (fun M => Rb_eodpsuw ownerInfo (agFict ag M) {none} ε T (pw.append q)) hM
          linarith
        · have hA' := hnone M' hM' hA
          have hz : Rb_eodpsuw ownerInfo (agFict ag M') {none} ε T' (pw'.append q') = 0 :=
            Rb_eodpsuw_eq_zero_of_pathSum _ _ ε _ fun τ r => pathSum_hole_zero _ _ _ pw' q' (by
              rw [hAlong']; exact fun b hb h => hA' b hb ((agFict_mem_iff ag M' b).1 h))
              (by rw [hs2, hu']; intro z hz; cases hz)
          simp only [hz]
          linarith
      linarith

/-- eodpsuw.t: the chain axioms, (GSM), (IGC⁻), (ASM), (IND), (NSRdom), (CALb), (SEQ) and
(PCont⁺) -/
theorem eodpsuw_t_chain_GSM_IGCminus_ASM_IND_NSRdom_CALb_SEQ_PContPos :
    (eodpsuw_t ℚ).Chain ∧ (eodpsuw_t ℚ).GSM ∧ (eodpsuw_t ℚ).IGCminus ∧ (eodpsuw_t ℚ).ASM ∧ (eodpsuw_t ℚ).IND ∧ (eodpsuw_t ℚ).NSRdom ∧ (eodpsuw_t ℚ).CALb ∧
      (eodpsuw_t ℚ).SEQ ∧ (eodpsuw_t ℚ).PContPos :=
  ⟨eodpsuw_t_chain, eodpsuw_t_GSM, eodpsuw_t_IGCminus, eodpsuw_t_ASM, eodpsuw_t_IND, eodpsuw_t_NSRdom, eodpsuw_t_CALb, eodpsuw_t_SEQ,
    eodpsuw_t_PContPos⟩

end Responsibility
