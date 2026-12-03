import Responsibility.Results.RecallPAMpgr
import Responsibility.Results.ClaimsDPAM

/-!
# (PAMpgr) for eodpsuw and eodksuw: the transport from the new tree

Continues `Results/RecallPAMpgr.lean`.  A scenario `(τ', r')` of the new tree `T'` (the action
`e.symm none` of the node `qv` with the unique label `y` removed) is matched by the scenario
`(CAM.Φ τ', h.resBk r')` of the old tree.  The cells correspond along the back map
(`cellE_perm_some`, `cellE_perm_none`), with the same path probabilities and likelihoods
(`Ctx.likeAt_resBk`), so every cell value of the new tree is a cell value of the old tree at
`CAM.Φ σ'`, i.e. a minimum over the profiles with `σ(y) ≠ e.symm none` (`mR`).  The terms of
the new tree are therefore the terms `DlR` of `Results/RecallPAMpgr.lean`, and the comparison
`pathSum_DlR_le` there gives (PAMpgr).

Results: `eodpsuw_PAMpgr` (eodpsuw), `eodksuw_PAMpgr` (eodksuw).
-/

set_option linter.deprecated false

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type}

namespace RecallPAMpgr

section loc
variable {I : Type} [DecidableEq I] {ι : Ix}

/-- the relation between resolutions at the rewritten node: the surviving branches agree -/
def CAM.RelR : ∀ {t : GTree S O K} {t' : GTree (S.addLabel ι) O K}, CAM ι t t' → Res t → Res t' → Prop
  | _, _, .remove _ e _, r, r' => ∀ j, r (e.symm (some j)) = (r' j).relabelBackA

theorem CAM.relR_bk {t : GTree S O K} {t' : GTree (S.addLabel ι) O K} (l : CAM ι t t') (r' : Res t') :
    CAM.RelR l (CAM.R.bk l r') r' := by
  cases l with
  | remove y e child => exact fun j => CAM.res_spec e child r' j

theorem CAM.relR_fwd {t : GTree S O K} {t' : GTree (S.addLabel ι) O K} (l : CAM ι t t') (r : Res t) :
    CAM.RelR l r (CAM.R.fwd l r) := by
  cases l with
  | remove y e child => exact fun j => (Res.relabelBackA_relabelA _).symm

variable (ag : OwnerMap S I) {y : S.Y} (e : S.Act y ≃ (Ix.opt ι).T) (child : S.Act y → GTree S O K)

theorem CAM.reach_relabel {t : GTree S O K} (hc : ∀ z, Occ z t → z ≠ y) (r₀ : Res t)
    (r'₀ : Res (t.relabel (S.addLabelHom ι))) (hr : r₀ = r'₀.relabelBackA)
    (π' : Profile (S.addLabel ι)) (q₁ : Path t) :
    Path.reachable ag ∅ (CAM.Φ y e π') r₀ q₁ =
      Path.reachable (CAM.ag' ag y) ∅ π' r'₀ (q₁.relabelA (ι := ι)) := by
  rw [Path.reachable_relabelBack ag (CAM.ag' ag y) ∅ (CAM.hag ag y) π' r'₀, Path.relabelBack_relabelA,
    ← hr]
  exact Path.reachable_congr_labels ag ∅ (fun z hz => CAM.Φ_of_ne π' (hc z hz)) r₀ q₁

theorem CAM.reach_loc (hc : ∀ a z, Occ z (child a) → z ≠ y) {r : Res (GTree.decision y child)}
    {r' : Res (GTree.decision (S := S.addLabel ι) none
      fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι))}
    (hrel : CAM.RelR (CAM.remove y e child) r r') (π' : Profile (S.addLabel ι)) :
    ∀ q' : Path (GTree.decision (S := S.addLabel ι) none
        fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)),
      Path.reachable (CAM.ag' ag y) ∅ π' r' q' = true →
      Path.reachable ag ∅ (CAM.Φ y e π') r (CAM.bk (.remove y e child) q') = true
  | .here, _ => rfl
  | .cons (.dec i) q₃, hq => by
      obtain ⟨h1, hq⟩ := (Bool.and_eq_true _ _).mp hq
      have hi : π' none = i := by simpa using h1
      refine (Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩
      · show (decide (ag y ∈ (∅ : Finset I)) || decide (CAM.Φ y e π' y = e.symm (some i))) = true
        rw [CAM.Φ_self, hi]; simp
      · show Path.reachable ag ∅ (CAM.Φ y e π') (r (e.symm (some i)))
          (q₃.relabelBack (S.addLabelHom ι)) = true
        rw [hrel i, Path.reachable_congr_labels ag ∅ (τ' := Profile.pullA π')
          (fun z hz => CAM.Φ_of_ne π' (hc _ z hz)),
          ← Path.reachable_relabelBack ag (CAM.ag' ag y) ∅ (CAM.hag ag y) π' (r' i) q₃]
        exact hq

theorem CAM.surj_loc (hc : ∀ a z, Occ z (child a) → z ≠ y) {r : Res (GTree.decision y child)}
    {r' : Res (GTree.decision (S := S.addLabel ι) none
      fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι))}
    (hrel : CAM.RelR (CAM.remove y e child) r r') (π' : Profile (S.addLabel ι)) :
    ∀ (q : Path (GTree.decision y child)) (z : S.Y), z ≠ y → q.subtree.label? = some z →
      Path.reachable ag ∅ (CAM.Φ y e π') r q = true →
      ∃ q' : Path (GTree.decision (S := S.addLabel ι) none
          fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)),
        CAM.bk (.remove y e child) q' = q ∧ q'.subtree.label? = some (some z) ∧
          Path.reachable (CAM.ag' ag y) ∅ π' r' q' = true
  | .here, z, hz, hl, _ => absurd (by simpa [GTree.label?] using hl.symm) hz
  | .cons (.dec a) q₁, z, _, hl, hq => by
      obtain ⟨h1, hq⟩ := (Bool.and_eq_true _ _).mp hq
      have ha : CAM.Φ y e π' y = a := by simpa using h1
      rw [CAM.Φ_self] at ha
      subst ha
      have hl' : q₁.subtree.label? = some z := hl
      refine ⟨.cons (.dec (π' none)) (q₁.relabelA (ι := ι)), ?_, ?_, ?_⟩
      · show Path.cons _ ((q₁.relabelA (ι := ι)).relabelBack (S.addLabelHom ι)) = _
        rw [Path.relabelBack_relabelA]
      · show (q₁.relabelA (ι := ι)).subtree.label? = _
        rw [Path.label_relabelBack, Path.relabelBack_relabelA, hl']
        rfl
      · refine (Bool.and_eq_true _ _).mpr ⟨by simp, ?_⟩
        have hrel' : ∀ j, r (e.symm (some j)) = (r' j).relabelBackA := hrel
        exact (CAM.reach_relabel ag e (hc _) _ _ (hrel' (π' none)) π' q₁).symm.trans hq

theorem CAM.bk_prob {t : GTree S O K} {t' : GTree (S.addLabel ι) O K} (l : CAM ι t t') (q' : Path t') :
    (CAM.bk l q').prob = q'.prob := by
  cases l with
  | remove y e child =>
    cases q' with
    | here => rfl
    | cons s q₃ =>
      cases s with
      | dec i => exact Path.prob_relabelBack (S.addLabelHom ι) q₃

end loc

/-! ### Profiles -/

section profiles
variable {I : Type} [DecidableEq I] {ι : Ix} (ag : OwnerMap S I) (G : Group I) {y : S.Y}
  (e : S.Act y ≃ (Ix.opt ι).T)

theorem CAM.Φ_combine (π' τ' : Profile (S.addLabel ι)) :
    CAM.Φ y e (combine (CAM.ag' ag y) G π' τ') = combine ag G (CAM.Φ y e π') (CAM.Φ y e τ') := by
  funext z
  by_cases hz : z = y
  · subst hz
    rw [CAM.Φ_self]
    simp only [combine]
    rw [CAM.Φ_self, CAM.Φ_self]
    show e.symm (some (if ag z ∈ G then π' none else τ' none)) = _
    split_ifs <;> rfl
  · rw [CAM.Φ_of_ne _ hz]
    simp only [combine]
    rw [CAM.Φ_of_ne _ hz, CAM.Φ_of_ne _ hz]
    rfl

theorem CAM.Φ_update_some (σ' : Profile (S.addLabel ι)) {z : S.Y} (hz : z ≠ y) (c : S.Act z) :
    CAM.Φ y e (Function.update σ' (some z) c) = Function.update (CAM.Φ y e σ') z c := by
  funext u
  by_cases hu : u = y
  · subst hu
    rw [CAM.Φ_self, Function.update_of_ne (Ne.symm hz), CAM.Φ_self,
      Function.update_of_ne (Option.some_ne_none _).symm]
  · rw [CAM.Φ_of_ne _ hu]
    by_cases huz : u = z
    · subst huz
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (fun h => huz (Option.some.inj h)), Function.update_of_ne huz,
        CAM.Φ_of_ne _ hu]

end profiles

/-! ### Transport along the derivation -/

section global
variable {I : Type} [DecidableEq I] {ι : Ix} (ag : OwnerMap S I) (G : Group I) {y : S.Y}
  {e : S.Act y ≃ (Ix.opt ι).T} {child : S.Act y → GTree S O K} {T : GTree S O K}
  {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) (CAM ι) T T')
  (hloc1 : ∀ {t t'} (l : CAM ι t t'), ⟨t, t', l⟩ ∈ h.locals →
    (⟨t, t', l⟩ : Σ t t', CAM ι t t') = ⟨_, _, CAM.remove y e child⟩)
  (hT : T.WF) (hc1 : T.countLabel y = 1)
  {q : Path T'} (hq : q ∈ h.localPositions) (hqn : q.subtree.label? = some none)
  (hqb : (h.back CAM.bk q).subtree.label? = some y)

include hc1 in
theorem uniqY : UniqM (· = y) T := UniqM.of_countLabel fun _ hz => hz ▸ hc1.le

theorem fresh_of_wf (hwf : (GTree.decision y child).WF) : ∀ a z, Occ z (child a) → z ≠ y :=
  fun a z hz hzy => by
    subst hzy
    exact (occ_iff_countLabel_ne_zero _ _).1 hz (hwf.countLabel_child a)

theorem CAM.bk_root {t : GTree S O K} {t' : GTree (S.addLabel ι) O K} (l : CAM ι t t') :
    CAM.bk l .here = .here := by cases l; rfl

theorem CAM.bk_eq_here {t : GTree S O K} {t' : GTree (S.addLabel ι) O K} (l : CAM ι t t')
    (p : Path t') (hp : CAM.bk l p = .here) : p = .here := by
  cases l with
  | remove _ e₁ child₁ => exact CAM.bk_here e₁ child₁ p hp

include hc1 hq hqn hqb in
/-- the old label of the rewritten node does not occur in the new tree -/
theorem not_occ_some_y : ¬ Occ (some y) T' := by
  rintro ⟨q', hq'⟩
  have e1 := Ctx.back_labelΦ CAM.bk h (fun l _ => CAM.bk_label l) q' y hq'
  have := Ctx.eq_of_back_eq_local CAM.bk CAM.bk_root CAM.bk_eq_here h q q' hq
    (uniqY hc1 y rfl _ _ e1 hqb)
  subst this
  rw [hqn] at hq'
  cases hq'

include hc1 hq hqn hqb in
theorem hΦ (σ' : Profile (S.addLabel ι)) (z : S.Y) (hz : Occ (some z) T') :
    CAM.Φ y e σ' z = σ' (some z) :=
  CAM.Φ_of_ne σ' fun hzy => not_occ_some_y h hc1 hq hqn hqb (hzy ▸ hz)

include hloc1 hT hc1 hq hqn hqb in
theorem reachP_back {r : Res T} {r' : Res T'} (hrel : Ctx.RelResA CAM.RelR h r r')
    (π' : Profile (S.addLabel ι)) (q' : Path T') (hq' : Path.reachP π' r' q' = true) :
    Path.reachP (CAM.Φ y e π') r (h.back CAM.bk q') = true := by
  rw [← Path.reachable_empty (CAM.ag' (fun _ : S.Y => ()) y)] at hq'
  rw [← Path.reachable_empty (fun _ : S.Y => ())]
  exact Ctx.reach_relA (fun _ : S.Y => ()) (CAM.ag' (fun _ : S.Y => ()) y) ∅ CAM.bk (· = y)
    (CAM.hag _ y) h
    (hΦ h hc1 hq hqn hqb)
    (fun l hl hwf _ r₁ r₁' hrel₁ τ₁ q₁ hq₁ => by
      have := hloc1 l hl
      cases this
      exact CAM.reach_loc (fun _ : S.Y => ()) e child (fresh_of_wf hwf) hrel₁ τ₁ q₁ hq₁)
    hT (uniqY hc1) r r' hrel π' q' hq'

include hloc1 hT hc1 hq hqn hqb in
theorem surj_back {r : Res T} {r' : Res T'} (hrel : Ctx.RelResA CAM.RelR h r r')
    (π' : Profile (S.addLabel ι)) (x : Path T) (z : S.Y) (hz : z ≠ y)
    (hx : x.subtree.label? = some z) (hr : Path.reachP (CAM.Φ y e π') r x = true) :
    ∃ x' : Path T', h.back CAM.bk x' = x ∧ x'.subtree.label? = some (some z) ∧
      Path.reachP π' r' x' = true := by
  rw [← Path.reachable_empty (fun _ : S.Y => ())] at hr
  obtain ⟨x', h1, h2, h3⟩ := Ctx.surj_relA (fun _ : S.Y => ()) (CAM.ag' (fun _ : S.Y => ()) y) ∅
    CAM.bk (· = y) (CAM.hag _ y)
    (fun z => z ≠ y) h (hΦ h hc1 hq hqn hqb)
    (fun l hl hwf _ r₁ r₁' hrel₁ τ₁ x₁ z₁ hz₁ hx₁ hr₁ => by
      have := hloc1 l hl
      cases this
      exact CAM.surj_loc (fun _ : S.Y => ()) e child (fresh_of_wf hwf) hrel₁ τ₁ x₁ z₁ hz₁ hx₁ hr₁)
    hT (uniqY hc1) r r' hrel π' x z hz hx hr
  exact ⟨x', h1, h2, by rwa [Path.reachable_empty] at h3⟩

include hc1 hq hqn hqb in
theorem reachP_local_iff {r : Res T} {r' : Res T'} (hrel : Ctx.RelResA CAM.RelR h r r')
    (π' : Profile (S.addLabel ι)) :
    Path.reachP π' r' q = true ↔ Path.reachP (CAM.Φ y e π') r (h.back CAM.bk q) = true := by
  rw [← Path.reachable_empty (CAM.ag' (fun _ : S.Y => ()) y),
    ← Path.reachable_empty (fun _ : S.Y => ())]
  exact Ctx.reach_local_iff (ag := fun _ : S.Y => ()) (ag' := CAM.ag' (fun _ : S.Y => ()) y)
    (G := ∅) CAM.bk CAM.bk_root (CAM.hag _ y) h (hΦ h hc1 hq hqn hqb) r r' hrel π' q hq

theorem back_prob (q' : Path T') : (h.back CAM.bk q').prob = q'.prob :=
  Ctx.back_probG CAM.bk (fun l q => CAM.bk_prob l q) h q'

include hloc1 hT hc1 hq hqn hqb in
theorem likeAt_back (ε : Event O) [DecidablePred ε] (hy : ag y ∈ G) (r' : Res T')
    (σ' τ' : Profile (S.addLabel ι)) (x' : Path T') :
    likeAt (CAM.ag' ag y) G ε σ' τ' T' r' x' =
      likeAt ag G ε (CAM.Φ y e σ') (CAM.Φ y e τ') T (h.resBk CAM.R r') (h.back CAM.bk x') :=
  Ctx.likeAt_resBk ag (CAM.ag' ag y) G ε CAM.bk CAM.R (· = y) (CAM.hag ag y) h
    (hΦ h hc1 hq hqn hqb)
    (fun l hl hwf _ r₁ σ₁ τ₁ => by
      have := hloc1 l hl
      cases this
      exact CAM.like_bk e child ag G ε hy (fresh_of_wf hwf) r₁ σ₁ τ₁)
    (fun l hl hwf _ r₁ σ₁ τ₁ x₁ => by
      have := hloc1 l hl
      cases this
      exact CAM.likeAt_bk e child ag G ε hy (fresh_of_wf hwf) r₁ σ₁ τ₁ x₁)
    hT (uniqY hc1) r' σ' τ' x'

end global

/-! ### Path sums along the back map -/

section pathsum
variable {I : Type} [DecidableEq I] {ι : Ix} (ag : OwnerMap S I) (G : Group I) {y : S.Y}
  (e : S.Act y ≃ (Ix.opt ι).T)

/-- the decisions of the new tree read in the old tree -/
def CAM.actMap : (Σ z : (S.addLabel ι).Y, (S.addLabel ι).Act z) → Σ z : S.Y, S.Act z
  | ⟨none, i⟩ => ⟨y, e.symm (some i)⟩
  | ⟨some z, c⟩ => ⟨z, c⟩

/-- path sums across the label inclusion, for step functions that agree on the corresponding
steps of the path -/
theorem pathSum_relabel_pref (ag' : (S.addLabel ι).Y → I) (hag : ∀ y, ag' (some y) = ag y) :
    ∀ {t : GTree S O K} (Δ : (q : Path t) → Step q.subtree → K)
      (Δ' : (q' : Path (t.relabel (S.addLabelHom ι))) → Step q'.subtree → K)
      (q' : Path (t.relabel (S.addLabelHom ι))),
      (∀ x ∈ q'.prefixes, x.1.subtree.isGdec ag' G = true →
        ∀ s : Step (x.1.relabelBack (S.addLabelHom ι)).subtree,
        ⟨x.1.relabelBack (S.addLabelHom ι), s⟩ ∈ (q'.relabelBack (S.addLabelHom ι)).prefixes →
        x.2.actAt = s.actAt.map (fun ya => ⟨some ya.1, ya.2⟩) →
          Δ' x.1 x.2 = Δ (x.1.relabelBack (S.addLabelHom ι)) s) →
        pathSum ag' G (t.relabel (S.addLabelHom ι)) Δ' q' =
          pathSum ag G t Δ (q'.relabelBack (S.addLabelHom ι))
  | .outcome _, _, _, .here, _ => rfl
  | .decision _ _, _, _, .here, _ => rfl
  | .ambiguity _ _, _, _, .here, _ => rfl
  | .chance _ _ _, _, _, .here, _ => rfl
  | .decision y child, Δ, Δ', .cons (.dec b) q', hc => by
      have ih := pathSum_relabel_pref ag' hag (t := child ((S.addLabelHom ι).actBack b))
        (fun q s => Δ (.cons (.dec ((S.addLabelHom ι).actBack b)) q) s)
        (fun q s' => Δ' (.cons (.dec b) q) s') q'
        (fun x hx hg s hs h => hc ⟨.cons (.dec b) x.1, x.2⟩ (List.mem_cons_of_mem _ (List.mem_map_of_mem hx)) hg s
          (List.mem_cons_of_mem _ (List.mem_map_of_mem hs)) h)
      have e1 := pathSum_cons ag' G Δ' (T := (GTree.decision y child).relabel (S.addLabelHom ι))
        (.dec b) q'
      have e2 := pathSum_cons ag G Δ (T := GTree.decision y child)
        (.dec ((S.addLabelHom ι).actBack b)) (q'.relabelBack (S.addLabelHom ι))
      refine e1.trans (Eq.trans ?_ e2.symm)
      refine congrArg₂ (· + ·) ?_ ih
      rw [GTree.isGdec_relabelA' ag ag' G hag]
      split_ifs with hg
      · rw [hc ⟨.here, .dec b⟩ List.mem_cons_self
          (by
            show GTree.isGdec ag' G ((GTree.decision y child).relabel (S.addLabelHom ι)) = true
            rw [GTree.isGdec_relabelA' ag ag' G hag]; exact hg) (.dec ((S.addLabelHom ι).actBack b))
          List.mem_cons_self rfl]
        rfl
      · rfl
  | .ambiguity κ child, Δ, Δ', .cons (.amb i) q', hc => by
      have ih := pathSum_relabel_pref ag' hag (t := child i)
        (fun q s => Δ (.cons (.amb i) q) s) (fun q s' => Δ' (.cons (.amb i) q) s') q'
        (fun x hx hg s hs h => hc ⟨.cons (.amb i) x.1, x.2⟩ (List.mem_cons_of_mem _ (List.mem_map_of_mem hx)) hg s
          (List.mem_cons_of_mem _ (List.mem_map_of_mem hs)) h)
      have e1 := pathSum_cons ag' G Δ' (T := (GTree.ambiguity κ child).relabel (S.addLabelHom ι))
        (.amb i) q'
      have e2 := pathSum_cons ag G Δ (T := GTree.ambiguity κ child) (.amb i)
        (q'.relabelBack (S.addLabelHom ι))
      refine e1.trans (Eq.trans ?_ e2.symm)
      exact congrArg₂ (· + ·) (by rw [GTree.isGdec_relabelA' ag ag' G hag]; simp [GTree.isGdec]) ih
  | .chance κ p child, Δ, Δ', .cons (.chn i) q', hc => by
      have ih := pathSum_relabel_pref ag' hag (t := child i)
        (fun q s => Δ (.cons (.chn i) q) s) (fun q s' => Δ' (.cons (.chn i) q) s') q'
        (fun x hx hg s hs h => hc ⟨.cons (.chn i) x.1, x.2⟩ (List.mem_cons_of_mem _ (List.mem_map_of_mem hx)) hg s
          (List.mem_cons_of_mem _ (List.mem_map_of_mem hs)) h)
      have e1 := pathSum_cons ag' G Δ' (T := (GTree.chance κ p child).relabel (S.addLabelHom ι))
        (.chn i) q'
      have e2 := pathSum_cons ag G Δ (T := GTree.chance κ p child) (.chn i)
        (q'.relabelBack (S.addLabelHom ι))
      refine e1.trans (Eq.trans ?_ e2.symm)
      exact congrArg₂ (· + ·) (by rw [GTree.isGdec_relabelA' ag ag' G hag]; simp [GTree.isGdec]) ih

variable {child : S.Act y → GTree S O K}

/-- **path sums along the back map** of a (CAM) derivation, for step functions that agree on
the corresponding steps of the path -/
theorem pathSum_back_cam : ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}
    (h : Ctx (S.addLabelHom ι) (CAM ι) T T'),
    (∀ {t t'} (l : CAM ι t t'), ⟨t, t', l⟩ ∈ h.locals →
      (⟨t, t', l⟩ : Σ t t', CAM ι t t') = ⟨_, _, CAM.remove y e child⟩) →
    ∀ (Δ : (x : Path T) → Step x.subtree → K) (Δ' : (x' : Path T') → Step x'.subtree → K)
      (p' : Path T'),
      (∀ x ∈ p'.prefixes, x.1.subtree.isGdec (CAM.ag' ag y) G = true →
        ∀ s : Step (h.back CAM.bk x.1).subtree,
        ⟨h.back CAM.bk x.1, s⟩ ∈ (h.back CAM.bk p').prefixes →
        s.actAt = x.2.actAt.map (CAM.actMap e) → Δ' x.1 x.2 = Δ (h.back CAM.bk x.1) s) →
      pathSum (CAM.ag' ag y) G T' Δ' p' = pathSum ag G T Δ (h.back CAM.bk p')
  | _, _, .outcome _, _, _, _, .here, _ => rfl
  | _, _, .here l, hloc1, Δ, Δ', p', hΔ => by
      have := hloc1 l List.mem_cons_self
      cases this
      cases p' with
      | here => rfl
      | cons s' r₁ =>
        cases s' with
        | dec i =>
          have e1 := pathSum_cons (CAM.ag' ag y) G Δ'
            (T := GTree.decision (S := S.addLabel ι) none
              fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)) (.dec i) r₁
          have e2 := pathSum_cons ag G Δ (T := GTree.decision y child) (.dec (e.symm (some i)))
            (r₁.relabelBack (S.addLabelHom ι))
          refine e1.trans (Eq.trans ?_ e2.symm)
          refine congrArg₂ (· + ·) ?_ ?_
          · show (if decide (ag y ∈ G) = true then Δ' .here (.dec i) else 0) =
              (if decide (ag y ∈ G) = true then Δ .here (.dec (e.symm (some i))) else 0)
            split_ifs with hg
            · rw [hΔ ⟨.here, .dec i⟩ List.mem_cons_self (by show decide (ag y ∈ G) = true; exact hg)
                (.dec (e.symm (some i))) List.mem_cons_self rfl]
              rfl
            · rfl
          · refine pathSum_relabel_pref ag G (CAM.ag' ag y) (CAM.hag ag y)
              (t := child (e.symm (some i))) _ _ r₁ fun x hx hg s hs' hs => ?_
            refine hΔ ⟨.cons (.dec i) x.1, x.2⟩ (List.mem_cons_of_mem _ (List.mem_map_of_mem hx)) hg s
              (List.mem_cons_of_mem _ (List.mem_map_of_mem hs')) ?_
            show s.actAt = x.2.actAt.map (CAM.actMap e)
            rw [hs, Option.map_map]
            cases s.actAt with
            | none => rfl
            | some ya => rfl
  | _, _, .decision _ _, _, _, _, .here, _ => rfl
  | _, _, .decision z hc, hloc1, Δ, Δ', .cons (.dec b) p'', hΔ => by
      have ih := pathSum_back_cam (hc b)
        (fun l hl => hloc1 l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
        (fun x s => Δ (.cons (.dec ((S.addLabelHom ι).actBack b)) x) s)
        (fun x' s' => Δ' (.cons (.dec b) x') s') p''
        (fun x hx hg s hs' hs => hΔ ⟨.cons (.dec b) x.1, x.2⟩ (List.mem_cons_of_mem _ (List.mem_map_of_mem hx)) hg s
          (List.mem_cons_of_mem _ (List.mem_map_of_mem hs')) hs)
      have e1 := pathSum_cons (CAM.ag' ag y) G Δ'
        (T := GTree.decision ((S.addLabelHom ι).f z) _) (.dec b) p''
      have e2 := pathSum_cons ag G Δ (T := GTree.decision z _)
        (.dec ((S.addLabelHom ι).actBack b)) ((hc b).back CAM.bk p'')
      refine e1.trans (Eq.trans ?_ e2.symm)
      refine congrArg₂ (· + ·) ?_ ih
      show (if decide (ag z ∈ G) = true then Δ' .here (.dec b) else 0) =
        (if decide (ag z ∈ G) = true then Δ .here (.dec ((S.addLabelHom ι).actBack b)) else 0)
      split_ifs with hg
      · rw [hΔ ⟨.here, .dec b⟩ List.mem_cons_self (by show decide (ag z ∈ G) = true; exact hg)
          (.dec ((S.addLabelHom ι).actBack b)) List.mem_cons_self rfl]
        rfl
      · rfl
  | _, _, .ambiguity _ _, _, _, _, .here, _ => rfl
  | _, _, .ambiguity κ hc, hloc1, Δ, Δ', .cons (.amb i) p'', hΔ => by
      have ih := pathSum_back_cam (hc i)
        (fun l hl => hloc1 l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (fun x s => Δ (.cons (.amb i) x) s) (fun x' s' => Δ' (.cons (.amb i) x') s') p''
        (fun x hx hg s hs' hs => hΔ ⟨.cons (.amb i) x.1, x.2⟩ (List.mem_cons_of_mem _ (List.mem_map_of_mem hx)) hg s
          (List.mem_cons_of_mem _ (List.mem_map_of_mem hs')) hs)
      have e1 := pathSum_cons (CAM.ag' ag y) G Δ' (T := GTree.ambiguity κ _) (.amb i) p''
      have e2 := pathSum_cons ag G Δ (T := GTree.ambiguity κ _) (.amb i) ((hc i).back CAM.bk p'')
      refine e1.trans (Eq.trans ?_ e2.symm)
      exact congrArg₂ (· + ·) rfl ih
  | _, _, .chance _ _ _, _, _, _, .here, _ => rfl
  | _, _, .chance κ p hc, hloc1, Δ, Δ', .cons (.chn i) p'', hΔ => by
      have ih := pathSum_back_cam (hc i)
        (fun l hl => hloc1 l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (fun x s => Δ (.cons (.chn i) x) s) (fun x' s' => Δ' (.cons (.chn i) x') s') p''
        (fun x hx hg s hs' hs => hΔ ⟨.cons (.chn i) x.1, x.2⟩ (List.mem_cons_of_mem _ (List.mem_map_of_mem hx)) hg s
          (List.mem_cons_of_mem _ (List.mem_map_of_mem hs')) hs)
      have e1 := pathSum_cons (CAM.ag' ag y) G Δ' (T := GTree.chance κ p _) (.chn i) p''
      have e2 := pathSum_cons ag G Δ (T := GTree.chance κ p _) (.chn i) ((hc i).back CAM.bk p'')
      refine e1.trans (Eq.trans ?_ e2.symm)
      exact congrArg₂ (· + ·) rfl ih

end pathsum

/-! ### Cells along the back map -/

section cells
variable {I : Type} [DecidableEq I] {ι : Ix} (ag : OwnerMap S I) (G : Group I) {y : S.Y}
  {e : S.Act y ≃ (Ix.opt ι).T} {child : S.Act y → GTree S O K} {T : GTree S O K}
  {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) (CAM ι) T T')
  (hloc1 : ∀ {t t'} (l : CAM ι t t'), ⟨t, t', l⟩ ∈ h.locals →
    (⟨t, t', l⟩ : Σ t t', CAM ι t t') = ⟨_, _, CAM.remove y e child⟩)
  (hT : T.WF) (hc1 : T.countLabel y = 1)
  {q : Path T'} (hq : q ∈ h.localPositions) (hqn : q.subtree.label? = some none)
  (hqb : (h.back CAM.bk q).subtree.label? = some y)

include hloc1 hT hc1 hq hqn hqb in
theorem cellE_perm_some {r : Res T} {r' : Res T'} (hrel : Ctx.RelResA CAM.RelR h r r')
    (x' : Path T') {z : S.Y} (hx' : x'.subtree.label? = some (some z)) (π' τ' : Profile (S.addLabel ι)) :
    ((cellE ownerInfo (CAM.ag' ag y) G T' τ' π' r' x').map (h.back CAM.bk)).Perm
      (cellE ownerInfo ag G T (CAM.Φ y e τ') (CAM.Φ y e π') r (h.back CAM.bk x')) := by
  have hz : z ≠ y := fun hzy => not_occ_some_y h hc1 hq hqn hqb (hzy ▸ ⟨x', hx'⟩)
  have hb := Ctx.back_labelΦ CAM.bk h (fun l _ => CAM.bk_label l) x' z hx'
  refine (List.perm_ext_iff_of_nodup ((cellE_nodup ownerInfo (CAM.ag' ag y) G τ' π' r' x').map
    fun a b hab => Ctx.back_injective CAM.bk CAM.bk_injective h a b hab)
    (cellE_nodup ownerInfo ag G _ _ r _)).2 fun x => ?_
  rw [List.mem_map, mem_cellE]
  constructor
  · rintro ⟨x₁, hx₁, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_cellE (S := S.addLabel ι) ownerInfo (CAM.ag' ag y) G).1 hx₁
    refine ⟨(ownerInfo_mem_cls ag G hb _).2 (Ctx.back_labelΦ CAM.bk h (fun l _ => CAM.bk_label l)
      x₁ z ((ownerInfo_mem_cls (CAM.ag' ag y) G hx' x₁).1 h1)), ?_⟩
    have := reachP_back h hloc1 hT hc1 hq hqn hqb hrel _ x₁ h2
    rwa [CAM.Φ_combine] at this
  · rintro ⟨h1, h2⟩
    rw [← CAM.Φ_combine] at h2
    obtain ⟨x₁, hb₁, hl₁, hr₁⟩ := surj_back h hloc1 hT hc1 hq hqn hqb hrel _ x z hz
      ((ownerInfo_mem_cls ag G hb x).1 h1) h2
    exact ⟨x₁, (mem_cellE (S := S.addLabel ι) ownerInfo (CAM.ag' ag y) G).2
      ⟨(ownerInfo_mem_cls (CAM.ag' ag y) G hx' x₁).2 hl₁, hr₁⟩, hb₁⟩

include hc1 hq hqn hqb in
theorem cellE_perm_none (hloc : h.localPositions = [q]) {r : Res T} {r' : Res T'}
    (hrel : Ctx.RelResA CAM.RelR h r r') (π' τ' : Profile (S.addLabel ι)) :
    ((cellE ownerInfo (CAM.ag' ag y) G T' τ' π' r' q).map (h.back CAM.bk)).Perm
      (cellE ownerInfo ag G T (CAM.Φ y e τ') (CAM.Φ y e π') r (h.back CAM.bk q)) := by
  refine (List.perm_ext_iff_of_nodup ((cellE_nodup ownerInfo (CAM.ag' ag y) G τ' π' r' q).map
    fun a b hab => Ctx.back_injective CAM.bk CAM.bk_injective h a b hab)
    (cellE_nodup ownerInfo ag G _ _ r _)).2 fun x => ?_
  rw [List.mem_map, mem_cellE]
  constructor
  · rintro ⟨x₁, hx₁, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_cellE (S := S.addLabel ι) ownerInfo (CAM.ag' ag y) G).1 hx₁
    have hl := (ownerInfo_mem_cls (CAM.ag' ag y) G hqn x₁).1 h1
    have hx₁q : x₁ = q := by
      have := Ctx.mem_localPositions_of_label none (fun z => Option.some_ne_none z) h
        (fun l _ q₁ hq₁ => by
          cases l with
          | remove _ e₁ child₁ => exact CAM.loc e₁ child₁ q₁ hq₁) x₁ hl
      rw [hloc, List.mem_singleton] at this
      exact this
    subst hx₁q
    refine ⟨(ownerInfo_mem_cls ag G hqb _).2 hqb, ?_⟩
    have := (reachP_local_iff (e := e) h hc1 hq hqn hqb hrel _).1 h2
    rwa [CAM.Φ_combine] at this
  · rintro ⟨h1, h2⟩
    have hxl := (ownerInfo_mem_cls ag G hqb x).1 h1
    have hxq : x = h.back CAM.bk q := uniqY hc1 y rfl _ _ hxl hqb
    subst hxq
    rw [← CAM.Φ_combine] at h2
    exact ⟨q, (mem_cellE (S := S.addLabel ι) ownerInfo (CAM.ag' ag y) G).2
      ⟨(ownerInfo : InfoModel I (S.addLabel ι) O K).self_mem T' (CAM.ag' ag y) G q,
        (reachP_local_iff (e := e) h hc1 hq hqn hqb hrel _).2 h2⟩, rfl⟩

variable {ag G}

theorem cellE_nil_of_perm {x' : Path T'} {x : Path T} {τ' π' : Profile (S.addLabel ι)} {r' : Res T'}
    {τ π : Profile S} {r : Res T}
    (hp : ((cellE ownerInfo (CAM.ag' ag y) G T' τ' π' r' x').map (h.back CAM.bk)).Perm
      (cellE ownerInfo ag G T τ π r x)) :
    cellE ownerInfo (CAM.ag' ag y) G T' τ' π' r' x' = [] ↔ cellE ownerInfo ag G T τ π r x = [] := by
  constructor
  · intro h'
    rw [h', List.map_nil] at hp
    exact hp.symm.eq_nil
  · intro h'
    rw [h'] at hp
    exact List.map_eq_nil_iff.1 hp.eq_nil

theorem cellMass_of_perm {x' : Path T'} {x : Path T} {τ' π' : Profile (S.addLabel ι)} {r' : Res T'}
    {τ π : Profile S} {r : Res T}
    (hp : ((cellE ownerInfo (CAM.ag' ag y) G T' τ' π' r' x').map (h.back CAM.bk)).Perm
      (cellE ownerInfo ag G T τ π r x)) :
    cellMass ownerInfo (CAM.ag' ag y) G T' τ' π' r' x' = cellMass ownerInfo ag G T τ π r x := by
  unfold cellMass
  have e2 : (cellE ownerInfo (CAM.ag' ag y) G T' τ' π' r' x').map Path.prob =
      ((cellE ownerInfo (CAM.ag' ag y) G T' τ' π' r' x').map (h.back CAM.bk)).map Path.prob := by
    rw [List.map_map]
    exact List.map_congr_left fun x₁ _ => (back_prob h x₁).symm
  rw [e2, (hp.map _).sum_eq]

theorem cellLike_of_perm (ε : Event O) [DecidablePred ε] {x' : Path T'} {x : Path T}
    {τ' π' : Profile (S.addLabel ι)} {r' : Res T'} {τ π : Profile S} {r : Res T}
    (hp : ((cellE ownerInfo (CAM.ag' ag y) G T' τ' π' r' x').map (h.back CAM.bk)).Perm
      (cellE ownerInfo ag G T τ π r x)) (σ' : Profile (S.addLabel ι)) (σ : Profile S)
    (hl : ∀ x₁ : Path T', likeAt (CAM.ag' ag y) G ε σ' τ' T' r' x₁ =
      likeAt ag G ε σ τ T r (h.back CAM.bk x₁)) :
    cellLike ownerInfo (CAM.ag' ag y) G ε T' τ' π' r' x' σ' = cellLike ownerInfo ag G ε T τ π r x σ := by
  unfold cellLike
  rw [cellMass_of_perm h hp]
  congr 1
  have e1 : ((cellE ownerInfo (CAM.ag' ag y) G T' τ' π' r' x').map fun x₁ =>
      x₁.prob * likeAt (CAM.ag' ag y) G ε σ' τ' T' r' x₁) =
      ((cellE ownerInfo (CAM.ag' ag y) G T' τ' π' r' x').map (h.back CAM.bk)).map fun x₂ =>
        x₂.prob * likeAt ag G ε σ τ T r x₂ := by
    rw [List.map_map]
    exact List.map_congr_left fun x₁ _ => by
      show _ = (h.back CAM.bk x₁).prob * _
      rw [back_prob, hl x₁]
  rw [e1, (hp.map _).sum_eq]

end cells

/-! ### The terms of the new tree -/

section terms
variable {I : Type} [DecidableEq I] {ι : Ix} {ag : OwnerMap S I} {G : Group I} {ε : Event O}
  [DecidablePred ε] {y : S.Y} {e : S.Act y ≃ (Ix.opt ι).T} {T : GTree S O K}
  {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) (CAM ι) T T')

theorem lmax_const {α : Type} (f : α → K) {l : List α} {V : K} (hf : ∀ a ∈ l, f a = V)
    (hl : l ≠ [] ∨ V = 0) : lmax f l = V := by
  rcases eq_or_ne l [] with rfl | hne
  · rcases hl with hl | hl
    · exact absurd rfl hl
    · rw [hl]; rfl
  · exact le_antisymm (lmax_le f hne fun a ha => (hf a ha).le)
      (by obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hne; rw [← hf a ha]; exact le_lmax f ha)

/-- the bracket of the old tree, restricted, vanishes on an empty cell -/
theorem bracketR_nil {x : Path T} {τ h₀ : Profile S} {r : Res T}
    (hne : cellE ownerInfo ag G T τ h₀ r x = []) {zx : S.Y} (c : S.Act zx) :
    ((mR e fun σ => cellLike ownerInfo ag G ε T τ h₀ r x (Function.update σ zx c)) -
      mR e fun σ => cellLike ownerInfo ag G ε T τ h₀ r x σ) = 0 := by
  simp only [cellLike_eq_zero_of_nil ownerInfo ag G ε hne]
  unfold mR
  simp [pmin_const]

/-- **eodpsuw's term in the new tree** is the restricted bracket of the old tree -/
theorem riskZ_eodpsuw_Dec_back (hpgr : T.PerfectGroupRecall ag G) (τ' : Profile (S.addLabel ι))
    (r' : Res T') (x' : Path T') {zx : S.Y} (hxl : (h.back CAM.bk x').subtree.label? = some zx)
    (hzxG : ag zx ∈ G)
    (hperm : ∀ π', ((cellE ownerInfo (CAM.ag' ag y) G T' τ' π' r' x').map (h.back CAM.bk)).Perm
      (cellE ownerInfo ag G T (CAM.Φ y e τ') (CAM.Φ y e π') (h.resBk CAM.R r') (h.back CAM.bk x')))
    (hlike : ∀ (σ' : Profile (S.addLabel ι)) (x₁ : Path T'),
      likeAt (CAM.ag' ag y) G ε σ' τ' T' r' x₁ =
        likeAt ag G ε (CAM.Φ y e σ') (CAM.Φ y e τ') T (h.resBk CAM.R r') (h.back CAM.bk x₁))
    (h₀ : Profile S) (hh₀ : ∀ e ∈ (h.back CAM.bk x').gHist ag G, h₀ e.1 = e.2)
    (hh₀y : h₀ y ≠ e.symm none) {z' : (S.addLabel ι).Y} (c' : (S.addLabel ι).Act z') (c : S.Act zx)
    (hupd : ∀ σ', CAM.Φ y e (Function.update σ' z' c') = Function.update (CAM.Φ y e σ') zx c) :
    riskZ_eodpsuw_Dec ownerInfo (CAM.ag' ag y) G ε T' τ' r' x' z' c' =
      (mR e fun σ => cellLike ownerInfo ag G ε T (CAM.Φ y e τ') h₀ (h.resBk CAM.R r')
          (h.back CAM.bk x') (Function.update σ zx c)) -
        mR e fun σ => cellLike ownerInfo ag G ε T (CAM.Φ y e τ') h₀ (h.resBk CAM.R r')
          (h.back CAM.bk x') σ := by
  set C := cellLike ownerInfo ag G ε T (CAM.Φ y e τ') h₀ (h.resBk CAM.R r') (h.back CAM.bk x')
  have hlT : ∀ π' σ', cellLike ownerInfo (CAM.ag' ag y) G ε T' τ' π' r' x' σ' =
      cellLike ownerInfo ag G ε T (CAM.Φ y e τ') (CAM.Φ y e π') (h.resBk CAM.R r') (h.back CAM.bk x')
        (CAM.Φ y e σ') := fun π' σ' => cellLike_of_perm h ε (hperm π') σ' _ (hlike σ')
  have hF : ∀ π' ∈ pastsE ownerInfo (CAM.ag' ag y) G T' τ' r' x',
      ((pmin fun σ' => cellLike ownerInfo (CAM.ag' ag y) G ε T' τ' π' r' x' (Function.update σ' z' c')) -
        pmin fun σ' => cellLike ownerInfo (CAM.ag' ag y) G ε T' τ' π' r' x' σ') =
      (mR e fun σ => C (Function.update σ zx c)) - mR e C := by
    intro π' hπ'
    have hne := (mem_pastsE (S := S.addLabel ι) ownerInfo (CAM.ag' ag y) G).1 hπ'
    rw [Ne, cellE_nil_of_perm h (hperm π')] at hne
    have hC := (cellLike_eq_of_ne (ε := ε) hpgr hxl hzxG _ _ h₀ _ hh₀ hne).2
    simp only [hlT, hupd, hC]
    rfl
  obtain ⟨h'₀, hh'₀⟩ := CAM.exists_Φ_eq e hh₀y
  unfold riskZ_eodpsuw_Dec
  refine lmax_const _ hF ?_
  by_cases hne : cellE ownerInfo ag G T (CAM.Φ y e τ') h₀ (h.resBk CAM.R r') (h.back CAM.bk x') = []
  · exact Or.inr (bracketR_nil hne c)
  · refine Or.inl (List.ne_nil_of_mem (a := h'₀) ((mem_pastsE (S := S.addLabel ι) ownerInfo (CAM.ag' ag y) G).2 ?_))
    rw [Ne, cellE_nil_of_perm h (hperm h'₀), hh'₀]
    exact hne

/-- **eodksuw's term in the new tree**: the membership times the restricted bracket -/
theorem riskZ_eodksuw_Dec_back (hpgr : T.PerfectGroupRecall ag G) (τ' : Profile (S.addLabel ι))
    (r' : Res T') (x' : Path T') {zx : S.Y} (hxl : (h.back CAM.bk x').subtree.label? = some zx)
    (hzxG : ag zx ∈ G)
    (hperm : ∀ π', ((cellE ownerInfo (CAM.ag' ag y) G T' τ' π' r' x').map (h.back CAM.bk)).Perm
      (cellE ownerInfo ag G T (CAM.Φ y e τ') (CAM.Φ y e π') (h.resBk CAM.R r') (h.back CAM.bk x')))
    (hlike : ∀ (σ' : Profile (S.addLabel ι)) (x₁ : Path T'),
      likeAt (CAM.ag' ag y) G ε σ' τ' T' r' x₁ =
        likeAt ag G ε (CAM.Φ y e σ') (CAM.Φ y e τ') T (h.resBk CAM.R r') (h.back CAM.bk x₁))
    (hZ : zStar ownerInfo (CAM.ag' ag y) G T' x' = zStar ownerInfo ag G T (h.back CAM.bk x'))
    (h₀ : Profile S) (hh₀ : ∀ e ∈ (h.back CAM.bk x').gHist ag G, h₀ e.1 = e.2)
    (hh₀y : h₀ y ≠ e.symm none) {z' : (S.addLabel ι).Y} (c' : (S.addLabel ι).Act z') (c : S.Act zx)
    (hupd : ∀ σ', CAM.Φ y e (Function.update σ' z' c') = Function.update (CAM.Φ y e σ') zx c) :
    riskZ_eodksuw_Dec ownerInfo (CAM.ag' ag y) G ε T' τ' r' x' z' c' =
      membW ownerInfo ag G T (CAM.Φ y e τ') h₀ (h.resBk CAM.R r') (h.back CAM.bk x') *
      ((mR e fun σ => cellLike ownerInfo ag G ε T (CAM.Φ y e τ') h₀ (h.resBk CAM.R r')
          (h.back CAM.bk x') (Function.update σ zx c)) -
        mR e fun σ => cellLike ownerInfo ag G ε T (CAM.Φ y e τ') h₀ (h.resBk CAM.R r')
          (h.back CAM.bk x') σ) := by
  set C := cellLike ownerInfo ag G ε T (CAM.Φ y e τ') h₀ (h.resBk CAM.R r') (h.back CAM.bk x')
  set V := (mR e fun σ => C (Function.update σ zx c)) - mR e C with hV
  have hlT : ∀ π' σ', cellLike ownerInfo (CAM.ag' ag y) G ε T' τ' π' r' x' σ' =
      cellLike ownerInfo ag G ε T (CAM.Φ y e τ') (CAM.Φ y e π') (h.resBk CAM.R r') (h.back CAM.bk x')
        (CAM.Φ y e σ') := fun π' σ' => cellLike_of_perm h ε (hperm π') σ' _ (hlike σ')
  have hV0 : 0 ≤ V := by
    rw [hV, sub_nonneg]
    unfold mR
    refine le_pmin fun σ' => ?_
    have := pmin_le (fun σ' => C (CAM.Φ y e σ')) (Function.update σ' z' c')
    rwa [hupd] at this
  have hel : ∀ π', (membW ownerInfo (CAM.ag' ag y) G T' τ' π' r' x',
      shortW ownerInfo (CAM.ag' ag y) G ε T' τ' π' r' x' z' c') =
      if cellE ownerInfo ag G T (CAM.Φ y e τ') (CAM.Φ y e π') (h.resBk CAM.R r') (h.back CAM.bk x') = []
      then (0, 0) else (membW ownerInfo ag G T (CAM.Φ y e τ') h₀ (h.resBk CAM.R r') (h.back CAM.bk x'), V) := by
    intro π'
    split_ifs with hne
    · have hne' := (cellE_nil_of_perm h (hperm π')).2 hne
      have hm : cellMass ownerInfo (CAM.ag' ag y) G T' τ' π' r' x' = 0 := by simp [cellMass, hne']
      simp only [membW, shortW, hm, zero_div, cellLike_eq_zero_of_nil (S := S.addLabel ι) ownerInfo (CAM.ag' ag y) G ε hne']
      simp
    · obtain ⟨hc, hl⟩ := cellLike_eq_of_ne (ε := ε) hpgr hxl hzxG _ _ h₀ _ hh₀ hne
      simp only [membW, shortW, hZ, cellMass_of_perm h (hperm π'), hlT, hupd, hl]
      unfold cellMass
      rw [hc]
      rfl
  obtain ⟨h'₀, hh'₀⟩ := CAM.exists_Φ_eq e hh₀y
  unfold riskZ_eodksuw_Dec
  refine fuzzyMax_two (membW_nonneg ownerInfo ag G _ h₀ _ _) hV0 _ (fun pr hpr => ?_) ?_
  · obtain ⟨π', -, rfl⟩ := List.mem_map.1 hpr
    rw [hel π']
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · refine List.mem_map.2 ⟨h'₀, (S.addLabel ι).mem_allProfiles h'₀, ?_⟩
    rw [hel h'₀, hh'₀]
    split_ifs with hne
    · have hm : cellMass ownerInfo ag G T (CAM.Φ y e τ') h₀ (h.resBk CAM.R r') (h.back CAM.bk x') = 0 := by
        simp [cellMass, hne]
      simp only [membW, hm, zero_div, hV]
      rw [bracketR_nil hne c]
    · rfl

end terms

/-! ### `Z*` along the back map (for eodksuw) -/

section zstar
variable {I : Type} [DecidableEq I] {ι : Ix} {ag : OwnerMap S I} {G : Group I} {y : S.Y}
  {e : S.Act y ≃ (Ix.opt ι).T} {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}
  (h : Ctx (S.addLabelHom ι) (CAM ι) T T')

theorem sum_filter_le {α : Type} (l : List α) (P Q : α → Bool) (f : α → K) (hf : ∀ a, 0 ≤ f a)
    (hPQ : ∀ a ∈ l, P a = true → Q a = true) :
    ((l.filter P).map f).sum ≤ ((l.filter Q).map f).sum := by
  rw [sum_filter_eq_ite, sum_filter_eq_ite]
  refine List.sum_le_sum fun a ha => ?_
  by_cases hp : P a = true
  · rw [if_pos hp, if_pos (hPQ a ha hp)]
  · rw [if_neg hp]; split_ifs <;> simp [hf a]

/-- committing the past at the removed node to the path's action does not lose mass -/
theorem cellMass_le_update (hT : T.WF) (hpgr : T.PerfectGroupRecall ag G) (hy : ag y ∈ G)
    {x : Path T} {zx : S.Y} (hxl : x.subtree.label? = some zx) (hzxG : ag zx ∈ G) {b : S.Act y}
    (hby : ∀ c : S.Act y, (⟨y, c⟩ : Σ y : S.Y, S.Act y) ∈ x.gHist ag G → c = b)
    (τ hh : Profile S) (r : Res T) :
    cellMass ownerInfo ag G T τ hh r x ≤
      cellMass ownerInfo ag G T (Function.update τ y b) (Function.update hh y b) r x := by
  have hc : combine ag G (Function.update hh y b) (Function.update τ y b) =
      combine ag G (Function.update hh y b) τ := by
    funext u
    by_cases hu : u = y
    · subst hu; simp [combine, hy]
    · simp [combine, Function.update_of_ne hu]
  unfold cellMass cellE
  rw [hc]
  refine sum_filter_le _ _ _ _ (fun w => Path.prob_nonneg hT w) fun w hw hr => ?_
  have hwl : w.subtree.label? = some zx :=
    (ownerInfo_mem_cls ag G hxl w).1 (List.mem_dedup.1 hw)
  rw [reachP_combine_iff] at hr ⊢
  refine ⟨hr.1, fun e' he' => ?_⟩
  by_cases he1 : e'.1 = y
  · obtain ⟨u, c⟩ := e'
    simp only at he1
    subst he1
    have hcb := hby c (by rw [← hpgr w x zx hzxG hwl hxl]; exact he')
    subst hcb
    simp
  · rw [Function.update_of_ne he1]
    exact hr.2 e' he'

/-- `Z*` agrees at corresponding positions -/
theorem zStar_back (hT : T.WF) (hpgr : T.PerfectGroupRecall ag G) (hy : ag y ∈ G) (x' : Path T')
    {zx : S.Y} (hxl : (h.back CAM.bk x').subtree.label? = some zx) (hzxG : ag zx ∈ G)
    (hperm : ∀ (r : Res T) (r' : Res T'), Ctx.RelResA CAM.RelR h r r' → ∀ π' τ',
      ((cellE ownerInfo (CAM.ag' ag y) G T' τ' π' r' x').map (h.back CAM.bk)).Perm
        (cellE ownerInfo ag G T (CAM.Φ y e τ') (CAM.Φ y e π') r (h.back CAM.bk x')))
    {b : S.Act y} (hb0 : b ≠ e.symm none)
    (hby : ∀ c : S.Act y, (⟨y, c⟩ : Σ y : S.Y, S.Act y) ∈ (h.back CAM.bk x').gHist ag G → c = b) :
    zStar ownerInfo (CAM.ag' ag y) G T' x' = zStar ownerInfo ag G T (h.back CAM.bk x') := by
  apply le_antisymm
  · show (pmax fun τ' => rmax T' fun r' => pmax fun h' =>
      cellMass ownerInfo (CAM.ag' ag y) G T' τ' h' r' x') ≤ _
    refine pmax_le fun τ' => rmax_le fun r' => pmax_le fun h' => ?_
    rw [cellMass_of_perm h (hperm _ r' (Ctx.relResA_resBk CAM.R CAM.relR_bk h r') h' τ')]
    exact cellMass_le_zStar ownerInfo ag G _ _ _ _
  · show (pmax fun τ => rmax T fun r => pmax fun hh =>
      cellMass ownerInfo ag G T τ hh r (h.back CAM.bk x')) ≤ _
    refine pmax_le fun τ => rmax_le fun r => pmax_le fun hh => ?_
    refine (cellMass_le_update hT hpgr hy hxl hzxG hby τ hh r).trans ?_
    obtain ⟨τ'₁, hτ⟩ := CAM.exists_Φ_eq e (σ := Function.update τ y b) (by rw [Function.update_self]; exact hb0)
    obtain ⟨h'₁, hh'⟩ := CAM.exists_Φ_eq e (σ := Function.update hh y b) (by rw [Function.update_self]; exact hb0)
    have := cellMass_of_perm h (hperm r (h.resFwd CAM.R r) (Ctx.relResA_resFwd CAM.R CAM.relR_fwd h r) h'₁ τ'₁)
    rw [hτ, hh'] at this
    rw [← this]
    exact cellMass_le_zStar (ownerInfo : InfoModel I (S.addLabel ι) O K) (CAM.ag' ag y) G τ'₁ h'₁
      (h.resFwd CAM.R r) x'

end zstar

/-! ### The main comparison -/

section mainthm
variable {I : Type} [DecidableEq I] {ι : Ix} {y : S.Y} {e : S.Act y ≃ (Ix.opt ι).T}
  {child : S.Act y → GTree S O K}

/-- the step of the removed node on the path in the old tree -/
theorem back_prefix_loc : ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}
    (h : Ctx (S.addLabelHom ι) (CAM ι) T T'),
    (∀ {t t'} (l : CAM ι t t'), ⟨t, t', l⟩ ∈ h.locals →
      (⟨t, t', l⟩ : Σ t t', CAM ι t t') = ⟨_, _, CAM.remove y e child⟩) →
    ∀ (q : Path T'), q ∈ h.localPositions → ∀ (s' : Step q.subtree) (r₁ : Path s'.target),
      ∃ s : Step (h.back CAM.bk q).subtree, s.actAt = s'.actAt.map (CAM.actMap e) ∧
        (⟨h.back CAM.bk q, s⟩ : Σ x : Path T, Step x.subtree) ∈
          (h.back CAM.bk (q.append (.cons s' r₁))).prefixes
  | _, _, .outcome _, _, q, hq, _, _ => by simp [Ctx.localPositions] at hq
  | _, _, .here l, hloc1, q, hq, s', r₁ => by
      have := hloc1 l List.mem_cons_self
      cases this
      simp only [Ctx.localPositions, List.mem_singleton] at hq
      subst hq
      cases s' with
      | dec i => exact ⟨.dec (e.symm (some i)), rfl, List.mem_cons_self⟩
  | _, _, .decision z hc, hloc1, q, hq, s', r₁ => by
      obtain ⟨b, -, hq⟩ := List.mem_flatMap.1 hq
      obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.1 hq
      obtain ⟨s, hs, hm⟩ := back_prefix_loc (hc b)
        (fun l hl => hloc1 l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩)) q₁ hq₁ s' r₁
      exact ⟨s, hs, List.mem_cons_of_mem _ (List.mem_map_of_mem hm)⟩
  | _, _, .ambiguity κ hc, hloc1, q, hq, s', r₁ => by
      obtain ⟨i, -, hq⟩ := List.mem_flatMap.1 hq
      obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.1 hq
      obtain ⟨s, hs, hm⟩ := back_prefix_loc (hc i)
        (fun l hl => hloc1 l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩)) q₁ hq₁ s' r₁
      exact ⟨s, hs, List.mem_cons_of_mem _ (List.mem_map_of_mem hm)⟩
  | _, _, .chance κ p hc, hloc1, q, hq, s', r₁ => by
      obtain ⟨i, -, hq⟩ := List.mem_flatMap.1 hq
      obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.1 hq
      obtain ⟨s, hs, hm⟩ := back_prefix_loc (hc i)
        (fun l hl => hloc1 l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩)) q₁ hq₁ s' r₁
      exact ⟨s, hs, List.mem_cons_of_mem _ (List.mem_map_of_mem hm)⟩

theorem div_self_mul {m B : K} (h : m = 0 → B = 0) : m / m * B = B := by
  rcases eq_or_ne m 0 with h0 | h0
  · rw [h h0, mul_zero]
  · rw [div_self h0, one_mul]

variable {ag : OwnerMap S I} {G : Group I} {ε : Event O} [DecidablePred ε] {T : GTree S O K}
  {T' : GTree (S.addLabel ι) O K}

theorem bracket_nil {x : Path T} {τ h₀ : Profile S} {r : Res T}
    (hne : cellE ownerInfo ag G T τ h₀ r x = []) {zx : S.Y} (c : S.Act zx) :
    ((pmin fun σ => cellLike ownerInfo ag G ε T τ h₀ r x (Function.update σ zx c)) -
      pmin fun σ => cellLike ownerInfo ag G ε T τ h₀ r x σ) = 0 := by
  simp only [cellLike_eq_zero_of_nil ownerInfo ag G ε hne]
  simp [pmin_const]

theorem mass_zero_nil {x : Path T} {τ h₀ : Profile S} {r : Res T}
    (hm : cellMass ownerInfo ag G T τ h₀ r x = 0) : cellE ownerInfo ag G T τ h₀ r x = [] := by
  by_contra hne
  exact (cellMass_pos ownerInfo ag G hne).ne' hm

/-- **eodpsuw: the comparison for one scenario of the new tree** -/
theorem pathSum_eodpsuw_new_le (hT : T.WF) (hpgr : T.PerfectGroupRecall ag G) (hy : ag y ∈ G)
    (hc1 : T.countLabel y = 1) (h : Ctx (S.addLabelHom ι) (CAM ι) T T')
    (hloc1 : ∀ {t t'} (l : CAM ι t t'), ⟨t, t', l⟩ ∈ h.locals →
      (⟨t, t', l⟩ : Σ t t', CAM ι t t') = ⟨_, _, CAM.remove y e child⟩)
    {q : Path T'} (hloc : h.localPositions = [q])
    (hqs : q.subtree = .decision none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι))
    (hb : (h.back CAM.bk q).subtree = .decision y child)
    (r : Path q.subtree) (hr : r.subtree.isOutcome = true)
    (τ' : Profile (S.addLabel ι)) (r' : Res T') :
    pathSum (CAM.ag' ag y) G T' (riskZ_eodpsuw ownerInfo (CAM.ag' ag y) G ε T' τ' r') (q.append r) ≤
      Rb_eodpsuw ownerInfo ag G ε T (h.back CAM.bk (q.append r)) := by
  have hqm : q ∈ h.localPositions := hloc ▸ List.mem_singleton_self q
  have hqn : q.subtree.label? = some none := by rw [hqs]; rfl
  have hqb : (h.back CAM.bk q).subtree.label? = some y := by rw [hb]; rfl
  cases r with
  | here => rw [Path.subtree_here, hqs] at hr; simp [GTree.isOutcome] at hr
  | cons s' r₁ =>
  have hgq : q.subtree.isGdec (CAM.ag' ag y) G = true := by
    rw [isGdec_eq_of_label _ G hqn]; exact decide_eq_true hy
  obtain ⟨z₀, i, hs', hz₀, -⟩ := actAt_of_isGdec (CAM.ag' ag y) G hgq s'
  have hz₀n : z₀ = none := by rw [hqn] at hz₀; exact (Option.some.inj hz₀).symm
  subst hz₀n
  obtain ⟨sb, hsb', hmem⟩ := back_prefix_loc h hloc1 q hqm s' r₁
  have hsb : sb.actAt = some ⟨y, e.symm (some i)⟩ := by rw [hsb', hs']; rfl
  set p := h.back CAM.bk (q.append (.cons s' r₁)) with hp
  set h₀ := hist0 ag G T p
  have hh₀ : ∀ e ∈ p.gHist ag G, h₀ e.1 = e.2 := patch_hist hpgr p _
  have hentry : (⟨y, e.symm (some i)⟩ : Σ y : S.Y, S.Act y) ∈ p.gHist ag G :=
    (Path.gHist_of_mem_prefixes ag G p hmem).subset
      (List.mem_append_right _ (by rw [Step.gEntry_of_actAt ag G sb hsb, if_pos hy]; simp))
  have hh₀y : h₀ y ≠ e.symm none := by
    rw [hh₀ _ hentry]; exact fun he => Option.some_ne_none _ (e.symm.injective he)
  set τ := CAM.Φ y e τ'
  set ρ := h.resBk CAM.R r'
  have hrel : Ctx.RelResA CAM.RelR h ρ r' := Ctx.relResA_resBk CAM.R CAM.relR_bk h r'
  have hlike := likeAt_back ag G h hloc1 hT hc1 hqm hqn hqb ε hy r'
  -- the terms of the new tree are the restricted terms of the old tree
  have e1 : pathSum (CAM.ag' ag y) G T' (riskZ_eodpsuw ownerInfo (CAM.ag' ag y) G ε T' τ' r')
      (q.append (.cons s' r₁)) =
      pathSum ag G T (DlR ag G ε T τ h₀ ρ e fun x => cellMass ownerInfo ag G T τ h₀ ρ x) p := by
    refine pathSum_back_cam ag G e h hloc1 _ _ _ fun ⟨x1, x2⟩ hx hg s hs' hs => ?_
    obtain ⟨z', c', hx2, hxl', hz'G⟩ := actAt_of_isGdec (CAM.ag' ag y) G hg x2
    have hh₀x : ∀ e ∈ (h.back CAM.bk x1).gHist ag G, h₀ e.1 = e.2 := fun e he =>
      hh₀ e ((Path.gHist_of_mem_prefixes ag G p hs').subset (List.mem_append_left _ he))
    rw [riskZ_eodpsuw_eq_dec _ _ _ _ _ _ _ _ hx2]
    rw [hx2] at hs
    cases z' with
    | none =>
      have hx1q : x1 = q := by
        have := Ctx.mem_localPositions_of_label none (fun z => Option.some_ne_none z) h
          (fun l _ q₁ hq₁ => by
            cases l with
            | remove _ e₁ child₁ => exact CAM.loc e₁ child₁ q₁ hq₁) x1 hxl'
        rw [hloc, List.mem_singleton] at this
        exact this
      subst hx1q
      have hs2 : s.actAt = some ⟨y, e.symm (some c')⟩ := hs
      rw [DlR_eq hs2, riskZ_eodpsuw_Dec_back h hpgr τ' r' x1 hqb hy
        (fun π' => cellE_perm_none ag G h hc1 hqm hqn hqb hloc hrel π' τ') (fun σ' x₁ => hlike σ' τ' x₁) h₀ hh₀x hh₀y c'
        (e.symm (some c')) (fun σ' => CAM.Φ_update e σ' c')]
      exact (div_self_mul fun hm => bracketR_nil (mass_zero_nil hm) _).symm
    | some z =>
      have hz : z ≠ y := fun hzy => not_occ_some_y h hc1 hqm hqn hqb (hzy ▸ ⟨x1, hxl'⟩)
      have hxl := Ctx.back_labelΦ CAM.bk h (fun l _ => CAM.bk_label l) x1 z hxl'
      have hs2 : s.actAt = some ⟨z, c'⟩ := hs
      rw [DlR_eq hs2, riskZ_eodpsuw_Dec_back h hpgr τ' r' x1 hxl hz'G
        (fun π' => cellE_perm_some ag G h hloc1 hT hc1 hqm hqn hqb hrel x1 hxl' π' τ') (fun σ' x₁ => hlike σ' τ' x₁) h₀ hh₀x
        hh₀y c' c' (fun σ' => CAM.Φ_update_some e σ' hz c')]
      exact (div_self_mul fun hm => bracketR_nil (mass_zero_nil hm) _).symm
  -- the comparison in the old tree
  have e2 := pathSum_DlR_le (ε := ε) (τ := τ) (h₀ := h₀) (r := ρ) (e := e)
    (N := fun x => cellMass ownerInfo ag G T τ h₀ ρ x) hT hpgr hqb hy hc1 hsb hmem hh₀
    (fun x => le_rfl) (fun x w _ _ hx hw hz => cellMass_le_of_out ag G hT hx hw hz τ h₀ ρ)
  have e3 : pathSum ag G T (Dl ag G ε T τ h₀ ρ fun x => cellMass ownerInfo ag G T τ h₀ ρ x) p =
      pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T τ ρ) p := by
    refine pathSum_congr_prefixes ag G p fun x hx hg => ?_
    obtain ⟨z, c, hs, hxl, hzG⟩ := actAt_of_isGdec ag G hg x.2
    have hh₀x : ∀ e ∈ x.1.gHist ag G, h₀ e.1 = e.2 := fun e he =>
      hh₀ e ((Path.gHist_of_mem_prefixes ag G p hx).subset (List.mem_append_left _ he))
    rw [Dl_eq hs, riskZ_eodpsuw_eq_dec _ _ _ _ _ _ _ _ hs, riskZ_eodpsuw_Dec_pgr hpgr hxl hzG τ h₀ ρ hh₀x c]
    exact div_self_mul fun hm => bracket_nil (mass_zero_nil hm) _
  rw [e1]
  refine e2.trans (le_of_eq_of_le e3 ?_)
  exact (le_rmax (fun ρ => pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T τ ρ) p) ρ).trans
    (le_pmax (fun τ => rmax T fun ρ => pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T τ ρ) p) τ)

/-- **eodksuw: the comparison for one scenario of the new tree** -/
theorem pathSum_eodksuw_new_le (hT : T.WF) (hpgr : T.PerfectGroupRecall ag G) (hy : ag y ∈ G)
    (hc1 : T.countLabel y = 1) (h : Ctx (S.addLabelHom ι) (CAM ι) T T')
    (hloc1 : ∀ {t t'} (l : CAM ι t t'), ⟨t, t', l⟩ ∈ h.locals →
      (⟨t, t', l⟩ : Σ t t', CAM ι t t') = ⟨_, _, CAM.remove y e child⟩)
    {q : Path T'} (hloc : h.localPositions = [q])
    (hqs : q.subtree = .decision none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι))
    (hb : (h.back CAM.bk q).subtree = .decision y child)
    (r : Path q.subtree) (hr : r.subtree.isOutcome = true)
    (τ' : Profile (S.addLabel ι)) (r' : Res T') :
    pathSum (CAM.ag' ag y) G T' (riskZ_eodksuw ownerInfo (CAM.ag' ag y) G ε T' τ' r') (q.append r) ≤
      Rb_eodksuw ownerInfo ag G ε T (h.back CAM.bk (q.append r)) := by
  have hqm : q ∈ h.localPositions := hloc ▸ List.mem_singleton_self q
  have hqn : q.subtree.label? = some none := by rw [hqs]; rfl
  have hqb : (h.back CAM.bk q).subtree.label? = some y := by rw [hb]; rfl
  cases r with
  | here => rw [Path.subtree_here, hqs] at hr; simp [GTree.isOutcome] at hr
  | cons s' r₁ =>
  have hgq : q.subtree.isGdec (CAM.ag' ag y) G = true := by
    rw [isGdec_eq_of_label _ G hqn]; exact decide_eq_true hy
  obtain ⟨z₀, i, hs', hz₀, -⟩ := actAt_of_isGdec (CAM.ag' ag y) G hgq s'
  have hz₀n : z₀ = none := by rw [hqn] at hz₀; exact (Option.some.inj hz₀).symm
  subst hz₀n
  obtain ⟨sb, hsb', hmem⟩ := back_prefix_loc h hloc1 q hqm s' r₁
  have hsb : sb.actAt = some ⟨y, e.symm (some i)⟩ := by rw [hsb', hs']; rfl
  set p := h.back CAM.bk (q.append (.cons s' r₁)) with hp
  set h₀ := hist0 ag G T p
  have hh₀ : ∀ e ∈ p.gHist ag G, h₀ e.1 = e.2 := patch_hist hpgr p _
  have hentry : (⟨y, e.symm (some i)⟩ : Σ y : S.Y, S.Act y) ∈ p.gHist ag G :=
    (Path.gHist_of_mem_prefixes ag G p hmem).subset
      (List.mem_append_right _ (by rw [Step.gEntry_of_actAt ag G sb hsb, if_pos hy]; simp))
  have hh₀y : h₀ y ≠ e.symm none := by
    rw [hh₀ _ hentry]; exact fun he => Option.some_ne_none _ (e.symm.injective he)
  set τ := CAM.Φ y e τ'
  set ρ := h.resBk CAM.R r'
  have hrel : Ctx.RelResA CAM.RelR h ρ r' := Ctx.relResA_resBk CAM.R CAM.relR_bk h r'
  have hlike := likeAt_back ag G h hloc1 hT hc1 hqm hqn hqb ε hy r'
  -- the terms of the new tree are the restricted terms of the old tree
  have e1 : pathSum (CAM.ag' ag y) G T' (riskZ_eodksuw ownerInfo (CAM.ag' ag y) G ε T' τ' r')
      (q.append (.cons s' r₁)) =
      pathSum ag G T (DlR ag G ε T τ h₀ ρ e fun x => zStar ownerInfo ag G T x) p := by
    refine pathSum_back_cam ag G e h hloc1 _ _ _ fun ⟨x1, x2⟩ hx hg s hs' hs => ?_
    obtain ⟨z', c', hx2, hxl', hz'G⟩ := actAt_of_isGdec (CAM.ag' ag y) G hg x2
    have hh₀x : ∀ e ∈ (h.back CAM.bk x1).gHist ag G, h₀ e.1 = e.2 := fun e he =>
      hh₀ e ((Path.gHist_of_mem_prefixes ag G p hs').subset (List.mem_append_left _ he))
    have hby : ∀ c : S.Act y, (⟨y, c⟩ : Σ y : S.Y, S.Act y) ∈ (h.back CAM.bk x1).gHist ag G →
        c = e.symm (some i) := fun c hc => by
      have := pgr_entry_unique hpgr p
        ((Path.gHist_of_mem_prefixes ag G p hs').subset (List.mem_append_left _ hc)) hentry rfl
      exact eq_of_heq (Sigma.mk.inj this).2
    have hb0 : e.symm (some i) ≠ e.symm none := fun he => Option.some_ne_none _ (e.symm.injective he)
    rw [riskZ_eodksuw_eq_dec _ _ _ _ _ _ _ _ hx2]
    rw [hx2] at hs
    cases z' with
    | none =>
      have hx1q : x1 = q := by
        have := Ctx.mem_localPositions_of_label none (fun z => Option.some_ne_none z) h
          (fun l _ q₁ hq₁ => by
            cases l with
            | remove _ e₁ child₁ => exact CAM.loc e₁ child₁ q₁ hq₁) x1 hxl'
        rw [hloc, List.mem_singleton] at this
        exact this
      subst hx1q
      have hs2 : s.actAt = some ⟨y, e.symm (some c')⟩ := hs
      rw [DlR_eq hs2, riskZ_eodksuw_Dec_back h hpgr τ' r' x1 hqb hy
        (fun π' => cellE_perm_none ag G h hc1 hqm hqn hqb hloc hrel π' τ') (fun σ' x₁ => hlike σ' τ' x₁)
        (zStar_back h hT hpgr hy x1 hqb hy
          (fun r₀ r₀' hrel₀ π' τ'' => cellE_perm_none ag G h hc1 hqm hqn hqb hloc hrel₀ π' τ'') hb0 hby)
        h₀ hh₀x hh₀y c' (e.symm (some c')) (fun σ' => CAM.Φ_update e σ' c')]
      rfl
    | some z =>
      have hz : z ≠ y := fun hzy => not_occ_some_y h hc1 hqm hqn hqb (hzy ▸ ⟨x1, hxl'⟩)
      have hxl := Ctx.back_labelΦ CAM.bk h (fun l _ => CAM.bk_label l) x1 z hxl'
      have hs2 : s.actAt = some ⟨z, c'⟩ := hs
      rw [DlR_eq hs2, riskZ_eodksuw_Dec_back h hpgr τ' r' x1 hxl hz'G
        (fun π' => cellE_perm_some ag G h hloc1 hT hc1 hqm hqn hqb hrel x1 hxl' π' τ')
        (fun σ' x₁ => hlike σ' τ' x₁)
        (zStar_back h hT hpgr hy x1 hxl hz'G
          (fun r₀ r₀' hrel₀ π' τ'' => cellE_perm_some ag G h hloc1 hT hc1 hqm hqn hqb hrel₀ x1 hxl' π' τ'')
          hb0 hby)
        h₀ hh₀x hh₀y c' c' (fun σ' => CAM.Φ_update_some e σ' hz c')]
      rfl
  -- the comparison in the old tree
  have e2 := pathSum_DlR_le (ε := ε) (τ := τ) (h₀ := h₀) (r := ρ) (e := e)
    (N := fun x => zStar ownerInfo ag G T x) hT hpgr hqb hy hc1 hsb hmem hh₀
    (fun x => cellMass_le_zStar ownerInfo ag G τ h₀ ρ x)
    (fun x w _ _ hx hw hz => zStar_le_of_out ag G hT hx hw hz)
  have e3 : pathSum ag G T (Dl ag G ε T τ h₀ ρ fun x => zStar ownerInfo ag G T x) p =
      pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T τ ρ) p := by
    refine pathSum_congr_prefixes ag G p fun x hx hg => ?_
    obtain ⟨z, c, hs, hxl, hzG⟩ := actAt_of_isGdec ag G hg x.2
    have hh₀x : ∀ e ∈ x.1.gHist ag G, h₀ e.1 = e.2 := fun e he =>
      hh₀ e ((Path.gHist_of_mem_prefixes ag G p hx).subset (List.mem_append_left _ he))
    rw [Dl_eq hs, riskZ_eodksuw_eq_dec _ _ _ _ _ _ _ _ hs, riskZ_eodksuw_Dec_pgr hpgr hxl hzG τ h₀ ρ hh₀x c]
    rfl
  rw [e1]
  refine e2.trans (le_of_eq_of_le e3 ?_)
  exact (le_rmax (fun ρ => pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T τ ρ) p) ρ).trans
    (le_pmax (fun τ => rmax T fun ρ => pathSum ag G T (riskZ_eodksuw ownerInfo ag G ε T τ ρ) p) τ)

end mainthm

end RecallPAMpgr

open RecallPAMpgr

/-- **eodpsuw has (PAMpgr)** -/
theorem eodpsuw_PAMpgr : (eodpsuw (ownerInfos K)).PAMpgr := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hloc hy hc1 hpgr r hr
  show Rb_eodpsuw ownerInfo (CAM.ag' ag y) G ε T' (q.append r) ≤
    Rb_eodpsuw ownerInfo ag G ε T (h.back CAM.bk (q.append r))
  obtain ⟨x₀, hx₀, hx₀y⟩ := List.map_eq_singleton_iff.1 hlab
  obtain ⟨t, t', l, hl, hq, hb⟩ := Ctx.exists_of_mem_localPositions CAM.bk
    (fun l => by cases l; rfl) h q (hloc ▸ List.mem_singleton_self q)
  have hlx : (⟨t, t', l⟩ : Σ t t', CAM ι t t') = x₀ := by
    rw [hx₀] at hl
    exact List.mem_singleton.1 hl
  subst hlx
  cases l with
  | remove y₀ e child =>
    have hy₀ : y₀ = y := hx₀y
    subst hy₀
    have hloc1 : ∀ {t₁ t₁'} (l₁ : CAM ι t₁ t₁'), ⟨t₁, t₁', l₁⟩ ∈ h.locals →
        (⟨t₁, t₁', l₁⟩ : Σ t t', CAM ι t t') = ⟨_, _, CAM.remove y₀ e child⟩ := fun l₁ hl₁ => by
      rw [hx₀] at hl₁
      exact List.mem_singleton.1 hl₁
    exact pmax_le fun τ' => rmax_le fun r' =>
      pathSum_eodpsuw_new_le hT hpgr hy hc1 h hloc1 hloc hq hb r hr τ' r'


/-- **eodksuw has (PAMpgr)** -/
theorem eodksuw_PAMpgr : (eodksuw (ownerInfos K)).PAMpgr := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hloc hy hc1 hpgr r hr
  show Rb_eodksuw ownerInfo (CAM.ag' ag y) G ε T' (q.append r) ≤
    Rb_eodksuw ownerInfo ag G ε T (h.back CAM.bk (q.append r))
  obtain ⟨x₀, hx₀, hx₀y⟩ := List.map_eq_singleton_iff.1 hlab
  obtain ⟨t, t', l, hl, hq, hb⟩ := Ctx.exists_of_mem_localPositions CAM.bk
    (fun l => by cases l; rfl) h q (hloc ▸ List.mem_singleton_self q)
  have hlx : (⟨t, t', l⟩ : Σ t t', CAM ι t t') = x₀ := by
    rw [hx₀] at hl
    exact List.mem_singleton.1 hl
  subst hlx
  cases l with
  | remove y₀ e child =>
    have hy₀ : y₀ = y := hx₀y
    subst hy₀
    have hloc1 : ∀ {t₁ t₁'} (l₁ : CAM ι t₁ t₁'), ⟨t₁, t₁', l₁⟩ ∈ h.locals →
        (⟨t₁, t₁', l₁⟩ : Σ t t', CAM ι t t') = ⟨_, _, CAM.remove y₀ e child⟩ := fun l₁ hl₁ => by
      rw [hx₀] at hl₁
      exact List.mem_singleton.1 hl₁
    exact pmax_le fun τ' => rmax_le fun r' =>
      pathSum_eodksuw_new_le hT hpgr hy hc1 h hloc1 hloc hq hb r hr τ' r'

end Responsibility
