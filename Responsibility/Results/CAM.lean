import Responsibility.Results.AddLabel

set_option linter.unusedSectionVars false

/-!
# (CAM): current agency monotonicity

Removing an action from the current complete-information decision node of the group removes
strategies.  The paper argues that `Δγ`, `Δμ`, `Δω` cannot increase and that the forward
variants are monotone in them; this is right for `R_f^1`, `R_f^2`, `R_f^3` (proved below via
the transport along the label inclusion: the guaranteed and the minimax likelihood of the
node can only go up, the values of the remaining branches are unchanged, and the influence
is a maximum over fewer scenarios) but not for `R_f^4 = max_a (ρ_a − min_a' ρ_a')`, which is
*not* monotone in the risks: removing an action can lower the risk of another action (the
group has fewer alternatives to hedge with), which raises the negligence of the remaining
actions.  A three-action example with `R_f^4 = 2/5` before and `1` after the removal is
checked below.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section CAMpos
variable {ι : Ix} {y : S.Y}

/-- the agent assignment of the new tree -/
abbrev CAM.ag' (ag : OwnerMap S I) (y : S.Y) : Option S.Y → I := fun z => z.elim (ag y) ag

theorem CAM.hag (ag : OwnerMap S I) (y : S.Y) : ∀ z, CAM.ag' ag y (some z) = ag z := fun _ => rfl

/-- the profile transport: action `i` at the new node is action `e.symm (some i)` at the old -/
def CAM.Φ (y : S.Y) (e : S.Act y ≃ (Ix.opt ι).T) (σ' : Profile (S.addLabel ι)) : Profile S :=
  Function.update (Profile.pullA σ') y (e.symm (some (σ' none)))

theorem CAM.Φ_of_ne {e : S.Act y ≃ (Ix.opt ι).T} (σ' : Profile (S.addLabel ι)) {z : S.Y}
    (hz : z ≠ y) : CAM.Φ y e σ' z = σ' (some z) := by
  unfold CAM.Φ
  rw [Function.update_of_ne hz]
  rfl

theorem CAM.Φ_self {e : S.Act y ≃ (Ix.opt ι).T} (σ' : Profile (S.addLabel ι)) :
    CAM.Φ y e σ' y = e.symm (some (σ' none)) := by
  unfold CAM.Φ
  rw [Function.update_self]

variable (e : S.Act y ≃ (Ix.opt ι).T) (child : S.Act y → GTree S O K)

/-- the resolution of the old node induced by one of the new node (the removed branch gets
the default resolution) -/
def CAM.res
    (r' : Res (GTree.decision none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι))) :
    Res (GTree.decision y child) :=
  (e.symm.piCongrLeft fun a => Res (child a)) fun o =>
    Option.rec (motive := fun o => Res (child (e.symm o))) (Res.default _)
      (fun j => (r' j).relabelBackA) o

theorem CAM.res_spec
    (r' : Res (GTree.decision none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)))
    (j : ι.T) : CAM.res e child r' (e.symm (some j)) = (r' j).relabelBackA :=
  Equiv.piCongrLeft_apply_apply (P := fun a => Res (child a)) (e := e.symm)
    (fun o => Option.rec (motive := fun o => Res (child (e.symm o))) (Res.default _)
      (fun j => (r' j).relabelBackA) o) (some j)

/-- positions with the new label inside the rewritten node: only its root -/
theorem CAM.loc : ∀ q : Path (GTree.decision none fun i =>
      (child (e.symm (some i))).relabel (S.addLabelHom ι)),
    q.subtree.label? = some none → q = .here
  | .here, _ => rfl
  | .cons (.dec i) q, hq => (Path.label_relabel_ne_none q hq).elim

variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem CAM.root (hy : ag y ∈ G) (hc : ∀ a z, Occ z (child a) → z ≠ y) :
    DomΦ ag (CAM.ag' ag y) G ε (CAM.Φ y e) (GTree.decision y child)
      (GTree.decision none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)) := by
  intro τ' r'
  refine ⟨CAM.res e child r', fun σ' => ?_⟩
  simp only [like]
  rw [if_pos (show CAM.ag' ag y none ∈ G from hy), if_pos hy, CAM.Φ_self, CAM.res_spec]
  rw [like_relabelBackA ag (CAM.ag' ag y) G ε (CAM.hag ag y) σ' τ' _ (r' (σ' none))]
  exact like_congr_labels ag G ε _
    (fun z hz => ⟨(CAM.Φ_of_ne σ' (hc _ z hz)).symm, (CAM.Φ_of_ne τ' (hc _ z hz)).symm⟩) _

theorem CAM.root'' (hy : ag y ∈ G) (hc : ∀ a z, Occ z (child a) → z ≠ y) :
    DomΦ'' ag (CAM.ag' ag y) G ε (CAM.Φ y e) (GTree.decision y child)
      (GTree.decision none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)) := by
  intro σ' τ r
  refine ⟨Profile.liftA τ ι.default, fun i => (r (e.symm (some i))).relabelA, ?_⟩
  simp only [like]
  rw [if_pos (show CAM.ag' ag y none ∈ G from hy), if_pos hy, CAM.Φ_self]
  rw [like_relabelA ag (CAM.ag' ag y) G ε (CAM.hag ag y) σ' _ _ (r (e.symm (some (σ' none))))]
  exact like_congr_labels ag G ε _ (fun z hz => ⟨(CAM.Φ_of_ne σ' (hc _ z hz)).symm, rfl⟩) _

variable {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}

/-- the data of the unique local step of a (CAM) derivation -/
theorem CAM.setup (h : Ctx (S.addLabelHom ι) (CAM ι) T T') (q : Path T')
    (hlab : h.locals.map (fun l => l.2.2.label) = [y]) (hloc : h.localPositions = [q]) :
    ∃ (e : S.Act y ≃ (Ix.opt ι).T) (child : S.Act y → GTree S O K),
      q.subtree = .decision none (fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)) ∧
        (h.back CAM.bk q).subtree = .decision y child := by
  obtain ⟨t, t', l, hl, e1, e2⟩ := Ctx.exists_of_mem_localPositions CAM.bk
    (fun l => by cases l; rfl) h q (hloc ▸ List.mem_singleton_self q)
  have hy₀ : l.label = y := by
    have : l.label ∈ h.locals.map (fun l => l.2.2.label) :=
      List.mem_map.2 ⟨⟨t, t', l⟩, hl, rfl⟩
    rw [hlab, List.mem_singleton] at this
    exact this
  cases l with
  | remove y₀ e child =>
    simp only [CAM.label] at hy₀
    subst hy₀
    exact ⟨e, child, e1, e2⟩

/-- the class of the rewritten node in the new tree is a singleton -/
theorem CAM.cls_new (h : Ctx (S.addLabelHom ι) (CAM ι) T T') (q : Path T')
    (hloc : h.localPositions = [q]) (hq : q.subtree.label? = some none) :
    ∀ q' ∈ (ownerInfo : InfoModel I (S.addLabel ι) O K).cls T' (CAM.ag' ag y) G q, q' = q :=
  fun q' hq' => by
    have := Ctx.mem_localPositions_of_label none (fun z => Option.some_ne_none z) h
      (fun l _ q₁ hq₁ => by
        cases l with
        | remove y₀ e child => exact CAM.loc e child q₁ hq₁)
      q' ((ownerInfo_mem_cls (CAM.ag' ag y) G hq q').1 hq')
    rw [hloc, List.mem_singleton] at this
    exact this

end CAMpos

theorem clbodm_CAM : (clbodm K).CAM := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hloc hy hc1
  exact le_rfl

theorem lbods_CAM : (lbods K).CAM := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hloc hy hc1
  obtain ⟨e, child, hq, hb⟩ := CAM.setup h q hlab hloc
  have hfresh : ∀ a z, Occ z (child a) → z ≠ y := fun a z hz hzy => by
    subst hzy
    have hwf := hT.subtree (h.back CAM.bk q)
    rw [hb] at hwf
    exact (occ_iff_countLabel_ne_zero _ _).1 hz (hwf.countLabel_child a)
  have hd := CAM.root e child ag G ε hy hfresh
  show Rf_lbods (CAM.ag' ag y) G ε T' q ≤ Rf_lbods ag G ε T (h.back CAM.bk q)
  unfold Rf_lbods
  choose sT' hsT' using fun i : ι.T =>
    GTree.exists_step_of_label (t := q.subtree) (y := none) (by rw [hq]; rfl) i
  rw [stepMax_eq_lmax_act' _ q (fun i => dgamma (CAM.ag' ag y) G ε T' q (sT' i)) (by rw [hq]; rfl)
    (fun s i hs => congrArg _ (Step.eq_of_actAt_some hs (hsT' i)))]
  refine lmax_le _ (Ix.elems_ne_nil _) fun i _ => ?_
  obtain ⟨s, hs⟩ := GTree.exists_step_of_label (t := (h.back CAM.bk q).subtree) (y := y)
    (by rw [hb]; rfl) (e.symm (some i))
  refine le_trans ?_ (le_lmax _ (Step.mem_all s))
  unfold dgamma dgammaT
  rw [Step.target_eq_of_actAt hq (sT' i) (hsT' i), Step.target_eq_of_actAt hb s hs, hq, hb,
    gammaT_eq_of_domΦ ag (CAM.ag' ag y) G ε Profile.pullA_surj
      (DomΦ.relabel (CAM.hag ag y) _ fun _ _ _ => rfl) (DomΦ'.relabel (CAM.hag ag y) _ fun _ _ _ => rfl)]
  exact sub_le_sub_left (gammaT_le_of_domΦ hd) _

theorem quwods_CAM : (quwods (ownerInfos K)).CAM := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hloc hy hc1
  obtain ⟨e, child, hq, hb⟩ := CAM.setup h q hlab hloc
  have hfresh : ∀ a z, Occ z (child a) → z ≠ y := fun a z hz hzy => by
    subst hzy
    have hwf := hT.subtree (h.back CAM.bk q)
    rw [hb] at hwf
    exact (occ_iff_countLabel_ne_zero _ _).1 hz (hwf.countLabel_child a)
  have hd'' := CAM.root'' e child ag G ε hy hfresh
  have hs' := CAM.cls_new (y := y) ag G h q hloc (by rw [hq]; rfl)
  have hsT : ∀ q₁ ∈ (ownerInfo : InfoModel I S O K).cls T ag G (h.back CAM.bk q), q₁ = h.back CAM.bk q :=
    ownerInfo_cls_singleton ag G (UniqM.of_countLabel fun z hz => by subst hz; exact hc1.le)
      (by rw [hb]; rfl) rfl
  show Rf_quwods ownerInfo (CAM.ag' ag y) G ε T' q ≤ Rf_quwods ownerInfo ag G ε T (h.back CAM.bk q)
  unfold Rf_quwods
  choose sT' hsT' using fun i : ι.T =>
    GTree.exists_step_of_label (t := q.subtree) (y := none) (by rw [hq]; rfl) i
  rw [stepMax_eq_lmax_act' _ q (fun i => dmu ownerInfo (CAM.ag' ag y) G ε T' q (sT' i))
    (by rw [hq]; rfl) (fun s i hs => congrArg _ (Step.eq_of_actAt_some hs (hsT' i)))]
  refine lmax_le _ (Ix.elems_ne_nil _) fun i _ => ?_
  obtain ⟨s, hs⟩ := GTree.exists_step_of_label (t := (h.back CAM.bk q).subtree) (y := y)
    (by rw [hb]; rfl) (e.symm (some i))
  refine le_trans ?_ (le_lmax _ (Step.mem_all s))
  unfold dmu muAct
  rw [hsT' i, hs]
  simp only
  rw [muActDec_eq_mmT (CAM.ag' ag y) G ε hT' q hs' hq hy i, mu_eq_mmT (CAM.ag' ag y) G ε q hs',
    muActDec_eq_mmT ag G ε hT _ hsT hb hy (e.symm (some i)), mu_eq_mmT ag G ε _ hsT, hq, hb,
    mmT_eq_of_domΦ Profile.pullA_surj (DomΦ.relabel (CAM.hag ag y) _ fun _ _ _ => rfl)
      (DomΦ'.relabel (CAM.hag ag y) _ fun _ _ _ => rfl)]
  exact sub_le_sub_left (mmT_le_of_domΦ'' hd'') _

theorem odquws_CAM : (odquws (ownerInfos K)).CAM := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hloc hy hc1
  obtain ⟨e, child, hq, hb⟩ := CAM.setup h q hlab hloc
  have hfresh : ∀ a z, Occ z (child a) → z ≠ y := fun a z hz hzy => by
    subst hzy
    have hwf := hT.subtree (h.back CAM.bk q)
    rw [hb] at hwf
    exact (occ_iff_countLabel_ne_zero _ _).1 hz (hwf.countLabel_child a)
  have hd := CAM.root e child ag G ε hy hfresh
  have hs' := CAM.cls_new (y := y) ag G h q hloc (by rw [hq]; rfl)
  show Rf_odquws ownerInfo (CAM.ag' ag y) G ε T' q ≤ Rf_odquws ownerInfo ag G ε T (h.back CAM.bk q)
  unfold Rf_odquws
  exact influence_le_of_clsSimΦ (clsSimΦ_of_singleton hs' (by rw [hq, hb]; exact hd))

/-! ### The counterexample for variant 4 -/

namespace Examples.CAMfail

/-- one label with three actions -/
abbrev Sg : Sig where
  Y := Fin 1
  ys := [0]
  mem_ys := fun y => by fin_cases y; simp
  act := fun _ => .fin 2

def ag : Fin 1 → Unit := fun _ => ()
def ε : Fin 2 → Prop := fun o => o = 1
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 1))

/-- action `0` (to be removed): ambiguity between bad and good; action `1`: bad; action `2`:
ambiguity between a chance node (bad with probability 3/5) and good -/
def child : Fin 3 → GTree Sg (Fin 2) K
  | 0 => .ambiguity (.fin 1) fun k => Fin.cases (.outcome 1) (fun _ => .outcome 0) k
  | 1 => .outcome 1
  | 2 => .ambiguity (.fin 1) fun k => Fin.cases
      (.chance (.fin 1) (fun i => Fin.cases (3/5) (fun _ => 2/5) i) fun i =>
        Fin.cases (.outcome 1) (fun _ => .outcome 0) i)
      (fun _ => .outcome 0) k

abbrev T : GTree Sg (Fin 2) K := .decision 0 child

/-- the bijection singling out action `0` as the one to remove -/
def e : Sg.Act 0 ≃ (Ix.opt (.fin 1)).T := finSuccEquiv 2

abbrev T' : GTree (Sg.addLabel (.fin 1)) (Fin 2) K :=
  .decision none fun i => (child (e.symm (some i))).relabel (Sg.addLabelHom (.fin 1))

def l : CAM (.fin 1) (T (K := K)) T' := CAM.remove (S := Sg) (0 : Fin 1) e child

def h : Ctx (Sg.addLabelHom (.fin 1)) (CAM (.fin 1)) (T (K := K)) T' := .here l

def ag' : Option (Fin 1) → Unit := fun _ => ()

theorem wf : (T (K := ℚ)).WF := by decide +kernel
theorem wf' : (T' (K := ℚ)).WF := by decide +kernel

theorem Rf_odquwns_T : (Rf_odquwns (K := ℚ)) ownerInfo ag {()} ε T (h.back CAM.bk .here) = 2/5 := by decide +kernel
theorem Rf_odquwns_T' : (Rf_odquwns (K := ℚ)) ownerInfo ag' {()} ε T' .here = 1 := by decide +kernel

end Examples.CAMfail

open Examples.CAMfail in
/-- variant 4 violates (CAM), contrary to Proposition 2 of the paper -/
theorem odquwns_not_CAM : ¬ (odquwns (ownerInfos ℚ)).CAM := by
  intro hax
  have := hax Sg (.fin 1) ag 0 wf wf' h ε {()} .here rfl rfl (Finset.mem_singleton_self _) rfl
  have h1 : (Rf_odquwns (K := ℚ)) ownerInfo (fun z : Option (Fin 1) => z.elim (ag 0) ag) {()} ε T' .here ≤
      (Rf_odquwns (K := ℚ)) ownerInfo ag {()} ε T (h.back CAM.bk .here) := this
  rw [show (fun z : Option (Fin 1) => z.elim (ag 0) ag) = ag' from rfl, Rf_odquwns_T', Rf_odquwns_T] at h1
  norm_num at h1

end Responsibility
