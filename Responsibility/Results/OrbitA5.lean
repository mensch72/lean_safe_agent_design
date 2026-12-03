import Responsibility.Results.RecallPAM
import Responsibility.Results.OrbitB_Bound
import Responsibility.Results.RecallDom

/-!
# (PAM) for variant 6 under complete information for the group's labels with two actions

`odrsuw_PAMci` (`Results/RecallPAM.lean`) asks that every label of the tree occur at most once.
The orbit moves of variant 10 insert single-action decision nodes ((IST) read backwards), which
may repeat a label; such nodes carry no risk and do not change the least attainable likelihood.
Here the hypothesis is weakened to: every label of the group with at least two actions occurs at
most once (`OrbitB.CIm`).  The proof is the one of `odrsuw_PAMci` with the uniqueness of all labels
replaced by the uniqueness of these labels (`MM`): at a chance node the group's choices at the
other labels are forced (one action) or irrelevant (outside the group), so the per-branch optimal
profiles still combine (`exists_combineM`, `wZ_chanceM`); the path sum is the cut sum of the
increases of the least attainable likelihood by `OrbitB.riskZ_odrsuw_eq_tel`.

Result: `odrsuw_PAMcim`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {S : Sig} {O : Type}

/-- the labels of the group with at least two actions -/
def MM {I : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I) (G : Group I) : S.Y → Prop :=
  fun z => ag z ∈ G ∧ 2 ≤ (S.act z).elems.length

theorem Ix.eq_of_length_le_one' {ι : Ix} (h : ι.elems.length ≤ 1) (a b : ι.T) : a = b := by
  have ha := Ix.mem_elems ι a
  have hb := Ix.mem_elems ι b
  match hl : ι.elems, h, ha, hb with
  | [], _, ha, _ => simp at ha
  | [x], _, ha, hb =>
    rw [List.mem_singleton] at ha hb
    rw [ha, hb]
  | _ :: _ :: _, h, _, _ => simp at h

section combine
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem exists_combineM {κ : Type} (child : κ → GTree S O K)
    (hdisj : ∀ i j z, MM ag G z → Occ z (child i) → Occ z (child j) → i = j) (σ : κ → Profile S) :
    ∃ σ₀ : Profile S, ∀ i z, MM ag G z → Occ z (child i) → σ₀ z = σ i z := by
  classical
  refine ⟨fun z => if h : ∃ i, Occ z (child i) then σ h.choose z else (S.act z).default, ?_⟩
  intro i z hz hi
  dsimp only
  split
  · rename_i h
    rw [hdisj _ _ _ hz h.choose_spec hi]
  · rename_i h
    exact absurd ⟨i, hi⟩ h

theorem like_congr_MM {σ σ' : Profile S} (τ : Profile S) (t : GTree S O K)
    (h : ∀ z, MM ag G z → Occ z t → σ z = σ' z) (r : Res t) :
    like ag G ε σ τ t r = like ag G ε σ' τ t r := by
  refine like_congr_occ (ag := ag) (ε := ε) G τ t (fun x z hx hz => ?_) r
  by_cases hl : 2 ≤ (S.act z).elems.length
  · exact h z ⟨hz, hl⟩ ⟨x, hx⟩
  · exact Ix.eq_of_length_le_one' (by omega) _ _

theorem UniqM.disj_chanceM {κ : Ix} {p : κ.T → K} {child : κ.T → GTree S O K}
    (hU : UniqM (MM ag G) (GTree.chance κ p child)) :
    ∀ i j z, MM ag G z → Occ z (child i) → Occ z (child j) → i = j := by
  rintro i j z hz ⟨q, hq⟩ ⟨q', hq'⟩
  have h := hU z hz (.cons (.chn i) q) (.cons (.chn j) q') hq hq'
  have h1 := (Path.cons.inj h).1
  injection h1 with _ _ _ h2
  try exact h2

variable (τ : Profile S)

theorem wZ_chanceM {κ : Ix} {p : κ.T → K} {child : κ.T → GTree S O K} (hp : ∀ i, 0 ≤ p i)
    (hdisj : ∀ i j z, MM ag G z → Occ z (child i) → Occ z (child j) → i = j)
    (ρ : Res (.chance κ p child)) :
    wZ ag G ε τ (.chance κ p child) ρ = (κ.elems.map fun i => p i * wZ ag G ε τ (child i) (ρ i)).sum := by
  apply le_antisymm
  · have hex : ∀ i, ∃ σ, wZ ag G ε τ (child i) (ρ i) = like ag G ε σ τ (child i) (ρ i) := fun i =>
      exists_pmin_eq fun σ => like ag G ε σ τ (child i) (ρ i)
    choose σ hσ using hex
    obtain ⟨σ₀, hσ₀⟩ := exists_combineM ag G child hdisj σ
    refine (pmin_le _ σ₀).trans (le_of_eq ?_)
    show (κ.elems.map fun i => p i * like ag G ε σ₀ τ (child i) (ρ i)).sum = _
    congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [hσ i, like_congr_MM ag G ε τ (child i) (fun z hz ho => hσ₀ i z hz ho)]
  · refine le_pmin fun σ => ?_
    show _ ≤ (κ.elems.map fun i => p i * like ag G ε σ τ (child i) (ρ i)).sum
    exact List.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pmin_le _ σ) (hp i)

end combine

section main
variable {I : Type} [DecidableEq I] {ι : Ix} {ag : OwnerMap S I} {y : S.Y} {G : Group I}
  {ε : Event O} [DecidablePred ε]

/-- a chance node above the rewritten node -/
theorem CAM.pgoal_chnM (τ') {κ : Ix} {pr : κ.T → K} {child : κ.T → GTree S O K}
    {child' : κ.T → GTree (S.addLabel ι) O K}
    (hc : ∀ j, Ctx (S.addLabelHom ι) (CAM ι) (child j) (child' j))
    (hwf : (GTree.chance κ pr child).WF) (hwf' : (GTree.chance κ pr child').WF)
    (hU : UniqM (MM ag G) (GTree.chance κ pr child)) (hU' : UniqM (MM (CAM.ag' ag y) G) (GTree.chance κ pr child'))
    (ρ' : Res (GTree.chance κ pr child')) (i : κ.T) (p'' : Path (Step.chn (p := pr) (child := child') i).target)
    (hoth : ∀ j, j ≠ i → wZ (CAM.ag' ag y) G ε τ' (child' j) (ρ' j) =
          wZ ag G ε (Profile.pullA τ') (child j) ((hc j).resBk CAM.R (ρ' j)))
    (ih : CAM.PGoal ag y G ε τ' (hc i) (ρ' i) p'') :
    CAM.PGoal ag y G ε τ' (.chance κ pr hc) ρ' (.cons (.chn i) p'') := by
  unfold CAM.PGoal at ih ⊢
  have hres : (Ctx.chance κ pr hc : Ctx (S.addLabelHom ι) (CAM ι) _ _).resBk CAM.R ρ' =
      fun j => (hc j).resBk CAM.R (ρ' j) := rfl
  have hback : (Ctx.chance κ pr hc : Ctx (S.addLabelHom ι) (CAM ι) _ _).back CAM.bk (.cons (.chn i) p'') =
      Path.cons (t := .chance κ pr child) (.chn i) ((hc i).back CAM.bk p'') := rfl
  rw [hres, hback]
  erw [zSum_chn, zSum_chn]
  have hT := wZ_chanceM ag G ε (Profile.pullA τ') hwf.chance.1 hU.disj_chanceM
    (fun j => (hc j).resBk CAM.R (ρ' j))
  have hT' := wZ_chanceM (CAM.ag' ag y) G ε τ' hwf'.chance.1 hU'.disj_chanceM ρ'
  have hspec : (κ.elems.map fun j => pr j * wZ ag G ε (Profile.pullA τ') (child j) ((hc j).resBk CAM.R (ρ' j))).sum ≤ (κ.elems.map fun j => pr j * wZ (CAM.ag' ag y) G ε τ' (child' j) (ρ' j)).sum ∧ (κ.elems.map fun j => pr j * wZ (CAM.ag' ag y) G ε τ' (child' j) (ρ' j)).sum - (κ.elems.map fun j => pr j * wZ ag G ε (Profile.pullA τ') (child j) ((hc j).resBk CAM.R (ρ' j))).sum ≤
      wZ (CAM.ag' ag y) G ε τ' (child' i) (ρ' i) -
        wZ ag G ε (Profile.pullA τ') (child i) ((hc i).resBk CAM.R (ρ' i)) :=
    sum_mul_sub_le (Ix.mem_elems _ i) (fun j _ => hwf.chance.1 j) hwf.chance.2.1
      (fun j _ hj => hoth j hj) ih.1
  rw [← hT, ← hT'] at hspec
  refine ⟨hspec.1, ?_⟩
  by_cases hpi : 0 < pr i
  · rw [if_pos hpi, if_pos hpi]
    have := ih.2
    have := hspec.2
    linarith
  · rw [if_neg hpi, if_neg hpi]
    have hp0 : pr i = 0 := le_antisymm (not_lt.1 hpi) (hwf.chance.1 i)
    have e : wZ (CAM.ag' ag y) G ε τ' (.chance κ pr child') ρ' =
        wZ ag G ε (Profile.pullA τ') (.chance κ pr child) (fun j => (hc j).resBk CAM.R (ρ' j)) := by
      rw [hT, hT']
      congr 1
      refine List.map_congr_left fun j _ => ?_
      by_cases hj : j = i
      · subst hj; rw [hp0, zero_mul, zero_mul]
      · rw [hoth j hj]
    rw [e]
    simp



/-- **the scenario version of `CAM.pathSumV_le`**: along a path through the rewritten node to
an outcome, in the scenario `(τ', ρ')` of the new tree and the matching scenario of the old
tree, the least attainable likelihood at the root does not decrease, and the new cut sum minus
the old one is at most the decrease of the root value -/
theorem CAM.zSum_leM (hy : ag y ∈ G) (τ' : Profile (S.addLabel ι)) :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) (CAM ι) T T'),
      (∀ {t t'} (l : CAM ι t t'), ⟨t, t', l⟩ ∈ h.locals → l.label = y) →
      T.WF → T'.WF → UniqM (MM ag G) T → UniqM (MM (CAM.ag' ag y) G) T' →
      h.localPositions ≠ [] → ∀ (ρ' : Res T') (p' : Path T'), p'.subtree.isOutcome = true →
      (∀ q ∈ h.localPositions, ∃ r, p' = q.append r) →
        CAM.PGoal ag y G ε τ' h ρ' p'
  | _, _, .outcome _, _, _, _, _, _, hne, _, _, _, _ => absurd rfl hne
  | _, _, .here (.remove y' e child), _, _, _, _, _, _, _, .here, hp, _ => by cases hp
  | _, _, .here (.remove y' e child), hlab, hwf, hwf', _, _, _, ρ', .cons (.dec i) r', _, _ => by
      have hy' : y' = y := hlab (.remove y' e child) List.mem_cons_self
      subst hy'
      exact CAM.pgoal_local hy τ' e hwf hwf' ρ' i r'
  | _, _, .decision _ _, _, _, _, _, _, _, _, .here, hp, _ => by cases hp
  | _, _, @Ctx.decision _ _ _ _ _ _ z child child' hc, hlab, hwf, hwf', hU, hU', hne, ρ',
      .cons (.dec b) p'', hp, hall => by
      have hag := CAM.hag ag y
      have hall_b : ∀ q ∈ (hc b).localPositions, ∃ r, p'' = q.append r := by
        intro q hq
        obtain ⟨r, hr⟩ := hall (.cons (.dec b) q)
          (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, List.mem_map.2 ⟨q, hq, rfl⟩⟩)
        have hr' := hr.trans
          (Path.cons_append (t := .decision ((S.addLabelHom ι).f z) child') (.dec b) q r)
        exact ⟨r, eq_of_heq (Path.cons.inj hr').2⟩
      have hnil : ∀ a, a ≠ b → (hc a).localPositions = [] := by
        intro a hab
        rw [List.eq_nil_iff_forall_not_mem]
        intro q hq
        obtain ⟨r, hr⟩ := hall (.cons (.dec a) q)
          (List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, List.mem_map.2 ⟨q, hq, rfl⟩⟩)
        have hr' := hr.trans
          (Path.cons_append (t := .decision ((S.addLabelHom ι).f z) child') (.dec a) q r)
        have := (Path.cons.inj hr').1
        injection this with _ _ hb
        exact hab hb.symm
      have hne_b : (hc b).localPositions ≠ [] := by
        intro hb
        apply hne
        rw [List.eq_nil_iff_forall_not_mem]
        intro q hq
        obtain ⟨a, -, hq₂⟩ := List.mem_flatMap.1 hq
        obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.1 hq₂
        by_cases hab : a = b
        · subst hab
          rw [hb] at hq₁
          exact List.not_mem_nil hq₁
        · rw [hnil a hab] at hq₁
          exact List.not_mem_nil hq₁
      have ih := CAM.zSum_leM hy τ' (hc b)
        (fun l hl => hlab l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
        (hwf.decision _) (hwf'.decision b) (hU.step (.dec ((S.addLabelHom ι).actBack b)))
        (hU'.step (.dec b)) hne_b (ρ' b) p'' hp hall_b
      have hoth : ∀ a, a ≠ b → wZ (CAM.ag' ag y) G ε τ' (child' a) (ρ' a) =
          wZ ag G ε (Profile.pullA τ') (child ((S.addLabelHom ι).actBack a)) ((hc a).resBk CAM.R (ρ' a)) :=
        fun a hab => wZ_resBk_of_nil ag (CAM.ag' ag y) G ε hag τ' (hc a)
          (Ctx.locals_eq_nil (hc a) (hnil a hab)) (hwf.decision _) (ρ' a)
      exact CAM.pgoal_dec τ' hc hwf hwf' ρ' b p'' hoth ih
  | _, _, .ambiguity _ _, _, _, _, _, _, _, _, .here, hp, _ => by cases hp
  | _, _, @Ctx.ambiguity _ _ _ _ _ _ κ child child' hc, hlab, hwf, hwf', hU, hU', hne, (i0, ρ'),
      .cons (.amb i) p'', hp, hall => by
      have hag := CAM.hag ag y
      have hall_i : ∀ q ∈ (hc i).localPositions, ∃ r, p'' = q.append r := by
        intro q hq
        obtain ⟨r, hr⟩ := hall (.cons (.amb i) q)
          (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, List.mem_map.2 ⟨q, hq, rfl⟩⟩)
        have hr' := hr.trans (Path.cons_append (t := .ambiguity κ child') (.amb i) q r)
        exact ⟨r, eq_of_heq (Path.cons.inj hr').2⟩
      have hnil : ∀ j, j ≠ i → (hc j).localPositions = [] := by
        intro j hj
        rw [List.eq_nil_iff_forall_not_mem]
        intro q hq
        obtain ⟨r, hr⟩ := hall (.cons (.amb j) q)
          (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, List.mem_map.2 ⟨q, hq, rfl⟩⟩)
        have hr' := hr.trans (Path.cons_append (t := .ambiguity κ child') (.amb j) q r)
        have := (Path.cons.inj hr').1
        injection this with _ _ hb
        exact hj hb.symm
      have hne_i : (hc i).localPositions ≠ [] := by
        intro hb
        apply hne
        rw [List.eq_nil_iff_forall_not_mem]
        intro q hq
        obtain ⟨j, -, hq₂⟩ := List.mem_flatMap.1 hq
        obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.1 hq₂
        by_cases hji : j = i
        · subst hji
          rw [hb] at hq₁
          exact List.not_mem_nil hq₁
        · rw [hnil j hji] at hq₁
          exact List.not_mem_nil hq₁
      have ih := CAM.zSum_leM hy τ' (hc i)
        (fun l hl => hlab l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (hwf.ambiguity i) (hwf'.ambiguity i) (hU.step (.amb i)) (hU'.step (.amb i)) hne_i (ρ' i) p''
        hp hall_i
      have hoth : ∀ j, j ≠ i → wZ (CAM.ag' ag y) G ε τ' (child' j) (ρ' j) =
          wZ ag G ε (Profile.pullA τ') (child j) ((hc j).resBk CAM.R (ρ' j)) :=
        fun j hj => wZ_resBk_of_nil ag (CAM.ag' ag y) G ε hag τ' (hc j)
          (Ctx.locals_eq_nil (hc j) (hnil j hj)) (hwf.ambiguity _) (ρ' j)
      exact CAM.pgoal_amb τ' hc i0 ρ' i p'' hoth ih
  | _, _, .chance _ _ _, _, _, _, _, _, _, _, .here, hp, _ => by cases hp
  | _, _, @Ctx.chance _ _ _ _ _ _ κ pr child child' hc, hlab, hwf, hwf', hU, hU', hne, ρ',
      .cons (.chn i) p'', hp, hall => by
      have hag := CAM.hag ag y
      have hall_i : ∀ q ∈ (hc i).localPositions, ∃ r, p'' = q.append r := by
        intro q hq
        obtain ⟨r, hr⟩ := hall (.cons (.chn i) q)
          (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, List.mem_map.2 ⟨q, hq, rfl⟩⟩)
        have hr' := hr.trans (Path.cons_append (t := .chance κ pr child') (.chn i) q r)
        exact ⟨r, eq_of_heq (Path.cons.inj hr').2⟩
      have hnil : ∀ j, j ≠ i → (hc j).localPositions = [] := by
        intro j hj
        rw [List.eq_nil_iff_forall_not_mem]
        intro q hq
        obtain ⟨r, hr⟩ := hall (.cons (.chn j) q)
          (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, List.mem_map.2 ⟨q, hq, rfl⟩⟩)
        have hr' := hr.trans (Path.cons_append (t := .chance κ pr child') (.chn j) q r)
        have := (Path.cons.inj hr').1
        injection this with _ _ _ hb
        exact hj hb.symm
      have hne_i : (hc i).localPositions ≠ [] := by
        intro hb
        apply hne
        rw [List.eq_nil_iff_forall_not_mem]
        intro q hq
        obtain ⟨j, -, hq₂⟩ := List.mem_flatMap.1 hq
        obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.1 hq₂
        by_cases hji : j = i
        · subst hji
          rw [hb] at hq₁
          exact List.not_mem_nil hq₁
        · rw [hnil j hji] at hq₁
          exact List.not_mem_nil hq₁
      have ih := CAM.zSum_leM hy τ' (hc i)
        (fun l hl => hlab l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (hwf.chance.2.2 i) (hwf'.chance.2.2 i) (hU.step (.chn i)) (hU'.step (.chn i)) hne_i (ρ' i) p''
        hp hall_i
      have hoth : ∀ j, j ≠ i → wZ (CAM.ag' ag y) G ε τ' (child' j) (ρ' j) =
          wZ ag G ε (Profile.pullA τ') (child j) ((hc j).resBk CAM.R (ρ' j)) :=
        fun j hj => wZ_resBk_of_nil ag (CAM.ag' ag y) G ε hag τ' (hc j)
          (Ctx.locals_eq_nil (hc j) (hnil j hj)) (hwf.chance.2.2 _) (ρ' j)
      exact CAM.pgoal_chnM τ' hc hwf hwf' hU hU' ρ' i p'' hoth ih

end main

theorem CAM.uniqM' {I : Type} [DecidableEq I] {ι : Ix} {ag : OwnerMap S I} {y : S.Y} {G : Group I}
    {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}
    (h : Ctx (S.addLabelHom ι) (CAM ι) T T') {q : Path T'} (hloc : h.localPositions = [q])
    (hU : UniqM (MM ag G) T) : UniqM (MM (CAM.ag' ag y) G) T' := by
  intro z' hz' q₁ q₂ h₁ h₂
  cases z' with
  | none =>
    have hq : ∀ q' : Path T', q'.subtree.label? = some none → q' = q := fun q' hq' => by
      have := Ctx.mem_localPositions_of_label none (fun z => Option.some_ne_none z) h
        (fun l _ q₁ hq₁ => by cases l with | remove y₀ e child => exact CAM.loc e child q₁ hq₁) q' hq'
      rw [hloc, List.mem_singleton] at this
      exact this
    rw [hq q₁ h₁, hq q₂ h₂]
  | some z =>
    have e1 := Ctx.back_labelΦ CAM.bk h (fun l _ => CAM.bk_label l) q₁ z h₁
    have e2 := Ctx.back_labelΦ CAM.bk h (fun l _ => CAM.bk_label l) q₂ z h₂
    exact Ctx.back_injective CAM.bk CAM.bk_injective h q₁ q₂ (hU z hz' _ _ e1 e2)

theorem countLabel_le_one_of_uniq {T : GTree S O K} {z : S.Y}
    (h : ∀ q q' : Path T, q.subtree.label? = some z → q'.subtree.label? = some z → q = q') :
    T.countLabel z ≤ 1 := by
  unfold GTree.countLabel
  have hnd := positionsWithLabel_nodup z T
  have hm : ∀ a ∈ positionsWithLabel z T, ∀ b ∈ positionsWithLabel z T, a = b := fun a ha b hb =>
    h a b ((mem_positionsWithLabel z a).1 ha) ((mem_positionsWithLabel z b).1 hb)
  revert hnd hm
  generalize positionsWithLabel z T = l
  intro hnd hm
  match l, hnd, hm with
  | [], _, _ => simp
  | [_], _, _ => simp
  | a :: b :: _, hnd, hm =>
    exfalso
    have := hm a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self)
    subst this
    simp at hnd

theorem uniqM_of_CIm {I : Type} [DecidableEq I] {ag : OwnerMap S I} {G : Group I} {T : GTree S O K}
    (h : OrbitB.CIm ag G T) : UniqM (MM ag G) T :=
  UniqM.of_countLabel fun z hz => h z hz.1 hz.2

theorem pathSum_riskZ_odrsuw_eq_zSumM {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I)
    (ε : Event O) [DecidablePred ε] (τ : Profile S) {T : GTree S O K} (hT : T.WF)
    (hci : OrbitB.CIm ag G T) (r : Res T) (p : Path T) :
    pathSum ag G T (riskZ_odrsuw ownerInfo ag G ε T τ r) p = zSum ag G ε τ r p := by
  rw [← pathSum_reach_eq_zSum ag G ε τ r p]
  exact pathSum_congr ag G (fun x s hx => OrbitB.riskZ_odrsuw_eq_tel ag G ε τ hT hci r x s hx) p

/-- **variant 6 has (PAM) when the group's labels with two or more actions occur at most once** -/
theorem odrsuw_PAMcim {I O : Type} [DecidableEq I] (S : Sig) (ι : Ix) (ag : OwnerMap S I) (y : S.Y)
    {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (hT : T.WF) (hT' : T'.WF)
    (h : Ctx (S.addLabelHom ι) (Responsibility.CAM ι) T T') (ε : Event O) [DecidablePred ε]
    (G : Group I) (q : Path T') (hlab : h.locals.map (fun l => l.2.2.label) = [y])
    (hpos : h.localPositions = [q]) (hy : ag y ∈ G) (hci : OrbitB.CIm ag G T)
    (r : Path q.subtree) (hr : r.subtree.isOutcome = true) :
    (odrsuw (ownerInfos K)).Rb _ (fun z : Option S.Y => z.elim (ag y) ag) T' ε G (q.append r) ≤
      (odrsuw (ownerInfos K)).Rb S ag T ε G (h.back CAM.bk (q.append r)) := by
  have hUT : UniqM (MM ag G) T := uniqM_of_CIm hci
  have hU' := CAM.uniqM' (y := y) h hpos hUT
  have hci' : OrbitB.CIm (CAM.ag' ag y) G T' := fun z hz hl =>
    countLabel_le_one_of_uniq (hU' z ⟨hz, hl⟩)
  show Rb_odrsuw ownerInfo (CAM.ag' ag y) G ε T' (q.append r) ≤ Rb_odrsuw ownerInfo ag G ε T (h.back CAM.bk (q.append r))
  refine pmax_le fun τ' => rmax_le fun r' => ?_
  rw [pathSum_riskZ_odrsuw_eq_zSumM _ G ε τ' hT' hci' r']
  have key := CAM.zSum_leM (ε := ε) hy τ' h
    (fun l hl => by
      have hl' := List.mem_map_of_mem (f := fun l : Σ t t', CAM ι t t' => l.2.2.label) hl
      rw [hlab] at hl'
      exact List.mem_singleton.1 hl')
    hT hT' hUT hU' (by rw [hpos]; exact List.cons_ne_nil _ _) r' (q.append r)
    (by rw [Path.subtree_append]; exact hr)
    (fun q' hq' => by
      rw [hpos] at hq'
      rw [List.mem_singleton.1 hq']
      exact ⟨r, rfl⟩)
  unfold CAM.PGoal at key
  have e := pathSum_riskZ_odrsuw_eq_zSumM ag G ε (Profile.pullA τ') hT hci (h.resBk CAM.R r') (h.back CAM.bk (q.append r))
  refine le_trans ?_ ((le_rmax _ (h.resBk CAM.R r')).trans (le_pmax (fun τ => rmax T fun ρ =>
    pathSum ag G T (riskZ_odrsuw ownerInfo ag G ε T τ ρ) (h.back CAM.bk (q.append r))) (Profile.pullA τ')))
  rw [e]
  linarith [key.1, key.2]

end Responsibility
