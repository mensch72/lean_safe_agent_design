import Responsibility.Results.PAM_lbods_quwods
import Responsibility.Results.RecallPAMt
import Responsibility.Results.Sweep12F

/-!
# Round 4 (agent C): the outsiders' form of (PAMci) for quwods; (PAMci) for 2^c

`quwods_PAMoutci`: removing a non-taken action of a complete-information node of an *outsider*
does not raise quwods' backward responsibility at the outcomes below the node.  Under complete
information `R_b^2` is the path sum of the increases of the isolated minimax value `mmT`
(`Rb_quwods_eq_pathSumV`).  Removing an option of the adversary lowers `mmT` at the node and its
ancestors only, and `δ = mmT − mmT'` is nondecreasing towards the node (minima, maxima and
expectations are monotone and 1-Lipschitz), so at each decision of the group on the path the
term changes by `δ(x) − δ(c) ≤ 0`; the outsider's own node contributes nothing.  This is the
induction of `CAM.pathSumV_le` (`Results/PAM_lbods_quwods.lean`) with the inequalities reversed
(`PAMOutSpec`, `CAM.pathSumV_le_out`).  With `quwods_PAMci` the closure keeps (PAMci)
(`RF.closure_PAMci`): `quwods_g_PAMci`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {ι : Ix}

/-- the value function data for the outsiders' argument -/
structure PAMOutSpec (ag : OwnerMap S I) (y : S.Y) (G : Group I) (V : GTree S O ℚ → ℚ)
    (V' : GTree (S.addLabel ι) O ℚ → ℚ) : Prop where
  relabel : ∀ t : GTree S O ℚ, t.WF → V' (t.relabel (S.addLabelHom ι)) = V t
  local_ge : ∀ (e : S.Act y ≃ (Ix.opt ι).T) (child : S.Act y → GTree S O ℚ),
    (GTree.decision y child).WF → UniqM (fun _ => True) (GTree.decision y child) →
    (GTree.decision (S := S.addLabel ι) none fun i =>
      (child (e.symm (some i))).relabel (S.addLabelHom ι)).WF →
    UniqM (fun _ => True) (GTree.decision (S := S.addLabel ι) none fun i =>
      (child (e.symm (some i))).relabel (S.addLabelHom ι)) →
    V' (.decision none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)) ≤
      V (.decision y child)
  decision : ∀ (z : S.Y) (child : S.Act z → GTree S O ℚ)
    (child' : (S.addLabel ι).Act (some z) → GTree (S.addLabel ι) O ℚ) (b : S.Act z),
    (GTree.decision z child).WF → UniqM (fun _ => True) (GTree.decision z child) →
    (GTree.decision (S := S.addLabel ι) (some z) child').WF →
    UniqM (fun _ => True) (GTree.decision (S := S.addLabel ι) (some z) child') →
    (∀ a, a ≠ b → V' (child' a) = V (child a)) → V' (child' b) ≤ V (child b) →
    V' (.decision (S := S.addLabel ι) (some z) child') ≤ V (.decision z child) ∧
      V (.decision z child) - V' (.decision (S := S.addLabel ι) (some z) child') ≤
        V (child b) - V' (child' b)
  ambiguity : ∀ (κ : Ix) (child : κ.T → GTree S O ℚ) (child' : κ.T → GTree (S.addLabel ι) O ℚ) (b : κ.T),
    (GTree.ambiguity κ child).WF → UniqM (fun _ => True) (GTree.ambiguity κ child) →
    (GTree.ambiguity κ child').WF → UniqM (fun _ => True) (GTree.ambiguity κ child') →
    (∀ i, i ≠ b → V' (child' i) = V (child i)) → V' (child' b) ≤ V (child b) →
    V' (.ambiguity κ child') ≤ V (.ambiguity κ child) ∧
      V (.ambiguity κ child) - V' (.ambiguity κ child') ≤ V (child b) - V' (child' b)
  chance : ∀ (κ : Ix) (p : κ.T → ℚ) (child : κ.T → GTree S O ℚ) (child' : κ.T → GTree (S.addLabel ι) O ℚ) (b : κ.T),
    (GTree.chance κ p child).WF → UniqM (fun _ => True) (GTree.chance κ p child) →
    (GTree.chance κ p child').WF → UniqM (fun _ => True) (GTree.chance κ p child') →
    (∀ i, i ≠ b → V' (child' i) = V (child i)) → V' (child' b) ≤ V (child b) →
    V' (.chance κ p child') ≤ V (.chance κ p child) ∧
      V (.chance κ p child) - V' (.chance κ p child') ≤ V (child b) - V' (child' b)

section main
variable {ag : OwnerMap S I} {y : S.Y} {G : Group I} {V : GTree S O ℚ → ℚ} {V' : GTree (S.addLabel ι) O ℚ → ℚ}

/-- the outsiders' induction: the value at the root does not increase, and the new path sum
does not exceed the old one -/
theorem CAM.pathSumV_le_out (hy : ag y ∉ G) (hs : PAMOutSpec ag y G V V') :
    ∀ {T : GTree S O ℚ} {T' : GTree (S.addLabel ι) O ℚ} (h : Ctx (S.addLabelHom ι) (CAM ι) T T'),
      (∀ {t t'} (l : CAM ι t t'), ⟨t, t', l⟩ ∈ h.locals → l.label = y) →
      T.WF → T'.WF → UniqM (fun _ => True) T → UniqM (fun _ => True) T' →
      h.localPositions ≠ [] →
      ∀ p' : Path T', p'.subtree.isOutcome = true → (∀ q ∈ h.localPositions, ∃ r, p' = q.append r) →
        V' T' ≤ V T ∧ pathSumV (CAM.ag' ag y) G V' p' - pathSumV ag G V (h.back CAM.bk p') ≤ 0
  | _, _, .outcome _, _, _, _, _, _, hne, _, _, _ => absurd rfl hne
  | _, _, .here (.remove y' e child), _, _, _, _, _, _, .here, hp, _ => by cases hp
  | _, _, .here (.remove y' e child), hlab, hwf, hwf', hU, hU', _, .cons (.dec i) r', _, _ => by
      have hy' : y' = y := hlab (.remove y' e child) List.mem_cons_self
      subst hy'
      refine ⟨hs.local_ge e child hwf hU hwf' hU', ?_⟩
      have ih : pathSumV (CAM.ag' ag y') G V' r' =
          pathSumV ag G V (r'.relabelBack (S.addLabelHom ι)) :=
        pathSumV_relabelA (CAM.hag ag y') hs.relabel (t := child (e.symm (some i))) (hwf.decision _) r'
      have hG' : (GTree.decision (S := S.addLabel ι) none fun i =>
          (child (e.symm (some i))).relabel (S.addLabelHom ι)).isGdec (CAM.ag' ag y') G = false :=
        decide_eq_false hy
      have hGT : (GTree.decision y' child).isGdec ag G = false := decide_eq_false hy
      show (if (GTree.decision (S := S.addLabel ι) none fun i =>
              (child (e.symm (some i))).relabel (S.addLabelHom ι)).isGdec (CAM.ag' ag y') G then
            V' ((child (e.symm (some i))).relabel (S.addLabelHom ι)) -
              V' (GTree.decision none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι))
            else 0) + pathSumV (CAM.ag' ag y') G V' r'
          - ((if (GTree.decision y' child).isGdec ag G then
              V (child (e.symm (some i))) - V (GTree.decision y' child) else 0) +
            pathSumV ag G V (r'.relabelBack (S.addLabelHom ι))) ≤ 0
      rw [ih]
      simp only [hG', hGT, Bool.false_eq_true, ↓reduceIte]
      linarith
  | _, _, .decision _ _, _, _, _, _, _, _, .here, hp, _ => by cases hp
  | _, _, @Ctx.decision _ _ _ _ _ _ z child child' hc, hlab, hwf, hwf', hU, hU', hne,
      .cons (.dec b) p'', hp, hall => by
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
      have ih := CAM.pathSumV_le_out hy hs (hc b)
        (fun l hl => hlab l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
        (hwf.decision _) (hwf'.decision b) (hU.step (.dec ((S.addLabelHom ι).actBack b))) (hU'.step (.dec b))
        hne_b p'' hp hall_b
      have hoth : ∀ a, a ≠ b → V' (child' a) = V (child ((S.addLabelHom ι).actBack a)) := fun a hab => by
        rw [Ctx.eq_relabel_of_locals_nil (hc a) (Ctx.locals_eq_nil (hc a) (hnil a hab))]
        exact hs.relabel _ (hwf.decision _)
      have hspec := hs.decision z child child' b hwf hU hwf' hU' hoth ih.1
      refine ⟨hspec.1, ?_⟩
      have hG' : (GTree.decision ((S.addLabelHom ι).f z) child').isGdec (CAM.ag' ag y) G =
          (GTree.decision z child).isGdec ag G := decide_eq_decide.mpr Iff.rfl
      show (if (GTree.decision ((S.addLabelHom ι).f z) child').isGdec (CAM.ag' ag y) G then
            V' (child' b) - V' (GTree.decision ((S.addLabelHom ι).f z) child') else 0) +
            pathSumV (CAM.ag' ag y) G V' (t := child' b) p''
          - ((if (GTree.decision z child).isGdec ag G then
              V (child ((S.addLabelHom ι).actBack b)) - V (GTree.decision z child) else 0) +
            pathSumV ag G V ((hc b).back CAM.bk p'')) ≤ 0
      rw [hG']
      have h2 := ih.2
      have h3 : V (GTree.decision z child) - V' (GTree.decision ((S.addLabelHom ι).f z) child') ≤
          V (child ((S.addLabelHom ι).actBack b)) - V' (child' b) := hspec.2
      split_ifs with hGd
      · linarith
      · linarith
  | _, _, .ambiguity _ _, _, _, _, _, _, _, .here, hp, _ => by cases hp
  | _, _, @Ctx.ambiguity _ _ _ _ _ _ κ child child' hc, hlab, hwf, hwf', hU, hU', hne,
      .cons (.amb i) p'', hp, hall => by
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
      have ih := CAM.pathSumV_le_out hy hs (hc i)
        (fun l hl => hlab l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (hwf.ambiguity i) (hwf'.ambiguity i) (hU.step (.amb i)) (hU'.step (.amb i)) hne_i p'' hp hall_i
      have hoth : ∀ j, j ≠ i → V' (child' j) = V (child j) := fun j hj => by
        rw [Ctx.eq_relabel_of_locals_nil (hc j) (Ctx.locals_eq_nil (hc j) (hnil j hj))]
        exact hs.relabel _ (hwf.ambiguity j)
      have hspec := hs.ambiguity κ child child' i hwf hU hwf' hU' hoth ih.1
      refine ⟨hspec.1, ?_⟩
      show (if (GTree.ambiguity κ child').isGdec (CAM.ag' ag y) G then
            V' (child' i) - V' (GTree.ambiguity κ child') else 0) +
            pathSumV (CAM.ag' ag y) G V' (t := child' i) p''
          - ((if (GTree.ambiguity κ child).isGdec ag G then V (child i) - V (GTree.ambiguity κ child) else 0) +
            pathSumV ag G V ((hc i).back CAM.bk p'')) ≤ 0
      simp only [GTree.isGdec, Bool.false_eq_true, ite_false, zero_add]
      linarith [ih.2]
  | _, _, .chance _ _ _, _, _, _, _, _, _, .here, hp, _ => by cases hp
  | _, _, @Ctx.chance _ _ _ _ _ _ κ p child child' hc, hlab, hwf, hwf', hU, hU', hne,
      .cons (.chn i) p'', hp, hall => by
      have hall_i : ∀ q ∈ (hc i).localPositions, ∃ r, p'' = q.append r := by
        intro q hq
        obtain ⟨r, hr⟩ := hall (.cons (.chn i) q)
          (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, List.mem_map.2 ⟨q, hq, rfl⟩⟩)
        have hr' := hr.trans (Path.cons_append (t := .chance κ p child') (.chn i) q r)
        exact ⟨r, eq_of_heq (Path.cons.inj hr').2⟩
      have hnil : ∀ j, j ≠ i → (hc j).localPositions = [] := by
        intro j hj
        rw [List.eq_nil_iff_forall_not_mem]
        intro q hq
        obtain ⟨r, hr⟩ := hall (.cons (.chn j) q)
          (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, List.mem_map.2 ⟨q, hq, rfl⟩⟩)
        have hr' := hr.trans (Path.cons_append (t := .chance κ p child') (.chn j) q r)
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
      have ih := CAM.pathSumV_le_out hy hs (hc i)
        (fun l hl => hlab l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (hwf.chance.2.2 i) (hwf'.chance.2.2 i) (hU.step (.chn i)) (hU'.step (.chn i)) hne_i p'' hp hall_i
      have hoth : ∀ j, j ≠ i → V' (child' j) = V (child j) := fun j hj => by
        rw [Ctx.eq_relabel_of_locals_nil (hc j) (Ctx.locals_eq_nil (hc j) (hnil j hj))]
        exact hs.relabel _ (hwf.chance.2.2 j)
      have hspec := hs.chance κ p child child' i hwf hU hwf' hU' hoth ih.1
      refine ⟨hspec.1, ?_⟩
      show (if (GTree.chance κ p child').isGdec (CAM.ag' ag y) G then
            V' (child' i) - V' (GTree.chance κ p child') else 0) +
            pathSumV (CAM.ag' ag y) G V' (t := child' i) p''
          - ((if (GTree.chance κ p child).isGdec ag G then V (child i) - V (GTree.chance κ p child) else 0) +
            pathSumV ag G V ((hc i).back CAM.bk p'')) ≤ 0
      simp only [GTree.isGdec, Bool.false_eq_true, ite_false, zero_add]
      linarith [ih.2]

end main

section spec
variable (ag : OwnerMap S I) (y : S.Y) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem mmTOutSpec (hy : ag y ∉ G) :
    PAMOutSpec (ι := ι) ag y G (mmT ag G ε) (mmT (S := S.addLabel ι) (CAM.ag' ag y) G ε) where
  relabel t _ := mmT_relabelA ag y G ε t
  local_ge e child hwf hU hwf' hU' := by
    rw [mmT_decision_notG_eq ag G ε hwf hy hU.disj_decision,
      mmT_decision_notG_eq (CAM.ag' ag y) G ε hwf' hy hU'.disj_decision]
    refine lmax_le _ (Ix.elems_ne_nil _) fun i _ => ?_
    rw [mmT_relabelA ag y G ε]
    exact le_lmax (fun a => mmT ag G ε (child a)) (Ix.mem_elems _ _)
  decision z child child' b hwf hU hwf' hU' hoth hb := by
    by_cases hz : ag z ∈ G
    · rw [mmT_decision_G_eq ag G ε hwf hz, mmT_decision_G_eq (CAM.ag' ag y) G ε hwf' hz]
      exact lmin_sub_le (Ix.elems_ne_nil _) (Ix.mem_elems _ b) (fun a _ hab => (hoth a hab).symm) hb
    · rw [mmT_decision_notG_eq ag G ε hwf hz hU.disj_decision,
        mmT_decision_notG_eq (CAM.ag' ag y) G ε hwf' hz hU'.disj_decision]
      exact lmax_sub_le (Ix.elems_ne_nil _) (Ix.mem_elems _ b) (fun a _ hab => (hoth a hab).symm) hb
  ambiguity κ child child' b _ hU _ hU' hoth hb := by
    rw [mmT_ambiguity_eq ag G ε hU.disj_ambiguity, mmT_ambiguity_eq (CAM.ag' ag y) G ε hU'.disj_ambiguity]
    exact lmax_sub_le (Ix.elems_ne_nil _) (Ix.mem_elems _ b) (fun a _ hab => (hoth a hab).symm) hb
  chance κ p child child' b hwf hU hwf' hU' hoth hb := by
    rw [mmT_chance_eq ag G ε hwf.chance.1 hU.disj_chance,
      mmT_chance_eq (CAM.ag' ag y) G ε hwf'.chance.1 hU'.disj_chance]
    exact sum_mul_sub_le (Ix.mem_elems _ b) (fun a _ => hwf'.chance.1 a) hwf'.chance.2.1
      (fun a _ hab => (hoth a hab).symm) hb

end spec

/-- **the outsiders' form of (PAMci) for quwods** -/
theorem quwods_PAMoutci : (quwods (ownerInfos ℚ)).PAMoutci := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hpos hy _ hU r hr
  have hU' := CAM.uniq' h hpos (UniqM.of_countLabel fun z _ => hU z)
  show Rb_quwods ownerInfo _ G ε T' (q.append r) ≤ Rb_quwods ownerInfo ag G ε T (h.back CAM.bk (q.append r))
  rw [Rb_quwods_eq_pathSumV _ G ε hT' hU', Rb_quwods_eq_pathSumV ag G ε hT (UniqM.of_countLabel fun z _ => hU z)]
  have key := CAM.pathSumV_le_out hy (mmTOutSpec ag y G ε hy) h
    (fun l hl => by
      have hl' := List.mem_map_of_mem (f := fun l : Σ t t', CAM ι t t' => l.2.2.label) hl
      rw [hlab] at hl'
      exact List.mem_singleton.1 hl')
    hT hT' (UniqM.of_countLabel fun z _ => hU z) hU'
    (by rw [hpos]; exact List.cons_ne_nil _ _) (q.append r) (by rw [Path.subtree_append]; exact hr)
    (fun q' hq' => by
      rw [hpos] at hq'
      rw [List.mem_singleton.1 hq']
      exact ⟨r, rfl⟩)
  linarith [key.2]

/-- **2^c satisfies (PAMci)** -/
theorem quwods_g_PAMci : (quwods (ownerInfos ℚ)).closure.PAMci := RF.closure_PAMci _ quwods_PAMci quwods_PAMoutci

end Responsibility
