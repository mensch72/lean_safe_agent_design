import Responsibility.Results.Recursion
import Responsibility.Results.CAM
import Responsibility.Results.PAM_clbodm

/-!
# (PAM) for variants 1 and 2 under complete information

`R_b^1` and `R_b^2` at an outcome are the sums, over the group's decision nodes `x` on the
path, of `V(t_x) - V(x)`, where `t_x` is the next node on the path and `V` is `γ` (variant 1)
or, under complete information, the isolated minimax value `mmT` (variant 2).  Removing a
non-taken action of a past group node `q` changes `V` only at `q` and its ancestors, and
`δ(x) := V'(x) - V(x)` is nonnegative and nondecreasing towards `q` (`V` recurses through
minima, maxima and expectations, which are monotone and 1-Lipschitz, see
`Results/Recursion.lean`).  Along the path the terms telescope: the new sum minus the old one
is at most `-δ(root) ≤ 0`.  Both facts are proved together by induction over the derivation
(`CAM.pathSumV_le`), for any pair of value functions satisfying `PAMSpec`.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {ι : Ix}

/-! ### Path sums of value increases -/

section pathSumV
variable (ag : OwnerMap S I) (G : Group I)

/-- the sum over the group's decision nodes on the path of the increase of `V` -/
def pathSumV (V : GTree S O K → K) : {t : GTree S O K} → Path t → K
  | _, .here => 0
  | t, .cons s p => (if t.isGdec ag G then V s.target - V t else 0) + pathSumV V p

theorem pathSumV_here (V : GTree S O K → K) {t : GTree S O K} :
    pathSumV ag G V (Path.here : Path t) = 0 := rfl

theorem pathSumV_cons (V : GTree S O K → K) {t : GTree S O K} (s : Step t) (p : Path s.target) :
    pathSumV ag G V (.cons s p) = (if t.isGdec ag G then V s.target - V t else 0) + pathSumV ag G V p :=
  rfl

theorem pathSum_eq_pathSumV (V : GTree S O K → K) : ∀ {T : GTree S O K} (Δ : (q : Path T) → Step q.subtree → K),
    (∀ (q : Path T) (s : Step q.subtree), q.subtree.isGdec ag G = true → Δ q s = V s.target - V q.subtree) →
    ∀ p : Path T, pathSum ag G T Δ p = pathSumV ag G V p
  | _, _, _, .here => rfl
  | T, Δ, hΔ, .cons s p => by
      rw [pathSum_cons, pathSumV_cons,
        pathSum_eq_pathSumV V (fun q s' => Δ (.cons s q) s') (fun q s' hq => hΔ (.cons s q) s' hq) p]
      congr 1
      split_ifs with h
      · exact hΔ .here s h
      · rfl

end pathSumV

section variants
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε] {T : GTree S O K}

theorem Rb_lbods_eq_pathSumV (p : Path T) : Rb_lbods ag G ε T p = pathSumV ag G (gammaT ag G ε) p :=
  pathSum_eq_pathSumV ag G _ _ (fun _ _ _ => rfl) p

/-- under complete information, `R_b^2` is the path sum of the increases of the isolated
minimax value -/
theorem Rb_quwods_eq_pathSumV (hT : T.WF) (hU : UniqM (fun _ => True) T) (p : Path T) :
    Rb_quwods ownerInfo ag G ε T p = pathSumV ag G (mmT ag G ε) p := by
  refine pathSum_eq_pathSumV ag G _ _ (fun q s hq => ?_) p
  obtain ⟨y, child, hqt, hy⟩ := (GTree.isGdec_eq_true_iff ag G _).1 hq
  obtain ⟨z, a, hs⟩ := Step.exists_actAt_of_isGdec hq s
  have hz : z = y := by
    have h1 := Step.label_of_actAt s hs
    rw [hqt] at h1
    exact Option.some.inj h1.symm
  subst hz
  have hcls := ownerInfo_cls_singleton ag G hU (p := q) (y := z) (by rw [hqt]; rfl) trivial
  show muAct ownerInfo ag G ε T q s - mu ownerInfo ag G ε T q = _
  simp only [muAct, hs]
  rw [muActDec_eq_mmT ag G ε hT q hcls hqt hy a, mu_eq_mmT ag G ε q hcls,
    Step.target_eq_of_actAt hqt s hs]

end variants

/-! ### Derivations without local rewrites -/

theorem Ctx.eq_relabel_of_locals_nil {S' : Sig} {φ : SigHom S S'} {L : GTree S O K → GTree S' O K → Type} :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (h : Ctx φ L T T'), h.locals = [] → T' = T.relabel φ
  | _, _, .outcome _, _ => rfl
  | _, _, .here _, h => by simp [Ctx.locals] at h
  | _, _, .decision y hc, h => by
      simp only [Ctx.locals, List.flatMap_eq_nil_iff] at h
      show GTree.decision _ _ = GTree.decision _ _
      congr 1
      funext b
      exact Ctx.eq_relabel_of_locals_nil (hc b) (h b (Ix.mem_elems _ b))
  | _, _, .ambiguity κ hc, h => by
      simp only [Ctx.locals, List.flatMap_eq_nil_iff] at h
      show GTree.ambiguity _ _ = GTree.ambiguity _ _
      congr 1
      funext i
      exact Ctx.eq_relabel_of_locals_nil (hc i) (h i (Ix.mem_elems _ i))
  | _, _, .chance κ p hc, h => by
      simp only [Ctx.locals, List.flatMap_eq_nil_iff] at h
      show GTree.chance _ _ _ = GTree.chance _ _ _
      congr 1
      funext i
      exact Ctx.eq_relabel_of_locals_nil (hc i) (h i (Ix.mem_elems _ i))

/-! ### The generic argument -/

section generic
variable {ag : OwnerMap S I} {ag' : (S.addLabel ι).Y → I} {G : Group I}
  {V : GTree S O K → K} {V' : GTree (S.addLabel ι) O K → K}

/-- path sums of relabelled trees -/
theorem pathSumV_relabelA (hag : ∀ y, ag' (some y) = ag y)
    (hV : ∀ t : GTree S O K, t.WF → V' (t.relabel (S.addLabelHom ι)) = V t) :
    ∀ {t : GTree S O K}, t.WF → ∀ (q : Path (t.relabel (S.addLabelHom ι))),
      pathSumV ag' G V' q = pathSumV ag G V (q.relabelBack (S.addLabelHom ι))
  | .outcome _, _, .here => rfl
  | .decision _ _, _, .here => rfl
  | .ambiguity _ _, _, .here => rfl
  | .chance _ _ _, _, .here => rfl
  | .decision y child, hwf, .cons (.dec b) q => by
      have ih : pathSumV ag' G V' q = pathSumV ag G V (q.relabelBack (S.addLabelHom ι)) :=
        pathSumV_relabelA hag hV (t := child ((S.addLabelHom ι).actBack b)) (hwf.decision _) q
      show (if ((GTree.decision y child).relabel (S.addLabelHom ι)).isGdec ag' G then
            V' ((child ((S.addLabelHom ι).actBack b)).relabel (S.addLabelHom ι)) -
              V' ((GTree.decision y child).relabel (S.addLabelHom ι)) else 0) + pathSumV ag' G V' q
          = (if (GTree.decision y child).isGdec ag G then
              V (child ((S.addLabelHom ι).actBack b)) - V (GTree.decision y child) else 0) +
            pathSumV ag G V (q.relabelBack (S.addLabelHom ι))
      rw [ih, GTree.isGdec_relabelA hag, hV _ hwf, hV _ (hwf.decision _)]
  | .ambiguity κ child, hwf, .cons (.amb i) q => by
      have ih : pathSumV ag' G V' q = pathSumV ag G V (q.relabelBack (S.addLabelHom ι)) :=
        pathSumV_relabelA hag hV (t := child i) (hwf.ambiguity i) q
      show (if ((GTree.ambiguity κ child).relabel (S.addLabelHom ι)).isGdec ag' G then
            V' ((child i).relabel (S.addLabelHom ι)) -
              V' ((GTree.ambiguity κ child).relabel (S.addLabelHom ι)) else 0) + pathSumV ag' G V' q
          = (if (GTree.ambiguity κ child).isGdec ag G then
              V (child i) - V (GTree.ambiguity κ child) else 0) +
            pathSumV ag G V (q.relabelBack (S.addLabelHom ι))
      rw [ih, GTree.isGdec_relabelA hag, hV _ hwf, hV _ (hwf.ambiguity i)]
  | .chance κ p child, hwf, .cons (.chn i) q => by
      have ih : pathSumV ag' G V' q = pathSumV ag G V (q.relabelBack (S.addLabelHom ι)) :=
        pathSumV_relabelA hag hV (t := child i) (hwf.chance.2.2 i) q
      show (if ((GTree.chance κ p child).relabel (S.addLabelHom ι)).isGdec ag' G then
            V' ((child i).relabel (S.addLabelHom ι)) -
              V' ((GTree.chance κ p child).relabel (S.addLabelHom ι)) else 0) + pathSumV ag' G V' q
          = (if (GTree.chance κ p child).isGdec ag G then
              V (child i) - V (GTree.chance κ p child) else 0) +
            pathSumV ag G V (q.relabelBack (S.addLabelHom ι))
      rw [ih, GTree.isGdec_relabelA hag, hV _ hwf, hV _ (hwf.chance.2.2 i)]

end generic

/-- what a value function `V` (and its version `V'` on the extended signature) must satisfy
for the argument: invariance under relabelling, monotonicity under the removal of an action
of the group's node `y`, and monotone 1-Lipschitz recursion at the three kinds of inner
nodes -/
structure PAMSpec (ag : OwnerMap S I) (y : S.Y) (G : Group I) (V : GTree S O K → K)
    (V' : GTree (S.addLabel ι) O K → K) : Prop where
  relabel : ∀ t : GTree S O K, t.WF → V' (t.relabel (S.addLabelHom ι)) = V t
  local_le : ∀ (e : S.Act y ≃ (Ix.opt ι).T) (child : S.Act y → GTree S O K),
    (GTree.decision y child).WF →
    V (.decision y child) ≤ V' (.decision none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι))
  decision : ∀ (z : S.Y) (child : S.Act z → GTree S O K)
    (child' : (S.addLabel ι).Act (some z) → GTree (S.addLabel ι) O K) (b : S.Act z),
    (GTree.decision z child).WF → UniqM (fun _ => True) (GTree.decision z child) →
    (GTree.decision (S := S.addLabel ι) (some z) child').WF →
    UniqM (fun _ => True) (GTree.decision (S := S.addLabel ι) (some z) child') →
    (∀ a, a ≠ b → V' (child' a) = V (child a)) → V (child b) ≤ V' (child' b) →
    V (.decision z child) ≤ V' (.decision (S := S.addLabel ι) (some z) child') ∧
      V' (.decision (S := S.addLabel ι) (some z) child') - V (.decision z child) ≤
        V' (child' b) - V (child b)
  ambiguity : ∀ (κ : Ix) (child : κ.T → GTree S O K) (child' : κ.T → GTree (S.addLabel ι) O K) (b : κ.T),
    (GTree.ambiguity κ child).WF → UniqM (fun _ => True) (GTree.ambiguity κ child) →
    (GTree.ambiguity κ child').WF → UniqM (fun _ => True) (GTree.ambiguity κ child') →
    (∀ i, i ≠ b → V' (child' i) = V (child i)) → V (child b) ≤ V' (child' b) →
    V (.ambiguity κ child) ≤ V' (.ambiguity κ child') ∧
      V' (.ambiguity κ child') - V (.ambiguity κ child) ≤ V' (child' b) - V (child b)
  chance : ∀ (κ : Ix) (p : κ.T → K) (child : κ.T → GTree S O K) (child' : κ.T → GTree (S.addLabel ι) O K) (b : κ.T),
    (GTree.chance κ p child).WF → UniqM (fun _ => True) (GTree.chance κ p child) →
    (GTree.chance κ p child').WF → UniqM (fun _ => True) (GTree.chance κ p child') →
    (∀ i, i ≠ b → V' (child' i) = V (child i)) → V (child b) ≤ V' (child' b) →
    V (.chance κ p child) ≤ V' (.chance κ p child') ∧
      V' (.chance κ p child') - V (.chance κ p child) ≤ V' (child' b) - V (child b)

section main
variable {ag : OwnerMap S I} {y : S.Y} {G : Group I} {V : GTree S O K → K} {V' : GTree (S.addLabel ι) O K → K}

/-- the main induction: along a path through the rewritten node down to an outcome, the
value at the root does not decrease, and the new path sum minus the old one is at most the
decrease of the root value -/
theorem CAM.pathSumV_le (hy : ag y ∈ G) (hs : PAMSpec ag y G V V') :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) (CAM ι) T T'),
      (∀ {t t'} (l : CAM ι t t'), ⟨t, t', l⟩ ∈ h.locals → l.label = y) →
      T.WF → T'.WF → UniqM (fun _ => True) T → UniqM (fun _ => True) T' →
      h.localPositions ≠ [] →
      ∀ p' : Path T', p'.subtree.isOutcome = true → (∀ q ∈ h.localPositions, ∃ r, p' = q.append r) →
        V T ≤ V' T' ∧
          pathSumV (CAM.ag' ag y) G V' p' - pathSumV ag G V (h.back CAM.bk p') ≤ V T - V' T'
  | _, _, .outcome _, _, _, _, _, _, hne, _, _, _ => absurd rfl hne
  | _, _, .here (.remove y' e child), _, _, _, _, _, _, .here, hp, _ => by cases hp
  | _, _, .here (.remove y' e child), hlab, hwf, _, _, _, _, .cons (.dec i) r', _, _ => by
      have hy' : y' = y := hlab (.remove y' e child) List.mem_cons_self
      subst hy'
      refine ⟨hs.local_le e child hwf, ?_⟩
      have ih : pathSumV (CAM.ag' ag y') G V' r' =
          pathSumV ag G V (r'.relabelBack (S.addLabelHom ι)) :=
        pathSumV_relabelA (CAM.hag ag y') hs.relabel (t := child (e.symm (some i))) (hwf.decision _) r'
      have h2 : V' ((child (e.symm (some i))).relabel (S.addLabelHom ι)) = V (child (e.symm (some i))) :=
        hs.relabel _ (hwf.decision _)
      have hG' : (GTree.decision (S := S.addLabel ι) none fun i =>
          (child (e.symm (some i))).relabel (S.addLabelHom ι)).isGdec (CAM.ag' ag y') G = true :=
        decide_eq_true hy
      have hGT : (GTree.decision y' child).isGdec ag G = true := decide_eq_true hy
      show (if (GTree.decision (S := S.addLabel ι) none fun i =>
              (child (e.symm (some i))).relabel (S.addLabelHom ι)).isGdec (CAM.ag' ag y') G then
            V' ((child (e.symm (some i))).relabel (S.addLabelHom ι)) -
              V' (GTree.decision none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι))
            else 0) + pathSumV (CAM.ag' ag y') G V' r'
          - ((if (GTree.decision y' child).isGdec ag G then
              V (child (e.symm (some i))) - V (GTree.decision y' child) else 0) +
            pathSumV ag G V (r'.relabelBack (S.addLabelHom ι))) ≤ _
      rw [ih, h2]
      simp only [hG', hGT, ↓reduceIte]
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
      have ih := CAM.pathSumV_le hy hs (hc b)
        (fun l hl => hlab l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
        (hwf.decision _) (hwf'.decision b) (hU.step (.dec ((S.addLabelHom ι).actBack b))) (hU'.step (.dec b))
        hne_b p'' hp hall_b
      have hoth : ∀ a, a ≠ b → V' (child' a) = V (child ((S.addLabelHom ι).actBack a)) := fun a hab => by
        rw [Ctx.eq_relabel_of_locals_nil (hc a) (Ctx.locals_eq_nil (hc a) (hnil a hab))]
        exact hs.relabel _ (hwf.decision _)
      have hspec : V (GTree.decision z child) ≤ V' (GTree.decision ((S.addLabelHom ι).f z) child') ∧
          V' (GTree.decision ((S.addLabelHom ι).f z) child') - V (GTree.decision z child) ≤
            V' (child' b) - V (child ((S.addLabelHom ι).actBack b)) :=
        hs.decision z child child' b hwf hU hwf' hU' hoth ih.1
      refine ⟨hspec.1, ?_⟩
      have hG' : (GTree.decision ((S.addLabelHom ι).f z) child').isGdec (CAM.ag' ag y) G =
          (GTree.decision z child).isGdec ag G := decide_eq_decide.mpr Iff.rfl
      show (if (GTree.decision ((S.addLabelHom ι).f z) child').isGdec (CAM.ag' ag y) G then
            V' (child' b) - V' (GTree.decision ((S.addLabelHom ι).f z) child') else 0) +
            pathSumV (CAM.ag' ag y) G V' (t := child' b) p''
          - ((if (GTree.decision z child).isGdec ag G then
              V (child ((S.addLabelHom ι).actBack b)) - V (GTree.decision z child) else 0) +
            pathSumV ag G V ((hc b).back CAM.bk p'')) ≤ _
      rw [hG']
      have h2 := ih.2
      split_ifs with hGd
      · linarith [hspec.1]
      · linarith [hspec.2]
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
      have ih := CAM.pathSumV_le hy hs (hc i)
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
            pathSumV ag G V ((hc i).back CAM.bk p'')) ≤ _
      simp only [GTree.isGdec, Bool.false_eq_true, ite_false, zero_add]
      linarith [ih.2, hspec.2]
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
      have ih := CAM.pathSumV_le hy hs (hc i)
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
            pathSumV ag G V ((hc i).back CAM.bk p'')) ≤ _
      simp only [GTree.isGdec, Bool.false_eq_true, ite_false, zero_add]
      linarith [ih.2, hspec.2]

end main

/-! ### The specifications for `γ` and for the isolated minimax value -/

section specs
variable (ag : OwnerMap S I) (y : S.Y) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem gammaT_relabelA (t : GTree S O K) :
    gammaT (CAM.ag' ag y) G ε (t.relabel (S.addLabelHom ι)) = gammaT ag G ε t :=
  gammaT_eq_of_domΦ ag (CAM.ag' ag y) G ε Profile.pullA_surj
    (DomΦ.relabel (Φ := Profile.pullA) (CAM.hag ag y) t fun _ _ _ => rfl)
    (DomΦ'.relabel (Φ := Profile.pullA) (CAM.hag ag y) t fun _ _ _ => rfl)

theorem mmT_relabelA (t : GTree S O K) :
    mmT (CAM.ag' ag y) G ε (t.relabel (S.addLabelHom ι)) = mmT ag G ε t :=
  mmT_eq_of_domΦ (ag := ag) (G := G) (ε := ε) (ag' := CAM.ag' ag y) Profile.pullA_surj
    (DomΦ.relabel (Φ := Profile.pullA) (CAM.hag ag y) t fun _ _ _ => rfl)
    (DomΦ'.relabel (Φ := Profile.pullA) (CAM.hag ag y) t fun _ _ _ => rfl)

theorem CAM.occ_ne {child : S.Act y → GTree S O K} (hwf : (GTree.decision y child).WF) :
    ∀ a z, Occ z (child a) → z ≠ y := fun a z hz hzy =>
  not_occ_of_countLabel_eq_zero (hzy ▸ hwf.countLabel_child a) hz

theorem gammaSpec (hy : ag y ∈ G) :
    PAMSpec (K := K) ag y G (gammaT ag G ε) (gammaT (S := S.addLabel ι) (CAM.ag' ag y) G ε) where
  relabel t _ := gammaT_relabelA ag y G ε t
  local_le e child hwf := gammaT_le_of_domΦ (CAM.root e child ag G ε hy (CAM.occ_ne y hwf))
  decision _ child child' b hwf _ hwf' _ hoth hb := by
    rw [gammaT_decision_eq ag G ε hwf, gammaT_decision_eq (CAM.ag' ag y) G ε hwf']
    exact lmin_sub_le (Ix.elems_ne_nil _) (Ix.mem_elems _ b) (fun a _ hab => hoth a hab) hb
  ambiguity κ child child' b _ _ _ _ hoth hb := by
    rw [gammaT_ambiguity_eq, gammaT_ambiguity_eq]
    exact lmin_sub_le (Ix.elems_ne_nil _) (Ix.mem_elems _ b) (fun a _ hab => hoth a hab) hb
  chance κ p child child' b hwf hU hwf' hU' hoth hb := by
    rw [gammaT_chance_eq ag G ε hwf.chance.1 hU.disj_chance,
      gammaT_chance_eq (CAM.ag' ag y) G ε hwf'.chance.1 hU'.disj_chance]
    exact sum_mul_sub_le (Ix.mem_elems _ b) (fun a _ => hwf.chance.1 a) hwf.chance.2.1
      (fun a _ hab => hoth a hab) hb

theorem mmTSpec (hy : ag y ∈ G) :
    PAMSpec (K := K) ag y G (mmT ag G ε) (mmT (S := S.addLabel ι) (CAM.ag' ag y) G ε) where
  relabel t _ := mmT_relabelA ag y G ε t
  local_le e child hwf := mmT_le_of_domΦ'' (CAM.root'' e child ag G ε hy (CAM.occ_ne y hwf))
  decision z child child' b hwf hU hwf' hU' hoth hb := by
    by_cases hz : ag z ∈ G
    · rw [mmT_decision_G_eq ag G ε hwf hz, mmT_decision_G_eq (CAM.ag' ag y) G ε hwf' hz]
      exact lmin_sub_le (Ix.elems_ne_nil _) (Ix.mem_elems _ b) (fun a _ hab => hoth a hab) hb
    · rw [mmT_decision_notG_eq ag G ε hwf hz hU.disj_decision,
        mmT_decision_notG_eq (CAM.ag' ag y) G ε hwf' hz hU'.disj_decision]
      exact lmax_sub_le (Ix.elems_ne_nil _) (Ix.mem_elems _ b) (fun a _ hab => hoth a hab) hb
  ambiguity κ child child' b _ hU _ hU' hoth hb := by
    rw [mmT_ambiguity_eq ag G ε hU.disj_ambiguity, mmT_ambiguity_eq (CAM.ag' ag y) G ε hU'.disj_ambiguity]
    exact lmax_sub_le (Ix.elems_ne_nil _) (Ix.mem_elems _ b) (fun a _ hab => hoth a hab) hb
  chance κ p child child' b hwf hU hwf' hU' hoth hb := by
    rw [mmT_chance_eq ag G ε hwf.chance.1 hU.disj_chance,
      mmT_chance_eq (CAM.ag' ag y) G ε hwf'.chance.1 hU'.disj_chance]
    exact sum_mul_sub_le (Ix.mem_elems _ b) (fun a _ => hwf.chance.1 a) hwf.chance.2.1
      (fun a _ hab => hoth a hab) hb

end specs

/-! ### Complete information is inherited by the rewritten tree -/

theorem Path.relabelA_relabelBack : ∀ {t : GTree S O K} (q : Path (t.relabel (S.addLabelHom ι))),
    (q.relabelBack (S.addLabelHom ι)).relabelA = q
  | .outcome _, .here => rfl
  | .decision _ _, .here => rfl
  | .ambiguity _ _, .here => rfl
  | .chance _ _ _, .here => rfl
  | .decision _ _, .cons (.dec b) q => congrArg (Path.cons (.dec b)) (Path.relabelA_relabelBack q)
  | .ambiguity _ _, .cons (.amb i) q => congrArg (Path.cons (.amb i)) (Path.relabelA_relabelBack q)
  | .chance _ _ _, .cons (.chn i) q => congrArg (Path.cons (.chn i)) (Path.relabelA_relabelBack q)

theorem Path.relabelBack_injective {t : GTree S O K} {q₁ q₂ : Path (t.relabel (S.addLabelHom ι))}
    (h : q₁.relabelBack (S.addLabelHom ι) = q₂.relabelBack (S.addLabelHom ι)) : q₁ = q₂ :=
  calc q₁ = (q₁.relabelBack (S.addLabelHom ι)).relabelA := (Path.relabelA_relabelBack q₁).symm
    _ = (q₂.relabelBack (S.addLabelHom ι)).relabelA := by rw [h]
    _ = q₂ := Path.relabelA_relabelBack q₂

theorem CAM.bk_injective {t : GTree S O K} {t' : GTree (S.addLabel ι) O K} (l : CAM ι t t') :
    ∀ q₁ q₂ : Path t', CAM.bk l q₁ = CAM.bk l q₂ → q₁ = q₂ := by
  cases l with
  | remove y e child =>
    intro q₁ q₂ h
    cases q₁ with
    | here =>
      cases q₂ with
      | here => rfl
      | cons s q₂ => cases s with | dec i => simp [CAM.bk] at h
    | cons s₁ q₁ =>
      cases s₁ with
      | dec i₁ =>
        cases q₂ with
        | here => simp [CAM.bk] at h
        | cons s₂ q₂ =>
          cases s₂ with
          | dec i₂ =>
            simp only [CAM.bk] at h
            have h1 := (Path.cons.inj h).1
            injection h1 with _ _ h1
            have : i₁ = i₂ := Option.some_injective _ (e.symm.injective h1)
            subst this
            exact congrArg _ (Path.relabelBack_injective (eq_of_heq (Path.cons.inj h).2))

theorem Ctx.back_injective {S' : Sig} {φ : SigHom S S'} {L : GTree S O K → GTree S' O K → Type}
    (bk : ∀ {t : GTree S O K} {t' : GTree S' O K}, L t t' → Path t' → Path t)
    (hbk : ∀ {t t'} (l : L t t'), ∀ q₁ q₂ : Path t', bk l q₁ = bk l q₂ → q₁ = q₂) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (h : Ctx φ L T T') (q₁ q₂ : Path T'),
      h.back bk q₁ = h.back bk q₂ → q₁ = q₂
  | _, _, .outcome _, .here, .here, _ => rfl
  | _, _, .here l, q₁, q₂, h => hbk l q₁ q₂ h
  | _, _, .decision y hc, .here, .here, _ => rfl
  | _, _, .decision y hc, .here, .cons (.dec _) _, h => by simp [Ctx.back] at h
  | _, _, .decision y hc, .cons (.dec _) _, .here, h => by simp [Ctx.back] at h
  | _, _, .decision y hc, .cons (.dec b₁) q₁, .cons (.dec b₂) q₂, h => by
      simp only [Ctx.back] at h
      have h1 := (Path.cons.inj h).1
      injection h1 with _ _ h1
      have : b₁ = b₂ := (φ.e y).symm.injective h1
      subst this
      exact congrArg _ (Ctx.back_injective bk hbk (hc b₁) q₁ q₂ (eq_of_heq (Path.cons.inj h).2))
  | _, _, .ambiguity κ hc, .here, .here, _ => rfl
  | _, _, .ambiguity κ hc, .here, .cons (.amb _) _, h => by simp [Ctx.back] at h
  | _, _, .ambiguity κ hc, .cons (.amb _) _, .here, h => by simp [Ctx.back] at h
  | _, _, .ambiguity κ hc, .cons (.amb i₁) q₁, .cons (.amb i₂) q₂, h => by
      simp only [Ctx.back] at h
      have h1 := (Path.cons.inj h).1
      injection h1 with _ _ h1
      subst h1
      exact congrArg _ (Ctx.back_injective bk hbk (hc i₁) q₁ q₂ (eq_of_heq (Path.cons.inj h).2))
  | _, _, .chance κ p hc, .here, .here, _ => rfl
  | _, _, .chance κ p hc, .here, .cons (.chn _) _, h => by simp [Ctx.back] at h
  | _, _, .chance κ p hc, .cons (.chn _) _, .here, h => by simp [Ctx.back] at h
  | _, _, .chance κ p hc, .cons (.chn i₁) q₁, .cons (.chn i₂) q₂, h => by
      simp only [Ctx.back] at h
      have h1 := (Path.cons.inj h).1
      injection h1 with _ _ _ h1
      subst h1
      exact congrArg _ (Ctx.back_injective bk hbk (hc i₁) q₁ q₂ (eq_of_heq (Path.cons.inj h).2))

/-- the label `some z` of a position of the rewritten node's subtree comes from a position
with label `z` -/
theorem CAM.bk_label {t : GTree S O K} {t' : GTree (S.addLabel ι) O K} (l : CAM ι t t') :
    ∀ (q' : Path t') (z : S.Y), q'.subtree.label? = some (some z) →
      (CAM.bk l q').subtree.label? = some z := by
  cases l with
  | remove y e child =>
    intro q' z hq'
    cases q' with
    | here => simp [GTree.label?] at hq'
    | cons s r' =>
      cases s with
      | dec i =>
        show (r'.relabelBack (S.addLabelHom ι)).subtree.label? = some z
        have hq'' : r'.subtree.label? = some (some z) := hq'
        obtain ⟨a, ha, hab⟩ := Option.map_eq_some_iff.1 ((Path.label_relabelBack r').symm.trans hq'')
        rw [ha, Option.some_injective _ hab]

/-- if every label of `T` occurs at most once, so does every label of the rewritten tree -/
theorem CAM.uniq' {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}
    (h : Ctx (S.addLabelHom ι) (CAM ι) T T') {q : Path T'} (hloc : h.localPositions = [q])
    (hU : UniqM (fun _ => True) T) : UniqM (fun _ => True) T' := by
  intro z' _ q₁ q₂ h₁ h₂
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
    exact Ctx.back_injective CAM.bk CAM.bk_injective h q₁ q₂ (hU z trivial _ _ e1 e2)

/-! ### The theorems -/

/-- (PAM) holds for variant 1 under complete information -/
theorem lbods_PAMci : (lbods K).PAMci := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hpos hy _ hU r hr
  have hU' := CAM.uniq' h hpos (UniqM.of_countLabel fun z _ => hU z)
  show Rb_lbods _ G ε T' (q.append r) ≤ Rb_lbods ag G ε T (h.back CAM.bk (q.append r))
  rw [Rb_lbods_eq_pathSumV, Rb_lbods_eq_pathSumV]
  have key := CAM.pathSumV_le hy (gammaSpec ag y G ε hy) h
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
  linarith [key.1, key.2]

/-- (PAM) holds for variant 2 under complete information -/
theorem quwods_PAMci : (quwods (ownerInfos K)).PAMci := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hpos hy _ hU r hr
  have hU' := CAM.uniq' h hpos (UniqM.of_countLabel fun z _ => hU z)
  show Rb_quwods ownerInfo _ G ε T' (q.append r) ≤ Rb_quwods ownerInfo ag G ε T (h.back CAM.bk (q.append r))
  rw [Rb_quwods_eq_pathSumV _ G ε hT' hU', Rb_quwods_eq_pathSumV ag G ε hT (UniqM.of_countLabel fun z _ => hU z)]
  have key := CAM.pathSumV_le hy (mmTSpec ag y G ε hy) h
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
  linarith [key.1, key.2]

end Responsibility
