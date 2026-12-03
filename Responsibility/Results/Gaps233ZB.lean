import Responsibility.Results.RecallPAMt
import Responsibility.Results.Sweep12F

/-!
# Round 4 (agent C): (PAMci) for variant 5 and for 5^c

Variant 5 is variant 6 without the reachability filter.  Under complete information the class
of a position is the position itself, so in a scenario `(τ, r)` the path sum of `R_b^5` is the
*uncut* sum of the increases `W(c) − W(x)` of the least attainable likelihood at the group's
decisions along the path (`pathSum_riskZ_eq_zSum_odqsuw`; `zSum_odqsuw` is `zSum` of
`Results/RecallPAM.lean` without the cut at the first step the scenario does not take).

The induction of `CAM.zSum_le` goes through without the cut (`CAM.zSum_odqsuw_le`): at a branch the
scenario does not take (an outsider's other action, another ambiguity index, a chance branch of
probability `0`) the old and the new value of the node agree, and the induction hypothesis
`new sum − old sum ≤ W(child) − W'(child) ≤ 0` is all that is needed; at a chance node the
1-Lipschitz bound `Σ p W − Σ p W' ≥ W_i − W'_i` (from `sum_mul_sub_le`) covers every branch.
Hence `odqsuw_PAMci`.

For the outsiders' form (`odqsuw_PAMoutci`) the scenario `(CAM.Φ τ', ρ')` of the old tree has the
same least attainable likelihood at every node (`CAM.wZ_out`), so the uncut sums agree
(`CAM.zSum_odqsuw_out`).  With `RF.closure_PAMci`: `odqsuw_g_PAMci`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {S : Sig} {O : Type}

namespace Gaps233ZB

theorem lmax_all_eq {α : Type} (f : α → K) {l : List α} {q : α} (hl : ∀ x ∈ l, x = q) (hq : q ∈ l) :
    lmax f l = f q := by
  have := lmax_filter_singleton f (fun _ => true) hl hq
  simpa using this

section zsum
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
  (τ : Profile S)

/-- the increases of `wZ` at the group's decisions along the path (no cut) -/
def zSum_odqsuw : {t : GTree S O ℚ} → Res t → Path t → ℚ
  | _, _, .here => 0
  | t, ρ, .cons s p =>
      (if t.isGdec ag G then wZ ag G ε τ s.target (ρ.step s) - wZ ag G ε τ t ρ else 0) +
        zSum_odqsuw (ρ.step s) p

theorem zSum_odqsuw_cons {t : GTree S O ℚ} (ρ : Res t) (s : Step t) (p : Path s.target) :
    zSum_odqsuw ag G ε τ ρ (.cons s p) =
      (if t.isGdec ag G then wZ ag G ε τ s.target (ρ.step s) - wZ ag G ε τ t ρ else 0) +
        zSum_odqsuw ag G ε τ (ρ.step s) p := rfl

theorem pathSum_w_eq_zSum_odqsuw : ∀ {t : GTree S O ℚ} (ρ : Res t) (p : Path t),
    pathSum ag G t (fun x s => wAt ag G ε τ ρ (x.snoc s) - wAt ag G ε τ ρ x) p = zSum_odqsuw ag G ε τ ρ p
  | _, _, .here => by simp [pathSum, Path.prefixes, zSum_odqsuw]
  | t, ρ, .cons s p => by
      rw [pathSum_cons, zSum_odqsuw_cons]
      congr 1
      · have h1 : wAt ag G ε τ ρ (Path.here.snoc s) = wZ ag G ε τ s.target (ρ.step s) := by
          show wAt ag G ε τ ρ (Path.cons s .here) = _
          rw [wAt_cons, wAt_here]; rfl
        have h2 : wAt ag G ε τ ρ (.here : Path t) = wZ ag G ε τ t ρ := wAt_here ag G ε τ ρ
        simp only [h1, h2]
      · have e : ∀ (x : Path s.target) (s' : Step x.subtree),
            wAt ag G ε τ ρ ((Path.cons s x).snoc s') - wAt ag G ε τ ρ (.cons s x) =
              wAt ag G ε τ (ρ.step s) (x.snoc s') - wAt ag G ε τ (ρ.step s) x := by
          intro x s'
          have e1 : wAt ag G ε τ ρ ((Path.cons s x).snoc s') = wAt ag G ε τ (ρ.step s) (x.snoc s') :=
            wAt_cons ag G ε τ ρ s (x.snoc s')
          rw [e1, wAt_cons]
        rw [pathSum_congr ag G (fun x s' _ => e x s')]
        exact pathSum_w_eq_zSum_odqsuw (ρ.step s) p

/-- **variant 5 under complete information**: in every scenario the path sum is the uncut sum
of the increases of the least attainable likelihood -/
theorem pathSum_riskZ_eq_zSum_odqsuw {T : GTree S O ℚ} (hT : T.WF) (hU : UniqM (fun _ => True) T)
    (r : Res T) (p : Path T) :
    pathSum ag G T (riskZ ownerInfo ag G ε T τ r) p = zSum_odqsuw ag G ε τ r p := by
  rw [← pathSum_w_eq_zSum_odqsuw ag G ε τ r p]
  refine pathSum_congr ag G (fun x s hx => ?_) p
  obtain ⟨y, child, hxy, hyG⟩ := (GTree.isGdec_eq_true_iff ag G _).1 hx
  have hlab : x.subtree.label? = some y := by rw [hxy]; rfl
  obtain ⟨⟨y', a⟩, hsa⟩ : ∃ ya, s.actAt = some ya := by
    cases hact : s.actAt with
    | none =>
      have := Step.isDec_of_isGdec hx s
      rw [(Step.actAt_eq_none_iff s).1 hact] at this; cases this
    | some ya => exact ⟨ya, rfl⟩
  have hy' : y' = y := by
    have := Step.label_of_actAt s hsa
    rw [hlab] at this
    exact (Option.some.inj this).symm
  subst hy'
  unfold riskZ
  rw [hsa]
  dsimp only
  unfold cmax
  rw [lmax_all_eq _ (fun x' hx' => hU y' trivial x' x
      ((ownerInfo_mem_cls ag G hlab x').1 hx') hlab) (ownerInfo.self_mem T ag G x)]
  rw [pmin_likeAt_update_eq_snoc ag G ε τ hT r x s hsa hyG]
  rfl

end zsum

section transport
variable {I : Type} [DecidableEq I] {ι : Ix} (ag : OwnerMap S I) (ag' : (S.addLabel ι).Y → I)
  (G : Group I) (ε : Event O) [DecidablePred ε] (hag : ∀ y, ag' (some y) = ag y)
  (τ' : Profile (S.addLabel ι))
include hag

theorem zSum_odqsuw_relabelA : ∀ {t : GTree S O ℚ} (ρ' : Res (t.relabel (S.addLabelHom ι)))
    (q : Path (t.relabel (S.addLabelHom ι))),
    zSum_odqsuw ag' G ε τ' ρ' q = zSum_odqsuw ag G ε (Profile.pullA τ') ρ'.relabelBackA (q.relabelBack (S.addLabelHom ι))
  | .outcome _, _, .here => rfl
  | .decision _ _, _, .here => rfl
  | .ambiguity _ _, _, .here => rfl
  | .chance _ _ _, _, .here => rfl
  | .decision z child, ρ', .cons (.dec b) q => by
      have ih := zSum_odqsuw_relabelA (t := child ((S.addLabelHom ι).actBack b)) (ρ' b) q
      have e1 := GTree.isGdec_relabelA (G := G) hag (GTree.decision z child)
      have e2 := wZ_relabelA ag ag' G ε hag τ' (child ((S.addLabelHom ι).actBack b)) (ρ' b)
      have e3 := wZ_relabelA ag ag' G ε hag τ' (GTree.decision z child) ρ'
      have L : zSum_odqsuw ag' G ε τ' ρ' (.cons (.dec b) q) =
          (if ((GTree.decision z child).relabel (S.addLabelHom ι)).isGdec ag' G then
            wZ ag' G ε τ' ((child ((S.addLabelHom ι).actBack b)).relabel (S.addLabelHom ι)) (ρ' b) -
              wZ ag' G ε τ' ((GTree.decision z child).relabel (S.addLabelHom ι)) ρ' else 0) +
          zSum_odqsuw ag' G ε τ' (ρ' b) q := rfl
      have R1 : (Path.cons (.dec b) q : Path ((GTree.decision z child).relabel (S.addLabelHom ι))).relabelBack
          (S.addLabelHom ι) = Path.cons (t := GTree.decision z child) (.dec ((S.addLabelHom ι).actBack b))
            (q.relabelBack (S.addLabelHom ι)) := rfl
      have R2 : zSum_odqsuw ag G ε (Profile.pullA τ') ρ'.relabelBackA
            (Path.cons (t := GTree.decision z child) (.dec ((S.addLabelHom ι).actBack b))
              (q.relabelBack (S.addLabelHom ι))) =
          (if (GTree.decision z child).isGdec ag G then
            wZ ag G ε (Profile.pullA τ') (child ((S.addLabelHom ι).actBack b)) (ρ' b).relabelBackA -
              wZ ag G ε (Profile.pullA τ') (GTree.decision z child) ρ'.relabelBackA else 0) +
          zSum_odqsuw ag G ε (Profile.pullA τ') (ρ' b).relabelBackA (q.relabelBack (S.addLabelHom ι)) := rfl
      rw [L, R1, R2]
      exact congrArg₂ (· + ·) (ite_congr_bool e1 (congrArg₂ (· - ·) e2 e3)) ih
  | .ambiguity κ child, (i, ρ'), .cons (.amb j) q => by
      have ih := zSum_odqsuw_relabelA (t := child j) (ρ' j) q
      have e1 := GTree.isGdec_relabelA (G := G) hag (GTree.ambiguity κ child)
      have e2 := wZ_relabelA ag ag' G ε hag τ' (child j) (ρ' j)
      have e3 := wZ_relabelA ag ag' G ε hag τ' (GTree.ambiguity κ child) (i, ρ')
      have L : zSum_odqsuw ag' G ε τ' (t := (GTree.ambiguity κ child).relabel (S.addLabelHom ι)) (i, ρ')
            (.cons (.amb j) q) =
          (if ((GTree.ambiguity κ child).relabel (S.addLabelHom ι)).isGdec ag' G then
            wZ ag' G ε τ' ((child j).relabel (S.addLabelHom ι)) (ρ' j) -
              wZ ag' G ε τ' ((GTree.ambiguity κ child).relabel (S.addLabelHom ι)) (i, ρ') else 0) +
          zSum_odqsuw ag' G ε τ' (ρ' j) q := rfl
      have R1 : (Path.cons (.amb j) q : Path ((GTree.ambiguity κ child).relabel (S.addLabelHom ι))).relabelBack
          (S.addLabelHom ι) = Path.cons (t := GTree.ambiguity κ child) (.amb j)
            (q.relabelBack (S.addLabelHom ι)) := rfl
      have R2 : zSum_odqsuw ag G ε (Profile.pullA τ') (Res.relabelBackA (t := GTree.ambiguity κ child) (i, ρ'))
            (Path.cons (t := GTree.ambiguity κ child) (.amb j) (q.relabelBack (S.addLabelHom ι))) =
          (if (GTree.ambiguity κ child).isGdec ag G then
            wZ ag G ε (Profile.pullA τ') (child j) (ρ' j).relabelBackA -
              wZ ag G ε (Profile.pullA τ') (GTree.ambiguity κ child)
                (Res.relabelBackA (t := GTree.ambiguity κ child) (i, ρ')) else 0) +
          zSum_odqsuw ag G ε (Profile.pullA τ') (ρ' j).relabelBackA (q.relabelBack (S.addLabelHom ι)) := rfl
      rw [L, R1, R2]
      exact congrArg₂ (· + ·) (ite_congr_bool e1 (congrArg₂ (· - ·) e2 e3)) ih
  | .chance κ p child, ρ', .cons (.chn j) q => by
      have ih := zSum_odqsuw_relabelA (t := child j) (ρ' j) q
      have e1 := GTree.isGdec_relabelA (G := G) hag (GTree.chance κ p child)
      have e2 := wZ_relabelA ag ag' G ε hag τ' (child j) (ρ' j)
      have e3 := wZ_relabelA ag ag' G ε hag τ' (GTree.chance κ p child) ρ'
      have L : zSum_odqsuw ag' G ε τ' ρ' (.cons (.chn j) q) =
          (if ((GTree.chance κ p child).relabel (S.addLabelHom ι)).isGdec ag' G then
            wZ ag' G ε τ' ((child j).relabel (S.addLabelHom ι)) (ρ' j) -
              wZ ag' G ε τ' ((GTree.chance κ p child).relabel (S.addLabelHom ι)) ρ' else 0) +
          zSum_odqsuw ag' G ε τ' (ρ' j) q := rfl
      have R1 : (Path.cons (.chn j) q : Path ((GTree.chance κ p child).relabel (S.addLabelHom ι))).relabelBack
          (S.addLabelHom ι) = Path.cons (t := GTree.chance κ p child) (.chn j)
            (q.relabelBack (S.addLabelHom ι)) := rfl
      have R2 : zSum_odqsuw ag G ε (Profile.pullA τ') ρ'.relabelBackA
            (Path.cons (t := GTree.chance κ p child) (.chn j) (q.relabelBack (S.addLabelHom ι))) =
          (if (GTree.chance κ p child).isGdec ag G then
            wZ ag G ε (Profile.pullA τ') (child j) (ρ' j).relabelBackA -
              wZ ag G ε (Profile.pullA τ') (GTree.chance κ p child) ρ'.relabelBackA else 0) +
          zSum_odqsuw ag G ε (Profile.pullA τ') (ρ' j).relabelBackA (q.relabelBack (S.addLabelHom ι)) := rfl
      rw [L, R1, R2]
      exact congrArg₂ (· + ·) (ite_congr_bool e1 (congrArg₂ (· - ·) e2 e3)) ih

end transport

section unfold
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
  (τ : Profile S)

theorem zSum_odqsuw_dec {z : S.Y} {child : S.Act z → GTree S O ℚ} (ρ : Res (.decision z child)) (a : S.Act z)
    (p : Path (Step.dec (child := child) a).target) :
    zSum_odqsuw ag G ε τ ρ (Path.cons (.dec a) p) =
      (if ag z ∈ G then wZ ag G ε τ (child a) (ρ a) - wZ ag G ε τ (.decision z child) ρ else 0) +
        zSum_odqsuw ag G ε τ (ρ a) p := by
  rw [zSum_odqsuw_cons]
  simp only [GTree.isGdec, decide_eq_true_eq]
  rfl

theorem zSum_odqsuw_amb {κ : Ix} {child : κ.T → GTree S O ℚ} (i : κ.T) (ρ : (j : κ.T) → Res (child j)) (j : κ.T)
    (p : Path (Step.amb (child := child) j).target) :
    zSum_odqsuw ag G ε τ (t := .ambiguity κ child) (i, ρ) (Path.cons (.amb j) p) = zSum_odqsuw ag G ε τ (ρ j) p := by
  show (if (GTree.ambiguity κ child).isGdec ag G then
      wZ ag G ε τ (child j) (ρ j) - wZ ag G ε τ (.ambiguity κ child) (i, ρ) else 0) +
    zSum_odqsuw ag G ε τ (ρ j) p = _
  simp [GTree.isGdec]

theorem zSum_odqsuw_chn {κ : Ix} {pr : κ.T → ℚ} {child : κ.T → GTree S O ℚ} (ρ : Res (.chance κ pr child))
    (j : κ.T) (p : Path (Step.chn (p := pr) (child := child) j).target) :
    zSum_odqsuw ag G ε τ ρ (Path.cons (.chn j) p) = zSum_odqsuw ag G ε τ (ρ j) p := by
  rw [zSum_odqsuw_cons]
  simp only [GTree.isGdec, Bool.false_eq_true, ite_false, zero_add]
  rfl

end unfold

section main
variable {I : Type} [DecidableEq I] {ι : Ix} {ag : OwnerMap S I} {y : S.Y} {G : Group I}
  {ε : Event O} [DecidablePred ε]

/-- the claim of the main induction (uncut sums) -/
def PGoal_odqsuw (ag : OwnerMap S I) (y : S.Y) (G : Group I) (ε : Event O) [DecidablePred ε]
    (τ' : Profile (S.addLabel ι)) {T : GTree S O ℚ} {T' : GTree (S.addLabel ι) O ℚ}
    (h : Ctx (S.addLabelHom ι) (CAM ι) T T') (ρ' : Res T') (p' : Path T') : Prop :=
  wZ ag G ε (Profile.pullA τ') T (h.resBk CAM.R ρ') ≤ wZ (CAM.ag' ag y) G ε τ' T' ρ' ∧
    zSum_odqsuw (CAM.ag' ag y) G ε τ' ρ' p' -
        zSum_odqsuw ag G ε (Profile.pullA τ') (h.resBk CAM.R ρ') (h.back CAM.bk p') ≤
      wZ ag G ε (Profile.pullA τ') T (h.resBk CAM.R ρ') - wZ (CAM.ag' ag y) G ε τ' T' ρ'

theorem pgoal_odqsuw_local (hy : ag y ∈ G) (τ') {child : S.Act y → GTree S O ℚ} (e : S.Act y ≃ (Ix.opt ι).T)
    (hwf : (GTree.decision y child).WF)
    (hwf' : (GTree.decision (S := S.addLabel ι) none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)).WF)
    (ρ' : Res (GTree.decision (S := S.addLabel ι) none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)))
    (i : ι.T) (r' : Path ((child (e.symm (some i))).relabel (S.addLabelHom ι))) :
    PGoal_odqsuw ag y G ε τ' (.here (CAM.remove y e child)) ρ' (.cons (.dec i) r') := by
  unfold PGoal_odqsuw
  have hag := CAM.hag ag y
  have hres : (Ctx.here (CAM.remove y e child) : Ctx (S.addLabelHom ι) (CAM ι) _ _).resBk CAM.R ρ' =
      CAM.res e child ρ' := rfl
  have hback : (Ctx.here (CAM.remove y e child) : Ctx (S.addLabelHom ι) (CAM ι) _ _).back CAM.bk
      (.cons (.dec i) r') = Path.cons (t := .decision y child) (.dec (e.symm (some i)))
        (r'.relabelBack (S.addLabelHom ι)) := rfl
  rw [hres, hback]
  have hT := wZ_decision_G ag G ε (Profile.pullA τ') hwf hy (CAM.res e child ρ')
  have hT' := wZ_decision_G (CAM.ag' ag y) G ε τ' hwf' (show CAM.ag' ag y none ∈ G from hy) ρ'
  have hc : ∀ j, wZ (CAM.ag' ag y) G ε τ' ((child (e.symm (some j))).relabel (S.addLabelHom ι)) (ρ' j) =
      wZ ag G ε (Profile.pullA τ') (child (e.symm (some j))) (CAM.res e child ρ' (e.symm (some j))) := by
    intro j
    rw [CAM.res_spec]
    exact wZ_relabelA ag (CAM.ag' ag y) G ε hag τ' _ (ρ' j)
  have h1 : wZ ag G ε (Profile.pullA τ') (.decision y child) (CAM.res e child ρ') ≤
      wZ (CAM.ag' ag y) G ε τ' _ ρ' := by
    rw [hT, hT']
    exact le_lmin _ (Ix.elems_ne_nil _) fun j _ =>
      (lmin_le _ (Ix.mem_elems _ (e.symm (some j)))).trans (le_of_eq (hc j).symm)
  refine ⟨h1, ?_⟩
  have hL := zSum_odqsuw_dec (CAM.ag' ag y) G ε τ' (z := none)
    (child := fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)) ρ' i r'
  have hR := zSum_odqsuw_dec ag G ε (Profile.pullA τ') (z := y) (child := child) (CAM.res e child ρ')
    (e.symm (some i)) (r'.relabelBack (S.addLabelHom ι))
  have hz := zSum_odqsuw_relabelA ag (CAM.ag' ag y) G ε hag τ' (t := child (e.symm (some i))) (ρ' i) r'
  rw [← CAM.res_spec e child ρ' i] at hz
  rw [hL, hR, if_pos (show CAM.ag' ag y none ∈ G from hy), if_pos hy, hz, hc i]
  linarith

theorem pgoal_odqsuw_dec (τ') {z : S.Y} {child : S.Act z → GTree S O ℚ}
    {child' : (S.addLabel ι).Act ((S.addLabelHom ι).f z) → GTree (S.addLabel ι) O ℚ}
    (hc : ∀ b, Ctx (S.addLabelHom ι) (CAM ι) (child ((S.addLabelHom ι).actBack b)) (child' b))
    (hwf : (GTree.decision z child).WF) (hwf' : (GTree.decision ((S.addLabelHom ι).f z) child').WF)
    (ρ' : Res (GTree.decision ((S.addLabelHom ι).f z) child')) (b : (S.addLabel ι).Act ((S.addLabelHom ι).f z))
    (p'' : Path (Step.dec (child := child') b).target)
    (hoth : ∀ a, a ≠ b → wZ (CAM.ag' ag y) G ε τ' (child' a) (ρ' a) =
          wZ ag G ε (Profile.pullA τ') (child ((S.addLabelHom ι).actBack a)) ((hc a).resBk CAM.R (ρ' a)))
    (ih : PGoal_odqsuw ag y G ε τ' (hc b) (ρ' b) p'') :
    PGoal_odqsuw ag y G ε τ' (.decision z hc) ρ' (.cons (.dec b) p'') := by
  unfold PGoal_odqsuw at ih ⊢
  have hres : (Ctx.decision z hc : Ctx (S.addLabelHom ι) (CAM ι) _ _).resBk CAM.R ρ' =
      fun a => (hc a).resBk CAM.R (ρ' a) := rfl
  have hback : (Ctx.decision z hc : Ctx (S.addLabelHom ι) (CAM ι) _ _).back CAM.bk (.cons (.dec b) p'') =
      Path.cons (t := .decision z child) (.dec ((S.addLabelHom ι).actBack b)) ((hc b).back CAM.bk p'') := rfl
  rw [hres, hback]
  have hL := zSum_odqsuw_dec (CAM.ag' ag y) G ε τ' (z := (S.addLabelHom ι).f z) (child := child') ρ' b p''
  have hR := zSum_odqsuw_dec ag G ε (Profile.pullA τ') (z := z) (child := child)
    (fun a => (hc a).resBk CAM.R (ρ' a)) ((S.addLabelHom ι).actBack b) ((hc b).back CAM.bk p'')
  erw [hL, hR]
  have hzG : CAM.ag' ag y ((S.addLabelHom ι).f z) ∈ G ↔ ag z ∈ G := Iff.rfl
  by_cases hz : ag z ∈ G
  · have hT := wZ_decision_G ag G ε (Profile.pullA τ') hwf hz (fun a => (hc a).resBk CAM.R (ρ' a))
    have hT' := wZ_decision_G (CAM.ag' ag y) G ε τ' hwf' (hzG.2 hz) ρ'
    have hspec : lmin (fun a => wZ ag G ε (Profile.pullA τ') (child ((S.addLabelHom ι).actBack a))
          ((hc a).resBk CAM.R (ρ' a))) ((S.addLabel ι).act ((S.addLabelHom ι).f z)).elems ≤
        lmin (fun a => wZ (CAM.ag' ag y) G ε τ' (child' a) (ρ' a))
          ((S.addLabel ι).act ((S.addLabelHom ι).f z)).elems ∧
        lmin (fun a => wZ (CAM.ag' ag y) G ε τ' (child' a) (ρ' a))
            ((S.addLabel ι).act ((S.addLabelHom ι).f z)).elems -
          lmin (fun a => wZ ag G ε (Profile.pullA τ') (child ((S.addLabelHom ι).actBack a))
            ((hc a).resBk CAM.R (ρ' a))) ((S.addLabel ι).act ((S.addLabelHom ι).f z)).elems ≤
        wZ (CAM.ag' ag y) G ε τ' (child' b) (ρ' b) -
          wZ ag G ε (Profile.pullA τ') (child ((S.addLabelHom ι).actBack b)) ((hc b).resBk CAM.R (ρ' b)) :=
      lmin_sub_le (Ix.elems_ne_nil _) (Ix.mem_elems _ b) (fun a _ hab => hoth a hab) ih.1
    have hT2 : wZ ag G ε (Profile.pullA τ') (.decision z child) (fun a => (hc a).resBk CAM.R (ρ' a)) =
        lmin (fun a => wZ ag G ε (Profile.pullA τ') (child ((S.addLabelHom ι).actBack a))
          ((hc a).resBk CAM.R (ρ' a))) ((S.addLabel ι).act ((S.addLabelHom ι).f z)).elems := hT
    rw [← hT2, ← hT'] at hspec
    refine ⟨hspec.1, ?_⟩
    rw [if_pos (hzG.2 hz), if_pos hz]
    show wZ (CAM.ag' ag y) G ε τ' (child' b) (ρ' b) -
        wZ (CAM.ag' ag y) G ε τ' (.decision ((S.addLabelHom ι).f z) child') ρ' +
        zSum_odqsuw (CAM.ag' ag y) G ε τ' (ρ' b) p'' -
      ((wZ ag G ε (Profile.pullA τ') (child ((S.addLabelHom ι).actBack b)) ((hc b).resBk CAM.R (ρ' b)) -
        wZ ag G ε (Profile.pullA τ') (.decision z child) (fun a => (hc a).resBk CAM.R (ρ' a))) +
        zSum_odqsuw ag G ε (Profile.pullA τ') ((hc b).resBk CAM.R (ρ' b)) ((hc b).back CAM.bk p'')) ≤
      wZ ag G ε (Profile.pullA τ') (.decision z child) (fun a => (hc a).resBk CAM.R (ρ' a)) -
        wZ (CAM.ag' ag y) G ε τ' (.decision ((S.addLabelHom ι).f z) child') ρ'
    have := ih.2
    have := hspec.2
    linarith
  · have hT := wZ_decision_notG ag G ε (Profile.pullA τ') hz (fun a => (hc a).resBk CAM.R (ρ' a))
    have hT' := wZ_decision_notG (CAM.ag' ag y) G ε τ' (fun h' => hz (hzG.1 h')) ρ'
    rw [if_neg (fun h' => hz (hzG.1 h')), if_neg hz, zero_add, zero_add]
    by_cases hb : τ' ((S.addLabelHom ι).f z) = b
    · subst hb
      refine ⟨?_, ?_⟩
      · calc wZ ag G ε (Profile.pullA τ') (.decision z child) (fun a => (hc a).resBk CAM.R (ρ' a)) = _ := hT
          _ ≤ _ := ih.1
          _ = wZ (CAM.ag' ag y) G ε τ' (.decision ((S.addLabelHom ι).f z) child') ρ' := hT'.symm
      · calc _ ≤ _ := ih.2
          _ = wZ ag G ε (Profile.pullA τ') (.decision z child) (fun a => (hc a).resBk CAM.R (ρ' a)) - wZ (CAM.ag' ag y) G ε τ' (.decision ((S.addLabelHom ι).f z) child') ρ' := congrArg₂ (· - ·) hT.symm hT'.symm
    · have e := hoth (τ' ((S.addLabelHom ι).f z)) hb
      have e2 : wZ ag G ε (Profile.pullA τ') (.decision z child) (fun a => (hc a).resBk CAM.R (ρ' a)) = wZ (CAM.ag' ag y) G ε τ' (.decision ((S.addLabelHom ι).f z) child') ρ' := hT.trans (e.symm.trans hT'.symm)
      refine ⟨le_of_eq e2, ?_⟩
      have h0 := ih.1
      have h1 := ih.2
      refine le_trans (le_trans h1 (by linarith : _ ≤ (0 : ℚ))) (le_of_eq ?_)
      exact (sub_eq_zero.2 e2).symm

theorem pgoal_odqsuw_amb (τ') {κ : Ix} {child : κ.T → GTree S O ℚ} {child' : κ.T → GTree (S.addLabel ι) O ℚ}
    (hc : ∀ j, Ctx (S.addLabelHom ι) (CAM ι) (child j) (child' j))
    (i0 : κ.T) (ρ' : (j : κ.T) → Res (child' j)) (i : κ.T) (p'' : Path (Step.amb (child := child') i).target)
    (hoth : ∀ j, j ≠ i → wZ (CAM.ag' ag y) G ε τ' (child' j) (ρ' j) =
          wZ ag G ε (Profile.pullA τ') (child j) ((hc j).resBk CAM.R (ρ' j)))
    (ih : PGoal_odqsuw ag y G ε τ' (hc i) (ρ' i) p'') :
    PGoal_odqsuw ag y G ε τ' (.ambiguity κ hc) (i0, ρ') (.cons (.amb i) p'') := by
  unfold PGoal_odqsuw at ih ⊢
  have hres : (Ctx.ambiguity κ hc : Ctx (S.addLabelHom ι) (CAM ι) _ _).resBk CAM.R (i0, ρ') =
      (i0, fun j => (hc j).resBk CAM.R (ρ' j)) := rfl
  have hback : (Ctx.ambiguity κ hc : Ctx (S.addLabelHom ι) (CAM ι) _ _).back CAM.bk (.cons (.amb i) p'') =
      Path.cons (t := .ambiguity κ child) (.amb i) ((hc i).back CAM.bk p'') := rfl
  rw [hres, hback]
  erw [zSum_odqsuw_amb, zSum_odqsuw_amb]
  show wZ ag G ε (Profile.pullA τ') (child i0) ((hc i0).resBk CAM.R (ρ' i0)) ≤
      wZ (CAM.ag' ag y) G ε τ' (child' i0) (ρ' i0) ∧ _ ≤
    wZ ag G ε (Profile.pullA τ') (child i0) ((hc i0).resBk CAM.R (ρ' i0)) -
      wZ (CAM.ag' ag y) G ε τ' (child' i0) (ρ' i0)
  by_cases hi : i0 = i
  · subst hi
    exact ih
  · have e := hoth i0 hi
    refine ⟨le_of_eq e.symm, ?_⟩
    rw [e, sub_self]
    have := ih.1
    have := ih.2
    linarith

theorem pgoal_odqsuw_chn (τ') {κ : Ix} {pr : κ.T → ℚ} {child : κ.T → GTree S O ℚ}
    {child' : κ.T → GTree (S.addLabel ι) O ℚ}
    (hc : ∀ j, Ctx (S.addLabelHom ι) (CAM ι) (child j) (child' j))
    (hwf : (GTree.chance κ pr child).WF) (hwf' : (GTree.chance κ pr child').WF)
    (hU : UniqM (fun _ => True) (GTree.chance κ pr child)) (hU' : UniqM (fun _ => True) (GTree.chance κ pr child'))
    (ρ' : Res (GTree.chance κ pr child')) (i : κ.T) (p'' : Path (Step.chn (p := pr) (child := child') i).target)
    (hoth : ∀ j, j ≠ i → wZ (CAM.ag' ag y) G ε τ' (child' j) (ρ' j) =
          wZ ag G ε (Profile.pullA τ') (child j) ((hc j).resBk CAM.R (ρ' j)))
    (ih : PGoal_odqsuw ag y G ε τ' (hc i) (ρ' i) p'') :
    PGoal_odqsuw ag y G ε τ' (.chance κ pr hc) ρ' (.cons (.chn i) p'') := by
  unfold PGoal_odqsuw at ih ⊢
  have hres : (Ctx.chance κ pr hc : Ctx (S.addLabelHom ι) (CAM ι) _ _).resBk CAM.R ρ' =
      fun j => (hc j).resBk CAM.R (ρ' j) := rfl
  have hback : (Ctx.chance κ pr hc : Ctx (S.addLabelHom ι) (CAM ι) _ _).back CAM.bk (.cons (.chn i) p'') =
      Path.cons (t := .chance κ pr child) (.chn i) ((hc i).back CAM.bk p'') := rfl
  rw [hres, hback]
  erw [zSum_odqsuw_chn, zSum_odqsuw_chn]
  have hT := wZ_chance ag G ε (Profile.pullA τ') hwf.chance.1 hU.disj_chance
    (fun j => (hc j).resBk CAM.R (ρ' j))
  have hT' := wZ_chance (CAM.ag' ag y) G ε τ' hwf'.chance.1 hU'.disj_chance ρ'
  have hspec : (κ.elems.map fun j => pr j * wZ ag G ε (Profile.pullA τ') (child j) ((hc j).resBk CAM.R (ρ' j))).sum ≤ (κ.elems.map fun j => pr j * wZ (CAM.ag' ag y) G ε τ' (child' j) (ρ' j)).sum ∧ (κ.elems.map fun j => pr j * wZ (CAM.ag' ag y) G ε τ' (child' j) (ρ' j)).sum - (κ.elems.map fun j => pr j * wZ ag G ε (Profile.pullA τ') (child j) ((hc j).resBk CAM.R (ρ' j))).sum ≤
      wZ (CAM.ag' ag y) G ε τ' (child' i) (ρ' i) -
        wZ ag G ε (Profile.pullA τ') (child i) ((hc i).resBk CAM.R (ρ' i)) :=
    sum_mul_sub_le (Ix.mem_elems _ i) (fun j _ => hwf.chance.1 j) hwf.chance.2.1
      (fun j _ hj => hoth j hj) ih.1
  rw [← hT, ← hT'] at hspec
  refine ⟨hspec.1, ?_⟩
  have := ih.2
  have := hspec.2
  linarith

/-- **the uncut scenario induction** -/
theorem CAM.zSum_odqsuw_le (hy : ag y ∈ G) (τ' : Profile (S.addLabel ι)) :
    ∀ {T : GTree S O ℚ} {T' : GTree (S.addLabel ι) O ℚ} (h : Ctx (S.addLabelHom ι) (CAM ι) T T'),
      (∀ {t t'} (l : CAM ι t t'), ⟨t, t', l⟩ ∈ h.locals → l.label = y) →
      T.WF → T'.WF → UniqM (fun _ => True) T → UniqM (fun _ => True) T' →
      h.localPositions ≠ [] → ∀ (ρ' : Res T') (p' : Path T'), p'.subtree.isOutcome = true →
      (∀ q ∈ h.localPositions, ∃ r, p' = q.append r) →
        PGoal_odqsuw ag y G ε τ' h ρ' p'
  | _, _, .outcome _, _, _, _, _, _, hne, _, _, _, _ => absurd rfl hne
  | _, _, .here (.remove y' e child), _, _, _, _, _, _, _, .here, hp, _ => by cases hp
  | _, _, .here (.remove y' e child), hlab, hwf, hwf', _, _, _, ρ', .cons (.dec i) r', _, _ => by
      have hy' : y' = y := hlab (.remove y' e child) List.mem_cons_self
      subst hy'
      exact pgoal_odqsuw_local hy τ' e hwf hwf' ρ' i r'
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
      have ih := CAM.zSum_odqsuw_le hy τ' (hc b)
        (fun l hl => hlab l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
        (hwf.decision _) (hwf'.decision b) (hU.step (.dec ((S.addLabelHom ι).actBack b)))
        (hU'.step (.dec b)) hne_b (ρ' b) p'' hp hall_b
      have hoth : ∀ a, a ≠ b → wZ (CAM.ag' ag y) G ε τ' (child' a) (ρ' a) =
          wZ ag G ε (Profile.pullA τ') (child ((S.addLabelHom ι).actBack a)) ((hc a).resBk CAM.R (ρ' a)) :=
        fun a hab => wZ_resBk_of_nil ag (CAM.ag' ag y) G ε hag τ' (hc a)
          (Ctx.locals_eq_nil (hc a) (hnil a hab)) (hwf.decision _) (ρ' a)
      exact pgoal_odqsuw_dec τ' hc hwf hwf' ρ' b p'' hoth ih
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
      have ih := CAM.zSum_odqsuw_le hy τ' (hc i)
        (fun l hl => hlab l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (hwf.ambiguity i) (hwf'.ambiguity i) (hU.step (.amb i)) (hU'.step (.amb i)) hne_i (ρ' i) p''
        hp hall_i
      have hoth : ∀ j, j ≠ i → wZ (CAM.ag' ag y) G ε τ' (child' j) (ρ' j) =
          wZ ag G ε (Profile.pullA τ') (child j) ((hc j).resBk CAM.R (ρ' j)) :=
        fun j hj => wZ_resBk_of_nil ag (CAM.ag' ag y) G ε hag τ' (hc j)
          (Ctx.locals_eq_nil (hc j) (hnil j hj)) (hwf.ambiguity _) (ρ' j)
      exact pgoal_odqsuw_amb τ' hc i0 ρ' i p'' hoth ih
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
      have ih := CAM.zSum_odqsuw_le hy τ' (hc i)
        (fun l hl => hlab l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (hwf.chance.2.2 i) (hwf'.chance.2.2 i) (hU.step (.chn i)) (hU'.step (.chn i)) hne_i (ρ' i) p''
        hp hall_i
      have hoth : ∀ j, j ≠ i → wZ (CAM.ag' ag y) G ε τ' (child' j) (ρ' j) =
          wZ ag G ε (Profile.pullA τ') (child j) ((hc j).resBk CAM.R (ρ' j)) :=
        fun j hj => wZ_resBk_of_nil ag (CAM.ag' ag y) G ε hag τ' (hc j)
          (Ctx.locals_eq_nil (hc j) (hnil j hj)) (hwf.chance.2.2 _) (ρ' j)
      exact pgoal_odqsuw_chn τ' hc hwf hwf' hU hU' ρ' i p'' hoth ih

end main

/-! ### The outsiders' case -/

open RecallPAMt

section out
variable {I : Type} [DecidableEq I] {ι : Ix} (ag : OwnerMap S I) (y : S.Y) (G : Group I) (ε : Event O)
  [DecidablePred ε] (τ' : Profile (S.addLabel ι)) (τ : Profile S)

theorem zSum_odqsuw_congr_tau {τ₁ τ₂ : Profile S} : ∀ {t : GTree S O ℚ} (ρ : Res t) (p : Path t),
    (∀ z ∈ t.decLabels, τ₁ z = τ₂ z) → zSum_odqsuw ag G ε τ₁ ρ p = zSum_odqsuw ag G ε τ₂ ρ p
  | _, _, .here, _ => rfl
  | t, ρ, .cons s p, h => by
      have hs : ∀ z ∈ s.target.decLabels, τ₁ z = τ₂ z := fun z hz =>
        h z (GTree.decLabels_subtree (Path.cons s Path.here) hz)
      rw [zSum_odqsuw_cons, zSum_odqsuw_cons, wZ_congr_tau ag G ε t ρ h, wZ_congr_tau ag G ε _ _ hs,
        zSum_odqsuw_congr_tau (ρ.step s) p hs]

/-- at a node the group does not own, the uncut path sums agree -/
theorem CAM.zSum_odqsuw_out (hy : ag y ∉ G) : ∀ {T : GTree S O ℚ} {T' : GTree (S.addLabel ι) O ℚ}
    (h : Ctx (S.addLabelHom ι) (CAM ι) T T'),
    (∀ {t t'} (l : CAM ι t t'), ⟨t, t', l⟩ ∈ h.locals → l.label = y ∧ CAM.agreeL τ' τ l) →
    T.WF → T'.WF → UniqM (fun _ => True) T → UniqM (fun _ => True) T' →
    (∀ z, some z ∈ T'.decLabels → τ z = τ' (some z)) →
    ∀ ρ' (p' : Path T'), zSum_odqsuw (CAM.ag' ag y) G ε τ' ρ' p' =
      zSum_odqsuw ag G ε τ (h.resBk CAM.R ρ') (h.back CAM.bk p')
  | _, _, .outcome _, _, _, _, _, _, _, _, .here => rfl
  | _, _, .here (.remove _ _ _), _, _, _, _, _, _, _, .here => rfl
  | _, _, .here (.remove y₀ e child), hl, _, _, _, _, hτ, ρ', .cons (.dec i) r' => by
      have hy₀ : y₀ = y := (hl (.remove y₀ e child) List.mem_cons_self).1
      subst hy₀
      have hres : (Ctx.here (CAM.remove y₀ e child) : Ctx (S.addLabelHom ι) (CAM ι) _ _).resBk CAM.R ρ' =
          CAM.res e child ρ' := rfl
      have hback : (Ctx.here (CAM.remove y₀ e child) : Ctx (S.addLabelHom ι) (CAM ι) _ _).back CAM.bk
          (.cons (.dec i) r') = Path.cons (t := .decision y₀ child) (.dec (e.symm (some i)))
            (r'.relabelBack (S.addLabelHom ι)) := rfl
      rw [hres, hback]
      have hL := zSum_odqsuw_dec (CAM.ag' ag y₀) G ε τ' (z := none)
        (child := fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)) ρ' i r'
      have hR := zSum_odqsuw_dec ag G ε τ (z := y₀) (child := child) (CAM.res e child ρ')
        (e.symm (some i)) (r'.relabelBack (S.addLabelHom ι))
      rw [hL, hR, if_neg (show CAM.ag' ag y₀ none ∉ G from hy), if_neg hy, zero_add, zero_add]
      have hz := zSum_odqsuw_relabelA ag (CAM.ag' ag y₀) G ε (CAM.hag ag y₀) τ'
        (t := child (e.symm (some i))) (ρ' i) r'
      rw [← CAM.res_spec e child ρ' i] at hz
      rw [hz]
      exact zSum_odqsuw_congr_tau ag G ε _ _ fun z hz' => (hτ z (GTree.mem_decLabels_decision.2
        (Or.inr ⟨i, (relabel_dec _ _).2 ⟨z, hz', rfl⟩⟩))).symm
  | _, _, .decision _ _, _, _, _, _, _, _, _, .here => rfl
  | _, _, @Ctx.decision _ _ _ _ _ _ z child child' hc, hl, hwf, hwf', hU, hU', hτ, ρ', .cons (.dec b) p'' => by
      have hlb : ∀ {t t'} (l : CAM ι t t'), ⟨t, t', l⟩ ∈ (hc b).locals →
          l.label = y ∧ CAM.agreeL τ' τ l :=
        fun l hl' => hl l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl'⟩)
      have hτb : ∀ z', some z' ∈ (child' b).decLabels → τ z' = τ' (some z') :=
        fun z' hz' => hτ z' (GTree.mem_decLabels_decision.2 (Or.inr ⟨b, hz'⟩))
      have hW := CAM.wZ_out ag y G ε τ' τ hy (.decision z hc) hl hwf hwf' hU hU' hτ ρ'
      have hWb := CAM.wZ_out ag y G ε τ' τ hy (hc b) hlb (hwf.decision _) (hwf'.decision b)
        (hU.step (.dec ((S.addLabelHom ι).actBack b))) (hU'.step (.dec b)) hτb (ρ' b)
      have hih := CAM.zSum_odqsuw_out hy (hc b) hlb (hwf.decision _) (hwf'.decision b)
        (hU.step (.dec ((S.addLabelHom ι).actBack b))) (hU'.step (.dec b)) hτb (ρ' b) p''
      have hres : (Ctx.decision z hc : Ctx (S.addLabelHom ι) (CAM ι) _ _).resBk CAM.R ρ' =
          fun a => (hc a).resBk CAM.R (ρ' a) := rfl
      have hback : (Ctx.decision z hc : Ctx (S.addLabelHom ι) (CAM ι) _ _).back CAM.bk
          (.cons (.dec b) p'') = Path.cons (t := .decision z child)
            (.dec ((S.addLabelHom ι).actBack b)) ((hc b).back CAM.bk p'') := rfl
      rw [hres] at hW
      rw [hres, hback]
      have hL := zSum_odqsuw_dec (CAM.ag' ag y) G ε τ' (z := (S.addLabelHom ι).f z) (child := child') ρ' b p''
      have hR := zSum_odqsuw_dec ag G ε τ (z := z) (child := child)
        (fun a => (hc a).resBk CAM.R (ρ' a)) ((S.addLabelHom ι).actBack b) ((hc b).back CAM.bk p'')
      erw [hL, hR]
      rw [hW, hWb, hih]
      rfl
  | _, _, .ambiguity _ _, _, _, _, _, _, _, (_, _), .here => rfl
  | _, _, @Ctx.ambiguity _ _ _ _ _ _ κ child child' hc, hl, hwf, hwf', hU, hU', hτ, (i0, ρ'),
      .cons (.amb i) p'' => by
      have hih := CAM.zSum_odqsuw_out hy (hc i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) (hwf.ambiguity i)
        (hwf'.ambiguity i) (hU.step (.amb i)) (hU'.step (.amb i))
        (fun z' hz' => hτ z' (GTree.mem_decLabels_ambiguity.2 ⟨i, hz'⟩)) (ρ' i) p''
      have hres : (Ctx.ambiguity κ hc : Ctx (S.addLabelHom ι) (CAM ι) _ _).resBk CAM.R (i0, ρ') =
          (i0, fun j => (hc j).resBk CAM.R (ρ' j)) := rfl
      have hback : (Ctx.ambiguity κ hc : Ctx (S.addLabelHom ι) (CAM ι) _ _).back CAM.bk
          (.cons (.amb i) p'') = Path.cons (t := .ambiguity κ child) (.amb i) ((hc i).back CAM.bk p'') := rfl
      rw [hres, hback]
      erw [zSum_odqsuw_amb, zSum_odqsuw_amb]
      rw [hih]
  | _, _, .chance _ _ _, _, _, _, _, _, _, _, .here => rfl
  | _, _, @Ctx.chance _ _ _ _ _ _ κ pr child child' hc, hl, hwf, hwf', hU, hU', hτ, ρ', .cons (.chn i) p'' => by
      have hih := CAM.zSum_odqsuw_out hy (hc i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) (hwf.chance.2.2 i)
        (hwf'.chance.2.2 i) (hU.step (.chn i)) (hU'.step (.chn i))
        (fun z' hz' => hτ z' (GTree.mem_decLabels_chance.2 ⟨i, hz'⟩)) (ρ' i) p''
      have hres : (Ctx.chance κ pr hc : Ctx (S.addLabelHom ι) (CAM ι) _ _).resBk CAM.R ρ' =
          fun j => (hc j).resBk CAM.R (ρ' j) := rfl
      have hback : (Ctx.chance κ pr hc : Ctx (S.addLabelHom ι) (CAM ι) _ _).back CAM.bk
          (.cons (.chn i) p'') = Path.cons (t := .chance κ pr child) (.chn i) ((hc i).back CAM.bk p'') := rfl
      rw [hres, hback]
      erw [zSum_odqsuw_chn, zSum_odqsuw_chn]
      rw [hih]

end out

end Gaps233ZB

open Gaps233ZB RecallPAMt

/-- **variant 5 has (PAMci)** -/
theorem odqsuw_PAMci : (odqsuw (ownerInfos ℚ)).PAMci := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hpos hy _ hU r hr
  have hUT : UniqM (fun _ => True) T := UniqM.of_countLabel fun z _ => hU z
  have hU' := CAM.uniq' h hpos hUT
  show Rb_odqsuw ownerInfo (CAM.ag' ag y) G ε T' (q.append r) ≤ Rb_odqsuw ownerInfo ag G ε T (h.back CAM.bk (q.append r))
  refine pmax_le fun τ' => rmax_le fun r' => ?_
  rw [pathSum_riskZ_eq_zSum_odqsuw _ G ε τ' hT' hU' r']
  have key := Gaps233ZB.CAM.zSum_odqsuw_le (ε := ε) hy τ' h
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
  unfold PGoal_odqsuw at key
  have e := pathSum_riskZ_eq_zSum_odqsuw ag G ε (Profile.pullA τ') hT hUT (h.resBk CAM.R r') (h.back CAM.bk (q.append r))
  refine le_trans ?_ ((le_rmax _ (h.resBk CAM.R r')).trans (le_pmax (fun τ => rmax T fun ρ =>
    pathSum ag G T (riskZ ownerInfo ag G ε T τ ρ) (h.back CAM.bk (q.append r))) (Profile.pullA τ')))
  rw [e]
  linarith [key.1, key.2]

/-- **variant 5 has the outsiders' form of (PAMci)** -/
theorem odqsuw_PAMoutci : (odqsuw (ownerInfos ℚ)).PAMoutci := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hpos hy hc1 hU r hr
  have hUT : UniqM (fun _ => True) T := UniqM.of_countLabel fun z _ => hU z
  have hU' := CAM.uniq' h hpos hUT
  have H0 := CAM.some_y_not_mem h q hlab hpos hUT
  obtain ⟨x₀, hx₀, hx₀y⟩ := List.map_eq_singleton_iff.1 hlab
  obtain ⟨t₀, t₀', l₀⟩ := x₀
  cases l₀ with
  | remove y₀ e child =>
    have hy₀ : y₀ = y := hx₀y
    subst hy₀
    show Rb_odqsuw ownerInfo (CAM.ag' ag y₀) G ε T' (q.append r) ≤
      Rb_odqsuw ownerInfo ag G ε T (h.back CAM.bk (q.append r))
    refine pmax_le fun τ' => rmax_le fun r' => ?_
    have hl : ∀ {t t'} (l : Responsibility.CAM ι t t'), ⟨t, t', l⟩ ∈ h.locals →
        l.label = y₀ ∧ CAM.agreeL τ' (CAM.Φ y₀ e τ') l := by
      intro t t' l hl
      rw [hx₀, List.mem_singleton] at hl
      cases hl
      exact ⟨rfl, CAM.Φ_self τ'⟩
    have hτ : ∀ z, some z ∈ T'.decLabels → CAM.Φ y₀ e τ' z = τ' (some z) := fun z hz =>
      CAM.Φ_of_ne τ' (fun e' => H0 (e' ▸ hz))
    rw [pathSum_riskZ_eq_zSum_odqsuw (CAM.ag' ag y₀) G ε τ' hT' hU' r',
      Gaps233ZB.CAM.zSum_odqsuw_out ag y₀ G ε τ' (CAM.Φ y₀ e τ') hy h hl hT hT' hUT hU' hτ r' (q.append r),
      ← pathSum_riskZ_eq_zSum_odqsuw ag G ε (CAM.Φ y₀ e τ') hT hUT]
    exact (le_rmax (fun ρ => pathSum ag G T (riskZ ownerInfo ag G ε T (CAM.Φ y₀ e τ') ρ)
      (h.back CAM.bk (q.append r))) (h.resBk CAM.R r')).trans (le_pmax (fun τ => rmax T fun ρ =>
      pathSum ag G T (riskZ ownerInfo ag G ε T τ ρ) (h.back CAM.bk (q.append r))) _)

/-- **5^c has (PAMci)** -/
theorem odqsuw_g_PAMci : (odqsuw (ownerInfos ℚ)).closure.PAMci := RF.closure_PAMci _ odqsuw_PAMci odqsuw_PAMoutci

end Responsibility
