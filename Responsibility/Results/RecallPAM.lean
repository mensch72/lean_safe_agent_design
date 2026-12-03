import Responsibility.Results.RecallJFR
import Responsibility.Results.PAM_lbods_quwods
import Responsibility.Results.CAM_odrsuw

/-!
# (PAMci) for odrsuw, eodpsuw, PLW (open for eodpsuw.t, PLW.t)

`paper_v2/WEAK_FORMS.md` §2.  (PAMci) (`RF.PAMci`, `Axioms.lean`): removing a non-taken action
of a past complete-information decision node of the group does not raise backward
responsibility at the outcomes below it, when every label of the tree occurs at most once.

Under complete information eodpsuw and PLW are odrsuw (`eodpsuw_eq_odrsuw_of_ci`, `eodksuw_eq_eodpsuw_of_ci`),
so it suffices to prove (PAMci) for odrsuw (`odrsuw_PAMci`).  In a scenario `(τ, r)` odrsuw is
then the sum, along the path, of the increases `W(c) − W(x)` of the least attainable
likelihood `W` at the reachable decision nodes of the group (`pathSum_riskZ_odrsuw_eq_zSum`), where
reachability cuts the sum at the first step that the scenario does not take (`zSum`).  A
scenario of the new tree is matched by the old tree's scenario with the same others' profile
and the transported resolution (`Ctx.resBk`); the removal raises `W` at the node and its
ancestors only, monotonically and 1-Lipschitz towards the node (`W` is a minimum at the group's
nodes, the scenario's child at the others' nodes and at ambiguity nodes, and an expectation at
chance nodes), so the new sum minus the old one is at most `−δ(root) ≤ 0`
(`CAM.zSum_le`, the scenario version of `CAM.pathSumV_le` of `Results/PAM_lbods_quwods.lean`).

Open: the atom closures eodpsuw.t, PLW.t.  Under complete information the present parts of the
atoms are the atoms of the new tree, so a fictitious group of the new tree comes from one of the
old tree; what is missing is the case of a fictitious group that does not own the rewritten node
(a removal at an outsider's node, which needs the scenario transport with `CAM.Φ` instead of
`Profile.pullA`) and the bookkeeping of the labels of the removed branch.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type}

/-! ### The least attainable likelihood in a scenario and the cut path sum -/

section zsum
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
  (τ : Profile S)

/-- the least attainable likelihood of the group at the root, in the scenario `(τ, ρ)` -/
def wZ (t : GTree S O K) (ρ : Res t) : K := pmin fun σ => like ag G ε σ τ t ρ

/-- the increases of `wZ` at the group's decisions along the path, cut at the first step the
scenario does not take -/
def zSum : {t : GTree S O K} → Res t → Path t → K
  | _, _, .here => 0
  | t, ρ, .cons s p =>
      (if t.isGdec ag G then wZ ag G ε τ s.target (ρ.step s) - wZ ag G ε τ t ρ else 0) +
        (if Path.reachable ag G τ ρ (.cons s .here) then zSum (ρ.step s) p else 0)

theorem zSum_here {t : GTree S O K} (ρ : Res t) : zSum ag G ε τ ρ (.here : Path t) = 0 := rfl

theorem zSum_cons {t : GTree S O K} (ρ : Res t) (s : Step t) (p : Path s.target) :
    zSum ag G ε τ ρ (.cons s p) =
      (if t.isGdec ag G then wZ ag G ε τ s.target (ρ.step s) - wZ ag G ε τ t ρ else 0) +
        (if Path.reachable ag G τ ρ (.cons s .here) then zSum ag G ε τ (ρ.step s) p else 0) := rfl

theorem pathSum_zero {t : GTree S O K} (p : Path t) :
    pathSum ag G t (fun _ _ => 0) p = 0 := by
  unfold pathSum
  exact List.sum_eq_zero fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    split_ifs <;> rfl

/-- the reachability-weighted increases of the least attainable likelihood form the cut sum -/
theorem pathSum_reach_eq_zSum : ∀ {t : GTree S O K} (ρ : Res t) (p : Path t),
    pathSum ag G t (fun x s => if Path.reachable ag G τ ρ x then
      wAt ag G ε τ ρ (x.snoc s) - wAt ag G ε τ ρ x else 0) p = zSum ag G ε τ ρ p
  | _, _, .here => by simp [pathSum, Path.prefixes, zSum]
  | t, ρ, .cons s p => by
      rw [pathSum_cons, zSum_cons]
      congr 1
      · have h1 : wAt ag G ε τ ρ (Path.here.snoc s) = wZ ag G ε τ s.target (ρ.step s) := by
          show wAt ag G ε τ ρ (Path.cons s .here) = _
          rw [wAt_cons, wAt_here]; rfl
        have h2 : wAt ag G ε τ ρ (.here : Path t) = wZ ag G ε τ t ρ := wAt_here ag G ε τ ρ
        simp only [Path.reachable, if_true, h1, h2]
      · have e : ∀ (x : Path s.target) (s' : Step x.subtree),
            (if Path.reachable ag G τ ρ (.cons s x) then
              wAt ag G ε τ ρ ((Path.cons s x).snoc s') - wAt ag G ε τ ρ (.cons s x) else 0) =
            if Path.reachable ag G τ ρ (.cons s .here) then
              (if Path.reachable ag G τ (ρ.step s) x then
                wAt ag G ε τ (ρ.step s) (x.snoc s') - wAt ag G ε τ (ρ.step s) x else 0) else 0 := by
          intro x s'
          rw [Path.reachable_cons_iff ag G τ ρ s x]
          have e1 : wAt ag G ε τ ρ ((Path.cons s x).snoc s') = wAt ag G ε τ (ρ.step s) (x.snoc s') :=
            wAt_cons ag G ε τ ρ s (x.snoc s')
          rw [e1, wAt_cons]
          by_cases h1 : Path.reachable ag G τ ρ (.cons s .here) = true <;>
            by_cases h2 : Path.reachable ag G τ (ρ.step s) x = true <;> simp [h1, h2]
        rw [pathSum_congr ag G (fun x s' _ => e x s')]
        by_cases hok : Path.reachable ag G τ ρ (.cons s .here) = true
        · simp only [hok, if_true]
          exact pathSum_reach_eq_zSum (ρ.step s) p
        · simp only [hok, Bool.false_eq_true, if_false]
          exact pathSum_zero ag G p

/-- **odrsuw under complete information**: in every scenario, the path sum is the cut sum of
the increases of the least attainable likelihood -/
theorem pathSum_riskZ_odrsuw_eq_zSum {T : GTree S O K} (hT : T.WF) (hU : UniqM (fun _ => True) T)
    (r : Res T) (p : Path T) :
    pathSum ag G T (riskZ_odrsuw ownerInfo ag G ε T τ r) p = zSum ag G ε τ r p := by
  rw [← pathSum_reach_eq_zSum ag G ε τ r p]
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
  rw [riskZ_odrsuw_eq_dec ownerInfo ag G ε τ r x s hsa]
  unfold riskZ_odrsuw_Dec
  rw [lmax_filter_singleton _ _ (fun x' hx' => hU y' trivial x' x
      ((ownerInfo_mem_cls ag G hlab x').1 hx') hlab) (ownerInfo.self_mem T ag G x)]
  rw [pmin_likeAt_update_eq_snoc ag G ε τ hT r x s hsa hyG]
  rfl

/-! ### The recursion of `wZ` -/

theorem wZ_decision_G {y : S.Y} {child : S.Act y → GTree S O K} (h : (GTree.decision y child).WF)
    (hy : ag y ∈ G) (ρ : Res (.decision y child)) :
    wZ ag G ε τ (.decision y child) ρ = lmin (fun a => wZ ag G ε τ (child a) (ρ a)) (S.act y).elems := by
  apply le_antisymm
  · refine le_lmin _ (Ix.elems_ne_nil _) fun a _ => ?_
    obtain ⟨σ, hσ⟩ := exists_pmin_eq fun σ => like ag G ε σ τ (child a) (ρ a)
    refine (pmin_le _ (Function.update σ y a)).trans (le_of_eq ?_)
    unfold wZ
    rw [hσ, like_decision_G ag G ε _ τ hy, Function.update_self]
    exact like_congr_labels ag G ε (child a) (fun z hz => ⟨Function.update_of_ne
      (fun e => not_occ_of_countLabel_eq_zero (h.countLabel_child a) (by rw [← e]; exact hz)) _ _,
      rfl⟩) _
  · refine le_pmin fun σ => ?_
    rw [like_decision_G ag G ε _ τ hy]
    exact (lmin_le _ (Ix.mem_elems _ (σ y))).trans (pmin_le _ σ)

theorem wZ_decision_notG {y : S.Y} {child : S.Act y → GTree S O K} (hy : ag y ∉ G)
    (ρ : Res (.decision y child)) :
    wZ ag G ε τ (.decision y child) ρ = wZ ag G ε τ (child (τ y)) (ρ (τ y)) :=
  pmin_congr fun σ => like_decision_notG ag G ε σ τ hy ρ

theorem wZ_ambiguity {κ : Ix} {child : κ.T → GTree S O K} (i : κ.T) (ρ : (j : κ.T) → Res (child j)) :
    wZ ag G ε τ (.ambiguity κ child) (i, ρ) = wZ ag G ε τ (child i) (ρ i) := rfl

theorem wZ_chance {κ : Ix} {p : κ.T → K} {child : κ.T → GTree S O K} (hp : ∀ i, 0 ≤ p i)
    (hdisj : ∀ i j z, Occ z (child i) → Occ z (child j) → i = j) (ρ : Res (.chance κ p child)) :
    wZ ag G ε τ (.chance κ p child) ρ = (κ.elems.map fun i => p i * wZ ag G ε τ (child i) (ρ i)).sum := by
  apply le_antisymm
  · have hex : ∀ i, ∃ σ, wZ ag G ε τ (child i) (ρ i) = like ag G ε σ τ (child i) (ρ i) := fun i =>
      exists_pmin_eq fun σ => like ag G ε σ τ (child i) (ρ i)
    choose σ hσ using hex
    obtain ⟨σ₀, hσ₀⟩ := exists_combine child hdisj σ
    refine (pmin_le _ σ₀).trans (le_of_eq ?_)
    show (κ.elems.map fun i => p i * like ag G ε σ₀ τ (child i) (ρ i)).sum = _
    congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [hσ i, like_congr_labels ag G ε (child i) (fun z hz => ⟨hσ₀ i z hz, rfl⟩)]
  · refine le_pmin fun σ => ?_
    show _ ≤ (κ.elems.map fun i => p i * like ag G ε σ τ (child i) (ρ i)).sum
    exact List.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pmin_le _ σ) (hp i)

end zsum

/-! ### Transport along the label inclusion -/

theorem Path.relabelBack_here {S' : Sig} (φ : SigHom S S') (t : GTree S O K) :
    (Path.here : Path (t.relabel φ)).relabelBack φ = .here := by
  cases t <;> rfl

theorem ite_congr_bool {b b' : Bool} (hb : b = b') {x x' : K} (hx : x = x') :
    (if b = true then x else 0) = if b' = true then x' else 0 := by
  subst hb; subst hx; rfl

section transport
variable {I : Type} [DecidableEq I] {ι : Ix} (ag : OwnerMap S I) (ag' : (S.addLabel ι).Y → I)
  (G : Group I) (ε : Event O) [DecidablePred ε] (hag : ∀ y, ag' (some y) = ag y)
  (τ' : Profile (S.addLabel ι))
include hag

theorem wZ_relabelA (t : GTree S O K) (ρ' : Res (t.relabel (S.addLabelHom ι))) :
    wZ ag' G ε τ' (t.relabel (S.addLabelHom ι)) ρ' = wZ ag G ε (Profile.pullA τ') t ρ'.relabelBackA := by
  unfold wZ
  rw [pmin_congr fun σ' => like_relabelBackA ag ag' G ε hag σ' τ' t ρ']
  exact pmin_comp_surj Profile.pullA_surj (fun σ => like ag G ε σ (Profile.pullA τ') t ρ'.relabelBackA)

theorem zSum_relabelA : ∀ {t : GTree S O K} (ρ' : Res (t.relabel (S.addLabelHom ι)))
    (q : Path (t.relabel (S.addLabelHom ι))),
    zSum ag' G ε τ' ρ' q = zSum ag G ε (Profile.pullA τ') ρ'.relabelBackA (q.relabelBack (S.addLabelHom ι))
  | .outcome _, _, .here => rfl
  | .decision _ _, _, .here => rfl
  | .ambiguity _ _, _, .here => rfl
  | .chance _ _ _, _, .here => rfl
  | .decision z child, ρ', .cons (.dec b) q => by
      have ih := zSum_relabelA (t := child ((S.addLabelHom ι).actBack b)) (ρ' b) q
      have hr := Path.reachable_relabelBack ag ag' G hag τ' (t := .decision z child) ρ' (.cons (.dec b) .here)
      have hr' : Path.reachable ag' G τ' ρ' (.cons (.dec b) .here) =
          Path.reachable ag G (Profile.pullA τ') ρ'.relabelBackA
            (Path.cons (t := GTree.decision z child) (.dec ((S.addLabelHom ι).actBack b)) .here) := by
        have e : (Path.cons (.dec b) .here :
            Path ((GTree.decision z child).relabel (S.addLabelHom ι))).relabelBack (S.addLabelHom ι) =
            Path.cons (t := GTree.decision z child) (.dec ((S.addLabelHom ι).actBack b))
              ((Path.here : Path ((child ((S.addLabelHom ι).actBack b)).relabel (S.addLabelHom ι))).relabelBack
                (S.addLabelHom ι)) := rfl
        rw [e, Path.relabelBack_here] at hr
        exact hr
      have e1 := GTree.isGdec_relabelA (G := G) hag (GTree.decision z child)
      have e2 := wZ_relabelA ag ag' G ε hag τ' (child ((S.addLabelHom ι).actBack b)) (ρ' b)
      have e3 := wZ_relabelA ag ag' G ε hag τ' (GTree.decision z child) ρ'
      have L : zSum ag' G ε τ' ρ' (.cons (.dec b) q) =
          (if ((GTree.decision z child).relabel (S.addLabelHom ι)).isGdec ag' G then
            wZ ag' G ε τ' ((child ((S.addLabelHom ι).actBack b)).relabel (S.addLabelHom ι)) (ρ' b) -
              wZ ag' G ε τ' ((GTree.decision z child).relabel (S.addLabelHom ι)) ρ' else 0) +
          (if Path.reachable ag' G τ' ρ' (.cons (.dec b) .here) then
            zSum ag' G ε τ' (ρ' b) q else 0) := rfl
      have R1 : (Path.cons (.dec b) q : Path ((GTree.decision z child).relabel (S.addLabelHom ι))).relabelBack
          (S.addLabelHom ι) = Path.cons (t := GTree.decision z child) (.dec ((S.addLabelHom ι).actBack b))
            (q.relabelBack (S.addLabelHom ι)) := rfl
      have R2 : zSum ag G ε (Profile.pullA τ') ρ'.relabelBackA
            (Path.cons (t := GTree.decision z child) (.dec ((S.addLabelHom ι).actBack b))
              (q.relabelBack (S.addLabelHom ι))) =
          (if (GTree.decision z child).isGdec ag G then
            wZ ag G ε (Profile.pullA τ') (child ((S.addLabelHom ι).actBack b)) (ρ' b).relabelBackA -
              wZ ag G ε (Profile.pullA τ') (GTree.decision z child) ρ'.relabelBackA else 0) +
          (if Path.reachable ag G (Profile.pullA τ') ρ'.relabelBackA
              (Path.cons (t := GTree.decision z child) (.dec ((S.addLabelHom ι).actBack b)) .here) then
            zSum ag G ε (Profile.pullA τ') (ρ' b).relabelBackA
              (q.relabelBack (S.addLabelHom ι)) else 0) := rfl
      rw [L, R1, R2]
      exact congrArg₂ (· + ·) (ite_congr_bool e1 (congrArg₂ (· - ·) e2 e3)) (ite_congr_bool hr' ih)
  | .ambiguity κ child, (i, ρ'), .cons (.amb j) q => by
      have ih := zSum_relabelA (t := child j) (ρ' j) q
      have hr := Path.reachable_relabelBack ag ag' G hag τ' (t := .ambiguity κ child) (i, ρ')
        (.cons (.amb j) .here)
      have hr' : Path.reachable ag' G τ' (t := (GTree.ambiguity κ child).relabel (S.addLabelHom ι)) (i, ρ')
            (.cons (.amb j) .here) =
          Path.reachable ag G (Profile.pullA τ') (Res.relabelBackA (t := GTree.ambiguity κ child) (i, ρ'))
            (Path.cons (t := GTree.ambiguity κ child) (.amb j) .here) := by
        have e : (Path.cons (.amb j) .here :
            Path ((GTree.ambiguity κ child).relabel (S.addLabelHom ι))).relabelBack (S.addLabelHom ι) =
            Path.cons (t := GTree.ambiguity κ child) (.amb j)
              ((Path.here : Path ((child j).relabel (S.addLabelHom ι))).relabelBack (S.addLabelHom ι)) := rfl
        rw [e, Path.relabelBack_here] at hr
        exact hr
      have e1 := GTree.isGdec_relabelA (G := G) hag (GTree.ambiguity κ child)
      have e2 := wZ_relabelA ag ag' G ε hag τ' (child j) (ρ' j)
      have e3 := wZ_relabelA ag ag' G ε hag τ' (GTree.ambiguity κ child) (i, ρ')
      have L : zSum ag' G ε τ' (t := (GTree.ambiguity κ child).relabel (S.addLabelHom ι)) (i, ρ')
            (.cons (.amb j) q) =
          (if ((GTree.ambiguity κ child).relabel (S.addLabelHom ι)).isGdec ag' G then
            wZ ag' G ε τ' ((child j).relabel (S.addLabelHom ι)) (ρ' j) -
              wZ ag' G ε τ' ((GTree.ambiguity κ child).relabel (S.addLabelHom ι)) (i, ρ') else 0) +
          (if Path.reachable ag' G τ' (t := (GTree.ambiguity κ child).relabel (S.addLabelHom ι)) (i, ρ')
              (.cons (.amb j) .here) then
            zSum ag' G ε τ' (ρ' j) q else 0) := rfl
      have R1 : (Path.cons (.amb j) q : Path ((GTree.ambiguity κ child).relabel (S.addLabelHom ι))).relabelBack
          (S.addLabelHom ι) = Path.cons (t := GTree.ambiguity κ child) (.amb j)
            (q.relabelBack (S.addLabelHom ι)) := rfl
      have R2 : zSum ag G ε (Profile.pullA τ') (Res.relabelBackA (t := GTree.ambiguity κ child) (i, ρ'))
            (Path.cons (t := GTree.ambiguity κ child) (.amb j) (q.relabelBack (S.addLabelHom ι))) =
          (if (GTree.ambiguity κ child).isGdec ag G then
            wZ ag G ε (Profile.pullA τ') (child j) (ρ' j).relabelBackA -
              wZ ag G ε (Profile.pullA τ') (GTree.ambiguity κ child)
                (Res.relabelBackA (t := GTree.ambiguity κ child) (i, ρ')) else 0) +
          (if Path.reachable ag G (Profile.pullA τ') (Res.relabelBackA (t := GTree.ambiguity κ child) (i, ρ'))
              (Path.cons (t := GTree.ambiguity κ child) (.amb j) .here) then
            zSum ag G ε (Profile.pullA τ') (ρ' j).relabelBackA
              (q.relabelBack (S.addLabelHom ι)) else 0) := rfl
      rw [L, R1, R2]
      exact congrArg₂ (· + ·) (ite_congr_bool e1 (congrArg₂ (· - ·) e2 e3)) (ite_congr_bool hr' ih)
  | .chance κ p child, ρ', .cons (.chn j) q => by
      have ih := zSum_relabelA (t := child j) (ρ' j) q
      have hr := Path.reachable_relabelBack ag ag' G hag τ' (t := .chance κ p child) ρ' (.cons (.chn j) .here)
      have hr' : Path.reachable ag' G τ' ρ' (.cons (.chn j) .here) =
          Path.reachable ag G (Profile.pullA τ') ρ'.relabelBackA
            (Path.cons (t := GTree.chance κ p child) (.chn j) .here) := by
        have e : (Path.cons (.chn j) .here :
            Path ((GTree.chance κ p child).relabel (S.addLabelHom ι))).relabelBack (S.addLabelHom ι) =
            Path.cons (t := GTree.chance κ p child) (.chn j)
              ((Path.here : Path ((child j).relabel (S.addLabelHom ι))).relabelBack (S.addLabelHom ι)) := rfl
        rw [e, Path.relabelBack_here] at hr
        exact hr
      have e1 := GTree.isGdec_relabelA (G := G) hag (GTree.chance κ p child)
      have e2 := wZ_relabelA ag ag' G ε hag τ' (child j) (ρ' j)
      have e3 := wZ_relabelA ag ag' G ε hag τ' (GTree.chance κ p child) ρ'
      have L : zSum ag' G ε τ' ρ' (.cons (.chn j) q) =
          (if ((GTree.chance κ p child).relabel (S.addLabelHom ι)).isGdec ag' G then
            wZ ag' G ε τ' ((child j).relabel (S.addLabelHom ι)) (ρ' j) -
              wZ ag' G ε τ' ((GTree.chance κ p child).relabel (S.addLabelHom ι)) ρ' else 0) +
          (if Path.reachable ag' G τ' ρ' (.cons (.chn j) .here) then
            zSum ag' G ε τ' (ρ' j) q else 0) := rfl
      have R1 : (Path.cons (.chn j) q : Path ((GTree.chance κ p child).relabel (S.addLabelHom ι))).relabelBack
          (S.addLabelHom ι) = Path.cons (t := GTree.chance κ p child) (.chn j)
            (q.relabelBack (S.addLabelHom ι)) := rfl
      have R2 : zSum ag G ε (Profile.pullA τ') ρ'.relabelBackA
            (Path.cons (t := GTree.chance κ p child) (.chn j) (q.relabelBack (S.addLabelHom ι))) =
          (if (GTree.chance κ p child).isGdec ag G then
            wZ ag G ε (Profile.pullA τ') (child j) (ρ' j).relabelBackA -
              wZ ag G ε (Profile.pullA τ') (GTree.chance κ p child) ρ'.relabelBackA else 0) +
          (if Path.reachable ag G (Profile.pullA τ') ρ'.relabelBackA
              (Path.cons (t := GTree.chance κ p child) (.chn j) .here) then
            zSum ag G ε (Profile.pullA τ') (ρ' j).relabelBackA
              (q.relabelBack (S.addLabelHom ι)) else 0) := rfl
      rw [L, R1, R2]
      exact congrArg₂ (· + ·) (ite_congr_bool e1 (congrArg₂ (· - ·) e2 e3)) (ite_congr_bool hr' ih)

/-- derivations without local rewrites keep the least attainable likelihood -/
theorem wZ_resBk_of_nil {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}
    (h : Ctx (S.addLabelHom ι) (CAM ι) T T') (hnil : h.locals = []) (hT : T.WF) (ρ' : Res T') :
    wZ ag' G ε τ' T' ρ' = wZ ag G ε (Profile.pullA τ') T (h.resBk CAM.R ρ') := by
  unfold wZ
  rw [pmin_congr fun σ' => Ctx.like_resBk ag ag' G ε (Φ := Profile.pullA) CAM.R (fun _ => False) hag h
    (fun _ _ _ => rfl) (fun l hl => by rw [hnil] at hl; cases hl) hT (UniqM.false T) ρ' σ' τ']
  exact pmin_comp_surj Profile.pullA_surj
    (fun σ => like ag G ε σ (Profile.pullA τ') T (h.resBk CAM.R ρ'))

end transport

/-! ### Unfolding the cut sum at the three kinds of nodes -/

section unfold
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
  (τ : Profile S)

theorem zSum_dec {z : S.Y} {child : S.Act z → GTree S O K} (ρ : Res (.decision z child)) (a : S.Act z)
    (p : Path (Step.dec (child := child) a).target) :
    zSum ag G ε τ ρ (Path.cons (.dec a) p) =
      (if ag z ∈ G then wZ ag G ε τ (child a) (ρ a) - wZ ag G ε τ (.decision z child) ρ else 0) +
        (if ag z ∈ G ∨ τ z = a then zSum ag G ε τ (ρ a) p else 0) := by
  rw [zSum_cons]
  simp only [GTree.isGdec, Path.reachable, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]
  rfl

theorem zSum_amb {κ : Ix} {child : κ.T → GTree S O K} (i : κ.T) (ρ : (j : κ.T) → Res (child j)) (j : κ.T)
    (p : Path (Step.amb (child := child) j).target) :
    zSum ag G ε τ (t := .ambiguity κ child) (i, ρ) (Path.cons (.amb j) p) =
      if i = j then zSum ag G ε τ (ρ j) p else 0 := by
  show (if (GTree.ambiguity κ child).isGdec ag G then
      wZ ag G ε τ (child j) (ρ j) - wZ ag G ε τ (.ambiguity κ child) (i, ρ) else 0) +
    (if Path.reachable ag G τ (t := .ambiguity κ child) (i, ρ) (.cons (.amb j) .here) then
      zSum ag G ε τ (ρ j) p else 0) = _
  simp [GTree.isGdec, Path.reachable]

theorem zSum_chn {κ : Ix} {pr : κ.T → K} {child : κ.T → GTree S O K} (ρ : Res (.chance κ pr child))
    (j : κ.T) (p : Path (Step.chn (p := pr) (child := child) j).target) :
    zSum ag G ε τ ρ (Path.cons (.chn j) p) =
      if 0 < pr j then zSum ag G ε τ (ρ j) p else 0 := by
  rw [zSum_cons]
  simp only [GTree.isGdec, Path.reachable, Bool.and_true, decide_eq_true_eq, Bool.false_eq_true,
    if_false, zero_add]
  rfl

end unfold

/-! ### The main induction -/

section main
variable {I : Type} [DecidableEq I] {ι : Ix} {ag : OwnerMap S I} {y : S.Y} {G : Group I}
  {ε : Event O} [DecidablePred ε]

/-- the claim of the main induction, for a derivation, a resolution of the new tree and a path -/
def CAM.PGoal (ag : OwnerMap S I) (y : S.Y) (G : Group I) (ε : Event O) [DecidablePred ε]
    (τ' : Profile (S.addLabel ι)) {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}
    (h : Ctx (S.addLabelHom ι) (CAM ι) T T') (ρ' : Res T') (p' : Path T') : Prop :=
  wZ ag G ε (Profile.pullA τ') T (h.resBk CAM.R ρ') ≤ wZ (CAM.ag' ag y) G ε τ' T' ρ' ∧
    zSum (CAM.ag' ag y) G ε τ' ρ' p' -
        zSum ag G ε (Profile.pullA τ') (h.resBk CAM.R ρ') (h.back CAM.bk p') ≤
      wZ ag G ε (Profile.pullA τ') T (h.resBk CAM.R ρ') - wZ (CAM.ag' ag y) G ε τ' T' ρ'

/-- the rewritten node itself -/
theorem CAM.pgoal_local (hy : ag y ∈ G) (τ') {child : S.Act y → GTree S O K} (e : S.Act y ≃ (Ix.opt ι).T)
    (hwf : (GTree.decision y child).WF)
    (hwf' : (GTree.decision (S := S.addLabel ι) none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)).WF)
    (ρ' : Res (GTree.decision (S := S.addLabel ι) none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)))
    (i : ι.T) (r' : Path ((child (e.symm (some i))).relabel (S.addLabelHom ι))) :
    CAM.PGoal ag y G ε τ' (.here (CAM.remove y e child)) ρ' (.cons (.dec i) r') := by
  unfold CAM.PGoal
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
  have hL := zSum_dec (CAM.ag' ag y) G ε τ' (z := none)
    (child := fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)) ρ' i r'
  have hR := zSum_dec ag G ε (Profile.pullA τ') (z := y) (child := child) (CAM.res e child ρ')
    (e.symm (some i)) (r'.relabelBack (S.addLabelHom ι))
  have hz := zSum_relabelA ag (CAM.ag' ag y) G ε hag τ' (t := child (e.symm (some i))) (ρ' i) r'
  rw [← CAM.res_spec e child ρ' i] at hz
  rw [hL, hR, if_pos (show CAM.ag' ag y none ∈ G from hy), if_pos hy,
    if_pos (Or.inl (show CAM.ag' ag y none ∈ G from hy)), if_pos (Or.inl hy), hz, hc i]
  linarith


/-- a decision node above the rewritten node -/
theorem CAM.pgoal_dec (τ') {z : S.Y} {child : S.Act z → GTree S O K}
    {child' : (S.addLabel ι).Act ((S.addLabelHom ι).f z) → GTree (S.addLabel ι) O K}
    (hc : ∀ b, Ctx (S.addLabelHom ι) (CAM ι) (child ((S.addLabelHom ι).actBack b)) (child' b))
    (hwf : (GTree.decision z child).WF) (hwf' : (GTree.decision ((S.addLabelHom ι).f z) child').WF)
    (ρ' : Res (GTree.decision ((S.addLabelHom ι).f z) child')) (b : (S.addLabel ι).Act ((S.addLabelHom ι).f z))
    (p'' : Path (Step.dec (child := child') b).target)
    (hoth : ∀ a, a ≠ b → wZ (CAM.ag' ag y) G ε τ' (child' a) (ρ' a) =
          wZ ag G ε (Profile.pullA τ') (child ((S.addLabelHom ι).actBack a)) ((hc a).resBk CAM.R (ρ' a)))
    (ih : CAM.PGoal ag y G ε τ' (hc b) (ρ' b) p'') :
    CAM.PGoal ag y G ε τ' (.decision z hc) ρ' (.cons (.dec b) p'') := by
  unfold CAM.PGoal at ih ⊢
  have hres : (Ctx.decision z hc : Ctx (S.addLabelHom ι) (CAM ι) _ _).resBk CAM.R ρ' =
      fun a => (hc a).resBk CAM.R (ρ' a) := rfl
  have hback : (Ctx.decision z hc : Ctx (S.addLabelHom ι) (CAM ι) _ _).back CAM.bk (.cons (.dec b) p'') =
      Path.cons (t := .decision z child) (.dec ((S.addLabelHom ι).actBack b)) ((hc b).back CAM.bk p'') := rfl
  rw [hres, hback]
  have hL := zSum_dec (CAM.ag' ag y) G ε τ' (z := (S.addLabelHom ι).f z) (child := child') ρ' b p''
  have hR := zSum_dec ag G ε (Profile.pullA τ') (z := z) (child := child)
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
    rw [if_pos (hzG.2 hz), if_pos hz, if_pos (Or.inl (hzG.2 hz)), if_pos (Or.inl hz)]
    show wZ (CAM.ag' ag y) G ε τ' (child' b) (ρ' b) -
        wZ (CAM.ag' ag y) G ε τ' (.decision ((S.addLabelHom ι).f z) child') ρ' +
        zSum (CAM.ag' ag y) G ε τ' (ρ' b) p'' -
      ((wZ ag G ε (Profile.pullA τ') (child ((S.addLabelHom ι).actBack b)) ((hc b).resBk CAM.R (ρ' b)) -
        wZ ag G ε (Profile.pullA τ') (.decision z child) (fun a => (hc a).resBk CAM.R (ρ' a))) +
        zSum ag G ε (Profile.pullA τ') ((hc b).resBk CAM.R (ρ' b)) ((hc b).back CAM.bk p'')) ≤
      wZ ag G ε (Profile.pullA τ') (.decision z child) (fun a => (hc a).resBk CAM.R (ρ' a)) -
        wZ (CAM.ag' ag y) G ε τ' (.decision ((S.addLabelHom ι).f z) child') ρ'
    have := ih.2
    have := hspec.2
    linarith
  · have hT := wZ_decision_notG ag G ε (Profile.pullA τ') hz (fun a => (hc a).resBk CAM.R (ρ' a))
    have hT' := wZ_decision_notG (CAM.ag' ag y) G ε τ' (fun h' => hz (hzG.1 h')) ρ'
    rw [if_neg (fun h' => hz (hzG.1 h')), if_neg hz, zero_add, zero_add]
    show wZ ag G ε (Profile.pullA τ') (.decision z child) (fun a => (hc a).resBk CAM.R (ρ' a)) ≤ wZ (CAM.ag' ag y) G ε τ' (.decision ((S.addLabelHom ι).f z) child') ρ' ∧
      (if CAM.ag' ag y ((S.addLabelHom ι).f z) ∈ G ∨ τ' ((S.addLabelHom ι).f z) = b then
          zSum (CAM.ag' ag y) G ε τ' (ρ' b) p'' else 0) -
        (if ag z ∈ G ∨ τ' ((S.addLabelHom ι).f z) = b then
          zSum ag G ε (Profile.pullA τ') ((hc b).resBk CAM.R (ρ' b)) ((hc b).back CAM.bk p'') else 0) ≤
      wZ ag G ε (Profile.pullA τ') (.decision z child) (fun a => (hc a).resBk CAM.R (ρ' a)) - wZ (CAM.ag' ag y) G ε τ' (.decision ((S.addLabelHom ι).f z) child') ρ'
    by_cases hb : τ' ((S.addLabelHom ι).f z) = b
    · rw [if_pos (Or.inr hb), if_pos (Or.inr hb)]
      subst hb
      refine ⟨?_, ?_⟩
      · calc wZ ag G ε (Profile.pullA τ') (.decision z child) (fun a => (hc a).resBk CAM.R (ρ' a)) = _ := hT
          _ ≤ _ := ih.1
          _ = wZ (CAM.ag' ag y) G ε τ' (.decision ((S.addLabelHom ι).f z) child') ρ' := hT'.symm
      · calc _ ≤ _ := ih.2
          _ = wZ ag G ε (Profile.pullA τ') (.decision z child) (fun a => (hc a).resBk CAM.R (ρ' a)) - wZ (CAM.ag' ag y) G ε τ' (.decision ((S.addLabelHom ι).f z) child') ρ' := congrArg₂ (· - ·) hT.symm hT'.symm
    · have e := hoth (τ' ((S.addLabelHom ι).f z)) hb
      have e2 : wZ ag G ε (Profile.pullA τ') (.decision z child) (fun a => (hc a).resBk CAM.R (ρ' a)) = wZ (CAM.ag' ag y) G ε τ' (.decision ((S.addLabelHom ι).f z) child') ρ' := hT.trans (e.symm.trans hT'.symm)
      refine ⟨le_of_eq e2, ?_⟩
      rw [if_neg (fun h' => h'.elim (fun h'' => hz (hzG.1 h'')) hb),
        if_neg (fun h' => h'.elim hz hb), e2]
      simp


/-- an ambiguity node above the rewritten node -/
theorem CAM.pgoal_amb (τ') {κ : Ix} {child : κ.T → GTree S O K} {child' : κ.T → GTree (S.addLabel ι) O K}
    (hc : ∀ j, Ctx (S.addLabelHom ι) (CAM ι) (child j) (child' j))
    (i0 : κ.T) (ρ' : (j : κ.T) → Res (child' j)) (i : κ.T) (p'' : Path (Step.amb (child := child') i).target)
    (hoth : ∀ j, j ≠ i → wZ (CAM.ag' ag y) G ε τ' (child' j) (ρ' j) =
          wZ ag G ε (Profile.pullA τ') (child j) ((hc j).resBk CAM.R (ρ' j)))
    (ih : CAM.PGoal ag y G ε τ' (hc i) (ρ' i) p'') :
    CAM.PGoal ag y G ε τ' (.ambiguity κ hc) (i0, ρ') (.cons (.amb i) p'') := by
  unfold CAM.PGoal at ih ⊢
  have hres : (Ctx.ambiguity κ hc : Ctx (S.addLabelHom ι) (CAM ι) _ _).resBk CAM.R (i0, ρ') =
      (i0, fun j => (hc j).resBk CAM.R (ρ' j)) := rfl
  have hback : (Ctx.ambiguity κ hc : Ctx (S.addLabelHom ι) (CAM ι) _ _).back CAM.bk (.cons (.amb i) p'') =
      Path.cons (t := .ambiguity κ child) (.amb i) ((hc i).back CAM.bk p'') := rfl
  rw [hres, hback]
  erw [zSum_amb, zSum_amb]
  show wZ ag G ε (Profile.pullA τ') (child i0) ((hc i0).resBk CAM.R (ρ' i0)) ≤
      wZ (CAM.ag' ag y) G ε τ' (child' i0) (ρ' i0) ∧ _ ≤
    wZ ag G ε (Profile.pullA τ') (child i0) ((hc i0).resBk CAM.R (ρ' i0)) -
      wZ (CAM.ag' ag y) G ε τ' (child' i0) (ρ' i0)
  by_cases hi : i0 = i
  · subst hi
    rw [if_pos rfl, if_pos rfl]
    exact ih
  · have e := hoth i0 hi
    refine ⟨le_of_eq e.symm, ?_⟩
    rw [if_neg hi, if_neg hi, e]
    simp


/-- a chance node above the rewritten node -/
theorem CAM.pgoal_chn (τ') {κ : Ix} {pr : κ.T → K} {child : κ.T → GTree S O K}
    {child' : κ.T → GTree (S.addLabel ι) O K}
    (hc : ∀ j, Ctx (S.addLabelHom ι) (CAM ι) (child j) (child' j))
    (hwf : (GTree.chance κ pr child).WF) (hwf' : (GTree.chance κ pr child').WF)
    (hU : UniqM (fun _ => True) (GTree.chance κ pr child)) (hU' : UniqM (fun _ => True) (GTree.chance κ pr child'))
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
theorem CAM.zSum_le (hy : ag y ∈ G) (τ' : Profile (S.addLabel ι)) :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) (CAM ι) T T'),
      (∀ {t t'} (l : CAM ι t t'), ⟨t, t', l⟩ ∈ h.locals → l.label = y) →
      T.WF → T'.WF → UniqM (fun _ => True) T → UniqM (fun _ => True) T' →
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
      have ih := CAM.zSum_le hy τ' (hc b)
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
      have ih := CAM.zSum_le hy τ' (hc i)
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
      have ih := CAM.zSum_le hy τ' (hc i)
        (fun l hl => hlab l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (hwf.chance.2.2 i) (hwf'.chance.2.2 i) (hU.step (.chn i)) (hU'.step (.chn i)) hne_i (ρ' i) p''
        hp hall_i
      have hoth : ∀ j, j ≠ i → wZ (CAM.ag' ag y) G ε τ' (child' j) (ρ' j) =
          wZ ag G ε (Profile.pullA τ') (child j) ((hc j).resBk CAM.R (ρ' j)) :=
        fun j hj => wZ_resBk_of_nil ag (CAM.ag' ag y) G ε hag τ' (hc j)
          (Ctx.locals_eq_nil (hc j) (hnil j hj)) (hwf.chance.2.2 _) (ρ' j)
      exact CAM.pgoal_chn τ' hc hwf hwf' hU hU' ρ' i p'' hoth ih

end main

/-! ### (PAMci) -/

/-- **odrsuw has (PAMci)** -/
theorem odrsuw_PAMci : (odrsuw (ownerInfos K)).PAMci := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hpos hy _ hU r hr
  have hUT : UniqM (fun _ => True) T := UniqM.of_countLabel fun z _ => hU z
  have hU' := CAM.uniq' h hpos hUT
  show Rb_odrsuw ownerInfo (CAM.ag' ag y) G ε T' (q.append r) ≤ Rb_odrsuw ownerInfo ag G ε T (h.back CAM.bk (q.append r))
  refine pmax_le fun τ' => rmax_le fun r' => ?_
  rw [pathSum_riskZ_odrsuw_eq_zSum _ G ε τ' hT' hU' r']
  have key := CAM.zSum_le (ε := ε) hy τ' h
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
  have e := pathSum_riskZ_odrsuw_eq_zSum ag G ε (Profile.pullA τ') hT hUT (h.resBk CAM.R r') (h.back CAM.bk (q.append r))
  refine le_trans ?_ ((le_rmax _ (h.resBk CAM.R r')).trans (le_pmax (fun τ => rmax T fun ρ =>
    pathSum ag G T (riskZ_odrsuw ownerInfo ag G ε T τ ρ) (h.back CAM.bk (q.append r))) (Profile.pullA τ')))
  rw [e]
  linarith [key.1, key.2]

/-- **eodpsuw has (PAMci)**: under complete information it is odrsuw on both trees -/
theorem eodpsuw_PAMci : (eodpsuw (ownerInfos K)).PAMci := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hpos hy hc1 hU r hr
  have hUT : UniqM (fun _ => True) T := UniqM.of_countLabel fun z _ => hU z
  have hU' := CAM.uniq' h hpos hUT
  have hRU : ∀ {I' : Type} [DecidableEq I'] {S' : Sig} {t : GTree S' O K} (ag₀ : OwnerMap S' I') (G₀ : Group I'),
      UniqM (fun _ => True) t → t.ReachUnique ag₀ G₀ :=
    fun _ _ hu => fun _ _ y₀ q₀ q₁ _ h₀ h₁ _ _ => hu y₀ trivial q₀ q₁ h₀ h₁
  show Rb_eodpsuw ownerInfo (CAM.ag' ag y) G ε T' (q.append r) ≤ Rb_eodpsuw ownerInfo ag G ε T (h.back CAM.bk (q.append r))
  rw [Rb_eodpsuw_eq_Rb_odrsuw_of_reachUnique _ G ε hT' (hRU _ G hU'), Rb_eodpsuw_eq_Rb_odrsuw_of_reachUnique ag G ε hT (hRU ag G hUT)]
  exact odrsuw_PAMci S ι ag y hT hT' h ε G q hlab hpos hy hc1 hU r hr

/-- **PLW has (PAMci)**: below eodpsuw on the new tree, equal to it on the old one -/
theorem eodksuw_PAMci : (eodksuw (ownerInfos K)).PAMci := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hpos hy hc1 hU r hr
  refine (Rb_eodksuw_le_Rb_eodpsuw ownerInfo _ G ε (q.append r)).trans ?_
  refine (eodpsuw_PAMci S ι ag y hT hT' h ε G q hlab hpos hy hc1 hU r hr).trans (le_of_eq ?_)
  exact (eodksuw_eq_eodpsuw_of_ci S ag T ε G (fun z _ => hU z) _).symm

end Responsibility
