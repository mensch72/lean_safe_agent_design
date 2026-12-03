import Responsibility.Results.HasMax
import Responsibility.Results.Variant_odrspuw
import Responsibility.Results.Variant_odrspuw_CI
import Responsibility.Results.LabelClosure
import Responsibility.Results.ClosureInstances
import Responsibility.Results.PCont_odrsuw

/-!
# Prototype entries settled in Lean: closures, variant 5, variant 8, the sub-self closures

Entries of the README tables that were prototype evidence only:

* variant 5 depends on the agents only through membership (`odqsuw_ownOnly`), hence (IGC) and
  (Anon) (`odqsuw_IGC`, `odqsuw_Anon`), and its closure has (Anon) (`odqsuw_g_Anon`);
* the subgroup closure inherits (MBF) from a nonnegative base whose forward responsibility
  vanishes at the nodes of non-members (`RF.closure_MBF`): the closures of variants 2, 4, 5
  have (MBF) (`quwods_g_MBF`, `odquwns_g_MBF`, `odqsuw_g_MBF`);
* the closure of variant 5 fails the decision part of (IAT) on variant 5's counterexample
  (`odqsuw_g_not_IATdec`);
* variant 8 is not continuous at zero probabilities (`odrsuw_i_not_PContJ`), by the example of
  `Results/PCont_odrsuw.lean`, on which it agrees with variant 6;
* variants 10 and 10h have (NRV) (`odrsuw_h_NRV`, `odrspuw_h_NRV`): they lie above variants 6 and 6h,
  which have it;
* the closures of variants 2 and 4 fail (NUR) (`quwods_g_not_NUR`, `odquwns_g_not_NUR`): `i` either
  hands over to `j` or gambles (`Examples.NURc`), and every strategy of the pair allows an
  outcome at which some subgroup is charged: `j` for its bad choice, `i` alone for trusting
  `j`, the pair for the gamble (variants 2 and 4 themselves charge the pair nothing after
  "hand over, then good");
* the closure of variant 2 fails (PAM) (`quwods_g_not_PAM`) on variant 2's own counterexample,
  where before the removal no subgroup of the pair is charged at all;
* the closure of variant 3 has (CAM) (`odquws_g_CAM`): removing an action does not increase the
  influence at the rewritten node for any group, owner of the node or not (`Rf_odquws_CAM_le`), so
  no subgroup gains;
* variant 8 has (CAM) (`odrsuw_i_CAM`): a fictitious group that does not own the rewritten node has
  forward responsibility `0` there, and one that owns it agrees, on the labels still occurring
  (`CAM.not_occ_old`), with a fictitious group of the old tree, to which variant 6's (CAM)
  applies; variant 6 depends on membership only at occurring labels (`Rb_odrsuw_congr_occ`,
  `Rf_odrsuw_congr_occ`).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Variant 5 depends on the agents only through membership -/

section v5
variable {I I' O : Type} [DecidableEq I] [DecidableEq I'] {S : Sig} {ag : OwnerMap S I}
  {ag' : OwnerMap S I'} {G : Group I} {G' : Group I'} (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G')
  (ε : Event O) [DecidablePred ε]
include h
variable {T : GTree S O K}

theorem riskZ_congr_own (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree) :
    riskZ ownerInfo ag G ε T τ r p s = riskZ ownerInfo ag' G' ε T τ r p s := by
  unfold riskZ
  cases s.actAt with
  | none => rfl
  | some ya =>
    obtain ⟨y, a⟩ := ya
    show lmax _ ((ownerInfo : InfoModel I S O K).cls T ag G p) =
      lmax _ ((ownerInfo : InfoModel I' S O K).cls T ag' G' p)
    have hcls : (ownerInfo : InfoModel I S O K).cls T ag G p =
      (ownerInfo : InfoModel I' S O K).cls T ag' G' p := rfl
    rw [hcls]
    exact lmax_congr _ fun q _ => by
      rw [pmin_congr fun σ => likeAt_congr_own h ε _ τ T r q,
        pmin_congr fun σ => likeAt_congr_own h ε σ τ T r q]

theorem Rb_odqsuw_congr_own (p : Path T) : Rb_odqsuw ownerInfo ag G ε T p = Rb_odqsuw ownerInfo ag' G' ε T p := by
  unfold Rb_odqsuw
  exact pmax_congr fun τ => rmax_congr fun r =>
    (pathSum_congr ag G (fun q s _ => riskZ_congr_own h ε τ r q s) p).trans
      (pathSum_congr_own ag G h _ p)

theorem Rf_odqsuw_congr_own (p : Path T) : Rf_odqsuw ownerInfo ag G ε T p = Rf_odqsuw ownerInfo ag' G' ε T p := by
  have hcls : ∀ q : Path T, (ownerInfo : InfoModel I S O K).cls T ag G q =
      (ownerInfo : InfoModel I' S O K).cls T ag' G' q := fun _ => rfl
  unfold Rf_odqsuw stepMax
  exact lmax_congr _ fun s _ => rho_congr_own ε hcls h p s

end v5

theorem odqsuw_ownOnly : (odqsuw (ownerInfos K)).OwnOnly := by
  intro I I' O _ _ S ag ag' T ε _ G G' h p
  exact ⟨Rb_odqsuw_congr_own h ε p, Rf_odqsuw_congr_own h ε p⟩

theorem odqsuw_IGC : (odqsuw (ownerInfos K)).IGC := by
  intro I O _ S ag T _ ε _ G i i' hi hi' p
  exact ⟨(Rb_odqsuw_congr_own (own_iff_merge ag G hi hi') ε p).symm,
    (Rf_odqsuw_congr_own (own_iff_merge ag G hi hi') ε p).symm⟩

theorem odqsuw_Anon : (odqsuw (ownerInfos K)).Anon := by
  intro I I' O _ _ S ag T _ ε _ G f hf p
  exact ⟨(Rb_odqsuw_congr_own (own_iff_image ag G f hf) ε p).symm,
    (Rf_odqsuw_congr_own (own_iff_image ag G f hf) ε p).symm⟩

theorem odqsuw_g_Anon : (odqsuw (ownerInfos K)).closure.Anon := RF.closure_Anon _ odqsuw_Anon

namespace Examples.IAT5fail

/-- before the pull no subgroup of the pair is charged more than `1` at the bad outcome -/
theorem Rb_odqsuw_T_le_one : ∀ H : Finset (Fin 2),
    (Rb_odqsuw (K := ℚ)) ownerInfo ag H ε T (h.back IATdec.bk (v (K := ℚ))) ≤ 1 := by decide +kernel

end Examples.IAT5fail

open Examples in
/-- the closure of variant 5 violates the decision part of (IAT) on variant 5's own
counterexample: after the pull the pair is charged `2`, before it no subgroup more than `1` -/
theorem odqsuw_g_not_IATdec : ¬ (odqsuw (ownerInfos ℚ)).closure.IATdec := by
  intro hax
  have he := (hax IAT5fail.Sg0 (.fin 0) (.fin 2) IAT5fail.ag IAT5fail.wf IAT5fail.wf' IAT5fail.h
    IAT5fail.ε {0, 1} IAT5fail.count IAT5fail.v).1 rfl
  have h2 : (2 : ℚ) ≤ (odqsuw (ownerInfos ℚ)).closure.Rb _ IAT5fail.ag IAT5fail.T' IAT5fail.ε {0, 1}
      IAT5fail.v :=
    le_trans (le_of_eq IAT5fail.Rb_odqsuw_T'.symm)
      ((odqsuw (ownerInfos ℚ)).le_closure_Rb IAT5fail.ag IAT5fail.T' IAT5fail.ε (G := {0, 1})
        (Finset.Subset.refl _) IAT5fail.v)
  have h1 : (odqsuw (ownerInfos ℚ)).closure.Rb _ IAT5fail.ag IAT5fail.T IAT5fail.ε {0, 1}
      (IAT5fail.h.back IATdec.bk IAT5fail.v) ≤ 1 :=
    (odqsuw (ownerInfos ℚ)).closure_Rb_le IAT5fail.ag IAT5fail.T IAT5fail.ε fun H _ =>
      IAT5fail.Rb_odqsuw_T_le_one H
  rw [he] at h2
  linarith

theorem odqsuw_g_not_IAT : ¬ (odqsuw (ownerInfos ℚ)).closure.IAT := fun h => odqsuw_g_not_IATdec h.2

/-! ### (MBF) for the subgroup closure -/

namespace RF

variable (R : RF K)

/-- the subgroup closure of a nonnegative function whose forward responsibility vanishes at
the nodes of non-members inherits (MBF): the maximising subgroup either owns the node, and its
witness outcome serves (the group follows the history of the witness path), or it does not, and
its forward value is `0` -/
theorem closure_MBF (hT : R.Tame) (hN : R.RfNotMem) (hR : R.MBF) : R.closure.MBF := by
  intro I O _ S ag T hT' ε _ G p hp
  obtain ⟨H, hH, hval⟩ := R.exists_closure_Rf_eq ag T ε (G := G) p
  by_cases hpH : p.subtree.isGdec ag H = true
  · obtain ⟨σ, q, hq, -, hle⟩ := hR S ag T hT' ε H p hpH
    refine ⟨q.histProfile σ, q, hq, Path.follows_histProfile ag G σ (hT'.subtree p) q, ?_⟩
    rw [hval]
    exact hle.trans (R.le_closure_Rb ag T ε hH _)
  · have h0 : R.Rf S ag T ε H p = 0 := hN S ag T ε H p fun y hy hyH => hpH <| by
      obtain ⟨y', child, hpy, -⟩ := (GTree.isGdec_eq_true_iff ag G _).mp hp
      rw [hpy] at hy ⊢
      simp only [GTree.label?, Option.some.injEq] at hy
      subst hy
      exact (GTree.isGdec_eq_true_iff ag H _).mpr ⟨y', child, rfl, hyH⟩
    refine ⟨S.defaultProfile, Path.followTo S.defaultProfile p.subtree,
      Path.followTo_isOutcome _ _, Path.followTo_follows ag G _ _, ?_⟩
    rw [hval, h0]
    exact (R.closure_tame hT).Rb_nonneg S ag T ε G _

end RF

theorem quwods_g_MBF : (quwods (ownerInfos K)).closure.MBF :=
  RF.closure_MBF _ (quwods_tame _) (quwods_rfNotMem _) (quwods_MBF _)
theorem odquwns_g_MBF : (odquwns (ownerInfos K)).closure.MBF :=
  RF.closure_MBF _ (odquwns_tame _) (odquwns_rfNotMem _) (odquwns_MBF _)
theorem odqsuw_g_MBF : (odqsuw (ownerInfos K)).closure.MBF :=
  RF.closure_MBF _ (odqsuw_tame _) (odqsuw_rfNotMem _) (odqsuw_MBF _)

/-! ### Variant 8 is not continuous at zero probabilities -/

open Examples.ZeroProb in
/-- variant 8 agrees with variant 6 on the example of `odrsuw_not_PContJ`, whose agent owns a single
label, so it violates (PContJ) in the same way -/
theorem odrsuw_i_not_PContJ : ¬ (odrsuw_i ℚ).PContJ := by
  intro h
  have hc : (labelsOf ag G).card ≤ 1 := by decide
  have e : ∀ p : ℚ, (odrsuw_i ℚ).Rf Sg ag (Tp p) ε G (pu2 p) = (odrsuw (ownerInfos ℚ)).Rf Sg ag (Tp p) ε G (pu2 p) :=
    fun p => (odrsuw (ownerInfos ℚ)).labelClosure_Rf_card odrsuw_ownOnly (odrsuw_tame _) ag (Tp p) ε hc (pu2 p)
  obtain ⟨η, hη, hη'⟩ := h Sg ag (Tp 0) (wf_Tp 0 le_rfl zero_le_one) ε G (pu2 0) (1 / 2)
    (by norm_num)
  set p : ℚ := min (η / 2) (1 / 2) with hp
  have hp0 : 0 < p := lt_min (by linarith) (by norm_num)
  have hp1 : p ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hd : (shape p).dist < η :=
    (dist_shape p hp0.le).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have h2 := (hη' (Tp p) (shape p) (wf_Tp p hp0.le hp1) hd).2
  rw [transport_shape, e, e, Rf_zero, sub_zero] at h2
  have h3 := one_le_Rf p hp0
  rw [abs_of_nonneg (by linarith)] at h2
  linarith

/-! ### (NRV) for the sub-self closures -/

theorem odrsuw_h_NRV : (odrsuw_h ℚ).NRV := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  obtain ⟨G, hG, hpos⟩ := odrsuw_NRV S ag T hT ε hnu hε q hq
  exact ⟨G, hG, hpos.trans_le (odrsuw_below_odrsuw_h (Config.mk S ag T ε G q false))⟩

theorem odrspuw_h_NRV : (odrspuw_h ℚ).NRV := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  obtain ⟨G, hG, hpos⟩ := odrspuw_NRV S ag T hT ε hnu hε q hq
  exact ⟨G, hG, hpos.trans_le (odrspuw_below_odrspuw_h (Config.mk S ag T ε G q false))⟩

/-! ### (NUR) fails for the closures of variants 2 and 4 -/

namespace Examples.NURc

/-- `i` (label `0`) chooses `x = 0`, handing over to `j` (label `1`: `x = 0` bad, `y = 1`
good), or `y = 1`, a gamble (good with probability `3/4`, bad with `1/4`) -/
abbrev Sg : Sig := { Y := Fin 2, ys := [0, 1], mem_ys := by decide, act := fun _ => .fin 1 }

def ag : Sg.Y → Fin 2 := ![0, 1]

def T : GTree Sg (Fin 4) K :=
  .decision 0 ![.decision 1 ![.outcome 0, .outcome 1],
    .chance (.fin 1) ![3/4, 1/4] ![.outcome 2, .outcome 3]]

def ε (o : Fin 4) : Prop := o = 0 ∨ o = 3
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 0 ∨ o = 3))

/-- hand over, then bad -/
def oxx : Path (T (K := K)) := .cons (.dec 0) (.cons (.dec 0) .here)
/-- hand over, then good -/
def oxy : Path (T (K := K)) := .cons (.dec 0) (.cons (.dec 1) .here)
/-- gamble, good luck -/
def oy : Path (T (K := K)) := .cons (.dec 1) (.cons (.chn 0) .here)

def Gij : Finset (Fin 2) := {0, 1}

theorem wf : (T (K := ℚ)).WF := by decide +kernel

/-- `j` is charged for its bad choice, `i` alone for trusting `j`, the pair for the gamble -/
theorem Rb_quwods_xx : (Rb_quwods (K := ℚ)) ownerInfo ag {1} ε T oxx = 1 := by decide +kernel
theorem Rb_quwods_xy : (Rb_quwods (K := ℚ)) ownerInfo ag {0} ε T oxy = 3/4 := by decide +kernel
theorem Rb_quwods_y : (Rb_quwods (K := ℚ)) ownerInfo ag Gij ε T oy = 1/4 := by decide +kernel
theorem Rb_odquwns_xx : (Rb_odquwns (K := ℚ)) ownerInfo ag {1} ε T oxx = 1 := by decide +kernel
theorem Rb_odquwns_xy : (Rb_odquwns (K := ℚ)) ownerInfo ag {0} ε T oxy = 1/2 := by decide +kernel
theorem Rb_odquwns_y : (Rb_odquwns (K := ℚ)) ownerInfo ag Gij ε T oy = 1/4 := by decide +kernel
/-- variants 2 and 4 themselves do not charge the pair after "hand over, then good" -/
theorem Rb_quwods_xy_pair : (Rb_quwods (K := ℚ)) ownerInfo ag Gij ε T oxy = 0 := by decide +kernel
theorem Rb_odquwns_xy_pair : (Rb_odquwns (K := ℚ)) ownerInfo ag Gij ε T oxy = 0 := by decide +kernel

/-- every strategy of the pair allows one of the three outcomes -/
theorem cover (σ : Profile Sg) :
    ((oxx (K := ℚ)).follows ag Gij σ = true ∨ (oxy (K := ℚ)).follows ag Gij σ = true) ∨
      (oy (K := ℚ)).follows ag Gij σ = true := by
  obtain ⟨a, b, rfl⟩ : ∃ a b : Fin 2, σ = fun y => if y = 0 then a else b :=
    ⟨σ 0, σ 1, funext fun y => by fin_cases y <;> rfl⟩
  fin_cases a <;> fin_cases b <;> decide

end Examples.NURc

open Examples.NURc in
/-- a closure fails (NUR) as soon as some subgroup of the pair is charged at each of the
three outcomes -/
theorem RF.closure_not_NUR_pair (R : RF ℚ) (hxx : 0 < R.closure.Rb Sg ag T ε Gij oxx)
    (hxy : 0 < R.closure.Rb Sg ag T ε Gij oxy) (hy : 0 < R.closure.Rb Sg ag T ε Gij oy) :
    ¬ R.closure.NUR := by
  intro h
  obtain ⟨σ, hσ⟩ := h Sg ag T wf ε Gij
  rcases cover σ with (hf | hf) | hf
  · exact absurd (hσ oxx rfl hf) hxx.ne'
  · exact absurd (hσ oxy rfl hf) hxy.ne'
  · exact absurd (hσ oy rfl hf) hy.ne'

open Examples.NURc in
theorem quwods_g_not_NUR : ¬ (quwods (ownerInfos ℚ)).closure.NUR := by
  refine RF.closure_not_NUR_pair _ ?_ ?_ ?_
  · refine lt_of_lt_of_le ?_
      ((quwods (ownerInfos ℚ)).le_closure_Rb ag T ε (G := Gij) (H := {1}) (by decide) oxx)
    show (0 : ℚ) < Rb_quwods ownerInfo ag {1} ε T oxx
    rw [Rb_quwods_xx]; norm_num
  · refine lt_of_lt_of_le ?_
      ((quwods (ownerInfos ℚ)).le_closure_Rb ag T ε (G := Gij) (H := {0}) (by decide) oxy)
    show (0 : ℚ) < Rb_quwods ownerInfo ag {0} ε T oxy
    rw [Rb_quwods_xy]; norm_num
  · refine lt_of_lt_of_le ?_
      ((quwods (ownerInfos ℚ)).le_closure_Rb ag T ε (G := Gij) (H := Gij) subset_rfl oy)
    show (0 : ℚ) < Rb_quwods ownerInfo ag Gij ε T oy
    rw [Rb_quwods_y]; norm_num

open Examples.NURc in
theorem odquwns_g_not_NUR : ¬ (odquwns (ownerInfos ℚ)).closure.NUR := by
  refine RF.closure_not_NUR_pair _ ?_ ?_ ?_
  · refine lt_of_lt_of_le ?_
      ((odquwns (ownerInfos ℚ)).le_closure_Rb ag T ε (G := Gij) (H := {1}) (by decide) oxx)
    show (0 : ℚ) < Rb_odquwns ownerInfo ag {1} ε T oxx
    rw [Rb_odquwns_xx]; norm_num
  · refine lt_of_lt_of_le ?_
      ((odquwns (ownerInfos ℚ)).le_closure_Rb ag T ε (G := Gij) (H := {0}) (by decide) oxy)
    show (0 : ℚ) < Rb_odquwns ownerInfo ag {0} ε T oxy
    rw [Rb_odquwns_xy]; norm_num
  · refine lt_of_lt_of_le ?_
      ((odquwns (ownerInfos ℚ)).le_closure_Rb ag T ε (G := Gij) (H := Gij) subset_rfl oy)
    show (0 : ℚ) < Rb_odquwns ownerInfo ag Gij ε T oy
    rw [Rb_odquwns_y]; norm_num

/-! ### (PAM) fails for the closure of variant 2 -/

namespace Examples.PAMfail_quwods

/-- before the removal no subgroup of the pair is charged at the outcome -/
theorem Rb_quwods_T_sub : ∀ H ⊆ ({0, 1} : Finset (Fin 2)),
    Rb_quwods ownerInfo ag H ε T (h.back CAM.bk (q.append r)) = 0 := by decide +kernel

end Examples.PAMfail_quwods

open Examples.PAMfail_quwods in
/-- the closure of variant 2 violates (PAM) on variant 2's counterexample: the pair is charged
`1` after the removal, no subgroup anything before it -/
theorem quwods_g_not_PAM : ¬ (quwods (ownerInfos ℚ)).closure.PAM := by
  intro hax
  have h1 := hax Sg (.fin 0) ag 1 wf wf' h ε {0, 1} q hlab hloc (by decide) rfl r hr
  have h2 := (quwods (ownerInfos ℚ)).le_closure_Rb ag' T' ε (G := ({0, 1} : Finset (Fin 2)))
    (H := {0, 1}) subset_rfl (q.append r)
  have h2' : (quwods (ownerInfos ℚ)).Rb _ ag' T' ε {0, 1} (q.append r) = 1 := Rb_quwods_T'
  have h3 : (quwods (ownerInfos ℚ)).closure.Rb Sg ag T ε {0, 1} (h.back CAM.bk (q.append r)) ≤ 0 := by
    apply RF.closure_Rb_le
    intro H hH
    exact (Rb_quwods_T_sub H hH).le
  rw [h2'] at h2
  have h4 := h2.trans (h1.trans h3)
  norm_num at h4

/-! ### (CAM) for the closure of variant 3 -/

section CAM3
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {ι : Ix} {y : S.Y}

/-- `CAM.root` at a node of a non-member: the others' profile picks the same surviving branch
in both trees -/
theorem CAM.root_not_mem (e : S.Act y ≃ (Ix.opt ι).T) (child : S.Act y → GTree S O K)
    (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε] (hy : ag y ∉ G)
    (hc : ∀ a z, Occ z (child a) → z ≠ y) :
    DomΦ ag (CAM.ag' ag y) G ε (CAM.Φ y e) (GTree.decision y child)
      (GTree.decision none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)) := by
  intro τ' r'
  refine ⟨CAM.res e child r', fun σ' => ?_⟩
  simp only [like]
  rw [ite_eq_right (show CAM.ag' ag y none ∉ G from hy), ite_eq_right hy, CAM.Φ_self,
    CAM.res_spec]
  rw [like_relabelBackA ag (CAM.ag' ag y) G ε (CAM.hag ag y) σ' τ' _ (r' (τ' none))]
  exact like_congr_labels ag G ε _
    (fun z hz => ⟨(CAM.Φ_of_ne σ' (hc _ z hz)).symm, (CAM.Φ_of_ne τ' (hc _ z hz)).symm⟩) _

/-- removing an action does not increase the influence at the rewritten node (whose fresh label
makes it a class of its own), whether or not the group owns the node -/
theorem Rf_odquws_CAM_le (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
    {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (hT : T.WF)
    (h : Ctx (S.addLabelHom ι) (CAM ι) T T') (q : Path T')
    (hlab : h.locals.map (fun l => l.2.2.label) = [y]) (hloc : h.localPositions = [q]) :
    Rf_odquws ownerInfo (CAM.ag' ag y) G ε T' q ≤ Rf_odquws ownerInfo ag G ε T (h.back CAM.bk q) := by
  obtain ⟨e, child, hq, hb⟩ := CAM.setup h q hlab hloc
  have hfresh : ∀ a z, Occ z (child a) → z ≠ y := fun a z hz hzy => by
    subst hzy
    have hwf := hT.subtree (h.back CAM.bk q)
    rw [hb] at hwf
    exact (occ_iff_countLabel_ne_zero _ _).1 hz (hwf.countLabel_child a)
  have hd : DomΦ ag (CAM.ag' ag y) G ε (CAM.Φ y e) (h.back CAM.bk q).subtree q.subtree := by
    rw [hq, hb]
    by_cases hy : ag y ∈ G
    · exact CAM.root e child ag G ε hy hfresh
    · exact CAM.root_not_mem e child ag G ε hy hfresh
  have hs' := CAM.cls_new (y := y) ag G h q hloc (by rw [hq]; rfl)
  unfold Rf_odquws
  exact influence_le_of_clsSimΦ (clsSimΦ_of_singleton hs' hd)

end CAM3

/-- the closure of variant 3 satisfies (CAM): the influence at the rewritten node does not
increase for the subgroups that do not own it either (`Rf_odquws_CAM_le`) -/
theorem odquws_g_CAM : (odquws (ownerInfos K)).closure.CAM := by
  intro I O _ S ι ag y T T' hT _ h ε _ G q hlab hloc _ _
  exact (odquws (ownerInfos K)).closure_Rf_le_closure_Rf _ _ G _ _ fun H _ =>
    Rf_odquws_CAM_le ag H ε hT h q hlab hloc

/-! ### Variant 6 depends on membership only at the occurring labels -/

section occ
variable {I I' : Type} [DecidableEq I] [DecidableEq I'] {S : Sig} {O : Type}
  {ag : OwnerMap S I} {ag' : OwnerMap S I'} {G : Group I} {G' : Group I'} (ε : Event O)
  [DecidablePred ε]

theorem like_congr_occ_mem (σ τ : Profile S) : ∀ (t : GTree S O K),
    (∀ z, Occ z t → (ag z ∈ G ↔ ag' z ∈ G')) → ∀ r : Res t,
      like ag G ε σ τ t r = like ag' G' ε σ τ t r
  | .outcome _, _, _ => rfl
  | .decision y child, h, r => by
      by_cases hy : ag y ∈ G
      · have hy' : ag' y ∈ G' := (h y Occ.decision_self).1 hy
        simp only [like]
        rw [ite_eq_left hy, ite_eq_left hy']
        exact like_congr_occ_mem σ τ (child (σ y)) (fun z hz => h z (Occ.of_step (.dec (σ y)) hz)) _
      · have hy' : ag' y ∉ G' := fun hy' => hy ((h y Occ.decision_self).2 hy')
        simp only [like]
        rw [ite_eq_right hy, ite_eq_right hy']
        exact like_congr_occ_mem σ τ (child (τ y)) (fun z hz => h z (Occ.of_step (.dec (τ y)) hz)) _
  | .ambiguity _ child, h, (i, r) => by
      simp only [like]
      exact like_congr_occ_mem σ τ (child i) (fun z hz => h z (Occ.of_step (.amb i) hz)) (r i)
  | .chance _ _ child, h, r => by
      simp only [like]
      congr 1
      exact List.map_congr_left fun i _ => by
        rw [like_congr_occ_mem σ τ (child i) (fun z hz => h z (Occ.of_step (.chn i) hz)) (r i)]

theorem Path.reachable_congr_occ (τ : Profile S) : ∀ {t : GTree S O K} (r : Res t) (q : Path t),
    (∀ z, Occ z t → (ag z ∈ G ↔ ag' z ∈ G')) →
      Path.reachable ag G τ r q = Path.reachable ag' G' τ r q
  | _, _, .here, _ => rfl
  | .decision y _, r, .cons (.dec a) q, h => by
      show ((decide (ag y ∈ G) || decide (τ y = a)) && Path.reachable ag G τ (r a) q) =
        ((decide (ag' y ∈ G') || decide (τ y = a)) && Path.reachable ag' G' τ (r a) q)
      rw [Path.reachable_congr_occ τ (r a) q (fun z hz => h z (Occ.of_step (.dec a) hz)),
        decide_eq_decide.mpr (h y Occ.decision_self)]
  | .ambiguity _ _, (i, r), .cons (.amb j) q, h => by
      show (decide (i = j) && Path.reachable ag G τ (r j) q) =
        (decide (i = j) && Path.reachable ag' G' τ (r j) q)
      rw [Path.reachable_congr_occ τ (r j) q (fun z hz => h z (Occ.of_step (.amb j) hz))]
  | .chance _ p _, r, .cons (.chn j) q, h => by
      show (decide (0 < p j) && Path.reachable ag G τ (r j) q) =
        (decide (0 < p j) && Path.reachable ag' G' τ (r j) q)
      rw [Path.reachable_congr_occ τ (r j) q (fun z hz => h z (Occ.of_step (.chn j) hz))]

theorem GTree.isGdec_congr_label (t : GTree S O K)
    (h : ∀ z, t.label? = some z → (ag z ∈ G ↔ ag' z ∈ G')) :
    t.isGdec ag G = t.isGdec ag' G' := by
  cases t with
  | decision y child => exact decide_eq_decide.mpr (h y rfl)
  | _ => rfl

variable {T : GTree S O K} (h : ∀ z, Occ z T → (ag z ∈ G ↔ ag' z ∈ G'))
include h

theorem pathSum_congr_occ (Δ : (q : Path T) → Step q.subtree → K) (p : Path T) :
    pathSum ag G T Δ p = pathSum ag' G' T Δ p := by
  unfold pathSum
  congr 1
  refine List.map_congr_left fun x _ => ?_
  rw [GTree.isGdec_congr_label x.1.subtree fun z hz => h z ⟨x.1, hz⟩]

theorem likeAt_congr_occ (σ τ : Profile S) (r : Res T) (q : Path T) :
    likeAt ag G ε σ τ T r q = likeAt ag' G' ε σ τ T r q :=
  like_congr_occ_mem ε σ τ _ (fun z hz => h z (Occ.of_path q hz)) _

theorem riskZ_odrsuw_congr_occ (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree) :
    riskZ_odrsuw ownerInfo ag G ε T τ r p s = riskZ_odrsuw ownerInfo ag' G' ε T τ r p s := by
  rcases hs : s.actAt with _ | ⟨y, a⟩
  · rw [riskZ_odrsuw_eq_zero_of_actAt_none ownerInfo ag G ε τ r p s hs,
      riskZ_odrsuw_eq_zero_of_actAt_none ownerInfo ag' G' ε τ r p s hs]
  · rw [riskZ_odrsuw_eq_dec ownerInfo ag G ε τ r p s hs, riskZ_odrsuw_eq_dec ownerInfo ag' G' ε τ r p s hs]
    unfold riskZ_odrsuw_Dec
    have hcls : (ownerInfo : InfoModel I S O K).cls T ag G p =
      (ownerInfo : InfoModel I' S O K).cls T ag' G' p := rfl
    rw [hcls, List.filter_congr fun q _ => Path.reachable_congr_occ τ r q h]
    exact lmax_congr _ fun q _ => by
      rw [pmin_congr fun σ => likeAt_congr_occ ε h _ τ r q,
        pmin_congr fun σ => likeAt_congr_occ ε h σ τ r q]

/-- variant 6 depends on the group only through membership at the labels occurring in the
tree -/
theorem Rb_odrsuw_congr_occ (p : Path T) : Rb_odrsuw ownerInfo ag G ε T p = Rb_odrsuw ownerInfo ag' G' ε T p := by
  unfold Rb_odrsuw
  exact pmax_congr fun τ => rmax_congr fun r =>
    (pathSum_congr ag G (fun q s _ => riskZ_odrsuw_congr_occ ε h τ r q s) p).trans
      (pathSum_congr_occ h _ p)

theorem Rf_odrsuw_congr_occ (p : Path T) : Rf_odrsuw ownerInfo ag G ε T p = Rf_odrsuw ownerInfo ag' G' ε T p :=
  lmax_congr _ fun s _ => pmax_congr fun τ => rmax_congr fun r => riskZ_odrsuw_congr_occ ε h τ r p s

end occ

/-! ### (CAM) for variant 8 -/

/-- after a (CAM) step at a complete-information node, its old label no longer occurs -/
theorem CAM.not_occ_old {S : Sig} {O : Type} {ι : Ix} {y : S.Y} {T : GTree S O K}
    {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) (CAM ι) T T') (q : Path T')
    (hlab : h.locals.map (fun l => l.2.2.label) = [y]) (hloc : h.localPositions = [q])
    (hc1 : T.countLabel y = 1) : ¬ Occ (some y) T' := by
  rintro ⟨p', hp'⟩
  obtain ⟨e, child, hq, hb⟩ := CAM.setup h q hlab hloc
  have hU : UniqM (· = y) T := UniqM.of_countLabel fun z hz => hz ▸ hc1.le
  have hqlab : q.subtree.label? = some none := by rw [hq]; rfl
  have hblab : (h.back CAM.bk q).subtree.label? = some y := by rw [hb]; rfl
  have hback := Ctx.back_labelΦ CAM.bk h (fun l₁ _ => by
    cases l₁ with
    | remove _ e₁ child₁ => exact CAM.lab_bk e₁ child₁) p' y hp'
  have hpq : h.back CAM.bk p' = h.back CAM.bk q := hU y rfl _ _ hback hblab
  have := Ctx.eq_of_back_eq_local CAM.bk (fun l => by cases l; rfl) (fun l₁ => by
    cases l₁ with
    | remove _ e₁ child₁ => exact CAM.bk_here e₁ child₁) h q p'
    (hloc ▸ List.mem_singleton_self q) hpq
  subst this
  rw [hqlab] at hp'
  cases hp'

/-- variant 8 satisfies (CAM): a fictitious group that does not own the rewritten node has
forward responsibility `0` there; one that owns it agrees, on the labels still occurring, with
the fictitious group of the old tree owning the old node and the same other labels, and
variant 6 has (CAM) -/
theorem odrsuw_i_CAM : (odrsuw_i K).CAM := by
  intro I O _ S ι ag y T T' hT _ h ε _ G q hlab hloc hy hc1
  have hnocc := CAM.not_occ_old h q hlab hloc hc1
  obtain ⟨e, child, hq, -⟩ := CAM.setup h q hlab hloc
  have hqlab : q.subtree.label? = some none := by rw [hq]; rfl
  apply RF.labelClosure_Rf_le
  intro M'' hM''
  by_cases hn : none ∈ M''
  · set M : Finset S.Y := insert y ((labelsOf ag G).filter fun z => some z ∈ M'') with hMdef
    have hM : M ⊆ labelsOf ag G :=
      Finset.insert_subset (mem_labelsOf.2 hy) (Finset.filter_subset _ _)
    have hyM : agFict ag M y ∈ ({none} : Finset (Option I)) :=
      (agFict_mem_iff ag M y).2 (Finset.mem_insert_self _ _)
    have hocc : ∀ z, Occ z T' →
        (agFict (fun z : Option S.Y => z.elim (ag y) ag) M'' z ∈ ({none} : Finset (Option I)) ↔
          CAM.ag' (agFict ag M) y z ∈ ({none} : Finset (Option I))) := by
      intro z hz
      rw [agFict_mem_iff (fun z : Option S.Y => z.elim (ag y) ag) M'' z]
      cases z with
      | none => exact ⟨fun _ => hyM, fun _ => hn⟩
      | some w =>
        rw [show CAM.ag' (agFict ag M) y (some w) = agFict ag M w from rfl, agFict_mem_iff ag M w,
          hMdef, Finset.mem_insert, Finset.mem_filter]
        have hwy : w ≠ y := fun hwy => hnocc (hwy ▸ hz)
        constructor
        · intro hw
          have hw' := mem_labelsOf.1 (hM'' hw)
          exact Or.inr ⟨mem_labelsOf.2 hw', hw⟩
        · rintro (hw | ⟨-, hw⟩)
          · exact absurd hw hwy
          · exact hw
    calc (odrsuw (ownerInfos K)).Rf _ (agFict (fun z : Option S.Y => z.elim (ag y) ag) M'') T' ε {none} q
        = Rf_odrsuw ownerInfo (CAM.ag' (agFict ag M) y) {none} ε T' q := Rf_odrsuw_congr_occ ε hocc q
      _ ≤ Rf_odrsuw ownerInfo (agFict ag M) {none} ε T (h.back CAM.bk q) :=
          Rf_odrsuw_CAM_le (agFict ag M) {none} ε hT h q hlab hloc hyM hc1
      _ ≤ (odrsuw (ownerInfos K)).labelClosure.Rf S ag T ε G (h.back CAM.bk q) :=
          (odrsuw (ownerInfos K)).le_labelClosure_Rf ag T ε hM _
  · have h0 : Rf_odrsuw ownerInfo (agFict (fun z : Option S.Y => z.elim (ag y) ag) M'') {none} ε T' q
        = 0 :=
      Rf_odrsuw_eq_zero_of_not_mem ownerInfo _ _ ε q fun z hz => by
        rw [hqlab, Option.some.injEq] at hz
        subst hz
        rw [agFict_mem_iff]
        exact hn
    show Rf_odrsuw ownerInfo (agFict (fun z : Option S.Y => z.elim (ag y) ag) M'') {none} ε T' q ≤ _
    rw [h0]
    exact (Rf_odrsuw_nonneg ownerInfo (agFict ag ∅) {none} ε _).trans
      ((odrsuw (ownerInfos K)).le_labelClosure_Rf ag T ε (Finset.empty_subset _) _)

end Responsibility
