import Responsibility.Results.Closure
import Responsibility.Results.NSR_odrsuw
import Responsibility.Results.Variant_odqsuw
import Responsibility.Results.Printed
import Responsibility.Results.IND
import Responsibility.Results.IAT
import Responsibility.Results.MBF
import Responsibility.Results.FIU
import Responsibility.Results.PAM
import Responsibility.Results.IOA_odqsuw
import Responsibility.Results.IND_odqsuw
import Responsibility.Results.Table1

/-!
# The (GSM) closures of variants 2–5, and (IGC)

For `k = 2, …, 5` the closure `(RFk ownerInfos).closure` (written `k^c` in the tables)
inherits the fixed-group axioms of variant `k` through the generic theorems of
`Results/Closure.lean`; the counterexamples of variant `k` that use a single agent
transfer as well, since the closure agrees with `k` on single agents (`RF.Tame`).  What the
closure gains is (GSM); what every closure loses is (IGC) and (NSR): merging the two agents
of the (GSM) counterexample into one makes the subgroup structure, and with it the
responsibility of the pair, disappear.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Tameness of variants 2–5 -/

section tame
variable {I : Type} {S : Sig} {O : Type} [DecidableEq I] (IM : InfoModel I S O K) (ag : OwnerMap S I)
  (G : Group I) (ε : Event O) [DecidablePred ε] {T : GTree S O K}

omit [DecidableEq I] in
theorem cmax_zero (p : Path T) : cmax IM ag G T p (fun _ => (0 : K)) = 0 :=
  le_antisymm (cmax_le IM ag G fun _ _ => le_rfl)
    (le_cmax IM ag G p (fun _ => 0) (IM.self_mem T ag G p))

/-- committing to an action at a label of a non-member changes nothing -/
theorem pmin_update_of_not_mem (τ : Profile S) (r : Res T) (q : Path T) {y : S.Y} (a : S.Act y)
    (hy : ag y ∉ G) :
    (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) =
      pmin fun σ => likeAt ag G ε σ τ T r q :=
  pmin_congr fun σ => likeAt_congr_mem ag G ε τ
    (fun y' hy' => Function.update_of_ne (fun h : y' = y => hy (h ▸ hy')) a σ) r q

theorem muActDec_eq_mu_of_not_mem (p : Path T) {y : S.Y} (a : S.Act y) (hy : ag y ∉ G) :
    muActDec IM ag G ε T p y a = mu IM ag G ε T p := by
  unfold muActDec mu lam
  exact pmin_congr fun σ => pmax_congr fun τ => rmax_congr fun r => cmax_congr IM ag G fun q _ =>
    likeAt_congr_mem ag G ε τ
      (fun y' hy' => Function.update_of_ne (fun h : y' = y => hy (h ▸ hy')) a σ) r q

theorem dmu_eq_zero_of_not_mem (p : Path T) (s : Step p.subtree)
    (h : ∀ y, p.subtree.label? = some y → ag y ∉ G) : dmu IM ag G ε T p s = 0 := by
  unfold dmu muAct
  rcases hs : s.actAt with _ | ⟨y, a⟩
  · exact sub_self _
  · show muActDec IM ag G ε T p y a - mu IM ag G ε T p = 0
    rw [muActDec_eq_mu_of_not_mem IM ag G ε p a (h y (Step.label_of_actAt s hs)), sub_self]

theorem Rf_quwods_eq_zero_of_not_mem (p : Path T) (h : ∀ y, p.subtree.label? = some y → ag y ∉ G) :
    Rf_quwods IM ag G ε T p = 0 :=
  le_antisymm (lmax_le' _ le_rfl fun s _ => (dmu_eq_zero_of_not_mem IM ag G ε p s h).le)
    (lmax_nonneg' _ fun s _ => dmu_nonneg IM ag G ε p s)

theorem rhoDec_eq_zero_of_not_mem (p : Path T) {y : S.Y} (a : S.Act y) (hy : ag y ∉ G) :
    rhoDec IM ag G ε T p y a = 0 := by
  unfold rhoDec
  simp only [pmin_update_of_not_mem ag G ε _ _ _ a hy, sub_self, cmax_zero, Voting.rmax_const,
    Voting.pmax_const]

theorem rho_eq_zero_of_not_mem (p : Path T) (s : Step p.subtree)
    (h : ∀ y, p.subtree.label? = some y → ag y ∉ G) : rho IM ag G ε T p s = 0 := by
  unfold rho
  rcases hs : s.actAt with _ | ⟨y, a⟩
  · rfl
  · exact rhoDec_eq_zero_of_not_mem IM ag G ε p a (h y (Step.label_of_actAt s hs))

theorem drho_eq_zero_of_not_mem (p : Path T) (s : Step p.subtree)
    (h : ∀ y, p.subtree.label? = some y → ag y ∉ G) : drho IM ag G ε T p s = 0 := by
  unfold drho
  have h0 := rho_eq_zero_of_not_mem IM ag G ε p s h
  have h1 := rhoMin_le IM ag G ε p s
  have h2 := rhoMin_nonneg IM ag G ε p
  rw [h0] at h1 ⊢
  linarith

theorem influence_empty (p : Path T) : influence IM ag ∅ ε T p = 0 := by
  unfold influence
  have key : ∀ (τ : Profile S) (r : Res T) (q : Path T),
      (pmax fun σ => likeAt ag ∅ ε σ τ T r q) - (pmin fun σ => likeAt ag ∅ ε σ τ T r q) = 0 := by
    intro τ r q
    have e : ∀ σ, likeAt ag ∅ ε σ τ T r q = likeAt ag ∅ ε S.defaultProfile τ T r q := fun σ =>
      likeAt_congr_mem ag ∅ ε τ (fun _ h => absurd h (by simp)) r q
    rw [pmax_congr e, pmin_congr e, Voting.pmax_const, Voting.pmin_const, sub_self]
  simp only [key, cmax_zero, Voting.rmax_const, Voting.pmax_const]

theorem Rf_odquwns_eq_zero_of_not_mem (p : Path T) (h : ∀ y, p.subtree.label? = some y → ag y ∉ G) :
    Rf_odquwns IM ag G ε T p = 0 :=
  le_antisymm (lmax_le' _ le_rfl fun s _ => (drho_eq_zero_of_not_mem IM ag G ε p s h).le)
    (lmax_nonneg' _ fun s _ => drho_nonneg IM ag G ε p s)

theorem Rf_odqsuw_eq_zero_of_not_mem (p : Path T) (h : ∀ y, p.subtree.label? = some y → ag y ∉ G) :
    Rf_odqsuw IM ag G ε T p = 0 :=
  le_antisymm (lmax_le' _ le_rfl fun s _ => (rho_eq_zero_of_not_mem IM ag G ε p s h).le)
    (lmax_nonneg' _ fun s _ => rho_nonneg IM ag G ε p s)

theorem Rb_odqsuw_nonneg (p : Path T) : 0 ≤ Rb_odqsuw IM ag G ε T p := by
  unfold Rb_odqsuw
  obtain ⟨τ, hτ⟩ := exists_pmax_eq fun τ => rmax T fun r =>
    pathSum ag G T (riskZ IM ag G ε T τ r) p
  obtain ⟨r, hr⟩ := exists_rmax_eq fun r => pathSum ag G T (riskZ IM ag G ε T τ r) p
  rw [hτ, hr]
  exact pathSum_nonneg ag G _ (fun q s _ => riskZ_nonneg IM ag G ε τ r q s) p

theorem Rb_odqsuw_empty (p : Path T) : Rb_odqsuw IM ag ∅ ε T p = 0 := by
  unfold Rb_odqsuw
  rw [pmax_congr fun τ => rmax_congr fun r => pathSum_empty ag _ p, Voting.rmax_const,
    Voting.pmax_const]

end tame

theorem quwods_tame (IM : (InfoModels K)) : (quwods IM).Tame where
  Rb_nonneg S ag T ε _ G p := pathSum_nonneg ag G _ (fun q s _ => dmu_nonneg (IM S _) ag G ε q s) p
  Rf_nonneg S ag T ε _ G p := lmax_nonneg' _ fun s _ => dmu_nonneg (IM S _) ag G ε p s
  Rb_empty S ag T ε _ p := pathSum_empty ag _ p
  Rf_empty S ag T ε _ p := Rf_quwods_eq_zero_of_not_mem (IM S _) ag ∅ ε p fun _ _ => by simp

theorem quwods_rfNotMem (IM : (InfoModels K)) : (quwods IM).RfNotMem :=
  fun S ag T ε _ G p h => Rf_quwods_eq_zero_of_not_mem (IM S _) ag G ε p h

theorem odquws_tame (IM : (InfoModels K)) : (odquws IM).Tame where
  Rb_nonneg S ag T ε _ G p := pathSum_nonneg ag G _ (fun q s _ => rho_nonneg (IM S _) ag G ε q s) p
  Rf_nonneg S ag T ε _ G p := influence_nonneg (IM S _) ag G ε p
  Rb_empty S ag T ε _ p := pathSum_empty ag _ p
  Rf_empty S ag T ε _ p := influence_empty (IM S _) ag ε p

theorem odquwns_tame (IM : (InfoModels K)) : (odquwns IM).Tame where
  Rb_nonneg S ag T ε _ G p := pathSum_nonneg ag G _ (fun q s _ => drho_nonneg (IM S _) ag G ε q s) p
  Rf_nonneg S ag T ε _ G p := lmax_nonneg' _ fun s _ => drho_nonneg (IM S _) ag G ε p s
  Rb_empty S ag T ε _ p := pathSum_empty ag _ p
  Rf_empty S ag T ε _ p := Rf_odquwns_eq_zero_of_not_mem (IM S _) ag ∅ ε p fun _ _ => by simp

theorem odquwns_rfNotMem (IM : (InfoModels K)) : (odquwns IM).RfNotMem :=
  fun S ag T ε _ G p h => Rf_odquwns_eq_zero_of_not_mem (IM S _) ag G ε p h

theorem odqsuw_tame (IM : (InfoModels K)) : (odqsuw IM).Tame where
  Rb_nonneg S ag T ε _ G p := Rb_odqsuw_nonneg (IM S _) ag G ε p
  Rf_nonneg S ag T ε _ G p := lmax_nonneg' _ fun s _ => rho_nonneg (IM S _) ag G ε p s
  Rb_empty S ag T ε _ p := Rb_odqsuw_empty (IM S _) ag ε p
  Rf_empty S ag T ε _ p := Rf_odqsuw_eq_zero_of_not_mem (IM S _) ag ∅ ε p fun _ _ => by simp

theorem odqsuw_rfNotMem (IM : (InfoModels K)) : (odqsuw IM).RfNotMem :=
  fun S ag T ε _ G p h => Rf_odqsuw_eq_zero_of_not_mem (IM S _) ag G ε p h

/-! ### Generic negative results for closures -/

namespace RF
variable (R : RF ℚ)

/-- replacing one member by another destroys the subgroup structure: if `R` holds `i`
responsible and holds every subgroup innocent once `i'` has been replaced by `i`, the closure
fails (IGC) -/
theorem closure_not_IGC {I O : Type} [DecidableEq I] {S : Sig} {ag : OwnerMap S I} {T : GTree S O ℚ}
    (hT : T.WF) {ε : Event O} [DecidablePred ε] {G : Group I} {i i' : I} (hi : i ∈ G)
    (hi' : i' ∈ G) {p : Path T} (hpos : 0 < R.Rb S ag T ε {i} p)
    (hz : ∀ H ⊆ G, R.Rb S (fun y => if ag y = i' then i else ag y) T ε H p = 0) :
    ¬ R.closure.IGC := by
  intro h
  have e := (h S ag T hT ε G i i' hi hi' p).1
  have h1 : R.closure.Rb S (fun y => if ag y = i' then i else ag y) T ε G p ≤ 0 :=
    R.closure_Rb_le _ _ _ fun H hH => (hz H hH).le
  have h2 : 0 < R.closure.Rb S ag T ε G p :=
    hpos.trans_le (R.le_closure_Rb _ _ _ (Finset.singleton_subset_iff.mpr hi) p)
  rw [e] at h1
  exact absurd (h2.trans_le h1) (lt_irrefl 0)

/-- if `R` holds the first agent of the (GSM) counterexample responsible, the closure holds the
pair responsible at an outcome of its safe strategy and fails (NSR) -/
theorem closure_not_NSR (h1 : 1 ≤ R.Rb Examples.GSMfail.Sg Examples.GSMfail.ag Examples.GSMfail.T
    Examples.GSMfail.ε Examples.GSMfail.Gi Examples.GSMfail.o1) : ¬ R.closure.NSR := by
  intro h
  have hz := h Examples.GSMfail.Sg Examples.GSMfail.ag Examples.GSMfail.T Examples.GSMfail.wf
    Examples.GSMfail.ε Examples.GSMfail.Gij Examples.GSMfail.complete Examples.GSMfail.σsafe
    Examples.GSMfail.σsafe_safe Examples.GSMfail.o1 rfl (by decide +kernel)
  have h2 := h1.trans (R.le_closure_Rb _ _ _ Examples.GSMfail.Gi_subset Examples.GSMfail.o1)
  rw [hz] at h2
  norm_num at h2

open Examples.Climate in
/-- the single agent of Fig. 2(a) cannot avoid responsibility under `R`; neither under the
closure -/
theorem closure_not_NUR (hT : R.Tame) (h10 : R.Rb Sg ag T ε G v10 = 1) (h11 : R.Rb Sg ag T ε G v11 = 1) :
    ¬ R.closure.NUR := by
  intro h
  obtain ⟨σ, hσ⟩ := h Sg ag T wf ε G
  refine climate_no_avoiding (fun q => R.closure.Rb Sg ag T ε G q) ?_ ?_ σ hσ
  · rw [R.closure_Rb_card _ _ _ hT (by decide : G.card ≤ 1)]; exact h10
  · rw [R.closure_Rb_card _ _ _ hT (by decide : G.card ≤ 1)]; exact h11

end RF

/-- the restricted (IZP′) follows from the printed (IZP) -/
theorem lbods_IZP' : (lbods K).IZP' := by
  intro I O _ S ag T T' hT hT' h ε _ G _ q
  exact lbods_IZP S ag hT hT' h ε G trivial q

/-! ### (IGC) for variants 6 and 7 -/

theorem odrsuw_IGC : (odrsuw (ownerInfos K)).IGC := by
  intro I O _ S ag T _ ε _ G i i' hi hi' p
  exact ⟨(Rb_odrsuw_congr_own (own_iff_merge ag G hi hi') ε p).symm,
    (Rf_odrsuw_congr_own (own_iff_merge ag G hi hi') ε p).symm⟩

namespace Examples.GSMfail

/-- `j` replaced by `i`: no subgroup bears any responsibility at `o1` any more -/
theorem Rb_quwods_merge : ∀ H ⊆ Gij, (Rb_quwods (K := ℚ)) ownerInfo (fun y => if ag y = 1 then 0 else ag y) H ε T o1 = 0 := by
  decide +kernel
theorem Rb_odquws_merge : ∀ H ⊆ Gij, (Rb_odquws (K := ℚ)) ownerInfo (fun y => if ag y = 1 then 0 else ag y) H ε T o1 = 0 := by
  decide +kernel
theorem Rb_odquwns_merge : ∀ H ⊆ Gij, (Rb_odquwns (K := ℚ)) ownerInfo (fun y => if ag y = 1 then 0 else ag y) H ε T o1 = 0 := by
  decide +kernel
theorem Rb_odqsuw_merge : ∀ H ⊆ Gij, (Rb_odqsuw (K := ℚ)) ownerInfo (fun y => if ag y = 1 then 0 else ag y) H ε T o1 = 0 := by
  decide +kernel
theorem Rb_odrsuw_merge : ∀ H ⊆ Gij, (Rb_odrsuw (K := ℚ)) ownerInfo (fun y => if ag y = 1 then 0 else ag y) H ε T o1 = 0 := by
  decide +kernel

theorem mem_Gij_0 : (0 : Fin 2) ∈ Gij := by decide
theorem mem_Gij_1 : (1 : Fin 2) ∈ Gij := by decide

end Examples.GSMfail

open Examples.GSMfail in
theorem odrsuw_closure_not_IGC : ¬ (odrsuw (ownerInfos ℚ)).closure.IGC :=
  RF.closure_not_IGC _ (ag := ag) (ε := ε) (p := o1) wf mem_Gij_0 mem_Gij_1
    (by show (0 : ℚ) < Rb_odrsuw ownerInfo ag Gi ε T o1; rw [Rb_odrsuw_i]; norm_num) Rb_odrsuw_merge

/-- variant 7 fails (IGC): merging `j` into `i` in the (GSM) counterexample removes the
subgroup `{i}` that carried the responsibility -/
theorem odrsuw_g_not_IGC : ¬ (odrsuw_g (ownerInfos ℚ)).IGC := fun h => odrsuw_closure_not_IGC h

/-! ### The closure of variant 2 -/

section c2
open Examples

theorem quwods_g_GSM : (quwods (ownerInfos K)).closure.GSM := RF.closure_GSM _
theorem quwods_g_IND : (quwods (ownerInfos K)).closure.IND := RF.closure_IND _ quwods_IND
theorem quwods_g_IAT : (quwods (ownerInfos K)).closure.IAT := RF.closure_IAT _ quwods_IAT
theorem quwods_g_IOAci : (quwods (ownerInfos K)).closure.IOAci := RF.closure_IOAci _ quwods_IOAci
theorem quwods_g_Reindex : (quwods (ownerInfos K)).closure.Reindex := RF.closure_Reindex _ quwods_Reindex
theorem quwods_g_IST : (quwods (ownerInfos K)).closure.IST := RF.closure_IST _ quwods_IST
theorem quwods_g_IZP' : (quwods (ownerInfos K)).closure.IZP' := RF.closure_IZP' _ quwods_IZP'
theorem quwods_g_ICPs : (quwods (ownerInfos K)).closure.ICPs := RF.closure_ICPs _ quwods_ICPs
theorem quwods_g_INA : (quwods (ownerInfos K)).closure.INA := RF.closure_INA _ quwods_INA
theorem quwods_g_INP : (quwods (ownerInfos K)).closure.INP := RF.closure_INP _ quwods_INP
theorem quwods_g_FIU : (quwods (ownerInfos K)).closure.FIU := RF.closure_FIU _ (quwods_tame _) quwods_FIU
theorem quwods_g_BIL : (quwods (ownerInfos K)).closure.BIL := RF.closure_BIL _ (quwods_BIL _)
theorem quwods_g_CAM : (quwods (ownerInfos K)).closure.CAM :=
  RF.closure_CAM _ (quwods_tame _) (quwods_rfNotMem _) quwods_CAM
theorem quwods_g_Anon : (quwods (ownerInfos K)).closure.Anon :=
  RF.closure_Anon _ (quwods_Anon _ ownerInfos_ownOnly)
theorem quwods_g_Norm : (quwods (ownerInfos ℚ)).closure.Norm := (RF.closure_Norm_iff _ (quwods_tame _)).2 quwods_Norm
theorem quwods_g_NWT : (quwods (ownerInfos ℚ)).closure.NWT := (RF.closure_NWT_iff _ (quwods_tame _)).2 quwods_NWT
theorem quwods_g_NUT : (quwods (ownerInfos ℚ)).closure.NUT := (RF.closure_NUT_iff _ (quwods_tame _)).2 quwods_NUT
theorem quwods_g_UFR : (quwods (ownerInfos ℚ)).closure.UFR := (RF.closure_UFR_iff _ (quwods_tame _)).2 quwods_UFR
theorem quwods_g_CFR : (quwods (ownerInfos ℚ)).closure.CFR := (RF.closure_CFR_iff _ (quwods_tame _)).2 quwods_CFR
theorem quwods_g_not_NFT : ¬ (quwods (ownerInfos ℚ)).closure.NFT :=
  fun h => quwods_not_NFT ((RF.closure_NFT_iff _ (quwods_tame _)).1 h)
theorem quwods_g_not_NUD : ¬ (quwods (ownerInfos ℚ)).closure.NUD :=
  fun h => quwods_not_NUD ((RF.closure_NUD_iff _ (quwods_tame _)).1 h)
theorem quwods_g_not_MFR : ¬ (quwods (ownerInfos ℚ)).closure.MFR :=
  fun h => quwods_not_MFR ((RF.closure_MFR_iff _ (quwods_tame _)).1 h)
theorem quwods_g_not_IGC : ¬ (quwods (ownerInfos ℚ)).closure.IGC :=
  RF.closure_not_IGC _ (ag := GSMfail.ag) (ε := GSMfail.ε) (p := GSMfail.o1) GSMfail.wf
    GSMfail.mem_Gij_0 GSMfail.mem_Gij_1
    (by show (0 : ℚ) < Rb_quwods ownerInfo GSMfail.ag GSMfail.Gi GSMfail.ε GSMfail.T GSMfail.o1
        rw [GSMfail.Rb_quwods_i]; norm_num) GSMfail.Rb_quwods_merge
theorem quwods_g_not_NSR : ¬ (quwods (ownerInfos ℚ)).closure.NSR :=
  RF.closure_not_NSR _ (by show (1 : ℚ) ≤ Rb_quwods ownerInfo _ _ _ _ _; rw [GSMfail.Rb_quwods_i])

theorem quwods_g_not_NRV : ¬ (quwods (ownerInfos ℚ)).closure.NRV := by
  intro h
  obtain ⟨G, -, hpos⟩ := h ClimateAgent.Sg ClimateAgent.ag ClimateAgent.T ClimateAgent.wf
    ClimateAgent.ε (by decide) (by decide) ClimateAgent.v10 ⟨10, rfl, by decide⟩
  have : (quwods (ownerInfos ℚ)).closure.Rb _ ClimateAgent.ag ClimateAgent.T ClimateAgent.ε G
      ClimateAgent.v10 ≤ 0 :=
    RF.closure_Rb_le _ _ _ _ fun H _ => (Rb_quwods_all_zero H).le
  exact absurd (hpos.trans_le this) (lt_irrefl 0)

open AMFfail in
theorem quwods_g_not_AMF : ¬ (quwods (ownerInfos ℚ)).closure.AMF := by
  intro hax
  have := hax Sg ag wf2 wf2' h2 ε {()} .here rfl
  rw [RF.closure_Rf_singleton _ _ _ _ (quwods_tame _), RF.closure_Rf_singleton _ _ _ _ (quwods_tame _)]
    at this
  have h : Rf_quwods ownerInfo ag {()} ε T2' .here ≤ Rf_quwods ownerInfo ag {()} ε T2 (h2.back AMF.bk .here) :=
    this
  rw [Rf_quwods_T2', Rf_quwods_T2] at h
  norm_num at h

open Fig9 in
theorem quwods_g_not_IOA : ¬ (quwods (ownerInfos ℚ)).closure.IOA := by
  intro hax
  have := (hax Sg ag wfo wfo' ho ε {1} hcond .here).2 rfl
  rw [RF.closure_Rf_singleton _ _ _ _ (quwods_tame _), RF.closure_Rf_singleton _ _ _ _ (quwods_tame _)]
    at this
  have h1 : (Rf_quwods (K := ℚ)) ownerInfo ag {1} ε To' .here = (Rf_quwods (K := ℚ)) ownerInfo ag {1} ε To (ho.back IOA.bk .here) :=
    this
  rw [Rf_quwods_To', Rf_quwods_To] at h1
  norm_num at h1

open IZPfail_quwods in
theorem quwods_g_not_IZP : ¬ (quwods (ownerInfos ℚ)).closure.IZP := by
  intro hax
  have := (hax Sg ag wf wf' h ε {()} trivial q).2 rfl
  rw [RF.closure_Rf_singleton _ _ _ _ (quwods_tame _), RF.closure_Rf_singleton _ _ _ _ (quwods_tame _)]
    at this
  have h1 : (Rf_quwods (K := ℚ)) ownerInfo ag {()} ε T' q = (Rf_quwods (K := ℚ)) ownerInfo ag {()} ε T (h.back IZP.bk q) := this
  rw [Rf_quwods_T', Rf_quwods_T] at h1
  norm_num at h1

end c2

/-! ### The closure of variant 3 -/

section c3
open Examples

theorem odquws_g_GSM : (odquws (ownerInfos K)).closure.GSM := RF.closure_GSM _
theorem odquws_g_IAT : (odquws (ownerInfos K)).closure.IAT := RF.closure_IAT _ odquws_IAT
theorem odquws_g_IOAci : (odquws (ownerInfos K)).closure.IOAci := RF.closure_IOAci _ odquws_IOAci
theorem odquws_g_Reindex : (odquws (ownerInfos K)).closure.Reindex := RF.closure_Reindex _ odquws_Reindex
theorem odquws_g_IST : (odquws (ownerInfos K)).closure.IST := RF.closure_IST _ odquws_IST
theorem odquws_g_IZP' : (odquws (ownerInfos K)).closure.IZP' := RF.closure_IZP' _ odquws_IZP'
theorem odquws_g_ICPs : (odquws (ownerInfos K)).closure.ICPs := RF.closure_ICPs _ odquws_ICPs
theorem odquws_g_INA : (odquws (ownerInfos K)).closure.INA := RF.closure_INA _ odquws_INA
theorem odquws_g_INP : (odquws (ownerInfos K)).closure.INP := RF.closure_INP _ odquws_INP
theorem odquws_g_FIU : (odquws (ownerInfos K)).closure.FIU := RF.closure_FIU _ (odquws_tame _) odquws_FIU
theorem odquws_g_BIL : (odquws (ownerInfos K)).closure.BIL := RF.closure_BIL _ (odquws_BIL _)
theorem odquws_g_AMF : (odquws (ownerInfos K)).closure.AMF := RF.closure_AMF _ odquws_AMF
theorem odquws_g_NRV : (odquws (ownerInfos K)).closure.NRV := RF.closure_NRV _ odquws_NRV
theorem odquws_g_Anon : (odquws (ownerInfos K)).closure.Anon :=
  RF.closure_Anon _ (odquws_Anon _ ownerInfos_ownOnly)
theorem odquws_g_Norm : (odquws (ownerInfos ℚ)).closure.Norm := (RF.closure_Norm_iff _ (odquws_tame _)).2 odquws_Norm
theorem odquws_g_NWT : (odquws (ownerInfos ℚ)).closure.NWT := (RF.closure_NWT_iff _ (odquws_tame _)).2 odquws_NWT
theorem odquws_g_NUT : (odquws (ownerInfos ℚ)).closure.NUT := (RF.closure_NUT_iff _ (odquws_tame _)).2 odquws_NUT
theorem odquws_g_NFT : (odquws (ownerInfos ℚ)).closure.NFT := (RF.closure_NFT_iff _ (odquws_tame _)).2 odquws_NFT
theorem odquws_g_NUD : (odquws (ownerInfos ℚ)).closure.NUD := (RF.closure_NUD_iff _ (odquws_tame _)).2 odquws_NUD
theorem odquws_g_UFR : (odquws (ownerInfos ℚ)).closure.UFR := (RF.closure_UFR_iff _ (odquws_tame _)).2 odquws_UFR
theorem odquws_g_MFR : (odquws (ownerInfos ℚ)).closure.MFR := (RF.closure_MFR_iff _ (odquws_tame _)).2 odquws_MFR
theorem odquws_g_CFR : (odquws (ownerInfos ℚ)).closure.CFR := (RF.closure_CFR_iff _ (odquws_tame _)).2 odquws_CFR
theorem odquws_g_not_IGC : ¬ (odquws (ownerInfos ℚ)).closure.IGC :=
  RF.closure_not_IGC _ (ag := GSMfail.ag) (ε := GSMfail.ε) (p := GSMfail.o1) GSMfail.wf
    GSMfail.mem_Gij_0 GSMfail.mem_Gij_1
    (by show (0 : ℚ) < Rb_odquws ownerInfo GSMfail.ag GSMfail.Gi GSMfail.ε GSMfail.T GSMfail.o1
        rw [GSMfail.Rb_odquws_i]; norm_num) GSMfail.Rb_odquws_merge
theorem odquws_g_not_NSR : ¬ (odquws (ownerInfos ℚ)).closure.NSR :=
  RF.closure_not_NSR _ (by show (1 : ℚ) ≤ Rb_odquws ownerInfo _ _ _ _ _; rw [GSMfail.Rb_odquws_i])
theorem odquws_g_not_NUR : ¬ (odquws (ownerInfos ℚ)).closure.NUR :=
  RF.closure_not_NUR _ (odquws_tame _) Climate.Rb_odquws_v10 Climate.Rb_odquws_v11

open INDfail in
theorem odquws_g_not_IND : ¬ (odquws (ownerInfos ℚ)).closure.IND := by
  intro hax
  have := (hax Sg 0 (.fin 0) ag wf wf' h ε {()} rfl count1 count2 count3 count4 count5 v5).1 rfl
  rw [RF.closure_Rb_singleton _ _ _ _ (odquws_tame _), RF.closure_Rb_singleton _ _ _ _ (odquws_tame _)]
    at this
  have h1 : Rb_odquws ownerInfo ag' {()} ε T' v5 = Rb_odquws ownerInfo ag {()} ε T (h.back IND.bk v5) := this
  rw [Rb_odquws_T', Rb_odquws_T] at h1
  norm_num at h1

open MBFfail in
theorem odquws_g_not_MBF : ¬ (odquws (ownerInfos ℚ)).closure.MBF := by
  intro hax
  obtain ⟨σ, q, hq, -, hle⟩ := hax Sg ag T wf ε {1} p rfl
  rw [RF.closure_Rf_singleton _ _ _ _ (odquws_tame _), RF.closure_Rb_singleton _ _ _ _ (odquws_tame _)]
    at hle
  have hle' : Rf_odquws ownerInfo ag {1} ε T p ≤ Rb_odquws ownerInfo ag {1} ε T (p.append q) := hle
  have h2 : Rb_odquws ownerInfo ag {1} ε T (p.append q) = 0 := by
    cases q with
    | here => exact absurd hq (by decide)
    | cons s q' =>
      cases s with
      | dec a =>
        cases q' with
        | here => exact Rb_odquws_below a
        | cons s' _ => fin_cases a <;> cases s'
  rw [Rf_odquws_p, h2] at hle'
  norm_num at hle'

open PAMfail_odquws_odquwns in
theorem odquws_g_not_PAM : ¬ (odquws (ownerInfos ℚ)).closure.PAM := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' h ε {1} q hlab hloc (by decide) rfl r hr
  rw [RF.closure_Rb_singleton _ _ _ _ (odquws_tame _), RF.closure_Rb_singleton _ _ _ _ (odquws_tame _)]
    at this
  have h1 : Rb_odquws ownerInfo ag' {1} ε T' (q.append r) ≤
      Rb_odquws ownerInfo ag {1} ε T (h.back CAM.bk (q.append r)) := this
  rw [Rb_odquws_T', Rb_odquws_T] at h1
  norm_num at h1

open Fig9 in
theorem odquws_g_not_IOA : ¬ (odquws (ownerInfos ℚ)).closure.IOA := by
  intro hax
  have := (hax Sg ag wfo wfo' ho ε {1} hcond .here).2 rfl
  rw [RF.closure_Rf_singleton _ _ _ _ (odquws_tame _), RF.closure_Rf_singleton _ _ _ _ (odquws_tame _)]
    at this
  have h1 : Rf_odquws ownerInfo ag {1} ε To' .here = Rf_odquws ownerInfo ag {1} ε To (ho.back IOA.bk .here) :=
    this
  rw [Rf_odquws_To', Rf_odquws_To] at h1
  norm_num at h1

open Fig9 in
theorem odquws_g_not_IZP : ¬ (odquws (ownerInfos ℚ)).closure.IZP := by
  intro hax
  have := (hax Sg ag wfz wfz' hz ε {0} trivial qo).1 rfl
  rw [RF.closure_Rb_singleton _ _ _ _ (odquws_tame _), RF.closure_Rb_singleton _ _ _ _ (odquws_tame _)]
    at this
  have h1 : Rb_odquws ownerInfo ag {0} ε Tz' qo = Rb_odquws ownerInfo ag {0} ε Tz (hz.back IZP.bk qo) := this
  rw [Rb_odquws_Tz', Rb_odquws_Tz] at h1
  norm_num at h1

end c3

/-! ### The closure of variant 4 -/

section c4
open Examples

theorem odquwns_g_GSM : (odquwns (ownerInfos K)).closure.GSM := RF.closure_GSM _
theorem odquwns_g_IAT : (odquwns (ownerInfos K)).closure.IAT := RF.closure_IAT _ odquwns_IAT
theorem odquwns_g_IOAci : (odquwns (ownerInfos K)).closure.IOAci := RF.closure_IOAci _ odquwns_IOAci
theorem odquwns_g_Reindex : (odquwns (ownerInfos K)).closure.Reindex := RF.closure_Reindex _ odquwns_Reindex
theorem odquwns_g_IST : (odquwns (ownerInfos K)).closure.IST := RF.closure_IST _ odquwns_IST
theorem odquwns_g_IZP' : (odquwns (ownerInfos K)).closure.IZP' := RF.closure_IZP' _ odquwns_IZP'
theorem odquwns_g_ICPs : (odquwns (ownerInfos K)).closure.ICPs := RF.closure_ICPs _ odquwns_ICPs
theorem odquwns_g_INA : (odquwns (ownerInfos K)).closure.INA := RF.closure_INA _ odquwns_INA
theorem odquwns_g_INP : (odquwns (ownerInfos K)).closure.INP := RF.closure_INP _ odquwns_INP
theorem odquwns_g_FIU : (odquwns (ownerInfos K)).closure.FIU := RF.closure_FIU _ (odquwns_tame _) odquwns_FIU
theorem odquwns_g_BIL : (odquwns (ownerInfos K)).closure.BIL := RF.closure_BIL _ (odquwns_BIL _)
theorem odquwns_g_Anon : (odquwns (ownerInfos K)).closure.Anon :=
  RF.closure_Anon _ (odquwns_Anon _ ownerInfos_ownOnly)
theorem odquwns_g_Norm : (odquwns (ownerInfos ℚ)).closure.Norm := (RF.closure_Norm_iff _ (odquwns_tame _)).2 odquwns_Norm
theorem odquwns_g_NWT : (odquwns (ownerInfos ℚ)).closure.NWT := (RF.closure_NWT_iff _ (odquwns_tame _)).2 odquwns_NWT
theorem odquwns_g_NUT : (odquwns (ownerInfos ℚ)).closure.NUT := (RF.closure_NUT_iff _ (odquwns_tame _)).2 odquwns_NUT
theorem odquwns_g_NFT : (odquwns (ownerInfos ℚ)).closure.NFT := (RF.closure_NFT_iff _ (odquwns_tame _)).2 odquwns_NFT
theorem odquwns_g_NUD : (odquwns (ownerInfos ℚ)).closure.NUD := (RF.closure_NUD_iff _ (odquwns_tame _)).2 odquwns_NUD
theorem odquwns_g_UFR : (odquwns (ownerInfos ℚ)).closure.UFR := (RF.closure_UFR_iff _ (odquwns_tame _)).2 odquwns_UFR
theorem odquwns_g_MFR : (odquwns (ownerInfos ℚ)).closure.MFR := (RF.closure_MFR_iff _ (odquwns_tame _)).2 odquwns_MFR
theorem odquwns_g_CFR : (odquwns (ownerInfos ℚ)).closure.CFR := (RF.closure_CFR_iff _ (odquwns_tame _)).2 odquwns_CFR
theorem odquwns_g_not_IGC : ¬ (odquwns (ownerInfos ℚ)).closure.IGC :=
  RF.closure_not_IGC _ (ag := GSMfail.ag) (ε := GSMfail.ε) (p := GSMfail.o1) GSMfail.wf
    GSMfail.mem_Gij_0 GSMfail.mem_Gij_1
    (by show (0 : ℚ) < Rb_odquwns ownerInfo GSMfail.ag GSMfail.Gi GSMfail.ε GSMfail.T GSMfail.o1
        rw [GSMfail.Rb_odquwns_i]; norm_num) GSMfail.Rb_odquwns_merge
theorem odquwns_g_not_NSR : ¬ (odquwns (ownerInfos ℚ)).closure.NSR :=
  RF.closure_not_NSR _ (by show (1 : ℚ) ≤ Rb_odquwns ownerInfo _ _ _ _ _; rw [GSMfail.Rb_odquwns_i])

theorem odquwns_g_not_NRV : ¬ (odquwns (ownerInfos ℚ)).closure.NRV := by
  intro h
  obtain ⟨G, -, hpos⟩ := h ClimateAgent.Sg ClimateAgent.ag ClimateAgent.T ClimateAgent.wf
    ClimateAgent.ε (by decide) (by decide) ClimateAgent.v10 ⟨10, rfl, by decide⟩
  have : (odquwns (ownerInfos ℚ)).closure.Rb _ ClimateAgent.ag ClimateAgent.T ClimateAgent.ε G
      ClimateAgent.v10 ≤ 0 :=
    RF.closure_Rb_le _ _ _ _ fun H _ => (Rb_odquwns_all_zero H).le
  exact absurd (hpos.trans_le this) (lt_irrefl 0)

open AMFfail in
theorem odquwns_g_not_AMF : ¬ (odquwns (ownerInfos ℚ)).closure.AMF := by
  intro hax
  have := hax Sg ag wf2 wf2' h2 ε {()} .here rfl
  rw [RF.closure_Rf_singleton _ _ _ _ (odquwns_tame _), RF.closure_Rf_singleton _ _ _ _ (odquwns_tame _)]
    at this
  have h : Rf_odquwns ownerInfo ag {()} ε T2' .here ≤ Rf_odquwns ownerInfo ag {()} ε T2 (h2.back AMF.bk .here) :=
    this
  rw [Rf_odquwns_T2', Rf_odquwns_T2] at h
  norm_num at h

open CAMfail in
theorem odquwns_g_not_CAM : ¬ (odquwns (ownerInfos ℚ)).closure.CAM := by
  intro hax
  have := hax Sg (.fin 1) ag 0 wf wf' h ε {()} .here rfl rfl (Finset.mem_singleton_self _) rfl
  rw [RF.closure_Rf_singleton _ _ _ _ (odquwns_tame _), RF.closure_Rf_singleton _ _ _ _ (odquwns_tame _)]
    at this
  have h1 : (Rf_odquwns (K := ℚ)) ownerInfo (fun z : Option (Fin 1) => z.elim (ag 0) ag) {()} ε T' .here ≤
      (Rf_odquwns (K := ℚ)) ownerInfo ag {()} ε T (h.back CAM.bk .here) := this
  rw [show (fun z : Option (Fin 1) => z.elim (ag 0) ag) = ag' from rfl, Rf_odquwns_T', Rf_odquwns_T] at h1
  norm_num at h1

open INDfail in
theorem odquwns_g_not_IND : ¬ (odquwns (ownerInfos ℚ)).closure.IND := by
  intro hax
  have := (hax Sg 0 (.fin 0) ag wf wf' h ε {()} rfl count1 count2 count3 count4 count5 v5).1 rfl
  rw [RF.closure_Rb_singleton _ _ _ _ (odquwns_tame _), RF.closure_Rb_singleton _ _ _ _ (odquwns_tame _)]
    at this
  have h1 : Rb_odquwns ownerInfo ag' {()} ε T' v5 = Rb_odquwns ownerInfo ag {()} ε T (h.back IND.bk v5) := this
  rw [Rb_odquwns_T', Rb_odquwns_T] at h1
  norm_num at h1

open PAMfail_odquws_odquwns in
theorem odquwns_g_not_PAM : ¬ (odquwns (ownerInfos ℚ)).closure.PAM := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' h ε {1} q hlab hloc (by decide) rfl r hr
  rw [RF.closure_Rb_singleton _ _ _ _ (odquwns_tame _), RF.closure_Rb_singleton _ _ _ _ (odquwns_tame _)]
    at this
  have h1 : Rb_odquwns ownerInfo ag' {1} ε T' (q.append r) ≤
      Rb_odquwns ownerInfo ag {1} ε T (h.back CAM.bk (q.append r)) := this
  rw [Rb_odquwns_T', Rb_odquwns_T] at h1
  norm_num at h1

open Fig9 in
theorem odquwns_g_not_IOA : ¬ (odquwns (ownerInfos ℚ)).closure.IOA := by
  intro hax
  have := (hax Sg ag wfo wfo' ho ε {1} hcond .here).2 rfl
  rw [RF.closure_Rf_singleton _ _ _ _ (odquwns_tame _), RF.closure_Rf_singleton _ _ _ _ (odquwns_tame _)]
    at this
  have h1 : (Rf_odquwns (K := ℚ)) ownerInfo ag {1} ε To' .here = (Rf_odquwns (K := ℚ)) ownerInfo ag {1} ε To (ho.back IOA.bk .here) :=
    this
  rw [Rf_odquwns_To', Rf_odquwns_To] at h1
  norm_num at h1

open Fig9 in
theorem odquwns_g_not_IZP : ¬ (odquwns (ownerInfos ℚ)).closure.IZP := by
  intro hax
  have := (hax Sg ag wfz wfz' hz ε {0} trivial qd).2 rfl
  rw [RF.closure_Rf_singleton _ _ _ _ (odquwns_tame _), RF.closure_Rf_singleton _ _ _ _ (odquwns_tame _)]
    at this
  have h1 : (Rf_odquwns (K := ℚ)) ownerInfo ag {0} ε Tz' qd = (Rf_odquwns (K := ℚ)) ownerInfo ag {0} ε Tz (hz.back IZP.bk qd) := this
  rw [Rf_odquwns_Tz', Rf_odquwns_Tz] at h1
  norm_num at h1

end c4

/-! ### The closure of variant 5 -/

section c5
open Examples

theorem odqsuw_g_GSM : (odqsuw (ownerInfos K)).closure.GSM := RF.closure_GSM _
theorem odqsuw_g_IND : (odqsuw (ownerInfos K)).closure.IND := RF.closure_IND _ odqsuw_IND
theorem odqsuw_g_IOAci : (odqsuw (ownerInfos K)).closure.IOAci := RF.closure_IOAci _ odqsuw_IOAci
theorem odqsuw_g_FIU : (odqsuw (ownerInfos K)).closure.FIU := RF.closure_FIU _ (odqsuw_tame _) odqsuw_FIU
theorem odqsuw_g_BIL : (odqsuw (ownerInfos K)).closure.BIL := RF.closure_BIL _ (odqsuw_BIL _)
theorem odqsuw_g_CAM : (odqsuw (ownerInfos K)).closure.CAM :=
  RF.closure_CAM _ (odqsuw_tame _) (odqsuw_rfNotMem _) odqsuw_CAM
theorem odqsuw_g_AMF : (odqsuw (ownerInfos K)).closure.AMF := RF.closure_AMF _ odqsuw_AMF
theorem odqsuw_g_NRV : (odqsuw (ownerInfos K)).closure.NRV := RF.closure_NRV _ odqsuw_NRV
theorem odqsuw_g_Norm : (odqsuw (ownerInfos ℚ)).closure.Norm := (RF.closure_Norm_iff _ (odqsuw_tame _)).2 odqsuw_Norm
theorem odqsuw_g_NWT : (odqsuw (ownerInfos ℚ)).closure.NWT := (RF.closure_NWT_iff _ (odqsuw_tame _)).2 odqsuw_NWT
theorem odqsuw_g_NUT : (odqsuw (ownerInfos ℚ)).closure.NUT := (RF.closure_NUT_iff _ (odqsuw_tame _)).2 odqsuw_NUT
theorem odqsuw_g_NFT : (odqsuw (ownerInfos ℚ)).closure.NFT := (RF.closure_NFT_iff _ (odqsuw_tame _)).2 odqsuw_NFT
theorem odqsuw_g_NUD : (odqsuw (ownerInfos ℚ)).closure.NUD := (RF.closure_NUD_iff _ (odqsuw_tame _)).2 odqsuw_NUD
theorem odqsuw_g_UFR : (odqsuw (ownerInfos ℚ)).closure.UFR := (RF.closure_UFR_iff _ (odqsuw_tame _)).2 odqsuw_UFR
theorem odqsuw_g_MFR : (odqsuw (ownerInfos ℚ)).closure.MFR := (RF.closure_MFR_iff _ (odqsuw_tame _)).2 odqsuw_MFR
theorem odqsuw_g_CFR : (odqsuw (ownerInfos ℚ)).closure.CFR := (RF.closure_CFR_iff _ (odqsuw_tame _)).2 odqsuw_CFR
theorem odqsuw_g_not_IGC : ¬ (odqsuw (ownerInfos ℚ)).closure.IGC :=
  RF.closure_not_IGC _ (ag := GSMfail.ag) (ε := GSMfail.ε) (p := GSMfail.o1) GSMfail.wf
    GSMfail.mem_Gij_0 GSMfail.mem_Gij_1
    (by show (0 : ℚ) < Rb_odqsuw ownerInfo GSMfail.ag GSMfail.Gi GSMfail.ε GSMfail.T GSMfail.o1
        rw [GSMfail.Rb_odqsuw_i]; norm_num) GSMfail.Rb_odqsuw_merge
theorem odqsuw_g_not_NSR : ¬ (odqsuw (ownerInfos ℚ)).closure.NSR :=
  RF.closure_not_NSR _ (by show (1 : ℚ) ≤ Rb_odqsuw ownerInfo _ _ _ _ _; rw [GSMfail.Rb_odqsuw_i])
theorem odqsuw_g_not_NUR : ¬ (odqsuw (ownerInfos ℚ)).closure.NUR :=
  RF.closure_not_NUR _ (odqsuw_tame _) Climate.Rb_odqsuw_v10 Climate.Rb_odqsuw_v11

end c5

end Responsibility
