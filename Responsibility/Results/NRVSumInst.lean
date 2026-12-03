import Responsibility.Results.NRVSum
import Responsibility.Results.ClaimsDCap
import Responsibility.Results.B6nrv
import Responsibility.Results.Interior
import Responsibility.Results.ClosureInstances
import Responsibility.Results.INDclosure
import Responsibility.Results.Variant_odrspuw_CI

set_option linter.unusedSectionVars false

/-!
# (NRV1), (NRVΣ∃), (NRVΣ∀): the variants (rational setting)

Statements: `Axioms/NRVSum.lean`; generic part (implications, the pivot, variants 0, 1, 3,
5, 6, 6^c for every ordered field): `Results/NRVSum.lean`.

**All three forms hold** (via (NRVpiv) and nonnegativity) for odrsuw.t (7a), eodpsuw (6e),
eodpsuw.t (7e), eodksuw (6w), eodksuw.t (7w), the five caps (7acap, 7ecap, 7wcap, 6ecap, 6wcap),
8 = 6^n, the closures 3^c, 5^c, the interiors 6^o, 6^l, odrspuw (6h), odrspuw.t (7h) and
odrspuw.tm (7hi).  On trees without uncertainty nodes eodpsuw and eodksuw are odrsuw; the others
lie above odrsuw, odrspuw or one of them, or are interiors (minima over supergroups, which all
contain the pivot's owner) or caps (`min(x, 1) = 1` for `x ≥ 1`).  For odrspuw the history
profile of the evaluated path makes the pivot count (`one_le_Rb_odrspuw_of_doom`).

**All three fail** for quwods (2), odquwns (4), their closures 2^c, 4^c and odrsuw.ck (7mn),
since these fail (NRV) (total voids in `Examples.ClimateAgent`).

**odrsuw.xky (7zq)** has (NRV1) and (NRVΣ∃) and fails (NRVΣ∀): in `Examples.ClimateAgent`
(`j` chooses the state, `i` then acts without knowing it) both singletons get `0` at the harmful
outcome `v10`, the pair `1` (`odrsuw_xky_not_NRVSumAll`).

**(GSM) does not upgrade (NRVΣ∃) to (NRV1)** (`not_GSM_NRVSumEx_imp_NRV1`): the function
`RFunif`, `1/|A|` for every nonempty group, has (GSM) and (NRVΣ∃) and gives the pair `1/2` in
a two-agent tree.  (Under (GSM), (NRVΣ∃) gives `|A| · R_b(q, A) ≥ 1`,
`RF.one_le_card_mul_of_GSM_NRVSumEx`; under (GPA) it gives (NRV1).)
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open RF

/-! ### Transfers along pointwise maps and to interiors -/

namespace RF

theorem map_NRVpiv (R : RF K) (f : K → K) (hf : ∀ x, 1 ≤ x → 1 ≤ f x) (h : R.NRVpiv) :
    (R.map f).NRVpiv := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  obtain ⟨i, hi, hG⟩ := h S ag T hT ε hnu hε q hq
  exact ⟨i, hi, fun G hiG => hf _ (hG G hiG)⟩

theorem map_RbNonnegNU (R : RF K) (f : K → K) (hf : ∀ x, 0 ≤ x → 0 ≤ f x) (h : R.RbNonnegNU) :
    (R.map f).RbNonnegNU := fun S ag T hT ε _ hnu G q => hf _ (h S ag T hT ε hnu G q)

theorem cap_NRVpiv (R : RF K) (h : R.NRVpiv) : R.cap.NRVpiv :=
  R.map_NRVpiv _ (fun x hx => le_of_eq (min_eq_right hx).symm) h

theorem cap_RbNonnegNU (R : RF K) (h : R.RbNonnegNU) : R.cap.RbNonnegNU :=
  R.map_RbNonnegNU _ (fun x hx => le_min hx zero_le_one) h

theorem cap_NRVSumAll (R : RF K) (hp : R.NRVpiv) (h0 : R.RbNonnegNU) : R.cap.NRVSumAll :=
  R.cap.NRVSumAll_of_NRVpiv (R.cap_NRVpiv hp) (R.cap_RbNonnegNU h0)

/-- the interior: every supergroup of a group containing the pivotal agent contains it -/
theorem interior_NRVpiv (R : RF K) (h : R.NRVpiv) : R.interior.NRVpiv := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  obtain ⟨i, hi, hG⟩ := h S ag T hT ε hnu hε q hq
  exact ⟨i, hi, fun G hiG => Finset.le_inf' ⟨∅, Finset.empty_mem_powerset _⟩ _ fun H _ =>
    hG _ (Finset.mem_union_left _ hiG)⟩

end RF

/-! ### The pointwise order on trees without uncertainty nodes -/

theorem odrsuw_RbLeNU_eodpsuw : (odrsuw (ownerInfos K)).RbLeNU (eodpsuw (ownerInfos K)) :=
  fun S ag T hT ε _ hnu G q => (eodpsuw_eq_odrsuw_of_noChance S ag T hT
    (GTree.hasChance_of_noUncertainty hnu) ε G q).1.ge

theorem eodpsuw_RbLeNU_eodksuw : (eodpsuw (ownerInfos K)).RbLeNU (eodksuw (ownerInfos K)) :=
  fun S ag T hT ε _ hnu G q => (eodksuw_eq_eodpsuw_of_noChance S ag T hT
    (GTree.hasChance_of_noUncertainty hnu) ε G q).1.ge

theorem eodpsuw_RbLeNU_eodpsuw_t : (eodpsuw (ownerInfos K)).RbLeNU (eodpsuw_t K) :=
  fun S ag T _ ε _ _ G q => (eodpsuw_le_eodpsuw_t S ag T ε G q).1

theorem eodksuw_RbLeNU_eodksuw_t : (eodksuw (ownerInfos K)).RbLeNU (eodksuw_t K) :=
  fun S ag T _ ε _ _ G q => (eodksuw_le_eodksuw_t S ag T ε G q).1

theorem odrsuw_g_RbLeNU_odrsuw_t : (odrsuw_g (ownerInfos K)).RbLeNU (odrsuw_t K) :=
  fun S ag T _ ε _ _ G q => (odrsuw_g_le_odrsuw_t S ag T ε G q).1

theorem odrsuw_t_RbLeNU_odrsuw_i : (odrsuw_t K).RbLeNU (odrsuw_i K) :=
  fun S ag T _ ε _ _ G q => (odrsuw_t_le_odrsuw_i S ag T ε G q).1

theorem odrspuw_RbLeNU_odrspuw_t : (odrspuw (ownerInfos K)).RbLeNU (odrspuw_t K) :=
  fun S ag T _ ε _ _ G q => (odrspuw_le_odrspuw_t S ag T ε G q).1

theorem odrspuw_t_RbLeNU_odrspuw_tm : (odrspuw_t K).RbLeNU (odrspuw_tm K) :=
  fun S ag T _ ε _ _ G q => (odrspuw_t_le_odrspuw_tm S ag T ε G q).1

/-! ### odrspuw: the history profile of the evaluated path -/

section sixh
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} (ag : OwnerMap S I) (G : Group I)
  (ε : Event O) [DecidablePred ε]

/-- odrspuw charges at least `1` below an action that dooms a still avoidable harm: the
group's history is that of the evaluated path, the scenario walks to a harmless outcome
below the pivot -/
theorem one_le_Rb_odrspuw_of_doom {T : GTree S O K} (hT : T.WF) (hnu : T.noUncertainty = true)
    (p : Path T) (hp : p.subtree.certain ε = false) (s : Step p.subtree) {y : S.Y} {a : S.Act y}
    (hs : s.actAt = some ⟨y, a⟩) (hy : ag y ∈ G) (hc : s.target.certain ε = true)
    (w : Path s.target) : 1 ≤ Rb_odrspuw ownerInfo ag G ε T (p.append (.cons s w)) := by
  obtain ⟨h₀, o, ho, hno⟩ := exists_outcome_not_of_certain_eq_false ε p.subtree hp
  set τ : Profile S := (p.append h₀).toProfile S.defaultProfile with hτ
  set q : Path T := p.append (.cons s w) with hq
  set π : Profile S := q.histProfile S.defaultProfile with hπdef
  let r : Res T := Res.default T
  have hx : (⟨p, s⟩ : Σ u : Path T, Step u.subtree) ∈ q.prefixes :=
    Path.mem_prefixes_append_cons p s w
  have hπ : π y = a := Path.histProfile_at _ hT q _ hx hs
  have hf : p.follows ag G π = true :=
    Path.follows_of_mem_prefixes ag G π q (Path.follows_histProfile ag G _ hT q) _ hx
  have hmem : p ∈ ((ownerInfo : InfoModel I S O K).cls T ag G p).filter
      fun q => Path.reachable ag G τ r q && q.follows ag G π := by
    refine List.mem_filter.2 ⟨ownerInfo.self_mem T ag G p, ?_⟩
    rw [reachable_toProfile_append' ag G _ hT hnu p h₀ r, hf]
    rfl
  have h3 : 1 ≤ riskZ_odrspuw ownerInfo ag G ε T τ r π p s := by
    rw [riskZ_odrspuw_eq_dec τ r π p s hs]
    unfold riskZ_odrspuw_Dec
    rw [if_pos hπ.symm]
    exact (one_le_doom ag G ε hT hnu p s hs hy hc h₀ o ho hno r).trans (le_lmax _ hmem)
  have hG : p.subtree.isGdec ag G = true := isGdec_of_label' ag G (Step.label_of_actAt s hs) hy
  unfold Rb_odrspuw
  refine le_trans ?_ (le_pmax _ τ)
  refine le_trans ?_ (le_rmax _ r)
  refine le_trans ?_ (le_pmax _ π)
  exact h3.trans (le_pathSum_of_mem ag G _
    (fun q s _ => riskZ_odrspuw_nonneg ownerInfo ag G ε τ r π q s) _ hx hG)

end sixh

/-! ### The instances: all three forms -/

theorem odrspuw_NRVpiv : (odrspuw (ownerInfos K)).NRVpiv :=
  RF.NRVpiv_of_doom _ fun S ag G T hT ε _ hnu p hp s _ _ hs hy hc w =>
    one_le_Rb_odrspuw_of_doom ag G ε hT hnu p hp s hs hy hc w

theorem odrspuw_RbNonnegNU : (odrspuw (ownerInfos K)).RbNonnegNU := RbNonnegNU.of_tame odrspuw_tame

theorem eodpsuw_NRVpiv : (eodpsuw (ownerInfos K)).NRVpiv := RF.NRVpiv.of_le (odrsuw_NRVpiv (ownerInfos K)) odrsuw_RbLeNU_eodpsuw
theorem eodpsuw_RbNonnegNU : (eodpsuw (ownerInfos K)).RbNonnegNU :=
  RF.RbNonnegNU.of_le (odrsuw_RbNonnegNU (ownerInfos K)) odrsuw_RbLeNU_eodpsuw
theorem eodpsuw_t_NRVpiv : (eodpsuw_t K).NRVpiv := eodpsuw_NRVpiv.of_le eodpsuw_RbLeNU_eodpsuw_t
theorem eodpsuw_t_RbNonnegNU : (eodpsuw_t K).RbNonnegNU := eodpsuw_RbNonnegNU.of_le eodpsuw_RbLeNU_eodpsuw_t
theorem eodksuw_NRVpiv : (eodksuw (ownerInfos K)).NRVpiv := eodpsuw_NRVpiv.of_le eodpsuw_RbLeNU_eodksuw
theorem eodksuw_RbNonnegNU : (eodksuw (ownerInfos K)).RbNonnegNU := eodpsuw_RbNonnegNU.of_le eodpsuw_RbLeNU_eodksuw
theorem eodksuw_t_NRVpiv : (eodksuw_t K).NRVpiv := eodksuw_NRVpiv.of_le eodksuw_RbLeNU_eodksuw_t
theorem eodksuw_t_RbNonnegNU : (eodksuw_t K).RbNonnegNU := eodksuw_RbNonnegNU.of_le eodksuw_RbLeNU_eodksuw_t
theorem odrsuw_t_NRVpiv : (odrsuw_t K).NRVpiv := RF.NRVpiv.of_le (odrsuw_g_NRVpiv (ownerInfos K)) odrsuw_g_RbLeNU_odrsuw_t
theorem odrsuw_t_RbNonnegNU : (odrsuw_t K).RbNonnegNU :=
  RF.RbNonnegNU.of_le (odrsuw_g_RbNonnegNU (ownerInfos K)) odrsuw_g_RbLeNU_odrsuw_t
theorem odrsuw_i_NRVpiv : (odrsuw_i K).NRVpiv := odrsuw_t_NRVpiv.of_le odrsuw_t_RbLeNU_odrsuw_i
theorem odrsuw_i_RbNonnegNU : (odrsuw_i K).RbNonnegNU := odrsuw_t_RbNonnegNU.of_le odrsuw_t_RbLeNU_odrsuw_i
theorem odrspuw_t_NRVpiv : (odrspuw_t K).NRVpiv := odrspuw_NRVpiv.of_le odrspuw_RbLeNU_odrspuw_t
theorem odrspuw_t_RbNonnegNU : (odrspuw_t K).RbNonnegNU := odrspuw_RbNonnegNU.of_le odrspuw_RbLeNU_odrspuw_t
theorem odrspuw_tm_NRVpiv : (odrspuw_tm K).NRVpiv := odrspuw_t_NRVpiv.of_le odrspuw_t_RbLeNU_odrspuw_tm
theorem odrspuw_tm_RbNonnegNU : (odrspuw_tm K).RbNonnegNU := odrspuw_t_RbNonnegNU.of_le odrspuw_t_RbLeNU_odrspuw_tm

theorem odrsuw_o_NRVpiv : (odrsuw_o (K := K)).NRVpiv := (odrsuw (ownerInfos K)).interior_NRVpiv (odrsuw_NRVpiv _)
theorem odrsuw_o_RbNonnegNU : (odrsuw_o (K := K)).RbNonnegNU := RbNonnegNU.of_tame odrsuw_o_tame

/-- the label interior: every fictitious group of the minimum owns the pivot's label -/
theorem odrsuw_l_NRVpiv : (odrsuw_l (K := K)).NRVpiv := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  obtain ⟨p, s, w, y, a, rfl, hp, hc, hs⟩ := exists_pivot ε hnu hε q hq
  refine ⟨ag y, mem_sigAgents ag y, fun G hG =>
    Finset.le_inf' ⟨∅, Finset.empty_mem_powerset _⟩ _ fun N _ => ?_⟩
  exact one_le_Rb_odrsuw_of_doom' ownerInfo (agFict ag (labelsOf ag G ∪ N)) {none} ε hT hnu p hp s hs
    ((agFict_mem_iff ag _ y).2 (Finset.mem_union_left _ (mem_labelsOf.2 hG))) hc w

theorem odrsuw_l_RbNonnegNU : (odrsuw_l (K := K)).RbNonnegNU := RbNonnegNU.of_tame odrsuw_l_tame

theorem eodpsuw_NRVSumAll : (eodpsuw (ownerInfos K)).NRVSumAll := NRVSumAll_of_NRVpiv _ eodpsuw_NRVpiv eodpsuw_RbNonnegNU
theorem eodpsuw_t_NRVSumAll : (eodpsuw_t K).NRVSumAll := NRVSumAll_of_NRVpiv _ eodpsuw_t_NRVpiv eodpsuw_t_RbNonnegNU
theorem eodksuw_NRVSumAll : (eodksuw (ownerInfos K)).NRVSumAll := NRVSumAll_of_NRVpiv _ eodksuw_NRVpiv eodksuw_RbNonnegNU
theorem eodksuw_t_NRVSumAll : (eodksuw_t K).NRVSumAll := NRVSumAll_of_NRVpiv _ eodksuw_t_NRVpiv eodksuw_t_RbNonnegNU
theorem odrsuw_t_NRVSumAll : (odrsuw_t K).NRVSumAll := NRVSumAll_of_NRVpiv _ odrsuw_t_NRVpiv odrsuw_t_RbNonnegNU
theorem odrsuw_i_NRVSumAll : (odrsuw_i K).NRVSumAll := NRVSumAll_of_NRVpiv _ odrsuw_i_NRVpiv odrsuw_i_RbNonnegNU
theorem odrspuw_NRVSumAll : (odrspuw (ownerInfos K)).NRVSumAll := NRVSumAll_of_NRVpiv _ odrspuw_NRVpiv odrspuw_RbNonnegNU
theorem odrspuw_t_NRVSumAll : (odrspuw_t K).NRVSumAll := NRVSumAll_of_NRVpiv _ odrspuw_t_NRVpiv odrspuw_t_RbNonnegNU
theorem odrspuw_tm_NRVSumAll : (odrspuw_tm K).NRVSumAll := NRVSumAll_of_NRVpiv _ odrspuw_tm_NRVpiv odrspuw_tm_RbNonnegNU
theorem odrsuw_o_NRVSumAll : (odrsuw_o (K := K)).NRVSumAll := NRVSumAll_of_NRVpiv _ odrsuw_o_NRVpiv odrsuw_o_RbNonnegNU
theorem odrsuw_l_NRVSumAll : (odrsuw_l (K := K)).NRVSumAll :=
  NRVSumAll_of_NRVpiv _ odrsuw_l_NRVpiv odrsuw_l_RbNonnegNU

theorem odrsuw_tv_NRVSumAll : (odrsuw_tv K).NRVSumAll := (odrsuw_t K).cap_NRVSumAll odrsuw_t_NRVpiv odrsuw_t_RbNonnegNU
theorem eodpsuw_tv_NRVSumAll : (eodpsuw_tv K).NRVSumAll := (eodpsuw_t K).cap_NRVSumAll eodpsuw_t_NRVpiv eodpsuw_t_RbNonnegNU
theorem eodksuw_tv_NRVSumAll : (eodksuw_tv K).NRVSumAll := (eodksuw_t K).cap_NRVSumAll eodksuw_t_NRVpiv eodksuw_t_RbNonnegNU
theorem eodpsuw_v_NRVSumAll : (eodpsuw_v K).NRVSumAll :=
  (eodpsuw (ownerInfos K)).cap_NRVSumAll eodpsuw_NRVpiv eodpsuw_RbNonnegNU
theorem eodksuw_v_NRVSumAll : (eodksuw_v K).NRVSumAll :=
  (eodksuw (ownerInfos K)).cap_NRVSumAll eodksuw_NRVpiv eodksuw_RbNonnegNU

theorem odquws_g_NRVSumAll : (odquws (ownerInfos K)).closure.NRVSumAll :=
  (odquws (ownerInfos K)).closure_NRVSumAll (odquws_NRVpiv _) (odquws_RbNonnegNU _)
theorem odqsuw_g_NRVSumAll : (odqsuw (ownerInfos K)).closure.NRVSumAll :=
  (odqsuw (ownerInfos K)).closure_NRVSumAll (odqsuw_NRVpiv _) (odqsuw_RbNonnegNU _)

/-! ### Failures inherited from (NRV) -/

theorem not_NRVSumEx_of_not_NRV (R : RF K) (h : ¬ R.NRV) : ¬ R.NRVSumEx :=
  fun h' => h (R.NRV_of_NRVSumEx h')
theorem not_NRV1_of_not_NRV (R : RF K) (h : ¬ R.NRV) : ¬ R.NRV1 := fun h' => h (R.NRV_of_NRV1 h')
theorem not_NRVSumAll_of_not_NRV (R : RF K) (h : ¬ R.NRV) : ¬ R.NRVSumAll :=
  fun h' => h (R.NRV_of_NRVSumAll h')

-- `quwods_not_NRVSumEx`: stated over every ordered field in `Results/ClaimsK.lean`

-- `quwods_not_NRV1`: stated over every ordered field in `Results/ClaimsK.lean`

theorem quwods_not_NRVSumAll : ¬ (quwods (ownerInfos ℚ)).NRVSumAll := not_NRVSumAll_of_not_NRV _ quwods_not_NRV
theorem odquwns_not_NRVSumEx : ¬ (odquwns (ownerInfos ℚ)).NRVSumEx := not_NRVSumEx_of_not_NRV _ odquwns_not_NRV
theorem odquwns_not_NRV1 : ¬ (odquwns (ownerInfos ℚ)).NRV1 := not_NRV1_of_not_NRV _ odquwns_not_NRV
theorem odquwns_not_NRVSumAll : ¬ (odquwns (ownerInfos ℚ)).NRVSumAll := not_NRVSumAll_of_not_NRV _ odquwns_not_NRV
theorem quwods_g_not_NRVSumEx : ¬ (quwods (ownerInfos ℚ)).closure.NRVSumEx :=
  not_NRVSumEx_of_not_NRV _ quwods_g_not_NRV
theorem quwods_g_not_NRV1 : ¬ (quwods (ownerInfos ℚ)).closure.NRV1 := not_NRV1_of_not_NRV _ quwods_g_not_NRV
theorem quwods_g_not_NRVSumAll : ¬ (quwods (ownerInfos ℚ)).closure.NRVSumAll :=
  not_NRVSumAll_of_not_NRV _ quwods_g_not_NRV
theorem odquwns_g_not_NRVSumEx : ¬ (odquwns (ownerInfos ℚ)).closure.NRVSumEx :=
  not_NRVSumEx_of_not_NRV _ odquwns_g_not_NRV
theorem odquwns_g_not_NRV1 : ¬ (odquwns (ownerInfos ℚ)).closure.NRV1 := not_NRV1_of_not_NRV _ odquwns_g_not_NRV
theorem odquwns_g_not_NRVSumAll : ¬ (odquwns (ownerInfos ℚ)).closure.NRVSumAll :=
  not_NRVSumAll_of_not_NRV _ odquwns_g_not_NRV
theorem odrsuw_ck_not_NRVSumEx : ¬ (odrsuw_ck (K := ℚ)).NRVSumEx := not_NRVSumEx_of_not_NRV _ odrsuw_ck_not_NRV
theorem odrsuw_ck_not_NRV1 : ¬ (odrsuw_ck (K := ℚ)).NRV1 := not_NRV1_of_not_NRV _ odrsuw_ck_not_NRV
theorem odrsuw_ck_not_NRVSumAll : ¬ (odrsuw_ck (K := ℚ)).NRVSumAll := not_NRVSumAll_of_not_NRV _ odrsuw_ck_not_NRV

/-! ### odrsuw.xky: (NRV1) holds, (NRVΣ∀) fails -/

/-- the augmentation charges the grand coalition `1` (it has a clean safe profile) -/
theorem odrsuw_xky_NRV1 : (odrsuw_xky K).NRV1 := by
  intro I O _ S ag T hT ε _ hnu hc q hq
  show 1 ≤ (odrsuw_xky K).Rb S ag T ε (allAgents ag S) q
  rw [odrsuw_xky_Rb, if_pos (odrsuw_xkw_clean_all S ag T hT ε hnu hc),
    if_pos ⟨hq, Path.posProb_of_noUncertainty hnu q⟩]
  exact le_max_right _ _

theorem odrsuw_xky_NRVSumEx : (odrsuw_xky K).NRVSumEx := (odrsuw_xky K).NRVSumEx_of_NRV1 odrsuw_xky_NRV1

namespace Examples.ClimateAgent

theorem zq_v10_i : (odrsuw_xky ℚ).Rb Sg ag T ε {1} v10 = 0 := by decide +kernel
theorem zq_v10_j : (odrsuw_xky ℚ).Rb Sg ag T ε {0} v10 = 0 := by decide +kernel

theorem sigAgents_eq : sigAgents Sg ag = {0, 1} := by decide

/-- the singletons sum to `0` -/
theorem zq_bot_sum :
    ∑ G ∈ (⊥ : Finpartition (sigAgents Sg ag)).parts, (odrsuw_xky ℚ).Rb Sg ag T ε G v10 = 0 := by
  rw [Finpartition.parts_bot, Finset.sum_map]
  show ∑ x ∈ sigAgents Sg ag, (odrsuw_xky ℚ).Rb Sg ag T ε {x} v10 = 0
  rw [sigAgents_eq, Finset.sum_pair (by decide), zq_v10_j, zq_v10_i, add_zero]

end Examples.ClimateAgent

open Examples.ClimateAgent in
/-- **odrsuw.xky fails (NRVΣ∀)**: in `ClimateAgent` both singletons get `0` at `v10` -/
theorem odrsuw_xky_not_NRVSumAll : ¬ (odrsuw_xky ℚ).NRVSumAll := by
  intro h
  have := h Sg ag T wf ε (by decide) (by decide) v10 ⟨10, rfl, by decide⟩ ⊥
  rw [zq_bot_sum] at this
  norm_num at this

/-! ### (GSM) does not upgrade (NRVΣ∃) to (NRV1) -/

/-- `1/|A|` for every nonempty group (`A` the agents of the signature), `0` for the empty
group; forward responsibility `0` -/
def RFunif : RF K where
  Rb S ag _ _ _ G _ := if G.Nonempty then 1 / ((sigAgents S ag).card : K) else 0
  Rf _ _ _ _ _ _ _ := 0

theorem RFunif_GSM : (RFunif (K := K)).GSM := by
  intro I O _ S ag T _ ε _ G G' hGG' p
  refine ⟨?_, le_rfl⟩
  show (if G.Nonempty then 1 / ((sigAgents S ag).card : K) else 0) ≤
    if G'.Nonempty then 1 / ((sigAgents S ag).card : K) else 0
  by_cases hG : G.Nonempty
  · rw [if_pos hG, if_pos (hG.mono hGG')]
  · rw [if_neg hG]
    split_ifs <;> positivity

theorem RFunif_NRVSumEx : (RFunif (K := K)).NRVSumEx := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  refine ⟨⊥, ?_⟩
  rw [Finpartition.parts_bot, Finset.sum_map]
  have hne := allAgents_nonempty ag ε hnu hε q hq
  show 1 ≤ ∑ x ∈ sigAgents S ag, (if ({x} : Finset I).Nonempty then
    1 / ((sigAgents S ag).card : K) else 0)
  simp only [Finset.singleton_nonempty, if_true, Finset.sum_const, nsmul_eq_mul]
  have hc : (0 : K) < (sigAgents S ag).card := by
    exact_mod_cast Finset.card_pos.2 hne
  rw [mul_one_div, div_self hc.ne']

open Examples.ClimateAgent in
theorem RFunif_not_NRV1 : ¬ (RFunif (K := K)).NRV1 := by
  intro h
  have := h Sg ag T (rfl : (T (K := K)).WF) ε rfl rfl v10 ⟨10, rfl, by decide⟩
  have e : (RFunif (K := K)).Rb Sg ag T ε (sigAgents Sg ag) v10 = 1 / 2 := by
    show (if (sigAgents Sg ag).Nonempty then 1 / ((sigAgents Sg ag).card : K) else 0) = 1 / 2
    rw [sigAgents_eq, if_pos (by decide)]
    norm_num
  rw [e] at this
  norm_num at this

/-- **(GSM) and (NRVΣ∃) do not give (NRV1)** -/
theorem not_GSM_NRVSumEx_imp_NRV1 :
    ¬ ∀ R : RF K, R.GSM → R.NRVSumEx → R.NRV1 :=
  fun h => RFunif_not_NRV1 (h RFunif RFunif_GSM RFunif_NRVSumEx)

end Responsibility
