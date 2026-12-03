import Responsibility.Results.WeightedFail
import Responsibility.Results.NoPContAMF
import Responsibility.Results.PastWeightedInv

/-!
# Failures of PLW.t (`eodksuw_t`) and PLW (`eodksuw`): (AMFn) and the closure failures

* **(AMFn)**: PLW's (AMF) witness (`eodksuw_not_AMF`, `Examples.PastW`, forward responsibility
  `1/4 → 1`) has a single label, so neither tree has a pair of nested labels
  (`nest_amfT`, `nest_amfT'`): the removal un-nests nothing and the instance is one of
  (AMFn).  Hence `eodksuw_not_AMFn`, `eodksuw_t_not_AMFn`.  (eodpsuw and eodpsuw.t have (AMFn):
  `RF.AMFn_of_AMF`, `RF.atomClosure_AMFn` with `eodpsuw_AMF`.)
* The closure failures of eodpsuw.t in `Results/WeightedFail.lean`, for PLW.t:
  (IGC) from the chain, (GSM) and (NSR) version (b) (`no_chain_GSM_IGC_NSRdom`), hence
  (OwnOnly); (NSR) by `no_GSM_NSR`; (NUR) because PLW.t lies above the nonnegative PLW, which
  fails it; (NSR) version (c), (GSA), (GA), (FCS) on the chance-free witnesses of eodpsuw.t,
  where PLW.t is eodpsuw.t (`eodksuw_t_eq_eodpsuw_t_of_noChance`).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### (AMFn) -/

namespace Examples.PastW

theorem nest_amfT : (amfT (1/4 : ℚ)).nestPairs = [] := by decide +kernel
theorem nest_amfT' : (amfT' (1/4 : ℚ)).nestPairs = [] := by decide +kernel

theorem condAMFn : ∀ pr : Sg1.Y × Sg1.Y, ag1 pr.1 = ag1 pr.2 →
    (pr ∈ (amfT (1/4 : ℚ)).nestPairs ↔ pr ∈ (amfT' (1/4 : ℚ)).nestPairs) := by
  intro pr _
  rw [nest_amfT, nest_amfT']

end Examples.PastW

open Examples.PastW in
/-- **PLW violates (AMFn)**: PLW's (AMF) witness has one label, so the removal un-nests
nothing; forward responsibility rises from `1/4` to `1` -/
theorem eodksuw_not_AMFn : ¬ (eodksuw (ownerInfos ℚ)).AMFn := by
  intro h
  have := h Sg1 ag1 wf_amfT wf_amfT' (amfH _) ε G1 condAMFn (pq2' _) rfl
  change Rf_eodksuw ownerInfo ag1 G1 ε (amfT' (1/4 : ℚ)) (pq2' _) ≤
    Rf_eodksuw ownerInfo ag1 G1 ε (amfT (1/4 : ℚ)) ((amfH _).back AMF.bk (pq2' _)) at this
  rw [back_amfH, amf_Rf_eodksuw_q2', amf_Rf_eodksuw_q2] at this
  norm_num at this

open Examples.PastW in
/-- **PLW.t violates (AMFn)** on the same instance -/
theorem eodksuw_t_not_AMFn : ¬ (eodksuw_t ℚ).AMFn := by
  intro h
  have := h Sg1 ag1 wf_amfT wf_amfT' (amfH _) ε G1 condAMFn (pq2' _) rfl
  rw [back_amfH, amf_Rf_eodksuw_t_q2', amf_Rf_eodksuw_t_q2] at this
  norm_num at this

/-! ### Closure failures of PLW.t -/

/-- PLW.t fails (IGC): it has the chain, (GSM) and (NSR) version (b) -/
theorem eodksuw_t_not_IGC : ¬ (eodksuw_t ℚ).IGC := fun h =>
  no_chain_GSM_IGC_NSRdom (eodksuw_t ℚ) eodksuw_t_chain eodksuw_t_GSM h eodksuw_t_NSRdom

/-- PLW.t fails (OwnOnly), which implies (IGC) -/
theorem eodksuw_t_not_OwnOnly : ¬ (eodksuw_t ℚ).OwnOnly := fun h => eodksuw_t_not_IGC (by
  intro I O _ S ag T _ ε _ G i i' hi hi' p
  exact h S _ ag T ε G G (fun y => (own_iff_merge ag G hi hi' y).symm) p)

/-- PLW.t fails (NSR) (by `no_GSM_NSR`) -/
theorem eodksuw_t_not_NSR : ¬ (eodksuw_t ℚ).NSR := fun h => by
  obtain ⟨hO, hRel, hI, hCFR, hA, hL, hIOAci⟩ := eodksuw_t_chain
  exact no_GSM_NSR (eodksuw_t ℚ) hO hRel hI hCFR hA hL hIOAci eodksuw_t_GSM h

/-- PLW.t fails (NUR): it lies above the nonnegative PLW, which fails (NUR) -/
theorem eodksuw_t_not_NUR : ¬ (eodksuw_t ℚ).NUR := fun h => eodksuw_not_NUR fun S ag T hT ε _ G => by
  obtain ⟨σ, hσ⟩ := h S ag T hT ε G
  exact ⟨σ, fun q hq hf => le_antisymm
    ((eodksuw_le_eodksuw_t S ag T ε G q).1.trans (hσ q hq hf).le) (Rb_eodksuw_nonneg ownerInfo ag G ε q)⟩

open NSRweak in
/-- PLW.t fails (NSR) version (c): on the chance-free witness `Ex3` it is eodpsuw.t, hence
odrsuw.t, which lies above odrsuw.g, which charges `{i}` -/
theorem eodksuw_t_not_NSRmin : ¬ (eodksuw_t ℚ).NSRmin := fun h => by
  have hz : (eodksuw_t ℚ).Rb Ex3.Sg Ex3.ag Ex3.T Ex3.ε Ex3.G Ex3.q = 0 :=
    h Ex3.Sg Ex3.ag Ex3.T Ex3.wf Ex3.ε Ex3.G Ex3.complete Ex3.σ Ex3.minSafe Ex3.q rfl Ex3.follows
  rw [(eodksuw_t_eq_eodpsuw_t_of_noChance Ex3.Sg Ex3.ag Ex3.T Ex3.wf (by decide) Ex3.ε Ex3.G Ex3.q).1,
    (eodpsuw_t_eq_odrsuw_t_of_noChance Ex3.Sg Ex3.ag Ex3.T Ex3.wf (by decide) Ex3.ε Ex3.G Ex3.q).1] at hz
  have h1 := Ex3.one_le_Rb_odrsuw_g.trans (odrsuw_g_le_odrsuw_t Ex3.Sg Ex3.ag Ex3.T Ex3.ε Ex3.G Ex3.q).1
  rw [hz] at h1
  norm_num at h1

open Examples.GSAfail in
theorem eodksuw_t_not_GSA : ¬ (eodksuw_t ℚ).GSA := not_GSA_of_values _
  ((eodksuw_t_eq_eodpsuw_t_of_noChance Sg ag T wf (by decide) ε Gi o5).1.trans eodpsuw_t_i)
  ((eodksuw_t_eq_eodpsuw_t_of_noChance Sg ag T wf (by decide) ε Gj o5).1.trans eodpsuw_t_j)
  ((eodksuw_t_eq_eodpsuw_t_of_noChance Sg ag T wf (by decide) ε _ o5).1.trans eodpsuw_t_ij)

open Examples.GSAfail in
theorem eodksuw_t_not_GA : ¬ (eodksuw_t ℚ).GA := not_GA_of_values _
  ((eodksuw_t_eq_eodpsuw_t_of_noChance Sg ag T wf (by decide) ε Gi o5).1.trans eodpsuw_t_i)
  ((eodksuw_t_eq_eodpsuw_t_of_noChance Sg ag T wf (by decide) ε Gj o5).1.trans eodpsuw_t_j)
  ((eodksuw_t_eq_eodpsuw_t_of_noChance Sg ag T wf (by decide) ε _ o5).1.trans eodpsuw_t_ij)

open Examples.FCSfail' in
theorem eodksuw_t_not_FCS : ¬ (eodksuw_t ℚ).FCS := not_FCS_of_values _
  ((eodksuw_t_eq_eodpsuw_t_of_noChance Sg ag T wf (by decide) ε _ _).2.trans eodpsuw_t_eps)
  ((eodksuw_t_eq_eodpsuw_t_of_noChance Sg ag T wf (by decide) _ _ _).2.trans eodpsuw_t_compl)

open Examples.GSAfail in
theorem eodksuw_not_GSA : ¬ (eodksuw (ownerInfos ℚ)).GSA := not_GSA_of_values _
  ((eodksuw_eq_eodpsuw_of_noChance Sg ag T wf (by decide) ε Gi o5).1.trans eodpsuw_i)
  ((eodksuw_eq_eodpsuw_of_noChance Sg ag T wf (by decide) ε Gj o5).1.trans eodpsuw_j)
  ((eodksuw_eq_eodpsuw_of_noChance Sg ag T wf (by decide) ε _ o5).1.trans eodpsuw_ij)

open Examples.GSAfail in
theorem eodksuw_not_GA : ¬ (eodksuw (ownerInfos ℚ)).GA := not_GA_of_values _
  ((eodksuw_eq_eodpsuw_of_noChance Sg ag T wf (by decide) ε Gi o5).1.trans eodpsuw_i)
  ((eodksuw_eq_eodpsuw_of_noChance Sg ag T wf (by decide) ε Gj o5).1.trans eodpsuw_j)
  ((eodksuw_eq_eodpsuw_of_noChance Sg ag T wf (by decide) ε _ o5).1.trans eodpsuw_ij)

open Examples.FCSfail' in
theorem eodksuw_not_FCS : ¬ (eodksuw (ownerInfos ℚ)).FCS := not_FCS_of_values _
  ((eodksuw_eq_eodpsuw_of_noChance Sg ag T wf (by decide) ε _ _).2.trans eodpsuw_eps)
  ((eodksuw_eq_eodpsuw_of_noChance Sg ag T wf (by decide) _ _ _).2.trans eodpsuw_compl)

end Responsibility
