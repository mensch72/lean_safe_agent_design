import Responsibility.Results.LiftK

/-!
# The consistency results of the main candidates over every ordered field

The load-and-shoot chain ((OCon), (Relabel), (IATdec), (CFR), (Anon), (ULI), (IOAci)) of eodpsuw,
eodpsuw.t, eodksuw, eodksuw.t and of the capped eodpsuw.t, eodksuw.t, and the consistency theorems
built on it, for every linearly ordered field `K` (Archimedean for eodksuw, whose fuzzy maximum
is carried through the reals).  Every axiom but (CFR) is proved over `K` directly; (CFR) fixes
a value at the load-and-shoot tree and comes from the rational value by the cast transport
(`…_CFR_K`, `Results/LiftK.lean`).
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem eodpsuw_chain_K : (eodpsuw (ownerInfos K)).Chain :=
  ⟨eodpsuw_OCon, eodpsuw_Relabel, eodpsuw_IATdec, eodpsuw_CFR_K, eodpsuw_Anon, eodpsuw_ULI, eodpsuw_IOAci⟩

theorem eodpsuw_t_chain_K : (eodpsuw_t K).Chain :=
  ⟨eodpsuw_t_OCon, eodpsuw_t_Relabel, eodpsuw_t_IATdec, eodpsuw_t_CFR_K, eodpsuw_t_Anon, eodpsuw_t_ULI, eodpsuw_t_IOAci⟩

theorem eodksuw_chain_K : (eodksuw (ownerInfos K)).Chain :=
  ⟨eodksuw_OCon, eodksuw_Relabel, eodksuw_IATdec, eodksuw_CFR_K, eodksuw_Anon, eodksuw_ULI, eodksuw_IOAci⟩

theorem eodksuw_t_chain_K : (eodksuw_t K).Chain :=
  ⟨eodksuw_t_OCon, eodksuw_t_Relabel, eodksuw_t_IATdec, eodksuw_t_CFR_K, eodksuw_t_Anon, eodksuw_t_ULI, eodksuw_t_IOAci⟩

theorem eodpsuw_tv_chain_K : (eodpsuw_tv K).Chain :=
  (eodpsuw_t K).map_Chain _ RF.cap_one eodpsuw_t_chain_K

theorem eodksuw_tv_chain_K : (eodksuw_tv K).Chain :=
  (eodksuw_t K).map_Chain _ RF.cap_one eodksuw_t_chain_K

/-- eodpsuw.t has the chain, (GSM), (IGC⁻), (ASM), (NSR) version (b) and (PCont⁺), over every
ordered field -/
theorem eodpsuw_t_chain_GSM_IGCminus_ASM_NSRdom_PContPos_K :
    (eodpsuw_t K).Chain ∧ (eodpsuw_t K).GSM ∧ (eodpsuw_t K).IGCminus ∧ (eodpsuw_t K).ASM ∧ (eodpsuw_t K).NSRdom ∧
      (eodpsuw_t K).PContPos :=
  ⟨eodpsuw_t_chain_K, eodpsuw_t_GSM, eodpsuw_t_IGCminus, eodpsuw_t_ASM, eodpsuw_t_NSRdom, eodpsuw_t_PContPos⟩

/-- … and (IND) -/
theorem eodpsuw_t_chain_GSM_IGCminus_ASM_IND_NSRdom_PContPos_K :
    (eodpsuw_t K).Chain ∧ (eodpsuw_t K).GSM ∧ (eodpsuw_t K).IGCminus ∧ (eodpsuw_t K).ASM ∧ (eodpsuw_t K).IND ∧
      (eodpsuw_t K).NSRdom ∧ (eodpsuw_t K).PContPos :=
  ⟨eodpsuw_t_chain_K, eodpsuw_t_GSM, eodpsuw_t_IGCminus, eodpsuw_t_ASM, eodpsuw_t_IND, eodpsuw_t_NSRdom, eodpsuw_t_PContPos⟩

end Responsibility
