import Responsibility.Results.RelabelInv
import Responsibility.Results.OCon
import Responsibility.Results.GSMlimit
import Responsibility.Results.Variant_odrspuw_ULI
import Responsibility.Results.Variant_odrspuw_IND

/-!
# The hypotheses of the impossibility theorems, variant by variant

`no_GSM_NSR` and `one_node_two_safe` (`Results/GSMlimit.lean`) assume the load-and-shoot
chain: (OCon), (Relabel), (IATdec), (CFR), (Anon), (ULI), (IOAci).  With (OCon) and (Relabel)
proved for the concrete variants (`Results/OCon.lean`, `Results/RelabelInv.lean`), the
concrete variants show that no hypothesis of the two theorems besides the chain is redundant:

* variant 6 has the chain, (NSR), (IGC) and (IND), and fails (GSM);
* variant 7 has the chain, (GSM) and (IND), and fails (NSR) and (IGC);
* variant 8 has the chain, (GSM) and (IGC), and fails (IND);
* variant 6h has the chain, (NSR) and (IGC), and fails (GSM) and (IND).

So in `no_GSM_NSR` neither (GSM) nor (NSR) can be dropped (variants 7, 6), and each of the
three escapes from `one_node_two_safe` — dropping (GSM), (IGC) or (IND) — is taken by one of
variants 6, 7, 8.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the load-and-shoot chain of `shooter_one` -/
def RF.Chain (R : RF K) : Prop :=
  R.OCon ∧ R.Relabel ∧ R.IATdec ∧ R.CFR ∧ R.Anon ∧ R.ULI ∧ R.IOAci

theorem odrsuw_chain : (odrsuw (ownerInfos ℚ)).Chain :=
  ⟨odrsuw_OCon, odrsuw_Relabel, odrsuw_IATdec, odrsuw_CFR, odrsuw_Anon, odrsuw_ULI, odrsuw_IOAci⟩

theorem odrsuw_g_chain : (odrsuw_g (ownerInfos ℚ)).Chain :=
  ⟨odrsuw_g_OCon, odrsuw_g_Relabel, odrsuw_g_IATdec, odrsuw_g_CFR, odrsuw_g_Anon, odrsuw_g_ULI, odrsuw_g_IOAci⟩

theorem odrsuw_i_chain : (odrsuw_i ℚ).Chain :=
  ⟨odrsuw_i_OCon, odrsuw_i_Relabel, odrsuw_i_IATdec, odrsuw_i_CFR, odrsuw_i_Anon, odrsuw_i_ULI, odrsuw_i_IOAci⟩

theorem odrspuw_chain : (odrspuw (ownerInfos ℚ)).Chain :=
  ⟨odrspuw_OCon, odrspuw_Relabel, odrspuw_IATdec, odrspuw_CFR, odrspuw_Anon, odrspuw_ULI, odrspuw_IOAci⟩

/-- `no_GSM_NSR` needs both (GSM) and (NSR): variant 6 has every other hypothesis and (NSR),
variant 7 every other hypothesis and (GSM) -/
theorem no_GSM_NSR_sharp :
    ((odrsuw (ownerInfos ℚ)).Chain ∧ (odrsuw (ownerInfos ℚ)).NSR ∧ ¬ (odrsuw (ownerInfos ℚ)).GSM) ∧
      ((odrsuw_g (ownerInfos ℚ)).Chain ∧ (odrsuw_g (ownerInfos ℚ)).GSM ∧ ¬ (odrsuw_g (ownerInfos ℚ)).NSR) :=
  ⟨⟨odrsuw_chain, odrsuw_NSR, odrsuw_not_GSM⟩, ⟨odrsuw_g_chain, odrsuw_g_GSM (ownerInfos ℚ), odrsuw_g_not_NSR⟩⟩

/-- the three escapes from `one_node_two_safe`: variant 6 drops (GSM), variant 7 (IGC),
variant 8 (IND), each keeping the chain and the other two -/
theorem one_node_two_safe_sharp :
    ((odrsuw (ownerInfos ℚ)).Chain ∧ (odrsuw (ownerInfos ℚ)).IGC ∧ (odrsuw (ownerInfos ℚ)).IND ∧
        ¬ (odrsuw (ownerInfos ℚ)).GSM) ∧
      ((odrsuw_g (ownerInfos ℚ)).Chain ∧ (odrsuw_g (ownerInfos ℚ)).GSM ∧ (odrsuw_g (ownerInfos ℚ)).IND ∧
        ¬ (odrsuw_g (ownerInfos ℚ)).IGC) ∧
      ((odrsuw_i ℚ).Chain ∧ (odrsuw_i ℚ).GSM ∧ (odrsuw_i ℚ).IGC ∧ ¬ (odrsuw_i ℚ).IND) :=
  ⟨⟨odrsuw_chain, odrsuw_IGC, odrsuw_IND, odrsuw_not_GSM⟩,
    ⟨odrsuw_g_chain, odrsuw_g_GSM (ownerInfos ℚ), odrsuw_g_IND, odrsuw_g_not_IGC⟩,
    ⟨odrsuw_i_chain, odrsuw_i_GSM, odrsuw_i_IGC, odrsuw_i_not_IND⟩⟩

/-- variant 6h has the chain, (NSR) and (IGC), and fails (GSM) and (IND) -/
theorem odrspuw_escapes :
    (odrspuw (ownerInfos ℚ)).Chain ∧ (odrspuw (ownerInfos ℚ)).NSR ∧ (odrspuw (ownerInfos ℚ)).IGC ∧
      ¬ (odrspuw (ownerInfos ℚ)).GSM ∧ ¬ (odrspuw (ownerInfos ℚ)).IND :=
  ⟨odrspuw_chain, odrspuw_NSR, odrspuw_IGC, odrspuw_not_GSM, odrspuw_not_IND⟩

end Responsibility
