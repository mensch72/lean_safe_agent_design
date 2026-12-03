import Responsibility.Axioms.Paradigmatic

/-!
# Table 1 of the paper, entry by entry

Each entry of Table 1 (compliance of variants 0–4 with the eleven main axioms) becomes a
theorem `RFk_AX : (RFk).AX` or `RFk_not_AX : ¬ (RFk).AX`.  This file collects the entries
that are settled by the paradigmatic examples (a single `decide +kernel` computation each).
The general theorems and the remaining counterexamples live in the other files of
`Results/`.

The information model for variants 2–4 is the paper's (`ownerInfos`) unless stated
otherwise.

Discrepancies with the printed table are marked with `-- paper:`.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Examples

/-! ### (NFT), (NUD): rock throwing, forward -/

theorem lbods_NFT : (lbods ℚ).NFT := Throw.Rf_lbods_v1
theorem lbods_not_NUD : ¬ (lbods ℚ).NUD := by
  show ¬ Rf_lbods Throw.ag Throw.Gi Throw.ε Throw.T Throw.v2 = 1
  rw [Throw.Rf_lbods_v2]; norm_num
theorem quwods_not_NFT : ¬ (quwods (ownerInfos ℚ)).NFT := by
  show ¬ Rf_quwods ownerInfo Throw.ag Throw.Gi Throw.ε Throw.T Throw.v1 = 1
  rw [Throw.Rf_quwods_v1]; norm_num
theorem quwods_not_NUD : ¬ (quwods (ownerInfos ℚ)).NUD := by
  show ¬ Rf_quwods ownerInfo Throw.ag Throw.Gi Throw.ε Throw.T Throw.v2 = 1
  rw [Throw.Rf_quwods_v2]; norm_num
theorem odquws_NFT : (odquws (ownerInfos ℚ)).NFT := Throw.Rf_odquws_v1
theorem odquws_NUD : (odquws (ownerInfos ℚ)).NUD := Throw.Rf_odquws_v2
theorem odquwns_NFT : (odquwns (ownerInfos ℚ)).NFT := Throw.Rf_odquwns_v1
theorem odquwns_NUD : (odquwns (ownerInfos ℚ)).NUD := Throw.Rf_odquwns_v2

/-! ### (MFR): rock throwing, backward -/

-- paper: ✓ for variants 0 and 1; but the event is already certain after `j` threw
theorem clbodm_not_MFR : ¬ (clbodm ℚ).MFR := by
  show ¬ Rb_clbodm Throw.ag Throw.Gi Throw.ε Throw.T Throw.v6 = 1
  rw [Throw.Rb_clbodm_v6]; norm_num
theorem lbods_not_MFR : ¬ (lbods ℚ).MFR := by
  show ¬ Rb_lbods Throw.ag Throw.Gi Throw.ε Throw.T Throw.v6 = 1
  rw [Throw.Rb_lbods_v6]; norm_num
theorem quwods_not_MFR : ¬ (quwods (ownerInfos ℚ)).MFR := by
  show ¬ Rb_quwods ownerInfo Throw.ag Throw.Gi Throw.ε Throw.T Throw.v6 = 1
  rw [Throw.Rb_quwods_v6]; norm_num
theorem odquws_MFR : (odquws (ownerInfos ℚ)).MFR := Throw.Rb_odquws_v6
theorem odquwns_MFR : (odquwns (ownerInfos ℚ)).MFR := Throw.Rb_odquwns_v6

/-! ### (CFR), (UFR), (NWT), (NUT): load and shoot -/

theorem clbodm_not_CFR : ¬ (clbodm ℚ).CFR := by
  show ¬ Rb_clbodm Shoot.ag Shoot.G Shoot.ε Shoot.T Shoot.v4 = 1
  rw [Shoot.Rb_clbodm_v4]; norm_num
theorem lbods_not_CFR : ¬ (lbods ℚ).CFR := by
  show ¬ Rb_lbods Shoot.ag Shoot.G Shoot.ε Shoot.T Shoot.v4 = 1
  rw [Shoot.Rb_lbods_v4]; norm_num
theorem quwods_CFR : (quwods (ownerInfos ℚ)).CFR := Shoot.Rb_quwods_v4
theorem odquws_CFR : (odquws (ownerInfos ℚ)).CFR := Shoot.Rb_odquws_v4
theorem odquwns_CFR : (odquwns (ownerInfos ℚ)).CFR := Shoot.Rb_odquwns_v4

theorem clbodm_UFR : (clbodm ℚ).UFR := Shoot.Rb_clbodm_v6
theorem lbods_UFR : (lbods ℚ).UFR := Shoot.Rb_lbods_v6
theorem quwods_UFR : (quwods (ownerInfos ℚ)).UFR := Shoot.Rb_quwods_v6
theorem odquws_UFR : (odquws (ownerInfos ℚ)).UFR := Shoot.Rb_odquws_v6
theorem odquwns_UFR : (odquwns (ownerInfos ℚ)).UFR := Shoot.Rb_odquwns_v6

theorem lbods_NWT : (lbods ℚ).NWT := Shoot.Rf_lbods_v2
theorem quwods_NWT : (quwods (ownerInfos ℚ)).NWT := Shoot.Rf_quwods_v2
theorem odquws_NWT : (odquws (ownerInfos ℚ)).NWT := Shoot.Rf_odquws_v2
theorem odquwns_NWT : (odquwns (ownerInfos ℚ)).NWT := Shoot.Rf_odquwns_v2

theorem lbods_not_NUT : ¬ (lbods ℚ).NUT := by
  show ¬ Rf_lbods Shoot.ag Shoot.G Shoot.ε Shoot.T Shoot.v1 = 1
  rw [Shoot.Rf_lbods_v1]; norm_num
theorem quwods_NUT : (quwods (ownerInfos ℚ)).NUT := Shoot.Rf_quwods_v1
theorem odquws_NUT : (odquws (ownerInfos ℚ)).NUT := Shoot.Rf_odquws_v1
theorem odquwns_NUT : (odquwns (ownerInfos ℚ)).NUT := Shoot.Rf_odquwns_v1

/-! ### (Norm) -/

theorem lbods_Norm : (lbods ℚ).Norm := ⟨MinProb.norm_Rf_lbods, MinProb.norm_Rb_lbods, MinProb.norm_Rb_lbods'⟩
theorem quwods_Norm : (quwods (ownerInfos ℚ)).Norm :=
  ⟨MinProb.norm_Rf_quwods, MinProb.norm_Rb_quwods, MinProb.norm_Rb_quwods'⟩
theorem odquws_Norm : (odquws (ownerInfos ℚ)).Norm :=
  ⟨MinProb.norm_Rf_odquws, MinProb.norm_Rb_odquws, MinProb.norm_Rb_odquws'⟩
theorem odquwns_Norm : (odquwns (ownerInfos ℚ)).Norm :=
  ⟨MinProb.norm_Rf_odquwns, MinProb.norm_Rb_odquwns, MinProb.norm_Rb_odquwns'⟩
/-- variant 0 has no forward responsibility, so it fails (Norm) -/
theorem clbodm_not_Norm : ¬ (clbodm K).Norm := by
  intro h
  have h1 : (0 : K) = 1 := h.1
  norm_num at h1

end Responsibility
