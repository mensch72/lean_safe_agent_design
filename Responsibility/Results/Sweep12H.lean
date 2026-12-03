import Responsibility.Results.Sweep12C
import Responsibility.Results.PContHH
import Responsibility.Results.NoPContIZP
import Responsibility.Results.Cap

/-!
# Sweep, round 3: odrsuw.ck (7mn) and odrsuw.xky (7zq), example axioms and continuity

* The example axioms (Norm), (NWT), (NUT), (NFT), (NUD), (MFR) hold for odrsuw.ck (kernel
  computations, as for odrsuw.xky in `Results/B6nrv.lean`).
* On groups owning at most one label the atom maximum's forward value is the base's
  (`RF.atomMax_Rf_card`); the zero-reach tree is such a case, and the (NUR) correction keeps
  variant 6's forward part, so odrsuw.ck and odrsuw.xky (same forward part) fail (PCont), hence
  (PContJ), and (PContReach) like variant 6.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
open RF

theorem RF.atomMax_Rf_card (R : RF K) (hO : R.OwnOnly) (hT : R.Tame) {I O : Type} [DecidableEq I]
    {S : Sig} (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O) [DecidablePred ε] {G : Group I}
    (hc : (labelsOf ag G).card ≤ 1) (p : Path T) :
    R.atomMax.Rf S ag T ε G p = R.Rf S ag T ε G p := by
  have hmem : labelsOf ag G ∈ atomFam ag T G := by
    rcases (labelsOf ag G).eq_empty_or_nonempty with he | ⟨y, hy⟩
    · rw [he]; exact empty_mem_atomFam
    · refine mem_atomFam.2 (Or.inr ⟨y, hy, ?_⟩)
      exact Finset.Subset.antisymm (atomOf_subset_labelsOf y) fun b hb => by
        rw [Finset.card_le_one.mp hc b hb y hy]; exact self_mem_atomOf hy
  have e := hO S (agFict ag (labelsOf ag G)) ag T ε {none} G
    (fun y => by rw [agFict_mem_iff, mem_labelsOf]) p
  refine le_antisymm (R.atomMax_Rf_le ag T ε fun M hM => ?_) ?_
  · exact (R.le_labelClosure_Rf ag T ε (atomFam_subset_labelsOf hM) p).trans
      (R.labelClosure_Rf_card hO hT ag T ε hc p).le
  · rw [← e.2]
    exact R.le_atomMax_Rf ag T ε hmem p

theorem odrsuw_ck_Norm : (odrsuw_ck (K := ℚ)).Norm := by unfold RF.Norm; decide +kernel
theorem odrsuw_ck_NWT : (odrsuw_ck (K := ℚ)).NWT := by unfold RF.NWT; decide +kernel
theorem odrsuw_ck_NUT : (odrsuw_ck (K := ℚ)).NUT := by unfold RF.NUT; decide +kernel
theorem odrsuw_ck_NFT : (odrsuw_ck (K := ℚ)).NFT := by unfold RF.NFT; decide +kernel
theorem odrsuw_ck_NUD : (odrsuw_ck (K := ℚ)).NUD := by unfold RF.NUD; decide +kernel
theorem odrsuw_ck_MFR : (odrsuw_ck (K := ℚ)).MFR := by unfold RF.MFR; decide +kernel

open Examples Examples.ZeroReach in
theorem odrsuw_ck_Rf_eq {t : GTree Sg (Fin 6) K} (q : Path t) :
    (odrsuw_ck (K := K)).Rf Sg ag t MinProb.ε G q = (odrsuw (ownerInfos K)).Rf Sg ag t MinProb.ε G q :=
  RF.atomMax_Rf_card _ (RF.nurCorrect_OwnOnly _ odrsuw_ownOnly) odrsuw_c_tame ag t MinProb.ε labels_card q

theorem odrsuw_xky_Rf_eq' {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) :
    (odrsuw_xky K).Rf S ag T ε G p = (odrsuw_ck (K := K)).Rf S ag T ε G p := rfl

open Examples Examples.ZeroReach in
theorem odrsuw_ck_not_PCont : ¬ (odrsuw_ck (K := ℚ)).PCont :=
  not_PCont_of_T (odrsuw_ck (K := ℚ)) 1 one_pos
    (fun p hp0 hp1 => by rw [odrsuw_ck_Rf_eq]; exact odrsuw_zeroReach_lower p hp0 hp1)
    (by rw [odrsuw_ck_Rf_eq, odrsuw_zeroReach_zero])

open Examples Examples.ZeroReach in
theorem odrsuw_ck_not_PContReach : ¬ (odrsuw_ck (K := ℚ)).PContReach := fun hR =>
  not_PContReach_of_values (odrsuw_ck (K := ℚ)) hR 1 one_pos
    (fun p hp0 hp1 => by rw [odrsuw_ck_Rf_eq]; exact odrsuw_zeroReach_lower p hp0 hp1)
    (by rw [odrsuw_ck_Rf_eq, odrsuw_zeroReach_zero])

open Examples Examples.ZeroReach in
theorem odrsuw_xky_not_PCont : ¬ (odrsuw_xky ℚ).PCont :=
  not_PCont_of_T (odrsuw_xky ℚ) 1 one_pos
    (fun p hp0 hp1 => by rw [odrsuw_xky_Rf_eq', odrsuw_ck_Rf_eq]; exact odrsuw_zeroReach_lower p hp0 hp1)
    (by rw [odrsuw_xky_Rf_eq', odrsuw_ck_Rf_eq, odrsuw_zeroReach_zero])

open Examples Examples.ZeroReach in
theorem odrsuw_xky_not_PContReach : ¬ (odrsuw_xky ℚ).PContReach := fun hR =>
  not_PContReach_of_values (odrsuw_xky ℚ) hR 1 one_pos
    (fun p hp0 hp1 => by rw [odrsuw_xky_Rf_eq', odrsuw_ck_Rf_eq]; exact odrsuw_zeroReach_lower p hp0 hp1)
    (by rw [odrsuw_xky_Rf_eq', odrsuw_ck_Rf_eq, odrsuw_zeroReach_zero])

theorem odrsuw_ck_not_PContJ : ¬ (odrsuw_ck (K := ℚ)).PContJ := fun h => odrsuw_ck_not_PCont (RF.PCont_of_PContJ _ h)
theorem odrsuw_xky_not_PContJ : ¬ (odrsuw_xky ℚ).PContJ := fun h => odrsuw_xky_not_PCont (RF.PCont_of_PContJ _ h)

end Responsibility
