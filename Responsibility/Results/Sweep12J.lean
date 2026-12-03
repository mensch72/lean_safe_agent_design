import Responsibility.Results.Sweep12A
import Responsibility.Results.RecallPAMt
import Responsibility.Results.RecallDom

/-!
# Sweep, round 3: (PAMci) under agreement for groups with complete information

(PAMci) asks every label of the old tree to occur at most once; the rewrite keeps this in the
new tree (`CAM.uniq'`), so both values of the inequality are values for groups with complete
information, and the axiom passes between functions that agree there (`RF.PAMci_of_RbEqCI`):
odrspuw from odrsuw, odrspuw.t and odrspuw.tm from odrsuw.t.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
/-- a label with at most one position occurs at most once -/
theorem GTree.countLabel_le_one_of_uniq {S : Sig} {O : Type} {t : GTree S O K} {y : S.Y}
    (h : ∀ q q' : Path t, q.subtree.label? = some y → q'.subtree.label? = some y → q = q') :
    t.countLabel y ≤ 1 := by
  unfold GTree.countLabel
  have hnd := positionsWithLabel_nodup y t
  have hm := fun q => (mem_positionsWithLabel y (t := t) q).1
  revert hnd hm
  generalize positionsWithLabel y t = l
  intro hnd hm
  match l, hnd, hm with
  | [], _, _ => simp
  | [_], _, _ => simp
  | a :: b :: l, hnd, hm =>
    exfalso
    have hab : a ≠ b := fun e => (List.nodup_cons.1 hnd).1 (e ▸ List.mem_cons_self)
    exact hab (h a b (hm a List.mem_cons_self) (hm b (List.mem_cons_of_mem _ List.mem_cons_self)))

namespace RF

theorem PAMci_of_RbEqCI {R R' : RF K} (h : R.RbEqCI R') (hA : R'.PAMci) : R.PAMci := by
  intro I O _ S ι ag y T T' hT hT' d ε _ G q hlab hpos hy hc1 hU r hr
  have hUT : UniqM (fun _ => True) T := UniqM.of_countLabel fun z _ => hU z
  have hU' := CAM.uniq' d hpos hUT
  rw [h _ _ T' hT' ε G (fun z _ => GTree.countLabel_le_one_of_uniq (hU' z trivial)),
    h S ag T hT ε G (fun z _ => hU z)]
  exact hA S ι ag y hT hT' d ε G q hlab hpos hy hc1 hU r hr

end RF

theorem odrspuw_PAMci : (odrspuw (ownerInfos K)).PAMci := RF.PAMci_of_RbEqCI odrspuw_RbEqCI_odrsuw odrsuw_PAMci
theorem odrspuw_t_PAMci : (odrspuw_t ℚ).PAMci := RF.PAMci_of_RbEqCI odrspuw_t_RbEqCI_odrsuw_t odrsuw_t_PAMci
theorem odrspuw_tm_PAMci : (odrspuw_tm ℚ).PAMci := RF.PAMci_of_RbEqCI odrspuw_tm_RbEqCI_odrsuw_t odrsuw_t_PAMci

end Responsibility
