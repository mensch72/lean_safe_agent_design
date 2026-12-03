import Responsibility.Results.Sweep12K3
import Responsibility.Results.Sweep12K1
import Responsibility.Results.RecallPAM
import Responsibility.Results.ClaimsMisc

/-!
# Sweep, round 3: the interiors 6^o and 6^l

* (OPR), (MAR): Fig. 1(c), 1(d) have one agent, whose group is its own only supergroup (6^o,
  `RF.interior_OPR_iff`, `RF.interior_MAR_iff`) and owns every label (6^l,
  `RF.labelInterior_Rb_of_all`), so both interiors agree with odrsuw there.
* (PAMci) passes to both interiors (`RF.interior_PAMci`, `RF.labelInterior_PAMci`): complete
  information does not depend on the group.
* (CALb⁰) passes to both interiors of a function with (OccOnly) (`RF.interior_CALb0`,
  `RF.labelInterior_CALb0`): the lottery tree has one label, owned by the group.
* (CALb) fails for both: in the (GSM) counterexample `{i}` gets odrsuw's (CALb) value `1` at
  "`i` handed over, `j` chose well", while the supergroup `{i, j}` has `0` there.
* (PAMn), hence (PAM), fails for 6^l on `Examples.PAMfail_lbods` (`1 → 3/2`).  **The prototype's p✓ for
  (PAM) of 6^l is wrong.**
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
open RF

namespace RF

variable (R : RF ℚ)

theorem interior_PAMci (hR : R.PAMci) : R.interior.PAMci := by
  intro I O _ S ι ag y T T' hwf hwf' h ε _ G q hlab hloc hy hc1 hci r hr
  exact R.interior_Rb_le_of fun H hH => ⟨H, (allAgents_elim ag y ι).symm ▸ hH,
    hR S ι ag y hwf hwf' h ε (G ∪ H) q hlab hloc (Finset.mem_union_left _ hy) hc1 hci r hr⟩

theorem labelInterior_PAMci (hR : R.PAMci) : R.labelInterior.PAMci := by
  intro I O _ S ι ag y T T' hwf hwf' h ε _ G q hlab hloc hy hc1 hci r hr
  refine R.le_labelInterior_Rb ag T ε fun M hM => ?_
  have hyM : y ∈ M := hM (mem_labelsOf.2 hy)
  refine (R.labelInterior_Rb_le _ T' ε (labelsOf_elim_subset ag y ι hM) _).trans ?_
  rw [← agFict_elim ag y ι hyM]
  exact hR S ι (agFict ag M) y hwf hwf' h ε {none} q hlab hloc
    ((agFict_mem_iff ag M y).2 hyM) hc1 hci r hr

/-- in the lottery tree of (CALb⁰) the root's label is the only one -/
theorem lottery_decLabels {O : Type} {S : Sig} {y : S.Y} {child : S.Act y → GTree S O K}
    (hl : ∀ c, (child c).isLottery = true) {z : S.Y} (hz : z ∈ (GTree.decision y child).decLabels) :
    z = y := by
  rcases GTree.mem_decLabels_decision.1 hz with rfl | ⟨c, hc⟩
  · rfl
  · rw [GTree.decLabels_of_isLottery (hl c)] at hc; cases hc

theorem interior_CALb0 (hO : R.OccOnly) (hR : R.CALb0) : R.interior.CALb0 := by
  intro I O _ S ag y child ε _ G hwf hl hy a q hq
  have e : ∀ H : Group I, R.Rb S ag (.decision y child) ε (G ∪ H) (.cons (.dec a) q) =
      R.Rb S ag (.decision y child) ε G (.cons (.dec a) q) := fun H =>
    (hO S ag ag _ ε (G ∪ H) G (fun z hz => by
      rw [lottery_decLabels hl hz]; exact ⟨fun _ => hy, fun _ => Finset.mem_union_left _ hy⟩) _).1
  rw [← hR S ag y child ε G hwf hl hy a q hq]
  exact le_antisymm (R.interior_Rb_le_self ag _ ε _)
    (R.le_interior_Rb ag _ ε fun H _ => (e H).ge)

theorem labelInterior_CALb0 (hO : R.OccOnly) (hR : R.CALb0) : R.labelInterior.CALb0 := by
  intro I O _ S ag y child ε _ G hwf hl hy a q hq
  have e : ∀ M : Finset S.Y, labelsOf ag G ⊆ M →
      R.Rb S (agFict ag M) (.decision y child) ε {none} (.cons (.dec a) q) =
        R.Rb S ag (.decision y child) ε G (.cons (.dec a) q) := fun M hM =>
    (hO S (agFict ag M) ag _ ε {none} G (fun z hz => by
      rw [lottery_decLabels hl hz, agFict_mem_iff]
      exact ⟨fun _ => hy, fun _ => hM (mem_labelsOf.2 hy)⟩) _).1
  rw [← hR S ag y child ε G hwf hl hy a q hq]
  apply le_antisymm
  · rw [← e (labelsOf ag G) subset_rfl]
    exact R.labelInterior_Rb_le ag _ ε subset_rfl _
  · exact R.le_labelInterior_Rb ag _ ε fun M hM => (e M hM).ge

end RF

theorem odrsuw_o_OPR : (odrsuw_o (K := K)).OPR := ((odrsuw (ownerInfos K)).interior_OPR_iff).2 odrsuw_OPR
theorem odrsuw_o_MAR : (odrsuw_o (K := K)).MAR := ((odrsuw (ownerInfos K)).interior_MAR_iff).2 odrsuw_MAR

theorem odrsuw_l_OPR : (odrsuw_l (K := K)).OPR := by
  have hall : ∀ y, Examples.MinProb.ag y ∈ Examples.MinProb.G := fun _ => Finset.mem_singleton_self _
  unfold RF.OPR
  simp only [odrsuw_l, (odrsuw (ownerInfos K)).labelInterior_Rf_of_all _ _ _ odrsuw_ownOnly hall,
    (odrsuw (ownerInfos K)).labelInterior_Rb_of_all _ _ _ odrsuw_ownOnly hall]
  exact odrsuw_OPR

theorem odrsuw_l_MAR : (odrsuw_l (K := K)).MAR := by
  have hall : ∀ y, Examples.Multiple.ag y ∈ Examples.Multiple.G := fun _ => Finset.mem_singleton_self _
  unfold RF.MAR
  simp only [odrsuw_l, (odrsuw (ownerInfos K)).labelInterior_Rb_of_all _ _ _ odrsuw_ownOnly hall]
  exact odrsuw_MAR

theorem odrsuw_o_PAMci : (odrsuw_o (K := ℚ)).PAMci := RF.interior_PAMci _ odrsuw_PAMci
theorem odrsuw_l_PAMci : (odrsuw_l (K := ℚ)).PAMci := RF.labelInterior_PAMci _ odrsuw_PAMci
theorem odrsuw_o_CALb0 : (odrsuw_o (K := ℚ)).CALb0 := RF.interior_CALb0 _ odrsuw_occOnly (RF.CALb_CALb0 _ odrsuw_CALb)
theorem odrsuw_l_CALb0 : (odrsuw_l (K := ℚ)).CALb0 :=
  RF.labelInterior_CALb0 _ odrsuw_occOnly (RF.CALb_CALb0 _ odrsuw_CALb)

section calb
open Examples.GSMfail

/-- the root's subtrees in the (GSM) counterexample -/
def gsmChild : Sg.Act 0 → GTree Sg (Fin 3) ℚ := ![.outcome 0, .decision 1 ![.outcome 1, .outcome 2]]

theorem gsm_T : T = .decision 0 gsmChild := rfl

theorem gsm_hno : ∀ c, ∀ z ∈ (gsmChild c).decLabels, ag z ∉ Gi := by decide

set_option maxHeartbeats 4000000 in
theorem odrsuw_o_not_CALb : ¬ (odrsuw_o (K := ℚ)).CALb := by
  intro h
  have e := h Sg ag 0 gsmChild ε Gi wf (by decide) gsm_hno 1 (.cons (.dec 0) .here) rfl
  revert e
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem odrsuw_l_not_CALb : ¬ (odrsuw_l (K := ℚ)).CALb := by
  intro h
  have e := h Sg ag 0 gsmChild ε Gi wf (by decide) gsm_hno 1 (.cons (.dec 0) .here) rfl
  revert e
  decide +kernel

end calb

open Examples.PAMfail_lbods in
set_option maxHeartbeats 4000000 in
theorem odrsuw_l_not_PAMn' : ¬ (odrsuw_l (K := ℚ)).PAMn' :=
  not_PAMn'_of_PAMfail_lbods _ (a := 3/2) (b := 1) (by decide +kernel) (by decide +kernel) (by norm_num)
theorem odrsuw_l_not_PAM : ¬ (odrsuw_l (K := ℚ)).PAM := fun h => odrsuw_l_not_PAMn' (RF.PAMn'_of_PAM _ h)

end Responsibility
