import Responsibility.Results.Sweep12A
import Responsibility.Results.GapsBIST
import Responsibility.Results.GapsBIZP
import Responsibility.Results.ICT
import Responsibility.Results.CalbSeq
import Responsibility.Results.ClaimsMisc

/-!
# Sweep, round 3: odrspuw (6h), odrspuw.t (7h), odrspuw.tm (7hi) from odrsuw and odrsuw.t

* (OPR), (MAR): Fig. 1(c) and 1(d) give the agent complete information, and the trees are
  well-formed for the admissible parameters, so the agreements of `Results/Sweep12A.lean`
  transfer both axioms (`RF.OPR_of_agree`, `RF.MAR_of_agree`): odrspuw from odrsuw, odrspuw.t and
  odrspuw.tm from odrsuw.t.
* (IST), (IZP′) fail for odrspuw.t and odrspuw.tm on the witnesses of `Results/GapsBIST.lean`,
  `Results/GapsBIZP.lean`: the trees give every fictitious group complete information, so
  odrspuw.t has odrsuw.t's bounds (`3/4` after, `5/8` before), and odrspuw.tm lies between.
* (PCont) (hence (PContJ)), (PContReach), (ICT) fail for odrspuw.t and odrspuw.tm by their forward
  values, which are odrsuw.t's.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
open RF

/-! ### (OPR), (MAR) -/

theorem RF.OPR_of_agree {R R' : RF ℚ} (hf : R.RfEqWF R') (hb : R.RbEqCI R') (h : R'.OPR) : R.OPR := by
  intro p q p' q' hp hpq hq hc
  have wf1 : (Examples.MinProb.T p q).WF :=
    Examples.MinProb.wf_of p q hp (by linarith) (by linarith) hq
  have hb' : 0 ≤ p' ∧ p' ≤ 1 ∧ 0 ≤ q' ∧ q' ≤ 1 := by
    rcases hc with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
    · exact ⟨hp, by linarith, by linarith, h2⟩
    · exact ⟨h1, by linarith, by linarith, hq⟩
  have wf2 := Examples.MinProb.wf_of p' q' hb'.1 hb'.2.1 hb'.2.2.1 hb'.2.2.2
  have ci : ∀ a b : ℚ, ∀ y, Examples.MinProb.ag y ∈ Examples.MinProb.G →
      (Examples.MinProb.T a b).countLabel y ≤ 1 := fun a b y _ => by
    fin_cases y
    all_goals exact Nat.le_of_ble_eq_true rfl
  rw [hf _ _ _ wf1, hf _ _ _ wf2, hb _ _ _ wf1 _ _ (ci p q), hb _ _ _ wf2 _ _ (ci p' q')]
  exact h p q p' q' hp hpq hq hc

theorem RF.MAR_of_agree {R R' : RF ℚ} (hb : R.RbEqCI R') (h : R'.MAR) : R.MAR := by
  intro p hp hp1
  have wf := Examples.Multiple.wfT p hp.le hp1
  have ci : ∀ y, Examples.Multiple.ag y ∈ Examples.Multiple.G →
      (Examples.Multiple.T p).countLabel y ≤ 1 := fun y _ => by
    fin_cases y
    all_goals exact Nat.le_of_ble_eq_true rfl
  rw [hb _ _ _ wf _ _ ci, hb _ _ _ wf _ _ ci]
  exact h p hp hp1

theorem odrspuw_OPR : (odrspuw (ownerInfos ℚ)).OPR := RF.OPR_of_agree odrspuw_RfEq_odrsuw odrspuw_RbEqCI_odrsuw odrsuw_OPR
theorem odrspuw_MAR : (odrspuw (ownerInfos ℚ)).MAR := RF.MAR_of_agree odrspuw_RbEqCI_odrsuw odrsuw_MAR
theorem odrspuw_t_OPR : (odrspuw_t ℚ).OPR := RF.OPR_of_agree odrspuw_t_RfEq_odrsuw_t odrspuw_t_RbEqCI_odrsuw_t odrsuw_t_OPR
theorem odrspuw_t_MAR : (odrspuw_t ℚ).MAR := RF.MAR_of_agree odrspuw_t_RbEqCI_odrsuw_t odrsuw_t_MAR
theorem odrspuw_tm_OPR : (odrspuw_tm ℚ).OPR := RF.OPR_of_agree odrspuw_tm_RfEq_odrsuw_t odrspuw_tm_RbEqCI_odrsuw_t odrsuw_t_OPR
theorem odrspuw_tm_MAR : (odrspuw_tm ℚ).MAR := RF.MAR_of_agree odrspuw_tm_RbEqCI_odrsuw_t odrsuw_t_MAR

/-! ### (IST), (IZP′) -/

open Examples.ISTsure in
theorem odrspuw_t_not_IST : ¬ (odrspuw_t ℚ).IST := not_IST _ (show ∀ M : Finset Sg.Y, (odrspuw (ownerInfos ℚ)).Rb Sg (agFict ag M) T ε {none} ob =
  (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag M) T ε {none} ob by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 20000000 in
open Examples.ISTsure in
theorem odrspuw_tm_not_IST : ¬ (odrspuw_tm ℚ).IST := by
  intro hR
  have e := (hR Sg ag wfT wfT' h ε Finset.univ cond o).1 rfl
  rw [back_o] at e
  have h1 : (3 / 4 : ℚ) ≤ (odrspuw_tm ℚ).Rb Sg ag T' ε Finset.univ o :=
    (closure_after (odrspuw (ownerInfos ℚ)) (by decide +kernel)).trans
      (odrspuw_t_le_odrspuw_tm Sg ag T' ε Finset.univ o).1
  have h2 : (odrspuw_tm ℚ).Rb Sg ag T ε Finset.univ ob ≤ 5 / 8 :=
    (odrspuw_tm_le_odrsuw_t Sg ag T wfT ε Finset.univ ob).1.trans
      (closure_before (odrsuw (ownerInfos ℚ)) fun _ => rfl)
  rw [e] at h1
  linarith

set_option maxHeartbeats 20000000 in
open Examples.IZPcoin in
theorem odrspuw_t_not_IZP' : ¬ (odrspuw_t ℚ).IZP' := not_IZP' _ (show ∀ M : Finset Sg.Y, (odrspuw (ownerInfos ℚ)).Rb Sg (agFict ag M) T ε {none} ob =
  (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag M) T ε {none} ob by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 20000000 in
open Examples.IZPcoin in
theorem odrspuw_tm_not_IZP' : ¬ (odrspuw_tm ℚ).IZP' := by
  intro hR
  have e := (hR Sg ag wfT wfT' h ε Finset.univ cond o).1 rfl
  rw [back_o] at e
  have h1 : (3 / 4 : ℚ) ≤ (odrspuw_tm ℚ).Rb Sg ag T' ε Finset.univ o :=
    (closure_after (odrspuw (ownerInfos ℚ)) (by decide +kernel)).trans
      (odrspuw_t_le_odrspuw_tm Sg ag T' ε Finset.univ o).1
  have h2 : (odrspuw_tm ℚ).Rb Sg ag T ε Finset.univ ob ≤ 5 / 8 :=
    (odrspuw_tm_le_odrsuw_t Sg ag T wfT ε Finset.univ ob).1.trans
      (closure_before (odrsuw (ownerInfos ℚ)) fun _ => rfl)
  rw [e] at h1
  linarith

/-! ### Continuity and (ICT) by the forward values -/

open Examples Examples.ZeroReach in
theorem odrspuw_t_not_PCont : ¬ (odrspuw_t ℚ).PCont :=
  not_PCont_of_T (odrspuw_t ℚ) 1 one_pos
    (fun p hp0 hp1 => by
      show 1 ≤ (odrsuw_t ℚ).Rf _ _ _ _ _ _
      rw [odrsuw_t_Rf_eq]; exact odrsuw_zeroReach_lower p hp0 hp1)
    (by show (odrsuw_t ℚ).Rf _ _ _ _ _ _ ≤ 0; rw [odrsuw_t_Rf_eq, odrsuw_zeroReach_zero])

open Examples Examples.ZeroReach in
theorem odrspuw_tm_not_PCont : ¬ (odrspuw_tm ℚ).PCont :=
  not_PCont_of_T (odrspuw_tm ℚ) 1 one_pos
    (fun p hp0 hp1 => by
      rw [odrspuw_tm_Rf_eq (wfT p hp0.le hp1.le), odrsuw_t_Rf_eq]; exact odrsuw_zeroReach_lower p hp0 hp1)
    (by rw [odrspuw_tm_Rf_eq wfT0, odrsuw_t_Rf_eq, odrsuw_zeroReach_zero])

open Examples Examples.ZeroReach in
theorem odrspuw_t_not_PContReach : ¬ (odrspuw_t ℚ).PContReach := fun hR =>
  not_PContReach_of_values (odrspuw_t ℚ) hR 1 one_pos
    (fun p hp0 hp1 => by
      show 1 ≤ (odrsuw_t ℚ).Rf _ _ _ _ _ _
      rw [odrsuw_t_Rf_eq]; exact odrsuw_zeroReach_lower p hp0 hp1)
    (by show (odrsuw_t ℚ).Rf _ _ _ _ _ _ ≤ 0; rw [odrsuw_t_Rf_eq, odrsuw_zeroReach_zero])

open Examples Examples.ZeroReach in
theorem odrspuw_tm_not_PContReach : ¬ (odrspuw_tm ℚ).PContReach := fun hR =>
  not_PContReach_of_values (odrspuw_tm ℚ) hR 1 one_pos
    (fun p hp0 hp1 => by
      rw [odrspuw_tm_Rf_eq (wfT p hp0.le hp1.le), odrsuw_t_Rf_eq]; exact odrsuw_zeroReach_lower p hp0 hp1)
    (by rw [odrspuw_tm_Rf_eq wfT0, odrsuw_t_Rf_eq, odrsuw_zeroReach_zero])

theorem odrspuw_t_not_PContJ : ¬ (odrspuw_t ℚ).PContJ := fun h => odrspuw_t_not_PCont (RF.PCont_of_PContJ _ h)
theorem odrspuw_tm_not_PContJ : ¬ (odrspuw_tm ℚ).PContJ := fun h => odrspuw_tm_not_PCont (RF.PCont_of_PContJ _ h)

open Examples.ICTfail in
theorem odrspuw_t_not_ICT : ¬ (odrspuw_t ℚ).ICT := by
  intro hax
  have h1 := (hax Examples.IATfail.Sg0 (.fin 0) (.fin 1) Examples.IATfail.ag wf wf' h ε {()} count
    admissible c0).2 rfl
  change (odrsuw_t ℚ).Rf _ _ _ _ _ _ = (odrsuw_t ℚ).Rf _ _ _ _ _ _ at h1
  rw [Rf_odrsuw_t_T', Rf_odrsuw_t_T] at h1
  norm_num at h1

open Examples.ICTfail in
theorem odrspuw_tm_not_ICT : ¬ (odrspuw_tm ℚ).ICT := by
  intro hax
  have h1 := (hax Examples.IATfail.Sg0 (.fin 0) (.fin 1) Examples.IATfail.ag wf wf' h ε {()} count
    admissible c0).2 rfl
  have e := (odrspuw_tm_Rf_eq wf').symm.trans (h1.trans (odrspuw_tm_Rf_eq wf))
  rw [Rf_odrsuw_t_T', Rf_odrsuw_t_T] at e
  norm_num at e

end Responsibility
