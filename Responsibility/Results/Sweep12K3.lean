import Responsibility.Results.Sweep12K2
import Responsibility.Results.Sweep12C
import Responsibility.Results.ClaimsDPAM
import Responsibility.Results.Open2Witness
import Responsibility.Results.Open2Calb
import Responsibility.Results.SweepHHfail
import Responsibility.Results.ASM

/-!
# Sweep, round 3: more existing witnesses evaluated on further variants

Generic forms of existing counterexamples (values as parameters), and their instances by kernel
computation (and, for the noncomputable odrspuw.tm, by the sandwich odrspuw.t ≤ odrspuw.tm ≤
odrsuw.t where the two outer functions agree):
* (PAMpgr) on `Examples.PAMpgr_odrsuw` (`6/5 → 3/2`): variant 5, odrsuw.g, odrspuw, 6^o, 6^l,
  odrsuw.ck, odrspuw.t, odrsuw.xky, odrspuw.tm, 3^c, 5^c.
* (PAMci) on `Examples.PAMfail_odquws_odquwns` (`1 → 2`): 3^c, 4^c.
* (DomZeroPGR) on `Examples.DomCoin` (value `1`, the rule asks `0`): odrspuw, 6^o, 6^l, odrspuw.t,
  odrspuw.tm; (DomZeroCI) on the zero-reach tree: variant 5, 5^c.
* (GA) on `Examples.O2Con` (`1 ≠ 1 + 1`): variant 5, odrspuw, odrsuw.ck, odrspuw.t, odrsuw.xky,
  odrspuw.tm, 2^c, 3^c, 4^c, 5^c; (GSA) on `Examples.O2Dis`, `Examples.O2Neg` (`1 > 0 + 0`):
  2^c, 4^c.
* (IZPn) on `Examples.Fig9`'s zero branch: variant 5, 3^c, 5^c (backward), 4^c (forward).
* (CALb) on `Examples.CalbAmb` (value `0`): odrsuw.ck, odrsuw.xky, 2^c, 4^c.
* (ICT) on `Examples.ICTfail` (forward) and `Examples.SweepICT` (backward): variant 5, 6^l,
  odrsuw.ck, odrsuw.xky, 3^c, 4^c, 5^c.
* (IGC⁻) on `Examples.IGCm_odrsuw_g`: 2^c, 3^c, 4^c, 5^c.
* (OwnOnly) on the hand-over tree `GSMlimit.V` (merge of the two members): odrsuw.ck,
  odrspuw.t, odrsuw.xky, odrspuw.tm.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
open RF

/-! ### (PAMpgr) -/

open Examples.PAMpgr_odrsuw in
theorem not_PAMpgr_of_PAMpgr_odrsuw (R : RF ℚ) {a b : ℚ} (h1 : R.Rb _ ag' T' ε {()} (q.append r) = a)
    (h2 : R.Rb Sg ag T ε {()} (h.back CAM.bk (q.append r)) = b) (hab : b < a) : ¬ R.PAMpgr := by
  intro hax
  have h1' := hax Sg (.fin 0) ag 1 wf wf' h ε {()} q hlab hloc (Finset.mem_singleton_self _) rfl pgr
    r hr
  rw [h1, h2] at h1'
  exact absurd h1' (not_le.2 hab)

section pamPgr
open Examples.PAMpgr_odrsuw
theorem odqsuw_not_PAMpgr : ¬ (odqsuw (ownerInfos ℚ)).PAMpgr := not_PAMpgr_of_PAMpgr_odrsuw _ (a := 3/2) (b := 6/5)
  (by decide +kernel) (by decide +kernel) (by norm_num)
theorem odrsuw_g_not_PAMpgr : ¬ (odrsuw_g (ownerInfos ℚ)).PAMpgr := not_PAMpgr_of_PAMpgr_odrsuw _ (a := 3/2) (b := 6/5)
  (by decide +kernel) (by decide +kernel) (by norm_num)
theorem odrspuw_not_PAMpgr : ¬ (odrspuw (ownerInfos ℚ)).PAMpgr :=
  not_PAMpgr_of_PAMpgr_odrsuw _ (a := 3/2) (b := 6/5) (by decide +kernel) (by decide +kernel) (by norm_num)
theorem odrsuw_o_not_PAMpgr : ¬ (odrsuw_o (K := ℚ)).PAMpgr := not_PAMpgr_of_PAMpgr_odrsuw _ (a := 3/2) (b := 6/5)
  (by decide +kernel) (by decide +kernel) (by norm_num)
set_option maxHeartbeats 2000000 in
theorem odrsuw_l_not_PAMpgr : ¬ (odrsuw_l (K := ℚ)).PAMpgr := not_PAMpgr_of_PAMpgr_odrsuw _ (a := 3/2) (b := 6/5)
  (by decide +kernel) (by decide +kernel) (by norm_num)
theorem odrsuw_ck_not_PAMpgr : ¬ (odrsuw_ck (K := ℚ)).PAMpgr := not_PAMpgr_of_PAMpgr_odrsuw _ (a := 3/2) (b := 6/5)
  (by decide +kernel) (by decide +kernel) (by norm_num)
theorem odrspuw_t_not_PAMpgr : ¬ (odrspuw_t ℚ).PAMpgr := not_PAMpgr_of_PAMpgr_odrsuw _ (a := 3/2) (b := 6/5)
  (by decide +kernel) (by decide +kernel) (by norm_num)
theorem odrsuw_xky_not_PAMpgr : ¬ (odrsuw_xky ℚ).PAMpgr := not_PAMpgr_of_PAMpgr_odrsuw _ (a := 3/2) (b := 6/5)
  (by decide +kernel) (by decide +kernel) (by norm_num)
theorem odquws_g_not_PAMpgr : ¬ (odquws (ownerInfos ℚ)).closure.PAMpgr :=
  not_PAMpgr_of_PAMpgr_odrsuw _ (a := 3/2) (b := 6/5) (by decide +kernel) (by decide +kernel) (by norm_num)
theorem odqsuw_g_not_PAMpgr : ¬ (odqsuw (ownerInfos ℚ)).closure.PAMpgr :=
  not_PAMpgr_of_PAMpgr_odrsuw _ (a := 3/2) (b := 6/5) (by decide +kernel) (by decide +kernel) (by norm_num)
theorem odrspuw_tm_not_PAMpgr : ¬ (odrspuw_tm ℚ).PAMpgr := not_PAMpgr_of_PAMpgr_odrsuw _ (a := 3/2) (b := 6/5)
  (odrspuw_tm_Rb_eq_of wf' (by decide +kernel) (by decide +kernel))
  (odrspuw_tm_Rb_eq_of wf (by decide +kernel) (by decide +kernel)) (by norm_num)
end pamPgr

/-! ### (PAMci) -/

open Examples.PAMfail_odquws_odquwns in
theorem not_PAMci_of_PAMfail_odquws_odquwns (R : RF ℚ) {a b : ℚ} (h1 : R.Rb _ ag' T' ε {1} (q.append r) = a)
    (h2 : R.Rb Sg ag T ε {1} (h.back CAM.bk (q.append r)) = b) (hab : b < a) : ¬ R.PAMci := by
  intro hax
  have h1' : R.Rb _ ag' T' ε {1} (q.append r) ≤ R.Rb Sg ag T ε {1} (h.back CAM.bk (q.append r)) :=
    hax Sg (.fin 0) ag 1 wf wf' h ε {1} q hlab hloc (by decide) rfl (by decide +kernel) r hr
  rw [h1, h2] at h1'
  exact absurd h1' (not_le.2 hab)

open Examples.PAMfail_odquws_odquwns in
theorem odquws_g_not_PAMci : ¬ (odquws (ownerInfos ℚ)).closure.PAMci :=
  not_PAMci_of_PAMfail_odquws_odquwns _ (a := 2) (b := 1) (by decide +kernel) (by decide +kernel) (by norm_num)
open Examples.PAMfail_odquws_odquwns in
theorem odquwns_g_not_PAMci : ¬ (odquwns (ownerInfos ℚ)).closure.PAMci :=
  not_PAMci_of_PAMfail_odquws_odquwns _ (a := 2) (b := 1) (by decide +kernel) (by decide +kernel) (by norm_num)

/-! ### (DomZeroPGR), (DomZeroCI) -/

open Examples.DomCoin in
theorem not_DomZeroPGR_of_DomCoin (R : RF ℚ) (hv : R.Rb Sg ag T ε G o = 1) : ¬ R.DomZeroPGR := by
  intro h
  have := h Sg ag T wf ε G pgr σ (fun H hH hne => by
    rw [(Finset.Nonempty.subset_singleton_iff hne).1 hH]; exact dom) o o_outcome o_follows
  rw [hv] at this
  norm_num at this

open Examples.DomCoin in
theorem odrspuw_not_DomZeroPGR : ¬ (odrspuw (ownerInfos ℚ)).DomZeroPGR :=
  not_DomZeroPGR_of_DomCoin _ (by decide +kernel)
open Examples.DomCoin in
theorem odrsuw_o_not_DomZeroPGR : ¬ (odrsuw_o (K := ℚ)).DomZeroPGR := not_DomZeroPGR_of_DomCoin _ (by decide +kernel)
open Examples.DomCoin in
theorem odrsuw_l_not_DomZeroPGR : ¬ (odrsuw_l (K := ℚ)).DomZeroPGR := not_DomZeroPGR_of_DomCoin _ (by decide +kernel)
open Examples.DomCoin in
theorem odrspuw_t_not_DomZeroPGR : ¬ (odrspuw_t ℚ).DomZeroPGR := not_DomZeroPGR_of_DomCoin _ (by decide +kernel)
open Examples.DomCoin in
theorem odrspuw_tm_not_DomZeroPGR : ¬ (odrspuw_tm ℚ).DomZeroPGR :=
  not_DomZeroPGR_of_DomCoin _ (odrspuw_tm_Rb_eq_of wf (by decide +kernel) (by decide +kernel))

open Examples.ZeroReach in
theorem odqsuw_not_DomZeroCI : ¬ (odqsuw (ownerInfos ℚ)).DomZeroCI := not_DomZeroCI_L _ (by decide +kernel)
open Examples.ZeroReach in
theorem odqsuw_g_not_DomZeroCI : ¬ (odqsuw (ownerInfos ℚ)).closure.DomZeroCI :=
  not_DomZeroCI_L _ (by decide +kernel)

/-! ### (GA), (GSA) -/

section o2
open Examples.O2

theorem not_GA_of_O2Con (R : RF ℚ) (h1 : R.Rb Sg ag Examples.O2Con.T ε ({0} ∪ {1}) Examples.O2Con.o = 1)
    (h2 : R.Rb Sg ag Examples.O2Con.T ε {0} Examples.O2Con.o = 1)
    (h3 : R.Rb Sg ag Examples.O2Con.T ε {1} Examples.O2Con.o = 1) : ¬ R.GA := by
  intro h
  have := (h Sg ag Examples.O2Con.T Examples.O2Con.wf ε {0} {1} (by decide) Examples.O2Con.o).1
  rw [h1, h2, h3] at this
  norm_num at this

theorem odqsuw_not_GA : ¬ (odqsuw (ownerInfos ℚ)).GA :=
  not_GA_of_O2Con _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem odrspuw_not_GA : ¬ (odrspuw (ownerInfos ℚ)).GA :=
  not_GA_of_O2Con _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem odrsuw_ck_not_GA : ¬ (odrsuw_ck (K := ℚ)).GA :=
  not_GA_of_O2Con _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem odrspuw_t_not_GA : ¬ (odrspuw_t ℚ).GA :=
  not_GA_of_O2Con _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem odrsuw_xky_not_GA : ¬ (odrsuw_xky ℚ).GA :=
  not_GA_of_O2Con _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem quwods_g_not_GA : ¬ (quwods (ownerInfos ℚ)).closure.GA :=
  not_GA_of_O2Con _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem odquws_g_not_GA : ¬ (odquws (ownerInfos ℚ)).closure.GA :=
  not_GA_of_O2Con _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem odquwns_g_not_GA : ¬ (odquwns (ownerInfos ℚ)).closure.GA :=
  not_GA_of_O2Con _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem odqsuw_g_not_GA : ¬ (odqsuw (ownerInfos ℚ)).closure.GA :=
  not_GA_of_O2Con _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem odrspuw_tm_not_GA : ¬ (odrspuw_tm ℚ).GA :=
  not_GA_of_O2Con _ (odrspuw_tm_Rb_eq_of Examples.O2Con.wf (v := 1) (by decide +kernel) (by decide +kernel))
    (odrspuw_tm_Rb_eq_of Examples.O2Con.wf (v := 1) (by decide +kernel) (by decide +kernel))
    (odrspuw_tm_Rb_eq_of Examples.O2Con.wf (v := 1) (by decide +kernel) (by decide +kernel))

theorem quwods_g_not_GSA : ¬ (quwods (ownerInfos ℚ)).closure.GSA := by
  intro h
  have := (h Sg ag Examples.O2Dis.T Examples.O2Dis.wf ε {0} {1} Examples.O2Dis.o).1
  have e1 : (quwods (ownerInfos ℚ)).closure.Rb Sg ag Examples.O2Dis.T ε ({0} ∪ {1}) Examples.O2Dis.o = 1 := by
    decide +kernel
  have e2 : (quwods (ownerInfos ℚ)).closure.Rb Sg ag Examples.O2Dis.T ε {0} Examples.O2Dis.o = 0 := by
    decide +kernel
  have e3 : (quwods (ownerInfos ℚ)).closure.Rb Sg ag Examples.O2Dis.T ε {1} Examples.O2Dis.o = 0 := by
    decide +kernel
  rw [e1, e2, e3] at this
  norm_num at this

theorem odquwns_g_not_GSA : ¬ (odquwns (ownerInfos ℚ)).closure.GSA := by
  intro h
  have := (h Sg2 ag2 Examples.O2Neg.T Examples.O2Neg.wf ε {0} {1} Examples.O2Neg.o).1
  have e1 : (odquwns (ownerInfos ℚ)).closure.Rb Sg2 ag2 Examples.O2Neg.T ε ({0} ∪ {1}) Examples.O2Neg.o = 1 := by
    decide +kernel
  have e2 : (odquwns (ownerInfos ℚ)).closure.Rb Sg2 ag2 Examples.O2Neg.T ε {0} Examples.O2Neg.o = 0 := by
    decide +kernel
  have e3 : (odquwns (ownerInfos ℚ)).closure.Rb Sg2 ag2 Examples.O2Neg.T ε {1} Examples.O2Neg.o = 0 := by
    decide +kernel
  rw [e1, e2, e3] at this
  norm_num at this

end o2

/-! ### (IZPn) -/

open Examples.Fig9 in
theorem not_IZPn_of_Fig9_b (R : RF ℚ) (h : R.Rb Sg ag Tz' ε {0} qo ≠ R.Rb Sg ag Tz ε {0} (hz.back IZP.bk qo)) :
    ¬ R.IZPn := fun hax => h ((hax Sg ag wfz wfz' hz ε {0} (by decide +kernel) qo).1 rfl)

open Examples.Fig9 in
theorem not_IZPn_of_Fig9_f (R : RF ℚ) (h : R.Rf Sg ag Tz' ε {0} qd ≠ R.Rf Sg ag Tz ε {0} (hz.back IZP.bk qd)) :
    ¬ R.IZPn := fun hax => h ((hax Sg ag wfz wfz' hz ε {0} (by decide +kernel) qd).2 rfl)

theorem odqsuw_not_IZPn_z : ¬ (odqsuw (ownerInfos ℚ)).IZPn := not_IZPn_of_Fig9_b _ (by decide +kernel)
theorem odquws_g_not_IZPn : ¬ (odquws (ownerInfos ℚ)).closure.IZPn := not_IZPn_of_Fig9_b _ (by decide +kernel)
theorem odqsuw_g_not_IZPn : ¬ (odqsuw (ownerInfos ℚ)).closure.IZPn := not_IZPn_of_Fig9_b _ (by decide +kernel)
theorem odquwns_g_not_IZPn : ¬ (odquwns (ownerInfos ℚ)).closure.IZPn := not_IZPn_of_Fig9_f _ (by decide +kernel)
theorem odqsuw_not_IZP_z : ¬ (odqsuw (ownerInfos ℚ)).IZP := fun h => odqsuw_not_IZPn_z (RF.IZPn_of_IZP _ h)

/-! ### (CALb) -/

theorem odrsuw_ck_not_CALb : ¬ (odrsuw_ck (K := ℚ)).CALb := Examples.CalbAmb.not_CALb _ (by decide +kernel)
theorem odrsuw_xky_not_CALb : ¬ (odrsuw_xky ℚ).CALb := Examples.CalbAmb.not_CALb _ (by decide +kernel)
theorem quwods_g_not_CALb : ¬ (quwods (ownerInfos ℚ)).closure.CALb := Examples.CalbAmb.not_CALb _ (by decide +kernel)
theorem odquwns_g_not_CALb : ¬ (odquwns (ownerInfos ℚ)).closure.CALb := Examples.CalbAmb.not_CALb _ (by decide +kernel)

/-! ### (ICT) -/

open Examples.ICTfail in
theorem not_ICT_of_ICTfail (R : RF ℚ)
    (hv : R.Rf _ Examples.IATfail.ag T' ε {()} c0 ≠ R.Rf _ Examples.IATfail.ag T ε {()} (h.back ICTdec.bk c0)) :
    ¬ R.ICT := fun hax =>
  hv ((hax Examples.IATfail.Sg0 (.fin 0) (.fin 1) Examples.IATfail.ag wf wf' h ε {()} count
    admissible c0).2 rfl)

open Examples.SweepICT in
theorem not_ICT_of_SweepICT (R : RF ℚ)
    (hv : R.Rb _ ag T' Examples.ICTfail.ε {()} cB1 ≠ R.Rb _ ag T Examples.ICTfail.ε {()} (h.back ICTdec.bk cB1)) :
    ¬ R.ICT := fun hax =>
  hv ((hax Examples.IATfail.Sg0 (.fin 0) (.fin 1) ag wf wf' h Examples.ICTfail.ε {()}
    count admissible cB1).1 rfl)

theorem odqsuw_not_ICT : ¬ (odqsuw (ownerInfos ℚ)).ICT := not_ICT_of_ICTfail _ (by decide +kernel)
set_option maxHeartbeats 2000000 in
theorem odrsuw_l_not_ICT : ¬ (odrsuw_l (K := ℚ)).ICT := not_ICT_of_ICTfail _ (by decide +kernel)
theorem odrsuw_ck_not_ICT : ¬ (odrsuw_ck (K := ℚ)).ICT := not_ICT_of_ICTfail _ (by decide +kernel)
theorem odrsuw_xky_not_ICT : ¬ (odrsuw_xky ℚ).ICT := not_ICT_of_ICTfail _ (by decide +kernel)
theorem odquws_g_not_ICT : ¬ (odquws (ownerInfos ℚ)).closure.ICT := not_ICT_of_ICTfail _ (by decide +kernel)
theorem odqsuw_g_not_ICT : ¬ (odqsuw (ownerInfos ℚ)).closure.ICT := not_ICT_of_ICTfail _ (by decide +kernel)
theorem odquwns_g_not_ICT : ¬ (odquwns (ownerInfos ℚ)).closure.ICT := not_ICT_of_SweepICT _ (by decide +kernel)

/-! ### (IGC⁻) -/

open Examples.IGCm_odrsuw_g in
theorem not_IGCminus_of_IGCm_odrsuw_g (R : RF ℚ)
    (hv : R.Rb Sg agM T ε Finset.univ o2 ≠ R.Rb Sg ag T ε Finset.univ o2) : ¬ R.IGCminus := fun h =>
  hv (h Sg ag T wfT ε Finset.univ 0 1 (Finset.mem_univ _) (Finset.mem_univ _) T_noNesting o2).1

theorem quwods_g_not_IGCminus : ¬ (quwods (ownerInfos ℚ)).closure.IGCminus :=
  not_IGCminus_of_IGCm_odrsuw_g _ (by decide +kernel)
theorem odquws_g_not_IGCminus : ¬ (odquws (ownerInfos ℚ)).closure.IGCminus :=
  not_IGCminus_of_IGCm_odrsuw_g _ (by decide +kernel)
theorem odquwns_g_not_IGCminus : ¬ (odquwns (ownerInfos ℚ)).closure.IGCminus :=
  not_IGCminus_of_IGCm_odrsuw_g _ (by decide +kernel)
theorem odqsuw_g_not_IGCminus : ¬ (odqsuw (ownerInfos ℚ)).closure.IGCminus :=
  not_IGCminus_of_IGCm_odrsuw_g _ (by decide +kernel)

/-! ### (OwnOnly) -/

open GSMlimit Examples RF.ShootIAT in
theorem not_OwnOnly_of_V (R : RF K)
    (hv : R.Rb S'' ag'' V ε' Finset.univ o1 ≠ R.Rb S'' agM V ε' Finset.univ o1) : ¬ R.OwnOnly :=
  fun h => hv (h S'' ag'' agM V ε' Finset.univ Finset.univ (fun _ => by simp) o1).1

open GSMlimit Examples RF.ShootIAT in
theorem odrsuw_ck_not_OwnOnly : ¬ (odrsuw_ck (K := ℚ)).OwnOnly := not_OwnOnly_of_V _ (by decide +kernel)
open GSMlimit Examples RF.ShootIAT in
theorem odrspuw_t_not_OwnOnly : ¬ (odrspuw_t ℚ).OwnOnly := not_OwnOnly_of_V _ (by decide +kernel)
open GSMlimit Examples RF.ShootIAT in
theorem odrsuw_xky_not_OwnOnly : ¬ (odrsuw_xky ℚ).OwnOnly := not_OwnOnly_of_V _ (by decide +kernel)
open GSMlimit Examples RF.ShootIAT in
theorem odrspuw_tm_not_OwnOnly : ¬ (odrspuw_tm ℚ).OwnOnly := not_OwnOnly_of_V _ (by
  rw [odrspuw_tm_Rb_eq_of wfV (v := 1) (by decide +kernel) (by decide +kernel),
    odrspuw_tm_Rb_eq_of wfV (v := 0) (by decide +kernel) (by decide +kernel)]
  norm_num)

end Responsibility
