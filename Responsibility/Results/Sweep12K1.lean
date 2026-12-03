import Responsibility.Results.Sweep12A
import Responsibility.Results.GapsBGSA
import Responsibility.Results.SweepPAM
import Responsibility.Results.ClaimsDCap
import Responsibility.Results.B6nrv

/-!
# Sweep, round 3: existing witnesses evaluated on further variants (kernel computations)

* (GSA), (GA): `Examples.GSAfail` (`1`, `0`, `2`) for the interiors 6^o, 6^l;
  `Examples.GSAcoin` (`1/2`, `0`, `1`, capped to `1/2`, `0`, `1`) for the capped bases eodpsuw.v,
  eodksuw.v.
* (FCS): `Examples.FCSfail'` (`1` against `0`) for eodpsuw.v, eodksuw.v, 6^o, 6^l, odrsuw.ck,
  odrsuw.xky.
* (IOA): `Examples.Fig9` (`2/3 → 1`) for variant 5, 5^c, odrspuw, odrsuw.ck, odrspuw.t,
  odrsuw.xky and (forward values are odrsuw.t's) odrspuw.tm.
* (Loc): the zero-reach tree for odrsuw.g, odrsuw.i, 6^o, 6^l, odrsuw.ck, odrsuw.xky, eodpsuw.v,
  eodksuw.v.
* (PAMn), hence (PAM): `Examples.PAMfail_lbods` (`1 → 3/2`, capped `0 → 1/2`) for variant 5, 5^c,
  2^c, 3^c, 4^c, odrsuw.ck, odrspuw.t, odrsuw.xky, eodpsuw.v, eodksuw.v and (sandwiched between
  odrspuw.t and odrsuw.t, which agree there) odrspuw.tm.  **The prototype's p✓ for (PAM) of
  variant 5, 5^c and odrspuw.tm is wrong.**
-/

namespace Responsibility



open RF

/-! ### (GSA), (GA) -/

open Examples.GSAfail in
theorem odrsuw_o_not_GSA : ¬ (odrsuw_o (K := ℚ)).GSA :=
  not_GSA_of_values _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
open Examples.GSAfail in
theorem odrsuw_o_not_GA : ¬ (odrsuw_o (K := ℚ)).GA :=
  not_GA_of_values _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 2000000 in
open Examples.GSAfail in
theorem odrsuw_l_not_GSA : ¬ (odrsuw_l (K := ℚ)).GSA :=
  not_GSA_of_values _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 2000000 in
open Examples.GSAfail in
theorem odrsuw_l_not_GA : ¬ (odrsuw_l (K := ℚ)).GA :=
  not_GA_of_values _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

open Examples.GSAcoin in
theorem eodpsuw_v_not_GSA : ¬ (eodpsuw_v ℚ).GSA :=
  not_GSA_cap _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
open Examples.GSAcoin in
theorem eodksuw_v_not_GSA : ¬ (eodksuw_v ℚ).GSA :=
  not_GSA_cap _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-! ### (FCS) -/

open Examples.FCSfail' in
theorem eodpsuw_v_not_FCS : ¬ (eodpsuw_v ℚ).FCS := not_FCS_of_values _ (by decide +kernel) (by decide +kernel)
open Examples.FCSfail' in
theorem eodksuw_v_not_FCS : ¬ (eodksuw_v ℚ).FCS := not_FCS_of_values _ (by decide +kernel) (by decide +kernel)
open Examples.FCSfail' in
theorem odrsuw_o_not_FCS : ¬ (odrsuw_o (K := ℚ)).FCS := not_FCS_of_values _ (by decide +kernel) (by decide +kernel)
open Examples.FCSfail' in
theorem odrsuw_l_not_FCS : ¬ (odrsuw_l (K := ℚ)).FCS := not_FCS_of_values _ (by decide +kernel) (by decide +kernel)
open Examples.FCSfail' in
theorem odrsuw_ck_not_FCS : ¬ (odrsuw_ck (K := ℚ)).FCS := not_FCS_of_values _ (by decide +kernel) (by decide +kernel)
open Examples.FCSfail' in
theorem odrsuw_xky_not_FCS : ¬ (odrsuw_xky ℚ).FCS := not_FCS_of_values _ (by decide +kernel) (by decide +kernel)

/-! ### (IOA) -/

open Examples.Fig9 in
/-- forward responsibility `2/3` before and `1` after turning the outsider's first node into an
ambiguity node violates (IOA) (the argument of `not_IOA_of_values`, `Results/GapsA4.lean`) -/
theorem not_IOA_of_Fig9 (R : RF ℚ) (h1 : R.Rf Sg ag To' ε {1} .here = 1)
    (h2 : R.Rf Sg ag To ε {1} (ho.back IOA.bk .here) = 2/3) : ¬ R.IOA := by
  intro hax
  have := (hax Sg ag wfo wfo' ho ε {1} hcond .here).2 rfl
  rw [h1, h2] at this
  norm_num at this

open Examples.Fig9 in
theorem odqsuw_not_IOA : ¬ (odqsuw (ownerInfos ℚ)).IOA := not_IOA_of_Fig9 _ (by decide +kernel) (by decide +kernel)
open Examples.Fig9 in
theorem odqsuw_g_not_IOA : ¬ (odqsuw (ownerInfos ℚ)).closure.IOA :=
  not_IOA_of_Fig9 _ (by decide +kernel) (by decide +kernel)
open Examples.Fig9 in
theorem odrspuw_not_IOA : ¬ (odrspuw (ownerInfos ℚ)).IOA :=
  not_IOA_of_Fig9 _ (by decide +kernel) (by decide +kernel)
open Examples.Fig9 in
theorem odrsuw_ck_not_IOA : ¬ (odrsuw_ck (K := ℚ)).IOA := not_IOA_of_Fig9 _ (by decide +kernel) (by decide +kernel)
open Examples.Fig9 in
theorem odrspuw_t_not_IOA : ¬ (odrspuw_t ℚ).IOA := not_IOA_of_Fig9 _ (by decide +kernel) (by decide +kernel)
open Examples.Fig9 in
theorem odrsuw_xky_not_IOA : ¬ (odrsuw_xky ℚ).IOA := not_IOA_of_Fig9 _ (by decide +kernel) (by decide +kernel)
open Examples.Fig9 in
theorem odrspuw_tm_not_IOA : ¬ (odrspuw_tm ℚ).IOA := not_IOA_of_Fig9 _
  ((odrspuw_tm_Rf_eq wfo').trans (by decide +kernel)) ((odrspuw_tm_Rf_eq wfo).trans (by decide +kernel))

/-! ### (Loc) -/

open Examples Examples.ZeroReach in
theorem odrsuw_g_not_Loc : ¬ (odrsuw_g (ownerInfos ℚ)).Loc := not_Loc_of_zeroReach _ (by decide +kernel)
open Examples Examples.ZeroReach in
theorem odrsuw_i_not_Loc : ¬ (odrsuw_i ℚ).Loc := not_Loc_of_zeroReach _ (by decide +kernel)
open Examples Examples.ZeroReach in
theorem odrsuw_o_not_Loc : ¬ (odrsuw_o (K := ℚ)).Loc := not_Loc_of_zeroReach _ (by decide +kernel)
open Examples Examples.ZeroReach in
theorem odrsuw_l_not_Loc : ¬ (odrsuw_l (K := ℚ)).Loc := not_Loc_of_zeroReach _ (by decide +kernel)
open Examples Examples.ZeroReach in
theorem odrsuw_ck_not_Loc : ¬ (odrsuw_ck (K := ℚ)).Loc := not_Loc_of_zeroReach _ (by decide +kernel)
open Examples Examples.ZeroReach in
theorem odrsuw_xky_not_Loc : ¬ (odrsuw_xky ℚ).Loc := not_Loc_of_zeroReach _ (by decide +kernel)
open Examples Examples.ZeroReach in
theorem eodpsuw_v_not_Loc : ¬ (eodpsuw_v ℚ).Loc := not_Loc_of_zeroReach _ (by decide +kernel)
open Examples Examples.ZeroReach in
theorem eodksuw_v_not_Loc : ¬ (eodksuw_v ℚ).Loc := not_Loc_of_zeroReach _ (by decide +kernel)

/-! ### (PAMn) and (PAM) on `Examples.PAMfail_lbods` -/

open Examples.PAMfail_lbods in
/-- a strict increase on variant 1's (PAM) tree violates (PAMn) -/
theorem not_PAMn'_of_PAMfail_lbods (R : RF ℚ) {a b : ℚ} (h1 : R.Rb _ ag' T' ε {()} (q.append r) = a)
    (h2 : R.Rb Sg ag T ε {()} (h.back CAM.bk (q.append r)) = b) (hab : b < a) : ¬ R.PAMn' := by
  intro hax
  have h1' := hax Sg (.fin 0) ag 1 wf wf' h ε {()} q hlab hloc (Finset.mem_singleton_self _) rfl
    condPAMn' r hr
  rw [h1, h2] at h1'
  exact absurd h1' (not_le.2 hab)

open Examples.PAMfail_lbods in
theorem odqsuw_not_PAMn' : ¬ (odqsuw (ownerInfos ℚ)).PAMn' :=
  not_PAMn'_of_PAMfail_lbods _ (a := 3/2) (b := 1) (by decide +kernel) (by decide +kernel) (by norm_num)
open Examples.PAMfail_lbods in
theorem odqsuw_g_not_PAMn' : ¬ (odqsuw (ownerInfos ℚ)).closure.PAMn' :=
  not_PAMn'_of_PAMfail_lbods _ (a := 3/2) (b := 1) (by decide +kernel) (by decide +kernel) (by norm_num)
open Examples.PAMfail_lbods in
theorem quwods_g_not_PAMn' : ¬ (quwods (ownerInfos ℚ)).closure.PAMn' :=
  not_PAMn'_of_PAMfail_lbods _ (a := 1/2) (b := 0) (by decide +kernel) (by decide +kernel) (by norm_num)
open Examples.PAMfail_lbods in
theorem odquws_g_not_PAMn' : ¬ (odquws (ownerInfos ℚ)).closure.PAMn' :=
  not_PAMn'_of_PAMfail_lbods _ (a := 3/2) (b := 1) (by decide +kernel) (by decide +kernel) (by norm_num)
open Examples.PAMfail_lbods in
theorem odquwns_g_not_PAMn' : ¬ (odquwns (ownerInfos ℚ)).closure.PAMn' :=
  not_PAMn'_of_PAMfail_lbods _ (a := 1/2) (b := 0) (by decide +kernel) (by decide +kernel) (by norm_num)
open Examples.PAMfail_lbods in
theorem odrsuw_ck_not_PAMn' : ¬ (odrsuw_ck (K := ℚ)).PAMn' :=
  not_PAMn'_of_PAMfail_lbods _ (a := 3/2) (b := 1) (by decide +kernel) (by decide +kernel) (by norm_num)
open Examples.PAMfail_lbods in
theorem odrspuw_t_not_PAMn' : ¬ (odrspuw_t ℚ).PAMn' :=
  not_PAMn'_of_PAMfail_lbods _ (a := 3/2) (b := 1) (by decide +kernel) (by decide +kernel) (by norm_num)
open Examples.PAMfail_lbods in
theorem odrsuw_xky_not_PAMn' : ¬ (odrsuw_xky ℚ).PAMn' :=
  not_PAMn'_of_PAMfail_lbods _ (a := 3/2) (b := 1) (by decide +kernel) (by decide +kernel) (by norm_num)
open Examples.PAMfail_lbods in
theorem eodpsuw_v_not_PAMn' : ¬ (eodpsuw_v ℚ).PAMn' :=
  not_PAMn'_of_PAMfail_lbods _ (a := 1/2) (b := 0) (by decide +kernel) (by decide +kernel) (by norm_num)
open Examples.PAMfail_lbods in
theorem eodksuw_v_not_PAMn' : ¬ (eodksuw_v ℚ).PAMn' :=
  not_PAMn'_of_PAMfail_lbods _ (a := 1/2) (b := 0) (by decide +kernel) (by decide +kernel) (by norm_num)
open Examples.PAMfail_lbods in
/-- odrspuw.tm lies between odrspuw.t and odrsuw.t, which agree on both values -/
theorem odrspuw_tm_not_PAMn' : ¬ (odrspuw_tm ℚ).PAMn' :=
  not_PAMn'_of_PAMfail_lbods _ (a := 3/2) (b := 1)
    (odrspuw_tm_Rb_eq_of wf' (by decide +kernel) (by decide +kernel))
    (odrspuw_tm_Rb_eq_of wf (by decide +kernel) (by decide +kernel)) (by norm_num)

theorem odqsuw_not_PAM : ¬ (odqsuw (ownerInfos ℚ)).PAM := fun h => odqsuw_not_PAMn' (RF.PAMn'_of_PAM _ h)
theorem odqsuw_g_not_PAM : ¬ (odqsuw (ownerInfos ℚ)).closure.PAM := fun h => odqsuw_g_not_PAMn' (RF.PAMn'_of_PAM _ h)
theorem odrspuw_t_not_PAM : ¬ (odrspuw_t ℚ).PAM := fun h => odrspuw_t_not_PAMn' (RF.PAMn'_of_PAM _ h)
theorem odrspuw_tm_not_PAM : ¬ (odrspuw_tm ℚ).PAM := fun h => odrspuw_tm_not_PAMn' (RF.PAMn'_of_PAM _ h)
theorem odrsuw_ck_not_PAM : ¬ (odrsuw_ck (K := ℚ)).PAM := fun h => odrsuw_ck_not_PAMn' (RF.PAMn'_of_PAM _ h)
theorem odrsuw_xky_not_PAM : ¬ (odrsuw_xky ℚ).PAM := fun h => odrsuw_xky_not_PAMn' (RF.PAMn'_of_PAM _ h)
theorem eodpsuw_v_not_PAM : ¬ (eodpsuw_v ℚ).PAM := fun h => eodpsuw_v_not_PAMn' (RF.PAMn'_of_PAM _ h)

end Responsibility
