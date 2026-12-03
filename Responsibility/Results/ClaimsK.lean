import Responsibility.Results.ConsistencyK
import Responsibility.Results.RecallJFR
import Responsibility.Results.ASM
import Responsibility.Results.NSRatom
import Responsibility.Results.JFR
import Responsibility.Results.Claims12Misc
import Responsibility.Results.GapsA3
import Responsibility.Results.NRVSumInst
import Responsibility.Results.AtomMax
import Responsibility.Results.Open2Calb
import Responsibility.Results.ClaimsEAMF
import Responsibility.Results.PastWeightedAMFatom
import Responsibility.Results.WeightedInvAMF
import Responsibility.Results.NoPContAMF
import Responsibility.Results.PContNegK
import Responsibility.Results.IND_odrsuw_t

/-!
# Cited claims over every ordered field that need the lifted example axioms

The statements below were stated over `ℚ` in their original files (`GapsA3`, `Claims12Misc`,
`ASM`, `NSRatom`, `JFR`, `RecallJFR`) because one ingredient, a value at an example tree, was
only computed over `ℚ`.  Those ingredients are now available over every linearly ordered
field `K` by the cast transport (`Results/LiftK.lean`: (Norm), (CFR), (MFR), (JFR) and the
rational counterexamples; `eodpsuw_isCast` …), so the claims are stated here, under their
original names, for every `K`.
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Examples Examples.ZeroReach in
/-- **The trade-off for eodpsuw.t.**  eodpsuw.t has every hypothesis of
`no_PContJ_IZPn_LocPos_Norm` except (PContJ): (IZPn), (IOAci), (FIU), (AMFn), (ISTna), (MBF),
(NSRdom), (LocPos), (Norm), (Reindex), (Anon), (ULI); by that theorem it fails (PContJ). -/
theorem eodpsuw_t_trade_off :
    (eodpsuw_t K).IZPn ∧ (eodpsuw_t K).IOAci ∧ (eodpsuw_t K).FIU ∧ (eodpsuw_t K).AMFn ∧ (eodpsuw_t K).ISTna ∧ (eodpsuw_t K).MBF ∧
      (eodpsuw_t K).NSRdom ∧ (eodpsuw_t K).LocPos ∧ (eodpsuw_t K).Norm ∧ (eodpsuw_t K).Reindex ∧ (eodpsuw_t K).Anon ∧
      (eodpsuw_t K).ULI ∧ ¬ (eodpsuw_t K).PContJ := by
  have hA : (eodpsuw_t K).AMFn := RF.atomClosure_AMFn _ eodpsuw_AMF
  have hS : (eodpsuw_t K).ISTna := RF.ISTna_of_ISTout _ eodpsuw_t_ISTout
  exact ⟨eodpsuw_t_IZPn, eodpsuw_t_IOAci, eodpsuw_t_FIU, hA, hS, eodpsuw_t_MBF, eodpsuw_t_NSRdom, eodpsuw_t_LocPos, eodpsuw_t_Norm_K,
    eodpsuw_t_Reindex, eodpsuw_t_Anon, eodpsuw_t_ULI, fun hP => no_PContJ_IZPn_LocPos_Norm (eodpsuw_t K) hP eodpsuw_t_IZPn
      eodpsuw_t_IOAci eodpsuw_t_FIU hA hS eodpsuw_t_MBF eodpsuw_t_NSRdom eodpsuw_t_LocPos eodpsuw_t_Norm_K eodpsuw_t_Reindex eodpsuw_t_Anon
      eodpsuw_t_ULI⟩

/-- **(S13) the contrast**: best case throughout (lbods) loses (CFR), (MFR); worst case
throughout (quwods) loses (MFR); per-scenario comparison (eodpsuw.t) has (CFR), (MFR), (IOAci);
lbods has (IOAci) as well -/
theorem scenario_contrast : ¬ (lbods K).CFR ∧ ¬ (lbods K).MFR ∧ ¬ (quwods (ownerInfos K)).MFR ∧
    (eodpsuw_t K).CFR ∧ (eodpsuw_t K).MFR ∧ (eodpsuw_t K).IOAci ∧ (lbods K).IOAci :=
  ⟨lbods_not_CFR_K, lbods_not_MFR_K, quwods_not_MFR_K, eodpsuw_t_CFR_K, eodpsuw_t_MFR_K, eodpsuw_t_IOAci, lbods_IOAci⟩

/-- `odrsuw_t` has the load-and-shoot chain, over every ordered field -/
theorem odrsuw_t_chain_K : (odrsuw_t K).Chain :=
  ⟨odrsuw_t_OCon, odrsuw_t_Relabel, odrsuw_t_IATdec, odrsuw_t_CFR_K, odrsuw_t_Anon, odrsuw_t_ULI, odrsuw_t_IOAci⟩

/-- the chain, (GSM), (IGC⁻) and (NSR) version (b) are consistent: the atom closure of
variant 6 has all four.  (With full (IGC) in place of (IGC⁻) they are inconsistent,
`no_chain_GSM_IGC_NSRdom`.) -/
theorem odrsuw_t_chain_GSM_IGCminus_NSRdom :
    (odrsuw_t K).Chain ∧ (odrsuw_t K).GSM ∧ (odrsuw_t K).IGCminus ∧ (odrsuw_t K).NSRdom :=
  ⟨odrsuw_t_chain_K, odrsuw_t_GSM, odrsuw_t_IGCminus, odrsuw_t_NSRdom⟩

/-- odrsuw.t: the chain, (GSM), (IGC⁻), (ASM), (IND), (NSR) version (b) -/
theorem odrsuw_t_chain_GSM_IGCminus_ASM_IND_NSRdom :
    (odrsuw_t K).Chain ∧ (odrsuw_t K).GSM ∧ (odrsuw_t K).IGCminus ∧ (odrsuw_t K).ASM ∧ (odrsuw_t K).IND ∧
      (odrsuw_t K).NSRdom :=
  ⟨odrsuw_t_chain_K, odrsuw_t_GSM, odrsuw_t_IGCminus, odrsuw_t_ASM, odrsuw_t_IND, odrsuw_t_NSRdom⟩

/-- (JFR) is consistent with the chain, (GSM), (IGC⁻), (ASM), (IND) and (NSR) version (b):
`min(odrsuw.t, 1)` has all of them -/
theorem odrsuw_tv_chain_GSM_IGCminus_ASM_IND_NSRdom_JFR :
    (odrsuw_tv K).Chain ∧ (odrsuw_tv K).GSM ∧ (odrsuw_tv K).IGCminus ∧ (odrsuw_tv K).ASM ∧
      (odrsuw_tv K).IND ∧ (odrsuw_tv K).NSRdom ∧ (odrsuw_tv K).JFR :=
  ⟨(odrsuw_t K).map_Chain (fun x : K => min x 1) RF.cap_one odrsuw_t_chain_K, odrsuw_tv_GSM,
    odrsuw_tv_IGCminus, odrsuw_tv_ASM, odrsuw_tv_IND, odrsuw_tv_NSRdom, odrsuw_tv_JFR_K⟩

/-! ### (NRVΣ) failures of quwods inherited from (NRV) -/

theorem quwods_not_NRVSumEx : ¬ (quwods (ownerInfos K)).NRVSumEx :=
  not_NRVSumEx_of_not_NRV _ quwods_not_NRV_K
theorem quwods_not_NRV1 : ¬ (quwods (ownerInfos K)).NRV1 := not_NRV1_of_not_NRV _ quwods_not_NRV_K

/-! ### odrsuw.mn (`odrsuw_ck`): the chain, (GSM), (IGC⁻), (IND), (NUR), (UFR) over every field -/

/-- the chain, (GSM), (IGC⁻), (IND), (NUR) and (UFR) are consistent: the atom maximum of the
corrected variant 6 has all of them, over every ordered field.  With full (IGC) in place of
(IGC⁻) they are inconsistent (`no_GSM_IGC_IND_UFR_NUR`). -/
theorem odrsuw_ck_chain_GSM_IGCminus_IND_NUR_UFR :
    (odrsuw_ck.Chain (K := K)) ∧ (odrsuw_ck.GSM (K := K)) ∧ (odrsuw_ck.IGCminus (K := K)) ∧
      (odrsuw_ck.IND (K := K)) ∧ (odrsuw_ck.NUR (K := K)) ∧ (odrsuw_ck.UFR (K := K)) :=
  ⟨⟨odrsuw_ck_IsoInv.OCon, odrsuw_ck_IsoInv.Relabel, RF.atomMax_IATdec _ (RF.nurCorrect_IATdec _ odrsuw_IATdec),
      (RF.atomMax_CFR_iff _ (RF.nurCorrect_OwnOnly _ odrsuw_ownOnly) odrsuw_c_tame).2 odrsuw_c_CFR_K,
      RF.atomMax_Anon _ (RF.nurCorrect_OwnOnly _ odrsuw_ownOnly), odrsuw_ck_IsoInv.ULI,
      RF.atomMax_IOAci _ (RF.nurCorrect_IOAci _ odrsuw_IOAci)⟩,
    odrsuw_ck_GSM, odrsuw_ck_IGCminus, odrsuw_ck_IND, odrsuw_ck_NUR, odrsuw_ck_UFR_K⟩

/-! ### (CALb) fails for variants 1, 2, 4, over every ordered field

The witness `Examples.CalbAmb.T` has no chance node; it is read in `K` as `T.mapP (Rat.castHom K)`
(the same tree), and the values are cast from the kernel computations over `ℚ`. -/

namespace Examples.CalbAmb

open GTree.SameShape

theorem wlike_cast (τ : Profile Sg) (b : Fin 2) (r : Res (child b)) :
    wlike ε τ ((child b).mapP (Rat.castHom K)) ((ofMapP _ (child b)).resFwd r) =
      ((wlike ε τ (child b) r : ℚ) : K) := by
  rw [ForwardF.wlike_eq_like ag {()} ε τ, ForwardF.wlike_eq_like ag {()} ε τ]
  exact like_isMap ag {()} ε (Rat.castHom K) τ τ (ofMapP _ (child b)) (ofMapP_isMap _ _) r

theorem calbVal_K : (pmax fun τ : Profile Sg => rmax (T.mapP (Rat.castHom K)) fun r =>
    wlike ε τ ((child 0).mapP (Rat.castHom K)) (r 0) -
      lmin (fun b => wlike ε τ ((child b).mapP (Rat.castHom K)) (r b)) (Sg.act 0).elems) = 1 := by
  have hm : Monotone (Rat.castHom K) := castQ_monotone
  have e : ∀ τ : Profile Sg, (rmax (T.mapP (Rat.castHom K)) fun r =>
      wlike ε τ ((child 0).mapP (Rat.castHom K)) (r 0) -
        lmin (fun b => wlike ε τ ((child b).mapP (Rat.castHom K)) (r b)) (Sg.act 0).elems) =
      Rat.castHom K (rmax T fun r => wlike ε τ (child 0) (r 0) -
        lmin (fun b => wlike ε τ (child b) (r b)) (Sg.act 0).elems) := by
    intro τ
    rw [rmax_resFwd (ofMapP _ T), ← rmax_map hm (map_zero _)]
    refine lmax_congr _ fun r _ => ?_
    show wlike ε τ ((child 0).mapP (Rat.castHom K)) ((ofMapP _ (child 0)).resFwd (r 0)) -
        lmin (fun b => wlike ε τ ((child b).mapP (Rat.castHom K)) ((ofMapP _ (child b)).resFwd (r b)))
          (Sg.act 0).elems = _
    simp only [wlike_cast]
    rw [map_sub, ← lmin_map_mono hm (map_zero _)]
    rfl
  simp only [e]
  rw [pmax_map hm (map_zero _), calbVal, map_one]

theorem not_CALb_K (R : RF K) (h0 : R.Rb Sg ag (T.mapP (Rat.castHom K)) ε {()}
    (.cons (.dec 0) ((ofMapP _ (child 0)).transport q)) = 0) : ¬ R.CALb := by
  intro hC
  have e := hC Sg ag 0 (fun b => (child b).mapP (Rat.castHom K)) ε {()}
    ((ofMapP_isMap _ T).wf (Rat.castHom K) castQ_strictMono wf) (Finset.mem_singleton_self _)
    (fun c z hz => by
      rw [show ((child c).mapP (Rat.castHom K)).decLabels = (child c).decLabels from
        (GTree.SameShape.decLabels_eq (ofMapP _ (child c)))] at hz
      exact noG c z hz) 0 ((ofMapP _ (child 0)).transport q) rfl
  have h1 : (1 : K) = 0 := calbVal_K.symm.trans (e.symm.trans h0)
  norm_num at h1

theorem cast_v {R : RF ℚ} {R' : RF K} (hc : R.IsCast (Rat.castHom K) R') (c : ℚ)
    (h : R.Rb Sg ag T ε {()} (.cons (.dec 0) q) = c) :
    R'.Rb Sg ag (T.mapP (Rat.castHom K)) ε {()} (.cons (.dec 0) ((ofMapP _ (child 0)).transport q)) =
      (c : K) := by
  have e := (hc Sg ag T _ (ofMapP _ T) (ofMapP_isMap _ T) ε {()} (.cons (.dec 0) q)).1
  rw [h] at e
  exact e

end Examples.CalbAmb

theorem lbods_not_CALb : ¬ (lbods K).CALb :=
  Examples.CalbAmb.not_CALb_K _ (by
    simpa using Examples.CalbAmb.cast_v (lbods_isCast _ castQ_strictMono) 0 Examples.CalbAmb.Rb_lbods_v)
theorem quwods_not_CALb : ¬ (quwods (ownerInfos K)).CALb :=
  Examples.CalbAmb.not_CALb_K _ (by
    simpa using Examples.CalbAmb.cast_v (quwods_isCast _ castQ_strictMono) 0 Examples.CalbAmb.Rb_quwods_v)
theorem odquwns_not_CALb : ¬ (odquwns (ownerInfos K)).CALb :=
  Examples.CalbAmb.not_CALb_K _ (by
    simpa using Examples.CalbAmb.cast_v (odquwns_isCast _ castQ_strictMono) 0 Examples.CalbAmb.Rb_odquwns_v)

/-! ### The (AMF) witnesses over every ordered field -/

open GTree.SameShape

namespace GTree.SameShape
variable {S : Sig} {O : Type} {L : Type} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
/-- shapes of three-element successor vectors -/
def sh3 {a b c : GTree S O K} {a' b' c' : GTree S O L} (ha : a.SameShape a') (hb : b.SameShape b')
    (hc : c.SameShape c') : ∀ i : Fin 3, (![a, b, c] i).SameShape (![a', b', c'] i)
  | ⟨0, _⟩ => ha
  | ⟨1, _⟩ => hb
  | ⟨2, _⟩ => hc

theorem sh3_isMap {φ : K → L} {a b c : GTree S O K} {a' b' c' : GTree S O L} {ha : a.SameShape a'}
    {hb : b.SameShape b'} {hc : c.SameShape c'} (h₁ : ha.IsMap φ) (h₂ : hb.IsMap φ)
    (h₃ : hc.IsMap φ) : ∀ i, (sh3 ha hb hc i).IsMap φ
  | ⟨0, _⟩ => h₁
  | ⟨1, _⟩ => h₂
  | ⟨2, _⟩ => h₃
end GTree.SameShape

namespace Examples.AMFatomB

def shN1 : (N1 (K := ℚ)).SameShape (N1 (K := K)) :=
  .decision 0 (sh2 (.outcome false) (.chance (.fin 1) _ _ (sh2 (.outcome true) (.outcome false))))
def shW1 : (W1 (K := ℚ)).SameShape (W1 (K := K)) := .decision 1 (sh2 shN1 (.outcome false))
def shW2 : (W2 (K := ℚ)).SameShape (W2 (K := K)) :=
  .decision 1 (sh2 (.chance (.fin 1) _ _ (sh2 (.outcome true) (.outcome false))) (.outcome true))
def shV6 : (V6 (K := ℚ)).SameShape (V6 (K := K)) :=
  .decision 2 (sh2 (.chance (.fin 1) _ _ (sh2 (.outcome true) (.outcome false))) (.outcome true))
def shN2 : (N2 (K := ℚ)).SameShape (N2 (K := K)) := .decision 0 (sh2 shV6 shW2)
def shZ : (Z (K := ℚ)).SameShape (Z (K := K)) :=
  .decision 1 (sh2 (.decision 2 (sh2 (.outcome false) (.outcome false))) (.outcome false))
def shA : (A (K := ℚ)).SameShape (A (K := K)) :=
  .ambiguity (.opt (.fin 0)) fun j => match j with
    | none => shZ
    | some _ => .outcome false
def shA' : (A' (K := ℚ)).SameShape (A' (K := K)) := .ambiguity (.fin 0) fun _ => .outcome false
def shT : (T (K := ℚ)).SameShape (T (K := K)) := .chance (.fin 2) _ _ (sh3 shA shW1 shN2)
def shT' : (T' (K := ℚ)).SameShape (T' (K := K)) := .chance (.fin 2) _ _ (sh3 shA' shW1 shN2)

theorem shN1_isMap : (shN1 (K := K)).IsMap (Rat.castHom K) :=
  sh2_isMap trivial ⟨fun i => by fin_cases i <;> simp, sh2_isMap trivial trivial⟩
theorem shW1_isMap : (shW1 (K := K)).IsMap (Rat.castHom K) := sh2_isMap shN1_isMap trivial
theorem shW2_isMap : (shW2 (K := K)).IsMap (Rat.castHom K) :=
  sh2_isMap ⟨fun i => by fin_cases i <;> simp, sh2_isMap trivial trivial⟩ trivial
theorem shV6_isMap : (shV6 (K := K)).IsMap (Rat.castHom K) :=
  sh2_isMap ⟨fun i => by fin_cases i <;> simp, sh2_isMap trivial trivial⟩ trivial
theorem shN2_isMap : (shN2 (K := K)).IsMap (Rat.castHom K) := sh2_isMap shV6_isMap shW2_isMap
theorem shZ_isMap : (shZ (K := K)).IsMap (Rat.castHom K) :=
  sh2_isMap (sh2_isMap trivial trivial) trivial
theorem shA_isMap : (shA (K := K)).IsMap (Rat.castHom K) := fun j => by
  rcases j with _ | _
  · exact shZ_isMap
  · exact trivial
theorem shA'_isMap : (shA' (K := K)).IsMap (Rat.castHom K) := fun _ => trivial
theorem shT_isMap : (shT (K := K)).IsMap (Rat.castHom K) :=
  ⟨fun i => by fin_cases i <;> simp, sh3_isMap shA_isMap shW1_isMap shN2_isMap⟩
theorem shT'_isMap : (shT' (K := K)).IsMap (Rat.castHom K) :=
  ⟨fun i => by fin_cases i <;> simp, sh3_isMap shA'_isMap shW1_isMap shN2_isMap⟩

theorem tr_n1 : (shT' (K := K)).transport n1 = n1 := rfl
theorem tr_n1b : (shT (K := K)).transport n1b = n1b := rfl


variable {R : RF ℚ} {R' : RF K}

theorem castRf_n1 (hc : R.IsCast (Rat.castHom K) R') :
    R'.Rf Sg ag T' ε Finset.univ n1 = ((R.Rf Sg ag T' ε Finset.univ n1 : ℚ) : K) := by
  have e := (hc Sg ag _ _ shT' shT'_isMap ε Finset.univ n1).2
  rwa [tr_n1] at e

theorem castRf_n1b (hc : R.IsCast (Rat.castHom K) R') :
    R'.Rf Sg ag T ε Finset.univ n1b = ((R.Rf Sg ag T ε Finset.univ n1b : ℚ) : K) := by
  have e := (hc Sg ag _ _ shT shT_isMap ε Finset.univ n1b).2
  rwa [tr_n1b] at e

/-- eodpsuw.t after the removal: at least `2/3`, over every ordered field -/
theorem Rf_eodpsuw_t_after : 2 / 3 ≤ (eodpsuw_t K).Rf Sg ag T' ε Finset.univ n1 := by
  rw [castRf_n1 (eodpsuw_t_isCast _ castQ_strictMono)]
  have h := (Rat.cast_le (K := K)).2 Rf_eodpsuw_t_after_Q
  rwa [show ((2 / 3 : ℚ) : K) = 2 / 3 by push_cast; ring] at h

/-- eodpsuw.t before the removal: at most `2/5`, over every ordered field -/
theorem Rf_eodpsuw_t_before : (eodpsuw_t K).Rf Sg ag T ε Finset.univ n1b ≤ 2 / 5 := by
  rw [castRf_n1b (eodpsuw_t_isCast _ castQ_strictMono)]
  have h := (Rat.cast_le (K := K)).2 Rf_eodpsuw_t_before_Q
  rwa [show ((2 / 5 : ℚ) : K) = 2 / 5 by push_cast; ring] at h

/-- **after the removal: exactly `2/3`**, over every ordered field -/
theorem Rf_eodpsuw_t_after_eq : (eodpsuw_t K).Rf Sg ag T' ε Finset.univ n1 = 2 / 3 := by
  rw [castRf_n1 (eodpsuw_t_isCast _ castQ_strictMono), Rf_eodpsuw_t_after_eq_Q]; norm_num

/-- **before the removal: exactly `2/5`**, over every ordered field -/
theorem Rf_eodpsuw_t_before_eq : (eodpsuw_t K).Rf Sg ag T ε Finset.univ n1b = 2 / 5 := by
  rw [castRf_n1b (eodpsuw_t_isCast _ castQ_strictMono), Rf_eodpsuw_t_before_eq_Q]; norm_num

end Examples.AMFatomB
namespace Examples.AMFatomW

def shN1 : (N1 (K := ℚ)).SameShape (N1 (K := K)) :=
  .decision 0 (sh2 (.outcome false) (.chance (.fin 1) _ _ (sh2 (.outcome true) (.outcome false))))
def shW1 : (W1 (K := ℚ)).SameShape (W1 (K := K)) := .decision 1 (sh2 shN1 (.outcome false))
def shW2 : (W2 (K := ℚ)).SameShape (W2 (K := K)) :=
  .decision 1 (sh2 (.chance (.fin 1) _ _ (sh2 (.outcome true) (.outcome false))) (.outcome true))
def shV6 : (V6 (K := ℚ)).SameShape (V6 (K := K)) :=
  .decision 2 (sh2 (.chance (.fin 1) _ _ (sh2 (.outcome true) (.outcome false))) (.outcome true))
def shN2 : (N2 (K := ℚ)).SameShape (N2 (K := K)) := .decision 0 (sh2 shV6 shW2)
def shZ : (Z (K := ℚ)).SameShape (Z (K := K)) :=
  .decision 1 (sh2 (.decision 2 (sh2 (.outcome false) (.outcome false))) (.outcome false))
def shA : (A (K := ℚ)).SameShape (A (K := K)) :=
  .ambiguity (.opt (.fin 0)) fun j => match j with
    | none => shZ
    | some _ => .outcome false
def shA' : (A' (K := ℚ)).SameShape (A' (K := K)) := .ambiguity (.fin 0) fun _ => .outcome false
def shT : (T (K := ℚ)).SameShape (T (K := K)) := .chance (.fin 2) _ _ (sh3 shA shW1 shN2)
def shT' : (T' (K := ℚ)).SameShape (T' (K := K)) := .chance (.fin 2) _ _ (sh3 shA' shW1 shN2)

theorem shN1_isMap : (shN1 (K := K)).IsMap (Rat.castHom K) :=
  sh2_isMap trivial ⟨fun i => by fin_cases i <;> simp, sh2_isMap trivial trivial⟩
theorem shW1_isMap : (shW1 (K := K)).IsMap (Rat.castHom K) := sh2_isMap shN1_isMap trivial
theorem shW2_isMap : (shW2 (K := K)).IsMap (Rat.castHom K) :=
  sh2_isMap ⟨fun i => by fin_cases i <;> simp, sh2_isMap trivial trivial⟩ trivial
theorem shV6_isMap : (shV6 (K := K)).IsMap (Rat.castHom K) :=
  sh2_isMap ⟨fun i => by fin_cases i <;> simp, sh2_isMap trivial trivial⟩ trivial
theorem shN2_isMap : (shN2 (K := K)).IsMap (Rat.castHom K) := sh2_isMap shV6_isMap shW2_isMap
theorem shZ_isMap : (shZ (K := K)).IsMap (Rat.castHom K) :=
  sh2_isMap (sh2_isMap trivial trivial) trivial
theorem shA_isMap : (shA (K := K)).IsMap (Rat.castHom K) := fun j => by
  rcases j with _ | _
  · exact shZ_isMap
  · exact trivial
theorem shA'_isMap : (shA' (K := K)).IsMap (Rat.castHom K) := fun _ => trivial
theorem shT_isMap : (shT (K := K)).IsMap (Rat.castHom K) :=
  ⟨fun i => by fin_cases i <;> simp, sh3_isMap shA_isMap shW1_isMap shN2_isMap⟩
theorem shT'_isMap : (shT' (K := K)).IsMap (Rat.castHom K) :=
  ⟨fun i => by fin_cases i <;> simp, sh3_isMap shA'_isMap shW1_isMap shN2_isMap⟩

theorem tr_n1 : (shT' (K := K)).transport n1 = n1 := rfl
theorem tr_n1b : (shT (K := K)).transport n1b = n1b := rfl


variable {R : RF ℚ} {R' : RF K}

theorem castRf_n1 (hc : R.IsCast (Rat.castHom K) R') :
    R'.Rf Sg ag T' ε Finset.univ n1 = ((R.Rf Sg ag T' ε Finset.univ n1 : ℚ) : K) := by
  have e := (hc Sg ag _ _ shT' shT'_isMap ε Finset.univ n1).2
  rwa [tr_n1] at e

theorem castRf_n1b (hc : R.IsCast (Rat.castHom K) R') :
    R'.Rf Sg ag T ε Finset.univ n1b = ((R.Rf Sg ag T ε Finset.univ n1b : ℚ) : K) := by
  have e := (hc Sg ag _ _ shT shT_isMap ε Finset.univ n1b).2
  rwa [tr_n1b] at e

/-- eodpsuw.t after the removal: at least `2/3`, over every ordered field -/
theorem Rf_eodpsuw_t_after : 2 / 3 ≤ (eodpsuw_t K).Rf Sg ag T' ε Finset.univ n1 := by
  rw [castRf_n1 (eodpsuw_t_isCast _ castQ_strictMono)]
  have h := (Rat.cast_le (K := K)).2 Rf_eodpsuw_t_after_Q
  rwa [show ((2 / 3 : ℚ) : K) = 2 / 3 by push_cast; ring] at h

/-- eodpsuw.t before the removal: at most `2/5`, over every ordered field -/
theorem Rf_eodpsuw_t_before : (eodpsuw_t K).Rf Sg ag T ε Finset.univ n1b ≤ 2 / 5 := by
  rw [castRf_n1b (eodpsuw_t_isCast _ castQ_strictMono)]
  have h := (Rat.cast_le (K := K)).2 Rf_eodpsuw_t_before_Q
  rwa [show ((2 / 5 : ℚ) : K) = 2 / 5 by push_cast; ring] at h

end Examples.AMFatomW

namespace Examples.AMFatom

variable {R : RF ℚ} {R' : RF K}

/-- the witness trees of `eodpsuw_t_not_AMF` with their probabilities read in `K` -/
abbrev TK : GTree Sg Bool K := T.mapP (Rat.castHom K)
abbrev TK' : GTree Sg Bool K := T'.mapP (Rat.castHom K)
/-- `n1` and `n1b` in them -/
def n1K : Path (TK' (K := K)) := (GTree.SameShape.ofMapP _ T').transport n1
def n1bK : Path (TK (K := K)) := (GTree.SameShape.ofMapP _ T).transport n1b

theorem castRf_mapP (hc : R.IsCast (Rat.castHom K) R') (t : GTree Sg Bool ℚ) (p : Path t) :
    R'.Rf Sg ag (t.mapP (Rat.castHom K)) ε Finset.univ ((GTree.SameShape.ofMapP _ t).transport p) =
      ((R.Rf Sg ag t ε Finset.univ p : ℚ) : K) :=
  (hc Sg ag _ _ _ (GTree.SameShape.ofMapP_isMap _ t) ε Finset.univ p).2

/-- eodpsuw.t after the removal: at least `2/3`, over every ordered field -/
theorem Rf_eodpsuw_t_after : 2 / 3 ≤ (eodpsuw_t K).Rf Sg ag TK' ε Finset.univ n1K := by
  rw [n1K, castRf_mapP (eodpsuw_t_isCast _ castQ_strictMono)]
  have h := (Rat.cast_le (K := K)).2 Rf_eodpsuw_t_after_Q
  rwa [show ((2 / 3 : ℚ) : K) = 2 / 3 by push_cast; ring] at h

/-- eodpsuw.t before the removal: at most `2/5`, over every ordered field -/
theorem Rf_eodpsuw_t_before : (eodpsuw_t K).Rf Sg ag TK ε Finset.univ n1bK ≤ 2 / 5 := by
  rw [n1bK, castRf_mapP (eodpsuw_t_isCast _ castQ_strictMono)]
  have h := (Rat.cast_le (K := K)).2 Rf_eodpsuw_t_before_Q
  rwa [show ((2 / 5 : ℚ) : K) = 2 / 5 by push_cast; ring] at h

end Examples.AMFatom

open Examples.AMFatomB in
/-- **(D20)** in the witness of `eodpsuw_t_not_AMF`, adding the never-realised possibility (from `T'`
to `T`) lowers eodpsuw.t's value at `n1` from exactly `2/3` to exactly `2/5`, over every ordered
field -/
theorem eodpsuw_t_AMF_values :
    (eodpsuw_t K).Rf Sg ag T' ε Finset.univ n1 = 2 / 3 ∧ (eodpsuw_t K).Rf Sg ag T ε Finset.univ n1b = 2 / 5 ∧
      (h (K := K)).back AMF.bk n1 = n1b :=
  ⟨Rf_eodpsuw_t_after_eq, Rf_eodpsuw_t_before_eq, back_n1⟩

/-! ### The learning tree over every ordered field -/

namespace Examples.LearnPGR

open GTree.SameShape

/-- the learning tree over `ℚ` and over `K` -/
def shape : (T (K := ℚ)).SameShape (T (K := K)) :=
  .chance (.fin 1) _ _ (sh2 (.decision 0 (sh2 (.outcome true) (.outcome false)))
    (.decision 0 (sh2 (.decision 1 (sh2 (.outcome true) (.outcome false))) (.outcome false))))

theorem shape_isMap : (shape (K := K)).IsMap (Rat.castHom K) :=
  ⟨fun i => by fin_cases i <;> simp,
    sh2_isMap (sh2_isMap trivial trivial) (sh2_isMap (sh2_isMap trivial trivial) trivial)⟩

theorem transport_h2 : (shape (K := K)).transport h2 = h2 := rfl

theorem castRb {R : RF ℚ} {R' : RF K} (hc : R.IsCast (Rat.castHom K) R')
    (h : R.Rb Sg ag T ε G h2 = 3 / 2) : R'.Rb Sg ag T ε G h2 = 3 / 2 := by
  have e := (hc Sg ag _ _ shape shape_isMap ε G h2).1
  rw [transport_h2, h] at e
  rw [e]; norm_num

end Examples.LearnPGR

open Examples.LearnPGR in
/-- perfect group recall and no chance node between the group's decisions on the path do not
give the cap: the four candidates charge `3/2` in the learning tree, over every ordered field -/
theorem learn_pgr_not_cap :
    (T (K := K)).PerfectGroupRecall ag G ∧
      (∀ x ∈ (h2 (K := K)).prefixes, x.1.subtree.isGdec ag G = true →
        x.1.noChanceAfterG ag G = true) ∧
      (eodpsuw (ownerInfos K)).Rb Sg ag T ε G h2 = 3 / 2 ∧ (eodpsuw_t K).Rb Sg ag T ε G h2 = 3 / 2 ∧
      (eodksuw (ownerInfos K)).Rb Sg ag T ε G h2 = 3 / 2 ∧ (eodksuw_t K).Rb Sg ag T ε G h2 = 3 / 2 :=
  ⟨GTree.perfectGroupRecall_of_pgrB rfl, by
    have hb : ((h2 (K := K)).prefixes.all fun x =>
        !x.1.subtree.isGdec ag G || x.1.noChanceAfterG ag G) = true := rfl
    intro x hx hg
    have := List.all_eq_true.1 hb x hx
    simpa [hg] using this,
    castRb (eodpsuw_isCast _ castQ_strictMono) Rb_eodpsuw_h2, castRb (eodpsuw_t_isCast _ castQ_strictMono) eodpsuw_t_h2,
    castRb (eodksuw_isCast _ castQ_strictMono) Rb_eodksuw_h2, castRb (eodksuw_t_isCast _ castQ_strictMono) eodksuw_t_h2⟩


/-! ### odrsuw.xky (B6, (NRV) form) -/

/-- **B6, (NRV) form.**  The chain, (GSM), (IGC⁻), (IND), (NUR) and (NRV) are consistent, also
with (UFR): `odrsuw_xky` has all of them, over every ordered field.  With full (IGC) they are
inconsistent (`no_GSM_IGC_IND_NUR_NRV`).  (CFR) and (UFR) are cast from `ℚ` (`LiftK`). -/
theorem odrsuw_xky_chain_GSM_IGCminus_IND_NUR_NRV_UFR :
    (odrsuw_xky K).Chain ∧ (odrsuw_xky K).GSM ∧ (odrsuw_xky K).IGCminus ∧ (odrsuw_xky K).IND ∧ (odrsuw_xky K).NUR ∧
      (odrsuw_xky K).NRV ∧ (odrsuw_xky K).UFR :=
  ⟨⟨odrsuw_xky_IsoInv.OCon, odrsuw_xky_IsoInv.Relabel, odrsuw_xky_IATdec, odrsuw_xky_CFR_K, odrsuw_xky_Anon,
      odrsuw_xky_IsoInv.ULI, odrsuw_xky_IOAci⟩,
    odrsuw_xky_GSM, odrsuw_xky_IGCminus, odrsuw_xky_IND, odrsuw_xky_NUR, odrsuw_xky_NRV, odrsuw_xky_UFR_K⟩

/-! ### eodpsuw.t at the zero-reach tree for `p = 0` -/

open Examples Examples.ZeroReach in
/-- eodpsuw.t's value at `u2` for `p = 0`, over every ordered field (cast from
`eodpsuw_t_zeroReach_zero` along `shT0`) -/
theorem eodpsuw_t_zeroReach_zero_K :
    (eodpsuw_t K).Rf Sg ag (T (0 : K)) MinProb.ε G (vu2 0) = 0 := by
  have e := (eodpsuw_t_isCast (Rat.castHom K) castQ_strictMono Sg ag _ _ (shT0 (K := K)) shT0_isMap
    MinProb.ε G (vu2 0)).2
  rw [transport_shT0, eodpsuw_t_zeroReach_zero, map_zero] at e
  exact e

/-! ### odrsuw.t in the one-node tree of `one_node_two_safe` -/

namespace GSMlimit

open Examples RF.ShootIAT

theorem castRbTH' {R : RF ℚ} {R' : RF K} (hc : R.IsCast (Rat.castHom K) R') (q : Path (TH' (K := ℚ)))
    {c : ℚ} {c' : K} (hcc : ((c : ℚ) : K) = c')
    (h : R.Rb SgH' agH' TH' ε' Finset.univ q = c) :
    R'.Rb SgH' agH' TH' ε' Finset.univ (shTH'.transport q) = c' := by
  have e := (hc SgH' agH' _ _ shTH' shTH'_isMap ε' Finset.univ q).1
  rw [h] at e
  rw [e]; exact hcc

end GSMlimit

open GSMlimit Examples RF.ShootIAT in
/-- in the one-node tree `{stop, (go, safe), (go, bad)}` of `one_node_two_safe`, odrsuw.t
charges neither safe action and the bad one `1`, over every ordered field (cast from
`odrsuw_t_one_node`) -/
theorem odrsuw_t_one_node_K : (odrsuw_t K).Rb SgH' agH' TH' ε' Finset.univ vstop = 0 ∧
    (odrsuw_t K).Rb SgH' agH' TH' ε' Finset.univ v = 0 ∧
    (odrsuw_t K).Rb SgH' agH' TH' ε' Finset.univ vbad = 1 :=
  ⟨castRbTH' (odrsuw_t_isCast _ castQ_strictMono) vstop (by norm_num) odrsuw_t_one_node.1,
    castRbTH' (odrsuw_t_isCast _ castQ_strictMono) v (by norm_num) odrsuw_t_one_node.2.1,
    castRbTH' (odrsuw_t_isCast _ castQ_strictMono) vbad (by norm_num) odrsuw_t_one_node.2.2⟩

end Responsibility
