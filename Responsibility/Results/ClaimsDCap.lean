import Responsibility.Results.Cap
import Responsibility.Results.Open2Easy
import Responsibility.Results.GapsA3
import Responsibility.Results.RecallDom
import Responsibility.Results.RecallGSAcap
import Responsibility.Results.RecallPAMt
import Responsibility.Results.PastWeightedCont

/-!
# The capped bases eodpsuw.v and eodksuw.v

`eodpsuw_v := min(eodpsuw, 1)` and `eodksuw_v := min(eodksuw, 1)`: the two combinations of the three
choices (weighting `e`/`w`, atom closure `.t` or not, cap `.v` or not) that had no Lean
definition.  Their profiles follow from the pointwise-map lemmas (`Results/JFR.lean`,
`Results/Cap.lean`):

* every axiom of the base that is an equality, an inequality, a value `0` or `1`, (NRV),
  continuity, (CALb), (OPR), (MAR), (GSApgr) transfers;
* (JFR) holds: the base charges the pair in Rock throwing `2` (`eodpsuw_throw_pair`), the cap `1`;
* (SEQ) fails (`RF.cap_not_SEQ`), as for every cap with (CALb⁰);
* (GSM) fails (the hand-over witness has values `1` against `0`), (NUR) fails (the cap is `0`
  only where the base is), (GPA) fails ((UFR)), (GA) fails (Rock throwing), eodpsuw.v fails
  (PContReach) and (PContJ) (the jump `1 → 0` survives).

Unlike the capped closures, the capped bases keep (IGC), (NSR), (OwnOnly), (IST), (IZP), (IZP′),
(IZPc), (IOAci), (AMF), (AMFf), (DomZero), (LocPos) of the bases.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace RF

variable (R : RF K) (f : K → K)

theorem map_DomZero (h0 : f 0 = 0) (h : R.DomZero) : (R.map f).DomZero := by
  intro I O _ S ag T hT ε _ G hc σ q hq hf hd
  show f (R.Rb S ag T ε G q) = 0
  rw [h S ag T hT ε G hc σ q hq hf hd, h0]

theorem map_PAMoutci (hf : Monotone f) (h : R.PAMoutci) : (R.map f).PAMoutci := by
  intro I O _ S ι ag y T T' hT hT' d ε _ G q h1 h2 h3 h4 h5 r hr
  exact hf (h S ι ag y hT hT' d ε G q h1 h2 h3 h4 h5 r hr)

theorem map_IZP1' (h : R.IZP1') : (R.map f).IZP1' := R.map_InvariantUnder f h

theorem map_IZPc (h : R.IZPc) : (R.map f).IZPc := by
  intro I O _ S ag T T' T'' hT hT' hT'' hn hn'' d d' hl ε _ G q
  obtain ⟨h1, h2⟩ := h S ag hT hT' hT'' hn hn'' d d' hl ε G q
  exact ⟨fun a b => congrArg f (h1 a b), fun a b => congrArg f (h2 a b)⟩

end RF

namespace Examples.Throw
theorem Rb_eodpsuw_v6_j : Rb_eodpsuw ownerInfo ag Gj ε T v6 = 1 := by decide +kernel
theorem Rb_eodksuw_v6_j : Rb_eodksuw ownerInfo ag Gj ε T v6 = 1 := by decide +kernel
end Examples.Throw

/-! ## eodpsuw.v = `eodpsuw_v` -/

/-- **eodpsuw.v**: eodpsuw capped at `1` -/
abbrev eodpsuw_v (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K := (eodpsuw (ownerInfos K)).cap

section e

theorem eodpsuw_v_chain : (eodpsuw_v ℚ).Chain := (eodpsuw (ownerInfos ℚ)).map_Chain _ RF.cap_one eodpsuw_chain
theorem eodpsuw_v_OCon : (eodpsuw_v K).OCon := (eodpsuw (ownerInfos K)).map_OCon _ eodpsuw_OCon
theorem eodpsuw_v_Relabel : (eodpsuw_v K).Relabel := (eodpsuw (ownerInfos K)).map_Relabel _ eodpsuw_Relabel
theorem eodpsuw_v_ULI : (eodpsuw_v K).ULI := (eodpsuw (ownerInfos K)).map_ULI _ eodpsuw_ULI
theorem eodpsuw_v_Anon : (eodpsuw_v K).Anon := (eodpsuw (ownerInfos K)).map_Anon _ eodpsuw_Anon
theorem eodpsuw_v_IOAci : (eodpsuw_v K).IOAci := (eodpsuw (ownerInfos K)).map_IOAci _ eodpsuw_IOAci
theorem eodpsuw_v_IATdec : (eodpsuw_v K).IATdec := (eodpsuw (ownerInfos K)).map_IATdec _ eodpsuw_IATdec
theorem eodpsuw_v_IATchn : (eodpsuw_v K).IATchn := (eodpsuw (ownerInfos K)).cap_IATchn eodpsuw_IATchn
theorem eodpsuw_v_IAT : (eodpsuw_v K).IAT := (eodpsuw (ownerInfos K)).cap_IAT eodpsuw_IAT
theorem eodpsuw_v_IGC : (eodpsuw_v K).IGC := (eodpsuw (ownerInfos K)).map_IGC _ eodpsuw_IGC
theorem eodpsuw_v_IGCminus : (eodpsuw_v K).IGCminus := (eodpsuw (ownerInfos K)).map_IGCminus _ eodpsuw_IGCminus
theorem eodpsuw_v_OwnOnly : (eodpsuw_v K).OwnOnly := (eodpsuw (ownerInfos K)).map_OwnOnly _ eodpsuw_ownOnly
theorem eodpsuw_v_IND : (eodpsuw_v K).IND := (eodpsuw (ownerInfos K)).map_IND _ eodpsuw_IND
theorem eodpsuw_v_NSR : (eodpsuw_v K).NSR := (eodpsuw (ownerInfos K)).map_NSR _ RF.cap_zero eodpsuw_NSR
theorem eodpsuw_v_NSRdom : (eodpsuw_v K).NSRdom := (eodpsuw (ownerInfos K)).map_NSRdom _ RF.cap_zero eodpsuw_NSRdom
theorem eodpsuw_v_NSRrob : (eodpsuw_v K).NSRrob := (eodpsuw (ownerInfos K)).cap_NSRrob ((eodpsuw (ownerInfos K)).NSRdom_NSRrob eodpsuw_NSRdom)
theorem eodpsuw_v_NSRrob' : (eodpsuw_v K).NSRrob' := (eodpsuw (ownerInfos K)).cap_NSRrob' ((eodpsuw (ownerInfos K)).NSRdom_NSRrob' eodpsuw_NSRdom)
theorem eodpsuw_v_DomZero : (eodpsuw_v K).DomZero := (eodpsuw (ownerInfos K)).map_DomZero _ RF.cap_zero eodpsuw_DomZero
theorem eodpsuw_v_DomZeroPGR : (eodpsuw_v K).DomZeroPGR :=
  (eodpsuw (ownerInfos K)).map_DomZeroPGR _ RF.cap_zero eodpsuw_DomZeroPGR
theorem eodpsuw_v_DomZeroCI : (eodpsuw_v K).DomZeroCI := (eodpsuw_v K).DomZeroPGR_DomZeroCI eodpsuw_v_DomZeroPGR
theorem eodpsuw_v_Norm : (eodpsuw_v ℚ).Norm := (eodpsuw (ownerInfos ℚ)).map_Norm RF.cap_zero RF.cap_one eodpsuw_Norm
theorem eodpsuw_v_NWT : (eodpsuw_v ℚ).NWT := (eodpsuw (ownerInfos ℚ)).map_NWT RF.cap_one eodpsuw_NWT
theorem eodpsuw_v_NUT : (eodpsuw_v ℚ).NUT := (eodpsuw (ownerInfos ℚ)).map_NUT RF.cap_one eodpsuw_NUT
theorem eodpsuw_v_NFT : (eodpsuw_v ℚ).NFT := (eodpsuw (ownerInfos ℚ)).map_NFT RF.cap_one eodpsuw_NFT
theorem eodpsuw_v_NUD : (eodpsuw_v ℚ).NUD := (eodpsuw (ownerInfos ℚ)).map_NUD RF.cap_one eodpsuw_NUD
theorem eodpsuw_v_UFR : (eodpsuw_v ℚ).UFR := (eodpsuw (ownerInfos ℚ)).map_UFR RF.cap_one eodpsuw_UFR
theorem eodpsuw_v_MFR : (eodpsuw_v ℚ).MFR := (eodpsuw (ownerInfos ℚ)).map_MFR RF.cap_one eodpsuw_MFR
theorem eodpsuw_v_CFR : (eodpsuw_v ℚ).CFR := (eodpsuw (ownerInfos ℚ)).map_CFR RF.cap_one eodpsuw_CFR
theorem eodpsuw_v_OPR : (eodpsuw_v ℚ).OPR := (eodpsuw (ownerInfos ℚ)).cap_OPR eodpsuw_Norm eodpsuw_OPR
theorem eodpsuw_v_MAR : (eodpsuw_v ℚ).MAR := (eodpsuw (ownerInfos ℚ)).cap_MAR eodpsuw_CALb0 eodpsuw_SEQ
theorem eodpsuw_v_CALb : (eodpsuw_v K).CALb := (eodpsuw (ownerInfos K)).cap_CALb eodpsuw_CALb
theorem eodpsuw_v_CALb0 : (eodpsuw_v K).CALb0 := (eodpsuw (ownerInfos K)).cap_CALb0 eodpsuw_CALb
theorem eodpsuw_v_Reindex : (eodpsuw_v K).Reindex := (eodpsuw (ownerInfos K)).cap_Reindex eodpsuw_Reindex
theorem eodpsuw_v_ICPs : (eodpsuw_v K).ICPs := (eodpsuw (ownerInfos K)).cap_ICPs eodpsuw_ICPs
theorem eodpsuw_v_INA : (eodpsuw_v K).INA := (eodpsuw (ownerInfos K)).cap_INA eodpsuw_INA
theorem eodpsuw_v_INP : (eodpsuw_v K).INP := (eodpsuw (ownerInfos K)).cap_INP eodpsuw_INP
theorem eodpsuw_v_ICT : (eodpsuw_v K).ICT := (eodpsuw (ownerInfos K)).cap_ICT eodpsuw_ICT
theorem eodpsuw_v_IST : (eodpsuw_v K).IST := (eodpsuw (ownerInfos K)).map_IST _ eodpsuw_IST
theorem eodpsuw_v_ISTout : (eodpsuw_v K).ISTout := (eodpsuw (ownerInfos K)).cap_ISTout eodpsuw_ISTout
theorem eodpsuw_v_ISTna : (eodpsuw_v K).ISTna := (eodpsuw (ownerInfos K)).cap_ISTna eodpsuw_ISTout
theorem eodpsuw_v_IZP : (eodpsuw_v K).IZP := (eodpsuw (ownerInfos K)).map_IZP _ eodpsuw_IZP
theorem eodpsuw_v_IZP' : (eodpsuw_v K).IZP' := (eodpsuw (ownerInfos K)).map_IZP' _ eodpsuw_IZP'
theorem eodpsuw_v_IZP1' : (eodpsuw_v K).IZP1' := (eodpsuw_v K).IZP1'_of_IZP' eodpsuw_v_IZP'
theorem eodpsuw_v_IZPc : (eodpsuw_v K).IZPc := (eodpsuw (ownerInfos K)).map_IZPc _ eodpsuw_IZPc
theorem eodpsuw_v_LocPos : (eodpsuw_v K).LocPos := (eodpsuw (ownerInfos K)).map_LocPos _ eodpsuw_LocPos
theorem eodpsuw_v_BIL : (eodpsuw_v K).BIL := (eodpsuw (ownerInfos K)).cap_BIL (eodpsuw_BIL _)
theorem eodpsuw_v_MBF : (eodpsuw_v K).MBF := (eodpsuw (ownerInfos K)).cap_MBF (eodpsuw_MBF _)
theorem eodpsuw_v_CAM : (eodpsuw_v K).CAM := (eodpsuw (ownerInfos K)).cap_CAM eodpsuw_CAM
theorem eodpsuw_v_FIU : (eodpsuw_v K).FIU := (eodpsuw (ownerInfos K)).cap_FIU eodpsuw_FIU
theorem eodpsuw_v_NRV : (eodpsuw_v K).NRV := (eodpsuw (ownerInfos K)).cap_NRV eodpsuw_NRV
theorem eodpsuw_v_AMF : (eodpsuw_v K).AMF := (eodpsuw (ownerInfos K)).map_AMF _ RF.cap_mono eodpsuw_AMF
theorem eodpsuw_v_AMFf : (eodpsuw_v K).AMFf := (eodpsuw (ownerInfos K)).map_AMFf _ RF.cap_mono eodpsuw_AMFf
theorem eodpsuw_v_PAMci : (eodpsuw_v K).PAMci := (eodpsuw (ownerInfos K)).map_PAMci _ RF.cap_mono eodpsuw_PAMci
theorem eodpsuw_v_PAMoutci : (eodpsuw_v K).PAMoutci := (eodpsuw (ownerInfos K)).map_PAMoutci _ RF.cap_mono eodpsuw_PAMoutci
theorem eodpsuw_v_PContPos : (eodpsuw_v K).PContPos := (eodpsuw (ownerInfos K)).cap_PContPos eodpsuw_PContPos
theorem eodpsuw_v_JFRpgr : (eodpsuw_v K).JFRpgr := RF.cap_JFRpgr _
theorem eodpsuw_v_JFRci : (eodpsuw_v K).JFRci := RF.cap_JFRci _
theorem eodpsuw_v_GSApgr : (eodpsuw_v K).GSApgr :=
  (eodpsuw (ownerInfos K)).cap_GSApgr eodpsuw_GSApgr fun _ _ _ _ _ _ p => ⟨Rb_eodpsuw_nonneg _ _ _ _ p, Rf_eodpsuw_nonneg _ _ _ _ p⟩

/-- **eodpsuw.v has (JFR)**: eodpsuw charges the pair `2` -/
theorem eodpsuw_v_JFR : (eodpsuw_v ℚ).JFR := (eodpsuw (ownerInfos ℚ)).cap_JFR (by rw [eodpsuw_throw_pair]; norm_num)

/-- **eodpsuw.v fails (SEQ)** -/
theorem eodpsuw_v_not_SEQ : ¬ (eodpsuw_v K).SEQ := (eodpsuw (ownerInfos K)).cap_not_SEQ eodpsuw_v_CALb0

/-- eodpsuw.v fails (GSM): the hand-over witness has `1` for `{i}` and `0` for `{i, j}` -/
theorem eodpsuw_v_not_GSM : ¬ (eodpsuw_v ℚ).GSM := by
  intro h
  have := (h Examples.GSMfail.Sg Examples.GSMfail.ag Examples.GSMfail.T Examples.GSMfail.wf
    Examples.GSMfail.ε Examples.GSMfail.Gi Examples.GSMfail.Gij Examples.GSMfail.Gi_subset
    Examples.GSMfail.o1).1
  have h1 : min (1 : ℚ) 1 ≤ min 0 1 := by
    simpa [RF.map, eodpsuw, ownerInfos, Examples.GSMfail.Rb_eodpsuw_i, Examples.GSMfail.Rb_eodpsuw_ij] using this
  norm_num at h1

theorem eodpsuw_v_not_NUR : ¬ (eodpsuw_v ℚ).NUR := fun h => eodpsuw_not_NUR ((eodpsuw (ownerInfos ℚ)).NUR_of_cap h)
theorem eodpsuw_v_not_GPA : ¬ (eodpsuw_v ℚ).GPA := Interior.not_GPA_of_UFR eodpsuw_v_UFR

open Examples in
theorem eodpsuw_v_not_GA : ¬ (eodpsuw_v ℚ).GA :=
  (eodpsuw (ownerInfos ℚ)).cap_not_GA_of_throw (le_of_eq (show (eodpsuw (ownerInfos ℚ)).Rb Throw.Sg Throw.ag Throw.TK Throw.ε Throw.Gi
    Throw.v6K = 1 from eodpsuw_MFR).symm)
    (le_of_eq (show (eodpsuw (ownerInfos ℚ)).Rb Throw.Sg Throw.ag Throw.TK Throw.ε Throw.Gj Throw.v6K = 1 from
      Throw.Rb_eodpsuw_v6_j).symm)

open Examples Examples.ZeroReach in
/-- **eodpsuw.v fails (PContReach)**: the jump of `eodpsuw_not_PContReach` survives the cap -/
theorem eodpsuw_v_not_PContReach : ¬ (eodpsuw_v ℚ).PContReach :=
  (eodpsuw (ownerInfos ℚ)).cap_not_PContReach_of (fun p hp _ => one_le_Rf_eodpsuw_zeroReach p hp) Rf_eodpsuw_zeroReach_zero.le

theorem eodpsuw_v_not_PContJ : ¬ (eodpsuw_v ℚ).PContJ :=
  (eodpsuw (ownerInfos ℚ)).cap_not_PContJ_of_not_PContReach eodpsuw_v_not_PContReach

end e

/-! ## eodksuw.v = `eodksuw_v` -/

/-- **eodksuw.v**: eodksuw capped at `1` -/
abbrev eodksuw_v (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K := (eodksuw (ownerInfos K)).cap

section w

theorem eodksuw_v_chain : (eodksuw_v ℚ).Chain := (eodksuw (ownerInfos ℚ)).map_Chain _ RF.cap_one eodksuw_chain
theorem eodksuw_v_OCon : (eodksuw_v K).OCon := (eodksuw (ownerInfos K)).map_OCon _ eodksuw_OCon
theorem eodksuw_v_Relabel : (eodksuw_v K).Relabel := (eodksuw (ownerInfos K)).map_Relabel _ eodksuw_Relabel
theorem eodksuw_v_ULI : (eodksuw_v K).ULI := (eodksuw (ownerInfos K)).map_ULI _ eodksuw_ULI
theorem eodksuw_v_Anon : (eodksuw_v K).Anon := (eodksuw (ownerInfos K)).map_Anon _ eodksuw_Anon
theorem eodksuw_v_IOAci : (eodksuw_v K).IOAci := (eodksuw (ownerInfos K)).map_IOAci _ eodksuw_IOAci
theorem eodksuw_v_IATdec : (eodksuw_v K).IATdec := (eodksuw (ownerInfos K)).map_IATdec _ eodksuw_IATdec
theorem eodksuw_v_IATchn : (eodksuw_v K).IATchn := (eodksuw (ownerInfos K)).cap_IATchn eodksuw_IATchn
theorem eodksuw_v_IAT : (eodksuw_v K).IAT := (eodksuw (ownerInfos K)).cap_IAT eodksuw_IAT
theorem eodksuw_v_IGC : (eodksuw_v K).IGC := (eodksuw (ownerInfos K)).map_IGC _ eodksuw_IGC
theorem eodksuw_v_IGCminus : (eodksuw_v K).IGCminus := (eodksuw (ownerInfos K)).map_IGCminus _ eodksuw_IGCminus
theorem eodksuw_v_OwnOnly : (eodksuw_v K).OwnOnly := (eodksuw (ownerInfos K)).map_OwnOnly _ eodksuw_ownOnly
theorem eodksuw_v_IND : (eodksuw_v K).IND := (eodksuw (ownerInfos K)).map_IND _ eodksuw_IND
theorem eodksuw_v_NSR : (eodksuw_v ℚ).NSR := (eodksuw (ownerInfos ℚ)).map_NSR _ RF.cap_zero eodksuw_NSR
theorem eodksuw_v_NSRdom : (eodksuw_v ℚ).NSRdom := (eodksuw (ownerInfos ℚ)).map_NSRdom _ RF.cap_zero eodksuw_NSRdom
theorem eodksuw_v_NSRrob : (eodksuw_v ℚ).NSRrob := (eodksuw (ownerInfos ℚ)).cap_NSRrob ((eodksuw (ownerInfos ℚ)).NSRdom_NSRrob eodksuw_NSRdom)
theorem eodksuw_v_NSRrob' : (eodksuw_v ℚ).NSRrob' := (eodksuw (ownerInfos ℚ)).cap_NSRrob' ((eodksuw (ownerInfos ℚ)).NSRdom_NSRrob' eodksuw_NSRdom)
theorem eodksuw_v_DomZero : (eodksuw_v ℚ).DomZero := (eodksuw (ownerInfos ℚ)).map_DomZero _ RF.cap_zero eodksuw_DomZero
theorem eodksuw_v_DomZeroPGR : (eodksuw_v K).DomZeroPGR :=
  (eodksuw (ownerInfos K)).map_DomZeroPGR _ RF.cap_zero eodksuw_DomZeroPGR
theorem eodksuw_v_DomZeroCI : (eodksuw_v K).DomZeroCI := (eodksuw_v K).DomZeroPGR_DomZeroCI eodksuw_v_DomZeroPGR
theorem eodksuw_v_Norm : (eodksuw_v ℚ).Norm := (eodksuw (ownerInfos ℚ)).map_Norm RF.cap_zero RF.cap_one eodksuw_Norm
theorem eodksuw_v_NWT : (eodksuw_v ℚ).NWT := (eodksuw (ownerInfos ℚ)).map_NWT RF.cap_one eodksuw_NWT
theorem eodksuw_v_NUT : (eodksuw_v ℚ).NUT := (eodksuw (ownerInfos ℚ)).map_NUT RF.cap_one eodksuw_NUT
theorem eodksuw_v_NFT : (eodksuw_v ℚ).NFT := (eodksuw (ownerInfos ℚ)).map_NFT RF.cap_one eodksuw_NFT
theorem eodksuw_v_NUD : (eodksuw_v ℚ).NUD := (eodksuw (ownerInfos ℚ)).map_NUD RF.cap_one eodksuw_NUD
theorem eodksuw_v_UFR : (eodksuw_v ℚ).UFR := (eodksuw (ownerInfos ℚ)).map_UFR RF.cap_one eodksuw_UFR
theorem eodksuw_v_MFR : (eodksuw_v ℚ).MFR := (eodksuw (ownerInfos ℚ)).map_MFR RF.cap_one eodksuw_MFR
theorem eodksuw_v_CFR : (eodksuw_v ℚ).CFR := (eodksuw (ownerInfos ℚ)).map_CFR RF.cap_one eodksuw_CFR
theorem eodksuw_v_OPR : (eodksuw_v ℚ).OPR := (eodksuw (ownerInfos ℚ)).cap_OPR eodksuw_Norm eodksuw_OPR
theorem eodksuw_v_MAR : (eodksuw_v ℚ).MAR := (eodksuw (ownerInfos ℚ)).cap_MAR eodksuw_CALb0 eodksuw_SEQ
theorem eodksuw_v_CALb : (eodksuw_v K).CALb := (eodksuw (ownerInfos K)).cap_CALb eodksuw_CALb
theorem eodksuw_v_CALb0 : (eodksuw_v K).CALb0 := (eodksuw (ownerInfos K)).cap_CALb0 eodksuw_CALb
theorem eodksuw_v_Reindex : (eodksuw_v K).Reindex := (eodksuw (ownerInfos K)).cap_Reindex eodksuw_Reindex
theorem eodksuw_v_ICPs : (eodksuw_v K).ICPs := (eodksuw (ownerInfos K)).cap_ICPs eodksuw_ICPs
theorem eodksuw_v_INA : (eodksuw_v K).INA := (eodksuw (ownerInfos K)).cap_INA eodksuw_INA
theorem eodksuw_v_INP : (eodksuw_v K).INP := (eodksuw (ownerInfos K)).cap_INP eodksuw_INP
theorem eodksuw_v_ICT : (eodksuw_v K).ICT := (eodksuw (ownerInfos K)).cap_ICT eodksuw_ICT
theorem eodksuw_v_IST : (eodksuw_v K).IST := (eodksuw (ownerInfos K)).map_IST _ eodksuw_IST
theorem eodksuw_v_ISTout : (eodksuw_v K).ISTout := (eodksuw (ownerInfos K)).cap_ISTout eodksuw_ISTout
theorem eodksuw_v_ISTna : (eodksuw_v K).ISTna := (eodksuw (ownerInfos K)).cap_ISTna eodksuw_ISTout
theorem eodksuw_v_IZP : (eodksuw_v K).IZP := (eodksuw (ownerInfos K)).map_IZP _ eodksuw_IZP
theorem eodksuw_v_IZP' : (eodksuw_v K).IZP' := (eodksuw (ownerInfos K)).map_IZP' _ eodksuw_IZP'
theorem eodksuw_v_IZP1' : (eodksuw_v K).IZP1' := (eodksuw_v K).IZP1'_of_IZP' eodksuw_v_IZP'
theorem eodksuw_v_IZPc : (eodksuw_v K).IZPc := (eodksuw (ownerInfos K)).map_IZPc _ eodksuw_IZPc
theorem eodksuw_v_LocPos : (eodksuw_v K).LocPos := (eodksuw (ownerInfos K)).map_LocPos _ eodksuw_LocPos
theorem eodksuw_v_BIL : (eodksuw_v K).BIL := (eodksuw (ownerInfos K)).cap_BIL (eodksuw_BIL _)
theorem eodksuw_v_MBF : (eodksuw_v K).MBF := (eodksuw (ownerInfos K)).cap_MBF (eodksuw_MBF _)
theorem eodksuw_v_CAM : (eodksuw_v K).CAM := (eodksuw (ownerInfos K)).cap_CAM eodksuw_CAM
theorem eodksuw_v_FIU : (eodksuw_v K).FIU := (eodksuw (ownerInfos K)).cap_FIU eodksuw_FIU
theorem eodksuw_v_NRV : (eodksuw_v ℚ).NRV := (eodksuw (ownerInfos ℚ)).cap_NRV eodksuw_NRV
theorem eodksuw_v_AMFf : (eodksuw_v K).AMFf := (eodksuw (ownerInfos K)).map_AMFf _ RF.cap_mono eodksuw_AMFf
theorem eodksuw_v_PAMci : (eodksuw_v K).PAMci := (eodksuw (ownerInfos K)).map_PAMci _ RF.cap_mono eodksuw_PAMci
theorem eodksuw_v_PAMoutci : (eodksuw_v K).PAMoutci := (eodksuw (ownerInfos K)).map_PAMoutci _ RF.cap_mono eodksuw_PAMoutci
theorem eodksuw_v_PContPos [Archimedean K] : (eodksuw_v K).PContPos := (eodksuw (ownerInfos K)).cap_PContPos eodksuw_PContPos
theorem eodksuw_v_JFRpgr : (eodksuw_v K).JFRpgr := RF.cap_JFRpgr _
theorem eodksuw_v_JFRci : (eodksuw_v K).JFRci := RF.cap_JFRci _
theorem eodksuw_v_GSApgr : (eodksuw_v K).GSApgr :=
  (eodksuw (ownerInfos K)).cap_GSApgr eodksuw_GSApgr fun _ _ _ _ _ _ p => ⟨Rb_eodksuw_nonneg _ _ _ _ p, Rf_eodksuw_nonneg _ _ _ _ p⟩

/-- **eodksuw.v has (JFR)**: eodksuw charges the pair `2` -/
theorem eodksuw_v_JFR : (eodksuw_v ℚ).JFR := (eodksuw (ownerInfos ℚ)).cap_JFR (by rw [show (eodksuw (ownerInfos ℚ)).Rb Examples.Throw.Sg Examples.Throw.ag Examples.Throw.TK Examples.Throw.ε
    Examples.Throw.Gij Examples.Throw.v6K = 2 from Examples.Throw.Rb_eodksuw_v6_ij]; norm_num)

/-- **eodksuw.v fails (SEQ)** -/
theorem eodksuw_v_not_SEQ : ¬ (eodksuw_v K).SEQ := (eodksuw (ownerInfos K)).cap_not_SEQ eodksuw_v_CALb0

/-- eodksuw.v fails (GSM): the hand-over witness has `1` for `{i}` and `0` for `{i, j}` -/
theorem eodksuw_v_not_GSM : ¬ (eodksuw_v ℚ).GSM := by
  intro h
  have := (h Examples.GSMfail.Sg Examples.GSMfail.ag Examples.GSMfail.T Examples.GSMfail.wf
    Examples.GSMfail.ε Examples.GSMfail.Gi Examples.GSMfail.Gij Examples.GSMfail.Gi_subset
    Examples.GSMfail.o1).1
  have h1 : min (1 : ℚ) 1 ≤ min 0 1 := by
    simpa [RF.map, eodksuw, ownerInfos, Examples.GSMfail.Rb_eodksuw_i, Examples.GSMfail.Rb_eodksuw_ij] using this
  norm_num at h1

theorem eodksuw_v_not_NUR : ¬ (eodksuw_v ℚ).NUR := fun h => eodksuw_not_NUR ((eodksuw (ownerInfos ℚ)).NUR_of_cap h)
theorem eodksuw_v_not_GPA : ¬ (eodksuw_v ℚ).GPA := Interior.not_GPA_of_UFR eodksuw_v_UFR

open Examples in
theorem eodksuw_v_not_GA : ¬ (eodksuw_v ℚ).GA :=
  (eodksuw (ownerInfos ℚ)).cap_not_GA_of_throw (le_of_eq (show (eodksuw (ownerInfos ℚ)).Rb Throw.Sg Throw.ag Throw.TK Throw.ε Throw.Gi
    Throw.v6K = 1 from eodksuw_MFR).symm)
    (le_of_eq (show (eodksuw (ownerInfos ℚ)).Rb Throw.Sg Throw.ag Throw.TK Throw.ε Throw.Gj Throw.v6K = 1 from
      Throw.Rb_eodksuw_v6_j).symm)

theorem eodksuw_v_PContReach [Archimedean K] : (eodksuw_v K).PContReach := (eodksuw (ownerInfos K)).cap_PContReach eodksuw_PContReach

open Examples.PastW in
/-- eodksuw.v fails (AMF): eodksuw's witness goes from `1/4` to `1` -/
theorem eodksuw_v_not_AMF : ¬ (eodksuw_v ℚ).AMF := by
  intro h
  have := (eodksuw (ownerInfos ℚ)).cap_AMF_inst h Sg1 ag1 wf_amfT wf_amfT' (amfH _) ε G1 (pq2' _) rfl
    (by change Rf_eodksuw ownerInfo ag1 G1 ε (amfT (1/4 : ℚ)) ((amfH _).back AMF.bk (pq2' _)) < 1
        rw [back_amfH, amf_Rf_eodksuw_q2]; norm_num)
  change Rf_eodksuw ownerInfo ag1 G1 ε (amfT' (1/4 : ℚ)) (pq2' _) ≤
    Rf_eodksuw ownerInfo ag1 G1 ε (amfT (1/4 : ℚ)) ((amfH _).back AMF.bk (pq2' _)) at this
  rw [back_amfH, amf_Rf_eodksuw_q2', amf_Rf_eodksuw_q2] at this
  norm_num at this

open Examples.PastW in
/-- eodksuw.v fails (AMFn), on the same instance -/
theorem eodksuw_v_not_AMFn : ¬ (eodksuw_v ℚ).AMFn := by
  intro h
  have e := h Sg1 ag1 wf_amfT wf_amfT' (amfH _) ε G1 condAMFn (pq2' _) rfl
  have := RF.le_of_cap_le (by
    change Rf_eodksuw ownerInfo ag1 G1 ε (amfT (1/4 : ℚ)) ((amfH _).back AMF.bk (pq2' _)) < 1
    rw [back_amfH, amf_Rf_eodksuw_q2]; norm_num) e
  change Rf_eodksuw ownerInfo ag1 G1 ε (amfT' (1/4 : ℚ)) (pq2' _) ≤
    Rf_eodksuw ownerInfo ag1 G1 ε (amfT (1/4 : ℚ)) ((amfH _).back AMF.bk (pq2' _)) at this
  rw [back_amfH, amf_Rf_eodksuw_q2', amf_Rf_eodksuw_q2] at this
  norm_num at this

open Examples.PastW in
/-- eodksuw.v fails (PAM): eodksuw's witness goes from `1/4` to `1` -/
theorem eodksuw_v_not_PAM : ¬ (eodksuw_v ℚ).PAM := by
  intro hR
  have e := (eodksuw (ownerInfos ℚ)).cap_PAM_inst hR Sg2 (.fin 0) ag2 1 wf_pamT wf_pamT' (pamH _) ε Finset.univ .here
    rfl rfl (Finset.mem_univ _) (by decide +kernel) (po3 _) (Path.followTo_isOutcome _ _)
    (by change Rb_eodksuw ownerInfo ag2 Finset.univ ε (pamT (1/4 : ℚ))
            ((pamH _).back CAM.bk (Path.here.append (po3 _))) < 1
        rw [pam_Rb_eodksuw_before]; norm_num)
  change Rb_eodksuw ownerInfo (fun z : Option Sg2.Y => z.elim (ag2 1) ag2) Finset.univ ε (pamT' (1/4 : ℚ))
      (Path.here.append (po3 _)) ≤
    Rb_eodksuw ownerInfo ag2 Finset.univ ε (pamT (1/4 : ℚ)) ((pamH _).back CAM.bk (Path.here.append (po3 _)))
    at e
  rw [pam_Rb_eodksuw_after, pam_Rb_eodksuw_before] at e
  norm_num at e

end w

end Responsibility
