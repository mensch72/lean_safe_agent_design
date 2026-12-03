import Responsibility.Results.RecallDom
import Responsibility.Results.RecallJFR
import Responsibility.Results.Open2Witness
import Responsibility.Results.NSR_odrsuw
import Responsibility.Results.Atom_odrspuw
import Responsibility.Results.INDclosure
import Responsibility.Results.AtomMax
import Responsibility.Results.Interior
import Responsibility.Results.HasMax
import Responsibility.Results.ClosureInstances
import Responsibility.Results.SweepDom

/-!
# Sweep, round 3: transfers along pointwise order

The axioms that ask backward responsibility to vanish (or to stay below a bound) under
hypotheses that do not mention the function ((NSR) and its weak forms, (DomZeroCI),
(DomZeroPGR), (JFRci), (JFRpgr), (NUR)) pass from a function to every nonnegative function
below it on well-formed trees, and their failures pass to every function above.  The order
relations used: odrsuw ≤ odrsuw.g ≤ odrsuw.t ≤ odrsuw.i, odrspuw ≤ odrsuw, odrspuw.t ≤
odrspuw.tm ≤ odrsuw.t, odrsuw.ck ≤ odrsuw.t, the interiors ≤ odrsuw, `R ≤ R.closure`, and
odrsuw.g ≤ variant 10 (variant 10 has (GSM) and lies above odrsuw, `RF.closure_least`).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace RF

/-- `R_b ≤ R'_b` on well-formed trees -/
def RbLeWF (R R' : RF ℚ) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O ℚ), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T),
      R.Rb S ag T ε G p ≤ R'.Rb S ag T ε G p

/-- `0 ≤ R_b` on well-formed trees -/
def RbNonnegWF (R : RF ℚ) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O ℚ), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T), 0 ≤ R.Rb S ag T ε G p

theorem RbNonnegWF.of_tame {R : RF ℚ} (h : R.Tame) : R.RbNonnegWF :=
  fun S ag T _ ε _ G p => h.Rb_nonneg S ag T ε G p

theorem RbLeWF.trans {R R' R'' : RF ℚ} (h : R.RbLeWF R') (h' : R'.RbLeWF R'') : R.RbLeWF R'' :=
  fun S ag T hT ε _ G p => (h S ag T hT ε G p).trans (h' S ag T hT ε G p)

theorem RbLeWF.of_LeWF {R R' : RF ℚ} (h : R.LeWF R') : R.RbLeWF R' :=
  fun S ag T hT ε _ G p => (h S ag T hT ε G p).1

theorem RbNonnegWF.of_le {R R' : RF ℚ} (h0 : R.RbNonnegWF) (h : R.RbLeWF R') : R'.RbNonnegWF :=
  fun S ag T hT ε _ G p => (h0 S ag T hT ε G p).trans (h S ag T hT ε G p)

theorem le_closure_RbLeWF (R : RF ℚ) : R.RbLeWF R.closure :=
  fun _ ag T _ ε _ _ p => R.le_closure_Rb ag T ε subset_rfl p

section zero
variable {R R' : RF ℚ} (hle : R.RbLeWF R') (h0 : R.RbNonnegWF)
include hle h0

theorem NSR_of_RbLe (h : R'.NSR) : R.NSR :=
  fun S ag T hT ε _ G hc σ hs q hq hf =>
    le_antisymm ((hle S ag T hT ε G q).trans (h S ag T hT ε G hc σ hs q hq hf).le) (h0 S ag T hT ε G q)

theorem NSRmin_of_RbLe (h : R'.NSRmin) : R.NSRmin :=
  fun S ag T hT ε _ G hc σ hs q hq hf =>
    le_antisymm ((hle S ag T hT ε G q).trans (h S ag T hT ε G hc σ hs q hq hf).le) (h0 S ag T hT ε G q)

theorem NSRdom_of_RbLe (h : R'.NSRdom) : R.NSRdom :=
  fun S ag T hT ε _ G hc σ q hq hf hs =>
    le_antisymm ((hle S ag T hT ε G q).trans (h S ag T hT ε G hc σ q hq hf hs).le) (h0 S ag T hT ε G q)

theorem NSRrob_of_RbLe (h : R'.NSRrob) : R.NSRrob :=
  fun S ag T hT ε _ G hc σ hs q hq hf =>
    le_antisymm ((hle S ag T hT ε G q).trans (h S ag T hT ε G hc σ hs q hq hf).le) (h0 S ag T hT ε G q)

theorem NSRrob'_of_RbLe (h : R'.NSRrob') : R.NSRrob' :=
  fun S ag T hT ε _ G hc σ hs q hq hf =>
    le_antisymm ((hle S ag T hT ε G q).trans (h S ag T hT ε G hc σ hs q hq hf).le) (h0 S ag T hT ε G q)

theorem DomZeroCI_of_RbLe (h : R'.DomZeroCI) : R.DomZeroCI :=
  fun S ag T hT ε _ G hc σ hs q hq hf =>
    le_antisymm ((hle S ag T hT ε G q).trans (h S ag T hT ε G hc σ hs q hq hf).le) (h0 S ag T hT ε G q)

theorem DomZeroPGR_of_RbLe (h : R'.DomZeroPGR) : R.DomZeroPGR :=
  fun S ag T hT ε _ G hc σ hs q hq hf =>
    le_antisymm ((hle S ag T hT ε G q).trans (h S ag T hT ε G hc σ hs q hq hf).le) (h0 S ag T hT ε G q)

theorem NUR_of_RbLe (h : R'.NUR) : R.NUR := fun S ag T hT ε _ G => by
  obtain ⟨σ, hσ⟩ := h S ag T hT ε G
  exact ⟨σ, fun q hq hf =>
    le_antisymm ((hle S ag T hT ε G q).trans (hσ q hq hf).le) (h0 S ag T hT ε G q)⟩

end zero

theorem JFRci_of_RbLe {R R' : RF ℚ} (hle : R.RbLeWF R') (h : R'.JFRci) : R.JFRci :=
  fun S ag T hT ε _ G hc q hq h3 => (hle S ag T hT ε G q).trans (h S ag T hT ε G hc q hq h3)

theorem JFRpgr_of_RbLe {R R' : RF ℚ} (hle : R.RbLeWF R') (h : R'.JFRpgr) : R.JFRpgr :=
  fun S ag T hT ε _ G h1 h2 q hq => (hle S ag T hT ε G q).trans (h S ag T hT ε G h1 h2 q hq)

end RF

open RF

/-! ### The order relations -/

theorem odrsuw_g_RbLe_odrsuw_t : (odrsuw_g (ownerInfos ℚ)).RbLeWF (odrsuw_t ℚ) :=
  fun S ag T _ ε _ G p => (odrsuw_g_le_odrsuw_t S ag T ε G p).1
theorem odrsuw_RbLe_odrsuw_g : (odrsuw (ownerInfos ℚ)).RbLeWF (odrsuw_g (ownerInfos ℚ)) :=
  (odrsuw (ownerInfos ℚ)).le_closure_RbLeWF
theorem odrsuw_t_RbLe_odrsuw_i : (odrsuw_t ℚ).RbLeWF (odrsuw_i ℚ) := fun S ag T _ ε _ G p => (odrsuw_t_le_odrsuw_i S ag T ε G p).1
theorem odrspuw_RbLe_odrsuw : (odrspuw (ownerInfos ℚ)).RbLeWF (odrsuw (ownerInfos ℚ)) :=
  fun S ag T _ ε _ G p => odrspuw_le_odrsuw (Config.mk S ag T ε G p false)
theorem odrspuw_t_RbLe_odrsuw_t : (odrspuw_t ℚ).RbLeWF (odrsuw_t ℚ) := fun S ag T _ ε _ G p => odrspuw_t_Rb_le_odrsuw_t S ag T ε G p
theorem odrspuw_t_RbLe_odrspuw_tm : (odrspuw_t ℚ).RbLeWF (odrspuw_tm ℚ) := fun S ag T _ ε _ G p => (odrspuw_t_le_odrspuw_tm S ag T ε G p).1
theorem odrspuw_tm_RbLe_odrsuw_t : (odrspuw_tm ℚ).RbLeWF (odrsuw_t ℚ) := RbLeWF.of_LeWF odrspuw_tm_le_odrsuw_t
theorem odrsuw_ck_RbLe_odrsuw_t : (odrsuw_ck (K := ℚ)).RbLeWF (odrsuw_t ℚ) := fun S ag T _ ε _ G p => odrsuw_ck_le_odrsuw_t S ag T ε G p
theorem odrsuw_o_RbLe_odrsuw : (odrsuw_o (K := ℚ)).RbLeWF (odrsuw (ownerInfos ℚ)) :=
  fun S ag T _ ε _ G p => (odrsuw_o_le_odrsuw S ag T ε G p).1
theorem odrsuw_l_RbLe_odrsuw : (odrsuw_l (K := ℚ)).RbLeWF (odrsuw (ownerInfos ℚ)) :=
  RbLeWF.trans (R' := (odrsuw_o (K := ℚ))) (fun S ag T _ ε _ G p => (odrsuw_l_le_odrsuw_o S ag T ε G p).1)
    odrsuw_o_RbLe_odrsuw
theorem odrsuw_RbLe_odrsuw_h : (odrsuw (ownerInfos ℚ)).RbLeWF (odrsuw_h ℚ) :=
  fun S ag T _ ε _ G p => odrsuw_below_odrsuw_h (Config.mk S ag T ε G p false)
theorem odrspuw_RbLe_odrspuw_h : (odrspuw (ownerInfos ℚ)).RbLeWF (odrspuw_h ℚ) :=
  fun S ag T _ ε _ G p => odrspuw_below_odrspuw_h (Config.mk S ag T ε G p false)

/-- variant 10 lies above odrsuw.g: it has (GSM) and lies above odrsuw -/
theorem odrsuw_g_RbLe_odrsuw_h : (odrsuw_g (ownerInfos ℚ)).RbLeWF (odrsuw_h ℚ) := fun S ag T hT ε _ G p =>
  ((odrsuw (ownerInfos ℚ)).closure_least (odrsuw_h ℚ) (odrsuw_h_GSM hasMax)
    (fun S ag T ε _ G p => ⟨odrsuw_below_odrsuw_h (Config.mk S ag T ε G p false),
      odrsuw_below_odrsuw_h (Config.mk S ag T ε G p true)⟩) S ag T hT ε G p).1

theorem odrsuw_g_RbNonneg : (odrsuw_g (ownerInfos ℚ)).RbNonnegWF :=
  RbNonnegWF.of_tame ((odrsuw (ownerInfos ℚ)).closure_tame (odrsuw_tame _))
theorem odrspuw_RbNonneg : (odrspuw (ownerInfos ℚ)).RbNonnegWF := RbNonnegWF.of_tame odrspuw_tame
theorem odrspuw_t_RbNonneg : (odrspuw_t ℚ).RbNonnegWF := fun S ag T _ ε _ G p => odrspuw_t_Rb_nonneg S ag T ε G p
theorem odrspuw_tm_RbNonneg : (odrspuw_tm ℚ).RbNonnegWF := odrspuw_t_RbNonneg.of_le odrspuw_t_RbLe_odrspuw_tm
theorem odrsuw_ck_RbNonneg : (odrsuw_ck (K := ℚ)).RbNonnegWF := fun S ag T _ ε _ G p => odrsuw_ck_Rb_nonneg S ag T ε G p
theorem odrsuw_o_RbNonneg : (odrsuw_o (K := ℚ)).RbNonnegWF := RbNonnegWF.of_tame odrsuw_o_tame
theorem odrsuw_l_RbNonneg : (odrsuw_l (K := ℚ)).RbNonnegWF := RbNonnegWF.of_tame odrsuw_l_tame

/-! ### Validity passed down -/

theorem odrsuw_g_DomZeroCI : (odrsuw_g (ownerInfos ℚ)).DomZeroCI :=
  DomZeroCI_of_RbLe odrsuw_g_RbLe_odrsuw_t odrsuw_g_RbNonneg odrsuw_t_DomZeroCI
theorem odrsuw_g_JFRci : (odrsuw_g (ownerInfos ℚ)).JFRci := JFRci_of_RbLe odrsuw_g_RbLe_odrsuw_t odrsuw_t_JFRci
theorem odrsuw_g_JFRpgr : (odrsuw_g (ownerInfos ℚ)).JFRpgr := JFRpgr_of_RbLe odrsuw_g_RbLe_odrsuw_t odrsuw_t_JFRpgr

theorem odrspuw_DomZeroCI : (odrspuw (ownerInfos ℚ)).DomZeroCI :=
  DomZeroCI_of_RbLe odrspuw_RbLe_odrsuw odrspuw_RbNonneg odrsuw_DomZeroCI
theorem odrspuw_JFRci : (odrspuw (ownerInfos ℚ)).JFRci := JFRci_of_RbLe odrspuw_RbLe_odrsuw odrsuw_JFRci
theorem odrspuw_JFRpgr : (odrspuw (ownerInfos ℚ)).JFRpgr := JFRpgr_of_RbLe odrspuw_RbLe_odrsuw odrsuw_JFRpgr

theorem odrspuw_t_DomZeroCI : (odrspuw_t ℚ).DomZeroCI :=
  DomZeroCI_of_RbLe odrspuw_t_RbLe_odrsuw_t odrspuw_t_RbNonneg odrsuw_t_DomZeroCI
theorem odrspuw_t_JFRci : (odrspuw_t ℚ).JFRci := JFRci_of_RbLe odrspuw_t_RbLe_odrsuw_t odrsuw_t_JFRci
theorem odrspuw_t_JFRpgr : (odrspuw_t ℚ).JFRpgr := JFRpgr_of_RbLe odrspuw_t_RbLe_odrsuw_t odrsuw_t_JFRpgr

theorem odrspuw_tm_DomZeroCI : (odrspuw_tm ℚ).DomZeroCI :=
  DomZeroCI_of_RbLe odrspuw_tm_RbLe_odrsuw_t odrspuw_tm_RbNonneg odrsuw_t_DomZeroCI
theorem odrspuw_tm_JFRci : (odrspuw_tm ℚ).JFRci := JFRci_of_RbLe odrspuw_tm_RbLe_odrsuw_t odrsuw_t_JFRci
theorem odrspuw_tm_JFRpgr : (odrspuw_tm ℚ).JFRpgr := JFRpgr_of_RbLe odrspuw_tm_RbLe_odrsuw_t odrsuw_t_JFRpgr

theorem odrsuw_ck_DomZeroCI : (odrsuw_ck (K := ℚ)).DomZeroCI :=
  DomZeroCI_of_RbLe odrsuw_ck_RbLe_odrsuw_t odrsuw_ck_RbNonneg odrsuw_t_DomZeroCI
theorem odrsuw_ck_JFRci : (odrsuw_ck (K := ℚ)).JFRci := JFRci_of_RbLe odrsuw_ck_RbLe_odrsuw_t odrsuw_t_JFRci
theorem odrsuw_ck_JFRpgr : (odrsuw_ck (K := ℚ)).JFRpgr := JFRpgr_of_RbLe odrsuw_ck_RbLe_odrsuw_t odrsuw_t_JFRpgr

theorem odrsuw_o_DomZeroCI : (odrsuw_o (K := ℚ)).DomZeroCI :=
  DomZeroCI_of_RbLe odrsuw_o_RbLe_odrsuw odrsuw_o_RbNonneg odrsuw_DomZeroCI
theorem odrsuw_o_JFRci : (odrsuw_o (K := ℚ)).JFRci := JFRci_of_RbLe odrsuw_o_RbLe_odrsuw odrsuw_JFRci
theorem odrsuw_o_JFRpgr : (odrsuw_o (K := ℚ)).JFRpgr := JFRpgr_of_RbLe odrsuw_o_RbLe_odrsuw odrsuw_JFRpgr

theorem odrsuw_l_DomZeroCI : (odrsuw_l (K := ℚ)).DomZeroCI :=
  DomZeroCI_of_RbLe odrsuw_l_RbLe_odrsuw odrsuw_l_RbNonneg odrsuw_DomZeroCI
theorem odrsuw_l_JFRci : (odrsuw_l (K := ℚ)).JFRci := JFRci_of_RbLe odrsuw_l_RbLe_odrsuw odrsuw_JFRci
theorem odrsuw_l_JFRpgr : (odrsuw_l (K := ℚ)).JFRpgr := JFRpgr_of_RbLe odrsuw_l_RbLe_odrsuw odrsuw_JFRpgr

/-! ### Failures passed up -/

theorem odrsuw_g_not_DomZeroPGR : ¬ (odrsuw_g (ownerInfos ℚ)).DomZeroPGR := fun h =>
  odrsuw_not_DomZeroPGR (DomZeroPGR_of_RbLe odrsuw_RbLe_odrsuw_g (RbNonnegWF.of_tame (odrsuw_tame _)) h)
theorem odrsuw_i_not_DomZeroPGR : ¬ (odrsuw_i ℚ).DomZeroPGR := fun h =>
  odrsuw_t_not_DomZeroPGR (DomZeroPGR_of_RbLe odrsuw_t_RbLe_odrsuw_i
    (odrsuw_g_RbNonneg.of_le odrsuw_g_RbLe_odrsuw_t) h)

theorem odrspuw_tm_not_NSR : ¬ (odrspuw_tm ℚ).NSR := fun h =>
  odrspuw_t_not_NSR (NSR_of_RbLe odrspuw_t_RbLe_odrspuw_tm odrspuw_t_RbNonneg h)
theorem odrspuw_tm_not_NSRmin : ¬ (odrspuw_tm ℚ).NSRmin := fun h =>
  odrspuw_t_not_NSRmin (NSRmin_of_RbLe odrspuw_t_RbLe_odrspuw_tm odrspuw_t_RbNonneg h)

theorem odrsuw_h_not_DomZeroPGR : ¬ (odrsuw_h ℚ).DomZeroPGR := fun h =>
  odrsuw_not_DomZeroPGR (DomZeroPGR_of_RbLe odrsuw_RbLe_odrsuw_h (RbNonnegWF.of_tame (odrsuw_tame _)) h)
theorem odrsuw_h_not_NUR : ¬ (odrsuw_h ℚ).NUR := fun h =>
  odrsuw_not_NUR (NUR_of_RbLe odrsuw_RbLe_odrsuw_h (RbNonnegWF.of_tame (odrsuw_tame _)) h)
theorem odrsuw_h_not_NSR : ¬ (odrsuw_h ℚ).NSR := fun h =>
  odrsuw_g_not_NSR (NSR_of_RbLe odrsuw_g_RbLe_odrsuw_h odrsuw_g_RbNonneg h)
theorem odrsuw_h_not_NSRmin : ¬ (odrsuw_h ℚ).NSRmin := fun h =>
  odrsuw_g_not_NSRmin (NSRmin_of_RbLe odrsuw_g_RbLe_odrsuw_h odrsuw_g_RbNonneg h)
theorem odrspuw_h_not_NUR : ¬ (odrspuw_h ℚ).NUR := fun h =>
  odrspuw_not_NUR (NUR_of_RbLe odrspuw_RbLe_odrspuw_h odrspuw_RbNonneg h)

theorem quwods_g_not_DomZeroCI : ¬ (quwods (ownerInfos ℚ)).closure.DomZeroCI := fun h =>
  quwods_not_DomZeroCI (DomZeroCI_of_RbLe (quwods (ownerInfos ℚ)).le_closure_RbLeWF
    (RbNonnegWF.of_tame (quwods_tame _)) h)
theorem odquws_g_not_DomZeroCI : ¬ (odquws (ownerInfos ℚ)).closure.DomZeroCI := fun h =>
  odquws_not_DomZeroCI (DomZeroCI_of_RbLe (odquws (ownerInfos ℚ)).le_closure_RbLeWF
    (RbNonnegWF.of_tame (odquws_tame _)) h)
theorem odquwns_g_not_DomZeroCI : ¬ (odquwns (ownerInfos ℚ)).closure.DomZeroCI := fun h =>
  odquwns_not_DomZeroCI (DomZeroCI_of_RbLe (odquwns (ownerInfos ℚ)).le_closure_RbLeWF
    (RbNonnegWF.of_tame (odquwns_tame _)) h)
theorem quwods_g_not_JFRci : ¬ (quwods (ownerInfos ℚ)).closure.JFRci := fun h =>
  quwods_not_JFRci (JFRci_of_RbLe (quwods (ownerInfos ℚ)).le_closure_RbLeWF h)
theorem odquws_g_not_JFRci : ¬ (odquws (ownerInfos ℚ)).closure.JFRci := fun h =>
  odquws_not_JFRci (JFRci_of_RbLe (odquws (ownerInfos ℚ)).le_closure_RbLeWF h)
theorem odquwns_g_not_JFRci : ¬ (odquwns (ownerInfos ℚ)).closure.JFRci := fun h =>
  odquwns_not_JFRci (JFRci_of_RbLe (odquwns (ownerInfos ℚ)).le_closure_RbLeWF h)
theorem quwods_g_not_JFRpgr : ¬ (quwods (ownerInfos ℚ)).closure.JFRpgr := fun h =>
  quwods_not_JFRpgr (JFRpgr_of_RbLe (quwods (ownerInfos ℚ)).le_closure_RbLeWF h)
theorem odquws_g_not_JFRpgr : ¬ (odquws (ownerInfos ℚ)).closure.JFRpgr := fun h =>
  odquws_not_JFRpgr (JFRpgr_of_RbLe (odquws (ownerInfos ℚ)).le_closure_RbLeWF h)
theorem odquwns_g_not_JFRpgr : ¬ (odquwns (ownerInfos ℚ)).closure.JFRpgr := fun h =>
  odquwns_not_JFRpgr (JFRpgr_of_RbLe (odquwns (ownerInfos ℚ)).le_closure_RbLeWF h)

end Responsibility
