import Responsibility.Results.Sweep12Order
import Responsibility.Results.Cap
import Responsibility.Results.PContHH
import Responsibility.Results.NoPContIZP
import Responsibility.Results.GapsBAMF_odrsuw_t
import Responsibility.Results.SweepLoc
import Responsibility.Results.Open2Easy
import Responsibility.Results.WeightedFail
import Responsibility.Results.Variant_odrspuw_CI
import Responsibility.Results.AtomInst_odrsuw_t

/-!
# Sweep, round 3: forward agreement and agreement under complete information

odrspuw.t (7h) and odrspuw.tm (7hi) have the forward responsibility of odrsuw.t (7a)
(`odrspuw_t_Rf_eq_odrsuw_t`, by definition; `odrspuw_tm_Rf_eq`, on well-formed trees), and both have
odrsuw.t's backward responsibility when the group has complete information
(`odrspuw_t_Rb_eq_odrsuw_t_of_complete`, `odrspuw_tm_Rb_eq_odrsuw_t_of_complete`).  odrspuw (6h) has odrsuw's
forward part by definition and its backward part under complete information
(`Rb_odrspuw_eq_Rb_odrsuw_of_complete`).  Every axiom that reads only forward values, or only backward
values of a group with complete information, passes between such functions.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace RF

/-- equal forward values on well-formed trees -/
def RfEqWF (R R' : RF K) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T),
      R.Rf S ag T ε G p = R'.Rf S ag T ε G p

/-- equal backward values on well-formed trees for groups with complete information -/
def RbEqCI (R R' : RF K) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I), (∀ y, ag y ∈ G → T.countLabel y ≤ 1) →
      ∀ p : Path T, R.Rb S ag T ε G p = R'.Rb S ag T ε G p

section fwd
variable {R R' : RF K} (h : R.RfEqWF R')
include h

theorem AMF_of_RfEq (hA : R'.AMF) : R.AMF := fun S ag T T' hT hT' d ε _ G q hq => by
  rw [h S ag T' hT' ε G, h S ag T hT ε G]; exact hA S ag hT hT' d ε G q hq

theorem AMFa_of_RfEq (hA : R'.AMFa) : R.AMFa := fun S ag T T' hT hT' d ε _ G q hq hn => by
  rw [h S ag T' hT' ε G, h S ag T hT ε G]; exact hA S ag hT hT' d ε G q hq hn

theorem AMFf_of_RfEq (hA : R'.AMFf) : R.AMFf := fun S ag T T' hT hT' d ε _ G q y hy hl => by
  rw [h S ag T' hT' ε G, h S ag T hT ε G]; exact hA S ag hT hT' d ε G q y hy hl

theorem AMFn_of_RfEq (hA : R'.AMFn) : R.AMFn := fun S ag T T' hT hT' d ε _ G hc q hq => by
  rw [h S ag T' hT' ε G, h S ag T hT ε G]; exact hA S ag hT hT' d ε G hc q hq

theorem AMFfn_of_RfEq (hA : R'.AMFfn) : R.AMFfn := fun S ag T T' hT hT' d ε _ G hc q y hy hl => by
  rw [h S ag T' hT' ε G, h S ag T hT ε G]; exact hA S ag hT hT' d ε G hc q y hy hl

theorem CAM_of_RfEq (hA : R'.CAM) : R.CAM := fun S ι ag y T T' hT hT' d ε _ G q h1 h2 h3 h4 => by
  rw [h _ _ T' hT' ε G, h S ag T hT ε G]; exact hA S ι ag y hT hT' d ε G q h1 h2 h3 h4

theorem FIU_of_RfEq (hA : R'.FIU) : R.FIU := fun S ag T hT ε _ i y p q hp hq hi => by
  rw [h S ag T hT ε, h S ag T hT ε]; exact hA S ag T hT ε i y p q hp hq hi

theorem FCS_iff_of_RfEq : R.FCS ↔ R'.FCS := by
  constructor
  · intro hA I O _ S ag T hT ε _ G p
    rw [← h S ag T hT ε G, ← h S ag T hT (fun o => ¬ ε o) G]; exact hA S ag T hT ε G p
  · intro hA I O _ S ag T hT ε _ G p
    rw [h S ag T hT ε G, h S ag T hT (fun o => ¬ ε o) G]; exact hA S ag T hT ε G p

theorem Loc_iff_of_RfEq : R.Loc ↔ R'.Loc := by
  constructor
  · intro hA I O _ S ag T hT ε _ G p y hy hG hc
    rw [← h S ag T hT ε G, ← h S ag p.subtree (hT.subtree p) ε G]
    exact hA S ag T hT ε G p y hy hG hc
  · intro hA I O _ S ag T hT ε _ G p y hy hG hc
    rw [h S ag T hT ε G, h S ag p.subtree (hT.subtree p) ε G]
    exact hA S ag T hT ε G p y hy hG hc

theorem LocPos_of_RfEq (hA : R'.LocPos) : R.LocPos := fun S ag T hT hp ε _ G p y hy hG hc => by
  rw [h S ag T hT ε G, h S ag p.subtree (hT.subtree p) ε G]
  exact hA S ag T hT hp ε G p y hy hG hc

end fwd

section ci
variable {R R' : RF K} (h : R.RbEqCI R')
include h

theorem DomZeroCI_of_RbEqCI (hA : R'.DomZeroCI) : R.DomZeroCI :=
  fun S ag T hT ε _ G hc σ hs q hq hf => by
    rw [h S ag T hT ε G hc]; exact hA S ag T hT ε G hc σ hs q hq hf

theorem JFRci_of_RbEqCI (hA : R'.JFRci) : R.JFRci :=
  fun S ag T hT ε _ G hc q hq h3 => by rw [h S ag T hT ε G hc]; exact hA S ag T hT ε G hc q hq h3

theorem NSR_iff_of_RbEqCI : R.NSR ↔ R'.NSR := by
  constructor
  · intro hA I O _ S ag T hT ε _ G hc σ hs q hq hf
    rw [← h S ag T hT ε G hc]; exact hA S ag T hT ε G hc σ hs q hq hf
  · intro hA I O _ S ag T hT ε _ G hc σ hs q hq hf
    rw [h S ag T hT ε G hc]; exact hA S ag T hT ε G hc σ hs q hq hf

theorem NSRmin_of_RbEqCI (hA : R'.NSRmin) : R.NSRmin :=
  fun S ag T hT ε _ G hc σ hs q hq hf => by
    rw [h S ag T hT ε G hc]; exact hA S ag T hT ε G hc σ hs q hq hf

theorem NSRrob_of_RbEqCI (hA : R'.NSRrob) : R.NSRrob :=
  fun S ag T hT ε _ G hc σ hs q hq hf => by
    rw [h S ag T hT ε G hc]; exact hA S ag T hT ε G hc σ hs q hq hf

theorem NSRrob'_of_RbEqCI (hA : R'.NSRrob') : R.NSRrob' :=
  fun S ag T hT ε _ G hc σ hs q hq hf => by
    rw [h S ag T hT ε G hc]; exact hA S ag T hT ε G hc σ hs q hq hf

theorem NSRdom_of_RbEqCI (hA : R'.NSRdom) : R.NSRdom :=
  fun S ag T hT ε _ G hc σ q hq hf hs => by
    rw [h S ag T hT ε G hc]; exact hA S ag T hT ε G hc σ q hq hf hs

omit h in
/-- the tree of (CALb) gives the group complete information -/
theorem calb_ci {I O : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I) (y : S.Y)
    (child : S.Act y → GTree S O K) (G : Group I)
    (hno : ∀ c, ∀ z ∈ (child c).decLabels, ag z ∉ G) :
    ∀ z, ag z ∈ G → (GTree.decision y child).countLabel z ≤ 1 := by
  intro z hz
  have hc : ∀ c, (child c).countLabel z = 0 := fun c => by
    by_contra hne
    exact hno c z (occ_iff_mem_decLabels.1 ((occ_iff_countLabel_ne_zero z (child c)).2 hne)) hz
  rw [ForwardF.countLabel_decision]
  have : ((S.act y).elems.map fun a => (child a).countLabel z).sum = 0 :=
    (ForwardF.sum_eq_zero_iff _ _).2 fun a _ => hc a
  rw [this]
  split_ifs <;> simp

theorem CALb_of_RbEqCI (hA : R'.CALb) : R.CALb := fun S ag y child ε _ G hwf hy hno a q hq => by
  rw [h S ag _ hwf ε G (calb_ci ag y child G hno)]; exact hA S ag y child ε G hwf hy hno a q hq

theorem CALb0_of_RbEqCI (hA : R'.CALb0) : R.CALb0 := fun S ag y child ε _ G hwf hl hy a q hq => by
  rw [h S ag _ hwf ε G (calb_ci ag y child G fun c z hz => by
    rw [GTree.decLabels_of_isLottery (hl c)] at hz; cases hz)]
  exact hA S ag y child ε G hwf hl hy a q hq

end ci

end RF

end Responsibility
