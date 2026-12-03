import Responsibility.Results.PhiSwing
import Responsibility.Results.NRVSumInst
import Responsibility.Results.ClaimsMisc
import Responsibility.Results.PastWeightedMore
import Responsibility.Results.PastWeightedIND
import Responsibility.Results.PastWeightedInv
import Responsibility.Results.WeightedIND
import Responsibility.Results.ICT
import Responsibility.Results.IND_odrsuw
import Responsibility.Results.IAT_odrsuw
import Responsibility.Results.ULI_odrsuw
import Responsibility.Results.GapsA2
import Responsibility.Results.RelabelInv
import Responsibility.Results.OCon
import Responsibility.Results.Prop2_odrsuw
import Responsibility.Results.AtomInst_odrsuw_t
import Responsibility.Results.IND_odrsuw_t
import Responsibility.Results.Cap
import Responsibility.Results.SweepHH
import Responsibility.Results.Open2Group
import Responsibility.Results.CastWeighted
import Responsibility.Results.CastExamples

set_option linter.unusedSectionVars false

/-!
# `R.φ` for the bases: eodpsuw.tφ, eodksuw.tφ, eodpsuw.φ, eodksuw.φ, odrsuw.φ, odrsuw.tφ, 0.φ

Instances of `Results/PhiSwing.lean` (over `ℚ`, where the bases' theorems live).

* **Hypotheses** of the transfer lemmas for the bases: the atom closures are tame and ignore
  members outside the agent set (`RF.atomClosure_tame`, `RF.atomClosure_sigLocal`); the
  `OwnOnly` bases are `SigLocal` (`RF.SigLocal.of_ownOnly`).
* **Transfers** (`eodpsuw_t_phi_<axiom>`, `eodksuw_t_phi_<axiom>`, …): (GA), (GSM), (GSA), (Anon), (ACon),
  (OCon), (ICPs), (INA), (INP), (IND), (IAT), (BIL), (ULI), (Reindex), (ICT), (NRV), (NRV1),
  (NRVΣ∀), the one-agent example axioms; (IST), (IZP), (IZP′) for the bases that have them.
* **Failures**: (JFR) — in Rock throwing the pair already gets `2` from the base, and
  `R(G) ≤ R.φ(G)` (`RF.phiSum_not_JFR`); (IGC) — in the sequential two-key tree both key holders
  get `1`, so the pair gets `2` from `R.φ`, but after the merge of the two holders into one agent
  the measure is that agent's base value `1` (`eodpsuw_t_phi_not_IGC`, `eodksuw_t_phi_not_IGC`).
* **Strict causation** has (GA), so `0.φ = 0` (`clbodm_phi_eq`).
* **The climate example** (`Examples.ClimateAgent`, base odrsuw.xky = `odrsuw_xky`): singletons `0`,
  pair `1`; `φ = 1` for each, so `R.φ` gives `1, 1, 2` (`odrsuw_xky_phi_climate`).
-/

namespace Responsibility

open Examples

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace RF

variable (R : RF K)

/-- the atom closure of a tame function with (OwnOnly) is tame -/
theorem atomClosure_tame (hO : R.OwnOnly) (hT : R.Tame) : R.atomClosure.Tame where
  Rb_nonneg S ag T ε _ G p := (R.atomClosure_nonneg (fun S ag T ε _ G p =>
    ⟨hT.Rb_nonneg S ag T ε G p, hT.Rf_nonneg S ag T ε G p⟩) S ag T ε G p).1
  Rf_nonneg S ag T ε _ G p := (R.atomClosure_nonneg (fun S ag T ε _ G p =>
    ⟨hT.Rb_nonneg S ag T ε G p, hT.Rf_nonneg S ag T ε G p⟩) S ag T ε G p).2
  Rb_empty S ag T ε _ p := by
    rw [R.atomClosure_Rb_card hO hT ag T ε (by simp [labelsOf]) p, hT.Rb_empty]
  Rf_empty S ag T ε _ p := by
    rw [R.atomClosure_Rf_card hO hT ag T ε (by simp [labelsOf]) p, hT.Rf_empty]

/-- an atom closure ignores members outside the agent set -/
theorem atomClosure_sigLocal (hO : R.OwnOnly) : R.atomClosure.SigLocal := by
  intro I O _ S ag T ε _ G p
  exact R.atomClosure_eq_of hO ag ag T ε
    (atomSets_congr (fun y => by simp [mem_sigAgents_iff']) fun _ _ => Iff.rfl) p

/-- (JFR) fails for `R.φ` whenever the base already gives the pair more than `1` in Rock
throwing -/
theorem phiSum_not_JFR (hL : R.SigLocal) (hT : R.Tame)
    (h : 1 < R.Rb Throw.Sg Throw.ag Throw.TK Throw.ε Throw.Gij Throw.v6K) : ¬ R.phiSum.JFR := by
  intro hJ
  have := (R.le_phiSum hL hT Throw.Sg Throw.ag Throw.TK Throw.ε Throw.Gij Throw.v6K).1
  unfold RF.JFR at hJ
  rw [hJ] at this
  linarith

/-- (ICT) transfers (its side condition does not mention the group) -/
theorem phiSum_ICT (hR : R.ICT) : R.phiSum.ICT := by
  intro I O _ S ι κ ag T T' hT hT' h ε _ G hc hadm q
  have k := fun H => hR S ι κ ag hT hT' h ε H hc hadm q
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · rw [phiSum_Rb, phiSum_Rb]
    exact congrArg (swingSum _ · G) (funext fun H => (k H).1 hq)
  · rw [phiSum_Rf, phiSum_Rf]
    exact congrArg (swingSum _ · G) (funext fun H => (k H).2 hq)

/-! ### Failures that pass from `R` to `R.φ`: zero and upper bounds (`R ≤ R.φ`) -/

theorem Rb_eq_zero_of_phiSum (hL : R.SigLocal) (hT : R.Tame) {I O : Type} [DecidableEq I]
    (S : Sig) (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I)
    (q : Path T) (h : R.phiSum.Rb S ag T ε G q = 0) : R.Rb S ag T ε G q = 0 :=
  le_antisymm ((R.le_phiSum hL hT S ag T ε G q).1.trans h.le) (hT.Rb_nonneg S ag T ε G q)

theorem NSR_of_phiSum (hL : R.SigLocal) (hT : R.Tame) (h : R.phiSum.NSR) : R.NSR :=
  fun S ag T hT' ε _ G hc σ hs q hq hf =>
    R.Rb_eq_zero_of_phiSum hL hT S ag T ε G q (h S ag T hT' ε G hc σ hs q hq hf)

theorem NSRmin_of_phiSum (hL : R.SigLocal) (hT : R.Tame) (h : R.phiSum.NSRmin) : R.NSRmin :=
  fun S ag T hT' ε _ G hc σ hs q hq hf =>
    R.Rb_eq_zero_of_phiSum hL hT S ag T ε G q (h S ag T hT' ε G hc σ hs q hq hf)

theorem NSRdom_of_phiSum (hL : R.SigLocal) (hT : R.Tame) (h : R.phiSum.NSRdom) : R.NSRdom :=
  fun S ag T hT' ε _ G hc σ q hq hf hd =>
    R.Rb_eq_zero_of_phiSum hL hT S ag T ε G q (h S ag T hT' ε G hc σ q hq hf hd)

theorem NSRrob_of_phiSum (hL : R.SigLocal) (hT : R.Tame) (h : R.phiSum.NSRrob) : R.NSRrob :=
  fun S ag T hT' ε _ G hc σ hs q hq hf =>
    R.Rb_eq_zero_of_phiSum hL hT S ag T ε G q (h S ag T hT' ε G hc σ hs q hq hf)

theorem NUR_of_phiSum (hL : R.SigLocal) (hT : R.Tame) (h : R.phiSum.NUR) : R.NUR := by
  intro I O _ S ag T hT' ε _ G
  obtain ⟨σ, hσ⟩ := h S ag T hT' ε G
  exact ⟨σ, fun q hq hf => R.Rb_eq_zero_of_phiSum hL hT S ag T ε G q (hσ q hq hf)⟩

end RF

/-! ### The sequential two-key tree (`GSMlimit.V`): the pair gets `2` -/

namespace PhiTwoKeys

open GSMlimit RF.ShootIAT

theorem sig : sigAgents S'' ag'' = Finset.univ := by decide

/-- the two key holders merged into the agent `false` -/
def agM : S''.Y → Bool := fun y => if ag'' y = true then false else ag'' y

theorem sigM : sigAgents S'' agM = {false} := by decide

theorem phiSum_univ (R : RF K) (p : Path V) : R.phiSum.Rb S'' ag'' V ε' Finset.univ p =
    R.phi.b S'' ag'' V ε' false p + R.phi.b S'' ag'' V ε' true p := by
  rw [RF.phiSum_Rb, swingSum, sig, Finset.inter_self, Fintype.sum_bool]
  exact add_comm _ _

/-- the pair's value is at least the sum of the singletons' -/
theorem phiSum_univ_ge (R : RF K) (hT : R.Tame) (p : Path V) :
    R.Rb S'' ag'' V ε' {false} p + R.Rb S'' ag'' V ε' {true} p ≤
      R.phiSum.Rb S'' ag'' V ε' Finset.univ p := by
  rw [phiSum_univ]
  have h1 := (R.phi_ge_singleton S'' ag'' V ε' (by rw [sig]; exact Finset.mem_univ false) p).1
  have h2 := (R.phi_ge_singleton S'' ag'' V ε' (by rw [sig]; exact Finset.mem_univ true) p).1
  rw [hT.Rb_empty, sub_zero] at h1 h2
  linarith

/-- after the merge, the measure of the pair is the merged agent's base value -/
theorem phiSum_merged (R : RF K) (hT : R.Tame) (p : Path V) :
    R.phiSum.Rb S'' agM V ε' Finset.univ p = R.Rb S'' agM V ε' {false} p := by
  rw [RF.phiSum_Rb, sigM, swingSum_singleton, if_pos (Finset.mem_univ _), hT.Rb_empty, sub_zero]

theorem odrsuw_t_merged : (odrsuw_t ℚ).Rb S'' agM V ε' {false} o2 = 1 := by decide +kernel

theorem eodpsuw_t_merged : (eodpsuw_t ℚ).Rb S'' agM V ε' {false} o2 = 1 :=
  (eodpsuw_t_eq_odrsuw_t_of_noChance S'' agM V wfV (by decide) ε' _ o2).1.trans odrsuw_t_merged

theorem eodksuw_t_merged : (eodksuw_t ℚ).Rb S'' agM V ε' {false} o2 = 1 :=
  (eodksuw_t_eq_eodpsuw_t_of_noChance S'' agM V wfV (by decide) ε' _ o2).1.trans eodpsuw_t_merged

/-- (IGC) fails for `R.φ` when both key holders get `1` and the merged holder `1` -/
theorem phiSum_not_IGC (R : RF K) (hT : R.Tame) (h0 : R.Rb S'' ag'' V ε' {false} o2 = 1)
    (h1 : R.Rb S'' ag'' V ε' {true} o2 = 1) (hm : R.Rb S'' agM V ε' {false} o2 = 1) :
    ¬ R.phiSum.IGC := by
  intro hI
  have e := (hI S'' ag'' V wfV ε' Finset.univ false true (Finset.mem_univ _)
    (Finset.mem_univ _) o2).1
  have e' : R.phiSum.Rb S'' agM V ε' Finset.univ o2 = R.phiSum.Rb S'' ag'' V ε' Finset.univ o2 := e
  rw [phiSum_merged R hT, hm] at e'
  have := phiSum_univ_ge R hT o2
  rw [h0, h1, ← e'] at this
  norm_num at this

/-- (JFRpgr) fails for `R.φ` when both key holders get `1`: the pair has complete information
and no chance node -/
theorem phiSum_not_JFRpgr (R : RF K) (hT : R.Tame) (h0 : R.Rb S'' ag'' V ε' {false} o2 = 1)
    (h1 : R.Rb S'' ag'' V ε' {true} o2 = 1) : ¬ R.phiSum.JFRpgr := by
  intro hJ
  have h2 := hJ S'' ag'' V wfV ε' Finset.univ (GTree.perfectGroupRecall_of_ci ag'' _ complete)
    rfl o2 rfl
  have := phiSum_univ_ge R hT o2
  rw [h0, h1] at this
  linarith

/-- (JFRci) fails for `R.φ` when both key holders get `1` (complete information, no chance) -/
theorem phiSum_not_JFRci (R : RF ℚ) (hT : R.Tame) (h0 : R.Rb S'' ag'' V ε' {false} o2 = 1)
    (h1 : R.Rb S'' ag'' V ε' {true} o2 = 1) : ¬ R.phiSum.JFRci := by
  intro hJ
  have h2 := hJ S'' ag'' V wfV ε' Finset.univ complete o2 rfl (by decide +kernel)
  have := phiSum_univ_ge R hT o2
  rw [h0, h1] at this
  linarith

/-- (NSR) fails for `R.φ` whenever `R` has the axioms that charge the first key holder `1` at the
outcome where the pair played safe (`GSMlimit.shooter_one`) -/
theorem phiSum_not_NSR (R : RF K) (hT : R.Tame) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec)
    (hC : R.CFR) (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) : ¬ R.phiSum.NSR := by
  intro hN
  have e4 := shooter_one R hO hRel hI hC hA hL hIOAci
  have e6 : R.phiSum.Rb S'' ag'' V ε' Finset.univ o1 = 0 :=
    hN S'' ag'' V wfV ε' Finset.univ complete σV σV_safe o1 rfl o1_follows
  have := phiSum_univ_ge R hT o1
  rw [e4, e6] at this
  linarith [hT.Rb_nonneg S'' ag'' V ε' {true} o1]

end PhiTwoKeys

/-! ### The two-key values over every ordered field (cast from `ℚ`) -/

namespace PhiTwoKeys

open GSMlimit RF.ShootIAT

/-- the sequential two-key tree over `ℚ` and over `K` (decision and outcome nodes only) -/
def shJ : (J (K := ℚ)).SameShape (J (K := K)) :=
  show (GTree.decision (S := S'') none innerV : GTree S'' Bool ℚ).SameShape
    (GTree.decision (S := S'') none innerV : GTree S'' Bool K) from
  GTree.SameShape.decision (S := S'') (O := Bool) (K := ℚ) (L := K) none fun (k : Fin 2) =>
    match k with
    | 0 => .outcome false
    | 1 => .outcome true

def shV : (V (K := ℚ)).SameShape (V (K := K)) :=
  show (GTree.decision (S := S'') (some none) fun a => Option.elim a J fun k => (otherK k).relabel φ₂ :
      GTree S'' Bool ℚ).SameShape
    (GTree.decision (S := S'') (some none) fun a => Option.elim a J fun k => (otherK k).relabel φ₂ :
      GTree S'' Bool K) from
  GTree.SameShape.decision (S := S'') (O := Bool) (K := ℚ) (L := K) (some none)
    fun (a : Option (Fin 1)) => match a with
    | none => shJ
    | some _ => .outcome false

theorem shJ_isMap : (shJ (K := K)).IsMap (Rat.castHom K) := fun k => by
  fin_cases k <;> trivial

theorem shV_isMap : (shV (K := K)).IsMap (Rat.castHom K) := fun (a : Option (Fin 1)) => by
  rcases a with _ | _
  · exact shJ_isMap
  · trivial

theorem tr_o2 : (shV (K := K)).transport o2 = o2 := rfl

theorem castRb {I : Type} [DecidableEq I] {R : RF ℚ} {R' : RF K}
    (hc : R.IsCast (Rat.castHom K) R') (ag : OwnerMap S'' I) (G : Group I) {c : ℚ} {c' : K}
    (hcc : ((c : ℚ) : K) = c') (h : R.Rb S'' ag V ε' G o2 = c) : R'.Rb S'' ag V ε' G o2 = c' := by
  have e := (hc S'' ag _ _ shV shV_isMap ε' G o2).1
  rw [tr_o2, h] at e
  rw [e]; exact hcc

end PhiTwoKeys

open GSMlimit RF.ShootIAT in
/-- the two key holders and the pair each get `1` from eodpsuw.t at `o2`, over every ordered
field (cast from `eodpsuw_t_twoKeys` along `PhiTwoKeys.shV`) -/
theorem eodpsuw_t_twoKeys_K : (eodpsuw_t K).Rb S'' ag'' V ε' {false} o2 = 1 ∧
    (eodpsuw_t K).Rb S'' ag'' V ε' {true} o2 = 1 ∧ (eodpsuw_t K).Rb S'' ag'' V ε' Finset.univ o2 = 1 :=
  ⟨PhiTwoKeys.castRb (eodpsuw_t_isCast _ castQ_strictMono) _ _ (by norm_num) eodpsuw_t_twoKeys.1,
    PhiTwoKeys.castRb (eodpsuw_t_isCast _ castQ_strictMono) _ _ (by norm_num) eodpsuw_t_twoKeys.2.1,
    PhiTwoKeys.castRb (eodpsuw_t_isCast _ castQ_strictMono) _ _ (by norm_num) eodpsuw_t_twoKeys.2.2⟩

/-! ### eodpsuw.tφ -/

theorem eodpsuw_t_tame : (eodpsuw_t K).Tame := RF.atomClosure_tame _ eodpsuw_ownOnly (eodpsuw_tame _)
theorem eodpsuw_t_sigLocal : (eodpsuw_t K).SigLocal := RF.atomClosure_sigLocal _ eodpsuw_ownOnly

theorem eodpsuw_t_phi_GA : (eodpsuw_t ℚ).phiSum.GA := RF.phiSum_GA _
theorem eodpsuw_t_phi_GSM : (eodpsuw_t ℚ).phiSum.GSM := RF.phiSum_GSM_of_GSM _ eodpsuw_t_GSM
theorem eodpsuw_t_phi_GSA : (eodpsuw_t ℚ).phiSum.GSA := RF.phiSum_GSA_of_GSM _ eodpsuw_t_GSM
theorem eodpsuw_t_phi_Anon : (eodpsuw_t ℚ).phiSum.Anon := RF.phiSum_Anon _ eodpsuw_t_Anon
theorem eodpsuw_t_phi_Relabel : (eodpsuw_t ℚ).phiSum.Relabel := RF.phiSum_Relabel _ eodpsuw_t_Relabel
theorem eodpsuw_t_phi_OCon : (eodpsuw_t ℚ).phiSum.OCon := RF.phiSum_OCon _ eodpsuw_t_OCon
theorem eodpsuw_t_phi_ULI : (eodpsuw_t ℚ).phiSum.ULI := RF.phiSum_ULI _ eodpsuw_t_ULI eodpsuw_t_sigLocal
theorem eodpsuw_t_phi_ICPs : (eodpsuw_t ℚ).phiSum.ICPs := RF.phiSum_ICPs _ eodpsuw_t_ICPs
theorem eodpsuw_t_phi_INA : (eodpsuw_t ℚ).phiSum.INA := RF.phiSum_INA _ eodpsuw_t_INA
theorem eodpsuw_t_phi_INP : (eodpsuw_t ℚ).phiSum.INP := RF.phiSum_INP _ eodpsuw_t_INP
theorem eodpsuw_t_phi_Reindex : (eodpsuw_t ℚ).phiSum.Reindex := RF.phiSum_Reindex _ eodpsuw_t_Reindex
theorem eodpsuw_t_phi_IND : (eodpsuw_t K).phiSum.IND := RF.phiSum_IND _ eodpsuw_t_IND
theorem eodpsuw_t_phi_IAT : (eodpsuw_t ℚ).phiSum.IAT := RF.phiSum_IAT _ eodpsuw_t_IAT
theorem eodpsuw_t_phi_BIL : (eodpsuw_t ℚ).phiSum.BIL := RF.phiSum_BIL _ eodpsuw_t_BIL
theorem eodpsuw_t_phi_NRV1 : (eodpsuw_t ℚ).phiSum.NRV1 :=
  RF.phiSum_NRV1 _ (RF.NRV1_of_NRVSumAll _ eodpsuw_t_NRVSumAll) (RF.RbEmptyZeroNU.of_tame _ eodpsuw_t_tame)
theorem eodpsuw_t_phi_NRVSumAll : (eodpsuw_t K).phiSum.NRVSumAll :=
  RF.phiSum_NRVSumAll _ (RF.NRV1_of_NRVSumAll _ eodpsuw_t_NRVSumAll) (RF.RbEmptyZeroNU.of_tame _ eodpsuw_t_tame)
theorem eodpsuw_t_phi_NRV : (eodpsuw_t ℚ).phiSum.NRV :=
  RF.phiSum_NRV_of_NRV1 _ (RF.NRV1_of_NRVSumAll _ eodpsuw_t_NRVSumAll) (RF.RbEmptyZeroNU.of_tame _ eodpsuw_t_tame)
theorem eodpsuw_t_phi_Norm : (eodpsuw_t ℚ).phiSum.Norm :=
  (RF.phiSum_Norm_iff (RF.EmptyZero.of_tame _ eodpsuw_t_tame)).2 eodpsuw_t_Norm
theorem eodpsuw_t_phi_NWT : (eodpsuw_t ℚ).phiSum.NWT :=
  (RF.phiSum_NWT_iff (RF.EmptyZero.of_tame _ eodpsuw_t_tame)).2 eodpsuw_t_NWT
theorem eodpsuw_t_phi_NUT : (eodpsuw_t ℚ).phiSum.NUT :=
  (RF.phiSum_NUT_iff (RF.EmptyZero.of_tame _ eodpsuw_t_tame)).2 eodpsuw_t_NUT
theorem eodpsuw_t_phi_UFR : (eodpsuw_t ℚ).phiSum.UFR :=
  (RF.phiSum_UFR_iff (RF.EmptyZero.of_tame _ eodpsuw_t_tame)).2 eodpsuw_t_UFR
theorem eodpsuw_t_phi_CFR : (eodpsuw_t ℚ).phiSum.CFR :=
  (RF.phiSum_CFR_iff (RF.EmptyZero.of_tame _ eodpsuw_t_tame)).2 eodpsuw_t_CFR
theorem eodpsuw_t_phi_OPR : (eodpsuw_t ℚ).phiSum.OPR :=
  (RF.phiSum_OPR_iff (RF.EmptyZero.of_tame _ eodpsuw_t_tame)).2 eodpsuw_t_OPR
theorem eodpsuw_t_phi_MAR : (eodpsuw_t ℚ).phiSum.MAR :=
  (RF.phiSum_MAR_iff (RF.EmptyZero.of_tame _ eodpsuw_t_tame)).2 eodpsuw_t_MAR

/-- the pair's eodpsuw value `2` in Rock throwing, over every ordered field (cast from `ℚ`) -/
theorem eodpsuw_throw_pair_K : (eodpsuw (ownerInfos K)).Rb Examples.Throw.Sg Examples.Throw.ag
    Examples.Throw.TK Examples.Throw.ε Examples.Throw.Gij Examples.Throw.v6K = 2 := by
  have e := (eodpsuw_isCast (Rat.castHom K) castQ_strictMono Examples.Throw.Sg Examples.Throw.ag _ _
    (Examples.Throw.shape (K := ℚ) (L := K)) (Examples.Throw.shape_isMap _) Examples.Throw.ε Examples.Throw.Gij
    Examples.Throw.v6K).1
  have e2 : (eodpsuw (ownerInfos ℚ)).Rb Examples.Throw.Sg Examples.Throw.ag Examples.Throw.TK
      Examples.Throw.ε Examples.Throw.Gij Examples.Throw.v6K = 2 := eodpsuw_throw_pair
  rw [e2] at e
  rw [show Examples.Throw.shape.transport Examples.Throw.v6K = Examples.Throw.v6K from rfl] at e
  rw [e]; norm_num

theorem eodksuw_throw_pair_K : (eodksuw (ownerInfos K)).Rb Examples.Throw.Sg Examples.Throw.ag
    Examples.Throw.TK Examples.Throw.ε Examples.Throw.Gij Examples.Throw.v6K = 2 := by
  have e := (eodksuw_isCast (Rat.castHom K) castQ_strictMono Examples.Throw.Sg Examples.Throw.ag _ _
    (Examples.Throw.shape (K := ℚ) (L := K)) (Examples.Throw.shape_isMap _) Examples.Throw.ε Examples.Throw.Gij
    Examples.Throw.v6K).1
  have e2 : (eodksuw (ownerInfos ℚ)).Rb Examples.Throw.Sg Examples.Throw.ag Examples.Throw.TK
      Examples.Throw.ε Examples.Throw.Gij Examples.Throw.v6K = 2 := Examples.Throw.Rb_eodksuw_v6_ij
  rw [e2] at e
  rw [show Examples.Throw.shape.transport Examples.Throw.v6K = Examples.Throw.v6K from rfl] at e
  rw [e]; norm_num

theorem eodpsuw_t_phi_not_JFR : ¬ (eodpsuw_t K).phiSum.JFR :=
  RF.phiSum_not_JFR _ eodpsuw_t_sigLocal eodpsuw_t_tame (by
    have h2 := (eodpsuw_le_eodpsuw_t Examples.Throw.Sg Examples.Throw.ag (Examples.Throw.TK (K := K)) Examples.Throw.ε
      Examples.Throw.Gij Examples.Throw.v6K).1
    rw [eodpsuw_throw_pair_K] at h2
    exact lt_of_lt_of_le (by norm_num) h2)
theorem eodpsuw_t_phi_ICT : (eodpsuw_t ℚ).phiSum.ICT := RF.phiSum_ICT _ eodpsuw_t_ICT

open GSMlimit RF.ShootIAT in
theorem eodpsuw_t_phi_not_IGC : ¬ (eodpsuw_t K).phiSum.IGC :=
  PhiTwoKeys.phiSum_not_IGC _ eodpsuw_t_tame
    (PhiTwoKeys.castRb (eodpsuw_t_isCast _ castQ_strictMono) _ _ (by norm_num) eodpsuw_t_twoKeys.1)
    (PhiTwoKeys.castRb (eodpsuw_t_isCast _ castQ_strictMono) _ _ (by norm_num) eodpsuw_t_twoKeys.2.1)
    (PhiTwoKeys.castRb (eodpsuw_t_isCast _ castQ_strictMono) _ _ (by norm_num) PhiTwoKeys.eodpsuw_t_merged)
theorem eodpsuw_t_phi_not_JFRpgr : ¬ (eodpsuw_t K).phiSum.JFRpgr :=
  PhiTwoKeys.phiSum_not_JFRpgr _ eodpsuw_t_tame
    (PhiTwoKeys.castRb (eodpsuw_t_isCast _ castQ_strictMono) _ _ (by norm_num) eodpsuw_t_twoKeys.1)
    (PhiTwoKeys.castRb (eodpsuw_t_isCast _ castQ_strictMono) _ _ (by norm_num) eodpsuw_t_twoKeys.2.1)
theorem eodpsuw_t_phi_not_NSR : ¬ (eodpsuw_t K).phiSum.NSR :=
  PhiTwoKeys.phiSum_not_NSR _ eodpsuw_t_tame eodpsuw_t_OCon eodpsuw_t_Relabel eodpsuw_t_IATdec
    (RF.IsCast.cfr_pos (eodpsuw_t_isCast _ castQ_strictMono) eodpsuw_t_CFR) eodpsuw_t_Anon
    eodpsuw_t_ULI eodpsuw_t_IOAci

/-! ### eodksuw.tφ -/

theorem eodksuw_t_tame : (eodksuw_t K).Tame := RF.atomClosure_tame _ eodksuw_ownOnly (eodksuw_tame _)
theorem eodksuw_t_sigLocal : (eodksuw_t K).SigLocal := RF.atomClosure_sigLocal _ eodksuw_ownOnly

theorem eodksuw_t_phi_GA : (eodksuw_t ℚ).phiSum.GA := RF.phiSum_GA _
theorem eodksuw_t_phi_GSM : (eodksuw_t ℚ).phiSum.GSM := RF.phiSum_GSM_of_GSM _ eodksuw_t_GSM
theorem eodksuw_t_phi_GSA : (eodksuw_t ℚ).phiSum.GSA := RF.phiSum_GSA_of_GSM _ eodksuw_t_GSM
theorem eodksuw_t_phi_Anon : (eodksuw_t ℚ).phiSum.Anon := RF.phiSum_Anon _ eodksuw_t_Anon
theorem eodksuw_t_phi_Relabel : (eodksuw_t ℚ).phiSum.Relabel := RF.phiSum_Relabel _ eodksuw_t_Relabel
theorem eodksuw_t_phi_OCon : (eodksuw_t ℚ).phiSum.OCon := RF.phiSum_OCon _ eodksuw_t_OCon
theorem eodksuw_t_phi_ULI : (eodksuw_t ℚ).phiSum.ULI := RF.phiSum_ULI _ eodksuw_t_ULI eodksuw_t_sigLocal
theorem eodksuw_t_phi_ICPs : (eodksuw_t ℚ).phiSum.ICPs := RF.phiSum_ICPs _ eodksuw_t_ICPs
theorem eodksuw_t_phi_INA : (eodksuw_t ℚ).phiSum.INA := RF.phiSum_INA _ eodksuw_t_INA
theorem eodksuw_t_phi_INP : (eodksuw_t ℚ).phiSum.INP := RF.phiSum_INP _ eodksuw_t_INP
theorem eodksuw_t_phi_Reindex : (eodksuw_t ℚ).phiSum.Reindex := RF.phiSum_Reindex _ eodksuw_t_Reindex
theorem eodksuw_t_phi_IND : (eodksuw_t ℚ).phiSum.IND := RF.phiSum_IND _ eodksuw_t_IND
theorem eodksuw_t_phi_IAT : (eodksuw_t ℚ).phiSum.IAT := RF.phiSum_IAT _ eodksuw_t_IAT
theorem eodksuw_t_phi_BIL : (eodksuw_t ℚ).phiSum.BIL := RF.phiSum_BIL _ eodksuw_t_BIL
theorem eodksuw_t_phi_NRV1 : (eodksuw_t ℚ).phiSum.NRV1 :=
  RF.phiSum_NRV1 _ (RF.NRV1_of_NRVSumAll _ eodksuw_t_NRVSumAll) (RF.RbEmptyZeroNU.of_tame _ eodksuw_t_tame)
theorem eodksuw_t_phi_NRVSumAll : (eodksuw_t ℚ).phiSum.NRVSumAll :=
  RF.phiSum_NRVSumAll _ (RF.NRV1_of_NRVSumAll _ eodksuw_t_NRVSumAll) (RF.RbEmptyZeroNU.of_tame _ eodksuw_t_tame)
theorem eodksuw_t_phi_NRV : (eodksuw_t ℚ).phiSum.NRV :=
  RF.phiSum_NRV_of_NRV1 _ (RF.NRV1_of_NRVSumAll _ eodksuw_t_NRVSumAll) (RF.RbEmptyZeroNU.of_tame _ eodksuw_t_tame)
theorem eodksuw_t_phi_Norm : (eodksuw_t ℚ).phiSum.Norm :=
  (RF.phiSum_Norm_iff (RF.EmptyZero.of_tame _ eodksuw_t_tame)).2 eodksuw_t_Norm
theorem eodksuw_t_phi_NWT : (eodksuw_t ℚ).phiSum.NWT :=
  (RF.phiSum_NWT_iff (RF.EmptyZero.of_tame _ eodksuw_t_tame)).2 eodksuw_t_NWT
theorem eodksuw_t_phi_NUT : (eodksuw_t ℚ).phiSum.NUT :=
  (RF.phiSum_NUT_iff (RF.EmptyZero.of_tame _ eodksuw_t_tame)).2 eodksuw_t_NUT
theorem eodksuw_t_phi_UFR : (eodksuw_t ℚ).phiSum.UFR :=
  (RF.phiSum_UFR_iff (RF.EmptyZero.of_tame _ eodksuw_t_tame)).2 eodksuw_t_UFR
theorem eodksuw_t_phi_CFR : (eodksuw_t ℚ).phiSum.CFR :=
  (RF.phiSum_CFR_iff (RF.EmptyZero.of_tame _ eodksuw_t_tame)).2 eodksuw_t_CFR
theorem eodksuw_t_phi_OPR : (eodksuw_t ℚ).phiSum.OPR :=
  (RF.phiSum_OPR_iff (RF.EmptyZero.of_tame _ eodksuw_t_tame)).2 eodksuw_t_OPR
theorem eodksuw_t_phi_MAR : (eodksuw_t ℚ).phiSum.MAR :=
  (RF.phiSum_MAR_iff (RF.EmptyZero.of_tame _ eodksuw_t_tame)).2 eodksuw_t_MAR
theorem eodksuw_t_phi_ICT : (eodksuw_t ℚ).phiSum.ICT := RF.phiSum_ICT _ eodksuw_t_ICT

theorem eodksuw_t_phi_not_JFR : ¬ (eodksuw_t K).phiSum.JFR :=
  RF.phiSum_not_JFR _ eodksuw_t_sigLocal eodksuw_t_tame (by
    have h2 := (eodksuw_le_eodksuw_t Examples.Throw.Sg Examples.Throw.ag (Examples.Throw.TK (K := K)) Examples.Throw.ε
      Examples.Throw.Gij Examples.Throw.v6K).1
    rw [eodksuw_throw_pair_K] at h2
    exact lt_of_lt_of_le (by norm_num) h2)
theorem eodksuw_t_phi_not_IGC : ¬ (eodksuw_t K).phiSum.IGC :=
  PhiTwoKeys.phiSum_not_IGC _ eodksuw_t_tame
    (PhiTwoKeys.castRb (eodksuw_t_isCast _ castQ_strictMono) _ _ (by norm_num) eodksuw_t_twoKeys.1)
    (PhiTwoKeys.castRb (eodksuw_t_isCast _ castQ_strictMono) _ _ (by norm_num) eodksuw_t_twoKeys.2.1)
    (PhiTwoKeys.castRb (eodksuw_t_isCast _ castQ_strictMono) _ _ (by norm_num) PhiTwoKeys.eodksuw_t_merged)
theorem eodksuw_t_phi_not_JFRpgr : ¬ (eodksuw_t ℚ).phiSum.JFRpgr :=
  PhiTwoKeys.phiSum_not_JFRpgr _ eodksuw_t_tame eodksuw_t_twoKeys.1 eodksuw_t_twoKeys.2.1
theorem eodksuw_t_phi_not_NSR : ¬ (eodksuw_t K).phiSum.NSR :=
  PhiTwoKeys.phiSum_not_NSR _ eodksuw_t_tame eodksuw_t_OCon eodksuw_t_Relabel eodksuw_t_IATdec
    (RF.IsCast.cfr_pos (eodksuw_t_isCast _ castQ_strictMono) eodksuw_t_CFR) eodksuw_t_Anon
    eodksuw_t_ULI eodksuw_t_IOAci

/-! ### odrsuw.φ -/

theorem odrsuw_phi_GA : (odrsuw (ownerInfos ℚ)).phiSum.GA := RF.phiSum_GA _
theorem odrsuw_phi_GSM : (odrsuw (ownerInfos ℚ)).phiSum.GSM := RF.phiSum_GSM_of_tame _ (odrsuw_tame _)
theorem odrsuw_phi_GSA : (odrsuw (ownerInfos ℚ)).phiSum.GSA := RF.phiSum_GSA_of_tame _ (odrsuw_tame _)
theorem odrsuw_phi_ULI : (odrsuw (ownerInfos ℚ)).phiSum.ULI := RF.phiSum_ULI _ odrsuw_ULI (RF.SigLocal.of_ownOnly _ odrsuw_ownOnly)
theorem odrsuw_phi_Anon : (odrsuw (ownerInfos ℚ)).phiSum.Anon := RF.phiSum_Anon _ odrsuw_Anon
theorem odrsuw_phi_Relabel : (odrsuw (ownerInfos ℚ)).phiSum.Relabel := RF.phiSum_Relabel _ odrsuw_Relabel
theorem odrsuw_phi_OCon : (odrsuw (ownerInfos ℚ)).phiSum.OCon := RF.phiSum_OCon _ odrsuw_OCon
theorem odrsuw_phi_ICPs : (odrsuw (ownerInfos ℚ)).phiSum.ICPs := RF.phiSum_ICPs _ odrsuw_ICPs
theorem odrsuw_phi_INA : (odrsuw (ownerInfos ℚ)).phiSum.INA := RF.phiSum_INA _ odrsuw_INA
theorem odrsuw_phi_INP : (odrsuw (ownerInfos ℚ)).phiSum.INP := RF.phiSum_INP _ odrsuw_INP
theorem odrsuw_phi_Reindex : (odrsuw (ownerInfos ℚ)).phiSum.Reindex := RF.phiSum_Reindex _ odrsuw_Reindex
theorem odrsuw_phi_IND : (odrsuw (ownerInfos ℚ)).phiSum.IND := RF.phiSum_IND _ odrsuw_IND
theorem odrsuw_phi_IAT : (odrsuw (ownerInfos ℚ)).phiSum.IAT := RF.phiSum_IAT _ odrsuw_IAT
theorem odrsuw_phi_IST : (odrsuw (ownerInfos ℚ)).phiSum.IST := RF.phiSum_IST _ odrsuw_IST
theorem odrsuw_phi_IZP : (odrsuw (ownerInfos ℚ)).phiSum.IZP := RF.phiSum_IZP _ odrsuw_IZP
theorem odrsuw_phi_IZP' : (odrsuw (ownerInfos ℚ)).phiSum.IZP' := RF.phiSum_IZP' _ odrsuw_IZP'
theorem odrsuw_phi_BIL : (odrsuw (ownerInfos ℚ)).phiSum.BIL := RF.phiSum_BIL _ (odrsuw_BIL _)
theorem odrsuw_phi_NRVSumAll : (odrsuw (ownerInfos ℚ)).phiSum.NRVSumAll :=
  RF.phiSum_NRVSumAll _ (RF.NRV1_of_NRVSumAll _ (odrsuw_NRVSumAll _)) (RF.RbEmptyZeroNU.of_tame _ (odrsuw_tame _))
theorem odrsuw_phi_Norm : (odrsuw (ownerInfos ℚ)).phiSum.Norm :=
  (RF.phiSum_Norm_iff (RF.EmptyZero.of_tame _ (odrsuw_tame _))).2 odrsuw_Norm
theorem odrsuw_phi_NWT : (odrsuw (ownerInfos ℚ)).phiSum.NWT :=
  (RF.phiSum_NWT_iff (RF.EmptyZero.of_tame _ (odrsuw_tame _))).2 odrsuw_NWT
theorem odrsuw_phi_NUT : (odrsuw (ownerInfos ℚ)).phiSum.NUT :=
  (RF.phiSum_NUT_iff (RF.EmptyZero.of_tame _ (odrsuw_tame _))).2 odrsuw_NUT
theorem odrsuw_phi_UFR : (odrsuw (ownerInfos ℚ)).phiSum.UFR :=
  (RF.phiSum_UFR_iff (RF.EmptyZero.of_tame _ (odrsuw_tame _))).2 odrsuw_UFR
theorem odrsuw_phi_CFR : (odrsuw (ownerInfos ℚ)).phiSum.CFR :=
  (RF.phiSum_CFR_iff (RF.EmptyZero.of_tame _ (odrsuw_tame _))).2 odrsuw_CFR
theorem odrsuw_phi_OPR : (odrsuw (ownerInfos ℚ)).phiSum.OPR :=
  (RF.phiSum_OPR_iff (RF.EmptyZero.of_tame _ (odrsuw_tame _))).2 odrsuw_OPR
theorem odrsuw_phi_MAR : (odrsuw (ownerInfos ℚ)).phiSum.MAR :=
  (RF.phiSum_MAR_iff (RF.EmptyZero.of_tame _ (odrsuw_tame _))).2 odrsuw_MAR

/-! ### eodpsuw.φ -/

theorem eodpsuw_phi_GA : (eodpsuw (ownerInfos ℚ)).phiSum.GA := RF.phiSum_GA _
theorem eodpsuw_phi_GSM : (eodpsuw (ownerInfos ℚ)).phiSum.GSM := RF.phiSum_GSM_of_tame _ (eodpsuw_tame _)
theorem eodpsuw_phi_GSA : (eodpsuw (ownerInfos ℚ)).phiSum.GSA := RF.phiSum_GSA_of_tame _ (eodpsuw_tame _)
theorem eodpsuw_phi_ULI : (eodpsuw (ownerInfos ℚ)).phiSum.ULI := RF.phiSum_ULI _ eodpsuw_ULI (RF.SigLocal.of_ownOnly _ eodpsuw_ownOnly)
theorem eodpsuw_phi_Anon : (eodpsuw (ownerInfos ℚ)).phiSum.Anon := RF.phiSum_Anon _ eodpsuw_Anon
theorem eodpsuw_phi_Relabel : (eodpsuw (ownerInfos ℚ)).phiSum.Relabel := RF.phiSum_Relabel _ eodpsuw_Relabel
theorem eodpsuw_phi_OCon : (eodpsuw (ownerInfos ℚ)).phiSum.OCon := RF.phiSum_OCon _ eodpsuw_OCon
theorem eodpsuw_phi_ICPs : (eodpsuw (ownerInfos ℚ)).phiSum.ICPs := RF.phiSum_ICPs _ eodpsuw_ICPs
theorem eodpsuw_phi_INA : (eodpsuw (ownerInfos ℚ)).phiSum.INA := RF.phiSum_INA _ eodpsuw_INA
theorem eodpsuw_phi_INP : (eodpsuw (ownerInfos ℚ)).phiSum.INP := RF.phiSum_INP _ eodpsuw_INP
theorem eodpsuw_phi_Reindex : (eodpsuw (ownerInfos ℚ)).phiSum.Reindex := RF.phiSum_Reindex _ eodpsuw_Reindex
theorem eodpsuw_phi_IND : (eodpsuw (ownerInfos ℚ)).phiSum.IND := RF.phiSum_IND _ eodpsuw_IND
theorem eodpsuw_phi_IAT : (eodpsuw (ownerInfos ℚ)).phiSum.IAT := RF.phiSum_IAT _ eodpsuw_IAT
theorem eodpsuw_phi_IST : (eodpsuw (ownerInfos ℚ)).phiSum.IST := RF.phiSum_IST _ eodpsuw_IST
theorem eodpsuw_phi_IZP : (eodpsuw (ownerInfos ℚ)).phiSum.IZP := RF.phiSum_IZP _ eodpsuw_IZP
theorem eodpsuw_phi_IZP' : (eodpsuw (ownerInfos ℚ)).phiSum.IZP' := RF.phiSum_IZP' _ eodpsuw_IZP'
theorem eodpsuw_phi_ICT : (eodpsuw (ownerInfos ℚ)).phiSum.ICT := RF.phiSum_ICT _ eodpsuw_ICT
theorem eodpsuw_phi_BIL : (eodpsuw (ownerInfos ℚ)).phiSum.BIL := RF.phiSum_BIL _ (eodpsuw_BIL _)
theorem eodpsuw_phi_NRVSumAll : (eodpsuw (ownerInfos ℚ)).phiSum.NRVSumAll :=
  RF.phiSum_NRVSumAll _ (RF.NRV1_of_NRVSumAll _ eodpsuw_NRVSumAll) (RF.RbEmptyZeroNU.of_tame _ (eodpsuw_tame _))
theorem eodpsuw_phi_Norm : (eodpsuw (ownerInfos ℚ)).phiSum.Norm :=
  (RF.phiSum_Norm_iff (RF.EmptyZero.of_tame _ (eodpsuw_tame _))).2 eodpsuw_Norm
theorem eodpsuw_phi_NWT : (eodpsuw (ownerInfos ℚ)).phiSum.NWT :=
  (RF.phiSum_NWT_iff (RF.EmptyZero.of_tame _ (eodpsuw_tame _))).2 eodpsuw_NWT
theorem eodpsuw_phi_NUT : (eodpsuw (ownerInfos ℚ)).phiSum.NUT :=
  (RF.phiSum_NUT_iff (RF.EmptyZero.of_tame _ (eodpsuw_tame _))).2 eodpsuw_NUT
theorem eodpsuw_phi_UFR : (eodpsuw (ownerInfos ℚ)).phiSum.UFR :=
  (RF.phiSum_UFR_iff (RF.EmptyZero.of_tame _ (eodpsuw_tame _))).2 eodpsuw_UFR
theorem eodpsuw_phi_CFR : (eodpsuw (ownerInfos ℚ)).phiSum.CFR :=
  (RF.phiSum_CFR_iff (RF.EmptyZero.of_tame _ (eodpsuw_tame _))).2 eodpsuw_CFR
theorem eodpsuw_phi_OPR : (eodpsuw (ownerInfos ℚ)).phiSum.OPR :=
  (RF.phiSum_OPR_iff (RF.EmptyZero.of_tame _ (eodpsuw_tame _))).2 eodpsuw_OPR
theorem eodpsuw_phi_MAR : (eodpsuw (ownerInfos ℚ)).phiSum.MAR :=
  (RF.phiSum_MAR_iff (RF.EmptyZero.of_tame _ (eodpsuw_tame _))).2 eodpsuw_MAR

/-! ### eodksuw.φ -/

theorem eodksuw_phi_GA : (eodksuw (ownerInfos ℚ)).phiSum.GA := RF.phiSum_GA _
theorem eodksuw_phi_GSM : (eodksuw (ownerInfos ℚ)).phiSum.GSM := RF.phiSum_GSM_of_tame _ (eodksuw_tame _)
theorem eodksuw_phi_GSA : (eodksuw (ownerInfos ℚ)).phiSum.GSA := RF.phiSum_GSA_of_tame _ (eodksuw_tame _)
theorem eodksuw_phi_ULI : (eodksuw (ownerInfos ℚ)).phiSum.ULI := RF.phiSum_ULI _ eodksuw_ULI (RF.SigLocal.of_ownOnly _ eodksuw_ownOnly)
theorem eodksuw_phi_Anon : (eodksuw (ownerInfos ℚ)).phiSum.Anon := RF.phiSum_Anon _ eodksuw_Anon
theorem eodksuw_phi_Relabel : (eodksuw (ownerInfos ℚ)).phiSum.Relabel := RF.phiSum_Relabel _ eodksuw_Relabel
theorem eodksuw_phi_OCon : (eodksuw (ownerInfos ℚ)).phiSum.OCon := RF.phiSum_OCon _ eodksuw_OCon
theorem eodksuw_phi_ICPs : (eodksuw (ownerInfos ℚ)).phiSum.ICPs := RF.phiSum_ICPs _ eodksuw_ICPs
theorem eodksuw_phi_INA : (eodksuw (ownerInfos ℚ)).phiSum.INA := RF.phiSum_INA _ eodksuw_INA
theorem eodksuw_phi_INP : (eodksuw (ownerInfos ℚ)).phiSum.INP := RF.phiSum_INP _ eodksuw_INP
theorem eodksuw_phi_Reindex : (eodksuw (ownerInfos ℚ)).phiSum.Reindex := RF.phiSum_Reindex _ eodksuw_Reindex
theorem eodksuw_phi_IND : (eodksuw (ownerInfos ℚ)).phiSum.IND := RF.phiSum_IND _ eodksuw_IND
theorem eodksuw_phi_IAT : (eodksuw (ownerInfos ℚ)).phiSum.IAT := RF.phiSum_IAT _ eodksuw_IAT
theorem eodksuw_phi_IST : (eodksuw (ownerInfos ℚ)).phiSum.IST := RF.phiSum_IST _ eodksuw_IST
theorem eodksuw_phi_IZP : (eodksuw (ownerInfos ℚ)).phiSum.IZP := RF.phiSum_IZP _ eodksuw_IZP
theorem eodksuw_phi_IZP' : (eodksuw (ownerInfos ℚ)).phiSum.IZP' := RF.phiSum_IZP' _ eodksuw_IZP'
theorem eodksuw_phi_ICT : (eodksuw (ownerInfos ℚ)).phiSum.ICT := RF.phiSum_ICT _ eodksuw_ICT
theorem eodksuw_phi_BIL : (eodksuw (ownerInfos ℚ)).phiSum.BIL := RF.phiSum_BIL _ (eodksuw_BIL _)
theorem eodksuw_phi_NRVSumAll : (eodksuw (ownerInfos ℚ)).phiSum.NRVSumAll :=
  RF.phiSum_NRVSumAll _ (RF.NRV1_of_NRVSumAll _ eodksuw_NRVSumAll) (RF.RbEmptyZeroNU.of_tame _ (eodksuw_tame _))
theorem eodksuw_phi_Norm : (eodksuw (ownerInfos ℚ)).phiSum.Norm :=
  (RF.phiSum_Norm_iff (RF.EmptyZero.of_tame _ (eodksuw_tame _))).2 eodksuw_Norm
theorem eodksuw_phi_NWT : (eodksuw (ownerInfos ℚ)).phiSum.NWT :=
  (RF.phiSum_NWT_iff (RF.EmptyZero.of_tame _ (eodksuw_tame _))).2 eodksuw_NWT
theorem eodksuw_phi_NUT : (eodksuw (ownerInfos ℚ)).phiSum.NUT :=
  (RF.phiSum_NUT_iff (RF.EmptyZero.of_tame _ (eodksuw_tame _))).2 eodksuw_NUT
theorem eodksuw_phi_UFR : (eodksuw (ownerInfos ℚ)).phiSum.UFR :=
  (RF.phiSum_UFR_iff (RF.EmptyZero.of_tame _ (eodksuw_tame _))).2 eodksuw_UFR
theorem eodksuw_phi_CFR : (eodksuw (ownerInfos ℚ)).phiSum.CFR :=
  (RF.phiSum_CFR_iff (RF.EmptyZero.of_tame _ (eodksuw_tame _))).2 eodksuw_CFR
theorem eodksuw_phi_OPR : (eodksuw (ownerInfos ℚ)).phiSum.OPR :=
  (RF.phiSum_OPR_iff (RF.EmptyZero.of_tame _ (eodksuw_tame _))).2 eodksuw_OPR
theorem eodksuw_phi_MAR : (eodksuw (ownerInfos ℚ)).phiSum.MAR :=
  (RF.phiSum_MAR_iff (RF.EmptyZero.of_tame _ (eodksuw_tame _))).2 eodksuw_MAR

/-! ### odrsuw.tφ -/

theorem odrsuw_t_phi_GA : (odrsuw_t ℚ).phiSum.GA := RF.phiSum_GA _
theorem odrsuw_t_phi_GSM : (odrsuw_t ℚ).phiSum.GSM := RF.phiSum_GSM_of_tame _ (RF.atomClosure_tame _ odrsuw_ownOnly (odrsuw_tame _))
theorem odrsuw_t_phi_GSA : (odrsuw_t ℚ).phiSum.GSA := RF.phiSum_GSA_of_tame _ (RF.atomClosure_tame _ odrsuw_ownOnly (odrsuw_tame _))
theorem odrsuw_t_phi_ULI : (odrsuw_t ℚ).phiSum.ULI := RF.phiSum_ULI _ odrsuw_t_ULI (RF.atomClosure_sigLocal _ odrsuw_ownOnly)
theorem odrsuw_t_phi_Anon : (odrsuw_t ℚ).phiSum.Anon := RF.phiSum_Anon _ odrsuw_t_Anon
theorem odrsuw_t_phi_Relabel : (odrsuw_t ℚ).phiSum.Relabel := RF.phiSum_Relabel _ odrsuw_t_Relabel
theorem odrsuw_t_phi_OCon : (odrsuw_t ℚ).phiSum.OCon := RF.phiSum_OCon _ odrsuw_t_OCon
theorem odrsuw_t_phi_ICPs : (odrsuw_t ℚ).phiSum.ICPs := RF.phiSum_ICPs _ odrsuw_t_ICPs
theorem odrsuw_t_phi_INA : (odrsuw_t ℚ).phiSum.INA := RF.phiSum_INA _ odrsuw_t_INA
theorem odrsuw_t_phi_INP : (odrsuw_t ℚ).phiSum.INP := RF.phiSum_INP _ odrsuw_t_INP
theorem odrsuw_t_phi_Reindex : (odrsuw_t ℚ).phiSum.Reindex := RF.phiSum_Reindex _ odrsuw_t_Reindex
theorem odrsuw_t_phi_IND : (odrsuw_t ℚ).phiSum.IND := RF.phiSum_IND _ odrsuw_t_IND
theorem odrsuw_t_phi_IAT : (odrsuw_t ℚ).phiSum.IAT := RF.phiSum_IAT _ odrsuw_t_IAT
theorem odrsuw_t_phi_BIL : (odrsuw_t ℚ).phiSum.BIL := RF.phiSum_BIL _ odrsuw_t_BIL
theorem odrsuw_t_phi_NRVSumAll : (odrsuw_t ℚ).phiSum.NRVSumAll :=
  RF.phiSum_NRVSumAll _ (RF.NRV1_of_NRVSumAll _ odrsuw_t_NRVSumAll) (RF.RbEmptyZeroNU.of_tame _ (RF.atomClosure_tame _ odrsuw_ownOnly (odrsuw_tame _)))
theorem odrsuw_t_phi_Norm : (odrsuw_t ℚ).phiSum.Norm :=
  (RF.phiSum_Norm_iff (RF.EmptyZero.of_tame _ (RF.atomClosure_tame _ odrsuw_ownOnly (odrsuw_tame _)))).2 odrsuw_t_Norm
theorem odrsuw_t_phi_NWT : (odrsuw_t ℚ).phiSum.NWT :=
  (RF.phiSum_NWT_iff (RF.EmptyZero.of_tame _ (RF.atomClosure_tame _ odrsuw_ownOnly (odrsuw_tame _)))).2 odrsuw_t_NWT
theorem odrsuw_t_phi_NUT : (odrsuw_t ℚ).phiSum.NUT :=
  (RF.phiSum_NUT_iff (RF.EmptyZero.of_tame _ (RF.atomClosure_tame _ odrsuw_ownOnly (odrsuw_tame _)))).2 odrsuw_t_NUT
theorem odrsuw_t_phi_UFR : (odrsuw_t ℚ).phiSum.UFR :=
  (RF.phiSum_UFR_iff (RF.EmptyZero.of_tame _ (RF.atomClosure_tame _ odrsuw_ownOnly (odrsuw_tame _)))).2 odrsuw_t_UFR
theorem odrsuw_t_phi_CFR : (odrsuw_t ℚ).phiSum.CFR :=
  (RF.phiSum_CFR_iff (RF.EmptyZero.of_tame _ (RF.atomClosure_tame _ odrsuw_ownOnly (odrsuw_tame _)))).2 odrsuw_t_CFR
theorem odrsuw_t_phi_OPR : (odrsuw_t ℚ).phiSum.OPR :=
  (RF.phiSum_OPR_iff (RF.EmptyZero.of_tame _ (RF.atomClosure_tame _ odrsuw_ownOnly (odrsuw_tame _)))).2 odrsuw_t_OPR
theorem odrsuw_t_phi_MAR : (odrsuw_t ℚ).phiSum.MAR :=
  (RF.phiSum_MAR_iff (RF.EmptyZero.of_tame _ (RF.atomClosure_tame _ odrsuw_ownOnly (odrsuw_tame _)))).2 odrsuw_t_MAR

/-! ### strict causation: `0.φ = 0` -/

/-- strict causation has (OwnOnly), over every ordered field -/
theorem clbodm_OwnOnly_K : (clbodm K).OwnOnly :=
  fun _ _ _ _ ε _ _ _ h p => ⟨Rb_clbodm_congr_own ε h p, rfl⟩

theorem clbodm_tame : (clbodm K).Tame where
  Rb_nonneg S ag T ε _ G p := by
    show (0 : K) ≤ Rb_clbodm ag G ε T p
    unfold Rb_clbodm; split_ifs <;> norm_num
  Rf_nonneg _ _ _ _ _ _ _ := le_rfl
  Rb_empty S ag T ε _ p := by
    have key : ∀ {O' : Type} (t : GTree S O' K), t.isGdec ag (∅ : Finset _) = false := fun t => by
      cases t <;> simp [GTree.isGdec]
    show Rb_clbodm ag ∅ ε T p = 0
    unfold Rb_clbodm
    simp [key]
  Rf_empty _ _ _ _ _ _ := rfl

/-- strict causation has (GA), so it is its own `.φ` -/
theorem clbodm_phi_eq {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (hT : T.WF) (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) :
    (clbodm K).phiSum.Rb S ag T ε G p = (clbodm K).Rb S ag T ε G p ∧ (clbodm K).phiSum.Rf S ag T ε G p = (clbodm K).Rf S ag T ε G p :=
  RF.phiSum_eq_of_GA _ clbodm_GA clbodm_tame (RF.SigLocal.of_ownOnly _ clbodm_OwnOnly_K) S ag T hT ε G p


/-! ### Further failures of eodpsuw.tφ, eodksuw.tφ and the other bases -/

theorem eodpsuw_t_phi_not_JFRci : ¬ (eodpsuw_t ℚ).phiSum.JFRci :=
  PhiTwoKeys.phiSum_not_JFRci _ eodpsuw_t_tame eodpsuw_t_twoKeys.1 eodpsuw_t_twoKeys.2.1
theorem eodksuw_t_phi_not_JFRci : ¬ (eodksuw_t ℚ).phiSum.JFRci :=
  PhiTwoKeys.phiSum_not_JFRci _ eodksuw_t_tame eodksuw_t_twoKeys.1 eodksuw_t_twoKeys.2.1
theorem eodpsuw_t_phi_not_NSRmin : ¬ (eodpsuw_t ℚ).phiSum.NSRmin := fun h =>
  eodpsuw_t_not_NSRmin (RF.NSRmin_of_phiSum _ eodpsuw_t_sigLocal eodpsuw_t_tame h)
theorem eodksuw_t_phi_not_NSRmin : ¬ (eodksuw_t ℚ).phiSum.NSRmin := fun h =>
  eodksuw_t_not_NSRmin (RF.NSRmin_of_phiSum _ eodksuw_t_sigLocal eodksuw_t_tame h)
theorem odrsuw_t_phi_not_NSRmin : ¬ (odrsuw_t ℚ).phiSum.NSRmin := fun h =>
  odrsuw_t_not_NSRmin (RF.NSRmin_of_phiSum _ (RF.atomClosure_sigLocal _ odrsuw_ownOnly)
    (RF.atomClosure_tame _ odrsuw_ownOnly (odrsuw_tame _)) h)
theorem eodpsuw_t_phi_not_NUR : ¬ (eodpsuw_t ℚ).phiSum.NUR := fun h =>
  eodpsuw_t_not_NUR (RF.NUR_of_phiSum _ eodpsuw_t_sigLocal eodpsuw_t_tame h)
theorem eodksuw_t_phi_not_NUR : ¬ (eodksuw_t ℚ).phiSum.NUR := fun h =>
  eodksuw_t_not_NUR (RF.NUR_of_phiSum _ eodksuw_t_sigLocal eodksuw_t_tame h)
theorem eodpsuw_phi_not_NUR : ¬ (eodpsuw (ownerInfos ℚ)).phiSum.NUR := fun h =>
  eodpsuw_not_NUR (RF.NUR_of_phiSum _ (RF.SigLocal.of_ownOnly _ eodpsuw_ownOnly) (eodpsuw_tame _) h)
theorem eodksuw_phi_not_NUR : ¬ (eodksuw (ownerInfos ℚ)).phiSum.NUR := fun h =>
  eodksuw_not_NUR (RF.NUR_of_phiSum _ (RF.SigLocal.of_ownOnly _ eodksuw_ownOnly) (eodksuw_tame _) h)
theorem odrsuw_phi_not_NUR : ¬ (odrsuw (ownerInfos ℚ)).phiSum.NUR := fun h =>
  odrsuw_not_NUR (RF.NUR_of_phiSum _ (RF.SigLocal.of_ownOnly _ odrsuw_ownOnly) (odrsuw_tame _) h)
/-- (OwnOnly) implies (IGC) (`eodpsuw_t_not_OwnOnly`'s argument), so it fails too -/
theorem eodpsuw_t_phi_not_OwnOnly : ¬ (eodpsuw_t ℚ).phiSum.OwnOnly := fun h => eodpsuw_t_phi_not_IGC (by
  intro I O _ S ag T _ ε _ G i i' hi hi' p
  exact h S _ ag T ε G G (fun y => (own_iff_merge ag G hi hi' y).symm) p)
theorem eodksuw_t_phi_not_OwnOnly : ¬ (eodksuw_t ℚ).phiSum.OwnOnly := fun h => eodksuw_t_phi_not_IGC (by
  intro I O _ S ag T _ ε _ G i i' hi hi' p
  exact h S _ ag T ε G G (fun y => (own_iff_merge ag G hi hi' y).symm) p)
theorem eodpsuw_t_phi_not_GPA : ¬ (eodpsuw_t ℚ).phiSum.GPA := Interior.not_GPA_of_UFR eodpsuw_t_phi_UFR
theorem eodksuw_t_phi_not_GPA : ¬ (eodksuw_t ℚ).phiSum.GPA := Interior.not_GPA_of_UFR eodksuw_t_phi_UFR

section fcs
open Examples.FCSfail'

/-- (FCS) fails for every `R.φ` whose base fails it on the one-agent tree `FCSfail'` -/
theorem phiSum_not_FCS_of (R : RF ℚ) (hT : R.Tame) (h1 : R.Rf Sg ag T ε {()} .here = 1)
    (h2 : R.Rf Sg ag T (fun o => ¬ ε o) {()} .here = 0) : ¬ R.phiSum.FCS :=
  not_FCS_of_values _
    ((RF.phiSum_unit_Rf (RF.EmptyZero.of_tame _ hT) Sg ag ε {()} 0 (by decide)).trans h1)
    ((RF.phiSum_unit_Rf (RF.EmptyZero.of_tame _ hT) Sg ag (fun o => ¬ ε o) {()} 0
      (by decide)).trans h2)

theorem eodpsuw_t_phi_not_FCS : ¬ (eodpsuw_t ℚ).phiSum.FCS := phiSum_not_FCS_of _ eodpsuw_t_tame eodpsuw_t_eps eodpsuw_t_compl
theorem eodpsuw_phi_not_FCS : ¬ (eodpsuw (ownerInfos ℚ)).phiSum.FCS :=
  phiSum_not_FCS_of _ (eodpsuw_tame _) eodpsuw_eps eodpsuw_compl
theorem eodksuw_t_phi_not_FCS : ¬ (eodksuw_t ℚ).phiSum.FCS := phiSum_not_FCS_of _ eodksuw_t_tame
  ((eodksuw_t_eq_eodpsuw_t_of_noChance Sg ag T wf (by decide) ε _ _).2.trans eodpsuw_t_eps)
  ((eodksuw_t_eq_eodpsuw_t_of_noChance Sg ag T wf (by decide) _ _ _).2.trans eodpsuw_t_compl)

end fcs


/-! ### Rock throwing: (NFT), (NUD), (MFR) for eodpsuw.tφ and eodksuw.tφ (kernel values) -/

section throwEx
open Examples.Throw

theorem phiSum_congr_b (R R' : RF ℚ) {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I)
    (T : GTree S O ℚ) (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T)
    (h : ∀ H, R.Rb S ag T ε H p = R'.Rb S ag T ε H p) :
    R.phiSum.Rb S ag T ε G p = R'.phiSum.Rb S ag T ε G p := by
  rw [RF.phiSum_Rb, RF.phiSum_Rb]
  exact congrArg (swingSum _ · G) (funext h)

theorem phiSum_congr_f (R R' : RF ℚ) {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I)
    (T : GTree S O ℚ) (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T)
    (h : ∀ H, R.Rf S ag T ε H p = R'.Rf S ag T ε H p) :
    R.phiSum.Rf S ag T ε G p = R'.phiSum.Rf S ag T ε G p := by
  rw [RF.phiSum_Rf, RF.phiSum_Rf]
  exact congrArg (swingSum _ · G) (funext h)

theorem odrsuw_t_phi_throw_v6 : (odrsuw_t ℚ).phiSum.Rb Sg ag T ε Gi v6 = 1 := by decide +kernel
theorem odrsuw_t_phi_throw_v1 : (odrsuw_t ℚ).phiSum.Rf Sg ag T ε Gi v1 = 1 := by decide +kernel
theorem odrsuw_t_phi_throw_v2 : (odrsuw_t ℚ).phiSum.Rf Sg ag T ε Gi v2 = 1 := by decide +kernel

theorem eodpsuw_t_phi_MFR : (eodpsuw_t ℚ).phiSum.MFR :=
  (phiSum_congr_b _ _ Sg ag T ε Gi v6 fun H =>
    (eodpsuw_t_eq_odrsuw_t_of_noChance Sg ag T wf (by decide) ε H v6).1).trans odrsuw_t_phi_throw_v6
theorem eodpsuw_t_phi_NFT : (eodpsuw_t ℚ).phiSum.NFT :=
  (phiSum_congr_f _ _ Sg ag T ε Gi v1 fun H =>
    (eodpsuw_t_eq_odrsuw_t_of_noChance Sg ag T wf (by decide) ε H v1).2).trans odrsuw_t_phi_throw_v1
theorem eodpsuw_t_phi_NUD : (eodpsuw_t ℚ).phiSum.NUD :=
  (phiSum_congr_f _ _ Sg ag T ε Gi v2 fun H =>
    (eodpsuw_t_eq_odrsuw_t_of_noChance Sg ag T wf (by decide) ε H v2).2).trans odrsuw_t_phi_throw_v2
theorem eodksuw_t_phi_MFR : (eodksuw_t ℚ).phiSum.MFR :=
  (phiSum_congr_b _ _ Sg ag T ε Gi v6 fun H =>
    (eodksuw_t_eq_eodpsuw_t_of_noChance Sg ag T wf (by decide) ε H v6).1).trans eodpsuw_t_phi_MFR
theorem eodksuw_t_phi_NFT : (eodksuw_t ℚ).phiSum.NFT :=
  (phiSum_congr_f _ _ Sg ag T ε Gi v1 fun H =>
    (eodksuw_t_eq_eodpsuw_t_of_noChance Sg ag T wf (by decide) ε H v1).2).trans eodpsuw_t_phi_NFT
theorem eodksuw_t_phi_NUD : (eodksuw_t ℚ).phiSum.NUD :=
  (phiSum_congr_f _ _ Sg ag T ε Gi v2 fun H =>
    (eodksuw_t_eq_eodpsuw_t_of_noChance Sg ag T wf (by decide) ε H v2).2).trans eodpsuw_t_phi_NUD
theorem odrsuw_t_phi_MFR : (odrsuw_t ℚ).phiSum.MFR := odrsuw_t_phi_throw_v6
theorem odrsuw_t_phi_NFT : (odrsuw_t ℚ).phiSum.NFT := odrsuw_t_phi_throw_v1
theorem odrsuw_t_phi_NUD : (odrsuw_t ℚ).phiSum.NUD := odrsuw_t_phi_throw_v2

end throwEx


/-! ### Continuity on positive trees: (PCont⁺) transfers (finite sums and maxima of differences) -/

section topoPhi
open Filter Topology
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K]

theorem tendsto_swingSum {I : Type} [DecidableEq I] {β : Type*} {L : Filter β} {A G : Group I}
    {v : β → Finset I → K} {v0 : Finset I → K} (h : ∀ H, Tendsto (fun b => v b H) L (𝓝 (v0 H))) :
    Tendsto (fun b => swingSum A (v b) G) L (𝓝 (swingSum A v0 G)) := by
  unfold swingSum
  refine tendsto_finsetSum _ fun i _ => ?_
  unfold swing
  split_ifs
  · exact Filter.Tendsto.finset_sup'_nhds_apply _ fun H _ => (h _).sub (h _)
  · exact tendsto_const_nhds

theorem RF.phiSum_PContPos_aux (R : RF K) (hR : R.PContPos) : R.phiSum.PContPos := by
  refine R.phiSum.PContPos_of_tendsto fun S ag T hT hP ε _ G p => ⟨?_, ?_⟩
  · have e : (fun x : Nbr T => R.phiSum.Rb S ag x.1.1 ε G (x.1.2.transport p)) =
        fun x => swingSum (sigAgents S ag) (fun H => R.Rb S ag x.1.1 ε H (x.1.2.transport p)) G :=
      rfl
    rw [e, RF.phiSum_Rb]
    exact tendsto_swingSum fun H => (R.tendsto_of_PContPos hR S ag T hT hP ε H p).1
  · have e : (fun x : Nbr T => R.phiSum.Rf S ag x.1.1 ε G (x.1.2.transport p)) =
        fun x => swingSum (sigAgents S ag) (fun H => R.Rf S ag x.1.1 ε H (x.1.2.transport p)) G :=
      rfl
    rw [e, RF.phiSum_Rf]
    exact tendsto_swingSum fun H => (R.tendsto_of_PContPos hR S ag T hT hP ε H p).2

end topoPhi

/-- **(PCont⁺) transfers** to `R.φ` -/
theorem RF.phiSum_PContPos {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (R : RF K) (hR : R.PContPos) : R.phiSum.PContPos := by
  letI := Preorder.topology K
  haveI : OrderTopology K := ⟨rfl⟩
  exact @RF.phiSum_PContPos_aux K _ _ _ _ _ R hR

theorem eodpsuw_t_phi_PContPos : (eodpsuw_t K).phiSum.PContPos := RF.phiSum_PContPos _ eodpsuw_t_PContPos
theorem eodksuw_t_phi_PContPos : (eodksuw_t ℚ).phiSum.PContPos := RF.phiSum_PContPos _ eodksuw_t_PContPos
theorem eodpsuw_phi_PContPos : (eodpsuw (ownerInfos ℚ)).phiSum.PContPos := RF.phiSum_PContPos _ eodpsuw_PContPos
theorem eodksuw_phi_PContPos : (eodksuw (ownerInfos ℚ)).phiSum.PContPos := RF.phiSum_PContPos _ eodksuw_PContPos
theorem odrsuw_phi_PContPos : (odrsuw (ownerInfos ℚ)).phiSum.PContPos := RF.phiSum_PContPos _ odrsuw_PContPos
theorem odrsuw_t_phi_PContPos : (odrsuw_t ℚ).phiSum.PContPos := RF.phiSum_PContPos _ odrsuw_t_PContPos

/-! ### The climate example: odrsuw.xkyφ charges each agent `1` -/

section climate
open Examples.ClimateAgent

theorem swing_pair {I : Type} [DecidableEq I] {a b : I} (hab : a ≠ b) (v : Finset I → ℚ) :
    swing {a, b} v a = max (v {a} - v ∅) (v {a, b} - v {b}) := by
  have ha : a ∈ ({a, b} : Finset I) := Finset.mem_insert_self a {b}
  refine le_antisymm (swing_le ha fun H hH haH => ?_) (max_le ?_ ?_)
  · by_cases hb : b ∈ H
    · have : H = {a, b} := Finset.Subset.antisymm hH (Finset.insert_subset haH
        (Finset.singleton_subset_iff.2 hb))
      subst this
      rw [Finset.erase_insert (by simpa using hab)]
      exact le_max_right _ _
    · have : H = {a} := Finset.Subset.antisymm (fun x hx => by
        have := hH hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl
        · simp
        · exact absurd hx hb) (Finset.singleton_subset_iff.2 haH)
      subst this
      simp
  · exact swing_ge_singleton ha
  · have := le_swing (v := v) ha subset_rfl ha
    rwa [Finset.erase_insert (by simpa using hab)] at this

theorem zq_v10_empty : (odrsuw_xky ℚ).Rb Sg ag T ε ∅ v10 = 0 := by decide +kernel

/-- **odrsuw.xkyφ in the climate example**: the singletons get `0` from odrsuw.xky and the pair
`1`; each agent's swing is `1`, so `R.φ` gives `1, 1, 2` -/
theorem odrsuw_xky_phi_climate : (odrsuw_xky ℚ).phiSum.Rb Sg ag T ε Gi v10 = 1 ∧
    (odrsuw_xky ℚ).phiSum.Rb Sg ag T ε Gj v10 = 1 ∧ (odrsuw_xky ℚ).phiSum.Rb Sg ag T ε Gij v10 = 2 := by
  obtain ⟨hij, hi, hj, -⟩ := odrsuw_xky_v10
  have hA : sigAgents Sg ag = {0, 1} := sigAgents_eq
  have p1 : (odrsuw_xky ℚ).phi.b Sg ag T ε 1 v10 = 1 := by
    rw [RF.phi_b, hA, show ({0, 1} : Finset (Fin 2)) = {1, 0} by decide, swing_pair (by decide)]
    rw [show ({1, 0} : Finset (Fin 2)) = Gij by decide, show ({1} : Finset (Fin 2)) = Gi from rfl,
      show ({0} : Finset (Fin 2)) = Gj from rfl, hij, hi, hj, zq_v10_empty]
    norm_num
  have p0 : (odrsuw_xky ℚ).phi.b Sg ag T ε 0 v10 = 1 := by
    rw [RF.phi_b, hA, swing_pair (by decide)]
    rw [show ({0, 1} : Finset (Fin 2)) = Gij from rfl, show ({1} : Finset (Fin 2)) = Gi from rfl,
      show ({0} : Finset (Fin 2)) = Gj from rfl, hij, hi, hj, zq_v10_empty]
    norm_num
  have s1 := ((odrsuw_xky ℚ).phiSum_singleton Sg ag T ε (show (1 : Fin 2) ∈ sigAgents Sg ag by
    rw [hA]; decide) v10).1
  have s0 := ((odrsuw_xky ℚ).phiSum_singleton Sg ag T ε (show (0 : Fin 2) ∈ sigAgents Sg ag by
    rw [hA]; decide) v10).1
  refine ⟨s1.trans p1, s0.trans p0, ?_⟩
  rw [RF.phiSum_Rb, swingSum, show Gij ∩ sigAgents Sg ag = {0, 1} by rw [hA]; decide,
    Finset.sum_pair (by decide)]
  show (odrsuw_xky ℚ).phi.b Sg ag T ε 0 v10 + (odrsuw_xky ℚ).phi.b Sg ag T ε 1 v10 = 2
  rw [p0, p1]
  norm_num

end climate

end Responsibility
