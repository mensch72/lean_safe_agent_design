import Responsibility.Results.WeightedInv
import Responsibility.Results.Diffusion
import Responsibility.Results.PastWeightedCont

/-!
# Claims audit, one-liners (`paper_v2/CLAIMS.md` §2.2 items 1, 2)

* O6: `odrsuw_MAR` — odrsuw has (MAR) (the proof `odrsuw_MAR'` in `WeightedInv.lean`, via (CALb⁰)
  and (SEQ)).
* D14: `eodksuw_t_twoKeys` — eodksuw.t gives each key holder and the pair `1` in the sequential
  two-key tree (chance-free, so eodksuw.t is eodpsuw.t there).
* F5: `odrsuw_t_climate_unavoidable`, `eodpsuw_t_climate_unavoidable` — in Climate (Fig. 2(a)) the
  unavoidable responsibility of humanity is `1` for odrsuw.t and eodpsuw.t.
* S6, R20: `Rf_eodpsuw_le_one` (eodpsuw's forward responsibility is at most `1` on every tree), hence
  `Rf_eodpsuw_zeroReach`, `Rf_eodpsuw_t_zeroReach`: in the residual-jump tree `ZeroReach.T p` the value at
  `u2` is exactly `1` for every `p ∈ (0, 1)` (eodpsuw and eodpsuw.t).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
/-- (O6) odrsuw has (MAR) -/
theorem odrsuw_MAR : (odrsuw (ownerInfos K)).MAR := odrsuw_MAR'

open Examples RF.ShootIAT GSMlimit Cumulation Diffusion in
/-- (D14) eodksuw.t in the sequential two-key tree: `1, 1, 1` -/
theorem eodksuw_t_twoKeys : (eodksuw_t ℚ).Rb S'' ag'' V ε' {false} o2 = 1 ∧ (eodksuw_t ℚ).Rb S'' ag'' V ε' {true} o2 = 1 ∧
    (eodksuw_t ℚ).Rb S'' ag'' V ε' Finset.univ o2 = 1 := by
  have hc : (V (K := ℚ)).hasChance = false := by decide
  simp only [(eodksuw_t_eq_eodpsuw_t_of_noChance S'' ag'' V wfV hc ε' _ o2).1]
  exact eodpsuw_t_twoKeys

open Examples in
/-- (F5) odrsuw.t: in Climate every strategy of humanity has an outcome charged `1` -/
theorem odrsuw_t_climate_unavoidable :
    (odrsuw_t ℚ).unavoidable Climate.ag Climate.T Climate.ε Climate.G = 1 := by decide +kernel

open Examples in
theorem eodpsuw_t_climate_unavoidable :
    (eodpsuw_t ℚ).unavoidable Climate.ag Climate.T Climate.ε Climate.G = 1 := by
  rw [← odrsuw_t_climate_unavoidable]
  unfold RF.unavoidable
  have hc : (Climate.T (K := ℚ)).hasChance = false := by decide
  exact pmin_congr fun σ => lmax_congr _ fun x _ =>
    (eodpsuw_t_eq_odrsuw_t_of_noChance _ _ _ Climate.wf hc _ _ x).1

section le_one
variable {I : Type} {S : Sig} {O : Type} [DecidableEq I] (IM : InfoModel I S O K) (ag : OwnerMap S I)
  (G : Group I) (ε : Event O) [DecidablePred ε] {T : GTree S O K}

theorem riskZ_eodpsuw_Dec_le_one (hT : T.WF) (τ : Profile S) (r : Res T) (p : Path T) (y : S.Y)
    (a : S.Act y) : riskZ_eodpsuw_Dec IM ag G ε T τ r p y a ≤ 1 := by
  refine lmax_le' _ zero_le_one fun h _ => ?_
  have h1 := pmin_le (fun σ => cellLike IM ag G ε T τ h r p (Function.update σ y a)) τ
  have h2 := cellLike_le_one IM ag G ε hT τ h r p (Function.update τ y a)
  have h3 : 0 ≤ pmin fun σ => cellLike IM ag G ε T τ h r p σ :=
    le_pmin fun σ => cellLike_nonneg IM ag G ε hT τ h r p σ
  linarith

/-- eodpsuw's forward responsibility is at most `1` -/
theorem Rf_eodpsuw_le_one (hT : T.WF) (p : Path T) : Rf_eodpsuw IM ag G ε T p ≤ 1 := by
  refine lmax_le' _ zero_le_one fun s _ => pmax_le fun τ => rmax_le fun r => ?_
  unfold riskZ_eodpsuw
  split
  · exact riskZ_eodpsuw_Dec_le_one IM ag G ε hT τ r p _ _
  · exact zero_le_one

end le_one

open Examples Examples.ZeroReach in
/-- (S6) eodpsuw in the residual-jump tree: exactly `1` at `u2` for every `p ∈ (0, 1)` -/
theorem Rf_eodpsuw_zeroReach (p : K) (hp : 0 < p) (hp1 : p < 1) :
    Rf_eodpsuw ownerInfo ag G MinProb.ε (T p) (vu2 p) = 1 :=
  le_antisymm (Rf_eodpsuw_le_one _ _ _ _ (wfT p hp.le hp1.le) _) (one_le_Rf_eodpsuw_zeroReach p hp)

open Examples Examples.ZeroReach in
/-- and eodpsuw.t (one label, so it agrees with eodpsuw) -/
theorem Rf_eodpsuw_t_zeroReach (p : K) (hp : 0 < p) (hp1 : p < 1) :
    (eodpsuw_t K).Rf Sg ag (T p) MinProb.ε G (vu2 p) = 1 :=
  (RF.atomClosure_Rf_card _ eodpsuw_ownOnly (eodpsuw_tame _) ag (T p) MinProb.ε labels_card
    (vu2 p)).trans (Rf_eodpsuw_zeroReach p hp hp1)

end Responsibility
