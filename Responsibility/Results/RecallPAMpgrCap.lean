import Responsibility.Results.RecallPAMpgrC
import Responsibility.Results.ClaimsDCap

/-!
# (PAMpgr) for the capped functions eodpsuw.v, eodksuw.v, eodpsuw.tv, eodksuw.tv

The cap `min(·, 1)` is monotone, so (PAMpgr) transfers from eodpsuw, eodksuw
(`Results/RecallPAMpgrT.lean`) and their atom closures (`Results/RecallPAMpgrC.lean`) by
`RF.map_PAMpgr`.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace RF

variable (R : RF K) (f : K → K)

theorem map_PAMpgr (hf : Monotone f) (h : R.PAMpgr) : (R.map f).PAMpgr := by
  intro I O _ S ι ag y T T' hT hT' d ε _ G q h1 h2 h3 h4 h5 r hr
  exact hf (h S ι ag y hT hT' d ε G q h1 h2 h3 h4 h5 r hr)

theorem map_PAMoutpgr (hf : Monotone f) (h : R.PAMoutpgr) : (R.map f).PAMoutpgr := by
  intro I O _ S ι ag y T T' hT hT' d ε _ G q h1 h2 h3 h4 I₂ _ ag₂ G₂ h5 h6 h7 r hr
  exact hf (h S ι ag y hT hT' d ε G q h1 h2 h3 h4 ag₂ G₂ h5 h6 h7 r hr)

end RF

/-- **eodpsuw.v has (PAMpgr)** -/
theorem eodpsuw_v_PAMpgr : (eodpsuw_v K).PAMpgr := (eodpsuw (ownerInfos K)).map_PAMpgr _ RF.cap_mono eodpsuw_PAMpgr

/-- **eodksuw.v has (PAMpgr)** -/
theorem eodksuw_v_PAMpgr : (eodksuw_v K).PAMpgr := (eodksuw (ownerInfos K)).map_PAMpgr _ RF.cap_mono eodksuw_PAMpgr

/-- **eodpsuw.tv has (PAMpgr)** -/
theorem eodpsuw_tv_PAMpgr : (eodpsuw_tv K).PAMpgr := (eodpsuw_t K).map_PAMpgr _ RF.cap_mono eodpsuw_t_PAMpgr

/-- **eodksuw.tv has (PAMpgr)** -/
theorem eodksuw_tv_PAMpgr : (eodksuw_tv K).PAMpgr := (eodksuw_t K).map_PAMpgr _ RF.cap_mono eodksuw_t_PAMpgr

/-- the eight weighted candidates have (PAMpgr): eodpsuw, eodksuw, their atom closures and the
caps of all four -/
theorem candidates_PAMpgr :
    (eodpsuw (ownerInfos K)).PAMpgr ∧ (eodksuw (ownerInfos K)).PAMpgr ∧ (eodpsuw_t K).PAMpgr ∧ (eodksuw_t K).PAMpgr ∧
      (eodpsuw_v K).PAMpgr ∧ (eodksuw_v K).PAMpgr ∧ (eodpsuw_tv K).PAMpgr ∧ (eodksuw_tv K).PAMpgr :=
  ⟨eodpsuw_PAMpgr, eodksuw_PAMpgr, eodpsuw_t_PAMpgr, eodksuw_t_PAMpgr, eodpsuw_v_PAMpgr, eodksuw_v_PAMpgr,
    eodpsuw_tv_PAMpgr, eodksuw_tv_PAMpgr⟩

end Responsibility
