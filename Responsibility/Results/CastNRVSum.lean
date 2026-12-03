import Responsibility.Results.CastAxioms
import Responsibility.Axioms.NRVSum

/-!
# The quantitative (NRV) forms are pulled back along an order embedding

For `hc : R.IsCast φ R'` with `φ` strictly monotone, (NRV1), (NRVΣ∃) and (NRVΣ∀) of `R'`
give the same axiom for `R` (read on the image tree `T.mapP φ`; the agents of the signature
and the partitions do not change, and `φ` commutes with finite sums).  So a rational
counterexample refutes the axiom over every ordered field (`RF.IsCast.not_nrv1`,
`not_nrvSumEx`, `not_nrvSumAll`).
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

open GTree.SameShape

namespace RF.IsCast

variable {φ : K →+* L} {R : RF K} {R' : RF L} (hc : R.IsCast φ R') (hφ : StrictMono φ)
include hc hφ

theorem nrv1 (h : R'.NRV1) : R.NRV1 := by
  intro I O _ S ag T hT ε _ hu hcert q hq
  have h1 := h S ag (T.mapP φ) (wf hφ hT) ε ((ofMapP φ T).noUncertainty_eq.trans hu)
    ((certain_eq ε (ofMapP φ T)).trans hcert) ((ofMapP φ T).transport q)
    (((ofMapP φ T).inEvent_transport ε q).2 hq)
  rw [hc.rb hφ _ _ hT, ← map_one φ] at h1
  exact hφ.le_iff_le.1 h1

theorem nrvSumEx (h : R'.NRVSumEx) : R.NRVSumEx := by
  intro I O _ S ag T hT ε _ hu hcert q hq
  obtain ⟨P, h1⟩ := h S ag (T.mapP φ) (wf hφ hT) ε ((ofMapP φ T).noUncertainty_eq.trans hu)
    ((certain_eq ε (ofMapP φ T)).trans hcert) ((ofMapP φ T).transport q)
    (((ofMapP φ T).inEvent_transport ε q).2 hq)
  refine ⟨P, ?_⟩
  simp only [hc.rb hφ _ _ hT] at h1
  rw [← map_sum, ← map_one φ] at h1
  exact hφ.le_iff_le.1 h1

theorem nrvSumAll (h : R'.NRVSumAll) : R.NRVSumAll := by
  intro I O _ S ag T hT ε _ hu hcert q hq P
  have h1 := h S ag (T.mapP φ) (wf hφ hT) ε ((ofMapP φ T).noUncertainty_eq.trans hu)
    ((certain_eq ε (ofMapP φ T)).trans hcert) ((ofMapP φ T).transport q)
    (((ofMapP φ T).inEvent_transport ε q).2 hq) P
  simp only [hc.rb hφ _ _ hT] at h1
  rw [← map_sum, ← map_one φ] at h1
  exact hφ.le_iff_le.1 h1

theorem not_nrv1 (h : ¬ R.NRV1) : ¬ R'.NRV1 := fun h' => h (hc.nrv1 hφ h')
theorem not_nrvSumEx (h : ¬ R.NRVSumEx) : ¬ R'.NRVSumEx := fun h' => h (hc.nrvSumEx hφ h')
theorem not_nrvSumAll (h : ¬ R.NRVSumAll) : ¬ R'.NRVSumAll := fun h' => h (hc.nrvSumAll hφ h')

end RF.IsCast

end Responsibility
