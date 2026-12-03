import Responsibility.Results.CastAxioms2
import Responsibility.Results.ASM

/-!
# (ASM) and (IGC⁻) are pulled back along an order embedding
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

open GTree.SameShape

namespace RF.IsCast

variable {φ : K →+* L} {R : RF K} {R' : RF L} (hc : R.IsCast φ R') (hφ : StrictMono φ)
include hc hφ

theorem asm (h : R'.ASM) : R.ASM := by
  intro I O _ S ag T hT ε _ G i i' hi hi' p
  obtain ⟨h1, h2⟩ := h S ag (T.mapP φ) (wf hφ hT) ε G i i' hi hi' ((ofMapP φ T).transport p)
  rw [hc.rb hφ _ _ hT, hc.rb hφ _ _ hT] at h1
  rw [hc.rf hφ _ _ hT, hc.rf hφ _ _ hT] at h2
  exact ⟨hφ.le_iff_le.1 h1, hφ.le_iff_le.1 h2⟩

theorem igcminus (h : R'.IGCminus) : R.IGCminus := by
  intro I O _ S ag T hT ε _ G i i' hi hi' hn p
  have hn' : (T.mapP φ).newNesting ag (fun y => if ag y = i' then i else ag y) = false := by
    unfold GTree.newNesting at hn ⊢
    rw [nestPairs_eq (ofMapP φ T)]
    exact hn
  obtain ⟨h1, h2⟩ := h S ag (T.mapP φ) (wf hφ hT) ε G i i' hi hi' hn' ((ofMapP φ T).transport p)
  rw [hc.rb hφ _ _ hT, hc.rb hφ _ _ hT] at h1
  rw [hc.rf hφ _ _ hT, hc.rf hφ _ _ hT] at h2
  exact ⟨hφ.injective h1, hφ.injective h2⟩

theorem not_asm (h : ¬ R.ASM) : ¬ R'.ASM := fun h' => h (hc.asm hφ h')
theorem not_igcminus (h : ¬ R.IGCminus) : ¬ R'.IGCminus := fun h' => h (hc.igcminus hφ h')

end RF.IsCast

end Responsibility
