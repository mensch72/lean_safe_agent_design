import Responsibility.Results.Atom_odrspuw
import Responsibility.Results.Variant_odrspuw_CI
import Responsibility.Results.INDclosure

/-!
# Round 4 (agent C): (NRV) for odrspuw.t (7h) and odrspuw.tm (7hi)

7h lies above 6h (`odrspuw_le_odrspuw_t`), which has (NRV) (`odrspuw_NRV`).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
/-- **odrspuw.t (7h) has (NRV)** (the prototype's p✓ is confirmed) -/
theorem odrspuw_t_NRV : (odrspuw_t K).NRV := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  obtain ⟨G, hG, hpos⟩ := odrspuw_NRV S ag T hT ε hnu hε q hq
  exact ⟨G, hG, hpos.trans_le (odrspuw_le_odrspuw_t S ag T ε G q).1⟩

/-- **odrspuw.tm (7hi) has (NRV)**: it lies above 7h (the prototype's p✓ is confirmed) -/
theorem odrspuw_tm_NRV : (odrspuw_tm K).NRV := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  obtain ⟨G, hG, hpos⟩ := odrspuw_t_NRV S ag T hT ε hnu hε q hq
  exact ⟨G, hG, hpos.trans_le (odrspuw_t_le_odrspuw_tm S ag T ε G q).1⟩

end Responsibility
