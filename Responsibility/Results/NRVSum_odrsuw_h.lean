import Responsibility.Results.NRVSumInst
import Responsibility.Results.HasMax

set_option linter.unusedSectionVars false

/-!
# (NRV1), (NRVΣ∃), (NRVΣ∀) for variants 10 and 10h

Both sub-self closures lie above their bases (`odrsuw_below_odrsuw_h`, `odrspuw_below_odrspuw_h`), which
have (NRVpiv) and nonnegative values (`Results/NRVSum.lean`, `Results/NRVSumInst.lean`).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
open RF

theorem odrsuw_RbLeNU_odrsuw_h : (odrsuw (ownerInfos K)).RbLeNU (odrsuw_h K) :=
  fun S ag T _ ε _ _ G p => odrsuw_below_odrsuw_h (Config.mk S ag T ε G p false)

theorem odrspuw_RbLeNU_odrspuw_h : (odrspuw (ownerInfos K)).RbLeNU (odrspuw_h K) :=
  fun S ag T _ ε _ _ G p => odrspuw_below_odrspuw_h (Config.mk S ag T ε G p false)

theorem odrsuw_h_NRVSumAll : (odrsuw_h K).NRVSumAll :=
  NRVSumAll.of_le _ (odrsuw_NRVpiv _) (odrsuw_RbNonnegNU _) odrsuw_RbLeNU_odrsuw_h

theorem odrspuw_h_NRVSumAll : (odrspuw_h K).NRVSumAll :=
  NRVSumAll.of_le _ odrspuw_NRVpiv odrspuw_RbNonnegNU odrspuw_RbLeNU_odrspuw_h

end Responsibility
