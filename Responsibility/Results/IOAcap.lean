import Responsibility.Results.GapsA4
import Responsibility.Results.ClaimsDCap

/-!
# H&H's (IOA) for the capped bases eodpsuw.v and eodksuw.v

The witness `Examples.Fig9` of `Results/GapsA4.lean` (values `2/3 → 1`, both at most `1`) refutes
H&H's (IOA) for the caps of eodpsuw and eodksuw as well (`not_IOA_cap_of_values`).  So (IOA) fails
for every candidate measure and every cap; the restricted (IOAci) holds for all of them.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
open Examples.Fig9 in
theorem eodpsuw_v_not_IOA : ¬ (eodpsuw_v ℚ).IOA := not_IOA_cap_of_values _ Rf_eodpsuw_To' Rf_eodpsuw_To

open Examples.Fig9 in
theorem eodksuw_v_not_IOA : ¬ (eodksuw_v ℚ).IOA := not_IOA_cap_of_values _ Rf_eodksuw_To' Rf_eodksuw_To

end Responsibility
