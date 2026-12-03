import Responsibility.Results.Open2Witness

/-!
# Round 4 (agent C): variant 5 and 5^c fail (JFRci), (JFRpgr)

On `Examples.O2Amb` (the pair, complete information, perfect group recall, chance late) the
pair gets `2`, as in variants 2–4 (`quwods_not_JFRci`, `Results/Open2Witness.lean`); so does the
closure.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
open Examples.O2 Examples.O2Amb

theorem odqsuw_O2Amb : (odqsuw (ownerInfos ℚ)).Rb Sg2 ag2 T ε G o = 2 := by decide +kernel
theorem odqsuw_g_O2Amb : (odqsuw (ownerInfos ℚ)).closure.Rb Sg2 ag2 T ε G o = 2 := by decide +kernel

/-- **variant 5 fails (JFRci)** -/
theorem odqsuw_not_JFRci : ¬ (odqsuw (ownerInfos ℚ)).JFRci := not_JFRci _ odqsuw_O2Amb
/-- **variant 5 fails (JFRpgr)** -/
theorem odqsuw_not_JFRpgr : ¬ (odqsuw (ownerInfos ℚ)).JFRpgr := not_JFRpgr _ odqsuw_O2Amb
/-- **5^c fails (JFRci)** -/
theorem odqsuw_g_not_JFRci : ¬ (odqsuw (ownerInfos ℚ)).closure.JFRci := not_JFRci _ odqsuw_g_O2Amb
/-- **5^c fails (JFRpgr)** -/
theorem odqsuw_g_not_JFRpgr : ¬ (odqsuw (ownerInfos ℚ)).closure.JFRpgr := not_JFRpgr _ odqsuw_g_O2Amb

end Responsibility
