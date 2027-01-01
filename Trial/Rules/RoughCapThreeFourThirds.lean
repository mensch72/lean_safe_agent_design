import Trial.Rules.RoughCapThreeSignUpper

/-!
# The previous exponent-two menu bound `4 / 3`

The sign-region module `RoughCapThreeSignUpper` now proves the sharper cap
`13 / 10`.  This file records that the older `4 / 3` bound follows from it.
-/

namespace SafeAgents.Rough.Cap3.FourThirds

open SafeAgents.Rough.Cap3.SignUpperM7
open SafeAgents.Rough.Cap3.SharpBudget

lemma thirteen_tenths_lt_four_thirds : (13 / 10 : ℝ) < 4 / 3 := by norm_num

lemma sharpMenuConstant_three_two_le_four_thirds :
    sharpMenuConstant 3 2 ≤ 4 / 3 :=
  (sharpMenuConstant_three_two_le_thirteen_tenths).trans (by norm_num)

end SafeAgents.Rough.Cap3.FourThirds
