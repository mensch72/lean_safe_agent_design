import Trial.Rules.RoughCapThreeBridge
import Trial.Rules.RoughCapThreeSignUpper

/-!
# The exponent-two menu bound `4 / 3`

The sign-region estimate `sum_abs_menuCoeff_two_le_four_thirds` is turned
through the infinitesimal–finite bridge into a genuine three-action menu mean
bound and a sharp-constant upper bound strictly below `15 / 11`.
-/

namespace SafeAgents.Rough.Cap3.FourThirds

open SafeAgents Rough
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.SignUpperM7
open SafeAgents.Rough.MenuNormalize

lemma menuMeanBound_fin_three_two_four_thirds :
    MenuMeanBound (Fin 3) 3 2 (4 / 3) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_four_thirds ht hcard hq

lemma universalMenuBound_three_two_four_thirds : UniversalMenuBound 3 2 (4 / 3) := by
  intro Ar
  exact menuMeanBound_of_fin menuMeanBound_fin_three_two_four_thirds Ar

lemma sharpMenuConstant_three_two_le_four_thirds :
    sharpMenuConstant 3 2 ≤ 4 / 3 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_three_two_four_thirds

lemma four_thirds_lt_fifteen_elevenths : (4 / 3 : ℝ) < 15 / 11 := by norm_num

end SafeAgents.Rough.Cap3.FourThirds
