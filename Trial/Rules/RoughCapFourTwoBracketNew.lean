import Trial.Rules.RoughCapFourTwoBracketUltra
import Trial.Rules.RoughCapFourSymmetricTwoSharp
import Trial.Rules.RoughCapFourSymmetric
import Trial.Rules.RoughCapFourFiveTwoSeparation

/-!
# A much sharper four-entry exponent-two bracket

The symmetric critical root is localized to a continued-fraction interval with
endpoints `newLower` and `newUpper`, giving a bracket width about `2e-30`.
-/

namespace SafeAgents.Rough.Cap4.TwoBracketNew

open scoped Real Topology
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.NegativeBoundM9
open SafeAgents.Rough.Cap4.TwoCap.M7Exact
open SafeAgents.Rough.Cap4.Symmetric
open SafeAgents.Rough.Cap4.SymmetricMax.M7
open SafeAgents.Rough.Cap4.SymmetricTwoMax.M9
open SafeAgents.Rough.Cap4.TwoBracketUltra
open SafeAgents.Rough.Cap4.TwoCapSharp
open SafeAgents.Rough.Cap4.FiveTwoSeparationM7

/-- A much tighter rational lower endpoint for the critical root. -/
noncomputable def newLower : ℝ := 373579391087850 / 52025983366903

/-- A much tighter rational upper endpoint for the critical root. -/
noncomputable def newUpper : ℝ := 28577870955224588 / 3979855084212567

/-- The reduced critical-value cap at `newLower`. -/
noncomputable def newCap : ℝ := gTwo newLower

/-- The exact rational value of `newCap`. -/
noncomputable def newCapFrac : ℝ :=
  248056463731414386767802759573 / 181139934764770517492044291009

/-- The lower witness at `newUpper`. -/
noncomputable def newWitness : ℝ := fTwo newUpper

/-- The exact rational value of `newWitness`. -/
noncomputable def newWitnessFrac : ℝ :=
  47951126638039459471900871036581892632451550946949 /
    35015672724079560542194204774954870753724980804979

lemma newCap_eq_newCapFrac : newCap = newCapFrac := by
  norm_num [newCap, newCapFrac, gTwo, newLower]

lemma newWitness_eq_newWitnessFrac : newWitness = newWitnessFrac := by
  norm_num [newWitness, newWitnessFrac, fTwo, newUpper]

lemma critTwo_newLower_neg : critTwo newLower < 0 := by
  norm_num [critTwo, newLower]

lemma critTwo_newUpper_pos : 0 < critTwo newUpper := by
  norm_num [critTwo, newUpper]

lemma oldLower_lt_newLower : ultraLower < newLower := by
  norm_num [ultraLower, newLower]

lemma newLower_lt_newUpper : newLower < newUpper := by
  norm_num [newLower, newUpper]

lemma newUpper_lt_oldUpper : newUpper < ultraUpper := by
  norm_num [newUpper, ultraUpper, twoUpper]

lemma one_lt_newCap : (1 : ℝ) < newCap := by
  rw [newCap_eq_newCapFrac]
  norm_num [newCapFrac]

lemma sign_threshold_lt_newCap :
    (1 : ℝ) + 4 * (4499 / 50000) ≤ newCap := by
  rw [newCap_eq_newCapFrac]
  norm_num [newCapFrac]

/-- The unique exponent-two maximizer lies in the tighter interval. -/
theorem exists_fTwo_unique_maximizer_newInterval :
    ∃ r₀ ∈ Ioo newLower newUpper,
      critTwo r₀ = 0 ∧
      IsMaxOn fTwo (Set.Ici 3) r₀ ∧
      ∀ r ∈ Set.Ici 3, r ≠ r₀ → fTwo r < fTwo r₀ := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ :=
    exists_fTwo_unique_maximizer_ultraInterval
  have hnew3 : (3 : ℝ) < newLower := by
    have h : (3 : ℝ) < ultraLower := by norm_num [ultraLower]
    linarith [oldLower_lt_newLower]
  have hr₀3 : (3 : ℝ) < r₀ := (by norm_num [ultraLower] : (3 : ℝ) < ultraLower).trans hr₀.1
  have hlow : newLower < r₀ := by
    by_contra! h
    rcases eq_or_lt_of_le h with heq | hlt
    · rw [heq] at hroot
      linarith [critTwo_newLower_neg]
    · have hpos := critTwo_pos_of_root_lt hnew3 hr₀3 hlt hroot
      linarith [critTwo_newLower_neg]
  have hhigh : r₀ < newUpper := by
    by_contra! h
    rcases eq_or_lt_of_le h with heq | hlt
    · rw [← heq] at hroot
      linarith [critTwo_newUpper_pos]
    · have hneg := critTwo_neg_of_lt_root (by norm_num [newUpper] : (3 : ℝ) < newUpper)
        hr₀3 hlt hroot
      linarith [critTwo_newUpper_pos]
  exact ⟨r₀, ⟨hlow, hhigh⟩, hroot, hmax, hunique⟩

/-- Every admissible symmetric exponent-two value is at most `newCap`. -/
lemma fTwo_le_newCap {r : ℝ} (hr : r ∈ Set.Ici (3 : ℝ)) : fTwo r ≤ newCap := by
  obtain ⟨r₀, hr₀, hroot, _hmax, hunique⟩ := exists_fTwo_unique_maximizer_newInterval
  have hnew3 : (3 : ℝ) ≤ newLower := by
    have h : (3 : ℝ) < ultraLower := by norm_num [ultraLower]
    linarith [oldLower_lt_newLower]
  have hr₀3 : (3 : ℝ) < r₀ := by
    have h : (3 : ℝ) < newLower := by
      have h' : (3 : ℝ) < ultraLower := by norm_num [ultraLower]
      linarith [oldLower_lt_newLower]
    linarith [hr₀.1]
  have hcap : fTwo r₀ ≤ newCap := by
    calc
      fTwo r₀ = gTwo r₀ := fTwo_eq_gTwo_of_critTwo_eq_zero (by linarith) hroot
      _ ≤ gTwo newLower :=
        le_of_lt (strictAntiOn_gTwo hnew3 hr₀3.le hr₀.1)
      _ = newCap := rfl
  by_cases h : r = r₀
  · subst r
    exact hcap
  · exact (hunique r hr h).le.trans hcap

/-- The normalized positive-coefficient expression is bounded by half the cap. -/
lemma capNorm_le_newCap_half {X : ℝ} (hX : 0 ≤ X) :
    capNorm X ≤ (newCap + 1) / 2 := by
  by_cases hX0 : X = 0
  · subst X
    have h0 : capNorm 0 = 1 := by norm_num [capNorm]
    have h1 : (1 : ℝ) ≤ (newCap + 1) / 2 := by linarith [one_lt_newCap]
    rw [h0]
    exact h1
  · have hXpos : 0 < X := lt_of_le_of_ne hX (Ne.symm hX0)
    by_cases hXle : X ≤ 1
    · have hmem : (3 / X) ∈ Set.Ici (3 : ℝ) := by
        rw [Set.mem_Ici, le_div_iff₀ hXpos]
        nlinarith
      have hle : fTwo (3 / X) ≤ newCap := fTwo_le_newCap hmem
      have hrel : fTwo (3 / X) = 2 * capNorm X - 1 :=
        fTwo_div_three_eq_capNorm hXpos
      rw [hrel] at hle
      linarith
    · have hXge : (1 : ℝ) ≤ X := le_of_not_ge hXle
      have hle1 : capNorm X ≤ 1 := capNorm_le_one_of_one_le hXge
      have hhalf : (1 : ℝ) ≤ (newCap + 1) / 2 := by
        linarith [one_lt_newCap]
      linarith

variable {A : Type} [DecidableEq A]

/-- Every exponent-two coefficient on a menu of cardinality at most four is
at most `(newCap + 1) / 2`. -/
lemma menuCoeff_two_le_newCap_half {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) :
    menuCoeff t 2 q a ≤ (newCap + 1) / 2 := by
  classical
  let X : ℝ := ∑ b ∈ t.erase a, q a / q b
  let Y : ℝ := ∑ b ∈ t.erase a, (q a / q b) ^ 2
  have hX : 0 ≤ X := by
    dsimp [X]
    exact sum_nonneg fun b hb =>
      (div_pos (hq a ha) (hq b (mem_erase.1 hb).2)).le
  have hY : 0 ≤ Y := by
    dsimp [Y]
    exact sum_nonneg fun b _ => sq_nonneg _
  have hcheb : X ^ 2 ≤ ((t.erase a).card : ℝ) * Y := by
    dsimp [X, Y]
    exact sq_sum_le_card_mul_sum_sq
  have hcardErase : (t.erase a).card ≤ 3 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hcardEraseR : ((t.erase a).card : ℝ) ≤ 3 := by exact_mod_cast hcardErase
  have hXY : X ^ 2 ≤ 3 * Y :=
    hcheb.trans (mul_le_mul_of_nonneg_right hcardEraseR hY)
  have hneg := neg_menuCoeff_two_eq_sub ht hq ha
  have hcoeff : menuCoeff t 2 q a = 2 / (1 + Y) - 1 / (1 + X) := by
    dsimp [X, Y]
    linarith
  rw [hcoeff]
  have hY0 : 0 ≤ Y := by nlinarith [sq_nonneg X]
  have hYden : 0 < 1 + Y := by linarith
  have hXden : 0 < 1 + X := by linarith
  have hXsqden : 0 < 3 + X ^ 2 := by positivity
  have hcompare : 2 / (1 + Y) ≤ 6 / (3 + X ^ 2) := by
    apply (div_le_div_iff₀ hYden hXsqden).2
    nlinarith
  have h1 : 2 / (1 + Y) - 1 / (1 + X) ≤ capNorm X := by
    dsimp [capNorm]
    exact sub_le_sub_right hcompare (1 / (1 + X))
  exact h1.trans (capNorm_le_newCap_half hX)

/-- The improved four-entry exponent-two absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_two_le_newCap {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 2 q a|) ≤ newCap := by
  have h := sum_abs_le_two_mul_sub_one_of_card_le_four
    (fun a => menuCoeff t 2 q a) ht hcard (sum_menuCoeff ht hq)
    (by norm_num : (0 : ℝ) ≤ 4499 / 50000)
    (fun a ha => menuCoeff_two_le_newCap_half ht hcard hq ha)
    (fun a ha => neg_menuCoeff_two_le_cap4 ht hq ha)
    (by
      have h2 : (1 : ℝ) + 4 * (4499 / 50000) ≤ newCap := sign_threshold_lt_newCap
      nlinarith)
  have heq : 2 * ((newCap + 1) / 2) - 1 = newCap := by ring
  linarith

lemma menuMeanBound_fin_four_two_newCap :
    MenuMeanBound (Fin 4) 4 2 newCap := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_newCap ht hcard hq

lemma universalMenuBound_four_two_newCap :
    UniversalMenuBound 4 2 newCap := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_two_le_newCap ht hcard hq

lemma sharpMenuConstant_four_two_le_newCap :
    sharpMenuConstant 4 2 ≤ newCap :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_four_two_newCap

/-- The new endpoint witness lower-bounds every sharp constant with `K ≥ 4`. -/
theorem newWitness_le_sharpMenuConstant {K : ℕ} (hK : 4 ≤ K) :
    newWitness ≤ sharpMenuConstant K 2 := by
  have h := SafeAgents.Rough.Cap4.Symmetric.fourQ_two_le_sharpMenuConstant hK
    (r := newUpper) (by norm_num [newUpper])
  change fTwo newUpper ≤ sharpMenuConstant K 2 at h
  simpa [newWitness] using h

/-- Exact improved bracket for the budget-four exponent-two sharp constant. -/
theorem sharpMenuConstant_four_two_bracket_new :
    newWitnessFrac ≤ sharpMenuConstant 4 2 ∧
      sharpMenuConstant 4 2 ≤ newCapFrac := by
  constructor
  · rw [← newWitness_eq_newWitnessFrac]
    exact newWitness_le_sharpMenuConstant (by norm_num)
  · rw [← newCap_eq_newCapFrac]
    exact sharpMenuConstant_four_two_le_newCap

/-- Exact width of the improved bracket. -/
lemma new_bracket_width_eq :
    newCapFrac - newWitnessFrac =
      65824395343761453059183714784328870333506842374 /
        31873048607961436969288684386067233620837274134878532449310068492969980663989 := by
  norm_num [newCapFrac, newWitnessFrac]

/-- Exact width below `1 / 10^29`. -/
lemma new_bracket_width_lt :
    newCapFrac - newWitnessFrac < 1 / 100000000000000000000000000000 := by
  rw [new_bracket_width_eq]
  norm_num

end SafeAgents.Rough.Cap4.TwoBracketNew
