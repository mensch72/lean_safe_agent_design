import Trial.Rules.LedgerTwoPersonNormalForm
import Trial.Rules.LedgerTwoPersonRadialExact
import Trial.Rules.LedgerTwoPersonSlack

/-!
# The exact horizon-two value at arbitrary states

The centred-line formula of `LedgerTwoPersonRadialExact` combined with the
mid/half-difference reduction `value_eq_mid_add_radialValue` gives a closed
formula for `value G 2 D` at every state `D`, including the origin.  We also
record its monotonicity in `|halfDiff D|`.
-/

namespace SafeAgents.Ledger.TwoPersonHorizonTwoGeneral

open SafeAgents.Ledger.TwoPersonOffers SafeAgents.Ledger.TwoPersonValue
open SafeAgents.Ledger.TwoPersonValue.SqrtHalf
open SafeAgents.Ledger.TwoPersonSmallHorizons
open SafeAgents.Ledger.TwoPersonMetric
open SafeAgents.Ledger.TwoPersonStructure
open SafeAgents.Ledger.TwoPersonRadialTwo
open SafeAgents.Ledger.TwoPersonRadialExact

/-- The closed-form candidate for the two-step radial value at every real
argument. -/
noncomputable def radialTwoFormula (G h : ℝ) : ℝ :=
  if |h| ≤ G then
    4 * G - |h| - 2 * G * Real.sqrt (3 - 2 * (|h| / G))
  else |h|

/-- The unified exact two-step formula on the whole centred line, including
the origin. -/
theorem radialValue_two_eq {G : ℝ} (hG : 0 < G) (h : ℝ) :
    radialValue G 2 h = radialTwoFormula G h := by
  unfold radialTwoFormula
  by_cases hh : h = 0
  · subst h
    rw [radialValue]
    have h0 : value G 2 (0, -0) = value G 2 (0, 0) := by simp
    rw [h0, value_two_origin_pos hG]
    simp only [abs_zero, zero_div, mul_zero, sub_zero]
    rw [if_pos hG.le]
    ring
  · rw [radialValue_two_eq_of_ne hG hh]

/-- The exact horizon-two value at an arbitrary state. -/
theorem value_two_eq {G : ℝ} (hG : 0 < G) (D : ℝ × ℝ) :
    value G 2 D = mid D + radialTwoFormula G (halfDiff D) := by
  rw [value_eq_mid_add_radialValue hG.le 2 D, radialValue_two_eq hG]

/-- The two-step radial formula is even. -/
theorem radialTwoFormula_neg (G h : ℝ) : radialTwoFormula G (-h) = radialTwoFormula G h := by
  unfold radialTwoFormula
  rw [abs_neg]

/-- The two-step radial value is even. -/
theorem radialValue_two_neg {G : ℝ} (hG : 0 < G) (h : ℝ) :
    radialValue G 2 (-h) = radialValue G 2 h := by
  rw [radialValue_two_eq hG, radialValue_two_eq hG, radialTwoFormula_neg]

/-- On `[0, G]` the two-step radial value is the explicit square-root
expression. -/
theorem radialValue_two_eq_of_nonneg_of_le {G h : ℝ} (hG : 0 < G)
    (hh0 : 0 ≤ h) (hhG : h ≤ G) :
    radialValue G 2 h = 4 * G - h - 2 * G * Real.sqrt (3 - 2 * (h / G)) := by
  rw [radialValue_two_eq hG]
  simp only [radialTwoFormula, abs_of_nonneg hh0, if_pos hhG]

/-- Beyond `G` the two-step radial value is linear in `|h|`. -/
theorem radialValue_two_eq_of_ge {G h : ℝ} (hG : 0 < G) (hh : G ≤ |h|) :
    radialValue G 2 h = |h| := by
  rw [radialValue_two_eq hG]
  simp only [radialTwoFormula]
  split_ifs with hle
  · have heq : |h| = G := le_antisymm hle hh
    rw [heq, div_self hG.ne']
    rw [show (3 : ℝ) - 2 * 1 = 1 by norm_num, Real.sqrt_one]
    ring
  · rfl

/-- The value of the formula at `G`. -/
private lemma radialTwoFormula_G {G : ℝ} (hG : 0 < G) : radialTwoFormula G G = G := by
  unfold radialTwoFormula
  rw [abs_of_pos hG, if_pos le_rfl, div_self hG.ne']
  rw [show (3 : ℝ) - 2 * 1 = 1 by norm_num, Real.sqrt_one]
  ring

/-- Monotonicity of the formula when the larger absolute value is at most
`G`. -/
private lemma radialTwoFormula_abs_mono_of_le {G : ℝ} (hG : 0 < G) {x y : ℝ}
    (hyG : |y| ≤ G) (hxy : |x| ≤ |y|) :
    radialTwoFormula G x ≤ radialTwoFormula G y := by
  set a := |x|
  set b := |y|
  have ha0 : 0 ≤ a := abs_nonneg x
  have hb0 : 0 ≤ b := abs_nonneg y
  have hab : a ≤ b := hxy
  have haG : a ≤ G := hab.trans hyG
  change (if a ≤ G then 4 * G - a - 2 * G * Real.sqrt (3 - 2 * (a / G)) else a) ≤
    (if b ≤ G then 4 * G - b - 2 * G * Real.sqrt (3 - 2 * (b / G)) else b)
  rw [if_pos haG, if_pos hyG]
  set A := 3 - 2 * (a / G)
  set B := 3 - 2 * (b / G)
  have hA0 : 0 ≤ A := by
    dsimp only [A]
    have : a / G ≤ 1 := (div_le_one hG).2 haG
    linarith
  have hB0 : 0 ≤ B := by
    dsimp only [B]
    have : b / G ≤ 1 := (div_le_one hG).2 hyG
    linarith
  have hB3 : B ≤ 3 := by
    dsimp only [B]
    have : 0 ≤ b / G := div_nonneg hb0 hG.le
    linarith
  have hA3 : A ≤ 3 := by
    dsimp only [A]
    have : 0 ≤ a / G := div_nonneg ha0 hG.le
    linarith
  have hAB : A - B = 2 * (b - a) / G := by
    dsimp only [A, B]
    field_simp [hG.ne']
    ring
  have hBA : B ≤ A := by
    rw [← sub_nonneg, hAB]
    positivity
  have hsqrtAB : Real.sqrt B ≤ Real.sqrt A := Real.sqrt_le_sqrt hBA
  have hdiff0 : 0 ≤ Real.sqrt A - Real.sqrt B := sub_nonneg.mpr hsqrtAB
  have hsqrtA3 : Real.sqrt A ≤ Real.sqrt 3 := Real.sqrt_le_sqrt hA3
  have hsqrtB3 : Real.sqrt B ≤ Real.sqrt 3 := Real.sqrt_le_sqrt hB3
  have hsqrt3 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hsum : Real.sqrt A + Real.sqrt B < 4 := by linarith
  have hfact : A - B = (Real.sqrt A - Real.sqrt B) * (Real.sqrt A + Real.sqrt B) := by
    have hA := Real.sq_sqrt hA0
    have hB := Real.sq_sqrt hB0
    nlinarith
  have hprod : A - B ≤ 4 * (Real.sqrt A - Real.sqrt B) := by
    rw [hfact]
    calc
      (Real.sqrt A - Real.sqrt B) * (Real.sqrt A + Real.sqrt B)
          ≤ (Real.sqrt A - Real.sqrt B) * 4 :=
        mul_le_mul_of_nonneg_left (le_of_lt hsum) hdiff0
      _ = 4 * (Real.sqrt A - Real.sqrt B) := by ring
  have hba : b - a = G * (A - B) / 2 := by
    rw [hAB]
    field_simp [hG.ne']
  have hle : b - a ≤ 2 * G * (Real.sqrt A - Real.sqrt B) := by
    rw [hba]
    have h1 : G * (A - B) ≤ G * (4 * (Real.sqrt A - Real.sqrt B)) :=
      mul_le_mul_of_nonneg_left hprod hG.le
    nlinarith [h1, hG]
  nlinarith [hle, hG]

/-- Strict monotonicity of the formula when the larger absolute value is at
most `G`. -/
private lemma radialTwoFormula_abs_strict_mono_of_le {G : ℝ} (hG : 0 < G) {x y : ℝ}
    (hyG : |y| ≤ G) (hxy : |x| < |y|) :
    radialTwoFormula G x < radialTwoFormula G y := by
  set a := |x|
  set b := |y|
  have ha0 : 0 ≤ a := abs_nonneg x
  have hb0 : 0 ≤ b := abs_nonneg y
  have hab : a < b := hxy
  have haG : a ≤ G := hab.le.trans hyG
  change (if a ≤ G then 4 * G - a - 2 * G * Real.sqrt (3 - 2 * (a / G)) else a) <
    (if b ≤ G then 4 * G - b - 2 * G * Real.sqrt (3 - 2 * (b / G)) else b)
  rw [if_pos haG, if_pos hyG]
  set A := 3 - 2 * (a / G)
  set B := 3 - 2 * (b / G)
  have hA0 : 0 ≤ A := by
    dsimp only [A]
    have : a / G ≤ 1 := (div_le_one hG).2 haG
    linarith
  have hB0 : 0 ≤ B := by
    dsimp only [B]
    have : b / G ≤ 1 := (div_le_one hG).2 hyG
    linarith
  have hB3 : B ≤ 3 := by
    dsimp only [B]
    have : 0 ≤ b / G := div_nonneg hb0 hG.le
    linarith
  have hA3 : A ≤ 3 := by
    dsimp only [A]
    have : 0 ≤ a / G := div_nonneg ha0 hG.le
    linarith
  have hAB : A - B = 2 * (b - a) / G := by
    dsimp only [A, B]
    field_simp [hG.ne']
    ring
  have hBltA : B < A := by
    rw [← sub_pos, hAB]
    positivity
  have hsqrtAB : Real.sqrt B < Real.sqrt A := Real.sqrt_lt_sqrt hB0 hBltA
  have hdiff_pos : 0 < Real.sqrt A - Real.sqrt B := sub_pos.mpr hsqrtAB
  have hsqrtA3 : Real.sqrt A ≤ Real.sqrt 3 := Real.sqrt_le_sqrt hA3
  have hsqrtB3 : Real.sqrt B ≤ Real.sqrt 3 := Real.sqrt_le_sqrt hB3
  have hsqrt3 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hsum : Real.sqrt A + Real.sqrt B < 4 := by linarith
  have hfact : A - B = (Real.sqrt A - Real.sqrt B) * (Real.sqrt A + Real.sqrt B) := by
    have hA := Real.sq_sqrt hA0
    have hB := Real.sq_sqrt hB0
    nlinarith
  have hprod : A - B < 4 * (Real.sqrt A - Real.sqrt B) := by
    rw [hfact]
    calc
      (Real.sqrt A - Real.sqrt B) * (Real.sqrt A + Real.sqrt B)
          < (Real.sqrt A - Real.sqrt B) * 4 :=
        mul_lt_mul_of_pos_left hsum hdiff_pos
      _ = 4 * (Real.sqrt A - Real.sqrt B) := by ring
  have hba : b - a = G * (A - B) / 2 := by
    rw [hAB]
    field_simp [hG.ne']
  have hlt : b - a < 2 * G * (Real.sqrt A - Real.sqrt B) := by
    rw [hba]
    have h1 : G * (A - B) < G * (4 * (Real.sqrt A - Real.sqrt B)) :=
      mul_lt_mul_of_pos_left hprod hG
    nlinarith [h1, hG]
  nlinarith [hlt, hG]

/-- The radial two-step formula is monotone in the absolute half-difference. -/
theorem radialTwoFormula_abs_mono {G : ℝ} (hG : 0 < G) {x y : ℝ}
    (hxy : |x| ≤ |y|) : radialTwoFormula G x ≤ radialTwoFormula G y := by
  by_cases hyG : |y| ≤ G
  · exact radialTwoFormula_abs_mono_of_le hG hyG hxy
  · have hGlt : G < |y| := lt_of_not_ge hyG
    have hy : radialTwoFormula G y = |y| := by
      unfold radialTwoFormula
      rw [if_neg hyG]
    rw [hy]
    by_cases hxG : |x| ≤ G
    · have h1 : radialTwoFormula G x ≤ radialTwoFormula G G := by
        apply radialTwoFormula_abs_mono_of_le hG
        · rw [abs_of_pos hG]
        · rwa [abs_of_pos hG]
      rw [radialTwoFormula_G hG] at h1
      exact h1.trans hGlt.le
    · have hx : radialTwoFormula G x = |x| := by
        unfold radialTwoFormula
        rw [if_neg hxG]
      rw [hx]
      exact hxy

/-- The radial two-step formula is strictly monotone in the absolute
half-difference. -/
theorem radialTwoFormula_abs_strict_mono {G : ℝ} (hG : 0 < G) {x y : ℝ}
    (hxy : |x| < |y|) : radialTwoFormula G x < radialTwoFormula G y := by
  by_cases hyG : |y| ≤ G
  · exact radialTwoFormula_abs_strict_mono_of_le hG hyG hxy
  · have hGlt : G < |y| := lt_of_not_ge hyG
    have hy : radialTwoFormula G y = |y| := by
      unfold radialTwoFormula
      rw [if_neg hyG]
    rw [hy]
    by_cases hxG : |x| ≤ G
    · have h1 : radialTwoFormula G x ≤ radialTwoFormula G G := by
        apply radialTwoFormula_abs_mono_of_le hG
        · rw [abs_of_pos hG]
        · rwa [abs_of_pos hG]
      rw [radialTwoFormula_G hG] at h1
      exact h1.trans_lt hGlt
    · have hx : radialTwoFormula G x = |x| := by
        unfold radialTwoFormula
        rw [if_neg hxG]
      rw [hx]
      exact hxy

/-- The exact two-step radial value is monotone in `|h|`. -/
theorem radialValue_two_abs_mono {G : ℝ} (hG : 0 < G) {h₁ h₂ : ℝ}
    (hle : |h₁| ≤ |h₂|) : radialValue G 2 h₁ ≤ radialValue G 2 h₂ := by
  rw [radialValue_two_eq hG, radialValue_two_eq hG]
  exact radialTwoFormula_abs_mono hG hle

/-- The exact two-step radial value is strictly monotone in `|h|`. -/
theorem radialValue_two_abs_strict_mono {G : ℝ} (hG : 0 < G) {h₁ h₂ : ℝ}
    (hlt : |h₁| < |h₂|) : radialValue G 2 h₁ < radialValue G 2 h₂ := by
  rw [radialValue_two_eq hG, radialValue_two_eq hG]
  exact radialTwoFormula_abs_strict_mono hG hlt

/-- The exact two-step value is monotone in the absolute half-difference at
arbitrary states with the same mean. -/
theorem value_two_abs_halfDiff_mono {G : ℝ} (hG : 0 < G) {D E : ℝ × ℝ}
    (hmid : mid D = mid E) (hle : |halfDiff D| ≤ |halfDiff E|) :
    value G 2 D ≤ value G 2 E := by
  rw [value_two_eq hG, value_two_eq hG, hmid]
  exact add_le_add le_rfl (radialTwoFormula_abs_mono hG hle)

/-! ## Explicit offers attaining the horizon-two value -/

/-- The square-root parameter `u = sqrt (3 - 2 h / G)` lies in `[1, 2]`. -/
lemma radialTwo_u_bounds {G h : ℝ} (hG : 0 < G) (hh0 : 0 < h) (hhG : h ≤ G) :
    1 ≤ Real.sqrt (3 - 2 * (h / G)) ∧ Real.sqrt (3 - 2 * (h / G)) ≤ 2 := by
  have harg : 0 ≤ 3 - 2 * (h / G) := by
    have h1 : h / G ≤ 1 := (div_le_one hG).2 hhG
    linarith
  have hu0 : 0 ≤ Real.sqrt (3 - 2 * (h / G)) := Real.sqrt_nonneg _
  have hu_sq : (Real.sqrt (3 - 2 * (h / G))) ^ 2 = 3 - 2 * (h / G) :=
    Real.sq_sqrt harg
  have hdiv0 : 0 ≤ h / G := div_nonneg hh0.le hG.le
  have hdiv1 : h / G ≤ 1 := (div_le_one hG).2 hhG
  constructor <;> nlinarith

/-- The explicit `radialTwoOffer` attains the two-step value at every
non-origin centred state with `0 < h ≤ G`. -/
theorem radialTwoOffer_two_attains_center {G h : ℝ} (hG : 0 < G)
    (hh0 : 0 < h) (hhG : h ≤ G) :
    let u := Real.sqrt (3 - 2 * (h / G))
    value G 2 (h, -h) =
      min (value G 1 (move (h, -h) (radialTwoOffer G u) false))
        (value G 1 (move (h, -h) (radialTwoOffer G u) true)) := by
  intro u
  have harg : 0 ≤ 3 - 2 * (h / G) := by
    have h1 : h / G ≤ 1 := (div_le_one hG).2 hhG
    linarith
  have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = 3 - 2 * (h / G) := Real.sq_sqrt harg
  obtain ⟨hu1, hu2⟩ := radialTwo_u_bounds hG hh0 hhG
  have hhu : h = G * (3 - u ^ 2) / 2 := by
    rw [hu_sq]
    field_simp [hG.ne']
    ring
  have hsqrt_eq : Real.sqrt (3 - 2 * (h / G)) = u := by
    rw [← hu_sq]
    exact Real.sqrt_sq hu_nonneg
  have hval : value G 2 (h, -h) = radialTwoConstant G u := by
    rw [value_two_center_eq_of_pos_of_le hG hh0 hhG, hsqrt_eq, hhu]
    unfold radialTwoConstant
    ring
  rw [hval, value_one_radialTwoOffer_false hG.le hhu hu1 hu2,
    value_one_radialTwoOffer_true hG.le hhu hu1 hu2, min_self]

/-- The zero offer attains the two-step value at centred states `h ≥ G`. -/
theorem zeroOffer_two_attains_center_of_ge {G h : ℝ} (hG : 0 < G) (hhG : G ≤ h) :
    value G 2 (h, -h) =
      min (value G 1 (move (h, -h) zeroOffer false))
        (value G 1 (move (h, -h) zeroOffer true)) := by
  rw [move_zeroOffer, move_zeroOffer, min_self, value_two_center_eq_of_ge hG hhG]
  have h1 : value G 1 (h, -h) = max |h| (G / 2) := by
    have h := radialValue_one (G := G) hG.le h
    simpa only [radialValue] using h
  rw [h1, abs_of_pos (lt_of_lt_of_le hG hhG), max_eq_left (by linarith)]

/-- The origin optimal offer of `LedgerTwoPersonSmallHorizons` attains the
horizon-two value at the origin. -/
theorem optimalOffer_two_attains_origin {G : ℝ} (hG : 0 < G) :
    value G 2 (0, 0) =
      min (value G 1 (move (0, 0) (optimalOffer G) false))
        (value G 1 (move (0, 0) (optimalOffer G) true)) := by
  rw [value_two_origin_pos hG, value_one_optimal_false hG.le,
    value_one_optimal_true hG.le, min_self]

/-- Every positive centred state has an attaining first offer at horizon two. -/
theorem exists_attaining_offer_two_center_pos {G : ℝ} (hG : 0 < G)
    {h : ℝ} (hh : 0 < h) :
    ∃ o : Offer Bool Bool, o.Within G ∧
      value G 2 (h, -h) =
        min (value G 1 (move (h, -h) o false))
          (value G 1 (move (h, -h) o true)) := by
  by_cases hhG : h ≤ G
  · let u := Real.sqrt (3 - 2 * (h / G))
    obtain ⟨hu1, hu2⟩ := radialTwo_u_bounds hG hh hhG
    refine ⟨radialTwoOffer G u, radialTwoOffer_within hG.le hu1 hu2, ?_⟩
    simpa only [u] using radialTwoOffer_two_attains_center hG hh hhG
  · have hGh : G ≤ h := le_of_lt (lt_of_not_ge hhG)
    exact ⟨zeroOffer, zeroOffer_within hG.le,
      zeroOffer_two_attains_center_of_ge hG hGh⟩

/-- Swapping an attaining offer gives an attaining offer for the swapped
state. -/
lemma attains_swap {G : ℝ} (n : ℕ) (D : ℝ × ℝ) (o : Offer Bool Bool)
    (h : value G (n + 1) D =
      min (value G n (move D o false)) (value G n (move D o true))) :
    value G (n + 1) (swapState D) =
      min (value G n (move (swapState D) (swapOffer o) false))
        (value G n (move (swapState D) (swapOffer o) true)) := by
  rw [value_swap (n + 1) D, move_swapState, move_swapState,
    value_swap n (move D o false), value_swap n (move D o true)]
  exact h

/-- Every centred state has an attaining first offer at horizon two. -/
theorem exists_attaining_offer_two_center {G : ℝ} (hG : 0 < G) (h : ℝ) :
    ∃ o : Offer Bool Bool, o.Within G ∧
      value G 2 (h, -h) =
        min (value G 1 (move (h, -h) o false))
          (value G 1 (move (h, -h) o true)) := by
  rcases lt_trichotomy h 0 with hneg | h0 | hpos
  · obtain ⟨o, ho, hatt⟩ :=
      exists_attaining_offer_two_center_pos hG (by linarith : 0 < -h)
    have hswap := attains_swap (G := G) 1 (-h, -(-h)) o hatt
    refine ⟨swapOffer o, swapOffer_within ho, ?_⟩
    simpa only [swapState, neg_neg, Nat.reduceAdd] using hswap
  · subst h
    refine ⟨optimalOffer G, optimalOffer_within hG.le, ?_⟩
    simpa using optimalOffer_two_attains_origin hG
  · exact exists_attaining_offer_two_center_pos hG hpos

/-- Translating an attaining offer preserves attainment. -/
lemma attains_translate {G : ℝ} (hG : 0 ≤ G) (n : ℕ) (D : ℝ × ℝ)
    (o : Offer Bool Bool) (t : ℝ)
    (h : value G (n + 1) D =
      min (value G n (move D o false)) (value G n (move D o true))) :
    value G (n + 1) (translate t D) =
      min (value G n (move (translate t D) o false))
        (value G n (move (translate t D) o true)) := by
  rw [value_translate hG (n + 1) D t, move_translate, move_translate,
    value_translate hG n (move D o false) t,
    value_translate hG n (move D o true) t, min_add_add_right, h]

/-- Every state has an attaining first offer at horizon two. -/
theorem exists_attaining_offer_two {G : ℝ} (hG : 0 < G) (D : ℝ × ℝ) :
    ∃ o : Offer Bool Bool, o.Within G ∧
      value G 2 D =
        min (value G 1 (move D o false))
          (value G 1 (move D o true)) := by
  obtain ⟨o, ho, hatt⟩ := exists_attaining_offer_two_center hG (halfDiff D)
  have htrans := attains_translate (G := G) hG.le 1 (halfDiff D, -halfDiff D) o
    (mid D) hatt
  have hD : translate (mid D) (halfDiff D, -halfDiff D) = D := translate_mid_center D
  rw [hD] at htrans
  exact ⟨o, ho, htrans⟩

end SafeAgents.Ledger.TwoPersonHorizonTwoGeneral
