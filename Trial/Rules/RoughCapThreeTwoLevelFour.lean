import Trial.Rules.RoughCapThreeExponentBounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exact two-level maximum classification at exponent four

For the three-action input `(1, r, r)` at exponent `s = 4`, the menu
coefficients simplify to rational functions of `r`.  On the sign regime
`r ≥ 2` the first coefficient is positive and the other two are negative,
so the absolute coefficient sum is the rational function
`fFour r = (r^7 + 14*r^4 - 14*r^3 - 4) / ((r^3 + 2)*(r^4 + 2))`.
Its derivative has numerator `-4*r^2*critFour r`, where
`critFour r = 9*r^8 - 16*r^7 - 28*r^4 - 64*r + 36` is strictly increasing
on `[2, ∞)`.  Thus there is a unique maximizer in `[2, ∞)`, isolated here
in a rational interval of width `10⁻⁶`, with certified rational bounds for
the maximum value and a sharpened rational lower-bound witness.
-/

namespace SafeAgents.Rough.Cap3.TwoLevelFourM2

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.ExponentBounds

/-- The three-action input `(1, r, r)`. -/
def twoLevelQ (r : ℝ) : Fin 3 → ℝ := fun i => if i = 0 then 1 else r

lemma twoLevelQ_pos {r : ℝ} (hr : 0 < r) : ∀ i, 0 < twoLevelQ r i := by
  intro i
  fin_cases i <;> norm_num [twoLevelQ, hr]

/-- Exact exponent-four menu coefficients on `(1, r, r)`. -/
lemma menuCoeff_four_twoLevel_apply {r : ℝ} (hr : 0 < r) (a : Fin 3) :
    menuCoeff (Finset.univ : Finset (Fin 3)) 4 (twoLevelQ r) a =
      if a = 0 then
        r ^ 3 * (r ^ 4 + 8 * r - 6) / ((r ^ 4 + 2) * (r ^ 3 + 2))
      else
        (-3 * r ^ 4 + 4 * r ^ 3 + 2) / ((r ^ 4 + 2) * (r ^ 3 + 2)) := by
  fin_cases a <;>
    norm_num [twoLevelQ, menuCoeff, menuDenWeight, menuNumWeight,
      Fin.sum_univ_three, Real.rpow_neg, Real.rpow_natCast] <;>
    field_simp [hr.ne'] <;> ring

/-- The exponent-four two-level rational function on the sign regime. -/
noncomputable def fFour (r : ℝ) : ℝ :=
  (r ^ 7 + 14 * r ^ 4 - 14 * r ^ 3 - 4) / ((r ^ 3 + 2) * (r ^ 4 + 2))

/-- The numerator of `fFour`. -/
noncomputable def fFourNum (r : ℝ) : ℝ :=
  r ^ 7 + 14 * r ^ 4 - 14 * r ^ 3 - 4

/-- The denominator of `fFour`. -/
noncomputable def fFourDen (r : ℝ) : ℝ :=
  (r ^ 3 + 2) * (r ^ 4 + 2)

/-- The critical polynomial at exponent four. -/
noncomputable def critFour (r : ℝ) : ℝ :=
  9 * r ^ 8 - 16 * r ^ 7 - 28 * r ^ 4 - 64 * r + 36

/-- The derivative numerator of `critFour`. -/
noncomputable def critFourDeriv (r : ℝ) : ℝ :=
  72 * r ^ 7 - 112 * r ^ 6 - 112 * r ^ 3 - 64

lemma fFourDen_pos {r : ℝ} (hr : 0 < r) : 0 < fFourDen r := by
  unfold fFourDen
  positivity

/-- In the sign regime `r ≥ 2` the absolute coefficient sum equals `fFour`. -/
lemma sum_abs_menuCoeff_four_twoLevel_of_two_le {r : ℝ} (hr : 2 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 4
      (twoLevelQ r) a|) = fFour r := by
  have hrpos : 0 < r := by linarith
  have hr0 : 0 ≤ r := hrpos.le
  have hD : 0 < (r ^ 4 + 2) * (r ^ 3 + 2) := by positivity
  have hc0num : 0 < r ^ 3 * (r ^ 4 + 8 * r - 6) := by
    apply mul_pos (pow_pos hrpos 3)
    have h4 : 16 ≤ r ^ 4 := by
      have : (2 : ℝ) ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (by norm_num) hr 4
      norm_num at this
      exact this
    nlinarith
  have hc0 : 0 < r ^ 3 * (r ^ 4 + 8 * r - 6) /
      ((r ^ 4 + 2) * (r ^ 3 + 2)) := div_pos hc0num hD
  have hcrnum : -(3 * r ^ 4) + 4 * r ^ 3 + 2 < 0 := by
    have h4 : 16 ≤ r ^ 4 := by
      have : (2 : ℝ) ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (by norm_num) hr 4
      norm_num at this
      exact this
    have h3 : 8 ≤ r ^ 3 := by
      have : (2 : ℝ) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by norm_num) hr 3
      norm_num at this
      exact this
    have h4' : 3 * r ^ 4 ≥ 48 := by linarith
    have h3' : 4 * r ^ 3 ≥ 32 := by linarith
    nlinarith
  have hcr : (-(3 * r ^ 4) + 4 * r ^ 3 + 2) /
      ((r ^ 4 + 2) * (r ^ 3 + 2)) < 0 := div_neg_of_neg_of_pos hcrnum hD
  rw [Fin.sum_univ_three]
  norm_num [menuCoeff_four_twoLevel_apply hrpos]
  rw [abs_of_pos hc0, abs_of_neg hcr]
  unfold fFour
  field_simp [hD.ne']
  ring

/-- The derivative of `fFour` on `r > 0`. -/
lemma hasDerivAt_fFour {r : ℝ} (hr : 0 < r) :
    HasDerivAt fFour
      (-4 * r ^ 2 * critFour r / ((r ^ 3 + 2) ^ 2 * (r ^ 4 + 2) ^ 2)) r := by
  have hN : HasDerivAt fFourNum
      (7 * r ^ 6 + 56 * r ^ 3 - 42 * r ^ 2) r := by
    unfold fFourNum
    convert (((hasDerivAt_pow 7 r).add ((hasDerivAt_pow 4 r).const_mul (14 : ℝ))).sub
      ((hasDerivAt_pow 3 r).const_mul (14 : ℝ)) |>.sub_const 4) using 1 <;>
      norm_num <;> ring
  have hD : HasDerivAt fFourDen
      ((3 * r ^ 2) * (r ^ 4 + 2) + (r ^ 3 + 2) * (4 * r ^ 3)) r := by
    unfold fFourDen
    have hA : HasDerivAt (fun x : ℝ => x ^ 3 + 2) (3 * r ^ 2) r := by
      simpa using (hasDerivAt_pow 3 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x ^ 4 + 2) (4 * r ^ 3) r := by
      simpa using (hasDerivAt_pow 4 r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : fFourDen r ≠ 0 := (fFourDen_pos hr).ne'
  have h := hN.div hD hDne
  unfold fFour
  convert h using 1
  · ext x
    rfl
  · unfold critFour fFourNum fFourDen
    field_simp [hDne]
    ring


/-- Derivative of the critical polynomial. -/
lemma hasDerivAt_critFour (r : ℝ) :
    HasDerivAt critFour (critFourDeriv r) r := by
  unfold critFour critFourDeriv
  convert ((((hasDerivAt_pow 8 r).const_mul (9 : ℝ)).sub
    ((hasDerivAt_pow 7 r).const_mul (16 : ℝ))).sub
    ((hasDerivAt_pow 4 r).const_mul (28 : ℝ))).sub
    ((hasDerivAt_id r).const_mul (64 : ℝ)) |>.add_const 36 using 1 <;>
    norm_num <;> ring

/-- The derivative of the critical polynomial is positive on `r ≥ 2`. -/
lemma critFourDeriv_pos_of_two_le {r : ℝ} (hr : 2 ≤ r) :
    0 < critFourDeriv r := by
  have hrpos : 0 < r := by linarith
  have h3 : 8 ≤ r ^ 3 := by
    have : (2 : ℝ) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by norm_num) hr 3
    norm_num at this
    exact this
  have hu : 0 < (r ^ 3 - 4) * (4 * r ^ 3 + 2) := by
    apply mul_pos
    · linarith
    · positivity
  have hbase : 0 < 4 * r ^ 6 - 14 * r ^ 3 - 8 := by
    have hfac : 4 * r ^ 6 - 14 * r ^ 3 - 8 =
        (r ^ 3 - 4) * (4 * r ^ 3 + 2) := by ring
    rwa [hfac]
  have h9r : 4 ≤ 9 * r - 14 := by linarith
  have hpow6 : 0 ≤ r ^ 6 := pow_nonneg hrpos.le 6
  have hmain : 0 < r ^ 6 * (9 * r - 14) - 14 * r ^ 3 - 8 := by
    have hmul : 4 * r ^ 6 ≤ r ^ 6 * (9 * r - 14) := by
      have := mul_le_mul_of_nonneg_left h9r hpow6
      simpa only [mul_comm] using this
    linarith
  have hrewrite : critFourDeriv r =
      8 * (r ^ 6 * (9 * r - 14) - 14 * r ^ 3 - 8) := by
    unfold critFourDeriv
    ring
  rw [hrewrite]
  positivity

/-- The critical polynomial is strictly increasing on `[2, ∞)`. -/
lemma strictMonoOn_critFour : StrictMonoOn critFour (Set.Ici 2) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 2)
  · intro r _
    exact (hasDerivAt_critFour r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_critFour r).hasDerivWithinAt
  · intro r hr
    have hr2 : 2 ≤ r := interior_subset hr
    exact critFourDeriv_pos_of_two_le hr2

/-- Lower rational endpoint for the exponent-four maximizer. -/
noncomputable def maximizerLowerFour : ℝ := 268273 / 125000

/-- Upper rational endpoint for the exponent-four maximizer. -/
noncomputable def maximizerUpperFour : ℝ := 1073093 / 500000

/-- A rational witness just beyond the upper endpoint. -/
noncomputable def witnessFour : ℝ := 1013 / 472

/-- Exact value of `fFour` at the rational witness. -/
noncomputable def witnessFourValue : ℝ :=
  1901653917094420469309 / 1440149766214172937789

/-- A rational upper bound for the true two-level maximum. -/
noncomputable def maxValueUpperFour : ℝ :=
  948867821910864060084703369335323636499919 /
    718587082146054006922012583774809880969216

/-- The critical polynomial has a root in an interval of width `10⁻⁶`. -/
lemma exists_critFour_root :
    ∃ r ∈ Ioo maximizerLowerFour maximizerUpperFour, critFour r = 0 := by
  have hcont : ContinuousOn critFour
      (Icc maximizerLowerFour maximizerUpperFour) := by
    unfold critFour
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critFour maximizerLowerFour)
      (critFour maximizerUpperFour) := by
    constructor <;>
      norm_num [critFour, maximizerLowerFour, maximizerUpperFour]
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [maximizerLowerFour, maximizerUpperFour] :
      maximizerLowerFour ≤ maximizerUpperFour)
    hcont hzero
  have hlowne : critFour maximizerLowerFour ≠ 0 := by
    norm_num [critFour, maximizerLowerFour]
  have hupne : critFour maximizerUpperFour ≠ 0 := by
    norm_num [critFour, maximizerUpperFour]
  have hrlow : r ≠ maximizerLowerFour := by
    intro h
    subst r
    exact hlowne hreq
  have hrhigh : r ≠ maximizerUpperFour := by
    intro h
    subst r
    exact hupne hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

lemma critFour_neg_of_lt_root {r r₀ : ℝ} (hr : 2 ≤ r) (hr₀ : 2 ≤ r₀)
    (h : r < r₀) (hroot : critFour r₀ = 0) : critFour r < 0 := by
  have hlt := strictMonoOn_critFour hr hr₀ h
  rw [hroot] at hlt
  linarith

lemma critFour_pos_of_root_lt {r r₀ : ℝ} (hr : 2 ≤ r) (hr₀ : 2 ≤ r₀)
    (h : r₀ < r) (hroot : critFour r₀ = 0) : 0 < critFour r := by
  have hlt := strictMonoOn_critFour hr₀ hr h
  rw [hroot] at hlt
  linarith

lemma continuousOn_fFour_Ici : ContinuousOn fFour (Set.Ici 2) := by
  intro r hr
  change 2 ≤ r at hr
  exact (hasDerivAt_fFour (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_fFour_pos_of_lt_root {r r₀ : ℝ} (hr : 2 ≤ r) (hr₀ : 2 ≤ r₀)
    (h : r < r₀) (hroot : critFour r₀ = 0) : 0 < deriv fFour r := by
  rw [(hasDerivAt_fFour (by linarith : 0 < r)).deriv]
  have hcrit := critFour_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -4 * r ^ 2 * critFour r := by
    have hpos : 0 < (4 * r ^ 2) * (-critFour r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

lemma deriv_fFour_neg_of_root_lt {r r₀ : ℝ} (hr : 2 ≤ r) (hr₀ : 2 ≤ r₀)
    (h : r₀ < r) (hroot : critFour r₀ = 0) : deriv fFour r < 0 := by
  rw [(hasDerivAt_fFour (by linarith : 0 < r)).deriv]
  have hcrit := critFour_pos_of_root_lt hr hr₀ h hroot
  have hnum : -4 * r ^ 2 * critFour r < 0 := by
    have hpos : 0 < (4 * r ^ 2) * critFour r :=
      mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum
    (mul_pos (sq_pos_of_pos (by positivity)) (sq_pos_of_pos (by positivity)))

/-- The exponent-four two-level sum has a unique maximizer on `[2, ∞)`.
The maximizer is isolated in a rational interval of width `10⁻⁶`, and every
other admissible point has strictly smaller value. -/
theorem exists_twoLevelFour_unique_maximizer :
    ∃ r₀ ∈ Ioo maximizerLowerFour maximizerUpperFour,
      critFour r₀ = 0 ∧
      IsMaxOn fFour (Set.Ici 2) r₀ ∧
      ∀ r ∈ Set.Ici 2, r ≠ r₀ → fFour r < fFour r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critFour_root
  have hr₀2 : 2 ≤ r₀ := by
    have hlow : 2 ≤ maximizerLowerFour := by
      norm_num [maximizerLowerFour]
    exact hlow.trans hr₀.1.le
  have hleft : StrictMonoOn fFour (Icc 2 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 2 r₀)
    · exact continuousOn_fFour_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_fFour_pos_of_lt_root hr.1.le hr₀2 hr.2 hroot
  have hright : StrictAntiOn fFour (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_fFour_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 2 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_fFour_neg_of_root_lt (by linarith) hr₀2 hr hroot
  have hroot_left : r₀ ∈ Icc 2 r₀ := ⟨hr₀2, le_rfl⟩
  have hroot_right : r₀ ∈ Set.Ici r₀ := Set.mem_Ici.mpr le_rfl
  refine ⟨r₀, hr₀, hroot, ?_, ?_⟩
  · rw [isMaxOn_iff]
    intro r hr
    by_cases h : r ≤ r₀
    · exact hleft.monotoneOn ⟨hr, h⟩ hroot_left h
    · have hle : r₀ ≤ r := (not_le.mp h).le
      exact hright.antitoneOn hroot_right hle hle
  · intro r hr hne
    by_cases h : r < r₀
    · exact hleft ⟨hr, h.le⟩ hroot_left h
    · have hle : r₀ ≤ r := not_lt.mp h
      have hlt : r₀ < r := lt_of_le_of_ne hle (Ne.symm hne)
      exact hright hroot_right hlt.le hlt

/-- Derivative of the numerator of `fFour`. -/
lemma hasDerivAt_fFourNum (r : ℝ) :
    HasDerivAt fFourNum (7 * r ^ 6 + 56 * r ^ 3 - 42 * r ^ 2) r := by
  unfold fFourNum
  convert (((hasDerivAt_pow 7 r).add ((hasDerivAt_pow 4 r).const_mul (14 : ℝ))).sub
    ((hasDerivAt_pow 3 r).const_mul (14 : ℝ)) |>.sub_const 4) using 1 <;>
    norm_num <;> ring

lemma fFourNum_strictMonoOn : StrictMonoOn fFourNum (Set.Ici 2) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 2)
  · intro r _
    exact (hasDerivAt_fFourNum r).continuousAt.continuousWithinAt
  · intro r _
    exact (hasDerivAt_fFourNum r).hasDerivWithinAt
  · intro r hr
    have hr2 : 2 ≤ r := interior_subset hr
    have hrpos : 0 < r := by linarith
    have h4 : 16 ≤ r ^ 4 := by
      have : (2 : ℝ) ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (by norm_num) hr2 4
      norm_num at this
      exact this
    have hlin : 16 ≤ 8 * r := by linarith
    have hpoly : 0 < r ^ 4 + 8 * r - 6 := by linarith
    have hrewrite : 7 * r ^ 6 + 56 * r ^ 3 - 42 * r ^ 2 =
        7 * r ^ 2 * (r ^ 4 + 8 * r - 6) := by ring
    rw [hrewrite]
    exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hrpos)) hpoly

lemma fFourNum_mono {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    fFourNum a ≤ fFourNum b :=
  fFourNum_strictMonoOn.monotoneOn ha (ha.trans hab) hab

lemma fFourDen_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    fFourDen a ≤ fFourDen b := by
  unfold fFourDen
  have hb : 0 ≤ b := ha.trans hab
  gcongr <;> positivity

/-- Exact rational value of `fFour` at the witness `1013/472`. -/
lemma fFour_witnessFour : fFour witnessFour = witnessFourValue := by
  norm_num [fFour, witnessFour, witnessFourValue]

/-- Exact rational coefficient-sum certificate at the exponent-four witness. -/
lemma sum_abs_menuCoeff_four_witness :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 4
      (twoLevelQ witnessFour) a|) = witnessFourValue := by
  rw [sum_abs_menuCoeff_four_twoLevel_of_two_le
    (by norm_num [witnessFour] : (2 : ℝ) ≤ witnessFour)]
  exact fFour_witnessFour

/-- The new exponent-four witness strictly beats the previous `88/41` witness. -/
lemma old_witness_lt_witnessFourValue :
    (17748327501991 / 13441062878553 : ℝ) < witnessFourValue := by
  norm_num [witnessFourValue]

/-- Rational bounds for the unique maximizer and the maximum value at exponent
four. -/
theorem exists_twoLevelFour_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo maximizerLowerFour maximizerUpperFour,
      IsMaxOn fFour (Set.Ici 2) r₀ ∧
      witnessFourValue < fFour r₀ ∧
      fFour r₀ ≤ maxValueUpperFour := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_twoLevelFour_unique_maximizer
  refine ⟨r₀, hr₀, hmax, ?_, ?_⟩
  · have hr₀w : r₀ < witnessFour := by
      have hupper_lt_witness : maximizerUpperFour < witnessFour := by
        norm_num [maximizerUpperFour, witnessFour]
      exact hr₀.2.trans hupper_lt_witness
    have hw2 : 2 ≤ witnessFour := by norm_num [witnessFour]
    have h := hunique witnessFour hw2 (ne_of_gt hr₀w)
    rwa [fFour_witnessFour] at h
  · have hN : fFourNum r₀ ≤ fFourNum maximizerUpperFour :=
      fFourNum_strictMonoOn.monotoneOn
        (show r₀ ∈ Set.Ici (2 : ℝ) from
          (by norm_num [maximizerLowerFour] : (2 : ℝ) ≤ maximizerLowerFour).trans hr₀.1.le)
        (show maximizerUpperFour ∈ Set.Ici (2 : ℝ) by
          exact Set.mem_Ici.mpr (by norm_num [maximizerUpperFour])) hr₀.2.le
    have hD : fFourDen maximizerLowerFour ≤ fFourDen r₀ :=
      fFourDen_mono (by norm_num [maximizerLowerFour]) hr₀.1.le
    have hDr : 0 < fFourDen r₀ :=
      fFourDen_pos ((by norm_num [maximizerLowerFour] : (0 : ℝ) < maximizerLowerFour).trans hr₀.1)
    have hDl : 0 < fFourDen maximizerLowerFour :=
      fFourDen_pos (by norm_num [maximizerLowerFour])
    have hNu : 0 ≤ fFourNum maximizerUpperFour := by
      have hmem : maximizerUpperFour ∈ Set.Ici (2 : ℝ) := by
        exact Set.mem_Ici.mpr (by norm_num [maximizerUpperFour])
      have hmono : fFourNum 2 ≤ fFourNum maximizerUpperFour :=
        fFourNum_strictMonoOn.monotoneOn (by simp) hmem (by norm_num [maximizerUpperFour])
      have h2 : 0 ≤ fFourNum 2 := by norm_num [fFourNum]
      exact h2.trans hmono
    calc
      fFour r₀ = fFourNum r₀ / fFourDen r₀ := rfl
      _ ≤ fFourNum maximizerUpperFour / fFourDen maximizerLowerFour :=
        (div_le_div_iff₀ hDr hDl).2 (mul_le_mul hN hD hDl.le hNu)
      _ = maxValueUpperFour := by
        norm_num [fFourNum, fFourDen, maximizerLowerFour, maximizerUpperFour,
          maxValueUpperFour]

/-- The improved exponent-four rational witness gives a lower bound for the
sharp universal constant at every budget `K ≥ 3`. -/
theorem witnessFourValue_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    witnessFourValue ≤ sharpMenuConstant K 4 := by
  exact SafeAgents.Rough.Cap3.ExponentBounds.coeffSum_le_sharpMenuConstant
    (K := K) hK (s := 4) (c := witnessFourValue) (by norm_num)
    (q := twoLevelQ witnessFour)
    (fun i => twoLevelQ_pos (by norm_num [witnessFour]) i)
    sum_abs_menuCoeff_four_witness

/-- The improved exponent-four lower bound is strict over the previous witness
at every budget `K ≥ 3`. -/
theorem old_witness_lt_sharpMenuConstant_four' {K : ℕ} (hK : 3 ≤ K) :
    (17748327501991 / 13441062878553 : ℝ) < sharpMenuConstant K 4 :=
  old_witness_lt_witnessFourValue.trans_le (witnessFourValue_le_sharpMenuConstant hK)

end SafeAgents.Rough.Cap3.TwoLevelFourM2
