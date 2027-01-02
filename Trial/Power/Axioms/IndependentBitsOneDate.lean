import Trial.Power.Axioms.IndependentBitsWait
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen

/-!
# The two-stay step towards one-date release of independent bits

For `0 ≤ θ ≤ 1`, splitting the bits used in two neighbouring stays cannot improve
the displayed loss: one of the two endpoint splits is at least as good.  The proof
normalizes the split and proves concavity of every term, including terms from an
arbitrary finite prefix.  An exact example at `θ = 2` shows that the endpoint
claim fails outside this exponent range.
-/

namespace SafeAgents.TwoRates.IndependentBitsOneDate

open Set Finset

/-- The count in the second of two stays, with `V` the fixed later count. -/
noncomputable def secondCount (a y V : ℝ) : ℝ := 1 + a * y * V

/-- The count in the first of two stays, with factors `x` and `y` in the two stays. -/
noncomputable def firstCount (a x y V : ℝ) : ℝ := 1 + a * x * secondCount a y V

/-- The two displayed terms of the robot's loss, with a fixed later continuation. -/
noncomputable def twoStayLoss (a g θ x y V : ℝ) : ℝ :=
  firstCount a x y V ^ (-θ) + g * secondCount a y V ^ (-θ)

/-- A normalized count-loss term; concavity holds when `A > B > 0` and `0 ≤ θ ≤ 1`. -/
noncomputable def normalizedTerm (A B θ u : ℝ) : ℝ := ((1 - u) / (A - B * u)) ^ θ

/-- The two displayed loss terms after the normalization `u = x / (x + a * c * V)`. -/
noncomputable def normalizedTwoStayLoss (C g θ u : ℝ) : ℝ :=
  normalizedTerm C 1 θ u + g * u ^ θ

/-- The positive scale `a * c * V` used to normalize a two-stay split. -/
noncomputable def splitD (a c V : ℝ) : ℝ := a * c * V

/-- The constant `1 + a * (a * c * V)` in the normalized first count. -/
noncomputable def splitC (a c V : ℝ) : ℝ := 1 + a * splitD a c V

/-- The normalized split variable `x / (x + a * c * V)`. -/
noncomputable def splitU (a c V x : ℝ) : ℝ := x / (x + splitD a c V)

/-- The normalized loss of a finite prefix, with each pair giving the count
multiplier and loss weight of one earlier stay, ordered from nearest to farthest. -/
noncomputable def normalizedLossFrom (g θ A B w : ℝ) : List (ℝ × ℝ) → ℝ → ℝ
  | [], u => w * normalizedTerm A B θ u + g * u ^ θ
  | (q, w') :: qs, u =>
      w * normalizedTerm A B θ u +
        normalizedLossFrom g θ (1 + q * A) (1 + q * B) w' qs u

lemma normalized_denom_pos {A B u : ℝ} (hAB : B < A) (hB : 0 < B)
    (hu : u ∈ Icc (0 : ℝ) 1) : 0 < A - B * u := by
  have hle : B * u ≤ B := by
    simpa using mul_le_mul_of_nonneg_left hu.2 hB.le
  linarith

lemma normalizedTerm_nonneg {A B θ u : ℝ} (hAB : B < A) (hB : 0 < B)
    (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ normalizedTerm A B θ u := by
  exact Real.rpow_nonneg
    (div_nonneg (sub_nonneg.2 hu.2) (normalized_denom_pos hAB hB hu).le) _

/-- A normalized term is the negative power of its unnormalized count ratio. -/
lemma normalizedTerm_eq_rpow_neg {A B θ u : ℝ} (hA : 0 < A - B * u)
    (h1u : 0 < 1 - u) :
    normalizedTerm A B θ u = ((A - B * u) / (1 - u)) ^ (-θ) := by
  unfold normalizedTerm
  rw [Real.div_rpow h1u.le hA.le, Real.div_rpow hA.le h1u.le,
    Real.rpow_neg hA.le, Real.rpow_neg h1u.le, inv_div_inv]

/-- One earlier count recursion preserves the normalized ratio form. -/
lemma count_step_normalized (q A B u : ℝ) (hu : 1 - u ≠ 0) :
    1 + q * ((A - B * u) / (1 - u)) =
      ((1 + q * A) - (1 + q * B) * u) / (1 - u) := by
  field_simp [hu]
  ring

/-- One earlier stay also preserves the negative-power normalized loss term. -/
lemma normalizedTerm_succ_loss {q A B θ u : ℝ} (hq : 0 < q) (hAB : B < A)
    (hB : 0 < B) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (1 + q * ((A - B * u) / (1 - u))) ^ (-θ) =
      normalizedTerm (1 + q * A) (1 + q * B) θ u := by
  have h1u : 0 < 1 - u := sub_pos.2 hu1
  have hAB' : 1 + q * B < 1 + q * A := by
    nlinarith [mul_lt_mul_of_pos_left hAB hq]
  have hB' : 0 < 1 + q * B := by positivity
  rw [count_step_normalized q A B u h1u.ne']
  symm
  exact normalizedTerm_eq_rpow_neg
    (normalized_denom_pos hAB' hB' ⟨hu0, hu1.le⟩) h1u

/-- The normalized count ratio is concave whenever `A > B > 0`. -/
lemma concaveOn_normalizedRatio {A B : ℝ} (hAB : B < A) (hB : 0 < B) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun u => (1 - u) / (A - B * u)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz : a • x + b • y ∈ Icc (0 : ℝ) 1 :=
    (convex_iff_add_mem.1 (convex_Icc (0 : ℝ) 1)) hx hy ha hb hab
  simp only [smul_eq_mul] at hz ⊢
  have hxpos : 0 < A - B * x := normalized_denom_pos hAB hB hx
  have hypos : 0 < A - B * y := normalized_denom_pos hAB hB hy
  have hzpos : 0 < A - B * (a * x + b * y) := normalized_denom_pos hAB hB hz
  have hb_eq : b = 1 - a := by linarith
  have hden : 0 < (A - B * x) * (A - B * y) * (A - B * (a * x + b * y)) :=
    mul_pos (mul_pos hxpos hypos) hzpos
  have hxne : A - x * B ≠ 0 := by
    convert hxpos.ne' using 1
    ring
  have hyne : A - y * B ≠ 0 := by
    convert hypos.ne' using 1
    ring
  have hzne : A - (a * x + b * y) * B ≠ 0 := by
    convert hzpos.ne' using 1
    ring
  have hdiff :
      (1 - (a * x + b * y)) / (A - B * (a * x + b * y)) -
          (a * ((1 - x) / (A - B * x)) + b * ((1 - y) / (A - B * y))) =
        a * b * B * (A - B) * (x - y) ^ 2 /
          ((A - B * x) * (A - B * y) * (A - B * (a * x + b * y))) := by
    rw [eq_div_iff hden.ne']
    subst b
    field_simp [hxne, hyne, hzne]
    ring
  have hAB0 : 0 ≤ A - B := sub_nonneg.2 hAB.le
  have hnum : 0 ≤ a * b * B * (A - B) * (x - y) ^ 2 := by positivity
  have hnon : 0 ≤ a * b * B * (A - B) * (x - y) ^ 2 /
      ((A - B * x) * (A - B * y) * (A - B * (a * x + b * y))) :=
    div_nonneg hnum hden.le
  linarith

/-- A nonnegative concave function stays concave after an exponent in `[0,1]`. -/
lemma concaveOn_rpow_of_nonneg {s : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ s f)
    (hnonneg : ∀ x ∈ s, 0 ≤ f x) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ConcaveOn ℝ s (fun x => f x ^ θ) := by
  refine ⟨hf.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hpow := (Real.concaveOn_rpow hθ0 hθ1).2 (hnonneg x hx) (hnonneg y hy) ha hb hab
  have hcombo : 0 ≤ a • f x + b • f y :=
    add_nonneg (smul_nonneg ha (hnonneg x hx)) (smul_nonneg hb (hnonneg y hy))
  have hmono : (a • f x + b • f y) ^ θ ≤ (f (a • x + b • y)) ^ θ :=
    Real.rpow_le_rpow hcombo (hf.2 hx hy ha hb hab) hθ0
  exact hpow.trans hmono

/-- Every normalized count-loss term is concave for an exponent in `[0,1]`. -/
lemma concaveOn_normalizedTerm {A B θ : ℝ} (hAB : B < A) (hB : 0 < B)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (normalizedTerm A B θ) := by
  unfold normalizedTerm
  exact concaveOn_rpow_of_nonneg (concaveOn_normalizedRatio hAB hB)
    (fun u hu => (div_nonneg (sub_nonneg.2 hu.2)
      (normalized_denom_pos hAB hB hu).le)) hθ0 hθ1

/-- The normalized two-stay loss is concave for an exponent in `[0,1]`. -/
lemma concaveOn_normalizedTwoStayLoss {C g θ : ℝ} (hC : 1 < C) (hg : 0 ≤ g)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (normalizedTwoStayLoss C g θ) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have h₁ := (concaveOn_normalizedTerm (A := C) (B := 1) (θ := θ)
    (by linarith) zero_lt_one hθ0 hθ1).2 hx hy ha hb hab
  have h₂ := (Real.concaveOn_rpow hθ0 hθ1).2
    (show (0 : ℝ) ≤ x from hx.1) (show (0 : ℝ) ≤ y from hy.1) ha hb hab
  simp only [normalizedTwoStayLoss, normalizedTerm, smul_eq_mul] at h₁ h₂ ⊢
  nlinarith [mul_le_mul_of_nonneg_left h₂ hg]

/-- The identity map raised to an exponent in `[0,1]` is concave on `[0,1]`. -/
lemma concaveOn_id_rpow {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun u : ℝ => u ^ θ) :=
  (Real.concaveOn_rpow hθ0 hθ1).subset (fun _ hu => hu.1) (convex_Icc _ _)

/-- Every finite normalized prefix loss is concave when all count multipliers
are positive, all loss weights are nonnegative, and `0 ≤ θ ≤ 1`. -/
lemma concaveOn_normalizedLossFrom {g θ A B w : ℝ} (qs : List (ℝ × ℝ))
    (hg : 0 ≤ g) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hAB : B < A) (hB : 0 < B)
    (hw : 0 ≤ w) (hprefix : ∀ p ∈ qs, 0 < p.1 ∧ 0 ≤ p.2) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (normalizedLossFrom g θ A B w qs) := by
  induction qs generalizing A B w with
  | nil =>
      have h₁ := ConcaveOn.smul hw (concaveOn_normalizedTerm hAB hB hθ0 hθ1)
      have h₂ := ConcaveOn.smul hg (concaveOn_id_rpow hθ0 hθ1)
      refine ⟨convex_Icc _ _, ?_⟩
      intro x hx y hy a b ha hb hab
      have h₁' := h₁.2 hx hy ha hb hab
      have h₂' := h₂.2 hx hy ha hb hab
      simp only [normalizedLossFrom, smul_eq_mul] at h₁' h₂' ⊢
      linarith
  | cons p ps ih =>
      rcases p with ⟨q, w'⟩
      have hp : 0 < q ∧ 0 ≤ w' := hprefix (q, w') (by simp)
      have hAB' : 1 + q * B < 1 + q * A := by
        nlinarith [mul_lt_mul_of_pos_left hAB hp.1]
      have hB' : 0 < 1 + q * B := by
        have hqB : 0 < q * B := mul_pos hp.1 hB
        linarith
      have h₁ := ConcaveOn.smul hw (concaveOn_normalizedTerm hAB hB hθ0 hθ1)
      have h₂ : ConcaveOn ℝ (Icc (0 : ℝ) 1)
          (normalizedLossFrom g θ (1 + q * A) (1 + q * B) w' ps) :=
        ih hAB' hB' hp.2 (fun s hs => hprefix s (by simp [hs]))
      refine ⟨convex_Icc _ _, ?_⟩
      intro x hx y hy a b ha hb hab
      have h₁' := h₁.2 hx hy ha hb hab
      have h₂' := h₂.2 hx hy ha hb hab
      simp only [normalizedLossFrom, smul_eq_mul] at h₁' h₂' ⊢
      linarith

/-- On every split interval, an endpoint minimizes the whole finite normalized
prefix loss, including all earlier terms and the second of the two stays. -/
lemma min_normalizedLossFrom_le {C g θ : ℝ} (qs : List (ℝ × ℝ))
    (hC : 1 < C) (hg : 0 ≤ g) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hprefix : ∀ p ∈ qs, 0 < p.1 ∧ 0 ≤ p.2) {u v z : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc u v) :
    min (normalizedLossFrom g θ C 1 1 qs u)
        (normalizedLossFrom g θ C 1 1 qs v) ≤
      normalizedLossFrom g θ C 1 1 qs z :=
  (concaveOn_normalizedLossFrom qs hg hθ0 hθ1 (by linarith) zero_lt_one
    zero_le_one hprefix).min_le_of_mem_Icc hu hv hz

lemma splitD_pos {a c V : ℝ} (ha : 0 < a) (hc : 0 < c) (hV : 0 < V) :
    0 < splitD a c V := by
  unfold splitD
  positivity

lemma splitC_gt_one {a c V : ℝ} (ha : 0 < a) (hc : 0 < c) (hV : 0 < V) :
    1 < splitC a c V := by
  have h := splitD_pos ha hc hV
  unfold splitC
  nlinarith [mul_pos ha h]

lemma splitU_pos {a c V x : ℝ} (ha : 0 < a) (hc : 0 < c) (hV : 0 < V)
    (hx : 0 < x) : 0 < splitU a c V x := by
  exact div_pos hx (add_pos hx (splitD_pos ha hc hV))

lemma splitU_lt_one {a c V x : ℝ} (ha : 0 < a) (hc : 0 < c) (hV : 0 < V)
    (hx : 0 < x) : splitU a c V x < 1 := by
  have hd := splitD_pos ha hc hV
  rw [splitU, div_lt_one (add_pos hx hd)]
  linarith

lemma splitU_mem {a c V x : ℝ} (ha : 0 < a) (hc : 0 < c) (hV : 0 < V)
    (hx : 0 < x) : splitU a c V x ∈ Icc (0 : ℝ) 1 :=
  ⟨(splitU_pos ha hc hV hx).le, (splitU_lt_one ha hc hV hx).le⟩

lemma splitU_mono {a c V x y : ℝ} (ha : 0 < a) (hc : 0 < c) (hV : 0 < V)
    (hx : 0 < x) (hxy : x ≤ y) : splitU a c V x ≤ splitU a c V y := by
  have hd := splitD_pos ha hc hV
  have hy : 0 < y := hx.trans_le hxy
  rw [splitU, splitU, div_le_div_iff₀ (add_pos hx hd) (add_pos hy hd)]
  nlinarith [mul_le_mul_of_nonneg_right hxy hd.le]

/-- The second count is the inverse of the normalized split variable. -/
lemma secondCount_split {a c V x : ℝ} (ha : 0 < a) (hc : 0 < c) (hV : 0 < V)
    (hx : 0 < x) : secondCount a (c / x) V = (splitU a c V x)⁻¹ := by
  have hd := splitD_pos ha hc hV
  have hsum : x + a * c * V ≠ 0 := by positivity
  dsimp [secondCount, splitU, splitD]
  field_simp [hx.ne', hsum]

/-- The first count is the normalized ratio `(C-u)/(1-u)`. -/
lemma firstCount_split {a c V x : ℝ} (ha : 0 < a) (hc : 0 < c) (hV : 0 < V)
    (hx : 0 < x) :
    firstCount a x (c / x) V =
      (splitC a c V - splitU a c V x) / (1 - splitU a c V x) := by
  have hd := splitD_pos ha hc hV
  have hu := splitU_lt_one ha hc hV hx
  have hsum : x + a * c * V ≠ 0 := by positivity
  have hu_ne : 1 - x / (x + a * c * V) ≠ 0 := by
    dsimp [splitU, splitD] at hu
    exact (sub_pos.2 hu).ne'
  dsimp [firstCount, secondCount, splitC, splitU, splitD]
  field_simp [hx.ne', hsum, hu_ne]
  ring

/-- The actual two-stay loss equals its normalized concave form. -/
lemma twoStayLoss_split {a g θ c V x : ℝ} (ha : 0 < a) (hc : 0 < c) (hV : 0 < V)
    (hx : 0 < x) :
    twoStayLoss a g θ x (c / x) V =
      normalizedTwoStayLoss (splitC a c V) g θ (splitU a c V x) := by
  have hu := splitU_lt_one ha hc hV hx
  have hu0 := splitU_pos ha hc hV hx
  have hC := splitC_gt_one ha hc hV
  have hCu : 0 < splitC a c V - splitU a c V x := by linarith
  have h1u : 0 < 1 - splitU a c V x := sub_pos.2 hu
  have hfirst := firstCount_split ha hc hV hx
  have hsecond := secondCount_split ha hc hV hx
  have hfirstLoss :
      ((splitC a c V - splitU a c V x) / (1 - splitU a c V x)) ^ (-θ) =
        ((1 - splitU a c V x) / (splitC a c V - splitU a c V x)) ^ θ := by
    rw [Real.div_rpow hCu.le h1u.le, Real.div_rpow h1u.le hCu.le,
      Real.rpow_neg hCu.le, Real.rpow_neg h1u.le, inv_div_inv]
  have hsecondLoss : ((splitU a c V x)⁻¹) ^ (-θ) = (splitU a c V x) ^ θ := by
    rw [Real.inv_rpow hu0.le, Real.rpow_neg hu0.le, inv_inv]
  unfold twoStayLoss normalizedTwoStayLoss normalizedTerm
  rw [hfirst, hsecond, hfirstLoss, hsecondLoss]
  simp only [one_mul]

/-- On every normalized split interval, one endpoint has no greater loss. -/
lemma min_normalizedTwoStayLoss_le {C g θ u v w : ℝ} (hC : 1 < C) (hg : 0 ≤ g)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc u v) :
    min (normalizedTwoStayLoss C g θ u) (normalizedTwoStayLoss C g θ v) ≤
      normalizedTwoStayLoss C g θ w :=
  (concaveOn_normalizedTwoStayLoss hC hg hθ0 hθ1).min_le_of_mem_Icc hu hv hw

/-- **One of the two endpoint splits is optimal for the two displayed terms.**
For positive `a`, `c ≥ 1`, positive later count `V`, and `0 ≤ θ ≤ 1`, every
split `x ∈ [1,c]`, `y = c/x` has loss at least the smaller of the losses at
`(x,y) = (1,c)` and `(c,1)`. -/
theorem min_twoStayLoss_endpoints_le {a g θ c V x : ℝ} (ha : 0 < a) (hg : 0 ≤ g)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hc : 1 ≤ c) (hV : 0 < V)
    (hx : x ∈ Icc (1 : ℝ) c) :
    min (twoStayLoss a g θ 1 c V) (twoStayLoss a g θ c 1 V) ≤
      twoStayLoss a g θ x (c / x) V := by
  have hcpos : 0 < c := zero_lt_one.trans_le hc
  have hxpos : 0 < x := zero_lt_one.trans_le hx.1
  have hC := splitC_gt_one ha hcpos hV
  have hu0 := splitU_mem ha hcpos hV (x := 1) zero_lt_one
  have hu1 := splitU_mem ha hcpos hV (x := c) hcpos
  have hlow : splitU a c V 1 ≤ splitU a c V x :=
    splitU_mono ha hcpos hV zero_lt_one hx.1
  have hhigh : splitU a c V x ≤ splitU a c V c :=
    splitU_mono ha hcpos hV hxpos hx.2
  have h := min_normalizedTwoStayLoss_le (u := splitU a c V 1)
    (v := splitU a c V c) (w := splitU a c V x) hC hg hθ0 hθ1 hu0 hu1 ⟨hlow, hhigh⟩
  have hleft : twoStayLoss a g θ 1 (c / 1) V =
      normalizedTwoStayLoss (splitC a c V) g θ (splitU a c V 1) :=
    twoStayLoss_split ha hcpos hV zero_lt_one
  have hright : twoStayLoss a g θ c (c / c) V =
      normalizedTwoStayLoss (splitC a c V) g θ (splitU a c V c) :=
    twoStayLoss_split ha hcpos hV hcpos
  have hmid : twoStayLoss a g θ x (c / x) V =
      normalizedTwoStayLoss (splitC a c V) g θ (splitU a c V x) :=
    twoStayLoss_split ha hcpos hV hxpos
  rw [div_one] at hleft
  rw [div_self hcpos.ne'] at hright
  rw [← hleft, ← hright, ← hmid] at h
  exact h

/-- The two-stay endpoint bound in the report's parameters: `θ = η/ζ` and
`η ≤ ζ` with `ζ > 0` give exactly the required exponent range. -/
theorem min_twoStayLoss_endpoints_le_of_eta_le_zeta {a g ζ η c V x : ℝ}
    (ha : 0 < a) (hg : 0 ≤ g) (hζ : 0 < ζ) (hη : 0 ≤ η) (hηζ : η ≤ ζ)
    (hc : 1 ≤ c) (hV : 0 < V) (hx : x ∈ Icc (1 : ℝ) c) :
    min (twoStayLoss a g (η / ζ) 1 c V) (twoStayLoss a g (η / ζ) c 1 V) ≤
      twoStayLoss a g (η / ζ) x (c / x) V :=
  min_twoStayLoss_endpoints_le ha hg (div_nonneg hη hζ.le)
    ((div_le_one hζ).2 hηζ) hc hV hx

/-- At `θ = 1`, the left endpoint is strictly better than an interior split and
than the right endpoint in a rational two-stay example. -/
theorem endpoint_attained_example :
    twoStayLoss 1 1 1 1 2 (1 / 2) = 5 / 6 ∧
      twoStayLoss 1 1 1 2 1 (1 / 2) = 11 / 12 ∧
      twoStayLoss 1 1 1 (3 / 2) (4 / 3) (1 / 2) = 31 / 35 ∧
      twoStayLoss 1 1 1 1 2 (1 / 2) <
        twoStayLoss 1 1 1 (3 / 2) (4 / 3) (1 / 2) ∧
      twoStayLoss 1 1 1 1 2 (1 / 2) < twoStayLoss 1 1 1 2 1 (1 / 2) := by
  norm_num [twoStayLoss, firstCount, secondCount, Real.rpow_neg_one]

/-- At `θ = 2`, two bits in each stay beat both endpoint splits.  The added
`(1/3)^2` is the common fixed tail, so this is a counterexample to the endpoint
claim, not merely to its normalized proof. -/
theorem portions_counterexample_theta_two :
    twoStayLoss (1 / 4) (1 / 3) 2 16 1 1 + (1 / 3) ^ 2 = 317 / 900 ∧
      twoStayLoss (1 / 4) (1 / 3) 2 1 16 1 + (1 / 3) ^ 2 = 652 / 2025 ∧
      twoStayLoss (1 / 4) (1 / 3) 2 4 4 1 + (1 / 3) ^ 2 = 11 / 36 ∧
      twoStayLoss (1 / 4) (1 / 3) 2 4 4 1 + (1 / 3) ^ 2 <
        twoStayLoss (1 / 4) (1 / 3) 2 16 1 1 + (1 / 3) ^ 2 ∧
      twoStayLoss (1 / 4) (1 / 3) 2 4 4 1 + (1 / 3) ^ 2 <
        twoStayLoss (1 / 4) (1 / 3) 2 1 16 1 + (1 / 3) ^ 2 := by
  norm_num [twoStayLoss, firstCount, secondCount, Real.rpow_neg_ofNat,
    Real.rpow_natCast]

end SafeAgents.TwoRates.IndependentBitsOneDate
