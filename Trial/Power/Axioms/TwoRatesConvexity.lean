import Mathlib.Analysis.Convex.Deriv
import Trial.Power.Axioms.TwoRatesBanPlan

/-!
# Convexity and uniqueness for the two-rates round stock

The round loss is a positive weighted sum of the strictly convex functions
`x ↦ x ^ (-θ)` on the positive count vectors.  The feasibility constraints are
linear, so two least-loss plans agree at every date that enters the problem.
Values after the terminal date are irrelevant and are therefore not identified.
-/

namespace SafeAgents
namespace TwoRates

open Finset Filter

/-- For `θ > 0`, `x ↦ x ^ (-θ)` is strictly convex on the positive reals. -/
theorem rpow_neg_strictConvexOn {θ : ℝ} (hθ : 0 < θ) :
    StrictConvexOn ℝ (Set.Ioi 0) (fun x : ℝ => x ^ (-θ)) := by
  let f : ℝ → ℝ := fun x => x ^ (-θ)
  let f' : ℝ → ℝ := fun x => -θ * x ^ (-(θ + 1))
  have hderiv : Set.EqOn (deriv f) f' (Set.Ioi 0) := by
    intro x hx
    have h := (Real.hasDerivAt_rpow_const (x := x) (p := -θ) (Or.inl hx.ne')).deriv
    rw [show -θ - 1 = -(θ + 1) by ring] at h
    exact h
  have hmono : StrictMonoOn f' (Set.Ioi 0) := by
    intro x hx y hy hxy
    have hpow : y ^ (-(θ + 1)) < x ^ (-(θ + 1)) :=
      Real.rpow_lt_rpow_of_neg hx hxy (by linarith)
    exact mul_lt_mul_of_neg_left hpow (neg_lt_zero.mpr hθ)
  have hmono' : StrictMonoOn (deriv f) (interior (Set.Ioi 0)) := by
    rw [interior_Ioi]
    exact hmono.congr fun x hx => (hderiv hx).symm
  exact StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0)
    (ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl hx.ne') hmono'

/-- Strict convexity of one discounted loss term, written with two explicit weights. -/
theorem rpow_neg_mix_lt {θ x y l μ : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) (hl : 0 < l) (hμ : 0 < μ) (hlμ : l + μ = 1) :
    (l * x + μ * y) ^ (-θ) < l * x ^ (-θ) + μ * y ^ (-θ) := by
  have h := (rpow_neg_strictConvexOn hθ).2 hx hy hxy hl hμ hlμ
  simpa only [smul_eq_mul] using h

/-- Convexity of one discounted loss term, written with two explicit weights. -/
theorem rpow_neg_mix_le {θ x y l μ : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hy : 0 < y)
    (hl : 0 ≤ l) (hμ : 0 ≤ μ) (hlμ : l + μ = 1) :
    (l * x + μ * y) ^ (-θ) ≤ l * x ^ (-θ) + μ * y ^ (-θ) := by
  have h := (rpow_neg_strictConvexOn hθ).convexOn.2 hx hy hl hμ hlμ
  simpa only [smul_eq_mul] using h

/-- A convex combination of two count profiles, with explicit weights `l` and `μ`. -/
noncomputable def roundMix (l μ : ℝ) (V W : ℕ → ℝ) : ℕ → ℝ :=
  fun t => l * V t + μ * W t

@[simp] theorem roundMix_apply (l μ : ℝ) (V W : ℕ → ℝ) (t : ℕ) :
    roundMix l μ V W t = l * V t + μ * W t := rfl

/-- Total use is linear in the count profile. -/
theorem roundTotalUse_roundMix (a l μ : ℝ) (K : ℕ) (V W : ℕ → ℝ) :
    roundTotalUse a K (roundMix l μ V W) =
      l * roundTotalUse a K V + μ * roundTotalUse a K W := by
  unfold roundTotalUse
  calc
    (∑ t ∈ range K, (roundMix l μ V W t - a * roundMix l μ V W (t + 1))) =
        ∑ t ∈ range K, (l * (V t - a * V (t + 1)) +
          μ * (W t - a * W (t + 1))) := by
      apply sum_congr rfl
      intro t ht
      simp only [roundMix_apply]
      ring
    _ = l * (∑ t ∈ range K, (V t - a * V (t + 1))) +
          μ * (∑ t ∈ range K, (W t - a * W (t + 1))) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]

/-- The feasible round plans are closed under convex combinations. -/
theorem roundPlan_roundMix {K : ℕ} {a R l μ : ℝ} {V W : ℕ → ℝ}
    (hl : 0 ≤ l) (hμ : 0 ≤ μ) (hlμ : l + μ = 1)
    (hV : RoundPlan K a R V) (hW : RoundPlan K a R W) :
    RoundPlan K a R (roundMix l μ V W) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [roundMix_apply, hV.1, hW.1, mul_zero, add_zero]
  · intro t ht
    have hVt : 0 < V t := hV.2.1 t ht
    have hWt : 0 < W t := hW.2.1 t ht
    by_cases hl0 : l = 0
    · have hμ1 : μ = 1 := by linarith
      subst l
      subst μ
      simpa using hWt
    by_cases hμ0 : μ = 0
    · have hl1 : l = 1 := by linarith
      subst l
      subst μ
      simpa using hVt
    have hlpos : 0 < l := lt_of_le_of_ne hl (Ne.symm hl0)
    have hμpos : 0 < μ := lt_of_le_of_ne hμ (Ne.symm hμ0)
    exact add_pos (mul_pos hlpos hVt) (mul_pos hμpos hWt)
  · intro t ht
    have hVt := hV.2.2.1 t ht
    have hWt := hW.2.2.1 t ht
    have h₁ := mul_le_mul_of_nonneg_left hVt hl
    have h₂ := mul_le_mul_of_nonneg_left hWt hμ
    simp only [roundMix_apply]
    nlinarith
  · change roundTotalUse a K (roundMix l μ V W) ≤ R
    rw [roundTotalUse_roundMix]
    have hVuse : roundTotalUse a K V ≤ R := hV.2.2.2
    have hWuse : roundTotalUse a K W ≤ R := hW.2.2.2
    have h₁ := mul_le_mul_of_nonneg_left hVuse hl
    have h₂ := mul_le_mul_of_nonneg_left hWuse hμ
    calc
      l * roundTotalUse a K V + μ * roundTotalUse a K W ≤ l * R + μ * R :=
        add_le_add h₁ h₂
      _ = (l + μ) * R := by ring
      _ = R := by rw [hlμ, one_mul]

/-- Convexity of the round loss in the count vector. -/
theorem roundLoss_roundMix_le {g θ l μ : ℝ} {K : ℕ} {V W : ℕ → ℝ}
    (hθ : 0 < θ) (hg : 0 ≤ g) (hl : 0 ≤ l) (hμ : 0 ≤ μ) (hlμ : l + μ = 1)
    (hV : ∀ t < K, 0 < V t) (hW : ∀ t < K, 0 < W t) :
    roundLoss g θ K (roundMix l μ V W) ≤
      l * roundLoss g θ K V + μ * roundLoss g θ K W := by
  unfold roundLoss
  calc
    (∑ t ∈ range K, g ^ t * roundMix l μ V W t ^ (-θ)) ≤
        ∑ t ∈ range K, (l * (g ^ t * V t ^ (-θ)) +
          μ * (g ^ t * W t ^ (-θ))) := by
      apply sum_le_sum
      intro t ht
      have htK : t < K := mem_range.mp ht
      have hterm := rpow_neg_mix_le hθ (hV t htK) (hW t htK) hl hμ hlμ
      have hweight := mul_le_mul_of_nonneg_left hterm (pow_nonneg hg t)
      simp only [roundMix_apply]
      convert hweight using 1 <;> ring
    _ = l * (∑ t ∈ range K, g ^ t * V t ^ (-θ)) +
          μ * (∑ t ∈ range K, g ^ t * W t ^ (-θ)) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]

/-- Strict convexity of the round loss whenever two positive count profiles differ
at a date in the horizon. -/
theorem roundLoss_roundMix_lt {g θ l μ : ℝ} {K : ℕ} {V W : ℕ → ℝ}
    (hθ : 0 < θ) (hg : 0 < g) (hl : 0 < l) (hμ : 0 < μ) (hlμ : l + μ = 1)
    (hV : ∀ t < K, 0 < V t) (hW : ∀ t < K, 0 < W t)
    (hne : ∃ t < K, V t ≠ W t) :
    roundLoss g θ K (roundMix l μ V W) <
      l * roundLoss g θ K V + μ * roundLoss g θ K W := by
  obtain ⟨t₀, ht₀K, ht₀ne⟩ := hne
  unfold roundLoss
  calc
    (∑ t ∈ range K, g ^ t * roundMix l μ V W t ^ (-θ)) <
        ∑ t ∈ range K, (l * (g ^ t * V t ^ (-θ)) +
          μ * (g ^ t * W t ^ (-θ))) := by
      apply sum_lt_sum
      · intro t ht
        have htK : t < K := mem_range.mp ht
        by_cases hteq : V t = W t
        · have hterm := rpow_neg_mix_le hθ (hV t htK) (hW t htK) hl.le hμ.le hlμ
          have hweight := mul_le_mul_of_nonneg_left hterm (pow_nonneg hg.le t)
          simp only [roundMix_apply]
          convert hweight using 1 <;> ring
        · have hterm := rpow_neg_mix_lt hθ (hV t htK) (hW t htK) hteq hl hμ hlμ
          have hweight := mul_lt_mul_of_pos_left hterm (pow_pos hg t)
          simp only [roundMix_apply]
          convert hweight.le using 1 <;> ring
      · refine ⟨t₀, mem_range.mpr ht₀K, ?_⟩
        have hterm := rpow_neg_mix_lt hθ (hV t₀ ht₀K) (hW t₀ ht₀K) ht₀ne hl hμ hlμ
        have hweight := mul_lt_mul_of_pos_left hterm (pow_pos hg t₀)
        simp only [roundMix_apply]
        convert hweight using 1 <;> ring
    _ = l * (∑ t ∈ range K, g ^ t * V t ^ (-θ)) +
          μ * (∑ t ∈ range K, g ^ t * W t ^ (-θ)) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]

/-- Equality in the convexity inequality holds exactly when the two profiles
agree at every date in the horizon. -/
theorem roundLoss_roundMix_eq_iff {g θ l μ : ℝ} {K : ℕ} {V W : ℕ → ℝ}
    (hθ : 0 < θ) (hg : 0 < g) (hl : 0 < l) (hμ : 0 < μ) (hlμ : l + μ = 1)
    (hV : ∀ t < K, 0 < V t) (hW : ∀ t < K, 0 < W t) :
    roundLoss g θ K (roundMix l μ V W) =
        l * roundLoss g θ K V + μ * roundLoss g θ K W ↔
      ∀ t < K, V t = W t := by
  constructor
  · intro heq
    by_contra h
    push_neg at h
    have hlt := roundLoss_roundMix_lt hθ hg hl hμ hlμ hV hW h
    linarith
  · intro heq
    have hVW : roundLoss g θ K V = roundLoss g θ K W := by
      unfold roundLoss
      apply sum_congr rfl
      intro t ht
      rw [heq t (mem_range.mp ht)]
    have hMix : roundLoss g θ K (roundMix l μ V W) = roundLoss g θ K V := by
      unfold roundLoss
      apply sum_congr rfl
      intro t ht
      have htK : t < K := mem_range.mp ht
      rw [roundMix_apply, heq t htK]
      have hcoef : l * W t + μ * W t = W t := by
        calc
          l * W t + μ * W t = (l + μ) * W t := by ring
          _ = W t := by rw [hlμ, one_mul]
      rw [hcoef]
    rw [hMix, hVW, ← add_mul, hlμ, one_mul]

/-- Two least-loss round plans agree at the terminal date and at every earlier
date.  No identification is made at dates after `K`, which do not enter either
the feasibility constraints or the loss. -/
theorem roundLeastLoss_unique {K : ℕ} {a R g θ : ℝ} {V W : ℕ → ℝ}
    (hV : RoundPlan K a R V) (hW : RoundPlan K a R W)
    (hVleast : ∀ U : ℕ → ℝ, RoundPlan K a R U →
      roundLoss g θ K V ≤ roundLoss g θ K U)
    (hWleast : ∀ U : ℕ → ℝ, RoundPlan K a R U →
      roundLoss g θ K W ≤ roundLoss g θ K U)
    (hθ : 0 < θ) (hg : 0 < g) :
    ∀ t ≤ K, V t = W t := by
  have hlt : ∀ t < K, V t = W t := by
    by_contra h
    push_neg at h
    obtain ⟨t, htK, hte⟩ := h
    let M := roundMix (1 / 2) (1 / 2) V W
    have hM : RoundPlan K a R M := by
      dsimp [M]
      exact roundPlan_roundMix (by norm_num) (by norm_num) (by norm_num) hV hW
    have hstrict : roundLoss g θ K M <
        (1 / 2) * roundLoss g θ K V + (1 / 2) * roundLoss g θ K W := by
      dsimp [M]
      exact roundLoss_roundMix_lt hθ hg (by norm_num) (by norm_num) (by norm_num)
        hV.2.1 hW.2.1 ⟨t, htK, hte⟩
    have heq : roundLoss g θ K V = roundLoss g θ K W :=
      le_antisymm (hVleast W hW) (hWleast V hV)
    have hright : (1 / 2) * roundLoss g θ K V + (1 / 2) * roundLoss g θ K W =
        roundLoss g θ K V := by rw [heq]; ring
    rw [hright] at hstrict
    have hle := hVleast M hM
    linarith
  intro t ht
  rcases lt_or_eq_of_le ht with htK | rfl
  · exact hlt t htK
  · rw [hV.1, hW.1]

/-- A least-loss plan has strictly smaller loss than every feasible plan that
differs from it at some date in the horizon. -/
theorem roundLeastLoss_lt_of_ne {K : ℕ} {a R g θ : ℝ} {V W : ℕ → ℝ}
    (hV : RoundPlan K a R V) (hW : RoundPlan K a R W)
    (hVleast : ∀ U : ℕ → ℝ, RoundPlan K a R U →
      roundLoss g θ K V ≤ roundLoss g θ K U)
    (hθ : 0 < θ) (hg : 0 < g) (hne : ∃ t < K, V t ≠ W t) :
    roundLoss g θ K V < roundLoss g θ K W := by
  have hle := hVleast W hW
  rcases hle.eq_or_lt with heq | hlt
  · have hWleast : ∀ U : ℕ → ℝ, RoundPlan K a R U →
        roundLoss g θ K W ≤ roundLoss g θ K U := by
      intro U hU
      rw [← heq]
      exact hVleast U hU
    have hcoords := roundLeastLoss_unique hV hW hVleast hWleast hθ hg
    obtain ⟨t, htK, hte⟩ := hne
    exact (hte (hcoords t htK.le)).elim
  · exact hlt

/-- For a least-loss plan `V` and any other feasible plan `W`, equality of
losses is exactly equality of all counts through the terminal date. -/
theorem roundLeastLoss_loss_eq_iff {K : ℕ} {a R g θ : ℝ} {V W : ℕ → ℝ}
    (hV : RoundPlan K a R V) (hW : RoundPlan K a R W)
    (hVleast : ∀ U : ℕ → ℝ, RoundPlan K a R U →
      roundLoss g θ K V ≤ roundLoss g θ K U)
    (hθ : 0 < θ) (hg : 0 < g) :
    roundLoss g θ K V = roundLoss g θ K W ↔ ∀ t ≤ K, V t = W t := by
  constructor
  · intro heq
    have hWleast : ∀ U : ℕ → ℝ, RoundPlan K a R U →
        roundLoss g θ K W ≤ roundLoss g θ K U := by
      intro U hU
      rw [← heq]
      exact hVleast U hU
    exact roundLeastLoss_unique hV hW hVleast hWleast hθ hg
  · intro hcoords
    unfold roundLoss
    apply sum_congr rfl
    intro t ht
    rw [hcoords t (mem_range.mp ht).le]

/-- Every positive finite-horizon stock has a least-loss plan, unique through
the terminal date. -/
theorem exists_leastLossRoundPlan_unique {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) :
    ∃ V : ℕ → ℝ, RoundPlan K a R V ∧
      (∀ W : ℕ → ℝ, RoundPlan K a R W → roundLoss g θ K V ≤ roundLoss g θ K W) ∧
      ∀ W : ℕ → ℝ, RoundPlan K a R W →
        (∀ U : ℕ → ℝ, RoundPlan K a R U → roundLoss g θ K W ≤ roundLoss g θ K U) →
        ∀ t ≤ K, V t = W t := by
  obtain ⟨V, hV, hVleast⟩ := exists_leastLossRoundPlan_ban ha0 ha1 hg0 hg1 hθ hR hK
  refine ⟨V, hV, hVleast, ?_⟩
  intro W hW hWleast
  exact roundLeastLoss_unique hV hW hVleast hWleast hθ hg0

/-- For a least-loss plan, strict comparison with another feasible plan is
exactly the existence of a different count in the horizon. -/
theorem roundLeastLoss_lt_iff {K : ℕ} {a R g θ : ℝ} {V W : ℕ → ℝ}
    (hV : RoundPlan K a R V) (hW : RoundPlan K a R W)
    (hVleast : ∀ U : ℕ → ℝ, RoundPlan K a R U →
      roundLoss g θ K V ≤ roundLoss g θ K U)
    (hθ : 0 < θ) (hg : 0 < g) :
    roundLoss g θ K V < roundLoss g θ K W ↔ ∃ t < K, V t ≠ W t := by
  constructor
  · intro hlt
    by_contra h
    have hcoords : ∀ t ≤ K, V t = W t := by
      intro t ht
      by_cases htK : t < K
      · by_contra hne
        exact h ⟨t, htK, hne⟩
      · have htEq : t = K := by omega
        subst t
        rw [hV.1, hW.1]
    have heq := (roundLeastLoss_loss_eq_iff hV hW hVleast hθ hg).2 hcoords
    linarith
  · intro hne
    exact roundLeastLoss_lt_of_ne hV hW hVleast hθ hg hne

/-- The explicit no-ban candidate is the only least-loss plan through the
terminal date. -/
theorem roundCandV_unique_of_leastLoss {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hcond : a + g * a ^ (θ + 1) < 1)
    {W : ℕ → ℝ} (hW : RoundPlan K a R W)
    (hWleast : ∀ U : ℕ → ℝ, RoundPlan K a R U →
      roundLoss g θ K W ≤ roundLoss g θ K U) :
    ∀ t ≤ K, roundCandV K a g θ R t = W t := by
  have hCand := roundCandV_leastLoss (K := K) ha0 ha1 hg0 hg1 hθ hR hcond
  exact roundLeastLoss_unique hCand.1 hW hCand.2 hWleast hθ hg0

/-- An explicit initial-ban candidate satisfying its dual certificate is the
only least-loss plan through the terminal date. -/
theorem roundBanCandV_unique_of_leastLoss {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) {s : ℕ} (hsK : s < K)
    (hρ : s + 1 < K → a * roundBanRho a g θ s ≤ 1)
    (hDpre : ∀ t < s, 0 ≤ roundBanD a g θ t)
    {W : ℕ → ℝ} (hW : RoundPlan K a R W)
    (hWleast : ∀ U : ℕ → ℝ, RoundPlan K a R U →
      roundLoss g θ K W ≤ roundLoss g θ K U) :
    ∀ t ≤ K, roundBanCandV K a g θ R s t = W t := by
  have hCand := roundBanCandV_leastLoss ha0 ha1 hg0 hg1 hθ hR hsK hρ hDpre
  exact roundLeastLoss_unique hCand.1 hW hCand.2 hWleast hθ hg0

/-- At a date where a least-loss plan uses stock at both adjacent dates, the
exchange bracket vanishes. -/
theorem roundExchange_eq_of_use {K : ℕ} {a R g θ : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V)
    (hleast : ∀ W : ℕ → ℝ, RoundPlan K a R W →
      roundLoss g θ K V ≤ roundLoss g θ K W)
    (hθ : 0 < θ) (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    {t : ℕ} (ht : t + 1 < K)
    (huse : 0 < V t - a * V (t + 1))
    (huse_next : 0 < V (t + 1) - a * V (t + 2)) :
    roundBracket a g θ t V = 0 :=
  le_antisymm (roundExchange_nonpos hV hleast hθ ha0 ha1 hg0 ht huse)
    (roundExchange_nonneg hV hleast hθ ha0 ha1 hg0 ht huse_next)

/-- A strictly positive exchange bracket forces zero use at the earlier date. -/
theorem roundUse_eq_zero_of_roundBracket_pos {K : ℕ} {a R g θ : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V)
    (hleast : ∀ W : ℕ → ℝ, RoundPlan K a R W →
      roundLoss g θ K V ≤ roundLoss g θ K W)
    (hθ : 0 < θ) (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    {t : ℕ} (ht : t + 1 < K) (hB : 0 < roundBracket a g θ t V) :
    V t - a * V (t + 1) = 0 := by
  have huse : ¬ 0 < V t - a * V (t + 1) := by
    intro huse
    have hle := roundExchange_nonpos hV hleast hθ ha0 ha1 hg0 ht huse
    linarith
  exact le_antisymm (le_of_not_gt huse) (sub_nonneg.mpr (hV.2.2.1 t (by omega)))

/-- A strictly negative exchange bracket forces zero use at the later date. -/
theorem roundUse_eq_zero_of_roundBracket_neg {K : ℕ} {a R g θ : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V)
    (hleast : ∀ W : ℕ → ℝ, RoundPlan K a R W →
      roundLoss g θ K V ≤ roundLoss g θ K W)
    (hθ : 0 < θ) (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    {t : ℕ} (ht : t + 1 < K) (hB : roundBracket a g θ t V < 0) :
    V (t + 1) - a * V (t + 2) = 0 := by
  have huse : ¬ 0 < V (t + 1) - a * V (t + 2) := by
    intro huse
    have hle := roundExchange_nonneg hV hleast hθ ha0 ha1 hg0 ht huse
    linarith
  exact le_antisymm (le_of_not_gt huse) (sub_nonneg.mpr (hV.2.2.1 (t + 1) (by omega)))

end TwoRates
end SafeAgents
