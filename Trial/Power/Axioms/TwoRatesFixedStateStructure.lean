import Trial.Power.Axioms.TwoRatesFixedStateFeasibility
import Trial.Power.Axioms.TwoRatesScaleInvariance

/-!
# Structure of least-loss plans with a fixed initial count

The fixed-state feasible set is convex and is preserved by simultaneously
scaling its initial count and stock bound.  Strict convexity therefore gives
uniqueness through the terminal date, while scaling gives the exact value
homogeneity and strict monotonicity along each positive scaling ray.
-/

namespace SafeAgents.TwoRates

open Finset

/-- A convex combination of plans with the same fixed initial count remains in
that fixed-state feasible set. -/
theorem roundPlanFrom_roundMix {K : ℕ} {a R x l μ : ℝ} {V W : ℕ → ℝ}
    (hl : 0 ≤ l) (hμ : 0 ≤ μ) (hlμ : l + μ = 1)
    (hV : RoundPlanFrom K a R x V) (hW : RoundPlanFrom K a R x W) :
    RoundPlanFrom K a R x (roundMix l μ V W) := by
  refine ⟨roundPlan_roundMix hl hμ hlμ hV.1 hW.1, ?_⟩
  simp only [roundMix_apply, hV.2, hW.2]
  rw [← add_mul, hlμ, one_mul]

/-- **Uniqueness of a fixed-state least-loss plan through the terminal date.**
Coordinates after the horizon remain irrelevant and are not identified. -/
theorem roundLeastLossFrom_unique {K : ℕ} {a R x g θ : ℝ} {V W : ℕ → ℝ}
    (hV : RoundLeastLossFrom K a R x g θ V)
    (hW : RoundLeastLossFrom K a R x g θ W)
    (hθ : 0 < θ) (hg : 0 < g) :
    ∀ t ≤ K, V t = W t := by
  have hlt : ∀ t < K, V t = W t := by
    by_contra h
    push Not at h
    obtain ⟨t, htK, hte⟩ := h
    let M := roundMix (1 / 2) (1 / 2) V W
    have hM : RoundPlanFrom K a R x M := by
      dsimp [M]
      exact roundPlanFrom_roundMix (by norm_num) (by norm_num) (by norm_num)
        hV.1 hW.1
    have hstrict : roundLoss g θ K M <
        (1 / 2) * roundLoss g θ K V + (1 / 2) * roundLoss g θ K W := by
      dsimp [M]
      exact roundLoss_roundMix_lt hθ hg (by norm_num) (by norm_num) (by norm_num)
        hV.1.1.2.1 hW.1.1.2.1 ⟨t, htK, hte⟩
    have heq : roundLoss g θ K V = roundLoss g θ K W :=
      le_antisymm (hV.2 W hW.1) (hW.2 V hV.1)
    have hright : (1 / 2) * roundLoss g θ K V + (1 / 2) * roundLoss g θ K W =
        roundLoss g θ K V := by rw [heq]; ring
    rw [hright] at hstrict
    have hle := hV.2 M hM
    linarith
  intro t ht
  rcases lt_or_eq_of_le ht with htK | rfl
  · exact hlt t htK
  · rw [hV.1.1.1, hW.1.1.1]

/-- A fixed-state least-loss plan strictly beats every fixed-state feasible
plan that differs at some date in the horizon. -/
theorem roundLeastLossFrom_lt_of_ne {K : ℕ} {a R x g θ : ℝ} {V W : ℕ → ℝ}
    (hV : RoundLeastLossFrom K a R x g θ V)
    (hW : RoundPlanFrom K a R x W)
    (hθ : 0 < θ) (hg : 0 < g) (hne : ∃ t < K, V t ≠ W t) :
    roundLoss g θ K V < roundLoss g θ K W := by
  have hle := hV.2 W hW
  rcases hle.eq_or_lt with heq | hlt
  · have hWleast : ∀ U : ℕ → ℝ, RoundPlanFrom K a R x U →
        roundLoss g θ K W ≤ roundLoss g θ K U := by
      intro U hU
      rw [← heq]
      exact hV.2 U hU
    have hcoords := roundLeastLossFrom_unique hV ⟨hW, hWleast⟩ hθ hg
    obtain ⟨t, htK, hte⟩ := hne
    exact (hte (hcoords t htK.le)).elim
  · exact hlt

/-- For a fixed-state least-loss plan, equality of losses with a feasible
competitor is equivalent to equality of all counts through the terminal date. -/
theorem roundLeastLossFrom_loss_eq_iff {K : ℕ} {a R x g θ : ℝ} {V W : ℕ → ℝ}
    (hV : RoundLeastLossFrom K a R x g θ V)
    (hW : RoundPlanFrom K a R x W)
    (hθ : 0 < θ) (hg : 0 < g) :
    roundLoss g θ K V = roundLoss g θ K W ↔ ∀ t ≤ K, V t = W t := by
  constructor
  · intro heq
    have hWleast : ∀ U : ℕ → ℝ, RoundPlanFrom K a R x U →
        roundLoss g θ K W ≤ roundLoss g θ K U := by
      intro U hU
      rw [← heq]
      exact hV.2 U hU
    exact roundLeastLossFrom_unique hV ⟨hW, hWleast⟩ hθ hg
  · intro hcoords
    unfold roundLoss
    apply Finset.sum_congr rfl
    intro t ht
    rw [hcoords t (Finset.mem_range.mp ht).le]

/-- Every feasible fixed-state problem has a least-loss plan, unique through
the terminal date. -/
theorem exists_roundLeastLossFrom_unique_of_feasible
    {K : ℕ} {a R x g θ : ℝ} (ha : 0 < a) (hg : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) {U : ℕ → ℝ} (hU : RoundPlanFrom K a R x U) :
    ∃ V : ℕ → ℝ, RoundLeastLossFrom K a R x g θ V ∧
      ∀ W : ℕ → ℝ, RoundLeastLossFrom K a R x g θ W → ∀ t ≤ K, V t = W t := by
  obtain ⟨V, hV⟩ := exists_roundLeastLossFrom_of_feasible ha hg hg1 hθ hU
  exact ⟨V, hV, fun _ hW => roundLeastLossFrom_unique hV hW hθ hg⟩

/-- Positive scaling transports a fixed-state plan when both the stock bound
and the fixed initial count are scaled. -/
theorem roundPlanFrom_roundScale {K : ℕ} {a R x c : ℝ} {V : ℕ → ℝ}
    (hc : 0 < c) (hV : RoundPlanFrom K a R x V) :
    RoundPlanFrom K a (c * R) (c * x) (roundScale c V) := by
  refine ⟨roundPlan_roundScale hc hV.1, ?_⟩
  simp only [roundScale_apply, hV.2]

/-- A scaled fixed-state plan can be unscaled, including its initial count. -/
theorem roundPlanFrom_of_roundScale {K : ℕ} {a R x c : ℝ} {V : ℕ → ℝ}
    (hc : 0 < c)
    (hV : RoundPlanFrom K a (c * R) (c * x) (roundScale c V)) :
    RoundPlanFrom K a R x V := by
  refine ⟨roundPlan_of_roundScale hc hV.1, ?_⟩
  apply mul_left_cancel₀ hc.ne'
  simpa only [roundScale_apply] using hV.2

/-- Positive scaling transports fixed-state least-loss plans. -/
theorem roundLeastLossFrom_roundScale {K : ℕ} {a R x g θ c : ℝ} {V : ℕ → ℝ}
    (hc : 0 < c) (hV : RoundLeastLossFrom K a R x g θ V) :
    RoundLeastLossFrom K a (c * R) (c * x) g θ (roundScale c V) := by
  refine ⟨roundPlanFrom_roundScale hc hV.1, ?_⟩
  intro W hW
  let U := roundScale c⁻¹ W
  have hWU : roundScale c U = W := roundScale_inv_right hc.ne' W
  have hU : RoundPlanFrom K a R x U := by
    apply roundPlanFrom_of_roundScale (K := K) (a := a) (R := R) (x := x) (c := c) hc
    rwa [hWU]
  have hVloss := roundLoss_roundScale (g := g) (θ := θ) (K := K)
    (V := V) hc hV.1.1.2.1
  have hUloss := roundLoss_roundScale (g := g) (θ := θ) (K := K)
    (V := U) hc hU.1.2.1
  rw [hVloss, ← hWU, hUloss]
  exact mul_le_mul_of_nonneg_left (hV.2 U hU) (Real.rpow_pos_of_pos hc _).le

/-- Scaling in both state variables reflects as well as preserves fixed-state
least-loss optimality. -/
theorem roundLeastLossFrom_roundScale_iff {K : ℕ} {a R x g θ c : ℝ} {V : ℕ → ℝ}
    (hc : 0 < c) :
    RoundLeastLossFrom K a (c * R) (c * x) g θ (roundScale c V) ↔
      RoundLeastLossFrom K a R x g θ V := by
  constructor
  · intro h
    have hV : RoundPlanFrom K a R x V := roundPlanFrom_of_roundScale hc h.1
    refine ⟨hV, ?_⟩
    intro W hW
    have hs := h.2 (roundScale c W) (roundPlanFrom_roundScale hc hW)
    rw [roundLoss_roundScale hc hV.1.2.1,
      roundLoss_roundScale hc hW.1.2.1] at hs
    exact le_of_mul_le_mul_left hs (Real.rpow_pos_of_pos hc (-θ))
  · intro h
    exact roundLeastLossFrom_roundScale hc h

/-- **Exact value homogeneity.**  Simultaneously scaling the fixed initial
count and stock bound multiplies every least-loss value by `c ^ (-θ)`. -/
theorem roundLeastLossFrom_loss_roundScale
    {K : ℕ} {a R x g θ c : ℝ} {V W : ℕ → ℝ} (hc : 0 < c)
    (hV : RoundLeastLossFrom K a R x g θ V)
    (hW : RoundLeastLossFrom K a (c * R) (c * x) g θ W)
    (hθ : 0 < θ) (hg : 0 < g) :
    roundLoss g θ K W = c ^ (-θ) * roundLoss g θ K V := by
  have hScaled : RoundLeastLossFrom K a (c * R) (c * x) g θ (roundScale c V) :=
    roundLeastLossFrom_roundScale hc hV
  have hcoords := roundLeastLossFrom_unique hScaled hW hθ hg
  calc
    roundLoss g θ K W = roundLoss g θ K (roundScale c V) := by
      unfold roundLoss
      apply Finset.sum_congr rfl
      intro t ht
      rw [← hcoords t (Finset.mem_range.mp ht).le]
    _ = c ^ (-θ) * roundLoss g θ K V :=
      roundLoss_roundScale hc hV.1.1.2.1

/-- **Strict value monotonicity on a scaling ray.**  If both the initial count
and stock bound are multiplied by `c > 1`, every fixed-state least-loss value
strictly decreases. -/
theorem roundLeastLossFrom_loss_lt_of_one_lt_scale
    {K : ℕ} {a R x g θ c : ℝ} {V W : ℕ → ℝ} (hc : 1 < c)
    (hV : RoundLeastLossFrom K a R x g θ V)
    (hW : RoundLeastLossFrom K a (c * R) (c * x) g θ W)
    (hθ : 0 < θ) (hg : 0 < g) (hK : 0 < K) :
    roundLoss g θ K W < roundLoss g θ K V := by
  rw [roundLeastLossFrom_loss_roundScale (zero_lt_one.trans hc) hV hW hθ hg]
  have hfactor : c ^ (-θ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hc (by linarith)
  have hpos : 0 < roundLoss g θ K V := roundLoss_pos hg hK hV.1.1.2.1
  simpa using mul_lt_mul_of_pos_right hfactor hpos

/-- In one round the loss depends only on the fixed initial count. -/
theorem roundLoss_roundPlanFrom_one {a R x g θ : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlanFrom 1 a R x V) :
    roundLoss g θ 1 V = x ^ (-θ) := by
  simp [roundLoss, hV.2]

/-- **Complete one-round fixed-state characterisation.**  Every feasible plan
is least-loss, and its value is exactly `x ^ (-θ)`. -/
theorem roundLeastLossFrom_one_iff {a R x g θ : ℝ} {V : ℕ → ℝ} :
    RoundLeastLossFrom 1 a R x g θ V ↔ RoundPlanFrom 1 a R x V := by
  constructor
  · intro h
    exact h.1
  · intro hV
    refine ⟨hV, ?_⟩
    intro W hW
    rw [roundLoss_roundPlanFrom_one hV, roundLoss_roundPlanFrom_one hW]

/-- The largest date-one count compatible with the two one-step constraints
of a two-round fixed-state plan. -/
noncomputable def roundFixedTwoNext (a R x : ℝ) : ℝ :=
  min (x / a) ((R - x) / (1 - a))

/-- The two-round loss as a function of the initial and date-one counts. -/
theorem roundLoss_two_of_initial {g θ x : ℝ} {V : ℕ → ℝ} (hV0 : V 0 = x) :
    roundLoss g θ 2 V = x ^ (-θ) + g * V 1 ^ (-θ) := by
  norm_num [roundLoss, Finset.sum_range_succ, hV0]

/-- The explicit two-round fixed-state plan uses the largest feasible date-one
count `roundFixedTwoNext`. -/
theorem roundLeastLossFrom_two {a R x g θ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ)
    (hx : 0 < x) (hxR : x < R) :
    RoundLeastLossFrom 2 a R x g θ
      (roundTwoLevelPlan 2 x (roundFixedTwoNext a R x)) := by
  let y := roundFixedTwoNext a R x
  have hb : 0 < 1 - a := sub_pos.mpr ha1
  have hy : 0 < y := by
    dsimp [y, roundFixedTwoNext]
    exact lt_min (div_pos hx ha) (div_pos (sub_pos.mpr hxR) hb)
  have hya : y ≤ x / a := by
    exact min_le_left _ _
  have hyR : y ≤ (R - x) / (1 - a) := by
    exact min_le_right _ _
  have hfirst : a * y ≤ x := by
    calc
      a * y ≤ a * (x / a) := mul_le_mul_of_nonneg_left hya ha.le
      _ = x := by field_simp [ha.ne']
  have hstock : x + (1 - a) * y ≤ R := by
    have h := mul_le_mul_of_nonneg_left hyR hb.le
    have hEq : (1 - a) * ((R - x) / (1 - a)) = R - x := by
      field_simp [hb.ne']
    rw [hEq] at h
    linarith
  have hplan : RoundPlanFrom 2 a R x (roundTwoLevelPlan 2 x y) := by
    apply roundPlanFrom_twoLevelPlan (by norm_num) ha1.le hx hy hfirst
    simpa using hstock
  refine ⟨hplan, ?_⟩
  intro W hW
  have hW1 : 0 < W 1 := hW.1.2.1 1 (by norm_num)
  have hWstep : a * W 1 ≤ x := by
    have h := hW.1.2.2.1 0 (by norm_num)
    rwa [hW.2] at h
  have hWtotal : roundTotalUse a 2 W = x + (1 - a) * W 1 := by
    rw [roundTotalUse_eq hW.1.1, hW.2]
    norm_num [Finset.sum_range_succ]
  have hWstock : x + (1 - a) * W 1 ≤ R := by
    rw [← hWtotal]
    exact hW.1.2.2.2
  have hWyle : W 1 ≤ y := by
    dsimp [y, roundFixedTwoNext]
    rw [le_min_iff]
    constructor
    · apply (le_div_iff₀ ha).2
      simpa [mul_comm] using hWstep
    · apply (le_div_iff₀ hb).2
      nlinarith
  have hpow : y ^ (-θ) ≤ W 1 ^ (-θ) :=
    Real.rpow_le_rpow_of_nonpos hW1 hWyle (by linarith)
  rw [roundLoss_two_of_initial (roundTwoLevelPlan_zero 2 x y),
    roundLoss_two_of_initial hW.2,
    roundTwoLevelPlan_of_ne_zero_of_lt (by norm_num : (1 : ℕ) ≠ 0)
      (by norm_num : (1 : ℕ) < 2)]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hpow hg.le)

/-- The loss of the explicit two-round profile in closed form. -/
theorem roundLoss_roundFixedTwo (a R x g θ : ℝ) :
    roundLoss g θ 2 (roundTwoLevelPlan 2 x (roundFixedTwoNext a R x)) =
      x ^ (-θ) + g * (roundFixedTwoNext a R x) ^ (-θ) := by
  exact roundLoss_two_of_initial (roundTwoLevelPlan_zero 2 x _)

/-- Every two-round fixed-state least-loss plan has the explicit largest
feasible date-one count. -/
theorem roundLeastLossFrom_two_date_one_eq {a R x g θ : ℝ} {V : ℕ → ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ)
    (hx : 0 < x) (hxR : x < R)
    (hV : RoundLeastLossFrom 2 a R x g θ V) :
    V 1 = roundFixedTwoNext a R x := by
  have hC := roundLeastLossFrom_two ha ha1 hg hθ hx hxR
  have hcoords := roundLeastLossFrom_unique hC hV hθ hg
  have h1 := hcoords 1 (by norm_num)
  rw [roundTwoLevelPlan_of_ne_zero_of_lt (by norm_num) (by norm_num)] at h1
  exact h1.symm

/-- Every two-round fixed-state least-loss plan has the explicit optimal value. -/
theorem roundLeastLossFrom_two_loss_eq {a R x g θ : ℝ} {V : ℕ → ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ)
    (hx : 0 < x) (hxR : x < R)
    (hV : RoundLeastLossFrom 2 a R x g θ V) :
    roundLoss g θ 2 V =
      x ^ (-θ) + g * (roundFixedTwoNext a R x) ^ (-θ) := by
  rw [roundLoss_two_of_initial hV.1.2,
    roundLeastLossFrom_two_date_one_eq ha ha1 hg hθ hx hxR hV]

end SafeAgents.TwoRates
