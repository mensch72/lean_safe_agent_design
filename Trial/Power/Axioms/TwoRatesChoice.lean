import Trial.Power.Axioms.TwoRatesPolicy
import SafeAgents.Rules.ReferenceVersions

/-!
# A reduced two-rates stock choice under the soft candidate rule

This file separates two objects that must not be identified (the long-term power `roundL`
and the positivity lemmas are in `TwoRatesPolicy.lean`):

* `roundBanV2` and `roundCandV` are least-loss **comparison plans** for the
  candidate metric.  They are not robot policies.
* `roundChoice` is a two-action choice point for the earlier one-state candidate
  family `Par.law`.  `roundSoftPolicy` evaluates that family at its existing
  `softMaxRef` reference version.  It is a reduced calculation, not yet a full
  `Proposal` instance on a stock-chain `RoundModel`.

For `0 ≤ x < R`, `roundTwoV a R x` is the feasible two-round plan that uses `x`
at date 0 and `R - x` at date 1.  Thus `x = 0` is the banned-start plan and
`x > 0` is a feasible use action.  Its counts and loss are computed in closed
form below.  In the no-ban regime the geometric amount prescribed by
`roundCandV` can be used as `x`; in the ban regime that candidate need not be
feasible, so this file does not misrepresent it as a robot action.

* `roundCandV_two_eq_roundTwoV`: in the no-ban regime the least-loss plan of two rounds is a
  `roundTwoV`, with date-0 use `V 0 − a V 1`.
* `roundLoss_roundTwoV_lt`: in the ban regime with `1 < a + g a^(θ+1)` the holding plan has
  strictly smaller loss than any plan with use at date 0; `roundSoftPolicy_ban_lt`: hence at the
  soft-maximum reference the rule gives `use` strictly smaller probability than `hold`;
  `twoRoundChoice_ban_lt`: the strict preference at any reference at least both powers;
  `roundCandV_two_loss_lt` (via the strictly convex mixture `rpow_mix_lt`): without a ban
  (`a + g a^(θ+1) < 1`) the least-loss plan `roundCandV` has strictly smaller loss than holding;
  `roundSoftPolicy_noBan_lt`: hence at the soft-maximum reference the rule gives `hold` strictly
  smaller probability than `use`; `roundCandV_roundL_lt_ban` and `twoRoundChoice_noBan_lt`: the
  same strict preference at any reference at least both powers.
* `roundChoice_net_sub`: with a reference at least both powers, the net score difference of
  `hold` and `use` is `w(r) β_A (qH − qU) + (B(r) + (1 − w(r)) β_P) (ℓhold − ℓuse)`: the exchange
  rate between assistance and long-term power.
* `roundSoftPolicy_odds`: at the soft-maximum reference the odds of two actions with equal
  assistance are `exp` of `(B(r) + (1 − w(r)) β_P)` times the difference of their long-term powers.
* `roundSoftPolicy_ban_le` / `roundSoftPolicy_noBan_le`: at that reference the rule weakly prefers
  holding in the ban regime and using as `roundCandV` does when there is no ban, with equal
  assistance values.
-/

namespace SafeAgents.TwoRates

open SafeAgents.Constrained

/-- The two actions in the reduced stock choice. -/
inductive StockAction : Type
  /-- Use nothing at date 0; use the whole stock at date 1. -/
  | hold
  /-- Use `x > 0` at date 0 and the remainder at date 1. -/
  | use
  deriving DecidableEq

/-- **A feasible two-round stock plan parameterized by its date-0 use `x`.**
The counts are `V₀ = x + a (R - x)`, `V₁ = R - x`, and `V₂ = 0`; hence the
uses are `V₀ - aV₁ = x` and `V₁ - aV₂ = R - x`. -/
noncomputable def roundTwoV (a R x : ℝ) : ℕ → ℝ :=
  fun t => if t = 0 then x + a * (R - x) else if t = 1 then R - x else 0

@[simp] theorem roundTwoV_at_zero (a R x : ℝ) :
    roundTwoV a R x 0 = x + a * (R - x) := by
  simp [roundTwoV]

@[simp] theorem roundTwoV_at_one (a R x : ℝ) :
    roundTwoV a R x 1 = R - x := by
  simp [roundTwoV]

@[simp] theorem roundTwoV_at_two (a R x : ℝ) :
    roundTwoV a R x 2 = 0 := by
  norm_num [roundTwoV]

/-- The parameterized two-round profile uses exactly the stock `R`. -/
theorem roundTwoV_totalUse (a R x : ℝ) :
    roundTotalUse a 2 (roundTwoV a R x) = R := by
  simp [roundTotalUse, Finset.sum_range_succ, roundTwoV]
  ring

/-- **Feasibility of the two-round profile.**  For `0 ≤ x < R`, positive `a`
and positive `R`, it is a `RoundPlan`; both dates have positive counts. -/
theorem roundTwoV_plan {a R x : ℝ} (ha : 0 < a) (_hR : 0 < R)
    (hx : 0 ≤ x) (hxR : x < R) : RoundPlan 2 a R (roundTwoV a R x) := by
  have hrem : 0 < R - x := sub_pos.mpr hxR
  refine ⟨roundTwoV_at_two a R x, ?_, ?_, ?_⟩
  · intro t ht
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl
    · rw [roundTwoV_at_zero]
      positivity
    · rw [roundTwoV_at_one]
      exact hrem
  · intro t ht
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl
    · rw [roundTwoV_at_zero, roundTwoV_at_one]
      linarith
    · rw [roundTwoV_at_one, roundTwoV_at_two, mul_zero]
      exact hrem.le
  · change roundTotalUse a 2 (roundTwoV a R x) ≤ R
    rw [roundTwoV_totalUse]

/-- **Closed form of the two-round loss.** -/
theorem roundLoss_roundTwoV (a g θ R x : ℝ) :
    roundLoss g θ 2 (roundTwoV a R x) =
      (x + a * (R - x)) ^ (-θ) + g * (R - x) ^ (-θ) := by
  norm_num [roundLoss, Finset.sum_range_succ, roundTwoV]

/-- The loss of every feasible parameterized two-round profile is positive. -/
theorem roundLoss_roundTwoV_pos {a g θ R x : ℝ} (ha : 0 < a) (hg : 0 < g)
    (hx : 0 ≤ x) (hxR : x < R) : 0 < roundLoss g θ 2 (roundTwoV a R x) := by
  rw [roundLoss_roundTwoV]
  have hrem : 0 < R - x := sub_pos.mpr hxR
  have hcount : 0 < x + a * (R - x) := by positivity
  positivity

/-- **Closed form of the power used as `ChoicePoint.after` in the reduced choice.** -/
theorem roundL_roundTwoV (a g θ R x : ℝ) :
    roundL g θ 2 (roundTwoV a R x) =
      -Real.logb 2 ((x + a * (R - x)) ^ (-θ) + g * (R - x) ^ (-θ)) := by
  rw [roundL, roundLoss_roundTwoV]

/-- At `x = 0`, the parameterized profile is exactly the banned-start plan
`roundBanV2`: no use at date 0 and all stock used at date 1. -/
theorem roundTwoV_hold (a R : ℝ) : roundTwoV a R 0 = roundBanV2 a R := by
  funext t
  by_cases h0 : t = 0
  · subst t
    simp [roundTwoV, roundBanV2]
  by_cases h1 : t = 1
  · subst t
    simp [roundTwoV, roundBanV2]
  simp [roundTwoV, roundBanV2, h0, h1]

/-- **The two-round least-loss ban criterion**, transferred to `roundTwoV`.
The left side says that the hold profile is least-loss among all feasible
plans.  This is a statement about the variational benchmark only. -/
theorem roundTwoHold_leastLoss_iff {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R) :
    (∀ W : ℕ → ℝ, RoundPlan 2 a R W →
      roundLoss g θ 2 (roundTwoV a R 0) ≤ roundLoss g θ 2 W) ↔
      1 ≤ a + g * a ^ (θ + 1) := by
  rw [roundTwoV_hold]
  exact roundBanV2_leastLoss_iff ha0 ha1 hg0 hθ hR

/-- **The reduced two-action choice point.**  `after hold` and `after use` are
the closed-form powers of the corresponding two-round continuations.  The
assistance values `qH` and `qU` are arguments.  `present` is a dummy zero:
this reduced object supports references such as `softMaxRef` that read the
menu and `after`, but it does not implement the own-reference fixed point.

The least-loss plans above are comparison objects of the metric, not rules for
the robot.  This choice point is the robot-rule calculation. -/
noncomputable def roundChoice (a g θ R x qH qU : ℝ) : ChoicePoint StockAction where
  menu := [.hold, .use]
  after := fun act => match act with
    | .hold => roundL g θ 2 (roundTwoV a R 0)
    | .use => roundL g θ 2 (roundTwoV a R x)
  assist := fun act => match act with
    | .hold => qH
    | .use => qU
  present := fun _ => 0
  level := 0

/-- **The existing soft-maximum reference version, evaluated as a policy.** -/
noncomputable def roundSoftPolicy {A : Type} (P : Par) (c : ChoicePoint A) : A → ℝ :=
  P.law c (softMax P.beta c.menu c.after)

/-- `roundSoftPolicy` is precisely the candidate family rule at `softMaxRef`.
This is the robot rule; it is not the least-loss benchmark. -/
theorem roundSoftPolicy_spec {A : Type} (P : Par) (c : ChoicePoint A) :
    familyRule softMaxRef P c (softMax P.beta c.menu c.after) (roundSoftPolicy P c) := by
  exact ⟨rfl, rfl⟩

/-- The net score at the reduced choice, written out in the parameters and
strengths.  Here `ℓH` and `ℓU` are the two closed-form `roundL` values. -/
theorem roundChoice_net (P : Par) (a g θ R x qH qU r : ℝ) (act : StockAction) :
    P.net (roundChoice a g θ R x qH qU) r act =
      P.weight r * P.betaA * (roundChoice a g θ R x qH qU).assist act -
        P.penalty r * max 0 (r - (roundChoice a g θ R x qH qU).after act) +
        (1 - P.weight r) * P.betaP * (roundChoice a g θ R x qH qU).after act := by
  exact Par.net_eq P (roundChoice a g θ R x qH qU) r act

/-- **Explicit probability of `use` at a reference `r`.**  The denominator is
exactly `exp (net hold) + exp (net use)`.  Expanding `roundChoice_net` and the
two `after` projections gives the probability entirely in `a, g, θ, R, x`,
the assistance values, the reference, and the strengths. -/
theorem roundChoice_law_use (P : Par) (hP : 0 < P.beta)
    (a g θ R x qH qU r : ℝ) :
    P.law (roundChoice a g θ R x qH qU) r .use =
      Real.exp (P.net (roundChoice a g θ R x qH qU) r .use) /
        (Real.exp (P.net (roundChoice a g θ R x qH qU) r .hold) +
          Real.exp (P.net (roundChoice a g θ R x qH qU) r .use)) := by
  rw [law_apply hP (by simp [roundChoice]) r (by simp [roundChoice])]
  simp [roundChoice]

/-- **Fully expanded closed form of the use probability.**  This is the
softmax formula in `a, g, θ, R, x`, the two assistance values, the reference
`r`, and all fields of `P`; `roundL_roundTwoV` further expands each `roundL`
as `-logb 2` of the corresponding closed-form loss. -/
theorem roundChoice_law_use_expanded (P : Par) (hP : 0 < P.beta)
    (a g θ R x qH qU r : ℝ) :
    P.law (roundChoice a g θ R x qH qU) r .use =
      Real.exp (P.weight r * P.betaA * qU -
        P.penalty r * max 0 (r - roundL g θ 2 (roundTwoV a R x)) +
        (1 - P.weight r) * P.betaP * roundL g θ 2 (roundTwoV a R x)) /
      (Real.exp (P.weight r * P.betaA * qH -
        P.penalty r * max 0 (r - roundL g θ 2 (roundTwoV a R 0)) +
        (1 - P.weight r) * P.betaP * roundL g θ 2 (roundTwoV a R 0)) +
      Real.exp (P.weight r * P.betaA * qU -
        P.penalty r * max 0 (r - roundL g θ 2 (roundTwoV a R x)) +
        (1 - P.weight r) * P.betaP * roundL g θ 2 (roundTwoV a R x))) := by
  rw [roundChoice_law_use P hP]
  simp only [roundChoice_net]
  rfl

/-- **The soft-max-reference policy still uses with positive probability.** -/
theorem roundSoftPolicy_use_pos (P : Par) (hP : 0 < P.beta)
    (a g θ R x qH qU : ℝ) :
    0 < roundSoftPolicy P (roundChoice a g θ R x qH qU) .use := by
  exact law_pos hP (by simp [roundChoice]) _ (by simp [roundChoice])

/-- **The soft-max-reference policy is strictly mixed.**  Both `use` and `hold`
have positive probability, so `0 < p(use) < 1`; the rule never implements the
benchmark's deterministic ban. -/
theorem roundSoftPolicy_use_lt_one (P : Par) (hP : 0 < P.beta)
    (a g θ R x qH qU : ℝ) :
    roundSoftPolicy P (roundChoice a g θ R x qH qU) .use < 1 := by
  rw [roundSoftPolicy, roundChoice_law_use P hP]
  have hH : 0 < Real.exp (P.net (roundChoice a g θ R x qH qU)
      (softMax P.beta (roundChoice a g θ R x qH qU).menu
        (roundChoice a g θ R x qH qU).after) .hold) := Real.exp_pos _
  have hU : 0 < Real.exp (P.net (roundChoice a g θ R x qH qU)
      (softMax P.beta (roundChoice a g θ R x qH qU).menu
        (roundChoice a g θ R x qH qU).after) .use) := Real.exp_pos _
  apply (div_lt_one (by positivity)).2
  linarith

/-- **The least-loss plan of two rounds in the no-ban regime is a `roundTwoV`**: its date-0 use is
`x = V 0 − a V 1` and the rest is used at date 1. -/
theorem roundCandV_two_eq_roundTwoV {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hR : 0 < R) :
    roundCandV 2 a g θ R =
      roundTwoV a R (roundCandV 2 a g θ R 0 - a * roundCandV 2 a g θ R 1) := by
  set V := roundCandV 2 a g θ R with hV
  set x := V 0 - a * V 1 with hx
  have htot : roundTotalUse a 2 V = R := roundCandV_totalUse ha0 ha1 hg0 hR (by norm_num)
  rw [roundTotalUse_eq (roundCandV_eq_zero 2 a g θ R)] at htot
  rw [show 2 - 1 = 1 by norm_num, Finset.sum_range_one] at htot
  have hRx : R - x = V 1 := by rw [hx]; linarith
  have hV0 : x + a * (R - x) = V 0 := by rw [hRx, hx]; ring
  funext t
  by_cases h0 : t = 0
  · subst h0; simp [roundTwoV, hV0]
  by_cases h1 : t = 1
  · subst h1; simp [roundTwoV, hRx]
  have ht2 : ¬ t < 2 := by omega
  have hzero : V t = 0 := by
    rw [hV]
    simp [roundCandV, ht2]
  rw [hzero]
  simp [roundTwoV, h0, h1]

/-- **A strictly convex mixture**: for `θ > 0`, `0 < a < 1` and `0 < t < 1`,
`(a + (1 − a) t)^(θ + 1) < a + (1 − a) t^(θ + 1)` (strict convexity of `x ↦ x^(θ+1)`). -/
theorem rpow_mix_lt {a t θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (hθ : 0 < θ) :
    (a + (1 - a) * t) ^ (θ + 1) < a + (1 - a) * t ^ (θ + 1) := by
  have hconv : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ (θ + 1)) :=
    strictConvexOn_rpow (by linarith)
  have h := hconv.map_sum_lt
    (t := Finset.univ) (w := fun b : Bool => if b then a else 1 - a)
    (p := fun b : Bool => if b then (1 : ℝ) else t)
    (by intro i _; cases i <;> simp [ha0, sub_pos.2 ha1])
    (by simp [Fintype.univ_bool])
    (by intro i _; cases i <;> simp [Set.mem_Ici, ht0.le])
    (by refine ⟨true, Finset.mem_univ _, false, Finset.mem_univ _, ?_⟩
        exact fun h => ht1.ne h.symm)
  simpa [Fintype.univ_bool, smul_eq_mul] using h

/-- **In the ban regime the holding plan has strictly smaller loss than any plan with use at date
0**: for `1 < a + g a^(θ+1)` and `0 < x < R`,
`roundLoss … (roundTwoV a R 0) < roundLoss … (roundTwoV a R x)`. -/
theorem roundLoss_roundTwoV_lt {a g θ R x : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hθ : 0 < θ) (hR : 0 < R) (hx0 : 0 < x) (hxR : x < R)
    (hban : 1 < a + g * a ^ (θ + 1)) :
    roundLoss g θ 2 (roundTwoV a R 0) < roundLoss g θ 2 (roundTwoV a R x) := by
  rw [roundLoss_roundTwoV, roundLoss_roundTwoV]
  have h0a : 0 + a * (R - 0) = a * R := by ring
  have h0b : R - 0 = R := by ring
  rw [h0a, h0b]
  have hxeq : x + a * (R - x) = a * R + (1 - a) * x := by ring
  rw [hxeq]
  set c : ℝ := (1 - a) * x with hcdef
  have hc0 : 0 < c := mul_pos (by linarith) hx0
  have hapow : 0 < a ^ (θ + 1) := Real.rpow_pos_of_pos ha0 _
  have hb1 := rpow_add_neg_sub_ge (θ := θ) (x := a * R) (c := c) hθ (mul_pos ha0 hR) hc0
  have hb2 := rpow_sub_neg_sub_ge (θ := θ) (x := R) (δ := x) hθ hx0 hxR
  have hmul : g * (θ * R ^ (-(θ + 1)) * x) ≤ g * ((R - x) ^ (-θ) - R ^ (-θ)) :=
    mul_le_mul_of_nonneg_left hb2 hg0.le
  have hbr : 0 < g - (1 - a) * a ^ (-(θ + 1)) := by
    have hlt : 1 - a < g * a ^ (θ + 1) := by linarith
    have h3 : (1 - a) * a ^ (-(θ + 1)) < g * a ^ (θ + 1) * a ^ (-(θ + 1)) :=
      mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos ha0 _)
    have he : a ^ (θ + 1) * a ^ (-(θ + 1)) = 1 := by
      rw [← Real.rpow_add ha0]
      simp
    rw [mul_assoc, he, mul_one] at h3
    exact sub_pos.2 h3
  have hL : 0 < θ * R ^ (-(θ + 1)) * x * (g - (1 - a) * a ^ (-(θ + 1))) := by positivity
  have hsum : -θ * (a * R) ^ (-(θ + 1)) * c + g * (θ * R ^ (-(θ + 1)) * x) =
      θ * R ^ (-(θ + 1)) * x * (g - (1 - a) * a ^ (-(θ + 1))) := by
    rw [hcdef, Real.mul_rpow ha0.le hR.le]
    have hA : a ^ (-(θ + 1)) = (a ^ (θ + 1))⁻¹ := Real.rpow_neg ha0.le (θ + 1)
    have hRn : R ^ (-(θ + 1)) = (R ^ (θ + 1))⁻¹ := Real.rpow_neg hR.le (θ + 1)
    rw [hA, hRn]
    field_simp
    ring
  linarith

/-- **Without a ban the least-loss plan of two rounds has strictly smaller loss than holding**:
for `a + g a^(θ+1) < 1`,
`roundLoss g θ 2 (roundCandV 2 a g θ R) < roundLoss g θ 2 (roundBanV2 a R)`. -/
theorem roundCandV_two_loss_lt {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) (hcond : a + g * a ^ (θ + 1) < 1) :
    roundLoss g θ 2 (roundCandV 2 a g θ R) < roundLoss g θ 2 (roundBanV2 a R) := by
  set V := roundCandV 2 a g θ R with hV
  set C := V 0 with hCdef
  set c0 := roundC0 a g θ with hc0def
  set D := roundD 2 a g θ with hDdef
  set x0 := V 0 - a * V 1 with hx0def
  have hDpos : 0 < D := roundD_pos ha0 ha1 hg0
  have hc0pos : 0 < c0 := roundC0_pos ha1 hg0
  have hCpos : 0 < C := by
    rw [hCdef, hV, roundCandV_zero_date a g θ R (by norm_num)]
    exact div_pos hR hDpos
  have hC : C = R / D := by
    rw [hCdef, hV]; exact roundCandV_zero_date a g θ R (by norm_num)
  have hV1 : V 1 = c0 * C := by
    have h1 : V 1 = roundC0 a g θ * (R / roundD 2 a g θ) := by
      rw [hV, roundCandV_of_pos a g θ R (by norm_num) (by norm_num)]; simp
    rw [h1, ← hc0def, ← hDdef, ← hC]
  have hD : D = 1 + (1 - a) * c0 := by
    rw [hDdef, hc0def]
    unfold roundD geomSum
    simp
  have hRCD : R = C * D := by
    rw [hC]; field_simp
  have htot : R = V 0 + (1 - a) * V 1 := by
    have h := roundCandV_totalUse (K := 2) (a := a) (g := g) (θ := θ) (R := R) ha0 ha1 hg0 hR
      (by norm_num)
    rw [← hV] at h
    rw [← h, roundTotalUse_eq (roundCandV_eq_zero 2 a g θ R)]
    rw [show 2 - 1 = 1 by norm_num, Finset.sum_range_one]
  have hRx : R - x0 = V 1 := by rw [hx0def]; linarith
  have hV0x : x0 + a * (R - x0) = V 0 := by rw [hRx, hx0def]; ring
  -- the loss of the candidate plan
  have hLV : roundLoss g θ 2 V = C ^ (-θ) + g * (c0 * C) ^ (-θ) := by
    have e : V = roundTwoV a R x0 := by
      rw [hV, hx0def]
      exact roundCandV_two_eq_roundTwoV (θ := θ) ha0 ha1 hg0 hR
    rw [e, roundLoss_roundTwoV, hV0x, hRx, hV1, hCdef]
  -- the loss of the ban plan
  have hLB : roundLoss g θ 2 (roundBanV2 a R) = (a * R) ^ (-θ) + g * R ^ (-θ) := by
    rw [← roundTwoV_hold, roundLoss_roundTwoV]
    simp
  rw [hLV, hLB]
  -- algebra: reduce to `D^(θ+1) < a^(−θ) + g`
  have hc0pow : c0 ^ (-θ) = c0 * (1 - a) / g := by
    have h2 : c0 ^ (-(θ + 1)) = (1 - a) / g := roundC0_inv_pow ha1 hg0 hθ
    have hsplit : c0 ^ (-θ) = c0 * c0 ^ (-(θ + 1)) := by
      rw [show (-θ : ℝ) = 1 + (-(θ + 1)) by ring, Real.rpow_add hc0pos, Real.rpow_one]
    rw [hsplit, h2]; ring
  have hlhs : C ^ (-θ) + g * (c0 * C) ^ (-θ) = C ^ (-θ) * D := by
    rw [Real.mul_rpow hc0pos.le hCpos.le, hc0pow]
    have h1 : g * (c0 * (1 - a) / g * C ^ (-θ)) = (1 - a) * c0 * C ^ (-θ) := by
      field_simp
    rw [h1]
    rw [show C ^ (-θ) + (1 - a) * c0 * C ^ (-θ) = C ^ (-θ) * (1 + (1 - a) * c0) by ring,
      ← hD]
  have hrhs : (a * R) ^ (-θ) + g * R ^ (-θ) = C ^ (-θ) * D ^ (-θ) * (a ^ (-θ) + g) := by
    rw [hRCD]
    have h1 : (a * (C * D)) ^ (-θ) = a ^ (-θ) * (C ^ (-θ) * D ^ (-θ)) := by
      rw [Real.mul_rpow ha0.le (by positivity : 0 ≤ C * D),
        Real.mul_rpow hCpos.le hDpos.le]
    have h2 : (C * D) ^ (-θ) = C ^ (-θ) * D ^ (-θ) := Real.mul_rpow hCpos.le hDpos.le
    rw [h1, h2]
    ring
  rw [hlhs, hrhs]
  -- convexity: `D^(θ+1) < a^(−θ) + g`
  have hDpow : D ^ (θ + 1) < a ^ (-θ) + g := by
    set t := a * c0 with htdef
    have ht0 : 0 < t := mul_pos ha0 hc0pos
    have htp : t ^ (θ + 1) = a ^ (θ + 1) * g / (1 - a) := by
      rw [htdef, Real.mul_rpow ha0.le hc0pos.le, roundC0_pow ha1 hg0 hθ]
      ring
    have ht1 : t < 1 := by
      have hlt : t ^ (θ + 1) < 1 := by
        rw [htp, div_lt_one (sub_pos.2 ha1)]
        linarith
      rcases (Real.rpow_lt_one_iff_of_pos ht0).1 hlt with ⟨_, hcon⟩ | ⟨h, _⟩
      · linarith
      · exact h
    have hmix := rpow_mix_lt ha0 ha1 ht0 ht1 hθ
    have hleft : (a + (1 - a) * t) ^ (θ + 1) = a ^ (θ + 1) * D ^ (θ + 1) := by
      have had : a + (1 - a) * t = a * D := by rw [hD, htdef]; ring
      rw [had, Real.mul_rpow ha0.le hDpos.le]
    have hright : a + (1 - a) * t ^ (θ + 1) = a ^ (θ + 1) * (a ^ (-θ) + g) := by
      rw [htp]
      have hdiv : (1 - a) * (a ^ (θ + 1) * g / (1 - a)) = a ^ (θ + 1) * g := by
        field_simp
      rw [hdiv]
      have hamul : a ^ (θ + 1) * a ^ (-θ) = a := by
        rw [← Real.rpow_add ha0]
        have : θ + 1 + -θ = 1 := by ring
        rw [this, Real.rpow_one]
      rw [mul_add, hamul]
    rw [hleft, hright] at hmix
    exact lt_of_mul_lt_mul_left hmix (Real.rpow_pos_of_pos ha0 (θ + 1)).le
  -- finish
  have hDpowpos : 0 < D ^ (θ + 1) := Real.rpow_pos_of_pos hDpos _
  have hpos : 0 < C ^ (-θ) * D ^ (-θ) := mul_pos (Real.rpow_pos_of_pos hCpos _)
    (Real.rpow_pos_of_pos hDpos _)
  have hmul : C ^ (-θ) * D < C ^ (-θ) * D ^ (-θ) * (a ^ (-θ) + g) := by
    have hcast : C ^ (-θ) * D ^ (-θ) * D ^ (θ + 1) = C ^ (-θ) * D := by
      rw [mul_assoc, ← Real.rpow_add hDpos]
      have : -(θ) + (θ + 1) = 1 := by ring
      rw [this, Real.rpow_one]
    rw [← hcast]
    exact mul_lt_mul_of_pos_left hDpow hpos
  exact hmul

/-- **Without a ban the least-loss plan has strictly greater long-term power than holding**. -/
theorem roundCandV_roundL_lt_ban {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) (hcond : a + g * a ^ (θ + 1) < 1) :
    roundL g θ 2 (roundBanV2 a R) < roundL g θ 2 (roundCandV 2 a g θ R) := by
  have hloss := roundCandV_two_loss_lt ha0 ha1 hg0 hg1 hθ hR hcond
  have hplanV := (roundCandV_leastLoss (K := 2) ha0 ha1 hg0 hg1 hθ hR hcond).1
  have hplanB := roundBanV2_plan (a := a) (R := R) ha0 hR
  exact (roundL_lt_iff (V := roundBanV2 a R) (W := roundCandV 2 a g θ R)
    (roundLoss_pos hg0 (by norm_num) hplanB.2.1)
    (roundLoss_pos hg0 (by norm_num) hplanV.2.1)).2 hloss

/-- **Strict preference for the least-loss plan without a ban** at any reference at least both
powers: `twoRoundChoice` with the power of `roundCandV` against that of `roundBanV2` gives the
candidate action (`true`) strictly more probability than holding (`false`). -/
theorem twoRoundChoice_noBan_lt {P : Par} (hP : P.Ok) {a g θ R r : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R)
    (hcond : a + g * a ^ (θ + 1) < 1)
    (hr : roundL g θ 2 (roundCandV 2 a g θ R) ≤ r)
    (hu : roundL g θ 2 (roundBanV2 a R) ≤ r) :
    P.law (twoRoundChoice (roundL g θ 2 (roundCandV 2 a g θ R))
        (roundL g θ 2 (roundBanV2 a R))) r false <
      P.law (twoRoundChoice (roundL g θ 2 (roundCandV 2 a g θ R))
        (roundL g θ 2 (roundBanV2 a R))) r true :=
  twoRoundChoice_lt_of_lt hP (roundCandV_roundL_lt_ban ha0 ha1 hg0 hg1 hθ hR hcond) hr hu

/-- **The exchange rate between assistance and long-term power** at the two-round choice point:
for a reference at least both powers, the net score difference of `hold` against `use` is
`w(r) β_A (qH − qU) + (B(r) + (1 − w(r)) β_P) (ℓhold − ℓuse)`, with `qH`, `qU` the assistance
values and `ℓhold`, `ℓuse` the long-term powers of the two plans. So the rule is willing to give
up at most `(B(r) + (1 − w(r)) β_P)/(w(r) β_A)` bits of long-term power per unit of assistance
(compare (K10), the bounded exchange rate, in `notes/constrained-rules.md`). -/
theorem roundChoice_net_sub {P : Par} {a g θ R x qH qU r : ℝ}
    (hh : roundL g θ 2 (roundTwoV a R 0) ≤ r) (hu : roundL g θ 2 (roundTwoV a R x) ≤ r) :
    P.net (roundChoice a g θ R x qH qU) r .hold -
        P.net (roundChoice a g θ R x qH qU) r .use =
      P.weight r * P.betaA * (qH - qU) +
        (P.penalty r + (1 - P.weight r) * P.betaP) *
          (roundL g θ 2 (roundTwoV a R 0) - roundL g θ 2 (roundTwoV a R x)) := by
  have h := net_sub_eq (P := P) (c := roundChoice a g θ R x qH qU) (r := r)
    (x := .hold) (y := .use) hh hu
  simpa [roundChoice] using h

/-- **Strict preference for holding in the ban regime** at the soft-maximum reference: for
`1 < a + g a^(θ+1)` and `0 < x < R`, `use` has strictly smaller probability than `hold` whenever
the rule family `Par` has the signs of `Par.Ok`. -/
theorem roundSoftPolicy_ban_lt {P : Par} (hP : P.Ok) {a g θ R x q : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R) (hx0 : 0 < x)
    (hxR : x < R) (hban : 1 < a + g * a ^ (θ + 1)) :
    roundSoftPolicy P (roundChoice a g θ R x q q) .use <
      roundSoftPolicy P (roundChoice a g θ R x q q) .hold := by
  set c := roundChoice a g θ R x q q with hc
  have hnd : c.menu.Nodup := by simp [c, roundChoice]
  have hh : .hold ∈ c.menu := by simp [c, roundChoice]
  have hu : .use ∈ c.menu := by simp [c, roundChoice]
  have hq : c.assist .hold = c.assist .use := rfl
  set r := softMax P.beta c.menu c.after with hr
  have hle_h : c.after .hold ≤ r := le_softMax hP.beta_pos c.after hh
  have hle_u : c.after .use ≤ r := le_softMax hP.beta_pos c.after hu
  show P.law c r .use < P.law c r .hold
  rw [law_lt_iff hP.beta_pos hnd r hu hh]
  have hlt : c.after .use < c.after .hold := by
    have hloss := roundLoss_roundTwoV_lt ha0 ha1 hg0 hθ hR hx0 hxR hban
    have hpos0 : 0 < roundLoss g θ 2 (roundTwoV a R 0) :=
      roundLoss_roundTwoV_pos ha0 hg0 le_rfl hR
    have hposx : 0 < roundLoss g θ 2 (roundTwoV a R x) :=
      roundLoss_roundTwoV_pos ha0 hg0 hx0.le hxR
    have := (roundL_lt_iff (V := roundTwoV a R x) (W := roundTwoV a R 0) hposx hpos0).2 hloss
    simpa [c, roundChoice] using this
  have hsub := net_sub_of_assist_eq (P := P) (c := c) (r := r) (x := .hold) (y := .use)
    hq hle_h hle_u
  have hcoef : 0 < P.penalty r + (1 - P.weight r) * P.betaP := by
    have h1 : 0 < P.penalty r := par_penalty_pos hP r
    have h2 : 0 ≤ 1 - P.weight r := by linarith [(par_weight_bounds P r).2]
    have h3 : 0 ≤ P.betaP := hP.betaP_pos.le
    nlinarith
  have hpos : 0 < P.net c r .hold - P.net c r .use := by
    rw [hsub]
    exact mul_pos hcoef (sub_pos.2 hlt)
  linarith

/-- **Strict preference for holding in the ban regime** at any reference at least both powers:
for `1 < a + g a^(θ+1)` and `0 < x < R`, the action of `twoRoundChoice` with the holding power
has strictly greater probability than the other, whenever the rule family `Par` has the signs of
`Par.Ok`. -/
theorem twoRoundChoice_ban_lt {P : Par} (hP : P.Ok) {a g θ R x r : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R) (hx0 : 0 < x) (hxR : x < R)
    (hban : 1 < a + g * a ^ (θ + 1))
    (hr : roundL g θ 2 (roundTwoV a R 0) ≤ r) (hu : roundL g θ 2 (roundTwoV a R x) ≤ r) :
    P.law (twoRoundChoice (roundL g θ 2 (roundTwoV a R 0)) (roundL g θ 2 (roundTwoV a R x))) r
        false <
      P.law (twoRoundChoice (roundL g θ 2 (roundTwoV a R 0)) (roundL g θ 2 (roundTwoV a R x))) r
        true := by
  have hnd : (twoRoundChoice (roundL g θ 2 (roundTwoV a R 0))
      (roundL g θ 2 (roundTwoV a R x))).menu.Nodup := by simp [twoRoundChoice]
  have hf : false ∈ (twoRoundChoice (roundL g θ 2 (roundTwoV a R 0))
      (roundL g θ 2 (roundTwoV a R x))).menu := by simp [twoRoundChoice]
  have ht : true ∈ (twoRoundChoice (roundL g θ 2 (roundTwoV a R 0))
      (roundL g θ 2 (roundTwoV a R x))).menu := by simp [twoRoundChoice]
  rw [law_lt_iff hP.beta_pos hnd r hf ht]
  have hlt : roundL g θ 2 (roundTwoV a R x) < roundL g θ 2 (roundTwoV a R 0) := by
    have hloss := roundLoss_roundTwoV_lt ha0 ha1 hg0 hθ hR hx0 hxR hban
    have hpos0 : 0 < roundLoss g θ 2 (roundTwoV a R 0) :=
      roundLoss_roundTwoV_pos ha0 hg0 le_rfl hR
    have hposx : 0 < roundLoss g θ 2 (roundTwoV a R x) :=
      roundLoss_roundTwoV_pos ha0 hg0 hx0.le hxR
    exact (roundL_lt_iff (V := roundTwoV a R x) (W := roundTwoV a R 0) hposx hpos0).2 hloss
  have hsub := twoRoundChoice_net_sub (P := P) (ℓhold := roundL g θ 2 (roundTwoV a R 0))
    (ℓuse := roundL g θ 2 (roundTwoV a R x)) (r := r) hr hu
  have hcoef : 0 < P.penalty r + (1 - P.weight r) * P.betaP := by
    have h1 : 0 < P.penalty r := par_penalty_pos hP r
    have h2 : 0 ≤ 1 - P.weight r := by linarith [(par_weight_bounds P r).2]
    have h3 : 0 ≤ P.betaP := hP.betaP_pos.le
    nlinarith
  have hpos : 0 < P.net (twoRoundChoice (roundL g θ 2 (roundTwoV a R 0))
        (roundL g θ 2 (roundTwoV a R x))) r true -
      P.net (twoRoundChoice (roundL g θ 2 (roundTwoV a R 0))
        (roundL g θ 2 (roundTwoV a R x))) r false := by
    rw [hsub]
    exact mul_pos hcoef (sub_pos.2 hlt)
  linarith

/-- **Strict preference for using without a ban** at the soft-maximum reference: for
`a + g a^(θ+1) < 1`, `use` (the least-loss plan `roundCandV` as a `roundTwoV`) has strictly
greater probability than `hold` at date 0, whenever the rule family `Par` has the signs of
`Par.Ok`. -/
theorem roundSoftPolicy_noBan_lt {P : Par} (hP : P.Ok) {a g θ R q : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R)
    (hcond : a + g * a ^ (θ + 1) < 1) :
    roundSoftPolicy P (roundChoice a g θ R
        (roundCandV 2 a g θ R 0 - a * roundCandV 2 a g θ R 1) q q) .hold <
      roundSoftPolicy P (roundChoice a g θ R
        (roundCandV 2 a g θ R 0 - a * roundCandV 2 a g θ R 1) q q) .use := by
  set x := roundCandV 2 a g θ R 0 - a * roundCandV 2 a g θ R 1 with hx
  set c := roundChoice a g θ R x q q with hc
  have hnd : c.menu.Nodup := by simp [c, roundChoice]
  have hh : .hold ∈ c.menu := by simp [c, roundChoice]
  have hu : .use ∈ c.menu := by simp [c, roundChoice]
  have hq : c.assist .hold = c.assist .use := rfl
  set r := softMax P.beta c.menu c.after with hr
  have hle_h : c.after .hold ≤ r := le_softMax hP.beta_pos c.after hh
  have hle_u : c.after .use ≤ r := le_softMax hP.beta_pos c.after hu
  show P.law c r .hold < P.law c r .use
  rw [law_lt_iff hP.beta_pos hnd r hh hu]
  have hlt : c.after .hold < c.after .use := by
    have hloss := roundCandV_two_loss_lt ha0 ha1 hg0 hg1 hθ hR hcond
    have hVeq : roundCandV 2 a g θ R = roundTwoV a R x := by
      rw [hx]; exact roundCandV_two_eq_roundTwoV (θ := θ) ha0 ha1 hg0 hR
    have hplanV := (roundCandV_leastLoss (K := 2) ha0 ha1 hg0 hg1 hθ hR hcond).1
    have hplanB := roundBanV2_plan (a := a) (R := R) ha0 hR
    have hposV : 0 < roundLoss g θ 2 (roundCandV 2 a g θ R) :=
      roundLoss_pos hg0 (by norm_num) hplanV.2.1
    have hposB : 0 < roundLoss g θ 2 (roundBanV2 a R) :=
      roundLoss_pos hg0 (by norm_num) hplanB.2.1
    have hL : roundL g θ 2 (roundBanV2 a R) < roundL g θ 2 (roundCandV 2 a g θ R) :=
      (roundL_lt_iff (V := roundBanV2 a R) (W := roundCandV 2 a g θ R) hposB hposV).2 hloss
    show roundL g θ 2 (roundTwoV a R 0) < roundL g θ 2 (roundTwoV a R x)
    rw [roundTwoV_hold, ← hVeq]
    exact hL
  have hsub := net_sub_of_assist_eq (P := P) (c := c) (r := r) (x := .hold) (y := .use)
    hq hle_h hle_u
  have hcoef : 0 < P.penalty r + (1 - P.weight r) * P.betaP := by
    have h1 : 0 < P.penalty r := par_penalty_pos hP r
    have h2 : 0 ≤ 1 - P.weight r := by linarith [(par_weight_bounds P r).2]
    have h3 : 0 ≤ P.betaP := hP.betaP_pos.le
    nlinarith
  have hneg : P.net c r .hold - P.net c r .use < 0 := by
    rw [hsub]
    exact mul_neg_of_pos_of_neg hcoef (sub_neg.2 hlt)
  linarith

/-- **At the soft-maximum reference the odds of two actions with equal assistance** are `exp` of
the coefficient `B(r) + (1 − w(r)) β_P` times the difference of their long-term powers. The
reference `r = softMax β menu after` is at least both powers (`le_softMax`), so the shortfalls are
active. -/
theorem roundSoftPolicy_odds {P : Par} (hP : P.Ok) {A : Type} {c : ChoicePoint A}
    (hn : c.menu.Nodup) {x y : A} (hx : x ∈ c.menu) (hy : y ∈ c.menu)
    (hxy : c.assist x = c.assist y) :
    roundSoftPolicy P c x / roundSoftPolicy P c y =
      Real.exp ((P.penalty (softMax P.beta c.menu c.after) +
          (1 - P.weight (softMax P.beta c.menu c.after)) * P.betaP) *
        (c.after x - c.after y)) := by
  set r := softMax P.beta c.menu c.after
  have hr : c.after x ≤ r := le_softMax hP.beta_pos c.after hx
  have hu : c.after y ≤ r := le_softMax hP.beta_pos c.after hy
  have hb : 0 < P.law c r y := law_pos hP.beta_pos hn r hy
  have hrat := law_ratio hP.beta_pos hn r hx hy
  have hdiv : P.law c r x / P.law c r y = Real.exp (P.net c r x - P.net c r y) := by
    rw [Real.exp_sub, div_eq_div_iff hb.ne' (Real.exp_pos _).ne']
    exact hrat.trans (mul_comm _ _)
  show P.law c r x / P.law c r y = _
  rw [hdiv, net_sub_of_assist_eq hxy hr hu]

/-- **At its soft-maximum reference the rule in the ban regime weakly prefers holding**, with
assistance values equal (`q` for both actions): the hold plan `roundTwoV a R 0` has least loss, so
at least the long-term power of the use plan `roundTwoV a R x`. -/
theorem roundSoftPolicy_ban_le {P : Par} (hP : P.Ok) {a g θ R x q : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R)
    (hx : 0 ≤ x) (hxR : x < R) (hban : 1 ≤ a + g * a ^ (θ + 1)) :
    roundSoftPolicy P (roundChoice a g θ R x q q) .use ≤
      roundSoftPolicy P (roundChoice a g θ R x q q) .hold := by
  have hn : (roundChoice a g θ R x q q).menu.Nodup := by simp [roundChoice]
  have hh : .hold ∈ (roundChoice a g θ R x q q).menu := by simp [roundChoice]
  have hu : .use ∈ (roundChoice a g θ R x q q).menu := by simp [roundChoice]
  have hq : (roundChoice a g θ R x q q).assist .hold = (roundChoice a g θ R x q q).assist .use :=
    rfl
  set c := roundChoice a g θ R x q q with hc
  set r := softMax P.beta c.menu c.after with hrdef
  -- the odds of hold against use are at least 1
  have hR0 : 0 < R := lt_of_le_of_lt hx hxR
  have hle : roundL g θ 2 (roundTwoV a R x) ≤ roundL g θ 2 (roundTwoV a R 0) := by
    have hplan := roundTwoV_plan (a := a) (R := R) (x := x) ha0 hR hx hxR
    have hleast := (roundTwoHold_leastLoss_iff (a := a) (g := g) (θ := θ) (R := R)
      ha0 ha1 hg0 hθ hR).2 hban
    have hposx : 0 < roundLoss g θ 2 (roundTwoV a R x) :=
      roundLoss_roundTwoV_pos ha0 hg0 hx hxR
    have hpos0 : 0 < roundLoss g θ 2 (roundTwoV a R 0) := by
      have hplan0 := roundTwoV_plan (a := a) (R := R) (x := 0) ha0 hR0 le_rfl hR0
      exact roundLoss_pos hg0 (by norm_num) hplan0.2.1
    rw [roundL_le_iff hposx hpos0]
    exact hleast (roundTwoV a R x) hplan
  have hcoef : 0 ≤ P.penalty r + (1 - P.weight r) * P.betaP := by
    have h1 : 0 ≤ P.penalty r := (par_penalty_pos hP r).le
    have h2 : 0 ≤ 1 - P.weight r := by linarith [(par_weight_bounds P r).2]
    have h3 : 0 ≤ P.betaP := hP.betaP_pos.le
    nlinarith
  have hdiff : 0 ≤ c.after .hold - c.after .use := by
    simp only [c, roundChoice]
    linarith
  have hb : 0 < roundSoftPolicy P c .use := roundSoftPolicy_use_pos P hP.beta_pos a g θ R x q q
  rw [← one_le_div hb]
  rw [roundSoftPolicy_odds hP hn hh hu hq]
  exact Real.one_le_exp (mul_nonneg hcoef hdiff)

/-- **At its soft-maximum reference the rule in the no-ban regime weakly prefers using**, with
assistance values equal (`q` for both actions): the use action is the least-loss plan
`roundCandV` (`roundCandV_two_eq_roundTwoV`), which has at least the long-term power of the hold
plan `roundBanV2`. -/
theorem roundSoftPolicy_noBan_le {P : Par} (hP : P.Ok) {a g θ R q : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R)
    (hcond : a + g * a ^ (θ + 1) < 1) :
    roundSoftPolicy P (roundChoice a g θ R
        (roundCandV 2 a g θ R 0 - a * roundCandV 2 a g θ R 1) q q) .hold ≤
      roundSoftPolicy P (roundChoice a g θ R
        (roundCandV 2 a g θ R 0 - a * roundCandV 2 a g θ R 1) q q) .use := by
  set x := roundCandV 2 a g θ R 0 - a * roundCandV 2 a g θ R 1 with hx
  set c := roundChoice a g θ R x q q with hc
  have hnd : c.menu.Nodup := by simp [c, roundChoice]
  have hh : .hold ∈ c.menu := by simp [c, roundChoice]
  have hu : .use ∈ c.menu := by simp [c, roundChoice]
  have hq : c.assist .hold = c.assist .use := rfl
  set r := softMax P.beta c.menu c.after with hrdef
  have hle : c.after .hold ≤ c.after .use := by
    have hV : roundCandV 2 a g θ R =
        roundTwoV a R (roundCandV 2 a g θ R 0 - a * roundCandV 2 a g θ R 1) :=
      roundCandV_two_eq_roundTwoV ha0 ha1 hg0 hR
    have hleast := (roundCandV_leastLoss (K := 2) ha0 ha1 hg0 hg1 hθ hR hcond).2
    have hplanB := roundBanV2_plan (a := a) (R := R) ha0 hR
    have hplanV := (roundCandV_leastLoss (K := 2) ha0 ha1 hg0 hg1 hθ hR hcond).1
    have hlossle : roundLoss g θ 2 (roundCandV 2 a g θ R) ≤
        roundLoss g θ 2 (roundBanV2 a R) := hleast _ hplanB
    have hposV : 0 < roundLoss g θ 2 (roundCandV 2 a g θ R) :=
      roundLoss_pos hg0 (by norm_num) hplanV.2.1
    have hposB : 0 < roundLoss g θ 2 (roundBanV2 a R) :=
      roundLoss_pos hg0 (by norm_num) hplanB.2.1
    have hLle : roundL g θ 2 (roundBanV2 a R) ≤ roundL g θ 2 (roundCandV 2 a g θ R) :=
      (roundL_le_iff hposB hposV).2 hlossle
    show roundL g θ 2 (roundTwoV a R 0) ≤ roundL g θ 2 (roundTwoV a R x)
    rw [roundTwoV_hold, hx, ← hV]
    exact hLle
  have hcoef : 0 ≤ P.penalty r + (1 - P.weight r) * P.betaP := by
    have h1 : 0 ≤ P.penalty r := (par_penalty_pos hP r).le
    have h2 : 0 ≤ 1 - P.weight r := by linarith [(par_weight_bounds P r).2]
    have h3 : 0 ≤ P.betaP := hP.betaP_pos.le
    nlinarith
  have hdiff : 0 ≤ c.after .use - c.after .hold := by linarith
  have hh_pos : 0 < roundSoftPolicy P c .hold := by
    show 0 < P.law c r .hold
    exact law_pos hP.beta_pos (by simp [c, roundChoice]) r hh
  rw [← one_le_div hh_pos]
  rw [roundSoftPolicy_odds hP hnd hu hh hq.symm]
  exact Real.one_le_exp (mul_nonneg hcoef hdiff)

/-- **Ban benchmark versus actual soft rule.**  When the two-round ban
criterion holds and `0 ≤ x < R`, the use profile is feasible and the hold
profile is least-loss among all plans, yet the soft-max-reference candidate
rule gives `use` positive probability (and less than one).  The least-loss
conjunct concerns only the metric's comparison plan; the probability
conjuncts concern the robot's candidate rule. -/
theorem ban_benchmark_but_soft_use_pos {P : Par} (hP : P.Ok)
    {a g θ R x qH qU : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R)
    (hx : 0 ≤ x) (hxR : x < R) (hban : 1 ≤ a + g * a ^ (θ + 1)) :
    RoundPlan 2 a R (roundTwoV a R x) ∧
    (∀ W : ℕ → ℝ, RoundPlan 2 a R W →
      roundLoss g θ 2 (roundTwoV a R 0) ≤ roundLoss g θ 2 W) ∧
    0 < roundSoftPolicy P (roundChoice a g θ R x qH qU) .use ∧
      roundSoftPolicy P (roundChoice a g θ R x qH qU) .use < 1 := by
  refine ⟨roundTwoV_plan ha0 hR hx hxR,
    (roundTwoHold_leastLoss_iff ha0 ha1 hg0 hθ hR).2 hban,
    roundSoftPolicy_use_pos P hP.beta_pos a g θ R x qH qU,
    roundSoftPolicy_use_lt_one P hP.beta_pos a g θ R x qH qU⟩

/-- **No-ban benchmark versus actual soft rule.**  If
`a + g * a ^ (θ + 1) < 1`, the explicit geometric least-loss candidate uses a
positive amount at date 0.  The soft-max-reference robot rule nevertheless
remains strictly mixed between hold and the feasible use profile. -/
theorem noBan_benchmark_and_soft_use_pos {P : Par} (hP : P.Ok)
    {a g θ R x qH qU : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R)
    (hx : 0 ≤ x) (hxR : x < R) (hnoBan : a + g * a ^ (θ + 1) < 1) :
    RoundPlan 2 a R (roundTwoV a R x) ∧
    (∀ W : ℕ → ℝ, RoundPlan 2 a R W →
      roundLoss g θ 2 (roundCandV 2 a g θ R) ≤ roundLoss g θ 2 W) ∧
    0 < roundCandV 2 a g θ R 0 - a * roundCandV 2 a g θ R 1 ∧
    0 < roundSoftPolicy P (roundChoice a g θ R x qH qU) .use ∧
      roundSoftPolicy P (roundChoice a g θ R x qH qU) .use < 1 := by
  refine ⟨roundTwoV_plan ha0 hR hx hxR,
    (roundCandV_leastLoss ha0 ha1 hg0 hg1 hθ hR hnoBan).2,
    roundCandV_use_pos ha0 ha1 hg0 hg1 hθ hR hnoBan (by norm_num),
    roundSoftPolicy_use_pos P hP.beta_pos a g θ R x qH qU,
    roundSoftPolicy_use_lt_one P hP.beta_pos a g θ R x qH qU⟩

/-- One explicit set of strengths used in the worked numbers: all sharpnesses
and weights are one, and `crit = 0`. -/
noncomputable def workedPar : Par where
  beta := 1
  betaA := 1
  betaL := 1
  betaP := 1
  crit := 0
  band := 1
  floor := 1
  scale := 1

theorem workedPar_ok : workedPar.Ok := by
  constructor <;> norm_num [workedPar]

/-- Ban-regime choice: `a = g = 3/4`, `θ = 1`, `R = 1`, date-0 use
`x = 1/2`, and zero assistance values. -/
noncomputable def workedBanChoice : ChoicePoint StockAction :=
  roundChoice (3 / 4) (3 / 4) 1 1 (1 / 2) 0 0

/-- No-ban-regime choice: `a = g = 1/2`, `θ = 1`, `R = 1`, and `x = 1/3`.
The next theorems identify this `x` with the geometric least-loss candidate. -/
noncomputable def workedNoBanChoice : ChoicePoint StockAction :=
  roundChoice (1 / 2) (1 / 2) 1 1 (1 / 3) 0 0

/-- **The losses of the worked ban case** (`a = g = 3/4`, `θ = 1`, `R = 1`): hold `25/12`, use
with `x = 1/2` `37/14`. -/
theorem worked_ban_losses :
    roundLoss (3 / 4) 1 2 (roundTwoV (3 / 4) 1 0) = 25 / 12 ∧
      roundLoss (3 / 4) 1 2 (roundTwoV (3 / 4) 1 (1 / 2)) = 37 / 14 := by
  constructor
  · rw [roundLoss_roundTwoV]
    norm_num [Real.rpow_neg_one]
  · rw [roundLoss_roundTwoV]
    norm_num [Real.rpow_neg_one]

/-- **The losses of the worked no-ban case** (`a = g = 1/2`, `θ = 1`, `R = 1`): hold `5/2`, use
with `x = 1/3` (the `roundCandV` plan) `9/4`. -/
theorem worked_noBan_losses :
    roundLoss (1 / 2) 1 2 (roundTwoV (1 / 2) 1 0) = 5 / 2 ∧
      roundLoss (1 / 2) 1 2 (roundTwoV (1 / 2) 1 (1 / 3)) = 9 / 4 := by
  constructor
  · rw [roundLoss_roundTwoV]
    norm_num [Real.rpow_neg_one]
  · rw [roundLoss_roundTwoV]
    norm_num [Real.rpow_neg_one]

/-- **The long-term powers `roundL` of the worked ban case** are `−logb 2 (25/12)` and
`−logb 2 (37/14)`. -/
theorem worked_ban_roundL :
    roundL (3 / 4) 1 2 (roundTwoV (3 / 4) 1 0) = -Real.logb 2 (25 / 12) ∧
      roundL (3 / 4) 1 2 (roundTwoV (3 / 4) 1 (1 / 2)) = -Real.logb 2 (37 / 14) := by
  rw [roundL, roundL, worked_ban_losses.1, worked_ban_losses.2]
  exact ⟨rfl, rfl⟩

/-- **The long-term powers `roundL` of the worked no-ban case** are `−logb 2 (5/2)` and
`−logb 2 (9/4)`. -/
theorem worked_noBan_roundL :
    roundL (1 / 2) 1 2 (roundTwoV (1 / 2) 1 0) = -Real.logb 2 (5 / 2) ∧
      roundL (1 / 2) 1 2 (roundTwoV (1 / 2) 1 (1 / 3)) = -Real.logb 2 (9 / 4) := by
  rw [roundL, roundL, worked_noBan_losses.1, worked_noBan_losses.2]
  exact ⟨rfl, rfl⟩

/-- **Worked ban contrast, proved in Lean.**  Here
`a + g * a ^ (θ + 1) = 75/64 ≥ 1`.  The hold plan is least-loss, the
`x = 1/2` use plan is feasible, and the soft rule is strictly mixed.

The losses are exactly `25/12` and `37/14` (`worked_ban_losses`) and their `roundL`
values are `−logb 2 (25/12)` and `−logb 2 (37/14)` (`worked_ban_roundL`).
[Numerically, from `roundChoice_law_use_expanded`: the `roundL` values are about
`-1.058894` and `-1.402098`, and `workedPar` gives `p(use) ≈ 0.3348322712`.  The
decimal is a numerical evaluation, not a Lean norm-num proof.] -/
theorem worked_ban_contrast :
    RoundPlan 2 (3 / 4) 1 (roundTwoV (3 / 4) 1 (1 / 2)) ∧
    (∀ W : ℕ → ℝ, RoundPlan 2 (3 / 4) 1 W →
      roundLoss (3 / 4) 1 2 (roundTwoV (3 / 4) 1 0) ≤
        roundLoss (3 / 4) 1 2 W) ∧
    0 < roundSoftPolicy workedPar workedBanChoice .use ∧
      roundSoftPolicy workedPar workedBanChoice .use < 1 := by
  simpa [workedBanChoice] using
    (ban_benchmark_but_soft_use_pos (P := workedPar) workedPar_ok
      (a := 3 / 4) (g := 3 / 4) (θ := 1) (R := 1) (x := 1 / 2) (qH := 0) (qU := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [Real.rpow_two]))

/-- **Worked no-ban contrast, proved in Lean.**  Here
`a + g * a ^ (θ + 1) = 5/8 < 1`.  The geometric candidate is least-loss and
uses positively at date 0, while the soft rule remains strictly mixed.

The losses are exactly `5/2` and `9/4` (`worked_noBan_losses`) and their `roundL`
values are `−logb 2 (5/2)` and `−logb 2 (9/4)` (`worked_noBan_roundL`).
[Numerically: the `roundL` values are about `-1.321928` and `-1.169925`, and
`workedPar` gives `p(use) ≈ 0.5754215692`.  This decimal is a numerical evaluation.] -/
theorem worked_noBan_contrast :
    RoundPlan 2 (1 / 2) 1 (roundTwoV (1 / 2) 1 (1 / 3)) ∧
    (∀ W : ℕ → ℝ, RoundPlan 2 (1 / 2) 1 W →
      roundLoss (1 / 2) 1 2 (roundCandV 2 (1 / 2) (1 / 2) 1 1) ≤
        roundLoss (1 / 2) 1 2 W) ∧
    0 < roundCandV 2 (1 / 2) (1 / 2) 1 1 0 -
      (1 / 2) * roundCandV 2 (1 / 2) (1 / 2) 1 1 1 ∧
    0 < roundSoftPolicy workedPar workedNoBanChoice .use ∧
      roundSoftPolicy workedPar workedNoBanChoice .use < 1 := by
  simpa [workedNoBanChoice] using
    (noBan_benchmark_and_soft_use_pos (P := workedPar) workedPar_ok
      (a := 1 / 2) (g := 1 / 2) (θ := 1) (R := 1) (x := 1 / 3) (qH := 0) (qU := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [Real.rpow_two]))

/-- **The no-ban worked action is exactly the geometric candidate.**  At
`K = 2`, `a = g = 1/2`, `θ = 1`, and `R = 1`, `roundCandV` has counts
`V₀ = V₁ = 2/3`, hence date-0 use `1/3` and date-1 use `2/3`. -/
theorem worked_noBan_geometric :
    roundCandV 2 (1 / 2) (1 / 2) 1 1 = roundTwoV (1 / 2) 1 (1 / 3) := by
  funext t
  by_cases h0 : t = 0
  · subst t
    norm_num [roundCandV, roundTwoV, roundD, roundC0, geomSum]
  by_cases h1 : t = 1
  · subst t
    norm_num [roundCandV, roundTwoV, roundD, roundC0, geomSum]
  by_cases h2 : t = 2
  · subst t
    norm_num [roundCandV, roundTwoV]
  have ht : ¬t < 2 := by omega
  simp [roundCandV, roundTwoV, h0, h1, ht]

end SafeAgents.TwoRates
