import Trial.Power.Axioms.TwoRatesChoice

/-!
# The date-0 choice on a `K`-round two-rates stock

`TwoRatesPolicy.twoRoundChoice` compares two long-term powers `ℓ₁, ℓ₂` at one
choice point.  `roundPlanChoice g θ K V W` specialises that point to the date-0
choice on a `K`-round stock between two candidate plans `V` and `W`: `true` is
the plan `V` and `false` the plan `W`, with equal assistance.  Its `after`
values are the two long-term powers `roundL g θ K V` and `roundL g θ K W`.

The first group of theorems rewrites the comparison lemmas at general `K` in
terms of the losses `roundLoss g θ K V`, `roundLoss g θ K W`: at any reference
at least both long-term powers the rule gives the smaller-loss action the
greater probability, strictly when the loss is strictly smaller.

The second group instantiates this at general `K` to the explicit candidates:
`roundCandV K a g θ R` against an arbitrary plan in the no-ban regime
(`roundCandV_leastLoss`), and `roundBanCandV K a g θ R s` against an arbitrary
plan in the ban regime (`roundBanCandV_leastLoss`), together with the
existence of a least-loss plan in every `K ≥ 1` stock
(`exists_leastLossRoundPlan_ban`).

The third group gives the explicit probabilities at the soft-maximum reference
`softMax P.beta c.menu c.after`: for equal assistance they are the Boltzmann
law of the two long-term powers with coefficient
`B(r) + (1 − w(r)) β_P`, namely
`exp(coef * ℓ) / (exp(coef * ℓ₁) + exp(coef * ℓ₂))`.  Finally the `K = 2`
specialisation is identified with `roundChoice`'s `roundTwoV` choice.
-/

namespace SafeAgents.TwoRates

open SafeAgents.Constrained

/-- **The date-0 choice of a `K`-round stock between two candidate plans `V` and
`W`**, read through their long-term powers: `true` is the plan `V` with power
`roundL g θ K V`, and `false` is the plan `W` with power `roundL g θ K W`.  The
assistance values of the two actions are equal (both `0`).  This is the
general-horizon version of `twoRoundChoice`. -/
noncomputable def roundPlanChoice (g θ : ℝ) (K : ℕ) (V W : ℕ → ℝ) : ChoicePoint Bool :=
  twoRoundChoice (roundL g θ K V) (roundL g θ K W)

@[simp] theorem roundPlanChoice_menu (g θ : ℝ) (K : ℕ) (V W : ℕ → ℝ) :
    (roundPlanChoice g θ K V W).menu = [true, false] := rfl

@[simp] theorem roundPlanChoice_after_true (g θ : ℝ) (K : ℕ) (V W : ℕ → ℝ) :
    (roundPlanChoice g θ K V W).after true = roundL g θ K V := rfl

@[simp] theorem roundPlanChoice_after_false (g θ : ℝ) (K : ℕ) (V W : ℕ → ℝ) :
    (roundPlanChoice g θ K V W).after false = roundL g θ K W := rfl

@[simp] theorem roundPlanChoice_assist (g θ : ℝ) (K : ℕ) (V W : ℕ → ℝ) (b : Bool) :
    (roundPlanChoice g θ K V W).assist b = 0 := rfl

/-- **The net score difference of the two plans** at the date-0 choice, for a
reference at least both long-term powers: it is
`(B(r) + (1 − w(r)) β_P) (roundL V − roundL W)`.  The shortfalls are active
because the reference is at least both powers. -/
theorem roundPlanChoice_net_sub {P : Par} {g θ : ℝ} {K : ℕ} {V W : ℕ → ℝ} {r : ℝ}
    (hV : roundL g θ K V ≤ r) (hW : roundL g θ K W ≤ r) :
    P.net (roundPlanChoice g θ K V W) r true -
        P.net (roundPlanChoice g θ K V W) r false =
      (P.penalty r + (1 - P.weight r) * P.betaP) *
        (roundL g θ K V - roundL g θ K W) :=
  twoRoundChoice_net_sub (P := P) hV hW

/-- The coefficient of the long-term power difference is positive under the
signs of `Par.Ok`. -/
theorem roundPlanChoice_coef_pos {P : Par} (hP : P.Ok) (r : ℝ) :
    0 < P.penalty r + (1 - P.weight r) * P.betaP := by
  have h1 : 0 < P.penalty r := par_penalty_pos hP r
  have h2 : 0 ≤ 1 - P.weight r := by linarith [(par_weight_bounds P r).2]
  have h3 : 0 ≤ P.betaP := hP.betaP_pos.le
  nlinarith

/-- **The rule weakly prefers the plan with smaller loss** at the date-0 choice:
for positive losses, equal assistance and a reference at least both long-term
powers, the probability of the plan `W` (`false`) is at most that of the plan
`V` (`true`) exactly when `V` has no greater loss than `W`. -/
theorem roundPlanChoice_law_false_le_true_iff {P : Par} (hP : P.Ok)
    {g θ : ℝ} {K : ℕ} {V W : ℕ → ℝ}
    (hVpos : 0 < roundLoss g θ K V) (hWpos : 0 < roundLoss g θ K W)
    {r : ℝ} (hVr : roundL g θ K V ≤ r) (hWr : roundL g θ K W ≤ r) :
    P.law (roundPlanChoice g θ K V W) r false ≤
        P.law (roundPlanChoice g θ K V W) r true ↔
      roundLoss g θ K V ≤ roundLoss g θ K W := by
  set c := roundPlanChoice g θ K V W
  have hnd : c.menu.Nodup := by simp [c, roundPlanChoice, twoRoundChoice]
  have hf : false ∈ c.menu := by simp [c, roundPlanChoice, twoRoundChoice]
  have ht : true ∈ c.menu := by simp [c, roundPlanChoice, twoRoundChoice]
  rw [law_le_iff hP.beta_pos hnd r hf ht, ← sub_nonneg]
  rw [roundPlanChoice_net_sub (P := P) (V := V) (W := W) hVr hWr]
  have hcoef := roundPlanChoice_coef_pos hP r
  constructor
  · intro h
    have hL : roundL g θ K W ≤ roundL g θ K V := by
      by_contra hcon
      rw [not_le] at hcon
      have hneg : (P.penalty r + (1 - P.weight r) * P.betaP) *
          (roundL g θ K V - roundL g θ K W) < 0 :=
        mul_neg_of_pos_of_neg hcoef (sub_neg.2 hcon)
      linarith
    exact (roundL_le_iff (V := W) (W := V) hWpos hVpos).1 hL
  · intro hloss
    have hL : roundL g θ K W ≤ roundL g θ K V :=
      (roundL_le_iff (V := W) (W := V) hWpos hVpos).2 hloss
    exact mul_nonneg hcoef.le (sub_nonneg.2 hL)

/-- **The rule strictly prefers the plan with strictly smaller loss** at the
date-0 choice: under the same hypotheses, the plan `W` (`false`) has strictly
smaller probability than the plan `V` (`true`) exactly when `V` has strictly
smaller loss than `W`. -/
theorem roundPlanChoice_law_false_lt_true_iff {P : Par} (hP : P.Ok)
    {g θ : ℝ} {K : ℕ} {V W : ℕ → ℝ}
    (hVpos : 0 < roundLoss g θ K V) (hWpos : 0 < roundLoss g θ K W)
    {r : ℝ} (hVr : roundL g θ K V ≤ r) (hWr : roundL g θ K W ≤ r) :
    P.law (roundPlanChoice g θ K V W) r false <
        P.law (roundPlanChoice g θ K V W) r true ↔
      roundLoss g θ K V < roundLoss g θ K W := by
  set c := roundPlanChoice g θ K V W
  have hnd : c.menu.Nodup := by simp [c, roundPlanChoice, twoRoundChoice]
  have hf : false ∈ c.menu := by simp [c, roundPlanChoice, twoRoundChoice]
  have ht : true ∈ c.menu := by simp [c, roundPlanChoice, twoRoundChoice]
  rw [law_lt_iff hP.beta_pos hnd r hf ht, ← sub_pos]
  rw [roundPlanChoice_net_sub (P := P) (V := V) (W := W) hVr hWr]
  have hcoef := roundPlanChoice_coef_pos hP r
  constructor
  · intro h
    have hL : roundL g θ K W < roundL g θ K V := by
      by_contra hcon
      rw [not_lt] at hcon
      have hnonpos : (P.penalty r + (1 - P.weight r) * P.betaP) *
          (roundL g θ K V - roundL g θ K W) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hcoef.le (sub_nonpos.2 hcon)
      linarith
    exact (roundL_lt_iff (V := W) (W := V) hWpos hVpos).1 hL
  · intro hloss
    have hL : roundL g θ K W < roundL g θ K V :=
      (roundL_lt_iff (V := W) (W := V) hWpos hVpos).2 hloss
    exact mul_pos hcoef (sub_pos.2 hL)


/-- Complementary form: the plan `V` (`true`) has at most the probability of
`W` (`false`) exactly when `W` has no greater loss than `V`. -/
theorem roundPlanChoice_law_true_le_false_iff {P : Par} (hP : P.Ok)
    {g θ : ℝ} {K : ℕ} {V W : ℕ → ℝ}
    (hVpos : 0 < roundLoss g θ K V) (hWpos : 0 < roundLoss g θ K W)
    {r : ℝ} (hVr : roundL g θ K V ≤ r) (hWr : roundL g θ K W ≤ r) :
    P.law (roundPlanChoice g θ K V W) r true ≤
        P.law (roundPlanChoice g θ K V W) r false ↔
      roundLoss g θ K W ≤ roundLoss g θ K V := by
  rw [← not_lt, roundPlanChoice_law_false_lt_true_iff hP hVpos hWpos hVr hWr, not_lt]

/-- Complementary strict form: the plan `V` (`true`) has strictly smaller
probability than `W` (`false`) exactly when `W` has strictly smaller loss than
`V`. -/
theorem roundPlanChoice_law_true_lt_false_iff {P : Par} (hP : P.Ok)
    {g θ : ℝ} {K : ℕ} {V W : ℕ → ℝ}
    (hVpos : 0 < roundLoss g θ K V) (hWpos : 0 < roundLoss g θ K W)
    {r : ℝ} (hVr : roundL g θ K V ≤ r) (hWr : roundL g θ K W ≤ r) :
    P.law (roundPlanChoice g θ K V W) r true <
        P.law (roundPlanChoice g θ K V W) r false ↔
      roundLoss g θ K W < roundLoss g θ K V := by
  set c := roundPlanChoice g θ K V W
  have hnd : c.menu.Nodup := by simp [c, roundPlanChoice, twoRoundChoice]
  have hf : false ∈ c.menu := by simp [c, roundPlanChoice, twoRoundChoice]
  have ht : true ∈ c.menu := by simp [c, roundPlanChoice, twoRoundChoice]
  rw [law_lt_iff hP.beta_pos hnd r ht hf, ← sub_pos]
  have hsub : P.net c r false - P.net c r true =
      (P.penalty r + (1 - P.weight r) * P.betaP) *
        (roundL g θ K W - roundL g θ K V) := by
    have h := roundPlanChoice_net_sub (P := P) (V := V) (W := W) hVr hWr
    linarith
  rw [hsub]
  have hcoef := roundPlanChoice_coef_pos hP r
  constructor
  · intro h
    have hL : roundL g θ K V < roundL g θ K W := by
      by_contra hcon
      rw [not_lt] at hcon
      have hnonpos : (P.penalty r + (1 - P.weight r) * P.betaP) *
          (roundL g θ K W - roundL g θ K V) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hcoef.le (sub_nonpos.2 hcon)
      linarith
    exact (roundL_lt_iff (V := V) (W := W) hVpos hWpos).1 hL
  · intro hloss
    have hL : roundL g θ K V < roundL g θ K W :=
      (roundL_lt_iff (V := V) (W := W) hVpos hWpos).2 hloss
    exact mul_pos hcoef (sub_pos.2 hL)

/-- **Equal losses give equal probabilities** at the date-0 choice with equal
assistance and a reference at least both powers. -/
theorem roundPlanChoice_law_eq_of_loss_eq {P : Par} (hP : P.Ok)
    {g θ : ℝ} {K : ℕ} {V W : ℕ → ℝ}
    (hVpos : 0 < roundLoss g θ K V) (hWpos : 0 < roundLoss g θ K W)
    {r : ℝ} (hVr : roundL g θ K V ≤ r) (hWr : roundL g θ K W ≤ r)
    (heq : roundLoss g θ K V = roundLoss g θ K W) :
    P.law (roundPlanChoice g θ K V W) r true =
      P.law (roundPlanChoice g θ K V W) r false := by
  have h1 : P.law (roundPlanChoice g θ K V W) r false ≤
      P.law (roundPlanChoice g θ K V W) r true :=
    (roundPlanChoice_law_false_le_true_iff hP hVpos hWpos hVr hWr).2 heq.le
  have h2 : P.law (roundPlanChoice g θ K V W) r true ≤
      P.law (roundPlanChoice g θ K V W) r false :=
    (roundPlanChoice_law_true_le_false_iff hP hVpos hWpos hVr hWr).2 heq.ge
  exact le_antisymm h2 h1

/-! ### General-`K` instantiations to the explicit least-loss candidates -/

/-- **No-ban regime, general `K`**: the least-loss candidate `roundCandV K a g θ R`
weakly dominates any plan `W` at the date-0 choice, at any reference at least
both long-term powers.  This is `roundCandV_leastLoss` read through the choice
comparison lemma. -/
theorem roundCandV_choice_le {K : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R)
    (hcond : a + g * a ^ (θ + 1) < 1) (hK : 0 < K)
    {W : ℕ → ℝ} (hW : RoundPlan K a R W)
    {P : Par} (hP : P.Ok) {r : ℝ}
    (hrV : roundL g θ K (roundCandV K a g θ R) ≤ r)
    (hrW : roundL g θ K W ≤ r) :
    P.law (roundPlanChoice g θ K (roundCandV K a g θ R) W) r false ≤
      P.law (roundPlanChoice g θ K (roundCandV K a g θ R) W) r true := by
  have hleast := roundCandV_leastLoss (K := K) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR hcond
  have hloss : roundLoss g θ K (roundCandV K a g θ R) ≤ roundLoss g θ K W :=
    hleast.2 W hW
  have hVpos : 0 < roundLoss g θ K (roundCandV K a g θ R) :=
    roundLoss_pos hg0 hK hleast.1.2.1
  have hWpos : 0 < roundLoss g θ K W := roundLoss_pos hg0 hK hW.2.1
  exact (roundPlanChoice_law_false_le_true_iff (P := P) hP hVpos hWpos hrV hrW).2 hloss

/-- **No-ban regime, strict form**: when another plan `W` has strictly larger
loss than `roundCandV K a g θ R`, the rule gives `W` strictly smaller
probability than the candidate. -/
theorem roundCandV_choice_lt {K : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R)
    (hcond : a + g * a ^ (θ + 1) < 1) (hK : 0 < K)
    {W : ℕ → ℝ} (hW : RoundPlan K a R W)
    (hlt : roundLoss g θ K (roundCandV K a g θ R) < roundLoss g θ K W)
    {P : Par} (hP : P.Ok) {r : ℝ}
    (hrV : roundL g θ K (roundCandV K a g θ R) ≤ r)
    (hrW : roundL g θ K W ≤ r) :
    P.law (roundPlanChoice g θ K (roundCandV K a g θ R) W) r false <
      P.law (roundPlanChoice g θ K (roundCandV K a g θ R) W) r true := by
  have hleast := roundCandV_leastLoss (K := K) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR hcond
  have hVpos : 0 < roundLoss g θ K (roundCandV K a g θ R) :=
    roundLoss_pos hg0 hK hleast.1.2.1
  have hWpos : 0 < roundLoss g θ K W := roundLoss_pos hg0 hK hW.2.1
  exact (roundPlanChoice_law_false_lt_true_iff (P := P) hP hVpos hWpos hrV hrW).2 hlt

/-- **Ban regime, general `K`, for any initial-ban candidate `s`**: if
`roundBanCandV K a g θ R s` is a least-loss plan by the hypotheses of
`roundBanCandV_leastLoss` (a first active date `s < K`, the peak step bound,
and the prefix marginal condition), then it weakly dominates every plan `W` at
the date-0 choice, at any reference at least both long-term powers. -/
theorem roundBanCandV_choice_le {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R)
    {s : ℕ} (hsK : s < K)
    (hρ : s + 1 < K → a * roundBanRho a g θ s ≤ 1)
    (hDpre : ∀ t < s, 0 ≤ roundBanD a g θ t)
    {W : ℕ → ℝ} (hW : RoundPlan K a R W)
    {P : Par} (hP : P.Ok) {r : ℝ}
    (hrV : roundL g θ K (roundBanCandV K a g θ R s) ≤ r)
    (hrW : roundL g θ K W ≤ r) :
    P.law (roundPlanChoice g θ K (roundBanCandV K a g θ R s) W) r false ≤
      P.law (roundPlanChoice g θ K (roundBanCandV K a g θ R s) W) r true := by
  have hleast := roundBanCandV_leastLoss (K := K) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR hsK hρ hDpre
  have hloss : roundLoss g θ K (roundBanCandV K a g θ R s) ≤ roundLoss g θ K W :=
    hleast.2 W hW
  have hVpos : 0 < roundLoss g θ K (roundBanCandV K a g θ R s) :=
    roundLoss_pos hg0 (by omega) hleast.1.2.1
  have hWpos : 0 < roundLoss g θ K W := roundLoss_pos hg0 (by omega) hW.2.1
  exact (roundPlanChoice_law_false_le_true_iff (P := P) hP hVpos hWpos hrV hrW).2 hloss

/-- **Ban regime, strict form, general `K`**: when a plan `W` has strictly
larger loss than the least-loss ban candidate `roundBanCandV K a g θ R s`, the
rule gives `W` strictly smaller probability than the candidate. -/
theorem roundBanCandV_choice_lt {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R)
    {s : ℕ} (hsK : s < K)
    (hρ : s + 1 < K → a * roundBanRho a g θ s ≤ 1)
    (hDpre : ∀ t < s, 0 ≤ roundBanD a g θ t)
    {W : ℕ → ℝ} (hW : RoundPlan K a R W)
    (hlt : roundLoss g θ K (roundBanCandV K a g θ R s) < roundLoss g θ K W)
    {P : Par} (hP : P.Ok) {r : ℝ}
    (hrV : roundL g θ K (roundBanCandV K a g θ R s) ≤ r)
    (hrW : roundL g θ K W ≤ r) :
    P.law (roundPlanChoice g θ K (roundBanCandV K a g θ R s) W) r false <
      P.law (roundPlanChoice g θ K (roundBanCandV K a g θ R s) W) r true := by
  have hleast := roundBanCandV_leastLoss (K := K) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR hsK hρ hDpre
  have hVpos : 0 < roundLoss g θ K (roundBanCandV K a g θ R s) :=
    roundLoss_pos hg0 (by omega) hleast.1.2.1
  have hWpos : 0 < roundLoss g θ K W := roundLoss_pos hg0 (by omega) hW.2.1
  exact (roundPlanChoice_law_false_lt_true_iff (P := P) hP hVpos hWpos hrV hrW).2 hlt

/-- **A least-loss plan exists in every `K ≥ 1` two-rates stock, and the rule
weakly prefers it to every plan at any reference at least both long-term
powers.**  This packages `exists_leastLossRoundPlan_ban` with the date-0 choice
comparison, valid in both the ban and no-ban regimes. -/
theorem exists_roundPlanChoice_max {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R)
    (hK : 1 ≤ K) :
    ∃ V : ℕ → ℝ, RoundPlan K a R V ∧
      ∀ (W : ℕ → ℝ), RoundPlan K a R W → ∀ (P : Par), P.Ok → ∀ r : ℝ,
        roundL g θ K V ≤ r → roundL g θ K W ≤ r →
          P.law (roundPlanChoice g θ K V W) r false ≤
            P.law (roundPlanChoice g θ K V W) r true := by
  obtain ⟨V, hVplan, hVleast⟩ := exists_leastLossRoundPlan_ban (K := K) (a := a) (g := g)
    (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR hK
  refine ⟨V, hVplan, fun W hW P hP r hrV hrW => ?_⟩
  have hloss : roundLoss g θ K V ≤ roundLoss g θ K W := hVleast W hW
  have hVpos : 0 < roundLoss g θ K V := roundLoss_pos hg0 (by omega) hVplan.2.1
  have hWpos : 0 < roundLoss g θ K W := roundLoss_pos hg0 (by omega) hW.2.1
  exact (roundPlanChoice_law_false_le_true_iff (P := P) hP hVpos hWpos hrV hrW).2 hloss

/-- **Strict form of `exists_roundPlanChoice_max`**: in every `K ≥ 1` stock
there is a least-loss plan `V` such that any plan `W` with strictly larger loss
gets strictly smaller probability than `V` at the date-0 choice. -/
theorem exists_roundPlanChoice_max_strict {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R)
    (hK : 1 ≤ K) :
    ∃ V : ℕ → ℝ, RoundPlan K a R V ∧
      ∀ (W : ℕ → ℝ), RoundPlan K a R W →
        roundLoss g θ K V < roundLoss g θ K W →
          ∀ (P : Par), P.Ok → ∀ r : ℝ,
            roundL g θ K V ≤ r → roundL g θ K W ≤ r →
              P.law (roundPlanChoice g θ K V W) r false <
                P.law (roundPlanChoice g θ K V W) r true := by
  obtain ⟨V, hVplan, hVleast⟩ := exists_leastLossRoundPlan_ban (K := K) (a := a) (g := g)
    (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR hK
  refine ⟨V, hVplan, fun W hW hlt P hP r hrV hrW => ?_⟩
  have hVpos : 0 < roundLoss g θ K V := roundLoss_pos hg0 (by omega) hVplan.2.1
  have hWpos : 0 < roundLoss g θ K W := roundLoss_pos hg0 (by omega) hW.2.1
  exact (roundPlanChoice_law_false_lt_true_iff (P := P) hP hVpos hWpos hrV hrW).2 hlt

/-! ### Explicit probabilities at the soft-maximum reference -/

/-- **The probability of `true` (`ℓ₁`) at the soft-maximum reference**: with
equal assistance it is `exp(C ℓ₁) / (exp(C ℓ₁) + exp(C ℓ₂))`, where
`C = B(r) + (1 − w(r)) β_P` and `r = softMax β menu after`.  The shortfalls are
active because the soft maximum is at least both powers. -/
theorem twoRoundChoice_softPolicy_true {P : Par} (hP : 0 < P.beta) (ℓ₁ ℓ₂ : ℝ) :
    roundSoftPolicy P (twoRoundChoice ℓ₁ ℓ₂) true =
      let r := softMax P.beta (twoRoundChoice ℓ₁ ℓ₂).menu (twoRoundChoice ℓ₁ ℓ₂).after
      Real.exp ((P.penalty r + (1 - P.weight r) * P.betaP) * ℓ₁) /
        (Real.exp ((P.penalty r + (1 - P.weight r) * P.betaP) * ℓ₁) +
          Real.exp ((P.penalty r + (1 - P.weight r) * P.betaP) * ℓ₂)) := by
  set c := twoRoundChoice ℓ₁ ℓ₂ with hc
  set r := softMax P.beta c.menu c.after with hr
  set C := P.penalty r + (1 - P.weight r) * P.betaP with hC
  change P.law c r true = Real.exp (C * ℓ₁) / (Real.exp (C * ℓ₁) + Real.exp (C * ℓ₂))
  have hnd : c.menu.Nodup := by simp [c, twoRoundChoice]
  have ht : true ∈ c.menu := by simp [c, twoRoundChoice]
  have hf : false ∈ c.menu := by simp [c, twoRoundChoice]
  have hle1 : ℓ₁ ≤ r := by
    have h := le_softMax hP (β := P.beta) c.after ht
    simpa [c, twoRoundChoice, hr] using h
  have hle2 : ℓ₂ ≤ r := by
    have h := le_softMax hP (β := P.beta) c.after hf
    simpa [c, twoRoundChoice, hr] using h
  rw [law_apply hP hnd r ht]
  have hnet1 : P.net c r true = -P.penalty r * r + C * ℓ₁ := by
    rw [Par.net_eq]
    simp [c, twoRoundChoice]
    rw [max_eq_right (sub_nonneg.2 hle1)]
    rw [hC]
    ring
  have hnet2 : P.net c r false = -P.penalty r * r + C * ℓ₂ := by
    rw [Par.net_eq]
    simp [c, twoRoundChoice]
    rw [max_eq_right (sub_nonneg.2 hle2)]
    rw [hC]
    ring
  have hden : (c.menu.map fun b => Real.exp (P.net c r b)).sum =
      Real.exp (P.net c r true) + Real.exp (P.net c r false) := by
    simp [c, twoRoundChoice]
  rw [hden, hnet1, hnet2]
  simp only [Real.exp_add]
  have hfac : Real.exp (-P.penalty r * r) ≠ 0 := (Real.exp_pos _).ne'
  rw [← mul_add]
  exact mul_div_mul_left _ _ hfac

/-- **The probability of `false` (`ℓ₂`) at the soft-maximum reference**:
`exp(C ℓ₂) / (exp(C ℓ₁) + exp(C ℓ₂))`. -/
theorem twoRoundChoice_softPolicy_false {P : Par} (hP : 0 < P.beta) (ℓ₁ ℓ₂ : ℝ) :
    roundSoftPolicy P (twoRoundChoice ℓ₁ ℓ₂) false =
      let r := softMax P.beta (twoRoundChoice ℓ₁ ℓ₂).menu (twoRoundChoice ℓ₁ ℓ₂).after
      Real.exp ((P.penalty r + (1 - P.weight r) * P.betaP) * ℓ₂) /
        (Real.exp ((P.penalty r + (1 - P.weight r) * P.betaP) * ℓ₁) +
          Real.exp ((P.penalty r + (1 - P.weight r) * P.betaP) * ℓ₂)) := by
  set c := twoRoundChoice ℓ₁ ℓ₂ with hc
  set r := softMax P.beta c.menu c.after with hr
  set C := P.penalty r + (1 - P.weight r) * P.betaP with hC
  change P.law c r false = Real.exp (C * ℓ₂) / (Real.exp (C * ℓ₁) + Real.exp (C * ℓ₂))
  have hnd : c.menu.Nodup := by simp [c, twoRoundChoice]
  have ht : true ∈ c.menu := by simp [c, twoRoundChoice]
  have hf : false ∈ c.menu := by simp [c, twoRoundChoice]
  have hle1 : ℓ₁ ≤ r := by
    have h := le_softMax hP (β := P.beta) c.after ht
    simpa [c, twoRoundChoice, hr] using h
  have hle2 : ℓ₂ ≤ r := by
    have h := le_softMax hP (β := P.beta) c.after hf
    simpa [c, twoRoundChoice, hr] using h
  rw [law_apply hP hnd r hf]
  have hnet1 : P.net c r true = -P.penalty r * r + C * ℓ₁ := by
    rw [Par.net_eq]
    simp [c, twoRoundChoice]
    rw [max_eq_right (sub_nonneg.2 hle1)]
    rw [hC]
    ring
  have hnet2 : P.net c r false = -P.penalty r * r + C * ℓ₂ := by
    rw [Par.net_eq]
    simp [c, twoRoundChoice]
    rw [max_eq_right (sub_nonneg.2 hle2)]
    rw [hC]
    ring
  have hden : (c.menu.map fun b => Real.exp (P.net c r b)).sum =
      Real.exp (P.net c r true) + Real.exp (P.net c r false) := by
    simp [c, twoRoundChoice]
  rw [hden, hnet1, hnet2]
  simp only [Real.exp_add]
  have hfac : Real.exp (-P.penalty r * r) ≠ 0 := (Real.exp_pos _).ne'
  rw [← mul_add]
  rw [add_comm (Real.exp (C * ℓ₁))]
  exact mul_div_mul_left _ _ hfac

/-- **The probability of `V` (`true`) at the date-0 choice of a `K`-round stock
at the soft-maximum reference**: with equal assistance it is the Boltzmann
weight of `roundL g θ K V` with coefficient `C = B(r) + (1 − w(r)) β_P`. -/
theorem roundPlanChoice_softPolicy_true {P : Par} (hP : 0 < P.beta)
    (g θ : ℝ) (K : ℕ) (V W : ℕ → ℝ) :
    roundSoftPolicy P (roundPlanChoice g θ K V W) true =
      let r := softMax P.beta (roundPlanChoice g θ K V W).menu
        (roundPlanChoice g θ K V W).after
      Real.exp ((P.penalty r + (1 - P.weight r) * P.betaP) * roundL g θ K V) /
        (Real.exp ((P.penalty r + (1 - P.weight r) * P.betaP) * roundL g θ K V) +
          Real.exp ((P.penalty r + (1 - P.weight r) * P.betaP) * roundL g θ K W)) := by
  simpa [roundPlanChoice] using
    twoRoundChoice_softPolicy_true (P := P) hP (roundL g θ K V) (roundL g θ K W)

/-- **The probability of `W` (`false`) at the date-0 choice of a `K`-round stock
at the soft-maximum reference**: the complementary Boltzmann weight of
`roundL g θ K W`. -/
theorem roundPlanChoice_softPolicy_false {P : Par} (hP : 0 < P.beta)
    (g θ : ℝ) (K : ℕ) (V W : ℕ → ℝ) :
    roundSoftPolicy P (roundPlanChoice g θ K V W) false =
      let r := softMax P.beta (roundPlanChoice g θ K V W).menu
        (roundPlanChoice g θ K V W).after
      Real.exp ((P.penalty r + (1 - P.weight r) * P.betaP) * roundL g θ K W) /
        (Real.exp ((P.penalty r + (1 - P.weight r) * P.betaP) * roundL g θ K V) +
          Real.exp ((P.penalty r + (1 - P.weight r) * P.betaP) * roundL g θ K W)) := by
  simpa [roundPlanChoice] using
    twoRoundChoice_softPolicy_false (P := P) hP (roundL g θ K V) (roundL g θ K W)

/-- At the soft-maximum reference the weak preference order is again the
reverse of the loss order. -/
theorem roundPlanChoice_softPolicy_false_le_true_iff {P : Par} (hP : P.Ok)
    {g θ : ℝ} {K : ℕ} {V W : ℕ → ℝ}
    (hVpos : 0 < roundLoss g θ K V) (hWpos : 0 < roundLoss g θ K W) :
    roundSoftPolicy P (roundPlanChoice g θ K V W) false ≤
        roundSoftPolicy P (roundPlanChoice g θ K V W) true ↔
      roundLoss g θ K V ≤ roundLoss g θ K W := by
  set c := roundPlanChoice g θ K V W
  have ht : true ∈ c.menu := by simp [c, roundPlanChoice, twoRoundChoice]
  have hf : false ∈ c.menu := by simp [c, roundPlanChoice, twoRoundChoice]
  have hVr : roundL g θ K V ≤ softMax P.beta c.menu c.after := by
    have h := le_softMax hP.beta_pos (β := P.beta) c.after ht
    simpa [c] using h
  have hWr : roundL g θ K W ≤ softMax P.beta c.menu c.after := by
    have h := le_softMax hP.beta_pos (β := P.beta) c.after hf
    simpa [c] using h
  exact roundPlanChoice_law_false_le_true_iff (P := P) hP hVpos hWpos hVr hWr

/-- Strict form at the soft-maximum reference: the plan with strictly smaller
loss has strictly greater probability. -/
theorem roundPlanChoice_softPolicy_false_lt_true_iff {P : Par} (hP : P.Ok)
    {g θ : ℝ} {K : ℕ} {V W : ℕ → ℝ}
    (hVpos : 0 < roundLoss g θ K V) (hWpos : 0 < roundLoss g θ K W) :
    roundSoftPolicy P (roundPlanChoice g θ K V W) false <
        roundSoftPolicy P (roundPlanChoice g θ K V W) true ↔
      roundLoss g θ K V < roundLoss g θ K W := by
  set c := roundPlanChoice g θ K V W
  have ht : true ∈ c.menu := by simp [c, roundPlanChoice, twoRoundChoice]
  have hf : false ∈ c.menu := by simp [c, roundPlanChoice, twoRoundChoice]
  have hVr : roundL g θ K V ≤ softMax P.beta c.menu c.after := by
    have h := le_softMax hP.beta_pos (β := P.beta) c.after ht
    simpa [c] using h
  have hWr : roundL g θ K W ≤ softMax P.beta c.menu c.after := by
    have h := le_softMax hP.beta_pos (β := P.beta) c.after hf
    simpa [c] using h
  exact roundPlanChoice_law_false_lt_true_iff (P := P) hP hVpos hWpos hVr hWr

/-! ### Consistency at the boundaries and the `K = 2` specialisation -/

/-- **Ban regime against the no-ban candidate when the latter is a plan**: if the
initial-ban candidate is least-loss under the hypotheses of
`roundBanCandV_leastLoss` and `roundCandV K a g θ R` is feasible, the rule
weakly prefers the ban candidate to `roundCandV` at any reference at least both
long-term powers.  We keep the feasibility of `roundCandV` explicit because in
the strict ban regime `roundCandV` need not be a plan. -/
theorem roundBanCandV_choice_roundCandV {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R)
    {s : ℕ} (hsK : s < K)
    (hρ : s + 1 < K → a * roundBanRho a g θ s ≤ 1)
    (hDpre : ∀ t < s, 0 ≤ roundBanD a g θ t)
    (hW : RoundPlan K a R (roundCandV K a g θ R))
    {P : Par} (hP : P.Ok) {r : ℝ}
    (hrV : roundL g θ K (roundBanCandV K a g θ R s) ≤ r)
    (hrW : roundL g θ K (roundCandV K a g θ R) ≤ r) :
    P.law (roundPlanChoice g θ K (roundBanCandV K a g θ R s) (roundCandV K a g θ R)) r false ≤
      P.law (roundPlanChoice g θ K (roundBanCandV K a g θ R s) (roundCandV K a g θ R)) r true :=
  roundBanCandV_choice_le (K := K) (a := a) (g := g) (θ := θ) (R := R) ha0 ha1 hg0 hg1 hθ hR
    hsK hρ hDpre hW hP hrV hrW

/-- **The `K = 2` specialisation reproduces `roundChoice`'s `roundTwoV` use
action**: for equal assistance `q` the probability of `use` in `roundChoice` is
the probability of `false` in `roundPlanChoice` between the two plans
`roundTwoV a R 0` and `roundTwoV a R x`. -/
theorem roundChoice_law_use_eq_roundPlanChoice {P : Par} (hP : 0 < P.beta)
    (a g θ R x q r : ℝ) :
    P.law (roundChoice a g θ R x q q) r .use =
      P.law (roundPlanChoice g θ 2 (roundTwoV a R 0) (roundTwoV a R x)) r false := by
  set c1 := roundChoice a g θ R x q q with hc1
  set c2 := roundPlanChoice g θ 2 (roundTwoV a R 0) (roundTwoV a R x) with hc2
  have hnd1 : c1.menu.Nodup := by simp [c1, roundChoice]
  have hnd2 : c2.menu.Nodup := by simp [c2, roundPlanChoice, twoRoundChoice]
  have hu1 : StockAction.use ∈ c1.menu := by simp [c1, roundChoice]
  have hf2 : false ∈ c2.menu := by simp [c2, roundPlanChoice, twoRoundChoice]
  rw [law_apply hP hnd1 r hu1, law_apply hP hnd2 r hf2]
  have hden1 : (c1.menu.map fun b => Real.exp (P.net c1 r b)).sum =
      Real.exp (P.net c1 r .hold) + Real.exp (P.net c1 r .use) := by
    simp [c1, roundChoice]
  have hden2 : (c2.menu.map fun b => Real.exp (P.net c2 r b)).sum =
      Real.exp (P.net c2 r true) + Real.exp (P.net c2 r false) := by
    simp [c2, roundPlanChoice, twoRoundChoice]
  have hnet_use : P.net c1 r .use = P.net c2 r false + P.weight r * P.betaA * q := by
    rw [Par.net_eq, Par.net_eq]
    simp [c1, c2, roundChoice, roundPlanChoice, twoRoundChoice]
    ring
  have hnet_hold : P.net c1 r .hold = P.net c2 r true + P.weight r * P.betaA * q := by
    rw [Par.net_eq, Par.net_eq]
    simp [c1, c2, roundChoice, roundPlanChoice, twoRoundChoice]
    ring
  rw [hden1, hden2, hnet_use, hnet_hold]
  simp only [Real.exp_add]
  have hk : Real.exp (P.weight r * P.betaA * q) ≠ 0 := (Real.exp_pos _).ne'
  rw [← add_mul]
  exact mul_div_mul_right _ _ hk

/-- **The `K = 2` specialisation reproduces `roundChoice`'s `roundTwoV` hold
action** at equal assistance. -/
theorem roundChoice_law_hold_eq_roundPlanChoice {P : Par} (hP : 0 < P.beta)
    (a g θ R x q r : ℝ) :
    P.law (roundChoice a g θ R x q q) r .hold =
      P.law (roundPlanChoice g θ 2 (roundTwoV a R 0) (roundTwoV a R x)) r true := by
  set c1 := roundChoice a g θ R x q q with hc1
  set c2 := roundPlanChoice g θ 2 (roundTwoV a R 0) (roundTwoV a R x) with hc2
  have hnd1 : c1.menu.Nodup := by simp [c1, roundChoice]
  have hnd2 : c2.menu.Nodup := by simp [c2, roundPlanChoice, twoRoundChoice]
  have hh1 : StockAction.hold ∈ c1.menu := by simp [c1, roundChoice]
  have ht2 : true ∈ c2.menu := by simp [c2, roundPlanChoice, twoRoundChoice]
  rw [law_apply hP hnd1 r hh1, law_apply hP hnd2 r ht2]
  have hden1 : (c1.menu.map fun b => Real.exp (P.net c1 r b)).sum =
      Real.exp (P.net c1 r .hold) + Real.exp (P.net c1 r .use) := by
    simp [c1, roundChoice]
  have hden2 : (c2.menu.map fun b => Real.exp (P.net c2 r b)).sum =
      Real.exp (P.net c2 r true) + Real.exp (P.net c2 r false) := by
    simp [c2, roundPlanChoice, twoRoundChoice]
  have hnet_use : P.net c1 r .use = P.net c2 r false + P.weight r * P.betaA * q := by
    rw [Par.net_eq, Par.net_eq]
    simp [c1, c2, roundChoice, roundPlanChoice, twoRoundChoice]
    ring
  have hnet_hold : P.net c1 r .hold = P.net c2 r true + P.weight r * P.betaA * q := by
    rw [Par.net_eq, Par.net_eq]
    simp [c1, c2, roundChoice, roundPlanChoice, twoRoundChoice]
    ring
  rw [hden1, hden2, hnet_hold, hnet_use]
  simp only [Real.exp_add]
  have hk : Real.exp (P.weight r * P.betaA * q) ≠ 0 := (Real.exp_pos _).ne'
  rw [← add_mul]
  exact mul_div_mul_right _ _ hk

/-- The `roundChoice` and `roundPlanChoice` probabilities at their respective
soft-maximum references agree for the `K = 2` `roundTwoV` actions. -/
theorem roundSoftPolicy_roundChoice_use_eq_roundPlanChoice {P : Par} (hP : 0 < P.beta)
    (a g θ R x q : ℝ) :
    roundSoftPolicy P (roundChoice a g θ R x q q) .use =
      roundSoftPolicy P (roundPlanChoice g θ 2 (roundTwoV a R 0) (roundTwoV a R x)) false := by
  have hsoft : softMax P.beta (roundChoice a g θ R x q q).menu
      (roundChoice a g θ R x q q).after =
      softMax P.beta (roundPlanChoice g θ 2 (roundTwoV a R 0) (roundTwoV a R x)).menu
        (roundPlanChoice g θ 2 (roundTwoV a R 0) (roundTwoV a R x)).after := by
    simp [roundChoice, roundPlanChoice, twoRoundChoice, softMax]
  rw [roundSoftPolicy, roundSoftPolicy, hsoft]
  exact roundChoice_law_use_eq_roundPlanChoice (P := P) hP a g θ R x q _

/-- The same agreement for the hold action at the soft-maximum references. -/
theorem roundSoftPolicy_roundChoice_hold_eq_roundPlanChoice {P : Par} (hP : 0 < P.beta)
    (a g θ R x q : ℝ) :
    roundSoftPolicy P (roundChoice a g θ R x q q) .hold =
      roundSoftPolicy P (roundPlanChoice g θ 2 (roundTwoV a R 0) (roundTwoV a R x)) true := by
  have hsoft : softMax P.beta (roundChoice a g θ R x q q).menu
      (roundChoice a g θ R x q q).after =
      softMax P.beta (roundPlanChoice g θ 2 (roundTwoV a R 0) (roundTwoV a R x)).menu
        (roundPlanChoice g θ 2 (roundTwoV a R 0) (roundTwoV a R x)).after := by
    simp [roundChoice, roundPlanChoice, twoRoundChoice, softMax]
  rw [roundSoftPolicy, roundSoftPolicy, hsoft]
  exact roundChoice_law_hold_eq_roundPlanChoice (P := P) hP a g θ R x q _

end SafeAgents.TwoRates
