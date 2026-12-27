import Trial.GoalFree.OnlyPossibleCosts
import Trial.GoalFree.OnlyPossibleDiffer

/-!
# Metrics for which only counts what is possible: all values between the two bounds are taken

`onlyPossible_range` gives the least and the greatest metric of this kind, for each order `β < 0` of
the mean after a seen lot and each rate `s ≥ 0` of the delays. Here a family joins them:
`betweenPossible r β s` for `r ≥ 1`, from the weights of `CostWeights`.

* For `r = 1` it is the least metric (`betweenPossible_one`). The proof separates two convex sets:
  if no way to draw a plan has at most the given weights, then there are costs for which every plan
  costs more than the weighted sum.
* It grows with `r` and tends to the greatest metric (`betweenPossible_mono`,
  `betweenPossible_tendsto`), and it is continuous in `r` (`betweenPossible_continuousOn`).
* So in each situation the powers that metrics of this kind can give are exactly the numbers from
  the least to the greatest one (`onlyPossible_values`). On the example `threeWays` these are
  infinitely many (`onlyPossible_infinite`).

Whether there are metrics of this kind besides the family is open.

Definition: `betweenPossible`.
-/

namespace SafeAgents

open Pool Filter Topology

namespace GoalFree

variable {r q ρ s : ℝ} {S : Situation}

/-! ### The exponent 1 -/

/-- **with the exponent 1 the weights come from drawing a plan.**

* `h`: `GoalFree.CostWeights 1 S b`
* `S`: the situation (implicit)
* `b`: the weights (implicit), with `h`: admissible for the exponent 1

The result is the property. -/
theorem CostWeights.plan {b : S.Out → ℝ} (h : CostWeights 1 S b) : PlanWeights S b := by
  classical
  by_contra hn
  obtain ⟨v, hv⟩ : ∃ v : S.menu.Opt → S.Out → ℝ, ∀ i y,
      v i y = if S.menu.law i y = 0 then 0 else 1 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : (S.menu.Opt → ℝ) → S.Out → ℝ, ∀ p y, L p y = ∑ i, p i * v i y :=
    ⟨_, fun _ _ => rfl⟩
  have Lc : Continuous L := continuous_pi fun y => by
    have : (fun p => L p y) = fun p => ∑ i, p i * v i y := funext fun p => hL p y
    rw [this]
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  have c1 : IsCompact (L '' {p | IsLaw p}) := (isCompact_planLaws S.menu.Opt).image Lc
  have v1 : Convex ℝ (L '' {p | IsLaw p}) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ x x' hx hx' hxx
    refine ⟨fun i => x * p i + x' * p' i, ⟨fun i => add_nonneg (mul_nonneg hx (hp.1 i))
      (mul_nonneg hx' (hp'.1 i)), ?_⟩, funext fun y => ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2, hp'.2, mul_one,
        mul_one, hxx]
    · show _ = x * L p y + x' * L p' y
      rw [hL, hL, hL, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
  have v2 : Convex ℝ {c : S.Out → ℝ | ∀ y, c y ≤ b y} := by
    intro c hc c' hc' x x' hx hx' hxx y
    show x * c y + x' * c' y ≤ b y
    refine (add_le_add (mul_le_mul_of_nonneg_left (hc y) hx)
      (mul_le_mul_of_nonneg_left (hc' y) hx')).trans (le_of_eq ?_)
    rw [← add_mul, hxx, one_mul]
  have c2 : IsClosed {c : S.Out → ℝ | ∀ y, c y ≤ b y} := by
    have : {c : S.Out → ℝ | ∀ y, c y ≤ b y} = ⋂ y, {c : S.Out → ℝ | c y ≤ b y} := by
      ext c
      exact ⟨fun h => Set.mem_iInter.2 h, fun h => Set.mem_iInter.1 h⟩
    rw [this]
    exact isClosed_iInter fun y => isClosed_le (continuous_apply y) continuous_const
  have disj : Disjoint (L '' {p | IsLaw p}) {c : S.Out → ℝ | ∀ y, c y ≤ b y} := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hc
    refine hn ⟨p, hp, fun y => le_trans (le_of_eq ?_) (hc y)⟩
    rw [hL]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hv]
      split_ifs
      exacts [(mul_zero _).symm, (mul_one _).symm]
  obtain ⟨f, u, w, f1, huw, f2⟩ := geometric_hahn_banach_compact_closed v1 c1 v2 c2 disj
  obtain ⟨d, hd⟩ : ∃ d : S.Out → ℝ, ∀ y, d y = -f (fun j => if y = j then 1 else 0) :=
    ⟨_, fun _ => rfl⟩
  have fsum : ∀ c : S.Out → ℝ, f c = -∑ y, c y * d y := fun c => by
    have h := LinearMap.pi_apply_eq_sum_univ (f : (S.Out → ℝ) →ₗ[ℝ] ℝ) c
    refine h.trans ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => by
      rw [hd, mul_neg, neg_neg]
      rfl
  have hb : w < f b := f2 b fun y => le_rfl
  have d0 : ∀ y, 0 ≤ d y := fun y => by
    by_contra h0
    have h1 : d y < 0 := not_le.1 h0
    have t0 : 0 ≤ (f b - w + 1) / -d y := div_nonneg (by linarith) (by linarith)
    have l := f2 (fun z => b z - if z = y then (f b - w + 1) / -d y else 0) fun z => by
      show b z - _ ≤ b z
      split_ifs <;> linarith
    have e : f (fun z => b z - if z = y then (f b - w + 1) / -d y else 0) = w - 1 := by
      rw [fsum]
      have e1 : ∑ z, (b z - if z = y then (f b - w + 1) / -d y else 0) * d z
          = ∑ z, b z * d z - (f b - w + 1) / -d y * d y := by
        have e2 : ∑ z, (if z = y then (f b - w + 1) / -d y else 0) * d z
            = (f b - w + 1) / -d y * d y := by
          rw [Finset.sum_eq_single y (fun z _ hz => by rw [ite_eq_right hz, zero_mul])
            fun h => absurd (Finset.mem_univ y) h, ite_eq_left rfl]
        rw [← e2, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun z _ => sub_mul _ _ _
      have e3 : (f b - w + 1) / -d y * d y = -(f b - w + 1) := by
        rw [div_neg, neg_mul, div_mul_cancel₀ _ h1.ne]
      rw [e1, e3, fsum b]
      ring
    linarith
  obtain ⟨i, hi⟩ := h.2 d d0
  have law : IsLaw fun j => if j = i then (1 : ℝ) else 0 :=
    ⟨fun j => by
      show 0 ≤ if j = i then (1 : ℝ) else 0
      split_ifs <;> norm_num, by
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]⟩
  have l1 := f1 _ ⟨_, law, rfl⟩
  have e : f (L fun j => if j = i then 1 else 0) = -planCost 1 S d i := by
    rw [fsum, planCost]
    refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
    have : L (fun j => if j = i then 1 else 0) y = v i y := by
      rw [hL, Finset.sum_eq_single i (fun j _ hj => by rw [ite_eq_right hj, zero_mul])
        fun h => absurd (Finset.mem_univ i) h, ite_eq_left rfl, one_mul]
    rw [this, hv]
    split_ifs
    · exact zero_mul _
    · rw [one_mul, Real.rpow_one]
  rw [e] at l1
  rw [Real.rpow_one] at hi
  rw [fsum b] at hb
  linarith

/-! ### Weights for different exponents -/

/-- a greater exponent leaves at least the same weights admissible.

* `hr`, `hq`, `h`: `1 ≤ r`; `r ≤ q`; `GoalFree.CostWeights r S b`
* `r`: the exponent (implicit), with `hr`: at least 1
* `q`: the greater exponent (implicit), with `hq`: at least `r`
* `S`: the situation (implicit)
* `b`: the weights (implicit), with `h`: admissible for `r`

The result is the property for `q`. -/
theorem CostWeights.mono (hr : 1 ≤ r) (hq : r ≤ q) {b : S.Out → ℝ} (h : CostWeights r S b) :
    CostWeights q S b := by
  have r0 : 0 < r := one_pos.trans_le hr
  refine ⟨h.1, fun d hd => ?_⟩
  obtain ⟨i, hi⟩ := h.2 d hd
  have s0 : 0 ≤ ∑ y, b y * d y := Finset.sum_nonneg fun y _ => mul_nonneg (h.1 y) (hd y)
  have p1 : 1 ≤ q / r := (one_le_div r0).2 hq
  refine ⟨i, le_trans (le_of_eq ?_) ((sum_rpow_le_rpow Finset.univ (f := fun y =>
    if S.menu.law i y = 0 then (0 : ℝ) else d y ^ r) (fun y => ?_) p1).trans
      ((Real.rpow_le_rpow (planCost_nonneg hd i) hi (by linarith)).trans (le_of_eq ?_)))⟩
  · refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · rw [Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_mul (hd y), mul_div_cancel₀ _ r0.ne']
  · split_ifs
    exacts [le_rfl, Real.rpow_nonneg (hd y) _]
  · rw [← Real.rpow_mul s0, mul_div_cancel₀ _ r0.ne']

/-- weights for a greater exponent, raised by a factor that depends on the number of outcomes.

* `hr`, `hq`, `h`: `1 ≤ r`; `r ≤ q`; `GoalFree.CostWeights q S b`
* `r`: the exponent (implicit), with `hr`: at least 1
* `q`: the greater exponent (implicit), with `hq`: at least `r`
* `S`: the situation (implicit)
* `b`: the weights (implicit), with `h`: admissible for `q`

The result is the property for `r` and the raised weights. -/
theorem CostWeights.lower (hr : 1 ≤ r) (hq : r ≤ q) {b : S.Out → ℝ} (h : CostWeights q S b) :
    CostWeights r S fun y => (Fintype.card S.Out : ℝ) ^ (1 / r - 1 / q) * b y := by
  have r0 : 0 < r := one_pos.trans_le hr
  have q0 : 0 < q := r0.trans_le hq
  have n0 : (0 : ℝ) ≤ Fintype.card S.Out := Nat.cast_nonneg _
  refine ⟨fun y => mul_nonneg (Real.rpow_nonneg n0 _) (h.1 y), fun d hd => ?_⟩
  obtain ⟨i, hi⟩ := h.2 d hd
  have s0 : 0 ≤ ∑ y, b y * d y := Finset.sum_nonneg fun y _ => mul_nonneg (h.1 y) (hd y)
  have p1 : 1 ≤ q / r := (one_le_div r0).2 hq
  refine ⟨i, ?_⟩
  have l := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ (f := fun y =>
    if S.menu.law i y = 0 then (0 : ℝ) else d y ^ r) p1 fun y _ => by
      split_ifs
      exacts [le_rfl, Real.rpow_nonneg (hd y) _]
  have e : ∑ y, (if S.menu.law i y = 0 then (0 : ℝ) else d y ^ r) ^ (q / r)
      = planCost q S d i := by
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · rw [Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_mul (hd y), mul_div_cancel₀ _ r0.ne']
  rw [e, Finset.card_univ] at l
  have l1 := l.trans (mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg n0 _))
  have l2 := Real.rpow_le_rpow (Real.rpow_nonneg (planCost_nonneg hd i) _) l1
    (div_pos r0 q0).le
  have e1 : (planCost r S d i ^ (q / r)) ^ (r / q) = planCost r S d i := by
    rw [← Real.rpow_mul (planCost_nonneg hd i), div_mul_div_comm, mul_comm q r,
      div_self (mul_pos r0 q0).ne', Real.rpow_one]
  have e2 : ((Fintype.card S.Out : ℝ) ^ (q / r - 1) * (∑ y, b y * d y) ^ q) ^ (r / q)
      = ((Fintype.card S.Out : ℝ) ^ (1 / r - 1 / q) * ∑ y, b y * d y) ^ r := by
    rw [Real.mul_rpow (Real.rpow_nonneg n0 _) (Real.rpow_nonneg s0 _),
      Real.mul_rpow (Real.rpow_nonneg n0 _) s0, ← Real.rpow_mul n0, ← Real.rpow_mul n0,
      ← Real.rpow_mul s0]
    congr 2 <;> field_simp
  refine le_trans (le_trans e1.ge l2) (le_of_eq (e2.trans ?_))
  rw [Finset.mul_sum]
  exact congrArg (· ^ r) (Finset.sum_congr rfl fun y _ => (mul_assoc _ _ _).symm)

/-- weights of `BlockWeights`, raised by a factor that depends on the number of outcomes.

* `hr`, `h`: `1 ≤ r`; `GoalFree.BlockWeights S b`
* `r`: the exponent (implicit), with `hr`: at least 1
* `S`: the situation (implicit)
* `b`: the weights (implicit), with `h`: they add up to at least 1 on each set that no plan is sure
  to avoid

The result is the property for `r` and the raised weights. -/
theorem BlockWeights.lower (hr : 1 ≤ r) {b : S.Out → ℝ} (h : BlockWeights S b) :
    CostWeights r S fun y => (Fintype.card S.Out : ℝ) ^ (1 / r) * b y := by
  classical
  have r0 : 0 < r := one_pos.trans_le hr
  have n0 : (0 : ℝ) ≤ Fintype.card S.Out := Nat.cast_nonneg _
  refine ⟨fun y => mul_nonneg (Real.rpow_nonneg n0 _) (h.1 y), fun d hd => ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, t = ∑ y, b y * d y := ⟨_, rfl⟩
  have t0 : 0 ≤ t := ht ▸ Finset.sum_nonneg fun y _ => mul_nonneg (h.1 y) (hd y)
  have : ∃ i, ∀ y, S.menu.law i y ≠ 0 → d y ≤ t := by
    by_contra hn
    push Not at hn
    have hC : Blocks S (Finset.univ.filter fun y => t < d y) := fun i => by
      obtain ⟨y, h1, h2⟩ := hn i
      exact ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, h1⟩
    have h1 := h.2 _ hC
    have h2 : 0 < ∑ y ∈ Finset.univ.filter fun y => t < d y, b y * (d y - t) := by
      refine Finset.sum_pos' (fun y hy => mul_nonneg (h.1 y)
        (sub_nonneg.2 (Finset.mem_filter.1 hy).2.le)) ?_
      by_contra h3
      push Not at h3
      refine absurd h1 (not_le.2 (lt_of_le_of_lt (Finset.sum_nonpos fun y hy => ?_) one_pos))
      by_contra h4
      exact absurd (h3 y hy) (not_le.2 (mul_pos (not_le.1 h4)
        (sub_pos.2 (Finset.mem_filter.1 hy).2)))
    have h3 : ∑ y ∈ Finset.univ.filter fun y => t < d y, b y * (d y - t)
        = ∑ y ∈ Finset.univ.filter fun y => t < d y, b y * d y
          - (∑ y ∈ Finset.univ.filter fun y => t < d y, b y) * t := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => mul_sub _ _ _
    have h4 : ∑ y ∈ Finset.univ.filter fun y => t < d y, b y * d y ≤ t :=
      ht ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ =>
        mul_nonneg (h.1 y) (hd y)
    have h5 := le_mul_of_one_le_left t0 h1
    linarith
  obtain ⟨i, hi⟩ := this
  refine ⟨i, ?_⟩
  have e : ∑ y, (Fintype.card S.Out : ℝ) ^ (1 / r) * b y * d y
      = (Fintype.card S.Out : ℝ) ^ (1 / r) * t := by
    rw [ht, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _
  rw [e, Real.mul_rpow (Real.rpow_nonneg n0 _) t0, ← Real.rpow_mul n0,
    one_div_mul_cancel r0.ne', Real.rpow_one]
  calc planCost r S d i ≤ ∑ _y : S.Out, t ^ r := Finset.sum_le_sum fun y _ => by
        split_ifs with h1
        · exact Real.rpow_nonneg t0 _
        · exact Real.rpow_le_rpow (hd y) (hi y h1) r0.le
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### The powers -/

/-- **two rules for the weights that differ by a factor give powers that differ by at most a
constant.**

* `hA`, `hA'`, `h0`, `hS`, `hc`: `GoalFree.WeightRule A`; `GoalFree.WeightRule A'`; `0 < ρ`; `S.Ok`;
  `0 < c`
* `h`: `∀ (b : S.Out → ℝ), A S b → A' S (fun y => c * b y)`
* `A`, `A'`: the two rules (implicit), with `hA`, `hA'`: they fit the ways in which situations are
  put together
* `ρ`: minus the order of the mean after a seen lot (implicit), with `h0`: positive
* `s`: the rate of the delays
* `S`: the situation (implicit), with `hS`: its laws
* `c`: the factor (implicit), with `hc`: positive, `h`: raised by it, admissible weights of the
  first rule are admissible for the second

The result is the inequality. -/
theorem WeightRule.power_ge {A A' : ∀ S : Situation, (S.Out → ℝ) → Prop} (hA : WeightRule A)
    (hA' : WeightRule A') (h0 : 0 < ρ) (s : ℝ) (hS : S.Ok) {c : ℝ} (hc : 0 < c)
    (h : ∀ b, A S b → A' S fun y => c * b y) :
    weightPower A ρ s S - (1 + ρ) / ρ * Real.logb 2 c ≤ weightPower A' ρ s S := by
  have c0 : 0 < c ^ (1 + ρ) := Real.rpow_pos_of_pos hc _
  have l : weightLoss A' ρ s S ≤ c ^ (1 + ρ) * weightLoss A ρ s S := by
    rw [← div_le_iff₀' c0]
    refine hA.le_loss hS fun b hb => ?_
    rw [div_le_iff₀' c0, ← weightSum_smul ρ s (hA.nonneg hb) hc.le]
    exact hA'.loss_le hS (h b hb)
  have l1 := Real.logb_le_logb_of_le one_lt_two (hA'.loss_pos h0 s hS) l
  rw [Real.logb_mul c0.ne' (hA.loss_pos h0 s hS).ne', Real.logb_rpow_eq_mul_logb_of_pos hc] at l1
  have l2 := mul_le_mul_of_nonneg_left l1 (one_div_pos.2 h0).le
  rw [weightPower, weightPower]
  have e : (1 + ρ) / ρ * Real.logb 2 c = 1 / ρ * ((1 + ρ) * Real.logb 2 c) := by ring
  rw [e]
  linarith

/-- **a metric between the least and the greatest one for which only counts what is possible**, with
a number `r ≥ 1`.

* `r`: the exponent of the costs, meant to be at least 1
* `β`: the order of the mean after a seen lot, meant to be below 0
* `s`: the rate of the delays
* `S`: the situation

The result is a number, in bits. -/
noncomputable def betweenPossible (r β s : ℝ) (S : Situation) : ℝ :=
  weightPower (CostWeights r) (-β) s S

/-- **each member of the family is such a metric.**

* `hr`, `hβ`, `hs`: `1 ≤ r`; `β < 0`; `0 ≤ s`
* `r`: the exponent (implicit), with `hr`: at least 1
* `β`: the order of the mean after a seen lot (implicit), with `hβ`: below 0
* `s`: the rate of the delays (implicit), with `hs`: not negative

The result is the property. -/
theorem betweenPossible_metric (hr : 1 ≤ r) {β : ℝ} (hβ : β < 0) (hs : 0 ≤ s) :
    OnlyPossibleMetric β s (betweenPossible r β s) := (costWeights_rule hr).onlyPossibleMetric hβ hs

/-- the power grows with the exponent.

* `hr`, `hq`, `hβ`, `hS`: `1 ≤ r`; `r ≤ q`; `β < 0`; `S.Ok`
* `r`: the exponent (implicit), with `hr`: at least 1
* `q`: the greater exponent (implicit), with `hq`: at least `r`
* `β`: the order of the mean after a seen lot (implicit), with `hβ`: below 0
* `s`: the rate of the delays
* `S`: the situation (implicit), with `hS`: its laws

The result is the inequality. -/
theorem betweenPossible_mono (hr : 1 ≤ r) (hq : r ≤ q) {β : ℝ} (hβ : β < 0) (s : ℝ) (hS : S.Ok) :
    betweenPossible r β s S ≤ betweenPossible q β s S := by
  have l := (costWeights_rule hr).power_ge (costWeights_rule (hr.trans hq)) (neg_pos.2 hβ) s hS
    one_pos fun b hb => by
      simp only [one_mul]
      exact hb.mono hr hq
  rwa [Real.logb_one, mul_zero, sub_zero] at l

/-- a situation has at least one outcome.

* `hS`: `S.Ok`
* `S`: the situation (implicit), with `hS`: its laws

The result is the inequality. -/
theorem Situation.Ok.one_le_card (hS : S.Ok) : (1 : ℝ) ≤ Fintype.card S.Out := by
  obtain ⟨i⟩ : Nonempty S.menu.Opt := S.menu.ne
  obtain ⟨y, -⟩ := hS.exists_possible i
  exact_mod_cast Fintype.card_pos_iff.2 ⟨y⟩

/-- the powers for two exponents differ by at most a constant times the difference of their
inverses.

* `hr`, `hq`, `hβ`, `hS`: `1 ≤ r`; `r ≤ q`; `β < 0`; `S.Ok`
* `r`: the exponent (implicit), with `hr`: at least 1
* `q`: the greater exponent (implicit), with `hq`: at least `r`
* `β`: the order of the mean after a seen lot (implicit), with `hβ`: below 0
* `s`: the rate of the delays
* `S`: the situation (implicit), with `hS`: its laws

The result is the inequality. -/
theorem betweenPossible_near (hr : 1 ≤ r) (hq : r ≤ q) {β : ℝ} (hβ : β < 0) (s : ℝ) (hS : S.Ok) :
    betweenPossible q β s S - (1 + -β) / -β * Real.logb 2 (Fintype.card S.Out) * (1 / r - 1 / q)
      ≤ betweenPossible r β s S := by
  have n0 : (0 : ℝ) < Fintype.card S.Out := one_pos.trans_le hS.one_le_card
  have l := (costWeights_rule (hr.trans hq)).power_ge (costWeights_rule hr) (neg_pos.2 hβ) s hS
    (Real.rpow_pos_of_pos n0 (1 / r - 1 / q)) fun b hb => hb.lower hr hq
  rw [Real.logb_rpow_eq_mul_logb_of_pos n0] at l
  refine le_trans (le_of_eq ?_) l
  rw [betweenPossible]
  ring

/-- how near the power is to the greatest one.

* `hr`, `hβ`, `hS`: `1 ≤ r`; `β < 0`; `S.Ok`
* `r`: the exponent (implicit), with `hr`: at least 1
* `β`: the order of the mean after a seen lot (implicit), with `hβ`: below 0
* `s`: the rate of the delays
* `S`: the situation (implicit), with `hS`: its laws

The result is the inequality. -/
theorem betweenPossible_most (hr : 1 ≤ r) {β : ℝ} (hβ : β < 0) (s : ℝ) (hS : S.Ok) :
    mostPossible β s S - (1 + -β) / -β * Real.logb 2 (Fintype.card S.Out) * (1 / r)
      ≤ betweenPossible r β s S := by
  have n0 : (0 : ℝ) < Fintype.card S.Out := one_pos.trans_le hS.one_le_card
  have l := blockWeights_rule.power_ge (costWeights_rule hr) (neg_pos.2 hβ) s hS
    (Real.rpow_pos_of_pos n0 (1 / r)) fun b hb => hb.lower hr
  rw [Real.logb_rpow_eq_mul_logb_of_pos n0] at l
  refine le_trans (le_of_eq ?_) l
  rw [mostPossible]
  ring

/-- **with the exponent 1 it is the least metric.**

* `hβ`, `hs`, `hS`: `β < 0`; `0 ≤ s`; `S.Ok`
* `s`: the rate of the delays (implicit), with `hs`: not negative
* `S`: the situation (implicit), with `hS`: its laws
* `β`: the order of the mean after a seen lot (implicit), with `hβ`: below 0

The result is the equation. -/
theorem betweenPossible_one {β : ℝ} (hβ : β < 0) (hs : 0 ≤ s) (hS : S.Ok) :
    betweenPossible 1 β s S = leastPossible β s S := by
  refine le_antisymm ?_ ((betweenPossible_metric le_rfl hβ hs).between hβ hS).1
  have l := (costWeights_rule le_rfl).power_ge planWeights_rule (neg_pos.2 hβ) s hS one_pos
    fun b hb => by
      simp only [one_mul]
      exact hb.plan
  rwa [Real.logb_one, mul_zero, sub_zero] at l

/-- the constant in these inequalities is not negative.

* `hβ`, `hS`: `β < 0`; `S.Ok`
* `S`: the situation (implicit), with `hS`: its laws
* `β`: the order of the mean after a seen lot (implicit), with `hβ`: below 0

The result is the inequality. -/
theorem betweenPossible_const_nonneg {β : ℝ} (hβ : β < 0) (hS : S.Ok) :
    0 ≤ (1 + -β) / -β * Real.logb 2 (Fintype.card S.Out) :=
  mul_nonneg (div_nonneg (by linarith) (by linarith)) (Real.logb_nonneg one_lt_two hS.one_le_card)

/-- **as the exponent grows, the power tends to the greatest one.**

* `hβ`, `hs`, `hS`: `β < 0`; `0 ≤ s`; `S.Ok`
* `s`: the rate of the delays (implicit), with `hs`: not negative
* `S`: the situation (implicit), with `hS`: its laws
* `β`: the order of the mean after a seen lot (implicit), with `hβ`: below 0

The result is the limit. -/
theorem betweenPossible_tendsto {β : ℝ} (hβ : β < 0) (hs : 0 ≤ s) (hS : S.Ok) :
    Tendsto (fun r => betweenPossible r β s S) atTop (𝓝 (mostPossible β s S)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
    ((eventually_ge_atTop 1).mono fun r hr => betweenPossible_most hr hβ s hS)
    ((eventually_ge_atTop 1).mono fun r hr => ((betweenPossible_metric hr hβ hs).between hβ hS).2)
  have h : Tendsto (fun r : ℝ => 1 / r) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero (𝕜 := ℝ)
  simpa only [mul_zero, sub_zero] using (h.const_mul
    ((1 + -β) / -β * Real.logb 2 (Fintype.card S.Out))).const_sub (mostPossible β s S)

/-- the power is continuous in the exponent.

* `hβ`, `hS`: `β < 0`; `S.Ok`
* `S`: the situation (implicit), with `hS`: its laws
* `β`: the order of the mean after a seen lot (implicit), with `hβ`: below 0
* `s`: the rate of the delays

The result is the continuity from the exponent 1 on. -/
theorem betweenPossible_continuousOn {β : ℝ} (hβ : β < 0) (s : ℝ) (hS : S.Ok) :
    ContinuousOn (fun r => betweenPossible r β s S) (Set.Ici 1) := by
  have K0 := betweenPossible_const_nonneg hβ hS
  obtain ⟨K, hK⟩ : ∃ K, K = (1 + -β) / -β * Real.logb 2 (Fintype.card S.Out) := ⟨_, rfl⟩
  rw [← hK] at K0
  have key : ∀ r q : ℝ, 1 ≤ r → r ≤ q →
      |betweenPossible r β s S - betweenPossible q β s S| ≤ K * |r - q| :=
    fun r q hr hq => by
      have r0 : 0 < r := one_pos.trans_le hr
      have q0 : 0 < q := r0.trans_le hq
      have h1 := betweenPossible_mono hr hq hβ s hS
      have h2 := betweenPossible_near hr hq hβ s hS
      rw [← hK] at h2
      have h3 : 1 / r - 1 / q ≤ q - r := by
        rw [div_sub_div _ _ r0.ne' q0.ne', one_mul, mul_one, div_le_iff₀ (mul_pos r0 q0)]
        exact le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le hr (hr.trans hq))
      have h4 := mul_le_mul_of_nonneg_left h3 K0
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨K, K0⟩) fun r hr q hq => ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq]
  show _ ≤ K * _
  rcases le_total r q with h | h
  · exact key r q hr h
  · rw [abs_sub_comm, abs_sub_comm r]
    exact key q r hq h

/-- **in each situation the powers of these metrics are exactly the numbers between the two
bounds.**

* `hβ`, `hs`, `hS`: `β < 0`; `0 ≤ s`; `S.Ok`
* `s`: the rate of the delays (implicit), with `hs`: not negative
* `S`: the situation (implicit), with `hS`: its laws
* `β`: the order of the mean after a seen lot (implicit), with `hβ`: below 0

The result is the equation of the two sets: the powers that metrics for which only counts what is
possible give to the situation, and the numbers from `leastPossible` to `mostPossible`. -/
theorem onlyPossible_values {β : ℝ} (hβ : β < 0) (hs : 0 ≤ s) (hS : S.Ok) :
    {x | ∃ X, OnlyPossibleMetric β s X ∧ X S = x}
      = Set.Icc (leastPossible β s S) (mostPossible β s S) := by
  refine Set.Subset.antisymm (fun x ⟨X, hX, e⟩ => e ▸ hX.between hβ hS) fun x hx => ?_
  rcases eq_or_lt_of_le hx.2 with h | h
  · exact ⟨_, blockWeights_rule.onlyPossibleMetric hβ hs, h.symm⟩
  · have K0 := betweenPossible_const_nonneg hβ hS
    obtain ⟨K, hK⟩ : ∃ K, K = (1 + -β) / -β * Real.logb 2 (Fintype.card S.Out) := ⟨_, rfl⟩
    rw [← hK] at K0
    have p : 0 < mostPossible β s S - x := sub_pos.2 h
    obtain ⟨R, hR⟩ : ∃ R, R = max 1 (K / (mostPossible β s S - x)) := ⟨_, rfl⟩
    have R1 : 1 ≤ R := hR ▸ le_max_left _ _
    have R0 : 0 < R := one_pos.trans_le R1
    have hR' : K * (1 / R) ≤ mostPossible β s S - x := by
      rw [mul_one_div, div_le_iff₀ R0, ← div_le_iff₀' p]
      exact hR ▸ le_max_right _ _
    have l := betweenPossible_most R1 hβ s hS
    rw [← hK] at l
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc R1
      ((betweenPossible_continuousOn hβ s hS).mono fun r hr => hr.1)
      ⟨(betweenPossible_one hβ hs hS).le.trans hx.1, by linarith⟩
    exact ⟨_, betweenPossible_metric hr.1 hβ hs, e⟩

/-- **there are infinitely many metrics of this kind**, for each order below 0 and each rate: on one
example they take infinitely many values.

* `hβ`, `hs`: `β < 0`; `0 ≤ s`
* `s`: the rate of the delays (implicit), with `hs`: not negative
* `β`: the order of the mean after a seen lot (implicit), with `hβ`: below 0

The result: the set of the powers of the situation `threeWays` is infinite. -/
theorem onlyPossible_infinite {β : ℝ} (hβ : β < 0) (hs : 0 ≤ s) :
    {x | ∃ X, OnlyPossibleMetric β s X ∧ X threeWays = x}.Infinite := by
  rw [onlyPossible_values hβ hs ok_threeWays]
  exact Set.Icc_infinite (plan_lt_block (neg_pos.2 hβ) s)

end GoalFree

end SafeAgents
