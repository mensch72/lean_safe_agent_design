import Trial.GoalFree.OnlyPossibleIff

/-!
# Metrics for which only counts what is possible: the least one is a limit

For an order `β < 0` the metrics `powerOfOrder β ζ r` need `1 + (ζ − 1) β > 0`, that is
`ζ < 1 − 1/β`. If `ζ` tends to `1 − 1/β` from below, with the rate of the delays kept fixed, then
these metrics tend to `leastPossible` (`leastPossible_limit`). In the sum over the outcomes the
chances of the outcomes have an exponent that tends to 0, so in the limit only counts whether they
are 0.

Definition: `reachSum`.
-/

namespace SafeAgents

open Pool Filter Topology

namespace GoalFree

variable {ρ s : ℝ}

open Classical in
/-- the sum for a plan drawn at random, with the chance that the drawn plan is one of those that can
lead to the outcome as its weight.

* `ρ`: minus the order of the mean after a seen lot, meant to be positive
* `s`: the rate of the delays
* `S`: the situation
* `p`: the chances of the plans

The result is a number. -/
noncomputable def reachSum (ρ s : ℝ) (S : Situation) (p : S.menu.Opt → ℝ) : ℝ :=
  weightSum ρ s S fun y => ∑ i, if S.menu.law i y = 0 then 0 else p i

/-- one positive number is below all positive chances, all volumes and their inverses.

* `hS`: `S.Ok`
* `S`: the situation (implicit), with `hS`: its laws

The result is the existence of the number. -/
theorem exists_chance_bound {S : Situation} (hS : S.Ok) :
    ∃ m : ℝ, 0 < m ∧ (∀ i y, S.menu.law i y ≠ 0 → m ≤ S.menu.law i y) ∧
      ∀ y, m ≤ S.vol y ∧ m ≤ (S.vol y)⁻¹ := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : Finset ℝ, F = insert 1 ((Finset.univ.filter fun w : S.menu.Opt × S.Out =>
      S.menu.law w.1 w.2 ≠ 0).image (fun w => S.menu.law w.1 w.2) ∪
    (Finset.univ.image S.vol ∪ Finset.univ.image fun y => (S.vol y)⁻¹)) := ⟨_, rfl⟩
  have ne : F.Nonempty := ⟨1, hF ▸ Finset.mem_insert_self _ _⟩
  have le : ∀ x ∈ F, F.min' ne ≤ x := fun x hx => Finset.min'_le _ _ hx
  refine ⟨F.min' ne, (Finset.lt_min'_iff _ _).2 fun x hx => ?_,
    fun i y h => le _ ?_, fun y => ⟨le _ ?_, le _ ?_⟩⟩
  · rw [hF] at hx
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨w, hw, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact one_pos
    · exact lt_of_le_of_ne ((hS.menu w.1).1 w.2) (Ne.symm hw)
    · exact hS.vol y
    · exact inv_pos.2 (hS.vol y)
  · rw [hF]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.2
      ⟨(i, y), Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩))
  · rw [hF]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ y))))
  · rw [hF]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨y, Finset.mem_univ y, rfl⟩)))

/-- the sums of the metrics with a fixed order are near the sum in which only counts what is
possible.

* `h0`, `hS`, `m0`: `0 < ρ`; `S.Ok`; `0 < m`
* `hl`: `∀ (i : S.menu.Opt) (y : S.Out), S.menu.law i y ≠ 0 → m ≤ S.menu.law i y`
* `hv`, `hb`, `hq`, `hp`: `∀ (y : S.Out), m ≤ S.vol y ∧ m ≤ (S.vol y)⁻¹`; `0 ≤ b`; `b * ρ < 1`; `∀
  (i : S.menu.Opt), 0 ≤ p i`
* `ρ`: minus the order of the mean after a seen lot (implicit), with `h0`: positive
* `s`: the rate of the delays (implicit)
* `S`: the situation (implicit), with `hS`: its laws
* `m`: a number (implicit), with `m0`, `hl`, `hv`: positive, and below all positive chances, all
  volumes and their inverses
* `b`: the exponent of the volumes (implicit), with `hb`, `hq`: not negative, and below `1/ρ`
* `p`: the chances of the plans (implicit), with `hp`: not negative

The result: two inequalities with factors that tend to 1 as `b ρ` tends to 1. -/
theorem betweenSum_near (h0 : 0 < ρ) {S : Situation} (hS : S.Ok) {m : ℝ} (m0 : 0 < m)
    (hl : ∀ i y, S.menu.law i y ≠ 0 → m ≤ S.menu.law i y)
    (hv : ∀ y, m ≤ S.vol y ∧ m ≤ (S.vol y)⁻¹) {b : ℝ} (hb : 0 ≤ b) (hq : b * ρ < 1)
    {p : S.menu.Opt → ℝ} (hp : ∀ i, 0 ≤ p i) :
    m ^ (2 * (1 - b * ρ)) * reachSum ρ s S p
        ≤ betweenSum (-ρ) (1 + b) (s * Real.log 2 / (1 + b)) S p ∧
      m ^ (1 - b * ρ) * betweenSum (-ρ) (1 + b) (s * Real.log 2 / (1 + b)) S p
        ≤ reachSum ρ s S p := by
  classical
  have t0 : 0 < 1 + ρ := by linarith
  have q0 : 0 < 1 - b * ρ := by linarith
  have α0 : 0 < (1 - b * ρ) / (1 + ρ) := div_pos q0 t0
  have αt : (1 - b * ρ) / (1 + ρ) * (1 + ρ) = 1 - b * ρ := div_mul_cancel₀ _ t0.ne'
  obtain ⟨α, hα⟩ : ∃ α, α = (1 - b * ρ) / (1 + ρ) := ⟨_, rfl⟩
  rw [betweenSum_low hb, reachSum, weightSum, ← hα]
  rw [← hα] at α0 αt
  have r0 : ∀ y, 0 ≤ ∑ i, if S.menu.law i y = 0 then 0 else p i := fun y =>
    Finset.sum_nonneg fun i _ => by
      split_ifs
      exacts [le_rfl, hp i]
  have f0 : ∀ y, 0 ≤ ∑ i, p i * S.menu.law i y ^ α := fun y => Finset.sum_nonneg fun i _ =>
    mul_nonneg (hp i) (Real.rpow_nonneg ((hS.menu i).1 y) _)
  have up : ∀ y, ∑ i, p i * S.menu.law i y ^ α ≤ ∑ i, if S.menu.law i y = 0 then 0 else p i :=
    fun y => Finset.sum_le_sum fun i _ => by
      split_ifs with h
      · rw [h, Real.zero_rpow α0.ne', mul_zero]
      · have w1 : S.menu.law i y ≤ 1 := (hS.menu i).2 ▸
          Finset.single_le_sum (fun y _ => (hS.menu i).1 y) (Finset.mem_univ y)
        exact mul_le_of_le_one_right (hp i) (Real.rpow_le_one ((hS.menu i).1 y) w1 α0.le)
  have low : ∀ y, m ^ α * (∑ i, if S.menu.law i y = 0 then 0 else p i)
      ≤ ∑ i, p i * S.menu.law i y ^ α := fun y => by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · rw [h, Real.zero_rpow α0.ne', mul_zero, mul_zero]
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow m0.le (hl i y h) α0.le) (hp i)
  have ev : ∀ y, sureCount b s (S.vol y) (S.delay y) ^ (-ρ)
      = ((S.vol y)⁻¹) ^ (1 - b * ρ) * lossWeight ρ s S y := fun y => by
    have e : S.vol y ^ (b * ρ) = S.vol y ^ (-(1 - b * ρ)) * S.vol y := by
      nth_rewrite 3 [← Real.rpow_one (S.vol y)]
      rw [← Real.rpow_add (hS.vol y)]
      congr 1
      ring
    rw [sureCount_rpow (hS.vol y), lossWeight, ← mul_assoc _ (S.vol y), Real.inv_rpow (hS.vol y).le,
      ← Real.rpow_neg (hS.vol y).le, e]
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have h1 : m ^ (1 - b * ρ) ≤ ((S.vol y)⁻¹) ^ (1 - b * ρ) :=
      Real.rpow_le_rpow m0.le (hv y).2 q0.le
    have h2 : m ^ (1 - b * ρ) * (∑ i, if S.menu.law i y = 0 then 0 else p i) ^ (1 + ρ)
        ≤ (∑ i, p i * S.menu.law i y ^ α) ^ (1 + ρ) := by
      rw [← αt, Real.rpow_mul m0.le, ← Real.mul_rpow (Real.rpow_nonneg m0.le _) (r0 y)]
      exact Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg m0.le _) (r0 y)) (low y) t0.le
    have w0 := (lossWeight_pos ρ s hS y).le
    rw [ev, two_mul, Real.rpow_add m0]
    calc _ = m ^ (1 - b * ρ) * lossWeight ρ s S y * (m ^ (1 - b * ρ)
          * (∑ i, if S.menu.law i y = 0 then 0 else p i) ^ (1 + ρ)) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right h1 w0) h2
          (mul_nonneg (Real.rpow_nonneg m0.le _) (Real.rpow_nonneg (r0 y) _))
          (mul_nonneg (Real.rpow_nonneg (inv_pos.2 (hS.vol y)).le _) w0)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have h1 : m ^ (1 - b * ρ) * ((S.vol y)⁻¹) ^ (1 - b * ρ) ≤ 1 := by
      rw [← Real.mul_rpow m0.le (inv_pos.2 (hS.vol y)).le]
      refine Real.rpow_le_one (mul_nonneg m0.le (inv_pos.2 (hS.vol y)).le) ?_ q0.le
      rw [← div_eq_mul_inv, div_le_one (hS.vol y)]
      exact (hv y).1
    have w0 := (lossWeight_pos ρ s hS y).le
    have h2 := Real.rpow_le_rpow (f0 y) (up y) t0.le
    rw [ev]
    calc _ = m ^ (1 - b * ρ) * ((S.vol y)⁻¹) ^ (1 - b * ρ) * (lossWeight ρ s S y
          * (∑ i, p i * S.menu.law i y ^ α) ^ (1 + ρ)) := by ring
      _ ≤ lossWeight ρ s S y * (∑ i, p i * S.menu.law i y ^ α) ^ (1 + ρ) :=
          mul_le_of_le_one_left (mul_nonneg w0 (Real.rpow_nonneg (f0 y) _)) h1
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 w0

/-- **the limit, written with the exponent of the volumes.**

* `h0`, `hS`: `0 < ρ`; `S.Ok`
* `ρ`: minus the order of the mean after a seen lot (implicit), with `h0`: positive
* `s`: the rate of the delays
* `S`: the situation (implicit), with `hS`: its laws

The result is the limit as the exponent tends to `1/ρ` from below. -/
theorem lowPower_tendsto (h0 : 0 < ρ) (s : ℝ) {S : Situation} (hS : S.Ok) :
    Tendsto (fun b => lowPower (-ρ) (1 + b) (s * Real.log 2 / (1 + b)) S) (𝓝[<] (1 / ρ))
      (𝓝 (weightPower PlanWeights ρ s S)) := by
  classical
  obtain ⟨m, m0, hl, hv⟩ := exists_chance_bound hS
  have L0 := planWeights_rule.loss_pos h0 s hS
  have ne : Nonempty {p : S.menu.Opt → ℝ // IsLaw p} :=
    ⟨⟨fun i => if i = S.menu.ne.some then 1 else 0, fun i => by
      dsimp only
      split_ifs <;> norm_num, by simp⟩⟩
  -- the two factors tend to 1
  have e0 : ∀ c : ℝ, Tendsto (fun b : ℝ => m ^ (c * (1 - b * ρ))) (𝓝[<] (1 / ρ)) (𝓝 1) :=
    fun c => by
    have h : Continuous fun b : ℝ => m ^ (c * (1 - b * ρ)) :=
      Real.continuous_const_rpow m0.ne' |>.comp (by fun_prop)
    have h1 := (h.tendsto (1 / ρ)).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 / ρ)))
    rwa [one_div_mul_cancel h0.ne', sub_self, mul_zero, Real.rpow_zero] at h1
  have ev : ∀ᶠ b in 𝓝[<] (1 / ρ), 0 ≤ b ∧ b * ρ < 1 := by
    filter_upwards [Ioo_mem_nhdsLT (one_div_pos.2 h0)] with b hb
    exact ⟨hb.1.le, (lt_div_iff₀ h0).1 hb.2⟩
  have lim : Tendsto (fun b => ⨅ p : {p : S.menu.Opt → ℝ // IsLaw p},
      betweenSum (-ρ) (1 + b) (s * Real.log 2 / (1 + b)) S p.1) (𝓝[<] (1 / ρ))
      (𝓝 (weightLoss PlanWeights ρ s S)) := by
    have l1 := (e0 2).mul_const (weightLoss PlanWeights ρ s S)
    have l2 := ((e0 1).inv₀ one_ne_zero).mul_const (weightLoss PlanWeights ρ s S)
    rw [one_mul] at l1
    rw [inv_one, one_mul] at l2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l1 l2 ?_ ?_
    · filter_upwards [ev] with b hb
      refine le_ciInf fun p => ?_
      refine le_trans ?_ (betweenSum_near (s := s) h0 hS m0 hl hv hb.1 hb.2 p.2.1).1
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg m0.le _)
      exact planWeights_rule.loss_le hS ⟨p.1, p.2, fun y => le_rfl⟩
    · filter_upwards [ev] with b hb
      have c0 : 0 < m ^ (1 * (1 - b * ρ)) := Real.rpow_pos_of_pos m0 _
      rw [inv_mul_eq_div, le_div_iff₀ c0, mul_comm]
      refine planWeights_rule.le_loss hS fun w hw => ?_
      obtain ⟨p, hp, hw⟩ := hw
      have t0 : 0 ≤ 1 + ρ := by linarith
      have r0 : ∀ y, 0 ≤ ∑ i, if S.menu.law i y = 0 then 0 else p i := fun y =>
        Finset.sum_nonneg fun i _ => by
          split_ifs
          exacts [le_rfl, hp.1 i]
      calc _ ≤ m ^ (1 * (1 - b * ρ))
            * betweenSum (-ρ) (1 + b) (s * Real.log 2 / (1 + b)) S p :=
          mul_le_mul_of_nonneg_left (ciInf_le (f := fun p : {p : S.menu.Opt → ℝ // IsLaw p} =>
            betweenSum (-ρ) (1 + b) (s * Real.log 2 / (1 + b)) S p.1) ⟨0, fun _ ⟨q, e⟩ => by
              rw [← e]
              dsimp only
              rw [betweenSum_low hb.1]
              exact Finset.sum_nonneg fun y _ => mul_nonneg (Real.rpow_nonneg
                (sureCount_pos (hS.vol y) _).le _) (Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
                  mul_nonneg (q.2.1 i) (Real.rpow_nonneg ((hS.menu i).1 y) _)) _)⟩ ⟨p, hp⟩) c0.le
        _ ≤ reachSum ρ s S p := by
          rw [one_mul]
          exact (betweenSum_near h0 hS m0 hl hv hb.1 hb.2 hp.1).2
        _ ≤ _ := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (r0 y) (hw y) t0) (lossWeight_pos ρ s hS y).le
  have key := ((Real.continuousAt_logb (b := 2) L0.ne').tendsto.comp lim).const_mul (1 / -ρ)
  rw [weightPower, ← one_div_neg_eq_neg_one_div]
  exact key

/-- **the least metric for which only counts what is possible is the limit of the others of its
order.**

* `hβ`, `hS`: `β < 0`; `S.Ok`
* `β`: the order of the mean after a seen lot (implicit), with `hβ`: below 0
* `s`: the rate of the delays
* `S`: the situation (implicit), with `hS`: its laws

The result is the limit as `ζ` tends to `1 − 1/β` from below, with `r = s ln 2 / ζ`. -/
theorem leastPossible_limit {β : ℝ} (hβ : β < 0) (s : ℝ) {S : Situation} (hS : S.Ok) :
    Tendsto (fun ζ => powerOfOrder β ζ (s * Real.log 2 / ζ) S) (𝓝[<] (1 - 1 / β))
      (𝓝 (leastPossible β s S)) := by
  have key := lowPower_tendsto (neg_pos.2 hβ) s hS
  rw [neg_neg, one_div_neg_eq_neg_one_div] at key
  have c : Tendsto (fun ζ : ℝ => ζ - 1) (𝓝[<] (1 - 1 / β)) (𝓝[<] (-(1 / β))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Continuous fun ζ : ℝ => ζ - 1 := by fun_prop
      have h1 := (h.tendsto (1 - 1 / β)).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 - 1 / β)))
      rwa [sub_sub_cancel_left] at h1
    · filter_upwards [self_mem_nhdsWithin] with ζ hζ
      have : ζ < 1 - 1 / β := hζ
      show ζ - 1 < -(1 / β)
      linarith
  have h := key.comp c
  refine h.congr fun ζ => ?_
  rw [powerOfOrder_neg hβ]
  show lowPower β (1 + (ζ - 1)) (s * Real.log 2 / (1 + (ζ - 1))) S = _
  rw [add_sub_cancel]

end GoalFree

end SafeAgents
