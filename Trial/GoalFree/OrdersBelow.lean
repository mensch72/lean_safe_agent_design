import Trial.GoalFree.OrdersChoice

/-!
# Sums with a mean of an order below 1 over the plans (trial, for review)

A device for `Trial/GoalFree/LowPower.lean`, the counterpart of `Orders.lean`. There the order `α`
of the mean over the plans is at least 1, and the law on the plans makes the sum

`∑_y v_y^(1−ζ) (e^(−r d_y) (∑_i p_i W_i(y)^α)^(1/α))^ζ` (`orderSum α ζ r S p`)

as great as possible. Here `0 < α ≤ 1`, `0 < ζ ≤ 1` and `r ≤ 0`. Then all inequalities turn round,
and the law on the plans makes the sum as small as possible (`leastValue α ζ r S`).

**Main result.** `least_shared`: every negative multiple of `log₂` of the least sum meets the four
axioms that individual power and Klyubin's empowerment share. The scale on which it takes the mean
over a lot that is seen is the least sum itself, with the sign minus (`leastValue_lot`).

**Status**: proved with the standard axioms only; no `sorry`. New definition: `leastValue`, a device
of the proof.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {ι K : Type} [Fintype ι] [Fintype K]

/-! ### Two inequalities -/

/-- the sum of the means is at most the mean of the sums if the order is at most 1 (Minkowski's
inequality for the order `1/α`, with the two sums exchanged).

* `ι`, `K`: the points, finitely many; the parts of the mean, finitely many (implicit)
* `[Fintype ι]`, `[Fintype K]`: `ι` is finite; `K` is finite
* `h0`, `h1`, `hp`, `hx`: `0 < α`; `α ≤ 1`; `∀ (i : ι), 0 ≤ p i`; `∀ (k : K) (i : ι), 0 ≤ x k i`
* `α`: the order (implicit), with `h0`, `h1`: positive and at most 1
* `p`: the weights (implicit), with `hp`: none is negative
* `x`: finitely many families of numbers (implicit), with `hx`: no number is negative

The result is the inequality. -/
theorem sum_meanOrder_le {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    {x : K → ι → ℝ} (hx : ∀ k i, 0 ≤ x k i) :
    ∑ k, meanOrder α p (x k) ≤ meanOrder α p fun i => ∑ k, x k i := by
  have hP : 1 ≤ 1 / α := by rwa [le_div_iff₀ h0, one_mul]
  have h := meanOrder_sum_le (ι := K) Finset.univ hP (p := fun _ => 1) (fun _ => zero_le_one)
    (g := fun i k => p i * x k i ^ α) fun i k => mul_nonneg (hp i) (Real.rpow_nonneg (hx k i) _)
  have e1 : meanOrder (1 / α) (fun _ : K => (1 : ℝ)) (fun k => ∑ i, p i * x k i ^ α)
      = (∑ k, meanOrder α p (x k)) ^ α := by
    rw [meanOrder, one_div_one_div]
    simp only [one_mul, meanOrder]
  have e2 : ∀ i, meanOrder (1 / α) (fun _ : K => (1 : ℝ)) (fun k => p i * x k i ^ α)
      = p i * (∑ k, x k i) ^ α := fun i => by
    have e : ∀ k, 1 * (p i * x k i ^ α) ^ (1 / α) = p i ^ (1 / α) * x k i := fun k => by
      rw [one_mul, Real.mul_rpow (hp i) (Real.rpow_nonneg (hx k i) _), ← Real.rpow_mul (hx k i),
        mul_one_div_cancel h0.ne', Real.rpow_one]
    rw [meanOrder, one_div_one_div, Finset.sum_congr rfl fun k _ => e k, ← Finset.mul_sum,
      Real.mul_rpow (Real.rpow_nonneg (hp i) _) (Finset.sum_nonneg fun k _ => hx k i),
      ← Real.rpow_mul (hp i), one_div_mul_cancel h0.ne', Real.rpow_one]
  rw [e1, Finset.sum_congr rfl fun i _ => e2 i] at h
  have n : 0 ≤ ∑ k, meanOrder α p (x k) := Finset.sum_nonneg fun k _ => meanOrder_nonneg hp (hx k)
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg n _) h (one_div_pos.2 h0).le
  rwa [← Real.rpow_mul n, mul_one_div_cancel h0.ne', Real.rpow_one] at h2

/-- **merging goals does not lower the count** for an exponent `ζ ≤ 1`: the counterpart of
`volume_jensen`.

* `ι`: the points, finitely many (implicit)
* `[Fintype ι]`: `ι` is finite
* `h0`, `h1`, `ha`, `hv`: `0 < ζ`; `ζ ≤ 1`; `∀ (i : ι), 0 ≤ a i`; `∀ (i : ι), 0 ≤ v i`
* `hc`: `∀ (i : ι), 0 ≤ c i`
* `ζ`: the exponent (implicit), with `h0`, `h1`: positive and at most 1
* `a`: the shares (implicit), with `ha`: not negative
* `v`: the volumes (implicit), with `hv`: not negative
* `c`: the capabilities (implicit), with `hc`: not negative

The result is the inequality. -/
theorem volume_concave {ζ : ℝ} (h0 : 0 < ζ) (h1 : ζ ≤ 1) {a v c : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hv : ∀ i, 0 ≤ v i) (hc : ∀ i, 0 ≤ c i) :
    ∑ i, a i * (v i ^ (1 - ζ) * c i ^ ζ)
      ≤ (∑ i, a i * v i) ^ (1 - ζ) * (∑ i, a i * c i) ^ ζ := by
  rcases h1.eq_or_lt with rfl | h1
  · simp only [sub_self, Real.rpow_zero, Real.rpow_one, one_mul, le_refl]
  have h2 : 0 < 1 - ζ := sub_pos.2 h1
  have hpq : (1 / (1 - ζ)).HolderConjugate (1 / ζ) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [lt_div_iff₀ h2, one_mul]; linarith, ?_⟩
    rw [one_div, one_div, inv_inv, inv_inv]
    ring
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := (Finset.univ : Finset ι))
    (f := fun i => (a i * v i) ^ (1 - ζ)) (g := fun i => (a i * c i) ^ ζ) hpq
    (fun i _ => Real.rpow_nonneg (mul_nonneg (ha i) (hv i)) _)
    fun i _ => Real.rpow_nonneg (mul_nonneg (ha i) (hc i)) _
  have e1 : ∀ i, ((a i * v i) ^ (1 - ζ)) ^ (1 / (1 - ζ)) = a i * v i := fun i => by
    rw [← Real.rpow_mul (mul_nonneg (ha i) (hv i)), mul_one_div_cancel h2.ne', Real.rpow_one]
  have e2 : ∀ i, ((a i * c i) ^ ζ) ^ (1 / ζ) = a i * c i := fun i => by
    rw [← Real.rpow_mul (mul_nonneg (ha i) (hc i)), mul_one_div_cancel h0.ne', Real.rpow_one]
  simp only [e1, e2, one_div_one_div] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h
  rw [Real.mul_rpow (ha i) (hv i), Real.mul_rpow (ha i) (hc i)]
  have e : a i ^ (1 - ζ) * a i ^ ζ = a i := by
    rw [← Real.rpow_add_of_nonneg (ha i) h2.le h0.le, sub_add_cancel, Real.rpow_one]
  linear_combination -(v i ^ (1 - ζ) * c i ^ ζ) * e

/-! ### The least sum -/

/-- the least sum over all ways to draw the plan.

* `α`: the order of the mean over the plans
* `ζ`: the exponent of the chances
* `r`: the discount rate
* `S`: the situation

The result is the least value of `orderSum α ζ r S p` over all probability laws `p`. -/
noncomputable def leastValue (α ζ r : ℝ) (S : Situation) : ℝ :=
  ⨅ p : {p : S.menu.Opt → ℝ // IsLaw p}, orderSum α ζ r S p.1

/-- a bound of all sums from below is a bound of the least one.

* `h`: `∀ (p : S.menu.Opt → ℝ), GoalFree.IsLaw p → b ≤ GoalFree.orderSum α ζ r S p`
* `α`, `ζ`, `r`: the order, the exponent and the discount rate
* `S`: the situation (implicit)
* `b`: the bound (implicit), with `h`: it holds for each law on the plans

The result is the inequality. -/
theorem le_leastValue (α ζ r : ℝ) {S : Situation} {b : ℝ}
    (h : ∀ p, IsLaw p → b ≤ orderSum α ζ r S p) : b ≤ leastValue α ζ r S := by
  have := exists_law S.menu
  exact le_ciInf fun p => h p.1 p.2

/-- the least sum is not greater than any other one.

* `hS`, `hp`: `S.Ok`; `GoalFree.IsLaw p`
* `α`, `ζ`, `r`: the order, the exponent and the discount rate
* `S`: the situation (implicit), with `hS`: its laws hold
* `p`: the chances of the plans (implicit), with `hp`: a law

The result is the inequality. -/
theorem leastValue_le (α ζ r : ℝ) {S : Situation} (hS : S.Ok) {p : S.menu.Opt → ℝ}
    (hp : IsLaw p) : leastValue α ζ r S ≤ orderSum α ζ r S p :=
  ciInf_le (f := fun p : {p : S.menu.Opt → ℝ // IsLaw p} => orderSum α ζ r S p.1)
    ⟨0, by rintro _ ⟨p, rfl⟩; exact orderSum_nonneg hS p.2.1⟩ ⟨p, hp⟩

/-- the laws on finitely many plans are a compact set.

* `[Fintype I]`: `I` is finite
* `I`: the plans, finitely many

The result is the property. -/
theorem isCompact_planLaws (I : Type) [Fintype I] : IsCompact {p : I → ℝ | IsLaw p} := by
  refine (isCompact_Icc (a := (0 : I → ℝ)) (b := 1)).of_isClosed_subset
    ((isClosed_Ici (a := (0 : I → ℝ))).inter (isClosed_eq (f := fun p : I → ℝ => ∑ i, p i)
      (by fun_prop) continuous_const)) fun p hp => ⟨hp.1, fun i => ?_⟩
  exact (Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)).trans hp.2.le

/-- the least sum is attained.

* `hα`, `hζ`, `hS`: `0 < α`; `0 ≤ ζ`; `S.Ok`
* `α`, `ζ`: the order and the exponent (implicit), with `hα`, `hζ`: positive, and not negative
* `r`: the discount rate
* `S`: the situation (implicit), with `hS`: its laws hold

The result is the existence of a law on the plans whose sum it is. -/
theorem exists_leastValue {α ζ : ℝ} (hα : 0 < α) (hζ : 0 ≤ ζ) (r : ℝ) {S : Situation}
    (hS : S.Ok) : ∃ p, IsLaw p ∧ leastValue α ζ r S = orderSum α ζ r S p := by
  have hne : {p : S.menu.Opt → ℝ | IsLaw p}.Nonempty :=
    let ⟨p⟩ := exists_law S.menu; ⟨p.1, p.2⟩
  have hcont : Continuous (orderSum α ζ r S) := by
    refine continuous_finsetSum _ fun y _ => continuous_const.mul ((continuous_const.mul
      ((continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const).rpow_const
        fun p => Or.inr (one_div_pos.2 hα).le)).rpow_const fun p => Or.inr hζ)
  obtain ⟨p, hp, hmin⟩ := (isCompact_planLaws S.menu.Opt).exists_isMinOn hne hcont.continuousOn
  exact ⟨p, hp, le_antisymm (leastValue_le α ζ r hS hp)
    (le_leastValue α ζ r fun p' hp' => hmin hp')⟩

/-- the least sum is positive.

* `hα`, `hζ`, `hS`: `0 < α`; `0 ≤ ζ`; `S.Ok`
* `α`, `ζ`: the order and the exponent (implicit), with `hα`, `hζ`: positive, and not negative
* `r`: the discount rate
* `S`: the situation (implicit), with `hS`: its laws hold

The result is the inequality. -/
theorem leastValue_pos {α ζ : ℝ} (hα : 0 < α) (hζ : 0 ≤ ζ) (r : ℝ) {S : Situation} (hS : S.Ok) :
    0 < leastValue α ζ r S := by
  obtain ⟨p, hp, e⟩ := exists_leastValue hα hζ r hS
  rw [e]
  exact orderSum_pos hS hp

/-! ### What nobody steers, and more plans -/

/-- what happens to the outcome later without influence does not lower the sum.

* `[Fintype Ω]`: `Ω` is finite
* `a0`, `a1`, `z0`, `z1`: `0 < α`; `α ≤ 1`; `0 < ζ`; `ζ ≤ 1`
* `hr`, `hS`, `hκ`, `hd`: `r ≤ 0`; `S.Ok`; `Pool.IsChannel κ`; `∀ (y : S.Out) (z : Ω), κ y z ≠ 0 →
  S.delay y ≤ d z`
* `hp`: `∀ (i : S.menu.Opt), 0 ≤ p i`
* `α`, `ζ`, `r`: the order, the exponent and the discount rate (implicit), with `a0`, `a1`, `z0`,
  `z1`, `hr`: the first two are positive and at most 1, the last one is at most 0
* `S`: the situation (implicit), with `hS`: its laws hold
* `Ω`: the later outcomes, finitely many (implicit)
* `κ`: their chances after each outcome (implicit), with `hκ`: laws
* `d`: their delays (implicit), with `hd`: not shorter than before
* `p`: the weights of the plans (implicit), with `hp`: none is negative

The result is the inequality. -/
theorem orderSum_le_noise {α ζ r : ℝ} (a0 : 0 < α) (a1 : α ≤ 1) (z0 : 0 < ζ) (z1 : ζ ≤ 1)
    (hr : r ≤ 0) {S : Situation} (hS : S.Ok) {Ω : Type} [Fintype Ω] {κ : S.Out → Ω → ℝ}
    {d : Ω → ℝ} (hκ : IsChannel κ) (hd : ∀ y z, κ y z ≠ 0 → S.delay y ≤ d z)
    {p : S.menu.Opt → ℝ} (hp : ∀ i, 0 ≤ p i) :
    orderSum α ζ r S p ≤ orderSum α ζ r (S.noise κ d) p := by
  have h1 : ∀ z, ∑ y, κ y z * meanOrder α p (fun i => S.menu.law i y)
      ≤ meanOrder α p fun i => (S.menu.garble κ).law i z := fun z => by
    refine le_trans (le_of_eq ?_)
      (sum_meanOrder_le a0 a1 hp (x := fun y i => S.menu.law i y * κ y z)
      fun y i => mul_nonneg (law_nonneg hS y i) (hκ.1 y z))
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← meanOrder_smul a0 hp (fun i => law_nonneg hS y i) (hκ.1 y z)]
    simp only [mul_comm]
  have h2 : ∀ z, ∑ y, κ y z * (Real.exp (-(r * S.delay y)) * meanOrder α p fun i => S.menu.law i y)
      ≤ Real.exp (-(r * d z)) * meanOrder α p (fun i => (S.menu.garble κ).law i z) := fun z => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h1 z) (Real.exp_pos _).le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hk : κ y z = 0
    · simp only [hk, mul_zero, zero_mul, le_refl]
    · have h3 : Real.exp (-(r * S.delay y)) ≤ Real.exp (-(r * d z)) :=
        Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonpos_left (hd y z hk) hr))
      have h4 := mul_le_mul_of_nonneg_right h3
        (meanOrder_nonneg (α := α) hp fun i => law_nonneg hS y i)
      calc _ ≤ κ y z * (Real.exp (-(r * d z)) * meanOrder α p fun i => S.menu.law i y) :=
            mul_le_mul_of_nonneg_left h4 (hκ.1 y z)
        _ = _ := by ring
  have h5 : ∀ z, ∑ y, κ y z * (S.vol y ^ (1 - ζ)
        * (Real.exp (-(r * S.delay y)) * meanOrder α p fun i => S.menu.law i y) ^ ζ)
      ≤ through κ S.vol z ^ (1 - ζ)
        * (Real.exp (-(r * d z)) * meanOrder α p fun i => (S.menu.garble κ).law i z) ^ ζ :=
    fun z => by
      have h6 := volume_concave z0 z1 (a := fun y => κ y z) (v := S.vol)
        (c := fun y => Real.exp (-(r * S.delay y)) * meanOrder α p fun i => S.menu.law i y)
        (fun y => hκ.1 y z) (fun y => (hS.vol y).le) fun y => orderTerm_nonneg hS hp y
      have h7 : through κ S.vol z = ∑ y, κ y z * S.vol y :=
        Finset.sum_congr rfl fun y _ => mul_comm _ _
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Finset.sum_nonneg fun y _ =>
        mul_nonneg (hκ.1 y z) (orderTerm_nonneg hS hp y)) (h2 z) z0.le)
        (Real.rpow_nonneg (through_nonneg hκ.1 hS.vol z) _))
      rw [h7]
      exact h6
  show _ ≤ ∑ z, through κ S.vol z ^ (1 - ζ)
    * (Real.exp (-(r * d z)) * meanOrder α p fun i => (S.menu.garble κ).law i z) ^ ζ
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun z _ => h5 z)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_mul, hκ.2, one_mul]

/-- plans that are mixtures of the plans of another menu do not give a smaller least value.

* `[Fintype Ω]`: `Ω` is finite
* `a0`, `a1`, `hζ`, `h`: `0 < α`; `α ≤ 1`; `0 ≤ ζ`; `M.Within L`
* `hM`: `{ Out := Ω, fin := inst✝, menu := M, vol := v, delay := d }.Ok`
* `hL`: `{ Out := Ω, fin := inst✝, menu := L, vol := v, delay := d }.Ok`
* `α`, `ζ`: the order and the exponent (implicit), with `a0`, `a1`, `hζ`: the first is positive and
  at most 1, the second at least 0
* `r`: the discount rate
* `Ω`: the outcomes, finitely many (implicit)
* `v`, `d`: their volumes and delays (implicit)
* `M`, `L`: the two menus (implicit), with `hM`, `hL`: the situations have their laws, and `h`: the
  plans of `M` are mixtures of those of `L`

The result is the inequality. -/
theorem leastValue_within_le {α ζ : ℝ} (a0 : 0 < α) (a1 : α ≤ 1) (hζ : 0 ≤ ζ) (r : ℝ) {Ω : Type}
    [Fintype Ω] {v d : Ω → ℝ} {M L : Menu Ω} (hM : Situation.Ok ⟨Ω, M, v, d⟩)
    (hL : Situation.Ok ⟨Ω, L, v, d⟩) (h : M.Within L) :
    leastValue α ζ r ⟨Ω, L, v, d⟩ ≤ leastValue α ζ r ⟨Ω, M, v, d⟩ := by
  choose s hs hs1 hl using h
  refine le_leastValue α ζ r fun p hp => ?_
  have hm : IsLaw fun j => ∑ i, p i * s i j := hp.mix fun i => ⟨hs i, hs1 i⟩
  refine (leastValue_le α ζ r hL hm).trans ?_
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (mul_nonneg (Real.exp_pos _).le (meanOrder_nonneg hm.1 fun j => (hL.menu j).1 y))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (meanOrder_sum_nonneg hm.1 fun j =>
      (hL.menu j).1 y) ?_ (one_div_pos.2 a0).le) (Real.exp_pos _).le) hζ)
      (Real.rpow_nonneg (hM.vol y).le _)
  show ∑ j, (∑ i, p i * s i j) * L.law j y ^ α ≤ ∑ i, p i * M.law i y ^ α
  rw [sum_mix p s fun j => L.law j y ^ α]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp.1 i)
  rw [hl i y]
  have := (Real.concaveOn_rpow a0.le a1).le_map_sum (t := Finset.univ) (w := s i)
    (p := fun j => L.law j y) (fun j _ => hs i j) (hs1 i) fun j _ => (hL.menu j).1 y
  simpa only [smul_eq_mul] using this

/-! ### One after the other -/

/-- the later plans after an outcome `y`, if the plans for both situations are drawn with chances
`P`: their chances, weighted with how much each first plan counts for `y`.

* `[Fintype J]`, `[Nonempty J]`, `[Fintype (I × (Y → J))]`: `J` is finite; `J` is not empty; `(I ×
  (Y → J))` is finite
* `hP`, `hw`: `GoalFree.IsLaw P`; `∀ (i : I), 0 ≤ w i`
* `I`, `Y`, `J`: the first plans, the first outcomes and the later plans, finitely many plans
  (implicit)
* `P`: the chances of the pairs of a first plan and later plans (implicit), with `hP`: a law
* `w`: how much each first plan counts, with `hw`: not negative
* `y`: the outcome

The result is a law `q` on the later plans that gives the means. -/
theorem exists_later {I Y J : Type} [Fintype J] [Nonempty J] [Fintype (I × (Y → J))]
    {P : I × (Y → J) → ℝ} (hP : IsLaw P) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (y : Y) :
    ∃ q : J → ℝ, IsLaw q ∧ ∀ F : J → ℝ, ∑ k : I × (Y → J), P k * (w k.1 * F (k.2 y))
      = (∑ k : I × (Y → J), P k * w k.1) * ∑ j, q j * F j := by
  have h0 : ∀ k : I × (Y → J), 0 ≤ P k * w k.1 := fun k => mul_nonneg (hP.1 k) (hw k.1)
  by_cases hA : ∑ k : I × (Y → J), P k * w k.1 = 0
  · have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => h0 k).1 hA
    obtain ⟨q⟩ := exists_law (Menu.mk J fun _ (_ : Unit) => (1 : ℝ))
    refine ⟨q.1, q.2, fun F => ?_⟩
    rw [hA, zero_mul]
    exact Finset.sum_eq_zero fun k hk => by rw [← mul_assoc, h2 k hk, zero_mul]
  · obtain ⟨q, hq, hF⟩ := exists_push (w := fun k : I × (Y → J) =>
      P k * w k.1 / ∑ k : I × (Y → J), P k * w k.1)
      ⟨fun k => div_nonneg (h0 k) (Finset.sum_nonneg fun k _ => h0 k), by
        rw [← Finset.sum_div, div_self hA]⟩ fun k => k.2 y
    refine ⟨q, hq, fun F => ?_⟩
    rw [hF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp

open Classical in
/-- over two separate situations, one after the other, the least sums multiply.

* `hα`, `hζ`, `hS`, `hT`: `0 < α`; `0 ≤ ζ`; `S.Ok`; `T.Ok`
* `α`, `ζ`: the order and the exponent (implicit), with `hα`, `hζ`: positive, and not negative
* `r`: the discount rate
* `S`, `T`: the two situations (implicit), with `hS`, `hT`: their laws hold

The result is the equation. -/
theorem leastValue_andThen {α ζ : ℝ} (hα : 0 < α) (hζ : 0 ≤ ζ) (r : ℝ) {S T : Situation}
    (hS : S.Ok) (hT : T.Ok) :
    leastValue α ζ r (S.andThen T) = leastValue α ζ r S * leastValue α ζ r T := by
  apply le_antisymm
  · obtain ⟨p, hp, ep⟩ := exists_leastValue hα hζ r hS
    obtain ⟨q, hq, eq⟩ := exists_leastValue hα hζ r hT
    obtain ⟨P, hP, hF⟩ := exists_push (w := fun k : S.menu.Opt × T.menu.Opt => p k.1 * q k.2)
      ⟨fun k => mul_nonneg (hp.1 k.1) (hq.1 k.2), by
        rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum, hq.2, mul_one, hp.2]⟩
      fun k => ((k.1, fun _ => k.2) : (S.andThen T).menu.Opt)
    refine (leastValue_le α ζ r (hS.andThen hT) hP).trans (le_of_eq ?_)
    refine (orderSum_andThen α ζ r hS hT (P := P) (q := fun _ => q) hp.1
      (fun _ => hq.1) fun y F => ?_).trans ?_
    · refine (hF fun k => S.menu.law k.1 y ^ α * F (k.2 y)).trans ?_
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · rw [ep, eq, ← Finset.sum_mul]
      rfl
  · refine le_leastValue α ζ r fun P hP => ?_
    choose q hq hF using fun y : S.Out => exists_later (I := S.menu.Opt) (J := T.menu.Opt) hP
      (w := fun i => S.menu.law i y ^ α) (fun i => Real.rpow_nonneg (law_nonneg hS y i) _) y
    obtain ⟨p, hp, hpF⟩ := exists_push (w := P) hP
      fun k : S.menu.Opt × (S.Out → T.menu.Opt) => k.1
    rw [orderSum_andThen α ζ r hS hT hp.1 (fun y => (hq y).1) fun y F => (hF y F).trans
      (congrArg (· * ∑ j, q y j * F j) (hpF fun i => S.menu.law i y ^ α).symm)]
    refine le_trans ?_ (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (leastValue_le α ζ r hT (hq y)) (mul_nonneg (Real.rpow_nonneg (hS.vol y).le _)
        (Real.rpow_nonneg (orderTerm_nonneg hS hp.1 y) _)))
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (leastValue_le α ζ r hS hp) (leastValue_pos hα hζ r hT).le

/-! ### A lot that is seen, and the four shared axioms -/

open Classical in
/-- after a lot that is seen the least sum is the mean of the least sums.

* `[Fintype C]`: `C` is finite
* `hα`, `hζ`, `h0`, `h1`: `0 < α`; `0 ≤ ζ`; `∀ (c : C), 0 < γ c`; `∑ c, γ c = 1`
* `hS`: `∀ (c : C), (S c).Ok`
* `α`, `ζ`: the order and the exponent (implicit), with `hα`, `hζ`: positive, and not negative
* `r`: the discount rate
* `C`: the results of the lot, finitely many (implicit)
* `γ`: their chances (implicit), with `h0`: positive, `h1`: of sum 1
* `S`: the situation after each result (implicit), with `hS`: their laws hold

The result is the equation. -/
theorem leastValue_lot {α ζ : ℝ} (hα : 0 < α) (hζ : 0 ≤ ζ) (r : ℝ) {C : Type} [Fintype C]
    {γ : C → ℝ} {S : C → Situation} (h0 : ∀ c, 0 < γ c) (h1 : ∑ c, γ c = 1)
    (hS : ∀ c, (S c).Ok) :
    leastValue α ζ r (lot γ S) = ∑ c, γ c * leastValue α ζ r (S c) := by
  apply le_antisymm
  · choose p hp ep using fun c => exists_leastValue hα hζ r (hS c)
    obtain ⟨P, hP, hF⟩ := exists_table hp
    refine (leastValue_le α ζ r (S := lot γ S) (ok_lot h0 h1 hS) (p := P) hP).trans (le_of_eq ?_)
    refine (orderSum_lot hα ζ r h0 hS (P := P) (fun c => (hp c).1) hF).trans ?_
    exact Finset.sum_congr rfl fun c _ => by rw [ep c]
  · refine le_leastValue α ζ r fun P hP => ?_
    choose p hp hF using fun c => exists_push (w := P) hP fun f : ∀ c, (S c).menu.Opt => f c
    rw [orderSum_lot hα ζ r h0 hS (fun c => (hp c).1) fun c F => (hF c F).symm]
    exact Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (leastValue_le α ζ r (hS c) (hp c)) (h0 c).le

/-- **every negative multiple of `log₂` of the least sum meets the four axioms that individual
power and Klyubin's empowerment share.**

* `a0`, `a1`, `z0`, `z1`: `0 < α`; `α ≤ 1`; `0 < ζ`; `ζ ≤ 1`
* `hr`, `hk`: `r ≤ 0`; `k < 0`
* `α`, `ζ`: the order and the exponent of the chances (implicit), with `a0`, `a1`, `z0`, `z1`:
  positive and at most 1
* `r`: the discount rate (implicit), with `hr`: at most 0
* `k`: the factor (implicit), with `hk`: negative

The result is the list of the four axioms. -/
theorem least_shared {α ζ r k : ℝ} (a0 : 0 < α) (a1 : α ≤ 1) (z0 : 0 < ζ) (z1 : ζ ≤ 1)
    (hr : r ≤ 0) (hk : k < 0) :
    AxiomsShared fun S => k * Real.logb 2 (leastValue α ζ r S) := by
  have le : ∀ {S T : Situation}, S.Ok → T.Ok → leastValue α ζ r T ≤ leastValue α ζ r S →
      k * Real.logb 2 (leastValue α ζ r S) ≤ k * Real.logb 2 (leastValue α ζ r T) :=
    fun _ hT h => mul_le_mul_of_nonpos_left (Real.logb_le_logb_of_le one_lt_two
      (leastValue_pos a0 z0.le r hT) h) hk.le
  refine ⟨fun S Ω _ κ d hS hκ hs hd => ?_, fun Ω _ v d M L hv hd hM hL h => ?_,
    fun S T hS hT => ?_, ⟨fun x => -2 ^ (x / k), fun x y hxy => neg_lt_neg
      (Real.rpow_lt_rpow_of_exponent_lt one_lt_two ((div_lt_div_right_of_neg hk).2 hxy)),
      fun C _ γ S hγ hγ1 hS => ?_⟩⟩
  · exact le (hS.noise hκ hs hd) hS (le_leastValue α ζ r fun p hp =>
      (leastValue_le α ζ r hS hp).trans (orderSum_le_noise a0 a1 z0 z1 hr hS hκ hd hp.1))
  · exact le ⟨hM, hv, hd⟩ ⟨hL, hv, hd⟩
      (leastValue_within_le a0 a1 z0.le r ⟨hM, hv, hd⟩ ⟨hL, hv, hd⟩ h)
  · show k * Real.logb 2 (leastValue α ζ r (S.andThen T)) = _
    rw [leastValue_andThen a0 z0.le r hS hT,
      Real.logb_mul (leastValue_pos a0 z0.le r hS).ne' (leastValue_pos a0 z0.le r hT).ne', mul_add]
  · have e : ∀ T : Situation, T.Ok →
        (2 : ℝ) ^ (k * Real.logb 2 (leastValue α ζ r T) / k) = leastValue α ζ r T :=
      fun T hT => by
        rw [mul_div_cancel_left₀ _ hk.ne,
          Real.rpow_logb two_pos (by norm_num) (leastValue_pos a0 z0.le r hT)]
    show -(2 : ℝ) ^ (k * Real.logb 2 (leastValue α ζ r (lot γ S)) / k) = ∑ c, γ c
      * -(2 : ℝ) ^ (k * Real.logb 2 (leastValue α ζ r (S c)) / k)
    rw [e _ (ok_lot hγ hγ1 hS), leastValue_lot a0 z0.le r hγ hγ1 hS]
    simp only [mul_neg, Finset.sum_neg_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun c _ => by rw [e _ (hS c)])

end GoalFree

end SafeAgents
