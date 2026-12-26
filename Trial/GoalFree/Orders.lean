import Trial.GoalFree.OrderMeans

/-!
# Sums with a mean over the plans (trial, for review)

A device for `Trial/GoalFree/Between.lean`. Let the plan be drawn with the chances `p_i`, and take
for each outcome `y` the mean of order `α` of its chances under the plans, where the individual
power takes the greatest chance. With the volumes `v_y`, the delays `d_y` and the best `p`,

`V = max_p ∑_y v_y^(1−ζ) (e^(−r d_y) (∑_i p_i W_i(y)^α)^(1/α))^ζ` (`orderValue α ζ r S`).

**Main result.** `order_shared`: for `α ≥ 1`, `ζ ≥ 1` and `r ≥ 0` every positive multiple of
`log₂ V` meets the four axioms that individual power and Klyubin's empowerment share. The scale on
which it takes the mean over a lot that is seen is `V` itself (`orderValue_lot`). `Between.lean`
writes the same sums in other numbers (`betweenSum_eq_orderSum`).

**Status**: proved with the standard axioms only; no `sorry`. New definitions: `orderSum`,
`orderValue`, devices of the proof.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {ι K : Type} [Fintype ι] [Fintype K]

/-! ### The sum and its greatest value -/

/-- the sum over the outcomes `∑_y v_y^(1−ζ) (e^(−r d_y) m_y)^ζ`, where `m_y` is the mean of order
`α` of the chances of the outcome `y` under the plans.

* `α`: the order of the mean over the plans
* `ζ`: the exponent of the chances
* `r`: the discount rate
* `S`: the situation
* `p`: the chance with which each plan is drawn

The result is the sum. -/
noncomputable def orderSum (α ζ r : ℝ) (S : Situation) (p : S.menu.Opt → ℝ) : ℝ :=
  ∑ y, S.vol y ^ (1 - ζ)
    * (Real.exp (-(r * S.delay y)) * meanOrder α p fun i => S.menu.law i y) ^ ζ

/-- the greatest sum over all ways to draw the plan.

* `α`: the order of the mean over the plans
* `ζ`: the exponent of the chances
* `r`: the discount rate
* `S`: the situation

The result is the greatest value of `orderSum α ζ r S p` over all probability laws `p`. -/
noncomputable def orderValue (α ζ r : ℝ) (S : Situation) : ℝ :=
  ⨆ p : {p : S.menu.Opt → ℝ // IsLaw p}, orderSum α ζ r S p.1

/-- no chance of an outcome is negative.

* `hS`: `S.Ok`
* `S`: the situation (implicit), with `hS`: its laws hold
* `y`: the outcome
* `i`: the plan

The result is the inequality. -/
theorem law_nonneg {S : Situation} (hS : S.Ok) (y : S.Out) (i : S.menu.Opt) :
    0 ≤ S.menu.law i y := (hS.menu i).1 y

/-- the discounted mean of the chances of an outcome is not negative.

* `hS`, `hp`: `S.Ok`; `∀ (i : S.menu.Opt), 0 ≤ p i`
* `α`, `r`: the order and the discount rate (implicit)
* `S`: the situation (implicit), with `hS`: its laws hold
* `p`: the weights of the plans (implicit), with `hp`: none is negative
* `y`: the outcome

The result is the inequality. -/
theorem orderTerm_nonneg {α r : ℝ} {S : Situation} (hS : S.Ok) {p : S.menu.Opt → ℝ}
    (hp : ∀ i, 0 ≤ p i) (y : S.Out) :
    0 ≤ Real.exp (-(r * S.delay y)) * meanOrder α p fun i => S.menu.law i y :=
  mul_nonneg (Real.exp_pos _).le (meanOrder_nonneg hp fun i => law_nonneg hS y i)

/-- the sum is not negative.

* `hS`, `hp`: `S.Ok`; `∀ (i : S.menu.Opt), 0 ≤ p i`
* `α`, `ζ`, `r`: the order, the exponent and the discount rate (implicit)
* `S`: the situation (implicit), with `hS`: its laws hold
* `p`: the weights of the plans (implicit), with `hp`: none is negative

The result is the inequality. -/
theorem orderSum_nonneg {α ζ r : ℝ} {S : Situation} (hS : S.Ok) {p : S.menu.Opt → ℝ}
    (hp : ∀ i, 0 ≤ p i) : 0 ≤ orderSum α ζ r S p :=
  Finset.sum_nonneg fun y _ => mul_nonneg (Real.rpow_nonneg (hS.vol y).le _)
    (Real.rpow_nonneg (orderTerm_nonneg hS hp y) _)

/-- the sum is positive if the weights are a law.

* `hS`, `hp`: `S.Ok`; `GoalFree.IsLaw p`
* `α`, `ζ`, `r`: the order, the exponent and the discount rate (implicit)
* `S`: the situation (implicit), with `hS`: its laws hold
* `p`: the chances of the plans (implicit), with `hp`: a law

The result is the inequality. -/
theorem orderSum_pos {α ζ r : ℝ} {S : Situation} (hS : S.Ok) {p : S.menu.Opt → ℝ}
    (hp : IsLaw p) : 0 < orderSum α ζ r S p := by
  obtain ⟨i, hi⟩ := hp.exists_ne
  obtain ⟨y, hy⟩ := IsLaw.exists_ne (hS.menu i)
  refine Finset.sum_pos' (fun y _ => mul_nonneg (Real.rpow_nonneg (hS.vol y).le _)
    (Real.rpow_nonneg (orderTerm_nonneg hS hp.1 y) _)) ⟨y, Finset.mem_univ y, ?_⟩
  have h : 0 < ∑ i, p i * S.menu.law i y ^ α := Finset.sum_pos' (fun i _ => mul_nonneg (hp.1 i)
    (Real.rpow_nonneg (law_nonneg hS y i) _)) ⟨i, Finset.mem_univ i,
      mul_pos hi (Real.rpow_pos_of_pos hy _)⟩
  exact mul_pos (Real.rpow_pos_of_pos (hS.vol y) _) (Real.rpow_pos_of_pos
    (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos h _)) _)

/-- some law on the plans gives the greatest sum.

* `hα`, `hζ`: `0 < α`; `0 ≤ ζ`
* `α`, `ζ`: the order and the exponent (implicit), with `hα`, `hζ`: positive, and not negative
* `r`: the discount rate
* `S`: the situation

The result is the existence of the law. -/
theorem exists_orderMax {α ζ : ℝ} (hα : 0 < α) (hζ : 0 ≤ ζ) (r : ℝ) (S : Situation) :
    ∃ p, IsLaw p ∧ ∀ p', IsLaw p' → orderSum α ζ r S p' ≤ orderSum α ζ r S p := by
  have hcomp : IsCompact {p : S.menu.Opt → ℝ | IsLaw p} := isCompact_stdSimplex ℝ S.menu.Opt
  have hne : {p : S.menu.Opt → ℝ | IsLaw p}.Nonempty :=
    let ⟨p⟩ := exists_law S.menu; ⟨p.1, p.2⟩
  have hcont : Continuous (orderSum α ζ r S) := by
    refine continuous_finsetSum _ fun y _ => continuous_const.mul ((continuous_const.mul
      ((continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const).rpow_const
        fun p => Or.inr (one_div_pos.2 hα).le)).rpow_const fun p => Or.inr hζ)
  obtain ⟨p, hp, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  exact ⟨p, hp, fun p' hp' => hmax hp'⟩

/-- no law on the plans gives more than the greatest sum.

* `hα`, `hζ`, `hp`: `0 < α`; `0 ≤ ζ`; `GoalFree.IsLaw p`
* `α`, `ζ`: the order and the exponent (implicit), with `hα`, `hζ`: positive, and not negative
* `r`: the discount rate
* `S`: the situation (implicit)
* `p`: the chances of the plans (implicit), with `hp`: a law

The result is the inequality. -/
theorem orderSum_le {α ζ : ℝ} (hα : 0 < α) (hζ : 0 ≤ ζ) (r : ℝ) {S : Situation}
    {p : S.menu.Opt → ℝ} (hp : IsLaw p) : orderSum α ζ r S p ≤ orderValue α ζ r S := by
  obtain ⟨p0, _, hmax⟩ := exists_orderMax hα hζ r S
  exact le_ciSup (f := fun p : {p : S.menu.Opt → ℝ // IsLaw p} => orderSum α ζ r S p.1)
    ⟨orderSum α ζ r S p0, by rintro _ ⟨p, rfl⟩; exact hmax p.1 p.2⟩ ⟨p, hp⟩

/-- a bound of all sums is a bound of the greatest one.

* `h`: `∀ (p : S.menu.Opt → ℝ), GoalFree.IsLaw p → GoalFree.orderSum α ζ r S p ≤ b`
* `α`, `ζ`, `r`: the order, the exponent and the discount rate
* `S`: the situation (implicit)
* `b`: the bound (implicit), with `h`: it holds for each law on the plans

The result is the inequality. -/
theorem orderValue_le (α ζ r : ℝ) {S : Situation} {b : ℝ}
    (h : ∀ p, IsLaw p → orderSum α ζ r S p ≤ b) : orderValue α ζ r S ≤ b := by
  have := exists_law S.menu
  exact ciSup_le fun p => h p.1 p.2

/-- the greatest sum is attained.

* `hα`, `hζ`: `0 < α`; `0 ≤ ζ`
* `α`, `ζ`: the order and the exponent (implicit), with `hα`, `hζ`: positive, and not negative
* `r`: the discount rate
* `S`: the situation

The result is the existence of a law on the plans whose sum it is. -/
theorem exists_orderValue {α ζ : ℝ} (hα : 0 < α) (hζ : 0 ≤ ζ) (r : ℝ) (S : Situation) :
    ∃ p, IsLaw p ∧ orderValue α ζ r S = orderSum α ζ r S p := by
  obtain ⟨p, hp, hmax⟩ := exists_orderMax hα hζ r S
  exact ⟨p, hp, le_antisymm (orderValue_le α ζ r hmax) (orderSum_le hα hζ r hp)⟩

/-- the greatest sum is positive.

* `hα`, `hζ`, `hS`: `0 < α`; `0 ≤ ζ`; `S.Ok`
* `α`, `ζ`: the order and the exponent (implicit), with `hα`, `hζ`: positive, and not negative
* `r`: the discount rate
* `S`: the situation (implicit), with `hS`: its laws hold

The result is the inequality. -/
theorem orderValue_pos {α ζ : ℝ} (hα : 0 < α) (hζ : 0 ≤ ζ) (r : ℝ) {S : Situation} (hS : S.Ok) :
    0 < orderValue α ζ r S := by
  obtain ⟨p, hp, e⟩ := exists_orderValue hα hζ r S
  rw [e]
  exact orderSum_pos hS hp

/-! ### What nobody steers, and more plans -/

/-- what happens to the outcome later without influence does not raise the sum.

* `[Fintype Ω]`: `Ω` is finite
* `hα`, `hζ`, `hr`, `hS`: `1 ≤ α`; `1 ≤ ζ`; `0 ≤ r`; `S.Ok`
* `hκ`, `hd`, `hp`: `Pool.IsChannel κ`; `∀ (y : S.Out) (z : Ω), κ y z ≠ 0 → S.delay y ≤ d z`; `∀ (i
  : S.menu.Opt), 0 ≤ p i`
* `α`, `ζ`, `r`: the order, the exponent and the discount rate (implicit), with `hα`, `hζ`, `hr`: at
  least 1, 1 and 0
* `S`: the situation (implicit), with `hS`: its laws hold
* `Ω`: the later outcomes, finitely many (implicit)
* `κ`: their chances after each outcome (implicit), with `hκ`: laws
* `d`: their delays (implicit), with `hd`: not shorter than before
* `p`: the weights of the plans (implicit), with `hp`: none is negative

The result is the inequality. -/
theorem orderSum_noise_le {α ζ r : ℝ} (hα : 1 ≤ α) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) {S : Situation}
    (hS : S.Ok) {Ω : Type} [Fintype Ω] {κ : S.Out → Ω → ℝ} {d : Ω → ℝ} (hκ : IsChannel κ)
    (hd : ∀ y z, κ y z ≠ 0 → S.delay y ≤ d z) {p : S.menu.Opt → ℝ} (hp : ∀ i, 0 ≤ p i) :
    orderSum α ζ r (S.noise κ d) p ≤ orderSum α ζ r S p := by
  have h0 : 0 < α := one_pos.trans_le hα
  have h1 : ∀ z, meanOrder α p (fun i => (S.menu.garble κ).law i z)
      ≤ ∑ y, κ y z * meanOrder α p fun i => S.menu.law i y := fun z => by
    refine (meanOrder_sum_le Finset.univ hα hp (g := fun y i => S.menu.law i y * κ y z)
      fun y i => mul_nonneg (law_nonneg hS y i) (hκ.1 y z)).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← meanOrder_smul h0 hp (fun i => law_nonneg hS y i) (hκ.1 y z)]
    simp only [mul_comm]
  have h2 : ∀ z, Real.exp (-(r * d z)) * meanOrder α p (fun i => (S.menu.garble κ).law i z)
      ≤ ∑ y, κ y z * (Real.exp (-(r * S.delay y)) * meanOrder α p fun i => S.menu.law i y) :=
    fun z => by
      refine (mul_le_mul_of_nonneg_left (h1 z) (Real.exp_pos _).le).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hk : κ y z = 0
      · simp only [hk, mul_zero, zero_mul, le_refl]
      · have h3 : Real.exp (-(r * d z)) ≤ Real.exp (-(r * S.delay y)) :=
          Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hd y z hk) hr))
        have h4 := mul_le_mul_of_nonneg_right h3
          (meanOrder_nonneg (α := α) hp fun i => law_nonneg hS y i)
        calc _ = κ y z * (Real.exp (-(r * d z)) * meanOrder α p fun i => S.menu.law i y) := by
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h4 (hκ.1 y z)
  have h5 : ∀ z, through κ S.vol z ^ (1 - ζ)
        * (Real.exp (-(r * d z)) * meanOrder α p fun i => (S.menu.garble κ).law i z) ^ ζ
      ≤ ∑ y, κ y z * (S.vol y ^ (1 - ζ)
        * (Real.exp (-(r * S.delay y)) * meanOrder α p fun i => S.menu.law i y) ^ ζ) :=
    fun z => by
      have h6 := volume_jensen Finset.univ hζ (a := fun y => κ y z) (v := S.vol)
        (c := fun y => Real.exp (-(r * S.delay y)) * meanOrder α p fun i => S.menu.law i y)
        (fun y _ => hκ.1 y z) (fun y _ => hS.vol y) fun y _ => orderTerm_nonneg hS hp y
      have h7 : through κ S.vol z = ∑ y, κ y z * S.vol y :=
        Finset.sum_congr rfl fun y _ => mul_comm _ _
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg (Real.exp_pos _).le
        (meanOrder_nonneg hp fun i => (hS.menu.garble hκ.1 hκ.2 i).1 z)) (h2 z)
        (zero_le_one.trans hζ))
        (Real.rpow_nonneg (through_nonneg hκ.1 hS.vol z) _)).trans ?_
      rw [h7]
      exact h6
  show ∑ z, through κ S.vol z ^ (1 - ζ)
    * (Real.exp (-(r * d z)) * meanOrder α p fun i => (S.menu.garble κ).law i z) ^ ζ ≤ _
  refine (Finset.sum_le_sum fun z _ => h5 z).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_mul, hκ.2, one_mul]

/-- plans that are mixtures of the plans of another menu do not give a greater value.

* `[Fintype Ω]`: `Ω` is finite
* `hα`, `hζ`, `hv`, `hM`: `1 ≤ α`; `0 ≤ ζ`; `∀ (y : Ω), 0 < v y`; `M.Ok`
* `hL`, `h`: `L.Ok`; `M.Within L`
* `α`, `ζ`: the order and the exponent (implicit), with `hα`, `hζ`: at least 1 and 0
* `r`: the discount rate
* `Ω`: the outcomes, finitely many (implicit)
* `v`, `d`: their volumes and delays (implicit), with `hv`: positive volumes
* `M`, `L`: the two menus (implicit), with `hM`, `hL`: probability laws, and `h`: the plans of `M`
  are mixtures of those of `L`

The result is the inequality. -/
theorem orderValue_within_le {α ζ : ℝ} (hα : 1 ≤ α) (hζ : 0 ≤ ζ) (r : ℝ) {Ω : Type} [Fintype Ω]
    {v d : Ω → ℝ} (hv : ∀ y, 0 < v y) {M L : Menu Ω} (hM : M.Ok) (hL : L.Ok) (h : M.Within L) :
    orderValue α ζ r ⟨Ω, M, v, d⟩ ≤ orderValue α ζ r ⟨Ω, L, v, d⟩ := by
  have h0 : 0 < α := one_pos.trans_le hα
  choose s hs hs1 hl using h
  refine orderValue_le α ζ r fun p hp => ?_
  refine le_trans ?_ (orderSum_le h0 hζ r (hp.mix fun i => ⟨hs i, hs1 i⟩))
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (mul_nonneg (Real.exp_pos _).le (meanOrder_nonneg hp.1 fun i => (hM i).1 y))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (meanOrder_sum_nonneg hp.1 fun i => (hM i).1 y)
      ?_ (one_div_pos.2 h0).le) (Real.exp_pos _).le) hζ) (Real.rpow_nonneg (hv y).le _)
  show ∑ i, p i * M.law i y ^ α ≤ ∑ j, (∑ i, p i * s i j) * L.law j y ^ α
  rw [sum_mix p s fun j => L.law j y ^ α]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp.1 i)
  rw [hl i y]
  exact Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ (s i) (fun j => L.law j y)
    (fun j _ => hs i j) (hs1 i) (fun j _ => (hL j).1 y) hα

/-! ### One after the other -/

open Classical in
/-- the sum over two situations, one after the other, if the later plan is drawn with chances `q_y`
that may depend on the first outcome `y`.

* `hS`, `hT`, `hp`, `hq`: `S.Ok`; `T.Ok`; `∀ (i : S.menu.Opt), 0 ≤ p i`; `∀ (y : S.Out) (j :
  T.menu.Opt), 0 ≤ q y j`
* `α`, `ζ`, `r`: the order, the exponent and the discount rate
* `S`, `T`: the two situations (implicit), with `hS`, `hT`: their laws hold
* `P`: the weights of the plans for both (implicit)
* `p`: the weights of the first plans (implicit), with `hp`: none is negative
* `q`: those of the later plans after each outcome (implicit), with `hq`: none is negative
* `h`: what `P`, `p` and `q` have to do with each other, in the form that the proof needs

The result is the equation. -/
theorem orderSum_andThen (α ζ r : ℝ) {S T : Situation} (hS : S.Ok) (hT : T.Ok)
    {P : (S.andThen T).menu.Opt → ℝ} {p : S.menu.Opt → ℝ} {q : S.Out → T.menu.Opt → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ y j, 0 ≤ q y j)
    (h : ∀ (y : S.Out) (F : T.menu.Opt → ℝ),
      ∑ k : S.menu.Opt × (S.Out → T.menu.Opt), P k * (S.menu.law k.1 y ^ α * F (k.2 y))
        = (∑ i, p i * S.menu.law i y ^ α) * ∑ j, q y j * F j) :
    orderSum α ζ r (S.andThen T) P = ∑ y, S.vol y ^ (1 - ζ)
      * (Real.exp (-(r * S.delay y)) * meanOrder α p fun i => S.menu.law i y) ^ ζ
        * orderSum α ζ r T (q y) := by
  have e : ∀ y z, meanOrder α P (fun k => (S.andThen T).menu.law k (y, z))
      = meanOrder α p (fun i => S.menu.law i y) * meanOrder α (q y) fun j => T.menu.law j z :=
    fun y z => by
      have h1 : ∑ k : S.menu.Opt × (S.Out → T.menu.Opt),
          P k * (S.menu.law k.1 y * T.menu.law (k.2 y) z) ^ α
          = (∑ i, p i * S.menu.law i y ^ α) * ∑ j, q y j * T.menu.law j z ^ α := by
        rw [← h y fun j => T.menu.law j z ^ α]
        exact Finset.sum_congr rfl fun k _ => by
          rw [Real.mul_rpow (law_nonneg hS y k.1) (law_nonneg hT z (k.2 y))]
      show (∑ k : S.menu.Opt × (S.Out → T.menu.Opt),
          P k * (S.menu.law k.1 y * T.menu.law (k.2 y) z) ^ α) ^ (1 / α) = _
      rw [h1, Real.mul_rpow (meanOrder_sum_nonneg hp fun i => law_nonneg hS y i)
        (meanOrder_sum_nonneg (hq y) fun j => law_nonneg hT z j)]
      rfl
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun y _ => ?_)
  rw [orderSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  show (S.vol y * T.vol z) ^ (1 - ζ) * (Real.exp (-(r * (S.delay y + T.delay z)))
    * meanOrder α P fun k => (S.andThen T).menu.law k (y, z)) ^ ζ = _
  have e2 : Real.exp (-(r * (S.delay y + T.delay z)))
        * (meanOrder α p (fun i => S.menu.law i y) * meanOrder α (q y) fun j => T.menu.law j z)
      = Real.exp (-(r * S.delay y)) * meanOrder α p (fun i => S.menu.law i y)
        * (Real.exp (-(r * T.delay z)) * meanOrder α (q y) fun j => T.menu.law j z) := by
    rw [show -(r * (S.delay y + T.delay z)) = -(r * S.delay y) + -(r * T.delay z) by ring,
      Real.exp_add]
    ring
  rw [e, e2, Real.mul_rpow (hS.vol y).le (hT.vol z).le,
    Real.mul_rpow (orderTerm_nonneg hS hp y) (orderTerm_nonneg hT (hq y) z)]
  ring

open Classical in
/-- over two separate situations, one after the other, the greatest sums multiply.

* `hα`, `hζ`, `hS`, `hT`: `0 < α`; `0 ≤ ζ`; `S.Ok`; `T.Ok`
* `α`, `ζ`: the order and the exponent (implicit), with `hα`, `hζ`: positive, and not negative
* `r`: the discount rate
* `S`, `T`: the two situations (implicit), with `hS`, `hT`: their laws hold

The result is the equation. -/
theorem orderValue_andThen {α ζ : ℝ} (hα : 0 < α) (hζ : 0 ≤ ζ) (r : ℝ) {S T : Situation}
    (hS : S.Ok) (hT : T.Ok) :
    orderValue α ζ r (S.andThen T) = orderValue α ζ r S * orderValue α ζ r T := by
  apply le_antisymm
  · refine orderValue_le α ζ r fun P hP => ?_
    have h1 : ∀ y : S.Out, ∃ q : T.menu.Opt → ℝ, IsLaw q ∧ ∀ F : T.menu.Opt → ℝ,
        ∑ k : S.menu.Opt × (S.Out → T.menu.Opt), P k * (S.menu.law k.1 y ^ α * F (k.2 y))
          = (∑ k : S.menu.Opt × (S.Out → T.menu.Opt), P k * S.menu.law k.1 y ^ α)
            * ∑ j, q j * F j := fun y => by
      have h0 : ∀ k : S.menu.Opt × (S.Out → T.menu.Opt), 0 ≤ P k * S.menu.law k.1 y ^ α :=
        fun k => mul_nonneg (hP.1 k) (Real.rpow_nonneg (law_nonneg hS y k.1) _)
      by_cases hA : ∑ k : S.menu.Opt × (S.Out → T.menu.Opt), P k * S.menu.law k.1 y ^ α = 0
      · obtain ⟨q, hq⟩ := exists_law T.menu
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => h0 k).1 hA
        refine ⟨q, hq, fun F => ?_⟩
        rw [hA, zero_mul]
        exact Finset.sum_eq_zero fun k hk => by rw [← mul_assoc, h2 k hk, zero_mul]
      · obtain ⟨q, hq, hF⟩ := exists_push (w := fun k : S.menu.Opt × (S.Out → T.menu.Opt) =>
          P k * S.menu.law k.1 y ^ α
            / ∑ k : S.menu.Opt × (S.Out → T.menu.Opt), P k * S.menu.law k.1 y ^ α)
          ⟨fun k => div_nonneg (h0 k) (Finset.sum_nonneg fun k _ => h0 k), by
            rw [← Finset.sum_div, div_self hA]⟩ fun k => k.2 y
        refine ⟨q, hq, fun F => ?_⟩
        rw [hF, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        field_simp
    choose q hq hF using h1
    obtain ⟨p, hp, hpF⟩ := exists_push (w := P) hP
      fun k : S.menu.Opt × (S.Out → T.menu.Opt) => k.1
    rw [orderSum_andThen α ζ r hS hT hp.1 (fun y => (hq y).1) fun y F => by
      rw [hF y F, hpF fun i => S.menu.law i y ^ α]
      rfl]
    refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (orderSum_le hα hζ r (hq y))
      (mul_nonneg (Real.rpow_nonneg (hS.vol y).le _)
        (Real.rpow_nonneg (orderTerm_nonneg hS hp.1 y) _))).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (orderSum_le hα hζ r hp) (orderValue_pos hα hζ r hT).le
  · obtain ⟨p, hp, ep⟩ := exists_orderValue hα hζ r S
    obtain ⟨q, hq, eq⟩ := exists_orderValue hα hζ r T
    obtain ⟨P, hP, hF⟩ := exists_push (w := fun k : S.menu.Opt × T.menu.Opt => p k.1 * q k.2)
      ⟨fun k => mul_nonneg (hp.1 k.1) (hq.1 k.2), by
        rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum, hq.2, mul_one, hp.2]⟩
      fun k => ((k.1, fun _ => k.2) : (S.andThen T).menu.Opt)
    refine le_trans (le_of_eq ?_) (orderSum_le hα hζ r hP)
    refine Eq.trans ?_ (orderSum_andThen α ζ r hS hT (P := P) (q := fun _ => q) hp.1
      (fun _ => hq.1) fun y F => ?_).symm
    · rw [ep, eq, ← Finset.sum_mul, orderSum]
    · refine (hF fun k => S.menu.law k.1 y ^ α * F (k.2 y)).trans ?_
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ### A lot that is seen -/

open Classical in
/-- the sum over a lot that is seen is the mean of the sums.

* `[Fintype C]`: `C` is finite
* `hα`, `h0`, `hS`, `hp`: `0 < α`; `∀ (c : C), 0 < γ c`; `∀ (c : C), (S c).Ok`; `∀ (c : C) (i : (S
  c).menu.Opt), 0 ≤ p c i`
* `α`: the order (implicit), with `hα`: positive
* `ζ`, `r`: the exponent and the discount rate
* `C`: the results of the lot, finitely many (implicit)
* `γ`: their chances (implicit), with `h0`: positive
* `S`: the situation after each result (implicit), with `hS`: their laws hold
* `P`: the weights of the plans for all results (implicit)
* `p`: the weights of the plans after each result (implicit), with `hp`: none is negative
* `h`: under `P` the plan after the result `c` has the weights `p_c`

The result is the equation. -/
theorem orderSum_lot {α : ℝ} (hα : 0 < α) (ζ r : ℝ) {C : Type} [Fintype C] {γ : C → ℝ}
    {S : C → Situation} (h0 : ∀ c, 0 < γ c) (hS : ∀ c, (S c).Ok) {P : (lot γ S).menu.Opt → ℝ}
    {p : ∀ c, (S c).menu.Opt → ℝ} (hp : ∀ c i, 0 ≤ p c i)
    (h : ∀ (c : C) (F : (S c).menu.Opt → ℝ),
      ∑ f : ∀ c, (S c).menu.Opt, P f * F (f c) = ∑ i, p c i * F i) :
    orderSum α ζ r (lot γ S) P = ∑ c, γ c * orderSum α ζ r (S c) (p c) := by
  refine (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun c _ => ?_)
  rw [orderSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e : γ c ^ (1 - ζ) * γ c ^ ζ = γ c := by
    rw [← Real.rpow_add (h0 c), sub_add_cancel, Real.rpow_one]
  have e1 : meanOrder α P (fun f => (lot γ S).menu.law f ⟨c, y⟩)
      = γ c * meanOrder α (p c) fun i => (S c).menu.law i y := by
    rw [← meanOrder_smul hα (hp c) (fun i => law_nonneg (hS c) y i) (h0 c).le]
    exact congrArg (· ^ (1 / α)) (h c fun i => (γ c * (S c).menu.law i y) ^ α)
  show (γ c * (S c).vol y) ^ (1 - ζ) * (Real.exp (-(r * (S c).delay y))
    * meanOrder α P fun f => (lot γ S).menu.law f ⟨c, y⟩) ^ ζ = _
  rw [e1, Real.mul_rpow (h0 c).le ((hS c).vol y).le,
    show Real.exp (-(r * (S c).delay y)) * (γ c * meanOrder α (p c) fun i => (S c).menu.law i y)
      = γ c * (Real.exp (-(r * (S c).delay y))
        * meanOrder α (p c) fun i => (S c).menu.law i y) by ring,
    Real.mul_rpow (h0 c).le (orderTerm_nonneg (hS c) (hp c) y)]
  linear_combination ((S c).vol y ^ (1 - ζ) * (Real.exp (-(r * (S c).delay y))
    * meanOrder α (p c) fun i => (S c).menu.law i y) ^ ζ) * e

open Classical in
/-- after a lot that is seen the greatest sum is the mean of the greatest sums.

* `[Fintype C]`: `C` is finite
* `hα`, `hζ`, `h0`, `hS`: `0 < α`; `0 ≤ ζ`; `∀ (c : C), 0 < γ c`; `∀ (c : C), (S c).Ok`
* `α`, `ζ`: the order and the exponent (implicit), with `hα`, `hζ`: positive, and not negative
* `r`: the discount rate
* `C`: the results of the lot, finitely many (implicit)
* `γ`: their chances (implicit), with `h0`: positive
* `S`: the situation after each result (implicit), with `hS`: their laws hold

The result is the equation. -/
theorem orderValue_lot {α ζ : ℝ} (hα : 0 < α) (hζ : 0 ≤ ζ) (r : ℝ) {C : Type} [Fintype C]
    {γ : C → ℝ} {S : C → Situation} (h0 : ∀ c, 0 < γ c) (hS : ∀ c, (S c).Ok) :
    orderValue α ζ r (lot γ S) = ∑ c, γ c * orderValue α ζ r (S c) := by
  apply le_antisymm
  · refine orderValue_le α ζ r fun P hP => ?_
    choose p hp hF using fun c => exists_push (w := P) hP fun f : ∀ c, (S c).menu.Opt => f c
    rw [orderSum_lot hα ζ r h0 hS (fun c => (hp c).1) fun c F => (hF c F).symm]
    exact Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (orderSum_le hα hζ r (hp c)) (h0 c).le
  · choose p hp ep using fun c => exists_orderValue hα hζ r (S c)
    obtain ⟨P, hP, hF⟩ := exists_table hp
    refine le_trans (le_of_eq ?_) (orderSum_le hα hζ r (S := lot γ S) (p := P) hP)
    refine Eq.trans ?_ (orderSum_lot hα ζ r h0 hS (P := P) (fun c => (hp c).1) hF).symm
    exact Finset.sum_congr rfl fun c _ => by rw [ep c]

/-! ### The four shared axioms -/

/-- **every positive multiple of `log₂` of the greatest sum meets the four axioms that individual
power and Klyubin's empowerment share.**

* `hα`, `hζ`, `hr`, `hk`: `1 ≤ α`; `1 ≤ ζ`; `0 ≤ r`; `0 < k`
* `α`: the order (implicit), with `hα`: at least 1
* `ζ`: the exponent of the chances (implicit), with `hζ`: at least 1
* `r`: the discount rate (implicit), with `hr`: at least 0
* `k`: the factor (implicit), with `hk`: positive

The result is the list of the four axioms. -/
theorem order_shared {α ζ r k : ℝ} (hα : 1 ≤ α) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) (hk : 0 < k) :
    AxiomsShared fun S => k * Real.logb 2 (orderValue α ζ r S) := by
  have h0 := one_pos.trans_le hα
  have z0 := one_pos.trans_le hζ
  have le : ∀ {S T : Situation}, S.Ok → T.Ok → orderValue α ζ r S ≤ orderValue α ζ r T →
      k * Real.logb 2 (orderValue α ζ r S) ≤ k * Real.logb 2 (orderValue α ζ r T) :=
    fun hS _ h => mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two
      (orderValue_pos h0 z0.le r hS) h) hk.le
  refine ⟨fun S Ω _ κ d hS hκ hs hd => ?_, fun Ω _ v d M L hv hd hM hL h => ?_,
    fun S T hS hT => ?_, ⟨fun x => 2 ^ (x / k), fun x y hxy =>
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (div_lt_div_of_pos_right hxy hk),
      fun C _ γ S hγ hγ1 hS => ?_⟩⟩
  · exact le (hS.noise hκ hs hd) hS (orderValue_le α ζ r fun p hp =>
      (orderSum_noise_le hα hζ hr hS hκ hd hp.1).trans (orderSum_le h0 z0.le r hp))
  · exact le ⟨hM, hv, hd⟩ ⟨hL, hv, hd⟩ (orderValue_within_le hα z0.le r hv hM hL h)
  · show k * Real.logb 2 (orderValue α ζ r (S.andThen T)) = _
    rw [orderValue_andThen h0 z0.le r hS hT,
      Real.logb_mul (orderValue_pos h0 z0.le r hS).ne' (orderValue_pos h0 z0.le r hT).ne', mul_add]
  · have e : ∀ T : Situation, T.Ok →
        (2 : ℝ) ^ (k * Real.logb 2 (orderValue α ζ r T) / k) = orderValue α ζ r T :=
      fun T hT => by
        rw [mul_div_cancel_left₀ _ hk.ne',
          Real.rpow_logb two_pos (by norm_num) (orderValue_pos h0 z0.le r hT)]
    show (2 : ℝ) ^ (k * Real.logb 2 (orderValue α ζ r (lot γ S)) / k) = ∑ c, γ c
      * (2 : ℝ) ^ (k * Real.logb 2 (orderValue α ζ r (S c)) / k)
    rw [e _ (ok_lot hγ hγ1 hS), orderValue_lot h0 z0.le r hγ hS]
    exact Finset.sum_congr rfl fun c _ => by rw [e _ (hS c)]

end GoalFree

end SafeAgents
