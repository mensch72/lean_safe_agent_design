import Trial.GoalFree.Capacity

/-!
# The capacity of a menu whose plans have a worth of their own (trial, for review)

Klyubin's empowerment is the greatest mutual information between the plan and the outcome, over all
ways to draw the plan at random. In the entropy-regularised version (`Regularised.lean`) each plan
`i` has in addition a worth `c_i`, in bits: how little it leaves to chance. This file has what is
needed of the general quantity `planCapacity M c = max_p (I(p) + ∑_i p_i c_i)`.

* `exists_planCapacity`: some way to draw the plan attains it.
* `planCapacity_le`: if one law `q` on the outcomes has `D(W_i ‖ q) + c_i ≤ x` for every plan `i`,
  the capacity is at most `x`.
* `exists_planCenter`: such a law exists with the capacity itself in the place of `x`. So the
  capacity is also a least greatest value over the laws `q`.
* `planCapacity_le_logb`: **the bound by the best plan for each outcome**. If the worth is
  `(ζ − 1) D(W_i ‖ v)` plus the mean of a bonus `e_y` on the outcome, with `ζ ≥ 0`, the capacity is
  at most `log₂ ∑_y v_y^(1−ζ) (max_i W_i(y))^ζ 2^(e_y)`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definition for
review: `planCapacity`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {Ω : Type} [Fintype Ω]

/-- **The capacity of a menu whose plans have a worth**: the greatest sum of the mutual information
between plan and outcome and the mean worth of the plan, over all ways to draw the plan at random.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu
* `c`: the worth of each plan, in bits; it may be negative

The result is a real, in bits. With `c = 0` it is Klyubin's empowerment (`planCapacity_zero`). -/
noncomputable def planCapacity (M : Menu Ω) (c : M.Opt → ℝ) : ℝ :=
  ⨆ p : {p : M.Opt → ℝ // IsLaw p}, (info M p.1 + ∑ i, p.1 i * c i)

/-- without a worth of the plans the capacity is Klyubin's empowerment.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `M`: the menu

The result is the equation. -/
theorem planCapacity_zero (M : Menu Ω) : planCapacity M (fun _ => 0) = klyubinEmpowerment M := by
  simp only [planCapacity, klyubinEmpowerment, mul_zero, Finset.sum_const_zero, add_zero]

omit [Fintype Ω] in
/-- the mean worth of the plan is at most the sum of all amounts.

* `Ω`: the outcomes (implicit)
* `hp`: `GoalFree.IsLaw p`
* `M`: the menu (implicit)
* `c`: the worth of each plan
* `p`: the chances of the plans (implicit), with `hp`: a probability law

The result is the inequality. -/
theorem meanWorth_le {M : Menu Ω} (c : M.Opt → ℝ) {p : M.Opt → ℝ} (hp : IsLaw p) :
    ∑ i, p i * c i ≤ ∑ i, |c i| := Finset.sum_le_sum fun i _ => by
  have h1 : p i ≤ 1 := by
    rw [← hp.2]
    exact Finset.single_le_sum (fun i _ => hp.1 i) (Finset.mem_univ i)
  calc p i * c i ≤ p i * |c i| := mul_le_mul_of_nonneg_left (le_abs_self _) (hp.1 i)
    _ ≤ 1 * |c i| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = |c i| := one_mul _

/-- each way to draw the plan gives a lower bound of the capacity.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hp`: `M.Ok`; `GoalFree.IsLaw p`
* `M`: the menu (implicit), with `hM`: its laws are probability laws
* `c`: the worth of each plan
* `p`: the chances of the plans (implicit), with `hp`: a probability law

The result is the inequality. -/
theorem le_planCapacity {M : Menu Ω} (hM : M.Ok) (c : M.Opt → ℝ) {p : M.Opt → ℝ} (hp : IsLaw p) :
    info M p + ∑ i, p i * c i ≤ planCapacity M c := by
  refine le_ciSup (f := fun p : {p : M.Opt → ℝ // IsLaw p} => info M p.1 + ∑ i, p.1 i * c i)
    ⟨klyubinEmpowerment M + ∑ i, |c i|, ?_⟩ ⟨p, hp⟩
  rintro _ ⟨p, rfl⟩
  exact add_le_add (info_le_klyubin hM p.2) (meanWorth_le c p.2)

/-- **a law on the outcomes gives an upper bound of the capacity.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hq`, `hc`, `h`: `M.Ok`; `GoalFree.IsLaw q`; `∀ (i : M.Opt), GoalFree.Covers q (M.law i)`;
  `∀ (i : M.Opt), GoalFree.relEnt (M.law i) q + c i ≤ x`
* `M`: the menu (implicit), with `hM`: its laws are probability laws
* `c`: the worth of each plan (implicit)
* `q`: the law to compare with (implicit), with `hq`: a probability law, `hc`: it covers every plan
* `x`: the bound (implicit), with `h`: relative entropy and worth add up to at most `x`, for every
  plan

The result is the inequality. -/
theorem planCapacity_le {M : Menu Ω} (hM : M.Ok) {c : M.Opt → ℝ} {q : Ω → ℝ} (hq : IsLaw q)
    (hc : ∀ i, Covers q (M.law i)) {x : ℝ} (h : ∀ i, relEnt (M.law i) q + c i ≤ x) :
    planCapacity M c ≤ x := by
  have := exists_law M
  refine ciSup_le fun p => ?_
  have h1 := compensation hM p.2.1 (q := q) fun i _ => hc i
  have h2 := relEnt_nonneg (play_law hM p.2) hq fun y hy =>
    Finset.sum_eq_zero fun i _ => by rw [hc i y hy, mul_zero]
  have h3 : ∑ i, p.1 i * (relEnt (M.law i) q + c i) ≤ ∑ i, p.1 i * x :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.2.1 i)
  rw [← Finset.sum_mul, p.2.2, one_mul] at h3
  simp only [mul_add, Finset.sum_add_distrib] at h3
  linarith

/-- **some way to draw the plan attains the capacity**: the probability laws on the plans form a
compact set, on which the sum is continuous.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `M`: the menu (implicit), with `hM`: its laws are probability laws
* `c`: the worth of each plan

The result is such a way `p`, with the equation. -/
theorem exists_planCapacity {M : Menu Ω} (hM : M.Ok) (c : M.Opt → ℝ) :
    ∃ p, IsLaw p ∧ planCapacity M c = info M p + ∑ i, p i * c i := by
  have hcomp : IsCompact {p : M.Opt → ℝ | IsLaw p} := isCompact_stdSimplex ℝ M.Opt
  have hne : {p : M.Opt → ℝ | IsLaw p}.Nonempty := let ⟨p⟩ := exists_law M; ⟨p.1, p.2⟩
  have e : ∀ p ∈ {p : M.Opt → ℝ | IsLaw p}, info M p + ∑ i, p i * c i
      = ∑ i, p i * relEnt (M.law i) (fun _ => 1) - ∑ y, play M p y * Real.logb 2 (play M p y)
        + ∑ i, p i * c i := by
    intro p hp
    have := compensation hM hp.1 (q := fun _ => 1) fun i _ y h => absurd h one_ne_zero
    rw [this, relEnt]
    simp
  have hcont : ContinuousOn (fun p => info M p + ∑ i, p i * c i) {p : M.Opt → ℝ | IsLaw p} := by
    refine ContinuousOn.congr (Continuous.continuousOn ?_) e
    have hplay : ∀ y, Continuous fun p : M.Opt → ℝ => play M p y := fun y => by
      unfold play
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
    refine Continuous.add (Continuous.sub (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul continuous_const) (continuous_finsetSum _ fun y _ => ?_))
      (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const)
    have h := (Real.continuous_mul_log.comp (hplay y)).div_const (Real.log 2)
    exact h.congr fun p => by simp only [Function.comp, Real.logb, mul_div_assoc]
  obtain ⟨p, hp, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  have := exists_law M
  exact ⟨p, hp, le_antisymm (ciSup_le fun p' => hmax p'.2) (le_planCapacity hM c hp)⟩

/-- **near a best way to draw the plan no plan stands out by more than the capacity.** For if one
did, a little more weight for it would give more.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hp`, `h0`, `h1`: `M.Ok`; `GoalFree.IsLaw p`; `0 < t`; `t < 1`
* `hE`: `GoalFree.planCapacity M c = GoalFree.info M p + ∑ i, p i * c i`
* `M`: the menu (implicit), with `hM`: its laws are probability laws
* `c`: the worth of each plan (implicit)
* `p`: the chance with which each plan is drawn (implicit), with `hp`: a probability law, `hE`: it
  attains the capacity
* `x`: the plan
* `t`: the weight by which the law of the outcome is moved towards the plan (implicit), with `h0`,
  `h1`: it lies strictly between 0 and 1

The result is the inequality. -/
theorem relEnt_shift_worth_le {M : Menu Ω} (hM : M.Ok) {c : M.Opt → ℝ} {p : M.Opt → ℝ}
    (hp : IsLaw p) (hE : planCapacity M c = info M p + ∑ i, p i * c i) (x : M.Opt) {t : ℝ}
    (h0 : 0 < t) (h1 : t < 1) :
    relEnt (M.law x) (fun y => (1 - t) * play M p y + t * M.law x y) + c x ≤ planCapacity M c := by
  classical
  have hp' := shift_law hp x h0.le h1.le
  have h2 := le_planCapacity hM c hp'
  have hq' := play_law hM hp'
  have hcov : Covers (play M fun i => (1 - t) * p i + if i = x then t else 0) (play M p) := by
    intro y hy
    rw [play_shift] at hy
    have a1 := mul_nonneg (sub_pos.2 h1).le ((play_law hM hp).1 y)
    have a2 := mul_nonneg h0.le ((hM x).1 y)
    have : (1 - t) * play M p y = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (sub_pos.2 h1).ne'
  have h4 := compensation hM hp.1 (q := play M fun i => (1 - t) * p i + if i = x then t else 0)
    fun i hi y hy => play_covers hM hp.1 hi y (hcov y hy)
  have h5 := relEnt_nonneg (play_law hM hp) hq' hcov
  have h3 : info M (fun i => (1 - t) * p i + if i = x then t else 0)
      = (1 - t) * ∑ i, p i * relEnt (M.law i)
          (play M fun i => (1 - t) * p i + if i = x then t else 0)
        + t * relEnt (M.law x) (play M fun i => (1 - t) * p i + if i = x then t else 0) := by
    simp only [info, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]
  have h3' : ∑ i, ((1 - t) * p i + if i = x then t else 0) * c i
      = (1 - t) * ∑ i, p i * c i + t * c x := by
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]
  rw [play_shift] at h3 h4 h5
  have h6 := mul_nonneg (sub_pos.2 h1).le h5
  have h7 : t * (relEnt (M.law x) (fun y => (1 - t) * play M p y + t * M.law x y) + c x)
      ≤ t * planCapacity M c := by
    rw [h3, h3', h4] at h2
    rw [hE] at h2 ⊢
    linarith
  exact le_of_mul_le_mul_left h7 h0

/-- **the centre**: there is a law on the outcomes for which relative entropy and worth add up to at
most the capacity, for every plan. It is the law of the outcome under a best way to draw the plan;
the bound comes from `relEnt_shift_worth_le`, with the weight going to 0.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `M`: the menu (implicit), with `hM`: its laws are probability laws
* `c`: the worth of each plan

The result is such a law `q`: it is a probability law, it covers every plan, and the inequality
holds for every plan. -/
theorem exists_planCenter {M : Menu Ω} (hM : M.Ok) (c : M.Opt → ℝ) :
    ∃ q, IsLaw q ∧ (∀ i, Covers q (M.law i)) ∧
      ∀ i, relEnt (M.law i) q + c i ≤ planCapacity M c := by
  classical
  obtain ⟨p, hp, hE⟩ := exists_planCapacity hM c
  have hq := play_law hM hp
  have l2 := log_two_pos
  have hcov : ∀ i, Covers (play M p) (M.law i) := by
    intro x y0 hy0
    by_contra ha
    have ha' : 0 < M.law x y0 := lt_of_le_of_ne ((hM x).1 y0) (Ne.symm ha)
    set K := max (planCapacity M c - c x) 0 with hK
    have hK0 : 0 ≤ K := le_max_right _ _
    set s := (K + 1 / Real.log 2 + 1) / M.law x y0 with hs
    have hs0 : 0 < s := by positivity
    have t0 : (0 : ℝ) < 2 ^ (-s) := by positivity
    have t1 : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have h := relEnt_shift_worth_le hM hp hE x t0 t1
    have h' : relEnt (M.law x) (fun y => (1 - (2 : ℝ) ^ (-s)) * play M p y + 2 ^ (-s) * M.law x y)
        ≤ K := (le_sub_iff_add_le.2 h).trans (le_max_left _ _)
    rw [relEnt, ← Finset.add_sum_erase _ _ (Finset.mem_univ y0)] at h'
    have e0 : M.law x y0 * Real.logb 2 (M.law x y0
        / ((1 - (2 : ℝ) ^ (-s)) * play M p y0 + 2 ^ (-s) * M.law x y0)) = M.law x y0 * s := by
      rw [hy0, mul_zero, zero_add, div_mul_cancel_right₀ ha, ← Real.rpow_neg two_pos.le, neg_neg,
        Real.logb_rpow two_pos (by norm_num)]
    have e1 : -(1 / Real.log 2) ≤ ∑ y ∈ Finset.univ.erase y0, M.law x y * Real.logb 2 (M.law x y
        / ((1 - (2 : ℝ) ^ (-s)) * play M p y + 2 ^ (-s) * M.law x y)) := by
      have b0 : ∀ y, 0 ≤ (1 - (2 : ℝ) ^ (-s)) * play M p y + 2 ^ (-s) * M.law x y := fun y =>
        add_nonneg (mul_nonneg (sub_pos.2 t1).le (hq.1 y)) (mul_nonneg t0.le ((hM x).1 y))
      have b1 : ∑ y ∈ Finset.univ.erase y0,
          -(((1 - (2 : ℝ) ^ (-s)) * play M p y + 2 ^ (-s) * M.law x y) / Real.log 2)
          ≤ ∑ y ∈ Finset.univ.erase y0, M.law x y * Real.logb 2 (M.law x y
        / ((1 - (2 : ℝ) ^ (-s)) * play M p y + 2 ^ (-s) * M.law x y)) :=
        Finset.sum_le_sum fun y _ => by
          have := tangent ((hM x).1 y) (b0 y) (r := 1) (fun h => by
            have a1 := mul_nonneg (sub_pos.2 t1).le (hq.1 y)
            have a2 := mul_nonneg t0.le ((hM x).1 y)
            have : (2 : ℝ) ^ (-s) * M.law x y = 0 := by linarith
            exact (mul_eq_zero.1 this).resolve_left t0.ne') one_pos
          rw [Real.logb_one, mul_zero, zero_add, mul_one, sub_div] at this
          have a3 := div_nonneg ((hM x).1 y) l2.le
          linarith
      have b2 : ∑ y ∈ Finset.univ.erase y0,
          ((1 - (2 : ℝ) ^ (-s)) * play M p y + 2 ^ (-s) * M.law x y) / Real.log 2
          ≤ 1 / Real.log 2 := by
        rw [← Finset.sum_div]
        refine div_le_div_of_nonneg_right ?_ l2.le
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset y0 Finset.univ)
          fun y _ _ => b0 y).trans (le_of_eq ?_)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq.2, (hM x).2]
        ring
      rw [Finset.sum_neg_distrib] at b1
      linarith
    rw [e0, hs, mul_div_cancel₀ _ ha] at h'
    linarith
  refine ⟨play M p, hq, hcov, fun x => ?_⟩
  have lim : Filter.Tendsto
      (fun t : ℝ => relEnt (M.law x) (fun y => (1 - t) * play M p y + t * M.law x y) + c x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (relEnt (M.law x) (play M p) + c x)) := by
    refine Filter.Tendsto.add_const _ (tendsto_finsetSum _ fun y _ => ?_)
    by_cases hy : M.law x y = 0
    · simp [hy]
    have hy' : play M p y ≠ 0 := fun h => hy (hcov x y h)
    have c : ContinuousAt (fun t : ℝ => M.law x y
        * Real.logb 2 (M.law x y / ((1 - t) * play M p y + t * M.law x y))) 0 := by
      have c1 : ContinuousAt (fun t : ℝ => (1 - t) * play M p y + t * M.law x y) 0 := by fun_prop
      have c2 : (fun t : ℝ => (1 - t) * play M p y + t * M.law x y) 0 ≠ 0 := by simpa using hy'
      have c3 : ContinuousAt (fun t : ℝ => M.law x y / ((1 - t) * play M p y + t * M.law x y)) 0 :=
        continuousAt_const.div c1 c2
      exact continuousAt_const.mul ((c3.log (div_ne_zero hy c2)).div_const _)
    have := c.tendsto
    simp only [sub_zero, one_mul, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  exact relEnt_shift_worth_le hM hp hE x ht.1 ht.2

/-- some plan reaches some outcome.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `M`: the menu (implicit), with `hM`: its laws are probability laws

The result is such a plan and such an outcome. -/
theorem exists_reached {M : Menu Ω} (hM : M.Ok) : ∃ i y, 0 < M.law i y := by
  obtain ⟨i⟩ := M.ne
  by_contra h
  push Not at h
  have h1 := (hM i).2
  have h2 := Finset.sum_nonpos fun y (_ : y ∈ Finset.univ) => h i y
  linarith

/-- **the bound by the best plan for each outcome.** Compare each plan with the law proportional to
`v_y^(1−ζ) (max_i W_i(y))^ζ 2^(e_y)`: in the sum of relative entropy and worth all terms cancel but
`ζ log₂ (W_i(y) / max_i W_i(y))`, which is at most 0, and the logarithm of the total.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hv`, `hζ`: `M.Ok`; `∀ (y : Ω), 0 < v y`; `0 ≤ ζ`
* `M`: the menu (implicit), with `hM`: its laws are probability laws
* `v`: the volume of each outcome (implicit), with `hv`: positive
* `ζ`: the exponent (implicit), with `hζ`: not negative
* `e`: a bonus on the outcome, in bits

The result is the inequality. -/
theorem planCapacity_le_logb {M : Menu Ω} (hM : M.Ok) {v : Ω → ℝ} (hv : ∀ y, 0 < v y) {ζ : ℝ}
    (hζ : 0 ≤ ζ) (e : Ω → ℝ) :
    planCapacity M (fun i => (ζ - 1) * relEnt (M.law i) v + ∑ y, M.law i y * e y)
      ≤ Real.logb 2 (∑ y, v y ^ (1 - ζ) * M.reach y ^ ζ * 2 ^ e y) := by
  set w : Ω → ℝ := fun y => v y ^ (1 - ζ) * M.reach y ^ ζ * 2 ^ e y with hw
  have w0 : ∀ y, 0 ≤ w y := fun y => mul_nonneg (mul_nonneg (Real.rpow_nonneg (hv y).le _)
    (Real.rpow_nonneg (Menu.reach_nonneg hM y) _)) (Real.rpow_nonneg two_pos.le _)
  have m0 : ∀ i y, M.law i y ≠ 0 → 0 < M.reach y := fun i y h =>
    lt_of_lt_of_le (lt_of_le_of_ne ((hM i).1 y) (Ne.symm h)) (M.le_reach y i)
  have wpos : ∀ i y, M.law i y ≠ 0 → 0 < w y := fun i y h => mul_pos (mul_pos
    (Real.rpow_pos_of_pos (hv y) _) (Real.rpow_pos_of_pos (m0 i y h) _))
    (Real.rpow_pos_of_pos two_pos _)
  have hV : 0 < ∑ y, w y := by
    obtain ⟨i, y, hy⟩ := exists_reached hM
    exact Finset.sum_pos' (fun y _ => w0 y) ⟨y, Finset.mem_univ y, wpos i y hy.ne'⟩
  refine planCapacity_le hM (q := fun y => w y / ∑ y, w y)
    ⟨fun y => div_nonneg (w0 y) hV.le, by rw [← Finset.sum_div, div_self hV.ne']⟩
    (fun i y hy => ?_) fun i => ?_
  · by_contra h
    exact (div_pos (wpos i y h) hV).ne' hy
  · have key : ∀ y, M.law i y * Real.logb 2 (M.law i y / (w y / ∑ y, w y))
        + ((ζ - 1) * (M.law i y * Real.logb 2 (M.law i y / v y)) + M.law i y * e y)
        ≤ M.law i y * Real.logb 2 (∑ y, w y) := fun y => by
      by_cases h : M.law i y = 0
      · simp [h]
      have hW : 0 < M.law i y := lt_of_le_of_ne ((hM i).1 y) (Ne.symm h)
      have hm := m0 i y h
      have e1 : Real.logb 2 (w y) = (1 - ζ) * Real.logb 2 (v y) + ζ * Real.logb 2 (M.reach y)
          + e y := by
        rw [hw]
        simp only
        rw [Real.logb_mul (by have := hv y; positivity) (by positivity),
          Real.logb_mul (by have := hv y; positivity) (by positivity),
          Real.logb_rpow_eq_mul_logb_of_pos (hv y), Real.logb_rpow_eq_mul_logb_of_pos hm,
          Real.logb_rpow two_pos (by norm_num)]
      have e2 : Real.logb 2 (M.law i y) ≤ Real.logb 2 (M.reach y) :=
        Real.logb_le_logb_of_le one_lt_two hW (M.le_reach y i)
      rw [Real.logb_div hW.ne' (div_pos (wpos i y h) hV).ne', Real.logb_div (wpos i y h).ne' hV.ne',
        Real.logb_div hW.ne' (hv y).ne', e1]
      have e3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 hζ) hW.le
      linarith
    have := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => key y
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      (hM i).2, one_mul] at this
    exact this

end GoalFree

end SafeAgents
