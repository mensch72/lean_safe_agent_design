import Trial.GoalFree.PlanCapacity
import Trial.GoalFree.Differences

/-!
# The entropy-regularised version of Klyubin's empowerment (trial, for review)

Klyubin's empowerment counts a plan for what it tells about itself through the outcome. The
entropy-regularised version subtracts `ζ − 1` times the residual entropy, that is, the mean entropy
of the outcome once the plan is known:

`E^ζ = max_p (I(p) − (ζ − 1) ∑_i p_i H(W_i))`, over all laws `p` by which the plan `i` is drawn.

* `regKlyubinEmpowerment ζ M`: this number for a menu `M`. It treats all outcomes alike.
* `regKlyubin ζ r S`: the same for a situation, with volumes and delays. The entropy of a plan is
  taken relative to the volumes, `−∑_y W_i(y) log₂ (W_i(y) / v_y)`. So the value stays if an outcome
  is split into parts that share its volume and its chances in the same proportion
  (`RegularisedAxioms.lean`). The mean delay is charged with `ζ r log₂ e` bits for each unit of
  time. With all volumes 1 and all delays 0 it is the first one (`regKlyubin_unit`); with `ζ = 1`,
  `r = 0` it is Klyubin's empowerment (`regKlyubin_one`).
* **`regKlyubinEmpowerment_le`: `E^ζ ≤ log₂ ∑_y (max_i W_i(y))^ζ` for every `ζ ≥ 0`**, not only for
  `ζ = 1`. The right side is the individual power of a person who can aim at each single outcome,
  before it is divided by `ζ`.
* **`regKlyubin_le`: `regKlyubin ζ r S ≤ ζ · power ζ r S`** for every situation, `ζ > 0` and real
  `r`.
* `regKlyubinEmpowerment_ge`, `logb_sum_reach_le`: with `k` outcomes and `ζ ≥ 1` both numbers lie
  between `−(ζ − 1) log₂ k` and `log₂ k`; `regKlyubinEmpowerment_even`, `logb_sum_reach_even` and
  `regKlyubinEmpowerment_pickOne`, `logb_sum_reach_pickOne`: both ends are attained by both.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `bitsEntropy`, `regKlyubinEmpowerment`, `planWorth`, `regKlyubin`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {Ω : Type} [Fintype Ω]

/-! ### The definitions -/

/-- **The entropy of a law**, in bits: `−∑_y p_y log₂ p_y`.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `p`: the law

The result is a real, in bits. -/
noncomputable def bitsEntropy (p : Ω → ℝ) : ℝ := -∑ y, p y * Real.logb 2 (p y)

/-- **The entropy-regularised version of Klyubin's empowerment, for a menu**: the greatest value of
the mutual information between plan and outcome minus `ζ − 1` times the residual entropy, that is,
the mean entropy of the outcome given the plan; over all ways to draw the plan at random.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `ζ`: the number that sets the weight of the penalty; with `ζ = 1` there is none
* `M`: the menu

The result is a real, in bits. -/
noncomputable def regKlyubinEmpowerment (ζ : ℝ) (M : Menu Ω) : ℝ :=
  ⨆ p : {p : M.Opt → ℝ // IsLaw p}, (info M p.1 - (ζ - 1) * ∑ i, p.1 i * bitsEntropy (M.law i))

/-- **The worth of a plan**: `ζ − 1` times the relative entropy of its law to the volumes, which is
large if the plan leaves little to chance, minus `ζ r log₂ e` times its mean delay.

* `ζ`: the exponent of the matching individual power `power ζ r`
* `r`: its rate of time
* `S`: the situation
* `i`: the plan

The result is a real, in bits. -/
noncomputable def planWorth (ζ r : ℝ) (S : Situation) (i : S.menu.Opt) : ℝ :=
  (ζ - 1) * relEnt (S.menu.law i) S.vol
    + ∑ y, S.menu.law i y * (-(ζ * r / Real.log 2) * S.delay y)

/-- **The entropy-regularised version of Klyubin's empowerment, for a situation** with volumes and
delays: the greatest sum of the mutual information between plan and outcome and the mean worth of
the plan.

* `ζ`: the exponent of the matching individual power; the residual entropy counts `ζ − 1` times
* `r`: the rate of time
* `S`: the situation

The result is a real, in bits. -/
noncomputable def regKlyubin (ζ r : ℝ) (S : Situation) : ℝ :=
  planCapacity S.menu (planWorth ζ r S)

/-! ### How the two versions and Klyubin's empowerment belong together -/

/-- **with all volumes 1 and all delays 0 the version for situations is the one for menus.**

* `hv`, `hd`: `∀ (y : S.Out), S.vol y = 1`; `∀ (y : S.Out), S.delay y = 0`
* `ζ`, `r`: the two numbers of the metric
* `S`: the situation (implicit), with `hv`: all volumes are 1, `hd`: all delays are 0

The result is the equation. -/
theorem regKlyubin_unit (ζ r : ℝ) {S : Situation} (hv : ∀ y, S.vol y = 1)
    (hd : ∀ y, S.delay y = 0) : regKlyubin ζ r S = regKlyubinEmpowerment ζ S.menu := by
  have h : ∀ i, planWorth ζ r S i = -(ζ - 1) * bitsEntropy (S.menu.law i) := fun i => by
    simp only [planWorth, relEnt, bitsEntropy, hv, hd, div_one, mul_zero, Finset.sum_const_zero,
      add_zero, neg_mul_neg]
  simp only [regKlyubin, planCapacity, regKlyubinEmpowerment, h]
  refine congrArg iSup (funext fun p => ?_)
  have h1 : ∑ i, p.1 i * (-(ζ - 1) * bitsEntropy (S.menu.law i))
      = -((ζ - 1) * ∑ i, p.1 i * bitsEntropy (S.menu.law i)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  exact (sub_eq_add_neg _ _).symm

/-- the menu version is the capacity with minus `ζ − 1` times the entropy as the worth of a plan,
and also the version for situations with volumes 1 and delays 0.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `ζ`: the number of the metric
* `M`: the menu

The result is the equation. -/
theorem regKlyubinEmpowerment_eq (ζ : ℝ) (M : Menu Ω) :
    regKlyubinEmpowerment ζ M = regKlyubin ζ 0 ⟨Ω, M, fun _ => 1, fun _ => 0⟩ :=
  (regKlyubin_unit ζ 0 (S := ⟨Ω, M, fun _ => 1, fun _ => 0⟩) (fun _ => rfl) fun _ => rfl).symm

/-- **with `ζ = 1` and `r = 0` the regularised version is Klyubin's empowerment.**

* `S`: the situation

The result is the equation. -/
theorem regKlyubin_one (S : Situation) : regKlyubin 1 0 S = klyubin S := by
  have h : planWorth 1 0 S = fun _ => 0 := funext fun i => by simp [planWorth]
  rw [regKlyubin, h, planCapacity_zero]
  rfl

/-- with `ζ = 1` the menu version is Klyubin's empowerment too.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `M`: the menu

The result is the equation. -/
theorem regKlyubinEmpowerment_one (M : Menu Ω) :
    regKlyubinEmpowerment 1 M = klyubinEmpowerment M := by
  rw [regKlyubinEmpowerment_eq, regKlyubin_one]
  rfl

/-! ### The individual power is an upper bound -/

/-- **The entropy-regularised version of Klyubin's empowerment is at most `ζ` times the individual
power**, in every situation: with volumes, delays and any number of plans.

* `hζ`, `hS`: `0 < ζ`; `S.Ok`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the rate of time, any real
* `S`: the situation (implicit), with `hS`: its laws

The result is the inequality. -/
theorem regKlyubin_le {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {S : Situation} (hS : S.Ok) :
    regKlyubin ζ r S ≤ ζ * power ζ r S := by
  have h := planCapacity_le_logb hS.menu hS.vol hζ.le fun y => -(ζ * r / Real.log 2) * S.delay y
  have e : (∑ y, S.vol y ^ (1 - ζ) * S.menu.reach y ^ ζ
      * (2 : ℝ) ^ (-(ζ * r / Real.log 2) * S.delay y)) = value ζ r S := by
    refine Finset.sum_congr rfl fun y _ => ?_
    have h2 : (2 : ℝ) ^ (-(ζ * r / Real.log 2) * S.delay y)
        = Real.exp (-(r * S.delay y)) ^ ζ := by
      rw [Real.rpow_def_of_pos two_pos, ← Real.exp_mul]
      congr 1
      have := log_two_pos.ne'
      field_simp
    rw [h2, mul_assoc, ← Real.mul_rpow (Menu.reach_nonneg hS.menu y) (Real.exp_nonneg _),
      mul_comm (S.menu.reach y)]
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  rw [power, ← mul_assoc, mul_one_div_cancel hζ.ne', one_mul]

/-- **`E^ζ ≤ log₂ ∑_y (max_i W_i(y))^ζ`, for every `ζ ≥ 0`.** On the left the greatest value of
mutual information minus `ζ − 1` times the residual entropy; on the right the individual power, not
divided by `ζ`, of a person whose goals are the single outcomes and who always takes the best plan.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hM`: `0 ≤ ζ`; `M.Ok`
* `ζ`: the number of the metric (implicit), with `hζ`: not negative
* `M`: the menu (implicit), with `hM`: its laws are probability laws

The result is the inequality. -/
theorem regKlyubinEmpowerment_le {ζ : ℝ} (hζ : 0 ≤ ζ) {M : Menu Ω} (hM : M.Ok) :
    regKlyubinEmpowerment ζ M ≤ Real.logb 2 (∑ y, M.reach y ^ ζ) := by
  have h := planCapacity_le_logb hM (v := fun _ => 1) (fun _ => one_pos) hζ fun _ => 0
  simp only [Real.one_rpow, one_mul, Real.rpow_zero, mul_one] at h
  refine (le_of_eq ?_).trans h
  rw [regKlyubinEmpowerment_eq, regKlyubin]
  congr 1
  funext i
  simp [planWorth]

/-! ### The common range -/

/-- the entropy of a law on `k` outcomes is at most `log₂ k`.

* `Ω`: the outcomes, finitely many (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hp`: `GoalFree.IsLaw p`
* `p`: the law (implicit), with `hp`: a probability law

The result is the inequality. -/
theorem bitsEntropy_le {p : Ω → ℝ} (hp : IsLaw p) :
    bitsEntropy p ≤ Real.logb 2 (Fintype.card Ω) := by
  have hne : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hp.2
    simp at this
  have hk : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have h := relEnt_nonneg hp (q := fun _ => (Fintype.card Ω : ℝ)⁻¹ * 1)
    ⟨fun _ => by positivity, by simp [Finset.card_univ, hk.ne']⟩ fun y hy =>
      absurd hy (by positivity)
  rw [relEnt_share hp.2 (fun y hy => absurd hy one_ne_zero) (inv_ne_zero hk.ne'),
    Real.logb_inv] at h
  simp only [relEnt, div_one] at h
  rw [bitsEntropy]
  linarith

/-- the entropy of a probability law is not negative.

* `Ω`: the outcomes, finitely many (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hp`: `GoalFree.IsLaw p`
* `p`: the law (implicit), with `hp`: a probability law

The result is the inequality. -/
theorem bitsEntropy_nonneg {p : Ω → ℝ} (hp : IsLaw p) : 0 ≤ bitsEntropy p := by
  rw [bitsEntropy, neg_nonneg]
  refine Finset.sum_nonpos fun y _ => mul_nonpos_of_nonneg_of_nonpos (hp.1 y) ?_
  refine Real.logb_nonpos one_lt_two (hp.1 y) ?_
  rw [← hp.2]
  exact Finset.single_le_sum (fun y _ => hp.1 y) (Finset.mem_univ y)

/-- **the lower end of the range**: with `k` outcomes and `ζ ≥ 1` the regularised version is at
least `−(ζ − 1) log₂ k`, and so is the individual power, by `regKlyubinEmpowerment_le`.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hM`: `1 ≤ ζ`; `M.Ok`
* `ζ`: the number of the metric (implicit), with `hζ`: at least 1
* `M`: the menu (implicit), with `hM`: its laws are probability laws

The result is the inequality. -/
theorem regKlyubinEmpowerment_ge {ζ : ℝ} (hζ : 1 ≤ ζ) {M : Menu Ω} (hM : M.Ok) :
    -((ζ - 1) * Real.logb 2 (Fintype.card Ω)) ≤ regKlyubinEmpowerment ζ M := by
  obtain ⟨p, hp⟩ := exists_law M
  rw [regKlyubinEmpowerment_eq, regKlyubin]
  refine le_trans ?_ (le_planCapacity hM _ hp)
  have h0 := info_nonneg hM hp
  have h1 : ∑ i, p i * -((ζ - 1) * Real.logb 2 (Fintype.card Ω))
      ≤ ∑ i, p i * planWorth ζ 0 ⟨Ω, M, fun _ => 1, fun _ => 0⟩ i :=
    Finset.sum_le_sum fun i _ => by
      refine mul_le_mul_of_nonneg_left ?_ (hp.1 i)
      have := mul_le_mul_of_nonneg_left (bitsEntropy_le (hM i)) (sub_nonneg.2 hζ)
      simp only [planWorth, relEnt, div_one, mul_zero, Finset.sum_const_zero, add_zero]
      rw [bitsEntropy] at this
      linarith
  rw [← Finset.sum_mul, hp.2, one_mul] at h1
  linarith

/-- **the upper end of the range**: with `k` outcomes and `ζ ≥ 0` the individual power, not divided
by `ζ`, is at most `log₂ k`; so the regularised version is too, by `regKlyubinEmpowerment_le`.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hM`: `0 ≤ ζ`; `M.Ok`
* `ζ`: the exponent (implicit), with `hζ`: not negative
* `M`: the menu (implicit), with `hM`: its laws are probability laws

The result is the inequality. -/
theorem logb_sum_reach_le {ζ : ℝ} (hζ : 0 ≤ ζ) {M : Menu Ω} (hM : M.Ok) :
    Real.logb 2 (∑ y, M.reach y ^ ζ) ≤ Real.logb 2 (Fintype.card Ω) := by
  have h1 : ∑ y, M.reach y ^ ζ ≤ Fintype.card Ω := by
    calc ∑ y, M.reach y ^ ζ ≤ ∑ _ : Ω, (1 : ℝ) := Finset.sum_le_sum fun y _ =>
          Real.rpow_le_one (Menu.reach_nonneg hM y) (Menu.reach_le_one hM y) hζ
      _ = Fintype.card Ω := by simp
  obtain ⟨i, y, hy⟩ := exists_reached hM
  refine Real.logb_le_logb_of_le one_lt_two (Finset.sum_pos' (fun y _ =>
    Real.rpow_nonneg (Menu.reach_nonneg hM y) _) ⟨y, Finset.mem_univ y,
      Real.rpow_pos_of_pos (hy.trans_le (M.le_reach y i)) _⟩) h1

/-- **the lower end is attained by the individual power**, not divided by `ζ`: a single plan that
leaves everything to an even lot has `−(ζ − 1) log₂ k`.

* `[Fintype Ω]`, `[Nonempty Ω]`: `Ω` is finite; `Ω` is not empty
* `ζ`: the exponent, any real
* `Ω`: the outcomes, finitely many and at least one

The result is the equation. -/
theorem logb_sum_reach_even (ζ : ℝ) (Ω : Type) [Fintype Ω] [Nonempty Ω] :
    Real.logb 2 (∑ y, (Menu.single fun _ : Ω => 1 / (Fintype.card Ω : ℝ)).reach y ^ ζ)
      = -((ζ - 1) * Real.logb 2 (Fintype.card Ω)) := by
  have hk : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ∀ y : Ω, (Menu.single fun _ : Ω => 1 / (Fintype.card Ω : ℝ)).reach y
      = 1 / (Fintype.card Ω : ℝ) := fun y =>
    le_antisymm (Menu.reach_le fun _ => le_rfl)
      ((Menu.single fun _ : Ω => 1 / (Fintype.card Ω : ℝ)).le_reach y ())
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.logb_mul hk.ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity), one_div, Real.logb_inv]
  ring

/-- **the lower end is attained by the regularised version too**, for the same menu.

* `[Fintype Ω]`, `[Nonempty Ω]`: `Ω` is finite; `Ω` is not empty
* `hζ`: `1 ≤ ζ`
* `ζ`: the number of the metric (implicit), with `hζ`: at least 1
* `Ω`: the outcomes, finitely many and at least one

The result is the equation. -/
theorem regKlyubinEmpowerment_even {ζ : ℝ} (hζ : 1 ≤ ζ) (Ω : Type) [Fintype Ω] [Nonempty Ω] :
    regKlyubinEmpowerment ζ (Menu.single fun _ : Ω => 1 / (Fintype.card Ω : ℝ))
      = -((ζ - 1) * Real.logb 2 (Fintype.card Ω)) := by
  have hM : (Menu.single fun _ : Ω => 1 / (Fintype.card Ω : ℝ)).Ok :=
    Menu.ok_single (fun _ => by positivity) (by simp)
  exact le_antisymm ((regKlyubinEmpowerment_le (zero_le_one.trans hζ) hM).trans
    (logb_sum_reach_even ζ Ω).le) (regKlyubinEmpowerment_ge hζ hM)

/-- **the upper end is attained by the regularised version**: the free choice among `k` sure
outcomes has `log₂ k`.

* `[Fintype B]`, `[Nonempty B]`: `B` is finite; `B` is not empty
* `hζ`: `0 ≤ ζ`
* `ζ`: the number of the metric (implicit), with `hζ`: not negative
* `B`: the outcomes, finitely many and at least one

The result is the equation. -/
theorem regKlyubinEmpowerment_pickOne {ζ : ℝ} (hζ : 0 ≤ ζ) (B : Type) [Fintype B] [Nonempty B] :
    regKlyubinEmpowerment ζ (pickOne B) = Real.logb 2 (Fintype.card B) := by
  have hM : (pickOne B).Ok := (ok_freeChoice B).menu
  refine le_antisymm ((regKlyubinEmpowerment_le hζ hM).trans (logb_sum_reach_le hζ hM)) ?_
  have h0 : ∀ i, bitsEntropy ((pickOne B).law i) = 0 := fun i => by
    rw [bitsEntropy, neg_eq_zero]
    refine Finset.sum_eq_zero fun y _ => ?_
    have h2 : (pickOne B).law i y = 0 ∨ (pickOne B).law i y = 1 := by
      classical
      by_cases h : y = i
      · exact Or.inr (ite_eq_left h)
      · exact Or.inl (ite_eq_right h)
    rcases h2 with h2 | h2 <;> simp [h2]
  have h1 : regKlyubinEmpowerment ζ (pickOne B) = klyubinEmpowerment (pickOne B) := by
    simp only [regKlyubinEmpowerment, h0, mul_zero, Finset.sum_const_zero, sub_zero]
    rfl
  rw [h1]
  exact (klyubin_freeChoice B).ge

/-- **the upper end is attained by the individual power**, not divided by `ζ`, for the same menu.

* `[Fintype B]`, `[Nonempty B]`: `B` is finite; `B` is not empty
* `hζ`: `0 ≤ ζ`
* `ζ`: the exponent (implicit), with `hζ`: not negative
* `B`: the outcomes, finitely many and at least one

The result is the equation. -/
theorem logb_sum_reach_pickOne {ζ : ℝ} (hζ : 0 ≤ ζ) (B : Type) [Fintype B] [Nonempty B] :
    Real.logb 2 (∑ y, (pickOne B).reach y ^ ζ) = Real.logb 2 (Fintype.card B) :=
  le_antisymm (logb_sum_reach_le hζ (ok_freeChoice B).menu)
    ((regKlyubinEmpowerment_pickOne hζ B).ge.trans
      (regKlyubinEmpowerment_le hζ (ok_freeChoice B).menu))

end GoalFree

end SafeAgents
