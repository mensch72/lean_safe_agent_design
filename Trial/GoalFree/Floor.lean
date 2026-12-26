import Trial.GoalFree.Guess
import Trial.GoalFree.RegularisedLots

/-!
# How far `regKlyubin ζ r` and `ζ` times the individual power can be apart (trial, for review)

`regKlyubin_le` (`Regularised.lean`) says that the regularised version is at most `ζ` times the
individual power. This file bounds the difference from the other side, by the chance to miss.

* `regKlyubinEmpowerment_between`: For a menu with `N` outcomes and `V = ∑_y (max_a P(y | a))^ζ`:
  `log₂ N − ζ f(min(1 − V/N, 1 − 1/N)) ≤ E^ζ ≤ log₂ V`.
* `regKlyubinEmpowerment_aim`: With the mean chance to miss, `1 − (∑_y max_a P(y | a))/N`, in the
  place of `1 − V/N` the lower bound (`le_regKlyubinEmpowerment`) is attained: with a plan for each
  outcome that hits it with the chance `1 − x` and misses it evenly, `E^ζ = log₂ N − ζ f(x)`.
* `sub_regKlyubin_le`: For a situation with volumes and delays the regularised version is less than
  `ζ` times the individual power by at most `ζ f(e) + e Δ`.
* `floor_le_regKlyubin`: The lower bound behind it, `log₂ U − ζ f(e) − e Δ`.

Here `f` is Fano's function for `N` things (`fanoBits`), and `e` is the mean chance to miss
(`missed`) if every outcome is a goal and is pursued with the plan that is the surest for it. `U` is
the sum of the weights `v_y^(1−ζ) e^(−ζ r d_y)` of the outcomes, and `Δ` the greatest difference
between the logarithms of two weights. For `ζ = 1` the first item is the floor that Ruiz-Serra,
Gavenčiak and Heitzig (2026, arXiv:2611.07247, Theorem 4.1) have for Klyubin's empowerment, in the
case that every outcome is a goal and each is pursued as well as possible.

**The proof.** To draw an outcome as the goal, and then the surest plan for it, is one way to draw a
plan. The outcome predicts the goal as well as Fano's inequality says, which costs `f(e)`. The goal
predicts the outcome as well, by the same estimate, which costs `(ζ − 1) f(e)`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `outWeight`, `missed`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {Ω G : Type} [Fintype Ω] [Fintype G]

/-! ### The weight of an outcome, and the chance to miss -/

/-- **The weight of an outcome** in the count of `power ζ r`: `v_y^(1−ζ) e^(−ζ r d_y)`.

* `ζ`, `r`: the exponent and the rate of time
* `S`: the situation
* `y`: the outcome

The result is a real. -/
noncomputable def outWeight (ζ r : ℝ) (S : Situation) (y : S.Out) : ℝ :=
  S.vol y ^ (1 - ζ) * Real.exp (-(r * S.delay y)) ^ ζ

/-- **The mean chance to miss**: each outcome is a goal, drawn in proportion to its weight and
pursued with a plan that is the surest for it; the number is the chance that another outcome occurs.

* `ζ`, `r`: the exponent and the rate of time, which the weights read
* `S`: the situation

The result is a real. -/
noncomputable def missed (ζ r : ℝ) (S : Situation) : ℝ :=
  1 - (∑ y, outWeight ζ r S y * S.menu.reach y) / ∑ y, outWeight ζ r S y

/-- the weights are positive.

* `hS`: `S.Ok`
* `ζ`, `r`: the exponent and the rate of time
* `S`: the situation (implicit), with `hS`: it has its laws
* `y`: the outcome

The result is the inequality. -/
theorem outWeight_pos (ζ r : ℝ) {S : Situation} (hS : S.Ok) (y : S.Out) : 0 < outWeight ζ r S y :=
  mul_pos (Real.rpow_pos_of_pos (hS.vol y) _) (Real.rpow_pos_of_pos (Real.exp_pos _) _)

/-- the logarithm of a weight.

* `hS`: `S.Ok`
* `ζ`, `r`: the exponent and the rate of time
* `S`: the situation (implicit), with `hS`: it has its laws
* `y`: the outcome

The result is the equation. -/
theorem logb_outWeight (ζ r : ℝ) {S : Situation} (hS : S.Ok) (y : S.Out) :
    Real.logb 2 (outWeight ζ r S y)
      = (1 - ζ) * Real.logb 2 (S.vol y) + -(ζ * r / Real.log 2) * S.delay y := by
  unfold outWeight
  rw [Real.logb_mul (Real.rpow_pos_of_pos (hS.vol y) _).ne'
    (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne', Real.logb_rpow_eq_mul_logb_of_pos (hS.vol y),
    Real.logb_rpow_eq_mul_logb_of_pos (Real.exp_pos _)]
  simp only [Real.logb, Real.log_exp]
  ring

/-- the mean chance to miss is not negative and less than 1.

* `hS`: `S.Ok`
* `ζ`, `r`: the exponent and the rate of time (implicit)
* `S`: the situation (implicit), with `hS`: it has its laws

The result is the pair of inequalities. -/
theorem missed_mem {ζ r : ℝ} {S : Situation} (hS : S.Ok) :
    0 ≤ missed ζ r S ∧ missed ζ r S < 1 := by
  obtain ⟨i, y, hy⟩ := exists_reached hS.menu
  have hU : 0 < ∑ y, outWeight ζ r S y :=
    Finset.sum_pos (fun y _ => outWeight_pos ζ r hS y) ⟨y, Finset.mem_univ y⟩
  constructor
  · refine sub_nonneg.2 ((div_le_one hU).2 (Finset.sum_le_sum fun y _ => ?_))
    exact mul_le_of_le_one_right (outWeight_pos ζ r hS y).le (Menu.reach_le_one hS.menu y)
  · refine sub_lt_self _ (div_pos (Finset.sum_pos' (fun y _ => mul_nonneg
      (outWeight_pos ζ r hS y).le (Menu.reach_nonneg hS.menu y)) ⟨y, Finset.mem_univ y, ?_⟩) hU)
    exact mul_pos (outWeight_pos ζ r hS y) (hy.trans_le (S.menu.le_reach y i))

/-! ### The lower bound -/

/-- **The regularised version is large if every outcome can be brought about with a small chance to
miss it.** With `U` for the sum of the weights of the `N` outcomes and `e` for the mean chance to
miss, it is at least `log₂ U − ζ f(e) − e Δ`, with Fano's function `f` for `N` things and with `Δ`
for the greatest difference between the logarithms of two weights.

* `hζ`, `hS`, `hN`, `h0`: `1 ≤ ζ`; `S.Ok`; `2 ≤ Fintype.card S.Out`; `0 ≤ x`
* `h1`, `hx`: `x < 1`; `x = 0 → GoalFree.missed ζ r S = 0`
* `hΔ`: `∀ (y z : S.Out), Real.logb 2 (GoalFree.outWeight ζ r S y) - Real.logb 2 (GoalFree.outWeight
  ζ r S z) ≤ Δ`
* `ζ`: the exponent (implicit), with `hζ`: at least 1
* `r`: the rate of time
* `S`: the situation (implicit), with `hS`: it has its laws, `hN`: there are at least two outcomes
* `Δ`: a bound for the difference between the logarithms of two weights (implicit), with `hΔ`
* `x`: what the chance to miss is taken to be (implicit), with `h0`, `h1`: at least 0 and less than
  1, `hx`: it is 0 only if there is no chance to miss

The result is the inequality; `x = missed ζ r S` gives the greatest lower bound. -/
theorem floor_le_regKlyubin {ζ : ℝ} (hζ : 1 ≤ ζ) (r : ℝ) {S : Situation} (hS : S.Ok)
    (hN : 2 ≤ Fintype.card S.Out) {Δ : ℝ}
    (hΔ : ∀ y z, Real.logb 2 (outWeight ζ r S y) - Real.logb 2 (outWeight ζ r S z) ≤ Δ)
    {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (hx : x = 0 → missed ζ r S = 0) :
    Real.logb 2 (∑ y, outWeight ζ r S y)
      - ζ * crossBits (Fintype.card S.Out) (missed ζ r S) x - missed ζ r S * Δ
        ≤ regKlyubin ζ r S := by
  classical
  obtain ⟨i₀, y₀, hy₀⟩ := exists_reached hS.menu
  have hne : Nonempty S.Out := ⟨y₀⟩
  choose a ha using S.menu.exists_reach
  have hu := outWeight_pos ζ r hS
  have hU : 0 < ∑ y, outWeight ζ r S y := Finset.sum_pos (fun y _ => hu y) Finset.univ_nonempty
  have hp : IsLaw fun g => outWeight ζ r S g / ∑ y, outWeight ζ r S y :=
    ⟨fun g => (div_pos (hu g) hU).le, by rw [← Finset.sum_div]; exact div_self hU.ne'⟩
  have hQ : (Menu.mk S.Out fun g => S.menu.law (a g)).Ok := fun g => hS.menu (a g)
  have h2 := regKlyubin_morePlans (zero_le_one.trans hζ) r S.Out S.vol S.delay
    (Menu.mk S.Out fun g => S.menu.law (a g)) S.menu hS.vol hS.delay hQ hS.menu
    (Menu.Sub.within fun g => ⟨a g, rfl⟩)
  have h3 := le_planCapacity hQ
    (planWorth ζ r ⟨S.Out, Menu.mk S.Out fun g => S.menu.law (a g), S.vol, S.delay⟩) hp
  refine le_trans ?_ (h3.trans h2)
  have hA := fun g : S.Out => aim_law hN h0 h1.le g
  -- where the guess has no chance, the plan has none
  have hz : ∀ g y, S.menu.law (a g) y ≠ 0 → aim S.Out x g y ≠ 0 := fun g y hw => by
    unfold aim
    by_cases hy : y = g
    · rw [ite_eq_left hy]
      exact (sub_pos.2 h1).ne'
    rw [ite_eq_right hy]
    have hN' : (Fintype.card S.Out : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ Fintype.card S.Out := by exact_mod_cast hN
      linarith
    refine div_ne_zero (fun h => hw ?_) hN'
    have h4 := hx h
    unfold missed at h4
    rw [sub_eq_zero, eq_comm, div_eq_one_iff_eq hU.ne'] at h4
    have h5 := (Finset.sum_eq_sum_iff_of_le fun y _ => mul_le_of_le_one_right (hu y).le
      (Menu.reach_le_one hS.menu y)).1 h4 g (Finset.mem_univ g)
    have h6 : S.menu.law (a g) g = 1 := by
      rw [← ha g]
      exact (mul_eq_left₀ (hu g).ne').1 h5
    have h7 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {g, y})
      fun z _ _ => (hS.menu (a g)).1 z
    rw [Finset.sum_pair (Ne.symm hy), h6, (hS.menu (a g)).2] at h7
    exact le_antisymm (by linarith) ((hS.menu (a g)).1 y)
  have h4 := le_info hQ hp (q := fun y g => aim S.Out x g y) (fun y g => (hA g).1 y)
    (fun y => by simp only [aim_comm x _ y]; exact (hA y).2.le) fun g y _ hw => hz g y hw
  have h5 : ∀ g, ∑ y, S.menu.law (a g) y * Real.logb 2 (aim S.Out x g y / S.vol y)
      ≤ relEnt (S.menu.law (a g)) S.vol := fun g =>
    le_relEnt_of_guess (hS.menu (a g)) hS.vol (hA g).1 (hA g).2.le (hz g)
  -- one goal and one outcome
  have h6 : ∀ g y, S.menu.law (a g) y * (if y = g then ζ * Real.logb 2 (1 - x)
        else ζ * Real.logb 2 (x / (Fintype.card S.Out - 1)) - Δ)
      ≤ S.menu.law (a g) y * Real.logb 2 (aim S.Out x g y
            / (outWeight ζ r S g / ∑ y, outWeight ζ r S y))
        + (ζ - 1) * (S.menu.law (a g) y * Real.logb 2 (aim S.Out x g y / S.vol y))
        + S.menu.law (a g) y * (-(ζ * r / Real.log 2) * S.delay y)
        - S.menu.law (a g) y * Real.logb 2 (∑ y, outWeight ζ r S y) := fun g y => by
    by_cases hw : S.menu.law (a g) y = 0
    · rw [hw]
      simp
    have hA0 := hz g y hw
    rw [Real.logb_div hA0 (div_pos (hu g) hU).ne', Real.logb_div (hu g).ne' hU.ne',
      Real.logb_div hA0 (hS.vol y).ne']
    have h7 : (if y = g then ζ * Real.logb 2 (1 - x)
          else ζ * Real.logb 2 (x / (Fintype.card S.Out - 1)) - Δ)
        ≤ ζ * Real.logb 2 (aim S.Out x g y) + Real.logb 2 (outWeight ζ r S y)
          - Real.logb 2 (outWeight ζ r S g) := by
      unfold aim
      split_ifs with h
      · rw [h]
        linarith
      · linarith [hΔ g y]
    refine (mul_le_mul_of_nonneg_left h7 ((hS.menu (a g)).1 y)).trans (le_of_eq ?_)
    rw [logb_outWeight ζ r hS y]
    ring
  -- one goal
  have h9 : ∀ g, Real.logb 2 (∑ y, outWeight ζ r S y) + (S.menu.reach g * (ζ * Real.logb 2 (1 - x))
        + (1 - S.menu.reach g) * (ζ * Real.logb 2 (x / (Fintype.card S.Out - 1)) - Δ))
      ≤ ∑ y, S.menu.law (a g) y * Real.logb 2 (aim S.Out x g y
            / (outWeight ζ r S g / ∑ y, outWeight ζ r S y))
        + planWorth ζ r ⟨S.Out, Menu.mk S.Out fun g => S.menu.law (a g), S.vol, S.delay⟩ g :=
    fun g => by
      have h := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h6 g y
      rw [sum_hit (hS.menu (a g)).2 g, ← ha g] at h
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, (hS.menu (a g)).2, one_mul] at h
      have h' := mul_le_mul_of_nonneg_left (h5 g) (sub_nonneg.2 hζ)
      show _ ≤ _ + ((ζ - 1) * relEnt (S.menu.law (a g)) S.vol
        + ∑ y, S.menu.law (a g) y * (-(ζ * r / Real.log 2) * S.delay y))
      linarith
  -- all goals
  have h10 := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (h9 g) (hp.1 g)
  have h11 : ∀ K α β : ℝ, ∑ g, outWeight ζ r S g / (∑ y, outWeight ζ r S y)
        * (K + (S.menu.reach g * α + (1 - S.menu.reach g) * β))
      = K + ((1 - missed ζ r S) * α + missed ζ r S * β) := fun K α β => by
    have t : ∀ g, outWeight ζ r S g / (∑ y, outWeight ζ r S y)
          * (K + (S.menu.reach g * α + (1 - S.menu.reach g) * β))
        = outWeight ζ r S g / (∑ y, outWeight ζ r S y) * (K + β)
          + outWeight ζ r S g * S.menu.reach g / (∑ y, outWeight ζ r S y) * (α - β) :=
      fun g => by ring
    rw [Finset.sum_congr rfl fun g _ => t g, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, hp.2, ← Finset.sum_div]
    unfold missed
    ring
  rw [h11] at h10
  have h12 : ∀ g, outWeight ζ r S g / (∑ y, outWeight ζ r S y)
        * (∑ y, S.menu.law (a g) y * Real.logb 2 (aim S.Out x g y
            / (outWeight ζ r S g / ∑ y, outWeight ζ r S y))
          + planWorth ζ r ⟨S.Out, Menu.mk S.Out fun g => S.menu.law (a g), S.vol, S.delay⟩ g)
      = outWeight ζ r S g / (∑ y, outWeight ζ r S y)
          * ∑ y, S.menu.law (a g) y * Real.logb 2 (aim S.Out x g y
            / (outWeight ζ r S g / ∑ y, outWeight ζ r S y))
        + outWeight ζ r S g / (∑ y, outWeight ζ r S y)
          * planWorth ζ r ⟨S.Out, Menu.mk S.Out fun g => S.menu.law (a g), S.vol, S.delay⟩ g :=
    fun g => mul_add _ _ _
  rw [Finset.sum_congr rfl fun g _ => h12 g, Finset.sum_add_distrib] at h10
  refine le_trans (le_of_eq ?_) (h10.trans (add_le_add h4 le_rfl))
  unfold crossBits
  ring

/-- **How far the two metrics can be apart**, for a situation with volumes and delays: by at most
`ζ f(e) + e Δ`, with the mean chance `e` to miss. Without chance `e` is 0 if every outcome can be
brought about, and then the two are equal.

* `hζ`, `hS`, `hN`: `1 ≤ ζ`; `S.Ok`; `2 ≤ Fintype.card S.Out`
* `hΔ`: `∀ (y z : S.Out), Real.logb 2 (GoalFree.outWeight ζ r S y) - Real.logb 2 (GoalFree.outWeight
  ζ r S z) ≤ Δ`
* `ζ`: the exponent (implicit), with `hζ`: at least 1
* `r`: the rate of time
* `S`: the situation (implicit), with `hS`: it has its laws, `hN`: there are at least two outcomes
* `Δ`: a bound for the difference between the logarithms of two weights (implicit), with `hΔ`

The result is the inequality. -/
theorem sub_regKlyubin_le {ζ : ℝ} (hζ : 1 ≤ ζ) (r : ℝ) {S : Situation} (hS : S.Ok)
    (hN : 2 ≤ Fintype.card S.Out) {Δ : ℝ}
    (hΔ : ∀ y z, Real.logb 2 (outWeight ζ r S y) - Real.logb 2 (outWeight ζ r S z) ≤ Δ) :
    ζ * power ζ r S - regKlyubin ζ r S
      ≤ ζ * fanoBits (Fintype.card S.Out) (missed ζ r S) + missed ζ r S * Δ := by
  have h0 := missed_mem (ζ := ζ) (r := r) hS
  have h1 := floor_le_regKlyubin hζ r hS hN hΔ h0.1 h0.2 id
  have h2 : ζ * power ζ r S ≤ Real.logb 2 (∑ y, outWeight ζ r S y) := by
    have hz : ζ ≠ 0 := (zero_lt_one.trans_le hζ).ne'
    unfold power
    rw [← mul_assoc, mul_one_div_cancel hz, one_mul]
    refine Real.logb_le_logb_of_le one_lt_two (value_pos ζ r hS) (Finset.sum_le_sum fun y _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos (hS.vol y) _).le
    exact Real.rpow_le_rpow (mul_nonneg (Real.exp_pos _).le (Menu.reach_nonneg hS.menu y))
      (mul_le_of_le_one_right (Real.exp_pos _).le (Menu.reach_le_one hS.menu y))
      (zero_le_one.trans hζ)
  have h3 : crossBits (Fintype.card S.Out) (missed ζ r S) (missed ζ r S)
      = fanoBits (Fintype.card S.Out) (missed ζ r S) := rfl
  rw [h3] at h1
  linarith

/-! ### Both sides together, for menus -/

/-- for volumes 1 and delays 0 the mean chance to miss is 1 minus the mean of the greatest chances.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `ζ`, `r`: the exponent and the rate of time
* `M`: the menu

The result is the equation. -/
theorem missed_unit (ζ r : ℝ) (M : Menu Ω) : missed ζ r ⟨Ω, M, fun _ => 1, fun _ => 0⟩
    = 1 - (∑ y, M.reach y) / Fintype.card Ω := by
  simp [missed, outWeight]

/-- **a lower bound of the regularised version for menus by the chance to miss**: `log₂ N − ζ f(x)`.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hM`, `hN`, `h`: `1 ≤ ζ`; `M.Ok`; `2 ≤ Fintype.card Ω`; `1 - (∑ y, M.reach y) /
  ↑(Fintype.card Ω) ≤ x`
* `hx`: `x ≤ 1 - 1 / ↑(Fintype.card Ω)`
* `ζ`: the number of the metric (implicit), with `hζ`: at least 1
* `M`: the menu (implicit), with `hM`: its laws are probability laws, `hN`: there are at least two
  outcomes
* `x`: the bound (implicit), with `h`: the mean chance to miss is at most `x`, `hx`: it is at most
  the chance to miss of an even draw

The result is the inequality. -/
theorem le_regKlyubinEmpowerment {ζ : ℝ} (hζ : 1 ≤ ζ) {M : Menu Ω} (hM : M.Ok)
    (hN : 2 ≤ Fintype.card Ω) {x : ℝ} (h : 1 - (∑ y, M.reach y) / Fintype.card Ω ≤ x)
    (hx : x ≤ 1 - 1 / Fintype.card Ω) :
    Real.logb 2 (Fintype.card Ω) - ζ * fanoBits (Fintype.card Ω) x ≤ regKlyubinEmpowerment ζ M := by
  have hN' : (2 : ℝ) ≤ Fintype.card Ω := by exact_mod_cast hN
  have hS : (⟨Ω, M, fun _ => 1, fun _ => 0⟩ : Situation).Ok :=
    ⟨hM, fun _ => one_pos, fun _ => le_rfl⟩
  have h0 := (missed_mem (ζ := ζ) (r := 0) hS).1
  have h1 : missed ζ 0 ⟨Ω, M, fun _ => 1, fun _ => 0⟩ ≤ x := by rwa [missed_unit]
  have hw : ∀ y, outWeight ζ 0 ⟨Ω, M, fun _ => 1, fun _ => 0⟩ y = 1 := fun y => by simp [outWeight]
  have h2 := floor_le_regKlyubin hζ 0 hS hN (Δ := 0) (fun y z => by rw [hw, hw, sub_self])
    (h0.trans h1) (lt_of_le_of_lt hx (sub_lt_self _ (by positivity)))
    fun hx0 => le_antisymm (h1.trans hx0.le) h0
  have h3 := mul_le_mul_of_nonneg_left (crossBits_le hN' h0 h1 hx) (zero_le_one.trans hζ)
  rw [regKlyubinEmpowerment_eq]
  simp only [hw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, mul_zero, sub_zero]
    at h2
  exact le_trans (sub_le_sub_left h3 _) h2

/-- the greatest chances of all outcomes add up to at least 1.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `M`: the menu (implicit), with `hM`: its laws are probability laws

The result is the inequality. -/
theorem one_le_sum_reach {M : Menu Ω} (hM : M.Ok) : 1 ≤ ∑ y, M.reach y := by
  obtain ⟨i⟩ := M.ne
  rw [← (hM i).2]
  exact Finset.sum_le_sum fun y _ => M.le_reach y i

/-- **The regularised version and the individual power bound each other.** For a menu with `N`
outcomes let `V = ∑_y (max_a P(y | a))^ζ`, so that `log₂ V` is `ζ` times the individual power for
volumes 1 and no discount. Then `log₂ N − ζ f(min(1 − V / N, 1 − 1 / N)) ≤ E^ζ ≤ log₂ V`, with
Fano's function `f` for `N` things. Both sides tend to `log₂ N` if `V` tends to `N`.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hM`, `hN`: `1 ≤ ζ`; `M.Ok`; `2 ≤ Fintype.card Ω`
* `ζ`: the number of the metric (implicit), with `hζ`: at least 1
* `M`: the menu (implicit), with `hM`: its laws are probability laws, `hN`: there are at least two
  outcomes

The result is the pair of inequalities. -/
theorem regKlyubinEmpowerment_between {ζ : ℝ} (hζ : 1 ≤ ζ) {M : Menu Ω} (hM : M.Ok)
    (hN : 2 ≤ Fintype.card Ω) :
    Real.logb 2 (Fintype.card Ω) - ζ * fanoBits (Fintype.card Ω)
        (min (1 - (∑ y, M.reach y ^ ζ) / Fintype.card Ω) (1 - 1 / Fintype.card Ω))
      ≤ regKlyubinEmpowerment ζ M ∧
    regKlyubinEmpowerment ζ M ≤ Real.logb 2 (∑ y, M.reach y ^ ζ) := by
  have hNp : (0 : ℝ) < Fintype.card Ω := by
    have : (2 : ℝ) ≤ Fintype.card Ω := by exact_mod_cast hN
    linarith
  refine ⟨le_regKlyubinEmpowerment hζ hM hN (le_min ?_ ?_) (min_le_right _ _),
    regKlyubinEmpowerment_le (zero_le_one.trans hζ) hM⟩
  · refine sub_le_sub_left (div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => ?_) hNp.le) _
    calc M.reach y ^ ζ ≤ M.reach y ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' (Menu.reach_nonneg hM y) (Menu.reach_le_one hM y)
            zero_le_one hζ
      _ = M.reach y := Real.rpow_one _
  · exact sub_le_sub_left (div_le_div_of_nonneg_right (one_le_sum_reach hM) hNp.le) _

/-! ### The lower bound is attained -/

/-- **The lower bound `le_regKlyubinEmpowerment` is attained**: if there is a plan for each of the
`N` outcomes, which hits it with the chance `1 − x` and misses it evenly, the regularised version is
`log₂ N − ζ f(x)`.

* `[Fintype G]`, `[DecidableEq G]`, `[Nonempty G]`: `G` is finite; equality in `G` can be decided;
  `G` is not empty
* `hζ`, `h0`, `hx`: `1 ≤ ζ`; `0 ≤ x`; `x ≤ 1 - 1 / ↑(Fintype.card G)`
* `G`: the outcomes, which are also the plans (implicit)
* `ζ`: the number of the metric (implicit), with `hζ`: at least 1
* `hN`: there are at least two outcomes
* `x`: the chance to miss (implicit), with `h0`: not negative, `hx`: at most that of an even draw

The result is the equation. -/
theorem regKlyubinEmpowerment_aim [DecidableEq G] [Nonempty G] {ζ : ℝ} (hζ : 1 ≤ ζ)
    (hN : 2 ≤ Fintype.card G) {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1 - 1 / Fintype.card G) :
    regKlyubinEmpowerment ζ (Menu.mk G (aim G x))
      = Real.logb 2 (Fintype.card G) - ζ * fanoBits (Fintype.card G) x := by
  have hNp : (0 : ℝ) < Fintype.card G := by
    have : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast hN
    linarith
  have h1 : x ≤ 1 := hx.trans (sub_le_self _ (by positivity))
  have hM : (Menu.mk G (aim G x)).Ok := fun g => aim_law hN h0 h1 g
  refine le_antisymm ?_ (le_regKlyubinEmpowerment hζ hM hN ?_ hx)
  · rw [regKlyubinEmpowerment_eq, regKlyubin]
    refine planCapacity_le hM (q := fun _ => 1 / (Fintype.card G : ℝ))
      ⟨fun _ => by positivity, by simp [hNp.ne']⟩
      (fun _ _ h => absurd h (by positivity)) fun g => le_of_eq ?_
    have e1 : relEnt (aim G x g) (fun _ => 1 / (Fintype.card G : ℝ))
        = -fanoBits (Fintype.card G) x + Real.logb 2 (Fintype.card G) := by
      have e : ∀ y, aim G x g y * Real.logb 2 (aim G x g y / (1 / (Fintype.card G : ℝ)))
          = aim G x g y * Real.logb 2 (aim G x g y)
            + aim G x g y * Real.logb 2 (Fintype.card G) := fun y => by
        by_cases h : aim G x g y = 0
        · rw [h, zero_mul, zero_mul, zero_mul, add_zero]
        · rw [div_div_eq_mul_div, div_one, Real.logb_mul h hNp.ne', mul_add]
      unfold relEnt
      rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_add_distrib, ← Finset.sum_mul,
        (aim_law hN h0 h1 g).2, one_mul, sum_aim_logb hN h0 h1 g]
    have e2 : planWorth ζ 0 ⟨G, Menu.mk G (aim G x), fun _ => 1, fun _ => 0⟩ g
        = (ζ - 1) * -fanoBits (Fintype.card G) x := by
      rw [← sum_aim_logb hN h0 h1 g]
      simp only [planWorth, relEnt, div_one, mul_zero, Finset.sum_const_zero, add_zero]
    show relEnt (aim G x g) _ + planWorth ζ 0 ⟨G, Menu.mk G (aim G x), fun _ => 1, fun _ => 0⟩ g = _
    rw [e1, e2]
    ring
  · have h2 : ∑ _ : G, (1 - x) ≤ ∑ y, (Menu.mk G (aim G x)).reach y :=
      Finset.sum_le_sum fun y _ => by
        have h3 : aim G x y y = 1 - x := ite_eq_left rfl
        rw [← h3]
        exact (Menu.mk G (aim G x)).le_reach y y
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    have h3 : 1 - x ≤ (∑ y, (Menu.mk G (aim G x)).reach y) / Fintype.card G := by
      rwa [le_div_iff₀ hNp, mul_comm]
    linarith

end GoalFree

end SafeAgents
