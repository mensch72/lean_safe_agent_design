import Trial.GoalFree.RegularisedMore

/-!
# Trial: a single plan with an uncertain outcome, and two plans that end in even lots

Two short facts on menus, all volumes being 1 and all delays 0.

* **`onePlan_neg`**: with `ζ > 1` a single plan whose outcome is uncertain has a negative value
  under the individual power `power ζ 0` and under the entropy-regularised version of Klyubin's
  empowerment, `regKlyubinEmpowerment ζ`.
* `onePlan_sure`: with a sure outcome both are 0. So for `ζ > 1` a single plan has the value 0
  exactly if its outcome is sure (`onePlan_power_eq_zero_iff`).
* **`klyubin_twoEvenLots`**: Klyubin's empowerment of two plans, each of which leads to an even lot
  over two outcomes of its own, is one bit. This is its value for two plans with sure outcomes too.

**Status**: proved with the standard axioms only; no `sorry`. The definition `twoEvenLots` is the
menu of the example.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {Ω : Type} [Fintype Ω]

/-! ### A single plan -/

/-- the individual power of a menu with one plan, all volumes being 1 and all delays 0.

* `Ω`: the outcomes, finitely many (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `ζ`: the exponent
* `p`: the law of the plan

The result is the equation. -/
theorem power_onePlan (ζ : ℝ) (p : Ω → ℝ) :
    power ζ 0 ⟨Ω, Menu.single p, fun _ => 1, fun _ => 0⟩ = 1 / ζ * Real.logb 2 (∑ y, p y ^ ζ) := by
  have h : ∀ y, (Menu.single p).reach y = p y := fun y =>
    le_antisymm (Menu.reach_le fun _ => le_rfl) ((Menu.single p).le_reach y ())
  simp only [power, value, h, Real.one_rpow, one_mul, mul_zero, neg_zero, Real.exp_zero]

/-- the sum of the chances to the power `ζ > 1` is positive, and less than 1 if the outcome is
uncertain.

* `Ω`: the outcomes, finitely many (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hp`, `hu`: `1 < ζ`; `GoalFree.IsLaw p`; `∀ (y : Ω), p y ≠ 1`
* `ζ`: the exponent (implicit), with `hζ`: more than 1
* `p`: the law of the plan (implicit), with `hp`: a probability law, `hu`: no outcome is sure

The result is the pair of the inequalities. -/
theorem sum_rpow_lt_one {ζ : ℝ} (hζ : 1 < ζ) {p : Ω → ℝ} (hp : IsLaw p) (hu : ∀ y, p y ≠ 1) :
    0 < ∑ y, p y ^ ζ ∧ ∑ y, p y ^ ζ < 1 := by
  have le1 : ∀ y, p y ≤ 1 := fun y => by
    rw [← hp.2]
    exact Finset.single_le_sum (fun y _ => hp.1 y) (Finset.mem_univ y)
  obtain ⟨y, hy⟩ : ∃ y, 0 < p y := by
    by_contra h
    push Not at h
    have := Finset.sum_nonpos fun y (_ : y ∈ Finset.univ) => h y
    linarith [hp.2]
  have z0 : ζ ≠ 0 := (one_pos.trans hζ).ne'
  have le : ∀ y, p y ^ ζ ≤ p y := fun y => by
    rcases (hp.1 y).eq_or_lt with h | h
    · rw [← h, Real.zero_rpow z0]
    · exact (Real.rpow_le_rpow_of_exponent_ge h (le1 y) hζ.le).trans_eq (Real.rpow_one _)
  refine ⟨Finset.sum_pos' (fun y _ => Real.rpow_nonneg (hp.1 y) _)
    ⟨y, Finset.mem_univ y, Real.rpow_pos_of_pos hy _⟩, ?_⟩
  rw [← hp.2]
  refine Finset.sum_lt_sum (fun y _ => le y) ⟨y, Finset.mem_univ y, ?_⟩
  exact (Real.rpow_lt_rpow_of_exponent_gt hy (lt_of_le_of_ne (le1 y) (hu y)) hζ).trans_eq
    (Real.rpow_one _)

/-- **With `ζ > 1` and volumes 1 a single plan with an uncertain outcome has a negative value under
both metrics**, the individual power and the entropy-regularised version of Klyubin's empowerment.

* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hp`, `hu`: `1 < ζ`; `GoalFree.IsLaw p`; `∀ (y : Ω), p y ≠ 1`
* `ζ`: the exponent (implicit), with `hζ`: more than 1
* `Ω`: the outcomes, finitely many (implicit)
* `p`: the law of the plan (implicit), with `hp`: a probability law, `hu`: no outcome is sure

The result is the pair of the inequalities. -/
theorem onePlan_neg {ζ : ℝ} (hζ : 1 < ζ) {p : Ω → ℝ} (hp : IsLaw p) (hu : ∀ y, p y ≠ 1) :
    power ζ 0 ⟨Ω, Menu.single p, fun _ => 1, fun _ => 0⟩ < 0 ∧
      regKlyubinEmpowerment ζ (Menu.single p) < 0 := by
  have z0 : 0 < ζ := one_pos.trans hζ
  obtain ⟨s0, s1⟩ := sum_rpow_lt_one hζ hp hu
  have n : Real.logb 2 (∑ y, p y ^ ζ) < 0 := Real.logb_neg one_lt_two s0 s1
  have h : ∀ y, (Menu.single p).reach y = p y := fun y =>
    le_antisymm (Menu.reach_le fun _ => le_rfl) ((Menu.single p).le_reach y ())
  refine ⟨?_, ?_⟩
  · rw [power_onePlan]
    exact mul_neg_of_pos_of_neg (one_div_pos.2 z0) n
  · have le := regKlyubinEmpowerment_le z0.le (M := Menu.single p) fun _ => hp
    simp only [h] at le
    exact le.trans_lt n

/-- a single plan with a sure outcome of volume 1 has the value 0 under both metrics.

* `Ω`: the outcomes, finitely many (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hp`, `hy`: `1 ≤ ζ`; `GoalFree.IsLaw p`; `p y = 1`
* `ζ`: the exponent (implicit), with `hζ`: at least 1
* `p`: the law of the plan (implicit), with `hp`: a probability law
* `y`: the outcome (implicit), with `hy`: it is sure

The result is the pair of the equations. -/
theorem onePlan_sure {ζ : ℝ} (hζ : 1 ≤ ζ) {p : Ω → ℝ} (hp : IsLaw p) {y : Ω} (hy : p y = 1) :
    power ζ 0 ⟨Ω, Menu.single p, fun _ => 1, fun _ => 0⟩ = 0 ∧
      regKlyubinEmpowerment ζ (Menu.single p) = 0 := by
  classical
  have z0 : ζ ≠ 0 := (one_pos.trans_le hζ).ne'
  have ho : ∀ z, z ≠ y → p z = 0 := fun z hz => by
    have h1 := Finset.add_sum_erase Finset.univ p (Finset.mem_univ y)
    rw [hp.2, hy] at h1
    have h2 : ∑ z ∈ Finset.univ.erase y, p z = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun z _ => hp.1 z).1 h2 z
      (Finset.mem_erase.2 ⟨hz, Finset.mem_univ z⟩)
  have one : ∀ f : ℝ → ℝ, f 0 = 0 → ∑ z, f (p z) = f 1 := fun f h0 => by
    rw [Finset.sum_eq_single y (fun z _ hz => by rw [ho z hz, h0])
      fun h => absurd (Finset.mem_univ y) h, hy]
  refine ⟨?_, ?_⟩
  · rw [power_onePlan, one (· ^ ζ) (Real.zero_rpow z0), Real.one_rpow, Real.logb_one, mul_zero]
  · have h : bitsEntropy p = 0 := by
      rw [bitsEntropy, one (fun x => x * Real.logb 2 x) (zero_mul _), Real.logb_one, mul_zero,
        neg_zero]
    rw [regKlyubinEmpowerment_of_entropy ζ (M := Menu.single p) (fun _ => hp) (h := 0) fun _ => h,
      klyubin_const (M := Menu.single p) (fun _ => hp) fun _ _ => rfl, mul_zero, sub_zero]

/-- **With `ζ > 1` and volumes 1 a single plan has the power 0 exactly if its outcome is sure.**

* `Ω`: the outcomes, finitely many (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hp`: `1 < ζ`; `GoalFree.IsLaw p`
* `ζ`: the exponent (implicit), with `hζ`: more than 1
* `p`: the law of the plan (implicit), with `hp`: a probability law

The result is the equivalence. -/
theorem onePlan_power_eq_zero_iff {ζ : ℝ} (hζ : 1 < ζ) {p : Ω → ℝ} (hp : IsLaw p) :
    power ζ 0 ⟨Ω, Menu.single p, fun _ => 1, fun _ => 0⟩ = 0 ↔ ∃ y, p y = 1 := by
  refine ⟨fun h => ?_, fun ⟨y, hy⟩ => (onePlan_sure hζ.le hp hy).1⟩
  by_contra hu
  push Not at hu
  exact (onePlan_neg hζ hp hu).1.ne h

/-! ### Two plans that end in even lots -/

/-- **two plans, each of which leads to an even lot over two outcomes of its own**: the plan `i`
leads to the outcomes `(i, true)` and `(i, false)`, each with the chance 1/2.

The result is a menu on four outcomes. -/
noncomputable def twoEvenLots : Menu (Bool × Bool) :=
  ⟨Bool, fun i z => if z.1 = i then 1 / 2 else 0⟩

/-- its two plans are probability laws.

The result is the property. -/
theorem ok_twoEvenLots : twoEvenLots.Ok := fun (i : Bool) => by
  refine ⟨fun z => ?_, ?_⟩
  · show (0 : ℝ) ≤ if z.1 = i then 1 / 2 else 0
    split_ifs <;> norm_num
  · show ∑ z : Bool × Bool, (if z.1 = i then (1 : ℝ) / 2 else 0) = 1
    rw [Fintype.sum_prod_type]
    cases i <;> simp

/-- **Klyubin's empowerment of two plans that lead to even lots over two outcomes each is one bit**,
as for two plans with sure outcomes.

The result is the pair of the equations: for `twoEvenLots`, and for the free choice between two sure
outcomes. -/
theorem klyubin_twoEvenLots :
    klyubinEmpowerment twoEvenLots = 1 ∧ klyubinEmpowerment (pickOne Bool) = 1 := by
  have two : klyubinEmpowerment (pickOne Bool) = 1 := by
    rw [klyubin_pickOne]
    simp
  -- each of the two menus comes from the other one by a change that nobody steers
  have e1 : (pickOne Bool).garble (fun i (z : Bool × Bool) => if z.1 = i then (1 : ℝ) / 2 else 0)
      = twoEvenLots :=
    congrArg (fun l : Bool → Bool × Bool → ℝ => (⟨Bool, l⟩ : Menu (Bool × Bool)))
      (funext fun (i : Bool) => funext fun z => by
        rw [Fintype.sum_bool]
        rcases z with ⟨a, b⟩
        cases i <;> cases a <;> simp [pickOne, acts])
  have e2 : twoEvenLots.garble (mergeBy Prod.fst) = pickOne Bool :=
    congrArg (fun l : Bool → Bool → ℝ => (⟨Bool, l⟩ : Menu Bool))
      (funext fun (i : Bool) => funext fun y => by
        rw [Fintype.sum_prod_type]
        cases i <;> cases y <;> simp [twoEvenLots, mergeBy])
  have k1 := klyubin_garble_le (pickOne_ok Bool).1
    (κ := fun i (z : Bool × Bool) => if z.1 = i then (1 : ℝ) / 2 else 0)
    ⟨fun i z => (ok_twoEvenLots i).1 z, fun i => (ok_twoEvenLots i).2⟩
  have k2 := klyubin_garble_le ok_twoEvenLots (mergeBy_channel (Prod.fst : Bool × Bool → Bool))
  rw [e1, two] at k1
  rw [e2, two] at k2
  exact ⟨le_antisymm k1 k2, two⟩

end GoalFree

end SafeAgents
