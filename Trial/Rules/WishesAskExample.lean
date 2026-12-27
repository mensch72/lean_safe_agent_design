import Trial.Rules.WishesAsk

/-!
# An example: should the robot ask first?

The principal is of one of two types, with even chances. The first type wants the end `true`, the
second one wants `false`, and what one wants is worth 1, the other end 0 (`Quest.opposed`). The
robot can choose an end at once, or ask first, and then it learns the type for sure (`Quest.askOr`).

* **With the mean** the robot asks with a probability above 1/2 (`Quest.mean_asks`), and it hardly
  ever fails to ask if the strength is great: the probability is at least `1 - exp(-α/4)` for `α ≥
  log 3` (`Quest.mean_asks_surely`). The principal gets at least `1 - 2 log 2 / α` on average
  (`Quest.mean_value`); the most would be 1.
* **With a drawn type** it asks with the probability 1/2, for every strength (`Quest.draw_asks`).
  The principal gets `1/4 + s/2` on average, where `s` is the probability to do the right thing if
  the type is known (`Quest.draw_value`), so always less than 3/4.
-/

namespace SafeAgents.Constrained.Quest

open Finset

open Course (soft soft_law soft_pos)

/-- the two actions of the example: choose an end at once (`0`), or ask first and then choose (`1`).

The result: for each action, the play that follows. -/
def askOr : Fin (1 + 1) → Quest (Fin 2) Bool := fun k =>
  if k = 0 then two true false
  else sign 1 (fun θ j => if j = θ then 1 else 0) fun _ => two true false

/-- two types that want opposite ends: `true` is worth 1 for the first type, `false` for the second
one, and the other end is worth 0.

* `θ`: the type
* `ω`: the end

The result is a number, how good the end is for the type. -/
noncomputable def opposed (θ : Fin 2) (ω : Bool) : ℝ := if θ = 0 ↔ ω = true then 1 else 0

/-- what the principal gets in one choice between two ends, for any weights of the types.

* `Θ`: the types of the principal (implicit)
* `[Fintype Θ]`: finitely many types
* `α`: the strength of the help
* `x`: for each type, how good each end is
* `b`: the belief, as a weight for each type

The result is the formula. -/
theorem meanWay_pair {Θ : Type} [Fintype Θ] (α : ℝ) (x : Θ → Bool → ℝ) (b : Θ → ℝ) :
    meanWay α x (two true false) b x =
      (Real.exp (α / (∑ θ, b θ) * ∑ θ, b θ * x θ true) * ∑ θ, b θ * x θ true +
        Real.exp (α / (∑ θ, b θ) * ∑ θ, b θ * x θ false) * ∑ θ, b θ * x θ false) /
      (Real.exp (α / (∑ θ, b θ) * ∑ θ, b θ * x θ true) +
        Real.exp (α / (∑ θ, b θ) * ∑ θ, b θ * x θ false)) := by
  have v0 : meanWay α x (done true) b x = ∑ θ, b θ * x θ true := rfl
  have v1 : meanWay α x (done false) b x = ∑ θ, b θ * x θ false := rfl
  rw [two, meanWay, Fin.sum_univ_two, soft_pair, soft_pair]
  show Real.exp (α / _ * meanWay α x (done true) b x) /
      (Real.exp (α / _ * meanWay α x (done true) b x) +
        Real.exp (α / _ * meanWay α x (done false) b x)) * meanWay α x (done true) b x +
    Real.exp (α / _ * meanWay α x (done false) b x) /
      (Real.exp (α / _ * meanWay α x (done true) b x) +
        Real.exp (α / _ * meanWay α x (done false) b x)) * meanWay α x (done false) b x = _
  rw [v0, v1]
  ring

/-- what the two actions are worth for the robot that goes by the mean.

* `α`: the strength of the help

The result: to choose at once is worth 1/2, and to ask first is worth `exp α / (exp α + 1)`. -/
theorem ask_values (α : ℝ) :
    meanWay α opposed (askOr 0) (fun _ => 1 / 2) opposed = 1 / 2 ∧
      meanWay α opposed (askOr 1) (fun _ => 1 / 2) opposed =
        Real.exp α / (Real.exp α + 1) := by
  have h := Real.exp_pos α
  constructor
  · show meanWay α opposed (two true false) (fun _ => 1 / 2) opposed = 1 / 2
    rw [meanWay_pair]
    simp only [Fin.sum_univ_two, opposed]
    norm_num
    field_simp
  · show ∑ k : Fin (1 + 1), meanWay α opposed (two true false)
      (fun θ => 1 / 2 * if k = θ then 1 else 0) opposed = _
    rw [Fin.sum_univ_two, meanWay_pair, meanWay_pair]
    simp only [Fin.sum_univ_two, opposed]
    norm_num
    field_simp
    ring

/-- **the mean asks more often than not.**

* `hα`: `0 < α`
* `α`: the strength of the help (implicit), with `hα`: positive

The result is that the probability to ask is above 1/2. -/
theorem mean_asks {α : ℝ} (hα : 0 < α) :
    1 / 2 < soft α (fun j => meanWay α opposed (askOr j) (fun _ => 1 / 2) opposed) 1 := by
  have hs : 1 / 2 < Real.exp α / (Real.exp α + 1) := by
    have h := Real.add_one_lt_exp hα.ne'
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  rw [soft_pair, (ask_values α).1, (ask_values α).2, div_lt_div_iff₀ (by norm_num) (by positivity)]
  have := Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hs hα)
  linarith

/-- **the mean hardly ever fails to ask if the strength is great.**

* `hα`: `Real.log 3 ≤ α`
* `α`: the strength of the help (implicit), with `hα`: at least `log 3`

The result is that the probability to ask is at least `1 - exp(-α/4)`. -/
theorem mean_asks_surely {α : ℝ} (hα : Real.log 3 ≤ α) :
    1 - Real.exp (-(α / 4)) ≤
      soft α (fun j => meanWay α opposed (askOr j) (fun _ => 1 / 2) opposed) 1 := by
  have hα0 : 0 < α := (Real.log_pos (by norm_num)).trans_le hα
  have h3 : 3 ≤ Real.exp α := by
    have := Real.exp_le_exp.2 hα
    rwa [Real.exp_log (by norm_num)] at this
  have hs : 3 / 4 ≤ Real.exp α / (Real.exp α + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  rw [soft_pair, (ask_values α).1, (ask_values α).2]
  set s := Real.exp α / (Real.exp α + 1) with hsdef
  have h1 := Real.exp_pos (α * (1 / 2))
  have h2 := Real.exp_pos (α * s)
  rw [le_div_iff₀ (by positivity)]
  have h4 : Real.exp (α * (1 / 2)) ≤ Real.exp (-(α / 4)) * Real.exp (α * s) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  have h5 := mul_pos (Real.exp_pos (-(α / 4))) h1
  nlinarith

/-- **a robot that draws a type asks in half of the cases**, whatever the strength is.

* `α`: the strength of the help

The result is that the probability to ask is 1/2. -/
theorem draw_asks (α : ℝ) : drawStep α opposed askOr (fun _ => 1 / 2) 1 = 1 / 2 := by
  have hl : IsLaw (fun _ : Fin 2 => (1 : ℝ) / 2) :=
    ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_two]⟩
  have h := (drawStep_law α opposed askOr hl).2
  have e := draw_no_ask α opposed askOr (i := 0) (j := 1) (m := 1)
    (p := fun θ j => if j = θ then 1 else 0) (fun θ => by
      refine ⟨fun j => ?_, ?_⟩
      · show (0 : ℝ) ≤ if j = θ then 1 else 0
        split_ifs <;> norm_num
      · rw [sum_ite_eq' univ θ fun _ => (1 : ℝ)]
        simp) rfl fun _ => 1 / 2
  rw [Fin.sum_univ_two] at h
  linarith [e, h]

/-- what the principal gets in one choice between the two ends if the robot draws a type.

* `α`: the strength of the help
* `b`: the belief, as a weight for each type

The result is the formula. -/
theorem drawWay_pair (α : ℝ) (b : Fin 2 → ℝ) :
    drawWay α opposed (two true false) b opposed =
      ((b 0 * (Real.exp α / (Real.exp α + 1)) + b 1 * (1 / (Real.exp α + 1))) * b 0 +
        (b 0 * (1 / (Real.exp α + 1)) + b 1 * (Real.exp α / (Real.exp α + 1))) * b 1) /
        (b 0 + b 1) := by
  have v : ∀ ω, drawWay α opposed (done ω) b opposed = ∑ θ, b θ * opposed θ ω := fun _ => rfl
  have w : ∀ η ω, sureValue α opposed η (done ω) = opposed η ω := fun _ _ => rfl
  have h := Real.exp_pos α
  rw [two, drawWay, Fin.sum_univ_two]
  show drawStep α opposed _ b 0 / _ * drawWay α opposed (done true) b opposed +
    drawStep α opposed _ b 1 / _ * drawWay α opposed (done false) b opposed = _
  rw [v, v, drawStep, drawStep]
  simp only [soft_pair, Fin.sum_univ_two]
  show (b 0 * (Real.exp (α * sureValue α opposed 0 (done true)) /
        (Real.exp (α * sureValue α opposed 0 (done true)) +
          Real.exp (α * sureValue α opposed 0 (done false)))) +
      b 1 * (Real.exp (α * sureValue α opposed 1 (done true)) /
        (Real.exp (α * sureValue α opposed 1 (done true)) +
          Real.exp (α * sureValue α opposed 1 (done false))))) / (b 0 + b 1) *
        (b 0 * opposed 0 true + b 1 * opposed 1 true) +
    (b 0 * (Real.exp (α * sureValue α opposed 0 (done false)) /
        (Real.exp (α * sureValue α opposed 0 (done true)) +
          Real.exp (α * sureValue α opposed 0 (done false)))) +
      b 1 * (Real.exp (α * sureValue α opposed 1 (done false)) /
        (Real.exp (α * sureValue α opposed 1 (done true)) +
          Real.exp (α * sureValue α opposed 1 (done false))))) / (b 0 + b 1) *
        (b 0 * opposed 0 false + b 1 * opposed 1 false) = _
  simp only [w, opposed]
  norm_num
  ring

/-- **what the principal gets from a robot that draws a type**, on average over the types.

* `α`: the strength of the help

The result is that this is `1/4 + s/2` with `s = exp α / (exp α + 1)`. -/
theorem draw_value (α : ℝ) :
    drawWay α opposed (robot 1 askOr) (fun _ => 1 / 2) opposed =
      1 / 4 + Real.exp α / (Real.exp α + 1) / 2 := by
  have h := Real.exp_pos α
  have hl : IsLaw (fun _ : Fin 2 => (1 : ℝ) / 2) :=
    ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_two]⟩
  have h1 := draw_asks α
  have h0 := (drawStep_law α opposed askOr hl).2
  rw [Fin.sum_univ_two, h1] at h0
  have h0' : drawStep α opposed askOr (fun _ => 1 / 2) 0 = 1 / 2 := by linarith
  have a0 : drawWay α opposed (askOr 0) (fun _ => 1 / 2) opposed = 1 / 2 := by
    show drawWay α opposed (two true false) (fun _ => 1 / 2) opposed = 1 / 2
    rw [drawWay_pair]
    field_simp
    ring
  have a1 : drawWay α opposed (askOr 1) (fun _ => 1 / 2) opposed =
      Real.exp α / (Real.exp α + 1) := by
    show ∑ k : Fin (1 + 1), drawWay α opposed (two true false)
      (fun θ => 1 / 2 * if k = θ then 1 else 0) opposed = _
    rw [Fin.sum_univ_two, drawWay_pair, drawWay_pair]
    norm_num
    field_simp
    norm_num
  rw [drawWay, Fin.sum_univ_two, h0', h1, a0, a1, hl.2]
  ring

/-- **what the principal gets from the mean**, on average over the types.

* `hα`: `0 < α`
* `α`: the strength of the help (implicit), with `hα`: positive

The result is that this is at least `1 - 2 log 2 / α`. -/
theorem mean_value {α : ℝ} (hα : 0 < α) :
    1 - 2 * Real.log 2 / α ≤ meanWay α opposed (robot 1 askOr) (fun _ => 1 / 2) opposed := by
  have okTwo : (two true false : Quest (Fin 2) Bool).Ok := fun k => by
    show (if k = 0 then done true else done false : Quest (Fin 2) Bool).Ok
    split_ifs <;> exact trivial
  have ok : (robot 1 askOr).Ok := fun k => by
    show (askOr k).Ok
    unfold askOr
    split_ifs
    · exact okTwo
    · refine ⟨fun θ => ⟨fun j => ?_, ?_⟩, fun _ => okTwo⟩
      · show (0 : ℝ) ≤ if j = θ then 1 else 0
        split_ifs <;> norm_num
      · rw [sum_ite_eq' univ θ fun _ => (1 : ℝ)]
        simp
  have hs2 : steps (two true false : Quest (Fin 2) Bool) = Real.log 2 := by
    have e : ∀ k : Fin (1 + 1), steps (if k = 0 then done true else done false :
        Quest (Fin 2) Bool) = 0 := fun k => by split_ifs <;> rfl
    rw [two, steps]
    simp only [e, sup'_const, add_zero]
    norm_num
  have hs : steps (robot 1 askOr) = 2 * Real.log 2 := by
    have e : ∀ k, steps (askOr k) = Real.log 2 := fun k => by
      unfold askOr
      split_ifs
      · exact hs2
      · show (univ.sup' univ_nonempty fun _ : Fin (1 + 1) => steps (two true false)) = _
        rw [sup'_const, hs2]
    rw [steps]
    simp only [e, sup'_const]
    norm_num
    ring
  have hm : 1 ≤ most opposed (robot 1 askOr) fun _ => 1 / 2 := by
    refine le_trans ?_ (le_sup' (fun k => most opposed (askOr k) fun _ => 1 / 2) (mem_univ 1))
    show 1 ≤ ∑ k : Fin (1 + 1), most opposed (two true false) fun θ =>
      1 / 2 * if k = θ then 1 else 0
    have half : ∀ (b : Fin 2 → ℝ) (ω : Bool), ∑ θ, b θ * opposed θ ω ≤
        most opposed (two true false) b := fun b ω => by
      cases ω
      · exact le_sup' (fun k : Fin (1 + 1) => most opposed
          (if k = 0 then done true else done false : Quest (Fin 2) Bool) b) (mem_univ 1)
      · exact le_sup' (fun k : Fin (1 + 1) => most opposed
          (if k = 0 then done true else done false : Quest (Fin 2) Bool) b) (mem_univ 0)
    have h0 := half (fun θ => 1 / 2 * if (0 : Fin 2) = θ then 1 else 0) true
    have h1 := half (fun θ => 1 / 2 * if (1 : Fin 2) = θ then 1 else 0) false
    simp only [Fin.sum_univ_two, opposed] at h0 h1
    norm_num at h0 h1
    rw [Fin.sum_univ_two]
    norm_num
    linarith
  have h := mean_near_most hα opposed ok (b := fun _ => 1 / 2) fun _ => by norm_num
  rw [hs] at h
  norm_num [Fin.sum_univ_two] at h hm ⊢
  linarith

end SafeAgents.Constrained.Quest
