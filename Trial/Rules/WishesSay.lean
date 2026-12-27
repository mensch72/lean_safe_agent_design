import Trial.Rules.WishesRules

/-!
# How much can a type with a small probability change?

A type can be wrong, and its values can be on a scale of their own. This file asks how much the
values that one type names can change in one choice, for the two rules of `Wishes.lean`.

* **The mean** (`Wishes.mean_takeOver`): as long as a type has a positive probability, there are
  values for it that bring the probability of any action as near to 1 as one likes.
* **The mean on a common scale** (`Wishes.mean_say_bounded`): if the values of the type stay in an
  interval of the length `D`, no probability changes by more than `α p D / 2`, where `p` is the
  probability of the type.
* **A drawn type** (`Wishes.draw_smallSay`): no probability changes by more than `p`, on any scale.

The two rules share few properties: the drawn type meets the ratio property (D4) only if one type is
sure (`Wishes.draw_ratio_only_sure`), and a hint changes what the mean does on average, as soon as
there are two actions and two types (`Wishes.mean_not_hintFree`).
-/

namespace SafeAgents.Constrained.Wishes

open Finset

variable {Θ A : Type} [Fintype Θ] [DecidableEq Θ]

/-- **with the mean, each type that is possible can take over**: some values for it bring the
probability of any action as near to 1 as one likes.

* `hα`, `h`: `0 < α`; `0 < b θ`
* `Θ`: the types of the principal (implicit)
* `A`: the actions (implicit)
* `[Fintype Θ]`: finitely many types
* `[DecidableEq Θ]`: types can be told apart
* `α`: the strength of the help (implicit), with `hα`: positive
* `b`: the belief (implicit)
* `θ`: the type (implicit), with `h`: its probability is positive

The result is that `θ` can take over. -/
theorem mean_takeOver {α : ℝ} (hα : 0 < α) {b : Θ → ℝ} {θ : Θ} (h : 0 < b θ) :
    CanTakeOver θ (meanRule α b : DataRule (Θ → ℝ) A) := sum_takeOver (mul_pos hα h)

/-- **with a drawn type, no type has more say than its probability.**

* `hb`: `IsLaw b`
* `Θ`: the types of the principal (implicit)
* `A`: the actions (implicit)
* `[Fintype Θ]`: finitely many types
* `[DecidableEq Θ]`: types can be told apart
* `α`: the strength of the help
* `b`: the belief (implicit), with `hb`: a probability law

The result: other values for one type raise no probability by more than the probability of the type.
-/
theorem draw_smallSay (α : ℝ) {b : Θ → ℝ} (hb : IsLaw b) :
    SmallSay b (drawRule α b : DataRule (Θ → ℝ) A) := lottery_smallSay _ hb.1

/-- the drawn type meets the ratio property only if there is nothing to draw.

* `hα`, `hb`, `h`: `α ≠ 0`; `IsLaw b`; `AxiomD4 Set.univ (drawRule α b)`
* `Θ`: the types of the principal (implicit)
* `A`: the actions (implicit)
* `[Fintype Θ]`: finitely many types
* `[DecidableEq Θ]`: types can be told apart
* `hA`: there are at least three actions, `∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z`
* `α`: the strength of the help (implicit), with `hα`: not 0
* `b`: the belief (implicit), with `hb`: a probability law, and `h`: the drawn type meets (D4) for
  it

The result is that one type is sure. -/
theorem draw_ratio_only_sure (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {α : ℝ} (hα : α ≠ 0)
    {b : Θ → ℝ} (hb : IsLaw b) (h : AxiomD4 Set.univ (drawRule α b : DataRule (Θ → ℝ) A)) :
    ∃ θ, b = Pi.single θ 1 := by
  obtain ⟨i, hi, hj⟩ := lottery_one hA (fun _ => hα) hb.1 hb.2 h
  refine ⟨i, funext fun j => ?_⟩
  by_cases e : j = i
  · rw [e, hi, Pi.single_eq_same]
  · rw [hj j e, Pi.single_eq_of_ne e]

/-- **a hint changes on average what the mean does**, if there are two actions and two types.

* `hα`, `haa'`, `hne`: `α ≠ 0`; `a ≠ a'`; `θ ≠ η`
* `Θ`: the types of the principal (implicit)
* `A`: the actions (implicit)
* `[Fintype Θ]`: finitely many types
* `[DecidableEq Θ]`: types can be told apart
* `α`: the strength of the help (implicit), with `hα`: not 0
* `a`: an action (implicit)
* `a'`: another action (implicit), with `haa'`: not `a`
* `θ`: a type (implicit)
* `η`: another type (implicit), with `hne`: not `θ`

The result is that the mean does not meet the axiom on hints. -/
theorem mean_not_hintFree {α : ℝ} (hα : α ≠ 0) {a a' : A} (haa' : a ≠ a') {θ η : Θ}
    (hne : θ ≠ η) : ¬ HintFree (meanRule α : BeliefRule Θ A) := by
  classical
  intro h
  have h' := (draw_iff_hint α (meanRule α : BeliefRule Θ A)).1
    ⟨fun κ => by
      rw [meanRule_sure]
      exact fun _ _ _ _ _ => rfl, h⟩
  set b : Θ → ℝ := Pi.single θ (1 / 2) + Pi.single η (1 / 2) with hb
  have sum : ∀ z : Θ → ℝ, ∑ κ, b κ * z κ = 1 / 2 * z θ + 1 / 2 * z η := fun z => by
    simp [hb, Pi.single_apply, add_mul, sum_add_distrib]
  have law : IsLaw b := by
    refine ⟨fun κ => ?_, ?_⟩
    · simp only [hb, Pi.add_apply, Pi.single_apply]
      split_ifs <;> norm_num
    · have := sum fun _ => 1
      simp only [mul_one] at this
      rw [this]
      norm_num
  set x : A → Θ → ℝ := fun c => if c = a then Pi.single θ 1 else 0 with hx
  have xa : x a = Pi.single θ 1 := by simp only [hx, ite_true]
  have xa' : x a' = 0 := by simp only [hx, haa'.symm, ite_false]
  have e := h' b law [a, a'] x (pair_menu haa' x) a (by simp)
  rw [drawRule, lottery_prob _ _ (by simp [haa']) x (by simp), sum, meanRule, sumRule,
    (actProb_luceRule_pair _ haa' x).1, ownRule, ownRule, (actProb_luceRule_pair _ haa' x).1,
    (actProb_luceRule_pair _ haa' x).1, xa, xa'] at e
  have e1 : ∑ κ, α * b κ * (Pi.single θ 1 : Θ → ℝ) κ = α / 2 := by
    simp only [mul_assoc, ← mul_sum]
    rw [sum, Pi.single_eq_same, Pi.single_eq_of_ne hne.symm]
    ring
  rw [e1] at e
  simp only [Pi.zero_apply, mul_zero, sum_const_zero, Real.exp_zero, Pi.single_eq_same, mul_one,
    Pi.single_eq_of_ne hne.symm] at e
  have e2 : Real.exp α = Real.exp (α / 2) * Real.exp (α / 2) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e2] at e
  set E := Real.exp (α / 2) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have cube : (E - 1) ^ 3 = 0 := by
    field_simp at e
    nlinarith [e]
  have hE1 : E = 1 := by
    have := pow_eq_zero_iff (n := 3) (by norm_num) |>.1 cube
    linarith
  have : α / 2 = 0 := Real.exp_injective (by rw [← hE, hE1, Real.exp_zero])
  exact hα (by linarith)

/-- the share `(exp t - 1) / (exp t + 1)` is at most `t / 2`.

* `ht`: `0 ≤ t`
* `t`: the number (implicit), with `ht`: not negative

The result is the inequality. -/
theorem half_tanh {t : ℝ} (ht : 0 ≤ t) :
    (Real.exp t - 1) / (Real.exp t + 1) ≤ t / 2 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s => s * (Real.exp s + 1) - 2 * (Real.exp s - 1))
      (1 * (Real.exp s + 1) + s * Real.exp s - 2 * Real.exp s) s := fun s =>
    ((hasDerivAt_id s).mul ((Real.hasDerivAt_exp s).add_const 1)).sub
      (((Real.hasDerivAt_exp s).sub_const 1).const_mul 2)
  have hmono : Monotone fun s => s * (Real.exp s + 1) - 2 * (Real.exp s - 1) :=
    monotone_of_deriv_nonneg (fun s => (hd s).differentiableAt) fun s => by
      rw [(hd s).deriv]
      have h1 := Real.add_one_le_exp (-s)
      have h2 : Real.exp (-s) * Real.exp s = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos s]
  have h := hmono ht
  simp only [Real.exp_zero, zero_mul, sub_self, mul_zero] at h
  have hp := Real.exp_pos t
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- how much a share grows if its part and the rest change by a factor of at most `r`.

* `hp`, `hT`, `hr`, `hp'`, `hT'`, `h1`, `h2`: `0 < p`; `0 ≤ T`; `1 ≤ r`; `0 < p'`; `0 ≤ T'`; `p' ≤ r
  * p`; `T ≤ r * T'`
* `p`: the part before (implicit), with `hp`: positive
* `T`: the rest before (implicit), with `hT`: not negative
* `r`: the factor (implicit), with `hr`: at least 1
* `p'`: the part after (implicit), with `hp'`: positive, and `h1`: at most `r` times the part before
* `T'`: the rest after (implicit), with `hT'`: not negative, and `h2`: at least the rest before
  divided by `r`

The result is that the share grows by at most `(r - 1) / (r + 1)`. -/
theorem ratio_shift {p T r p' T' : ℝ} (hp : 0 < p) (hT : 0 ≤ T) (hr : 1 ≤ r) (hp' : 0 < p')
    (hT' : 0 ≤ T') (h1 : p' ≤ r * p) (h2 : T ≤ r * T') :
    p' / (p' + T') ≤ p / (p + T) + (r - 1) / (r + 1) := by
  have hr0 : 0 < r := by linarith
  have step : p' / (p' + T') ≤ r ^ 2 * p / (r ^ 2 * p + T) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul h1 h2 hT (by positivity)
    nlinarith
  refine step.trans ?_
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hr) (sq_nonneg (r * p - T))]

/-- **on a common scale, a type with a small probability has a small say under the mean, too.**

* `hα`, `hθ`, `hm`, `h`: `0 ≤ α`; `0 ≤ b θ`; `IsMenu Set.univ l x`; `∀ c ∈ l, ∀ κ, κ ≠ θ → x' c κ =
  x c κ`
* `hx`, `hx'`, `ha`: `∀ c ∈ l, m ≤ x c θ ∧ x c θ ≤ m + D`; `∀ c ∈ l, m ≤ x' c θ ∧ x' c θ ≤ m + D`;
  `a ∈ l`
* `Θ`: the types of the principal (implicit)
* `A`: the actions (implicit)
* `[Fintype Θ]`: finitely many types
* `[DecidableEq Θ]`: types can be told apart
* `α`: the strength of the help (implicit), with `hα`: not negative
* `b`: the belief (implicit)
* `θ`: the type whose values change (implicit), with `hθ`: its probability is not negative
* `l`: the actions at hand (implicit), with `hm`: a menu
* `x`: the values before, for each action and type (implicit)
* `x'`: the values after (implicit), with `h`: only those of `θ` have changed
* `m`: a lower bound for the values of `θ` (implicit)
* `D`: the length of the scale (implicit), with `hx`, `hx'`: the values of `θ` are between `m` and
  `m + D`
* `a`: the action (implicit), with `ha`: it is at hand

The result: the probability of `a` rises by at most `α` times the probability of `θ` times `D / 2`.
-/
theorem mean_say_bounded {α : ℝ} (hα : 0 ≤ α) {b : Θ → ℝ} {θ : Θ} (hθ : 0 ≤ b θ) {l : List A}
    {x x' : A → Θ → ℝ} (hm : IsMenu Set.univ l x) (h : ∀ c ∈ l, ∀ κ, κ ≠ θ → x' c κ = x c κ)
    {m D : ℝ} (hx : ∀ c ∈ l, m ≤ x c θ ∧ x c θ ≤ m + D)
    (hx' : ∀ c ∈ l, m ≤ x' c θ ∧ x' c θ ≤ m + D) {a : A} (ha : a ∈ l) :
    actProb (meanRule α b) l x' a ≤ actProb (meanRule α b) l x a + α * b θ * D / 2 := by
  classical
  have hD : 0 ≤ D := by linarith [(hx a ha).1, (hx a ha).2]
  set r := Real.exp (α * b θ * D) with hr
  have ht : 0 ≤ α * b θ * D := by positivity
  have hr1 : 1 ≤ r := Real.one_le_exp ht
  -- the weights change by a factor of at most `r`
  have key : ∀ y y' : A → Θ → ℝ, (∀ c ∈ l, ∀ κ, κ ≠ θ → y' c κ = y c κ) →
      (∀ c ∈ l, y' c θ ≤ y c θ + D) → ∀ c ∈ l,
      Real.exp (∑ κ, α * b κ * y' c κ) ≤ r * Real.exp (∑ κ, α * b κ * y c κ) :=
    fun y y' h1 h2 c hc => by
      rw [hr, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      rw [← add_sum_erase _ _ (mem_univ θ), ← add_sum_erase univ (fun κ => α * b κ * y c κ)
        (mem_univ θ), sum_congr rfl fun κ hκ => by rw [h1 c hc κ (ne_of_mem_erase hκ)]]
      have := mul_le_mul_of_nonneg_left (h2 c hc) (mul_nonneg hα hθ)
      linarith
  have k1 := key x x' h fun c hc => by linarith [(hx c hc).1, (hx' c hc).2]
  have k2 := key x' x (fun c hc κ hκ => (h c hc κ hκ).symm) fun c hc => by
    linarith [(hx' c hc).1, (hx c hc).2]
  have split : ∀ y : A → Θ → ℝ, (l.map fun c => Real.exp (∑ κ, α * b κ * y c κ)).sum =
      Real.exp (∑ κ, α * b κ * y a κ) +
        ((l.erase a).map fun c => Real.exp (∑ κ, α * b κ * y c κ)).sum := fun y => by
    have := ((List.perm_cons_erase ha).map fun c => Real.exp (∑ κ, α * b κ * y c κ)).sum_eq
    rwa [List.map_cons, List.sum_cons] at this
  have nn : ∀ y : A → Θ → ℝ,
      0 ≤ ((l.erase a).map fun c => Real.exp (∑ κ, α * b κ * y c κ)).sum := fun y =>
    List.sum_nonneg fun z hz => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hz
      exact (Real.exp_pos _).le
  rw [meanRule, sumRule, actProb_luceRule _ hm.nodup _ ha, actProb_luceRule _ hm.nodup _ ha,
    split, split]
  refine (ratio_shift (r := r) (Real.exp_pos _) (nn x) hr1 (Real.exp_pos _) (nn x') (k1 a ha)
    ?_).trans (add_le_add le_rfl (half_tanh ht))
  rw [← List.sum_map_mul_left]
  exact List.sum_le_sum fun c hc => k2 c (List.mem_of_mem_erase hc)

end SafeAgents.Constrained.Wishes
