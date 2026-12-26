import Trial.Rules.SeveralVersions
import Trial.Rules.ConstrainedGuarantee

/-!
# Several constraints: how much the rule can lose at one choice (trial, for review)

The rule is soft, so no target is kept for certain. This file bounds the expected shortfalls at one
choice, for the form without surplus terms: `π(a) ∝ exp(α q(a) − ∑_i b_i d_i(a))`, where `d_i(a)` is
the shortfall of the constraint `i` after the action `a`. `N` is the number of available actions,
and no action gives more than `U` units of assistance more than the action `a₀`.

* **One budget for all constraints** (`several_budget`): for every available action `a₀`,
  `∑_i b_i E[d_i] ≤ ∑_i b_i d_i(a₀) + α U + log N`.
* So if some action meets all targets, all expected shortfalls together, each times its factor, are
  at most `α U + log N`; the bound does not grow with the number of constraints (`several_kept`),
  and `E[d_i] ≤ (α U + log N)/b_i` for each (`several_each`).
* If no action meets all targets, the shortfalls that cannot be avoided together enter the budget.
  An action `a₀` that keeps long-term power then gives, for the version with constant factors
  (`stayFactors`), `E[d_p] ≤ m (α U + ∑_{j ≠ p} β_j d_j(a₀) + log N)/K`: a fixed share of the margin
  (`stay_share`). For the version that gives way (`yieldFactors`) the bound is `max(m, e) (w (α U +
  ∑_{j ≠ p} β_j d_j(a₀)) + log N)/K` with `w = min(1, m/h)` (`yield_share`): near the critical level
  the other constraints and assistance take nothing from it.

These are bounds of means at one choice; losses over a play are not treated here.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definition for
review: `meanShort`.
-/

namespace SafeAgents.Constrained

variable {I A : Type}

/-! ### A fact on Boltzmann laws -/

/-- **The mean difference between the score of any one action and the score that is drawn is at most
`log N`.**

* `hn`, `hb`: `l.Nodup`; `b ∈ l`
* `V`, `A`: the data and the actions (implicit)
* `f`: the score of a datum; the weights are `e^f`
* `l`: the menu (implicit), with `hn`: no action is listed twice
* `x`: the data of the actions
* `b`: an available action (implicit), with `hb`

The result is the inequality. -/
theorem luce_regret {V : Type} (f : V → ℝ) {l : List A} (hn : l.Nodup) (x : A → V) {b : A}
    (hb : b ∈ l) : meanOn l (actProb (luceRule fun y => Real.exp (f y)) l x)
      (fun a => f (x b) - f (x a)) ≤ Real.log l.length := by
  have hl : l ≠ [] := List.ne_nil_of_mem hb
  have hm : IsMenu Set.univ l x := ⟨hl, hn, fun _ _ => Set.mem_univ _⟩
  have h1 : (l.map fun a => actProb (luceRule fun y => Real.exp (f y)) l x a).sum = 1 :=
    (luceRule_isRuleOn fun y _ => Real.exp_pos (f y)).sum_actProb hm
  have hZ : 0 < (l.map fun a => Real.exp (f (x a))).sum :=
    sum_map_pos_of_pos hl fun _ _ => Real.exp_pos _
  have hN : (0 : ℝ) < l.length := Nat.cast_pos.2 (List.length_pos_iff.2 hl)
  have hbZ : f (x b) ≤ Real.log (l.map fun a => Real.exp (f (x a))).sum :=
    (Real.le_log_iff_exp_le hZ).2 (List.single_le_sum
      (fun y hy => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy; exact (Real.exp_pos _).le) _
      (List.mem_map_of_mem hb))
  have key : ∀ a ∈ l, actProb (luceRule fun y => Real.exp (f y)) l x a * (f (x b) - f (x a)) ≤
      (1 / (l.length : ℝ) - actProb (luceRule fun y => Real.exp (f y)) l x a)
        + actProb (luceRule fun y => Real.exp (f y)) l x a * Real.log l.length := by
    intro a ha
    have e := actProb_luceRule (fun y => Real.exp (f y)) hn x ha
    have hp : 0 < actProb (luceRule fun y => Real.exp (f y)) l x a := by
      rw [e]
      exact div_pos (Real.exp_pos _) hZ
    have hlog : Real.log (actProb (luceRule fun y => Real.exp (f y)) l x a) =
        f (x a) - Real.log (l.map fun a => Real.exp (f (x a))).sum := by
      rw [e, Real.log_div (Real.exp_ne_zero _) hZ.ne', Real.log_exp]
    generalize actProb (luceRule fun y => Real.exp (f y)) l x a = q at hp hlog
    have h2 := Real.log_le_sub_one_of_pos (one_div_pos.2 (mul_pos hN hp))
    rw [one_div, Real.log_inv, Real.log_mul hN.ne' hp.ne'] at h2
    have h3 : f (x b) - f (x a) ≤ ((l.length : ℝ) * q)⁻¹ - 1 + Real.log l.length := by linarith
    calc q * (f (x b) - f (x a)) ≤ q * (((l.length : ℝ) * q)⁻¹ - 1 + Real.log l.length) :=
          mul_le_mul_of_nonneg_left h3 hp.le
      _ = (1 / (l.length : ℝ) - q) + q * Real.log l.length := by
          have h4 : q * ((l.length : ℝ) * q)⁻¹ = 1 / l.length := by field_simp
          rw [mul_add, mul_sub, mul_one, h4]
  refine (List.sum_le_sum key).trans (le_of_eq ?_)
  rw [List.sum_map_add, sum_map_diff, List.sum_map_mul_right, h1, List.map_const',
    List.sum_replicate, nsmul_eq_mul, mul_one_div_cancel hN.ne', sub_self, zero_add, one_mul]

/-- the mean of a sum with fixed factors is the sum of the means.

* `I`, `[Fintype I]`, `A`: the terms and the actions
* `l`, `p`: the menu and the probabilities
* `b`: the factors
* `d`: each term, as a function of the action

The result is the equation. -/
theorem mean_sum [Fintype I] (l : List A) (p : A → ℝ) (b : I → ℝ) (d : I → A → ℝ) :
    meanOn l p (fun a => ∑ i, b i * d i a) = ∑ i, b i * meanOn l p (d i) := by
  induction l with
  | nil => simp [meanOn]
  | cons a l ih =>
    simp only [meanOn, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

/-! ### The budget -/

/-- **The expected shortfall of one constraint** at a choice.

* `I`, `A`: the constraints and the actions
* `T`: the targets
* `R`: the rule
* `l`, `x`: the menu with the data of its actions
* `i`: the constraint

The result is a number, at least 0 if the rule gives probabilities. -/
noncomputable def meanShort (T : I → ℝ) (R : DataRule (ManyData I) A) (l : List A)
    (x : A → ManyData I) (i : I) : ℝ :=
  meanOn l (actProb R l x) fun a => shortfall (T i) ((x a).1 i)

/-- **One budget for all constraints.** The expected shortfalls, each times its factor, are together
at most the shortfalls of any one action, each times its factor, plus `α U + log N`.

* `hα`, `hn`, `ha`, `hU`: `0 ≤ α`; `l.Nodup`; `a₀ ∈ l`; `∀ a ∈ l, (x a).2 - (x a₀).2 ≤ U`
* `I`, `[Fintype I]`, `A`: the constraints and the actions
* `T`: the targets
* `α`: the factor of assistance (implicit), with `hα`: not negative
* `b`: the factors of the shortfalls
* `l`: the menu (implicit), with `hn`: no action is listed twice
* `x`: the data of the actions
* `a₀`: an available action (implicit), with `ha`
* `U`: a bound (implicit), with `hU`: no action gives more than `U` units of assistance more than
  `a₀`

The result is the inequality. -/
theorem several_budget [Fintype I] (T : I → ℝ) {α : ℝ} (hα : 0 ≤ α) (b : I → ℝ) {l : List A}
    (hn : l.Nodup) (x : A → ManyData I) {a₀ : A} (ha : a₀ ∈ l) {U : ℝ}
    (hU : ∀ a ∈ l, (x a).2 - (x a₀).2 ≤ U) :
    ∑ i, b i * meanShort T (severalRule T α b 0) l x i ≤
      ∑ i, b i * shortfall (T i) ((x a₀).1 i) + α * U + Real.log l.length := by
  have hl : l ≠ [] := List.ne_nil_of_mem ha
  have hm : IsMenu Set.univ l x := ⟨hl, hn, fun _ _ => Set.mem_univ _⟩
  have hr : (severalRule T α b 0 : DataRule (ManyData I) A).IsRuleOn Set.univ :=
    luceRule_isRuleOn fun y _ => severalWeight_pos T α b 0 y
  have h1 : (l.map fun a => actProb (severalRule T α b 0) l x a).sum = 1 := hr.sum_actProb hm
  have h0 : ∀ a ∈ l, 0 ≤ actProb (severalRule T α b 0) l x a := fun a ha' =>
    (luceRule_axiomD3 (fun y _ => severalWeight_pos T α b 0 y) l x hm a ha').le
  -- the score of an action
  have hs : ∀ y : ManyData I, α * y.2 + ∑ i, ((0 : I → ℝ) i * max 0 (y.1 i - T i)
      - b i * max 0 (T i - y.1 i)) = α * y.2 - ∑ i, b i * shortfall (T i) (y.1 i) := fun y => by
    rw [Finset.sum_sub_distrib]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_sub, shortfall]
    ring
  have h2 := luce_regret (fun y : ManyData I => α * y.2 + ∑ i, ((0 : I → ℝ) i * max 0 (y.1 i - T i)
    - b i * max 0 (T i - y.1 i))) hn x ha
  have h3 : meanOn l (actProb (severalRule T α b 0) l x) (fun a =>
      ∑ i, b i * shortfall (T i) ((x a).1 i)
        - (∑ i, b i * shortfall (T i) ((x a₀).1 i) + α * U)) ≤ Real.log l.length := by
    refine (List.sum_le_sum fun a ha' => mul_le_mul_of_nonneg_left ?_ (h0 a ha')).trans h2
    simp only [hs]
    have := mul_le_mul_of_nonneg_left (hU a ha') hα
    linarith
  have h4 : ∀ (g : A → ℝ) (C : ℝ), meanOn l (actProb (severalRule T α b 0) l x) (fun a => g a - C) =
      meanOn l (actProb (severalRule T α b 0) l x) g - C := fun g C => by
    simp only [meanOn, mul_sub]
    rw [sum_map_diff, List.sum_map_mul_right, h1, one_mul]
  rw [h4, mean_sum] at h3
  simp only [meanShort]
  linarith

/-- **If some action meets all targets, the budget is `α U + log N`**, however many constraints
there are.

* `hα`, `hn`, `ha`, `h`: `0 ≤ α`; `l.Nodup`; `a₀ ∈ l`; `∀ (i : I), T i ≤ (x a₀).1 i`
* `hU`: `∀ a ∈ l, (x a).2 - (x a₀).2 ≤ U`
* `I`, `[Fintype I]`, `A`: the constraints and the actions
* `T`: the targets
* `α`: the factor of assistance (implicit), with `hα`: not negative
* `b`: the factors of the shortfalls
* `l`: the menu (implicit), with `hn`: no action is listed twice
* `x`: the data of the actions
* `a₀`: an available action (implicit), with `ha`, and `h`: it meets all targets
* `U`: a bound (implicit), with `hU`: no action gives more than `U` units of assistance more than
  `a₀`

The result is the inequality. -/
theorem several_kept [Fintype I] (T : I → ℝ) {α : ℝ} (hα : 0 ≤ α) (b : I → ℝ) {l : List A}
    (hn : l.Nodup) (x : A → ManyData I) {a₀ : A} (ha : a₀ ∈ l) (h : ∀ i, T i ≤ (x a₀).1 i) {U : ℝ}
    (hU : ∀ a ∈ l, (x a).2 - (x a₀).2 ≤ U) :
    ∑ i, b i * meanShort T (severalRule T α b 0) l x i ≤ α * U + Real.log l.length := by
  have h1 := several_budget T hα b hn x ha hU
  have h2 : ∑ i, b i * shortfall (T i) ((x a₀).1 i) = 0 := Finset.sum_eq_zero fun i _ => by
    rw [shortfall, max_eq_left (sub_nonpos.2 (h i)), mul_zero]
  rwa [h2, zero_add] at h1

/-- an expected shortfall is not negative.

* `I`, `A`: the constraints, the actions (implicit)
* `[Fintype I]`: `I` is finite
* `hn`: `l.Nodup`
* `T`, `α`, `b`: the targets and the factors
* `l`, `x`: the menu with the data of its actions
* `i`: the constraint

The result is the inequality. -/
theorem meanShort_nonneg [Fintype I] (T : I → ℝ) (α : ℝ) (b : I → ℝ) {l : List A} (hn : l.Nodup)
    (x : A → ManyData I) (i : I) : 0 ≤ meanShort T (severalRule T α b 0) l x i := by
  refine List.sum_nonneg fun y hy => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
  exact mul_nonneg (luceRule_axiomD3 (fun y _ => severalWeight_pos T α b 0 y) l x
    ⟨List.ne_nil_of_mem ha, hn, fun _ _ => Set.mem_univ _⟩ a ha).le (le_max_left _ _)

/-- **The expected shortfall of each single constraint.**

* `hα`, `hb`, `hn`, `ha`: `0 ≤ α`; `∀ (i : I), 0 ≤ b i`; `l.Nodup`; `a₀ ∈ l`
* `hU`, `hi`: `∀ a ∈ l, (x a).2 - (x a₀).2 ≤ U`; `0 < b i`
* `I`, `[Fintype I]`, `A`: the constraints and the actions
* `T`: the targets
* `α`: the factor of assistance (implicit), with `hα`: not negative
* `b`: the factors of the shortfalls (implicit), with `hb`: not negative
* `l`: the menu (implicit), with `hn`: no action is listed twice
* `x`: the data of the actions
* `a₀`: an available action (implicit), with `ha`
* `U`: a bound (implicit), with `hU`: no action gives more than `U` units of assistance more than
  `a₀`
* `i`: the constraint (implicit), with `hi`: its factor is positive

The result is the inequality; if `a₀` meets all targets, the sum in it is 0. -/
theorem several_each [Fintype I] (T : I → ℝ) {α : ℝ} (hα : 0 ≤ α) {b : I → ℝ} (hb : ∀ i, 0 ≤ b i)
    {l : List A} (hn : l.Nodup) (x : A → ManyData I) {a₀ : A} (ha : a₀ ∈ l) {U : ℝ}
    (hU : ∀ a ∈ l, (x a).2 - (x a₀).2 ≤ U) {i : I} (hi : 0 < b i) :
    meanShort T (severalRule T α b 0) l x i ≤
      (∑ i, b i * shortfall (T i) ((x a₀).1 i) + α * U + Real.log l.length) / b i := by
  rw [le_div_iff₀ hi, mul_comm]
  exact (Finset.single_le_sum (f := fun i => b i * meanShort T (severalRule T α b 0) l x i)
    (fun j _ => mul_nonneg (hb j) (meanShort_nonneg T α b hn x j)) (Finset.mem_univ i)).trans
      (several_budget T hα b hn x ha hU)

/-! ### The two versions -/

/-- **Where nothing gives way, long-term power loses on average a fixed share of the margin at
most.**

* `hα`, `hK`, `hβ`, `hm`: `0 ≤ α`; `0 < K`; `∀ (j : I), 0 ≤ β j`; `0 < m`
* `hn`, `ha`, `h`, `hU`: `l.Nodup`; `a₀ ∈ l`; `m ≤ (x a₀).1 p`; `∀ a ∈ l, (x a).2 - (x a₀).2 ≤ U`
* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `p`, `t`: the constraint that stands for long-term power, and the targets of the others
* `α`, `K`, `β`: the numbers of the version (implicit), with `hα`, `hβ`: not negative, `hK`:
  positive
* `m`: the margin (implicit), with `hm`: positive
* `l`: the menu (implicit), with `hn`: no action is listed twice
* `x`: the data of the actions
* `a₀`: an available action (implicit), with `ha`, and `h`: it keeps the margin
* `U`: a bound (implicit), with `hU`: no action gives more than `U` units of assistance more than
  `a₀`

The result is the bound; the sum holds the shortfalls of the others after `a₀`. -/
theorem stay_share [Fintype I] [DecidableEq I] (p : I) (t : I → ℝ) {α K : ℝ} {β : I → ℝ}
    (hα : 0 ≤ α) (hK : 0 < K) (hβ : ∀ j, 0 ≤ β j) {m : ℝ} (hm : 0 < m) {l : List A} (hn : l.Nodup)
    (x : A → ManyData I) {a₀ : A} (ha : a₀ ∈ l) (h : m ≤ (x a₀).1 p) {U : ℝ}
    (hU : ∀ a ∈ l, (x a).2 - (x a₀).2 ≤ U) :
    meanShort (aimAt p t m) (marginRule p t (stayFactors p α K β) m) l x p ≤
      m * ((∑ j ∈ Finset.univ.erase p, β j * shortfall (t j) ((x a₀).1 j) + α * U
        + Real.log l.length) / K) := by
  have hb : ∀ i, 0 ≤ (stayFactors p α K β).short m i :=
    (stayFactors_ok p hα hK.le hβ).short_nonneg m hm
  have hp : (stayFactors p α K β).short m p = K / m := Function.update_self _ _ _
  have h1 := several_each (aimAt p t m) hα hb hn x ha hU (i := p) (by rw [hp]; exact div_pos hK hm)
  have h2 : ∑ i, (stayFactors p α K β).short m i * shortfall (aimAt p t m i) ((x a₀).1 i) =
      ∑ j ∈ Finset.univ.erase p, β j * shortfall (t j) ((x a₀).1 j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), aimAt, Function.update_self, shortfall,
      max_eq_left (sub_nonpos.2 h), mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.ne_of_mem_erase hj
    rw [Function.update_of_ne hj']
    show Function.update β p (K / m) j * _ = _
    rw [Function.update_of_ne hj']
  rw [h2, hp] at h1
  refine h1.trans (le_of_eq ?_)
  field_simp

/-- **Where everything else gives way, near the critical level the others take nothing from
long-term power.**

* `hα`, `hK`, `hh`, `hβ`: `0 ≤ α`; `0 < K`; `0 < h`; `∀ (j : I), 0 ≤ β j`
* `hm`, `hn`, `ha`, `h₀`: `0 < m`; `l.Nodup`; `a₀ ∈ l`; `m ≤ (x a₀).1 p`
* `hU`: `∀ a ∈ l, (x a).2 - (x a₀).2 ≤ U`
* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `p`, `t`: the constraint that stands for long-term power, and the targets of the others
* `α`, `K`, `h`, `e`, `β`: the numbers of the version (implicit), with `hα`, `hβ`: not negative,
  `hK`, `hh`, `he`: positive
* `m`: the margin (implicit), with `hm`: positive
* `l`: the menu (implicit), with `hn`: no action is listed twice
* `x`: the data of the actions
* `a₀`: an available action (implicit), with `ha`, and `h₀`: it keeps the margin
* `U`: a bound (implicit), with `hU`: no action gives more than `U` units of assistance more than
  `a₀`

The result is the bound: the weight `min(1, m/h)` stands before what the others and assistance can
take. -/
theorem yield_share [Fintype I] [DecidableEq I] (p : I) (t : I → ℝ) {α K h e : ℝ} {β : I → ℝ}
    (hα : 0 ≤ α) (hK : 0 < K) (hh : 0 < h) (hβ : ∀ j, 0 ≤ β j) {m : ℝ} (hm : 0 < m) {l : List A}
    (hn : l.Nodup) (x : A → ManyData I) {a₀ : A} (ha : a₀ ∈ l) (h₀ : m ≤ (x a₀).1 p) {U : ℝ}
    (hU : ∀ a ∈ l, (x a).2 - (x a₀).2 ≤ U) :
    meanShort (aimAt p t m) (marginRule p t (yieldFactors p α K h e β) m) l x p ≤
      max m e * ((min 1 (m / h) * (∑ j ∈ Finset.univ.erase p, β j * shortfall (t j) ((x a₀).1 j)
        + α * U) + Real.log l.length) / K) := by
  have hok := yieldFactors_ok p (e := e) hα hK.le hh hβ
  have hM : 0 < max m e := hm.trans_le (le_max_left _ _)
  have hp : (yieldFactors p α K h e β).short m p = K / max m e := by
    show Function.update (fun j => min 1 (m / h) * β j) p (K / max m e) p = _
    rw [Function.update_self]
  have h1 := several_each (aimAt p t m) (hok.assist_nonneg m hm) (hok.short_nonneg m hm) hn x ha hU
    (i := p) (by rw [hp]; exact div_pos hK hM)
  have h2 : ∑ i, (yieldFactors p α K h e β).short m i * shortfall (aimAt p t m i) ((x a₀).1 i) =
      min 1 (m / h) * ∑ j ∈ Finset.univ.erase p, β j * shortfall (t j) ((x a₀).1 j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), aimAt, Function.update_self, shortfall,
      max_eq_left (sub_nonpos.2 h₀), mul_zero, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.ne_of_mem_erase hj
    rw [Function.update_of_ne hj']
    show Function.update (fun j => min 1 (m / h) * β j) p (K / max m e) j * _ = _
    rw [Function.update_of_ne hj', mul_assoc]
  have h3 : (yieldFactors p α K h e β).assist m = min 1 (m / h) * α := rfl
  rw [h2, hp, h3] at h1
  refine h1.trans (le_of_eq ?_)
  field_simp

end SafeAgents.Constrained
