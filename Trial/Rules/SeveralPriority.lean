import Trial.Rules.SeveralVersions
import Trial.Rules.ConstrainedPriority

/-!
# Several constraints: one strictly before another (trial, for review)

Ruling 91 leaves open how a loss of long-term power is exchanged against a loss of steerability. One
answer is that there is no exchange: the first comes strictly before the second. This file says what
that costs, for any two constraints `p` and `j` of a rule that reads several.

* `PriorityOver t p j`: of two actions that are alike apart from `p` and `j`, the one that meets the
  target of `p` is more probable than the one below it, whatever their levels of `j`.
* `ContMany`: the probabilities depend continuously on the data.
* `MattersBeside t p j`: where all actions just meet the target of `p` and differ only in `j`, some
  probability changes with the levels of `j`.

**What is proved**

* The three do not hold together (`priority_excl`). It is the theorem on one constraint and
  assistance (`strictPriority_excl_at`), read on the pairs of the levels of `p` and `j` (`pairOf`).
* A rule of the exponential form, which is continuous, has `PriorityOver t p j` exactly if the
  shortfall of `p` counts and `j` does not count at all (`several_priority_iff`). So in this form
  either the two are exchanged, at the rate of their factors, or the second has no effect.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `pairData`, `pairOf`, `PriorityOver`, `ContMany`, `MattersBeside`.
-/

namespace SafeAgents.Constrained

variable {I A : Type}

/-! ### Two constraints of a rule with several -/

/-- **Data in which only two constraints vary.**

* `I`, `[DecidableEq I]`: the constraints
* `z`: the levels of all others, and the assistance value
* `p`, `j`: the two constraints
* `y`: the levels of `p` and of `j`

The result is the data of an action. -/
def pairData [DecidableEq I] (z : ManyData I) (p j : I) (y : ℝ × ℝ) : ManyData I :=
  (Function.update (Function.update z.1 p y.1) j y.2, z.2)

/-- **The rule on pairs of levels** that a rule for several constraints gives if only two
constraints vary.

* `I`, `[DecidableEq I]`, `A`: the constraints and the actions
* `z`: the levels of all others, and the assistance value
* `p`, `j`: the two constraints
* `R`: the rule

The result is a rule that reads a pair of numbers of each action. -/
def pairOf [DecidableEq I] (z : ManyData I) (p j : I) (R : DataRule (ManyData I) A) :
    DataRule (ℝ × ℝ) A := fun l x => R l fun a => pairData z p j (x a)

/-- **The constraint `p` comes strictly before the constraint `j`**: of two actions that are alike
apart from these two, the one that meets the target of `p` is more probable than the one below it.

* `I`, `A`: the constraints and the actions
* `t`: the targets
* `p`, `j`: the two constraints
* `R`: the rule

The result is a proposition. -/
def PriorityOver (t : I → ℝ) (p j : I) (R : DataRule (ManyData I) A) : Prop :=
  ∀ l x, IsMenu Set.univ l x → ∀ a ∈ l, ∀ b ∈ l, (∀ i, i ≠ p → i ≠ j → (x a).1 i = (x b).1 i) →
    (x a).2 = (x b).2 → (x b).1 p < t p → t p ≤ (x a).1 p → actProb R l x b < actProb R l x a

/-- **The rule is continuous in the data**: at every menu the probability of each action depends
continuously on all levels and assistance values.

* `I`, `A`: the constraints and the actions
* `R`: the rule

The result is a proposition. -/
def ContMany (R : DataRule (ManyData I) A) : Prop :=
  ∀ l : List A, l ≠ [] → l.Nodup → ∀ a ∈ l, Continuous fun x : A → ManyData I => actProb R l x a

/-- **The constraint `j` matters where `p` is just met**: at some menu whose actions all just meet
the target of `p` and differ only in `j`, a probability changes with the levels of `j`.

* `I`, `[DecidableEq I]`, `A`: the constraints and the actions
* `t`: the targets
* `p`, `j`: the two constraints
* `R`: the rule

The result is a proposition. -/
def MattersBeside [DecidableEq I] (t : I → ℝ) (p j : I) (R : DataRule (ManyData I) A) : Prop :=
  ∃ (z : ManyData I) (l : List A) (u u' : A → ℝ), l.Nodup ∧ ∃ a ∈ l,
    actProb R l (fun a => pairData z p j (t p, u a)) a ≠
      actProb R l (fun a => pairData z p j (t p, u' a)) a

/-- the level of `p` in data in which only `p` and `j` vary.

* `I`: the constraints (implicit)
* `[DecidableEq I]`: equality in `I` can be decided
* `h`: `p ≠ j`
* `z`, `p`, `j`, `y`: as in `pairData`, with `h`: `p` is not `j`

The result is the equation. -/
theorem pairData_fst [DecidableEq I] (z : ManyData I) {p j : I} (h : p ≠ j) (y : ℝ × ℝ) :
    (pairData z p j y).1 p = y.1 := by
  show Function.update (Function.update z.1 p y.1) j y.2 p = y.1
  rw [Function.update_of_ne h, Function.update_self]

/-- the level of a third constraint in such data.

* `I`: the constraints (implicit)
* `[DecidableEq I]`: equality in `I` can be decided
* `h1`, `h2`: `i ≠ p`; `i ≠ j`
* `z`, `p`, `j`, `y`: as in `pairData`
* `i`: a constraint (implicit), with `h1`, `h2`: it is neither `p` nor `j`

The result is the equation. -/
theorem pairData_other [DecidableEq I] (z : ManyData I) {p j i : I} (h1 : i ≠ p) (h2 : i ≠ j)
    (y : ℝ × ℝ) : (pairData z p j y).1 i = z.1 i := by
  show Function.update (Function.update z.1 p y.1) j y.2 i = z.1 i
  rw [Function.update_of_ne h2, Function.update_of_ne h1]

/-- **Strict priority, continuity and an effect of the second constraint exclude each other.**

* `h`, `hR`: `p ≠ j`; `DataRule.IsRuleOn Set.univ R`
* `I`, `[DecidableEq I]`, `A`: the constraints and the actions
* `t`: the targets
* `p`, `j`: the two constraints (implicit), with `h`: they differ
* `R`: the rule (implicit), with `hR`: it obeys the laws of a rule

The result is the negation of the conjunction. -/
theorem priority_excl [DecidableEq I] (t : I → ℝ) {p j : I} (h : p ≠ j)
    {R : DataRule (ManyData I) A} (hR : R.IsRuleOn Set.univ) :
    ¬ (PriorityOver t p j R ∧ ContMany R ∧ MattersBeside t p j R) := by
  rintro ⟨hs, hc, z, l, u, u', hn, a, ha, hne⟩
  have menu : ∀ {l : List A} {x : A → ℝ × ℝ}, IsMenu Set.univ l x →
      IsMenu Set.univ l fun a => pairData z p j (x a) := fun hm =>
    ⟨hm.ne_nil, hm.nodup, fun _ _ => Set.mem_univ _⟩
  have hR' : (pairOf z p j R).IsRuleOn Set.univ :=
    { onList := fun l x a hm hx => hR.onList l _ a (menu hm) hx
      reads := fun l x x' hm hx => hR.reads l _ _ (menu hm) fun a ha => by rw [hx a ha]
      prob := fun l x hm => hR.prob l _ (menu hm) }
  have hs' : StrictPriority (t p) (pairOf z p j R) := fun l x hm a ha b hb h1 h2 =>
    hs l _ (menu hm) a ha b hb
      (fun i hi hj => by rw [pairData_other z hi hj, pairData_other z hi hj]) rfl
      (by rw [pairData_fst z h]; exact h1) (by rw [pairData_fst z h]; exact h2)
  have hc' : ContRule (pairOf z p j R) := fun l h1 h2 a ha => by
    have g1 : Continuous fun y : ℝ × ℝ =>
        (Function.update (Function.update z.1 p y.1) j y.2 : I → ℝ) := by
      refine continuous_pi fun i => ?_
      by_cases hj : i = j
      · subst hj
        simpa using continuous_snd
      · by_cases hp : i = p
        · subst hp
          simpa [Function.update_of_ne hj] using continuous_fst
        · simpa [Function.update_of_ne hj, Function.update_of_ne hp] using continuous_const
    have g : Continuous fun y : ℝ × ℝ => pairData z p j y := g1.prodMk continuous_const
    exact (hc l h1 h2 a ha).comp (continuous_pi fun a => g.comp (continuous_apply a))
  have hl : l ≠ [] := List.ne_nil_of_mem ha
  exact strictPriority_excl_at hR' ⟨hs', hc', l, fun a => (t p, u a), fun a => (t p, u' a),
    ⟨hl, hn, fun _ _ => Set.mem_univ _⟩, ⟨hl, hn, fun _ _ => Set.mem_univ _⟩,
    fun _ _ => ⟨rfl, rfl⟩, a, ha, hne⟩

/-! ### The exponential form -/

/-- the odds of two actions of a Luce rule: one is more probable exactly if its weight is greater.

* `hv`, `hm`, `ha`, `hb`: `∀ (y : V), 0 < v y`; `IsMenu Set.univ l x`; `a ∈ l`; `b ∈ l`
* `V`, `A`: the data and the actions (implicit)
* `v`: the weights (implicit), with `hv`: positive
* `l`, `x`: the menu (implicit), with `hm`: it is one
* `a`, `b`: two of its actions (implicit), with `ha`, `hb`

The result is the equivalence. -/
theorem luce_prob_lt_iff {V : Type} {v : V → ℝ} (hv : ∀ y, 0 < v y) {l : List A} {x : A → V}
    (hm : IsMenu Set.univ l x) {a b : A} (ha : a ∈ l) (hb : b ∈ l) :
    actProb (luceRule v) l x b < actProb (luceRule v) l x a ↔ v (x b) < v (x a) := by
  rw [actProb_luceRule v hm.nodup x ha, actProb_luceRule v hm.nodup x hb]
  exact div_lt_div_iff_of_pos_right (sum_map_pos_of_pos hm.ne_nil fun c _ => hv _)

/-- the sum over all constraints, split into two of them and the others.

* `I`: the constraints (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `h`: `p ≠ j`
* `p`, `j`: the two constraints (implicit), with `h`: they differ
* `f`: the terms

The result is the equation. -/
theorem sum_two [Fintype I] [DecidableEq I] {p j : I} (h : p ≠ j) (f : I → ℝ) :
    ∑ i, f i = f p + f j + ∑ i ∈ (Finset.univ.erase p).erase j, f i := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ p),
    ← Finset.add_sum_erase _ f (Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ j⟩), add_assoc]

/-- **In the exponential form `p` comes strictly before `j` exactly if `j` does not count at all.**

* `h`, `hb`, `hc`: `p ≠ j`; `∀ (i : I), 0 ≤ b i`; `∀ (i : I), 0 ≤ c i`
* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `hA`: there are two different actions
* `t`: the targets
* `p`, `j`: the two constraints (implicit), with `h`: they differ
* `α`, `b`, `c`: the factors (`b` and `c` implicit), with `hb`, `hc`: not negative

The result is the equivalence. -/
theorem several_priority_iff [Fintype I] [DecidableEq I] (hA : ∃ a b : A, a ≠ b) (t : I → ℝ)
    {p j : I} (h : p ≠ j) (α : ℝ) {b c : I → ℝ} (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) :
    PriorityOver t p j (severalRule t α b c : DataRule (ManyData I) A) ↔
      0 < b p ∧ b j = 0 ∧ c j = 0 := by
  -- the comparison of two data in which only `p` and `j` vary
  have cmp : ∀ y y' : ManyData I, (∀ i, i ≠ p → i ≠ j → y.1 i = y'.1 i) → y.2 = y'.2 →
      (severalWeight t α b c y' < severalWeight t α b c y ↔
        (c p * max 0 (y'.1 p - t p) - b p * max 0 (t p - y'.1 p))
          + (c j * max 0 (y'.1 j - t j) - b j * max 0 (t j - y'.1 j)) <
        (c p * max 0 (y.1 p - t p) - b p * max 0 (t p - y.1 p))
          + (c j * max 0 (y.1 j - t j) - b j * max 0 (t j - y.1 j))) := fun y y' h1 h2 => by
    have e : ∑ i ∈ (Finset.univ.erase p).erase j,
        (c i * max 0 (y.1 i - t i) - b i * max 0 (t i - y.1 i)) =
          ∑ i ∈ (Finset.univ.erase p).erase j,
            (c i * max 0 (y'.1 i - t i) - b i * max 0 (t i - y'.1 i)) :=
      Finset.sum_congr rfl fun i hi => by
        rw [h1 i (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)]
    rw [severalWeight, severalWeight, Real.exp_lt_exp, sum_two h, sum_two h, e, h2,
      add_lt_add_iff_left, add_lt_add_iff_right]
  constructor
  · intro H
    -- the axiom for data in which only `p` and `j` vary
    have key : ∀ y y' : ℝ × ℝ, y'.1 < t p → t p ≤ y.1 →
        (c p * max 0 (y'.1 - t p) - b p * max 0 (t p - y'.1))
          + (c j * max 0 (y'.2 - t j) - b j * max 0 (t j - y'.2)) <
        (c p * max 0 (y.1 - t p) - b p * max 0 (t p - y.1))
          + (c j * max 0 (y.2 - t j) - b j * max 0 (t j - y.2)) := fun y y' h1 h2 => by
      obtain ⟨l, x, a₁, a₂, hl, m1, m2, hx1, hx2⟩ := exists_menu hA
        (pairData ((t, 0) : ManyData I) p j y) (pairData (t, 0) p j y')
      have g1 : ∀ i, i ≠ p → i ≠ j → (x a₁).1 i = (x a₂).1 i := fun i hi hj => by
        rw [hx1, hx2, pairData_other _ hi hj, pairData_other _ hi hj]
      have g2 : (x a₁).2 = (x a₂).2 := by rw [hx1, hx2]; rfl
      have g3 := H l x hl a₁ m1 a₂ m2 g1 g2 (by rw [hx2, pairData_fst _ h]; exact h1)
        (by rw [hx1, pairData_fst _ h]; exact h2)
      have g4 := (cmp _ _ g1 g2).1 ((luce_prob_lt_iff (severalWeight_pos t α b c) hl m1 m2).1 g3)
      have e : ∀ y : ℝ × ℝ, (pairData ((t, 0) : ManyData I) p j y).1 j = y.2 := fun y =>
        Function.update_self _ _ _
      rwa [hx1, hx2, pairData_fst _ h, pairData_fst _ h, e, e] at g4
    -- `a` just meets the target of `p`, `b` lies one unit below it
    have k : ∀ u u' : ℝ, -b p + (c j * max 0 (u' - t j) - b j * max 0 (t j - u')) <
        c j * max 0 (u - t j) - b j * max 0 (t j - u) := fun u u' => by
      have g := key (t p, u) (t p - 1, u') (by show t p - 1 < t p; linarith) le_rfl
      simp only [sub_self, max_self, mul_zero, zero_add] at g
      rw [max_eq_left (by linarith : t p - 1 - t p ≤ 0),
        max_eq_right (by linarith : 0 ≤ t p - (t p - 1)), mul_zero, zero_sub] at g
      linarith
    have hp : 0 < b p := by
      have g := k (t j) (t j)
      simp only [sub_self, max_self, mul_zero] at g
      linarith
    refine ⟨hp, ?_, ?_⟩
    · by_contra hne
      have h0 : 0 < b j := lt_of_le_of_ne (hb j) (Ne.symm hne)
      have hd : 0 ≤ b p / b j := div_nonneg hp.le h0.le
      have g := k (t j - b p / b j) (t j)
      rw [sub_self, max_self, mul_zero, mul_zero,
        max_eq_left (by linarith : t j - b p / b j - t j ≤ 0),
        max_eq_right (by linarith : 0 ≤ t j - (t j - b p / b j)), mul_zero, sub_sub_cancel,
        mul_div_cancel₀ _ h0.ne'] at g
      linarith
    · by_contra hne
      have h0 : 0 < c j := lt_of_le_of_ne (hc j) (Ne.symm hne)
      have hd : 0 ≤ b p / c j := div_nonneg hp.le h0.le
      have g := k (t j) (t j + b p / c j)
      rw [sub_self, max_self, mul_zero, mul_zero,
        max_eq_right (by linarith : 0 ≤ t j + b p / c j - t j),
        max_eq_left (by linarith : t j - (t j + b p / c j) ≤ 0), mul_zero, add_sub_cancel_left,
        mul_div_cancel₀ _ h0.ne'] at g
      linarith
  · rintro ⟨hp, h1, h2⟩ l x hm a ha b' hb' g1 g2 g3 g4
    refine (luce_prob_lt_iff (severalWeight_pos t α b c) hm ha hb').2 ((cmp _ _ g1 g2).2 ?_)
    rw [h1, h2, max_eq_left (by linarith : (x b').1 p - t p ≤ 0),
      max_eq_right (by linarith : 0 ≤ t p - (x b').1 p),
      max_eq_left (by linarith : t p - (x a).1 p ≤ 0)]
    have g5 := mul_pos hp (sub_pos.2 g3)
    have g6 := mul_nonneg (hc p) (le_max_left 0 ((x a).1 p - t p))
    linarith

end SafeAgents.Constrained
