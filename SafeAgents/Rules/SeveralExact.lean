import SafeAgents.Rules.SeveralFormIff

/-!
# Several constraints, some of which ask for a level and not for more: converse, unique numbers

`SeveralForm.lean` derives the form of a rule that assists softly and is held back by several
quantities `x_i`, where more of each quantity is at least as good. Some quantities may instead be
meant to come **near** a target and not above it; the set `E` of these is given. An example is a
wish of a person that is met by a certain chance of success, and not better met by a greater one.

**One axiom changes**: Pareto monotony (`SeveralAxiom.HoldsExact`, case `pareto`). It now reads: an
action is at least as probable if it is at least as good in everything, where "at least as good"
(`AsGood`) means

* for a quantity outside `E`: at least as much of it;
* for a quantity in `E`: at least as near to the target, on the same side of it;
* at least as much assistance.

Nothing is said about a level below the target compared with one above it.

**What is proved**, for finitely many constraints and at least three actions
(`exactForm_iff_unique`): the axioms hold if and only if the rule has the form

`π(a) ∝ exp(α q(a) + ∑_i (c_i max(0, x_i(a) − t_i) − b_i max(0, t_i − x_i(a))))`

with `α, b_i ≥ 0`, `c_i ≥ 0` for `i` outside `E` and `c_i ≤ 0` for `i` in `E`; and then for exactly
one choice of these numbers. So the losses for "too little" and "too much" are both proportional to
the distance, each with a strength of its own. If `E` is empty, this is `severalForm_iff_unique`
(`holdsExact_none`). That the axioms force the form is `exactForm_of_axioms` in `SeveralForm.lean`.
-/

namespace SafeAgents.Constrained

variable {I A : Type}

/-! ### The form meets the axioms -/

/-- the weights of the form are at least as great for data that are at least as good.

* `I`, `[Fintype I]`: the constraints, finitely many
* `t`, `E`: as in `AsGood`
* `α`, `b`, `c`: the factors (implicit), with `hα`, `hb`: `α` and `b_i` are not negative, and `hE`,
  `hE'`: `c_i` is not positive in `E` and not negative outside
* `y`, `z`, `h`: the data of two actions; those of the first are at least as good

The result is the inequality. -/
theorem severalWeight_asGood [Fintype I] (t : I → ℝ) (E : I → Prop) {α : ℝ} {b c : I → ℝ}
    (hα : 0 ≤ α) (hb : ∀ i, 0 ≤ b i) (hE : ∀ i, E i → c i ≤ 0) (hE' : ∀ i, ¬ E i → 0 ≤ c i)
    {y z : ManyData I} (h : AsGood t E y z) :
    severalWeight t α b c z ≤ severalWeight t α b c y := by
  refine Real.exp_le_exp.2 (add_le_add (mul_le_mul_of_nonneg_left h.1 hα)
    (Finset.sum_le_sum fun i _ => ?_))
  rcases h.2 i with ⟨g, g1⟩ | ⟨g, ⟨g1, g2⟩ | ⟨g1, g2⟩⟩
  · exact sub_le_sub
      (mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_right g1 _)) (hE' i g))
      (mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_left g1 _)) (hb i))
  · rw [max_eq_left (sub_nonpos.2 (g1.trans g2)), max_eq_left (sub_nonpos.2 g2)]
    exact sub_le_sub_left
      (mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_left g1 _)) (hb i)) _
  · rw [max_eq_left (sub_nonpos.2 (g1.trans g2)), max_eq_left (sub_nonpos.2 g1)]
    exact sub_le_sub_right (mul_le_mul_of_nonpos_left
      (max_le_max le_rfl (sub_le_sub_right g2 _)) (hE i g)) _

/-- **Every rule of the form meets the axioms**, with levels that are to be met.

* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `t`, `E`: as in `AsGood`
* `α`, `b`, `c`: the factors (implicit), with `hα`, `hb`: `α` and `b_i` are not negative, and `hE`,
  `hE'`: `c_i` is not positive in `E` and not negative outside
* `X`: the axiom

The result is that the rule meets the axiom. -/
theorem severalRule_holdsExact [Fintype I] [DecidableEq I] (t : I → ℝ) (E : I → Prop) {α : ℝ}
    {b c : I → ℝ} (hα : 0 ≤ α) (hb : ∀ i, 0 ≤ b i) (hE : ∀ i, E i → c i ≤ 0)
    (hE' : ∀ i, ¬ E i → 0 ≤ c i) (X : SeveralAxiom I) :
    X.HoldsExact t E (severalRule t α b c : DataRule (ManyData I) A) := by
  by_cases hX : X = .pareto
  · subst hX
    exact fun l x hm a ha b' hb' h => luce_mono (severalWeight_pos t α b c) hm ha hb'
      (severalWeight_asGood t E hα hb hE hE' h)
  · have h := severalRule_holds_any (A := A) t α b c X hX
    cases X with
    | pareto => exact absurd rfl hX
    | _ => exact h

/-- a rule with the same probabilities as one that meets an axiom meets it.

* `I`, `[DecidableEq I]`, `A`: the constraints and the actions
* `t`, `E`: as in `AsGood`
* `R`, `R'`, `h`: two rules with the same probabilities
* `X`, `H`: an axiom that the second rule meets

The result is that the first rule meets it. -/
theorem holdsExact_of_same [DecidableEq I] {t : I → ℝ} {E : I → Prop}
    {R R' : DataRule (ManyData I) A} (h : SameOn Set.univ R R') {X : SeveralAxiom I}
    (H : X.HoldsExact t E R') : X.HoldsExact t E R := by
  cases X with
  | pareto =>
    intro l x hm a ha b hb g
    rw [h l x hm a ha, h l x hm b hb]
    exact H l x hm a ha b hb g
  | positive => exact holds_of_same (X := .positive) (t := t) h H
  | luce => exact holds_of_same (X := .luce) (t := t) h H
  | assistance => exact holds_of_same (X := .assistance) (t := t) h H
  | below i => exact holds_of_same (X := .below i) (t := t) h H
  | above i => exact holds_of_same (X := .above i) (t := t) h H

/-- **The axioms hold exactly for the rules of the form, each with exactly one choice of its
numbers**, if some levels are to be met and not exceeded.

* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `hA`: there are three different actions
* `t`: the targets
* `E`: the constraints whose level is to come near the target and not above it
* `R`, `hR`: the rule, which obeys the laws of a rule on all data

The result is the equivalence; the numbers are the triple of `α`, `b` and `c`, where `c_i` is the
strength of the loss for "too much", times `−1`, if `i` is in `E`. -/
theorem exactForm_iff_unique [Fintype I] [DecidableEq I]
    (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (t : I → ℝ) (E : I → Prop)
    {R : DataRule (ManyData I) A} (hR : R.IsRuleOn Set.univ) :
    (∀ X : SeveralAxiom I, X.HoldsExact t E R) ↔
      ∃! p : ℝ × (I → ℝ) × (I → ℝ), (0 ≤ p.1 ∧ (∀ i, 0 ≤ p.2.1 i) ∧ (∀ i, E i → p.2.2 i ≤ 0) ∧
        ∀ i, ¬ E i → 0 ≤ p.2.2 i) ∧ SameOn Set.univ R (severalRule t p.1 p.2.1 p.2.2) := by
  constructor
  · intro H
    obtain ⟨α, b, c, hα, hb, hc, hc', hs⟩ := exactForm_of_axioms hA hR H
    refine ⟨(α, b, c), ⟨⟨hα, hb, hc, hc'⟩, hs⟩, fun p hp => ?_⟩
    obtain ⟨a₀, b₀, _, hab, -, -⟩ := hA
    obtain ⟨h1, h2, h3⟩ := severalRule_unique (A := A) ⟨a₀, b₀, hab⟩ (t := t)
      fun l x hm a ha => (hp.2 l x hm a ha).symm.trans (hs l x hm a ha)
    exact Prod.ext h1 (Prod.ext h2 h3)
  · rintro ⟨p, ⟨⟨hα, hb, hc, hc'⟩, hs⟩, -⟩ X
    exact holdsExact_of_same hs (severalRule_holdsExact t E hα hb hc hc' X)

end SafeAgents.Constrained
