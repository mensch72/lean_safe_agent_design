import SafeAgents.Rules.ConstrainedFormNames

/-!
# Several constraints at once: the form of the rule

The robot assists softly and is constrained by more than one quantity: the long-term power of the
humans, its own steerability (ruling 91), its responsibility for an outcome. For each constraint `i`
an action `a` leads to a level `x_i(a)`, where more is better (for a quantity to be kept low, take
its negative), and there is a target `t_i`. The assistance value of the action is `q(a)`. As in
`SafeAgents/Rules/ConstrainedForm.lean` the targets are given.

**The form** (`severalRule`):

`π(a) ∝ exp(α q(a) + ∑_i (c_i max(0, x_i(a) − t_i) − b_i max(0, t_i − x_i(a))))`, `α, b_i, c_i ≥ 0`.

Every constraint has a shortfall term and a surplus term of its own, and none of them depends on the
other levels or on assistance.

**The axioms** (`SeveralAxiom`): (D3), positive probabilities; (D4), Luce's axiom; Pareto monotony
in all levels and in assistance; a common summand of the assistance values changes nothing; and for
each constraint `i`: where no action lies above the target `t_i`, a common shift of the levels `x_i`
that keeps this so changes nothing, and the same where no action lies below it.

**What is proved**, for finitely many constraints and at least three actions:

* Here: the axioms force the form (`severalForm_of_axioms`). So that the terms of the constraints
  simply add up is not an assumption: it follows from the axioms on one constraint each.
* Here, too: the same if some of the levels are to come near their targets and not above them
  (`exactForm_of_axioms`). Then "at least as good" (`AsGood`) means for such a level: at least as
  near to the target, on the same side of it; and `c_i ≤ 0`. The case where no level is of this kind
  gives `severalForm_of_axioms`. More on it in `SeveralExact.lean`.
* In `SeveralFormIff.lean`: every rule of the form meets the axioms, and the numbers `α`, `b_i`,
  `c_i` are unique (`severalForm_iff_unique`); none of the axioms follows from the others, if there
  is a constraint (`severalForm_independent`); "above the target more is not better" holds exactly
  if `c_i = 0` (`enoughAt_iff`).

Definitions: `ManyData`, `shiftAt`, `severalWeight`, `severalRule`, `SeveralAxiom`,
`SeveralAxiom.Holds`, `AsGood`, `SeveralAxiom.HoldsExact`.
-/

namespace SafeAgents.Constrained

variable {I A : Type}

/-! ### The data, the rule, the axioms -/

/-- **What a rule with several constraints reads of an action**: for each constraint the level that
the action leads to, and the assistance value of the action.

* `I`: the constraints

The result is the type of pairs of a family of levels and a number. -/
abbrev ManyData (I : Type) : Type := (I → ℝ) × ℝ

/-- **A shift of one level.**

* `I`, `[DecidableEq I]`: the constraints, which can be compared
* `i`: the constraint whose level is shifted
* `k`: the shift
* `y`: the data of an action

The result is `y` with `y_i + k` in the place of `y_i`. -/
def shiftAt [DecidableEq I] (i : I) (k : ℝ) (y : ManyData I) : ManyData I :=
  (Function.update y.1 i (y.1 i + k), y.2)

/-- **The weight of an action**, `exp(α q + ∑_i (c_i max(0, x_i − t_i) − b_i max(0, t_i − x_i)))`.

* `I`, `[Fintype I]`: the constraints, finitely many
* `t`: the targets
* `α`: the factor of assistance
* `b`: the factors of the shortfalls
* `c`: the factors of the surpluses
* `y`: the data of the action

The result is a positive number. -/
noncomputable def severalWeight [Fintype I] (t : I → ℝ) (α : ℝ) (b c : I → ℝ) (y : ManyData I) :
    ℝ :=
  Real.exp (α * y.2 + ∑ i, (c i * max 0 (y.1 i - t i) - b i * max 0 (t i - y.1 i)))

/-- **The rule with several constraints**: probabilities in proportion to `severalWeight`.

* `I`, `[Fintype I]`, `A`: the constraints and the actions
* `t`, `α`, `b`, `c`: the targets and the factors, as in `severalWeight`

The result is a rule on the data of the actions. -/
noncomputable def severalRule [Fintype I] (t : I → ℝ) (α : ℝ) (b c : I → ℝ) :
    DataRule (ManyData I) A := luceRule (severalWeight t α b c)

/-- **The names of the axioms** on a rule with several constraints.

* `I`: the constraints -/
inductive SeveralAxiom (I : Type) : Type
  /-- (D3): every available action has a positive probability -/
  | positive
  /-- (D4): Luce's axiom -/
  | luce
  /-- Pareto monotone: an action that is at least as good in every level and in assistance is at
  least as probable -/
  | pareto
  /-- a common summand of the assistance values changes nothing -/
  | assistance
  /-- where no action lies above the target of the constraint, only differences of its levels count
  * `i`: the constraint whose level is shifted -/
  | below (i : I)
  /-- where no action lies below the target of the constraint, only differences of its levels count
  * `i`: the constraint whose level is shifted -/
  | above (i : I)

/-- **What an axiom of the list says** of a rule at given targets.

* `I`, `[DecidableEq I]`, `A`: the constraints and the actions
* `t`: the targets
* `R`: the rule
* the last argument: the axiom

The result is a proposition. -/
def SeveralAxiom.Holds [DecidableEq I] (t : I → ℝ) (R : DataRule (ManyData I) A) :
    SeveralAxiom I → Prop
  | .positive => AxiomD3 Set.univ R
  | .luce => AxiomD4 Set.univ R
  | .pareto => ∀ l x, IsMenu Set.univ l x → ∀ a ∈ l, ∀ b ∈ l, (x b).1 ≤ (x a).1 →
      (x b).2 ≤ (x a).2 → actProb R l x b ≤ actProb R l x a
  | .assistance => ∀ k : ℝ, InvariantUnder Set.univ (fun y => (y.1, y.2 + k)) R
  | .below i => ∀ k : ℝ, InvariantUnder {y | y.1 i ≤ t i} (shiftAt i k) R
  | .above i => ∀ k : ℝ, InvariantUnder {y | t i ≤ y.1 i} (shiftAt i k) R

/-! ### At least as good, with levels that are to be met -/

/-- **The data of one action are at least as good as those of another**, if some levels are to be
met and not exceeded.

* `I`: the constraints (implicit)
* `t`: the targets
* `E`: the constraints whose level is to come near the target and not above it
* `y`, `z`: the data of the two actions

The result is a proposition: `y` gives at least as much assistance as `z`; outside `E` its levels
are at least as great; in `E` they are at least as near to the target, on the same side. -/
def AsGood (t : I → ℝ) (E : I → Prop) (y z : ManyData I) : Prop :=
  z.2 ≤ y.2 ∧ ∀ i, (¬ E i ∧ z.1 i ≤ y.1 i) ∨
    (E i ∧ ((z.1 i ≤ y.1 i ∧ y.1 i ≤ t i) ∨ (t i ≤ y.1 i ∧ y.1 i ≤ z.1 i)))

/-- every action is at least as good as itself.

* `I`: the constraints (implicit)
* `t`, `E`: as in `AsGood`
* `y`: the data of the action

The result is the proposition for `y` and `y`. -/
theorem asGood_refl (t : I → ℝ) (E : I → Prop) (y : ManyData I) : AsGood t E y y := by
  refine ⟨le_rfl, fun i => ?_⟩
  by_cases h : E i
  · rcases le_total (y.1 i) (t i) with g | g
    · exact Or.inr ⟨h, Or.inl ⟨le_rfl, g⟩⟩
    · exact Or.inr ⟨h, Or.inr ⟨g, le_rfl⟩⟩
  · exact Or.inl ⟨h, le_rfl⟩

/-- **What an axiom of the list says if some levels are to be met and not exceeded.** Only Pareto
monotony changes.

* `I`, `[DecidableEq I]`, `A`: the constraints and the actions
* `t`: the targets
* `E`: the constraints whose level is to come near the target and not above it
* `R`: the rule
* `X`: the axiom

The result is a proposition. -/
def SeveralAxiom.HoldsExact [DecidableEq I] (t : I → ℝ) (E : I → Prop)
    (R : DataRule (ManyData I) A) (X : SeveralAxiom I) : Prop :=
  match X with
  | .pareto => ∀ l x, IsMenu Set.univ l x → ∀ a ∈ l, ∀ b ∈ l, AsGood t E (x a) (x b) →
      actProb R l x b ≤ actProb R l x a
  | X => X.Holds t R

/-- if no level is of this kind, the axioms are those of `SeveralAxiom.Holds`.

* `I`, `[DecidableEq I]`, `A`: the constraints and the actions
* `t`: the targets
* `R`: the rule
* `X`: the axiom

The result is the equivalence. -/
theorem holdsExact_none [DecidableEq I] (t : I → ℝ) (R : DataRule (ManyData I) A)
    (X : SeveralAxiom I) : X.HoldsExact t (fun _ => False) R ↔ X.Holds t R := by
  cases X with
  | pareto =>
    refine ⟨fun h l x hm a ha b hb h1 h2 => h l x hm a ha b hb ⟨h2, fun i => ?_⟩,
      fun h l x hm a ha b hb g => h l x hm a ha b hb (fun i => ?_) g.1⟩
    · exact Or.inl ⟨not_false, h1 i⟩
    · rcases g.2 i with h' | h'
      · exact h'.2
      · exact h'.1.elim
  | _ => exact Iff.rfl

/-! ### One coordinate -/

/-- **A positive monotone function whose quotients do not change under shifts on either side of
`t`** is an exponential function on either side.

* `hg`, `hm`: `∀ (u : ℝ), 0 < g u`; `Monotone g`
* `g`: the function, `hg`: positive, `hm`: monotone
* `t`: the target
* `h1`: below `t` the quotients of values do not change under a common shift that stays below `t`
* `h2`: the same above `t`

The result is a pair of factors `b, c ≥ 0` with
`g(u) = g(t) exp(c max(0, u − t) − b max(0, t − u))`. -/
theorem kink_of_shift {g : ℝ → ℝ} (hg : ∀ u, 0 < g u) (hm : Monotone g) {t : ℝ}
    (h1 : ∀ u w k, u ≤ t → w ≤ t → u + k ≤ t → w + k ≤ t → g (u + k) * g w = g (w + k) * g u)
    (h2 : ∀ u w k, t ≤ u → t ≤ w → t ≤ u + k → t ≤ w + k → g (u + k) * g w = g (w + k) * g u) :
    ∃ b c : ℝ, 0 ≤ b ∧ 0 ≤ c ∧
      ∀ u, g u = g t * Real.exp (c * max 0 (u - t) - b * max 0 (t - u)) := by
  obtain ⟨b, k₂, hb, hk₂, h2'⟩ := shiftRatio_exp (D := Set.Ici (0 : ℝ))
    (fun x hx d hd => add_nonneg hx hd) (v := fun d => g (t - d)) (fun d _ => hg _)
    (fun d _ d' _ h => hm (sub_le_sub_left h t)) (fun x hx y hy d hd => by
      have hx' : (0 : ℝ) ≤ x := hx
      have hy' : (0 : ℝ) ≤ y := hy
      have h := h1 (t - x) (t - y) (-d) (by linarith) (by linarith) (by linarith) (by linarith)
      have e1 : t - (x + d) = t - x + -d := by ring
      have e2 : t - (y + d) = t - y + -d := by ring
      show g (t - (x + d)) * g (t - y) = g (t - (y + d)) * g (t - x)
      rw [e1, e2]
      exact h)
    (Set.self_mem_Ici (a := (0 : ℝ)))
  obtain ⟨c, k₃, hc, hk₃, h3'⟩ := shiftRatio_exp (D := Set.Ici (0 : ℝ))
    (fun x hx d hd => add_nonneg hx hd) (v := fun d => (g (t + d))⁻¹) (fun d _ => inv_pos.2 (hg _))
    (fun d _ d' _ h => inv_anti₀ (hg _) (hm (add_le_add_right h t))) (fun x hx y hy d hd => by
      have hx' : (0 : ℝ) ≤ x := hx
      have hy' : (0 : ℝ) ≤ y := hy
      have h := h2 (t + x) (t + y) d (by linarith) (by linarith) (by linarith) (by linarith)
      show (g (t + (x + d)))⁻¹ * (g (t + y))⁻¹ = (g (t + (y + d)))⁻¹ * (g (t + x))⁻¹
      rw [← mul_inv, ← mul_inv, ← add_assoc, ← add_assoc]
      exact congrArg _ h)
    (Set.self_mem_Ici (a := (0 : ℝ)))
  refine ⟨b, c, hb, hc, fun u => ?_⟩
  rcases le_total u t with h | h
  · have e1 : g u = k₂ * Real.exp (-(b * (t - u))) := by
      have h' := h2' (t - u) (show (0 : ℝ) ≤ t - u by linarith)
      simpa using h'
    have e2 : g t = k₂ := by
      have h' := h2' 0 (Set.self_mem_Ici)
      simpa using h'
    rw [e1, e2, max_eq_right (sub_nonneg.2 h), max_eq_left (sub_nonpos.2 h)]
    congr 2
    ring
  · have e1 : g u = k₃⁻¹ * Real.exp (c * (u - t)) := by
      have h' := h3' (u - t) (show (0 : ℝ) ≤ u - t by linarith)
      simp only [add_sub_cancel] at h'
      rw [← inv_inv (g u), h', mul_inv, ← Real.exp_neg, neg_neg]
    have e2 : g t = k₃⁻¹ := by
      have h' := h3' 0 (Set.self_mem_Ici)
      simp only [add_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at h'
      rw [← h', inv_inv]
    rw [e1, e2, max_eq_left (sub_nonpos.2 h), max_eq_right (sub_nonneg.2 h)]
    congr 2
    ring

/-- **A positive function that rises up to `t` and falls from there on, and whose quotients do not
change under shifts on either side of `t`**, is an exponential function on either side.

* `g`, `hg`: the function (implicit), which is positive
* `t`: the target (implicit)
* `hu`, `hd`: it rises up to `t`, and falls from there on
* `h1`: below `t` the quotients of values do not change under a common shift that stays below `t`
* `h2`: the same above `t`

The result is a pair of factors `0 ≤ b` and `c ≤ 0` with
`g(u) = g(t) exp(c max(0, u − t) − b max(0, t − u))`. -/
theorem peak_of_shift {g : ℝ → ℝ} (hg : ∀ u, 0 < g u) {t : ℝ}
    (hu : ∀ u w, u ≤ w → w ≤ t → g u ≤ g w) (hd : ∀ u w, t ≤ u → u ≤ w → g w ≤ g u)
    (h1 : ∀ u w k, u ≤ t → w ≤ t → u + k ≤ t → w + k ≤ t → g (u + k) * g w = g (w + k) * g u)
    (h2 : ∀ u w k, t ≤ u → t ≤ w → t ≤ u + k → t ≤ w + k → g (u + k) * g w = g (w + k) * g u) :
    ∃ b c : ℝ, 0 ≤ b ∧ c ≤ 0 ∧
      ∀ u, g u = g t * Real.exp (c * max 0 (u - t) - b * max 0 (t - u)) := by
  obtain ⟨b, k₂, hb, -, h2'⟩ := shiftRatio_exp (D := Set.Ici (0 : ℝ))
    (fun x hx d hd => add_nonneg hx hd) (v := fun d => g (t - d)) (fun d _ => hg _)
    (fun d hd' d' _ h => by
      have hd0 : (0 : ℝ) ≤ d := hd'
      exact hu _ _ (sub_le_sub_left h t) (by linarith)) (fun x hx y hy d hd => by
      have hx' : (0 : ℝ) ≤ x := hx
      have hy' : (0 : ℝ) ≤ y := hy
      have h := h1 (t - x) (t - y) (-d) (by linarith) (by linarith) (by linarith) (by linarith)
      have e1 : t - (x + d) = t - x + -d := by ring
      have e2 : t - (y + d) = t - y + -d := by ring
      show g (t - (x + d)) * g (t - y) = g (t - (y + d)) * g (t - x)
      rw [e1, e2]
      exact h)
    (Set.self_mem_Ici (a := (0 : ℝ)))
  obtain ⟨c, k₃, hc, -, h3'⟩ := shiftRatio_exp (D := Set.Ici (0 : ℝ))
    (fun x hx d hd => add_nonneg hx hd) (v := fun d => g (t + d)) (fun d _ => hg _)
    (fun d hd' d' _ h => by
      have hd0 : (0 : ℝ) ≤ d := hd'
      exact hd _ _ (by linarith) (add_le_add_right h t)) (fun x hx y hy d hd => by
      have hx' : (0 : ℝ) ≤ x := hx
      have hy' : (0 : ℝ) ≤ y := hy
      have h := h2 (t + x) (t + y) d (by linarith) (by linarith) (by linarith) (by linarith)
      show g (t + (x + d)) * g (t + y) = g (t + (y + d)) * g (t + x)
      rw [← add_assoc, ← add_assoc]
      exact h)
    (Set.self_mem_Ici (a := (0 : ℝ)))
  refine ⟨b, -c, hb, neg_nonpos.2 hc, fun u => ?_⟩
  have e0 : g t = k₂ := by simpa using h2' 0 (Set.self_mem_Ici)
  have e0' : g t = k₃ := by simpa using h3' 0 (Set.self_mem_Ici)
  rcases le_total u t with h | h
  · have e1 : g u = k₂ * Real.exp (-(b * (t - u))) := by
      simpa using h2' (t - u) (show (0 : ℝ) ≤ t - u by linarith)
    rw [e1, e0, max_eq_right (sub_nonneg.2 h), max_eq_left (sub_nonpos.2 h)]
    congr 2
    ring
  · have e1 : g u = k₃ * Real.exp (-(c * (u - t))) := by
      simpa using h3' (u - t) (show (0 : ℝ) ≤ u - t by linarith)
    rw [e1, e0', max_eq_left (sub_nonpos.2 h), max_eq_right (sub_nonneg.2 h)]
    congr 2
    ring

/-! ### The axioms force the form -/

/-- **The axioms force the form, with levels that are to be met.**

* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `hA`: there are three different actions
* `t`: the targets (implicit)
* `E`: the constraints whose level is to come near the target and not above it (implicit)
* `R`, `hR`: the rule, which obeys the laws of a rule on all data
* `h`: it meets the axioms

The result is the numbers `α, b_i ≥ 0` and `c_i`, not positive in `E` and not negative outside, for
which `R` is `severalRule`. -/
theorem exactForm_of_axioms [Fintype I] [DecidableEq I]
    (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {t : I → ℝ} {E : I → Prop}
    {R : DataRule (ManyData I) A} (hR : R.IsRuleOn Set.univ)
    (h : ∀ X : SeveralAxiom I, X.HoldsExact t E R) :
    ∃ (α : ℝ) (b c : I → ℝ), 0 ≤ α ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, E i → c i ≤ 0) ∧
      (∀ i, ¬ E i → 0 ≤ c i) ∧ SameOn Set.univ R (severalRule t α b c) := by
  classical
  have hP := h .pareto
  have h2 : AxiomD2 Set.univ R := names_of_same hA hR (h .positive) (h .luce)
    fun l x hm a ha b hb e => le_antisymm (hP l x hm b hb a ha (by rw [e]; exact asGood_refl t E _))
      (hP l x hm a ha b hb (by rw [e]; exact asGood_refl t E _))
  obtain ⟨v, hv, hs⟩ := luceForm_of_axioms hA hR h2 (h .positive) (h .luce)
  obtain ⟨a₀, b₀, -, hab, -, -⟩ := hA
  have hA2 : ∃ a b : A, a ≠ b := ⟨a₀, b₀, hab⟩
  have hv' : ∀ y, 0 < v y := fun y => hv y (Set.mem_univ y)
  -- the weight is monotone
  have hmono : ∀ y z : ManyData I, AsGood t E y z → v z ≤ v y := by
    intro y z h1
    obtain ⟨x, hxa, hxb⟩ := exists_pair_data hab y z
    have hm : IsMenu Set.univ [a₀, b₀] x := isMenu_pair hab (Set.mem_univ _) (Set.mem_univ _)
    have ha : a₀ ∈ [a₀, b₀] := List.mem_cons_self
    have hb : b₀ ∈ [a₀, b₀] := List.mem_cons_of_mem _ (List.mem_singleton_self _)
    have h := hP _ x hm a₀ ha b₀ hb (by rw [hxa, hxb]; exact h1)
    rw [hs _ x hm a₀ ha, hs _ x hm b₀ hb, (actProb_luceRule_pair v hab x).1,
      (actProb_luceRule_pair v hab x).2, hxa, hxb,
      div_le_div_iff_of_pos_right (add_pos (hv' y) (hv' z))] at h
    exact h
  -- assistance
  have hq : ∀ (k : ℝ) (y z : ManyData I), v (y.1, y.2 + k) * v z = v (z.1, z.2 + k) * v y :=
    fun k y z => luceRule_ratio_of_invariant hA2 hv (hs.invariantUnder (h .assistance k))
      (Set.mem_univ y) (Set.mem_univ z) (Set.mem_univ _) (Set.mem_univ _)
  obtain ⟨α', α, hα', hα, h1⟩ := kink_of_shift (g := fun q => v (t, q)) (fun _ => hv' _)
    (fun _ _ h => hmono _ _ ⟨h, fun i => (asGood_refl t E (t, 0)).2 i⟩) (t := 0)
    (fun u w k _ _ _ _ => hq k (t, u) (t, w))
    (fun u w k _ _ _ _ => hq k (t, u) (t, w))
  have hαα : α' = α := by
    have e1 : v (t, -1 + 1) * v (t, 0) = v (t, 0 + 1) * v (t, -1) := hq 1 (t, -1) (t, 0)
    have e2 : v (t, 1) = v (t, 0) * Real.exp α := by
      have h := h1 1
      norm_num at h
      exact h
    have e3 : v (t, -1) = v (t, 0) * Real.exp (-α') := by
      have h := h1 (-1)
      norm_num at h
      exact h
    rw [neg_add_cancel, zero_add, e2, e3] at e1
    have h0 := hv' (t, 0)
    have e4 : v (t, 0) * v (t, 0) * 1 = v (t, 0) * v (t, 0) * Real.exp (α + -α') := by
      rw [Real.exp_add]
      linear_combination e1
    have e5 := (Real.exp_eq_one_iff _).1 (mul_left_cancel₀ (mul_pos h0 h0).ne' e4).symm
    linarith
  have hαq : ∀ q, v (t, q) = v (t, 0) * Real.exp (α * q) := fun q => by
    have h := h1 q
    simp only [hαα, sub_zero, zero_sub] at h
    rw [h]
    congr 2
    rcases le_total 0 q with hq0 | hq0
    · rw [max_eq_right hq0, max_eq_left (neg_nonpos.2 hq0)]
      ring
    · rw [max_eq_left hq0, max_eq_right (neg_nonneg.2 hq0)]
      ring
  -- one constraint
  have hshift : ∀ (i : I) (k : ℝ) (y z : ManyData I),
      (y.1 i ≤ t i ∧ z.1 i ≤ t i ∧ y.1 i + k ≤ t i ∧ z.1 i + k ≤ t i) ∨
        (t i ≤ y.1 i ∧ t i ≤ z.1 i ∧ t i ≤ y.1 i + k ∧ t i ≤ z.1 i + k) →
      v (shiftAt i k y) * v z = v (shiftAt i k z) * v y := by
    intro i k y z hyz
    have e : ∀ w : ManyData I, (shiftAt i k w).1 i = w.1 i + k := fun w => Function.update_self ..
    rcases hyz with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩
    · exact luceRule_ratio_of_invariant hA2 (D := {y : ManyData I | y.1 i ≤ t i}) (fun z _ => hv' z)
        ((sameOn_mono (Set.subset_univ _) hs).invariantUnder (h (.below i) k)) g1 g2
        (show (shiftAt i k y).1 i ≤ t i by rw [e]; exact g3)
        (show (shiftAt i k z).1 i ≤ t i by rw [e]; exact g4)
    · exact luceRule_ratio_of_invariant hA2 (D := {y : ManyData I | t i ≤ y.1 i}) (fun z _ => hv' z)
        ((sameOn_mono (Set.subset_univ _) hs).invariantUnder (h (.above i) k)) g1 g2
        (show t i ≤ (shiftAt i k y).1 i by rw [e]; exact g3)
        (show t i ≤ (shiftAt i k z).1 i by rw [e]; exact g4)
  have hup : ∀ (i : I) (w : I → ℝ) (u k q : ℝ),
      shiftAt i k (Function.update w i u, q) = (Function.update w i (u + k), q) := by
    intro i w u k q
    simp [shiftAt]
  have hnear : ∀ (i : I) (u u' : ℝ), (¬ E i ∧ u ≤ u') ∨ (E i ∧ ((u ≤ u' ∧ u' ≤ t i) ∨
      (t i ≤ u' ∧ u' ≤ u))) →
      v (Function.update t i u, 0) ≤ v (Function.update t i u', 0) := by
    intro i u u' h
    refine hmono _ _ ⟨le_rfl, fun j => ?_⟩
    by_cases hj : j = i
    · subst hj
      simpa using h
    · have h5 := (asGood_refl t E (t, 0)).2 j
      simpa [hj] using h5
  have hone : ∀ i, ∃ b c : ℝ, 0 ≤ b ∧ ((E i → c ≤ 0) ∧ (¬ E i → 0 ≤ c)) ∧
      ∀ u, v (Function.update t i u, 0) =
        v (Function.update t i (t i), 0) *
          Real.exp (c * max 0 (u - t i) - b * max 0 (t i - u)) := by
    intro i
    have g1 : ∀ u w k, u ≤ t i → w ≤ t i → u + k ≤ t i → w + k ≤ t i →
        v (Function.update t i (u + k), 0) * v (Function.update t i w, 0) =
          v (Function.update t i (w + k), 0) * v (Function.update t i u, 0) := by
      intro u w k g1 g2 g3 g4
      have h := hshift i k (Function.update t i u, 0) (Function.update t i w, 0)
        (Or.inl (by simpa using ⟨g1, g2, g3, g4⟩))
      rwa [hup, hup] at h
    have g2 : ∀ u w k, t i ≤ u → t i ≤ w → t i ≤ u + k → t i ≤ w + k →
        v (Function.update t i (u + k), 0) * v (Function.update t i w, 0) =
          v (Function.update t i (w + k), 0) * v (Function.update t i u, 0) := by
      intro u w k g1 g2 g3 g4
      have h := hshift i k (Function.update t i u, 0) (Function.update t i w, 0)
        (Or.inr (by simpa using ⟨g1, g2, g3, g4⟩))
      rwa [hup, hup] at h
    by_cases hE : E i
    · obtain ⟨b, c, hb, hc, h⟩ := peak_of_shift (g := fun u => v (Function.update t i u, 0))
        (fun _ => hv' _) (fun u u' h h' => hnear i u u' (Or.inr ⟨hE, Or.inl ⟨h, h'⟩⟩))
        (fun u u' h h' => hnear i u' u (Or.inr ⟨hE, Or.inr ⟨h, h'⟩⟩)) g1 g2
      exact ⟨b, c, hb, ⟨fun _ => hc, fun h => absurd hE h⟩, h⟩
    · obtain ⟨b, c, hb, hc, h⟩ := kink_of_shift (g := fun u => v (Function.update t i u, 0))
        (fun _ => hv' _) (fun u u' h => hnear i u u' (Or.inl ⟨hE, h⟩)) g1 g2
      exact ⟨b, c, hb, ⟨fun h => absurd h hE, fun _ => hc⟩, h⟩
  choose b c hb hc hbc using hone
  simp only [Function.update_eq_self] at hbc
  refine ⟨α, b, c, hα, hb, fun i => (hc i).1, fun i => (hc i).2,
    hs.trans (luceRule_sameOn_of_mul (k := v (t, 0)) (hv' _).ne' ?_)⟩
  rintro ⟨y, q⟩ -
  -- one constraint after the other
  have hmix : ∀ S : Finset I, v (fun i => if i ∈ S then y i else t i, q) =
      v (t, q) * Real.exp (∑ i ∈ S, (c i * max 0 (y i - t i) - b i * max 0 (t i - y i))) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      -- `w` has the levels of `S`, and `t i` at `i`; the step changes `t i` into `y i`
      have ew : (fun j => if j ∈ insert i S then y j else t j) =
          Function.update (fun j => if j ∈ S then y j else t j) i (y i) := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp
        · simp [hj]
      have ew' : Function.update (fun j => if j ∈ S then y j else t j) i (t i) =
          fun j => if j ∈ S then y j else t j := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp [hi]
        · simp [hj]
      have hside : y i ≤ t i ∨ t i ≤ y i := le_total _ _
      have h4 := hshift i (t i - y i)
        (Function.update (fun j => if j ∈ S then y j else t j) i (y i), q)
        (Function.update t i (y i), 0) (by
          rcases hside with g | g
          · exact Or.inl (by simpa using g)
          · exact Or.inr (by simpa using g))
      rw [hup, hup, add_sub_cancel, ew', Function.update_eq_self] at h4
      rw [ew, Finset.sum_insert hi, Real.exp_add]
      have h5 := hbc i (y i)
      have h0 := hv' (t, 0)
      rw [h5, ih] at h4
      refine mul_left_cancel₀ h0.ne' ?_
      linear_combination -h4
  have h3 := hmix Finset.univ
  simp only [Finset.mem_univ, ite_true] at h3
  rw [h3, hαq, severalWeight, mul_assoc, ← Real.exp_add]

/-- **The axioms force the form.**

* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `hA`: there are three different actions
* `t`: the targets
* `R`, `hR`: the rule, which obeys the laws of a rule on all data
* `h`: it meets the axioms

The result is the numbers `α, b_i, c_i ≥ 0` for which `R` is `severalRule`. -/
theorem severalForm_of_axioms [Fintype I] [DecidableEq I]
    (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {t : I → ℝ} {R : DataRule (ManyData I) A}
    (hR : R.IsRuleOn Set.univ) (h : ∀ X : SeveralAxiom I, X.Holds t R) :
    ∃ (α : ℝ) (b c : I → ℝ), 0 ≤ α ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, 0 ≤ c i) ∧
      SameOn Set.univ R (severalRule t α b c) := by
  obtain ⟨α, b, c, hα, hb, -, hc, hs⟩ := exactForm_of_axioms (E := fun _ => False) hA hR
    fun X => (holdsExact_none t R X).2 (h X)
  exact ⟨α, b, c, hα, hb, fun i => hc i not_false, hs⟩

end SafeAgents.Constrained
