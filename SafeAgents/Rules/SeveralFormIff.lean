import SafeAgents.Rules.SeveralForm
import SafeAgents.Rules.ConstrainedFormIndep

/-!
# Several constraints at once: converse, unique numbers, independence

This file completes `SeveralForm.lean`, for finitely many constraints and at least three actions.

* `severalForm_iff_unique`: a rule meets the axioms of `SeveralAxiom` **if and only if** it has the
  form `π(a) ∝ exp(α q(a) + ∑_i (c_i max(0, x_i(a) − t_i) − b_i max(0, t_i − x_i(a))))` with
  `α, b_i, c_i ≥ 0`, and then for exactly one choice of these numbers.
* `severalForm_independent`: none of the axioms follows from the others, if there is a constraint.
  The rules that show it read only one of the constraints (`onlyRead`), so the case of one
  constraint (`form_independent`) gives all others.
* `EnoughAt i`: **above its target a higher level of the constraint `i` changes nothing.** It holds
  exactly if `c_i = 0` (`enoughAt_iff`). With it a coordinate can also stand for something that the
  robot is to bring up to a level and not beyond, as an aspiration.

Definitions: `onlyRead`, `EnoughAt`.
-/

namespace SafeAgents.Constrained

variable {I A : Type}

/-! ### The form meets the axioms -/

/-- a Luce rule gives the greater probability to the greater weight.

* `hv`, `hm`, `ha`, `hb`: `∀ (y : V), 0 < v y`; `IsMenu Set.univ l x`; `a ∈ l`; `b ∈ l`
* `h`: `v (x b) ≤ v (x a)`
* `V`, `A`: the data and the actions (implicit)
* `v`: the weights (implicit), with `hv`: positive
* `l`, `x`: the menu (implicit), with `hm`: it is one
* `a`, `b`: two of its actions (implicit), with `ha`, `hb`, and `h`: `a` has at least the weight of
  `b`

The result is the inequality between the probabilities. -/
theorem luce_mono {V : Type} {v : V → ℝ} (hv : ∀ y, 0 < v y) {l : List A} {x : A → V}
    (hm : IsMenu Set.univ l x) {a b : A} (ha : a ∈ l) (hb : b ∈ l) (h : v (x b) ≤ v (x a)) :
    actProb (luceRule v) l x b ≤ actProb (luceRule v) l x a := by
  rw [actProb_luceRule v hm.nodup x ha, actProb_luceRule v hm.nodup x hb]
  exact div_le_div_of_nonneg_right h (sum_map_pos_of_pos hm.ne_nil fun c _ => hv _).le

/-- the weights of the form are positive.

* `I`: the constraints (implicit)
* `[Fintype I]`: `I` is finite
* `t`, `α`, `b`, `c`: the targets and the factors
* `y`: the data of an action

The result is the inequality. -/
theorem severalWeight_pos [Fintype I] (t : I → ℝ) (α : ℝ) (b c : I → ℝ) (y : ManyData I) :
    0 < severalWeight t α b c y := Real.exp_pos _

/-- the weights of the form grow with every level and with assistance.

* `I`: the constraints (implicit)
* `[Fintype I]`: `I` is finite
* `hα`, `hb`, `hc`, `h1`: `0 ≤ α`; `∀ (i : I), 0 ≤ b i`; `∀ (i : I), 0 ≤ c i`; `z.1 ≤ y.1`
* `h2`: `z.2 ≤ y.2`
* `t`, `α`, `b`, `c`: the targets and the factors, with `hα`, `hb`, `hc`: not negative
* `y`, `z`: the data of two actions (implicit), with `h1`, `h2`: `z` has nowhere more than `y`

The result is the inequality. -/
theorem severalWeight_mono [Fintype I] (t : I → ℝ) {α : ℝ} {b c : I → ℝ} (hα : 0 ≤ α)
    (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) {y z : ManyData I} (h1 : z.1 ≤ y.1) (h2 : z.2 ≤ y.2) :
    severalWeight t α b c z ≤ severalWeight t α b c y :=
  Real.exp_le_exp.2 (add_le_add (mul_le_mul_of_nonneg_left h2 hα) (Finset.sum_le_sum fun i _ =>
    sub_le_sub (mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_right (h1 i) _)) (hc i))
      (mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_left (h1 i) _)) (hb i))))

/-- a sum of functions of the levels, after a change of one level.

* `I`: the constraints (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `f`: for each constraint the function of its level
* `x`: the levels
* `i`, `u`: the constraint whose level changes, and its new level

The result is the equation: the sum changes by the change of the one term. -/
theorem sum_change [Fintype I] [DecidableEq I] (f : I → ℝ → ℝ) (x : I → ℝ) (i : I) (u : ℝ) :
    ∑ j, f j (Function.update x i u j) = ∑ j, f j (x j) + (f i u - f i (x i)) := by
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [Function.update_self]
  · intro j _ hj
    rw [Function.update_of_ne hj, sub_self]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- the weight after a change of one level.

* `I`: the constraints (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `t`, `α`, `b`, `c`: the targets and the factors
* `y`: the data of an action
* `i`, `u`: the constraint whose level changes, and its new level

The result is the equation: the exponent changes by the change of the terms of this constraint. -/
theorem severalWeight_change [Fintype I] [DecidableEq I] (t : I → ℝ) (α : ℝ) (b c : I → ℝ)
    (y : ManyData I) (i : I) (u : ℝ) : severalWeight t α b c (Function.update y.1 i u, y.2) =
      Real.exp ((c i * max 0 (u - t i) - b i * max 0 (t i - u))
        - (c i * max 0 (y.1 i - t i) - b i * max 0 (t i - y.1 i))) * severalWeight t α b c y := by
  rw [severalWeight, severalWeight, ← Real.exp_add]
  congr 1
  have h := sum_change (fun j x => c j * max 0 (x - t j) - b j * max 0 (t j - x)) y.1 i u
  simp only at h ⊢
  rw [h]
  ring

/-- **All axioms but Pareto monotony hold for every rule of the form**, whatever the signs of its
numbers.

* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `t`, `α`, `b`, `c`: the targets and the factors
* `X`, `hX`: an axiom other than Pareto monotony

The result is that the rule meets the axiom. -/
theorem severalRule_holds_any [Fintype I] [DecidableEq I] (t : I → ℝ) (α : ℝ) (b c : I → ℝ)
    (X : SeveralAxiom I) (hX : X ≠ .pareto) :
    X.Holds t (severalRule t α b c : DataRule (ManyData I) A) := by
  cases X with
  | positive => exact luceRule_axiomD3 fun y _ => severalWeight_pos t α b c y
  | luce => exact luceRule_axiomD4 _ _
  | pareto => exact absurd rfl hX
  | assistance =>
    refine fun k => luceRule_invariant_of_mul (Real.exp_ne_zero (α * k)) fun y _ _ => ?_
    rw [severalWeight, severalWeight, ← Real.exp_add]
    congr 1
    ring
  | below i =>
    refine fun k => luceRule_invariant_of_mul (Real.exp_ne_zero (b i * k)) fun y hy hy' => ?_
    have h1 : y.1 i ≤ t i := hy
    have h2 : y.1 i + k ≤ t i := by
      have h : Function.update y.1 i (y.1 i + k) i ≤ t i := hy'
      rwa [Function.update_self] at h
    rw [shiftAt, severalWeight_change, max_eq_left (sub_nonpos.2 h1),
      max_eq_left (sub_nonpos.2 h2), max_eq_right (sub_nonneg.2 h1), max_eq_right (sub_nonneg.2 h2)]
    congr 2
    ring
  | above i =>
    refine fun k => luceRule_invariant_of_mul (Real.exp_ne_zero (c i * k)) fun y hy hy' => ?_
    have h1 : t i ≤ y.1 i := hy
    have h2 : t i ≤ y.1 i + k := by
      have h : t i ≤ Function.update y.1 i (y.1 i + k) i := hy'
      rwa [Function.update_self] at h
    rw [shiftAt, severalWeight_change, max_eq_left (sub_nonpos.2 h1),
      max_eq_left (sub_nonpos.2 h2), max_eq_right (sub_nonneg.2 h1), max_eq_right (sub_nonneg.2 h2)]
    congr 2
    ring

/-- **Every rule of the form meets the axioms.**

* `hα`, `hb`, `hc`: `0 ≤ α`; `∀ (i : I), 0 ≤ b i`; `∀ (i : I), 0 ≤ c i`
* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `t`, `α`, `b`, `c`: the targets and the factors, with `hα`, `hb`, `hc`: not negative
* `X`: the axiom

The result is that the rule meets the axiom. -/
theorem severalRule_holds [Fintype I] [DecidableEq I] (t : I → ℝ) {α : ℝ} {b c : I → ℝ}
    (hα : 0 ≤ α) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) (X : SeveralAxiom I) :
    X.Holds t (severalRule t α b c : DataRule (ManyData I) A) := by
  by_cases hX : X = .pareto
  · subst hX
    exact fun l x hm a ha b' hb' h1 h2 => luce_mono (severalWeight_pos t α b c) hm ha hb'
      (severalWeight_mono t hα hb hc h1 h2)
  · exact severalRule_holds_any t α b c X hX

/-- a rule with the same probabilities as one that meets an axiom meets it.

* `h`, `H`: `SameOn Set.univ R R'`; `Constrained.SeveralAxiom.Holds t R' X`
* `I`, `[DecidableEq I]`, `A`: the constraints and the actions
* `t`: the targets
* `R`, `R'`: the rules (implicit), with `h`: the same probabilities
* `X`: the axiom (implicit), with `H`: `R'` meets it

The result is that `R` meets it. -/
theorem holds_of_same [DecidableEq I] {t : I → ℝ} {R R' : DataRule (ManyData I) A}
    (h : SameOn Set.univ R R') {X : SeveralAxiom I} (H : X.Holds t R') : X.Holds t R := by
  have hi : ∀ {D : Set (ManyData I)} {T : ManyData I → ManyData I}, InvariantUnder D T R' →
      InvariantUnder D T R := fun {D T} H l x hm hm' a ha => by
    have h' := sameOn_mono (Set.subset_univ D) h
    rw [h' l _ hm' a ha, h' l x hm a ha]
    exact H l x hm hm' a ha
  cases X with
  | positive => exact fun l x hm a ha => (h l x hm a ha).symm ▸ H l x hm a ha
  | luce =>
    intro l l' x hm hm' a b ha hb ha' hb'
    rw [h l x hm a ha, h l' x hm' b hb', h l x hm b hb, h l' x hm' a ha']
    exact H l l' x hm hm' a b ha hb ha' hb'
  | pareto =>
    intro l x hm a ha b hb h1 h2
    rw [h l x hm a ha, h l x hm b hb]
    exact H l x hm a ha b hb h1 h2
  | assistance => exact fun k => hi (H k)
  | below i => exact fun k => hi (H k)
  | above i => exact fun k => hi (H k)

/-! ### The numbers are unique -/

/-- two Luce rules with the same probabilities have weights in the same proportions.

* `hv`, `hv'`: `∀ (y : V), 0 < v y`; `∀ (y : V), 0 < v' y`
* `V`, `A`: the data and the actions (implicit)
* `v`, `v'`: the weights (implicit), with `hv`, `hv'`: positive
* `hA`: there are two different actions
* `h`: the rules have the same probabilities
* `y`, `z`: two data

The result is the equality of the two products. -/
theorem luce_proportions {V : Type} {v v' : V → ℝ} (hv : ∀ y, 0 < v y) (hv' : ∀ y, 0 < v' y)
    (hA : ∃ a b : A, a ≠ b) (h : SameOn Set.univ (luceRule v : DataRule V A) (luceRule v'))
    (y z : V) : v y * v' z = v z * v' y := by
  obtain ⟨a, b, hab⟩ := hA
  obtain ⟨x, hxa, hxb⟩ := exists_pair_data hab y z
  have hm : IsMenu Set.univ [a, b] x := isMenu_pair hab (Set.mem_univ _) (Set.mem_univ _)
  have h1 := h _ x hm a List.mem_cons_self
  rw [actProb_luceRule v hm.nodup x List.mem_cons_self,
    actProb_luceRule v' hm.nodup x List.mem_cons_self] at h1
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hxa, hxb] at h1
  rw [div_eq_div_iff (add_pos (hv y) (hv z)).ne' (add_pos (hv' y) (hv' z)).ne'] at h1
  linarith

/-- the weight of an action that is just on every target and gives no assistance is 1.

* `I`: the constraints (implicit)
* `[Fintype I]`: `I` is finite
* `t`, `α`, `b`, `c`: the targets and the factors

The result is the equation. -/
theorem severalWeight_base [Fintype I] (t : I → ℝ) (α : ℝ) (b c : I → ℝ) :
    severalWeight t α b c (t, 0) = 1 := by simp [severalWeight]

/-- **The numbers of the form are unique.**

* `h`: `SameOn Set.univ (Constrained.severalRule t α b c) (Constrained.severalRule t α' b' c')`
* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `hA`: there are two different actions
* `t`: the targets
* `α`, `b`, `c`, `α'`, `b'`, `c'`: the numbers of two rules (implicit), with `h`: these have the
  same probabilities

The result is that the numbers are equal. -/
theorem severalRule_unique [Fintype I] [DecidableEq I] (hA : ∃ a b : A, a ≠ b) {t : I → ℝ}
    {α α' : ℝ} {b c b' c' : I → ℝ} (h : SameOn Set.univ
      (severalRule t α b c : DataRule (ManyData I) A) (severalRule t α' b' c')) :
    α = α' ∧ b = b' ∧ c = c' := by
  have hw : ∀ y, severalWeight t α b c y = severalWeight t α' b' c' y := fun y => by
    have h1 := luce_proportions (severalWeight_pos t α b c) (severalWeight_pos t α' b' c') hA h
      y (t, 0)
    rwa [severalWeight_base, severalWeight_base, mul_one, one_mul] at h1
  refine ⟨?_, funext fun i => ?_, funext fun i => ?_⟩
  · have h1 := Real.exp_injective (hw (t, 1))
    simpa using h1
  · have h1 := hw (Function.update t i (t i - 1), 0)
    have e := fun α b c => severalWeight_change t α b c (t, 0) i (t i - 1)
    simp only at e
    rw [e, e, severalWeight_base, severalWeight_base, mul_one, mul_one] at h1
    have h2 := Real.exp_injective h1
    simpa using h2
  · have h1 := hw (Function.update t i (t i + 1), 0)
    have e := fun α b c => severalWeight_change t α b c (t, 0) i (t i + 1)
    simp only at e
    rw [e, e, severalWeight_base, severalWeight_base, mul_one, mul_one] at h1
    have h2 := Real.exp_injective h1
    simpa using h2

/-- **The axioms hold exactly for the rules of the form, each with exactly one choice of its
numbers.**

* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `hA`: there are three different actions
* `t`: the targets
* `R`, `hR`: the rule, which obeys the laws of a rule on all data

The result is the equivalence; the numbers are the triple of `α`, `b` and `c`. -/
theorem severalForm_iff_unique [Fintype I] [DecidableEq I]
    (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (t : I → ℝ) {R : DataRule (ManyData I) A}
    (hR : R.IsRuleOn Set.univ) : (∀ X : SeveralAxiom I, X.Holds t R) ↔
      ∃! p : ℝ × (I → ℝ) × (I → ℝ), (0 ≤ p.1 ∧ (∀ i, 0 ≤ p.2.1 i) ∧ ∀ i, 0 ≤ p.2.2 i) ∧
        SameOn Set.univ R (severalRule t p.1 p.2.1 p.2.2) := by
  constructor
  · intro H
    obtain ⟨α, b, c, hα, hb, hc, hs⟩ := severalForm_of_axioms hA hR H
    refine ⟨(α, b, c), ⟨⟨hα, hb, hc⟩, hs⟩, fun p hp => ?_⟩
    obtain ⟨a₀, b₀, _, hab, -, -⟩ := hA
    obtain ⟨h1, h2, h3⟩ := severalRule_unique (A := A) ⟨a₀, b₀, hab⟩ (t := t)
      fun l x hm a ha => (hp.2 l x hm a ha).symm.trans (hs l x hm a ha)
    exact Prod.ext h1 (Prod.ext h2 h3)
  · rintro ⟨p, ⟨⟨hα, hb, hc⟩, hs⟩, -⟩ X
    exact holds_of_same hs (severalRule_holds t hα hb hc X)

/-! ### Independence -/

/-- **A rule for one constraint, applied where there are several**: it reads only the level of the
constraint `i` and assistance.

* `I`, `A`: the constraints and the actions
* `i`: the constraint that is read
* `R`: the rule for one constraint

The result is a rule on the data for several constraints. -/
def onlyRead (i : I) (R : DataRule (ℝ × ℝ) A) : DataRule (ManyData I) A :=
  fun l x => R l fun a => ((x a).1 i, (x a).2)

/-- **The axiom on one constraint that an axiom of the list becomes** for a rule that reads only the
constraint `i`; none for the axioms on the levels of the other constraints.

* `I`, `[DecidableEq I]`: the constraints
* `i`: the constraint that is read
* the axiom

The result is an axiom on one constraint or nothing. -/
def SeveralAxiom.one [DecidableEq I] (i : I) : SeveralAxiom I → Option FormAxiom
  | .positive => some .positive
  | .luce => some .luce
  | .pareto => some .pareto
  | .assistance => some .assistance
  | .below j => if j = i then some .below else none
  | .above j => if j = i then some .above else none

/-- the axiom of the list that an axiom on one constraint comes from.

* `I`: the constraints (implicit)
* `i`: the constraint that is read
* the axiom on one constraint

The result is an axiom of the list (for (D2), which is not in the list, any one). -/
def FormAxiom.back (i : I) : FormAxiom → SeveralAxiom I
  | .names => .positive
  | .positive => .positive
  | .luce => .luce
  | .pareto => .pareto
  | .assistance => .assistance
  | .below => .below i
  | .above => .above i

/-- an axiom of the list is found again from the axiom on one constraint that it becomes.

* `I`: the constraints (implicit)
* `[DecidableEq I]`: equality in `I` can be decided
* `Z`: an axiom of the list (implicit)
* `h`: `Constrained.SeveralAxiom.one i X = some Z`
* `i`: the constraint that is read (implicit)
* `X`: an axiom of the list (implicit), `Z`: an axiom on one constraint (implicit), with `h`: `X`
  becomes `Z`

The result is the equation. -/
theorem back_one [DecidableEq I] {i : I} {X : SeveralAxiom I} {Z : FormAxiom}
    (h : X.one i = some Z) : Z.back i = X := by
  cases X with
  | positive => exact Option.some.inj h ▸ rfl
  | luce => exact Option.some.inj h ▸ rfl
  | pareto => exact Option.some.inj h ▸ rfl
  | assistance => exact Option.some.inj h ▸ rfl
  | below j =>
    by_cases hj : j = i
    · subst hj
      rw [SeveralAxiom.one, ite_eq_left rfl] at h
      exact Option.some.inj h ▸ rfl
    · rw [SeveralAxiom.one, ite_eq_right hj] at h
      exact absurd h (Option.some_ne_none _).symm
  | above j =>
    by_cases hj : j = i
    · subst hj
      rw [SeveralAxiom.one, ite_eq_left rfl] at h
      exact Option.some.inj h ▸ rfl
    · rw [SeveralAxiom.one, ite_eq_right hj] at h
      exact absurd h (Option.some_ne_none _).symm

/-- a rule that reads one constraint obeys the laws of a rule if the rule for one constraint does.

* `I`, `A`: the constraints, the actions (implicit)
* `hR`: `DataRule.IsRuleOn Set.univ R`
* `i`: the constraint that is read
* `R`: the rule for one constraint (implicit), with `hR`: it obeys the laws

The result is the property. -/
theorem onlyRead_isRuleOn (i : I) {R : DataRule (ℝ × ℝ) A} (hR : R.IsRuleOn Set.univ) :
    (onlyRead i R).IsRuleOn Set.univ where
  onList l x a hm h := hR.onList l _ a ⟨hm.ne_nil, hm.nodup, fun _ _ => Set.mem_univ _⟩ h
  reads l x x' hm h := hR.reads l _ _ ⟨hm.ne_nil, hm.nodup, fun _ _ => Set.mem_univ _⟩
    fun a ha => by rw [h a ha]
  prob l x hm := hR.prob l _ ⟨hm.ne_nil, hm.nodup, fun _ _ => Set.mem_univ _⟩

/-- **What a rule that reads one constraint meets**: an axiom of the list that becomes one on one
constraint is met exactly if the rule for one constraint meets that; the others are met.

* `I`, `[DecidableEq I]`, `A`: the constraints and the actions
* `t`: the targets
* `i`: the constraint that is read
* `R`: the rule for one constraint
* `X`: the axiom of the list

The result is the pair of the two statements. -/
theorem onlyRead_holds [DecidableEq I] (t : I → ℝ) (i : I) (R : DataRule (ℝ × ℝ) A)
    (X : SeveralAxiom I) : (∀ Z, X.one i = some Z → (X.Holds t (onlyRead i R) ↔ Z.Holds (t i) R)) ∧
      (X.one i = none → X.Holds t (onlyRead i R)) := by
  have hm : ∀ {l : List A} {x : A → ManyData I}, IsMenu Set.univ l x →
      IsMenu Set.univ l fun a => ((x a).1 i, (x a).2) := fun hm =>
    ⟨hm.ne_nil, hm.nodup, fun _ _ => Set.mem_univ _⟩
  have hl : ∀ {l : List A} {x : A → ℝ × ℝ}, IsMenu Set.univ l x →
      IsMenu Set.univ l fun a => ((Function.update t i (x a).1, (x a).2) : ManyData I) := fun hm =>
    ⟨hm.ne_nil, hm.nodup, fun _ _ => Set.mem_univ _⟩
  have e : ∀ (l : List A) (x : A → ℝ × ℝ) (a : A),
      actProb (onlyRead i R) l (fun a => (Function.update t i (x a).1, (x a).2)) a
        = actProb R l x a := fun l x a => by
    show actProb R l (fun a => (Function.update t i (x a).1 i, (x a).2)) a = _
    simp only [Function.update_self]
  -- the shift of a level, in both directions
  have hs : ∀ (P : ℝ → Prop), ((∀ k : ℝ, InvariantUnder {y : ManyData I | P (y.1 i)}
      (shiftAt i k) (onlyRead i R)) ↔
        ∀ k : ℝ, InvariantUnder {y : ℝ × ℝ | P y.1} (fun y => (y.1 + k, y.2)) R) := fun P => by
    constructor
    · intro H k l x h1 h2 a ha
      have h := H k l (fun a => (Function.update t i (x a).1, (x a).2))
        ⟨h1.ne_nil, h1.nodup, fun a ha => by
          show P (Function.update t i (x a).1 i)
          rw [Function.update_self]
          exact h1.mem a ha⟩
        ⟨h1.ne_nil, h1.nodup, fun a ha => by
          show P (Function.update (Function.update t i (x a).1) i
            (Function.update t i (x a).1 i + k) i)
          rw [Function.update_self, Function.update_self]
          exact h2.mem a ha⟩ a ha
      rw [e] at h
      rw [← h]
      show _ = actProb R l (fun a => (Function.update (Function.update t i (x a).1) i
        (Function.update t i (x a).1 i + k) i, (x a).2)) a
      simp only [Function.update_self]
    · intro H k l x h1 h2 a ha
      have h := H k l (fun a => ((x a).1 i, (x a).2)) ⟨h1.ne_nil, h1.nodup, h1.mem⟩
        ⟨h1.ne_nil, h1.nodup, fun a ha => by
          have h3 : P (Function.update (x a).1 i ((x a).1 i + k) i) := h2.mem a ha
          rw [Function.update_self] at h3
          exact h3⟩ a ha
      show actProb R l (fun a => (Function.update (x a).1 i ((x a).1 i + k) i, (x a).2)) a = _
      simp only [Function.update_self]
      exact h
  -- the shift of a level that is not read
  have hn : ∀ (D : Set (ManyData I)) (j : I), j ≠ i → ∀ k : ℝ,
      InvariantUnder D (shiftAt j k) (onlyRead i R) := fun D j hj k l x h1 h2 a ha => by
    show actProb R l (fun a => (Function.update (x a).1 j ((x a).1 j + k) i, (x a).2)) a = _
    simp only [Function.update_of_ne hj.symm]
    rfl
  cases X with
  | positive =>
    refine ⟨fun Z hZ => ?_, fun h => by simp [SeveralAxiom.one] at h⟩
    obtain rfl : FormAxiom.positive = Z := Option.some.inj hZ
    exact ⟨fun H l x h1 a ha => by rw [← e]; exact H l _ (hl h1) a ha,
      fun H l x h1 a ha => H l _ (hm h1) a ha⟩
  | luce =>
    refine ⟨fun Z hZ => ?_, fun h => by simp [SeveralAxiom.one] at h⟩
    obtain rfl : FormAxiom.luce = Z := Option.some.inj hZ
    exact ⟨fun H l l' x h1 h2 a b ha hb ha' hb' => by
        rw [← e l, ← e l', ← e l, ← e l']
        exact H l l' _ (hl h1) (hl h2) a b ha hb ha' hb',
      fun H l l' x h1 h2 a b ha hb ha' hb' => H l l' _ (hm h1) (hm h2) a b ha hb ha' hb'⟩
  | pareto =>
    refine ⟨fun Z hZ => ?_, fun h => by simp [SeveralAxiom.one] at h⟩
    obtain rfl : FormAxiom.pareto = Z := Option.some.inj hZ
    refine ⟨fun H l x h1 a ha b hb h2 h3 => ?_,
      fun H l x h1 a ha b hb h2 h3 => H l _ (hm h1) a ha b hb (h2 i) h3⟩
    rw [← e l, ← e l]
    refine H l _ (hl h1) a ha b hb (fun j => ?_) h3
    show Function.update t i (x b).1 j ≤ Function.update t i (x a).1 j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_self]
      exact h2
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  | assistance =>
    refine ⟨fun Z hZ => ?_, fun h => by simp [SeveralAxiom.one] at h⟩
    obtain rfl : FormAxiom.assistance = Z := Option.some.inj hZ
    refine ⟨fun H k l x h1 h2 a ha => ?_, fun H k l x h1 h2 a ha =>
      H k l _ (hm h1) ⟨h1.ne_nil, h1.nodup, fun _ _ => Set.mem_univ _⟩ a ha⟩
    have h := H k l _ (hl h1) ⟨h1.ne_nil, h1.nodup, fun _ _ => Set.mem_univ _⟩ a ha
    rw [e] at h
    rw [← h]
    exact (e l (fun a => ((x a).1, (x a).2 + k)) a).symm
  | below j =>
    by_cases hj : j = i
    · subst hj
      refine ⟨fun Z hZ => ?_, fun h => by simp [SeveralAxiom.one] at h⟩
      obtain rfl : FormAxiom.below = Z := by simpa [SeveralAxiom.one] using hZ
      exact hs fun u => u ≤ t j
    · exact ⟨fun Z hZ => by simp [SeveralAxiom.one, hj] at hZ, fun _ => hn _ j hj⟩
  | above j =>
    by_cases hj : j = i
    · subst hj
      refine ⟨fun Z hZ => ?_, fun h => by simp [SeveralAxiom.one] at h⟩
      obtain rfl : FormAxiom.above = Z := by simpa [SeveralAxiom.one] using hZ
      exact hs fun u => t j ≤ u
    · exact ⟨fun Z hZ => by simp [SeveralAxiom.one, hj] at hZ, fun _ => hn _ j hj⟩

/-- **None of the axioms follows from the others**, if there is a constraint.

* `I`, `[DecidableEq I]`, `[Nonempty I]`, `A`: the constraints and the actions
* `hA`: there are three different actions
* `t`: the targets
* `X`: the axiom

The result is a rule that meets all the others and not `X`. -/
theorem severalForm_independent [DecidableEq I] [Nonempty I]
    (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (t : I → ℝ) (X : SeveralAxiom I) :
    ∃ R : DataRule (ManyData I) A, R.IsRuleOn Set.univ ∧ ¬ X.Holds t R ∧
      ∀ Y : SeveralAxiom I, Y ≠ X → Y.Holds t R := by
  obtain ⟨i, Z, hZ, hn⟩ : ∃ (i : I) (Z : FormAxiom), X.one i = some Z ∧ Z ≠ .names := by
    let i₀ : I := Classical.arbitrary I
    cases X with
    | positive => exact ⟨i₀, .positive, rfl, by simp⟩
    | luce => exact ⟨i₀, .luce, rfl, by simp⟩
    | pareto => exact ⟨i₀, .pareto, rfl, by simp⟩
    | assistance => exact ⟨i₀, .assistance, rfl, by simp⟩
    | below j => exact ⟨j, .below, by simp [SeveralAxiom.one], by simp⟩
    | above j => exact ⟨j, .above, by simp [SeveralAxiom.one], by simp⟩
  obtain ⟨R, hR, h1, h2⟩ := form_independent hA (t i) Z hn
  refine ⟨onlyRead i R, onlyRead_isRuleOn i hR,
    fun h => h1 (((onlyRead_holds t i R X).1 Z hZ).1 h), fun Y hY => ?_⟩
  cases hY' : Y.one i with
  | none => exact (onlyRead_holds t i R Y).2 hY'
  | some Z' =>
    exact ((onlyRead_holds t i R Y).1 Z' hY').2
      (h2 Z' fun h => hY ((back_one (h ▸ hY')).symm.trans (back_one hZ)))

/-! ### Enough is enough -/

/-- **Above its target a higher level of the constraint `i` changes nothing**: two actions that
differ only in this level, and both reach the target, are equally probable.

* `I`, `A`: the constraints and the actions
* `t`: the targets
* `i`: the constraint
* `R`: the rule

The result is a proposition. -/
def EnoughAt (t : I → ℝ) (i : I) (R : DataRule (ManyData I) A) : Prop :=
  ∀ l x, IsMenu Set.univ l x → ∀ a ∈ l, ∀ b ∈ l, (∀ j, j ≠ i → (x a).1 j = (x b).1 j) →
    (x a).2 = (x b).2 → t i ≤ (x a).1 i → t i ≤ (x b).1 i → actProb R l x a = actProb R l x b

/-- **A rule of the form has `EnoughAt i` exactly if its factor of the surplus of `i` is zero.**

* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `hA`: there are two different actions
* `t`, `α`, `b`, `c`: the targets and the factors
* `i`: the constraint

The result is the equivalence. -/
theorem enoughAt_iff [Fintype I] [DecidableEq I] (hA : ∃ a b : A, a ≠ b) (t : I → ℝ) (α : ℝ)
    (b c : I → ℝ) (i : I) :
    EnoughAt t i (severalRule t α b c : DataRule (ManyData I) A) ↔ c i = 0 := by
  constructor
  · intro H
    obtain ⟨a₁, a₂, hab⟩ := hA
    obtain ⟨x, hx1, hx2⟩ := exists_pair_data hab ((t, 0) : ManyData I)
      (Function.update t i (t i + 1), 0)
    have hm : IsMenu Set.univ [a₁, a₂] x := isMenu_pair hab (Set.mem_univ _) (Set.mem_univ _)
    have m1 : a₁ ∈ [a₁, a₂] := List.mem_cons_self
    have m2 : a₂ ∈ [a₁, a₂] := List.mem_cons_of_mem _ (List.mem_singleton_self _)
    have h := H _ x hm a₁ m1 a₂ m2 (fun j hj => by
        rw [hx1, hx2]
        exact (Function.update_of_ne hj _ _).symm) (by rw [hx1, hx2]) (by rw [hx1])
      (by rw [hx2]; show t i ≤ Function.update t i (t i + 1) i; rw [Function.update_self]; linarith)
    rw [severalRule, actProb_luceRule _ hm.nodup x m1, actProb_luceRule _ hm.nodup x m2,
      div_left_inj₀ (sum_map_pos_of_pos hm.ne_nil fun _ _ => severalWeight_pos t α b c _).ne', hx1,
      hx2] at h
    have e := severalWeight_change t α b c (t, 0) i (t i + 1)
    simp only at e
    rw [e, severalWeight_base, mul_one, ← Real.exp_zero] at h
    have h1 := Real.exp_injective h
    simpa using h1.symm
  · intro hc l x hm a ha b' hb' h1 h2 h3 h4
    rw [severalRule, actProb_luceRule _ hm.nodup x ha, actProb_luceRule _ hm.nodup x hb']
    congr 1
    rw [severalWeight, severalWeight, h2]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      rw [hc, zero_mul, zero_mul, max_eq_left (sub_nonpos.2 h3), max_eq_left (sub_nonpos.2 h4)]
    · rw [h1 j hj]

end SafeAgents.Constrained
