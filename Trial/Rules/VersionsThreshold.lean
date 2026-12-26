import Trial.Rules.VersionsLuceForm

/-!
# Rules with a threshold leave actions out, and they obey the choice axiom

By `bestClass_iff` (`Trial/Rules/VersionsLuceForm.lean`) the rules that read neither names nor
places and obey Luce's choice axiom use only the best class of data present, with weights inside it.
This file gives cases in which the datum of an action is its value, a real number.

* **`threshold_same`**: "take the actions whose value is at least a level, all with the same
  probability, and if there is none, take any action" has two classes: the values that reach the
  level, and the others. **`threshold_axioms`**: so it meets the two demands, but some action gets
  the probability 0.
* **`thresholdBest_same`**: "if there is none, take only the actions with the highest value" has
  more classes: the values that reach the level are one, and every value below it is one by itself.

Definitions: `thresholdRule`, `thresholdBest`.
-/

namespace SafeAgents

variable {V A : Type}

/-- **Classes from a number for each datum**: a datum with a greater number is in a better class,
and data with the same number are in one class.

* `V`: the data (implicit)
* `D`: the admissible data
* `k`: the number of each datum

The result is `ClassOrder`. -/
theorem classOrder_of (D : Set V) (k : V → ℝ) : ClassOrder D fun x y => k y ≤ k x where
  total _ _ _ _ := le_total _ _
  trans _ _ _ _ _ _ h h' := h'.trans h

/-- **The rule with a threshold**: actions whose value is at least a level are taken, all with the
same probability; if there is none, every action is.

* `A`: the actions (implicit)
* `t`: the level

The result is a rule on values. -/
noncomputable def thresholdRule (t : ℝ) : DecisionRule ℝ A := by
  classical exact fun l q =>
    if ∃ a ∈ l, t ≤ q a then uniformTie (l.filter fun a => t ≤ q a) else uniformTie l

/-- **The rule with a threshold that falls back on the best actions**: actions whose value is at
least a level are taken, all with the same probability; if there is none, the actions with the
highest value are.

* `A`: the actions (implicit)
* `t`: the level

The result is a rule on values. -/
noncomputable def thresholdBest (t : ℝ) : DecisionRule ℝ A := by
  classical exact fun l q =>
    if ∃ a ∈ l, t ≤ q a then uniformTie (l.filter fun a => t ≤ q a) else
      uniformTie (l.filter fun a => ∀ b ∈ l, q b ≤ q a)

/-- A Luce rule in which all weights are 1 is the uniform rule.

* `A`: the actions (implicit)
* `l`, `q`: the list of actions, and their values

The result is an equation. -/
theorem luceRule_one (l : List A) (q : A → ℝ) : luceRule (fun _ => 1) l q = uniformTie l := by
  show FinDist.ofFn l (fun _ => 1 / (l.map fun _ => (1 : ℝ)).sum) = FinDist.ofFn l _
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one]

/-- **The rule with a threshold uses the best class present**, if the values that reach the level
are one class and all others are a second one.

* `A`: the actions (implicit)
* `t`: the level
* `D`: the admissible values

The result is that the two rules are the same. -/
theorem threshold_same (t : ℝ) (D : Set ℝ) : SameOn D (thresholdRule t : DecisionRule ℝ A)
    (bestClassRule (fun x y => (if t ≤ y then (1 : ℝ) else 0) ≤ if t ≤ x then 1 else 0)
      fun _ => 1) := by
  classical
  intro l q _ a _
  show _ = actProb (luceRule fun _ => 1) (topOf _ l q) q a
  unfold actProb
  rw [luceRule_one]
  refine congrArg (fun d => FinDist.toFinsupp d a) ?_
  unfold thresholdRule topOf
  split_ifs with h
  · obtain ⟨c, hc, hct⟩ := h
    refine congrArg uniformTie (List.filter_congr fun b _ => ?_)
    simp only [decide_eq_decide]
    refine ⟨fun hb d _ => ?_, fun hb => ?_⟩
    · rw [ite_eq_left hb]
      split_ifs <;> norm_num
    · have := hb c hc
      rw [ite_eq_left hct] at this
      by_contra hn
      rw [ite_eq_right hn] at this
      norm_num at this
  · refine congrArg uniformTie (List.filter_eq_self.2 fun b hb => ?_).symm
    push Not at h
    refine decide_eq_true fun d hd => ?_
    show (if t ≤ q d then (1 : ℝ) else 0) ≤ if t ≤ q b then 1 else 0
    rw [ite_eq_right (not_le.2 (h d hd)), ite_eq_right (not_le.2 (h b hb))]

/-- **The rule with a threshold meets the two demands of the theorem, and it leaves actions out.**

* `A`: the actions (implicit)
* `t`: the level
* `a`, `b`, `hab`: two different actions (the first two implicit)

The result has three parts: the rule reads neither names nor places; it obeys the choice axiom; and
not every available action has a positive probability. -/
theorem threshold_axioms (t : ℝ) {a b : A} (hab : a ≠ b) :
    AxiomD2 Set.univ (thresholdRule t : DecisionRule ℝ A) ∧
      AxiomD4 Set.univ (thresholdRule t : DecisionRule ℝ A) ∧
        ¬ AxiomD3 Set.univ (thresholdRule t : DecisionRule ℝ A) := by
  have ho := classOrder_of (Set.univ : Set ℝ) fun x => if t ≤ x then (1 : ℝ) else 0
  have hs := threshold_same (A := A) t Set.univ
  refine ⟨hs.symm.axiomD2 (bestClassRule_axiomD2 ho _),
    hs.symm.axiomD4 (bestClassRule_axiomD4 ho _), fun h => ?_⟩
  have := (bestClass_positive ho (fun _ _ => one_pos) hs hab).1 h (t - 1) trivial t trivial
  rw [ite_eq_left le_rfl, ite_eq_right (by linarith)] at this
  norm_num at this

/-- **The rule that falls back on the best actions uses the best class present, too**, if the values
that reach the level are one class and every value below it is one by itself.

* `A`: the actions (implicit)
* `t`: the level
* `D`: the admissible values

The result is that the two rules are the same. -/
theorem thresholdBest_same (t : ℝ) (D : Set ℝ) : SameOn D (thresholdBest t : DecisionRule ℝ A)
    (bestClassRule (fun x y => min y t ≤ min x t) fun _ => 1) := by
  classical
  intro l q _ a _
  show _ = actProb (luceRule fun _ => 1) (topOf _ l q) q a
  unfold actProb
  rw [luceRule_one]
  refine congrArg (fun d => FinDist.toFinsupp d a) ?_
  unfold thresholdBest topOf
  split_ifs with h
  · obtain ⟨c, hc, hct⟩ := h
    refine congrArg uniformTie (List.filter_congr fun b _ => ?_)
    simp only [decide_eq_decide]
    refine ⟨fun hb d _ => ?_, fun hb => ?_⟩
    · rw [min_eq_right hb]
      exact min_le_right _ _
    · have := hb c hc
      rw [min_eq_right hct] at this
      exact this.trans (min_le_left _ _)
  · push Not at h
    refine congrArg uniformTie (List.filter_congr fun b hb => ?_)
    simp only [decide_eq_decide]
    refine forall₂_congr fun d hd => ?_
    rw [min_eq_left (h d hd).le, min_eq_left (h b hb).le]

end SafeAgents
