import Trial.Rules.VersionsSigns

/-!
# A factor for each action

The axiom ‘an action that is at least as good in everything is at least as probable’ says two
things: better data are not less probable, and equal data are equally probable. If continuity takes
the place of the axiom, the second thing is gone as well. This file shows that this matters.

* **`namedRule`**: the rule with several limits in which each action has a factor of its own, so
  that its name counts and not only its data.
* **`names_needed`**: with two different actions, such a rule can meet all axioms of the list apart
  from `pareto`, be continuous in the data, and still not be the rule with several limits, for any
  choice of the numbers. So `signForm_iff_unique` in `Trial/Rules/VersionsSigns.lean` needs its
  first condition: actions with the same data are equally probable.
-/

namespace SafeAgents.Constrained

variable {I A : Type}

/-- **The rule with several limits and a factor for each action**: the probabilities are in
proportion to the factor of the action times `severalWeight`.

* `I`, `A`: the constraints and the actions (implicit)
* `[Fintype I]`: `I` is finite
* `w`: the factor of each action
* `t`, `α`, `b`, `c`: the targets and the numbers, as in `severalWeight`

The result is a rule on the data of the actions. -/
noncomputable def namedRule [Fintype I] (w : A → ℝ) (t : I → ℝ) (α : ℝ) (b c : I → ℝ) :
    DataRule (ManyData I) A := fun l x =>
  luceRule (fun p : A × ManyData I => w p.1 * severalWeight t α b c p.2) l fun a => (a, x a)

section

variable [Fintype I] {w : A → ℝ} (hw : ∀ a, 0 < w a) (t : I → ℝ) (α : ℝ) (b c : I → ℝ)

/-- The probability of an available action.

* `I`, `A`: the constraints and the actions (implicit)
* `[Fintype I]`: `I` is finite
* `w`: the factor of each action (implicit)
* `t`, `α`, `b`, `c`: the targets and the numbers
* `l`, `hl`: a list that names no action twice (the first implicit)
* `x`: the data
* `a`, `ha`: an action of the list (the first implicit)

The result is an equation. -/
theorem actProb_namedRule {l : List A} (hl : l.Nodup) (x : A → ManyData I) {a : A} (ha : a ∈ l) :
    actProb (namedRule w t α b c) l x a = w a * severalWeight t α b c (x a) /
      (l.map fun e => w e * severalWeight t α b c (x e)).sum :=
  actProb_luceRule (fun p : A × ManyData I => w p.1 * severalWeight t α b c p.2) hl
    (fun a => (a, x a)) ha

include hw

/-- The weights with factors are positive.

* `I`, `A`: the constraints and the actions (implicit)
* `[Fintype I]`: `I` is finite
* `w`, `hw`: the factors, positive (the first implicit)
* `t`, `α`, `b`, `c`: the targets and the numbers
* `p`: an action with its data

The result is an inequality for every action and every datum. -/
theorem namedWeight_pos (p : A × ManyData I) : 0 < w p.1 * severalWeight t α b c p.2 :=
  mul_pos (hw p.1) (severalWeight_pos t α b c p.2)

/-- **The rule obeys the laws of a rule.**

* `I`, `A`: the constraints and the actions (implicit)
* `[Fintype I]`: `I` is finite
* `w`, `hw`: the factors, positive (the first implicit)
* `t`, `α`, `b`, `c`: the targets and the numbers

The result is `IsRuleOn` on all data. -/
theorem namedRule_isRuleOn : (namedRule w t α b c : DataRule (ManyData I) A).IsRuleOn Set.univ := by
  have h := luceRule_isRuleOn (A := A) (D := Set.univ)
    (v := fun p : A × ManyData I => w p.1 * severalWeight t α b c p.2)
    fun p _ => namedWeight_pos hw t α b c p
  have hm : ∀ {l : List A} {x : A → ManyData I}, IsMenu Set.univ l x →
      IsMenu Set.univ l fun a => (a, x a) := fun hm => ⟨hm.ne_nil, hm.nodup, fun _ _ => trivial⟩
  exact ⟨fun l x a h' => h.onList l _ a (hm h'), fun l x x' h' e =>
    h.reads l _ _ (hm h') fun a ha => by rw [e a ha], fun l x h' => h.prob l _ (hm h')⟩

/-- **The rule is continuous in the data.**

* `I`, `A`: the constraints and the actions (implicit)
* `[Fintype I]`: `I` is finite
* `w`, `hw`: the factors, positive (the first implicit)
* `t`, `α`, `b`, `c`: the targets and the numbers

The result is `ContMany`. -/
theorem namedRule_contMany : ContMany (namedRule w t α b c : DataRule (ManyData I) A) := by
  let _ : TopologicalSpace A := ⊥
  have _ : DiscreteTopology A := ⟨rfl⟩
  intro l h0 hl a ha
  have h1 : Continuous (severalWeight t α b c) := by
    unfold severalWeight
    fun_prop
  have h2 : Continuous fun p : A × ManyData I => w p.1 * severalWeight t α b c p.2 :=
    (continuous_of_discreteTopology.comp continuous_fst).mul (h1.comp continuous_snd)
  have h := luceRule_contData (A := A) (D := Set.univ)
    (fun p _ => namedWeight_pos hw t α b c p) h2.continuousOn l h0 hl a ha
  rw [show {x : A → A × ManyData I | ∀ b ∈ l, x b ∈ Set.univ} = Set.univ from
    Set.eq_univ_of_forall fun _ _ _ => Set.mem_univ _, continuousOn_univ] at h
  exact h.comp (continuous_pi fun e => continuous_const.prodMk (continuous_apply e))

/-- **The rule meets every axiom of the list apart from `pareto`.**

* `I`, `A`: the constraints and the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hA`: there are two different actions
* `w`, `hw`: the factors, positive (the first implicit)
* `t`, `α`, `b`, `c`: the targets and the numbers
* `X`, `hX`: an axiom of the list other than `pareto`

The result is that it holds. -/
theorem namedRule_holds [DecidableEq I] (hA : ∃ a b : A, a ≠ b) (X : SeveralAxiom I)
    (hX : X ≠ .pareto) : X.Holds t (namedRule w t α b c : DataRule (ManyData I) A) := by
  have hm : ∀ {l : List A} {x : A → ManyData I}, IsMenu Set.univ l x →
      IsMenu Set.univ l fun a => (a, x a) := fun hm => ⟨hm.ne_nil, hm.nodup, fun _ _ => trivial⟩
  have hv := namedWeight_pos hw t α b c
  have hW := severalWeight_pos t α b c
  -- what does not change the quotients of `severalWeight` does not change this rule either
  have inv : ∀ (D : Set (ManyData I)) (T : ManyData I → ManyData I),
      InvariantUnder D T (severalRule t α b c : DataRule (ManyData I) A) →
        InvariantUnder D T (namedRule w t α b c : DataRule (ManyData I) A) := by
    intro D T h l x h1 h2 a ha
    have r : ∀ e ∈ l, w e * severalWeight t α b c (T (x e)) =
        severalWeight t α b c (T (x a)) / severalWeight t α b c (x a) *
          (w e * severalWeight t α b c (x e)) := fun e he => by
      have h3 := luceRule_ratio_of_invariant hA (fun y _ => hW y) h (h1.mem e he) (h1.mem a ha)
        (h2.mem e he) (h2.mem a ha)
      have h4 := (hW (x a)).ne'
      rw [div_mul_eq_mul_div, eq_div_iff h4]
      linear_combination w e * h3
    rw [actProb_namedRule t α b c h1.nodup _ ha, actProb_namedRule t α b c h1.nodup _ ha,
      r a ha, List.map_congr_left r, List.sum_map_mul_left,
      mul_div_mul_left _ _ (div_pos (hW _) (hW _)).ne']
  cases X with
  | positive => exact fun l x h a ha => luceRule_axiomD3 (fun p _ => hv p) l _ (hm h) a ha
  | luce => exact fun l l' x h h' => luceRule_axiomD4 Set.univ _ l l' _ (hm h) (hm h')
  | pareto => exact absurd rfl hX
  | assistance => exact fun k => inv _ _ (severalRule_holds_any t α b c .assistance hX k)
  | below i => exact fun k => inv _ _ (severalRule_holds_any t α b c (.below i) hX k)
  | above i => exact fun k => inv _ _ (severalRule_holds_any t α b c (.above i) hX k)

end

/-- **Without ‘equal data, equal probability’ there are other rules.**

* `I`, `A`: the constraints and the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hA`: there are two different actions
* `t`: the targets

The result is a rule that obeys the laws of a rule, is continuous in the data and meets every axiom
of the list apart from `pareto`, but is not `severalRule t α b c` for any real numbers. -/
theorem names_needed [Fintype I] [DecidableEq I] (hA : ∃ a b : A, a ≠ b) (t : I → ℝ) :
    ∃ R : DataRule (ManyData I) A, R.IsRuleOn Set.univ ∧ ContMany R ∧
      (∀ X : SeveralAxiom I, X ≠ .pareto → X.Holds t R) ∧
        ∀ α b c, ¬ SameOn Set.univ R (severalRule t α b c) := by
  classical
  obtain ⟨a, e, hae⟩ := id hA
  let w : A → ℝ := fun d => if d = a then 2 else 1
  have hw : ∀ d, 0 < w d := fun d => by
    show (0 : ℝ) < if d = a then 2 else 1
    split_ifs
    · exact two_pos
    · exact one_pos
  refine ⟨namedRule w t 0 0 0, namedRule_isRuleOn hw t 0 0 0, namedRule_contMany hw t 0 0 0,
    namedRule_holds hw t 0 0 0 hA, fun α b c h => ?_⟩
  -- two actions with the same data
  have hm : IsMenu Set.univ [a, e] fun _ => ((t, 0) : ManyData I) :=
    isMenu_pair hae (Set.mem_univ _) (Set.mem_univ _)
  have ha : a ∈ [a, e] := List.mem_cons_self
  have he : e ∈ [a, e] := List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have h1 := equal_of_copy (h.symm.axiomD2 (luceRule_axiomD2 _ _)) hm ha he rfl
  have wa : w a = 2 := ite_eq_left rfl
  have we : w e = 1 := ite_eq_right hae.symm
  rw [actProb_namedRule t 0 0 0 hm.nodup _ ha, actProb_namedRule t 0 0 0 hm.nodup _ he] at h1
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, severalWeight_base, wa,
    we] at h1
  norm_num at h1

end SafeAgents.Constrained
