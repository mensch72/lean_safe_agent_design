import Trial.Rules.RefAxiomsVerdicts
import Trial.Rules.ConstrainedFormIndep

/-!
# The axioms for the own versions and for power only: which are needed (trial)

`Trial/Rules/RefAxiomsOwn.lean` and `Trial/Rules/RefAxiomsImagined.lean` characterise the greatest
and the least solution and the power only version. This file has an example for each axiom that the
others do not give it.

* **`ownGreatest_independent`**, **`ownLeast_independent`**: of the three axioms of
  `ownGreatest_iff` and of `ownLeast_iff` none follows from the other two.
* **`powerAt_independent`**: of the axioms (R3), (D3), (D4), (D6) of `powerAt_iff` none follows from
  the others, for three different actions. The imagined choices of the examples:

| broken | the imagined choice |
|---|---|
| (R3) | `∝ 1 + exp(ℓ a)` |
| (D3) | equal shares for the best actions |
| (D4) | `∝ exp(n ℓ a)`, `n` the number of available actions |
| (D6) | `∝ exp(−ℓ a)` |

**Status**: proved with the standard axioms only; no `sorry`. New definitions, for the examples:
`levelRule`, `imaginedRef`.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-! ### The own versions -/

/-- **None of the three axioms of the greatest solution follows from the other two.** Without (R1):
no number is allowed at all. Without (R23): the greatest solution plus 1. Without (R24): the least
solution, for three actions.

* `P`: the numbers of the rule (implicit)
* `hP`: their signs

The result is, for each axiom, a reference that meets the other two and not this one. -/
theorem ownGreatest_independent {P : Par} (hP : P.Ok) :
    (∃ R : Ref (Fin 3), RefKept P R ∧ RefHighest P R ∧ ¬ RefOne R) ∧
    (∃ R : Ref (Fin 3), RefOne R ∧ RefHighest P R ∧ ¬ RefKept P R) ∧
    ∃ R : Ref (Fin 3), RefOne R ∧ RefKept P R ∧ ¬ RefHighest P R := by
  obtain ⟨c₀, hc₀, x, y, hx, hy, hxy⟩ := own_two_solutions hP
  have hg := (ownGreatest_iff hP (ownGreatest (A := Fin 3) P)).2 fun _ _ _ => Iff.rfl
  have hl := (ownLeast_iff hP (ownLeast (A := Fin 3) P)).2 fun _ _ _ => Iff.rfl
  refine ⟨⟨fun _ _ => False, fun _ _ _ h => h.elim, fun _ _ _ h => h.elim, fun h => ?_⟩,
    ⟨fun c r => ownGreatest P c (r - 1), fun c hc => ?_, fun c hc r hr z hz => ?_, fun h => ?_⟩,
    ⟨ownLeast P, hl.1, fun c _ r hr => (show c.present (P.law c r) = r from hr.1).ge, fun h => ?_⟩⟩
  · obtain ⟨r, hr, -⟩ := h c₀ hc₀
    exact hr
  · obtain ⟨r, hr, hu⟩ := hg.1 c hc
    refine ⟨r + 1, ?_, fun r' hr' => ?_⟩
    · show ownGreatest P c (r + 1 - 1)
      rwa [add_sub_cancel_right]
    · have e : r' - 1 = r := hu _ hr'
      linarith
  · have e := hg.2.2 c hc (r - 1) hr z hz
    linarith
  · obtain ⟨r, hr, -⟩ := hg.1 c₀ hc₀
    have hr' : ownGreatest P c₀ (r + 1 - 1) := by rwa [add_sub_cancel_right]
    have e := hg.2.2 c₀ hc₀ r hr (r + 1) (h c₀ hc₀ (r + 1) hr')
    linarith
  · obtain ⟨r, hr, -⟩ := hl.1 c₀ hc₀
    have e1 := h c₀ hc₀ r hr x (show c₀.present (P.law c₀ x) = x from hx).ge
    have e2 := h c₀ hc₀ r hr y (show c₀.present (P.law c₀ y) = y from hy).ge
    exact hxy (by rw [le_antisymm e1 (hr.2 hx), le_antisymm e2 (hr.2 hy)])

/-- **None of the three axioms of the least solution follows from the other two.** The examples are
those of `ownGreatest_independent`, with the roles exchanged.

* `P`: the numbers of the rule (implicit)
* `hP`: their signs

The result is, for each axiom, a reference that meets the other two and not this one; the second
axiom is that the reference is at least the level under the law that results. -/
theorem ownLeast_independent {P : Par} (hP : P.Ok) :
    (∃ R : Ref (Fin 3), (∀ c : ChoicePoint (Fin 3), c.Ok → ∀ r, R c r →
      c.present (P.law c r) ≤ r) ∧ RefLowest P R ∧ ¬ RefOne R) ∧
    (∃ R : Ref (Fin 3), RefOne R ∧ RefLowest P R ∧ ¬ ∀ c : ChoicePoint (Fin 3), c.Ok → ∀ r,
      R c r → c.present (P.law c r) ≤ r) ∧
    ∃ R : Ref (Fin 3), RefOne R ∧ (∀ c : ChoicePoint (Fin 3), c.Ok → ∀ r, R c r →
      c.present (P.law c r) ≤ r) ∧ ¬ RefLowest P R := by
  obtain ⟨c₀, hc₀, x, y, hx, hy, hxy⟩ := own_two_solutions hP
  have hg := (ownGreatest_iff hP (ownGreatest (A := Fin 3) P)).2 fun _ _ _ => Iff.rfl
  have hl := (ownLeast_iff hP (ownLeast (A := Fin 3) P)).2 fun _ _ _ => Iff.rfl
  refine ⟨⟨fun _ _ => False, fun _ _ _ h => h.elim, fun _ _ _ h => h.elim, fun h => ?_⟩,
    ⟨fun c r => ownLeast P c (r + 1), fun c hc => ?_, fun c hc r hr z hz => ?_, fun h => ?_⟩,
    ⟨ownGreatest P, hg.1, fun c _ r hr => (show c.present (P.law c r) = r from hr.1).le,
      fun h => ?_⟩⟩
  · obtain ⟨r, hr, -⟩ := h c₀ hc₀
    exact hr
  · obtain ⟨r, hr, hu⟩ := hl.1 c hc
    refine ⟨r - 1, ?_, fun r' hr' => ?_⟩
    · show ownLeast P c (r - 1 + 1)
      rwa [sub_add_cancel]
    · have e : r' + 1 = r := hu _ hr'
      linarith
  · have e := hl.2.2 c hc (r + 1) hr z hz
    linarith
  · obtain ⟨r, hr, -⟩ := hl.1 c₀ hc₀
    have hr' : ownLeast P c₀ (r - 1 + 1) := by rwa [sub_add_cancel]
    have e := hl.2.2 c₀ hc₀ r hr (r - 1) (h c₀ hc₀ (r - 1) hr')
    linarith
  · obtain ⟨r, hr, -⟩ := hg.1 c₀ hc₀
    have e1 := h c₀ hc₀ r hr x (show c₀.present (P.law c₀ x) = x from hx).le
    have e2 := h c₀ hc₀ r hr y (show c₀.present (P.law c₀ y) = y from hy).le
    exact hxy (by rw [le_antisymm (hr.2 hx) e1, le_antisymm (hr.2 hy) e2])

/-! ### Power only -/

/-- A rule on pairs, read as a rule on levels: the level takes the place of the assistance value.

* `A`: the actions
* `K`: the rule on pairs

The result is the rule on levels. -/
def levelRule (K : DataRule (ℝ × ℝ) A) : DataRule ℝ A := fun l x => K l fun a => (0, x a)

/-- The present level under an imagined choice, as a reference.

* `A`: the actions
* `K`: the imagined choice

The result is the reference. -/
def imaginedRef (K : DataRule ℝ A) : Ref A := fun c r => r = c.present (actProb K c.menu c.after)

/-- If a common shift changes no probability, the reference of the imagined choice meets (R3).

* `A`: the actions
* `K`: the imagined choice (implicit)
* `h`: a common shift of the levels changes no probability

The result is (R3). -/
theorem imaginedRef_shift {K : DataRule ℝ A}
    (h : ∀ t l x, l ≠ [] → l.Nodup → ∀ a, actProb K l (fun b => x b + t) a = actProb K l x a) :
    RefShift (imaginedRef K) := by
  intro c hc δ r hr
  have e : r = c.present (actProb K c.menu c.after) := hr
  show r + δ = c.present (actProb K c.menu fun a => c.after a + δ) + δ
  rw [e, funext fun a => h δ c.menu c.after hc.ne_nil hc.nodup a]

/-- If the reference of an imagined choice is `powerAt β`, then the choice is `∝ exp(β ℓ a)`.

* `A`: the actions
* `K`, `β`: the imagined choice and the sharpness (implicit)
* `h`: the references are the same
* `l`: the menu (implicit)
* `hl`, `hn`: it is not empty, and no action is listed twice
* `x`, `a`: the levels and an action

The result is the equality of the probabilities. -/
theorem law_of_powerAt {K : DataRule ℝ A} {β : ℝ} (h : SameRef (imaginedRef K) (powerAt β))
    {l : List A} (hl : l ≠ []) (hn : l.Nodup) (x : A → ℝ) (a : A) :
    actProb K l x a = actProb (luceRule fun y => Real.exp (β * y)) l x a :=
  (h ⟨l, x, fun _ => 0, fun p => p a, 0⟩ ⟨hl, hn, (continuous_apply a).continuousOn⟩ _).1 rfl

/-- **None of (R3), (D3), (D4), (D6) follows from the others** in the characterisation of the power
only version, for three different actions.

* `A`: the actions
* `hA`: there are three different actions

The result is, for each of the four, a reference that meets the others, with some imagined choice,
and is not `powerAt β` for a `β ≥ 0`. -/
theorem powerAt_independent (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) :
    (∃ R : Ref A, (∃ K, RefImagined K R ∧ AxiomD2 Set.univ K ∧ AxiomD3 Set.univ K ∧
      AxiomD4 Set.univ K ∧ AxiomD6 Set.univ (fun x => -x) K) ∧
      ∀ β, ¬ SameRef R (powerAt β)) ∧
    (∃ R : Ref A, (∃ K, RefImagined K R ∧ AxiomD2 Set.univ K ∧ AxiomD4 Set.univ K ∧
      AxiomD6 Set.univ (fun x => -x) K) ∧ RefShift R ∧ ∀ β, ¬ SameRef R (powerAt β)) ∧
    (∃ R : Ref A, (∃ K, RefImagined K R ∧ AxiomD2 Set.univ K ∧ AxiomD3 Set.univ K ∧
      AxiomD6 Set.univ (fun x => -x) K) ∧ RefShift R ∧ ∀ β, ¬ SameRef R (powerAt β)) ∧
    ∃ R : Ref A, (∃ K, RefImagined K R ∧ AxiomD2 Set.univ K ∧ AxiomD3 Set.univ K ∧
      AxiomD4 Set.univ K) ∧ RefShift R ∧ ∀ β, 0 ≤ β → ¬ SameRef R (powerAt β) := by
  classical
  have hA' := hA
  obtain ⟨a, b, z, hab, -, -⟩ := hA'
  have hpair : ∀ {l : List A} {x : A → ℝ}, IsMenu Set.univ l x →
      IsMenu Set.univ l fun a => ((0 : ℝ), x a) := fun h =>
    ⟨h.ne_nil, h.nodup, fun _ _ => Set.mem_univ _⟩
  have huniv : ∀ {l : List A} (x : A → ℝ), l ≠ [] → l.Nodup → IsMenu Set.univ l x := fun x h1 h2 =>
    ⟨h1, h2, fun _ _ => Set.mem_univ _⟩
  -- what the axioms on pairs give for the levels
  have two : ∀ {K : DataRule (ℝ × ℝ) A}, FormAxiom.names.Holds 0 K →
      AxiomD2 Set.univ (levelRule K) := fun h σ l l' x x' hm hm' hp hd a ha =>
    h σ l l' (fun a => (0, x a)) (fun a => (0, x' a)) (hpair hm) (hpair hm') hp
      (fun b hb => by rw [hd b hb]) a ha
  have three : ∀ {K : DataRule (ℝ × ℝ) A}, FormAxiom.positive.Holds 0 K →
      AxiomD3 Set.univ (levelRule K) := fun h l x hm a ha => h l (fun a => (0, x a)) (hpair hm) a ha
  have four : ∀ {K : DataRule (ℝ × ℝ) A}, FormAxiom.luce.Holds 0 K →
      AxiomD4 Set.univ (levelRule K) := fun h l l' x hm hm' a b h1 h2 h3 h4 =>
    h l l' (fun a => (0, x a)) (hpair hm) (hpair hm') a b h1 h2 h3 h4
  have six : ∀ {K : DataRule (ℝ × ℝ) A}, FormAxiom.pareto.Holds 0 K →
      AxiomD6 Set.univ (fun x => -x) (levelRule K) := fun h l x hm a ha b hb hle =>
    h l (fun a => (0, x a)) (hpair hm) a ha b hb le_rfl (neg_le_neg_iff.1 hle)
  have rule : ∀ {K : DataRule (ℝ × ℝ) A}, K.IsRuleOn Set.univ →
      (levelRule K).IsRuleOn Set.univ := fun h =>
    ⟨fun l x a hm ha => h.onList l _ a (hpair hm) ha,
      fun l x x' hm hd => h.reads l _ _ (hpair hm) fun a ha => by rw [hd a ha],
      fun l x hm => h.prob l _ (hpair hm)⟩
  have shift : ∀ {K : DataRule (ℝ × ℝ) A}, K.IsRuleOn Set.univ → FormAxiom.assistance.Holds 0 K →
      RefShift (imaginedRef (levelRule K)) := fun {K} hr h => imaginedRef_shift
    fun t l x hl hn u => by
      by_cases hu : u ∈ l
      · exact h t l (fun a => (0, x a)) (hpair (huniv x hl hn)) (hpair (huniv _ hl hn)) u hu
      · rw [actProb_out (rule hr) hl hn _ hu, actProb_out (rule hr) hl hn _ hu]
  refine ⟨⟨imaginedRef (luceRule fun x => 1 + Real.exp x), ⟨_, ⟨luceRule_isRuleOn fun x _ =>
      add_pos one_pos (Real.exp_pos x), fun _ _ _ => Iff.rfl⟩, luceRule_axiomD2 _ _,
      luceRule_axiomD3 fun x _ => add_pos one_pos (Real.exp_pos x), luceRule_axiomD4 _ _, ?_⟩,
      fun β h => ?_⟩,
    ⟨imaginedRef (levelRule mostAssist), ⟨_, ⟨rule (mostAssist_verdict ⟨a, b, hab⟩ 0).1,
      fun _ _ _ => Iff.rfl⟩, two ?_, four ?_, six ?_⟩, shift ?_ ?_, fun β h => ?_⟩,
    ⟨imaginedRef (levelRule countSharp), ⟨_, ⟨rule (countSharp_verdict hA 0).1,
      fun _ _ _ => Iff.rfl⟩, two ?_, three ?_, six ?_⟩, shift ?_ ?_, fun β h => ?_⟩,
    ⟨powerAt (-1), ⟨_, powerAt_imagined (-1), luceRule_axiomD2 _ _,
      luceRule_axiomD3 fun _ _ => Real.exp_pos _, luceRule_axiomD4 _ _⟩, powerAt_shift (-1),
      fun β hβ h => ?_⟩⟩
  · intro l x hm u hu v hv hle
    have hs : 0 < (l.map fun w => 1 + Real.exp (x w)).sum :=
      List.sum_pos _ (by
        intro y hy
        obtain ⟨w, -, rfl⟩ := List.mem_map.1 hy
        exact add_pos one_pos (Real.exp_pos _)) (by simpa using hm.ne_nil)
    rw [actProb_luceRule _ hm.nodup _ hu, actProb_luceRule _ hm.nodup _ hv]
    exact div_le_div_of_nonneg_right
      (add_le_add_right (Real.exp_le_exp.2 (neg_le_neg_iff.1 hle)) 1) hs.le
  · -- `1 + exp` does not shift
    have hn : [a, b].Nodup := by simp [hab]
    obtain ⟨ℓ, ha, hb⟩ : ∃ ℓ : A → ℝ, ℓ a = 0 ∧ ℓ b = 1 :=
      ⟨fun u => if u = a then 0 else 1, ite_eq_left rfl, ite_eq_right hab.symm⟩
    have hR : RefShift (imaginedRef (luceRule fun x => 1 + Real.exp x) : Ref A) :=
      h.symm.refShift (powerAt_shift β)
    have e := RefImagined.shift ⟨luceRule_isRuleOn fun x _ => add_pos one_pos (Real.exp_pos x),
      fun _ _ _ => Iff.rfl⟩ hR (List.cons_ne_nil a [b]) hn ℓ 1 a
    rw [actProb_luceRule _ hn _ (by simp), actProb_luceRule _ hn _ (by simp)] at e
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add, ha, hb,
      Real.exp_zero] at e
    have h2 : Real.exp (1 + 1) = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
    rw [h2, div_eq_div_iff (by positivity) (by positivity)] at e
    have h3 : (Real.exp 1 - 1) ^ 2 = 0 := by nlinarith
    have h4 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
    have h5 : Real.exp 1 - 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 h3
    linarith
  · exact (mostAssist_verdict ⟨a, b, hab⟩ 0).2.2 .names (by simp)
  · exact (mostAssist_verdict ⟨a, b, hab⟩ 0).2.2 .luce (by simp)
  · exact (mostAssist_verdict ⟨a, b, hab⟩ 0).2.2 .pareto (by simp)
  · exact (mostAssist_verdict ⟨a, b, hab⟩ 0).1
  · exact (mostAssist_verdict ⟨a, b, hab⟩ 0).2.2 .assistance (by simp)
  · refine (mostAssist_verdict ⟨a, b, hab⟩ 0).2.1 fun l x hm u hu => ?_
    have e := law_of_powerAt h hm.ne_nil hm.nodup (fun a => (x a).2) u
    show 0 < actProb (levelRule mostAssist) l (fun a => (x a).2) u
    rw [e]
    exact luceRule_axiomD3 (D := Set.univ) (fun _ _ => Real.exp_pos _) l _
      (huniv _ hm.ne_nil hm.nodup) u hu
  · exact (countSharp_verdict hA 0).2.2 .names (by simp)
  · exact (countSharp_verdict hA 0).2.2 .positive (by simp)
  · exact (countSharp_verdict hA 0).2.2 .pareto (by simp)
  · exact (countSharp_verdict hA 0).1
  · exact (countSharp_verdict hA 0).2.2 .assistance (by simp)
  · refine (countSharp_verdict hA 0).2.1 fun l l' x hm hm' u v h1 h2 h3 h4 => ?_
    show actProb (levelRule countSharp) l (fun a => (x a).2) u *
        actProb (levelRule countSharp) l' (fun a => (x a).2) v =
      actProb (levelRule countSharp) l (fun a => (x a).2) v *
        actProb (levelRule countSharp) l' (fun a => (x a).2) u
    rw [law_of_powerAt h hm.ne_nil hm.nodup, law_of_powerAt h hm.ne_nil hm.nodup,
      law_of_powerAt h hm'.ne_nil hm'.nodup, law_of_powerAt h hm'.ne_nil hm'.nodup]
    exact luceRule_axiomD4 (D := Set.univ) _ l l' _ (huniv _ hm.ne_nil hm.nodup)
      (huniv _ hm'.ne_nil hm'.nodup) u v h1 h2 h3 h4
  · have e := powerAt_inj hab h
    linarith

end SafeAgents.Constrained
