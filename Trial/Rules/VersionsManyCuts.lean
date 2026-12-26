import SafeAgents.Rules.EndlessRuleExists

/-!
# The numbers of the note's rule, cut after `n` steps

A play may go on for ever. The weighted number of goals of a human and the value `V_L` are then
computed by applying the note's recursions `n` times.

* `countWithin`: the weighted number of goals that take at most `n` steps; `lowWithin`: the part of
  `V_L` of the first `n` steps.
* **`countWithin_continuous`**, **`lowWithin_continuous`**: each cut depends continuously on the
  policy, even if there are infinitely many situations. For after `n` steps only finitely many are
  possible, since each step reads finitely many.
* `one_le_countWithin`, `lowWithin_nonneg`: their sizes.

Definitions: `OpenHier.countWithin`, `OpenHier.lowWithin`.
-/

namespace SafeAgents

open Hierarchy Constrained

namespace OpenHier

variable {H A Ar ι : Type} {St : ι → Type} {N : OpenHier H A Ar ι St}

/-! ### Cuts -/

/-- **The weighted number of goals that take at most `n` steps**: the note's recursion, applied `n`
times, from the value 1 on. Each hand-over is a step, too.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `p`: the policy
* `h`: the human
* `n`: the number of steps
* `s`: the situation

The result is a number. -/
noncomputable def countWithin (N : OpenHier H A Ar ι St) (p : Sit ι St → Ar → ℝ) (h : H) :
    ℕ → Sit ι St → ℝ
  | 0, _ => 1
  | n + 1, s => N.countGiven h s + N.countPart p h (N.countWithin p h n) s

/-- **The part of `V_L` that belongs to the first `n` steps**: the note's recursion, applied `n`
times, from the value 0 on.

* `[Fintype H]`: there are finitely many players
* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `p`: the policy
* `V`: the weighted numbers of goals of each human, from which the present power is computed
* `n`: the number of steps
* `s`: the situation

The result is a number. -/
noncomputable def lowWithin [Fintype H] (N : OpenHier H A Ar ι St) (p : Sit ι St → Ar → ℝ)
    (V : H → Sit ι St → ℝ) : ℕ → Sit ι St → ℝ
  | 0, _ => 0
  | n + 1, s => N.lowGiven p V s + N.lowPart p (N.lowWithin p V n) s

/-! ### One step depends continuously on the policy and on the numbers after it -/

section Continuity

variable {X : Type} [TopologicalSpace X] {q : X → Sit ι St → Ar → ℝ}

/-- **One step of the recursion for the numbers of goals depends continuously on the policy and on
the numbers after the step.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `X`, `[TopologicalSpace X]`: the parameters (implicit)
* `N`, `q`: the data, and a policy for each parameter (implicit)
* `hS`, `hc`: the data are sound, and the policy is continuous in the parameter
* `h`: the human
* `f`, `hf`: numbers that are continuous in the parameter (the first implicit)
* `s`: the situation

The result is a proposition. -/
theorem countPart_continuous (hS : N.Sound) (hc : ∀ s a, Continuous fun x => q x s a) (h : H)
    {f : X → Sit ι St → ℝ} (hf : ∀ s, Continuous fun x => f x s) (s : Sit ι St) :
    Continuous fun x => N.countPart (q x) h (f x) s := by
  unfold countPart
  cases N.base.hand s with
  | some μ => exact expect_continuous fun s' _ => hf s'
  | none =>
    by_cases he : N.base.atEdge s = true
    · simp only [he, ite_true]
      exact continuous_const
    · simp only [he, Bool.false_eq_true, ite_false]
      match s with
      | [] => exact continuous_const
      | ix :: up =>
        exact continuous_finsetSum _ fun y _ =>
          (wayTerm_continuous hS h y fun a => hc _ a).mul (hf _)

/-- One step of the discounted recursion for `V_L` depends continuously on the policy and on the
numbers after the step.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `X`, `[TopologicalSpace X]`: the parameters (implicit)
* `N`, `q`, `hc`: the data, and a policy that is continuous in the parameter (the first two
  implicit)
* `f`, `hf`: numbers that are continuous in the parameter (the first implicit)
* `s`: the situation

The result is a proposition. -/
theorem lowPart_continuous (hc : ∀ s a, Continuous fun x => q x s a) {f : X → Sit ι St → ℝ}
    (hf : ∀ s, Continuous fun x => f x s) (s : Sit ι St) :
    Continuous fun x => N.lowPart (q x) (f x) s := by
  unfold lowPart
  cases N.base.hand s with
  | some μ => exact expect_continuous fun s' _ => hf s'
  | none =>
    by_cases he : N.base.atEdge s = true
    · simp only [he, ite_true]
      exact continuous_const
    · simp only [he, Bool.false_eq_true, ite_false]
      refine continuous_finsetSum _ fun a _ => (hc s a).mul ?_
      match s with
      | [] => exact continuous_const
      | ix :: up => exact expect_continuous fun m _ => continuous_const.mul (hf _)

/-- The present part of `V_L` depends continuously on the policy and on the numbers of goals.

* `[Fintype H]`: there are finitely many players
* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `X`, `[TopologicalSpace X]`: the parameters (implicit)
* `N`, `q`: the data, and a policy for each parameter (implicit)
* `hS`, `hc`: the data are sound, and the policy is continuous in the parameter
* `V`, `h1`, `hV`: numbers of goals, which are at least 1 and continuous in the parameter (the first
  implicit)
* `s`: the situation

The result is a proposition. -/
theorem lowGiven_continuous [Fintype H] (hS : N.Sound) (hc : ∀ s a, Continuous fun x => q x s a)
    {V : X → H → Sit ι St → ℝ} (h1 : ∀ x h s, 1 ≤ V x h s)
    (hV : ∀ h s, Continuous fun x => V x h s) (s : Sit ι St) :
    Continuous fun x => N.lowGiven (q x) (V x) s := by
  unfold lowGiven
  cases N.base.hand s with
  | some μ => exact continuous_const
  | none =>
    by_cases he : N.base.atEdge s = true
    · simp only [he, ite_true]
      exact continuous_const
    · simp only [he, Bool.false_eq_true, ite_false]
      refine continuous_finsetSum _ fun a _ => (hc s a).mul ?_
      match s with
      | [] => exact continuous_const
      | ix :: up =>
        exact expect_continuous fun m _ => Continuous.mul (Continuous.rpow continuous_const
          (continuous_const.mul (powerOf_continuous hS (fun x h => h1 x h _) fun h => hV h _)).neg
          fun _ => Or.inl two_ne_zero) continuous_const

/-- **Each cut of the numbers of goals depends continuously on the policy**: it reads the policy in
finitely many situations.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `X`, `[TopologicalSpace X]`: the parameters (implicit)
* `N`, `q`: the data, and a policy for each parameter (implicit)
* `hS`, `hc`: the data are sound, and the policy is continuous in the parameter
* `h`: the human
* `n`, `s`: the number of steps and the situation

The result is a proposition. -/
theorem countWithin_continuous (hS : N.Sound) (hc : ∀ s a, Continuous fun x => q x s a) (h : H) :
    ∀ n s, Continuous fun x => N.countWithin (q x) h n s
  | 0, _ => continuous_const
  | n + 1, s => continuous_const.add
      (countPart_continuous hS hc h (countWithin_continuous hS hc h n) s)

/-- Each cut of `V_L` depends continuously on the policy.

* `[Fintype H]`: there are finitely many players
* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `X`, `[TopologicalSpace X]`: the parameters (implicit)
* `N`, `q`: the data, and a policy for each parameter (implicit)
* `hS`, `hc`: the data are sound, and the policy is continuous in the parameter
* `V`, `h1`, `hV`: numbers of goals, which are at least 1 and continuous in the parameter (the first
  implicit)
* `n`, `s`: the number of steps and the situation

The result is a proposition. -/
theorem lowWithin_continuous [Fintype H] (hS : N.Sound) (hc : ∀ s a, Continuous fun x => q x s a)
    {V : X → H → Sit ι St → ℝ} (h1 : ∀ x h s, 1 ≤ V x h s)
    (hV : ∀ h s, Continuous fun x => V x h s) :
    ∀ n s, Continuous fun x => N.lowWithin (q x) (V x) n s
  | 0, _ => continuous_const
  | n + 1, s => (lowGiven_continuous hS hc h1 hV s).add
      (lowPart_continuous hc (lowWithin_continuous hS hc h1 hV n) s)

end Continuity

/-! ### The size of the cuts -/

/-- **Every cut counts at least the goal to be where one is.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `hS`: the data, which are sound (the first implicit)
* `p`, `hp`: a policy (the first implicit)
* `h`: the human
* `n`, `s`: the number of steps and the situation

The result is an inequality. -/
theorem one_le_countWithin (hS : N.Sound) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) (h : H) :
    ∀ n s, 1 ≤ N.countWithin p h n s
  | 0, _ => le_rfl
  | n + 1, s => by
    show 1 ≤ N.countGiven h s + N.countPart p h (N.countWithin p h n) s
    have ih := one_le_countWithin hS hp h n
    unfold countGiven countPart
    cases hμ : N.base.hand s with
    | some μ =>
      show 1 ≤ 0 + Meas.expect μ (N.countWithin p h n)
      have h1 := Meas.expect_mono (hS.handed s μ hμ).1 (f := fun _ => (1 : ℝ)) fun s' _ => ih s'
      rw [SafeAgents.expect_const, (hS.handed s μ hμ).2, one_mul] at h1
      rwa [zero_add]
    | none =>
      by_cases he : N.base.atEdge s = true
      · simp only [he, ite_true, add_zero]
        exact hS.one_le_edge h s
      · simp only [he, Bool.false_eq_true, ite_false]
        match s, hμ, he with
        | [], _, _ => simp
        | ix :: up, hμ, he =>
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun y _ => mul_nonneg
            (wayTerm_nonneg hS h y fun a _ => (hp _ ⟨hμ, by simpa using he⟩).1 a)
            (zero_le_one.trans (ih _)))

/-- The cuts of `V_L` are not negative.

* `[Fintype H]`: there are finitely many players
* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `hS`: the data, which are sound (the first implicit)
* `p`, `hp`: a policy (the first implicit)
* `V`: the weighted numbers of goals
* `n`, `s`: the number of steps and the situation

The result is an inequality. -/
theorem lowWithin_nonneg [Fintype H] (hS : N.Sound) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p)
    (V : H → Sit ι St → ℝ) : ∀ n s, 0 ≤ N.lowWithin p V n s
  | 0, _ => le_rfl
  | n + 1, s => by
    show 0 ≤ N.lowGiven p V s + N.lowPart p (N.lowWithin p V n) s
    have ih := lowWithin_nonneg hS hp V n
    unfold lowGiven lowPart
    cases hμ : N.base.hand s with
    | some μ =>
      show 0 ≤ 0 + Meas.expect μ (N.lowWithin p V n)
      rw [zero_add]
      exact Finset.sum_nonneg fun s' _ => mul_nonneg ((hS.handed s μ hμ).1 s') (ih s')
    | none =>
      by_cases he : N.base.atEdge s = true
      · simp only [he, ite_true, add_zero]
        exact (hS.edge_pos s).le
      · simp only [he, Bool.false_eq_true, ite_false]
        match s, hμ, he with
        | [], _, _ => simp [OpenHier.mean]
        | ix :: up, hμ, he =>
          have hm : N.Moves (ix :: up) := ⟨hμ, by simpa using he⟩
          refine add_nonneg (Finset.sum_nonneg fun a ha => mul_nonneg ((hp _ hm).1 a) ?_)
            (Finset.sum_nonneg fun a ha => mul_nonneg ((hp _ hm).1 a) ?_)
          · exact Finset.sum_nonneg fun m hm' => mul_nonneg ((hS.move _ _ hm.2 a ha).1 m)
              (mul_nonneg (Real.rpow_nonneg zero_le_two _)
                (stay_nonneg hS.rate (hS.dur _ _ hm.2 a ha m hm')).1)
          · exact Finset.sum_nonneg fun m _ => mul_nonneg ((hS.move _ _ hm.2 a ha).1 m)
              (mul_nonneg (Real.exp_pos _).le (ih _))

end OpenHier

end SafeAgents
