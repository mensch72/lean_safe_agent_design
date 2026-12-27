import Trial.Rules.Wishes

/-!
# The mean over the belief, and a drawn type: both by axioms

`Wishes.lean` defines the two rules and the axioms on sure types and on types that find the same.
Here each rule is singled out by these two axioms together with axioms for the rule at each fixed
belief. There have to be at least three actions and at least three types.

* **`Wishes.mean_iff`**: the *mean* is the only rule with the following four properties for each
  belief. No action at hand has the probability 0 (D3). The ratio of the probabilities of two
  actions does not depend on what else is at hand (D4). An action has at least the probability of
  another one if no type finds it worse. And nothing changes if one type adds the same number to all
  its values. So the mean of the utilities over the belief is a result here, not an assumption.
* **`Wishes.draw_iff`**: the *drawn type* is the only rule for which, for each belief, the
  probability of an action reads only the probabilities that it would have for each type alone
  (`ReadsOwn`).

The weights in both cases are the probabilities of the belief because types that find the same may
be joined (`Wishes.weights_of_joins`).
-/

namespace SafeAgents.Constrained.Wishes

open Finset

variable {Θ A : Type}

/-- two different actions are a choice, whatever is known about them.

* `h`: `a ≠ a'`
* `A`: the actions (implicit)
* `V`: the data (implicit)
* `a`: an action (implicit)
* `a'`: another action (implicit), with `h`: not `a`
* `x`: the datum of each action

The result is that the two are a menu. -/
theorem pair_menu {V : Type} {a a' : A} (h : a ≠ a') (x : A → V) :
    IsMenu Set.univ [a, a'] x :=
  ⟨by simp, by simp [h], fun _ _ => Set.mem_univ _⟩

/-- the share `exp p / (exp p + 1)` tells the number `p`.

* `h`: `Real.exp p / (Real.exp p + 1) = Real.exp q / (Real.exp q + 1)`
* `p`: a number (implicit)
* `q`: another number (implicit), with `h`: it gives the same share

The result is that the two numbers are equal. -/
theorem half_inj {p q : ℝ}
    (h : Real.exp p / (Real.exp p + 1) = Real.exp q / (Real.exp q + 1)) : p = q := by
  have hp := Real.exp_pos p
  have hq := Real.exp_pos q
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  exact Real.exp_injective (by linarith)

/-- if a type is sure, the mean over the belief helps this type.

* `Θ`: the types of the principal (implicit)
* `A`: the actions (implicit)
* `[Fintype Θ]`: finitely many types
* `[DecidableEq Θ]`: types can be told apart
* `α`: the strength of the help
* `θ`: the type that is sure

The result is the equation of the two rules. -/
theorem meanRule_sure [Fintype Θ] [DecidableEq Θ] (α : ℝ) (θ : Θ) :
    meanRule α (Pi.single θ 1) = (ownRule (fun _ => α) θ : DataRule (Θ → ℝ) A) := by
  have e : (fun y : Θ → ℝ => Real.exp (∑ κ, α * (Pi.single θ 1 : Θ → ℝ) κ * y κ)) =
      fun y => Real.exp (α * y θ) := funext fun y => by
    rw [sum_eq_single θ (fun ν _ h => by rw [Pi.single_eq_of_ne h, mul_zero, zero_mul])
      (fun h => absurd (mem_univ _) h), Pi.single_eq_same, mul_one]
  unfold meanRule sumRule ownRule
  rw [e]

/-- the mean over the belief treats types that find the same as one.

* `Θ`: the types of the principal (implicit)
* `A`: the actions (implicit)
* `[Fintype Θ]`: finitely many types
* `[DecidableEq Θ]`: types can be told apart
* `α`: the strength of the help

The result is the axiom for this rule. -/
theorem meanRule_joins [Fintype Θ] [DecidableEq Θ] (α : ℝ) :
    JoinsAlike (meanRule α : BeliefRule Θ A) := by
  intro b _ θ η hne l y hm hy a ha
  have e : ∀ c ∈ l, ∑ κ, α * join b θ η κ * y c κ = ∑ κ, α * b κ * y c κ := fun c hc => by
    simp only [mul_assoc, ← mul_sum]
    rw [join_sum b (y c) hne (hy c hc)]
  rw [meanRule, meanRule, sumRule, sumRule, actProb_luceRule _ hm.nodup y ha,
    actProb_luceRule _ hm.nodup y ha, e a ha,
    List.map_congr_left fun c hc => by rw [e c hc]]

/-- a drawn type treats types that find the same as one.

* `Θ`: the types of the principal (implicit)
* `A`: the actions (implicit)
* `[Fintype Θ]`: finitely many types
* `[DecidableEq Θ]`: types can be told apart
* `α`: the strength of the help

The result is the axiom for this rule. -/
theorem drawRule_joins [Fintype Θ] [DecidableEq Θ] (α : ℝ) :
    JoinsAlike (drawRule α : BeliefRule Θ A) := by
  intro b _ θ η hne l y hm hy a ha
  rw [drawRule, drawRule, lottery_prob _ _ hm.nodup y ha, lottery_prob _ _ hm.nodup y ha]
  refine join_sum b (fun κ => actProb (ownRule (fun _ => α) κ) l y a) hne ?_
  show actProb (ownRule (fun _ => α) θ) l y a = actProb (ownRule (fun _ => α) η) l y a
  rw [own_prob _ θ hm.nodup y ha, own_prob _ η hm.nodup y ha, hy a ha,
    List.map_congr_left fun c hc => by rw [hy c hc]]

/-- the axiom on types that find the same goes over to a rule with the same probabilities.

* `h`, `h'`: `∀ b, IsLaw b → SameOn Set.univ (R b) (R' b)`; `JoinsAlike R'`
* `Θ`: the types of the principal (implicit)
* `A`: the actions (implicit)
* `[Fintype Θ]`: finitely many types
* `[DecidableEq Θ]`: types can be told apart
* `R`: a rule that reads the belief (implicit), with `h`: it has the same probabilities as `R'`
* `R'`: a rule that reads the belief (implicit), with `h'`: it meets the axiom

The result is the axiom for `R`. -/
theorem JoinsAlike.of_same [Fintype Θ] [DecidableEq Θ] {R R' : BeliefRule Θ A}
    (h : ∀ b, IsLaw b → SameOn Set.univ (R b) (R' b)) (h' : JoinsAlike R') : JoinsAlike R :=
  fun b hb θ η hne l y hm hy a ha =>
    ((h _ (join_law hb hne) l y hm a ha).trans (h' b hb θ η hne l y hm hy a ha)).trans
      (h b hb l y hm a ha).symm

/-- **the mean over the belief, by axioms.**

* `hα`, `hR`: `0 ≤ α`; `∀ b, IsLaw b → (R b).IsRuleOn Set.univ`
* `Θ`: the types of the principal (implicit)
* `A`: the actions (implicit)
* `[Fintype Θ]`: finitely many types
* `[DecidableEq Θ]`: types can be told apart
* `hA`: there are at least three actions, `∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z`
* `h3`: there are at least three types, `∃ i j k : Θ, i ≠ j ∧ i ≠ k ∧ j ≠ k`
* `α`: the strength of the help (implicit), with `hα`: not negative
* `R`: the rule that reads the belief (implicit), with `hR`: for each belief a rule in the sense of
  the library

The result is the equivalence: a sure type is helped softly, types that find the same count as one,
and for each belief the rule meets (D3), (D4), `AllAgree` and `NoZero`, if and only if for each
belief the probabilities are those of the mean. -/
theorem mean_iff [Fintype Θ] [DecidableEq Θ] (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z)
    (h3 : ∃ i j k : Θ, i ≠ j ∧ i ≠ k ∧ j ≠ k) {α : ℝ} (hα : 0 ≤ α) {R : BeliefRule Θ A}
    (hR : ∀ b, IsLaw b → (R b).IsRuleOn Set.univ) :
    (SureWish α R ∧ JoinsAlike R ∧ ∀ b, IsLaw b → AxiomD3 Set.univ (R b) ∧
      AxiomD4 Set.univ (R b) ∧ AllAgree (R b) ∧ NoZero (R b)) ↔
      ∀ b, IsLaw b → SameOn Set.univ (R b) (meanRule α b) := by
  classical
  constructor
  · rintro ⟨h1, h2, h4⟩
    have h : ∀ b, IsLaw b → ∃ β : Θ → ℝ, (∀ i, 0 ≤ β i) ∧ SameOn Set.univ (R b) (sumRule β) :=
      fun b hb => (sum_iff hA (hR b hb)).1 (h4 b hb)
    choose! g hg0 hg using h
    obtain ⟨a, a', -, haa', -, -⟩ := hA
    set x : (Θ → ℝ) → A → Θ → ℝ := fun y c => if c = a then y else 0 with hx
    have xa : ∀ y, x y a = y := fun y => by simp only [hx, ite_true]
    have xa' : ∀ y, x y a' = 0 := fun y => by simp only [hx, haa'.symm, ite_false]
    have pair : ∀ b, IsLaw b → ∀ y, actProb (R b) [a, a'] (x y) a =
        Real.exp (∑ κ, g b κ * y κ) / (Real.exp (∑ κ, g b κ * y κ) + 1) := fun b hb y => by
      rw [hg b hb _ _ (pair_menu haa' _) a (by simp), sumRule,
        (actProb_luceRule_pair _ haa' (x y)).1, xa, xa']
      simp
    have hj : ∀ b, IsLaw b → ∀ θ η, θ ≠ η → ∀ y : Θ → ℝ, y θ = y η →
        ∑ κ, g (join b θ η) κ * y κ = ∑ κ, g b κ * y κ := fun b hb θ η hne y hy => by
      have e := h2 b hb θ η hne [a, a'] (x y) (pair_menu haa' _) (fun c hc => by
        rcases List.mem_pair.1 hc with rfl | rfl
        · rw [xa, hy]
        · rw [xa']
          rfl) a (by simp)
      rw [pair _ (join_law hb hne), pair b hb] at e
      exact half_inj e
    have hw := weights_of_joins h3 (c := α) (g := g) hg0 (fun θ => funext fun κ => by
      have e := h1 θ [a, a'] (x (Pi.single κ 1)) (pair_menu haa' _) a (by simp)
      rw [pair _ (isLaw_single θ), ownRule, (actProb_luceRule_pair _ haa' _).1, xa, xa'] at e
      rw [show Real.exp (α * (0 : Θ → ℝ) θ) = 1 by simp] at e
      have e' := half_inj e
      rw [sum_eq_single κ (fun ν _ h => by rw [Pi.single_eq_of_ne h, mul_zero])
        (fun h => absurd (mem_univ _) h), Pi.single_eq_same, mul_one] at e'
      rw [e']
      by_cases h : κ = θ
      · rw [h, Pi.single_eq_same, Pi.single_eq_same, mul_one]
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Ne.symm h), mul_zero])
      (fun b hb θ η hne κ h1 h2 => by
        have e := hj b hb θ η hne (Pi.single κ 1) (by
          rw [Pi.single_eq_of_ne h1.symm, Pi.single_eq_of_ne h2.symm])
        simpa [Pi.single_apply] using e)
      fun b hb θ η hne => by
        have e := hj b hb θ η hne (Pi.single θ 1 + Pi.single η 1) (by
          simp [hne, hne.symm])
        simpa [Pi.single_apply, mul_add, sum_add_distrib] using e
    intro b hb
    have e : meanRule α b = (sumRule (g b) : DataRule (Θ → ℝ) A) :=
      congrArg sumRule (funext fun θ => (hw b hb θ).symm)
    rw [e]
    exact hg b hb
  · intro h
    exact ⟨fun θ => meanRule_sure (A := A) α θ ▸ h _ (isLaw_single θ),
      JoinsAlike.of_same h (meanRule_joins α), fun b hb =>
        (sum_iff hA (hR b hb)).2 ⟨_, fun i => mul_nonneg hα (hb.1 i), h b hb⟩⟩

/-- **the drawn type, by axioms.**

* `hα`, `hR`: `α ≠ 0`; `∀ b, IsLaw b → (R b).IsRuleOn Set.univ`
* `Θ`: the types of the principal (implicit)
* `A`: the actions (implicit)
* `[Fintype Θ]`: finitely many types
* `[DecidableEq Θ]`: types can be told apart
* `hA`: there are at least three actions, `∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z`
* `h3`: there are at least three types, `∃ i j k : Θ, i ≠ j ∧ i ≠ k ∧ j ≠ k`
* `α`: the strength of the help (implicit), with `hα`: not 0
* `R`: the rule that reads the belief (implicit), with `hR`: for each belief a rule in the sense of
  the library

The result is the equivalence: a sure type is helped softly, types that find the same count as one,
and for each belief the probability of an action reads only its probabilities for each type alone,
if and only if for each belief the probabilities are those of a type that is drawn by the belief. -/
theorem draw_iff [Fintype Θ] [DecidableEq Θ] (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z)
    (h3 : ∃ i j k : Θ, i ≠ j ∧ i ≠ k ∧ j ≠ k) {α : ℝ} (hα : α ≠ 0) {R : BeliefRule Θ A}
    (hR : ∀ b, IsLaw b → (R b).IsRuleOn Set.univ) :
    (SureWish α R ∧ JoinsAlike R ∧ ∀ b, IsLaw b → ReadsOwn (fun _ => α) (R b)) ↔
      ∀ b, IsLaw b → SameOn Set.univ (R b) (drawRule α b) := by
  classical
  constructor
  · rintro ⟨h1, h2, h4⟩
    have h : ∀ b, IsLaw b → ∃ w : Θ → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        SameOn Set.univ (R b) (lotteryRule (fun _ => α) w) :=
      fun b hb => (lottery_iff hA (fun _ => hα) (hR b hb)).1 (h4 b hb)
    choose! g hg0 hg1 hg using h
    obtain ⟨a, a', -, haa', -, -⟩ := hA
    set x : (Θ → ℝ) → A → Θ → ℝ := fun y c => if c = a then y else 0 with hx
    have xa : ∀ y, x y a = y := fun y => by simp only [hx, ite_true]
    have xa' : ∀ y, x y a' = 0 := fun y => by simp only [hx, haa'.symm, ite_false]
    set s : ℝ := Real.exp α / (Real.exp α + 1) - 1 / 2 with hs
    have hs0 : s ≠ 0 := fun h => hα (half_inj (q := 0) (by
      rw [Real.exp_zero]
      linarith))
    have own : ∀ θ (y : Θ → ℝ), (y θ = 0 ∨ y θ = 1) →
        actProb (ownRule (fun _ => α) θ) [a, a'] (x y) a = 1 / 2 + s * y θ := fun θ y hy => by
      rw [ownRule, (actProb_luceRule_pair _ haa' _).1, xa, xa',
        show Real.exp (α * (0 : Θ → ℝ) θ) = 1 by simp]
      rcases hy with h | h <;> rw [h]
      · norm_num
      · rw [mul_one, mul_one, hs]
        ring
    have pair : ∀ b, IsLaw b → ∀ y : Θ → ℝ, (∀ θ, y θ = 0 ∨ y θ = 1) →
        actProb (R b) [a, a'] (x y) a = 1 / 2 + s * ∑ κ, g b κ * y κ := fun b hb y hy => by
      rw [hg b hb _ _ (pair_menu haa' _) a (by simp), lottery_prob _ _ (by simp [haa']) _ (by simp),
        sum_congr rfl fun κ _ => by rw [own κ y (hy κ)]]
      simp only [mul_add, sum_add_distrib, ← sum_mul]
      rw [hg1 b hb, one_mul, mul_sum]
      exact congrArg _ (sum_congr rfl fun κ _ => by ring)
    have hj : ∀ b, IsLaw b → ∀ θ η, θ ≠ η → ∀ y : Θ → ℝ, (∀ θ, y θ = 0 ∨ y θ = 1) → y θ = y η →
        ∑ κ, g (join b θ η) κ * y κ = ∑ κ, g b κ * y κ := fun b hb θ η hne y hy01 hy => by
      have e := h2 b hb θ η hne [a, a'] (x y) (pair_menu haa' _) (fun c hc => by
        rcases List.mem_pair.1 hc with rfl | rfl
        · rw [xa, hy]
        · rw [xa']
          rfl) a (by simp)
      rw [pair _ (join_law hb hne) y hy01, pair b hb y hy01] at e
      exact mul_left_cancel₀ hs0 (add_left_cancel e)
    have single01 : ∀ κ θ : Θ, (Pi.single κ (1 : ℝ) : Θ → ℝ) θ = 0 ∨
        (Pi.single κ (1 : ℝ) : Θ → ℝ) θ = 1 := fun κ θ => by
      by_cases h : θ = κ
      · exact Or.inr (by rw [h, Pi.single_eq_same])
      · exact Or.inl (Pi.single_eq_of_ne h _)
    have hw := weights_of_joins h3 (c := 1) (g := g) hg0 (fun θ => funext fun κ => by
      have e := h1 θ [a, a'] (x (Pi.single κ 1)) (pair_menu haa' _) a (by simp)
      rw [pair _ (isLaw_single θ) _ (single01 κ), own θ _ (single01 κ θ)] at e
      have e' := mul_left_cancel₀ hs0 (add_left_cancel e)
      rw [sum_eq_single κ (fun ν _ h => by rw [Pi.single_eq_of_ne h, mul_zero])
        (fun h => absurd (mem_univ _) h), Pi.single_eq_same, mul_one] at e'
      rw [e']
      by_cases h : κ = θ
      · rw [h]
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Ne.symm h)])
      (fun b hb θ η hne κ h1 h2 => by
        have e := hj b hb θ η hne (Pi.single κ 1) (single01 κ) (by
          rw [Pi.single_eq_of_ne h1.symm, Pi.single_eq_of_ne h2.symm])
        simpa [Pi.single_apply] using e)
      fun b hb θ η hne => by
        have e := hj b hb θ η hne (Pi.single θ 1 + Pi.single η 1) (fun κ => by
          by_cases h : κ = θ
          · exact Or.inr (by simp [h, hne])
          · rcases single01 η κ with h' | h'
            · exact Or.inl (by simp [Pi.single_eq_of_ne h, h'])
            · exact Or.inr (by simp [Pi.single_eq_of_ne h, h'])) (by simp [hne, hne.symm])
        simpa [Pi.single_apply, mul_add, sum_add_distrib] using e
    intro b hb
    have e : drawRule α b = (lotteryRule (fun _ => α) (g b) : DataRule (Θ → ℝ) A) :=
      congrArg (lotteryRule fun _ => α) (funext fun θ => by rw [hw b hb θ, one_mul])
    rw [e]
    exact hg b hb
  · intro h
    exact ⟨((draw_iff_hint α R).2 h).1, JoinsAlike.of_same h (drawRule_joins α), fun b hb =>
      (lottery_iff hA (fun _ => hα) (hR b hb)).2 ⟨b, hb.1, hb.2, h b hb⟩⟩

end SafeAgents.Constrained.Wishes
