import Trial.Rules.RefAxiomsVerdicts

/-!
# Trial: References for two separate choices made at once: which ones add up

A further axiom on references, beside those of `Trial/Rules/RefAxioms.lean`. The robot makes two
choices at the same time that have nothing to do with each other: every pair of an action of the
first menu and one of the second is available, and levels, assistance values, the present function
and the level that was set earlier add up.

* (R26) `RefSeparate`: the references of the two choices add up to a reference of the pair.
* **`separate_shift`**: it says more than (R3), if a single action with one sure level gives this
  level: a sure number is a choice between nothing.
* **`separate_yes`**: the soft maximum, the soft mean, power only and the level that was set earlier
  meet it, for all numbers of the rule.
* **`not_true_separate`**: no true reference, (R19), meets it; so the own versions do not
  (**`separate_no`**).

**Status**: proved with the standard axioms only; no `sorry`. New definitions, for review:
`RefSeparate`, `firstLaw`, `secondLaw`.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-! ### Pairs of actions -/

open Classical in
/-- The law of the first choice, given a law on pairs.

* `A`: the actions
* `l`, `m`: the two menus
* `j`: the action that stands for a pair
* `p`: the law on pairs

The result is the probability of each action of the first menu, and 0 for others. -/
noncomputable def firstLaw (l m : List A) (j : A → A → A) (p : A → ℝ) : A → ℝ := fun a =>
  if a ∈ l then (m.map fun b => p (j a b)).sum else 0

open Classical in
/-- The law of the second choice, given a law on pairs.

* `A`, `l`, `m`, `j`, `p`: as in `firstLaw`

The result is the probability of each action of the second menu, and 0 for others. -/
noncomputable def secondLaw (l m : List A) (j : A → A → A) (p : A → ℝ) : A → ℝ := fun b =>
  if b ∈ m then (l.map fun a => p (j a b)).sum else 0

/-- **(R26) Separate choices add up**: if the robot makes two separate choices at once, so that
every pair of actions is available and levels, assistance values, `Λ` and the level that was set
earlier add up, then the sum of two references of the single choices is a reference of the pair.

* `A`: the actions
* `R`: the reference

The result is that proposition. -/
def RefSeparate (R : Ref A) : Prop :=
  ∀ (c c₁ c₂ : ChoicePoint A) (j : A → A → A), c.Ok → c₁.Ok → c₂.Ok →
    c.menu = (c₁.menu.flatMap fun a => c₂.menu.map (j a)) →
    (∀ a ∈ c₁.menu, ∀ b ∈ c₂.menu, c.after (j a b) = c₁.after a + c₂.after b ∧
      c.assist (j a b) = c₁.assist a + c₂.assist b) →
    (∀ p ∈ lawsOn c.menu, c.present p = c₁.present (firstLaw c₁.menu c₂.menu j p) +
      c₂.present (secondLaw c₁.menu c₂.menu j p)) →
    c.level = c₁.level + c₂.level → ∀ r₁ r₂, R c₁ r₁ → R c₂ r₂ → R c (r₁ + r₂)

/-- A sum over all pairs is a sum of sums.

* `A`: the actions
* `l`, `m`, `j`: as in `firstLaw`
* `f`: the number of each pair

The result is the equation. -/
theorem sum_pairs (l m : List A) (j : A → A → A) (f : A → ℝ) :
    ((l.flatMap fun a => m.map (j a)).map f).sum =
      (l.map fun a => (m.map fun b => f (j a b)).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_map, List.map_cons,
      List.sum_cons]
    rfl

/-- The sum of the exponentials over all pairs is the product of the two sums.

* `A`: the actions
* `l`, `m`, `j`: as in `firstLaw` (implicit)
* `x`, `y`, `z`: the levels of the pairs, of the first and of the second actions (implicit)
* `h`: they add up
* `β`: the sharpness

The result is the equation. -/
theorem sum_exp_pairs {l m : List A} {j : A → A → A} {x y z : A → ℝ}
    (h : ∀ a ∈ l, ∀ b ∈ m, x (j a b) = y a + z b) (β : ℝ) :
    ((l.flatMap fun a => m.map (j a)).map fun u => Real.exp (β * x u)).sum =
      (l.map fun a => Real.exp (β * y a)).sum * (m.map fun b => Real.exp (β * z b)).sum := by
  rw [sum_pairs, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun b hb => ?_)
  rw [h a ha b hb, mul_add, Real.exp_add]

/-! ### (R26) and the common shift -/

/-- **(R26) gives (R3)** for references that give a sure level at a single action: a common shift is
a second choice with one action.

* `A`: the actions
* `R`: the reference (implicit)
* `h1`: some number is allowed at every choice point
* `hs`: where one action is available, and its level, `Λ` and the level that was set earlier are the
  number `y`, only `y` is allowed
* `h`: (R26)

The result is (R3). -/
theorem separate_shift {R : Ref A} (h1 : ∀ c : ChoicePoint A, c.Ok → ∃ r, R c r)
    (hs : ∀ (a : A) (y r : ℝ), R ⟨[a], fun _ => y, fun _ => 0, fun _ => y, y⟩ r → r = y)
    (h : RefSeparate R) : RefShift R := by
  intro c hc δ r hr
  obtain ⟨b, -⟩ := List.exists_mem_of_ne_nil _ hc.ne_nil
  have hc₂ : (⟨[b], fun _ => δ, fun _ => 0, fun _ => δ, δ⟩ : ChoicePoint A).Ok :=
    ⟨List.cons_ne_nil _ _, List.nodup_singleton _, continuousOn_const⟩
  obtain ⟨r₂, hr₂⟩ := h1 _ hc₂
  obtain rfl := hs b δ r₂ hr₂
  refine h (c.shift r₂) c _ (fun a _ => a) (hc.shift r₂) hc hc₂ ?_ (fun a _ b' _ => ⟨rfl, ?_⟩)
    (fun p hp => ?_) rfl r r₂ hr hr₂
  · show c.menu = c.menu.flatMap fun a => [a]
    simp
  · show c.assist a = c.assist a + 0
    rw [add_zero]
  · have e : firstLaw c.menu [b] (fun a _ => a) p = p := by
      funext a
      rw [firstLaw]
      split_ifs with ha
      · show p a + 0 = p a
        rw [add_zero]
      · exact (hp.2.1 a ha).symm
    show c.present p + r₂ = c.present (firstLaw c.menu [b] (fun a _ => a) p) + r₂
    rw [e]

/-- **No true reference meets (R26)**, for two different actions.

* `A`: the actions
* `a`, `b`: two actions (implicit)
* `hab`: they differ
* `P`: the numbers of the rule (implicit)
* `hP`: their signs
* `R`: the reference (implicit)
* `h1`: some number is allowed at every choice point
* `h19`: (R19)

The result is that (R26) fails. -/
theorem not_true_separate {a b : A} (hab : a ≠ b) {P : Par} (hP : P.Ok) {R : Ref A}
    (h1 : ∀ c : ChoicePoint A, c.Ok → ∃ r, R c r) (h19 : RefTrue P R) : ¬ RefSeparate R := fun h =>
  not_true_shift hab hP h1 h19 (separate_shift h1 (fun u _ r hr => (h19 _ ⟨List.cons_ne_nil _ _,
    List.nodup_singleton u, continuousOn_const⟩ r hr).symm) h)

/-! ### The versions that meet it -/

/-- `powerAt β` meets (R26): the soft choice between pairs is the pair of the soft choices.

* `A`: the actions
* `β`: the sharpness

The result is (R26). -/
theorem powerAt_separate (β : ℝ) : RefSeparate (powerAt (A := A) β) := by
  intro c c₁ c₂ j hc hc₁ hc₂ hm hd hΛ _ r₁ r₂ hr₁ hr₂
  have e₁ : r₁ = c₁.present (boltz c₁.menu fun b => β * c₁.after b).toFinsupp := hr₁
  have e₂ : r₂ = c₂.present (boltz c₂.menu fun b => β * c₂.after b).toFinsupp := hr₂
  have hS := sum_exp_pairs (β := β) (x := c.after) fun a ha b hb => (hd a ha b hb).1
  have h₁ := sum_exp_pos hc₁.ne_nil fun b => β * c₁.after b
  have h₂ := sum_exp_pos hc₂.ne_nil fun b => β * c₂.after b
  have hpair : ∀ a ∈ c₁.menu, ∀ b ∈ c₂.menu,
      (boltz c.menu fun u => β * c.after u).toFinsupp (j a b) =
        (Real.exp (β * c₁.after a) / (c₁.menu.map fun u => Real.exp (β * c₁.after u)).sum) *
          (Real.exp (β * c₂.after b) / (c₂.menu.map fun u => Real.exp (β * c₂.after u)).sum) := by
    intro a ha b hb
    have hj : j a b ∈ c.menu := by
      rw [hm]
      exact List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨b, hb, rfl⟩⟩
    rw [boltz_apply hc.nodup _ hj, hm, hS, (hd a ha b hb).1, mul_add, Real.exp_add,
      div_mul_div_comm]
  have hp : (fun a => (boltz c.menu fun u => β * c.after u).toFinsupp a) ∈ lawsOn c.menu := by
    have hs := sum_exp_pos hc.ne_nil fun b => β * c.after b
    refine ⟨fun a => ?_, fun a ha => boltz_apply_out _ ha, ?_⟩
    · by_cases ha : a ∈ c.menu
      · show 0 ≤ (boltz c.menu fun u => β * c.after u).toFinsupp a
        rw [boltz_apply hc.nodup _ ha]
        exact (div_pos (Real.exp_pos _) hs).le
      · exact (boltz_apply_out _ ha).ge
    · rw [List.map_congr_left fun a ha => boltz_apply hc.nodup _ ha]
      simp only [div_eq_mul_inv]
      rw [List.sum_map_mul_right, mul_inv_cancel₀ hs.ne']
  have f₁ : firstLaw c₁.menu c₂.menu j (boltz c.menu fun u => β * c.after u).toFinsupp =
      (boltz c₁.menu fun b => β * c₁.after b).toFinsupp := by
    funext a
    rw [firstLaw]
    split_ifs with ha
    · rw [List.map_congr_left fun b hb => hpair a ha b hb, List.sum_map_mul_left,
        boltz_apply hc₁.nodup _ ha]
      simp only [div_eq_mul_inv]
      rw [List.sum_map_mul_right, mul_inv_cancel₀ h₂.ne', mul_one]
    · exact (boltz_apply_out _ ha).symm
  have f₂ : secondLaw c₁.menu c₂.menu j (boltz c.menu fun u => β * c.after u).toFinsupp =
      (boltz c₂.menu fun b => β * c₂.after b).toFinsupp := by
    funext b
    rw [secondLaw]
    split_ifs with hb
    · rw [List.map_congr_left fun a ha => hpair a ha b hb, List.sum_map_mul_right,
        boltz_apply hc₂.nodup _ hb]
      simp only [div_eq_mul_inv]
      rw [List.sum_map_mul_right, mul_inv_cancel₀ h₁.ne', one_mul]
    · exact (boltz_apply_out _ hb).symm
  show r₁ + r₂ = c.present (boltz c.menu fun u => β * c.after u).toFinsupp
  rw [hΛ _ hp, e₁, e₂]
  exact (congrArg₂ (fun u v => c₁.present u + c₂.present v) f₁ f₂).symm

/-- The soft maximum over pairs is the sum of the two soft maxima.

* `A`: the actions
* `β`: the sharpness
* `l`, `m`: the two menus (implicit)
* `hl`, `hm`: they are not empty
* `j`: the action that stands for a pair (implicit)
* `x`, `y`, `z`: the levels of the pairs, of the first and of the second actions (implicit)
* `h`: they add up

The result is the equation. -/
theorem softMax_pairs (β : ℝ) {l m : List A} (hl : l ≠ []) (hm : m ≠ []) {j : A → A → A}
    {x y z : A → ℝ} (h : ∀ a ∈ l, ∀ b ∈ m, x (j a b) = y a + z b) :
    softMax β (l.flatMap fun a => m.map (j a)) x = softMax β l y + softMax β m z := by
  rw [softMax, softMax, softMax, sum_exp_pairs h β,
    Real.log_mul (sum_exp_pos hl _).ne' (sum_exp_pos hm _).ne', mul_add]

/-- The number of pairs is the product of the two numbers of actions.

* `A`: the actions
* `l`, `m`, `j`: as in `firstLaw`

The result is the equation, for real numbers. -/
theorem length_pairs (l m : List A) (j : A → A → A) :
    ((l.flatMap fun a => m.map (j a)).length : ℝ) = l.length * m.length := by
  simp

/-- **The soft mean meets (R26)** with every real number `β`, the plain mean (`β = 0`) too.

* `A`: the actions
* `β`: the sharpness

The result is (R26). -/
theorem expMeanAt_separate (β : ℝ) : RefSeparate (expMeanAt (A := A) β) := by
  intro c c₁ c₂ j hc hc₁ hc₂ hm hd _ _ r₁ r₂ hr₁ hr₂
  have e₁ : r₁ = expMean β c₁.menu c₁.after := hr₁
  have e₂ : r₂ = expMean β c₂.menu c₂.after := hr₂
  have hn₁ := length_pos_real hc₁.ne_nil
  have hn₂ := length_pos_real hc₂.ne_nil
  have hd' : ∀ a ∈ c₁.menu, ∀ b ∈ c₂.menu, c.after (j a b) = c₁.after a + c₂.after b :=
    fun a ha b hb => (hd a ha b hb).1
  show r₁ + r₂ = expMean β c.menu c.after
  rw [e₁, e₂]
  by_cases hβ : β = 0
  · have hs : (c.menu.map c.after).sum =
        c₂.menu.length * (c₁.menu.map c₁.after).sum +
          c₁.menu.length * (c₂.menu.map c₂.after).sum := by
      rw [hm, sum_pairs, List.map_congr_left fun a ha => congrArg List.sum
        (List.map_congr_left fun b hb => hd' a ha b hb)]
      simp only [List.sum_map_add, List.map_const', List.sum_replicate, nsmul_eq_mul,
        List.sum_map_mul_left]
    simp only [expMean, ite_eq_left hβ]
    rw [hs, hm, length_pairs]
    field_simp
  · simp only [expMean, ite_eq_right hβ]
    rw [softMean_eq _ hc.ne_nil, softMean_eq _ hc₁.ne_nil, softMean_eq _ hc₂.ne_nil, hm,
      softMax_pairs β hc₁.ne_nil hc₂.ne_nil hd', length_pairs, Real.log_mul hn₁.ne' hn₂.ne']
    ring

/-- **The versions that meet (R26)**, for all numbers of the rule: the soft maximum, the soft mean,
power only and the level that was set earlier.

* `A`: the actions
* `P`: the numbers of the rule (implicit)
* `hP`: their signs

The result is the conjunction. -/
theorem separate_yes {P : Par} (hP : P.Ok) :
    RefSeparate (softMaxRef (A := A) P) ∧ RefSeparate (softMeanRef (A := A) P) ∧
      RefSeparate (powerOnly (A := A) P) ∧ RefSeparate (stateLevel (A := A) P) := by
  refine ⟨?_, ?_, powerAt_separate P.betaP, ?_⟩
  · intro c c₁ c₂ j _ hc₁ hc₂ hm hd _ _ r₁ r₂ hr₁ hr₂
    have e₁ : r₁ = softMax P.beta c₁.menu c₁.after := hr₁
    have e₂ : r₂ = softMax P.beta c₂.menu c₂.after := hr₂
    show r₁ + r₂ = softMax P.beta c.menu c.after
    rw [e₁, e₂, hm, softMax_pairs _ hc₁.ne_nil hc₂.ne_nil fun a ha b hb => (hd a ha b hb).1]
  · rw [← expMeanAt_eq hP.beta_pos.ne']
    exact expMeanAt_separate _
  · intro c c₁ c₂ j _ _ _ _ _ _ hv r₁ r₂ hr₁ hr₂
    have e₁ : r₁ = c₁.level := hr₁
    have e₂ : r₂ = c₂.level := hr₂
    show r₁ + r₂ = c.level
    rw [e₁, e₂, hv]

/-- **The own versions do not meet (R26)**, for all numbers of the rule and two different actions.

* `A`: the actions
* `a`, `b`: two actions (implicit)
* `hab`: they differ
* `P`: the numbers of the rule (implicit)
* `hP`: their signs

The result is the conjunction. -/
theorem separate_no {a b : A} (hab : a ≠ b) {P : Par} (hP : P.Ok) :
    ¬ RefSeparate (own (A := A) P) ∧ ¬ RefSeparate (ownGreatest (A := A) P) ∧
      ¬ RefSeparate (ownLeast (A := A) P) :=
  ⟨not_true_separate hab hP (fun _ hc => own_exists hP hc) fun _ _ _ h => h,
    not_true_separate hab hP (fun _ hc => ownGreatest_exists hP hc) fun _ _ _ h => h.1,
    not_true_separate hab hP (fun _ hc => ownLeast_exists hP hc) fun _ _ _ h => h.1⟩

end SafeAgents.Constrained
