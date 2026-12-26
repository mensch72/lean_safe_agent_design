import Trial.Rules.RefAxiomsSeparate

/-!
# More references for which separate choices add up (trial)

(R26) of `Trial/Rules/RefAxiomsSeparate.lean`: for two separate choices made at once, whose data add
up, the references add up. The soft means and the soft maxima meet it. This file shows that it does
not single them out:

* `average_separate`: with two maps that meet (R26) every sum of multiples of them meets it;
  `count_separate`: the logarithm of the number of actions meets it;
* **`separate_not_enough`**: the average of the plain mean and the soft mean with `β = 1` meets
  (R1) to (R4), (R5′) and (R26), and it is not a soft mean with any number `β`, nor one plus a
  multiple of the logarithm of the number of actions (which the soft maxima are). So with three
  different actions it fails (R7), by `refGroups_iff`.

**Status**: proved with the standard axioms only; no `sorry`. New definition, an example:
`twoMeans`.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-- **Sums of multiples keep (R26).**

* `A`: the actions
* `f`, `g`: two maps that give a number at each choice point (implicit)
* `hf`, `hg`: as references they meet (R26)
* `u`, `v`: the two factors

The result is (R26) for `u f + v g`. -/
theorem average_separate {f g : ChoicePoint A → ℝ} (hf : RefSeparate fun c r => r = f c)
    (hg : RefSeparate fun c r => r = g c) (u v : ℝ) :
    RefSeparate fun c r => r = u * f c + v * g c := by
  intro c c₁ c₂ j hc hc₁ hc₂ hm hd hp hl r₁ r₂ hr₁ hr₂
  have e₁ : r₁ = u * f c₁ + v * g c₁ := hr₁
  have e₂ : r₂ = u * f c₂ + v * g c₂ := hr₂
  have ef : f c₁ + f c₂ = f c := hf c c₁ c₂ j hc hc₁ hc₂ hm hd hp hl _ _ rfl rfl
  have eg : g c₁ + g c₂ = g c := hg c c₁ c₂ j hc hc₁ hc₂ hm hd hp hl _ _ rfl rfl
  show r₁ + r₂ = u * f c + v * g c
  rw [e₁, e₂, ← ef, ← eg]
  ring

/-- The logarithm of the number of actions, as a reference, meets (R26).

* `A`: the actions

The result is (R26). -/
theorem count_separate : RefSeparate fun (c : ChoicePoint A) r => r = Real.log c.menu.length := by
  intro c c₁ c₂ j _ hc₁ hc₂ hm _ _ _ r₁ r₂ hr₁ hr₂
  have e₁ : r₁ = Real.log c₁.menu.length := hr₁
  have e₂ : r₂ = Real.log c₂.menu.length := hr₂
  show r₁ + r₂ = Real.log c.menu.length
  rw [e₁, e₂, hm, length_pairs, Real.log_mul (length_pos_real hc₁.ne_nil).ne'
    (length_pos_real hc₂.ne_nil).ne']

/-- **The average of the plain mean and the soft mean with `β = 1`**, an example.

* `A`: the actions

The result is the reference. -/
def twoMeans : Ref A := fun c r =>
  r = 1 / 2 * expMean 0 c.menu c.after + 1 / 2 * expMean 1 c.menu c.after

/-- `twoMeans` meets the axioms of `refGroups_iff` other than (R7), and (R26).

* `A`: the actions

The result is the conjunction. -/
theorem twoMeans_axioms :
    RefOne (twoMeans (A := A)) ∧ RefLevels (twoMeans (A := A)) ∧ RefNames (twoMeans (A := A)) ∧
      RefShift (twoMeans (A := A)) ∧ RefStrict (twoMeans (A := A)) ∧
      RefSeparate (twoMeans (A := A)) := by
  obtain ⟨-, a4, a2, a3, a5, -⟩ := expMeanAt_axioms (A := A) 0
  obtain ⟨-, b4, b2, b3, b5, -⟩ := expMeanAt_axioms (A := A) 1
  refine ⟨fun c _ => ⟨_, rfl, fun _ h => h⟩, fun c c' hc hc' hm ha r hr => ?_,
    fun c hc σ l hl r hr => ?_, fun c hc δ r hr => ?_, fun c hc ℓ hle hlt r r' hr hr' => ?_,
    average_separate (expMeanAt_separate 0) (expMeanAt_separate 1) _ _⟩
  · have e0 : expMean 0 c.menu c.after = expMean 0 c'.menu c'.after :=
      a4 c c' hc hc' hm ha _ rfl
    have e1 : expMean 1 c.menu c.after = expMean 1 c'.menu c'.after :=
      b4 c c' hc hc' hm ha _ rfl
    have e : r = 1 / 2 * expMean 0 c.menu c.after + 1 / 2 * expMean 1 c.menu c.after := hr
    show r = 1 / 2 * expMean 0 c'.menu c'.after + 1 / 2 * expMean 1 c'.menu c'.after
    rw [e, e0, e1]
  · have e0 : expMean 0 c.menu c.after = expMean 0 (c.rename σ l).menu (c.rename σ l).after :=
      a2 c hc σ l hl _ rfl
    have e1 : expMean 1 c.menu c.after = expMean 1 (c.rename σ l).menu (c.rename σ l).after :=
      b2 c hc σ l hl _ rfl
    have e : r = 1 / 2 * expMean 0 c.menu c.after + 1 / 2 * expMean 1 c.menu c.after := hr
    show r = 1 / 2 * expMean 0 (c.rename σ l).menu (c.rename σ l).after +
      1 / 2 * expMean 1 (c.rename σ l).menu (c.rename σ l).after
    rw [e, e0, e1]
  · have e0 : expMean 0 c.menu c.after + δ = expMean 0 (c.shift δ).menu (c.shift δ).after :=
      a3 c hc δ _ rfl
    have e1 : expMean 1 c.menu c.after + δ = expMean 1 (c.shift δ).menu (c.shift δ).after :=
      b3 c hc δ _ rfl
    have e : r = 1 / 2 * expMean 0 c.menu c.after + 1 / 2 * expMean 1 c.menu c.after := hr
    show r + δ = 1 / 2 * expMean 0 (c.shift δ).menu (c.shift δ).after +
      1 / 2 * expMean 1 (c.shift δ).menu (c.shift δ).after
    rw [e, ← e0, ← e1]
    ring
  · have e0 : expMean 0 c.menu c.after < expMean 0 c.menu ℓ := a5 c hc ℓ hle hlt _ _ rfl rfl
    have e1 : expMean 1 c.menu c.after < expMean 1 c.menu ℓ := b5 c hc ℓ hle hlt _ _ rfl rfl
    have e : r = 1 / 2 * expMean 0 c.menu c.after + 1 / 2 * expMean 1 c.menu c.after := hr
    have e' : r' = 1 / 2 * expMean 0 c.menu ℓ + 1 / 2 * expMean 1 c.menu ℓ := hr'
    rw [e, e']
    linarith

/-- **(R1) to (R4), (R5′) and (R26) do not give a soft mean**, not even up to a multiple of the
logarithm of the number of actions; for two different actions.

* `A`: the actions
* `a`, `b`: two actions (implicit)
* `hab`: they differ

The result: `twoMeans` meets these axioms and differs from all these references. -/
theorem separate_not_enough {a b : A} (hab : a ≠ b) :
    (RefOne (twoMeans (A := A)) ∧ RefLevels (twoMeans (A := A)) ∧ RefNames (twoMeans (A := A)) ∧
      RefShift (twoMeans (A := A)) ∧ RefStrict (twoMeans (A := A)) ∧
      RefSeparate (twoMeans (A := A))) ∧
    ∀ β k : ℝ, ¬ SameRef (twoMeans (A := A)) fun c r =>
      r = expMean β c.menu c.after + k * Real.log c.menu.length := by
  classical
  refine ⟨twoMeans_axioms, fun β k h => ?_⟩
  have hl : [a, b] ≠ [] := List.cons_ne_nil _ _
  have hn : [a, b].Nodup := by simp [hab]
  -- the levels 0 after `a` and `x` after `b`
  let L : ℝ → A → ℝ := fun x u => if u = b then x else 0
  have hLa : ∀ x, L x a = 0 := fun x => ite_eq_right hab
  have hLb : ∀ x, L x b = x := fun x => ite_eq_left rfl
  have key : ∀ γ x, expGen γ x = 2 * expGen γ (expMean γ [a, b] (L x)) := fun γ x => by
    have e := (expMean_iff γ hl (L x) _).1 rfl
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hLa, hLb,
      expGen_at_zero, List.length_cons, List.length_nil] at e
    norm_num at e
    exact e
  have same : ∀ x, 1 / 2 * expMean 0 [a, b] (L x) + 1 / 2 * expMean 1 [a, b] (L x) =
      expMean β [a, b] (L x) + k * Real.log 2 := fun x => by
    have e := (h _ (plainPoint_ok hl hn (L x)) _).1 rfl
    simpa [plainPoint] using e
  have h0 : ∀ γ, expMean γ [a, b] (L 0) = 0 := fun γ => by
    have e := key γ 0
    rw [expGen_at_zero] at e
    refine (expGen_strictMono γ).injective ?_
    rw [expGen_at_zero]
    linarith
  have hk : k * Real.log 2 = 0 := by
    have e := same 0
    rw [h0, h0, h0] at e
    linarith
  have hhalf : ∀ x, expMean 0 [a, b] (L x) = x / 2 := fun x => by
    have e := key 0 x
    rw [expGen_zero, expGen_zero] at e
    linarith
  -- the soft mean and the plain mean at the level 1
  have hmean : ([a, b].map (L 1)).sum / (([a, b] : List A).length : ℝ) = 1 / 2 := by
    simp [hLa, hLb]
  have hlt : ∀ γ : ℝ, γ ≠ 0 → γ * (1 / 2) < γ * expMean γ [a, b] (L 1) := fun γ hγ => by
    have e := mean_lt_expMean hγ (l := [a, b]) (ℓ := L 1) (a := a) (b := b) (by simp) (by simp)
      (by rw [hLa, hLb]; exact zero_ne_one)
    rwa [hmean] at e
  have h1 := hlt 1 one_ne_zero
  have s1 := same 1
  rw [hhalf, hk, add_zero] at s1
  rcases lt_trichotomy β 0 with hβ | hβ | hβ
  · have e := (mul_lt_mul_left_of_neg hβ).1 (hlt β hβ.ne)
    linarith
  · rw [hβ, hhalf] at s1
    linarith
  · -- a level far below 0: the soft mean stays above `-log 2 / β`
    have hx : ∃ x, x < 0 ∧ x / 4 < -(Real.log 2 / β) :=
      ⟨-(4 * (Real.log 2 / β) + 4), by
        have := div_pos (Real.log_pos one_lt_two) hβ
        constructor <;> linarith⟩
    obtain ⟨x, hx0, hx⟩ := hx
    have s := same x
    rw [hhalf, hk, add_zero] at s
    have e1 : expMean 1 [a, b] (L x) < 0 := by
      have e := key 1 x
      have e' := expGen_strictMono 1 hx0
      rw [expGen_at_zero] at e'
      refine (expGen_strictMono 1).lt_iff_lt.1 ?_
      rw [expGen_at_zero]
      linarith
    have e2 : -(Real.log 2 / β) < expMean β [a, b] (L x) := by
      have e := key β x
      rw [expGen_of_ne hβ.ne', expGen_of_ne hβ.ne', ← mul_div_assoc, div_left_inj₀ hβ.ne'] at e
      have e' : Real.exp (-Real.log 2) < Real.exp (β * expMean β [a, b] (L x)) := by
        rw [Real.exp_neg, Real.exp_log two_pos]
        have := Real.exp_pos (β * x)
        linarith
      have e3 := Real.exp_lt_exp.1 e'
      rw [← neg_div, div_lt_iff₀ hβ]
      linarith
    linarith

end SafeAgents.Constrained
