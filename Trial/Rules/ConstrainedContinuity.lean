import Trial.Rules.ConstrainedVerdictsNoFun

/-!
# Trial: If the reference is people's true long-term power, the rule cannot be continuous

Statement 3 of the work on constrained rules, the counterpart for (K6): with two actions no version
of the reference meets (K4), "the reference is the long-term power that people have at `s`", and
(K6), "the law depends continuously on `ℓ` and `q`" (`not_K4_K6`). So the rule that uses the
solutions of `Λ(π_r) = r` cannot be made continuous by any choice among the solutions
(`own_not_K6`), neither by the greatest nor by the least one.

**The example.** The level after the action `a` is `x₀ = Par.base P`, the one after `b` is `x₀ + 1`,
and `Λ` falls from `x₀ + 1` to `x₀` while the probability of `a` rises from `y₁` to `y₂`. Let the
assistance value of `a` rise, so that its log-odds are `X − B(r)(r − x₀)`. On the branch of
solutions with the reference `x₀ + 1` the probability reaches `y₁` at `X = 3k/4`, where
`k = B(x₀ + 1)`; on the branch with the reference `x₀` it is `y₂` at `X = k/4` already. So between
`k/4` and `3k/4` the branches overlap, and every choice among the solutions jumps somewhere. In
words: the robot's own likely choice of `a` lowers the level against which the loss under `a`
counts.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open Set

variable {A : Type}

/-- Between `P.base` and `P.base + 1` the penalty for the decline from `r` to `P.base` lies between
0 and its value at `P.base + 1`.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `r`: the reference, between `P.base` and `P.base + 1`
* `h0`: `P.base ≤ r`
* `h1`: `r ≤ P.base + 1`

The result is `0 ≤ B(r) (r − x₀) ≤ B(x₀ + 1)`. -/
theorem penalty_decline {P : Par} (hP : P.Ok) {r : ℝ} (h0 : P.base ≤ r) (h1 : r ≤ P.base + 1) :
    0 ≤ P.penalty r * (r - P.base) ∧ P.penalty r * (r - P.base) ≤ P.penalty (P.base + 1) := by
  have hb := (base_ge hP).2
  have hf := hP.floor_pos
  have hK := mul_pos hP.betaL_pos hP.scale_pos
  refine ⟨mul_nonneg (penalty_pos hP r).le (by linarith), ?_⟩
  rw [penalty_high (by linarith), penalty_high (by linarith), div_mul_eq_mul_div,
    div_le_div_iff₀ (by linarith) (by linarith), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hK.le
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : (0 : ℝ) ≤ P.base - P.crit)]

/-- **A true level excludes continuity**: with two actions no version of the reference meets both
(K4) and (K6).

* `A`: the actions
* `a`, `b`: two different actions
* `hab`: `a ≠ b`
* `V`: the version
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is that the two axioms do not hold together. -/
theorem not_K4_K6 {a b : A} (hab : a ≠ b) (V : Version A) {P : Par} (hP : P.Ok) :
    ¬ (AxiomK4 (familyRule V P) ∧ AxiomK6 (familyRule V P)) := by
  classical
  rintro ⟨h4, h6⟩
  have hb := (base_ge hP).1
  obtain ⟨k, hk⟩ : ∃ k, k = P.penalty (P.base + 1) := ⟨_, rfl⟩
  have hk0 : 0 < k := hk ▸ penalty_pos hP _
  obtain ⟨y₁, hy₁⟩ : ∃ y, y = Real.sigmoid (-(k / 4)) := ⟨_, rfl⟩
  obtain ⟨y₂, hy₂⟩ : ∃ y, y = Real.sigmoid (k / 4) := ⟨_, rfl⟩
  have hy : y₁ < y₂ := by
    rw [hy₁, hy₂]
    exact Real.sigmoid_strictMono (by linarith)
  let c : ChoicePoint A :=
    { menu := [a, b], after := fun x => if x = a then P.base else P.base + 1, assist := fun _ => 0
      present := fun p => P.base + max 0 (min 1 ((y₂ - p a) / (y₂ - y₁))), level := 0 }
  have h1 : Continuous fun p : A → ℝ => (y₂ - p a) / (y₂ - y₁) :=
    (continuous_const.sub (continuous_apply a)).div_const _
  have h2 : Continuous fun p : A → ℝ => min 1 ((y₂ - p a) / (y₂ - y₁)) := continuous_const.min h1
  have h3 : Continuous fun p : A → ℝ => max 0 (min 1 ((y₂ - p a) / (y₂ - y₁))) :=
    continuous_const.max h2
  have hΛ : Continuous fun p : A → ℝ => P.base + max 0 (min 1 ((y₂ - p a) / (y₂ - y₁))) :=
    continuous_const.add h3
  have hc : c.Ok := ⟨List.cons_ne_nil _ _, by simp [c, hab], hΛ.continuousOn⟩
  obtain ⟨F, hF, h⟩ := h6 c hc
  -- let the assistance value of `a` rise
  let q : ℝ → A → ℝ := fun X x => if x = a then X / P.betaA else 0
  have hq : Continuous q := continuous_pi fun x => by
    by_cases hx : x = a
    · simp only [q, hx, ite_true]
      exact continuous_id.div_const _
    · simp only [q, hx, ite_false]
      exact continuous_const
  let y : ℝ → ℝ := fun X => F (c.after, q X) a
  have hyc : Continuous y := (continuous_apply a).comp (hF.comp (continuous_const.prodMk hq))
  -- the reference and the probability of `a` at the assistance value `X`
  have key : ∀ X, ∃ r, r = P.base + max 0 (min 1 ((y₂ - y X) / (y₂ - y₁))) ∧
      P.base ≤ r ∧ r ≤ P.base + 1 ∧
      y X = Real.sigmoid (X - P.penalty r * (r - P.base)) := by
    intro X
    obtain ⟨r, hV, hp⟩ := h (c.after, q X)
    have hr : r = P.base + max 0 (min 1 ((y₂ - y X) / (y₂ - y₁))) :=
      (h4 _ (hc.withData _ _) r _ ⟨hV, hp⟩).symm
    have h0 : P.base ≤ r := by
      have := le_max_left 0 (min 1 ((y₂ - y X) / (y₂ - y₁)))
      linarith
    have h1 : r ≤ P.base + 1 := by
      have := max_le zero_le_one (min_le_left 1 ((y₂ - y X) / (y₂ - y₁)))
      linarith
    refine ⟨r, hr, h0, h1, ?_⟩
    have e : y X = P.law { c with after := c.after, assist := q X } r a := congrFun hp a
    have ha1 : q X a = X / P.betaA := ite_eq_left rfl
    have hb1 : q X b = 0 := ite_eq_right hab.symm
    have ha2 : c.after a = P.base := ite_eq_left rfl
    have hb2 : c.after b = P.base + 1 := ite_eq_right hab.symm
    rw [e, law_two hP.beta_pos hab rfl, net_high hP _ (hb.trans h0), net_high hP _ (hb.trans h0)]
    refine congrArg Real.sigmoid ?_
    show P.betaA * q X a - P.penalty r * max 0 (r - c.after a) -
      (P.betaA * q X b - P.penalty r * max 0 (r - c.after b)) = _
    rw [ha1, hb1, ha2, hb2, mul_div_cancel₀ _ hP.betaA_pos.ne', max_eq_right (by linarith),
      max_eq_left (by linarith)]
    ring
  -- the ends
  have e1 : y (-k) < y₁ := by
    obtain ⟨r, -, h0, h1, h2⟩ := key (-k)
    rw [h2, hy₁]
    exact Real.sigmoid_strictMono (by linarith [(penalty_decline hP h0 h1).1])
  have e2 : y₂ < y (2 * k) := by
    obtain ⟨r, -, h0, h1, h2⟩ := key (2 * k)
    rw [h2, hy₂]
    exact Real.sigmoid_strictMono (by linarith [(penalty_decline hP h0 h1).2])
  -- the only places at which the two values can be taken
  have e3 : ∀ X, y X = y₂ → X = k / 4 := by
    intro X hX
    obtain ⟨r, hr, -, -, h2⟩ := key X
    rw [hX, sub_self, zero_div, min_eq_right zero_le_one, max_self, add_zero] at hr
    rw [hX, hr, sub_self, mul_zero, sub_zero, hy₂] at h2
    exact (Real.sigmoid_strictMono.injective h2).symm
  have e4 : ∀ X, y X = y₁ → X = 3 * k / 4 := by
    intro X hX
    obtain ⟨r, hr, -, -, h2⟩ := key X
    rw [hX, div_self (sub_pos.2 hy).ne', min_self, max_eq_right zero_le_one] at hr
    rw [hX, hr, ← hk, add_sub_cancel_left, mul_one, hy₁] at h2
    linarith [Real.sigmoid_strictMono.injective h2]
  -- the first is taken before the second, which is impossible
  obtain ⟨X₂, -, h2⟩ := intermediate_value_Icc (by linarith : -k ≤ 2 * k) hyc.continuousOn
    ⟨(e1.trans hy).le, e2.le⟩
  have hX₂ := e3 X₂ h2
  rw [hX₂] at h2
  obtain ⟨X₁, hX₁, h1⟩ := intermediate_value_Icc (by linarith : -k ≤ k / 4) hyc.continuousOn
    ⟨e1.le, by rw [h2]; exact hy.le⟩
  have := e4 X₁ h1
  linarith [hX₁.2]

/-- **The rules that use the solutions of `Λ(π_r) = r` are not continuous**: neither the greatest
nor the least solution, nor any other choice among the solutions, gives a law that is continuous in
the levels and the assistance values.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is that (K6) fails for `own`, `ownGreatest` and `ownLeast` on three actions. -/
theorem own_not_K6 {P : Par} (hP : P.Ok) :
    ¬ AxiomK6 (familyRule (A := Fin 3) own P) ∧
    ¬ AxiomK6 (familyRule (A := Fin 3) ownGreatest P) ∧
    ¬ AxiomK6 (familyRule (A := Fin 3) ownLeast P) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨-, h4, -⟩ := own_meets (A := Fin 3) hP
    exact not_K4_K6 h01 _ hP ⟨h4, h⟩
  · obtain ⟨-, -, h4, -⟩ := ownGreatest_meets (A := Fin 3) hP
    exact not_K4_K6 h01 _ hP ⟨h4, h⟩
  · obtain ⟨-, -, h4, -⟩ := ownLeast_meets (A := Fin 3) hP
    exact not_K4_K6 h01 _ hP ⟨h4, h⟩

end SafeAgents.Constrained
