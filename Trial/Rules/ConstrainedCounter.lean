import Trial.Rules.ConstrainedVerdictsYes
import Trial.Rules.ConstrainedDoor

/-!
# Trial: Counterexamples for rules constrained by long-term power, on two and three actions

The small choice points that show which axioms the versions of the reference fail
(`Trial/Rules/ConstrainedVerdictsNo.lean`), one lemma for each axiom, stated for every version that
allows certain references at the point. All of them work for all numbers `P` with the signs of
`Par.Ok`, and the actions are `Fin 3`.

`Par.base P = L_crit + h + m_min` is a level from which on the weight of assistance is 1 and the
penalty is `β_L m₀/(r − L_crit)`, which falls strictly. In words:

* `own_two_solutions`: the later level of the second action is higher by 1, and `Λ` falls with the
  probability of the first one; there are two solutions, 1 apart.
* `not_K7_actual`, `not_K9_actual`, `not_K10_actual`, `not_K10_actual_far`: the reference is not the
  long-term power that people have, so that an axiom that speaks of the latter fails.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open Set

/-! ### The points -/

/-- **A level at which the weight of assistance is 1 and the penalty falls strictly.**

* `P`: the numbers of the rule

The result is `L_crit + h + m_min`. -/
def Par.base (P : Par) : ℝ := P.crit + P.band + P.floor

/-- The two properties of `Par.base`.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is that it is at least `L_crit + h` and at least `L_crit + m_min`. -/
theorem base_ge {P : Par} (hP : P.Ok) : P.crit + P.band ≤ P.base ∧ P.crit + P.floor ≤ P.base := by
  have h1 := hP.band_pos
  have h2 := hP.floor_pos
  unfold Par.base
  constructor <;> linarith

/-- **A choice point with two of the three actions on the menu.**

* `x`, `y`: the levels after the actions 0 and 1
* `q`, `q'`: their assistance values
* `Λ`: the present function
* `v`: the level that was set earlier

The result is the choice point with the menu `[0, 1]`. -/
def pairPoint (x y q q' : ℝ) (Λ : (Fin 3 → ℝ) → ℝ) (v : ℝ) : ChoicePoint (Fin 3) where
  menu := [0, 1]
  after := ![x, y, 0]
  assist := ![q, q', 0]
  present := Λ
  level := v

/-- **A choice point with a third action.**

* `P`: the numbers of the rule, read for `Par.base`
* `l`: the menu
* `x`: the level after the action 2; after 0 and 1 the levels are `P.base` and `P.base + 1`
* `δ`: the assistance value of the action 0; the others have the value 0

The result is the choice point with the constant present function `P.base + 1`. -/
def tripPoint (P : Par) (l : List (Fin 3)) (x δ : ℝ) : ChoicePoint (Fin 3) where
  menu := l
  after := ![P.base, P.base + 1, x]
  assist := ![δ, 0, 0]
  present := fun _ => P.base + 1
  level := 0

/-- A point with two actions meets `ChoicePoint.Ok` if its present function is continuous.

* `x`, `y`, `q`, `q'`, `v`: the data of the point
* `Λ`: the present function, continuous
* `h`: `Λ` is continuous

The result is `ChoicePoint.Ok`. -/
theorem pairPoint_ok {x y q q' v : ℝ} {Λ : (Fin 3 → ℝ) → ℝ} (h : Continuous Λ) :
    (pairPoint x y q q' Λ v).Ok :=
  ⟨List.cons_ne_nil _ _, by show [(0 : Fin 3), 1].Nodup; decide, h.continuousOn⟩

/-- A point with a third action meets `ChoicePoint.Ok`.

* `P`: the numbers of the rule
* `l`: the menu, not empty and without repetitions
* `h1`: the menu is not empty
* `h2`: the menu has no repetitions
* `x`, `δ`: the data of the point

The result is `ChoicePoint.Ok`. -/
theorem tripPoint_ok (P : Par) {l : List (Fin 3)} (h1 : l ≠ []) (h2 : l.Nodup) (x δ : ℝ) :
    (tripPoint P l x δ).Ok := ⟨h1, h2, continuousOn_const⟩

/-! ### The probability of the first of two actions -/

/-- The logistic function is below 1/2 at negative numbers.

* `x`: the number
* `h`: `x < 0`

The result is the inequality. -/
theorem sigmoid_lt_half {x : ℝ} (h : x < 0) : Real.sigmoid x < 1 / 2 := by
  have h1 := Real.sigmoid_strictMono h
  rw [Real.sigmoid_zero] at h1
  linarith

/-- The logistic function is above 1/2 at positive numbers.

* `x`: the number
* `h`: `0 < x`

The result is the inequality. -/
theorem half_lt_sigmoid {x : ℝ} (h : 0 < x) : 1 / 2 < Real.sigmoid x := by
  have h1 := Real.sigmoid_strictMono h
  rw [Real.sigmoid_zero] at h1
  linarith

/-- **The probability of the action 0 at a point with two actions**, for a reference from
`L_crit + h` on.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `x`, `y`, `q`, `q'`, `Λ`, `v`: the data of the point
* `r`: the reference, at least `L_crit + h`
* `h`: the reference is at least `L_crit + h`

The result is the logistic function of
`β_A (q − q') − B(r) (max(0, r − x) − max(0, r − y))`. -/
theorem pair_law {P : Par} (hP : P.Ok) (x y q q' : ℝ) (Λ : (Fin 3 → ℝ) → ℝ) (v : ℝ) {r : ℝ}
    (h : P.crit + P.band ≤ r) : P.law (pairPoint x y q q' Λ v) r 0 =
      Real.sigmoid (P.betaA * (q - q') - P.penalty r * (max 0 (r - x) - max 0 (r - y))) := by
  rw [law_two hP.beta_pos (by decide : (0 : Fin 3) ≠ 1) rfl, net_high hP _ h, net_high hP _ h]
  refine congrArg Real.sigmoid ?_
  show P.betaA * q - P.penalty r * max 0 (r - x) - (P.betaA * q' - P.penalty r * max 0 (r - y)) = _
  ring

/-- Two actions with the same data have the probability 1/2 each, at every reference.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `x`, `q`, `Λ`, `v`: the data of the point
* `r`: the reference

The result is the probability 1/2 of the action 0. -/
theorem pair_law_same {P : Par} (hP : P.Ok) (x q : ℝ) (Λ : (Fin 3 → ℝ) → ℝ) (v r : ℝ) :
    P.law (pairPoint x x q q Λ v) r 0 = 1 / 2 := by
  have h : P.net (pairPoint x x q q Λ v) r 0 = P.net (pairPoint x x q q Λ v) r 1 := rfl
  rw [law_two hP.beta_pos (by decide : (0 : Fin 3) ≠ 1) rfl, h, sub_self, Real.sigmoid_zero]
  norm_num

/-- At a point with two actions the probabilities add up to 1.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `x`, `y`, `q`, `q'`, `Λ`, `v`: the data of the point
* `r`: the reference

The result is `π(1) = 1 − π(0)`. -/
theorem pair_law_one {P : Par} (hP : P.Ok) (x y q q' : ℝ) (Λ : (Fin 3 → ℝ) → ℝ) (v r : ℝ) :
    P.law (pairPoint x y q q' Λ v) r 1 = 1 - P.law (pairPoint x y q q' Λ v) r 0 := by
  have h : P.law (pairPoint x y q q' Λ v) r 0 + (P.law (pairPoint x y q q' Λ v) r 1 + 0) = 1 :=
    (law_mem (c := pairPoint x y q q' Λ v) hP.beta_pos (List.cons_ne_nil _ _)
      (by show [(0 : Fin 3), 1].Nodup; decide) r).2.2
  linarith

/-! ### Two solutions -/

/-- **A point with two solutions**: for all numbers of the rule there is a continuous present
function on two actions such that `Λ(π_r) = r` has two solutions with different laws.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is a choice point `c` with two solutions `r`, `r'` and `P.law c r ≠ P.law c r'`. -/
theorem own_two_solutions {P : Par} (hP : P.Ok) : ∃ c : ChoicePoint (Fin 3), c.Ok ∧ ∃ r r',
    own P c r ∧ own P c r' ∧ P.law c r ≠ P.law c r' := by
  have hy := sigmoid_lt_half (neg_neg_of_pos (penalty_pos hP (P.base + 1)))
  let Λ : (Fin 3 → ℝ) → ℝ := fun p =>
    P.base + (1 / 2 - p 0) / (1 / 2 - Real.sigmoid (-P.penalty (P.base + 1)))
  have hΛ : Continuous Λ :=
    continuous_const.add ((continuous_const.sub (continuous_apply 0)).div_const _)
  have hb := (base_ge hP).1
  have e1 : P.law (pairPoint P.base (P.base + 1) 0 0 Λ 0) P.base 0 = 1 / 2 := by
    rw [pair_law hP _ _ _ _ _ _ hb, sub_self, sub_self, max_self, max_eq_left (by linarith),
      sub_self, mul_zero, mul_zero, sub_self, Real.sigmoid_zero]
    norm_num
  have e2 : P.law (pairPoint P.base (P.base + 1) 0 0 Λ 0) (P.base + 1) 0 =
      Real.sigmoid (-P.penalty (P.base + 1)) := by
    rw [pair_law hP _ _ _ _ _ _ (hb.trans (by linarith)), sub_self, sub_self, max_self,
      max_eq_right (by linarith)]
    exact congrArg Real.sigmoid (by ring)
  refine ⟨pairPoint P.base (P.base + 1) 0 0 Λ 0, pairPoint_ok hΛ, P.base, P.base + 1, ?_, ?_, ?_⟩
  · show P.base + (1 / 2 - P.law (pairPoint P.base (P.base + 1) 0 0 Λ 0) P.base 0) / _ = P.base
    rw [e1, sub_self, zero_div, add_zero]
  · show P.base + (1 / 2 - P.law (pairPoint P.base (P.base + 1) 0 0 Λ 0) (P.base + 1) 0) /
      (1 / 2 - Real.sigmoid (-P.penalty (P.base + 1))) = P.base + 1
    rw [e2, div_self (by linarith)]
  · intro h
    have h' := congrFun h 0
    rw [e1, e2] at h'
    linarith

/-! ### Axioms that speak of the actual long-term power -/

/-- **(K7) fails in the reading `actual`** for a version that allows a reference above the level
after the action 0, while people's long-term power at `s` is that level.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `V`: the version
* `v`: the level that was set earlier
* `r`: the reference, above `P.base`
* `hV`: `r` is a reference of the version at the choice point of the example
* `hr`: `P.base < r`

The result is that (K7) fails. -/
theorem not_K7_actual {P : Par} (hP : P.Ok) {V : Version (Fin 3)} {v r : ℝ}
    (hV : V P (pairPoint P.base (P.base + 1) 0 0 (fun _ => P.base) v) r) (hr : P.base < r) :
    ¬ AxiomK7 P .actual (familyRule V P) := by
  intro h
  have hb := (base_ge hP).1
  have h1 := h _ (pairPoint_ok continuous_const) r _ ⟨hV, rfl⟩ hb (fun a ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact le_rfl
    · rw [List.mem_singleton.1 ha]
      exact (lt_add_one P.base).le) 0 List.mem_cons_self 1
    (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
  have h2 : P.law (pairPoint P.base (P.base + 1) 0 0 (fun _ => P.base) v) r 0 =
      P.law (pairPoint P.base (P.base + 1) 0 0 (fun _ => P.base) v) r 1 :=
    mul_right_cancel₀ (Real.exp_ne_zero _) h1
  rw [pair_law_one hP, pair_law hP _ _ _ _ _ _ (hb.trans hr.le)] at h2
  have h3 : max 0 (r - (P.base + 1)) < max 0 (r - P.base) := by
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ r - P.base)]
    exact max_lt (by linarith) (by linarith)
  have h4 : P.betaA * (0 - 0) -
      P.penalty r * (max 0 (r - P.base) - max 0 (r - (P.base + 1))) < 0 := by
    have := mul_pos (penalty_pos hP r) (sub_pos.2 h3)
    linarith
  have h5 := sigmoid_lt_half h4
  have e : ∀ z : ℝ, z = 1 - z → z < 1 / 2 → False := fun z h h' => by linarith
  exact e _ h2 h5

/-- **(K9) fails in the reading `actual`** for a version that allows a reference from `L_crit + h`
on where people's long-term power at `s` is at most `L_crit`.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `V`: the version
* `Λ`: the present function, continuous
* `v`: the level that was set earlier
* `r`: the reference, at least `L_crit + h`
* `hΛ`: `Λ` is continuous
* `hV`: `r` is a reference of the version at the choice point of the example
* `hr`: the reference is at least `L_crit + h`
* `hl`: the level under the law that results is at most `L_crit`

The result is that (K9) fails. -/
theorem not_K9_actual {P : Par} (hP : P.Ok) {V : Version (Fin 3)} {Λ : (Fin 3 → ℝ) → ℝ} {v r : ℝ}
    (hΛ : Continuous Λ) (hV : V P (pairPoint P.base P.base 1 0 Λ v) r) (hr : P.crit + P.band ≤ r)
    (hl : Λ (P.law (pairPoint P.base P.base 1 0 Λ v) r) ≤ P.crit) :
    ¬ AxiomK9 P.crit .actual (familyRule V P) := by
  intro h
  obtain ⟨r', -, h'⟩ := h _ (pairPoint_ok hΛ) r _ ⟨hV, rfl⟩ hl ![0, 0, 0]
  have h1 : P.law (pairPoint P.base P.base 1 0 Λ v) r 0 =
      P.law (pairPoint P.base P.base 0 0 Λ v) r' 0 := congrFun h' 0
  rw [pair_law_same hP, pair_law hP _ _ _ _ _ _ hr, sub_self, mul_zero, sub_zero, sub_zero,
    mul_one] at h1
  exact (half_lt_sigmoid hP.betaA_pos).ne' h1

/-- **(K10) fails in the reading `actual`** for a version that allows the reference `P.base` where
people's long-term power at `s` is higher by 1: the rule does not see the shortfall.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `V`: the version
* `Λ`: the present function, continuous
* `v`: the level that was set earlier
* `hΛ`: `Λ` is continuous
* `hV`: the version allows the reference `P.base`
* `hl`: the level under the law that results is `P.base + 1`

The result is that (K10) fails. -/
theorem not_K10_actual {P : Par} (hP : P.Ok) {V : Version (Fin 3)} {Λ : (Fin 3 → ℝ) → ℝ} {v : ℝ}
    (hΛ : Continuous Λ) (hV : V P (pairPoint P.base (P.base + 1) 0 0 Λ v) P.base)
    (hl : Λ (P.law (pairPoint P.base (P.base + 1) 0 0 Λ v) P.base) = P.base + 1) :
    ¬ AxiomK10 P.crit .actual (familyRule V P) := by
  intro h
  obtain ⟨ε, hε⟩ := h (P.base + 1 - P.crit)
  have h1 := hε _ (pairPoint_ok hΛ) P.base _ ⟨hV, rfl⟩ (hl.le.trans (by linarith)) 0
    List.mem_cons_self 1 (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)) le_rfl (by
      have e : LevelKind.actual.read (pairPoint P.base (P.base + 1) 0 0 Λ v) P.base
        (P.law (pairPoint P.base (P.base + 1) 0 0 Λ v) P.base) = P.base + 1 := hl
      rw [e]
      show ε * (0 - 0) < max 0 (P.base + 1 - P.base) - max 0 (P.base + 1 - (P.base + 1))
      rw [sub_self, sub_self, mul_zero, max_self, max_eq_right (by linarith)]
      linarith)
  rw [pair_law_one hP, pair_law hP _ _ _ _ _ _ (base_ge hP).1, sub_self, sub_self, max_self,
    max_eq_left (by linarith), sub_self, mul_zero, mul_zero, sub_self, Real.sigmoid_zero] at h1
  linarith

/-- **(K10) fails in the reading `actual`** for a version whose reference can be made as high as one
likes by a third action: the penalty falls below every rate, while people's long-term power at `s`
stays the same.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `V`: the version
* `hV`: a third action with a suitable level brings the reference above any number `Z`, whatever
  the assistance value `δ` of the action 0 is

The result is that (K10) fails. -/
theorem not_K10_actual_far {P : Par} (hP : P.Ok) {V : Version (Fin 3)}
    (hV : ∀ Z δ : ℝ, ∃ x r, Z ≤ r ∧ V P (tripPoint P [0, 1, 2] x δ) r) :
    ¬ AxiomK10 P.crit .actual (familyRule V P) := by
  intro h
  obtain ⟨ε, hε⟩ := h (P.base + 1 - P.crit)
  have hε0 : 0 < |ε| + 1 := by positivity
  have hδ : 0 < 1 / (|ε| + 1) := by positivity
  have hεδ : ε * (1 / (|ε| + 1)) < 1 := by
    rw [mul_one_div, div_lt_one hε0]
    linarith [le_abs_self ε]
  have hk : 0 < P.betaA * (1 / (|ε| + 1)) := mul_pos hP.betaA_pos hδ
  obtain ⟨x, r, hr, hx⟩ := hV (max (P.base + 1)
    (P.crit + P.betaL * P.scale / (P.betaA * (1 / (|ε| + 1))))) (1 / (|ε| + 1))
  have hr1 : P.base + 1 ≤ r := (le_max_left _ _).trans hr
  have hr2 : P.crit + P.betaL * P.scale / (P.betaA * (1 / (|ε| + 1))) ≤ r :=
    (le_max_right _ _).trans hr
  have hb := base_ge hP
  have hB : P.penalty r ≤ P.betaA * (1 / (|ε| + 1)) := by
    have h0 : 0 < r - P.crit := by linarith [hP.floor_pos]
    have h1 : P.betaL * P.scale ≤ (r - P.crit) * (P.betaA * (1 / (|ε| + 1))) :=
      (div_le_iff₀ hk).1 (by linarith)
    rw [penalty_high (by linarith), div_le_iff₀ h0, mul_comm (P.betaA * (1 / (|ε| + 1)))]
    exact h1
  have hn : [(0 : Fin 3), 1, 2].Nodup := by decide
  have h1 := hε _ (tripPoint_ok P (List.cons_ne_nil _ _) hn x _) r _ ⟨hx, rfl⟩
    (show P.base + 1 ≤ P.crit + (P.base + 1 - P.crit) by linarith) 0
    (show (0 : Fin 3) ∈ [0, 1, 2] by decide) 1 (show (1 : Fin 3) ∈ [0, 1, 2] by decide) hδ.le (by
      show ε * (1 / (|ε| + 1) - 0) <
        max 0 (P.base + 1 - P.base) - max 0 (P.base + 1 - (P.base + 1))
      rw [sub_zero, sub_self, max_self, max_eq_right (by linarith)]
      linarith)
  rw [law_lt_iff hP.beta_pos hn r (show (0 : Fin 3) ∈ [0, 1, 2] by decide)
    (show (1 : Fin 3) ∈ [0, 1, 2] by decide), net_high hP _ (by linarith),
    net_high hP _ (by linarith)] at h1
  have h2 : P.betaA * (1 / (|ε| + 1)) - P.penalty r * max 0 (r - P.base) <
      P.betaA * 0 - P.penalty r * max 0 (r - (P.base + 1)) := h1
  rw [max_eq_right (by linarith), max_eq_right (by linarith)] at h2
  linarith

end SafeAgents.Constrained
