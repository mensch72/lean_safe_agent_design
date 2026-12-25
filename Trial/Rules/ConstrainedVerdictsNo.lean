import Trial.Rules.ConstrainedCounter

/-!
# Which axioms each version of the reference fails (trial)

Statement 4 of the work on constrained rules, third part: for each version of the reference one
theorem that lists the axioms of `Trial/Rules/ConstrainedAxioms.lean` that the rule fails, on three
actions and for **all** numbers with the signs of `Par.Ok`. The table is in
`Trial/Rules/ConstrainedVerdictsYes.lean`; (K6) for the solutions of `Λ(π_r) = r` is in
`Trial/Rules/ConstrainedContinuity.lean`.

Where the failures come from:

* (K3), (K4) and (K5): from the exclusion theorems of `Trial/Rules/ConstrainedExclusion.lean`.
* (K13), Luce's axiom across menus: a further action moves the reference, and with it the odds
  between the two others (`not_K13_present`, `not_K13_far`). At a **given** reference Luce's axiom
  holds (`rule_axiomD4`), so `stateLevel` meets it.
* (K9) for the greatest solution (`ownGreatest_not_K9`): at one assignment of assistance values the
  only solution is `L_crit`; other values open a second solution above it, and the rule moves there.
* `door_not_K2`: with the present function of the metric and the numbers of the door, the rule that
  may use every solution is not determined.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open Set

/-! ### Luce's axiom across menus -/

/-- The ratio of two probabilities is the exponential of the difference of the net scores.

* `A`: the actions
* `P`: the numbers of the rule, with `0 < β`
* `hP`: `0 < P.beta`
* `c`: the choice point, its menu without repetitions
* `hn`: the menu has no repetitions
* `r`: the reference
* `a`, `b`: two actions of the menu
* `ha`: `a` is on the menu
* `hb`: `b` is on the menu

The result is `π(a) = π(b) e^(net a − net b)`. -/
theorem law_ratio_sub {A : Type} {P : Par} (hP : 0 < P.beta) {c : ChoicePoint A}
    (hn : c.menu.Nodup) (r : ℝ) {a b : A} (ha : a ∈ c.menu) (hb : b ∈ c.menu) :
    P.law c r a = P.law c r b * Real.exp (P.net c r a - P.net c r b) := by
  rw [Real.exp_sub, ← mul_div_assoc, eq_div_iff (Real.exp_ne_zero _)]
  exact law_ratio hP hn r ha hb

/-- **(K13) fails for every version whose reference is `Λ` at a law with positive probabilities**:
let `Λ` rise with the probability of a third action. Without that action the reference is the level
after the action 0, and 0 and 1 are equally likely; with it the reference is higher, and 0 is less
likely than 1.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `V`: the version, which allows some reference everywhere
* `h1`: the axiom (K1)
* `hV`: every reference is the value of `Λ` at some law with positive probabilities on the menu

The result is that (K13) fails. -/
theorem not_K13_present {P : Par} (hP : P.Ok) {V : Version (Fin 3)}
    (h1 : AxiomK1 (familyRule V P))
    (hV : ∀ c : ChoicePoint (Fin 3), c.Ok → ∀ r, V P c r →
      ∃ p ∈ lawsOn c.menu, (∀ a ∈ c.menu, 0 < p a) ∧ c.present p = r) :
    ¬ AxiomK13 (familyRule V P) := by
  intro h
  let c : ChoicePoint (Fin 3) :=
    { menu := [0, 1], after := ![P.base, P.base + 1, P.base + 1], assist := fun _ => 0
      present := fun p => P.base + p 2, level := 0 }
  have hn : [(0 : Fin 3), 1].Nodup := by decide
  have hn' : [(0 : Fin 3), 1, 2].Nodup := by decide
  have hΛ : Continuous fun p : Fin 3 → ℝ => P.base + p 2 :=
    continuous_const.add (continuous_apply 2)
  have hc : c.Ok := ⟨List.cons_ne_nil _ _, hn, hΛ.continuousOn⟩
  have hc' : ({ c with menu := [0, 1, 2] } : ChoicePoint (Fin 3)).Ok :=
    ⟨List.cons_ne_nil _ _, hn', hΛ.continuousOn⟩
  obtain ⟨r, p, hr, rfl⟩ := h1 c hc
  obtain ⟨r', p', hr', rfl⟩ := h1 _ hc'
  obtain ⟨π, hπ, -, e⟩ := hV c hc r hr
  obtain ⟨π', -, hpos, e'⟩ := hV _ hc' r' hr'
  have hb := (base_ge hP).1
  have e0 : r = P.base := by
    have e1 : P.base + π 2 = r := e
    rw [← e1, hπ.2.1 2 (show (2 : Fin 3) ∉ [0, 1] by decide), add_zero]
  have e1 : P.base < r' := by
    have e2 : P.base + π' 2 = r' := e'
    have e3 := hpos 2 (show (2 : Fin 3) ∈ [0, 1, 2] by decide)
    linarith
  have h2 := h c hc [0, 1, 2] hc' r _ r' _ ⟨hr, rfl⟩ ⟨hr', rfl⟩ 0 1
    (show (0 : Fin 3) ∈ [0, 1] by decide) (show (1 : Fin 3) ∈ [0, 1] by decide)
    (show (0 : Fin 3) ∈ [0, 1, 2] by decide) (show (1 : Fin 3) ∈ [0, 1, 2] by decide)
  -- without the third action
  have h3 : P.law c r 0 = P.law c r 1 := by
    rw [law_eq_iff hP.beta_pos hn r (show (0 : Fin 3) ∈ [0, 1] by decide)
      (show (1 : Fin 3) ∈ [0, 1] by decide), net_high hP c (by linarith),
      net_high hP c (by linarith), e0]
    show P.betaA * 0 - P.penalty P.base * max 0 (P.base - P.base) =
      P.betaA * 0 - P.penalty P.base * max 0 (P.base - (P.base + 1))
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  -- with the third action
  have h4 : P.law { c with menu := [0, 1, 2] } r' 0 < P.law { c with menu := [0, 1, 2] } r' 1 := by
    rw [law_lt_iff (c := { c with menu := [0, 1, 2] }) hP.beta_pos hn' r'
      (show (0 : Fin 3) ∈ [0, 1, 2] by decide) (show (1 : Fin 3) ∈ [0, 1, 2] by decide),
      net_high hP _ (by linarith), net_high hP _ (by linarith)]
    show P.betaA * 0 - P.penalty r' * max 0 (r' - P.base) <
      P.betaA * 0 - P.penalty r' * max 0 (r' - (P.base + 1))
    have h5 : max 0 (r' - (P.base + 1)) < max 0 (r' - P.base) := by
      rw [max_eq_right (by linarith : (0 : ℝ) ≤ r' - P.base)]
      exact max_lt (by linarith) (by linarith)
    linarith [mul_lt_mul_of_pos_left h5 (penalty_pos hP r')]
  rw [h3] at h2
  exact h4.ne' (mul_left_cancel₀
    (law_pos hP.beta_pos hn r (show (1 : Fin 3) ∈ [0, 1] by decide)).ne' h2)

/-- **(K13) fails for every version whose reference rises without bound with the level after a third
action**: the penalty for a decline falls, and with it the difference between the two others.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `V`: the version
* `hV`: without the third action the version allows a reference above `P.base` that does not depend
  on the level after that action; with a suitable level it allows a reference above any number `Z`

The result is that (K13) fails. -/
theorem not_K13_far {P : Par} (hP : P.Ok) {V : Version (Fin 3)}
    (hV : ∃ r, P.base < r ∧ ∀ Z : ℝ, ∃ x r', Z ≤ r' ∧ V P (tripPoint P [0, 1] x 0) r ∧
      V P (tripPoint P [0, 1, 2] x 0) r') : ¬ AxiomK13 (familyRule V P) := by
  intro h
  obtain ⟨r, hr, hV⟩ := hV
  have hb := base_ge hP
  have hf := hP.floor_pos
  have hd : 0 < max 0 (r - P.base) - max 0 (r - (P.base + 1)) := by
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ r - P.base)]
    exact sub_pos.2 (max_lt (by linarith) (by linarith))
  have hf0 := mul_pos (penalty_pos hP r) hd
  obtain ⟨x, r', hr', h0, h1⟩ := hV (max (P.base + 1) (P.crit + 2 * (P.betaL * P.scale) /
    (P.penalty r * (max 0 (r - P.base) - max 0 (r - (P.base + 1))))))
  have hr1 : P.base + 1 ≤ r' := (le_max_left _ _).trans hr'
  have hr2 : 2 * (P.betaL * P.scale) /
      (P.penalty r * (max 0 (r - P.base) - max 0 (r - (P.base + 1)))) ≤ r' - P.crit := by
    linarith [(le_max_right _ _).trans hr']
  have hn : [(0 : Fin 3), 1].Nodup := by decide
  have hn' : [(0 : Fin 3), 1, 2].Nodup := by decide
  have m0 : (0 : Fin 3) ∈ [0, 1] := by decide
  have m1 : (1 : Fin 3) ∈ [0, 1] := by decide
  have m0' : (0 : Fin 3) ∈ [0, 1, 2] := by decide
  have m1' : (1 : Fin 3) ∈ [0, 1, 2] := by decide
  have h2 := h _ (tripPoint_ok P (List.cons_ne_nil _ _) hn x 0) [0, 1, 2]
    (tripPoint_ok P (List.cons_ne_nil _ _) hn' x 0) r _ r' _ ⟨h0, rfl⟩ ⟨h1, rfl⟩ 0 1 m0 m1 m0' m1'
  have e1 : P.net (tripPoint P [0, 1] x 0) r 0 - P.net (tripPoint P [0, 1] x 0) r 1 =
      -(P.penalty r * (max 0 (r - P.base) - max 0 (r - (P.base + 1)))) := by
    rw [net_high hP _ (by linarith), net_high hP _ (by linarith)]
    show P.betaA * 0 - P.penalty r * max 0 (r - P.base) -
      (P.betaA * 0 - P.penalty r * max 0 (r - (P.base + 1))) = _
    ring
  have e2 : P.net (tripPoint P [0, 1, 2] x 0) r' 0 - P.net (tripPoint P [0, 1, 2] x 0) r' 1 =
      -P.penalty r' := by
    rw [net_high hP _ (by linarith), net_high hP _ (by linarith)]
    show P.betaA * 0 - P.penalty r' * max 0 (r' - P.base) -
      (P.betaA * 0 - P.penalty r' * max 0 (r' - (P.base + 1))) = _
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  have h3 := law_ratio_sub (c := tripPoint P [0, 1] x 0) hP.beta_pos hn r m0 m1
  have h4 := law_ratio_sub (c := tripPoint P [0, 1, 2] x 0) hP.beta_pos hn' r' m0' m1'
  have p1 := law_pos (c := tripPoint P [0, 1] x 0) hP.beta_pos hn r m1
  have p1' := law_pos (c := tripPoint P [0, 1, 2] x 0) hP.beta_pos hn' r' m1'
  have h2' : P.law (tripPoint P [0, 1] x 0) r 0 * P.law (tripPoint P [0, 1, 2] x 0) r' 1 =
      P.law (tripPoint P [0, 1] x 0) r 1 * P.law (tripPoint P [0, 1, 2] x 0) r' 0 := h2
  rw [h3, h4, e1, e2] at h2'
  have h5 : Real.exp (-(P.penalty r * (max 0 (r - P.base) - max 0 (r - (P.base + 1))))) =
      Real.exp (-P.penalty r') := by
    refine mul_left_cancel₀ (mul_pos p1 p1').ne' ?_
    linear_combination h2'
  have h6 := neg_inj.1 (Real.exp_injective h5)
  -- the penalty at `r'` is at most one half of the difference at `r`
  have h7 : 2 * (P.betaL * P.scale) ≤
      (r' - P.crit) * (P.penalty r * (max 0 (r - P.base) - max 0 (r - (P.base + 1)))) :=
    (div_le_iff₀ hf0).1 hr2
  have h8 : 0 < r' - P.crit := by linarith
  have h9 : (r' - P.crit) * P.penalty r' = P.betaL * P.scale := by
    rw [penalty_high (by linarith), mul_div_cancel₀ _ h8.ne']
  rw [h6, h9] at h7
  linarith [mul_pos hP.betaL_pos hP.scale_pos]

/-! ### The greatest solution and crisis priority -/

/-- **The rule that uses the greatest solution fails (K9), crisis priority**, on two actions with
the level `L_crit` after both: with equal assistance values the only solution is `L_crit`; if the
action 0 is worth more to the principal, there is also the solution `L_crit + h`, and at the
greatest solution the robot follows the principal's wishes.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is that (K9) fails in the reading `used`. -/
theorem ownGreatest_not_K9 {P : Par} (hP : P.Ok) :
    ¬ AxiomK9 P.crit .used (familyRule (A := Fin 3) ownGreatest P) := by
  intro h
  have hy := half_lt_sigmoid hP.betaA_pos
  let Λ : (Fin 3 → ℝ) → ℝ := fun p =>
    P.crit + P.band * ((p 0 - 1 / 2) / (Real.sigmoid P.betaA - 1 / 2))
  have hΛ : Continuous Λ := continuous_const.add
    (continuous_const.mul (((continuous_apply 0).sub continuous_const).div_const _))
  have e1 : ∀ r, own P (pairPoint P.crit P.crit 0 0 Λ 0) r ↔ r = P.crit := fun r => by
    show P.crit + P.band * ((P.law (pairPoint P.crit P.crit 0 0 Λ 0) r 0 - 1 / 2) /
      (Real.sigmoid P.betaA - 1 / 2)) = r ↔ _
    rw [pair_law_same hP, sub_self, zero_div, mul_zero, add_zero]
    exact eq_comm
  have h1 : ownGreatest P (pairPoint P.crit P.crit 0 0 Λ 0) P.crit :=
    ⟨(e1 _).2 rfl, fun x hx => ((e1 x).1 hx).le⟩
  obtain ⟨r', hr', h'⟩ := h _ (pairPoint_ok hΛ) P.crit _ ⟨h1, rfl⟩ le_rfl ![1, 0, 0]
  have e2 : P.law (pairPoint P.crit P.crit 1 0 Λ 0) (P.crit + P.band) 0 =
      Real.sigmoid P.betaA := by
    rw [pair_law hP _ _ _ _ _ _ le_rfl, sub_self, mul_zero, sub_zero, sub_zero, mul_one]
  have h2 : own P (pairPoint P.crit P.crit 1 0 Λ 0) (P.crit + P.band) := by
    show P.crit + P.band * ((P.law (pairPoint P.crit P.crit 1 0 Λ 0) (P.crit + P.band) 0 - 1 / 2) /
      (Real.sigmoid P.betaA - 1 / 2)) = P.crit + P.band
    rw [e2, div_self (by linarith), mul_one]
  have h3 : P.crit + P.band ≤ r' := hr'.2 h2
  have h4 : P.law (pairPoint P.crit P.crit 0 0 Λ 0) P.crit 0 =
      P.law (pairPoint P.crit P.crit 1 0 Λ 0) r' 0 := congrFun h' 0
  rw [pair_law_same hP, pair_law hP _ _ _ _ _ _ h3, sub_self, mul_zero, sub_zero, sub_zero,
    mul_one] at h4
  exact hy.ne h4

/-! ### The solutions of `Λ(π_r) = r` -/

/-- **The door shows that `own` is not determined with the present function of the metric**: with
the numbers `doorPar` (K2) fails at `doorPoint`. -/
theorem door_not_K2 : ¬ AxiomK2 (familyRule (A := DoorAct) own doorPar) := by
  intro h
  obtain ⟨r₁, r₂, r₃, -, -, h1, -, h3, h4, -, h5, -⟩ := door_three_solutions
  have h6 := congrFun (h doorPoint doorPoint_ok r₁ _ r₃ _ ⟨h1, rfl⟩ ⟨h3, rfl⟩) .lock
  rw [h6] at h4
  linarith

/-- A solution of `Λ(π_r) = r` is the value of `Λ` at a law with positive probabilities.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `V`: a version that allows solutions only
* `hV`: every reference of the version solves `Λ(π_r) = r`
* `c`: the choice point

The result is the condition of `not_K13_present`. -/
theorem present_of_own {P : Par} (hP : P.Ok) {V : Version (Fin 3)}
    (hV : ∀ c r, V P c r → own P c r) : ∀ c : ChoicePoint (Fin 3), c.Ok → ∀ r, V P c r →
      ∃ p ∈ lawsOn c.menu, (∀ a ∈ c.menu, 0 < p a) ∧ c.present p = r := fun c hc r hr =>
  ⟨P.law c r, law_mem hP.beta_pos hc.ne_nil hc.nodup r,
    fun _ ha => law_pos hP.beta_pos hc.nodup r ha, hV c r hr⟩

/-- **Own** fails (K2), (K3), (K5), (K13) and (K14), and (K6) by `not_K4_K6`.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is the list of these statements. -/
theorem own_fails {P : Par} (hP : P.Ok) :
    ¬ AxiomK2 (familyRule (A := Fin 3) own P) ∧ ¬ AxiomK3 (familyRule (A := Fin 3) own P) ∧
    ¬ AxiomK5 (familyRule (A := Fin 3) own P) ∧ ¬ AxiomK13 (familyRule (A := Fin 3) own P) ∧
    ¬ AxiomK14 (familyRule (A := Fin 3) own P) := by
  obtain ⟨h1, h4, -⟩ := own_meets (A := Fin 3) hP
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  refine ⟨fun h2 => ?_, fun h3 => not_K1_K3_K4 h01 _ hP ⟨h1, h3, h4⟩,
    fun h5 => not_K1_K4_K5 h01 _ hP ⟨h1, h4, h5⟩,
    not_K13_present hP h1 (present_of_own hP fun _ _ h => h),
    family_not_K14 h01 (by decide : (0 : Fin 3) ≠ 2) (by decide) _ hP h1⟩
  obtain ⟨c, hc, r, r', hr, hr', hne⟩ := own_two_solutions hP
  exact hne (h2 c hc r _ r' _ ⟨hr, rfl⟩ ⟨hr', rfl⟩)

/-- **Own, greatest solution** fails (K3), (K5), (K9) in both readings, (K13) and (K14), and (K6)
by `not_K4_K6`.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is the list of these statements. -/
theorem ownGreatest_fails {P : Par} (hP : P.Ok) :
    ¬ AxiomK3 (familyRule (A := Fin 3) ownGreatest P) ∧
    ¬ AxiomK5 (familyRule (A := Fin 3) ownGreatest P) ∧
    (∀ k, ¬ AxiomK9 P.crit k (familyRule (A := Fin 3) ownGreatest P)) ∧
    ¬ AxiomK13 (familyRule (A := Fin 3) ownGreatest P) ∧
    ¬ AxiomK14 (familyRule (A := Fin 3) ownGreatest P) := by
  obtain ⟨h1, -, h4, -⟩ := ownGreatest_meets (A := Fin 3) hP
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  refine ⟨fun h3 => not_K1_K3_K4 h01 _ hP ⟨h1, h3, h4⟩,
    fun h5 => not_K1_K4_K5 h01 _ hP ⟨h1, h4, h5⟩, ?_,
    not_K13_present hP h1 (present_of_own hP fun _ _ h => h.1),
    family_not_K14 h01 (by decide : (0 : Fin 3) ≠ 2) (by decide) _ hP h1⟩
  rintro (_ | _)
  exacts [ownGreatest_not_K9 hP, fun h => ownGreatest_not_K9 hP ((K9_actual_iff h4 _).1 h)]

/-- **Own, least solution** fails (K3), (K5), (K13) and (K14), and (K6) by `not_K4_K6`.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is the list of these statements. -/
theorem ownLeast_fails {P : Par} (hP : P.Ok) :
    ¬ AxiomK3 (familyRule (A := Fin 3) ownLeast P) ∧
    ¬ AxiomK5 (familyRule (A := Fin 3) ownLeast P) ∧
    ¬ AxiomK13 (familyRule (A := Fin 3) ownLeast P) ∧
    ¬ AxiomK14 (familyRule (A := Fin 3) ownLeast P) := by
  obtain ⟨h1, -, h4, -⟩ := ownLeast_meets (A := Fin 3) hP
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  exact ⟨fun h3 => not_K1_K3_K4 h01 _ hP ⟨h1, h3, h4⟩,
    fun h5 => not_K1_K4_K5 h01 _ hP ⟨h1, h4, h5⟩,
    not_K13_present hP h1 (present_of_own hP fun _ _ h => h.1),
    family_not_K14 h01 (by decide : (0 : Fin 3) ≠ 2) (by decide) _ hP h1⟩

end SafeAgents.Constrained
