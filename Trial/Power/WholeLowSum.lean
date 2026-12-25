import Trial.Power.WholeLowIndep

/-!
# Trial: the steady state with a free unit does not follow from the other clauses

`sumRule` is the undiscounted sum of powerlessness, `V(s) = E[D 2^(−P(s)) + V(s′)]` with
`L = −log₂ V`: the present powerlessness counts for as long as it lasts, and what comes later counts
in full. It meets nine of the ten clauses of `WholeLowGen.lean` (`sumRule_holds`). It fails the
steady state, (L5), also in the weaker form with a free unit, (L5′) (`sumRule_not_steadyUnit`):
under a power that never changes the sum grows with every wait. So without the steady state the
other clauses do not force a discount.

`exists_onlyBreaks_low`: for each clause there is a rule that meets the other nine, with the strong
form (L5) of the steady state among them, and that does not meet the list with the weak form, (L5′).
So each clause is independent in both lists, `LowAxioms` and `LowAxiomsUnit`.

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace WholeLow

/-- **The undiscounted sum of powerlessness**, as a rule for one move.

* `p`: the present power
* `lam`: the law of the wait and the later value

The result is `−log₂ E[D 2^(−p) + 2^(−x)]`. -/
noncomputable def sumRule : MoveRule ℝ := fun p lam =>
  levelL 1 (Meas.expect lam fun m => m.1 * lowOf 1 p + lowOf 1 m.2)

/-- the defining equation of the rule.

* `p`: the present power
* `lam`: the law (implicit)
* `hlam`: it is the law of a move

The result is `2^(−R) = E[D 2^(−p) + 2^(−x)]`. -/
theorem lowOf_sumRule (p : ℝ) {lam : Meas ℝ (ℝ × ℝ)} (hlam : IsMoveLaw lam) :
    lowOf 1 (sumRule p lam) = Meas.expect lam fun m => m.1 * lowOf 1 p + lowOf 1 m.2 :=
  lowOf_levelL one_ne_zero (expect_pos_on hlam.prob fun m hm => add_pos_of_nonneg_of_pos
    (mul_nonneg (hlam.wait_nonneg m hm) (lowOf_pos 1 p).le) (lowOf_pos 1 m.2))

/-- the value of a sure move.

* `p`: the present power
* `d`: the wait (implicit)
* `hd`: it is not negative
* `x`: the later value

The result is `2^(−R) = d 2^(−p) + 2^(−x)`. -/
theorem lowOf_sum_sure (p : ℝ) {d : ℝ} (hd : 0 ≤ d) (x : ℝ) :
    lowOf 1 (valueSure sumRule p d x) = d * lowOf 1 p + lowOf 1 x := by
  rw [valueSure, lowOf_sumRule p (isMoveLaw_pure hd x), Meas.expect_pure]

/-- the value of a chance move without a wait.

* `p`: the present power
* `μ`: the law of the later value (implicit)
* `hμ`: it is a probability

The result is `2^(−R) = E 2^(−x)`. -/
theorem lowOf_sum_chance (p : ℝ) {μ : Meas ℝ ℝ} (hμ : μ.IsProb) :
    lowOf 1 (valueChance sumRule p μ) = μ.expect (lowOf 1) := by
  rw [valueChance, lowOf_sumRule p (isMoveLaw_afterWait le_rfl hμ), afterWait, Meas.expect_map]
  exact Meas.expect_congr fun x _ => by simp only [zero_mul, zero_add]

/-- **The sum meets the nine clauses beside the steady state.**

* `c`: the clause
* `hc`: it is not the steady state

The result is that it holds. -/
theorem sumRule_holds (c : LowClause) (hc : c ≠ .steady) : c.Holds sumRule := by
  have inj : ∀ {x y : ℝ}, lowOf 1 x = lowOf 1 y → x = y := fun h => lowOf_inj one_ne_zero h
  cases c with
  | noTime => exact fun p p' μ hμ => inj (by rw [lowOf_sum_chance p hμ, lowOf_sum_chance p' hμ])
  | twoChances =>
    exact fun p M hM hμ => inj (by
      have hb : Meas.IsProb (Meas.bind M id) := hM.bind hμ
      rw [lowOf_sum_chance p hb, lowOf_sum_chance p (hM.map _), Meas.expect_bind, Meas.expect_map]
      exact Meas.expect_congr fun μ hμ' => (lowOf_sum_chance p (hμ μ hμ')).symm)
  | cutWait =>
    exact fun p d d' x hd hd' => inj (by
      rw [lowOf_sum_sure p (add_nonneg hd hd'), lowOf_sum_sure p hd, lowOf_sum_sure p hd']
      ring)
  | chanceBefore =>
    exact fun p lam hlam => inj (by
      rw [lowOf_sumRule p hlam, lowOf_sum_chance p (hlam.prob.map _), Meas.expect_map]
      exact Meas.expect_congr fun m hm => (lowOf_sum_sure p (hlam.wait_nonneg m hm) m.2).symm)
  | chanceAfter =>
    exact fun p d μ hd hμ => inj (by
      have e := expect_const_add hμ 1 (d * lowOf 1 p) (lowOf 1)
      rw [one_mul] at e
      rw [lowOf_sumRule p (isMoveLaw_afterWait hd hμ), lowOf_sum_sure p hd, lowOf_sum_chance p hμ,
        afterWait, Meas.expect_map, ← e]
      exact Meas.expect_congr fun x _ => by ring)
  | shift =>
    intro p c lam hlam
    have e := Meas.expect_smul_fun (V := ℝ) lam (lowOf 1 c) fun m : ℝ × ℝ =>
      m.1 * lowOf 1 p + lowOf 1 m.2
    refine inj ?_
    rw [lowOf_sumRule _ (hlam.map_value fun m => m.2 + c), lowOf_add 1 (sumRule p lam) c,
      lowOf_sumRule p hlam, Meas.expect_map]
    refine Eq.trans ?_ (e.trans (mul_comm _ _))
    exact Meas.expect_congr fun m _ => by
      simp only [lowOf_add, smul_eq_mul]
      ring
  | monoLater =>
    intro p ν q d x y hq hxy hx hy
    rw [← lowOf_lt_iff one_pos, lowOf_sumRule p hx, lowOf_sumRule p hy]
    simp only [Meas.expect_add, Meas.expect_smul, Meas.expect_pure, smul_eq_mul]
    have h1 := mul_lt_mul_of_pos_left ((lowOf_lt_iff one_pos).2 hxy) hq
    linarith
  | monoPower =>
    intro p p' d x hp hd
    rw [← lowOf_lt_iff one_pos, lowOf_sum_sure p hd.le, lowOf_sum_sure p' hd.le]
    have h1 := mul_lt_mul_of_pos_left ((lowOf_lt_iff one_pos).2 hp) hd
    linarith
  | steady => exact absurd rfl hc
  | noComp =>
    refine ⟨1, one_pos, 0, 0, fun p => ?_⟩
    rw [← not_lt, ← lowOf_lt_iff one_pos, lowOf_sum_sure p zero_le_one, one_mul, not_lt]
    linarith [lowOf_pos 1 p]

/-- **The sum fails the steady state for every unit.**

The result is that it does not meet (L5′). -/
theorem sumRule_not_steadyUnit : ¬ AxiomSteadyUnit sumRule := by
  rintro ⟨c, h⟩
  have e := congrArg (lowOf 1) (h 0 1 zero_le_one)
  rw [lowOf_sum_sure 0 zero_le_one, one_mul] at e
  linarith [lowOf_pos 1 0]

/-- **Each clause on long-term power is independent in both lists.**

* `c`: the clause

The result is a rule that meets the other nine, (L5) among them, and that does not meet the list
with the free unit, (L5′), and so not the list with (L5) either. -/
theorem exists_onlyBreaks_low (c : LowClause) :
    ∃ R : MoveRule ℝ, (∀ c' : LowClause, c' ≠ c → c'.Holds R) ∧ ¬ LowAxiomsUnit R := by
  by_cases hc : c = .steady
  · subst hc
    exact ⟨sumRule, sumRule_holds, fun h => sumRule_not_steadyUnit h.steady⟩
  · obtain ⟨R, h⟩ := exists_onlyFails c
    refine ⟨R, fun c' h' => (h c').2 h', fun hu => (h c).1 ?_ rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := (axiomCut_iff R).1 hu.cut
    cases c
    exacts [hu.noTime, h1, h2, h3, h4, hu.shift, hu.monoLater, hu.monoPower, absurd rfl hc,
      hu.noComp]

end WholeLow

end SafeAgents
