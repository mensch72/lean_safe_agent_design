import Trial.Power.WholeLowGen

/-!
# Trial: five clauses on long-term power that do not follow from the others

For each clause below, a rule for one move, with real waits, that meets exactly the other nine of
the ten clauses of `WholeLowGen.lean`. The first four average a generator `g` with weights `a`,
`g(R) = E[(1 − a(D)) g(p) + a(D) g(x)]`; the note has `g(x) = −2^(−η x)` and `a(d) = e^(−ω d)`.

| Clause | A rule that meets only the others |
|---|---|
| a wait may be cut in two | `a(d) = 1/(1 + d)` (`onlyFails_cutWait`) |
| (L4) in the present power | `a(d) = 1`: only the end counts (`onlyFails_monoPower`) |
| (L3) common shift | `g(x) = −1/(1 + e^x)` (`onlyFails_shift`) |
| (L6) no compensation | `g(x) = x`: discounted sums of power (`onlyFails_noComp`) |
| (L5) steady state | the factor `κ = 2` on the present powerlessness (`onlyFails_steady`) |

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace WholeLow

/-- a rule fails only the clause `c` if it fails `c` and meets all others.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `R`: the rule (implicit)
* `c`: the clause (implicit)
* `hc`: the rule fails it
* `h`: the rule meets every other clause

The result is `OnlyFails R c`. -/
theorem onlyFails_of {D : Type} [AddCommMonoid D] [PartialOrder D] {R : MoveRule D}
    {c : LowClause} (hc : ¬ c.Holds R) (h : ∀ c' : LowClause, c' ≠ c → c'.Holds R) :
    OnlyFails R c := fun c' => ⟨fun h' e => hc (e ▸ h'), h c'⟩

/-! ### The two families of weights -/

/-- **The cut of a wait does not follow from the others**: the weights `1/(1 + d)`.

The result is that the rule of the note with `η = 1` and these weights fails exactly that clause. -/
theorem onlyFails_cutWait : OnlyFails (lowRule 1 fun d : ℝ => 1 / (1 + d)) .cutWait := by
  have h0 : ∀ d : ℝ, 0 ≤ d → 0 < 1 / (1 + d) := fun d hd => by positivity
  have h1 : ∀ d : ℝ, 0 ≤ d → 1 / (1 + d) ≤ 1 := fun d hd =>
    (div_le_one (by linarith)).2 (by linarith)
  have h2 : ∀ d : ℝ, 0 < d → 1 / (1 + d) < 1 := fun d hd =>
    (div_lt_one (by linarith)).2 (by linarith)
  have h3 : (fun d : ℝ => 1 / (1 + d)) 0 = 1 := by norm_num
  have h := lowRule_isGenRule (one_pos : (0 : ℝ) < 1) h0 h1
  refine onlyFails_of (fun hc => ?_) fun c hc => ?_
  · -- waits of 1 and 1 against a wait of 2
    have e : -lowOf 1 _ = -lowOf 1 _ :=
      congrArg (fun x => -lowOf 1 x) (hc 0 1 1 (-1) zero_le_one zero_le_one)
    have e1 := h.sure 0 (d := 1 + 1) (by norm_num) (-1)
    have e2 := h.sure 0 (d := 1) zero_le_one
      (valueSure (lowRule 1 fun d : ℝ => 1 / (1 + d)) 0 1 (-1))
    have e3 := h.sure 0 (d := 1) zero_le_one (-1)
    have l1 : lowOf 1 (-1) = 2 := by
      rw [lowOf]
      norm_num
    simp only [lowOf_zero, l1] at e1 e2 e3
    rw [e1, e2, e3] at e
    norm_num at e
  · cases c
    exacts [h.noTime (fun _ _ => rfl) h3, h.twoChances h3, absurd rfl hc, h.chanceBefore h3,
      h.chanceAfter h3, lowRule_shift one_pos h0 h1, h.monoLater h0,
      h.monoPower (fun _ _ => rfl) h2, h.steady,
      lowRule_noComp ⟨1, one_pos⟩ one_pos h0 h1]

/-- **(L4) in the present power does not follow from the others**: the weight 1 for the later value,
so that only the end counts.

The result is that the rule of the note with `η = 1` and these weights fails exactly that clause. -/
theorem onlyFails_monoPower : OnlyFails (lowRule 1 fun _ : ℝ => 1) .monoPower := by
  have h0 : ∀ d : ℝ, 0 ≤ d → (0 : ℝ) < 1 := fun _ _ => one_pos
  have h1 : ∀ d : ℝ, 0 ≤ d → (1 : ℝ) ≤ 1 := fun _ _ => le_rfl
  have h := lowRule_isGenRule (one_pos : (0 : ℝ) < 1) h0 h1
  refine onlyFails_of (fun hc => ?_) fun c hc => ?_
  · have e := hc 0 1 1 0 one_pos one_pos
    refine absurd ((h.mono 0).injective ?_) e.ne
    simp only [h.sure 0 (zero_le_one : (0 : ℝ) ≤ 1), h.sure 1 (zero_le_one : (0 : ℝ) ≤ 1),
      sub_self, zero_mul]
  · cases c
    exacts [h.noTime (fun _ _ => rfl) rfl, h.twoChances rfl,
      h.cutWait fun _ _ _ _ => (mul_one 1).symm, h.chanceBefore rfl, h.chanceAfter rfl,
      lowRule_shift one_pos h0 h1, h.monoLater h0, absurd rfl hc, h.steady,
      lowRule_noComp ⟨1, one_pos⟩ one_pos h0 h1]

/-! ### Two other generators -/

/-- the discount `e^(−d)`, with the facts that the rules below use.

* `d`: a number

The result is a function of the wait. -/
noncomputable def expDisc (d : ℝ) : ℝ := Real.exp (-(1 * d))

/-- the discount `e^(−d)` is one.

The result is `IsDisc expDisc`. -/
theorem isDisc_expDisc : IsDisc expDisc := isDisc_exp one_pos

/-- **(L3) does not follow from the others**: the generator `−1/(1 + e^x)`.

The result is a rule that fails exactly that clause. -/
theorem onlyFails_shift : ∃ R : MoveRule ℝ, OnlyFails R .shift := by
  have ha := isDisc_expDisc
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, ∀ x, u x = 1 / (1 + Real.exp x) := ⟨_, fun _ => rfl⟩
  have u0 : ∀ x, 0 < u x := fun x => by
    rw [hu]
    positivity
  have u1 : ∀ x, u x < 1 := fun x => by
    rw [hu, div_lt_one (by positivity)]
    linarith [Real.exp_pos x]
  have inv : ∀ {y : ℝ}, 0 < y → y < 1 → u (Real.log (1 / y - 1)) = y := fun {y} h0 h1 => by
    have : 0 < 1 / y - 1 := sub_pos.2 ((one_lt_div h0).2 h1)
    rw [hu, Real.exp_log this, add_sub_cancel, one_div_one_div]
  -- the average of the generator
  obtain ⟨y, hy⟩ : ∃ y : ℝ → Meas ℝ (ℝ × ℝ) → ℝ, ∀ p lam, y p lam = Meas.expect lam fun m =>
      (1 - expDisc m.1) * u p + expDisc m.1 * u m.2 := ⟨_, fun _ _ => rfl⟩
  have y01 : ∀ p lam, IsMoveLaw lam → 0 < y p lam ∧ y p lam < 1 := fun p lam hlam => by
    have ht : ∀ m ∈ lam.support, 0 < expDisc m.1 ∧ expDisc m.1 ≤ 1 := fun m hm =>
      ⟨ha.pos' (hlam.wait_nonneg m hm), ha.le_one (hlam.wait_nonneg m hm)⟩
    constructor
    · rw [hy]
      exact expect_pos_on hlam.prob fun m hm => add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.2 (ht m hm).2) (u0 p).le) (mul_pos (ht m hm).1 (u0 m.2))
    · have e := expect_const_add hlam.prob (-1) 1 fun m : ℝ × ℝ =>
        (1 - expDisc m.1) * u p + expDisc m.1 * u m.2
      have e1 : 0 < 1 + -1 * y p lam := by
        rw [hy, ← e]
        refine expect_pos_on hlam.prob fun m hm => ?_
        have h1 := mul_nonneg (sub_nonneg.2 (ht m hm).2) (sub_pos.2 (u1 p)).le
        have h2 := mul_pos (ht m hm).1 (sub_pos.2 (u1 m.2))
        linarith
      linarith
  obtain ⟨R, hR⟩ : ∃ R : MoveRule ℝ, ∀ p lam, R p lam = Real.log (1 / y p lam - 1) :=
    ⟨_, fun _ _ => rfl⟩
  have h : IsGenRule (fun _ x => -u x) expDisc R := by
    refine ⟨fun _ x x' hx => ?_, fun p lam hlam => ?_⟩
    · show -u x < -u x'
      rw [neg_lt_neg_iff, hu, hu]
      exact one_div_lt_one_div_of_lt (by positivity)
        (by linarith [Real.exp_lt_exp.2 hx])
    · show -u (R p lam) = _
      rw [hR, inv (y01 p lam hlam).1 (y01 p lam hlam).2, hy, ← neg_one_mul, ← smul_eq_mul,
        ← Meas.expect_smul_fun]
      refine Meas.expect_congr fun m _ => ?_
      rw [smul_eq_mul]
      ring
  refine ⟨R, onlyFails_of (fun hc => ?_) fun c hc => ?_⟩
  · -- a coin on 0 and `log 3`, shifted by `log 3`
    obtain ⟨μ, hμdef⟩ : ∃ μ : Meas ℝ ℝ, μ = (1 / 2 : ℝ) • Meas.pure 0 +
        (1 - 1 / 2 : ℝ) • Meas.pure (Real.log 3) := ⟨_, rfl⟩
    have hμ : μ.IsProb := by
      rw [hμdef]
      exact isProb_mixture (Meas.isProb_pure _) (Meas.isProb_pure _) ⟨by norm_num, by norm_num⟩
    have e := hc 0 (Real.log 3) _ (isMoveLaw_afterWait le_rfl hμ)
    rw [afterWait, Meas.map_map] at e
    have e' : valueChance R (0 + Real.log 3) (Meas.map (fun x => x + Real.log 3) μ) =
        valueChance R 0 μ + Real.log 3 := by
      rw [valueChance, afterWait, Meas.map_map]
      exact e
    have g1 : -u (valueChance R 0 μ) = _ := h.chance ha.zero 0 hμ
    have g2 : -u (valueChance R (0 + Real.log 3) (Meas.map (fun x => x + Real.log 3) μ)) = _ :=
      h.chance ha.zero _ (hμ.map _)
    have l3 : Real.exp (Real.log 3) = 3 := Real.exp_log (by norm_num)
    rw [hμdef, Meas.expect_add, Meas.expect_smul, Meas.expect_smul, Meas.expect_pure,
      Meas.expect_pure, smul_eq_mul, smul_eq_mul, hu 0, hu (Real.log 3), l3, Real.exp_zero] at g1
    rw [e', hμdef, map_mixture, map_pure, map_pure, Meas.expect_add, Meas.expect_smul,
      Meas.expect_smul, Meas.expect_pure, Meas.expect_pure, smul_eq_mul, smul_eq_mul, zero_add,
      hu (Real.log 3), hu (Real.log 3 + Real.log 3), Real.exp_add, l3, ← hμdef] at g2
    rw [← hμdef, hu] at g1
    rw [hu, Real.exp_add, l3] at g2
    have hp := Real.exp_pos (valueChance R 0 μ)
    have k1 : 1 / (1 + Real.exp (valueChance R 0 μ)) = 3 / 8 := by linarith
    have k2 : 1 / (1 + Real.exp (valueChance R 0 μ) * 3) = 7 / 40 := by linarith
    rw [div_eq_div_iff (by positivity) (by norm_num)] at k1 k2
    linarith
  · cases c
    exacts [h.noTime (fun _ _ => rfl) ha.zero, h.twoChances ha.zero, h.cutWait ha.add,
      h.chanceBefore ha.zero, h.chanceAfter ha.zero, absurd rfl hc,
      h.monoLater fun d hd => ha.pos' hd, h.monoPower (fun _ _ => rfl) ha.lt_one, h.steady, by
        -- the generator of `W(p, 1, 0)` stays away from its supremum 0
        have hc0 : 0 < expDisc 1 * u 0 := mul_pos (ha.pos 1 one_pos) (u0 0)
        have hc1 : expDisc 1 * u 0 < 1 := by
          have := mul_lt_mul'' (ha.lt_one 1 one_pos) (u1 0) (ha.pos 1 one_pos).le (u0 0).le
          linarith
        refine ⟨1, one_pos, 0, Real.log (1 / (expDisc 1 * u 0) - 1), fun p =>
          (h.mono 0).le_iff_le.1 ?_⟩
        show -u _ ≤ -u _
        have e : -u (valueSure R p 1 0) = _ := h.sure p (zero_le_one : (0 : ℝ) ≤ 1) 0
        rw [e, inv hc0 hc1]
        have := mul_nonneg (sub_pos.2 (ha.lt_one 1 one_pos)).le (u0 p).le
        linarith]

/-- **(L6) does not follow from the others**: discounted sums of power, the generator `x`.

The result is that the rule `E[(1 − e^(−D)) p + e^(−D) x]` fails exactly that clause. -/
theorem onlyFails_noComp : OnlyFails (fun p lam => Meas.expect lam fun m : ℝ × ℝ =>
    (1 - expDisc m.1) * p + expDisc m.1 * m.2) .noComp := by
  have ha := isDisc_expDisc
  have h : IsGenRule (fun _ x => x) expDisc (fun p lam => Meas.expect lam fun m : ℝ × ℝ =>
      (1 - expDisc m.1) * p + expDisc m.1 * m.2) := ⟨fun _ _ _ hx => hx, fun _ _ _ => rfl⟩
  refine onlyFails_of (fun hc => ?_) fun c hc => ?_
  · obtain ⟨d, hd, x, B, hB⟩ := hc
    have h1 : 0 < 1 - expDisc d := sub_pos.2 (ha.lt_one d hd)
    have e := hB ((B - expDisc d * x + 1) / (1 - expDisc d))
    rw [h.sure _ hd.le x, mul_div_cancel₀ _ h1.ne'] at e
    linarith
  · cases c
    exacts [h.noTime (fun _ _ => rfl) ha.zero, h.twoChances ha.zero, h.cutWait ha.add,
      h.chanceBefore ha.zero, h.chanceAfter ha.zero, fun p c lam hlam => by
        show Meas.expect (Meas.map _ lam) _ = Meas.expect lam _ + c
        have e := expect_const_add hlam.prob 1 c fun m : ℝ × ℝ =>
          (1 - expDisc m.1) * p + expDisc m.1 * m.2
        rw [one_mul, add_comm c] at e
        rw [Meas.expect_map, ← e]
        refine Meas.expect_congr fun m _ => ?_
        ring,
      h.monoLater fun d hd => ha.pos' hd, h.monoPower (fun _ _ => rfl) ha.lt_one, h.steady,
      absurd rfl hc]

/-! ### The unit -/

/-- **(L5) does not follow from the others**: the factor 2 on the present powerlessness.

The result is that the rule of the note with this factor fails exactly that clause. -/
theorem onlyFails_steady : OnlyFails (lowRuleUnit 1 2 expDisc) .steady := by
  have ha := isDisc_expDisc
  have hu := (lowAxiomsUnit_iff ⟨1, one_pos⟩ (lowRuleUnit 1 2 expDisc)).2
    ⟨1, 2, expDisc, one_pos, two_pos, ha, fun _ _ _ => rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := (axiomCut_iff _).1 hu.cut
  refine onlyFails_of (fun hc => ?_) fun c hc => ?_
  · have e := congrArg (lowOf 1) (hc 0 1 zero_le_one)
    rw [valueSure, lowRuleUnit_eq one_ne_zero two_pos, lowRule,
      lowOf_levelL one_ne_zero (lowMean_pos ha 1 _ (isMoveLaw_pure zero_le_one 0)), lowMean_pure,
      zero_add, lowOf_levelL one_ne_zero two_pos, lowOf_zero] at e
    linarith [ha.lt_one 1 one_pos]
  · cases c
    exacts [hu.noTime, h1, h2, h3, h4, hu.shift, hu.monoLater, hu.monoPower, absurd rfl hc,
      hu.noComp]

end WholeLow

end SafeAgents
