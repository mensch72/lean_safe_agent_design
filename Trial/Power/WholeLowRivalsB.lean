import Trial.Power.WholeLowWorstRule

/-!
# Trial: two more clauses on long-term power that do not follow from the others

| Clause of `WholeLowGen.lean` | A rule that meets only the others |
|---|---|
| (L1) without a wait the present power plays no role | `arsinhRule` (`onlyFails_noTime`) |
| (L2) chance may be resolved before the wait | `meanWaitRule` (`onlyFails_chanceBefore`) |

* `arsinhRule`: `p + arsinh(E e^(−D) sinh(x − p))`. It averages a generator that is centred at the
  present power, so for each present power by itself it looks like a rule with a fixed generator.
* `meanWaitRule`: the rule of the note with the discount `e^(−E D)` of the mean wait.

Two lemmas say which clauses see little of a rule: four of them see its values of sure moves only
(`LowClause.holds_of_sure`), and seven see moves with one sure wait only
(`LowClause.holds_of_oneWait`).

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace WholeLow

/-- the expectation at a coin.

* `α`: the outcomes (implicit)
* `q`: the weight of the first outcome
* `x`, `y`: the two outcomes
* `f`: the function

The result is `q f(x) + (1 − q) f(y)`. -/
theorem expect_coin {α : Type} (q : ℝ) (x y : α) (f : α → ℝ) :
    Meas.expect (q • Meas.pure x + (1 - q) • Meas.pure y : Meas ℝ α) f =
      q * f x + (1 - q) * f y := by
  rw [Meas.expect_add, Meas.expect_smul, Meas.expect_smul, Meas.expect_pure, Meas.expect_pure,
    smul_eq_mul, smul_eq_mul]

/-- the expectation of a constant under a probability.

* `α`: the outcomes (implicit)
* `d`: the law (implicit)
* `hd`: it is a probability
* `r`: the constant

The result is `E r = r`. -/
theorem expect_const_prob {α : Type} {d : Meas ℝ α} (hd : Meas.IsProb d) (r : ℝ) :
    (Meas.expect d fun _ => r) = r := by
  rw [expect_const, hd.2, one_mul]

/-! ### Clauses that see sure moves only, or moves with one sure wait only -/

/-- **Four clauses speak about sure moves only**, so rules with the same value of sure moves meet
the same of them.

* `R`, `R'`: two rules (implicit)
* `h`: they agree on sure moves
* `c`: the clause (implicit)
* `hc`: it is the cut of a wait, (L4) in the present power, (L5) or (L6)
* `h'`: `R'` meets it

The result is that `R` meets it. -/
theorem LowClause.holds_of_sure {R R' : MoveRule ℝ}
    (h : ∀ p d x, 0 ≤ d → valueSure R p d x = valueSure R' p d x) {c : LowClause}
    (hc : c = .cutWait ∨ c = .monoPower ∨ c = .steady ∨ c = .noComp) (h' : c.Holds R') :
    c.Holds R := by
  rcases hc with rfl | rfl | rfl | rfl
  · intro p d d' x hd hd'
    rw [h p _ x (add_nonneg hd hd'), h p d' x hd', h p d _ hd]
    exact h' p d d' x hd hd'
  · intro p p' d x hp hd
    rw [h p d x hd.le, h p' d x hd.le]
    exact h' p p' d x hp hd
  · intro p d hd
    rw [h p d p hd]
    exact h' p d hd
  · obtain ⟨d, hd, x, B, hB⟩ := h'
    exact ⟨d, hd, x, B, fun p => by
      rw [h p d x hd.le]
      exact hB p⟩

/-- **Seven clauses speak only about moves with one sure wait**, so rules that agree there meet the
same of them.

* `R`, `R'`: two rules (implicit)
* `h`: they agree on moves with one sure wait
* `c`: the clause (implicit)
* `h1`, `h2`, `h3`: it is not chance before the wait, not (L3) and not (L4) in the later values
* `h'`: `R'` meets it

The result is that `R` meets it. -/
theorem LowClause.holds_of_oneWait {R R' : MoveRule ℝ}
    (h : ∀ p d μ, 0 ≤ d → Meas.IsProb μ → R p (afterWait d μ) = R' p (afterWait d μ))
    {c : LowClause} (h1 : c ≠ .chanceBefore) (h2 : c ≠ .shift) (h3 : c ≠ .monoLater)
    (h' : c.Holds R') : c.Holds R := by
  have hs : ∀ p d x, 0 ≤ d → valueSure R p d x = valueSure R' p d x := fun p d x hd => by
    have e := h p d (Meas.pure x) hd (Meas.isProb_pure x)
    rwa [afterWait, map_pure] at e
  have hv : ∀ p μ, Meas.IsProb μ → valueChance R p μ = valueChance R' p μ := fun p μ hμ =>
    h p 0 μ le_rfl hμ
  cases c with
  | chanceBefore => exact absurd rfl h1
  | shift => exact absurd rfl h2
  | monoLater => exact absurd rfl h3
  | noTime =>
    intro p p' μ hμ
    rw [hv p μ hμ, hv p' μ hμ]
    exact h' p p' μ hμ
  | twoChances =>
    intro p M hM hμ
    have hb : Meas.IsProb (Meas.bind M id) := hM.bind hμ
    have e : Meas.map (valueChance R p) M = Meas.map (valueChance R' p) M :=
      map_congr fun μ hμ' => hv p μ (hμ μ hμ')
    rw [hv p _ hb, hv p _ (hM.map _), e]
    exact h' p M hM hμ
  | chanceAfter =>
    intro p d μ hd hμ
    rw [h p d μ hd hμ, hv p μ hμ, hs p d _ hd]
    exact h' p d μ hd hμ
  | cutWait => exact LowClause.holds_of_sure hs (Or.inl rfl) h'
  | monoPower => exact LowClause.holds_of_sure hs (Or.inr (Or.inl rfl)) h'
  | steady => exact LowClause.holds_of_sure hs (Or.inr (Or.inr (Or.inl rfl))) h'
  | noComp => exact LowClause.holds_of_sure hs (Or.inr (Or.inr (Or.inr rfl))) h'

/-- the rule of the note with `η = 1` and `ω = 1` meets every clause.

* `c`: the clause

The result is `LowClause.Holds (lowRule 1 expDisc) c`. -/
theorem noteRule_holds (c : LowClause) : c.Holds (lowRule 1 expDisc) :=
  (lowAxioms_iff_clauses _).1
    (lowRule_axioms ⟨1, one_pos⟩ one_pos isDisc_expDisc fun _ _ _ => rfl) c

/-- the powerlessness of a sure move under the rule of the note with `η = 1` and `ω = 1`.

* `p`: the present power
* `d`: the wait (implicit)
* `hd`: it is not negative
* `x`: the later value

The result is that equation. -/
theorem lowOf_note_sure (p : ℝ) {d : ℝ} (hd : 0 ≤ d) (x : ℝ) :
    lowOf 1 (valueSure (lowRule 1 expDisc) p d x) =
      (1 - expDisc d) * lowOf 1 p + expDisc d * lowOf 1 x := by
  rw [valueSure, lowRule, lowOf_levelL one_ne_zero
    (lowMean_pos isDisc_expDisc 1 p (isMoveLaw_pure hd x)), lowMean_pure]

/-! ### (L1): a generator that depends on the present power -/

/-- **A rule that averages `sinh(x − p)`**: the generator is centred at the present power.

* `p`: the present power
* `lam`: the law of the wait and the later value

The result is `p + arsinh(E e^(−D) sinh(x − p))`. -/
noncomputable def arsinhRule : MoveRule ℝ := fun p lam =>
  p + Real.arsinh (Meas.expect lam fun m => expDisc m.1 * Real.sinh (m.2 - p))

/-- the rule averages that generator.

The result is `IsGenRule` of it. -/
theorem arsinhRule_isGenRule :
    IsGenRule (fun p x => Real.sinh (x - p)) expDisc arsinhRule where
  mono p _ _ h := Real.sinh_lt_sinh.2 (sub_lt_sub_right h p)
  eq p lam _ := by
    show Real.sinh (p + Real.arsinh _ - p) = _
    rw [add_sub_cancel_left, Real.sinh_arsinh]
    refine Meas.expect_congr fun m _ => ?_
    show _ = (1 - expDisc m.1) * Real.sinh (p - p) + expDisc m.1 * Real.sinh (m.2 - p)
    rw [sub_self, Real.sinh_zero, mul_zero, zero_add]

/-- a factor below 1 inside `sinh` moves a number less than the number itself moves.

* `a`: the factor (implicit)
* `h0`, `h1`: it lies strictly between 0 and 1

The result is that `u − arsinh(a sinh u)` increases strictly in `u`. -/
theorem strictMono_sub_arsinh {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    StrictMono fun u : ℝ => u - Real.arsinh (a * Real.sinh u) := by
  refine strictMono_of_deriv_pos fun u => ?_
  have h : HasDerivAt (fun u : ℝ => u - Real.arsinh (a * Real.sinh u))
      (1 - (√(1 + (a * Real.sinh u) ^ 2))⁻¹ • (a * Real.cosh u)) u :=
    (hasDerivAt_id u).sub ((Real.hasDerivAt_sinh u).const_mul a).arsinh
  rw [h.deriv, smul_eq_mul, sub_pos, inv_mul_lt_iff₀ (by positivity), mul_one]
  refine Real.lt_sqrt_of_sq_lt ?_
  have e : a ^ 2 < 1 := (sq_lt_one_iff₀ h0.le).2 h1
  rw [mul_pow, mul_pow, Real.cosh_sq]
  linarith

/-- the value of a sure move.

* `p`: the present power
* `d`: the wait
* `x`: the later value

The result is `p + arsinh(e^(−d) sinh(x − p))`. -/
theorem arsinhRule_sure (p d x : ℝ) : valueSure arsinhRule p d x =
    p + Real.arsinh (expDisc d * Real.sinh (x - p)) := by
  rw [valueSure, arsinhRule, Meas.expect_pure]

/-- **(L1) does not follow from the others**: a generator centred at the present power.

The result is that `arsinhRule` fails exactly that clause. -/
theorem onlyFails_noTime : OnlyFails arsinhRule .noTime := by
  have ha := isDisc_expDisc
  have h := arsinhRule_isGenRule
  refine onlyFails_of (fun hc => ?_) fun c hc => ?_
  · -- a coin on 1 and −1, at the present powers 0 and 1
    have hc : AxiomNoTime arsinhRule := hc
    have hμ : Meas.IsProb ((1 / 2 : ℝ) • Meas.pure 1 + (1 - 1 / 2 : ℝ) • Meas.pure (-1) :
        Meas ℝ ℝ) :=
      isProb_mixture (Meas.isProb_pure _) (Meas.isProb_pure _) ⟨by norm_num, by norm_num⟩
    have e0 := (h.chance ha.zero 0 hμ).trans (expect_coin _ _ _ _)
    have e1 := (h.chance ha.zero 1 hμ).trans (expect_coin _ _ _ _)
    simp only [sub_zero, Real.sinh_neg] at e0
    have v0 := Real.sinh_eq_zero.1 (e0.trans (by ring))
    rw [hc 1 0 _ hμ, v0] at e1
    have e2 : Real.sinh (-1 - 1) = -(2 * Real.sinh 1 * Real.cosh 1) := by
      rw [← Real.sinh_two_mul, ← Real.sinh_neg]
      norm_num
    simp only [zero_sub, sub_self, Real.sinh_zero, Real.sinh_neg, e2] at e1
    have hs : 0 < Real.sinh 1 := Real.sinh_pos_iff.2 one_pos
    have hch : 1 < Real.cosh 1 := Real.one_lt_cosh.2 one_ne_zero
    linarith [mul_lt_mul_of_pos_left hch hs]
  · cases c with
    | noTime => exact absurd rfl hc
    | twoChances => exact h.twoChances ha.zero
    | cutWait => exact h.cutWait ha.add
    | chanceBefore => exact h.chanceBefore ha.zero
    | chanceAfter => exact h.chanceAfter ha.zero
    | shift =>
      intro p c lam _
      show p + c + Real.arsinh (Meas.expect (Meas.map _ lam) _) = p + Real.arsinh _ + c
      rw [Meas.expect_map]
      simp only [add_sub_add_right_eq_sub]
      ring
    | monoLater => exact h.monoLater fun d hd => ha.pos' hd
    | monoPower =>
      intro p p' d x hp hd
      rw [arsinhRule_sure, arsinhRule_sure]
      have e := strictMono_sub_arsinh (ha.pos d hd) (ha.lt_one d hd)
        (sub_lt_sub_left hp x : x - p' < x - p)
      simp only at e
      linarith
    | steady => exact h.steady
    | noComp =>
      refine ⟨1, one_pos, 0, 1, fun p => ?_⟩
      have e : Real.arsinh (expDisc 1 * Real.sinh (0 - p)) ≤ 1 - p := by
        rw [← Real.arsinh_sinh (1 - p), Real.arsinh_le_arsinh, expDisc, mul_one, Real.sinh_eq,
          Real.sinh_eq, mul_div_assoc', mul_sub, ← Real.exp_add, ← Real.exp_add]
        have e1 : Real.exp (-1 + (0 - p)) ≤ Real.exp (1 - p) := Real.exp_le_exp.2 (by linarith)
        have e2 : -1 + -(0 - p) = -(1 - p) := by ring
        rw [e2]
        linarith
      rw [arsinhRule_sure]
      linarith

/-! ### Chance before the wait: the discount of the mean wait -/

/-- the expected wait of a move.

* `lam`: the law of the wait and the later value

The result is `E D`. -/
noncomputable def meanWait (lam : Meas ℝ (ℝ × ℝ)) : ℝ := Meas.expect lam fun m => m.1

/-- **The rule of the note with the discount of the mean wait**: `e^(−E D)` for `e^(−D)`.

* `p`: the present power
* `lam`: the law of the wait and the later value

The result is `−log₂((1 − e^(−E D)) 2^(−p) + e^(−E D) E 2^(−x))`. -/
noncomputable def meanWaitRule : MoveRule ℝ := fun p lam =>
  levelL 1 ((1 - expDisc (meanWait lam)) * lowOf 1 p +
    expDisc (meanWait lam) * Meas.expect lam fun m => lowOf 1 m.2)

/-- the powerlessness of the rule with the mean wait.

* `p`: the present power
* `lam`: the law (implicit)
* `hlam`: it is the law of a move

The result is that equation. -/
theorem lowOf_meanWaitRule (p : ℝ) {lam : Meas ℝ (ℝ × ℝ)} (hlam : IsMoveLaw lam) :
    lowOf 1 (meanWaitRule p lam) = (1 - expDisc (meanWait lam)) * lowOf 1 p +
      expDisc (meanWait lam) * Meas.expect lam fun m => lowOf 1 m.2 := by
  have hd : 0 ≤ meanWait lam :=
    Finset.sum_nonneg fun m hm => mul_nonneg (hlam.prob.1 m) (hlam.wait_nonneg m hm)
  exact lowOf_levelL one_ne_zero (add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.2 (isDisc_expDisc.le_one hd)) (lowOf_pos 1 p).le)
    (mul_pos (isDisc_expDisc.pos' hd) (expect_pos_on hlam.prob fun m _ => lowOf_pos 1 m.2)))

/-- with one sure wait it is the rule of the note.

* `p`: the present power
* `d`: the wait
* `μ`: the law of the later value (implicit)
* `hμ`: it is a probability

The result is that the two rules agree there. -/
theorem meanWaitRule_oneWait (p d : ℝ) {μ : Meas ℝ ℝ} (hμ : μ.IsProb) :
    meanWaitRule p (afterWait d μ) = lowRule 1 expDisc p (afterWait d μ) := by
  have e : meanWait (afterWait d μ) = d := by
    rw [meanWait, afterWait, Meas.expect_map]
    exact expect_const_prob hμ d
  rw [meanWaitRule, lowRule, e, lowMean, afterWait, Meas.expect_map, Meas.expect_map]
  exact congrArg (levelL 1) (expect_const_add hμ (expDisc d) ((1 - expDisc d) * lowOf 1 p)
    (lowOf 1)).symm

/-- **The clause on chance before the wait does not follow from the others**: the discount of the
mean wait.

The result is that `meanWaitRule` fails exactly that clause. -/
theorem onlyFails_chanceBefore : OnlyFails meanWaitRule .chanceBefore := by
  have ha := isDisc_expDisc
  have hone : ∀ p d μ, 0 ≤ d → Meas.IsProb μ → meanWaitRule p (afterWait d μ) =
      lowRule 1 expDisc p (afterWait d μ) := fun p d μ _ hμ => meanWaitRule_oneWait p d hμ
  refine onlyFails_of (fun hc => ?_) fun c hc => ?_
  · -- a coin between a wait of 0 to the value 0 and a wait of 1 to the value 1
    have hc : AxiomChanceBefore meanWaitRule := hc
    have hl : IsMoveLaw ((1 / 2 : ℝ) • Meas.pure ((0 : ℝ), (0 : ℝ)) +
        (1 - 1 / 2 : ℝ) • Meas.pure ((1 : ℝ), (1 : ℝ))) :=
      ⟨isProb_mixture (Meas.isProb_pure _) (Meas.isProb_pure _) ⟨by norm_num, by norm_num⟩,
        fun m hm => by
          rcases eq_or_eq_of_mem_support hm with rfl | rfl
          exacts [le_rfl, zero_le_one]⟩
    have l1 : lowOf 1 1 = 1 / 2 := by
      rw [lowOf, mul_one, Real.rpow_neg_one]
      norm_num
    have sure : ∀ d x, 0 ≤ d → lowOf 1 (valueSure meanWaitRule 0 d x) =
        (1 - expDisc d) * lowOf 1 0 + expDisc d * lowOf 1 x := fun d x hd => by
      have e := meanWaitRule_oneWait 0 d (Meas.isProb_pure x)
      rw [afterWait, map_pure] at e
      rw [valueSure, e]
      exact lowOf_note_sure 0 hd x
    have e := congrArg (lowOf 1) (hc 0 _ hl)
    have hp := hl.prob.map fun m : ℝ × ℝ => valueSure meanWaitRule 0 m.1 m.2
    have hw : meanWait (afterWait 0 (Meas.map (fun m : ℝ × ℝ => valueSure meanWaitRule 0 m.1 m.2)
        ((1 / 2 : ℝ) • Meas.pure ((0 : ℝ), (0 : ℝ)) +
          (1 - 1 / 2 : ℝ) • Meas.pure ((1 : ℝ), (1 : ℝ))))) = 0 := by
      rw [meanWait, afterWait, Meas.expect_map]
      exact expect_const_prob hp 0
    rw [valueChance, lowOf_meanWaitRule 0 hl, lowOf_meanWaitRule 0 (isMoveLaw_afterWait le_rfl hp),
      hw, meanWait, expect_coin, expect_coin, afterWait, Meas.expect_map, Meas.expect_map,
      expect_coin, sure 0 0 le_rfl, sure 1 1 zero_le_one, ha.zero, lowOf_zero, l1] at e
    have e2 : expDisc 1 = expDisc (1 / 2 * 0 + (1 - 1 / 2) * 1) *
        expDisc (1 / 2 * 0 + (1 - 1 / 2) * 1) := by
      rw [← ha.add _ _ (by norm_num) (by norm_num)]
      norm_num
    have h0 := ha.pos (1 / 2 * 0 + (1 - 1 / 2) * 1) (by norm_num)
    have h1 := ha.lt_one (1 / 2 * 0 + (1 - 1 / 2) * 1) (by norm_num)
    rw [e2] at e
    nlinarith
  · by_cases h2 : c = .shift
    · rw [h2]
      intro p c lam hlam
      refine lowOf_inj one_ne_zero ?_
      have hw : meanWait (Meas.map (fun m : ℝ × ℝ => (m.1, m.2 + c)) lam) = meanWait lam := by
        rw [meanWait, meanWait, Meas.expect_map]
      have e : (Meas.expect lam fun m : ℝ × ℝ => lowOf 1 (m.2 + c)) =
          (Meas.expect lam fun m => lowOf 1 m.2) * lowOf 1 c := by
        have e := expect_const_add hlam.prob (lowOf 1 c) 0 fun m : ℝ × ℝ => lowOf 1 m.2
        rw [zero_add, mul_comm] at e
        rw [← e]
        refine Meas.expect_congr fun m _ => ?_
        rw [lowOf_add]
        ring
      rw [lowOf_add, lowOf_meanWaitRule p hlam, lowOf_meanWaitRule _
        (hlam.map_value fun m => m.2 + c), hw, Meas.expect_map, lowOf_add, e]
      ring
    · by_cases h3 : c = .monoLater
      · rw [h3]
        intro p ν q d x y hq hxy hx hy
        have hw : meanWait (ν + q • Meas.pure (d, y)) = meanWait (ν + q • Meas.pure (d, x)) := by
          simp only [meanWait, Meas.expect_add, Meas.expect_smul, Meas.expect_pure]
        have hd : 0 ≤ meanWait (ν + q • Meas.pure (d, x)) :=
          Finset.sum_nonneg fun m hm => mul_nonneg (hx.prob.1 m) (hx.wait_nonneg m hm)
        rw [← lowOf_lt_iff one_pos, lowOf_meanWaitRule p hx, lowOf_meanWaitRule p hy, hw]
        refine add_lt_add_right (mul_lt_mul_of_pos_left ?_ (ha.pos' hd)) _
        simp only [Meas.expect_add, Meas.expect_smul, Meas.expect_pure, smul_eq_mul]
        linarith [mul_lt_mul_of_pos_left ((lowOf_lt_iff one_pos).2 hxy) hq]
      · exact LowClause.holds_of_oneWait hone hc h2 h3 (noteRule_holds c)

end WholeLow

end SafeAgents
