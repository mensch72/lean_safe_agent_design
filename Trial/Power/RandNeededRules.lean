import Trial.Power.RandNeeded
import Trial.Power.WholeLowIndep

/-!
# Trial: Axioms on a move with random time: five more that do not follow from the others

`RandNeeded.lean` has the tools and three examples. Here are five more, each a rule for one move
that meets all clauses of the list on one move but the named one:

| Left out | The rule | Theorem |
|---|---|---|
| (L1) no wait, no present power | `P + arsinh(E e^(−D) sinh(L′ − P))` | `rand_noTime_needed` |
| (L3) a common shift | averages of `2^(−x) + 4^(−x)` | `rand_shift_needed` |
| (L6) no compensation | `E[(1 − e^(−D)) P + e^(−D) L′]` | `rand_noComp_needed` |
| (L7) only the joint law counts | the discount `E e^(−D) · E e^(−2 D)` | `rand_lawOnly_needed` |
| (L5) steady state, no constant | the factor 2 on `2^(−P)` | `rand_steady_needed` |

The clauses on chance before and after a wait are in `RandNeededChance.lean`. For the first of them
`LowClause.holds_of_oneWait'` says that the other clauses, but (L3) and (L4) in the later values,
see a rule on moves with one sure wait only. It is `LowClause.holds_of_oneWait` for every kind of
duration.

**Status**: every theorem is proved in Lean, with the standard axioms only. A definition for
review: `twoLow`, a scale that serves as an example here and for groups of people.
-/

namespace SafeAgents

open MeasureTheory Set
open scoped ENNReal

namespace WholeLow

open RandTime

/-! ### A scale that is no exponential -/

/-- **The powerlessness with the exponents 1 and 2 together**, `2^(−x) + 4^(−x)` (for review). An
example only: it falls from ∞ to 0 like `2^(−η x)`, but a shift of `x` is not a factor.

* `x`: a power, in bits

The result is a positive real. -/
noncomputable def twoLow (x : ℝ) : ℝ := lowOf 1 x + lowOf 2 x

/-- it is positive.

* `x`: a power

The result is the inequality. -/
theorem twoLow_pos (x : ℝ) : 0 < twoLow x := add_pos (lowOf_pos 1 x) (lowOf_pos 2 x)

/-- it falls strictly.

The result is the property. -/
theorem twoLow_strictAnti : StrictAnti twoLow := fun _ _ h =>
  add_lt_add ((lowOf_lt_iff one_pos).2 h) ((lowOf_lt_iff two_pos).2 h)

/-- it takes every positive value.

* `hy`: `0 < y`
* `y`: the value (implicit), with `hy`: positive

The result is a power with this value. -/
theorem exists_twoLow {y : ℝ} (hy : 0 < y) : ∃ x, twoLow x = y := by
  obtain ⟨s, hs⟩ : ∃ s, s = √(1 + 4 * y) := ⟨_, rfl⟩
  have h1 : 1 < s := hs ▸ (Real.lt_sqrt zero_le_one).2 (by linarith)
  have h2 : s * s = 1 + 4 * y := hs ▸ Real.mul_self_sqrt (by linarith)
  refine ⟨levelL 1 ((s - 1) / 2), ?_⟩
  rw [twoLow, lowOf_two, lowOf_levelL one_ne_zero (by linarith)]
  linear_combination h2 / 4

/-- its values at 0, 1 and 2.

The result is the conjunction of the three equations. -/
theorem twoLow_values : twoLow 0 = 2 ∧ twoLow 1 = 3 / 4 ∧ twoLow 2 = 5 / 16 := by
  have l1 : lowOf 1 1 = 1 / 2 := by
    rw [lowOf, mul_one, Real.rpow_neg_one]
    norm_num
  have l2 : lowOf 1 2 = 1 / 4 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, lowOf_add, l1]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [twoLow, lowOf_zero, lowOf_zero]
    norm_num
  · rw [twoLow, lowOf_two, l1]
    norm_num
  · rw [twoLow, lowOf_two, l2]
    norm_num

/-- **(L3), the common shift, does not follow from the others**, for random times. The example
averages the scale `twoLow`: `g(R) = E[(1 − e^(−D)) g(P) + e^(−D) g(L′)]` with
`g(x) = 2^(−x) + 4^(−x)`.

The result is a rule that fails exactly that clause and meets (L7). -/
theorem rand_shift_needed : ∃ R : MoveRule RandTime, OnlyFails R .shift ∧ AxiomLawOnly R := by
  have ha := isDisc_disc one_pos
  obtain ⟨y, hy⟩ : ∃ y : ℝ → Meas ℝ (RandTime × ℝ) → ℝ, ∀ p lam, y p lam =
      Meas.expect lam fun m => (1 - disc 1 m.1) * twoLow p + disc 1 m.1 * twoLow m.2 :=
    ⟨_, fun _ _ => rfl⟩
  have ypos : ∀ p lam, IsMoveLaw lam → 0 < y p lam := fun p lam hlam => by
    rw [hy]
    exact expect_pos_on hlam.prob fun m _ => add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.2 (ha.le_one_rand m.1)) (twoLow_pos p).le)
      (mul_pos (ha.pos_rand m.1) (twoLow_pos m.2))
  obtain ⟨R, hR⟩ : ∃ R : MoveRule RandTime, ∀ p lam, IsMoveLaw lam → twoLow (R p lam) = y p lam :=
    ⟨fun p lam => Function.invFun twoLow (y p lam),
      fun p lam h => Function.invFun_eq (exists_twoLow (ypos p lam h))⟩
  have h : IsGenRule (fun _ x => -twoLow x) (disc 1) R := by
    refine ⟨fun _ _ _ hx => neg_lt_neg (twoLow_strictAnti hx), fun p lam hlam => ?_⟩
    show -twoLow (R p lam) = _
    rw [hR p lam hlam, hy, ← neg_one_mul, ← smul_eq_mul, ← Meas.expect_smul_fun]
    refine Meas.expect_congr fun m _ => ?_
    rw [smul_eq_mul]
    ring
  refine ⟨R, onlyFails_of (fun hc => ?_) fun c hc => ?_, lawOnly_of_kernel h
    (expFactor_kernel zero_le_one).1 (expFactor_kernel zero_le_one).2 fun _ => rfl⟩
  · -- a coin on 0 and 1, shifted by 1
    obtain ⟨v0, v1, v2⟩ := twoLow_values
    have hμ : Meas.IsProb ((1 / 2 : ℝ) • Meas.pure 0 + (1 - 1 / 2 : ℝ) • Meas.pure 1 : Meas ℝ ℝ) :=
      isProb_mixture (Meas.isProb_pure _) (Meas.isProb_pure _) ⟨by norm_num, by norm_num⟩
    obtain ⟨μ, hμdef⟩ : ∃ μ : Meas ℝ ℝ, μ = (1 / 2 : ℝ) • Meas.pure 0 +
        (1 - 1 / 2 : ℝ) • Meas.pure 1 := ⟨_, rfl⟩
    rw [← hμdef] at hμ
    have e : valueChance R (0 + 1) (Meas.map (fun x => x + 1) μ) = valueChance R 0 μ + 1 := by
      have e := hc 0 1 _ (isMoveLaw_afterWait le_rfl hμ)
      rw [afterWait, Meas.map_map] at e
      rw [valueChance, afterWait, Meas.map_map]
      exact e
    have g1 : -twoLow (valueChance R 0 μ) = _ := h.chance ha.zero 0 hμ
    have g2 : -twoLow (valueChance R (0 + 1) (Meas.map (fun x => x + 1) μ)) = _ :=
      h.chance ha.zero _ (hμ.map _)
    rw [hμdef, expect_coin, v0, v1, ← hμdef] at g1
    rw [e, Meas.expect_map, hμdef, expect_coin, ← hμdef, zero_add, v1,
      show (1 : ℝ) + 1 = 2 by norm_num, v2] at g2
    have l1 : lowOf 1 1 = 1 / 2 := by
      rw [lowOf, mul_one, Real.rpow_neg_one]
      norm_num
    obtain ⟨u, hu⟩ : ∃ u, u = lowOf 1 (valueChance R 0 μ) := ⟨_, rfl⟩
    rw [twoLow, lowOf_two, ← hu] at g1
    rw [twoLow, lowOf_two, lowOf_add, l1, ← hu] at g2
    have k1 : u = 3 / 4 := by linarith
    rw [k1] at g1
    norm_num at g1
  · cases c
    exacts [h.noTime (fun _ _ => rfl) ha.zero, h.twoChances ha.zero, h.cutWait ha.add,
      h.chanceBefore ha.zero, h.chanceAfter ha.zero, absurd rfl hc,
      h.monoLater fun d hd => ha.pos' hd, h.monoPower (fun _ _ => rfl) ha.lt_one, h.steady, by
        -- the value stays below the power whose scale is `2 E e^(−D)`
        obtain ⟨B, hB⟩ := exists_twoLow (mul_pos (ha.pos_rand (sure 1)) (twoLow_pos 0))
        refine ⟨sure 1, sure_pos one_pos, 0, B, fun p => not_lt.1 fun hlt => ?_⟩
        have e := twoLow_strictAnti hlt
        have e1 : -twoLow (valueSure R p (sure 1) 0) = _ := h.sure p (RandTime.zero_le _) 0
        rw [hB] at e
        linarith [mul_nonneg (sub_nonneg.2 (ha.le_one_rand (sure 1))) (twoLow_pos p).le]]

/-! ### The generators of the examples for sure times -/

/-- **(L6), no compensation, does not follow from the others**, for random times. The example is the
mean of the discounted powers, `E[(1 − e^(−D)) P + e^(−D) L′]`.

The result is a rule that fails exactly that clause and meets (L7). -/
theorem rand_noComp_needed : ∃ R : MoveRule RandTime, OnlyFails R .noComp ∧ AxiomLawOnly R := by
  have ha := isDisc_disc one_pos
  have h : IsGenRule (fun _ x => x) (disc 1) (fun p lam => Meas.expect lam fun m : RandTime × ℝ =>
      (1 - disc 1 m.1) * p + disc 1 m.1 * m.2) := ⟨fun _ _ _ hx => hx, fun _ _ _ => rfl⟩
  refine ⟨_, onlyFails_of (fun hc => ?_) fun c hc => ?_, lawOnly_of_kernel h
    (expFactor_kernel zero_le_one).1 (expFactor_kernel zero_le_one).2 fun _ => rfl⟩
  · obtain ⟨d, hd, x, B, hB⟩ := hc
    have h1 : 0 < 1 - disc 1 d := sub_pos.2 (ha.lt_one d hd)
    have e := hB ((B - disc 1 d * x + 1) / (1 - disc 1 d))
    rw [h.sure _ hd.le x, mul_div_cancel₀ _ h1.ne'] at e
    linarith
  · cases c
    exacts [h.noTime (fun _ _ => rfl) ha.zero, h.twoChances ha.zero, h.cutWait ha.add,
      h.chanceBefore ha.zero, h.chanceAfter ha.zero, fun p c lam hlam => by
        show Meas.expect (Meas.map _ lam) _ = Meas.expect lam _ + c
        have e := expect_const_add hlam.prob 1 c fun m : RandTime × ℝ =>
          (1 - disc 1 m.1) * p + disc 1 m.1 * m.2
        rw [one_mul, add_comm c] at e
        rw [Meas.expect_map, ← e]
        refine Meas.expect_congr fun m _ => ?_
        ring,
      h.monoLater fun d hd => ha.pos' hd, h.monoPower (fun _ _ => rfl) ha.lt_one, h.steady,
      absurd rfl hc]

/-- **(L1), without a wait the present power plays no role, does not follow from the others**, for
random times. The example averages a generator that is centred at the present power,
`P + arsinh(E e^(−D) sinh(L′ − P))`.

The result is a rule that fails exactly that clause and meets (L7). -/
theorem rand_noTime_needed : ∃ R : MoveRule RandTime, OnlyFails R .noTime ∧ AxiomLawOnly R := by
  have ha := isDisc_disc one_pos
  obtain ⟨R, hR⟩ : ∃ R : MoveRule RandTime, ∀ p lam, R p lam =
      p + Real.arsinh (Meas.expect lam fun m => disc 1 m.1 * Real.sinh (m.2 - p)) :=
    ⟨_, fun _ _ => rfl⟩
  have h : IsGenRule (fun p x => Real.sinh (x - p)) (disc 1) R := by
    refine ⟨fun p _ _ h => Real.sinh_lt_sinh.2 (sub_lt_sub_right h p), fun p lam _ => ?_⟩
    show Real.sinh (R p lam - p) = _
    rw [hR, add_sub_cancel_left, Real.sinh_arsinh]
    refine Meas.expect_congr fun m _ => ?_
    show _ = (1 - disc 1 m.1) * Real.sinh (p - p) + disc 1 m.1 * Real.sinh (m.2 - p)
    rw [sub_self, Real.sinh_zero, mul_zero, zero_add]
  have hs : ∀ p d x, valueSure R p d x = p + Real.arsinh (disc 1 d * Real.sinh (x - p)) :=
    fun p d x => by rw [valueSure, hR, Meas.expect_pure]
  refine ⟨R, onlyFails_of (fun hc => ?_) fun c hc => ?_, lawOnly_of_kernel h
    (expFactor_kernel zero_le_one).1 (expFactor_kernel zero_le_one).2 fun _ => rfl⟩
  · -- a coin on 1 and −1, at the present powers 0 and 1
    have hc : AxiomNoTime R := hc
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
    have hp : 0 < Real.sinh 1 := Real.sinh_pos_iff.2 one_pos
    have hch : 1 < Real.cosh 1 := Real.one_lt_cosh.2 one_ne_zero
    linarith [mul_lt_mul_of_pos_left hch hp]
  · cases c with
    | noTime => exact absurd rfl hc
    | twoChances => exact h.twoChances ha.zero
    | cutWait => exact h.cutWait ha.add
    | chanceBefore => exact h.chanceBefore ha.zero
    | chanceAfter => exact h.chanceAfter ha.zero
    | shift =>
      intro p c lam _
      rw [hR, hR, Meas.expect_map]
      simp only [add_sub_add_right_eq_sub]
      ring
    | monoLater => exact h.monoLater fun d hd => ha.pos' hd
    | monoPower =>
      intro p p' d x hp hd
      rw [hs, hs]
      have e := strictMono_sub_arsinh (ha.pos d hd) (ha.lt_one d hd)
        (sub_lt_sub_left hp x : x - p' < x - p)
      simp only at e
      linarith
    | steady => exact h.steady
    | noComp =>
      refine ⟨sure 1, sure_pos one_pos, 0, 1, fun p => ?_⟩
      have e : Real.arsinh (disc 1 (sure 1) * Real.sinh (0 - p)) ≤ 1 - p := by
        rw [← Real.arsinh_sinh (1 - p), Real.arsinh_le_arsinh, disc_sure _ zero_le_one, expFactor,
          mul_one, Real.sinh_eq, Real.sinh_eq, mul_div_assoc', mul_sub, ← Real.exp_add,
          ← Real.exp_add]
        have e1 : Real.exp (-1 + (0 - p)) ≤ Real.exp (1 - p) := Real.exp_le_exp.2 (by linarith)
        have e2 : -1 + -(0 - p) = -(1 - p) := by ring
        rw [e2]
        linarith
      rw [hs]
      linarith

/-! ### The description in branches, and the unit -/

/-- **(L7) does not follow from the others**: with the discount `E e^(−D) · E e^(−2 D)` it matters
whether a random time is described as a whole or in two branches.

The result is a rule that meets all ten clauses and not (L7). -/
theorem rand_lawOnly_needed : ∃ R : MoveRule RandTime, LowAxioms R ∧ ¬ AxiomLawOnly R := by
  have ha : IsDisc fun d : RandTime => disc 1 d * disc 2 d := by
    have a1 := isDisc_disc one_pos
    have a2 := isDisc_disc two_pos
    refine ⟨by rw [a1.zero, a2.zero, one_mul], fun d d' _ _ => ?_,
      fun d hd => mul_pos (a1.pos d hd) (a2.pos d hd), fun d hd => ?_⟩
    · show disc 1 (d + d') * disc 2 (d + d') = _
      rw [disc_add, disc_add]
      ring
    · exact (mul_le_of_le_one_right (a1.pos d hd).le (disc_mem zero_le_two d).2).trans_lt
        (a1.lt_one d hd)
  have hR := lowRule_axioms ⟨sure 1, sure_pos one_pos⟩ one_pos ha fun _ _ _ => rfl
  refine ⟨_, hR, fun h => ?_⟩
  obtain ⟨d, hd⟩ := exists_isMix (w := 1 / 2) (by norm_num) (by norm_num) 0 (sure 1)
  have hg := lowRule_isGenRule (one_pos : (0 : ℝ) < 1) (a := fun d => disc 1 d * disc 2 d)
    (fun d hd => ha.pos' hd) fun d hd => ha.le_one hd
  have m1 : IsMoveLaw (Meas.pure (d, (-1 : ℝ))) := isMoveLaw_pure (RandTime.zero_le d) _
  have m2 : IsMoveLaw ((1 / 2 : ℝ) • Meas.pure ((0 : RandTime), (-1 : ℝ)) +
      (1 - 1 / 2 : ℝ) • Meas.pure (sure 1, (-1 : ℝ))) :=
    ⟨isProb_mixture (Meas.isProb_pure _) (Meas.isProb_pure _) ⟨by norm_num, by norm_num⟩,
      fun m _ => RandTime.zero_le _⟩
  have e := congrArg (fun x => -lowOf 1 x) (h 0 _ _ m1 m2 (timeLaw_mix (by norm_num) (by norm_num)
    hd (-1)))
  have e1 := hg.eq 0 _ m1
  have e2 := hg.eq 0 _ m2
  beta_reduce at e e1 e2
  rw [e1, e2, Meas.expect_pure, expect_coin] at e
  obtain ⟨q, hq⟩ : ∃ q, q = disc 1 (sure 1) := ⟨_, rfl⟩
  have q2 : disc 2 (sure 1) = q * q := by
    rw [hq, disc_sure _ zero_le_one, disc_sure _ zero_le_one, expFactor, expFactor, ← Real.exp_add]
    norm_num
  have z1 : disc 1 0 = 1 := (isDisc_disc one_pos).zero
  have z2 : disc 2 0 = 1 := (isDisc_disc two_pos).zero
  simp only [isAffine_disc zero_le_one (1 / 2) d 0 (sure 1) (by norm_num) (by norm_num) hd,
    isAffine_disc zero_le_two (1 / 2) d 0 (sure 1) (by norm_num) (by norm_num) hd, z1, z2, q2,
    ← hq, lowOf_zero, lowOf_one_neg_one] at e
  have q0 : 0 < q := hq ▸ (disc_mem zero_le_one _).1
  have q1 : q < 1 := hq ▸ disc_lt_one one_pos (sure_pos one_pos)
  have : (1 - q) * ((1 - q) * (1 + q)) = 0 := by linear_combination 4 * e
  exact (mul_pos (sub_pos.2 q1) (mul_pos (sub_pos.2 q1) (by linarith))).ne' this

/-- **The steady state without a constant, (L5), does not follow from the others**, for random
times: the rule of the note with the factor 2 on the present powerlessness. (With a constant, as in
the list `LowAxiomsUnit`, it does follow: `RandNeededSteady.lean`.)

The result is a rule that fails exactly that clause and meets (L7). -/
theorem rand_steady_needed : ∃ R : MoveRule RandTime, OnlyFails R .steady ∧ AxiomLawOnly R := by
  have ha := isDisc_disc one_pos
  have hu := (lowAxiomsUnit_iff ⟨sure 1, sure_pos one_pos⟩ (lowRuleUnit 1 2 (disc 1))).2
    ⟨1, 2, disc 1, one_pos, two_pos, ha, fun _ _ _ => rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := (axiomCut_iff _).1 hu.cut
  refine ⟨lowRuleUnit 1 2 (disc 1), onlyFails_of (fun hc => ?_) fun c hc => ?_,
    lawOnly_lowRuleUnit zero_le_one⟩
  · have l : (0 : RandTime) ≤ sure 1 := RandTime.zero_le _
    have e := congrArg (lowOf 1) (hc 0 (sure 1) l)
    rw [valueSure, lowRuleUnit_eq one_ne_zero two_pos, lowRule,
      lowOf_levelL one_ne_zero (lowMean_pos ha 1 _ (isMoveLaw_pure l 0)), lowMean_pure,
      zero_add, lowOf_levelL one_ne_zero two_pos, lowOf_zero] at e
    linarith [ha.lt_one (sure 1) (sure_pos one_pos)]
  · cases c
    exacts [hu.noTime, h1, h2, h3, h4, hu.shift, hu.monoLater, hu.monoPower, absurd rfl hc,
      hu.noComp]

/-! ### Clauses that see moves with one sure wait only -/

/-- **Seven clauses speak only about moves with one sure wait**, for every kind of duration.

* `h1`, `h2`, `h3`: `c ≠ WholeLow.LowClause.chanceBefore`; `c ≠ WholeLow.LowClause.shift`; `c ≠
  WholeLow.LowClause.monoLater`
* `h`: `∀ (p : ℝ) (d : D) (μ : Meas ℝ ℝ), 0 ≤ d → μ.IsProb → R p (WholeLow.afterWait d μ) = R' p
  (WholeLow.afterWait d μ)`
* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`, `[IsOrderedAddMonoid D]`: the durations (implicit)
* `R`, `R'`: two rules (implicit), with `h`: they agree on moves with one sure wait
* `c`: the clause (implicit), with `h1`, `h2`, `h3`: it is not chance before the wait, not (L3) and
  not (L4) in the later values
* `h'`: `R'` meets it

The result is that `R` meets it. -/
theorem LowClause.holds_of_oneWait' {D : Type} [AddCommMonoid D] [PartialOrder D]
    [IsOrderedAddMonoid D] {R R' : MoveRule D}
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
    have e : Meas.map (valueChance R p) M = Meas.map (valueChance R' p) M :=
      map_congr fun μ hμ' => hv p μ (hμ μ hμ')
    have hb : Meas.IsProb (Meas.bind M id) := hM.bind hμ
    rw [hv p _ hb, hv p _ (hM.map _), e]
    exact h' p M hM hμ
  | chanceAfter =>
    intro p d μ hd hμ
    rw [h p d μ hd hμ, hv p μ hμ, hs p d _ hd]
    exact h' p d μ hd hμ
  | cutWait =>
    intro p d d' x hd hd'
    rw [hs p _ x (add_nonneg hd hd'), hs p d' x hd', hs p d _ hd]
    exact h' p d d' x hd hd'
  | monoPower =>
    intro p p' d x hp hd
    rw [hs p d x hd.le, hs p' d x hd.le]
    exact h' p p' d x hp hd
  | steady =>
    intro p d hd
    rw [hs p d p hd]
    exact h' p d hd
  | noComp =>
    obtain ⟨d, hd, x, B, hB⟩ := h'
    exact ⟨d, hd, x, B, fun p => by
      rw [hs p d x hd.le]
      exact hB p⟩

end WholeLow

end SafeAgents
