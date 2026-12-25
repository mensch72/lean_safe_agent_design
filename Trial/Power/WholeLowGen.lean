import Trial.Power.WholeLowUnit

/-!
# Trial: the ten clauses of the axioms on long-term power, and rules that average a generator

The axioms (L1) to (L6) of `WholeLowRule.lean` have ten clauses (`LowClause`): the four parts of the
cut axiom (L2) and the two parts of (L4) are counted one by one (`lowAxioms_iff_clauses`).
None of them follows from the other nine (`exists_onlyFails` in `WholeLowIndep.lean`): for each
clause there is a rule for one move that meets exactly the others (`OnlyFails`).

| Clause | A rule that meets only the others | File |
|---|---|---|
| (L1) no wait, no present power | the generator `sinh(x − p)` | `WholeLowRivalsB.lean` |
| (L2) two chances are one | half the mean, half the worst branch | `WholeLowWorstRule.lean` |
| (L2) a wait may be cut in two | the weight `1/(1 + d)` | `WholeLowRivals.lean` |
| (L2) chance before the wait | the discount of the mean wait | `WholeLowRivalsB.lean` |
| (L2) chance after the wait | exponent 1 over time, 2 over chance | `WholeLowIndep.lean` |
| (L3) common shift | the generator `−1/(1 + e^x)` | `WholeLowRivals.lean` |
| (L4) in each later value | the worst branch only | `WholeLowWorstRule.lean` |
| (L4) in the present power | the weight 1: only the end counts | `WholeLowRivals.lean` |
| (L5) steady state | the factor 2 on the present powerlessness | `WholeLowRivals.lean` |
| (L6) no compensation | the generator `x` | `WholeLowRivals.lean` |

This file has the tool for most of them, the rules that average a strictly increasing function
`g_p`, the *generator*: `g_p(R) = E[(1 − a(D)) g_p(p) + a(D) g_p(x)]` (`IsGenRule`). Which clauses
such a rule meets can be read off `g` and `a`:

* two chances, and chance before or after a wait: if `a(0) = 1`
* (L1): if also `g_p` does not depend on the present power `p`
* a wait may be cut in two: if `a` turns sums of waits into products
* (L4) in the later values: if `0 < a(d)`
* (L4) in the present power: if `a(d) < 1` for `d > 0` and `g_p` does not depend on `p`
* (L5), steady state: always

(L3) and (L6) depend on `g`; for the generator `−2^(−η x)` of the note they hold with any weights
`0 < a(d) ≤ 1` (`lowRule_shift`, `lowRule_noComp`).

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace WholeLow

/-! ### The ten clauses -/

/-- **The clauses of the axioms (L1) to (L6)**, with the parts of (L2) and (L4) one by one. -/
inductive LowClause
  /-- (L1) without a wait the present power plays no role -/
  | noTime
  /-- (L2) two chance moves without a wait are one -/
  | twoChances
  /-- (L2) a wait may be cut in two -/
  | cutWait
  /-- (L2) chance may be resolved before the wait -/
  | chanceBefore
  /-- (L2) chance may be resolved after the wait -/
  | chanceAfter
  /-- (L3) a common shift -/
  | shift
  /-- (L4) strictly increasing in each later value -/
  | monoLater
  /-- (L4) strictly increasing in the present power -/
  | monoPower
  /-- (L5) steady state -/
  | steady
  /-- (L6) no compensation -/
  | noComp
  deriving DecidableEq

variable {D : Type} [AddCommMonoid D] [PartialOrder D]

/-- **A rule meets a clause.**

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `R`: the rule
* the last argument: the clause

The result is the axiom of `WholeLowRule.lean` that the clause names. -/
def LowClause.Holds (R : MoveRule D) : LowClause → Prop
  | .noTime => AxiomNoTime R
  | .twoChances => AxiomTwoChances R
  | .cutWait => AxiomCutWait R
  | .chanceBefore => AxiomChanceBefore R
  | .chanceAfter => AxiomChanceAfter R
  | .shift => AxiomShift R
  | .monoLater => AxiomMonoLater R
  | .monoPower => AxiomMonoPower R
  | .steady => AxiomSteady R
  | .noComp => AxiomNoComp R

/-- **The rule meets every clause but this one.**

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `R`: the rule
* `c`: the clause

The result is the proposition that `R` meets a clause exactly if it is not `c`. -/
def OnlyFails (R : MoveRule D) (c : LowClause) : Prop := ∀ c' : LowClause, c'.Holds R ↔ c' ≠ c

/-- the axioms are the ten clauses.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`, `[IsOrderedAddMonoid D]`: the durations
* `R`: the rule

The result is `LowAxioms R ↔ ∀ c, LowClause.Holds R c`. -/
theorem lowAxioms_iff_clauses [IsOrderedAddMonoid D] (R : MoveRule D) :
    LowAxioms R ↔ ∀ c : LowClause, c.Holds R := by
  constructor
  · intro h c
    obtain ⟨h1, h2, h3, h4⟩ := (axiomCut_iff R).1 h.cut
    cases c
    exacts [h.noTime, h1, h2, h3, h4, h.shift, h.monoLater, h.monoPower, h.steady, h.noComp]
  · intro h
    exact ⟨h .noTime, (axiomCut_iff R).2
      ⟨h .twoChances, h .cutWait, h .chanceBefore, h .chanceAfter⟩, h .shift, h .monoLater,
      h .monoPower, h .steady, h .noComp⟩

/-! ### Rules that average a generator -/

/-- **A rule that averages the generator `g` with the weights `a`**:
`g_p(R(p, lam)) = E[(1 − a(D)) g_p(p) + a(D) g_p(x)]` on every law of a move. The generator may
depend on the present power `p`.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `g`: the generator, as a function of the present power and of a value
* `a`: the weight of the later value, as a function of the wait
* `R`: the rule

The result is a proposition, the conjunction of the fields. -/
structure IsGenRule (g : ℝ → ℝ → ℝ) (a : D → ℝ) (R : MoveRule D) : Prop where
  /-- the generator is strictly increasing in the value -/
  mono : ∀ p, StrictMono (g p)
  /-- the rule keeps the average of the generator -/
  eq : ∀ (p : ℝ) (lam : Meas ℝ (D × ℝ)), IsMoveLaw lam → g p (R p lam) =
    Meas.expect lam fun m => (1 - a m.1) * g p p + a m.1 * g p m.2

namespace IsGenRule

variable {g : ℝ → ℝ → ℝ} {a : D → ℝ} {R : MoveRule D}

/-- the generator of the value of a sure move.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `g`, `a`, `R`: the generator, the weights and the rule (implicit)
* `h`: `R` averages `g` with the weights `a`
* `p`: the present power
* `d`: the wait (implicit)
* `hd`: it is not negative
* `x`: the later value

The result is that average. -/
theorem sure (h : IsGenRule g a R) (p : ℝ) {d : D} (hd : 0 ≤ d) (x : ℝ) :
    g p (valueSure R p d x) = (1 - a d) * g p p + a d * g p x := by
  rw [valueSure, h.eq p _ (isMoveLaw_pure hd x), Meas.expect_pure]

/-- the generator of the value of a chance move without a wait.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `g`, `a`, `R`: the generator, the weights and the rule (implicit)
* `h`: `R` averages `g` with the weights `a`
* `h0`: without a wait the later value has the weight 1
* `p`: the present power
* `μ`: the law of the later value (implicit)
* `hμ`: it is a probability

The result is the expectation of `g p`. -/
theorem chance (h : IsGenRule g a R) (h0 : a 0 = 1) (p : ℝ) {μ : Meas ℝ ℝ} (hμ : μ.IsProb) :
    g p (valueChance R p μ) = μ.expect (g p) := by
  rw [valueChance, h.eq p _ (isMoveLaw_afterWait le_rfl hμ), afterWait, Meas.expect_map]
  exact Meas.expect_congr fun x _ => by simp only [h0, sub_self, zero_mul, zero_add, one_mul]

/-- (L1) holds if the later value has the weight 1 without a wait and the generator does not depend
on the present power.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `g`, `a`, `R`: the generator, the weights and the rule (implicit)
* `h`: `R` averages `g` with the weights `a`
* `hg`: the generator is the same for every present power
* `h0`: without a wait the later value has the weight 1

The result is `AxiomNoTime R`. -/
theorem noTime (h : IsGenRule g a R) (hg : ∀ p p', g p = g p') (h0 : a 0 = 1) : AxiomNoTime R :=
  fun p p' μ hμ => (h.mono p).injective (by
    rw [h.chance h0 p hμ, hg p p', h.chance h0 p' hμ])

/-- two chance moves are one if the later value has the weight 1 without a wait.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `g`, `a`, `R`: the generator, the weights and the rule (implicit)
* `h`: `R` averages `g` with the weights `a`
* `h0`: without a wait the later value has the weight 1

The result is `AxiomTwoChances R`. -/
theorem twoChances (h : IsGenRule g a R) (h0 : a 0 = 1) : AxiomTwoChances R := fun p M hM hμ =>
  (h.mono p).injective (by
    have hb : Meas.IsProb (Meas.bind M id) := hM.bind hμ
    rw [h.chance h0 p hb, h.chance h0 p (hM.map _), Meas.expect_bind, Meas.expect_map]
    exact Meas.expect_congr fun μ hμ' => (h.chance h0 p (hμ μ hμ')).symm)

/-- a wait may be cut in two if the weights are multiplicative.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`, `[IsOrderedAddMonoid D]`: the durations (implicit)
* `g`, `a`, `R`: the generator, the weights and the rule (implicit)
* `h`: `R` averages `g` with the weights `a`
* `ha`: the weight of a sum of waits is the product

The result is `AxiomCutWait R`. -/
theorem cutWait [IsOrderedAddMonoid D] (h : IsGenRule g a R)
    (ha : ∀ d d', 0 ≤ d → 0 ≤ d' → a (d + d') = a d * a d') : AxiomCutWait R :=
  fun p d d' x hd hd' => (h.mono p).injective (by
    rw [h.sure p (add_nonneg hd hd'), h.sure p hd, h.sure p hd', ha d d' hd hd']
    ring)

/-- chance may be resolved before a wait if the later value has the weight 1 without a wait.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `g`, `a`, `R`: the generator, the weights and the rule (implicit)
* `h`: `R` averages `g` with the weights `a`
* `h0`: without a wait the later value has the weight 1

The result is `AxiomChanceBefore R`. -/
theorem chanceBefore (h : IsGenRule g a R) (h0 : a 0 = 1) : AxiomChanceBefore R :=
  fun p lam hlam => (h.mono p).injective (by
    rw [h.eq p lam hlam, h.chance h0 p (hlam.prob.map _), Meas.expect_map]
    exact Meas.expect_congr fun m hm => (h.sure p (hlam.wait_nonneg m hm) m.2).symm)

/-- chance may be resolved after a wait if the later value has the weight 1 without a wait.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `g`, `a`, `R`: the generator, the weights and the rule (implicit)
* `h`: `R` averages `g` with the weights `a`
* `h0`: without a wait the later value has the weight 1

The result is `AxiomChanceAfter R`. -/
theorem chanceAfter (h : IsGenRule g a R) (h0 : a 0 = 1) : AxiomChanceAfter R :=
  fun p d μ hd hμ => (h.mono p).injective (by
    rw [h.eq p _ (isMoveLaw_afterWait hd hμ), h.sure p hd, h.chance h0 p hμ, afterWait,
      Meas.expect_map, ← expect_const_add hμ])

/-- the rule increases strictly in each later value if the weights are positive.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `g`, `a`, `R`: the generator, the weights and the rule (implicit)
* `h`: `R` averages `g` with the weights `a`
* `ha`: the weight of the later value is positive

The result is `AxiomMonoLater R`. -/
theorem monoLater (h : IsGenRule g a R) (ha : ∀ d, 0 ≤ d → 0 < a d) : AxiomMonoLater R := by
  intro p ν q d x y hq hxy hx hy
  -- the branch has a positive probability, so its wait is not negative
  have hne : (d, y) ≠ (d, x) := fun e => hxy.ne' (Prod.ext_iff.1 e).2
  have h0 : 0 ≤ ν (d, x) := by
    have e := hy.prob.1 (d, x)
    rw [Finsupp.add_apply, Finsupp.smul_apply, Meas.pure, Finsupp.single_eq_of_ne hne.symm,
      smul_zero, add_zero] at e
    exact e
  have hd : 0 ≤ d := hx.wait_nonneg (d, x) (Finsupp.mem_support_iff.2 (by
    rw [Finsupp.add_apply, Finsupp.smul_apply, Meas.pure, Finsupp.single_eq_same, smul_eq_mul,
      mul_one]
    exact (add_pos_of_nonneg_of_pos h0 hq).ne'))
  rw [← (h.mono p).lt_iff_lt, h.eq p _ hx, h.eq p _ hy]
  simp only [Meas.expect_add, Meas.expect_smul, Meas.expect_pure, smul_eq_mul]
  have h1 := mul_lt_mul_of_pos_left (h.mono p hxy) (mul_pos hq (ha d hd))
  linarith

/-- the rule increases strictly in the present power, for a positive wait, if the weights of the
later value are then below 1 and the generator does not depend on the present power.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `g`, `a`, `R`: the generator, the weights and the rule (implicit)
* `h`: `R` averages `g` with the weights `a`
* `hg`: the generator is the same for every present power
* `ha`: after a positive wait the later value has a weight below 1

The result is `AxiomMonoPower R`. -/
theorem monoPower (h : IsGenRule g a R) (hg : ∀ p p', g p = g p') (ha : ∀ d, 0 < d → a d < 1) :
    AxiomMonoPower R := by
  intro p p' d x hp hd
  have e := h.sure p' hd.le x
  rw [← hg p p'] at e
  rw [← (h.mono p).lt_iff_lt, h.sure p hd.le, e]
  have h1 := mul_lt_mul_of_pos_left (h.mono p hp) (sub_pos.2 (ha d hd))
  linarith

/-- steady state holds for every generator and all weights.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `g`, `a`, `R`: the generator, the weights and the rule (implicit)
* `h`: `R` averages `g` with the weights `a`

The result is `AxiomSteady R`. -/
theorem steady (h : IsGenRule g a R) : AxiomSteady R := fun p d hd =>
  (h.mono p).injective (by
    rw [h.sure p hd]
    ring)

end IsGenRule

/-! ### The rule of the note with any weights -/

/-- the rule of the note with weights that need not come from a discount averages the generator
`−2^(−η x)`.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `η`: the exponent (implicit)
* `hη`: it is positive
* `a`: the weights (implicit)
* `h0`, `h1`: they lie above 0 and are at most 1

The result is `IsGenRule` of that generator, `a` and `lowRule η a`. -/
theorem lowRule_isGenRule {η : ℝ} (hη : 0 < η) {a : D → ℝ} (h0 : ∀ d, 0 ≤ d → 0 < a d)
    (h1 : ∀ d, 0 ≤ d → a d ≤ 1) : IsGenRule (fun _ x => -lowOf η x) a (lowRule η a) where
  mono _ _ _ hxy := neg_lt_neg ((lowOf_lt_iff hη).2 hxy)
  eq p lam hlam := by
    have hpos : 0 < lowMean η a p lam := expect_pos_on hlam.prob fun m hm =>
      add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (h1 _ (hlam.wait_nonneg m hm)))
        (lowOf_pos η p).le) (mul_pos (h0 _ (hlam.wait_nonneg m hm)) (lowOf_pos η m.2))
    show -lowOf η (levelL η (lowMean η a p lam)) = _
    rw [lowOf_levelL hη.ne' hpos, lowMean, ← neg_one_mul, ← smul_eq_mul, ← Meas.expect_smul_fun]
    refine Meas.expect_congr fun m _ => ?_
    rw [smul_eq_mul]
    ring

/-- the rule of the note with any weights has the common shift.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `η`: the exponent (implicit)
* `hη`: it is positive
* `a`: the weights (implicit)
* `h0`, `h1`: they lie above 0 and are at most 1

The result is `AxiomShift (lowRule η a)`. -/
theorem lowRule_shift {η : ℝ} (hη : 0 < η) {a : D → ℝ} (h0 : ∀ d, 0 ≤ d → 0 < a d)
    (h1 : ∀ d, 0 ≤ d → a d ≤ 1) : AxiomShift (lowRule η a) := fun p c lam hlam => by
  have h := lowRule_isGenRule hη h0 h1
  have h' : IsMoveLaw (Meas.map (fun m : D × ℝ => (m.1, m.2 + c)) lam) :=
    hlam.map_value fun m => m.2 + c
  refine (h.mono 0).injective ?_
  have e : -lowOf η (lowRule η a p lam) = _ := h.eq p lam hlam
  have e1 : -lowOf η (lowRule η a p lam + c) = lowOf η c * -lowOf η (lowRule η a p lam) := by
    rw [lowOf_add]
    ring
  refine (h.eq _ _ h').trans (Eq.trans ?_ e1.symm)
  rw [e, Meas.expect_map, ← smul_eq_mul, ← Meas.expect_smul_fun]
  refine Meas.expect_congr fun m _ => ?_
  simp only [lowOf_add, smul_eq_mul]
  ring

/-- the rule of the note with any weights has no compensation.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `hD`: some duration is positive
* `η`: the exponent (implicit)
* `hη`: it is positive
* `a`: the weights (implicit)
* `h0`, `h1`: they lie above 0 and are at most 1

The result is `AxiomNoComp (lowRule η a)`. -/
theorem lowRule_noComp (hD : ∃ d : D, 0 < d) {η : ℝ} (hη : 0 < η) {a : D → ℝ}
    (h0 : ∀ d, 0 ≤ d → 0 < a d) (h1 : ∀ d, 0 ≤ d → a d ≤ 1) : AxiomNoComp (lowRule η a) := by
  obtain ⟨d, hd⟩ := hD
  refine ⟨d, hd, 0, levelL η (a d), fun p => not_lt.1 fun hlt => ?_⟩
  have e := (lowOf_lt_iff hη).2 hlt
  have e1 : -lowOf η (valueSure (lowRule η a) p d 0) = (1 - a d) * -lowOf η p +
      a d * -lowOf η 0 := (lowRule_isGenRule hη h0 h1).sure p hd.le 0
  rw [lowOf_levelL hη.ne' (h0 d hd.le)] at e
  rw [lowOf_zero] at e1
  linarith [mul_nonneg (sub_nonneg.2 (h1 d hd.le)) (lowOf_pos η p).le]

end WholeLow

end SafeAgents
