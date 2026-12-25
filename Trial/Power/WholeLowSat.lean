import SafeAgents.Power.Axioms.LemmaMD
import Trial.Power.WholeLowCore

/-!
# Trial: the axioms on long-term power hold exactly for the rules of the note

For the definitions of `WholeLowRule.lean`.

* `lowRule_axioms`: the rule `L = −(1/η) log₂ E[(1 − a(D)) 2^(−η P) + a(D) 2^(−η L′)]` meets
  (L1) to (L6), for every `η > 0` and every discount `a`.
* **`lowAxioms_iff`**: a rule for one move meets (L1) to (L6) if and only if it is such a rule on
  every law of a move.
* `lowRule_unique`: the exponent `η` and the discount `a` (at waits that are not negative) are
  determined by the rule.
* **Durations.** `isDisc_real`: for real waits a discount is `γ^d` with `0 < γ < 1`; no continuity
  in the wait is asked. `isDisc_nat`: for ticks it is `γ^n`. `isDisc_exp`: `e^(−ω d)` is one
  for every rate `ω > 0`, and `lowAxioms_iff_real` states the equivalence with these discounts.

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace WholeLow

/-! ### Expectations -/

/-- the expectation of a function that is positive on the support is positive.

* `α`: the outcomes (implicit)
* `d`: the law (implicit)
* `hd`: it is a probability
* `f`: the function (implicit)
* `hf`: it is positive on the support

The result is `0 < d.expect f`. -/
theorem expect_pos_on {α : Type} {d : Meas ℝ α} (hd : Meas.IsProb d) {f : α → ℝ}
    (hf : ∀ a ∈ d.support, 0 < f a) : 0 < Meas.expect d f := by
  have hne : d.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h1 := hd.2
    rw [Meas.mass, Finsupp.sum, h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  exact Finset.sum_pos (fun x hx => mul_pos (lt_of_le_of_ne (hd.1 x)
    (Finsupp.mem_support_iff.1 hx).symm) (hf x hx)) hne

/-- the expectation of an affine function of `f` under a probability.

* `α`: the outcomes (implicit)
* `d`: the law (implicit)
* `hd`: it is a probability
* `A`, `B`: the coefficients
* `f`: the function

The result is `E (B + A f) = B + A E f`. -/
theorem expect_const_add {α : Type} {d : Meas ℝ α} (hd : Meas.IsProb d) (A B : ℝ) (f : α → ℝ) :
    (Meas.expect d fun x => B + A * f x) = B + A * Meas.expect d f := by
  have e1 := Meas.expect_smul_fun (V := ℝ) d B (fun _ : α => (1 : ℝ))
  have e2 := Meas.expect_smul_fun (V := ℝ) d A f
  rw [← Meas.mass_eq_expect, hd.2] at e1
  simp only [smul_eq_mul, mul_one] at e1 e2
  rw [Meas.expect_add_fun, e1, e2]

variable {D : Type} [AddCommMonoid D] [PartialOrder D]

/-! ### Discounts -/

/-- a discount is positive at every wait that is not negative.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `a`: the discount (implicit)
* `h`: it is one
* `d`: the wait (implicit)
* `hd`: it is not negative

The result is `0 < a d`. -/
theorem IsDisc.pos' {a : D → ℝ} (h : IsDisc a) {d : D} (hd : 0 ≤ d) : 0 < a d := by
  rcases hd.eq_or_lt with rfl | hd
  · rw [h.zero]
    exact one_pos
  · exact h.pos d hd

/-- a discount is at most 1 at every wait that is not negative.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `a`: the discount (implicit)
* `h`: it is one
* `d`: the wait (implicit)
* `hd`: it is not negative

The result is `a d ≤ 1`. -/
theorem IsDisc.le_one {a : D → ℝ} (h : IsDisc a) {d : D} (hd : 0 ≤ d) : a d ≤ 1 := by
  rcases hd.eq_or_lt with rfl | hd
  · rw [h.zero]
  · exact (h.lt_one d hd).le

/-- the powerlessness after one move is positive.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `a`: the discount (implicit)
* `h`: it is one
* `η`: the exponent
* `p`: the present power
* `lam`: the law of the move (implicit)
* `hlam`: it is the law of a move

The result is `0 < lowMean η a p lam`. -/
theorem lowMean_pos {a : D → ℝ} (h : IsDisc a) (η p : ℝ) {lam : Meas ℝ (D × ℝ)}
    (hlam : IsMoveLaw lam) : 0 < lowMean η a p lam :=
  expect_pos_on hlam.prob fun m hm => add_pos_of_nonneg_of_pos
    (mul_nonneg (by linarith [h.le_one (hlam.wait_nonneg m hm)]) (lowOf_pos η p).le)
    (mul_pos (h.pos' (hlam.wait_nonneg m hm)) (lowOf_pos η m.2))

/-- the powerlessness after a chance move that takes no time is its expectation.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `a`: the discount (implicit)
* `h`: it is one
* `η`: the exponent
* `p`: the present power
* `μ`: the law of the later value

The result is `lowMean η a p (afterWait 0 μ) = μ.expect (lowOf η)`. -/
theorem lowMean_chance {a : D → ℝ} (h : IsDisc a) (η p : ℝ) (μ : Meas ℝ ℝ) :
    lowMean η a p (afterWait 0 μ) = μ.expect (lowOf η) := by
  rw [lowMean, afterWait, Meas.expect_map]
  exact Meas.expect_congr fun x _ => by simp [h.zero]

/-- the powerlessness after a sure move.

* `D`: the durations
* `a`: the discount
* `η`: the exponent
* `p`: the present power
* `d`: the wait
* `x`: the later value

The result is `lowMean η a p (Meas.pure (d, x)) = (1 - a d) * lowOf η p + a d * lowOf η x`. -/
theorem lowMean_pure {D : Type} (a : D → ℝ) (η p : ℝ) (d : D) (x : ℝ) :
    lowMean η a p (Meas.pure (d, x)) = (1 - a d) * lowOf η p + a d * lowOf η x := by
  rw [lowMean, Meas.expect_pure]

/-! ### The rules of the note meet the axioms -/

/-- **the powerlessness after two moves in a row at one present power**: that of the first move,
where the second enters through its powerlessness only.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `a`: the discount (implicit)
* `ha`: it is one
* `η`: the exponent
* `p`: the present power
* `M`: the law of the first wait and of the law of the second move (implicit)
* `h`: no first wait is negative, and every second law is the law of a move

The result is `lowMean η a p (twoMoves M) = E_M[(1 − a d) 2^(−η p) + a d (lowMean η a p lam)]`. -/
theorem lowMean_twoMoves {a : D → ℝ} (ha : IsDisc a) (η p : ℝ)
    {M : Meas ℝ (D × Meas ℝ (D × ℝ))} (h : ∀ m ∈ M.support, 0 ≤ m.1 ∧ IsMoveLaw m.2) :
    lowMean η a p (twoMoves M) = Meas.expect M fun m =>
      (1 - a m.1) * lowOf η p + a m.1 * lowMean η a p m.2 := by
  rw [lowMean, twoMoves, Meas.expect_bind]
  refine Meas.expect_congr fun m hm => ?_
  rw [Meas.expect_map, lowMean, ← expect_const_add (h m hm).2.prob]
  refine Meas.expect_congr fun n hn => ?_
  show (1 - a (m.1 + n.1)) * lowOf η p + a (m.1 + n.1) * lowOf η n.2 = _
  rw [ha.add m.1 n.1 (h m hm).1 ((h m hm).2.wait_nonneg n hn)]
  ring

/-- **The rules of the note meet the axioms** (L1) to (L6): a rule that is
`−(1/η) log₂ E[(1 − a(D)) 2^(−η P) + a(D) 2^(−η L′)]` on every law of a move does.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`, `[IsOrderedAddMonoid D]`: the durations
* `hD`: some duration is positive (for (L6))
* `R`: the rule (implicit)
* `η`: the exponent (implicit)
* `hη`: it is positive
* `a`: the discount (implicit)
* `ha`: it is one
* `hR`: `R` is that rule on every law of a move

The result is `LowAxioms R`. -/
theorem lowRule_axioms [IsOrderedAddMonoid D] (hD : ∃ d : D, 0 < d) {R : MoveRule D} {η : ℝ}
    (hη : 0 < η) {a : D → ℝ} (ha : IsDisc a)
    (hR : ∀ p lam, IsMoveLaw lam → R p lam = lowRule η a p lam) : LowAxioms R := by
  have key : ∀ p lam, IsMoveLaw lam → lowOf η (R p lam) = lowMean η a p lam := fun p lam h => by
    rw [hR p lam h, lowRule, lowOf_levelL hη.ne' (lowMean_pos ha η p h)]
  have hs : ∀ p d x, 0 ≤ d → lowOf η (valueSure R p d x) =
      (1 - a d) * lowOf η p + a d * lowOf η x := fun p d x hd => by
    rw [valueSure, key p _ (isMoveLaw_pure hd x), lowMean_pure]
  refine ⟨fun p p' μ hμ => ?_, fun p M hM h => ?_, fun p c lam hlam => ?_,
    fun p ν q d x y hq hxy hx hy => ?_, fun p p' d x hp hd => ?_, fun p d hd => ?_, ?_⟩
  · refine lowOf_inj hη.ne' ?_
    rw [valueChance, valueChance, key p _ (isMoveLaw_afterWait le_rfl hμ),
      key p' _ (isMoveLaw_afterWait le_rfl hμ), lowMean_chance ha, lowMean_chance ha]
  · refine lowOf_inj hη.ne' ?_
    have hr : IsMoveLaw (Meas.map (fun m : D × Meas ℝ (D × ℝ) => (m.1, R p m.2)) M) :=
      ⟨hM.map _, fun m hm => by
        obtain ⟨n, hn, rfl⟩ := exists_of_mem_support_map hm
        exact (h n hn).1⟩
    rw [key p _ (isMoveLaw_twoMoves hM h), key p _ hr, lowMean_twoMoves ha η p h, lowMean,
      Meas.expect_map]
    exact Meas.expect_congr fun m hm => by rw [← key p m.2 (h m hm).2]
  · refine lowOf_inj hη.ne' ?_
    have h' : IsMoveLaw (Meas.map (fun m : D × ℝ => (m.1, m.2 + c)) lam) :=
      hlam.map_value fun m => m.2 + c
    rw [key _ _ h', lowOf_add, key p lam hlam, lowMean, Meas.expect_map, lowMean, mul_comm,
      ← smul_eq_mul, ← Meas.expect_smul_fun]
    refine Meas.expect_congr fun m _ => ?_
    simp only [lowOf_add, smul_eq_mul]
    ring
  · -- the branch has a positive probability, so its wait is not negative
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
    rw [← lowOf_lt_iff hη, key p _ hx, key p _ hy]
    simp only [lowMean, Meas.expect_add, Meas.expect_smul, Meas.expect_pure, smul_eq_mul]
    have h1 := mul_lt_mul_of_pos_left ((lowOf_lt_iff hη).2 hxy) (mul_pos hq (ha.pos' hd))
    linarith
  · rw [← lowOf_lt_iff hη, hs p d x hd.le, hs p' d x hd.le]
    have h1 : 0 < 1 - a d := by linarith [ha.lt_one d hd]
    linarith [mul_lt_mul_of_pos_left ((lowOf_lt_iff hη).2 hp) h1]
  · refine lowOf_inj hη.ne' ?_
    rw [hs p d p hd]
    ring
  · obtain ⟨d, hd⟩ := hD
    refine ⟨d, hd, 0, levelL η (a d), fun p => not_lt.1 fun hlt => ?_⟩
    have e := (lowOf_lt_iff hη).2 hlt
    rw [hs p d 0 hd.le, lowOf_levelL hη.ne' (ha.pos d hd), lowOf_zero, mul_one] at e
    linarith [mul_pos (by linarith [ha.lt_one d hd] : 0 < 1 - a d) (lowOf_pos η p)]

/-- **The characterisation, for one move**: a rule meets the axioms (L1) to (L6) if and only if, on
every law of a move, it is `L = −(1/η) log₂ E[(1 − a(D)) 2^(−η P) + a(D) 2^(−η L′)]` for some
exponent `η > 0` and some discount `a`.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`, `[IsOrderedAddMonoid D]`: the durations
* `hD`: some duration is positive
* `R`: the rule

The result is the equivalence. -/
theorem lowAxioms_iff [IsOrderedAddMonoid D] (hD : ∃ d : D, 0 < d) (R : MoveRule D) :
    LowAxioms R ↔ ∃ (η : ℝ) (a : D → ℝ), 0 < η ∧ IsDisc a ∧
      ∀ (p : ℝ) (lam : Meas ℝ (D × ℝ)), IsMoveLaw lam → R p lam = lowRule η a p lam :=
  ⟨lowRule_of_axioms, fun ⟨_, _, hη, ha, hR⟩ => lowRule_axioms hD hη ha hR⟩

/-- **The parameters are determined by the rule**: two rules of the note that agree on every law
of a move have the same exponent, and the same discount at every wait that is not negative.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `η`, `η'`: the exponents (implicit)
* `hη`, `hη'`: they are positive
* `a`, `a'`: the discounts (implicit)
* `ha`, `ha'`: they are discounts
* `h`: the rules agree on every law of a move

The result is `η = η'` and `a d = a' d` for `d ≥ 0`. -/
theorem lowRule_unique {η η' : ℝ} (hη : 0 < η) (hη' : 0 < η') {a a' : D → ℝ} (ha : IsDisc a)
    (ha' : IsDisc a')
    (h : ∀ (p : ℝ) (lam : Meas ℝ (D × ℝ)), IsMoveLaw lam →
      lowRule η a p lam = lowRule η' a' p lam) :
    η = η' ∧ ∀ d, 0 ≤ d → a d = a' d := by
  have hc : ∀ {ζ : ℝ}, 0 < ζ → ∀ {b : D → ℝ}, IsDisc b → ∀ μ : Meas ℝ ℝ,
      lowRule ζ b 0 (afterWait 0 μ) = certEquiv ζ μ := fun hζ b hb μ => by
    rw [lowRule, lowMean_chance hb, certEquiv, ite_eq_right hζ.ne']
    rfl
  have e : η = η' := certEquiv_unique fun μ hμ => by
    rw [← hc hη ha, ← hc hη' ha']
    exact h 0 _ (isMoveLaw_afterWait le_rfl hμ)
  subst e
  refine ⟨rfl, fun d hd => ?_⟩
  have e := congrArg (lowOf η) (h 0 _ (isMoveLaw_pure hd 1))
  rw [lowRule, lowRule, lowOf_levelL hη.ne' (lowMean_pos ha η 0 (isMoveLaw_pure hd 1)),
    lowOf_levelL hη.ne' (lowMean_pos ha' η 0 (isMoveLaw_pure hd 1)), lowMean_pure,
    lowMean_pure] at e
  have hlt : lowOf η 1 < lowOf η 0 := (lowOf_lt_iff hη).2 one_pos
  have e' : (a d - a' d) * (lowOf η 0 - lowOf η 1) = 0 := by linarith
  rcases mul_eq_zero.1 e' with e' | e' <;> linarith

/-! ### Real waits and ticks -/

/-- **For real waits a discount is a power**: `a d = γ^d` for `d ≥ 0`, with `0 < γ < 1`. No
continuity is asked: `a` lies between 0 and 1 and turns sums into products, so it is monotone.

* `a`: the discount (implicit)
* `h`: it is one

The result is that number `γ`. -/
theorem isDisc_real {a : ℝ → ℝ} (h : IsDisc a) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ d, 0 ≤ d → a d = γ ^ d := by
  refine ⟨a 1, h.pos 1 one_pos, h.lt_one 1 one_pos,
    lemmaD_mul (fun d hd => h.pos' hd) (Or.inr fun x hx y hy hxy => ?_)
      fun d hd d' hd' => h.add d d' hd hd'⟩
  have e := h.add x (y - x) hx (sub_nonneg.2 hxy)
  rw [add_sub_cancel] at e
  rw [e]
  exact mul_le_of_le_one_right (h.pos' hx).le (h.le_one (sub_nonneg.2 hxy))

/-- **For ticks a discount is a power**: `a n = γ^n`, with `0 < γ < 1`.

* `a`: the discount (implicit)
* `h`: it is one

The result is that number `γ`. -/
theorem isDisc_nat {a : ℕ → ℝ} (h : IsDisc a) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∀ n, a n = γ ^ n := by
  refine ⟨a 1, h.pos 1 one_pos, h.lt_one 1 one_pos, fun n => ?_⟩
  induction n with
  | zero => rw [h.zero, pow_zero]
  | succ n ih => rw [h.add n 1 (Nat.zero_le _) (Nat.zero_le _), ih, pow_succ]

/-- the discount `e^(−ω d)` of the note is a discount.

* `ω`: the discount rate (implicit)
* `hω`: it is positive

The result is `IsDisc fun d => Real.exp (-(ω * d))`. -/
theorem isDisc_exp {ω : ℝ} (hω : 0 < ω) : IsDisc fun d : ℝ => Real.exp (-(ω * d)) where
  zero := by simp
  add d d' _ _ := by
    rw [← Real.exp_add]
    congr 1
    ring
  pos d _ := Real.exp_pos _
  lt_one d hd := by
    rw [Real.exp_lt_one_iff]
    linarith [mul_pos hω hd]

/-- **The characterisation, for one move and real waits**: a rule meets (L1) to (L6) if and only if,
on every law of a move, `L = −(1/η) log₂ E[(1 − e^(−ω D)) 2^(−η P) + e^(−ω D) 2^(−η L′)]` for some
exponent `η > 0` and some rate `ω > 0`.

* `R`: the rule

The result is the equivalence. -/
theorem lowAxioms_iff_real (R : MoveRule ℝ) : LowAxioms R ↔ ∃ η ω : ℝ, 0 < η ∧ 0 < ω ∧
    ∀ (p : ℝ) (lam : Meas ℝ (ℝ × ℝ)), IsMoveLaw lam →
      R p lam = lowRule η (fun d => Real.exp (-(ω * d))) p lam := by
  refine (lowAxioms_iff ⟨1, one_pos⟩ R).trans ⟨?_, ?_⟩
  · rintro ⟨η, a, hη, ha, hR⟩
    obtain ⟨γ, h0, h1, hγ⟩ := isDisc_real ha
    refine ⟨η, -Real.log γ, hη, neg_pos.2 (Real.log_neg h0 h1), fun p lam hlam => ?_⟩
    rw [hR p lam hlam, lowRule, lowRule]
    refine congrArg (levelL η) (Meas.expect_congr fun m hm => ?_)
    have e : a m.1 = Real.exp (-(-Real.log γ * m.1)) := by
      rw [hγ m.1 (hlam.wait_nonneg m hm), Real.rpow_def_of_pos h0]
      congr 1
      ring
    rw [e]
  · rintro ⟨η, ω, hη, hω, hR⟩
    exact ⟨η, _, hη, isDisc_exp hω, hR⟩

end WholeLow

end SafeAgents
