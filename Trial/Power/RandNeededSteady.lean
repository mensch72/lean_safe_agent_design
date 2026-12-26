import Trial.Power.RandLow

/-!
# Trial: with random times the steady state axiom follows from the other axioms on a move

The list on the rule for one move, `LowAxiomsUnit` with `AxiomLawOnly` (`RandLow.lean`), has the
axiom (L5′): there is a number `c` such that a present power `p`, followed after any wait by the
long-term power `p + c`, has the long-term power `p + c`. **If waits may have any law, this axiom
can be left out** (`lowAxiomsUnit_iff_short`): it follows from the other six axioms and from (L7),
that only the joint law of the time and of the later value counts.

For moves with sure waits it does not follow: `sumRule` in `WholeLowSum.lean` meets the others with
the powerlessness `D · 2^(−P) + 2^(−L′)`, which adds up the time without a discount. A random time
with an infinite mean rules out this rule and all rules like it.

**The proof.**
1. A chance move without a wait has a certainty equivalent with an exponent `η`
   (`LowAxiomsShort.isCertEquiv_chance`), so a move with the wait `d` has the powerlessness
   `A(d) 2^(−η x) + B(d) 2^(−η p)` (`LowAxiomsShort.exists_coefs`), with `A(d + d′) = A(d) A(d′)`
   and `B(d + d′) = B(d) + A(d) B(d′)`. The axioms (L4) and (L6) give `η > 0`, `A > 0` and `B > 0`.
2. The order of two waits does not matter, so `B(d) (1 − A(e)) = B(e) (1 − A(d))`. If `A(e) < 1`
   for the sure wait `e` of length 1, then `B(d) = κ (1 − A(d))` with `κ = B(e)/(1 − A(e))`. This
   is (L5′) with `c = −(1/η) log₂ κ`.
3. If `A(e) ≥ 1`, then the weight `B` of the present power grows at least like the length of a
   sure wait. (L7) makes `B` the mean over the possible waits. So it would be infinite for a random
   time with an infinite mean (`exists_heavy`).

**Status**: every theorem is proved in Lean, with the standard axioms only. A definition for
review: `LowAxiomsShort`, the list without (L5′).
-/

namespace SafeAgents

open MeasureTheory Set
open scoped ENNReal

namespace WholeLow

section General

variable {D : Type} [AddCommMonoid D] [PartialOrder D] {R : MoveRule D}

/-- **The axioms on the rule for one move without the steady state** (for review): (L1) to (L4) and
(L6), the fields of `LowAxiomsUnit` but (L5′).

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `R`: the rule

The result is a proposition, the conjunction of the fields. -/
structure LowAxiomsShort (R : MoveRule D) : Prop where
  /-- (L1) without a wait the present power plays no role -/
  noTime : AxiomNoTime R
  /-- (L2) the value does not depend on how a process is cut into moves -/
  cut : AxiomCut R
  /-- (L3) a common shift of the present power and of all later values shifts the value -/
  shift : AxiomShift R
  /-- (L4) strictly increasing in each later value -/
  monoLater : AxiomMonoLater R
  /-- (L4) strictly increasing in the present power, for a positive wait -/
  monoPower : AxiomMonoPower R
  /-- (L6) no present power makes up for everything that comes later -/
  noComp : AxiomNoComp R

namespace LowAxiomsShort

/-- **Chance alone is a certainty equivalent**, also without (L5′).

* `h`: `WholeLow.LowAxiomsShort R`
* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `R`: the rule (implicit), with `h`: the shorter list
* `p`: the present power

The result is `IsCertEquiv (valueChance R p)`. -/
theorem isCertEquiv_chance (h : LowAxiomsShort R) (p : ℝ) : IsCertEquiv (valueChance R p) where
  sure x := by
    rw [valueChance, afterWait, map_pure]
    exact valueSure_zero h.cut.cutWait h.monoLater p x
  mono ρ hρ x y hxy α hα := by
    have hI : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2.le⟩
    have e : ∀ z : ℝ, afterWait (0 : D) (α • Meas.pure z + (1 - α) • ρ) =
        (1 - α) • afterWait (0 : D) ρ + α • Meas.pure ((0 : D), z) := fun z => by
      rw [afterWait, map_mixture, map_pure, add_comm]
      rfl
    have hl : ∀ z : ℝ, IsMoveLaw
        ((1 - α) • afterWait (0 : D) ρ + α • Meas.pure ((0 : D), z)) := fun z => by
      rw [← e]
      exact isMoveLaw_afterWait le_rfl (isProb_mixture (Meas.isProb_pure z) hρ hI)
    have := h.monoLater p ((1 - α) • afterWait (0 : D) ρ) α 0 x y hα.1 hxy (hl x) (hl y)
    rwa [← e, ← e] at this
  subst ℓ₁ ℓ₂ ρ h₁ h₂ hρ α hα e := by
    have hI : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2.le⟩
    have key : ∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → valueChance R p (α • ℓ + (1 - α) • ρ) =
        valueChance R p (α • Meas.pure (valueChance R p ℓ) +
          (1 - α) • Meas.pure (valueChance R p ρ)) := fun ℓ hℓ => by
      have e := h.cut.twoChances p (α • Meas.pure ℓ + (1 - α) • Meas.pure ρ)
        (isProb_mixture (Meas.isProb_pure _) (Meas.isProb_pure _) hI) fun μ hμ => by
          rcases eq_or_eq_of_mem_support hμ with rfl | rfl
          · exact hℓ
          · exact hρ
      rw [map_mixture, map_pure, map_pure] at e
      rw [← e]
      congr 1
      show _ = Meas.expect (α • Meas.pure ℓ + (1 - α) • Meas.pure ρ) id
      rw [Meas.expect_add, Meas.expect_smul, Meas.expect_smul, Meas.expect_pure,
        Meas.expect_pure]
      rfl
    rw [key ℓ₁ h₁, key ℓ₂ h₂, e]
  shift ℓ hℓ t := by
    have e := h.shift p t (afterWait 0 ℓ) (isMoveLaw_afterWait le_rfl hℓ)
    rw [afterWait, Meas.map_map] at e
    rw [h.noTime p (p + t) _ (hℓ.map _), valueChance, afterWait, Meas.map_map]
    exact e

/-- **A function that chance keeps is, after a wait, an affine function of itself**: if a strictly
increasing `g` of the value of a chance move is the expectation of `g`, then `g(W(0, d, x))` is an
affine function of `g(x)`.

* `h`, `hg`, `hd`: `WholeLow.LowAxiomsShort R`; `StrictMono g`; `0 ≤ d`
* `hgen`: `∀ (μ : Meas ℝ ℝ), μ.IsProb → g (WholeLow.valueChance R 0 μ) = μ.expect g`
* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `R`: the rule (implicit), with `h`: the shorter list
* `g`: the function (implicit), with `hg`: strictly increasing, `hgen`: chance keeps it
* `d`: the wait (implicit), with `hd`: not negative

The result is the two coefficients and the equation. -/
theorem exists_affine_sure (h : LowAxiomsShort R) {g : ℝ → ℝ} (hg : StrictMono g)
    (hgen : ∀ μ : Meas ℝ ℝ, μ.IsProb → g (valueChance R 0 μ) = μ.expect g) {d : D} (hd : 0 ≤ d) :
    ∃ A B : ℝ, ∀ x, g (valueSure R 0 d x) = A * g x + B := by
  refine exists_affine (h := fun x => g (valueSure R 0 d x)) hg fun μ z hμ hz => ?_
  have ez : z = valueChance R 0 μ := hg.injective (hz.trans (hgen μ hμ).symm)
  have e := (h.cut.chanceAfter 0 d μ hd hμ).symm.trans
    (h.cut.chanceBefore 0 _ (isMoveLaw_afterWait hd hμ))
  rw [afterWait, Meas.map_map] at e
  show g (valueSure R 0 d z) = _
  rw [ez, e, hgen _ (hμ.map _), Meas.expect_map]
  rfl

/-- **The exponent of chance alone is positive**: (L6) excludes the mean and a negative exponent.

* `h`: `WholeLow.LowAxiomsShort R`
* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `R`: the rule (implicit), with `h`: the shorter list

The result is an exponent `η > 0` such that chance keeps the expectation of `2^(−η x)`, at every
present power, and for each wait the two coefficients of its powerlessness:
`2^(−η W(p, d, x)) = A 2^(−η x) + B 2^(−η p)`. -/
theorem exists_coefs (h : LowAxiomsShort R) : ∃ η : ℝ, 0 < η ∧
    (∀ (p : ℝ) (μ : Meas ℝ ℝ), μ.IsProb →
      lowOf η (valueChance R p μ) = μ.expect (lowOf η)) ∧
    ∀ d : D, 0 ≤ d → ∃ A B : ℝ, ∀ p x : ℝ,
      lowOf η (valueSure R p d x) = A * lowOf η x + B * lowOf η p := by
  obtain ⟨η, hgen⟩ := (certEquiv_iff _).1 (h.isCertEquiv_chance 0)
  obtain ⟨d₀, hd₀, x₀, C, hC⟩ := h.noComp
  rcases eq_or_ne η 0 with rfl | hne
  · -- the mean: a large present power passes every bound
    exfalso
    obtain ⟨A, B, hAB⟩ := h.exists_affine_sure (g := fun x => x) strictMono_id
      (fun μ hμ => by rw [hgen μ hμ, certEquiv, ite_eq_left rfl]) hd₀.le
    have hW : ∀ p y, valueSure R p d₀ y = A * (y - p) + B + p := fun p y => by
      rw [valueSure_shift h.shift p hd₀.le y]
      linarith [hAB (y - p)]
    have hA : A < 1 := by
      have e := h.monoPower 0 1 d₀ x₀ one_pos hd₀
      rw [hW, hW] at e
      linarith
    have e := hC ((C - A * x₀ - B + 1) / (1 - A))
    rw [hW] at e
    have e1 : (C - A * x₀ - B + 1) / (1 - A) * (1 - A) = C - A * x₀ - B + 1 :=
      div_mul_cancel₀ _ (by linarith)
    linarith
  have hg : ∀ x, certGen η x = -(1 / η) * lowOf η x := fun x => by
    simp only [certGen, ite_eq_right hne]
    rfl
  have hc : -η * -(1 / η) = 1 := by field_simp
  have hchance : ∀ (p : ℝ) (μ : Meas ℝ ℝ), μ.IsProb →
      lowOf η (valueChance R p μ) = μ.expect (lowOf η) := fun p μ hμ => by
    have e : certGen η (valueChance R p μ) = μ.expect (certGen η) := by
      rw [h.noTime p 0 μ hμ, hgen μ hμ, certGen_certEquiv η hμ]
    have e1 : μ.expect (certGen η) = -(1 / η) * μ.expect (lowOf η) := by
      rw [← smul_eq_mul, ← Meas.expect_smul_fun]
      exact Meas.expect_congr fun x _ => by rw [hg, smul_eq_mul]
    rw [hg, e1] at e
    exact mul_left_cancel₀ (neg_ne_zero.2 (one_div_ne_zero hne)) e
  have hcoef : ∀ d : D, 0 ≤ d → ∃ A B : ℝ, ∀ p x : ℝ,
      lowOf η (valueSure R p d x) = A * lowOf η x + B * lowOf η p := fun d hd => by
    obtain ⟨A, B, hAB⟩ := h.exists_affine_sure (certGen_strictMono η)
      (fun μ hμ => by rw [hgen μ hμ, certGen_certEquiv η hμ]) hd
    have h1 : ∀ x, lowOf η (valueSure R 0 d x) = A * lowOf η x + -(η * B) := fun x => by
      have e := hAB x
      rw [hg, hg] at e
      calc lowOf η (valueSure R 0 d x)
          = -η * (-(1 / η) * lowOf η (valueSure R 0 d x)) := by rw [← mul_assoc, hc, one_mul]
        _ = -η * -(1 / η) * (A * lowOf η x) + -η * B := by rw [e]; ring
        _ = A * lowOf η x + -(η * B) := by rw [hc]; ring
    refine ⟨A, -(η * B), fun p x => ?_⟩
    rw [valueSure_shift h.shift p hd x, lowOf_add, h1 (x - p), add_mul, mul_assoc, ← lowOf_add,
      sub_add_cancel]
  refine ⟨η, lt_of_le_of_ne (not_lt.1 fun hneg => ?_) hne.symm, hchance, hcoef⟩
  -- a negative exponent: `2^(−η p)` grows without a bound
  obtain ⟨A, B, hAB⟩ := hcoef d₀ hd₀.le
  have hlt : lowOf η 0 < lowOf η 1 := (lowOf_lt_iff_neg hneg).2 one_pos
  have hA : 0 < A := by
    have e := (lowOf_lt_iff_neg hneg).2 (valueSure_strictMono h.monoLater 0 hd₀.le one_pos)
    rw [hAB, hAB] at e
    by_contra hn
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (sub_pos.2 hlt).le]
  have hB : 0 < B := by
    have e := (lowOf_lt_iff_neg hneg).2 (h.monoPower 0 1 d₀ x₀ one_pos hd₀)
    rw [hAB, hAB] at e
    by_contra hn
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (sub_pos.2 hlt).le]
  have hy : 0 < (lowOf η C + 1) / B := div_pos (by linarith [lowOf_pos η C]) hB
  have e := (lowOf_lt_iff_neg hneg).not.2 (not_lt.2 (hC (levelL η ((lowOf η C + 1) / B))))
  rw [hAB, lowOf_levelL hneg.ne hy, mul_div_cancel₀ _ hB.ne'] at e
  linarith [mul_pos hA (lowOf_pos η x₀)]

end LowAxiomsShort

end General

open RandTime

/-! ### A random time with an infinite mean -/

/-- **A random time with an infinite mean**: the time `4^k` has the probability `2^(−(k+1))`, for
`k = 0, 1, 2, …`.

The result is such a random time: its law is at least each of its parts. -/
theorem exists_heavy : ∃ d : RandTime, ∀ k : ℕ,
    ENNReal.ofReal ((1 / 2) ^ (k + 1)) • (sure (4 ^ k)).law ≤ d.law := by
  have pos : ∀ k : ℕ, (0 : ℝ) ≤ 4 ^ k := fun k => by positivity
  refine ⟨⟨Measure.sum fun k : ℕ => ENNReal.ofReal ((1 / 2) ^ (k + 1)) • (sure (4 ^ k)).law,
    ?_, ?_⟩, fun k => Measure.le_sum (fun k : ℕ =>
      ENNReal.ofReal ((1 / 2) ^ (k + 1)) • (sure (4 ^ k)).law) k⟩
  · rw [Measure.sum_apply _ measurableSet_Iio, tsum_eq_zero_iff]
    intro k
    rw [_root_.smul_apply, (sure (4 ^ k)).nonneg, smul_zero]
  · rw [Measure.sum_apply _ MeasurableSet.univ]
    have e : ∀ k : ℕ, (ENNReal.ofReal ((1 / 2) ^ (k + 1)) • (sure (4 ^ k)).law) univ =
        2⁻¹ ^ (k + 1) := fun k => by
      rw [_root_.smul_apply, (sure (4 ^ k)).mass, smul_eq_mul, mul_one,
        ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos,
        ENNReal.ofReal_ofNat]
    refine (tsum_congr e).trans ?_
    simp only [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two]
    exact ENNReal.inv_mul_cancel (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
      (ENNReal.inv_ne_top.2 two_ne_zero)

/-! ### The steady state follows -/

/-- two sums of the same two functions agree only if the coefficients do.

* `hη`: `0 < η`
* `η`: the exponent (implicit), with `hη`: positive
* `a`, `b`, `a'`, `b'`: the coefficients (implicit)
* `h`: `a 2^(−η x) + b 2^(−η p)` is the same with `a'` and `b'`, for all `p` and `x`

The result is `a = a'` and `b = b'`. -/
theorem coef_ext {η : ℝ} (hη : 0 < η) {a b a' b' : ℝ}
    (h : ∀ p x, a * lowOf η x + b * lowOf η p = a' * lowOf η x + b' * lowOf η p) :
    a = a' ∧ b = b' := by
  have hlt : lowOf η 1 < lowOf η 0 := (lowOf_lt_iff hη).2 one_pos
  have e0 := h 0 0
  have e1 := h 0 1
  rw [lowOf_zero] at hlt e0 e1
  have k : (a - a') * (1 - lowOf η 1) = 0 := by linear_combination e0 - e1
  have ka : a = a' := by
    rcases mul_eq_zero.1 k with k | k <;> linarith
  exact ⟨ka, by linarith⟩

/-- **With random times the steady state follows**: a rule for one move that meets (L1) to (L4),
(L6) and (L7) meets (L5′).

* `h`, `h7`: `WholeLow.LowAxiomsShort R`; `WholeLow.AxiomLawOnly R`
* `R`: the rule (implicit), with `h`: the shorter list, `h7`: only the joint law of the time and of
  the later value counts

The result is `AxiomSteadyUnit R`. -/
theorem LowAxiomsShort.steady {R : MoveRule RandTime} (h : LowAxiomsShort R)
    (h7 : AxiomLawOnly R) : AxiomSteadyUnit R := by
  obtain ⟨η, hη, hch, hcoef⟩ := h.exists_coefs
  choose A B hAB using fun d : RandTime => hcoef d (RandTime.zero_le d)
  have hlt : lowOf η 1 < lowOf η 0 := (lowOf_lt_iff hη).2 one_pos
  have hB : ∀ d, 0 < d → 0 < B d := fun d hd => by
    have e := (lowOf_lt_iff hη).2 (h.monoPower 0 1 d 0 one_pos hd)
    rw [hAB, hAB] at e
    by_contra hn
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (sub_pos.2 hlt).le]
  -- no wait
  have h0 : A 0 = 1 ∧ B 0 = 0 := coef_ext hη fun p x => by
    rw [← hAB, valueSure_zero h.cut.cutWait h.monoLater]
    ring
  have hB0 : ∀ d, 0 ≤ B d := fun d => by
    rcases (RandTime.zero_le d).eq_or_lt with rfl | hd
    · exact h0.2.ge
    · exact (hB d hd).le
  -- two waits
  have hadd : ∀ d d', A (d + d') = A d * A d' ∧ B (d + d') = A d * B d' + B d := fun d d' =>
    coef_ext hη fun p x => by
      rw [← hAB, h.cut.cutWait p d d' x (RandTime.zero_le d) (RandTime.zero_le d'), hAB, hAB]
      ring
  -- a mixture of two waits
  have hmix : IsAffine B := fun w d d₁ d₂ w0 w1 hd => by
    refine (coef_ext hη (a := A d) (a' := w * A d₁ + (1 - w) * A d₂) fun p x => ?_).2
    have m1 : IsMoveLaw (Meas.pure (d, x)) := isMoveLaw_pure (RandTime.zero_le d) x
    have m2 : IsMoveLaw (w • Meas.pure (d₁, x) + (1 - w) • Meas.pure (d₂, x)) :=
      ⟨isProb_mixture (Meas.isProb_pure _) (Meas.isProb_pure _) ⟨w0.le, w1.le⟩,
        fun m _ => RandTime.zero_le _⟩
    have e : valueSure R p d x = R p (w • Meas.pure (d₁, x) + (1 - w) • Meas.pure (d₂, x)) :=
      h7 p _ _ m1 m2 (timeLaw_mix w0 w1 hd x)
    rw [← hAB, e, h.cut.chanceBefore p _ m2, hch p _ (m2.prob.map _), Meas.expect_map,
      Meas.expect_add, Meas.expect_smul, Meas.expect_smul, Meas.expect_pure, Meas.expect_pure,
      smul_eq_mul, smul_eq_mul, hAB, hAB]
    ring
  have hp : 0 < B (sure 1) := hB _ (sure_pos one_pos)
  rcases lt_or_ge (A (sure 1)) 1 with hA | hA
  · -- the later value counts less after a wait of 1: the weights have the form `κ (1 − A)`
    have hA' : 0 < 1 - A (sure 1) := sub_pos.2 hA
    have hκ : 0 < B (sure 1) / (1 - A (sure 1)) := div_pos hp hA'
    refine ⟨levelL η (B (sure 1) / (1 - A (sure 1))), fun p d _ => lowOf_inj hη.ne' ?_⟩
    have comm : B d * (1 - A (sure 1)) = B (sure 1) * (1 - A d) := by
      have e1 := (hadd d (sure 1)).2
      have e2 := (hadd (sure 1) d).2
      rw [add_comm (sure 1) d] at e2
      linear_combination e2 - e1
    have eB : B d = B (sure 1) / (1 - A (sure 1)) * (1 - A d) := by
      rw [div_mul_eq_mul_div, ← comm, mul_div_cancel_right₀ _ hA'.ne']
    rw [hAB, lowOf_add, lowOf_levelL hη.ne' hκ, eB]
    ring
  · -- otherwise the weight of the present power grows like the length of the wait
    exfalso
    have grow : ∀ n : ℕ, (n : ℝ) * B (sure 1) ≤ B (sure n) := fun n => by
      induction n with
      | zero => rw [Nat.cast_zero, zero_mul]; exact hB0 _
      | succ n ih =>
        rw [Nat.cast_succ, add_comm (n : ℝ) 1, sure_add zero_le_one n.cast_nonneg, (hadd _ _).2]
        nlinarith [mul_le_mul_of_nonneg_right hA (hB0 (sure n))]
    obtain ⟨d, hd⟩ := exists_heavy
    obtain ⟨k, hk⟩ := exists_nat_gt (B d * 2 / B (sure 1))
    have e1 := mul_le_of_le hmix hB0 (by positivity) (hd k)
    have e2 := grow (4 ^ k)
    rw [Nat.cast_pow, Nat.cast_ofNat] at e2
    rw [div_lt_iff₀ hp] at hk
    have e3 : ((1 : ℝ) / 2) ^ (k + 1) * (4 ^ k * B (sure 1)) = 2 ^ k * B (sure 1) / 2 := by
      have : ((1 : ℝ) / 2) ^ k * 4 ^ k = 2 ^ k := by
        rw [← mul_pow]
        norm_num
      rw [pow_succ]
      linear_combination (1 / 2 * B (sure 1)) * this
    have e4 : (k : ℝ) * B (sure 1) ≤ 2 ^ k * B (sure 1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_two_pow_self.le) hp.le
    have e5 := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ (1 / 2) ^ (k + 1))
    rw [e3] at e5
    linarith

/-- **The shorter list on one move**: if only the joint law of the time and of the later value
counts, the axioms with (L5′) are the same as the axioms without it.

* `h7`: `WholeLow.AxiomLawOnly R`
* `R`: the rule, with `h7`: (L7)

The result is the equivalence. -/
theorem lowAxiomsUnit_iff_short (R : MoveRule RandTime) (h7 : AxiomLawOnly R) :
    LowAxiomsUnit R ↔ LowAxiomsShort R :=
  ⟨fun h => ⟨h.noTime, h.cut, h.shift, h.monoLater, h.monoPower, h.noComp⟩,
    fun h => ⟨h.noTime, h.cut, h.shift, h.monoLater, h.monoPower, h.steady h7, h.noComp⟩⟩

/-- **The characterisation from the shorter list**: a rule meets (L1) to (L4), (L6) and (L7) if and
only if, on every law of a move, it is
`L = −(1/η) log₂ E[κ (1 − e^(−ω D)) 2^(−η P) + e^(−ω D) 2^(−η L′)]` for some `η, κ, ω > 0`.

* `R`: the rule

The result is the equivalence. -/
theorem lowRand_iff_short (R : MoveRule RandTime) : (LowAxiomsShort R ∧ AxiomLawOnly R) ↔
    ∃ η κ ω : ℝ, 0 < η ∧ 0 < κ ∧ 0 < ω ∧ ∀ (p : ℝ) (lam : Meas ℝ (RandTime × ℝ)),
      IsMoveLaw lam → R p lam = lowRuleUnit η κ (disc ω) p lam := by
  rw [← lowRand_iff]
  exact and_congr_left fun h7 => (lowAxiomsUnit_iff_short R h7).symm

end WholeLow

end SafeAgents
