import Trial.GoalFree.VersionsMixLots

/-!
# The two ends of the family, mixed with fixed weights

Between the version of the EMPO paper, `E` (`regKlyubin ζ r`), and `ζ` times the individual power,
`ζ I_h` (`ζ * power ζ r`), lies the family `familyPower β ζ r`. Another way to lie between them is
to mix the two with fixed weights: `λ · ζ I_h + (1 − λ) · E` (`mixPower`). For `0 < λ < 1`:

* The mix keeps all the axioms that speak of one inequality or of a sum: what nobody steers adds
  nothing, more plans are no loss, what is out of reach does not count, powers of unrelated
  situations add up, and a lot that is drawn does not raise power on average (`mixPower_meets`).
* No scale describes what happens after a seen lot (`not_seenLot_mixPower`). The example is a fair
  lot between one sure outcome and a free choice among `2^n`: the mix grows like `(1 + λ) n / 2`, a
  mean on an exponential scale like `n` or not at all, the plain mean like `n / 2`.
* Options do not add up (`not_optionsAdd_mixPower`). The choice between two separate situations is
  worth more than the sum says.
* A coin in the place of a choice costs at least `ζ` (`mixPower_coin_le`), but exactly `ζ` also for
  some pairs of situations that are not equally good (`mixPower_coin_example`). So it fails the
  axiom that says "exactly the unit just if both are equally good" (`not_coinAtLeast_mixPower`).
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {l ζ r : ℝ}

/-- **The two ends of the family, mixed with fixed weights.**

* `l`: the weight of `ζ` times the individual power; the version of the EMPO paper has `1 − l`
* `ζ`: the exponent
* `r`: the rate of time
* `S`: the situation

The result is a real, in bits. -/
noncomputable def mixPower (l ζ r : ℝ) (S : Situation) : ℝ :=
  l * (ζ * power ζ r S) + (1 - l) * regKlyubin ζ r S

/-! ### What the mix keeps -/

/-- **the mix keeps the axioms that ask for one inequality or for a sum.**

* `h0`, `h1`: the weight lies between 0 and 1
* `hζ`, `hr`: `ζ ≥ 1`, `r ≥ 0`
* `l`: the weight (implicit)
* `ζ`, `r`: the two numbers (implicit)

The result is the conjunction of the five axioms: unsteered changes, more plans, out of reach, one
after the other, and no gain on average when a lot is drawn. -/
theorem mixPower_meets (h0 : 0 ≤ l) (h1 : l ≤ 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    AxiomUnsteered (mixPower l ζ r) ∧ AxiomMorePlans (mixPower l ζ r) ∧
      AxiomOutOfReach (mixPower l ζ r) ∧ AxiomOneAfterOther (mixPower l ζ r) ∧
        AxiomLotNoGain (mixPower l ζ r) := by
  obtain ⟨⟨hA, -, hA2⟩, hB, -, hB2⟩ := ends_axioms hζ hr
  have h1' : 0 ≤ 1 - l := sub_nonneg.2 h1
  have gA : AxiomLotNoGain fun S => ζ * power ζ r S := lotNoGain_of_mean one_pos
    fun C _ γ S hγ hγ1 hS => by simpa only [one_mul] using hA2 C γ S hγ hγ1 hS
  refine ⟨fun S Ω _ κ d hS hκ hs hd => ?_, fun Ω _ v d M L hv hd hM hL hw => ?_,
    fun S Ω _ v d hS hv hd => ?_, fun S T hS hT => ?_, fun C _ γ S hγ hγ1 hS => ?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left (hA.unsteered S Ω κ d hS hκ hs hd) h0)
      (mul_le_mul_of_nonneg_left (hB.unsteered S Ω κ d hS hκ hs hd) h1')
  · exact add_le_add (mul_le_mul_of_nonneg_left (hA.morePlans Ω v d M L hv hd hM hL hw) h0)
      (mul_le_mul_of_nonneg_left (hB.morePlans Ω v d M L hv hd hM hL hw) h1')
  · exact congrArg₂ (· + ·) (congrArg (l * ·) (hA.outOfReach S Ω v d hS hv hd))
      (congrArg ((1 - l) * ·) (hB.outOfReach S Ω v d hS hv hd))
  · refine (congrArg₂ (· + ·) (congrArg (l * ·) (hA.oneAfterOther S T hS hT))
      (congrArg ((1 - l) * ·) (hB.oneAfterOther S T hS hT))).trans ?_
    simp only [mixPower]
    ring
  · refine le_trans (le_of_eq ?_) (add_le_add
      (mul_le_mul_of_nonneg_left (gA C γ S hγ hγ1 hS) h0)
      (mul_le_mul_of_nonneg_left (hB2 C γ S hγ hγ1 hS).ge h1'))
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [mixPower]
    ring

/-! ### What the mix loses -/

/-- **no scale describes what the mix does after a seen lot.**

* `h0`, `h1`: the weight lies strictly between 0 and 1
* `hζ`, `hr`: `ζ ≥ 1`, `r ≥ 0`
* `l`: the weight (implicit)
* `ζ`, `r`: the two numbers (implicit)

The result is the negation of the axiom. -/
theorem not_seenLot_mixPower (h0 : 0 < l) (h1 : l < 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    ¬ AxiomSeenLot (mixPower l ζ r) := by
  intro hs
  obtain ⟨⟨hA, sA, hA2⟩, hB, sB, hB2⟩ := ends_axioms hζ hr
  obtain ⟨m1, m2, -, m4, -⟩ := mixPower_meets h0.le h1.le hζ hr
  have hX : AxiomsShared (mixPower l ζ r) := ⟨m1, m2, m4, hs⟩
  have f1 : mixPower l ζ r (freeChoice Bool) = 1 := by
    have a := freeChoice_bool sA hA.optionsAdd
    have b := freeChoice_bool sB hB.optionsAdd
    show l * (ζ * power ζ r (freeChoice Bool)) + (1 - l) * regKlyubin ζ r (freeChoice Bool) = 1
    rw [b, show ζ * power ζ r (freeChoice Bool) = 1 from a]
    ring
  have hh : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
  -- the values of the lot between a free choice among `2^n` and a sure outcome
  have vA : ∀ n : ℕ, (2 : ℝ) ^ (ζ * power ζ r (luckyChoice (1 / 2) n))
      = (2 ^ n + 1) / 2 := fun n => by
    refine (luckyChoice_options sA hA.optionsAdd hA2 hh.1 hh.2 n).trans ?_
    ring
  have vX : ∀ n : ℕ, mixPower l ζ r (luckyChoice (1 / 2) n)
      = l * (ζ * power ζ r (luckyChoice (1 / 2) n)) + (1 - l) * (1 / 2 * n) := fun n => by
    rw [mixPower, luckyChoice_bits sB hB.optionsAdd hB2 hh.1 hh.2 n]
  rcases seenLot_form hX ⟨_, ok_freeChoice Bool, f1⟩ with hb | ⟨k, k0, hm⟩
  · have e := hb Bool _ _ (luckyChoice_lot hh.1 hh.2).1 (luckyChoice_lot hh.1 hh.2).2
      (luckyChoice_sides 1)
    rw [Fintype.sum_bool] at e
    have e' : mixPower l ζ r (luckyChoice (1 / 2) 1)
      = 1 / 2 * mixPower l ζ r (copies (freeChoice Bool) 1)
        + (1 - 1 / 2) * mixPower l ζ r (sure 1 0) := e
    rw [copies_power hX (ok_freeChoice Bool), f1, sureWorld_of hX, vX 1] at e'
    have h2 : ζ * power ζ r (luckyChoice (1 / 2) 1) = 1 / 2 := by
      refine mul_left_cancel₀ h0.ne' ?_
      push_cast at e'
      linarith
    have h3 := vA 1
    have h4 := fairMean_bits_lt (β := 1) one_ne_zero
    rw [h2, pow_one] at h3
    rw [one_mul, Real.rpow_one, h3] at h4
    exact lt_irrefl _ h4
  · obtain ⟨n, hn⟩ := exists_nat_gt (2 / (|k| * (1 - l)))
    have pk : 0 < |k| * (1 - l) := mul_pos (abs_pos.2 k0) (sub_pos.2 h1)
    rw [div_lt_iff₀ pk] at hn
    have e := hm Bool _ _ (luckyChoice_lot hh.1 hh.2).1 (luckyChoice_lot hh.1 hh.2).2
      (luckyChoice_sides n)
    rw [Fintype.sum_bool] at e
    have e' : (2 : ℝ) ^ (k * mixPower l ζ r (luckyChoice (1 / 2) n))
      = 1 / 2 * 2 ^ (k * mixPower l ζ r (copies (freeChoice Bool) n))
        + (1 - 1 / 2) * 2 ^ (k * mixPower l ζ r (sure 1 0)) := e
    rw [copies_power hX (ok_freeChoice Bool), f1, sureWorld_of hX, mul_one, mul_zero,
      Real.rpow_zero] at e'
    have p : (0 : ℝ) < 2 ^ (k * n) := Real.rpow_pos_of_pos two_pos _
    have half : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by rw [Real.rpow_neg_one, one_div]
    -- the individual power of this lot lies between 0 and `n`
    have a0 : 0 ≤ ζ * power ζ r (luckyChoice (1 / 2) n) := by
      rw [← Real.rpow_le_rpow_left_iff one_lt_two, vA n, Real.rpow_zero]
      linarith [one_le_pow₀ (M₀ := ℝ) one_le_two (n := n)]
    have a1 : ζ * power ζ r (luckyChoice (1 / 2) n) ≤ n := by
      rw [← Real.rpow_le_rpow_left_iff one_lt_two, vA n, Real.rpow_natCast]
      linarith [one_le_pow₀ (M₀ := ℝ) one_le_two (n := n)]
    have x := vX n
    rcases k0.lt_or_gt with neg | pos
    · have h2 : -1 ≤ k * mixPower l ζ r (luckyChoice (1 / 2) n) := by
        rw [← Real.rpow_le_rpow_left_iff one_lt_two, e', half]
        linarith
      rw [abs_of_neg neg] at hn
      nlinarith [mul_nonneg h0.le a0, mul_nonneg (neg_nonneg.2 neg.le) (mul_nonneg h0.le a0)]
    · have h2 : k * n - 1 ≤ k * mixPower l ζ r (luckyChoice (1 / 2) n) := by
        rw [← Real.rpow_le_rpow_left_iff one_lt_two, e', sub_eq_add_neg, Real.rpow_add two_pos,
          half]
        linarith
      rw [abs_of_pos pos] at hn
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a1 h0.le) pos.le]

/-- the logarithm of a sum against the sum of the logarithms (Hölder's inequality for two terms,
strict).

* `h0`, `h1`: the weight lies strictly between 0 and 1
* `ne`: the two numbers differ
* `l`: the weight (implicit)
* `a`, `b`: the two numbers (implicit)

The result is the inequality. -/
theorem one_add_rpow_lt (h0 : 0 < l) (h1 : l < 1) {a b : ℝ} (ne : a ≠ b) :
    1 + (2 : ℝ) ^ (l * a + (1 - l) * b)
      < 2 ^ (l * Real.logb 2 (1 + 2 ^ a) + (1 - l) * Real.logb 2 (1 + 2 ^ b)) := by
  have p : ∀ x : ℝ, (0 : ℝ) < 1 + 2 ^ x := fun x =>
    add_pos one_pos (Real.rpow_pos_of_pos two_pos x)
  have q : ∀ x : ℝ, (0 : ℝ) < 2 ^ x := fun x => Real.rpow_pos_of_pos two_pos x
  have h1' : 0 < 1 - l := sub_pos.2 h1
  -- `u` and `v` are the shares of the 1 in the two sums
  obtain ⟨u, u0, ea, lu⟩ : ∃ u : ℝ, 0 < u ∧ 2 ^ a * u + u = 1 ∧
      Real.log u = -Real.log (1 + 2 ^ a) :=
    ⟨(1 + 2 ^ a)⁻¹, inv_pos.2 (p a), by have := (p a).ne'; field_simp; ring, Real.log_inv _⟩
  obtain ⟨v, v0, eb, lv⟩ : ∃ v : ℝ, 0 < v ∧ 2 ^ b * v + v = 1 ∧
      Real.log v = -Real.log (1 + 2 ^ b) :=
    ⟨(1 + 2 ^ b)⁻¹, inv_pos.2 (p b), by have := (p b).ne'; field_simp; ring, Real.log_inv _⟩
  have ne1 : u ≠ v := by
    rintro rfl
    exact ne (eq_of_two_rpow (mul_right_cancel₀ u0.ne' (by linarith : (2 : ℝ) ^ a * u = 2 ^ b * u)))
  have ne2 : 2 ^ a * u ≠ 2 ^ b * v := fun h => ne1 (by linarith)
  have c1 := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.2 u0) (Set.mem_Ioi.2 v0) ne1 h0 h1'
    (add_sub_cancel _ _)
  have c2 := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.2 (mul_pos (q a) u0))
    (Set.mem_Ioi.2 (mul_pos (q b) v0)) ne2 h0 h1' (add_sub_cancel _ _)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, Real.lt_log_iff_exp_lt
    (add_pos (mul_pos h0 u0) (mul_pos h1' v0))] at c1
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, Real.lt_log_iff_exp_lt
    (add_pos (mul_pos h0 (mul_pos (q a) u0)) (mul_pos h1' (mul_pos (q b) v0))),
    Real.log_mul (q a).ne' u0.ne', Real.log_mul (q b).ne' v0.ne', Real.log_rpow two_pos,
    Real.log_rpow two_pos] at c2
  have e2 : Real.exp (l * (a * Real.log 2 + Real.log u) + (1 - l) * (b * Real.log 2 + Real.log v))
      = 2 ^ (l * a + (1 - l) * b) * Real.exp (l * Real.log u + (1 - l) * Real.log v) := by
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_add]
    congr 1
    ring
  have e3 : (2 : ℝ) ^ (l * Real.logb 2 (1 + 2 ^ a) + (1 - l) * Real.logb 2 (1 + 2 ^ b))
      * Real.exp (l * Real.log u + (1 - l) * Real.log v) = 1 := by
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_add, Real.exp_eq_one_iff, lu, lv, Real.logb,
      Real.logb]
    have := log_two_pos.ne'
    field_simp
    ring
  rw [e2] at c2
  refine lt_of_mul_lt_mul_right ?_ (Real.exp_pos (l * Real.log u + (1 - l) * Real.log v)).le
  rw [e3, add_mul, one_mul]
  calc _ < l * u + (1 - l) * v + (l * (2 ^ a * u) + (1 - l) * (2 ^ b * v)) := add_lt_add c1 c2
    _ = l * (2 ^ a * u + u) + (1 - l) * (2 ^ b * v + v) := by ring
    _ = 1 := by rw [ea, eb]; ring

/-- the two ends in the lot between a free choice among two outcomes and a sure outcome.

* `hζ`, `hr`: `ζ ≥ 1`, `r ≥ 0`
* `ζ`, `r`: the two numbers (implicit)

The result: they give different values, and the version of the EMPO paper gives half a bit. -/
theorem ends_luckyChoice (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    ζ * power ζ r (luckyChoice (1 / 2) 1) ≠ regKlyubin ζ r (luckyChoice (1 / 2) 1) ∧
      regKlyubin ζ r (luckyChoice (1 / 2) 1) = 1 / 2 := by
  obtain ⟨⟨hA, sA, hA2⟩, hB, sB, hB2⟩ := ends_axioms hζ hr
  have hh : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
  have a := luckyChoice_options sA hA.optionsAdd hA2 hh.1 hh.2 1
  have b := luckyChoice_bits sB hB.optionsAdd hB2 hh.1 hh.2 1
  rw [Nat.cast_one, mul_one] at b
  refine ⟨fun h => ?_, b⟩
  have a' : (2 : ℝ) ^ (ζ * power ζ r (luckyChoice (1 / 2) 1)) = 1 / 2 * 2 ^ 1 + (1 - 1 / 2) := a
  rw [h, b] at a'
  have h4 := fairMean_bits_lt (β := 1) one_ne_zero
  rw [one_mul, Real.rpow_one, a'] at h4
  norm_num at h4

/-- **options do not add up in the mix.** The example is the choice between a sure outcome and a
fair lot; there `2 ^ X` of the choice is more than the sum.

* `h0`, `h1`: the weight lies strictly between 0 and 1
* `hζ`, `hr`: `ζ ≥ 1`, `r ≥ 0`
* `l`: the weight (implicit)
* `ζ`, `r`: the two numbers (implicit)

The result is the negation of the axiom. -/
theorem not_optionsAdd_mixPower (h0 : 0 < l) (h1 : l < 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    ¬ AxiomOptionsAdd (mixPower l ζ r) := by
  intro ho
  obtain ⟨⟨hA, sA, -⟩, hB, sB, -⟩ := ends_axioms hζ hr
  have o1 := ok_sure (a := 1) one_pos (le_refl (0 : ℝ))
  have oT : (luckyChoice (1 / 2) 1).Ok := ok_luckyChoice (by norm_num) (by norm_num) 1
  have cA : ζ * power ζ r ((sure 1 0).choice (luckyChoice (1 / 2) 1))
      = Real.logb 2 (1 + 2 ^ (ζ * power ζ r (luckyChoice (1 / 2) 1))) := by
    have e : (2 : ℝ) ^ (ζ * power ζ r ((sure 1 0).choice (luckyChoice (1 / 2) 1)))
      = 2 ^ (ζ * power ζ r (sure 1 0)) + 2 ^ (ζ * power ζ r (luckyChoice (1 / 2) 1)) :=
      hA.optionsAdd _ _ o1 oT
    have s : ζ * power ζ r (sure 1 0) = 0 := sureWorld_of sA
    rw [s, Real.rpow_zero] at e
    rw [← e, Real.logb_rpow two_pos (by norm_num)]
  have cB : regKlyubin ζ r ((sure 1 0).choice (luckyChoice (1 / 2) 1))
      = Real.logb 2 (1 + 2 ^ regKlyubin ζ r (luckyChoice (1 / 2) 1)) := by
    have e := hB.optionsAdd _ _ o1 oT
    have s : regKlyubin ζ r (sure 1 0) = 0 := sureWorld_of sB
    rw [s, Real.rpow_zero] at e
    rw [← e, Real.logb_rpow two_pos (by norm_num)]
  have s0 : mixPower l ζ r (sure 1 0) = 0 := by
    have a : ζ * power ζ r (sure 1 0) = 0 := sureWorld_of sA
    have b : regKlyubin ζ r (sure 1 0) = 0 := sureWorld_of sB
    rw [mixPower, a, b]
    ring
  have e := ho _ _ o1 oT
  rw [s0, Real.rpow_zero, mixPower, mixPower, cA, cB] at e
  exact (one_add_rpow_lt h0 h1 (ends_luckyChoice hζ hr).1).ne e.symm

/-! ### A coin in the place of a choice -/

/-- **a coin in the place of a choice costs the mix at least `ζ`**, and exactly `ζ` if and only if
the version of the EMPO paper is the same on both sides.

* `h1`: the weight is below 1
* `hζ`, `hr`: `ζ ≥ 1`, `r ≥ 0`
* `hS`, `hT`: the laws of `S` and `T`
* `l`: the weight (implicit)
* `ζ`, `r`: the two numbers (implicit)
* `S`, `T`: the two situations (implicit)

The result is the conjunction of the inequality and the case of equality. -/
theorem mixPower_coin_le (h1 : l < 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) {S T : Situation} (hS : S.Ok)
    (hT : T.Ok) : mixPower l ζ r (S.coin T) ≤ mixPower l ζ r (S.choice T) - ζ ∧
      (mixPower l ζ r (S.coin T) = mixPower l ζ r (S.choice T) - ζ ↔
        regKlyubin ζ r S = regKlyubin ζ r T) := by
  have a := options_coin hζ hr hS hT
  have b := regKlyubin_coin_le hζ hr hS hT
  have h1' : 0 < 1 - l := sub_pos.2 h1
  rw [← regKlyubin_coin_eq_iff hζ hr hS hT]
  simp only [mixPower]
  rw [a]
  have b' := mul_le_mul_of_nonneg_left b h1'.le
  refine ⟨by linarith, fun h => mul_left_cancel₀ h1'.ne' (by linarith), fun h => ?_⟩
  rw [h]
  ring

/-- **the cost is exactly `ζ` also for two situations that are not equally good**: a fair lot
between a free choice of 1 bit and a sure outcome, and a lot in which a free choice of 2 bits has
the chance 1/4. The version of the EMPO paper gives half a bit to both, the mix gives more to the
second.

* `h0`, `h1`: the weight lies strictly between 0 and 1
* `hζ`, `hr`: `ζ ≥ 1`, `r ≥ 0`
* `l`: the weight (implicit)
* `ζ`, `r`: the two numbers (implicit)

The result: both situations have their laws, a coin between them costs exactly `ζ`, and the first is
worth less than the second. -/
theorem mixPower_coin_example (h0 : 0 < l) (h1 : l < 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    (luckyChoice (1 / 2) 1).Ok ∧ (luckyChoice (1 / 4) 2).Ok ∧
      mixPower l ζ r ((luckyChoice (1 / 2) 1).coin (luckyChoice (1 / 4) 2))
        = mixPower l ζ r ((luckyChoice (1 / 2) 1).choice (luckyChoice (1 / 4) 2)) - ζ ∧
      mixPower l ζ r (luckyChoice (1 / 2) 1) < mixPower l ζ r (luckyChoice (1 / 4) 2) := by
  obtain ⟨⟨hA, sA, hA2⟩, hB, sB, hB2⟩ := ends_axioms hζ hr
  have hh : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
  have hq : (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 := by norm_num
  have oS := ok_luckyChoice hh.1 hh.2 1
  have oT := ok_luckyChoice hq.1 hq.2 2
  have b1 := (ends_luckyChoice hζ hr).2
  have b2 : regKlyubin ζ r (luckyChoice (1 / 4) 2) = 1 / 2 := by
    rw [luckyChoice_bits sB hB.optionsAdd hB2 hq.1 hq.2 2]
    norm_num
  have a1 : (2 : ℝ) ^ (ζ * power ζ r (luckyChoice (1 / 2) 1)) = 1 / 2 * 2 ^ 1 + (1 - 1 / 2) :=
    luckyChoice_options sA hA.optionsAdd hA2 hh.1 hh.2 1
  have a2 : (2 : ℝ) ^ (ζ * power ζ r (luckyChoice (1 / 4) 2)) = 1 / 4 * 2 ^ 2 + (1 - 1 / 4) :=
    luckyChoice_options sA hA.optionsAdd hA2 hq.1 hq.2 2
  refine ⟨oS, oT, (mixPower_coin_le h1 hζ hr oS oT).2.2 (b1.trans b2.symm), ?_⟩
  have lt : ζ * power ζ r (luckyChoice (1 / 2) 1) < ζ * power ζ r (luckyChoice (1 / 4) 2) := by
    rw [← Real.rpow_lt_rpow_left_iff one_lt_two, a1, a2]
    norm_num
  rw [mixPower, mixPower, b1, b2]
  linarith [mul_lt_mul_of_pos_left lt h0]

/-- **so the mix fails the axiom that a coin costs at least the unit, and exactly the unit if and
only if both sides are equally good.**

* `h0`, `h1`: the weight lies strictly between 0 and 1
* `hζ`, `hr`: `ζ ≥ 1`, `r ≥ 0`
* `l`: the weight (implicit)
* `ζ`, `r`: the two numbers (implicit)

The result is the negation of the axiom. -/
theorem not_coinAtLeast_mixPower (h0 : 0 < l) (h1 : l < 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    ¬ AxiomCoinAtLeast (mixPower l ζ r) := by
  rintro ⟨u, -, hu⟩
  have o1 := ok_sure (a := 1) one_pos (le_refl (0 : ℝ))
  obtain ⟨oS, oT, e, lt⟩ := mixPower_coin_example h0 h1 hζ hr
  have u1 : u = ζ := by
    linarith [(hu _ _ o1 o1).2.2 rfl, (mixPower_coin_le h1 hζ hr o1 o1).2.2 rfl]
  exact lt.ne ((hu _ _ oS oT).2.1 (u1.symm ▸ e))

end GoalFree

end SafeAgents
