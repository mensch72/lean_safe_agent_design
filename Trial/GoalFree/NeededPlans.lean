import Trial.GoalFree.SituationsOk

/-!
# Trial: Power without goals: that further plans do not lower power cannot be left out

The metric of this file meets every axiom of the list `GoalFreeAxioms` but `AxiomMorePlans`. (The
other axioms are treated in `Needed.lean`.) The metric of the published note reads the greatest
chance of each outcome over all plans. This one reads the mean chance over the plans that can bring
the outcome about at all, as if one of these plans were drawn at random:

`meanPower ζ r = (1/ζ) log₂ ∑_y v_y^(1−ζ) (e^(−r d_y) n_y)^ζ`, with `n_y = meanChance S.menu y`.

| Construction | The mean chance of an outcome |
|---|---|
| two situations one after the other, `andThen` | is the product (`meanChance_andThen`) |
| a lot that is seen, `lot` | takes the chance of the result as a factor (`meanChance_lot`) |
| the choice between two situations, `choice` | stays (`meanChance_choice`) |
| a fair lot in the place of this choice, `coin` | is halved (`meanChance_coin`) |
| a change `κ` that nobody steers, `noise` | is at most `∑_y κ(y, z) n_y`, for the new outcome `z` |

(The last row is `meanChance_garble_le`.)

**Verdicts:**

* `meanPower_unsteered`: `AxiomUnsteered` holds for `ζ ≥ 1` and `r ≥ 0`.
* `meanPower_rest`: `AxiomOneAfterOther`, `AxiomSeenLot` and `AxiomLotForChoice` hold for every
  `ζ > 0` and every `r`.
* `not_morePlans_meanPower`: `AxiomMorePlans` fails for every `ζ > 0` and every `r`. The example:
  the human can bring about each of two outcomes for sure; a further plan, a fair toss between the
  two, lowers both mean chances from 1 to 3/4.
* `morePlans_needed`: all this together, for `ζ ≥ 1` and `r ≥ 0`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `meanNonzero`, `meanChance`, `meanValue`, `meanPower`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

/-! ### The mean of the values that are not 0 -/

open Classical in
/-- **The mean of those values of a function that are not 0** (0, if there are none).

* `[Fintype I]`: `I` is finite
* `I`: the finite type on which it is defined (implicit)
* `f`: the function

The result is a real. -/
noncomputable def meanNonzero {I : Type} [Fintype I] (f : I → ℝ) : ℝ :=
  (∑ i, f i) / (Finset.univ.filter fun i => f i ≠ 0).card

open Classical in
/-- the same mean, with the number of the values written as a sum: `x * x⁻¹` is 1 for `x ≠ 0`, and
0 for `x = 0`.

* `[Fintype I]`: `I` is finite
* `I`: the finite type (implicit)
* `f`: the function

The result is the equation. -/
theorem meanNonzero_eq {I : Type} [Fintype I] (f : I → ℝ) :
    meanNonzero f = (∑ i, f i) / ∑ i, f i * (f i)⁻¹ := by
  rw [meanNonzero, Finset.card_filter, Nat.cast_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by by_cases h : f i = 0 <;> simp [h]

/-- this mean of a constant is the constant.

* `[Fintype I]`, `[Nonempty I]`: `I` is finite; `I` is not empty
* `I`: the finite type, not empty (implicit)
* `k`: the constant

The result is the equation. -/
theorem meanNonzero_const {I : Type} [Fintype I] [Nonempty I] (k : ℝ) :
    meanNonzero (fun _ : I => k) = k := by
  rw [meanNonzero_eq]
  by_cases h : k = 0 <;> simp [h]

/-- this mean of a product, one factor for each part of a pair, is the product of the means.

* `[Fintype I]`, `[Fintype J]`: `I` is finite; `J` is finite
* `I`, `J`: the finite types (implicit)
* `f`, `g`: the two factors

The result is the equation. -/
theorem meanNonzero_prod {I J : Type} [Fintype I] [Fintype J] (f : I → ℝ) (g : J → ℝ) :
    meanNonzero (fun x : I × J => f x.1 * g x.2) = meanNonzero f * meanNonzero g := by
  rw [meanNonzero_eq, meanNonzero_eq, meanNonzero_eq, div_mul_div_comm, Finset.sum_mul_sum,
    Finset.sum_mul_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [mul_inv, mul_mul_mul_comm]

/-- over all tables this mean of a function that reads the entry at one place only is the mean over
the entries at this place; a constant factor goes through.

* `B`: what may stand at each place (implicit)
* `[Fintype C]`, `[(c : C) → Fintype (B c)]`, `[∀ (c : C), Nonempty (B c)]`, `[Fintype ((c : C) → B
  c)]`: `C` is finite; each `B c` is finite; each `B c` is not empty; `((c : C) → B c)` is finite
* `C`: the places, finitely many (implicit), `B`: what may stand at each place (implicit)
* `c`: the place
* `f`: the function of the entry at `c`
* `k`: the factor

The result is the equation. -/
theorem meanNonzero_at {C : Type} [Fintype C] {B : C → Type} [∀ c, Fintype (B c)]
    [∀ c, Nonempty (B c)] [Fintype (∀ c, B c)] (c : C) (f : B c → ℝ) (k : ℝ) :
    meanNonzero (fun i : ∀ c, B c => f (i c) * k) = meanNonzero f * k := by
  classical
  have h := meanNonzero_prod f fun _ : (∀ j : {j // j ≠ c}, B j) => k
  rw [meanNonzero_const] at h
  rw [← h, meanNonzero_eq, meanNonzero_eq]
  exact congrArg₂ (· / ·) (Equiv.sum_comp (Equiv.piSplitAt c B) fun x => f x.1 * k)
    (Equiv.sum_comp (Equiv.piSplitAt c B) fun x => f x.1 * k * (f x.1 * k)⁻¹)

/-! ### The metric -/

/-- **The mean chance of an outcome over the plans that can bring it about**: the sum of its chances
under all plans, divided by the number of the plans under which its chance is not 0.

* `Ω`: the outcomes (implicit)
* `M`: the menu
* `y`: the outcome

The result is a real. -/
noncomputable def meanChance {Ω : Type} (M : Menu Ω) (y : Ω) : ℝ := meanNonzero fun a => M.law a y

/-- **The count of the note's metric with the mean chance in the place of the greatest.**

* `ζ`: the exponent
* `r`: the rate at which later outcomes count less
* `S`: the situation

The result is a real. -/
noncomputable def meanValue (ζ r : ℝ) (S : Situation) : ℝ :=
  ∑ y, S.vol y ^ (1 - ζ) * (Real.exp (-(r * S.delay y)) * meanChance S.menu y) ^ ζ

/-- **The metric of this file**: `(1/ζ) log₂` of the count.

* `ζ`, `r`: the exponent and the rate, as in `meanValue`
* `S`: the situation

The result is a real, in bits. -/
noncomputable def meanPower (ζ r : ℝ) (S : Situation) : ℝ := 1 / ζ * Real.logb 2 (meanValue ζ r S)

/-- a mean chance is not negative.

* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu (implicit), with `hM`: its laws are probability laws
* `y`: the outcome

The result is the inequality. -/
theorem meanChance_nonneg {Ω : Type} [Fintype Ω] {M : Menu Ω} (hM : M.Ok) (y : Ω) :
    0 ≤ meanChance M y :=
  div_nonneg (Finset.sum_nonneg fun i _ => (hM i).1 y) (Nat.cast_nonneg _)

/-- the count is positive.

* `hS`: `S.Ok`
* `ζ`, `r`: the exponent and the rate, any reals
* `S`: the situation (implicit), with `hS`: its laws

The result is the inequality. -/
theorem meanValue_pos (ζ r : ℝ) {S : Situation} (hS : S.Ok) : 0 < meanValue ζ r S := by
  classical
  obtain ⟨i⟩ := S.menu.ne
  obtain ⟨y, hy⟩ : ∃ y, 0 < S.menu.law i y := by
    by_contra! h
    have h1 := Finset.sum_nonpos fun y (_ : y ∈ Finset.univ) => h y
    rw [(hS.menu i).2] at h1
    linarith
  have hm : 0 < meanChance S.menu y := div_pos
    (Finset.sum_pos' (fun i _ => (hS.menu i).1 y) ⟨i, Finset.mem_univ i, hy⟩)
    (Nat.cast_pos.2 (Finset.card_pos.2 ⟨i, by simp [hy.ne']⟩))
  exact Finset.sum_pos' (fun y _ => mul_nonneg (Real.rpow_nonneg (hS.vol y).le _)
    (Real.rpow_nonneg (mul_nonneg (Real.exp_pos _).le (meanChance_nonneg hS.menu y)) _))
    ⟨y, Finset.mem_univ y, mul_pos (Real.rpow_pos_of_pos (hS.vol y) _)
      (Real.rpow_pos_of_pos (mul_pos (Real.exp_pos _) hm) _)⟩

/-- the metric compares two situations as the counts do.

* `hζ`, `hS`, `hT`: `0 < ζ`; `S.Ok`; `T.Ok`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the rate
* `S`, `T`: the situations (implicit), with `hS`, `hT`: their laws

The result is the equivalence. -/
theorem meanPower_le_iff {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {S T : Situation} (hS : S.Ok) (hT : T.Ok) :
    meanPower ζ r S ≤ meanPower ζ r T ↔ meanValue ζ r S ≤ meanValue ζ r T := by
  rw [meanPower, meanPower, mul_le_mul_iff_right₀ (one_div_pos.2 hζ),
    Real.logb_le_logb one_lt_two (meanValue_pos ζ r hS) (meanValue_pos ζ r hT)]

/-! ### The mean chance after each construction -/

/-- **of two situations one after the other the mean chances multiply.**

* `S`, `T`: the situations
* `y`, `z`: an outcome of each

The result is the equation. -/
theorem meanChance_andThen (S T : Situation) (y : S.Out) (z : T.Out) :
    meanChance (S.andThen T).menu (y, z) = meanChance S.menu y * meanChance T.menu z := by
  classical
  have h := meanNonzero_at (B := fun _ : S.Out => T.menu.Opt) y (fun j => T.menu.law j z) 1
  simp only [mul_one] at h
  exact (meanNonzero_prod (fun i => S.menu.law i y) fun g : S.Out → T.menu.Opt =>
    T.menu.law (g y) z).trans (congrArg (meanChance S.menu y * ·) h)

/-- **after a lot that is seen a mean chance takes the chance of the result as a factor.**

* `[Fintype C]`: `C` is finite
* `C`: the results of the lot, finitely many (implicit)
* `γ`: the chance of each result
* `S`: the situation after each result
* `c`, `y`: the result, and an outcome after it

The result is the equation. -/
theorem meanChance_lot {C : Type} [Fintype C] (γ : C → ℝ) (S : C → Situation) (c : C)
    (y : (S c).Out) : meanChance (lot γ S).menu ⟨c, y⟩ = γ c * meanChance (S c).menu y := by
  classical
  have h := meanNonzero_at (B := fun c => (S c).menu.Opt) c (fun j => (S c).menu.law j y) (γ c)
  exact (congrArg meanNonzero (funext fun _ => mul_comm _ _)).trans (h.trans (mul_comm _ _))

/-- **the choice between two situations keeps every mean chance**: the plans of the other situation
cannot bring the outcome about, so they do not count.

* `S`, `T`: the situations

The result is the pair of the equations, for the outcomes of the first and of the second. -/
theorem meanChance_choice (S T : Situation) :
    (∀ y, meanChance (S.choice T).menu (Sum.inl y) = meanChance S.menu y) ∧
      ∀ z, meanChance (S.choice T).menu (Sum.inr z) = meanChance T.menu z := by
  refine ⟨fun y => ?_, fun z => ?_⟩
  · have h : meanChance (S.choice T).menu (Sum.inl y)
        = meanNonzero (Sum.elim (fun i => S.menu.law i y) fun _ : T.menu.Opt => (0 : ℝ)) :=
      congrArg (@meanNonzero (S.menu.Opt ⊕ T.menu.Opt) _) (funext (by rintro (i | j) <;> rfl))
    rw [h, meanChance, meanNonzero_eq, meanNonzero_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp
  · have h : meanChance (S.choice T).menu (Sum.inr z)
        = meanNonzero (Sum.elim (fun _ : S.menu.Opt => (0 : ℝ)) fun j => T.menu.law j z) :=
      congrArg (@meanNonzero (S.menu.Opt ⊕ T.menu.Opt) _) (funext (by rintro (i | j) <;> rfl))
    rw [h, meanChance, meanNonzero_eq, meanNonzero_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp

/-- **a fair lot in the place of the choice halves every mean chance.**

* `S`, `T`: the situations

The result is the pair of the equations, for the outcomes of the first and of the second. -/
theorem meanChance_coin (S T : Situation) :
    (∀ y, meanChance (S.coin T).menu (Sum.inl y) = meanChance S.menu y / 2) ∧
      ∀ z, meanChance (S.coin T).menu (Sum.inr z) = meanChance T.menu z / 2 := by
  refine ⟨fun y => ?_, fun z => ?_⟩
  · have h := meanNonzero_prod (fun i => S.menu.law i y) fun _ : T.menu.Opt => (2⁻¹ : ℝ)
    rw [meanNonzero_const] at h
    exact h
  · have h := meanNonzero_prod (fun _ : S.menu.Opt => (2⁻¹ : ℝ)) fun j => T.menu.law j z
    rw [meanNonzero_const] at h
    exact (congrArg meanNonzero (funext fun _ => div_eq_inv_mul _ _)).trans
      (h.trans (div_eq_inv_mul _ _).symm)

/-- **after a change that nobody steers a mean chance is at most the sum of the old ones, each times
the chance that it leads there.** For a plan that can bring about the old outcome can bring about
the new one too; so the number of the plans that count does not fall.

* `[Fintype Ω]`, `[Fintype Ω']`: `Ω` is finite; `Ω'` is finite
* `hM`, `h0`: `M.Ok`; `∀ (y : Ω) (z : Ω'), 0 ≤ κ y z`
* `Ω`, `Ω'`: the old and the new outcomes, finitely many (implicit)
* `M`: the menu (implicit), with `hM`: its laws are probability laws
* `κ`: the chance of each new outcome after each old one (implicit), with `h0`: not negative
* `z`: the new outcome

The result is the inequality. -/
theorem meanChance_garble_le {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] {M : Menu Ω} (hM : M.Ok)
    {κ : Ω → Ω' → ℝ} (h0 : ∀ y z, 0 ≤ κ y z) (z : Ω') :
    meanChance (M.garble κ) z ≤ ∑ y, κ y z * meanChance M y := by
  classical
  have t0 : ∀ a y, 0 ≤ M.law a y * κ y z := fun a y => mul_nonneg ((hM a).1 y) (h0 y z)
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun y _ => mul_nonneg (h0 y z) (meanChance_nonneg hM y)) ?_
  show ∑ a, ∑ y, M.law a y * κ y z ≤ (∑ y, κ y z * meanChance M y)
    * (Finset.univ.filter fun a => ∑ y, M.law a y * κ y z ≠ 0).card
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.sum_mul, mul_comm, mul_assoc]
  by_cases hk : κ y z = 0
  · rw [hk, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ (h0 y z)
  have h1 : meanChance M y * (Finset.univ.filter fun a => M.law a y ≠ 0).card = ∑ a, M.law a y :=
    div_mul_cancel_of_imp fun h => Finset.sum_eq_zero fun a ha => not_not.1
      (Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 (Nat.cast_eq_zero.1 h)) ha)
  rw [← h1]
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_le_card fun a ha => ?_))
    (meanChance_nonneg hM y)
  rw [Finset.mem_filter] at ha ⊢
  exact ⟨Finset.mem_univ a, (Finset.sum_pos' (fun y _ => t0 a y) ⟨y, Finset.mem_univ y,
    lt_of_le_of_ne (t0 a y) (mul_ne_zero ha.2 hk).symm⟩).ne'⟩

/-! ### The axioms -/

/-- **a change of the outcome that nobody steers does not raise this metric**, for `ζ ≥ 1`, `r ≥ 0`.

* `hζ`, `hr`: `1 ≤ ζ`; `0 ≤ r`
* `ζ`: the exponent (implicit), with `hζ`: at least 1
* `r`: the rate (implicit), with `hr`: not negative

The result is the axiom for this metric. -/
theorem meanPower_unsteered {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    AxiomUnsteered (meanPower ζ r) := by
  intro S Ω _ κ d hS hκ hz hd
  have h0 := zero_lt_one.trans_le hζ
  have hN := hS.noise hκ hz hd
  have n0 := fun y => mul_nonneg (Real.exp_pos (-(r * S.delay y))).le (meanChance_nonneg hS.menu y)
  refine (meanPower_le_iff h0 r hN hS).2 ?_
  have h1 : ∀ z, Real.exp (-(r * d z)) * meanChance (S.menu.garble κ) z
      ≤ ∑ y, κ y z * (Real.exp (-(r * S.delay y)) * meanChance S.menu y) := fun z => by
    refine (mul_le_mul_of_nonneg_left (meanChance_garble_le hS.menu hκ.1 z)
      (Real.exp_pos _).le).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [mul_left_comm]
    by_cases hk : κ y z = 0
    · rw [hk, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
        (neg_le_neg (mul_le_mul_of_nonneg_left (hd y z hk) hr)))
        (meanChance_nonneg hS.menu y)) (hκ.1 y z)
  have h2 : ∀ z, through κ S.vol z ^ (1 - ζ)
        * (Real.exp (-(r * d z)) * meanChance (S.menu.garble κ) z) ^ ζ
      ≤ ∑ y, κ y z * (S.vol y ^ (1 - ζ)
        * (Real.exp (-(r * S.delay y)) * meanChance S.menu y) ^ ζ) := fun z => by
    have h3 := volume_jensen Finset.univ hζ (fun y _ => hκ.1 y z) (fun y _ => hS.vol y)
      fun y _ => n0 y
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg (Real.exp_pos _).le
      (meanChance_nonneg hN.menu z)) (h1 z) h0.le)
      (Real.rpow_nonneg (through_nonneg hκ.1 hS.vol z) _)).trans ?_
    rwa [show through κ S.vol z = ∑ y, κ y z * S.vol y from
      Finset.sum_congr rfl fun y _ => mul_comm _ _]
  show ∑ z : Ω, through κ S.vol z ^ (1 - ζ)
    * (Real.exp (-(r * d z)) * meanChance (S.menu.garble κ) z) ^ ζ ≤ _
  refine (Finset.sum_le_sum fun z _ => h2 z).trans (le_of_eq (Finset.sum_comm.trans ?_))
  exact Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_mul, hκ.2, one_mul]

/-- **three further axioms hold for this metric**, for every `ζ > 0` and every `r`: of two
situations one after the other the powers add up; after a lot that is seen power is the mean, on the
scale `x ↦ 2^(ζ x)`; and a fair lot in the place of a choice costs one bit.

* `hζ`: `0 < ζ`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the rate, any real

The result is the conjunction of the three axioms for this metric. -/
theorem meanPower_rest {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) : AxiomOneAfterOther (meanPower ζ r) ∧
    AxiomSeenLot (meanPower ζ r) ∧ AxiomLotForChoice (meanPower ζ r) := by
  have n0 : ∀ {S : Situation}, S.Ok → ∀ y, 0 ≤ Real.exp (-(r * S.delay y)) * meanChance S.menu y :=
    fun hS y => mul_nonneg (Real.exp_pos _).le (meanChance_nonneg hS.menu y)
  refine ⟨fun S T hS hT => ?_, ⟨fun x => 2 ^ (ζ * x), scale_strict hζ,
    fun C _ γ S h0 h1 hS => ?_⟩, fun S T hS hT => ?_⟩
  · have h : meanValue ζ r (S.andThen T) = meanValue ζ r S * meanValue ζ r T := by
      unfold meanValue
      rw [Finset.sum_mul_sum]
      refine (Fintype.sum_prod_type _).trans
        (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_)
      show (S.vol y * T.vol z) ^ (1 - ζ) * (Real.exp (-(r * (S.delay y + T.delay z)))
        * meanChance (S.andThen T).menu (y, z)) ^ ζ = _
      rw [meanChance_andThen, mul_add, neg_add, Real.exp_add, mul_mul_mul_comm,
        Real.mul_rpow (hS.vol y).le (hT.vol z).le, Real.mul_rpow (n0 hS y) (n0 hT z)]
      ring
    rw [meanPower, meanPower, meanPower, h, Real.logb_mul (meanValue_pos ζ r hS).ne'
      (meanValue_pos ζ r hT).ne', mul_add]
  · have p : ∀ {S : Situation}, S.Ok → (2 : ℝ) ^ (ζ * meanPower ζ r S) = meanValue ζ r S :=
      fun hS => by rw [meanPower, ← mul_assoc, mul_one_div_cancel hζ.ne', one_mul,
        Real.rpow_logb two_pos (by norm_num) (meanValue_pos ζ r hS)]
    show (2 : ℝ) ^ (ζ * meanPower ζ r (lot γ S)) = ∑ c, γ c * 2 ^ (ζ * meanPower ζ r (S c))
    rw [p (ok_lot h0 h1 hS)]
    refine (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun c _ => ?_)
    rw [p (hS c), meanValue, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    show (γ c * (S c).vol y) ^ (1 - ζ)
      * (Real.exp (-(r * (S c).delay y)) * meanChance (lot γ S).menu ⟨c, y⟩) ^ ζ = _
    have e : γ c ^ (1 - ζ) * γ c ^ ζ = γ c := by
      rw [← Real.rpow_add (h0 c), sub_add_cancel, Real.rpow_one]
    rw [meanChance_lot, mul_left_comm, Real.mul_rpow (h0 c).le ((hS c).vol y).le,
      Real.mul_rpow (h0 c).le (n0 (hS c) y)]
    linear_combination ((S c).vol y ^ (1 - ζ)
      * (Real.exp (-(r * (S c).delay y)) * meanChance (S c).menu y) ^ ζ) * e
  · obtain ⟨a1, a2⟩ := meanChance_choice S T
    obtain ⟨b1, b2⟩ := meanChance_coin S T
    have half : ∀ v e c : ℝ, 0 ≤ e * c →
        v ^ (1 - ζ) * (e * (c / 2)) ^ ζ = 2 ^ (-ζ) * (v ^ (1 - ζ) * (e * c) ^ ζ) :=
      fun v e c h => by
        rw [← mul_div_assoc, Real.div_rpow h zero_le_two, Real.rpow_neg zero_le_two]
        ring
    have h : meanValue ζ r (S.coin T) = 2 ^ (-ζ) * meanValue ζ r (S.choice T) := by
      rw [meanValue, meanValue, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      rintro (y | z) -
      · rw [b1, a1]
        exact half _ _ _ (n0 hS y)
      · rw [b2, a2]
        exact half _ _ _ (n0 hT z)
    rw [meanPower, meanPower, h, Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne'
      (meanValue_pos ζ r (hS.choice hT)).ne', Real.logb_rpow two_pos (by norm_num), mul_add,
      mul_neg, one_div_mul_cancel hζ.ne']
    ring

/-- **a further plan can lower this metric.** The human can bring about each of two outcomes for
sure; a further plan, a fair toss between the two, lowers both mean chances from 1 to 3/4.

* `hζ`: `0 < ζ`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the rate, any real

The result is the negation of the axiom. -/
theorem not_morePlans_meanPower {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    ¬ AxiomMorePlans (meanPower ζ r) := fun H => by
  classical
  have hM := (pickOne_ok Bool).1
  have hL : ((pickOne Bool).add fun _ => 1 / 2).Ok :=
    hM.add (fun _ => one_half_pos.le) (by norm_num)
  have h1 : (pickOne Bool).Sub ((pickOne Bool).add fun _ => 1 / 2) := fun i => ⟨some i, rfl⟩
  have h := (meanPower_le_iff hζ r ⟨hM, fun _ => one_pos, fun _ => le_rfl⟩
    ⟨hL, fun _ => one_pos, fun _ => le_rfl⟩).1 (H Bool (fun _ => 1) (fun _ => 0) _ _
      (fun _ => one_pos) (fun _ => le_rfl) hM hL h1.within)
  have v : ∀ (M : Menu Bool) (c : ℝ), (∀ y, meanChance M y = c) →
      meanValue ζ r ⟨Bool, M, fun _ => 1, fun _ => 0⟩ = 2 * c ^ ζ := fun M c hc => by
    show ∑ y : Bool, (1 : ℝ) ^ (1 - ζ) * (Real.exp (-(r * 0)) * meanChance M y) ^ ζ = _
    simp [hc]
  have l : ∀ b y : Bool, (pickOne Bool).law b y = cond (xor b y) 0 1 := fun b y => by
    unfold pickOne acts
    cases b <;> cases y <;> simp
  have e1 : ∀ y, meanChance (pickOne Bool) y = 1 := fun y => by
    have h : meanChance (pickOne Bool) y = meanNonzero fun b : Bool => cond (xor b y) (0 : ℝ) 1 :=
      congrArg (@meanNonzero Bool _) (funext fun b => l b y)
    rw [h, meanNonzero_eq, Fintype.sum_bool, Fintype.sum_bool]
    cases y <;> norm_num
  have e2 : ∀ y, meanChance ((pickOne Bool).add fun _ => 1 / 2) y = 3 / 4 := fun y => by
    have h : meanChance ((pickOne Bool).add fun _ => 1 / 2) y
        = meanNonzero fun i : Option Bool => i.elim (1 / 2 : ℝ) fun b => cond (xor b y) 0 1 :=
      congrArg (@meanNonzero (Option Bool) _) (funext fun i => by cases i; exacts [rfl, l _ y])
    rw [h, meanNonzero_eq, Fintype.sum_option, Fintype.sum_option, Fintype.sum_bool,
      Fintype.sum_bool]
    cases y <;> norm_num
  rw [v _ 1 e1, v _ (3 / 4) e2, Real.one_rpow] at h
  linarith [Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num) hζ]

/-- **`AxiomMorePlans` cannot be left out**: the metric with the mean chance in the place of the
greatest meets the other four axioms of the list and not this one.

* `hζ`, `hr`: `1 ≤ ζ`; `0 ≤ r`
* `ζ`: the exponent (implicit), with `hζ`: at least 1
* `r`: the rate (implicit), with `hr`: not negative

The result is the negation of the axiom and the conjunction of the other four. -/
theorem morePlans_needed {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) : ¬ AxiomMorePlans (meanPower ζ r) ∧
    AxiomUnsteered (meanPower ζ r) ∧ AxiomOneAfterOther (meanPower ζ r) ∧
      AxiomSeenLot (meanPower ζ r) ∧ AxiomLotForChoice (meanPower ζ r) :=
  ⟨not_morePlans_meanPower (zero_lt_one.trans_le hζ) r, meanPower_unsteered hζ hr,
    meanPower_rest (zero_lt_one.trans_le hζ) r⟩

end GoalFree

end SafeAgents
