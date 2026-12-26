import Trial.GoalFree.Own
import Trial.GoalFree.Capacity

/-!
# Power without goals: which axioms cannot be left out (trial, for review)

An axiom of the list `GoalFreeAxioms` cannot be left out if some metric meets the other four and
not this one. The examples:

| Left out | A metric that meets the other four and not this one | Theorem |
|---|---|---|
| `AxiomUnsteered` | `power ζ 0` for `0 < ζ < 1` | `unsteered_needed` |
| `AxiomMorePlans` | `meanPower ζ r`, for `ζ ≥ 1`, `r ≥ 0` | in `NeededPlans.lean` |
| `AxiomOneAfterOther` | `power ζ r + 1`, for `ζ ≥ 1`, `r ≥ 0` | `oneAfterOther_needed` |
| `AxiomSeenLot` | `greatestRate r`, for `r ≥ 0` | `seenLot_needed` |
| `AxiomLotForChoice` | `klyubin` | `lotForChoice_needed` |

`greatestRate r` reads the one outcome whose discounted greatest chance is largest in proportion to
its volume: `log₂ max_y e^(−r d_y) m_y / v_y`. It is the limit of `power ζ r` for `ζ → ∞`
(`tendsto_power_greatestRate`). After a lot that is seen it is the greatest of the values that the
lot may bring (`greatestRate_lot`), and that is a mean on no strictly increasing scale.

Klyubin's empowerment does not meet the last axiom with the unit left open either (`AxiomLotLoss`,
`not_lotLoss_klyubin` in `Capacity.lean`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `chanceRate`, `greatestRate`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

/-! ### Two examples from the verdicts -/

/-- **`AxiomUnsteered` cannot be left out**: the note's metric with `ζ < 1`, without a discount,
meets the other four axioms and not this one.

* `h0`, `h1`: `0 < ζ`; `ζ < 1`
* `ζ`: the exponent, with `h0`, `h1`: it lies strictly between 0 and 1

The result is the negation of the axiom and the conjunction of the other four. -/
theorem unsteered_needed {ζ : ℝ} (h0 : 0 < ζ) (h1 : ζ < 1) : ¬ AxiomUnsteered (power ζ 0) ∧
    AxiomMorePlans (power ζ 0) ∧ AxiomOneAfterOther (power ζ 0) ∧ AxiomSeenLot (power ζ 0) ∧
      AxiomLotForChoice (power ζ 0) :=
  ⟨fun h => absurd ((unsteered_iff h0 0).1 h).1 (not_le.2 h1), power_rest h0 0⟩

/-- **`AxiomLotForChoice` cannot be left out**: Klyubin's empowerment meets the other four axioms
and not this one.

The result is the negation of the axiom and the list of the other four. -/
theorem lotForChoice_needed : ¬ AxiomLotForChoice klyubin ∧ AxiomsShared klyubin :=
  ⟨not_lotForChoice_klyubin, klyubin_shared⟩

/-! ### A shift of the scale -/

/-- **`AxiomOneAfterOther` cannot be left out**: the note's metric plus 1 meets the other four
axioms and not this one.

* `hζ`, `hr`: `1 ≤ ζ`; `0 ≤ r`
* `ζ`: the exponent, with `hζ`: at least 1
* `r`: the rate, with `hr`: not negative

The result is the negation of the axiom and the conjunction of the other four. -/
theorem oneAfterOther_needed {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    ¬ AxiomOneAfterOther (fun S => power ζ r S + 1) ∧ AxiomUnsteered (fun S => power ζ r S + 1) ∧
      AxiomMorePlans (fun S => power ζ r S + 1) ∧ AxiomSeenLot (fun S => power ζ r S + 1) ∧
        AxiomLotForChoice fun S => power ζ r S + 1 := by
  obtain ⟨⟨h1, h2, h3, ⟨φ, hφ, h4⟩⟩, h6⟩ := power_axioms hζ hr
  have o : (sure 1 0).Ok := ok_sure one_pos le_rfl
  refine ⟨fun H => ?_, fun S Ω _ κ d hS hκ hz hd => ?_, fun Ω _ v d M L hv hd hM hL h => ?_,
    ⟨fun x => φ (x - 1), fun a b h => hφ (sub_lt_sub_right h 1), fun C _ γ S h0 h1 hS => ?_⟩,
    fun S T hS hT => ?_⟩
  · have a : power ζ r ((sure 1 0).andThen (sure 1 0)) + 1
        = power ζ r (sure 1 0) + 1 + (power ζ r (sure 1 0) + 1) := H _ _ o o
    have b := h3 (sure 1 0) (sure 1 0) o o
    linarith
  · exact add_le_add (h1 S Ω κ d hS hκ hz hd) le_rfl
  · exact add_le_add (h2 Ω v d M L hv hd hM hL h) le_rfl
  · show φ (power ζ r (lot γ S) + 1 - 1) = ∑ c, γ c * φ (power ζ r (S c) + 1 - 1)
    simp only [add_sub_cancel_right]
    exact h4 C γ S h0 h1 hS
  · show power ζ r (S.coin T) + 1 = power ζ r (S.choice T) + 1 - 1
    rw [h6 S T hS hT]
    ring

/-! ### The greatest chance per volume -/

/-- **the discounted greatest chance of an outcome in proportion to its volume.**

* `r`: the rate at which later outcomes count less
* `S`: the situation
* `y`: the outcome

The result is a real. -/
noncomputable def chanceRate (r : ℝ) (S : Situation) (y : S.Out) : ℝ :=
  Real.exp (-(r * S.delay y)) * S.menu.reach y / S.vol y

/-- **The greatest chance per volume**, in bits: `log₂ max_y e^(−r d_y) m_y / v_y`, with `m_y` the
greatest chance of the outcome `y` over all plans. It reads one outcome only.

* `r`: the rate at which later outcomes count less
* `S`: the situation

The result is a real, in bits. -/
noncomputable def greatestRate (r : ℝ) (S : Situation) : ℝ :=
  Real.logb 2 (⨆ y, chanceRate r S y)

/-- the rate of one outcome is at most the greatest.

* `r`: the rate of the discount
* `S`: the situation
* `y`: the outcome

The result is the inequality. -/
theorem chanceRate_le (r : ℝ) (S : Situation) (y : S.Out) :
    chanceRate r S y ≤ ⨆ y, chanceRate r S y := le_ciSup (Set.finite_range _).bddAbove y

/-- a rate is not negative.

* `hS`: `S.Ok`
* `r`: the rate of the discount
* `S`: the situation, with `hS`: its laws
* `y`: the outcome

The result is the inequality. -/
theorem chanceRate_nonneg (r : ℝ) {S : Situation} (hS : S.Ok) (y : S.Out) :
    0 ≤ chanceRate r S y := div_nonneg (chance_nonneg r hS y) (hS.vol y).le

/-- **the greatest rate is attained, and it is positive.**

* `hS`: `S.Ok`
* `r`: the rate of the discount
* `S`: the situation, with `hS`: its laws

The result is an outcome that attains it, and the inequality. -/
theorem exists_chanceRate (r : ℝ) {S : Situation} (hS : S.Ok) :
    (∃ y, chanceRate r S y = ⨆ y, chanceRate r S y) ∧ 0 < ⨆ y, chanceRate r S y := by
  obtain ⟨i⟩ := S.menu.ne
  have h : ∃ y, 0 < S.menu.law i y := by
    by_contra! h
    have h1 := Finset.sum_nonpos fun y (_ : y ∈ Finset.univ) => h y
    rw [(hS.menu i).2] at h1
    linarith
  obtain ⟨y, hy⟩ := h
  have : Nonempty S.Out := ⟨y⟩
  exact ⟨exists_eq_ciSup_of_finite, (div_pos (mul_pos (Real.exp_pos _)
    (hy.trans_le (S.menu.le_reach y i))) (hS.vol y)).trans_le (chanceRate_le r S y)⟩

/-- a bound of all rates bounds the greatest one.

* `hS`, `h`: `S.Ok`; `∀ (y : S.Out), GoalFree.chanceRate r S y ≤ c`
* `r`: the rate of the discount
* `S`: the situation, with `hS`: its laws
* `c`: the bound, with `h`: it holds for every outcome

The result is the inequality. -/
theorem iSup_chanceRate_le (r : ℝ) {S : Situation} (hS : S.Ok) {c : ℝ}
    (h : ∀ y, chanceRate r S y ≤ c) : ⨆ y, chanceRate r S y ≤ c := by
  obtain ⟨y, hy⟩ := (exists_chanceRate r hS).1
  exact hy ▸ h y

/-- if the greatest rate is at most `2^b` times another, the metric is at most `b` bits higher.

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `r`: the rate of the discount
* `S`, `T`: the situations, with `hS`, `hT`: their laws
* `b`: the number of bits
* `h`: the inequality between the greatest rates

The result is the inequality between the metrics. -/
theorem greatestRate_le {r : ℝ} {S T : Situation} (hS : S.Ok) (hT : T.Ok) {b : ℝ}
    (h : ⨆ y, chanceRate r S y ≤ 2 ^ b * ⨆ y, chanceRate r T y) :
    greatestRate r S ≤ greatestRate r T + b := by
  have pS := (exists_chanceRate r hS).2
  have pT := (exists_chanceRate r hT).2
  have p := Real.rpow_pos_of_pos (two_pos (α := ℝ)) b
  have h1 := (Real.logb_le_logb one_lt_two pS (mul_pos p pT)).2 h
  rw [Real.logb_mul p.ne' pT.ne', Real.logb_rpow two_pos (by norm_num)] at h1
  unfold greatestRate
  linarith

/-- the case of `greatestRate_le` without a factor.

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `r`: the rate of the discount
* `S`, `T`: the situations, with `hS`, `hT`: their laws
* `h`: the inequality between the greatest rates

The result is the inequality between the metrics. -/
theorem greatestRate_mono {r : ℝ} {S T : Situation} (hS : S.Ok) (hT : T.Ok)
    (h : ⨆ y, chanceRate r S y ≤ ⨆ y, chanceRate r T y) :
    greatestRate r S ≤ greatestRate r T :=
  (Real.logb_le_logb one_lt_two (exists_chanceRate r hS).2 (exists_chanceRate r hT).2).2 h

/-- **the greatest chance per volume is the limit of the note's metric for `ζ → ∞`.**

* `hS`: `S.Ok`
* `r`: the rate of the discount, any real
* `S`: the situation, with `hS`: its laws

The result is the limit. -/
theorem tendsto_power_greatestRate (r : ℝ) {S : Situation} (hS : S.Ok) :
    Filter.Tendsto (fun ζ => power ζ r S) Filter.atTop (nhds (greatestRate r S)) := by
  obtain ⟨⟨y, hy⟩, hm⟩ := exists_chanceRate r hS
  have e : ∀ ζ, value ζ r S = ∑ y, S.vol y * chanceRate r S y ^ ζ := fun ζ =>
    Finset.sum_congr rfl fun y _ => by
      rw [chanceRate, Real.div_rpow (chance_nonneg r hS y) (hS.vol y).le,
        Real.rpow_sub (hS.vol y), Real.rpow_one]
      ring
  have hV : 0 < ∑ y, S.vol y := (hS.vol y).trans_le
    (Finset.single_le_sum (fun y _ => (hS.vol y).le) (Finset.mem_univ y))
  have lg : ∀ ζ A : ℝ, 0 < ζ → 0 < A → 1 / ζ * Real.logb 2 (A * (⨆ y, chanceRate r S y) ^ ζ)
      = 1 / ζ * Real.logb 2 A + greatestRate r S := fun ζ A hζ hA => by
    rw [Real.logb_mul hA.ne' (Real.rpow_pos_of_pos hm ζ).ne', Real.logb_rpow_eq_mul_logb_of_pos hm,
      greatestRate]
    field_simp
  have lo : ∀ ζ : ℝ, 1 ≤ ζ → 1 / ζ * Real.logb 2 (S.vol y) + greatestRate r S ≤ power ζ r S :=
    fun ζ hζ => by
      have h0 := zero_lt_one.trans_le hζ
      rw [← lg ζ _ h0 (hS.vol y), power, e]
      refine mul_le_mul_of_nonneg_left ((Real.logb_le_logb one_lt_two
        (mul_pos (hS.vol y) (Real.rpow_pos_of_pos hm ζ)) ?_).2 ?_) (one_div_pos.2 h0).le
      · exact e ζ ▸ value_pos ζ r hS
      · rw [← hy]
        exact Finset.single_le_sum (f := fun y => S.vol y * chanceRate r S y ^ ζ) (fun y _ =>
          mul_nonneg (hS.vol y).le (Real.rpow_nonneg (chanceRate_nonneg r hS y) ζ))
          (Finset.mem_univ y)
  have up : ∀ ζ : ℝ, 1 ≤ ζ → power ζ r S ≤ 1 / ζ * Real.logb 2 (∑ y, S.vol y) + greatestRate r S :=
    fun ζ hζ => by
      have h0 := zero_lt_one.trans_le hζ
      rw [← lg ζ _ h0 hV, power]
      refine mul_le_mul_of_nonneg_left ((Real.logb_le_logb one_lt_two (value_pos ζ r hS)
        (mul_pos hV (Real.rpow_pos_of_pos hm ζ))).2 ?_) (one_div_pos.2 h0).le
      rw [e, Finset.sum_mul]
      exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (chanceRate_nonneg r hS y) (chanceRate_le r S y) h0.le) (hS.vol y).le
  have lim : ∀ c : ℝ, Filter.Tendsto (fun ζ : ℝ => 1 / ζ * c + greatestRate r S) Filter.atTop
      (nhds (greatestRate r S)) := fun c => by
    have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const c).add_const (greatestRate r S)
    simpa using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim _) (lim _)
    (Filter.eventually_atTop.2 ⟨1, lo⟩) (Filter.eventually_atTop.2 ⟨1, up⟩)

/-- **a change of the outcome that nobody steers does not raise the greatest chance per volume.**

* `hr`: `0 ≤ r`
* `r`: the rate of the discount, with `hr`: not negative

The result is the first axiom for this metric. -/
theorem greatestRate_unsteered {r : ℝ} (hr : 0 ≤ r) : AxiomUnsteered (greatestRate r) := by
  intro S Ω _ κ d hS hκ hz hd
  have hN := hS.noise hκ hz hd
  refine greatestRate_mono hN hS (iSup_chanceRate_le r hN fun z => ?_)
  have hw : 0 < through κ S.vol z := hN.vol z
  show Real.exp (-(r * d z)) * (S.menu.garble κ).reach z / through κ S.vol z ≤ _
  rw [div_le_iff₀ hw]
  refine (chance_noise_le hr hS hκ.1 hd z).trans ?_
  show _ ≤ (⨆ y, chanceRate r S y) * ∑ y, S.vol y * κ y z
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have h := (div_le_iff₀ (hS.vol y)).1 (chanceRate_le r S y)
  calc κ y z * (Real.exp (-(r * S.delay y)) * S.menu.reach y)
      ≤ κ y z * ((⨆ y, chanceRate r S y) * S.vol y) := mul_le_mul_of_nonneg_left h (hκ.1 y z)
    _ = _ := by ring

/-- **the greatest chances per volume of two situations, one after the other, add up in bits.**

* `r`: the rate of the discount, any real

The result is the third axiom for this metric. -/
theorem greatestRate_oneAfterOther (r : ℝ) : AxiomOneAfterOther (greatestRate r) := by
  intro S T hS hT
  have e : ∀ y z, chanceRate r (S.andThen T) (y, z) = chanceRate r S y * chanceRate r T z :=
    fun y z => by
      show Real.exp (-(r * (S.delay y + T.delay z))) * (S.andThen T).menu.reach (y, z)
        / (S.vol y * T.vol z) = _
      rw [reach_andThen hS hT, chanceRate, chanceRate, div_mul_div_comm,
        show -(r * (S.delay y + T.delay z)) = -(r * S.delay y) + -(r * T.delay z) by ring,
        Real.exp_add]
      congr 1
      ring
  obtain ⟨⟨y, hy⟩, pS⟩ := exists_chanceRate r hS
  obtain ⟨⟨z, hz⟩, pT⟩ := exists_chanceRate r hT
  have h : ⨆ x, chanceRate r (S.andThen T) x
      = (⨆ y, chanceRate r S y) * ⨆ z, chanceRate r T z := by
    refine le_antisymm (iSup_chanceRate_le r (hS.andThen hT) ?_) ?_
    · rintro ⟨y, z⟩
      rw [e]
      exact mul_le_mul (chanceRate_le r S y) (chanceRate_le r T z) (chanceRate_nonneg r hT z) pS.le
    · rw [← hy, ← hz, ← e]
      exact chanceRate_le r (S.andThen T) (y, z)
  rw [greatestRate, h, Real.logb_mul pS.ne' pT.ne']
  rfl

/-- **a fair lot in the place of a choice halves the greatest chance per volume.**

* `r`: the rate of the discount, any real

The result is the fifth axiom for this metric. -/
theorem greatestRate_lotForChoice (r : ℝ) : AxiomLotForChoice (greatestRate r) := by
  intro S T hS hT
  have hc := hS.coin hT
  have hd := hS.choice hT
  obtain ⟨-, h1, h2⟩ := apart_ok hS.menu hT.menu
  have e : ∀ y, chanceRate r (S.coin T) y * 2 = chanceRate r (S.choice T) y := by
    rintro (y | z)
    · show Real.exp (-(r * S.delay y)) * (S.coin T).menu.reach (Sum.inl y) / S.vol y * 2
        = Real.exp (-(r * S.delay y)) * (S.menu.apart T.menu).reach (Sum.inl y) / S.vol y
      rw [reach_coin.1, h1]
      ring
    · show Real.exp (-(r * T.delay z)) * (S.coin T).menu.reach (Sum.inr z) / T.vol z * 2
        = Real.exp (-(r * T.delay z)) * (S.menu.apart T.menu).reach (Sum.inr z) / T.vol z
      rw [reach_coin.2, h2]
      ring
  have h : (⨆ y, chanceRate r (S.coin T) y) * 2 = ⨆ y, chanceRate r (S.choice T) y := by
    refine le_antisymm ?_ (iSup_chanceRate_le r hd fun y => ?_)
    · obtain ⟨y, hy⟩ := (exists_chanceRate r hc).1
      rw [← hy, e]
      exact chanceRate_le r (S.choice T) y
    · exact (e y).symm.le.trans
        (mul_le_mul_of_nonneg_right (chanceRate_le r (S.coin T) y) zero_le_two)
  rw [greatestRate, greatestRate, ← h, Real.logb_mul (exists_chanceRate r hc).2.ne' two_ne_zero,
    Real.logb_self_eq_one one_lt_two, add_sub_cancel_right]

/-- after a lot that is seen each outcome keeps its rate: the lot takes its chance and its volume by
the same factor.

* `[Fintype C]`: `C` is finite
* `h0`: `∀ (c : C), 0 < γ c`
* `r`: the rate of the discount, any real
* `C`: the results of the lot, finitely many (implicit)
* `γ`: the chance of each result (implicit), with `h0`: positive
* `S`: the situation after each result
* `c`, `y`: the result of the lot and the outcome after it

The result is the equation. -/
theorem chanceRate_lot (r : ℝ) {C : Type} [Fintype C] {γ : C → ℝ} (h0 : ∀ c, 0 < γ c)
    (S : C → Situation) (c : C) (y : (S c).Out) :
    chanceRate r (lot γ S) ⟨c, y⟩ = chanceRate r (S c) y := by
  show Real.exp (-(r * (S c).delay y)) * (lot γ S).menu.reach ⟨c, y⟩ / (γ c * (S c).vol y) = _
  rw [reach_lot fun c => (h0 c).le, mul_left_comm, mul_div_mul_left _ _ (h0 c).ne']
  rfl

/-- **after a lot that is seen the greatest chance per volume is the greatest of the values that the
lot may bring.**

* `[Fintype C]`: `C` is finite
* `h0`, `h1`, `hS`: `∀ (c : C), 0 < γ c`; `∑ c, γ c = 1`; `∀ (c : C), (S c).Ok`
* `r`: the rate of the discount, any real
* `C`: the results of the lot, finitely many (implicit)
* `γ`: the chance of each result (implicit), with `h0`: positive, `h1`: their sum is 1
* `S`: the situation after each result (implicit), with `hS`: their laws

The result is the inequality for each result, and a result with the equation. -/
theorem greatestRate_lot (r : ℝ) {C : Type} [Fintype C] {γ : C → ℝ} {S : C → Situation}
    (h0 : ∀ c, 0 < γ c) (h1 : ∑ c, γ c = 1) (hS : ∀ c, (S c).Ok) :
    (∀ c, greatestRate r (S c) ≤ greatestRate r (lot γ S)) ∧
      ∃ c, greatestRate r (S c) = greatestRate r (lot γ S) := by
  have hL := ok_lot h0 h1 hS
  have le : ∀ c, greatestRate r (S c) ≤ greatestRate r (lot γ S) := fun c =>
    greatestRate_mono (hS c) hL (iSup_chanceRate_le r (hS c) fun y =>
      (chanceRate_lot r h0 S c y).symm.le.trans (chanceRate_le r (lot γ S) ⟨c, y⟩))
  obtain ⟨⟨c, y⟩, h⟩ := (exists_chanceRate r hL).1
  refine ⟨le, c, le_antisymm (le c) (greatestRate_mono hL (hS c) ?_)⟩
  rw [← h, chanceRate_lot r h0]
  exact chanceRate_le r (S c) y

/-- the greatest chance per volume of one sure outcome that comes at once is the smallness of its
volume, in bits.

* `r`: the rate of the discount, any real
* `a`: the volume

The result is the equation. -/
theorem greatestRate_sure (r a : ℝ) : greatestRate r (sure a 0) = -Real.logb 2 a := by
  have h : ∀ y, chanceRate r (sure a 0) y = a⁻¹ := fun y => by
    have h1 : (sure a 0).menu.reach y = 1 := by
      obtain ⟨_, hi⟩ := (sure a 0).menu.exists_reach y
      exact hi
    show Real.exp (-(r * 0)) * (sure a 0).menu.reach y / a = a⁻¹
    rw [h1, mul_zero, neg_zero, Real.exp_zero, one_mul, one_div]
  have : Nonempty (sure a 0).Out := ⟨()⟩
  rw [greatestRate, iSup_congr h, ciSup_const, Real.logb_inv]

/-- **after a lot that is seen the greatest chance per volume is the mean on no scale**: a fair lot
between one sure outcome of volume 1 (0 bits) and one of volume 1/2 (one bit) gives one bit.

* `r`: the rate of the discount, any real

The result is the negation of the fourth axiom for this metric. -/
theorem not_seenLot_greatestRate (r : ℝ) : ¬ AxiomSeenLot (greatestRate r) := by
  rintro ⟨φ, hφ, H⟩
  have h0 : ∀ _ : Bool, (0 : ℝ) < 1 / 2 := fun _ => one_half_pos
  have h1 : ∑ _ : Bool, (1 / 2 : ℝ) = 1 := by norm_num
  have hS : ∀ b : Bool, (sure (cond b 1 2⁻¹) 0).Ok := fun b =>
    ok_sure (by cases b <;> norm_num) le_rfl
  have e1 : greatestRate r (sure (cond true 1 2⁻¹) 0) = 0 := by
    rw [greatestRate_sure]
    simp
  have e2 : greatestRate r (sure (cond false 1 2⁻¹) 0) = 1 := by
    rw [greatestRate_sure]
    simp
  have e3 : greatestRate r (lot (fun _ : Bool => (1 / 2 : ℝ)) fun b => sure (cond b 1 2⁻¹) 0)
      = 1 := by
    obtain ⟨le, c, hc⟩ := greatestRate_lot r h0 h1 hS
    cases c
    · exact hc.symm.trans e2
    · have h := le false
      rw [← hc, e1, e2] at h
      linarith
  have h := H Bool (fun _ => 1 / 2) (fun b => sure (cond b 1 2⁻¹) 0) h0 h1 hS
  rw [e3, Fintype.sum_bool, e1, e2] at h
  have h3 := hφ (zero_lt_one' ℝ)
  linarith

/-- **`AxiomSeenLot` cannot be left out**: the greatest chance per volume meets the other four
axioms and not this one.

* `hr`: `0 ≤ r`
* `r`: the rate of the discount, with `hr`: not negative

The result is the negation of the axiom and the conjunction of the other four. -/
theorem seenLot_needed {r : ℝ} (hr : 0 ≤ r) : ¬ AxiomSeenLot (greatestRate r) ∧
    AxiomUnsteered (greatestRate r) ∧ AxiomMorePlans (greatestRate r) ∧
      AxiomOneAfterOther (greatestRate r) ∧ AxiomLotForChoice (greatestRate r) := by
  refine ⟨not_seenLot_greatestRate r, greatestRate_unsteered hr, ?_, greatestRate_oneAfterOther r,
    greatestRate_lotForChoice r⟩
  · intro Ω _ v d M L hv hd hM hL h
    have h1 : Situation.Ok ⟨Ω, M, v, d⟩ := ⟨hM, hv, hd⟩
    have h2 : Situation.Ok ⟨Ω, L, v, d⟩ := ⟨hL, hv, hd⟩
    refine greatestRate_mono h1 h2 (iSup_chanceRate_le r h1 fun y =>
      le_trans ?_ (chanceRate_le r ⟨Ω, L, v, d⟩ y))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (reach_within_le h y)
      (Real.exp_pos _).le) (hv y).le

end GoalFree

end SafeAgents
