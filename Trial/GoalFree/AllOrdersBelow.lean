import Trial.GoalFree.AllOrdersSlots
import Trial.GoalFree.OrdersBelow
import SafeAgents.GoalFree.MeanBelow

/-!
# With a mean of negative order after a seen lot, power is at least the capacity of an order below 1

Let `X` meet the list `MenuAxioms`, and let the mean after a seen lot be that of the order `−ρ < 0`
of the numbers of options `2^X`. With `α = 1/(1 + ρ)`, a number between 0 and 1, the theorem of this
file is

`2^(−ρ X(S)) ≤ ∑_y (∑_i p_i W_i(y)^α)^(1/α)` for every way `p` to draw the plan
(`MenuAxioms.le_orderSum`),

and so `2^(−ρ X)` is at most the least such sum (`MenuAxioms.le_leastValue`). The capacity of the
order `α` is `−(1/ρ) log₂` of the least sum, so power is at least this capacity.

**The proof.** The plans are drawn by means of slots. The label that is told is the size of the
chance of the outcome under the plan of the slot, up to a factor of 2 (`MenuAxioms.levels_le`, from
`AllOrdersSlots.lean`). For the situation `n` times in a row the number of sizes grows in proportion
to `n` only, and so the factor that is lost does not matter in the end
(`MenuAxioms.le_slotSum`). Chances that are not multiples of `1/|G|` are reached in a limit.

Definition: `slotSum`.
-/

namespace SafeAgents

open Pool Filter Topology

namespace GoalFree

variable {X : Situation → ℝ} {ρ : ℝ}

/-- the sum of powers with an exponent of at least 1 is at most the power of the sum.

* `hf`, `t1`: `∀ (i : ι), 0 ≤ f i`; `1 ≤ t`
* `ι`: the index (implicit)
* `s`: the finitely many places that are added up
* `f`: the numbers (implicit), with `hf`: not negative
* `t`: the exponent (implicit), with `t1`: at least 1

The result is the inequality. -/
theorem sum_rpow_le_rpow {ι : Type} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {t : ℝ}
    (t1 : 1 ≤ t) : ∑ i ∈ s, f i ^ t ≤ (∑ i ∈ s, f i) ^ t := by
  have t0 : 0 < t := one_pos.trans_le t1
  have h := rpow_sum_le_sum s (fun i => Real.rpow_nonneg (hf i) t) (one_div_pos.2 t0)
    ((div_le_one t0).2 t1)
  have e : ∀ i, (f i ^ t) ^ (1 / t) = f i := fun i => by
    rw [← Real.rpow_mul (hf i), mul_one_div_cancel t0.ne', Real.rpow_one]
  simp only [e] at h
  have h0 : 0 ≤ ∑ i ∈ s, f i ^ t := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hf i) t
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) h t0.le
  rwa [← Real.rpow_mul h0, one_div_mul_cancel t0.ne', Real.rpow_one] at h2

/-- **the sum over the outcomes for a random slot**:
`∑_y ((1/|G|) ∑_s W_{i s}(y)^(1/(1 + ρ)))^(1 + ρ)`.

* `ρ`: the number that fixes the order `α = 1/(1 + ρ)`
* `S`: the situation (implicit)
* `G`: the slots, finitely many (implicit)
* `[Fintype G]`: `G` is finite
* `i`: the plan that each slot stands for

The result is a real. -/
noncomputable def slotSum (ρ : ℝ) {S : Situation} {G : Type} [Fintype G] (i : G → S.menu.Opt) : ℝ :=
  ∑ y, (∑ s, 1 / (Fintype.card G : ℝ) * S.menu.law (i s) y ^ (1 / (1 + ρ))) ^ (1 + ρ)

/-- **the bound with the sizes of the chances as labels.** It loses a factor that grows with the
number `J` of doublings within which the chances lie.

* `[Fintype G]`, `[AddCommGroup G]`: `G` is finite; `G` is a commutative group
* `hX`, `h0`, `hr`, `hS`, `hJ`: `GoalFree.MenuAxioms X`; `0 < ρ`; `GoalFree.AxiomSeenLotMean (-ρ)
  X`; `S.Ok`; `S.WithinBits J`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list, `hr`: after a seen lot it
  takes the mean of order `−ρ`
* `ρ`: the number (implicit), with `h0`: positive
* `S`: the situation (implicit), with `hS`: its laws
* `J`: the number of doublings (implicit), with `hJ`: the bounds
* `G`: the slots (implicit)
* `i`: the plan that each slot stands for

The result is the inequality. -/
theorem MenuAxioms.levels_le (hX : MenuAxioms X) (h0 : 0 < ρ) (hr : AxiomSeenLotMean (-ρ) X)
    {S : Situation} (hS : S.Ok) {J : ℕ} (hJ : S.WithinBits J) {G : Type} [Fintype G]
    [AddCommGroup G] (i : G → S.menu.Opt) :
    (2 : ℝ) ^ (-ρ * X S) ≤ 2 * (2 * J + 1) ^ ρ * slotSum ρ i := by
  have ex : ∀ s y, ∃ k : Fin (2 * J + 1), S.menu.law (i s) y ≠ 0 →
      ((2 : ℝ) ^ (k : ℕ) / 2 ^ J ≤ S.menu.law (i s) y ∧
        S.menu.law (i s) y ≤ 2 * (2 ^ (k : ℕ) / 2 ^ J)) := fun s y => by
    rcases eq_or_ne (S.menu.law (i s) y) 0 with hz | hz
    · exact ⟨0, fun hn => (hn hz).elim⟩
    · have w1 : S.menu.law (i s) y ≤ 1 := (hS.menu (i s)).2 ▸
        Finset.single_le_sum (fun y _ => (hS.menu (i s)).1 y) (Finset.mem_univ y)
      obtain ⟨n, hn⟩ := exists_dyadic (hJ.law (i s) y hz) (w1.trans (one_le_pow₀ one_le_two))
      exact ⟨n, fun _ => hn⟩
  choose lab hlab using ex
  have n0 : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have t0 : 0 < 1 + ρ := by linarith
  have w0 : ∀ s y, 0 ≤ S.menu.law (i s) y := fun s y => (hS.menu (i s)).1 y
  have key := hX.slots_mean h0 hr hS i lab
  -- one outcome and one size
  have one : ∀ p : S.Out × Fin (2 * J + 1),
      (1 / (Fintype.card G : ℝ) * ∑ s ∈ slotsAt i lab p, S.menu.law (i s) p.1)
          * ((slotsAt i lab p).card / Fintype.card G) ^ ρ
        ≤ 2 * (∑ s ∈ slotsAt i lab p,
          1 / (Fintype.card G : ℝ) * S.menu.law (i s) p.1 ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
    rintro ⟨y, v⟩
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 ^ (v : ℕ) / 2 ^ J := ⟨_, rfl⟩
    have a0 : 0 < a := by rw [ha]; positivity
    have hs : ∀ s ∈ slotsAt i lab (y, v), a ≤ S.menu.law (i s) y ∧ S.menu.law (i s) y ≤ 2 * a :=
      fun s hs => by
        obtain ⟨h1, h2⟩ := mem_slotsAt.1 hs
        have h3 : lab s y = v := h1
        rw [ha, ← h3]
        exact hlab s y h2
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((slotsAt i lab (y, v)).card : ℝ) := ⟨_, rfl⟩
    have K0 : 0 ≤ K / Fintype.card G := by rw [hK]; positivity
    have up : 1 / (Fintype.card G : ℝ) * ∑ s ∈ slotsAt i lab (y, v), S.menu.law (i s) y
        ≤ K / Fintype.card G * (2 * a) := by
      have h := Finset.sum_le_card_nsmul _ _ _ fun s h => (hs s h).2
      rw [nsmul_eq_mul, ← hK] at h
      calc _ ≤ 1 / (Fintype.card G : ℝ) * (K * (2 * a)) :=
            mul_le_mul_of_nonneg_left h (one_div_pos.2 n0).le
        _ = _ := by ring
    have lo : K / Fintype.card G * a ^ (1 / (1 + ρ)) ≤ ∑ s ∈ slotsAt i lab (y, v),
        1 / (Fintype.card G : ℝ) * S.menu.law (i s) y ^ (1 / (1 + ρ)) := by
      have h := Finset.card_nsmul_le_sum (slotsAt i lab (y, v))
        (fun s => 1 / (Fintype.card G : ℝ) * S.menu.law (i s) y ^ (1 / (1 + ρ)))
        (1 / (Fintype.card G : ℝ) * a ^ (1 / (1 + ρ))) fun s h =>
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow a0.le (hs s h).1 (one_div_pos.2 t0).le)
            (one_div_pos.2 n0).le
      rw [nsmul_eq_mul, ← hK] at h
      exact (le_of_eq (by ring)).trans h
    have lo2 := Real.rpow_le_rpow (mul_nonneg K0 (Real.rpow_nonneg a0.le _)) lo t0.le
    rw [Real.mul_rpow K0 (Real.rpow_nonneg a0.le _), ← Real.rpow_mul a0.le,
      one_div_mul_cancel t0.ne', Real.rpow_one, Real.rpow_add_of_nonneg K0 zero_le_one h0.le,
      Real.rpow_one] at lo2
    rw [← hK]
    calc _ ≤ K / Fintype.card G * (2 * a) * (K / Fintype.card G) ^ ρ :=
          mul_le_mul_of_nonneg_right up (Real.rpow_nonneg K0 _)
      _ = 2 * (K / Fintype.card G * (K / Fintype.card G) ^ ρ * a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left lo2 two_pos.le
  -- one outcome and all sizes
  have all : ∀ y, ∑ v, (1 / (Fintype.card G : ℝ) * ∑ s ∈ slotsAt i lab (y, v),
      S.menu.law (i s) y) * ((slotsAt i lab (y, v)).card / Fintype.card G) ^ ρ
        ≤ 2 * (∑ s, 1 / (Fintype.card G : ℝ) * S.menu.law (i s) y ^ (1 / (1 + ρ))) ^ (1 + ρ) :=
    fun y => by
      have f0 : ∀ s, 0 ≤ 1 / (Fintype.card G : ℝ) * S.menu.law (i s) y ^ (1 / (1 + ρ)) := fun s =>
        mul_nonneg (one_div_pos.2 n0).le (Real.rpow_nonneg (w0 s y) _)
      have h := sum_slotsAt_one i lab y
        (f := fun s => 1 / (Fintype.card G : ℝ) * S.menu.law (i s) y ^ (1 / (1 + ρ)))
        (fun s h => by rw [h, Real.zero_rpow (one_div_pos.2 t0).ne', mul_zero]) fun _ => 1
      simp only [mul_one] at h
      rw [← h]
      calc _ ≤ ∑ v, 2 * (∑ s ∈ slotsAt i lab (y, v),
            1 / (Fintype.card G : ℝ) * S.menu.law (i s) y ^ (1 / (1 + ρ))) ^ (1 + ρ) :=
            Finset.sum_le_sum fun v _ => one (y, v)
        _ ≤ _ := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_rpow_le_rpow _ (fun v =>
              Finset.sum_nonneg fun s _ => f0 s) (by linarith)) two_pos.le
  refine key.trans ?_
  rw [Fintype.card_fin, Fintype.sum_prod_type]
  push_cast
  calc _ ≤ (2 * (J : ℝ) + 1) ^ ρ * ∑ y, 2 * (∑ s, 1 / (Fintype.card G : ℝ)
        * S.menu.law (i s) y ^ (1 / (1 + ρ))) ^ (1 + ρ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => all y) (by positivity)
    _ = _ := by
        rw [← Finset.mul_sum]
        unfold slotSum
        ring

/-! ### The situation several times in a row -/

/-- for one situation after another, with a random slot for each, the sums multiply.

* `[Fintype G]`, `[Fintype H]`: `G` is finite; `H` is finite
* `ρ`: the number that fixes the order
* `hS`, `hT`: `S.Ok`; `T.Ok`
* `S`, `T`: the two situations (implicit), with `hS`, `hT`: their laws
* `G`, `H`: the slots of the first and of the second (implicit)
* `i`, `j`: the plans that they stand for

The result is the equation. The second plan does not react to the first outcome. -/
theorem slotSum_andThen (ρ : ℝ) {S T : Situation} (hS : S.Ok) (hT : T.Ok) {G H : Type} [Fintype G]
    [Fintype H] (i : G → S.menu.Opt) (j : H → T.menu.Opt) :
    slotSum ρ (S := S.andThen T) (fun s : G × H => (i s.1, fun _ => j s.2))
      = slotSum ρ i * slotSum ρ j := by
  have w0 : ∀ s y, 0 ≤ S.menu.law (i s) y := fun s y => (hS.menu (i s)).1 y
  have v0 : ∀ s y, 0 ≤ T.menu.law (j s) y := fun s y => (hT.menu (j s)).1 y
  have e : ∀ (y : S.Out) (y' : T.Out), ∑ s : G × H, 1 / (Fintype.card (G × H) : ℝ)
      * (S.menu.law (i s.1) y * T.menu.law (j s.2) y') ^ (1 / (1 + ρ))
        = (∑ s, 1 / (Fintype.card G : ℝ) * S.menu.law (i s) y ^ (1 / (1 + ρ)))
          * ∑ s, 1 / (Fintype.card H : ℝ) * T.menu.law (j s) y' ^ (1 / (1 + ρ)) := fun y y' => by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    rw [Real.mul_rpow (w0 s y) (v0 s' y'), Fintype.card_prod, Nat.cast_mul, one_div, mul_inv,
      one_div (Fintype.card G : ℝ), one_div (Fintype.card H : ℝ)]
    ring
  have a0 : ∀ y, 0 ≤ ∑ s, 1 / (Fintype.card G : ℝ) * S.menu.law (i s) y ^ (1 / (1 + ρ)) := fun y =>
    Finset.sum_nonneg fun s _ => mul_nonneg (by positivity) (Real.rpow_nonneg (w0 s y) _)
  have b0 : ∀ y, 0 ≤ ∑ s, 1 / (Fintype.card H : ℝ) * T.menu.law (j s) y ^ (1 / (1 + ρ)) := fun y =>
    Finset.sum_nonneg fun s _ => mul_nonneg (by positivity) (Real.rpow_nonneg (v0 s y) _)
  show ∑ z : S.Out × T.Out, (∑ s : G × H, 1 / (Fintype.card (G × H) : ℝ)
    * (S.menu.law (i s.1) z.1 * T.menu.law (j s.2) z.2) ^ (1 / (1 + ρ))) ^ (1 + ρ) = _
  simp only [e]
  unfold slotSum
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ =>
    Real.mul_rpow (a0 y) (b0 y')

/-- the situation `n` times in a row has slots whose sum is the `n`-th power.

* `[Fintype G]`, `[AddCommGroup G]`: `G` is finite; `G` is a commutative group
* `ρ`: the number that fixes the order
* `hS`: `S.Ok`
* `S`: the situation (implicit), with `hS`: its laws
* `G`: the slots (implicit)
* `i`: the plan that each slot stands for
* `n`: the number of times

The result: the slots, their addition, and the plans they stand for, with the equation. -/
theorem exists_slots_copies (ρ : ℝ) {S : Situation} (hS : S.Ok) {G : Type} [Fintype G]
    [AddCommGroup G] (i : G → S.menu.Opt) (n : ℕ) :
    ∃ (H : Type) (_ : Fintype H) (_ : AddCommGroup H) (j : H → (copies S n).menu.Opt),
      slotSum ρ j = slotSum ρ i ^ n := by
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, inferInstance, fun _ => (), ?_⟩
    show ∑ _ : Unit, (∑ _ : Unit, 1 / (Fintype.card Unit : ℝ) * (1 : ℝ) ^ (1 / (1 + ρ))) ^ (1 + ρ)
      = _
    simp
  | succ n ih =>
    obtain ⟨H, _, _, j, hj⟩ := ih
    refine ⟨H × G, inferInstance, inferInstance, fun s => (j s.1, fun _ => i s.2), ?_⟩
    refine (slotSum_andThen ρ (ok_copies hS n) hS j i).trans ?_
    rw [hj, pow_succ]

/-- **the bound without a lost factor**, for a random slot.

* `[Fintype G]`, `[AddCommGroup G]`: `G` is finite; `G` is a commutative group
* `hX`, `h0`, `hr`, `hS`: `GoalFree.MenuAxioms X`; `0 < ρ`; `GoalFree.AxiomSeenLotMean (-ρ) X`;
  `S.Ok`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list, `hr`: after a seen lot it
  takes the mean of order `−ρ`
* `ρ`: the number (implicit), with `h0`: positive
* `S`: the situation (implicit), with `hS`: its laws
* `G`: the slots (implicit)
* `i`: the plan that each slot stands for

The result is the inequality. -/
theorem MenuAxioms.le_slotSum (hX : MenuAxioms X) (h0 : 0 < ρ) (hr : AxiomSeenLotMean (-ρ) X)
    {S : Situation} (hS : S.Ok) {G : Type} [Fintype G] [AddCommGroup G] (i : G → S.menu.Opt) :
    (2 : ℝ) ^ (-ρ * X S) ≤ slotSum ρ i := by
  obtain ⟨J, hJ⟩ := exists_withinBits hS
  have a0 : (0 : ℝ) < 2 ^ (-ρ * X S) := Real.rpow_pos_of_pos two_pos _
  have b0 : 0 < slotSum ρ i := by
    have h := a0.trans_le (hX.levels_le h0 hr hS hJ i)
    exact pos_of_mul_pos_right h (by positivity)
  refine le_of_pow_le_poly (c := 2 * 2 ^ ρ) (J := J) (L := ⌈ρ⌉₊) a0 b0 fun n => ?_
  obtain ⟨H, _, _, j, hj⟩ := exists_slots_copies ρ hS i n
  have h := hX.levels_le h0 hr (ok_copies hS n) (within_copies hS hJ n) j
  rw [two_rpow_copies hX.toAxiomsShared hS, hj] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_pos b0 n).le)
  have m0 : (0 : ℝ) ≤ (n * J : ℕ) := Nat.cast_nonneg _
  have e1 : (2 * ((n * J : ℕ) : ℝ) + 1) ^ ρ ≤ (2 * (((n * J : ℕ) : ℝ) + 1)) ^ ρ :=
    Real.rpow_le_rpow (by positivity) (by linarith) h0.le
  have e2 : (((n * J : ℕ) : ℝ) + 1) ^ ρ ≤ (((n * J : ℕ) : ℝ) + 1) ^ ⌈ρ⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil ρ)
  rw [Real.mul_rpow two_pos.le (by positivity)] at e1
  calc 2 * (2 * ((n * J : ℕ) : ℝ) + 1) ^ ρ
      ≤ 2 * (2 ^ ρ * (((n * J : ℕ) : ℝ) + 1) ^ ⌈ρ⌉₊) :=
        mul_le_mul_of_nonneg_left (e1.trans (mul_le_mul_of_nonneg_left e2 (by positivity)))
          two_pos.le
    _ = _ := by ring

/-! ### Every way to draw the plan -/

/-- **`2^(−ρ X)` is at most the sum over the outcomes, for each way to draw the plan.**

* `hX`, `h0`, `hr`, `hS`, `hp`: `GoalFree.MenuAxioms X`; `0 < ρ`; `GoalFree.AxiomSeenLotMean (-ρ)
  X`; `S.Ok`; `SafeAgents.IsLaw p`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list, `hr`: after a seen lot it
  takes the mean of order `−ρ`
* `ρ`: the number (implicit), with `h0`: positive
* `S`: the situation (implicit), with `hS`: its laws
* `p`: the chance of each plan (implicit), with `hp`: a law

The result is the inequality, for the order `1/(1 + ρ)`. -/
theorem MenuAxioms.le_orderSum (hX : MenuAxioms X) (h0 : 0 < ρ) (hr : AxiomSeenLotMean (-ρ) X)
    {S : Situation} (hS : S.Ok) {p : S.menu.Opt → ℝ} (hp : IsLaw p) :
    (2 : ℝ) ^ (-ρ * X S) ≤ orderSum (1 / (1 + ρ)) 1 0 S p := by
  have t0 : 0 < 1 + ρ := by linarith
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun t => ∑ y, (∑ k, (p k + t)
    * S.menu.law k y ^ (1 / (1 + ρ))) ^ (1 + ρ) := ⟨_, rfl⟩
  have c : Continuous φ := by
    rw [hφ]
    exact continuous_finsetSum _ fun y _ => (continuous_finsetSum _ fun k _ =>
      (continuous_const.add continuous_id).mul continuous_const).rpow_const fun _ => Or.inr t0.le
  have e0 : φ 0 = orderSum (1 / (1 + ρ)) 1 0 S p := by
    rw [hφ]
    unfold orderSum meanOrder
    simp only [add_zero, sub_self, Real.rpow_zero, zero_mul, neg_zero, Real.exp_zero, one_mul,
      Real.rpow_one, one_div_one_div]
  rw [← e0]
  have lim : Tendsto (fun A : ℕ => φ (1 / ((A : ℝ) + 1))) atTop (𝓝 (φ 0)) :=
    (c.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  refine ge_of_tendsto' lim fun A => ?_
  -- slots in numbers close to the chances
  have a0 : (0 : ℝ) < (A : ℝ) + 1 := by positivity
  have n1 : (A : ℝ) + 1 ≤ (∑ k, ⌈((A : ℝ) + 1) * p k⌉₊ : ℕ) := by
    push_cast
    calc (A : ℝ) + 1 = ∑ k, ((A : ℝ) + 1) * p k := by rw [← Finset.mul_sum, hp.2, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun k _ => Nat.le_ceil _
  obtain ⟨n, hn⟩ : ∃ n, n = ∑ k, ⌈((A : ℝ) + 1) * p k⌉₊ := ⟨_, rfl⟩
  rw [← hn] at n1
  have n0 : (0 : ℝ) < n := a0.trans_le n1
  have : NeZero n := ⟨(Nat.cast_pos.1 n0).ne'⟩
  let e : Fin n ≃ Σ k, Fin ⌈((A : ℝ) + 1) * p k⌉₊ := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_sigma, hn]
    exact Finset.sum_congr rfl fun k _ => (Fintype.card_fin _).symm)
  refine (hX.le_slotSum h0 hr hS fun s => (e s).1).trans ?_
  rw [hφ]
  refine Finset.sum_le_sum fun y _ => ?_
  have f0 : ∀ k, 0 ≤ S.menu.law k y ^ (1 / (1 + ρ)) := fun k =>
    Real.rpow_nonneg ((hS.menu k).1 y) _
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun s _ => mul_nonneg (by positivity) (f0 _)) ?_
    t0.le
  rw [Equiv.sum_comp e fun w => 1 / (Fintype.card (Fin n) : ℝ)
    * S.menu.law w.1 y ^ (1 / (1 + ρ)), Fintype.sum_sigma]
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (f0 k)
  have c1 : (⌈((A : ℝ) + 1) * p k⌉₊ : ℝ) ≤ ((A : ℝ) + 1) * p k + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg a0.le (hp.1 k))).le
  calc (⌈((A : ℝ) + 1) * p k⌉₊ : ℝ) * (1 / n)
      ≤ (((A : ℝ) + 1) * p k + 1) * (1 / ((A : ℝ) + 1)) :=
        mul_le_mul c1 (one_div_le_one_div_of_le a0 n1) (by positivity)
          (add_nonneg (mul_nonneg a0.le (hp.1 k)) zero_le_one)
    _ = p k + 1 / ((A : ℝ) + 1) := by field_simp

/-- **`2^(−ρ X)` is at most the least sum over the outcomes**, so power is at least the capacity of
the order `1/(1 + ρ)`.

* `hX`, `h0`, `hr`, `hS`: `GoalFree.MenuAxioms X`; `0 < ρ`; `GoalFree.AxiomSeenLotMean (-ρ) X`;
  `S.Ok`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list, `hr`: after a seen lot it
  takes the mean of order `−ρ`
* `ρ`: the number (implicit), with `h0`: positive
* `S`: the situation (implicit), with `hS`: its laws

The result is the inequality. -/
theorem MenuAxioms.le_leastValue (hX : MenuAxioms X) (h0 : 0 < ρ) (hr : AxiomSeenLotMean (-ρ) X)
    {S : Situation} (hS : S.Ok) :
    (2 : ℝ) ^ (-ρ * X S) ≤ leastValue (1 / (1 + ρ)) 1 0 S :=
  GoalFree.le_leastValue _ _ _ fun _ hp => hX.le_orderSum h0 hr hS hp

end GoalFree

end SafeAgents
