import Trial.GoalFree.LowPowerSlots
import SafeAgents.GoalFree.MeanBelow

/-!
# A mean of negative order after a seen lot: power is at least that of `lowPower`

`α` stands for `(1 − b ρ)/(1 + ρ)`, and `ω_y` for the number of options of `y` as a sure outcome.
The theorem of this file is `SureForm.loss_le_sum`: for every way `p` to draw the plan the loss
`2^(−ρ X)` is at most `∑_y ω_y^(−ρ) (∑_i p_i W_i(y)^α)^(1 + ρ)`.

**The proof.** The plans are drawn by means of slots (`LowPowerSlots.lean`). The label that is told
is the size of the chance of the outcome under the plan of the slot, up to a factor of 2
(`SureForm.levels_loss`). For the situation `n` times in a row the number of sizes grows in
proportion to `n` only, and so the factor that is lost does not matter in the end
(`SureForm.loss_le_planSum`). Chances that are not multiples of `1/|G|` are reached in a limit.

Definition: `planSum`.
-/

namespace SafeAgents

open Pool Filter Topology

namespace GoalFree

variable {X : Situation → ℝ} {b s ρ : ℝ}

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

/-- **the sum over the outcomes for a random slot**: `∑_y ω_y^(−ρ) ((1/|G|) ∑_t W_{i t}(y)^α)^(1 +
ρ)`, with `α = (1 − b ρ)/(1 + ρ)` and the number `ω_y` of options of `y` as a sure outcome.

* `b`, `s`: the exponent of the volumes and the rate of the delays
* `ρ`: the number that fixes the order
* `S`: the situation (implicit)
* `G`: the slots, finitely many (implicit)
* `[Fintype G]`: `G` is finite
* `i`: the plan that each slot stands for

The result is a real. -/
noncomputable def planSum (b s ρ : ℝ) {S : Situation} {G : Type} [Fintype G]
    (i : G → S.menu.Opt) : ℝ :=
  ∑ y, sureCount b s (S.vol y) (S.delay y) ^ (-ρ)
    * (∑ t, 1 / (Fintype.card G : ℝ) * S.menu.law (i t) y ^ ((1 - b * ρ) / (1 + ρ))) ^ (1 + ρ)

/-- **the bound with the sizes of the chances as labels.** It loses a factor that grows with the
number `J` of doublings within which the chances lie.

* `[Fintype G]`, `[AddCommGroup G]`: `G` is finite; `G` is a commutative group
* `h`, `h0`, `hr`, `hq`, `hS`, `hJ`: `GoalFree.SureForm X b s`; `0 < ρ`; `GoalFree.AxiomSeenLotMean
  (-ρ) X`; `b * ρ < 1`; `S.Ok`; `S.WithinBits J`
* `X`: the metric (implicit), with `h`: it meets the shared axioms, and sure outcomes have the right
  number of options, `hr`: after a seen lot it takes the mean of order `−ρ`
* `b`, `s`: the exponent of the volumes and the rate of the delays (implicit), with `hq`: `b ρ < 1`
* `ρ`: the number that fixes the order `−ρ` (implicit), with `h0`: positive
* `S`: the situation (implicit), with `hS`: its laws
* `J`: the number of doublings (implicit), with `hJ`: the bounds
* `G`: the slots (implicit)
* `i`: the plan that each slot stands for

The result is the inequality. -/
theorem SureForm.levels_loss (h : SureForm X b s) (h0 : 0 < ρ) (hr : AxiomSeenLotMean (-ρ) X)
    (hq : b * ρ < 1) {S : Situation} (hS : S.Ok) {J : ℕ} (hJ : S.WithinBits J) {G : Type}
    [Fintype G] [AddCommGroup G] (i : G → S.menu.Opt) :
    (2 : ℝ) ^ (-ρ * X S) ≤ 2 * (2 * J + 1) ^ ρ * planSum b s ρ i := by
  have ex : ∀ t y, ∃ k : Fin (2 * J + 1), S.menu.law (i t) y ≠ 0 →
      ((2 : ℝ) ^ (k : ℕ) / 2 ^ J ≤ S.menu.law (i t) y ∧
        S.menu.law (i t) y ≤ 2 * (2 ^ (k : ℕ) / 2 ^ J)) := fun t y => by
    rcases eq_or_ne (S.menu.law (i t) y) 0 with hz | hz
    · exact ⟨0, fun hn => (hn hz).elim⟩
    · have w1 : S.menu.law (i t) y ≤ 1 := (hS.menu (i t)).2 ▸
        Finset.single_le_sum (fun y _ => (hS.menu (i t)).1 y) (Finset.mem_univ y)
      obtain ⟨n, hn⟩ := exists_dyadic (hJ.law (i t) y hz) (w1.trans (one_le_pow₀ one_le_two))
      exact ⟨n, fun _ => hn⟩
  choose lab hlab using ex
  have n0 : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have t0 : 0 < 1 + ρ := by linarith
  have q0 : 0 < 1 - b * ρ := by linarith
  have bρ : 0 ≤ b * ρ := mul_nonneg h.vol h0.le
  obtain ⟨α, hα⟩ : ∃ α, α = (1 - b * ρ) / (1 + ρ) := ⟨_, rfl⟩
  have α0 : 0 < α := hα ▸ div_pos q0 t0
  have αt : α * (1 + ρ) = 1 - b * ρ := by rw [hα, div_mul_cancel₀ _ t0.ne']
  have w0 : ∀ t y, 0 ≤ S.menu.law (i t) y := fun t y => (hS.menu (i t)).1 y
  have key := h.slots_loss h0 hr (h.partialReads h0 hr hq) hS i lab
  have one : ∀ p : S.Out × Fin (2 * J + 1),
      (1 / (Fintype.card G : ℝ) * ∑ t ∈ slotsAt i lab p, S.menu.law (i t) p.1) ^ (1 - b * ρ)
          * ((slotsAt i lab p).card / Fintype.card G) ^ (ρ + b * ρ)
        ≤ 2 * (∑ t ∈ slotsAt i lab p,
          1 / (Fintype.card G : ℝ) * S.menu.law (i t) p.1 ^ α) ^ (1 + ρ) := by
    rintro ⟨y, v⟩
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 ^ (v : ℕ) / 2 ^ J := ⟨_, rfl⟩
    have a0 : 0 < a := by rw [ha]; positivity
    have hs : ∀ t ∈ slotsAt i lab (y, v), a ≤ S.menu.law (i t) y ∧ S.menu.law (i t) y ≤ 2 * a :=
      fun t ht => by
        obtain ⟨h1, h2⟩ := mem_slotsAt.1 ht
        have h3 : lab t y = v := h1
        rw [ha, ← h3]
        exact hlab t y h2
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((slotsAt i lab (y, v)).card : ℝ) := ⟨_, rfl⟩
    have K0 : 0 ≤ K / Fintype.card G := by rw [hK]; positivity
    have up : 1 / (Fintype.card G : ℝ) * ∑ t ∈ slotsAt i lab (y, v), S.menu.law (i t) y
        ≤ K / Fintype.card G * (2 * a) := by
      have h := Finset.sum_le_card_nsmul _ _ _ fun t h => (hs t h).2
      rw [nsmul_eq_mul, ← hK] at h
      calc _ ≤ 1 / (Fintype.card G : ℝ) * (K * (2 * a)) :=
            mul_le_mul_of_nonneg_left h (one_div_pos.2 n0).le
        _ = _ := by ring
    have up0 : 0 ≤ 1 / (Fintype.card G : ℝ) * ∑ t ∈ slotsAt i lab (y, v), S.menu.law (i t) y :=
      mul_nonneg (one_div_pos.2 n0).le (Finset.sum_nonneg fun t _ => w0 t y)
    have lo : K / Fintype.card G * a ^ α ≤ ∑ t ∈ slotsAt i lab (y, v),
        1 / (Fintype.card G : ℝ) * S.menu.law (i t) y ^ α := by
      have h := Finset.card_nsmul_le_sum (slotsAt i lab (y, v))
        (fun t => 1 / (Fintype.card G : ℝ) * S.menu.law (i t) y ^ α)
        (1 / (Fintype.card G : ℝ) * a ^ α) fun t h =>
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow a0.le (hs t h).1 α0.le)
            (one_div_pos.2 n0).le
      rw [nsmul_eq_mul, ← hK] at h
      exact (le_of_eq (by ring)).trans h
    have lo2 := Real.rpow_le_rpow (mul_nonneg K0 (Real.rpow_nonneg a0.le _)) lo t0.le
    rw [Real.mul_rpow K0 (Real.rpow_nonneg a0.le _), ← Real.rpow_mul a0.le, αt] at lo2
    have split : (K / Fintype.card G) ^ (1 + ρ)
        = (K / Fintype.card G) ^ (1 - b * ρ) * (K / Fintype.card G) ^ (ρ + b * ρ) := by
      rw [← Real.rpow_add_of_nonneg K0 q0.le (by linarith)]
      congr 1
      ring
    have two : (2 : ℝ) ^ (1 - b * ρ) ≤ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le one_le_two (show 1 - b * ρ ≤ 1 by linarith)
      rwa [Real.rpow_one] at h
    rw [← hK]
    calc _ ≤ (K / Fintype.card G * (2 * a)) ^ (1 - b * ρ) * (K / Fintype.card G) ^ (ρ + b * ρ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow up0 up q0.le) (Real.rpow_nonneg K0 _)
      _ = 2 ^ (1 - b * ρ) * ((K / Fintype.card G) ^ (1 + ρ) * a ^ (1 - b * ρ)) := by
          rw [Real.mul_rpow K0 (by positivity), Real.mul_rpow two_pos.le a0.le, split]
          ring
      _ ≤ 2 * ((K / Fintype.card G) ^ (1 + ρ) * a ^ (1 - b * ρ)) :=
          mul_le_mul_of_nonneg_right two (mul_nonneg (Real.rpow_nonneg K0 _)
            (Real.rpow_nonneg a0.le _))
      _ ≤ _ := mul_le_mul_of_nonneg_left lo2 two_pos.le
  have all : ∀ y, ∑ v, (1 / (Fintype.card G : ℝ) * ∑ t ∈ slotsAt i lab (y, v),
      S.menu.law (i t) y) ^ (1 - b * ρ)
        * ((slotsAt i lab (y, v)).card / Fintype.card G) ^ (ρ + b * ρ)
        ≤ 2 * (∑ t, 1 / (Fintype.card G : ℝ) * S.menu.law (i t) y ^ α) ^ (1 + ρ) :=
    fun y => by
      have f0 : ∀ t, 0 ≤ 1 / (Fintype.card G : ℝ) * S.menu.law (i t) y ^ α := fun t =>
        mul_nonneg (one_div_pos.2 n0).le (Real.rpow_nonneg (w0 t y) _)
      have h := sum_slotsAt_one i lab y
        (f := fun t => 1 / (Fintype.card G : ℝ) * S.menu.law (i t) y ^ α)
        (fun t h => by rw [h, Real.zero_rpow α0.ne', mul_zero]) fun _ => 1
      simp only [mul_one] at h
      rw [← h]
      calc _ ≤ ∑ v, 2 * (∑ t ∈ slotsAt i lab (y, v),
            1 / (Fintype.card G : ℝ) * S.menu.law (i t) y ^ α) ^ (1 + ρ) :=
            Finset.sum_le_sum fun v _ => one (y, v)
        _ ≤ _ := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_rpow_le_rpow _ (fun v =>
              Finset.sum_nonneg fun t _ => f0 t) (by linarith)) two_pos.le
  refine key.trans ?_
  rw [Fintype.card_fin, Fintype.sum_prod_type]
  push_cast
  have u0 : ∀ y, 0 ≤ sureCount b s (S.vol y) (S.delay y) ^ (-ρ) := fun y =>
    Real.rpow_nonneg (sureCount_pos (hS.vol y) _).le _
  calc _ ≤ (2 * (J : ℝ) + 1) ^ ρ * ∑ y, sureCount b s (S.vol y) (S.delay y) ^ (-ρ)
        * (2 * (∑ t, 1 / (Fintype.card G : ℝ) * S.menu.law (i t) y ^ α) ^ (1 + ρ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (by positivity)
        rw [← Finset.sum_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (all y) (u0 y)
    _ = _ := by
        unfold planSum
        rw [← hα, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring

/-- for one situation after another, with a random slot for each, the sums multiply.

* `[Fintype G]`, `[Fintype H]`: `G` is finite; `H` is finite
* `b`, `s`, `ρ`: the exponent of the volumes, the rate of the delays, and the number that fixes the
  order
* `hS`, `hT`: `S.Ok`; `T.Ok`
* `S`, `T`: the two situations (implicit), with `hS`, `hT`: their laws
* `G`, `H`: the slots of the first and of the second (implicit)
* `i`, `j`: the plans that they stand for

The result is the equation. The second plan does not react to the first outcome. -/
theorem planSum_andThen (b s ρ : ℝ) {S T : Situation} (hS : S.Ok) (hT : T.Ok) {G H : Type}
    [Fintype G] [Fintype H] (i : G → S.menu.Opt) (j : H → T.menu.Opt) :
    planSum b s ρ (S := S.andThen T) (fun t : G × H => (i t.1, fun _ => j t.2))
      = planSum b s ρ i * planSum b s ρ j := by
  obtain ⟨α, hα⟩ : ∃ α, α = (1 - b * ρ) / (1 + ρ) := ⟨_, rfl⟩
  have w0 : ∀ t y, 0 ≤ S.menu.law (i t) y := fun t y => (hS.menu (i t)).1 y
  have v0 : ∀ t y, 0 ≤ T.menu.law (j t) y := fun t y => (hT.menu (j t)).1 y
  have e : ∀ (y : S.Out) (y' : T.Out), ∑ t : G × H, 1 / (Fintype.card (G × H) : ℝ)
      * (S.menu.law (i t.1) y * T.menu.law (j t.2) y') ^ α
        = (∑ t, 1 / (Fintype.card G : ℝ) * S.menu.law (i t) y ^ α)
          * ∑ t, 1 / (Fintype.card H : ℝ) * T.menu.law (j t) y' ^ α := fun y y' => by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    rw [Real.mul_rpow (w0 t y) (v0 t' y'), Fintype.card_prod, Nat.cast_mul, one_div, mul_inv,
      one_div (Fintype.card G : ℝ), one_div (Fintype.card H : ℝ)]
    ring
  have a0 : ∀ y, 0 ≤ ∑ t, 1 / (Fintype.card G : ℝ) * S.menu.law (i t) y ^ α := fun y =>
    Finset.sum_nonneg fun t _ => mul_nonneg (by positivity) (Real.rpow_nonneg (w0 t y) _)
  have b0 : ∀ y, 0 ≤ ∑ t, 1 / (Fintype.card H : ℝ) * T.menu.law (j t) y ^ α := fun y =>
    Finset.sum_nonneg fun t _ => mul_nonneg (by positivity) (Real.rpow_nonneg (v0 t y) _)
  show ∑ z : S.Out × T.Out, sureCount b s (S.vol z.1 * T.vol z.2) (S.delay z.1 + T.delay z.2) ^ (-ρ)
    * (∑ t : G × H, 1 / (Fintype.card (G × H) : ℝ)
      * (S.menu.law (i t.1) z.1 * T.menu.law (j t.2) z.2) ^ ((1 - b * ρ) / (1 + ρ))) ^ (1 + ρ) = _
  rw [← hα]
  simp only [e]
  unfold planSum
  rw [← hα, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  rw [Real.mul_rpow (a0 y) (b0 y'), sureCount_mul (hS.vol y) (hT.vol y'),
    Real.mul_rpow (sureCount_pos (hS.vol y) _).le (sureCount_pos (hT.vol y') _).le]
  ring

/-- the situation `n` times in a row has slots whose sum is the `n`-th power.

* `[Fintype G]`, `[AddCommGroup G]`: `G` is finite; `G` is a commutative group
* `b`, `s`, `ρ`: the exponent of the volumes, the rate of the delays, and the number that fixes the
  order
* `hS`: `S.Ok`
* `S`: the situation (implicit), with `hS`: its laws
* `G`: the slots (implicit)
* `i`: the plan that each slot stands for
* `n`: the number of times

The result: the slots, their addition, and the plans they stand for, with the equation. -/
theorem exists_plans_copies (b s ρ : ℝ) {S : Situation} (hS : S.Ok) {G : Type} [Fintype G]
    [AddCommGroup G] (i : G → S.menu.Opt) (n : ℕ) :
    ∃ (H : Type) (_ : Fintype H) (_ : AddCommGroup H) (j : H → (copies S n).menu.Opt),
      planSum b s ρ j = planSum b s ρ i ^ n := by
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, inferInstance, fun _ => (), ?_⟩
    show ∑ _ : Unit, sureCount b s 1 0 ^ (-ρ) * (∑ _ : Unit, 1 / (Fintype.card Unit : ℝ)
      * (1 : ℝ) ^ ((1 - b * ρ) / (1 + ρ))) ^ (1 + ρ) = _
    simp [sureCount]
  | succ n ih =>
    obtain ⟨H, _, _, j, hj⟩ := ih
    refine ⟨H × G, inferInstance, inferInstance, fun t => (j t.1, fun _ => i t.2), ?_⟩
    refine (planSum_andThen b s ρ (ok_copies hS n) hS j i).trans ?_
    rw [hj, pow_succ]

/-- **the bound without a lost factor**, for a random slot.

* `[Fintype G]`, `[AddCommGroup G]`: `G` is finite; `G` is a commutative group
* `h`, `h0`, `hr`, `hq`, `hS`: `GoalFree.SureForm X b s`; `0 < ρ`; `GoalFree.AxiomSeenLotMean (-ρ)
  X`; `b * ρ < 1`; `S.Ok`
* `X`: the metric (implicit), with `h`: it meets the shared axioms, and sure outcomes have the right
  number of options, `hr`: after a seen lot it takes the mean of order `−ρ`
* `b`, `s`: the exponent of the volumes and the rate of the delays (implicit), with `hq`: `b ρ < 1`
* `ρ`: the number that fixes the order `−ρ` (implicit), with `h0`: positive
* `S`: the situation (implicit), with `hS`: its laws
* `G`: the slots (implicit)
* `i`: the plan that each slot stands for

The result is the inequality. -/
theorem SureForm.loss_le_planSum (h : SureForm X b s) (h0 : 0 < ρ)
    (hr : AxiomSeenLotMean (-ρ) X) (hq : b * ρ < 1) {S : Situation} (hS : S.Ok) {G : Type}
    [Fintype G] [AddCommGroup G] (i : G → S.menu.Opt) :
    (2 : ℝ) ^ (-ρ * X S) ≤ planSum b s ρ i := by
  obtain ⟨J, hJ⟩ := exists_withinBits hS
  have a0 : (0 : ℝ) < 2 ^ (-ρ * X S) := Real.rpow_pos_of_pos two_pos _
  have b0 : 0 < planSum b s ρ i := by
    have h := a0.trans_le (h.levels_loss h0 hr hq hS hJ i)
    exact pos_of_mul_pos_right h (by positivity)
  refine le_of_pow_le_poly (c := 2 * 2 ^ ρ) (J := J) (L := ⌈ρ⌉₊) a0 b0 fun n => ?_
  obtain ⟨H, _, _, j, hj⟩ := exists_plans_copies b s ρ hS i n
  have l := h.levels_loss h0 hr hq (ok_copies hS n) (within_copies hS hJ n) j
  rw [two_rpow_copies h.shared hS, hj] at l
  refine l.trans (mul_le_mul_of_nonneg_right ?_ (pow_pos b0 n).le)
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

/-- **a bound for all plans drawn by equal slots holds for each way to draw the plan.** The chances of
a law are approached by those of ever more slots.

* `[Fintype I]`, `[Fintype Y]`: `I` is finite; `Y` is finite
* `u0`, `f0`, `t0`, `hp`: `∀ (y : Y), 0 ≤ u y`; `∀ (k : I) (y : Y), 0 ≤ f k y`; `0 < τ`;
  `SafeAgents.IsLaw p`
* `h`: `∀ (n : ℕ) [NeZero n] (i : Fin n → I), c ≤ ∑ y, u y * (∑ t, 1 / n * f (i t) y) ^ τ`
* `I`, `Y`: the plans and the outcomes (implicit)
* `u`: the weights of the outcomes (implicit), with `u0`: not negative
* `f`: a number for each plan and outcome (implicit), with `f0`: not negative
* `τ`: the exponent (implicit), with `t0`: positive
* `c`: the lower bound (implicit), with `h`: it holds for equal slots
* `p`: the chances of the plans (implicit), with `hp`: a law

The result is the bound for the law `p`. -/
theorem le_sum_of_slots {I Y : Type} [Fintype I] [Fintype Y] {u : Y → ℝ} (u0 : ∀ y, 0 ≤ u y)
    {f : I → Y → ℝ} (f0 : ∀ k y, 0 ≤ f k y) {τ : ℝ} (t0 : 0 < τ) {c : ℝ}
    (h : ∀ (n : ℕ) [NeZero n] (i : Fin n → I),
      c ≤ ∑ y, u y * (∑ t, 1 / (n : ℝ) * f (i t) y) ^ τ) {p : I → ℝ} (hp : IsLaw p) :
    c ≤ ∑ y, u y * (∑ k, p k * f k y) ^ τ := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun t => ∑ y, u y * (∑ k, (p k + t) * f k y) ^ τ := ⟨_, rfl⟩
  have hc : Continuous φ := by
    rw [hφ]
    exact continuous_finsetSum _ fun y _ => continuous_const.mul
      ((continuous_finsetSum _ fun k _ => (continuous_const.add continuous_id).mul
        continuous_const).rpow_const fun _ => Or.inr t0.le)
  have e0 : φ 0 = ∑ y, u y * (∑ k, p k * f k y) ^ τ := by
    rw [hφ]
    simp only [add_zero]
  rw [← e0]
  have lim : Tendsto (fun A : ℕ => φ (1 / ((A : ℝ) + 1))) atTop (𝓝 (φ 0)) :=
    (hc.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  refine ge_of_tendsto' lim fun A => ?_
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
  refine (h n fun t => (e t).1).trans ?_
  rw [hφ]
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (u0 y)
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun t _ => mul_nonneg (by positivity) (f0 _ _)) ?_
    t0.le
  rw [Equiv.sum_comp e fun w => 1 / (n : ℝ) * f w.1 y, Fintype.sum_sigma]
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (f0 k y)
  have c1 : (⌈((A : ℝ) + 1) * p k⌉₊ : ℝ) ≤ ((A : ℝ) + 1) * p k + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg a0.le (hp.1 k))).le
  calc (⌈((A : ℝ) + 1) * p k⌉₊ : ℝ) * (1 / n)
      ≤ (((A : ℝ) + 1) * p k + 1) * (1 / ((A : ℝ) + 1)) :=
        mul_le_mul c1 (one_div_le_one_div_of_le a0 n1) (by positivity)
          (add_nonneg (mul_nonneg a0.le (hp.1 k)) zero_le_one)
    _ = p k + 1 / ((A : ℝ) + 1) := by field_simp

/-- **the loss is at most the sum over the outcomes, for each way to draw the plan.**

* `h`, `h0`, `hr`, `hq`, `hS`, `hp`: `GoalFree.SureForm X b s`; `0 < ρ`; `GoalFree.AxiomSeenLotMean
  (-ρ) X`; `b * ρ < 1`; `S.Ok`; `SafeAgents.IsLaw p`
* `X`: the metric (implicit), with `h`: it meets the shared axioms, and sure outcomes have the right
  number of options, `hr`: after a seen lot it takes the mean of order `−ρ`
* `b`, `s`: the exponent of the volumes and the rate of the delays (implicit), with `hq`: `b ρ < 1`
* `ρ`: the number that fixes the order `−ρ` (implicit), with `h0`: positive
* `S`: the situation (implicit), with `hS`: its laws
* `p`: the chance of each plan (implicit), with `hp`: a law

The result is the inequality. -/
theorem SureForm.loss_le_sum (h : SureForm X b s) (h0 : 0 < ρ) (hr : AxiomSeenLotMean (-ρ) X)
    (hq : b * ρ < 1) {S : Situation} (hS : S.Ok) {p : S.menu.Opt → ℝ} (hp : IsLaw p) :
    (2 : ℝ) ^ (-ρ * X S) ≤ ∑ y, sureCount b s (S.vol y) (S.delay y) ^ (-ρ)
      * (∑ k, p k * S.menu.law k y ^ ((1 - b * ρ) / (1 + ρ))) ^ (1 + ρ) := by
  refine le_sum_of_slots (fun y => Real.rpow_nonneg (sureCount_pos (hS.vol y) _).le _)
    (fun k y => Real.rpow_nonneg ((hS.menu k).1 y) _) (by linarith : 0 < 1 + ρ) (fun n _ i => ?_) hp
  have l := h.loss_le_planSum h0 hr hq hS i
  rw [planSum, Fintype.card_fin] at l
  exact l

end GoalFree

end SafeAgents
