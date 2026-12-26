import Trial.GoalFree.MeanCentre
import Trial.GoalFree.MeanTypes
import Trial.GoalFree.BetweenEnds

/-!
# The mean of order β: at least the options of the metric between the two (trial, for review)

Lower bound in the proof that the common axioms, together with the mean of order `β` after a seen
lot (`AxiomSeenLotMean β`), hold for no metric but `betweenPower β ζ r` (`MeanUnique.lean`).

1. **Finitely many types.** If all numbers of a situation lie within `J` doublings
   (`Situation.WithinBits`), about `(2 J + 1)^3` types are enough for `SureForm.sum_le_types`. So
   the value of the metric is at most `2^(β X)`, up to a constant and a power of `J`
   (`SureForm.exists_types`).
2. **Copies.** For `n` copies in a row both sides are `n`-th powers, and `J` grows only in
   proportion to `n` (`within_copies`). So the factors disappear (`SureForm.betweenValue_le`).

**Status**: proved with the standard axioms only; no `sorry`. New definition:
`Situation.WithinBits`, a device of the proof.
-/

namespace SafeAgents

open Pool Filter Topology

namespace GoalFree

variable {X : Situation → ℝ} {β b ρ : ℝ}

/-- **all numbers of a situation lie within `J` doublings**: the chances that are not 0, the number
of the outcomes, their volumes and their delays.

* `S`: the situation
* `J`: the number of doublings

The result is a proposition, the conjunction of the fields. -/
structure Situation.WithinBits (S : Situation) (J : ℕ) : Prop where
  /-- a chance is 0 or at least `2^(−J)` -/
  law : ∀ i y, S.menu.law i y ≠ 0 → 1 ≤ 2 ^ J * S.menu.law i y
  /-- there are at most `2^J` outcomes -/
  out : Fintype.card S.Out ≤ 2 ^ J
  /-- each volume is at least `2^(−J)` -/
  low : ∀ y, 1 ≤ 2 ^ J * S.vol y
  /-- each volume is at most `2^J` -/
  high : ∀ y, S.vol y ≤ 2 ^ J
  /-- no outcome comes later than `J` -/
  delay : ∀ y, S.delay y ≤ J

/-- each situation has such a number.

* `hS`: `S.Ok`
* `S`: the situation (implicit), with `hS`: its laws

The result is the existence. -/
theorem exists_withinBits {S : Situation} (hS : S.Ok) : ∃ J, S.WithinBits J := by
  have t : Tendsto (fun J : ℕ => (2 : ℝ) ^ J) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have l : ∀ x : ℝ, 0 < x → ∀ᶠ J : ℕ in atTop, 1 ≤ 2 ^ J * x := fun x hx =>
    (t.atTop_mul_const hx).eventually_ge_atTop 1
  have e1 : ∀ᶠ J : ℕ in atTop, ∀ i y, S.menu.law i y ≠ 0 → 1 ≤ 2 ^ J * S.menu.law i y :=
    eventually_all.2 fun i => eventually_all.2 fun y => by
      rcases eq_or_ne (S.menu.law i y) 0 with hz | hz
      · exact Eventually.of_forall fun J h => (h hz).elim
      · exact (l _ (lt_of_le_of_ne ((hS.menu i).1 y) (Ne.symm hz))).mono fun J h _ => h
  have e2 : ∀ᶠ J : ℕ in atTop, (Fintype.card S.Out : ℝ) ≤ 2 ^ J := t.eventually_ge_atTop _
  have e3 : ∀ᶠ J : ℕ in atTop, ∀ y, 1 ≤ 2 ^ J * S.vol y :=
    eventually_all.2 fun y => l _ (hS.vol y)
  have e4 : ∀ᶠ J : ℕ in atTop, ∀ y, S.vol y ≤ 2 ^ J :=
    eventually_all.2 fun y => t.eventually_ge_atTop _
  have e5 : ∀ᶠ J : ℕ in atTop, ∀ y, S.delay y ≤ J :=
    eventually_all.2 fun y => tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨J, h1, h2, h3, h4, h5⟩ := (e1.and (e2.and (e3.and (e4.and e5)))).exists
  exact ⟨J, h1, by exact_mod_cast h2, h3, h4, h5⟩

/-- one situation after another: the numbers of doublings add up.

* `hT`, `h`, `h'`: `T.Ok`; `S.WithinBits J`; `T.WithinBits K`
* `S`, `T`: the situations (implicit), with `hT`: the laws of the second
* `J`, `K`: the numbers of doublings (implicit), with `h`, `h'`: they are enough

The result is the property. -/
theorem Situation.WithinBits.andThen {S T : Situation} (hT : T.Ok) {J K : ℕ}
    (h : S.WithinBits J) (h' : T.WithinBits K) : (S.andThen T).WithinBits (J + K) where
  law := fun (i : S.menu.Opt × (S.Out → T.menu.Opt)) (z : S.Out × T.Out) => by
    intro (hz : S.menu.law i.1 z.1 * T.menu.law (i.2 z.1) z.2 ≠ 0)
    refine (one_le_mul_of_one_le_of_one_le (h.law i.1 z.1 (left_ne_zero_of_mul hz))
      (h'.law (i.2 z.1) z.2 (right_ne_zero_of_mul hz))).trans (le_of_eq ?_)
    show _ = 2 ^ (J + K) * (S.menu.law i.1 z.1 * T.menu.law (i.2 z.1) z.2)
    rw [pow_add]
    ring
  out := by
    show Fintype.card (S.Out × T.Out) ≤ _
    rw [Fintype.card_prod, pow_add]
    exact Nat.mul_le_mul h.out h'.out
  low := fun (z : S.Out × T.Out) => by
    refine (one_le_mul_of_one_le_of_one_le (h.low z.1) (h'.low z.2)).trans (le_of_eq ?_)
    show _ = 2 ^ (J + K) * (S.vol z.1 * T.vol z.2)
    rw [pow_add]
    ring
  high := fun (z : S.Out × T.Out) => by
    show S.vol z.1 * T.vol z.2 ≤ _
    rw [pow_add]
    exact mul_le_mul (h.high z.1) (h'.high z.2) (hT.vol z.2).le (by positivity)
  delay := fun (z : S.Out × T.Out) => by
    show S.delay z.1 + T.delay z.2 ≤ _
    push_cast
    exact add_le_add (h.delay z.1) (h'.delay z.2)

/-- **for `n` copies in a row the number of doublings grows in proportion to `n`.**

* `hS`, `h`: `S.Ok`; `S.WithinBits J`
* `S`: the situation (implicit), with `hS`: its laws
* `J`: the number of doublings (implicit), with `h`: it is enough for one copy
* `n`: how many copies

The result is the property. -/
theorem within_copies {S : Situation} (hS : S.Ok) {J : ℕ} (h : S.WithinBits J) (n : ℕ) :
    (copies S n).WithinBits (n * J) := by
  induction n with
  | zero =>
    rw [zero_mul]
    exact ⟨fun _ _ _ => by simp [copies, sure, Menu.single], Nat.le_refl 1,
      fun _ => by simp [copies, sure], fun _ => by simp [copies, sure],
      fun _ => by simp [copies, sure]⟩
  | succ n ih =>
    rw [Nat.succ_mul]
    exact ih.andThen hS h

/-- a number between `2^(−J)` and `2^J` lies between a power of 2 and its double.

* `lo`, `hi`: `1 ≤ 2 ^ J * x`; `x ≤ 2 ^ J`
* `J`: the number of doublings (implicit)
* `x`: the number (implicit), with `lo`, `hi`: the bounds

The result: the exponent, shifted by `J`, with the inequalities. -/
theorem exists_dyadic {J : ℕ} {x : ℝ} (lo : 1 ≤ 2 ^ J * x) (hi : x ≤ 2 ^ J) :
    ∃ n : Fin (2 * J + 1), (2 : ℝ) ^ (n : ℕ) / 2 ^ J ≤ x ∧ x ≤ 2 * (2 ^ (n : ℕ) / 2 ^ J) := by
  have p : (0 : ℝ) < 2 ^ J := by positivity
  obtain ⟨n, n1, n2⟩ := exists_nat_pow_near lo one_lt_two
  have n3 : n ≤ 2 * J := by
    have : (2 : ℝ) ^ n ≤ 2 ^ (2 * J) := by
      rw [two_mul, pow_add]
      exact n1.trans (mul_le_mul_of_nonneg_left hi p.le)
    exact (pow_le_pow_iff_right₀ one_lt_two).1 this
  refine ⟨⟨n, Nat.lt_succ_of_le n3⟩, (div_le_iff₀' p).2 n1, ?_⟩
  show x ≤ 2 * (2 ^ n / 2 ^ J)
  rw [← mul_div_assoc, le_div_iff₀' p, ← pow_succ']
  exact n2.le

/-- **finitely many types bound the sum that defines the metric between the two**, up to a constant
and a power of the number of doublings.

* `h`, `hm`, `h0`, `h1`: `GoalFree.SureForm X b ρ`; `GoalFree.AxiomSeenLotMean β X`; `0 < β`; `β <
  1`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: their form, `hm`: after a seen
  lot the metric takes the mean of order `β`
* `β`: the order (implicit), with `h0`, `h1`: between 0 and 1

The result: there is a factor `c`, such that for each situation `S` with all numbers within `J`
doublings and each law `p` on its plans the sum is at most `c (J + 1)^4 2^(β X)`. -/
theorem SureForm.exists_types (h : SureForm X b ρ) (hm : AxiomSeenLotMean β X) (h0 : 0 < β)
    (h1 : β < 1) : ∃ c : ℝ, ∀ (S : Situation) (J : ℕ) (p : S.menu.Opt → ℝ), S.Ok →
      S.WithinBits J → IsLaw p → ∑ y, sureCount b ρ (S.vol y) (S.delay y) ^ β
        * (∑ i, p i * S.menu.law i y ^ ((1 + b * β) / (1 - β))) ^ (1 - β)
          ≤ c * ((J : ℝ) + 1) ^ 4 * 2 ^ (β * X S) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, 2 ^ (2 + β * (1 + 4 * b + ρ)) = c := ⟨_, rfl⟩
  have c0 : 0 < c := hc ▸ Real.rpow_pos_of_pos two_pos _
  refine ⟨8 * c, fun S J p hS hJ hp => ?_⟩
  -- the type of a pair: powers of 2 for the chance and the volume, the whole part of the delay
  have ex : ∀ i y, ∃ k : Fin (2 * J + 1) × Fin (2 * J + 1) × Fin (J + 1), S.menu.law i y ≠ 0 →
      ((2 : ℝ) ^ (k.1 : ℕ) / 2 ^ J ≤ S.menu.law i y ∧
        S.menu.law i y ≤ 2 * (2 ^ (k.1 : ℕ) / 2 ^ J)) ∧
      ((2 : ℝ) ^ (k.2.1 : ℕ) / 2 ^ J ≤ S.vol y ∧ S.vol y ≤ 2 * (2 ^ (k.2.1 : ℕ) / 2 ^ J)) ∧
      (((k.2.2 : ℕ) : ℝ) ≤ S.delay y ∧ S.delay y ≤ ((k.2.2 : ℕ) : ℝ) + 1) := fun i y => by
    rcases eq_or_ne (S.menu.law i y) 0 with hz | hz
    · exact ⟨default, fun hn => (hn hz).elim⟩
    · have w1 : S.menu.law i y ≤ 1 := (hS.menu i).2 ▸
        Finset.single_le_sum (fun y _ => (hS.menu i).1 y) (Finset.mem_univ y)
      obtain ⟨n, hn⟩ := exists_dyadic (hJ.law i y hz) (w1.trans (one_le_pow₀ one_le_two))
      obtain ⟨m, hm⟩ := exists_dyadic (hJ.low y) (hJ.high y)
      exact ⟨⟨n, m, ⟨⌊S.delay y⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (hJ.delay y))⟩⟩,
        fun _ => ⟨hn, hm, Nat.floor_le (hS.delay y), (Nat.lt_floor_add_one _).le⟩⟩
  choose τ hτ using ex
  have q : ∀ n : ℕ, (0 : ℝ) < 2 ^ n / 2 ^ J := fun n => by positivity
  have l := h.sum_le_types hm h0 h1 hS hp τ (w := fun k => 2 ^ (k.1 : ℕ) / 2 ^ J)
    (v := fun k => 2 * (2 ^ (k.2.1 : ℕ) / 2 ^ J)) (δ := fun k => ((k.2.2 : ℕ) : ℝ) + 1)
    (fun k => q _) (fun k => mul_pos two_pos (q _)) (fun k => by positivity)
    (fun i y hz => (hτ i y hz).1)
    (fun i y hz => ⟨(hτ i y hz).2.1.2, by linarith [(hτ i y hz).2.1.1]⟩)
    (fun i y hz => ⟨(hτ i y hz).2.2.2, by linarith [(hτ i y hz).2.2.1]⟩) (J := J + 1)
    (hJ.out.trans_lt (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self J)))
  rw [hc] at l
  refine l.trans ?_
  have p0 : 0 < c * (2 : ℝ) ^ (β * X S) := mul_pos c0 (Real.rpow_pos_of_pos two_pos _)
  have J0 : (0 : ℝ) ≤ J := J.cast_nonneg
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  push_cast
  have le : (2 * (J : ℝ) + 1) * ((2 * J + 1) * (J + 1)) * (2 * (J + 1)) ≤ 8 * (J + 1) ^ 4 := by
    have a : (2 * (J : ℝ) + 1) ≤ 2 * (J + 1) := by linarith
    calc (2 * (J : ℝ) + 1) * ((2 * J + 1) * (J + 1)) * (2 * (J + 1))
        ≤ (2 * (J + 1)) * ((2 * (J + 1)) * (J + 1)) * (2 * (J + 1)) := by gcongr
      _ = 8 * (J + 1) ^ 4 := by ring
  calc _ = (2 * (J : ℝ) + 1) * ((2 * J + 1) * (J + 1)) * (2 * (J + 1))
        * (c * 2 ^ (β * X S)) := by ring
    _ ≤ 8 * (J + 1) ^ 4 * (c * 2 ^ (β * X S)) := mul_le_mul_of_nonneg_right le p0.le
    _ = _ := by ring

/-- **each metric with the mean of order `β` has at least the options of the metric between the
two.**

* `h`, `hm`, `h0`, `h1`: `GoalFree.SureForm X b ρ`; `GoalFree.AxiomSeenLotMean β X`; `0 < β`; `β <
  1`
* `hS`: `S.Ok`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: their form, `hm`: after a seen
  lot the metric takes the mean of order `β`
* `β`: the order (implicit), with `h0`, `h1`: between 0 and 1
* `S`: the situation (implicit), with `hS`: its laws

The result is the inequality, for the exponent `ζ = 1 + b` and the rate `r = ρ log 2 / (1 + b)`. -/
theorem SureForm.betweenValue_le (h : SureForm X b ρ) (hm : AxiomSeenLotMean β X) (h0 : 0 < β)
    (h1 : β < 1) {S : Situation} (hS : S.Ok) :
    betweenValue β (1 + b) (ρ * Real.log 2 / (1 + b)) S ≤ 2 ^ (β * X S) := by
  have b0 := h.vol
  have hζ : 1 ≤ 1 + b := le_add_of_nonneg_right b0
  have hr : 0 ≤ ρ * Real.log 2 / (1 + b) :=
    div_nonneg (mul_nonneg h.rate log_two_pos.le) (by linarith)
  obtain ⟨r, hr'⟩ : ∃ r, ρ * Real.log 2 / (1 + b) = r := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := h.exists_types hm h0 h1
  obtain ⟨J, hJ⟩ := exists_withinBits hS
  rw [hr'] at hr ⊢
  refine le_of_pow_le_poly (c := c) (J := J) (L := 4) (betweenValue_pos h0 h1 hζ r hS)
    (Real.rpow_pos_of_pos two_pos _) fun n => ?_
  have okn := ok_copies hS n
  have e : betweenValue β (1 + b) r (copies S n) = betweenValue β (1 + b) r S ^ n := by
    rw [← two_rpow_betweenPower h0 h1 hζ r okn,
      two_rpow_copies (betweenPower_shared h0 h1 hζ hr) hS, two_rpow_betweenPower h0 h1 hζ r hS]
  obtain ⟨p, hp, ep, _⟩ := exists_betweenFirst h0 h1 hζ r okn
  have l := hc (copies S n) (n * J) p okn (within_copies hS hJ n) hp
  rw [two_rpow_copies h.shared hS] at l
  rw [← e, ep]
  refine le_trans (le_of_eq ?_) l
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← hr', outWeight_eq_sureCount b0, add_sub_cancel_left]

end GoalFree

end SafeAgents
