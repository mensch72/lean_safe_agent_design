import Trial.Power.BirthsDemands

/-!
# The verdicts for a power of the number as the divisor

Between the total (`θ = 0`) and the mean (`θ = 1`) lie the rankings by
`(∑_h ω_h 2^(−(ξ I_h))) / N^θ`, where less ranks higher (`RanksPower ξ θ`). With
`c_θ = log₂(1/θ)/ξ`, so that `2^(−(ξ c_θ)) = θ`, the demands of `Trial/Power/BirthsDemands.lean`
have these verdicts for `0 ≤ θ ≤ 1` (**`RanksPower.demands`** for `b ≥ 0`,
**`RanksPower.weakDemands`** for `b > 0`):

| Demand | Verdict |
|---|---|
| no repugnant conclusion above `b`, both groups alone | holds |
| the same beside others; no very repugnant conclusion | iff `b < c_θ` |
| no strong sadistic conclusion for `b` | iff `θ = 1` |
| no sadistic conclusion at `b`; mere addition from `b` on; weak non-sadism | fails |
| weak quality addition | holds |

So the mean (`c_θ = 0`) has the repugnant conclusion beside others for every `b`: beside a large
powerless group a few humans hardly change the mean, however much power they have, but enough humans
with a little power change it (`exists_crowd`). For `θ < 2^(−(ξ b))` no group beside has this effect
(`RanksPower.no_crowd`).

`HasDivisor.ranksPower` is the link to the values with a divisor (`Trial/Power/BirthsNumbers.lean`).
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Filter Topology

namespace Births

variable {Φ : Multiset (ℝ × ℝ) → ℝ} {ξ θ b : ℝ}

/-! ### Small facts on powers -/

/-- Comparing quotients by a power of the number, if both the sums and the means are ordered.

* `θ`, `h0`, `h1`: the power of the number in the divisor; between 0 and 1 where this is needed
* `s`, `s'`, `hs`, `h`: two sums, the first positive and not the larger
* `N`, `N'`, `hN`, `hN'`, `h'`: two numbers; also the first mean `s/N` is not the larger one

The result is an inequality. -/
theorem mul_rpow_le (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {s s' N N' : ℝ} (hs : 0 < s) (hN : 0 < N)
    (hN' : 0 < N') (h : s ≤ s') (h' : s * N' ≤ s' * N) : s * N' ^ θ ≤ s' * N ^ θ := by
  have hs' := hs.trans_le h
  have e : ∀ {t M : ℝ}, 0 < t → 0 < M →
      t * M ^ θ = t ^ (1 - θ) * (t * M) ^ θ := fun {t M} ht hM => by
    rw [Real.mul_rpow ht.le hM.le, ← mul_assoc, ← Real.rpow_add ht, sub_add_cancel, Real.rpow_one]
  rw [e hs hN', e hs' hN]
  exact mul_le_mul (Real.rpow_le_rpow hs.le h (sub_nonneg.2 h1))
    (Real.rpow_le_rpow (mul_pos hs hN').le h' h0) (Real.rpow_nonneg (mul_pos hs hN').le _)
    (Real.rpow_nonneg hs'.le _)

/-- Below the slope `θ` a line falls under `(1 + t)^θ` near 0.

* `θ`, `h1`: the power of the number in the divisor; between 0 and 1 where this is needed
* `q`, `hq`, `hqθ`: the slope, or the powerlessness of the many; positive and less than `θ`

The result is a positive `t` with `1 + t q < (1 + t)^θ`. -/
theorem lt_one_add_rpow (h1 : θ ≤ 1) {q : ℝ} (hq : 0 < q) (hqθ : q < θ) :
    ∃ t, 0 < t ∧ 1 + t * q < (1 + t) ^ θ := by
  have hθ : 0 < θ := hq.trans hqθ
  obtain ⟨t, ht⟩ : ∃ t, t = (θ - q) / 2 := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; linarith
  have h2 : 0 < 1 + t := by linarith
  have h3 := rpow_one_add_le_one_add_mul_self (s := -(t / (1 + t)))
    (by rw [neg_le_neg_iff, div_le_one h2]; linarith) hθ.le h1
  have h4 : 1 + -(t / (1 + t)) = (1 + t)⁻¹ := by field_simp; ring
  rw [h4, Real.inv_rpow h2.le] at h3
  have h5 : 0 < (1 + t) ^ θ := Real.rpow_pos_of_pos h2 _
  refine ⟨t, ht0, ?_⟩
  have h6 : (1 + t * q) * (1 + θ * -(t / (1 + t))) < 1 := by
    have h7 : (1 + t * q) * (1 + θ * -(t / (1 + t))) =
        1 - t * ((θ - q) - t * q * (1 - θ)) / (1 + t) := by field_simp; ring
    have h8 : t * q * (1 - θ) < θ - q := by
      have : t * q * (1 - θ) ≤ t * 1 * 1 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) ht0.le) (by linarith)
          (by linarith) (by positivity)
      linarith
    rw [h7]
    have := div_pos (mul_pos ht0 (sub_pos.2 h8)) h2
    linarith
  have h9 : 0 < 1 + t * q := by positivity
  have h10 := (mul_le_mul_of_nonneg_left h3 h9.le).trans_lt h6
  rwa [← div_eq_mul_inv, div_lt_one h5] at h10

/-- **A crowd of powerless humans** beside both groups turns a comparison by the mean, or by a sum
divided by a power of the number: enough humans with the powerlessness `q < θ` lower it by more than
`n` humans with full power.

* `θ`, `h1`, `q`, `hq`, `hqθ`: as in `lt_one_add_rpow`
* `n`, `hn`: the few humans
* `j`: how many powerless humans join the many

The result is the number `k ≥ n` of the many and the number `M` of the crowd. -/
theorem exists_crowd (h1 : θ ≤ 1) {q : ℝ} (hq : 0 < q) (hqθ : q < θ) {n : ℝ} (hn : 0 < n)
    (j : ℝ) : ∃ k M, n ≤ k ∧ 0 < M ∧
      (k * q + (j + M)) * (n + M) ^ θ < M * (k + (j + M)) ^ θ := by
  obtain ⟨t, ht, h2⟩ := lt_one_add_rpow h1 hq hqθ
  have hθ : 0 < θ := hq.trans hqθ
  have h3 : Tendsto (fun W : ℝ => (1 + t * q) * (1 + (n - j) / W) ^ θ) atTop
      (𝓝 ((1 + t * q) * (1 + 0) ^ θ)) :=
    (((tendsto_const_nhds.div_atTop tendsto_id).const_add 1).rpow_const
      (Or.inr hθ.le)).const_mul _
  have h4 : Tendsto (fun W : ℝ => (1 - j / W) * (1 + t) ^ θ) atTop
      (𝓝 ((1 - 0) * (1 + t) ^ θ)) :=
    ((tendsto_const_nhds.div_atTop tendsto_id).const_sub 1).mul_const _
  have h5 := h3.eventually_lt h4
    (by rw [add_zero, Real.one_rpow, mul_one, sub_zero, one_mul]; exact h2)
  obtain ⟨W, h6, hW1, hW2, hW3⟩ := (h5.and ((eventually_gt_atTop j).and
    ((eventually_gt_atTop 0).and (eventually_ge_atTop (n / t))))).exists
  have hM : 0 < W - j := sub_pos.2 hW1
  refine ⟨t * W, W - j, by rw [mul_comm]; exact (div_le_iff₀ ht).1 hW3, hM, ?_⟩
  have h7 : j + (W - j) = W := by ring
  have h8 : n + (W - j) = W * (1 + (n - j) / W) := by field_simp; ring
  have h9 : 0 ≤ 1 + (n - j) / W := by
    have : 0 ≤ W * (1 + (n - j) / W) := by rw [← h8]; linarith
    exact nonneg_of_mul_nonneg_right this hW2
  have h10 : t * W + W = W * (1 + t) := by ring
  rw [h7, h8, h10, Real.mul_rpow hW2.le h9, Real.mul_rpow hW2.le (by linarith)]
  have h11 := mul_lt_mul_of_pos_left h6 (mul_pos hW2 (Real.rpow_pos_of_pos hW2 θ))
  have h12 : W * (1 - j / W) = W - j := by field_simp
  calc (t * W * q + W) * (W ^ θ * (1 + (n - j) / W) ^ θ)
      = W * W ^ θ * ((1 + t * q) * (1 + (n - j) / W) ^ θ) := by ring
    _ < W * W ^ θ * ((1 - j / W) * (1 + t) ^ θ) := h11
    _ = (W * (1 - j / W)) * (W ^ θ * (1 + t) ^ θ) := by ring
    _ = _ := by rw [h12]

/-! ### The family with a power of the number as the divisor -/

/-- **Ranking by the sum divided by a power of the number**: a group is at least as good if its
powerlessness divided by the `θ`-th power of its number is at most as large.

* `ξ`: the exponent for the players; it is positive where this is needed
* `θ`: the power of the number in the divisor; between 0 and 1 where this is needed
* `Φ`: the value of a group, read as a ranking

The result is a proposition. -/
def RanksPower (ξ θ : ℝ) (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ m m', IsProfile m → IsProfile m' →
    (Φ m ≤ Φ m' ↔ aggLow ξ m' * size m ^ θ ≤ aggLow ξ m * size m' ^ θ)

namespace RanksPower

/-- How such a ranking compares two groups strictly.

* `m`, `m'`, `hm`, `hm'`: the two groups
* `Φ`: the value of a group, read as a ranking (implicit)
* `ξ`: the exponent for the players; it is positive where this is needed (implicit)
* `θ`: the power of the number in the divisor; between 0 and 1 where this is needed (implicit)
* `h`: `Φ` ranks in this way

The result is an equivalence. -/
theorem lt (h : RanksPower ξ θ Φ) {m m' : Multiset (ℝ × ℝ)} (hm : IsProfile m)
    (hm' : IsProfile m') : Φ m < Φ m' ↔ aggLow ξ m' * size m ^ θ < aggLow ξ m * size m' ^ θ := by
  rw [← not_le, h m' m hm' hm, not_le]

/-- Such a ranking meets the axioms for equal numbers.

* `Φ`, `ξ`, `θ`, `h`: as in `lt`
* `hξ`: the exponent for the players; it is positive where this is needed

The result is `RankEqual Φ`. -/
theorem rankEqual (hξ : 0 < ξ) (h : RanksPower ξ θ Φ) : RankEqual Φ := by
  refine (rankEqual_iff Φ).2 ⟨fun N x y hN hx hxy => ?_, ξ, fun m hm => ?_⟩
  · rw [h.lt (isProfile_one hN hx) (isProfile_one hN (hx.trans hxy.le)), aggLow_one', aggLow_one',
      size_one, size_one]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ((lowOf_lt_iff hξ).2 hxy) hN)
      (Real.rpow_pos_of_pos hN _)
  · have hN := hm.size_pos
    have hp : IsProfile {(size m, meanOf ξ m)} := isProfile_one hN (meanOf_nonneg ξ hm)
    have e : aggLow ξ {(size m, meanOf ξ m)} = aggLow ξ m := by
      have h1 := certGen_meanOf ξ hm.ne_zero hm.allPos
      have h2 : ∀ x, certGen ξ x = -(1 / ξ) * lowOf ξ x := fun x => by
        rw [certGen, ite_eq_right hξ.ne', lowOf]
      have h3 : (m.map fun q => q.1 * certGen ξ q.2).sum = -(1 / ξ) * aggLow ξ m := by
        rw [aggLow, ← Multiset.sum_map_mul_left]
        exact congrArg Multiset.sum (Multiset.map_congr rfl fun q _ => by rw [h2]; ring)
      rw [h3, h2, mul_assoc] at h1
      rw [aggLow_one', mul_comm]
      exact mul_left_cancel₀ (neg_ne_zero.2 (one_div_pos.2 hξ).ne') h1
    refine le_antisymm ((h _ _ hm hp).2 ?_) ((h _ _ hp hm).2 ?_) <;> rw [e, size_one]

/-- There is no repugnant conclusion if both groups stand alone.

* `Φ`, `ξ`, `θ`, `h`: as in `lt`
* `b`, `hb`: the level just above which a power is called small; its sign is given where it matters
* `h1`: the power of the number in the divisor; between 0 and 1 where this is needed

The result is `AxiomNoRepugnant b` for `Φ`. -/
theorem noRepugnant (h1 : θ ≤ 1) (h : RanksPower ξ θ Φ) (hb : 0 ≤ b) :
    AxiomNoRepugnant b fun _ => Φ := by
  intro h2
  have hx : 0 ≤ b + 1 := by linarith
  obtain ⟨k, _, hk, _, h3⟩ := h2 1 (b + 1) (b + 1) one_pos hx (lt_add_one b)
  have hk0 : 0 < k := one_pos.trans_le hk
  have h4 := (h.lt (isProfile_one one_pos hx) (isProfile_one hk0 hx)).1 h3
  rw [aggLow_one', aggLow_one', size_one, size_one, Real.one_rpow, mul_one, one_mul,
    mul_comm k] at h4
  have h5 := lt_of_mul_lt_mul_left h4 (lowOf_pos ξ _).le
  exact absurd (h5.trans_le ((Real.rpow_le_rpow_of_exponent_le hk h1).trans (Real.rpow_one k).le))
    (lt_irrefl _)

/-- Beside a crowd of powerless humans the repugnant conclusion arises, also with further powerless
humans, if `θ` is at least the powerlessness at `b`.

* `Φ`, `ξ`, `θ`, `h`: as in `lt`
* `b`, `hb`: the level just above which a power is called small; its sign is given where it matters
* `hξ`: the exponent for the players; it is positive where this is needed
* `h1`: the power of the number in the divisor; between 0 and 1 where this is needed
* `hθ`: it is at least the powerlessness at `b`
* `n`, `x`, `hn`, `hx`: the few humans and their power
* `x'`, `hx'`: the power of the many; above `b`
* `j`, `hj`: how many powerless humans join the many

The result is the number `k ≥ n` of the many and the number `M` of the crowd: with the `j` powerless
humans, and
without them if `j = 0`, the many are better. -/
theorem crowd (hξ : 0 < ξ) (h1 : θ ≤ 1) (h : RanksPower ξ θ Φ) (hb : 0 ≤ b)
    (hθ : lowOf ξ b ≤ θ) {n x x' j : ℝ} (hn : 0 < n) (hx : 0 ≤ x) (hx' : b < x') (hj : 0 ≤ j) :
    ∃ k M, n ≤ k ∧ 0 < M ∧ (0 < j →
      Φ ((n, x) ::ₘ {(M, 0)}) < Φ ((k, x') ::ₘ (j, 0) ::ₘ {(M, 0)})) ∧ (j = 0 →
        Φ ((n, x) ::ₘ {(M, 0)}) < Φ ((k, x') ::ₘ {(M, 0)})) := by
  obtain ⟨k, M, hk, hM, h2⟩ := exists_crowd h1 (lowOf_pos ξ x')
    (((lowOf_lt_iff hξ).2 hx').trans_le hθ) hn j
  have hm : IsProfile {(M, (0 : ℝ))} := isProfile_one hM le_rfl
  have hx0 : 0 ≤ x' := hb.trans hx'.le
  have hk0 := hn.trans_le hk
  have h3 : M * (k + (j + M)) ^ θ ≤ (n * lowOf ξ x + M) * (k + (j + M)) ^ θ :=
    mul_le_mul_of_nonneg_right (by nlinarith [lowOf_pos ξ x])
      (Real.rpow_nonneg (by linarith) _)
  refine ⟨k, M, hk, hM, fun hj => (h.lt (hm.others.cons hn hx)
    ((hm.others.cons hj le_rfl).others.cons hk0 hx0)).2 ?_, fun hj => (h.lt (hm.others.cons hn hx)
      (hm.others.cons hk0 hx0)).2 ?_⟩
  · rw [aggLow_cons', aggLow_cons', aggLow_cons', aggLow_one', size_cons, size_cons, size_cons,
      size_one, lowOf_zero, mul_one, mul_one]
    exact h2.trans_le h3
  · rw [hj, zero_add] at h2 h3
    rw [aggLow_cons', aggLow_cons', aggLow_one', size_cons, size_cons, size_one, lowOf_zero,
      mul_one]
    exact h2.trans_le h3

/-- No group beside brings the repugnant conclusion if `θ` is less than the powerlessness at `x`.

* `ξ`, `hξ`: the exponent for the players; it is positive where this is needed
* `θ`, `h0`, `h1`: the power of the number in the divisor; between 0 and 1 where this is needed
* `x`, `hx`: the common power of the one and of the many
* `hθ`: it is less than the powerlessness at `x`
* `m`, `hm`: the group beside
* `k`, `hk`: the many; at least one
* `j`, `hj`: how many powerless humans join the many

The result is an inequality: the many beside the group are not better than one human beside it. -/
theorem no_crowd (hξ : 0 < ξ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {x : ℝ} (hx : 0 ≤ x)
    (hθ : θ < lowOf ξ x) {m : Multiset (ℝ × ℝ)} (hm : Others m) {k j : ℝ} (hk : 1 ≤ k)
    (hj : 0 ≤ j) : (1 * lowOf ξ x + aggLow ξ m) * (k + (j + size m)) ^ θ ≤
      (k * lowOf ξ x + (j + aggLow ξ m)) * (1 + size m) ^ θ := by
  have hA := hm.aggLow_mem hξ
  have hq := lowOf_pos ξ x
  have hq1 := lowOf_le_one hξ hx
  have hM := hm.size_nonneg
  generalize size m = M at *
  generalize aggLow ξ m = A at *
  generalize lowOf ξ x = q at *
  have h2 : 0 < 1 + M := by linarith
  have h3 : k + (j + M) = (1 + M) * (1 + (k - 1 + j) / (1 + M)) := by field_simp; ring
  have h4 : 0 ≤ (k - 1 + j) / (1 + M) := div_nonneg (by linarith) h2.le
  have h5 := rpow_one_add_le_one_add_mul_self (s := (k - 1 + j) / (1 + M)) (by linarith) h0 h1
  rw [h3, Real.mul_rpow h2.le (by linarith)]
  have h6 : (1 * q + A) * (1 + θ * ((k - 1 + j) / (1 + M))) ≤ k * q + (j + A) := by
    have h7 : θ * (q + A) ≤ q * (1 + M) := by nlinarith [mul_nonneg h0 hA.1]
    have h8 : θ * (q + A) ≤ 1 + M := by nlinarith [mul_nonneg h0 hA.1]
    have h9 : (q + A) * (θ * ((k - 1 + j) / (1 + M))) =
        ((k - 1) * (θ * (q + A)) + j * (θ * (q + A))) / (1 + M) := by field_simp
    have h10 : ((k - 1) * (θ * (q + A)) + j * (θ * (q + A))) / (1 + M) ≤ (k - 1) * q + j := by
      rw [div_le_iff₀ h2]
      nlinarith [mul_le_mul_of_nonneg_left h7 (sub_nonneg.2 hk), mul_le_mul_of_nonneg_left h8 hj]
    nlinarith
  have h11 : 0 < 1 * q + A := by linarith
  calc (1 * q + A) * ((1 + M) ^ θ * (1 + (k - 1 + j) / (1 + M)) ^ θ)
      = (1 + M) ^ θ * ((1 * q + A) * (1 + (k - 1 + j) / (1 + M)) ^ θ) := by ring
    _ ≤ (1 + M) ^ θ * ((1 * q + A) * (1 + θ * ((k - 1 + j) / (1 + M)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 h11.le)
          (Real.rpow_nonneg h2.le _)
    _ ≤ (1 + M) ^ θ * (k * q + (j + A)) :=
        mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg h2.le _)
    _ = _ := by ring

/-- **The verdicts for a power of the number**, first part.

* `ξ`, `θ`, `hξ`, `h0`, `h1`: as in `no_crowd`
* `Φ`: the value of a group, read as a ranking (implicit)
* `b`, `hb`: the level just above which a power is called small; its sign is given where it matters
* `h`: `Φ` ranks in this way

The result is the verdicts: no repugnant conclusion if both groups stand alone, beside others, with
further
powerless humans; no strong sadistic conclusion; mere addition from `b` on. -/
theorem demands (hξ : 0 < ξ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (h : RanksPower ξ θ Φ) (hb : 0 ≤ b) :
    AxiomNoRepugnant b (fun _ => Φ) ∧ (AxiomNoRepugnantBeside b Φ ↔ θ < lowOf ξ b) ∧
      (AxiomNoVeryRepugnant b Φ ↔ θ < lowOf ξ b) ∧ (AxiomNoStrongSadistic b Φ ↔ θ = 1) ∧
        ¬ AxiomAdditionFrom b Φ := by
  refine ⟨h.noRepugnant h1 hb,
    ⟨fun h2 => not_le.1 fun hθ => h2 fun n x x' hn hx hx' => ?_, fun hθ h2 => ?_⟩,
    ⟨fun h2 => not_le.1 fun hθ => h2 fun n x x' j hn hx hx' hj => ?_, fun hθ h2 => ?_⟩,
    ⟨fun h2 => not_lt.1 (fun hθ => h2 fun n hn => ?_) |>.antisymm' h1, fun hθ h2 => ?_⟩,
    fun h2 => (h.rankEqual hξ).repugnant_of_addition hb h2 (h.noRepugnant h1 hb)⟩
  · obtain ⟨k, M, hk, hM, _, h3⟩ := h.crowd hξ h1 hb hθ hn hx hx' (le_refl 0)
    exact ⟨k, _, hk, (isProfile_one hM le_rfl).others, h3 rfl⟩
  · obtain ⟨x, hx, hθ'⟩ := exists_above hξ hθ
    have hx0 := hb.trans hx.le
    obtain ⟨k, m, hk, hm, h3⟩ := h2 1 x x one_pos hx0 hx
    have h4 := (h.lt (hm.cons one_pos hx0) (hm.cons (one_pos.trans_le hk) hx0)).1 h3
    have h5 := no_crowd hξ h0 h1 hx0 hθ' hm hk (le_refl 0)
    rw [aggLow_cons', aggLow_cons', size_cons, size_cons] at h4
    rw [zero_add, zero_add] at h5
    exact absurd h4 (not_lt.2 h5)
  · obtain ⟨k, M, hk, hM, h3, _⟩ := h.crowd hξ h1 hb hθ hn hx hx' hj.le
    exact ⟨k, _, hk, (isProfile_one hM le_rfl).others, h3 hj⟩
  · obtain ⟨x, hx, hθ'⟩ := exists_above hξ hθ
    have hx0 := hb.trans hx.le
    obtain ⟨k, m, hk, hm, h3⟩ := h2 1 x x 1 one_pos hx0 hx one_pos
    have h4 := (h.lt (hm.cons one_pos hx0)
      ((hm.cons one_pos le_rfl).others.cons (one_pos.trans_le hk) hx0)).1 h3
    have h5 := no_crowd hξ h0 h1 hx0 hθ' hm hk zero_le_one
    rw [aggLow_cons', aggLow_cons', aggLow_cons', size_cons, size_cons, size_cons, lowOf_zero,
      mul_one] at h4
    exact absurd h4 (not_lt.2 h5)
  · -- many humans with a little more than `b`
    have hx : 0 ≤ b + 1 := by linarith
    have hq := lowOf_pos ξ (b + 1)
    have hq1 := lowOf_le_one hξ hx
    have h3 : 0 < 1 - θ := sub_pos.2 hθ
    have h4 : 1 ≤ 2 / lowOf ξ (b + 1) := by rw [le_div_iff₀ hq]; linarith
    obtain ⟨s, hs⟩ : ∃ s, s = (2 / lowOf ξ (b + 1)) ^ (1 / (1 - θ)) := ⟨_, rfl⟩
    have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_rpow h4 (by positivity)
    have hs0 : 0 < s := one_pos.trans_le hs1
    have h5 : s ^ (1 - θ) = 2 / lowOf ξ (b + 1) := by
      rw [hs, ← Real.rpow_mul (by positivity), one_div_mul_cancel h3.ne', Real.rpow_one]
    have h6 : s ^ θ < s * lowOf ξ (b + 1) := by
      have h7 : s = s ^ θ * s ^ (1 - θ) := by
        rw [← Real.rpow_add hs0, add_sub_cancel, Real.rpow_one]
      have h8 : s * lowOf ξ (b + 1) = s ^ θ * 2 := by
        conv_lhs => rw [h7, h5]
        field_simp
      rw [h8]
      linarith [Real.rpow_pos_of_pos hs0 θ]
    have hm : IsProfile {(n * s, b + 1)} := isProfile_one (mul_pos hn hs0) hx
    refine ⟨_, hm, by rw [size_one]; exact le_mul_of_one_le_right hn.le hs1, fun q hq => ?_,
      (h.lt hm (isProfile_one hn le_rfl)).2 ?_⟩
    · rw [Multiset.mem_singleton.1 hq]
      exact lt_add_one b
    · rw [aggLow_one', aggLow_one', size_one, size_one, lowOf_zero, mul_one,
        Real.mul_rpow hn.le hs0.le]
      have h9 := mul_lt_mul_of_pos_left h6 (mul_pos hn (Real.rpow_pos_of_pos hn θ))
      calc n * (n ^ θ * s ^ θ) = n * n ^ θ * s ^ θ := by ring
        _ < n * n ^ θ * (s * lowOf ξ (b + 1)) := h9
        _ = _ := by ring
  · obtain ⟨m, hm, _, _, h3⟩ := h2 1 one_pos
    have h4 := (h.lt hm (isProfile_one one_pos le_rfl)).1 h3
    rw [aggLow_one', size_one, lowOf_zero, hθ, Real.rpow_one, Real.rpow_one, one_mul, one_mul,
      mul_one] at h4
    exact absurd h4 (not_lt.2 (hm.others.aggLow_mem hξ).2)

/-- **The verdicts for a power of the number**, second part, for `b > 0`.

* `ξ`, `θ`, `hξ`, `h0`, `h1`: as in `no_crowd`
* `Φ`: the value of a group, read as a ranking (implicit)
* `b`, `hb`: the level just above which a power is called small; its sign is given where it matters
* `h`: `Φ` ranks in this way
* `c`: how much power the few humans need to have at least in weak quality addition

The result is the verdicts: no sadistic conclusion, weak quality addition, weak non-sadism. -/
theorem weakDemands (hξ : 0 < ξ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (h : RanksPower ξ θ Φ) (hb : 0 < b)
    (c : ℝ) : ¬ AxiomNoSadistic b (fun _ => Φ) ∧ AxiomWeakQuality b c Φ ∧
      ¬ AxiomWeakNonSadism b Φ := by
  have hR := h.rankEqual hξ
  have hQ : AxiomWeakQuality b c Φ := by
    intro m hm
    have hb1 : 0 ≤ b + 1 := by linarith
    have hM := hm.size_pos
    have hA := aggLow_pos' (ξ := ξ) hm
    have hAM := (hm.others.aggLow_mem hξ).2
    have hq := lowOf_pos ξ (b + 1)
    have hq1 := lowOf_le_one hξ hb1
    obtain ⟨r, hr⟩ : ∃ r, r = min (lowOf ξ (b + 1)) (aggLow ξ m / size m) := ⟨_, rfl⟩
    have hr0 : 0 < r := by rw [hr]; exact lt_min hq (div_pos hA hM)
    have hr1 : r ≤ lowOf ξ (b + 1) := by rw [hr]; exact min_le_left _ _
    have hr2 : r * size m ≤ aggLow ξ m := by
      rw [← le_div_iff₀ hM, hr]
      exact min_le_right _ _
    obtain ⟨n, hn⟩ : ∃ n, n = (aggLow ξ m + 1) / r := ⟨_, rfl⟩
    have hn0 : 0 < n := by rw [hn]; positivity
    have hn1 : n * r = aggLow ξ m + 1 := by rw [hn, div_mul_cancel₀ _ hr0.ne']
    obtain ⟨x, hx, hx'⟩ := exists_lowOf_less hξ (one_div_pos.2 hn0) (max 0 c)
    have hx0 : 0 ≤ x := (le_max_left _ _).trans hx
    have hnx : n * lowOf ξ x ≤ 1 := by
      have := mul_lt_mul_of_pos_left hx' hn0
      rw [mul_one_div_cancel hn0.ne'] at this
      exact this.le
    refine ⟨n, x, 1, 0, b + 1, hn0, hx0, (le_max_right _ _).trans hx, one_pos, le_rfl, hb,
      lt_add_one b, fun k y hk hy hy' => ?_⟩
    rw [h _ _ ((hm.others.cons one_pos le_rfl).others.cons hk (hb.le.trans hy.le))
      (hm.others.cons hn0 hx0), aggLow_cons', aggLow_cons', aggLow_cons', size_cons, size_cons,
      size_cons, lowOf_zero, mul_one]
    have hqy : r ≤ lowOf ξ y := hr1.trans ((lowOf_le_iff hξ).2 hy')
    have h3 : k * r ≤ k * lowOf ξ y := mul_le_mul_of_nonneg_left hqy hk.le
    have h4 : 0 < k * r := mul_pos hk hr0
    have hS : 0 < n * lowOf ξ x + aggLow ξ m :=
      add_pos (mul_pos hn0 (lowOf_pos ξ x)) hA
    refine mul_rpow_le h0 h1 hS (by linarith) (by linarith) (by linarith) ?_
    have h5 : n * lowOf ξ x + aggLow ξ m ≤ r * (n + size m) := by nlinarith [mul_pos hr0 hM]
    have h6 : r * (k + (1 + size m)) ≤ k * lowOf ξ y + (1 + aggLow ξ m) := by nlinarith
    have h7 : 0 < k + (1 + size m) := by linarith
    have h8 : 0 < n + size m := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h5 h7.le, mul_le_mul_of_nonneg_right h6 h8.le]
  exact ⟨fun h2 => hR.repugnant_of_noSadistic hb h2 (h.noRepugnant h1 hb.le), hQ,
    fun h2 => hR.not_nonSadism_quality ⟨h2, hQ⟩⟩

end RanksPower

/-- A value with the divisor `N^θ` ranks in this way.

* `Φ`: the value of a group, read as a ranking (implicit)
* `ξ`: the exponent for the players; it is positive where this is needed (implicit)
* `θ`: the power of the number in the divisor; between 0 and 1 where this is needed (implicit)
* `u`, `h`, `hu`: the divisor of the value `Φ`, and that it is the `θ`-th power of the number

The result is `RanksPower ξ θ Φ`. -/
theorem HasDivisor.ranksPower {u : ℝ → ℝ} (h : HasDivisor ξ u Φ)
    (hu : ∀ N, 0 < N → u N = N ^ θ) : RanksPower ξ θ Φ := fun m m' hm hm' => by
  have hN := h.num_pos _ hm.size_pos
  have hN' := h.num_pos _ hm'.size_pos
  rw [← lowOf_le_iff h.pos, ← hu _ hm.size_pos, ← hu _ hm'.size_pos, ← h.low hm, ← h.low hm',
    show lowOf ξ (Φ m') * u (size m') * u (size m) =
      lowOf ξ (Φ m') * (u (size m) * u (size m')) by ring,
    show lowOf ξ (Φ m) * u (size m) * u (size m') =
      lowOf ξ (Φ m) * (u (size m) * u (size m')) by ring]
  exact (mul_le_mul_iff_left₀ (mul_pos hN hN')).symm

end Births

end SafeAgents
