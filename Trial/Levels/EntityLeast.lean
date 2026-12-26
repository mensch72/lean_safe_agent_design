import Trial.Levels.EntityBounds

/-!
# A player that stands for many humans: the smallest power, and errors over whole lives

Plan task 6.6 (trial, for review). `oneValue ξ m` is the value of power that is right for the player
that stands for all humans of `m` (`EntityValue.lean`).

* **`oneValue_sub_least_le`**: the smallest power is never too high. It is too low by at most
  `−(1/ξ) log₂ (p + (1 − p) 2^(−ξ Δ))`, where `p` is the share of the humans who have it and `Δ` the
  spread; this is attained if all others have the largest power.
* `oneValue_sub_least_lt_log`: so by less than `(1/ξ) log₂ (1/p)`, whatever the others have.
* **`htc_input_error`**: in the metric of the note, an input that is too high by at most `e` in
  every situation makes the long-term power too high by at most `e`, for every prospect and all
  others.
* `note_mean_error`, `note_least_error`: so with the mean of the members' powers in every situation
  the long-term power is too high, by at most `meanGap ξ Δ`; with the smallest power it is too low,
  by at most the bound above.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births Pool

namespace Entity

variable {S : Type} {ξ : ℝ}

/-! ### The smallest power is too low -/

/-- **The smallest power is too low by most if all others are at the top.**

* `hξ`, `hω`, `hn`: `0 < ξ`; `0 < ω`; `Lives.PosNumbers n`
* `ξ`: the exponent (implicit), `hξ`: positive
* `ω`: the number of humans with the smallest power (implicit), `hω`: positive
* `n`: the others (implicit), `hn`: positive numbers
* `a`, `Δ`: the smallest power and the spread (implicit)
* `h`: the powers of the others lie between `a` and `a + Δ`

The result: `a` is at most the right value, and this is at most the right value for the population
in which all others have the power `a + Δ`; the error there is
`−(1/ξ) log₂ (p + (1 − p) 2^(−ξ Δ))`, with `p` the share of the humans at `a`. -/
theorem oneValue_sub_least_le (hξ : 0 < ξ) {ω : ℝ} (hω : 0 < ω) {n : Population ℝ}
    (hn : PosNumbers n) {a Δ : ℝ} (h : ∀ q ∈ n, a ≤ q.2 ∧ q.2 ≤ a + Δ) :
    0 ≤ oneValue ξ ((ω, a) ::ₘ n) - a ∧
      oneValue ξ ((ω, a) ::ₘ n) - a ≤ levelL ξ (ω / (ω + number n) +
        (1 - ω / (ω + number n)) * lowOf ξ Δ) ∧
      ((∀ q ∈ n, q.2 = a + Δ) → oneValue ξ ((ω, a) ::ₘ n) - a = levelL ξ (ω / (ω + number n) +
        (1 - ω / (ω + number n)) * lowOf ξ Δ)) := by
  have hm : Peopled ((ω, a) ::ₘ n) := peopled_cons hω a hn
  have hN0 : 0 ≤ number n := Multiset.sum_nonneg fun y hy => by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hy
    exact (hn q hq).le
  have hN : 0 < ω + number n := by linarith
  have hl := lowOf_pos ξ Δ
  obtain ⟨p, hp⟩ : ∃ p, p = ω / (ω + number n) := ⟨_, rfl⟩
  have hp0 : 0 < p := hp ▸ div_pos hω hN
  have hp1 : p ≤ 1 := hp ▸ (div_le_one hN).2 (by linarith)
  have hv : 0 < p + (1 - p) * lowOf ξ Δ :=
    add_pos_of_pos_of_nonneg hp0 (mul_nonneg (sub_nonneg.2 hp1) hl.le)
  -- the sum of the shifted powerlessnesses
  have e1 : (((ω, a) ::ₘ n).map fun q => q.1 * lowOf ξ (q.2 - a)).sum =
      ω + (n.map fun q => q.1 * lowOf ξ (q.2 - a)).sum := by
    rw [Multiset.map_cons, Multiset.sum_cons, sub_self, lowOf_zero, mul_one]
  have e2 : (n.map fun q => q.1 * lowOf ξ Δ).sum = number n * lowOf ξ Δ :=
    Multiset.sum_map_mul_right
  have e3 : number ((ω, a) ::ₘ n) * (p + (1 - p) * lowOf ξ Δ) = ω + number n * lowOf ξ Δ := by
    rw [number_cons, hp]
    show (ω + number n) * _ = _
    field_simp
    ring
  have e4 : lowOf ξ (a + levelL ξ (p + (1 - p) * lowOf ξ Δ) - a) = p + (1 - p) * lowOf ξ Δ := by
    rw [add_sub_cancel_left, lowOf_levelL hξ.ne' hv]
  rw [← hp]
  refine ⟨?_, ?_, fun h1 => ?_⟩
  · refine sub_nonneg.2 (le_oneValue_of hξ hm (c := a) ?_)
    rw [e1, sub_self, lowOf_zero, mul_one, number_cons]
    refine add_le_add_right ?_ ω
    calc _ ≤ (n.map fun q => q.1).sum := Multiset.sum_map_le_sum_map _ _ fun q hq => by
          have := (lowOf_le hξ).2 (sub_nonneg.2 (h q hq).1)
          rw [lowOf_zero] at this
          exact mul_le_of_le_one_right (hn q hq).le this
      _ = number n := rfl
  · have := oneValue_le_of hξ hm (c := a) (v := a + levelL ξ (p + (1 - p) * lowOf ξ Δ)) (by
      rw [e4, e3, e1, ← e2]
      refine add_le_add_right (Multiset.sum_map_le_sum_map _ _ fun q hq =>
        mul_le_mul_of_nonneg_left ((lowOf_le hξ).2 ?_) (hn q hq).le) ω
      linarith [(h q hq).2])
    linarith
  · have h2 : (n.map fun q => q.1 * lowOf ξ (q.2 - a)).sum = number n * lowOf ξ Δ := by
      rw [← e2]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun q hq => by
        rw [h1 q hq, add_sub_cancel_left])
    have h3 := sum_lowOf_sub hξ.ne' hm a
    rw [e1, h2, ← e3] at h3
    rw [mul_left_cancel₀ (number_pos hm).ne' h3, levelL_lowOf hξ.ne']

/-- **The smallest power is too low by less than `(1/ξ) log₂ (1/p)`**, whatever the others have.

* `hξ`, `hω`, `hn`, `h0`: `0 < ξ`; `0 < ω`; `Lives.PosNumbers n`; `n ≠ 0`
* `ξ`: the exponent (implicit), `hξ`: positive
* `ω`: the number of humans with the smallest power (implicit), `hω`: positive
* `n`: the others (implicit), `hn`: positive numbers, `h0`: there are some
* `a`: the smallest power

The result is the inequality; `p = ω/(ω + number n)` is the share of the humans at `a`. -/
theorem oneValue_sub_least_lt_log (hξ : 0 < ξ) {ω : ℝ} (hω : 0 < ω) {n : Population ℝ}
    (hn : PosNumbers n) (h0 : n ≠ 0) (a : ℝ) :
    oneValue ξ ((ω, a) ::ₘ n) - a < 1 / ξ * Real.logb 2 (1 / (ω / (ω + number n))) := by
  have hm : Peopled ((ω, a) ::ₘ n) := peopled_cons hω a hn
  have hN : 0 < ω + number n := add_pos hω (number_pos ⟨h0, hn⟩)
  have hp0 : 0 < ω / (ω + number n) := div_pos hω hN
  have h1 : lowOf ξ (1 / ξ * Real.logb 2 (1 / (ω / (ω + number n)))) = ω / (ω + number n) := by
    rw [one_div (ω / (ω + number n)), Real.logb_inv, mul_neg, ← neg_mul, ← levelL,
      lowOf_levelL hξ.ne' hp0]
  refine (lowOf_lt_iff hξ).1 ?_
  rw [h1, div_lt_iff₀ hN, mul_comm]
  have h2 := sum_lowOf_sub hξ.ne' hm a
  rw [Multiset.map_cons, Multiset.sum_cons, sub_self, lowOf_zero, mul_one, number_cons] at h2
  rw [show ω + number n = (ω, a).1 + number n from rfl, ← h2]
  have h3 := Multiset.sum_lt_sum (s := n) (f := fun _ => (0 : ℝ))
    (g := fun q => q.1 * lowOf ξ (q.2 - a)) (fun q hq => (mul_pos (hn q hq) (lowOf_pos _ _)).le)
    ((Multiset.exists_mem_of_ne_zero h0).imp fun q hq =>
      ⟨hq, mul_pos (hn q hq) (lowOf_pos _ _)⟩)
  rw [Multiset.sum_map_zero] at h3
  exact lt_add_of_pos_right _ h3

/-! ### Errors over whole lives, in the metric of the note -/

/-- **An error of the input is at most passed on.** One player's stream of values is too high by at
most `e` in every situation.

* `hμ`, `hω`, `hn`, `he`: `μ.Ok`; `0 < ω`; `Lives.PosNumbers n`; `0 ≤ e`
* `S`: the situations (implicit)
* `p`: the numbers
* `μ`: the prospect (implicit), `hμ`: a probability law without negative times
* `ω`: the number of humans of the player (implicit), `hω`: positive
* `n`: the others (implicit), `hn`: positive numbers; there may be none
* `z`, `z'`: the two streams (implicit)
* `e`: the bound (implicit), `he`: not negative
* `h`: in every situation `z ≤ z' ≤ z + e`

The result: the long-term power with `z'` is at least that with `z`, and by at most `e` larger. For
`z' = z + e` and no others it is larger by exactly `e` (`htc_shift`). -/
theorem htc_input_error (p : Exps) {μ : Prospect S} (hμ : μ.Ok) {ω : ℝ} (hω : 0 < ω)
    {n : Population (S → ℝ)} (hn : PosNumbers n) {z z' : S → ℝ} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ s, z s ≤ z' s ∧ z' s ≤ z s + e) :
    humansTimeChance p S μ ((ω, z) ::ₘ n) ≤ humansTimeChance p S μ ((ω, z') ::ₘ n) ∧
      humansTimeChance p S μ ((ω, z') ::ₘ n) ≤ humansTimeChance p S μ ((ω, z) ::ₘ n) + e := by
  have hm := peopled_cons hω z hn
  have hm' := peopled_cons hω z' hn
  refine ⟨htc_le p hμ hm hm' fun s => ?_, ?_⟩
  · rw [profile, profile, Multiset.map_cons, Multiset.map_cons, aggLow_cons, aggLow_cons]
    exact add_le_add_left (mul_le_mul_of_nonneg_left ((lowOf_le p.ξ_pos).2 (h s).1) hω.le) _
  · rw [← htc_shift p hμ hm e]
    refine htc_le p hμ hm' (hm.map fun x : S → ℝ => fun s => x s + e) fun s => ?_
    rw [profile, profile, Multiset.map_map, Multiset.map_cons, Multiset.map_cons, aggLow_cons,
      aggLow_cons, aggLow, aggLow, Multiset.map_map, Multiset.map_map]
    refine add_le_add (mul_le_mul_of_nonneg_left ((lowOf_le p.ξ_pos).2 (h s).2) hω.le)
      (Multiset.sum_map_le_sum_map _ _ fun q hq => mul_le_mul_of_nonneg_left
        ((lowOf_le p.ξ_pos).2 ?_) (hn q hq).le)
    show q.2 s ≤ q.2 s + e
    linarith

/-- **A stand-in for the right stream that is never too low.**

* `hμ`, `hm`, `hn`, `he`: `μ.Ok`; `Pool.Peopled m`; `Lives.PosNumbers n`; `0 ≤ e`
* `S`: the situations (implicit)
* `p`: the numbers
* `μ`: the prospect (implicit), `hμ`: a probability law without negative times
* `m`: the humans of the player (implicit), `hm`: somebody is there, with positive numbers
* `n`: the others (implicit), `hn`: positive numbers; there may be none
* `z`: the stand-in (implicit)
* `e`: the bound (implicit), `he`: not negative
* `h`: in every situation `z` is at least the right value, and by at most `e` larger

The result: so is the long-term power. -/
theorem htc_stand_in_high (p : Exps) {μ : Prospect S} (hμ : μ.Ok) {m n : Population (S → ℝ)}
    (hm : Peopled m) (hn : PosNumbers n) {z : S → ℝ} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ s, oneStream p.ξ m s ≤ z s ∧ z s ≤ oneStream p.ξ m s + e) :
    humansTimeChance p S μ (m + n) ≤ humansTimeChance p S μ ((number m, z) ::ₘ n) ∧
      humansTimeChance p S μ ((number m, z) ::ₘ n) ≤ humansTimeChance p S μ (m + n) + e := by
  rw [← (htc_standsFor_iff p hm _).2 rfl μ n hμ hn]
  exact htc_input_error p hμ (number_pos hm) hn he h

/-- **A stand-in for the right stream that is never too high.**

* `S`, `p`, `μ`, `hμ`, `m`, `hm`, `n`, `hn`, `z`, `e`, `he`: as in `htc_stand_in_high`
* `h`: in every situation `z` is at most the right value, and by at most `e` smaller

The result: so is the long-term power. -/
theorem htc_stand_in_low (p : Exps) {μ : Prospect S} (hμ : μ.Ok) {m n : Population (S → ℝ)}
    (hm : Peopled m) (hn : PosNumbers n) {z : S → ℝ} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ s, z s ≤ oneStream p.ξ m s ∧ oneStream p.ξ m s ≤ z s + e) :
    humansTimeChance p S μ ((number m, z) ::ₘ n) ≤ humansTimeChance p S μ (m + n) ∧
      humansTimeChance p S μ (m + n) ≤ humansTimeChance p S μ ((number m, z) ::ₘ n) + e := by
  rw [← (htc_standsFor_iff p hm _).2 rfl μ n hμ hn]
  exact htc_input_error p hμ (number_pos hm) hn he h

/-- **The metric of the note with the mean of the members' powers**: too high, by at most
`meanGap ξ Δ`.

* `hμ`, `hm`, `hn`, `hΔ`: `μ.Ok`; `Pool.Peopled m`; `Lives.PosNumbers n`; `0 < Δ`
* `S`: the situations (implicit)
* `p`: the numbers of the note
* `μ`: the prospect (implicit), `hμ`: a probability law without negative times
* `m`: the humans of the player (implicit), `hm`: somebody is there, with positive numbers
* `n`: the others (implicit), `hn`: positive numbers; there may be none
* `a`: the smallest power in every situation (implicit)
* `Δ`: the spread (implicit), `hΔ`: positive
* `h`: in every situation `s` the powers lie between `a s` and `a s + Δ`

The result is the pair of inequalities. -/
theorem note_mean_error (p : LongPar) {μ : Prospect S} (hμ : μ.Ok) {m n : Population (S → ℝ)}
    (hm : Peopled m) (hn : PosNumbers n) {a : S → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (h : ∀ s, ∀ q ∈ m, a s ≤ q.2 s ∧ q.2 s ≤ a s + Δ) :
    noteLong p S μ (m + n) ≤
        noteLong p S μ ((number m, fun s => meanPower (profile m s)) ::ₘ n) ∧
      noteLong p S μ ((number m, fun s => meanPower (profile m s)) ::ₘ n) ≤
        noteLong p S μ (m + n) + meanGap p.ξ Δ := by
  have h' : ∀ s, ∀ q ∈ profile m s, a s ≤ q.2 ∧ q.2 ≤ a s + Δ := fun s q hq => by
    obtain ⟨q', hq', rfl⟩ := Multiset.mem_map.1 hq
    exact h s q' hq'
  have k : ∀ s, oneStream p.ξ m s ≤ meanPower (profile m s) ∧
      meanPower (profile m s) ≤ oneStream p.ξ m s + meanGap p.ξ Δ := fun s =>
    ⟨oneValue_le_meanPower p.ξ_pos (hm.at s),
      by have := meanPower_sub_le p.ξ_pos (hm.at s) hΔ (h' s); show _ ≤ oneValue _ _ + _; linarith⟩
  have hs : 0 ≤ meanGap p.ξ Δ := by
    obtain ⟨q, h0, h1, h2⟩ := meanGap_attained p.ξ_pos 0 hΔ
    rw [← h2, sub_nonneg]
    exact oneValue_le_meanPower p.ξ_pos (two_players p.ξ_pos h0 h1 _ _).1
  exact htc_stand_in_high (noteExps p) hμ hm hn hs k

/-- **The metric of the note with the smallest of the members' powers**: too low, by at most the
spread.

* `hΔ`: `0 ≤ Δ`
* `S`, `p`, `μ`, `hμ`, `m`, `hm`, `n`, `hn`, `a`, `Δ`: as in `note_mean_error`; `hΔ`: the spread is
  not negative
* `h`: in every situation `s` the powers lie between `a s` and `a s + Δ`

The result is the pair of inequalities. With the share of the humans at the smallest power,
`oneValue_sub_least_le` gives a smaller bound for `htc_stand_in_low`. -/
theorem note_least_error (p : LongPar) {μ : Prospect S} (hμ : μ.Ok) {m n : Population (S → ℝ)}
    (hm : Peopled m) (hn : PosNumbers n) {a : S → ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (h : ∀ s, ∀ q ∈ m, a s ≤ q.2 s ∧ q.2 s ≤ a s + Δ) :
    noteLong p S μ ((number m, a) ::ₘ n) ≤ noteLong p S μ (m + n) ∧
      noteLong p S μ (m + n) ≤ noteLong p S μ ((number m, a) ::ₘ n) + Δ :=
  htc_stand_in_low (noteExps p) hμ hm hn hΔ fun s => (oneValue_mem p.ξ_pos (hm.at s) fun q hq => by
    obtain ⟨q', hq', rfl⟩ := Multiset.mem_map.1 hq
    exact h s q' hq').1

end Entity

end SafeAgents
