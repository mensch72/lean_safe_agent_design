import SafeAgents.Power.CompoundMetric
import SafeAgents.Power.RandCells

/-!
# The value of a stay: what may depend on where time is cut

A stay of the length `d` gets a value `u d` in the count (`Hierarchy.stayCount`,
`Trial/Power/StayCount.lean`). What comes after the time `t` counts with the factor `e^(−ρ t)`; for
the exponent `ζ` of the individual level and the rate `ω_H` this is `ρ = ζ ω_H`. If an event at the
time `d` is recorded within a stay of the length `d + d'`, then the stay becomes two: the first one
has the value `u d`, and the second one brings `e^(−ρ d) u d'`.

* `stayLen ρ d`: the discounted length `∫₀^d e^(−ρ t) dt` of a stay. This is `(1 − e^(−ρ d))/ρ`, the
  function `stayExp` of the library, and `d` itself for `ρ = 0`, where `stayExp` gives 0.
* `stay_cut_iff`: **a recorded event changes nothing if and only if** `u` is a multiple of the
  discounted length.
* `stay_event_iff`: **what a recorded event adds depends only on its moment, if and only if**
  `u d = α + λ stayLen ρ d` for two numbers. Then it adds `α e^(−ρ d)`: the number `α` is the value
  of a recorded event, and `λ` that of an hour. The count of the note has `α = 1` and `λ = 0`.

For `ρ ≠ 0` no regularity of `u` is needed; for `ρ = 0` it is needed that `u` is not negative.
-/

namespace SafeAgents

/-- **The discounted length of a stay**: `∫₀^d e^(−ρ t) dt`.

* `ρ`: the rate at which later things count less
* `d`: the length of the stay

The result is a real number. -/
noncomputable def stayLen (ρ d : ℝ) : ℝ := ∫ t in (0 : ℝ)..d, expFactor ρ t

/-- Without discount it is the length.

* `d`: the length

The result is an equality. -/
theorem stayLen_rate_zero (d : ℝ) : stayLen 0 d = d := by
  unfold stayLen expFactor
  simp

/-- With a discount it is `(1 − e^(−ρ d))/ρ`, the function `stayExp` of the library.

* `ρ`, `hρ`: the rate, not 0 (the first one implicit)
* `d`: the length

The result is an equality. -/
theorem stayLen_eq {ρ : ℝ} (hρ : ρ ≠ 0) (d : ℝ) : stayLen ρ d = stayExp ρ d :=
  (stayExp_eq_integral hρ d).symm

/-- A stay of the length 0 has the discounted length 0.

* `ρ`: the rate

The result is an equality. -/
theorem stayLen_zero (ρ : ℝ) : stayLen ρ 0 = 0 := by
  unfold stayLen
  exact intervalIntegral.integral_same

/-- **The discounted length of a stay that is cut** at the time `d`.

* `ρ`: the rate
* `d`, `d'`: the lengths of the two parts

The result is an equality. -/
theorem stayLen_add (ρ d d' : ℝ) :
    stayLen ρ (d + d') = stayLen ρ d + expFactor ρ d * stayLen ρ d' := by
  rcases eq_or_ne ρ 0 with rfl | hρ
  · simp [stayLen_rate_zero, expFactor]
  · rw [stayLen_eq hρ, stayLen_eq hρ, stayLen_eq hρ, stayExp, stayExp, stayExp, expFactor_add]
    field_simp
    ring

/-- The discounted length is not negative.

* `ρ`: the rate
* `d`, `hd`: the length, not negative (implicit)

The result is an inequality. -/
theorem stayLen_nonneg (ρ : ℝ) {d : ℝ} (hd : 0 ≤ d) : 0 ≤ stayLen ρ d :=
  intervalIntegral.integral_nonneg hd fun _ _ => (expFactor_pos _ _).le

/-- A longer stay has the greater discounted length.

* `ρ`: the discount rate
* `d`, `d'`, `h`: the two lengths (the first two implicit)

The result is an inequality. -/
theorem stayLen_mono (ρ : ℝ) {d d' : ℝ} (h : d ≤ d') : stayLen ρ d ≤ stayLen ρ d' := by
  have h1 := stayLen_add ρ d (d' - d)
  rw [add_sub_cancel] at h1
  rw [h1]
  exact le_add_of_nonneg_right
    (mul_nonneg (expFactor_pos _ _).le (stayLen_nonneg ρ (sub_nonneg.2 h)))

/-- The discounted length of a stay that takes time is positive.

* `ρ`: the rate
* `d`, `hd`: the length, positive (implicit)

The result is an inequality. -/
theorem stayLen_pos (ρ : ℝ) {d : ℝ} (hd : 0 < d) : 0 < stayLen ρ d :=
  intervalIntegral.intervalIntegral_pos_of_pos
    ((continuous_expFactor ρ).intervalIntegrable _ _)
    (fun _ => expFactor_pos _ _) hd

/-- An additive function on the positive numbers that is bounded from below is linear.

* `w`: the function (implicit)
* `b`, `hb`: a bound from below on the positive numbers (implicit)
* `hw`: `w` is additive there

The result is `∃ c ≥ 0, ∀ d > 0, w d = c * d`. -/
theorem additive_of_bounded_below {w : ℝ → ℝ} {b : ℝ} (hb : ∀ d, 0 < d → b ≤ w d)
    (hw : ∀ d, 0 < d → ∀ d', 0 < d' → w (d + d') = w d + w d') :
    ∃ c, 0 ≤ c ∧ ∀ d, 0 < d → w d = c * d := by
  have hnat : ∀ (n : ℕ) (d : ℝ), 0 < d → w ((n + 1 : ℕ) * d) = (n + 1 : ℕ) * w d := by
    intro n d hd
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : 0 < ((n + 1 : ℕ) : ℝ) * d := by positivity
      rw [show ((n + 1 + 1 : ℕ) : ℝ) * d = (n + 1 : ℕ) * d + d by push_cast; ring,
        hw _ h1 _ hd, ih]
      push_cast
      ring
  have h0 : ∀ d, 0 < d → 0 ≤ w d := fun d hd => by
    by_contra h
    push Not at h
    obtain ⟨n, hn⟩ := exists_nat_gt (b / w d)
    have h1 := hb _ (show 0 < ((n + 1 : ℕ) : ℝ) * d by positivity)
    rw [hnat n d hd] at h1
    have h2 : b / w d < (n + 1 : ℕ) := hn.trans (by push_cast; linarith)
    rw [div_lt_iff_of_neg h] at h2
    linarith
  have hmono : ∀ d, 0 < d → ∀ e, d ≤ e → w d ≤ w e := fun d hd e he => by
    rcases eq_or_lt_of_le he with rfl | hlt
    · exact le_rfl
    · have h1 := hw d hd (e - d) (sub_pos.2 hlt)
      rw [add_sub_cancel] at h1
      linarith [h0 (e - d) (sub_pos.2 hlt)]
  refine ⟨w 1, h0 1 one_pos, fun d hd => ?_⟩
  have hdiv : ∀ m : ℕ, w (1 / (m + 1 : ℕ)) = w 1 / (m + 1 : ℕ) := fun m => by
    have hm : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have h1 := hnat m (1 / (m + 1 : ℕ)) (by positivity)
    rw [mul_one_div_cancel hm.ne'] at h1
    rw [h1]
    field_simp
  have hkey : ∀ m : ℕ, |w d - w 1 * d| ≤ 2 * w 1 / (m + 1 : ℕ) := fun m => by
    have hm : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hd' : 0 ≤ d * (m + 1 : ℕ) := by positivity
    have hf : ((⌊d * (m + 1 : ℕ)⌋₊ : ℕ) : ℝ) ≤ d * (m + 1 : ℕ) := Nat.floor_le hd'
    have hf' : d * (m + 1 : ℕ) < (⌊d * (m + 1 : ℕ)⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one _
    set k := ⌊d * (m + 1 : ℕ)⌋₊ with hk
    have hup : w d ≤ ((k + 1 : ℕ) : ℝ) * (w 1 / (m + 1 : ℕ)) := by
      rw [← hdiv, ← hnat k _ (by positivity)]
      refine hmono d hd _ ?_
      rw [mul_one_div, le_div_iff₀ hm]
      have e : ((k + 1 : ℕ) : ℝ) = k + 1 := by push_cast; ring
      rw [e]
      exact hf'.le
    have hlow : (k : ℝ) * (w 1 / (m + 1 : ℕ)) ≤ w d := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, Nat.cast_zero, zero_mul]
        exact h0 d hd
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
        rw [hj, ← hdiv, Nat.succ_eq_add_one, ← hnat j _ (by positivity)]
        refine hmono _ (by positivity) d ?_
        rw [mul_one_div, div_le_iff₀ hm]
        have : ((j + 1 : ℕ) : ℝ) = k := by rw [hj]
        rw [this]
        exact hf
    have h1 := h0 1 one_pos
    have e : w 1 * d = (d * (m + 1 : ℕ)) * (w 1 / (m + 1 : ℕ)) := by field_simp
    have hq : 0 ≤ w 1 / (m + 1 : ℕ) := by positivity
    have a1 : (k : ℝ) * (w 1 / (m + 1 : ℕ)) ≤ w 1 * d := by
      rw [e]
      exact mul_le_mul_of_nonneg_right hf hq
    have a2 : w 1 * d ≤ ((k : ℝ) + 1) * (w 1 / (m + 1 : ℕ)) := by
      rw [e]
      exact mul_le_mul_of_nonneg_right hf'.le hq
    push_cast at hup
    push_cast at *
    rw [abs_le]
    constructor
    · have : 2 * w 1 / ((m : ℝ) + 1) = 2 * (w 1 / ((m : ℝ) + 1)) := by ring
      rw [this]
      nlinarith
    · have : 2 * w 1 / ((m : ℝ) + 1) = 2 * (w 1 / ((m : ℝ) + 1)) := by ring
      rw [this]
      nlinarith
  have hlim : Filter.Tendsto (fun m : ℕ => 2 * w 1 / ((m + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (2 * w 1))
    exact (Filter.tendsto_add_atTop_iff_nat 1).2 this
  have h2 : |w d - w 1 * d| ≤ 0 := ge_of_tendsto' hlim hkey
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h2)

/-- **What a recorded event adds depends only on its moment, if and only if the value of a stay is
that of an event plus the value of time**: `u d = α + λ stayLen ρ d`.

* `ρ`: the rate at which later things count less (implicit)
* `u`: the value of a stay, as a function of its length (implicit)
* `h0`: it is not negative (needed for `ρ = 0` only)

The result is an equivalence. On its left side `g d` is what an event at the time `d` adds. -/
theorem stay_event_iff {ρ : ℝ} {u : ℝ → ℝ} (h0 : ∀ d, 0 < d → 0 ≤ u d) :
    (∃ g : ℝ → ℝ, ∀ d, 0 < d → ∀ d', 0 < d' →
      u d + expFactor ρ d * u d' = u (d + d') + g d) ↔
      ∃ α lam : ℝ, ∀ d, 0 < d → u d = α + lam * stayLen ρ d := by
  constructor
  · rintro ⟨g, hg⟩
    rcases eq_or_ne ρ 0 with rfl | hρ
    · have hg' : ∀ d, 0 < d → ∀ d', 0 < d' → u d + u d' = u (d + d') + g d :=
        fun d hd d' hd' => by simpa [expFactor] using hg d hd d' hd'
      have hc : ∀ d, 0 < d → g d = g 1 := fun d hd => by
        have h1 := hg' d hd 1 one_pos
        have h2 := hg' 1 one_pos d hd
        rw [add_comm 1 d] at h2
        linarith
      obtain ⟨c, _, hw⟩ := additive_of_bounded_below (w := fun d => u d - g 1) (b := -g 1)
        (fun d hd => by linarith [h0 d hd]) fun d hd d' hd' => by
          have := hg' d hd d' hd'
          rw [hc d hd] at this
          linarith
      refine ⟨g 1, c, fun d hd => ?_⟩
      have := hw d hd
      rw [stayLen_rate_zero]
      linarith
    · set r : ℝ → ℝ := expFactor ρ with hr
      have hr2 : r 2 = r 1 * r 1 := by
        rw [hr, ← expFactor_add, one_add_one_eq_two]
      have hr1 : r 1 ≠ 1 := fun h => hρ (by
        have := Real.exp_eq_one_iff _ |>.1 h
        linarith)
      have hr0 : r 1 ≠ 0 := (Real.exp_pos _).ne'
      have key : ∀ d, 0 < d → u d * (r 1 - r 2) =
          u 1 * (r d - r 2) + u 2 * (r 1 - r d) := fun d hd => by
        have a1 := hg d hd 1 one_pos
        have a2 := hg 1 one_pos d hd
        have a3 := hg d hd 2 two_pos
        have a4 := hg 2 two_pos d hd
        have a5 := hg 1 one_pos 2 two_pos
        have a6 := hg 2 two_pos 1 one_pos
        rw [add_comm 1 d] at a2
        rw [add_comm 2 d] at a4
        rw [add_comm (1 : ℝ) 2] at a5
        linarith
      have hne : r 1 - r 2 ≠ 0 := by
        rw [hr2, show r 1 - r 1 * r 1 = r 1 * (1 - r 1) by ring]
        exact mul_ne_zero hr0 (sub_ne_zero.2 hr1.symm)
      refine ⟨(u 1 * (1 - r 2) + u 2 * (r 1 - 1)) / (r 1 - r 2),
        -((u 1 - u 2) * ρ / (r 1 - r 2)), fun d hd => ?_⟩
      have h1 : u d = (u 1 * (r d - r 2) + u 2 * (r 1 - r d)) / (r 1 - r 2) := by
        rw [eq_div_iff hne]
        exact key d hd
      rw [h1, stayLen_eq hρ, stayExp, ← hr]
      field_simp
      ring
  · rintro ⟨α, lam, h⟩
    refine ⟨fun d => α * expFactor ρ d, fun d hd d' hd' => ?_⟩
    rw [h d hd, h d' hd', h (d + d') (add_pos hd hd'), stayLen_add]
    ring

/-- **A recorded event changes nothing if and only if the value of a stay is a multiple of its
discounted length.**

* `ρ`: the rate at which later things count less (implicit)
* `u`: the value of a stay, as a function of its length (implicit)
* `h0`: it is not negative

The result is an equivalence. -/
theorem stay_cut_iff {ρ : ℝ} {u : ℝ → ℝ} (h0 : ∀ d, 0 < d → 0 ≤ u d) :
    (∀ d, 0 < d → ∀ d', 0 < d' → u (d + d') = u d + expFactor ρ d * u d') ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ ∀ d, 0 < d → u d = lam * stayLen ρ d := by
  constructor
  · intro h
    obtain ⟨α, lam, hu⟩ := (stay_event_iff h0).1 ⟨fun _ => 0, fun d hd d' hd' => by
      rw [h d hd d' hd', add_zero]⟩
    have hα : α = 0 := by
      have h1 := h 1 one_pos 1 one_pos
      rw [hu 1 one_pos, hu (1 + 1) (by norm_num), stayLen_add] at h1
      have h2 : expFactor ρ 1 * α = 0 := by linarith
      exact (mul_eq_zero.1 h2).resolve_left (expFactor_pos _ _).ne'
    refine ⟨lam, ?_, fun d hd => by rw [hu d hd, hα, zero_add]⟩
    have h1 := h0 1 one_pos
    rw [hu 1 one_pos, hα, zero_add] at h1
    exact nonneg_of_mul_nonneg_left h1 (stayLen_pos ρ one_pos)
  · rintro ⟨lam, _, hu⟩ d hd d' hd'
    rw [hu d hd, hu d' hd', hu (d + d') (add_pos hd hd'), stayLen_add]
    ring

end SafeAgents
