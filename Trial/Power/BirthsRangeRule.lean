import Trial.Power.BirthsFamilies
import Trial.Power.BirthsRange

/-!
# What a robot can do with a range of levels

With a range of levels instead of one (`Trial/Power/BirthsRange.lean`) some groups cannot be
compared. What should a robot do then? This file looks at three answers.

* *It avoids only what is worse for every level.* **`range_anywhere`**: then it can get from any
  group to any other in two steps, so this limit alone excludes nothing in the long run.
* *It chooses by odds that read how much worse an option is for the two ends of the range*
  (`RangeOdds`: only differences matter, and what is at least as good for both ends is at least as
  likely). **`rangeOdds_iff`**: the odds are exponential, with one weight for each end;
  **`rangeOdds_level`**: such a robot follows the soft rule for one single level of the range. So
  nothing is left of the range.
* *It has a limit for each end, measured from a default.* `rangeExcess` is how much worse a group is
  than the default at the end where it is worse; it is 0 exactly if the group is at least as good
  for every level (`rangeExcess_eq_zero`). **`rangeExcess_birth`**: a birth is charged if the person
  has less than the upper end, and to prevent a birth is charged if the person has more than the
  lower end. For a power inside the range both are charged, so the robot leaves such births as they
  are in its default. An account for each end gives a promise for every level of the range
  (`Trial/Rules/HierRange.lean`).
-/

namespace SafeAgents

open WholeAgg WholeLow Lives

namespace Births

variable {ξ c₁ c₂ : ℝ}

/-- **A step that is not worse for every level of the range**: what a robot may do that only avoids
what every level calls worse.

* `ξ`: the exponent of the metric over persons
* `c₁`, `c₂`: the two ends of the range
* `m`, `m'`: the group at the start, and the group that is reached

The result is a proposition. -/
def MayStep (ξ c₁ c₂ : ℝ) (m m' : Multiset (ℝ × ℝ)) : Prop := ¬ Better ξ c₁ c₂ m' m

/-- **Two such steps lead anywhere**: first enough persons are born with a power inside the range,
and from there every group is allowed.

* `ξ`, `hξ`: the exponent of the metric over persons
* `c₁`, `c₂`: the two ends of the range (implicit)
* `c`, `h1`, `h2`: a power inside the range
* `m`, `m'`: the group at the start, and the group that is reached

The result is a number of persons from which on both steps are allowed. -/
theorem range_anywhere (hξ : 0 < ξ) {c : ℝ} (h1 : c₁ < c) (h2 : c < c₂)
    (m m' : Multiset (ℝ × ℝ)) : ∃ K, 0 < K ∧ ∀ ω, K ≤ ω →
      MayStep ξ c₁ c₂ m ((ω, c) ::ₘ m) ∧ MayStep ξ c₁ c₂ ((ω, c) ::ₘ m) m' := by
  have hc := (h1.trans h2).le
  have a1 : lowOf ξ c - lowOf ξ c₁ < 0 := sub_neg.2 ((lowOf_lt_iff hξ).2 h1)
  have a2 : 0 < lowOf ξ c - lowOf ξ c₂ := sub_pos.2 ((lowOf_lt_iff hξ).2 h2)
  obtain ⟨B, hB⟩ : ∃ B, B = loss ξ (lowOf ξ c₂) m' - loss ξ (lowOf ξ c₂) m := ⟨_, rfl⟩
  refine ⟨max 1 (B / (lowOf ξ c - lowOf ξ c₂)), lt_max_of_lt_left one_pos, fun ω hω => ?_⟩
  have hω0 : 0 < ω := one_pos.trans_le ((le_max_left _ _).trans hω)
  have hωB : B ≤ ω * (lowOf ξ c - lowOf ξ c₂) :=
    (div_le_iff₀ a2).1 ((le_max_right _ _).trans hω)
  constructor
  · intro h
    have := h c₁ le_rfl hc
    rw [loss_cons] at this
    have h3 := mul_neg_of_pos_of_neg hω0 a1
    linarith
  · intro h
    have := h c₂ hc le_rfl
    rw [loss_cons] at this
    linarith

/-- **How likely a robot takes an option**, up to a common factor, given how much worse it is than
some reference for the two ends of the range.

* `f`: the odds of an option, from how much worse it is for the two ends of the range

The result is a structure of propositions. -/
structure RangeOdds (f : ℝ × ℝ → ℝ) : Prop where
  /-- every option is taken with a positive probability -/
  pos : ∀ v, 0 < f v
  /-- only differences matter -/
  diff : ∀ v w d, f (v + d) * f w = f (w + d) * f v
  /-- what is at least as good for every level is at least as likely -/
  mono : ∀ v w : ℝ × ℝ, v.1 ≤ w.1 → v.2 ≤ w.2 → f w ≤ f v

/-- An additive function that is not negative on positive numbers is linear.

* `h`, `ha`, `h0`: the function; it is additive, and not negative on positive numbers
* `t`: the point

The result is an equation. -/
theorem additive_line {h : ℝ → ℝ} (ha : ∀ s t, h (s + t) = h s + h t) (h0 : ∀ t, 0 ≤ t → 0 ≤ h t)
    (t : ℝ) : h t = h 1 * t := by
  have pos : ∀ t, 0 < t → h t = h 1 * t := fun t ht =>
    linear_of_bounded (f := h) (fun M N _ _ => ha M N) one_pos (B := 0)
      (fun ω hω _ => by rw [neg_zero]; exact h0 ω hω.le) ht
  have hz : h 0 = 0 := by
    have := ha 0 0
    rw [add_zero] at this
    linarith
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have e := ha t (-t)
    rw [add_neg_cancel, hz, pos (-t) (neg_pos.2 ht)] at e
    linarith
  · rw [hz, mul_zero]
  · exact pos t ht

/-- **These odds are exactly the exponential ones**, with a weight for each end of the range that is
not negative.

* `f`: the odds of an option, from how much worse it is for the two ends of the range

The result is an equivalence: there are a factor and two weights. -/
theorem rangeOdds_iff (f : ℝ × ℝ → ℝ) : RangeOdds f ↔ ∃ c β₁ β₂ : ℝ, 0 < c ∧ 0 ≤ β₁ ∧ 0 ≤ β₂ ∧
    ∀ v, f v = c * Real.exp (-(β₁ * v.1 + β₂ * v.2)) := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ : ∃ g : ℝ × ℝ → ℝ, g = fun v => -Real.log (f v / f 0) := ⟨_, rfl⟩
    have hf0 := h.pos 0
    have hadd : ∀ v w, g (v + w) = g v + g w := fun v w => by
      have e := h.diff v 0 w
      rw [zero_add] at e
      have e' : f (v + w) / f 0 = (f v / f 0) * (f w / f 0) := by
        rw [div_mul_div_comm, div_eq_div_iff hf0.ne' (mul_pos hf0 hf0).ne']
        linear_combination f 0 * e
      simp only [hg]
      rw [e', Real.log_mul (div_pos (h.pos v) hf0).ne' (div_pos (h.pos w) hf0).ne', neg_add]
    have hnn : ∀ v : ℝ × ℝ, 0 ≤ v.1 → 0 ≤ v.2 → 0 ≤ g v := fun v h1 h2 => by
      simp only [hg]
      exact neg_nonneg.2 (Real.log_nonpos (div_pos (h.pos v) hf0).le
        ((div_le_one hf0).2 (h.mono 0 v h1 h2)))
    have l1 := additive_line (h := fun t => g (t, 0))
      (fun s t => by rw [← hadd, Prod.mk_add_mk, add_zero]) fun t ht => hnn _ ht le_rfl
    have l2 := additive_line (h := fun t => g (0, t))
      (fun s t => by rw [← hadd, Prod.mk_add_mk, add_zero]) fun t ht => hnn _ le_rfl ht
    refine ⟨f 0, g (1, 0), g (0, 1), hf0, hnn _ zero_le_one le_rfl, hnn _ le_rfl zero_le_one,
      fun v => ?_⟩
    have e : g v = g (1, 0) * v.1 + g (0, 1) * v.2 := by
      have e1 : v = (v.1, 0) + (0, v.2) := by rw [Prod.mk_add_mk, add_zero, zero_add]
      conv_lhs => rw [e1, hadd]
      exact congrArg₂ _ (l1 v.1) (l2 v.2)
    rw [← e]
    simp only [hg]
    rw [neg_neg, Real.exp_log (div_pos (h.pos v) hf0), mul_div_cancel₀ _ hf0.ne']
  · rintro ⟨c, β₁, β₂, hc, h1, h2, h⟩
    refine ⟨fun v => h v ▸ mul_pos hc (Real.exp_pos _), fun v w d => ?_, fun v w a1 a2 => ?_⟩
    · rw [h, h, h, h, mul_mul_mul_comm, ← Real.exp_add, mul_mul_mul_comm, ← Real.exp_add]
      congr 2
      simp only [Prod.fst_add, Prod.snd_add]
      ring
    · rw [h, h]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hc.le
      exact add_le_add (mul_le_mul_of_nonneg_left a1 h1) (mul_le_mul_of_nonneg_left a2 h2)

/-- **Such a robot follows the soft rule for one level of the range**, so nothing is left of the
range.

* `f`, `h`: the odds, with the properties of `RangeOdds`
* `k₁`, `k₂`, `hk`: the numbers that belong to the two ends of the range, the larger one first

The result is a strength `β` and a level between the ends, for which the odds of any two options are
those of the soft rule. -/
theorem rangeOdds_level {f : ℝ × ℝ → ℝ} (h : RangeOdds f) {k₁ k₂ : ℝ} (hk : k₂ ≤ k₁) :
    ∃ β k, 0 ≤ β ∧ k₂ ≤ k ∧ k ≤ k₁ ∧ ∀ A n A' n' : ℝ,
      f (A - k₁ * n, A - k₂ * n) * Real.exp (-(β * (A' - k * n'))) =
        f (A' - k₁ * n', A' - k₂ * n') * Real.exp (-(β * (A - k * n))) := by
  obtain ⟨c, β₁, β₂, -, h1, h2, h⟩ := (rangeOdds_iff f).1 h
  obtain ⟨k, hk1, hk2, hk'⟩ : ∃ k, k₂ ≤ k ∧ k ≤ k₁ ∧ (β₁ + β₂) * k = β₁ * k₁ + β₂ * k₂ := by
    rcases (add_nonneg h1 h2).eq_or_lt with h0 | h0
    · have e1 : β₁ = 0 := by linarith
      have e2 : β₂ = 0 := by linarith
      exact ⟨k₂, le_rfl, hk, by rw [e1, e2]; ring⟩
    · refine ⟨(β₁ * k₁ + β₂ * k₂) / (β₁ + β₂), ?_, ?_, mul_div_cancel₀ _ h0.ne'⟩
      · rw [le_div_iff₀ h0]
        nlinarith [mul_le_mul_of_nonneg_left hk h1]
      · rw [div_le_iff₀ h0]
        nlinarith [mul_le_mul_of_nonneg_left hk h2]
  refine ⟨β₁ + β₂, k, add_nonneg h1 h2, hk1, hk2, fun A n A' n' => ?_⟩
  rw [h, h, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  linear_combination (n' - n) * hk'

/-! ### Charges against a default -/

/-- **How much worse a group is than the default, at the end of the range where it is worse**; 0 if
it is worse at neither end.

* `ξ`: the exponent of the metric over persons
* `c₁`, `c₂`: the two ends of the range
* `m`, `m'`: the default and the group

The result is a number. -/
noncomputable def rangeExcess (ξ c₁ c₂ : ℝ) (m m' : Multiset (ℝ × ℝ)) : ℝ :=
  max 0 (max (loss ξ (lowOf ξ c₁) m' - loss ξ (lowOf ξ c₁) m)
    (loss ξ (lowOf ξ c₂) m' - loss ξ (lowOf ξ c₂) m))

/-- Nothing is charged exactly if the group is at least as good as the default for every level of
the range.

* `ξ`, `hξ`: the exponent of the metric over persons
* `c₁`, `c₂`: the two ends of the range (implicit)
* `hc`: the first end is the lower one
* `m`, `m'`: the default and the group

The result is an equivalence. -/
theorem rangeExcess_eq_zero (hξ : 0 < ξ) (hc : c₁ ≤ c₂) (m m' : Multiset (ℝ × ℝ)) :
    rangeExcess ξ c₁ c₂ m m' = 0 ↔ AtLeast ξ c₁ c₂ m m' := by
  rw [atLeast_iff_ends hξ hc, rangeExcess, max_eq_left_iff, max_le_iff, sub_nonpos, sub_nonpos]

/-- **What a birth costs, and what it costs to prevent one**: a birth is charged for what the person
lacks to the upper end of the range, and preventing a birth for what the person has beyond the lower
end. For a power inside the range both are charged.

* `ξ`, `hξ`: the exponent of the metric over persons
* `c₁`, `c₂`: the two ends of the range (implicit)
* `hc`: the first end is the lower one
* `ω`, `hω`, `x`: how many persons are born, a positive number, and their power
* `m`: those who live in any case

The result is what the birth costs, and what it costs to prevent it. -/
theorem rangeExcess_birth (hξ : 0 < ξ) (hc : c₁ ≤ c₂) {ω : ℝ} (hω : 0 < ω) (x : ℝ)
    (m : Multiset (ℝ × ℝ)) :
    rangeExcess ξ c₁ c₂ m ((ω, x) ::ₘ m) = ω * max 0 (lowOf ξ x - lowOf ξ c₂) ∧
      rangeExcess ξ c₁ c₂ ((ω, x) ::ₘ m) m = ω * max 0 (lowOf ξ c₁ - lowOf ξ x) := by
  have h : lowOf ξ c₂ ≤ lowOf ξ c₁ := (lowOf_le_iff hξ).2 hc
  constructor
  · rw [rangeExcess, loss_cons, loss_cons, add_sub_cancel_right, add_sub_cancel_right,
      max_eq_right (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) hω.le),
      mul_max_of_nonneg _ _ hω.le, mul_zero]
  · rw [rangeExcess, loss_cons, loss_cons, sub_add_cancel_right, sub_add_cancel_right,
      ← mul_neg, ← mul_neg, neg_sub, neg_sub,
      max_eq_left (mul_le_mul_of_nonneg_left (sub_le_sub_right h _) hω.le),
      mul_max_of_nonneg _ _ hω.le, mul_zero]

end Births

end SafeAgents
