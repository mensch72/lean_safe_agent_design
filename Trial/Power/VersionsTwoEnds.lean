import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Two possible ends: where a mean stops to increase, only one end counts

A way to sum up chance gives each law on numbers a value. Here a law has two ends only: `t` with the
chance `p`, and 0 with the rest. Its value is `b p t`. The four properties `TwoEnds` follow from the
axioms for long-term power, also if "more is better" is weakened to "more is never worse"
(`IsWeakEquiv.twoEnds` in `VersionsWeakMono.lean`).

**Result** (`TwoEnds.const_cases`). If `b` is constant on some interval for some chance, however
short the interval, then for all chances and all ends either the value is the better end
(`b p t = max t 0`) or it is the worse end (`b p t = min t 0`). So there is nothing between a mean
that is strictly increasing and the two extreme ones.
-/

namespace SafeAgents

namespace WholeLow

open Set

/-- **The values of the laws with two ends**, 0 and `t`.

* `b`: the value `b p t` of the law that gives `t` the chance `p` and 0 the rest

The result is a proposition, the conjunction of the fields. -/
structure TwoEnds (b : ℝ → ℝ → ℝ) : Prop where
  /-- if both ends are 0, the value is 0 -/
  zero : ∀ p ∈ Ioo (0 : ℝ) 1, b p 0 = 0
  /-- a better end is never worse -/
  mono : ∀ p ∈ Ioo (0 : ℝ) 1, Monotone (b p)
  /-- a law may be drawn in two stages -/
  comp : ∀ p ∈ Ioo (0 : ℝ) 1, ∀ q ∈ Ioo (0 : ℝ) 1, ∀ t, b p (b q t) = b (p * q) t
  /-- the ends may be named in the other order, and all values shifted by `t` -/
  turn : ∀ p ∈ Ioo (0 : ℝ) 1, ∀ t, b p t = t + b (1 - p) (-t)

variable {b : ℝ → ℝ → ℝ}

/-- the chance of the other end.

* `p`: a chance (implicit)
* `hp`: it lies strictly between 0 and 1

The result is that `1 − p` is one, too. -/
theorem other_mem {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : 1 - p ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [hp.2], by linarith [hp.1]⟩

namespace TwoEnds

/-- **Good and bad change places**: the values with the opposite sign meet the same properties.

* `h`: the four properties
* `b`: the values (implicit)

The result is the list for the values `−b p (−t)`. -/
theorem flip (h : TwoEnds b) : TwoEnds fun p t => -b p (-t) where
  zero p hp := by simp [h.zero p hp]
  mono p hp x y hxy := neg_le_neg (h.mono p hp (neg_le_neg hxy))
  comp p hp q hq t := by simp only [neg_neg, h.comp p hp q hq]
  turn p hp t := by
    have := h.turn p hp (-t)
    linarith

/-- a value with one end at 0 is at most the other end, if that is not below 0.

* `b`: the values of the laws with one end at 0, by the chance of the other end and that end
  (implicit)
* `h`: the four properties
* `p`: the chance (implicit)
* `hp`: it lies strictly between 0 and 1
* `t`: the other end (implicit)
* `ht`: it is not below 0

The result is the inequality. -/
theorem le_self (h : TwoEnds b) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    b p t ≤ t := by
  have h1 := h.turn p hp t
  have h2 := h.mono _ (other_mem hp) (neg_nonpos.2 ht)
  rw [h.zero _ (other_mem hp)] at h2
  linarith

/-- a greater chance of a good end is never worse.

* `b`: the values of the laws with one end at 0, by the chance of the other end and that end
  (implicit)
* `h`: the four properties
* `p`, `q`: the two chances (implicit)
* `hp`, `hq`: they lie strictly between 0 and 1
* `hpq`: the first is smaller
* `t`: the good end (implicit)
* `ht`: it is not below 0

The result is the inequality. -/
theorem chance_mono (h : TwoEnds b) {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1)
    (hpq : p < q) {t : ℝ} (ht : 0 ≤ t) : b p t ≤ b q t := by
  have hr : p / q ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hp.1 hq.1, (div_lt_one hq.1).2 hpq⟩
  have e := h.comp _ hr q hq t
  rw [div_mul_cancel₀ _ hq.1.ne'] at e
  rw [← e]
  have h0 := h.mono q hq ht
  rw [h.zero q hq] at h0
  exact h.le_self hr h0

/-- **One case in which the better end alone counts is enough**: if for one chance `p` and one end
`c > 0` the value is `c`, then the better end counts always.

* `b`: the values of the laws with one end at 0, by the chance of the other end and that end
  (implicit)
* `h`: the four properties
* `p`: the chance (implicit)
* `hp`: it lies strictly between 0 and 1
* `c`: the end (implicit)
* `hc`: it is positive
* `e`: the value is that end
* `q`: any chance

The result is the equation for all chances and ends. -/
theorem best_of_fixed (h : TwoEnds b) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {c : ℝ} (hc : 0 < c)
    (e : b p c = c) : ∀ q ∈ Ioo (0 : ℝ) 1, ∀ t, b q t = max t 0 := by
  -- the same end for all chances
  have hpow : ∀ n : ℕ, p ^ (n + 1) ∈ Ioo (0 : ℝ) 1 := fun n =>
    ⟨pow_pos hp.1 _, pow_lt_one₀ hp.1.le hp.2 (Nat.succ_ne_zero n)⟩
  have e1 : ∀ n : ℕ, b (p ^ (n + 1)) c = c := fun n => by
    induction n with
    | zero => simpa using e
    | succ n ih => rw [pow_succ', ← h.comp p hp _ (hpow n), ih, e]
  have e2 : ∀ q ∈ Ioo (0 : ℝ) 1, b q c = c := fun q hq => by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hq.1 hp.2
    have hn' : p ^ (n + 1) < q := (pow_le_pow_of_le_one hp.1.le hp.2.le (Nat.le_succ n)).trans_lt hn
    refine le_antisymm (h.le_self hq hc.le) ?_
    exact (e1 n).ge.trans (h.chance_mono (hpow n) hq hn' hc.le)
  -- a bad end counts nothing: first at the distance `c`, then at twice the distance
  have n0 : ∀ q ∈ Ioo (0 : ℝ) 1, b q (-c) = 0 := fun q hq => by
    have := h.turn _ (other_mem hq) c
    rw [e2 _ (other_mem hq), sub_sub_cancel] at this
    linarith
  have dbl : ∀ t, 0 ≤ t → (∀ q ∈ Ioo (0 : ℝ) 1, b q (-t) = 0) →
      ∀ q ∈ Ioo (0 : ℝ) 1, b q (-(2 * t)) = 0 := fun t ht hN q hq => by
    have hr : √q ∈ Ioo (0 : ℝ) 1 := ⟨Real.sqrt_pos.2 hq.1, (Real.sqrt_lt' one_pos).2 (by
      rw [one_pow]; exact hq.2)⟩
    have h1 := h.turn _ hr (-(2 * t))
    have h2 := h.turn _ (other_mem hr) t
    rw [sub_sub_cancel, hN _ hr, add_zero] at h2
    have h3 := h.mono _ (other_mem hr) (by linarith : t ≤ 2 * t)
    rw [neg_neg] at h1
    have h4 : -t ≤ b (√q) (-(2 * t)) := by linarith
    have h5 := h.mono _ hr (by linarith : -(2 * t) ≤ 0)
    rw [h.zero _ hr] at h5
    have e3 := h.comp _ hr _ hr (-(2 * t))
    rw [Real.mul_self_sqrt hq.1.le] at e3
    rw [← e3]
    refine le_antisymm ?_ ?_
    · exact (h.mono _ hr h5).trans (h.zero _ hr).le
    · exact (hN _ hr).ge.trans (h.mono _ hr h4)
  have far : ∀ n : ℕ, ∀ q ∈ Ioo (0 : ℝ) 1, b q (-(2 ^ n * c)) = 0 := fun n => by
    induction n with
    | zero => simpa using n0
    | succ n ih =>
      have := dbl _ (by positivity) ih
      rwa [← mul_assoc, ← pow_succ'] at this
  have bad : ∀ t, 0 ≤ t → ∀ q ∈ Ioo (0 : ℝ) 1, b q (-t) = 0 := fun t ht q hq => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t / c) one_lt_two
    rw [div_lt_iff₀ hc] at hn
    refine le_antisymm ?_ ?_
    · exact (h.mono q hq (neg_nonpos.2 ht)).trans (h.zero q hq).le
    · exact (far n q hq).ge.trans (h.mono q hq (neg_le_neg hn.le))
  intro q hq t
  rcases le_total t 0 with ht | ht
  · rw [max_eq_right ht]
    simpa using bad (-t) (neg_nonneg.2 ht) q hq
  · rw [max_eq_left ht, h.turn q hq t, bad t ht _ (other_mem hq), add_zero]

/-- **One case in which the worse end alone counts is enough**: if for one chance and one end
`y > 0` the value is 0, then the worse end counts always.

* `b`: the values of the laws with one end at 0, by the chance of the other end and that end
  (implicit)
* `h`: the four properties
* `p`: the chance (implicit)
* `hp`: it lies strictly between 0 and 1
* `y`: the end (implicit)
* `hy`: it is positive
* `e`: the value is 0
* `q`: any chance

The result is the equation for all chances and ends. -/
theorem worst_of_zero (h : TwoEnds b) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {y : ℝ} (hy : 0 < y)
    (e : b p y = 0) : ∀ q ∈ Ioo (0 : ℝ) 1, ∀ t, b q t = min t 0 := fun q hq t => by
  have h1 := h.turn p hp y
  have h2 := h.flip.best_of_fixed (other_mem hp) hy (by linarith) q hq (-t)
  rw [neg_neg] at h2
  have h3 : b q t = -max (-t) 0 := by linarith
  rw [h3]
  rcases le_total t 0 with ht | ht
  · rw [min_eq_left ht, max_eq_left (neg_nonneg.2 ht), neg_neg]
  · rw [min_eq_right ht, max_eq_right (neg_nonpos.2 ht), neg_zero]

/-- the case of an interval of good ends.

* `b`: the values of the laws with one end at 0, by the chance of the other end and that end
  (implicit)
* `h`: the four properties
* `α`: the chance (implicit)
* `hα`: it lies strictly between 0 and 1
* `x`, `y`: the ends of the interval (implicit)
* `hx`: it is not below 0
* `hxy`: they are in this order
* `e`: the values are the same

The result: the better end counts always, or the worse end counts always. -/
theorem const_cases_pos (h : TwoEnds b) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {x y : ℝ} (hx : 0 ≤ x)
    (hxy : x < y) (e : b α x = b α y) : (∀ q ∈ Ioo (0 : ℝ) 1, ∀ t, b q t = max t 0) ∨
      ∀ q ∈ Ioo (0 : ℝ) 1, ∀ t, b q t = min t 0 := by
  have hy : 0 < y := hx.trans_lt hxy
  have pos : ∀ p ∈ Ioo (0 : ℝ) 1, 0 ≤ b p y := fun p hp =>
    (h.zero p hp).ge.trans (h.mono p hp hy.le)
  by_cases hA : ∃ p ∈ Ioo (0 : ℝ) 1, x < b p y
  · obtain ⟨p, hp, hz⟩ := hA
    have e1 : b α (b p y) = b α y :=
      le_antisymm (h.mono α hα (h.le_self hp hy.le)) (e ▸ h.mono α hα hz.le)
    have e2 : b p (b α y) = b α y := by
      rw [h.comp p hp α hα, mul_comm, ← h.comp α hα p hp, e1]
    rcases (pos α hα).eq_or_lt with h0 | h0
    · exact Or.inr (h.worst_of_zero hα hy h0.symm)
    · exact Or.inl (h.best_of_fixed hp h0 e2)
  · push Not at hA
    right
    obtain ⟨z, hz⟩ : ∃ z, z = sSup ((fun p => b p y) '' Ioo (0 : ℝ) 1) := ⟨_, rfl⟩
    have bd : BddAbove ((fun p => b p y) '' Ioo (0 : ℝ) 1) :=
      ⟨x, by rintro _ ⟨p, hp, rfl⟩; exact hA p hp⟩
    have ne : ((fun p => b p y) '' Ioo (0 : ℝ) 1).Nonempty := ⟨_, α, hα, rfl⟩
    have z1 : ∀ p ∈ Ioo (0 : ℝ) 1, b p y ≤ z := fun p hp => hz ▸ le_csSup bd ⟨p, hp, rfl⟩
    have zx : z ≤ x := hz ▸ csSup_le ne (by rintro _ ⟨p, hp, rfl⟩; exact hA p hp)
    rcases ((pos α hα).trans (z1 α hα)).eq_or_lt with z0 | z0
    · exact h.worst_of_zero hα hy (le_antisymm (z0 ▸ z1 α hα) (pos α hα))
    · exfalso
      -- the value at `z` itself comes near to `z`
      have near : ∀ w < z, ∃ r ∈ Ioo (0 : ℝ) 1, w < b r z := fun w hw => by
        rw [hz] at hw
        obtain ⟨_, ⟨p, hp, rfl⟩, hwp⟩ := exists_lt_of_lt_csSup ne hw
        have hr : √p ∈ Ioo (0 : ℝ) 1 := ⟨Real.sqrt_pos.2 hp.1, (Real.sqrt_lt' one_pos).2 (by
          rw [one_pow]; exact hp.2)⟩
        refine ⟨√p, hr, hwp.trans_le ?_⟩
        have e3 := h.comp _ hr _ hr y
        rw [Real.mul_self_sqrt hp.1.le] at e3
        show b p y ≤ _
        rw [← e3]
        exact h.mono _ hr (z1 _ hr)
      obtain ⟨t, t1, t2⟩ := exists_between (lt_min (zx.trans_lt hxy) (by linarith : z < 2 * z))
      have t3 : t < y := t2.trans_le (min_le_left _ _)
      have t4 : t < 2 * z := t2.trans_le (min_le_right _ _)
      have zt : ∀ p ∈ Ioo (0 : ℝ) 1, b p t ≤ z := fun p hp => (h.mono p hp t3.le).trans (z1 p hp)
      obtain ⟨r, hr, hr1⟩ := near (t - z) (by linarith)
      obtain ⟨r', hr', hr2⟩ := near (2 * z - t) (by linarith)
      have k1 := h.mono r hr t1.le
      have k2 := h.turn _ (other_mem hr) (-t)
      rw [sub_sub_cancel, neg_neg] at k2
      have k3 : -z ≤ b (1 - r) (-t) := by linarith
      have k4 := h.mono _ (other_mem hr') k3
      have k5 := h.turn _ (other_mem hr') (-z)
      rw [sub_sub_cancel, neg_neg] at k5
      have hm : (1 - r') * (1 - r) ∈ Ioo (0 : ℝ) 1 :=
        ⟨mul_pos (other_mem hr').1 (other_mem hr).1,
          (mul_lt_of_lt_one_left (other_mem hr).1 (other_mem hr').2).trans (other_mem hr).2⟩
      have k6 := h.comp _ (other_mem hr') _ (other_mem hr) (-t)
      have k7 := h.turn _ hm (-t)
      rw [neg_neg] at k7
      have k8 := zt _ (other_mem hm)
      linarith

/-- **Where a mean stops to increase, only one end counts.** If for some chance the value is the
same for two different ends, then either the better end counts always, or the worse end does.

* `b`: the values of the laws with one end at 0, by the chance of the other end and that end
  (implicit)
* `h`: the four properties
* `α`: the chance (implicit)
* `hα`: it lies strictly between 0 and 1
* `x`, `y`: the two ends (implicit)
* `hxy`: they are in this order
* `e`: the values are the same

The result is the alternative, for all chances and ends. -/
theorem const_cases (h : TwoEnds b) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {x y : ℝ} (hxy : x < y)
    (e : b α x = b α y) : (∀ q ∈ Ioo (0 : ℝ) 1, ∀ t, b q t = max t 0) ∨
      ∀ q ∈ Ioo (0 : ℝ) 1, ∀ t, b q t = min t 0 := by
  rcases le_total 0 x with hx | hx
  · exact h.const_cases_pos hα hx hxy e
  rcases le_total y 0 with hy | hy
  · rcases h.flip.const_cases_pos hα (neg_nonneg.2 hy) (neg_lt_neg hxy) (by
      simp only [neg_neg, e]) with h1 | h1
    · refine Or.inr fun q hq t => ?_
      have := h1 q hq (-t)
      rw [neg_neg] at this
      rw [← neg_eq_iff_eq_neg.2 this.symm, ← min_neg_neg, neg_neg, neg_zero]
    · refine Or.inl fun q hq t => ?_
      have := h1 q hq (-t)
      rw [neg_neg] at this
      rw [← neg_eq_iff_eq_neg.2 this.symm, ← max_neg_neg, neg_neg, neg_zero]
  · have h1 := h.mono α hα hx
    have h2 := h.mono α hα hy
    rw [h.zero α hα] at h1 h2
    have h3 : b α y = 0 := le_antisymm (e ▸ h1) h2
    rcases hy.eq_or_lt with h4 | h4
    · -- `y = 0`: the interval lies on the bad side
      have h5 := h.turn _ hα x
      have h6 : b (1 - α) (-x) = -x := by linarith
      exact Or.inl (h.best_of_fixed (other_mem hα) (by linarith) h6)
    · exact Or.inr (h.worst_of_zero hα h4 h3)

end TwoEnds

end WholeLow

end SafeAgents
