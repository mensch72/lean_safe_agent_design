import Trial.Power.BirthsDemands

/-!
# A range of levels: groups that cannot be compared

Instead of one critical level take a range `[c₁, c₂]` (after Rabinowicz 2009 and Gustafsson 2020): a
group counts as at least as good, or as better, only if it is so for every level of the range
(`AtLeast`, `Better`; by `atLeast_iff_ends`, `better_iff_ends` the two ends decide). This is a
relation and no number: for `c₁ < c₂` some groups cannot be compared (`comparable_iff`). A birth
with the power `x` is at least as good as none exactly if `x ≥ c₂`, and at least as bad exactly if
`x ≤ c₁` (`birth_iff`).

The demands of `Trial/Power/BirthsMoment.lean` and `BirthsDemands.lean`, read for this relation,
with `b > 0` where it is needed:

| Demand | Verdict |
|---|---|
| `range_repugnant`: no repugnant conclusion above `b` | iff `b < c₂` |
| `range_sadistic`: no sadistic conclusion at `b` | iff `c₁ ≤ b ≤ c₂` |
| `range_strongSadistic`: no strong sadistic conclusion for `b` | iff `c₁ ≤ b` |
| `range_weakNonSadism`: weak non-sadism with "at least as good as" | iff `c₂ ≤ b` |
| the same with "is not worse than" | iff `c₁ ≤ b` |
| `range_weakQuality`: weak quality addition with "at least as good as" | iff `b < c₁` |
| the same with "is not worse than" | iff `b < c₂` |

So for `c₁ ≤ b < c₂` a range avoids the repugnant, the sadistic and the strong sadistic conclusion
at `b`. This does not contradict the conflicts of `Trial/Power/BirthsConflicts.lean`, since "is not
better than" is not transitive here. The price is **`range_price`**: exactly if `b < c₂`, every
group of powerless humans is not worse than some group of humans who all have more than `b`.

What a robot can do with options that cannot be compared is the subject of
`Trial/Power/BirthsRangeRule.lean` and `Trial/Rules/HierRange.lean`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives

namespace Births

variable {ξ b c₁ c₂ : ℝ}

/-- **At least as good for every level of the range.**

* `c₁`, `c₂`: the two ends of the range
* `ξ`: the exponent for the players; it is positive where this is needed
* `m`, `m'`: the two groups; the second is said to be at least as good, or better

The result is a proposition. -/
def AtLeast (ξ c₁ c₂ : ℝ) (m m' : Multiset (ℝ × ℝ)) : Prop :=
  ∀ c, c₁ ≤ c → c ≤ c₂ → loss ξ (lowOf ξ c) m' ≤ loss ξ (lowOf ξ c) m

/-- **Better for every level of the range.**

* `c₁`, `c₂`: the two ends of the range
* `ξ`: the exponent for the players; it is positive where this is needed
* `m`, `m'`: the two groups; the second is said to be at least as good, or better

The result is a proposition. -/
def Better (ξ c₁ c₂ : ℝ) (m m' : Multiset (ℝ × ℝ)) : Prop :=
  ∀ c, c₁ ≤ c → c ≤ c₂ → loss ξ (lowOf ξ c) m' < loss ξ (lowOf ξ c) m

/-- Powerlessness at a level of the range lies between those at the two ends.

* `c₁`, `c₂`: the two ends of the range (implicit)
* `ξ`, `hξ`: the exponent for the players; it is positive where this is needed
* `c`, `h1`, `h2`: a level of the range

The result is two inequalities. -/
theorem lowOf_between (hξ : 0 < ξ) {c : ℝ} (h1 : c₁ ≤ c) (h2 : c ≤ c₂) :
    lowOf ξ c₂ ≤ lowOf ξ c ∧ lowOf ξ c ≤ lowOf ξ c₁ :=
  ⟨(lowOf_le_iff hξ).2 h2, (lowOf_le_iff hξ).2 h1⟩

/-- For "at least as good" the two ends of the range decide.

* `c₁`, `c₂`, `hc`: the two ends of the range
* `ξ`, `hξ`: the exponent for the players; it is positive where this is needed
* `m`, `m'`: the two groups; the second is said to be at least as good, or better

The result is an equivalence. -/
theorem atLeast_iff_ends (hξ : 0 < ξ) (hc : c₁ ≤ c₂) (m m' : Multiset (ℝ × ℝ)) :
    AtLeast ξ c₁ c₂ m m' ↔ loss ξ (lowOf ξ c₁) m' ≤ loss ξ (lowOf ξ c₁) m ∧
      loss ξ (lowOf ξ c₂) m' ≤ loss ξ (lowOf ξ c₂) m := by
  refine ⟨fun h => ⟨h c₁ le_rfl hc, h c₂ hc le_rfl⟩, fun ⟨h1, h2⟩ c hc1 hc2 => ?_⟩
  obtain ⟨h3, h4⟩ := lowOf_between hξ hc1 hc2
  rw [loss_eq, loss_eq] at *
  rcases le_total (size m) (size m') with h5 | h5 <;> nlinarith

/-- For "better" the two ends of the range decide.

* `c₁`, `c₂`, `hc`: the two ends of the range
* `ξ`, `hξ`, `m`, `m'`: as in `atLeast_iff_ends`

The result is an equivalence. -/
theorem better_iff_ends (hξ : 0 < ξ) (hc : c₁ ≤ c₂) (m m' : Multiset (ℝ × ℝ)) :
    Better ξ c₁ c₂ m m' ↔ loss ξ (lowOf ξ c₁) m' < loss ξ (lowOf ξ c₁) m ∧
      loss ξ (lowOf ξ c₂) m' < loss ξ (lowOf ξ c₂) m := by
  refine ⟨fun h => ⟨h c₁ le_rfl hc, h c₂ hc le_rfl⟩, fun ⟨h1, h2⟩ c hc1 hc2 => ?_⟩
  obtain ⟨h3, h4⟩ := lowOf_between hξ hc1 hc2
  rw [loss_eq, loss_eq] at *
  rcases le_total (size m) (size m') with h5 | h5 <;> nlinarith

/-- **A birth**: at least as good as none exactly from the upper end on, at least as bad exactly up
to the lower end.

* `c₁`, `c₂`, `hc`: the two ends of the range
* `ξ`, `hξ`: the exponent for the players; it is positive where this is needed
* `ω`, `hω`: how many are born
* `x`: the power of those who are born
* `m`: the group before the birth

The result is two equivalences. -/
theorem birth_iff (hξ : 0 < ξ) (hc : c₁ ≤ c₂) {ω : ℝ} (hω : 0 < ω) (x : ℝ)
    (m : Multiset (ℝ × ℝ)) : (AtLeast ξ c₁ c₂ m ((ω, x) ::ₘ m) ↔ c₂ ≤ x) ∧
      (AtLeast ξ c₁ c₂ ((ω, x) ::ₘ m) m ↔ x ≤ c₁) := by
  have h : ∀ c, (loss ξ (lowOf ξ c) ((ω, x) ::ₘ m) ≤ loss ξ (lowOf ξ c) m ↔ c ≤ x) ∧
      (loss ξ (lowOf ξ c) m ≤ loss ξ (lowOf ξ c) ((ω, x) ::ₘ m) ↔ x ≤ c) := fun c => by
    rw [loss_cons, add_le_iff_nonpos_left, le_add_iff_nonneg_left,
      ← lowOf_le_iff hξ (x := c) (y := x), ← lowOf_le_iff hξ (x := x) (y := c)]
    constructor <;> constructor <;> intro h
    · exact sub_nonpos.1 (nonpos_of_mul_nonpos_right h hω)
    · exact mul_nonpos_of_nonneg_of_nonpos hω.le (sub_nonpos.2 h)
    · exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h hω)
    · exact mul_nonneg hω.le (sub_nonneg.2 h)
  rw [atLeast_iff_ends hξ hc, atLeast_iff_ends hξ hc, (h c₁).1, (h c₁).2, (h c₂).1, (h c₂).2]
  exact ⟨⟨fun h => h.2, fun h => ⟨hc.trans h, h⟩⟩, ⟨fun h => h.1, fun h => ⟨h, h.trans hc⟩⟩⟩

/-- **All groups can be compared exactly if the range is a single level.**

* `c₁`, `c₂`, `h0`, `hc`: the two ends of the range; `0 ≤ c₁ ≤ c₂`
* `ξ`, `hξ`: the exponent for the players; it is positive where this is needed

The result is an equivalence. -/
theorem comparable_iff (hξ : 0 < ξ) (h0 : 0 ≤ c₁) (hc : c₁ ≤ c₂) :
    (∀ m m', IsProfile m → IsProfile m' → AtLeast ξ c₁ c₂ m m' ∨ AtLeast ξ c₁ c₂ m' m) ↔
      c₁ = c₂ := by
  refine ⟨fun h => hc.eq_or_lt.resolve_right fun hlt => ?_, ?_⟩
  · obtain ⟨x, hx, hx'⟩ := exists_between hlt
    have hm := isProfile_one (one_pos (α := ℝ)) (le_refl (0 : ℝ))
    rcases h _ _ hm (hm.others.cons one_pos (h0.trans hx.le)) with h1 | h1
    · exact absurd ((birth_iff hξ hc one_pos x _).1.1 h1) (not_le.2 hx')
    · exact absurd ((birth_iff hξ hc one_pos x _).2.1 h1) (not_le.2 hx)
  · rintro rfl m m' _ _
    rw [atLeast_iff_ends hξ hc, atLeast_iff_ends hξ hc, and_self_iff, and_self_iff]
    exact le_total _ _

/-! ### The demands, read for a range -/

/-- Enough humans make a difference at both ends.

* `s`, `t`, `hs`, `ht`: the two gains per human; both are positive
* `A`, `B`: the two sums that have to be exceeded (implicit)
* `n`: the least number of humans

The result is a positive number `K ≥ n` of humans for which both gains exceed the sums. -/
theorem exists_enough {s t A B : ℝ} (hs : 0 < s) (ht : 0 < t) (n : ℝ) :
    ∃ K, n ≤ K ∧ 0 < K ∧ A < K * s ∧ B < K * t := by
  obtain ⟨K, hK⟩ : ∃ K, max (max n 1) (max (A / s + 1) (B / t + 1)) ≤ K := ⟨_, le_rfl⟩
  have h1 := max_le_iff.1 ((le_max_left _ _).trans hK)
  have h2 := max_le_iff.1 ((le_max_right _ _).trans hK)
  exact ⟨K, h1.1, one_pos.trans_le h1.2, (div_lt_iff₀ hs).1 ((lt_add_one _).trans_le h2.1),
    (div_lt_iff₀ ht).1 ((lt_add_one _).trans_le h2.2)⟩

/-- **The repugnant conclusion above `b`** is avoided exactly if `b` is below the upper end.

* `c₁`, `c₂`, `hc`: the two ends of the range
* `ξ`, `hξ`: the exponent for the players; it is positive where this is needed
* `b`, `hb`: the level just above which a power is called small; its sign is given where it matters

The result is an equivalence. -/
theorem range_repugnant (hξ : 0 < ξ) (hc : c₁ ≤ c₂) (hb : 0 ≤ b) :
    (¬ ∀ n x x' : ℝ, 0 < n → 0 ≤ x → b < x' → ∃ k, n ≤ k ∧
      Better ξ c₁ c₂ {(n, x)} {(k, x')}) ↔ b < c₂ := by
  refine ⟨fun h => not_le.1 fun hcb => h fun n x x' _ _ hx' => ?_, fun h h1 => ?_⟩
  · have h1 : 0 < lowOf ξ c₁ - lowOf ξ x' :=
      sub_pos.2 ((lowOf_lt_iff hξ).2 ((hc.trans hcb).trans_lt hx'))
    have h2 : 0 < lowOf ξ c₂ - lowOf ξ x' := sub_pos.2 ((lowOf_lt_iff hξ).2 (hcb.trans_lt hx'))
    obtain ⟨K, hK, _, h3, h4⟩ := exists_enough (A := -(n * (lowOf ξ x - lowOf ξ c₁)))
      (B := -(n * (lowOf ξ x - lowOf ξ c₂))) h1 h2 n
    refine ⟨K, hK, (better_iff_ends hξ hc _ _).2 ?_⟩
    rw [loss_one, loss_one, loss_one, loss_one]
    constructor <;> linarith
  · obtain ⟨x, hx, hx'⟩ := exists_between h
    obtain ⟨k, hk, h2⟩ := h1 1 x x one_pos (hb.trans hx.le) hx
    have h3 := ((better_iff_ends hξ hc _ _).1 h2).2
    rw [loss_one, loss_one] at h3
    have := sub_pos.2 ((lowOf_lt_iff hξ).2 hx')
    nlinarith

/-- **The sadistic conclusion at `b > 0`** is avoided exactly if `b` is in the range.

* `c₁`, `c₂`, `h0`, `hc`: the two ends of the range; `0 ≤ c₁ ≤ c₂`
* `ξ`, `hξ`: the exponent for the players; it is positive where this is needed
* `b`, `hb`: the level just above which a power is called small; its sign is given where it matters

The result is an equivalence. -/
theorem range_sadistic (hξ : 0 < ξ) (h0 : 0 ≤ c₁) (hc : c₁ ≤ c₂) (hb : 0 < b) :
    (∀ m a d : Multiset (ℝ × ℝ), IsProfile a → IsProfile d → (∀ q ∈ a, q.2 < b) →
      (∀ q ∈ d, b < q.2) → ¬ Better ξ c₁ c₂ (m + d) (m + a)) ↔ c₁ ≤ b ∧ b ≤ c₂ := by
  have hadd : ∀ (k : ℝ) (m a d : Multiset (ℝ × ℝ)),
      (loss ξ k (m + a) < loss ξ k (m + d) ↔ loss ξ k a < loss ξ k d) := fun k m a d => by
    rw [loss_add, loss_add, add_lt_add_iff_left]
  refine ⟨fun h => ⟨not_lt.1 fun hlt => ?_, not_lt.1 fun hlt => ?_⟩,
    fun ⟨h1, h2⟩ m a d ha hd hab hdb hB => ?_⟩
  · -- many humans with a little more than `b` against one powerless human
    obtain ⟨y, hy, hy'⟩ := exists_between hlt
    have h1 : 0 < lowOf ξ y - lowOf ξ c₁ := sub_pos.2 ((lowOf_lt_iff hξ).2 hy')
    have h2 : 0 < lowOf ξ y - lowOf ξ c₂ := sub_pos.2 ((lowOf_lt_iff hξ).2 (hy'.trans_le hc))
    obtain ⟨K, _, hK, h3, h4⟩ := exists_enough (A := 1 - lowOf ξ c₁) (B := 1 - lowOf ξ c₂) h1 h2 0
    refine h 0 {(1, 0)} {(K, y)} (isProfile_one one_pos le_rfl)
      (isProfile_one hK (hb.le.trans hy.le))
      (fun q hq => by rw [Multiset.mem_singleton.1 hq]; exact hb)
      (fun q hq => by rw [Multiset.mem_singleton.1 hq]; exact hy) ((better_iff_ends hξ hc _ _).2 ?_)
    rw [hadd, hadd, loss_one, loss_one, loss_one, loss_one, lowOf_zero, one_mul, one_mul]
    exact ⟨h3, h4⟩
  · -- many humans with a little less than `b` against one with more
    obtain ⟨x, hx, hx'⟩ := exists_between hlt
    have h1 : 0 < lowOf ξ c₁ - lowOf ξ x := sub_pos.2 ((lowOf_lt_iff hξ).2 (hc.trans_lt hx))
    have h2 : 0 < lowOf ξ c₂ - lowOf ξ x := sub_pos.2 ((lowOf_lt_iff hξ).2 hx)
    obtain ⟨K, _, hK, h3, h4⟩ := exists_enough (A := lowOf ξ c₁) (B := lowOf ξ c₂) h1 h2 0
    refine h 0 {(K, x)} {(1, b + 1)} (isProfile_one hK ((h0.trans hc).trans hx.le))
      (isProfile_one one_pos (by linarith))
      (fun q hq => by rw [Multiset.mem_singleton.1 hq]; exact hx')
      (fun q hq => by rw [Multiset.mem_singleton.1 hq]; exact lt_add_one b)
      ((better_iff_ends hξ hc _ _).2 ?_)
    rw [hadd, hadd, loss_one, loss_one, loss_one, loss_one]
    have := lowOf_pos ξ (b + 1)
    constructor <;> linarith
  · have h3 := (hadd _ _ _ _).1 (hB b h1 h2)
    have h4 := loss_nonneg (ξ := ξ) (k := lowOf ξ b) ha.weight_pos
      fun q hq => ((lowOf_lt_iff hξ).2 (hab q hq)).le
    have h5 := loss_nonpos (ξ := ξ) (k := lowOf ξ b) hd.weight_pos
      fun q hq => ((lowOf_lt_iff hξ).2 (hdb q hq)).le
    linarith

/-- **The strong sadistic conclusion for `b`** is avoided exactly if `b` is not below the lower end.

* `c₁`, `c₂`, `h0`, `hc`: the two ends of the range; `0 ≤ c₁ ≤ c₂`
* `ξ`, `b`, `hξ`, `hb`: as in `range_repugnant`

The result is an equivalence. -/
theorem range_strongSadistic (hξ : 0 < ξ) (h0 : 0 ≤ c₁) (hc : c₁ ≤ c₂) (hb : 0 ≤ b) :
    (¬ ∀ n : ℝ, 0 < n → ∃ m : Multiset (ℝ × ℝ), IsProfile m ∧ n ≤ size m ∧ (∀ q ∈ m, b < q.2) ∧
      Better ξ c₁ c₂ m {(n, 0)}) ↔ c₁ ≤ b := by
  refine ⟨fun h => not_lt.1 fun hlt => h fun n hn => ?_, fun h h1 => ?_⟩
  · obtain ⟨y, hy, hy'⟩ := exists_between hlt
    have h1 : 0 < lowOf ξ y - lowOf ξ c₁ := sub_pos.2 ((lowOf_lt_iff hξ).2 hy')
    have h2 : 0 < lowOf ξ y - lowOf ξ c₂ := sub_pos.2 ((lowOf_lt_iff hξ).2 (hy'.trans_le hc))
    obtain ⟨K, hK, hK0, h3, h4⟩ := exists_enough (A := n * (1 - lowOf ξ c₁))
      (B := n * (1 - lowOf ξ c₂)) h1 h2 n
    refine ⟨{(K, y)}, isProfile_one hK0 (hb.trans hy.le), by rw [size_one]; exact hK,
      fun q hq => by rw [Multiset.mem_singleton.1 hq]; exact hy, (better_iff_ends hξ hc _ _).2 ?_⟩
    rw [loss_one, loss_one, loss_one, loss_one, lowOf_zero]
    exact ⟨h3, h4⟩
  · obtain ⟨m, hm, _, hq, h2⟩ := h1 1 one_pos
    have h3 := h2 c₁ le_rfl hc
    have h4 := loss_nonpos (ξ := ξ) (k := lowOf ξ c₁) hm.weight_pos
      fun q hqm => ((lowOf_lt_iff hξ).2 (h.trans_lt (hq q hqm))).le
    rw [loss_one, lowOf_zero] at h3
    linarith [lowOf_le_one hξ h0]

/-- **The price of a range**: exactly if `b` is below the upper end, every group of powerless humans
is not worse than some group of humans who all have more than `b`.

* `c₁`, `c₂`, `h0`, `hc`: the two ends of the range; `0 ≤ c₁ ≤ c₂`
* `ξ`, `b`, `hξ`, `hb`: as in `range_repugnant`

The result is an equivalence. -/
theorem range_price (hξ : 0 < ξ) (h0 : 0 ≤ c₁) (hc : c₁ ≤ c₂) (hb : 0 ≤ b) :
    (∀ n : ℝ, 0 < n → ∃ m : Multiset (ℝ × ℝ), IsProfile m ∧ (∀ q ∈ m, b < q.2) ∧
      ¬ Better ξ c₁ c₂ {(n, 0)} m) ↔ b < c₂ := by
  refine ⟨fun h => not_le.1 fun hle => ?_, fun h n hn => ?_⟩
  · obtain ⟨m, hm, hq, h1⟩ := h 1 one_pos
    refine h1 fun c hc1 hc2 => ?_
    have h2 : ∀ q ∈ m, c < q.2 := fun q hqm => (hc2.trans hle).trans_lt (hq q hqm)
    obtain ⟨q, hqm⟩ := Multiset.exists_mem_of_ne_zero hm.ne_zero
    obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem hqm
    obtain ⟨ω, x⟩ := q
    have h3 := loss_nonpos (ξ := ξ) (k := lowOf ξ c) (m := m')
      (fun q hq => hm.weight_pos q (Multiset.mem_cons_of_mem hq))
      fun q hq => ((lowOf_lt_iff hξ).2 (h2 q (Multiset.mem_cons_of_mem hq))).le
    have h4 := mul_neg_of_pos_of_neg (hm.weight_pos _ hqm)
      (sub_neg.2 ((lowOf_lt_iff hξ).2 (h2 _ hqm)))
    rw [loss_one, loss_cons, lowOf_zero]
    simp only at h4
    linarith [lowOf_le_one hξ (h0.trans hc1)]
  · obtain ⟨y, hy, hy'⟩ := exists_between h
    have h1 : 0 < lowOf ξ y - lowOf ξ c₂ := sub_pos.2 ((lowOf_lt_iff hξ).2 hy')
    obtain ⟨K, _, hK0, h3, _⟩ := exists_enough (A := n * (1 - lowOf ξ c₂)) (B := 0) h1 h1 0
    refine ⟨{(K, y)}, isProfile_one hK0 (hb.trans hy.le),
      fun q hq => by rw [Multiset.mem_singleton.1 hq]; exact hy, fun h4 => ?_⟩
    have h5 := h4 c₂ hc le_rfl
    rw [loss_one, loss_one, lowOf_zero] at h5
    linarith

/-! ### The two weak conditions, read in two ways -/

/-- **Weak non-sadism** for a relation `R` between groups, read as "the second is at least as good"
or as "the second is not worse".

* `b`: the level just above which a power is called small; its sign is given where it matters
* `R`: the relation between two groups

The result is a proposition. -/
def WeakNonSadism (b : ℝ) (R : Multiset (ℝ × ℝ) → Multiset (ℝ × ℝ) → Prop) : Prop :=
  ∃ n a : ℝ, 0 < n ∧ 0 ≤ a ∧ a < b ∧ ∀ (k y : ℝ) (m : Multiset (ℝ × ℝ)), 0 < k → b < y →
    IsProfile m → R ((n, a) ::ₘ m) ((k, y) ::ₘ m)

/-- **Weak quality addition** for a relation `R` between groups, read in one of these ways.

* `b`: the level just above which a power is called small; its sign is given where it matters
* `h`: how much power the few humans need to have at least
* `R`: the relation between two groups

The result is a proposition. -/
def WeakQuality (b h : ℝ) (R : Multiset (ℝ × ℝ) → Multiset (ℝ × ℝ) → Prop) : Prop :=
  ∀ m, IsProfile m → ∃ n x j a y₀ : ℝ, 0 < n ∧ 0 ≤ x ∧ h ≤ x ∧ 0 < j ∧ 0 ≤ a ∧ a < b ∧ b < y₀ ∧
    ∀ k y : ℝ, 0 < k → b < y → y ≤ y₀ → R ((k, y) ::ₘ (j, a) ::ₘ m) ((n, x) ::ₘ m)

/-- **Weak non-sadism for a range**, for both ways to read it.

* `c₁`, `c₂`, `h0`, `hc`: the two ends of the range; `0 ≤ c₁ ≤ c₂`
* `ξ`, `b`, `hξ`, `hb`: as in `range_sadistic`

The result is two equivalences. -/
theorem range_weakNonSadism (hξ : 0 < ξ) (h0 : 0 ≤ c₁) (hc : c₁ ≤ c₂) (hb : 0 < b) :
    (WeakNonSadism b (AtLeast ξ c₁ c₂) ↔ c₂ ≤ b) ∧
      (WeakNonSadism b (fun m m' => ¬ Better ξ c₁ c₂ m' m) ↔ c₁ ≤ b) := by
  have hm : IsProfile {((1 : ℝ), (0 : ℝ))} := isProfile_one one_pos le_rfl
  have key : ∀ c, 0 ≤ c → c ≤ b → ∀ (k y : ℝ) (m : Multiset (ℝ × ℝ)), 0 < k → b < y →
      loss ξ (lowOf ξ c) ((k, y) ::ₘ m) ≤ loss ξ (lowOf ξ c) ((1, 0) ::ₘ m) :=
    fun c hc0 hcb k y m hk hy => by
      rw [loss_cons, loss_cons, lowOf_zero]
      have h1 := (lowOf_lt_iff hξ).2 (hcb.trans_lt hy)
      nlinarith [lowOf_le_one hξ hc0]
  refine ⟨⟨fun ⟨n, a, hn, ha, hab, h⟩ => not_lt.1 fun hlt => ?_,
    fun h => ⟨1, 0, one_pos, le_rfl, hb, fun k y m hk hy _ c h1 h2 =>
      key c (h0.trans h1) (h2.trans h) k y m hk hy⟩⟩,
    ⟨fun ⟨n, a, hn, ha, hab, h⟩ => not_lt.1 fun hlt => ?_,
      fun h => ⟨1, 0, one_pos, le_rfl, hb, fun k y m hk hy _ h1 =>
        absurd (h1 c₁ le_rfl hc) (not_lt.2 (key c₁ h0 h k y m hk hy))⟩⟩⟩
  · obtain ⟨y, hy, hy'⟩ := exists_between hlt
    have h1 : 0 < lowOf ξ y - lowOf ξ c₂ := sub_pos.2 ((lowOf_lt_iff hξ).2 hy')
    obtain ⟨K, _, hK, h2, _⟩ := exists_enough (A := n * (lowOf ξ a - lowOf ξ c₂)) (B := 0) h1 h1 0
    have h3 := h K y _ hK hy hm c₂ hc le_rfl
    rw [loss_cons, loss_cons] at h3
    linarith
  · obtain ⟨y, hy, hy'⟩ := exists_between hlt
    have h1 : 0 < lowOf ξ y - lowOf ξ c₁ := sub_pos.2 ((lowOf_lt_iff hξ).2 hy')
    have h2 : 0 < lowOf ξ y - lowOf ξ c₂ := sub_pos.2 ((lowOf_lt_iff hξ).2 (hy'.trans_le hc))
    obtain ⟨K, _, hK, h3, h4⟩ := exists_enough (A := n * (lowOf ξ a - lowOf ξ c₁))
      (B := n * (lowOf ξ a - lowOf ξ c₂)) h1 h2 0
    refine h K y _ hK hy hm ((better_iff_ends hξ hc _ _).2 ?_)
    rw [loss_cons, loss_cons, loss_cons, loss_cons]
    constructor <;> linarith

/-- **Weak quality addition for a range**, for both ways to read it.

* `c₁`, `c₂`, `hc`: the two ends of the range
* `ξ`, `b`, `hξ`, `hb`: as in `range_sadistic`
* `t`: how much power the few humans need to have at least

The result is two equivalences. -/
theorem range_weakQuality (hξ : 0 < ξ) (hc : c₁ ≤ c₂) (hb : 0 < b) (t : ℝ) :
    (WeakQuality b t (AtLeast ξ c₁ c₂) ↔ b < c₁) ∧
      (WeakQuality b t (fun m m' => ¬ Better ξ c₁ c₂ m' m) ↔ b < c₂) := by
  have hm : IsProfile {((1 : ℝ), (0 : ℝ))} := isProfile_one one_pos le_rfl
  have key : ∀ c y₀, y₀ ≤ c → ∀ (k y : ℝ) (m : Multiset (ℝ × ℝ)), 0 < k → y ≤ y₀ →
      loss ξ (lowOf ξ c) ((1, max 0 t) ::ₘ m) ≤ loss ξ (lowOf ξ c) ((k, y) ::ₘ (1, 0) ::ₘ m) :=
    fun c y₀ hyc k y m hk hy => by
      rw [loss_cons, loss_cons, loss_cons, lowOf_zero]
      have h1 := (lowOf_le_iff hξ).2 (hy.trans hyc)
      have h2 := lowOf_le_one hξ (le_max_left 0 t)
      nlinarith
  refine ⟨⟨fun h => not_le.1 fun hle => ?_, fun h m _ => ?_⟩,
    ⟨fun h => not_le.1 fun hle => ?_, fun h m _ => ?_⟩⟩
  · obtain ⟨n, x, j, a, y₀, hn, hx, _, hj, ha, _, hy₀, h1⟩ := h _ hm
    have h2 : 0 < lowOf ξ c₁ - lowOf ξ y₀ := sub_pos.2 ((lowOf_lt_iff hξ).2 (hle.trans_lt hy₀))
    obtain ⟨K, _, hK, h3, _⟩ := exists_enough
      (A := j * (lowOf ξ a - lowOf ξ c₁) - n * (lowOf ξ x - lowOf ξ c₁)) (B := 0) h2 h2 0
    have h4 := h1 K y₀ hK hy₀ le_rfl c₁ le_rfl hc
    rw [loss_cons, loss_cons, loss_cons] at h4
    linarith
  · obtain ⟨y₀, hy₀, hy₀'⟩ := exists_between h
    exact ⟨1, max 0 t, 1, 0, y₀, one_pos, le_max_left _ _, le_max_right _ _, one_pos, le_rfl, hb,
      hy₀, fun k y hk _ hy c h1 _ => key c y₀ (hy₀'.le.trans h1) k y m hk hy⟩
  · obtain ⟨n, x, j, a, y₀, hn, hx, _, hj, ha, _, hy₀, h1⟩ := h _ hm
    have h2 : 0 < lowOf ξ c₁ - lowOf ξ y₀ :=
      sub_pos.2 ((lowOf_lt_iff hξ).2 ((hc.trans hle).trans_lt hy₀))
    have h2' : 0 < lowOf ξ c₂ - lowOf ξ y₀ := sub_pos.2 ((lowOf_lt_iff hξ).2 (hle.trans_lt hy₀))
    obtain ⟨K, _, hK, h3, h4⟩ := exists_enough
      (A := j * (lowOf ξ a - lowOf ξ c₁) - n * (lowOf ξ x - lowOf ξ c₁))
      (B := j * (lowOf ξ a - lowOf ξ c₂) - n * (lowOf ξ x - lowOf ξ c₂)) h2 h2' 0
    refine h1 K y₀ hK hy₀ le_rfl ((better_iff_ends hξ hc _ _).2 ?_)
    rw [loss_cons, loss_cons, loss_cons, loss_cons, loss_cons, loss_cons]
    constructor <;> linarith
  · obtain ⟨y₀, hy₀, hy₀'⟩ := exists_between h
    exact ⟨1, max 0 t, 1, 0, y₀, one_pos, le_max_left _ _, le_max_right _ _, one_pos, le_rfl, hb,
      hy₀, fun k y hk _ hy h1 => absurd (h1 c₂ hc le_rfl)
        (not_lt.2 (key c₂ y₀ hy₀'.le k y m hk hy))⟩

end Births

end SafeAgents
