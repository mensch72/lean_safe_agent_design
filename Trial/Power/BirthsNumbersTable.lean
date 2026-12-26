import Trial.Power.BirthsNumbers
import Trial.Power.BirthsMomentTable

/-!
# What the axioms on births ask of the divisor

By `numbers_iff` every value of groups that keeps the axioms (P1), (P3), (P4) and (P2) for equal
numbers is `−(1/ξ) log₂ (∑ ω 2^(−ξ x) / u(∑ ω))` with a divisor `u(N) > 0`. This file reads off
what each axiom on groups of different sizes asks of `u`, each as an equivalence:

| Axiom | asks |
|---|---|
| a further player never changes a comparison, whatever the sizes (P2) | `u` constant |
| one human has its own power as the value (P5) | `u(1) = 1` |
| equals have their power as the value, whatever their number | `u(N) = N` |
| only the shares of the numbers count | `u(N) = u(1) N` |
| two equally good groups are as good together | `u(N) = u(1) N` |
| people born with the present value as power change nothing | `u(N) = N + c`, `c ≥ 0` |
| people born with at least the present value never lower it | `u(N) − N` never falls |
| people born with at most the present value never raise it | `u(N) − N` never rises |
| of two groups of equals the larger is as good at least | `u(N) / N` never falls |
| no birth raises the value | `u` never rises |
| no repugnant conclusion | `u(N) / N` bounded from some number on |
| from some power on, a birth never lowers the value | impossible |

The last three rows, and the lists that single out the total (`u = 1`) and the mean (`u(N) = N`),
are in `Trial/Power/BirthsNumbersLists.lean`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives

namespace Births

/-! ### Groups together -/

/-- Two profiles together are a profile.

* `m`, `n`, `hm`, `hn`: the profiles

The result is `IsProfile (m + n)`. -/
theorem isProfile_add {m n : Multiset (ℝ × ℝ)} (hm : IsProfile m) (hn : IsProfile n) :
    IsProfile (m + n) :=
  ⟨fun h0 => hm.ne_zero (add_eq_zero.1 h0).1,
    fun q hq => (Multiset.mem_add.1 hq).elim (hm.weight_pos q) (hn.weight_pos q),
    fun q hq => (Multiset.mem_add.1 hq).elim (hm.power_nonneg q) (hn.power_nonneg q)⟩

/-- The powerlessness of two groups together.

* `ξ`: the exponent
* `m`, `n`: the groups

The result is an equation. -/
theorem aggLow_together (ξ : ℝ) (m n : Multiset (ℝ × ℝ)) :
    aggLow ξ (m + n) = aggLow ξ m + aggLow ξ n := by
  rw [aggLow, Multiset.map_add, Multiset.sum_add, aggLow, aggLow]

/-- The powerlessness of a multiplied group.

* `ξ`, `k`: the exponent and the factor
* `m`: the group

The result is an equation. -/
theorem aggLow_scaled (ξ k : ℝ) (m : Multiset (ℝ × ℝ)) :
    aggLow ξ (scaled k m) = k * aggLow ξ m := by
  induction m using Multiset.induction_on with
  | empty => simp [aggLow, scaled]
  | cons q m ih => rw [scaled_cons, aggLow_cons, ih, aggLow_cons]; ring

/-! ### Values with a divisor -/

/-- **The value `Φ` has the exponent `ξ` and the divisor `u`.**

* `ξ`: the exponent
* `u`: the divisor, a function of the number of humans
* `Φ`: the value of a group

The result is a proposition, the conjunction of the fields. -/
structure HasDivisor (ξ : ℝ) (u : ℝ → ℝ) (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop where
  /-- the exponent is positive -/
  pos : 0 < ξ
  /-- the divisor is positive for positive numbers of humans

  * `N`: a number of humans -/
  num_pos : ∀ N, 0 < N → 0 < u N
  /-- the value is `−(1/ξ) log₂ (∑ ω 2^(−ξ x) / u(∑ ω))`

  * `m`: the group -/
  form : ∀ m, IsProfile m → Φ m = dividedBy ξ u m

namespace HasDivisor

variable {ξ : ℝ} {u : ℝ → ℝ} {Φ : Multiset (ℝ × ℝ) → ℝ}

/-- The sum over the humans, read off the value.

* `ξ`, `u`, `Φ`: the exponent, the divisor and the value of a group (implicit)
* `h`: `Φ` has the divisor `u`
* `m`, `hm`: a group

The result is `2^(−ξ Φ m) · u(N) = ∑ ω 2^(−ξ x)`. -/
theorem low (h : HasDivisor ξ u Φ) {m : Multiset (ℝ × ℝ)} (hm : IsProfile m) :
    lowOf ξ (Φ m) * u (size m) = aggLow ξ m := by
  have hN := h.num_pos _ (size_pos' hm.ne_zero hm.allPos)
  rw [h.form m hm, dividedBy,
    lowOf_levelL h.pos.ne' (div_pos (aggLow_pos ξ hm.ne_zero hm.weight_pos) hN),
    div_mul_cancel₀ _ hN.ne']

/-- When the value is at most `y`.

* `ξ`, `u`, `Φ`: the exponent, the divisor and the value of a group (implicit)
* `h`: `Φ` has the divisor `u`
* `m`, `hm`: a group
* `y`: a power

The result is an equivalence. -/
theorem le_iff (h : HasDivisor ξ u Φ) {m : Multiset (ℝ × ℝ)} (hm : IsProfile m) {y : ℝ} :
    Φ m ≤ y ↔ lowOf ξ y * u (size m) ≤ aggLow ξ m := by
  rw [← h.low hm, mul_le_mul_iff_left₀ (h.num_pos _ (size_pos' hm.ne_zero hm.allPos)),
    lowOf_le_iff h.pos]

/-- When the value is at least `y`.

* `ξ`, `u`, `Φ`: the exponent, the divisor and the value of a group (implicit)
* `h`: `Φ` has the divisor `u`
* `m`, `hm`: a group
* `y`: a power

The result is an equivalence. -/
theorem ge_iff (h : HasDivisor ξ u Φ) {m : Multiset (ℝ × ℝ)} (hm : IsProfile m) {y : ℝ} :
    y ≤ Φ m ↔ aggLow ξ m ≤ lowOf ξ y * u (size m) := by
  rw [← h.low hm, mul_le_mul_iff_left₀ (h.num_pos _ (size_pos' hm.ne_zero hm.allPos)),
    lowOf_le_iff h.pos]

/-- When the value is `y`.

* `ξ`, `u`, `Φ`: the exponent, the divisor and the value of a group (implicit)
* `h`: `Φ` has the divisor `u`
* `m`, `hm`: a group
* `y`: a power

The result is an equivalence. -/
theorem eq_iff (h : HasDivisor ξ u Φ) {m : Multiset (ℝ × ℝ)} (hm : IsProfile m) {y : ℝ} :
    Φ m = y ↔ aggLow ξ m = lowOf ξ y * u (size m) := by
  rw [le_antisymm_iff, h.le_iff hm, h.ge_iff hm, le_antisymm_iff, and_comm]

/-- **`N` equals can have any value from some value on.**

* `ξ`, `u`, `Φ`: the exponent, the divisor and the value of a group (implicit)
* `h`: `Φ` has the divisor `u`
* `N`, `hN`: the number of humans
* `y`, `hy`: a value, at least that of `N` humans with the power 0

The result is their power. -/
theorem exists_equals (h : HasDivisor ξ u Φ) {N : ℝ} (hN : 0 < N) {y : ℝ} (hy : Φ {(N, 0)} ≤ y) :
    ∃ x, 0 ≤ x ∧ Φ {(N, x)} = y := by
  have p0 := isProfile_one hN le_rfl
  refine ⟨y - Φ {(N, 0)}, sub_nonneg.2 hy, (h.eq_iff (isProfile_one hN (sub_nonneg.2 hy))).2 ?_⟩
  have e := h.low p0
  rw [aggLow_singleton, lowOf_zero, mul_one, size_one] at e
  have e1 : lowOf ξ y = lowOf ξ (y - Φ {(N, 0)}) * lowOf ξ (Φ {(N, 0)}) := by
    rw [← lowOf_add, sub_add_cancel]
  rw [aggLow_singleton, size_one, e1, mul_assoc, e, mul_comm]

/-! ### The conditions -/

/-- **A further player never changes a comparison, whatever the sizes**: the divisor is constant.

* `ξ`, `u`, `Φ`: the exponent, the divisor and the value of a group (implicit)
* `h`: `Φ` has the divisor `u`

The result is the equivalence. -/
theorem separable_iff (h : HasDivisor ξ u Φ) :
    AxiomSeparable Φ ↔ ∀ M N, 0 < M → 0 < N → u M = u N := by
  constructor
  · intro hs M N hM hN
    have pq : IsProfile {((1 : ℝ), (0 : ℝ))} := isProfile_one one_pos le_rfl
    -- two groups with the same value `y`, and with one more human each
    have key : ∀ y, Φ {(M, 0)} ≤ y → Φ {(N, 0)} ≤ y →
        (1 + lowOf ξ y * u M) * u (1 + N) = (1 + lowOf ξ y * u N) * u (1 + M) := by
      intro y h1 h2
      obtain ⟨x, hx, ex⟩ := h.exists_equals hM h1
      obtain ⟨x', hx', ex'⟩ := h.exists_equals hN h2
      have p1 := isProfile_one hM hx
      have p2 := isProfile_one hN hx'
      have q1 := isProfile_cons (q := (1, 0)) one_pos le_rfl p1
      have q2 := isProfile_cons (q := (1, 0)) one_pos le_rfl p2
      have e : Φ ((1, 0) ::ₘ {(M, x)}) = Φ ((1, 0) ::ₘ {(N, x')}) :=
        le_antisymm ((hs _ _ _ one_pos le_rfl p1 p2).2 (ex.trans ex'.symm).le)
          ((hs _ _ _ one_pos le_rfl p2 p1).2 (ex'.trans ex.symm).le)
      have e1 := (h.eq_iff q1).1 e
      have e2 := h.low q2
      have e3 := (h.eq_iff p1).1 ex
      have e4 := (h.eq_iff p2).1 ex'
      rw [size_one] at e3 e4
      rw [aggLow_cons, e3, size_cons, size_one, lowOf_zero, mul_one] at e1
      rw [aggLow_cons, e4, size_cons, size_one, lowOf_zero, mul_one] at e2
      rw [e1, ← e2]
      ring
    obtain ⟨y, hy⟩ : ∃ y, y = max (Φ {(M, 0)}) (Φ {(N, 0)}) := ⟨_, rfl⟩
    have y1 : Φ {(M, 0)} ≤ y := hy ▸ le_max_left _ _
    have y2 : Φ {(N, 0)} ≤ y := hy ▸ le_max_right _ _
    have k1 := key y y1 y2
    have h1 : 0 ≤ 1 / ξ := (one_div_pos.2 h.pos).le
    have k2 := key (y + 1 / ξ) (y1.trans (le_add_of_nonneg_right h1))
      (y2.trans (le_add_of_nonneg_right h1))
    have e5 : lowOf ξ (1 / ξ) = 1 / 2 := by
      rw [lowOf, mul_one_div_cancel h.pos.ne', Real.rpow_neg_one, one_div]
    rw [lowOf_add, e5] at k2
    have hv := lowOf_pos ξ y
    have hs1 := h.num_pos (1 + M) (by linarith)
    have e6 : u (1 + N) = u (1 + M) := by linarith
    rw [e6] at k1
    have e7 := mul_right_cancel₀ hs1.ne' k1
    exact mul_left_cancel₀ hv.ne' (by linarith)
  · intro hc q m m' hq hq' hm hm'
    have e : ∀ {n : Multiset (ℝ × ℝ)}, IsProfile n → Φ n = aggOf ξ n + 1 / ξ * Real.logb 2 (u 1) :=
      fun {n} hn => by
        rw [h.form n hn, dividedBy_eq ξ h.num_pos hn.ne_zero hn.allPos,
          hc _ 1 (size_pos' hn.ne_zero hn.allPos) one_pos]
    rw [e (isProfile_cons hq hq' hm), e (isProfile_cons hq hq' hm'), e hm, e hm',
      add_le_add_iff_right, add_le_add_iff_right]
    exact aggOf_separable h.pos.ne' q m m' hq hq' hm hm'

/-- **One human has its own power as the value**: the divisor of 1 is 1.

* `ξ`, `u`, `Φ`: the exponent, the divisor and the value of a group (implicit)
* `h`: `Φ` has the divisor `u`

The result is the equivalence. -/
theorem unit_iff (h : HasDivisor ξ u Φ) : AxiomUnit Φ ↔ u 1 = 1 := by
  have e : ∀ x : ℝ, 0 ≤ x → (Φ {(1, x)} = x ↔ u 1 = 1) := fun x hx => by
    rw [h.eq_iff (isProfile_one one_pos hx), aggLow_singleton, size_one, one_mul]
    have hv := lowOf_pos ξ x
    exact ⟨fun e => mul_left_cancel₀ hv.ne' (by rw [← e, mul_one]), fun e => by rw [e, mul_one]⟩
  exact ⟨fun hu => (e 0 le_rfl).1 (hu 0 le_rfl), fun hu x hx => (e x hx).2 hu⟩

end HasDivisor

/-- **Equals have their power as the value**, whatever their number: if all have the power `x`, the
value is `x`.

* `Φ`: the value of a group

The result is a proposition. -/
def AxiomEquals (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ N x : ℝ, 0 < N → 0 ≤ x → Φ {(N, x)} = x

/-- **Only the shares count**: if all numbers of humans are multiplied by the same `k > 0`, the
value stays the same.

* `Φ`: the value of a group

The result is a proposition. -/
def AxiomShares (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ (k : ℝ) (m : Multiset (ℝ × ℝ)), 0 < k → IsProfile m → Φ (scaled k m) = Φ m

/-- **Two equally good groups are as good together.**

* `Φ`: the value of a group

The result is a proposition. -/
def AxiomJoin (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ m m' : Multiset (ℝ × ℝ), IsProfile m → IsProfile m' → Φ m = Φ m' → Φ (m + m') = Φ m

/-- **People born with the present value as power change nothing.**

* `Φ`: the value of a group

The result is a proposition; it speaks of groups whose value is at least 0. -/
def AxiomPresent (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ (ω : ℝ) (m : Multiset (ℝ × ℝ)), 0 < ω → IsProfile m → 0 ≤ Φ m → Φ ((ω, Φ m) ::ₘ m) = Φ m

/-- **People born with at least the present value never lower it.**

* `Φ`: the value of a group

The result is a proposition. -/
def AxiomPresentUp (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ (ω x : ℝ) (m : Multiset (ℝ × ℝ)), 0 < ω → 0 ≤ x → IsProfile m → Φ m ≤ x →
    Φ m ≤ Φ ((ω, x) ::ₘ m)

/-- **People born with at most the present value never raise it.**

* `Φ`: the value of a group

The result is a proposition. -/
def AxiomPresentDown (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ (ω x : ℝ) (m : Multiset (ℝ × ℝ)), 0 < ω → 0 ≤ x → IsProfile m → x ≤ Φ m →
    Φ ((ω, x) ::ₘ m) ≤ Φ m

/-- **Of two groups of equals with the same power the larger is at least as good.**

* `Φ`: the value of a group

The result is a proposition. -/
def AxiomMoreEquals (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ M N x : ℝ, 0 < M → M ≤ N → 0 ≤ x → Φ {(M, x)} ≤ Φ {(N, x)}

/-- **A positive additive function of positive numbers is linear.** No continuity is assumed.

* `u`, `hu`: the function, positive for positive numbers
* `ha`: it is additive
* `N`, `hN`: a positive number

The result is `u N = u 1 * N`. -/
theorem linear_of_additive {u : ℝ → ℝ} (hu : ∀ N, 0 < N → 0 < u N)
    (ha : ∀ M N, 0 < M → 0 < N → u (M + N) = u M + u N) {N : ℝ} (hN : 0 < N) : u N = u 1 * N := by
  have hn : ∀ (n : ℕ) (x : ℝ), 0 < x → 1 ≤ n → u (n * x) = n * u x := fun n x hx hn => by
    induction n, hn using Nat.le_induction with
    | base => rw [Nat.cast_one, one_mul, one_mul]
    | succ n hn ih =>
      have h0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [Nat.cast_succ, add_mul, one_mul, ha _ _ (mul_pos h0 hx) hx, ih]
      ring
  have hm : ∀ x y, 0 < x → x < y → u x < u y := fun x y hx hxy => by
    have e := ha x (y - x) hx (sub_pos.2 hxy)
    rw [add_sub_cancel] at e
    linarith [hu (y - x) (sub_pos.2 hxy)]
  -- a rational number between two ratios would contradict the monotonicity
  have key : ∀ x y, 0 < x → 0 < y → u x * y ≤ u y * x := fun x y hx hy => by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : x / y < u x / u y := by
      rw [div_lt_div_iff₀ hy (hu y hy)]
      linarith
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn h1
    have hr0 : (0 : ℝ) < r := (div_pos hx hy).trans hr1
    have hr0' : 0 < r := by exact_mod_cast hr0
    have hd : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    have h4 : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg (Rat.num_pos.2 hr0').le
    have er : (r : ℝ) = (r.num.toNat : ℝ) / (r.den : ℝ) := by
      have h5 : ((r.num.toNat : ℕ) : ℝ) = ((r.num : ℤ) : ℝ) := by exact_mod_cast h4
      rw [h5]
      exact_mod_cast (Rat.num_div_den r).symm
    have hnum : 1 ≤ r.num.toNat := by
      have := Rat.num_pos.2 hr0'
      omega
    have hn0 : (0 : ℝ) < r.num.toNat := by exact_mod_cast hnum
    rw [er, div_lt_div_iff₀ hy hd] at hr1
    rw [er, div_lt_div_iff₀ hd (hu y hy)] at hr2
    have h6 := hm (r.den * x) (r.num.toNat * y) (mul_pos hd hx) (by linarith)
    rw [hn _ x hx r.den_pos, hn _ y hy hnum] at h6
    linarith
  have h1 := key N 1 hN one_pos
  have h2 := key 1 N one_pos hN
  linarith

namespace HasDivisor

variable {ξ : ℝ} {u : ℝ → ℝ} {Φ : Multiset (ℝ × ℝ) → ℝ}

/-- **Equals have their power as the value**: the divisor is the number of humans.

* `ξ`, `u`, `Φ`: the exponent, the divisor and the value of a group (implicit)
* `h`: `Φ` has the divisor `u`

The result is the equivalence. -/
theorem equals_iff (h : HasDivisor ξ u Φ) : AxiomEquals Φ ↔ ∀ N, 0 < N → u N = N := by
  have e : ∀ N x : ℝ, 0 < N → 0 ≤ x → (Φ {(N, x)} = x ↔ u N = N) := fun N x hN hx => by
    rw [h.eq_iff (isProfile_one hN hx), aggLow_singleton, size_one, mul_comm N]
    have hv := lowOf_pos ξ x
    exact ⟨fun e => (mul_left_cancel₀ hv.ne' e).symm, fun e => by rw [e]⟩
  exact ⟨fun hu N hN => (e N 0 hN le_rfl).1 (hu N 0 hN le_rfl),
    fun hu N x hN hx => (e N x hN hx).2 (hu N hN)⟩

/-- **Only the shares count**: the divisor is a constant times the number of humans.

* `ξ`, `u`, `Φ`: the exponent, the divisor and the value of a group (implicit)
* `h`: `Φ` has the divisor `u`

The result is the equivalence. -/
theorem shares_iff (h : HasDivisor ξ u Φ) : AxiomShares Φ ↔ ∀ N, 0 < N → u N = u 1 * N := by
  have ps : ∀ {k : ℝ} {m : Multiset (ℝ × ℝ)}, 0 < k → IsProfile m → IsProfile (scaled k m) :=
    fun {k m} hk hm => ⟨scaled_ne_zero k hm.ne_zero, allPos_scaled hk hm.allPos, fun q hq => by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
      exact hm.power_nonneg r hr⟩
  constructor
  · intro hs N hN
    have p1 := isProfile_one (N := 1) one_pos (x := 0) le_rfl
    have e := (h.eq_iff (ps hN p1)).1 (hs N _ hN p1)
    rw [aggLow_scaled, size_scaled, size_one, mul_one, ← h.low p1, size_one] at e
    have hv := lowOf_pos ξ (Φ {(1, 0)})
    exact (mul_left_cancel₀ hv.ne' (by rw [← e]; ring)).symm
  · intro hu k m hk hm
    have hN := size_pos' hm.ne_zero hm.allPos
    refine (h.eq_iff (ps hk hm)).2 ?_
    rw [aggLow_scaled, size_scaled, hu _ (mul_pos hk hN), ← h.low hm, hu _ hN]
    ring

/-- **Two equally good groups are as good together**: the divisor is a constant times the number of
humans.

* `ξ`, `u`, `Φ`: the exponent, the divisor and the value of a group (implicit)
* `h`: `Φ` has the divisor `u`

The result is the equivalence. -/
theorem join_iff (h : HasDivisor ξ u Φ) : AxiomJoin Φ ↔ ∀ N, 0 < N → u N = u 1 * N := by
  constructor
  · intro hj N hN
    refine linear_of_additive h.num_pos (fun M N hM hN => ?_) hN
    obtain ⟨y, hy⟩ : ∃ y, y = max (Φ {(M, 0)}) (Φ {(N, 0)}) := ⟨_, rfl⟩
    obtain ⟨x, hx, ex⟩ := h.exists_equals hM (hy ▸ le_max_left _ _ : Φ {(M, 0)} ≤ y)
    obtain ⟨x', hx', ex'⟩ := h.exists_equals hN (hy ▸ le_max_right _ _ : Φ {(N, 0)} ≤ y)
    have p1 := isProfile_one hM hx
    have p2 := isProfile_one hN hx'
    have e := (h.eq_iff (isProfile_add p1 p2)).1 (hj _ _ p1 p2 (ex.trans ex'.symm))
    rw [aggLow_together, ← h.low p1, ← h.low p2, ex, ex', size_add, size_one, size_one,
      ← mul_add] at e
    exact (mul_left_cancel₀ (lowOf_pos ξ y).ne' e).symm
  · intro hu m m' hm hm' e
    have hN := size_pos' hm.ne_zero hm.allPos
    have hN' := size_pos' hm'.ne_zero hm'.allPos
    refine (h.eq_iff (isProfile_add hm hm')).2 ?_
    rw [aggLow_together, ← h.low hm, ← h.low hm', ← e, size_add, hu _ (add_pos hN hN'), hu _ hN,
      hu _ hN']
    ring

/-- The sum over the humans when people are born with the present value.

* `ξ`, `u`, `Φ`: the exponent, the divisor and the value of a group (implicit)
* `h`: `Φ` has the divisor `u`
* `ω`: how many are born
* `m`, `hm`: the group

The result is an equation. -/
theorem low_present (h : HasDivisor ξ u Φ) (ω : ℝ) {m : Multiset (ℝ × ℝ)} (hm : IsProfile m) :
    aggLow ξ ((ω, Φ m) ::ₘ m) = lowOf ξ (Φ m) * (u (size m) + ω) := by
  rw [aggLow_cons, ← h.low hm]
  ring

/-- A group of `N` equals whose value is at least 0.

* `ξ`, `u`, `Φ`: the exponent, the divisor and the value of a group (implicit)
* `h`: `Φ` has the divisor `u`
* `N`, `hN`: the number of humans

The result is their power. -/
theorem exists_nonneg (h : HasDivisor ξ u Φ) {N : ℝ} (hN : 0 < N) :
    ∃ x, 0 ≤ x ∧ 0 ≤ Φ {(N, x)} := by
  obtain ⟨x, hx, e⟩ := h.exists_equals hN (le_max_left (Φ {(N, 0)}) 0)
  exact ⟨x, hx, e ▸ le_max_right _ _⟩

/-- **People born with at least the present value never lower it**: the divisor minus the number of
humans never falls.

* `ξ`, `u`, `Φ`: the exponent, the divisor and the value of a group (implicit)
* `h`: `Φ` has the divisor `u`

The result is the equivalence. -/
theorem presentUp_iff (h : HasDivisor ξ u Φ) :
    AxiomPresentUp Φ ↔ ∀ N ω, 0 < N → 0 < ω → u N + ω ≤ u (N + ω) := by
  constructor
  · intro hu N ω hN hω
    obtain ⟨x, hx, h0⟩ := h.exists_nonneg hN
    have p := isProfile_one hN hx
    have e := (h.ge_iff (isProfile_cons (q := (ω, Φ {(N, x)})) hω h0 p)).1
      (hu ω _ _ hω h0 p le_rfl)
    rw [h.low_present ω p, size_cons, size_one, add_comm ω N] at e
    exact (mul_le_mul_iff_right₀ (lowOf_pos ξ _)).1 e
  · intro hu ω x m hω hx hm hle
    have hN := size_pos' hm.ne_zero hm.allPos
    refine (h.ge_iff (isProfile_cons (q := (ω, x)) hω hx hm)).2 ?_
    have hv := lowOf_pos ξ (Φ m)
    rw [aggLow_cons, ← h.low hm, size_cons, add_comm ω]
    have h1 := mul_le_mul_of_nonneg_left ((lowOf_le_iff h.pos).2 hle) hω.le
    have h2 := mul_le_mul_of_nonneg_left (hu _ ω hN hω) hv.le
    simp only
    linarith

/-- **People born with at most the present value never raise it**: the divisor minus the number of
humans never rises.

* `ξ`, `u`, `Φ`: the exponent, the divisor and the value of a group (implicit)
* `h`: `Φ` has the divisor `u`

The result is the equivalence. -/
theorem presentDown_iff (h : HasDivisor ξ u Φ) :
    AxiomPresentDown Φ ↔ ∀ N ω, 0 < N → 0 < ω → u (N + ω) ≤ u N + ω := by
  constructor
  · intro hu N ω hN hω
    obtain ⟨x, hx, h0⟩ := h.exists_nonneg hN
    have p := isProfile_one hN hx
    have e := (h.le_iff (isProfile_cons (q := (ω, Φ {(N, x)})) hω h0 p)).1
      (hu ω _ _ hω h0 p le_rfl)
    rw [h.low_present ω p, size_cons, size_one, add_comm ω N] at e
    exact (mul_le_mul_iff_right₀ (lowOf_pos ξ _)).1 e
  · intro hu ω x m hω hx hm hle
    have hN := size_pos' hm.ne_zero hm.allPos
    refine (h.le_iff (isProfile_cons (q := (ω, x)) hω hx hm)).2 ?_
    have hv := lowOf_pos ξ (Φ m)
    rw [aggLow_cons, ← h.low hm, size_cons, add_comm ω]
    have h1 := mul_le_mul_of_nonneg_left ((lowOf_le_iff h.pos).2 hle) hω.le
    have h2 := mul_le_mul_of_nonneg_left (hu _ ω hN hω) hv.le
    simp only
    linarith

/-- **People born with the present value change nothing**: the divisor is the number of humans plus
a constant, as if `c` more humans without any lack of power were counted.

* `ξ`, `u`, `Φ`: the exponent, the divisor and the value of a group (implicit)
* `h`: `Φ` has the divisor `u`

The result is the equivalence. -/
theorem present_iff (h : HasDivisor ξ u Φ) :
    AxiomPresent Φ ↔ ∃ c, 0 ≤ c ∧ ∀ N, 0 < N → u N = N + c := by
  constructor
  · intro hp
    have key : ∀ N ω, 0 < N → 0 < ω → u (N + ω) = u N + ω := fun N ω hN hω => by
      obtain ⟨x, hx, h0⟩ := h.exists_nonneg hN
      have p := isProfile_one hN hx
      have e := (h.eq_iff (isProfile_cons (q := (ω, Φ {(N, x)})) hω h0 p)).1 (hp ω _ hω p h0)
      rw [h.low_present ω p, size_cons, size_one, add_comm ω N] at e
      exact (mul_left_cancel₀ (lowOf_pos ξ _).ne' e).symm
    have e : ∀ N, 0 < N → u N = N + (u 1 - 1) := fun N hN => by
      rcases lt_trichotomy N 1 with h1 | rfl | h1
      · have := key N (1 - N) hN (by linarith)
        rw [add_sub_cancel] at this
        linarith
      · ring
      · have := key 1 (N - 1) one_pos (by linarith)
        rw [add_sub_cancel] at this
        linarith
    refine ⟨u 1 - 1, ?_, e⟩
    by_contra hlt
    rw [not_le] at hlt
    have h1 := h.num_pos (-(u 1 - 1) / 2) (by linarith)
    rw [e _ (by linarith)] at h1
    linarith
  · rintro ⟨c, -, hu⟩ ω m hω hm h0
    have hN := size_pos' hm.ne_zero hm.allPos
    refine (h.eq_iff (isProfile_cons (q := (ω, Φ m)) hω h0 hm)).2 ?_
    rw [h.low_present ω hm, size_cons, hu _ hN, hu _ (add_pos hω hN)]
    ring

/-- **Of two groups of equals the larger is at least as good**: the divisor per human never falls.

* `ξ`, `u`, `Φ`: the exponent, the divisor and the value of a group (implicit)
* `h`: `Φ` has the divisor `u`

The result is the equivalence. -/
theorem moreEquals_iff (h : HasDivisor ξ u Φ) :
    AxiomMoreEquals Φ ↔ ∀ M N, 0 < M → M ≤ N → u M / M ≤ u N / N := by
  have e : ∀ M N x : ℝ, 0 < M → M ≤ N → 0 ≤ x →
      (Φ {(M, x)} ≤ Φ {(N, x)} ↔ u M / M ≤ u N / N) := fun M N x hM hMN hx => by
    have hN := hM.trans_le hMN
    have p1 := isProfile_one hM hx
    have p2 := isProfile_one hN hx
    have e1 := h.low p1
    rw [aggLow_singleton, size_one] at e1
    have uM := h.num_pos M hM
    have e2 : lowOf ξ (Φ {(M, x)}) = M * lowOf ξ x / u M := (eq_div_iff uM.ne').2 e1
    rw [h.ge_iff p2, aggLow_singleton, size_one, e2, div_le_div_iff₀ hM hN, div_mul_eq_mul_div,
      le_div_iff₀ uM]
    have hv := lowOf_pos ξ x
    constructor
    · intro h1
      exact (mul_le_mul_iff_right₀ hv).1 (by linarith)
    · intro h1
      have := mul_le_mul_of_nonneg_left h1 hv.le
      linarith
  exact ⟨fun hu M N hM hMN => (e M N 0 hM hMN le_rfl).1 (hu M N 0 hM hMN le_rfl),
    fun hu M N x hM hMN hx => (e M N x hM hMN hx).2 (hu M N hM hMN)⟩

end HasDivisor

end Births

end SafeAgents
