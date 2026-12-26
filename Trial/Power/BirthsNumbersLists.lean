import Trial.Power.BirthsNumbersTable

/-!
# The lists for the total and for the mean, and what no divisor can do

The last rows of the table in `Trial/Power/BirthsNumbersTable.lean`, and what follows from it:

* `HasDivisor.birthsNoGain_iff`: no birth raises the value exactly if the divisor never rises;
* `HasDivisor.noRepugnant_iff`: there is no repugnant conclusion exactly if the divisor per human
  stays bounded from some number of humans on;
* `HasDivisor.not_addition`: no divisor meets "from some power on, a birth never lowers the value".
  So a version with this property breaks one of (P1), (P3), (P4) and (P2) for equal numbers; the
  versions with a critical level break (P3);
* `total_iff`, `mean_iff`: (P1), (P3), (P4) and (P2) for equal numbers are common to the total and
  to the mean. The total is singled out by (P2) for all sizes and the unit (P5), the mean by "equals
  have their power as the value", or by "two equally good groups are as good together" and (P5);
* `HasDivisor.unique`: the exponent and the divisor are determined by the value.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives

namespace Births

/-- **No birth raises the value**, however much power the newborn have.

* `Φ`: the value of a group

The result is a proposition. -/
def AxiomBirthsNoGain (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ (ω x : ℝ) (m : Multiset (ℝ × ℝ)), 0 < ω → 0 ≤ x → IsProfile m → Φ ((ω, x) ::ₘ m) ≤ Φ m

/-- Some power leaves less powerlessness than any given amount.

* `ξ`, `hξ`: the exponent, positive
* `v`, `hv`: the amount
* `y`: a power that must be exceeded

The result is such a power `x ≥ y`. -/
theorem exists_lowOf_less {ξ : ℝ} (hξ : 0 < ξ) {v : ℝ} (hv : 0 < v) (y : ℝ) :
    ∃ x, y ≤ x ∧ lowOf ξ x < v := by
  refine ⟨max y (levelL ξ v + 1), le_max_left _ _, ?_⟩
  have h1 : lowOf ξ (levelL ξ v + 1) < v := by
    conv_rhs => rw [← lowOf_levelL hξ.ne' hv]
    exact (lowOf_lt_iff hξ).2 (lt_add_one _)
  exact ((lowOf_le_iff hξ).2 (le_max_right _ _)).trans_lt h1

namespace HasDivisor

variable {ξ : ℝ} {u : ℝ → ℝ} {Φ : Multiset (ℝ × ℝ) → ℝ}

/-- **No birth raises the value**: the divisor never rises.

* `ξ`, `u`, `Φ`: the exponent, the divisor and the value of a group (implicit)
* `h`: `Φ` has the divisor `u`

The result is the equivalence. -/
theorem birthsNoGain_iff (h : HasDivisor ξ u Φ) :
    AxiomBirthsNoGain Φ ↔ ∀ N ω, 0 < N → 0 < ω → u (N + ω) ≤ u N := by
  constructor
  · intro hb N ω hN hω
    by_contra hlt
    rw [not_le] at hlt
    have uN := h.num_pos N hN
    have p := isProfile_one hN le_rfl
    -- newborn with so much power that they do not count
    have hv : 0 < N * (u (N + ω) - u N) / (u N * ω) :=
      div_pos (mul_pos hN (sub_pos.2 hlt)) (mul_pos uN hω)
    obtain ⟨x, hx, hl⟩ := exists_lowOf_less h.pos hv 0
    rw [lt_div_iff₀ (mul_pos uN hω)] at hl
    have e := (h.le_iff (isProfile_cons (q := (ω, x)) hω hx p)).1 (hb ω x _ hω hx p)
    rw [aggLow_cons, aggLow_singleton, lowOf_zero, size_cons, size_one, add_comm ω N] at e
    have e1 := h.low p
    rw [aggLow_singleton, lowOf_zero, mul_one, size_one] at e1
    have e2 := mul_le_mul_of_nonneg_right e uN.le
    have e3 : lowOf ξ (Φ {(N, 0)}) * u (N + ω) * u N = N * u (N + ω) := by
      rw [mul_right_comm, e1]
    rw [e3] at e2
    simp only at e2
    nlinarith
  · intro hu ω x m hω hx hm
    have hN := size_pos' hm.ne_zero hm.allPos
    refine (h.le_iff (isProfile_cons (q := (ω, x)) hω hx hm)).2 ?_
    rw [aggLow_cons, ← h.low hm, size_cons, add_comm ω]
    have h1 := mul_le_mul_of_nonneg_left (hu _ ω hN hω) (lowOf_pos ξ (Φ m)).le
    have h2 := mul_pos hω (lowOf_pos ξ x)
    simp only
    linarith

/-- **No repugnant conclusion**: the divisor per human stays bounded from some number of humans on.

* `ξ`, `u`, `Φ`: the exponent, the divisor and the value of a group (implicit)
* `h`: `Φ` has the divisor `u`
* `b`, `hb`: the level above which a power is called small, at least 0

The result is the equivalence. -/
theorem noRepugnant_iff (h : HasDivisor ξ u Φ) {b : ℝ} (hb : 0 ≤ b) :
    AxiomNoRepugnant b (fun _ => Φ) ↔ ∃ n K, 0 < n ∧ ∀ k, n ≤ k → u k ≤ K * k := by
  -- the comparison of two groups of equals
  have key : ∀ {n x k x' : ℝ}, 0 < n → 0 ≤ x → 0 < k → 0 ≤ x' →
      (Φ {(n, x)} < Φ {(k, x')} ↔ k * lowOf ξ x' * u n < n * lowOf ξ x * u k) :=
    fun {n x k x'} hn hx hk hx' => by
      have p1 := isProfile_one hn hx
      have p2 := isProfile_one hk hx'
      have e1 := h.low p1
      have un := h.num_pos n hn
      rw [aggLow_singleton, size_one] at e1
      have e2 : lowOf ξ (Φ {(n, x)}) = n * lowOf ξ x / u n := (eq_div_iff un.ne').2 e1
      rw [← not_le, h.le_iff p2, aggLow_singleton, size_one, e2, not_le, div_mul_eq_mul_div,
        lt_div_iff₀ un]
  constructor
  · intro hr
    by_contra hall
    push Not at hall
    refine hr fun n x x' hn hx hx' => ?_
    have h0 : 0 ≤ x' := hb.trans hx'.le
    have hl := lowOf_pos ξ x
    obtain ⟨k, hk, hK⟩ := hall n (lowOf ξ x' * u n / (n * lowOf ξ x)) hn
    have hk0 := hn.trans_le hk
    refine ⟨k, k, hk, le_rfl, (key hn hx hk0 h0).2 ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (mul_pos hn hl)] at hK
    linarith
  · rintro ⟨n, K, hn, hu⟩ hr
    have un := h.num_pos n hn
    have hK : 0 < K := pos_of_mul_pos_left (un.trans_le (hu n le_rfl)) hn.le
    have h0 : 0 ≤ b + 1 := by linarith
    have hl := lowOf_pos ξ (b + 1)
    obtain ⟨x, hx, hlt⟩ := exists_lowOf_less h.pos
      (div_pos (mul_pos hl un) (mul_pos hn hK)) 0
    rw [lt_div_iff₀ (mul_pos hn hK)] at hlt
    obtain ⟨k, N, hk, -, hc⟩ := hr n x (b + 1) hn hx (lt_add_one b)
    have hk0 := hn.trans_le hk
    have h1 := (key hn hx hk0 h0).1 hc
    have h2 := mul_le_mul_of_nonneg_left (hu k hk) (mul_pos hn (lowOf_pos ξ x)).le
    have h3 := mul_lt_mul_of_pos_right hlt hk0
    linarith

/-- **From some power on, a birth never lowers the value: impossible** for a value with a divisor.

* `ξ`, `u`, `Φ`: the exponent, the divisor and the value of a group (implicit)
* `h`: `Φ` has the divisor `u`

The result is that there is no such power `c`; for every `c` some group is better off, by the
value, without one more human with the power `c`. -/
theorem not_addition (h : HasDivisor ξ u Φ) :
    ¬ ∃ c, ∀ (ω x : ℝ) (m : Multiset (ℝ × ℝ)), 0 < ω → 0 ≤ x → c ≤ x → IsProfile m →
      Φ m ≤ Φ ((ω, x) ::ₘ m) := by
  rintro ⟨c, hc⟩
  obtain ⟨x, hx⟩ : ∃ x, x = max c 0 := ⟨_, rfl⟩
  have h0 : 0 ≤ x := hx ▸ le_max_right _ _
  have h1 : c ≤ x := hx ▸ le_max_left _ _
  have u1 := h.num_pos 1 one_pos
  have u2 := h.num_pos (1 + 1) (by norm_num)
  obtain ⟨y, hy, hl⟩ := exists_lowOf_less h.pos
    (div_pos (mul_pos (lowOf_pos ξ x) u1) u2) 0
  rw [lt_div_iff₀ u2] at hl
  have p := isProfile_one (N := 1) one_pos hy
  have p2 := isProfile_cons (q := (1, x)) one_pos h0 p
  have e := (h.ge_iff p2).1 (hc 1 x _ one_pos h0 h1 p)
  have e1 := h.low p
  rw [aggLow_singleton, size_one, one_mul] at e1
  rw [aggLow_cons, aggLow_singleton, size_cons, size_one, one_mul, one_mul] at e
  have e2 := mul_le_mul_of_nonneg_right e u1.le
  have e3 : lowOf ξ (Φ {(1, y)}) * u (1 + 1) * u 1 = lowOf ξ y * u (1 + 1) := by
    rw [mul_right_comm, e1]
  rw [e3] at e2
  have h3 := mul_pos (lowOf_pos ξ y) u1
  simp only at e2
  linarith

end HasDivisor

/-! ### The exponent and the divisor are determined -/

/-- The parameter of a mean is determined by its values on profiles.

* `lam`, `lam'`: two parameters
* `h`: the means agree on all profiles

The result is `lam = lam'`. -/
theorem meanOf_unique {lam lam' : ℝ}
    (h : ∀ m : Multiset (ℝ × ℝ), IsProfile m → meanOf lam m = meanOf lam' m) : lam = lam' := by
  refine certEquiv_unique fun ℓ hℓ => ?_
  have p := allPos_canon hℓ.1
  have hs : size (canon ℓ) = 1 := by rw [← mass_countOf, countOf_canon, hℓ.2]
  have hne : canon ℓ ≠ 0 := fun h0 => by
    rw [h0] at hs
    simp [size] at hs
  have e : ∀ l, certEquiv l ℓ = meanOf l (canon ℓ) := fun l => by
    rw [meanOf_eq l hne p, hs, div_one, scaled_one, countOf_canon]
  have hp := isProfile_raise hne p (t := lift (canon ℓ)) fun q hq => lift_spec hq
  have e1 := h _ hp
  rw [(isMean_meanOf lam).raise _ _ hne p, (isMean_meanOf lam').raise _ _ hne p] at e1
  rw [e, e]
  linarith

/-- **The exponent and the divisor are determined by the value.**

* `Φ`: the value of a group (implicit)
* `ξ`, `u`, `h`: one exponent and one divisor of `Φ`
* `ξ'`, `u'`, `h'`: another exponent and another divisor of `Φ`

The result is that they agree, the divisors at all positive numbers. -/
theorem HasDivisor.unique {ξ ξ' : ℝ} {u u' : ℝ → ℝ} {Φ : Multiset (ℝ × ℝ) → ℝ}
    (h : HasDivisor ξ u Φ) (h' : HasDivisor ξ' u' Φ) : ξ = ξ' ∧ ∀ N, 0 < N → u N = u' N := by
  -- the value above that of equally many humans without power is the mean
  have key : ∀ {ξ : ℝ} {u : ℝ → ℝ}, HasDivisor ξ u Φ → ∀ m, IsProfile m →
      meanOf ξ m = Φ m - Φ {(size m, 0)} := fun {ξ u} h m hm => by
    have hN := size_pos' hm.ne_zero hm.allPos
    have p0 := isProfile_one hN le_rfl
    rw [h.form m hm, h.form _ p0, dividedBy_eq ξ h.num_pos hm.ne_zero hm.allPos,
      dividedBy_eq ξ h.num_pos p0.ne_zero p0.allPos, size_one, meanOf, ite_eq_right h.pos.ne',
      aggOf, aggOf, aggLow_singleton, lowOf_zero, mul_one, levelL, levelL]
    ring
  have hξ : ξ = ξ' := meanOf_unique fun m hm => by rw [key h m hm, key h' m hm]
  subst hξ
  refine ⟨rfl, fun N hN => ?_⟩
  have p0 := isProfile_one hN le_rfl
  have e1 := h.low p0
  have e2 := h'.low p0
  rw [size_one] at e1 e2
  exact mul_left_cancel₀ (lowOf_pos ξ _).ne' (e1.trans e2.symm)

/-! ### The two lists -/

/-- **The list for the total**: the common axioms (P1), (P3), (P4), (P2) for equal numbers; and, on
groups of different sizes, (P2) for all sizes and the unit (P5).

* `Φ`: a value of groups

The result is the equivalence with `−(1/ξ) log₂ ∑ ω 2^(−ξ x)` for some `ξ > 0`. -/
theorem total_iff (Φ : Multiset (ℝ × ℝ) → ℝ) :
    ((EqualNumbers Φ ∧ AxiomNoComp Φ) ∧ AxiomSeparable Φ ∧ AxiomUnit Φ) ↔
      ∃ ξ, 0 < ξ ∧ ∀ m, IsProfile m → Φ m = aggOf ξ m := by
  constructor
  · rintro ⟨h, h2, h5⟩
    obtain ⟨ξ, u, hξ, hu, hf⟩ := (numbers_iff Φ).1 h
    have hd : HasDivisor ξ u Φ := ⟨hξ, hu, hf⟩
    have e : ∀ N, 0 < N → u N = 1 := fun N hN =>
      (hd.separable_iff.1 h2 N 1 hN one_pos).trans (hd.unit_iff.1 h5)
    refine ⟨ξ, hξ, fun m hm => ?_⟩
    rw [hf m hm, dividedBy, e _ (size_pos' hm.ne_zero hm.allPos), div_one, aggOf]
  · rintro ⟨ξ, hξ, hf⟩
    have hd : HasDivisor ξ (fun _ => 1) Φ :=
      ⟨hξ, fun _ _ => one_pos, fun m hm => by rw [hf m hm, dividedBy_one]⟩
    exact ⟨(numbers_iff Φ).2 ⟨ξ, _, hξ, hd.num_pos, hd.form⟩,
      hd.separable_iff.2 fun _ _ _ _ => rfl, hd.unit_iff.2 rfl⟩

/-- **The list for the mean**: the common axioms (P1), (P3), (P4), (P2) for equal numbers; and, on
groups of different sizes, that equals have their power as the value.

* `Φ`: a value of groups

The result is the equivalence with `−(1/ξ) log₂ (∑ ω 2^(−ξ x) / ∑ ω)` for some `ξ > 0`. -/
theorem mean_iff (Φ : Multiset (ℝ × ℝ) → ℝ) :
    ((EqualNumbers Φ ∧ AxiomNoComp Φ) ∧ AxiomEquals Φ) ↔
      ∃ ξ, 0 < ξ ∧ ∀ m, IsProfile m → Φ m = meanOf ξ m := by
  constructor
  · rintro ⟨h, h2⟩
    obtain ⟨ξ, u, hξ, hu, hf⟩ := (numbers_iff Φ).1 h
    have hd : HasDivisor ξ u Φ := ⟨hξ, hu, hf⟩
    refine ⟨ξ, hξ, fun m hm => ?_⟩
    rw [hf m hm, ← dividedBy_size hξ.ne' hm.ne_zero hm.allPos, dividedBy, dividedBy,
      hd.equals_iff.1 h2 _ (size_pos' hm.ne_zero hm.allPos)]
  · rintro ⟨ξ, hξ, hf⟩
    have hd : HasDivisor ξ (fun N => N) Φ := ⟨hξ, fun _ hN => hN, fun m hm => by
      rw [hf m hm, dividedBy_size hξ.ne' hm.ne_zero hm.allPos]⟩
    exact ⟨(numbers_iff Φ).2 ⟨ξ, _, hξ, hd.num_pos, hd.form⟩, hd.equals_iff.2 fun _ _ => rfl⟩

/-- **A second list for the mean**: the common axioms; two equally good groups are as good together;
and one human has its own power as the value.

* `Φ`: a value of groups

The result is the equivalence with `−(1/ξ) log₂ (∑ ω 2^(−ξ x) / ∑ ω)` for some `ξ > 0`. -/
theorem mean_iff_join (Φ : Multiset (ℝ × ℝ) → ℝ) :
    ((EqualNumbers Φ ∧ AxiomNoComp Φ) ∧ AxiomJoin Φ ∧ AxiomUnit Φ) ↔
      ∃ ξ, 0 < ξ ∧ ∀ m, IsProfile m → Φ m = meanOf ξ m := by
  rw [← mean_iff]
  refine and_congr_right fun h => ?_
  obtain ⟨ξ, u, hξ, hu, hf⟩ := (numbers_iff Φ).1 h
  have hd : HasDivisor ξ u Φ := ⟨hξ, hu, hf⟩
  rw [hd.join_iff, hd.unit_iff, hd.equals_iff]
  refine ⟨fun ⟨h1, h2⟩ N hN => by rw [h1 N hN, h2, one_mul],
    fun h1 => ⟨fun N hN => ?_, h1 1 one_pos⟩⟩
  rw [h1 N hN, h1 1 one_pos, one_mul]

end Births

end SafeAgents
