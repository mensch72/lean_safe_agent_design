import SafeAgents.Power.Axioms.FirstT
import SafeAgents.Axiomatics.Translation
import SafeAgents.Axiomatics.Classical

/-!
# The repaired first theorem of the level T: the analytic core of X8

Step X8 of `notes/phase-a-ptl-findings.md`, Section 7 (the note's Section 6.3, steps (1) to
(7)): the analytic part of the proof of `FirstTheoremTRoundSC`
(`SafeAgents/Power/Axioms/FirstTSC.lean`), on a function `Φ` of the finite sequences of reals and
a set `Rl` of realised sequences with the properties of `FirstTSCHyp`. In the application `Φ` is
the trajectory-specific power of a realised sequence, `κ` the coefficient of the log-sum
aggregate and `c = κ ξ λ`; the realised values with one entry include `e(N, k) = −κ ld N + c ld k`
(`firstTSCe`), the present aggregate power of `N` counted humans with `k` goals each.

* **Helpers on `ld`**: `firstTSC_window`, `firstTSC_additive_log`, `firstTSC_lowN`,
  `firstTSC_dense`, `firstTSC_lift`, `firstTSC_ld_nonneg`, `firstTSC_one_le_mul`, and on real
  functions `firstTSC_strictMono_of_dense`, `firstTSC_squeeze`, `firstTSC_open_lt`,
  `firstTSC_rexp_lt`, `firstTSC_exp_log`, `firstTSC_exp_ne_one`.
* **The singletons** (step (1)): `Φ [e(N, k)] = s e(N, k)` with the scale `s = firstTSCs Φ κ c`
  (`firstTSC_single`, from (T8-SC) through the field `shift`, and (T8-S) through `zero`), and
  `Φ [d] = s d` on every realised singleton (`firstTSC_single_real`).
* **The aggregator** `Θ z v = v + ω (z − v)` (`firstTSCΘ`, `firstTSCω`, `firstTSCk`): continuous,
  strictly increasing in each argument and translation-equivariant; the pair law
  `Φ [z, e(N, k)] = s Θ z (e(N, k))` (`firstTSC_pair`, step (2), the discrete last entry handled
  by the shift and density) and the cons law `Φ (z :: xs) = s Θ z (Φ xs / s)` (`firstTSC_cons`).
* **Transfer** of (T3a) from the realised arguments to all reals:
  `firstTSC_transfer_last`, `firstTSC_transfer_mid`, `firstTSC_transfer_cross`.
* **The form** (steps (3) to (7)): Q1 gives an additive representation (`firstTSC_additive`),
  its uniqueness (`firstTSC_unique`, from U4) and the translation step X2 give
  `e^(r Θ z v) = p e^(r z) + q e^(r v)` or an affine `Θ` (`firstTSC_shape`); the affine shape
  fails, `p = 1`, `q < 1` by (T6), and `Φ = s · firstTCE γ η` on `Rl` (`firstTSC_core`).

**Status**: every result is proved in Lean, with the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`), under the named hypothesis Q1, taken as an argument.

**Departures from the note's proof** (Section 6.3). The scale at every number `N` of counted
humans, which (T8-S) does not fix, comes from (T8-SC) with the static components
`staticModel ℝ N j`: a shift by `c ld j` changes `Φ` by an amount that does not depend on the
sequence (the field `shift`). Step (2) is not read off a formula for `T` with a continuous last
entry: the pair law holds at the realised values `e(N, k)`, and `Θ` is defined by the pairs with
one counted human and extended by continuity; the values `e(N, k)` are dense. Q1 is applied to
the triples `Θ x₀ (Θ x₁ x₂)` with all entries free, after the transfer lemmas; `p = 1` (the
weight of the first entry, step (6)) comes from a comparison of a pair with a triple (T3a across
lengths), `q = γ < 1` from (T6).
-/

namespace SafeAgents
open Set

/-- **A window of the values `c ld k`**: the gaps `c (ld (k + 1) − ld k)` tend to `0`, so from
some point on every interval of length `ε` contains a value `c ld k`.

* `c`: the coefficient (implicit)
* `ε`: the length of the interval (implicit)
* `hc`: `0 < c`
* `hε`: `0 < ε`

The result is the existence of `V₀` such that for every `V ≥ V₀` some `k ≥ 1` has
`V < c ld k < V + ε`. -/
theorem firstTSC_window {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ V₀ : ℝ, ∀ V, V₀ ≤ V → ∃ k : ℕ, 1 ≤ k ∧ V < c * Real.logb 2 k ∧
      c * Real.logb 2 k < V + ε := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (c / (ε * Real.log 2))
  have hK₀1 : (1 : ℝ) ≤ K₀ + 1 := by have := Nat.cast_nonneg (α := ℝ) K₀; linarith
  refine ⟨c * Real.logb 2 (K₀ + 1), fun V hV => ?_⟩
  set m : ℕ := ⌊(2 : ℝ) ^ (V / c)⌋₊ with hm
  have hpos : 0 < (2 : ℝ) ^ (V / c) := Real.rpow_pos_of_pos two_pos _
  have hK : (K₀ + 1 : ℝ) ≤ (2 : ℝ) ^ (V / c) := by
    rw [← Real.rpow_logb two_pos (by norm_num) (by linarith : (0 : ℝ) < K₀ + 1)]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    rw [le_div_iff₀ hc]; linarith
  have hmK : (K₀ : ℝ) + 1 ≤ m := by
    have := Nat.floor_le_floor (R := ℝ) hK
    have h' : ⌊((K₀ : ℝ) + 1)⌋₊ = K₀ + 1 := by exact_mod_cast Nat.floor_natCast (K₀ + 1)
    rw [h'] at this
    exact_mod_cast this
  have hm1 : (1 : ℝ) ≤ m := by linarith [show (0 : ℝ) ≤ K₀ from Nat.cast_nonneg K₀]
  have hmle : (m : ℝ) ≤ (2 : ℝ) ^ (V / c) := Nat.floor_le hpos.le
  have hmlt : (2 : ℝ) ^ (V / c) < m + 1 := Nat.lt_floor_add_one _
  refine ⟨m + 1, by omega, ?_, ?_⟩
  · have : V / c < Real.logb 2 ((m + 1 : ℕ) : ℝ) := by
      rw [← Real.logb_rpow (b := 2) (x := V / c) two_pos (by norm_num)]
      exact Real.logb_lt_logb one_lt_two hpos (by push_cast; exact hmlt)
    rwa [div_lt_iff₀ hc, mul_comm] at this
  · have hlogm : c * Real.logb 2 m ≤ V := by
      have : Real.logb 2 m ≤ V / c := by
        rw [← Real.logb_rpow (b := 2) (x := V / c) two_pos (by norm_num)]
        exact Real.logb_le_logb_of_le one_lt_two (by linarith) hmle
      rwa [le_div_iff₀ hc, mul_comm] at this
    have hstep : Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log m + 1 / m := by
      have h1 : Real.log (((m : ℝ) + 1) / m) ≤ ((m : ℝ) + 1) / m - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at h1
      push_cast
      have : ((m : ℝ) + 1) / m - 1 = 1 / m := by field_simp; ring
      linarith
    have hfrac : c * (1 / m) / Real.log 2 < ε := by
      rw [div_lt_iff₀ hl2]
      have hmK' : c / (ε * Real.log 2) < m := by linarith
      rw [div_lt_iff₀ (by positivity)] at hmK'
      have : c * (1 / m) = c / m := by ring
      rw [this, div_lt_iff₀ (by positivity)]
      linarith
    have : c * Real.logb 2 ((m + 1 : ℕ) : ℝ) ≤ c * Real.logb 2 m + c * (1 / m) / Real.log 2 := by
      have e : c * Real.logb 2 m + c * (1 / m) / Real.log 2 =
          c * (Real.log m + 1 / m) / Real.log 2 := by simp only [Real.logb]; ring
      rw [e]
      simp only [Real.logb]
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hl2]
      exact mul_le_mul_of_nonneg_left hstep hc.le
    linarith


/-- **An additive increasing function of the positive integers is a multiple of `ld`**: from
`τ (k j) = τ k + τ j` and monotonicity, `τ k = τ 2 · ld k`.

* `τ`: the function on the natural numbers (implicit)
* `hmul`: `τ (k j) = τ k + τ j` for `k, j ≥ 1`
* `hmono`: `τ k ≤ τ j` for `1 ≤ k ≤ j`
* `k`: the argument
* `hk`: `1 ≤ k`

The result is `τ k = τ 2 · ld k`. -/
theorem firstTSC_additive_log {τ : ℕ → ℝ}
    (hmul : ∀ k j : ℕ, 1 ≤ k → 1 ≤ j → τ (k * j) = τ k + τ j)
    (hmono : ∀ k j : ℕ, 1 ≤ k → k ≤ j → τ k ≤ τ j) (k : ℕ) (hk : 1 ≤ k) :
    τ k = τ 2 * Real.logb 2 k := by
  have h1 : τ 1 = 0 := by have := hmul 1 1 le_rfl le_rfl; simp at this; linarith
  have hpow : ∀ (j : ℕ), 1 ≤ j → ∀ n : ℕ, τ (j ^ n) = n * τ j := by
    intro j hj n
    induction n with
    | zero => simp [h1]
    | succ n ih =>
      rw [pow_succ, hmul _ _ (Nat.one_le_pow _ _ hj) hj, ih]
      push_cast; ring
  have h2 : 0 ≤ τ 2 := by rw [← h1]; exact hmono 1 2 le_rfl (by norm_num)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hbound : ∀ n : ℕ, 1 ≤ n → |τ k - τ 2 * Real.logb 2 k| ≤ τ 2 / n := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    set m : ℕ := ⌊n * Real.logb 2 k⌋₊ with hm
    have hl0 : 0 ≤ n * Real.logb 2 k :=
      mul_nonneg hn0.le (Real.logb_nonneg one_lt_two (by exact_mod_cast hk))
    have hmle : (m : ℝ) ≤ n * Real.logb 2 k := Nat.floor_le hl0
    have hmlt : n * Real.logb 2 k < m + 1 := Nat.lt_floor_add_one _
    have hkn : ((k ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n * Real.logb 2 k) := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb two_pos (by norm_num) hk0,
        Real.rpow_natCast]
      push_cast; ring
    have hlo : 2 ^ m ≤ k ^ n := by
      have : ((2 ^ m : ℕ) : ℝ) ≤ ((k ^ n : ℕ) : ℝ) := by
        rw [hkn]; push_cast
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two hmle
      exact_mod_cast this
    have hhi : k ^ n ≤ 2 ^ (m + 1) := by
      have : ((k ^ n : ℕ) : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
        rw [hkn]; push_cast
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; exact hmlt.le)
      exact_mod_cast this
    have e1 := hmono _ _ (Nat.one_le_pow _ _ (by norm_num)) hlo
    have e2 := hmono _ _ (Nat.one_le_pow _ _ hk) hhi
    rw [hpow 2 (by norm_num), hpow k hk] at e1 e2
    push_cast at e1 e2
    rw [abs_le, le_div_iff₀ hn0, neg_le, le_div_iff₀ hn0]
    constructor <;> nlinarith
  by_contra hne
  have hd : 0 < |τ k - τ 2 * Real.logb 2 k| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (τ 2 / |τ k - τ 2 * Real.logb 2 k|)
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hn; exact absurd hn (not_lt.2 (div_nonneg h2 hd.le))
    · exact h
  have := hbound n hn1
  rw [div_lt_iff₀ hd] at hn
  rw [le_div_iff₀ (by exact_mod_cast hn1 : (0 : ℝ) < n)] at this
  linarith

/-- **Strict monotonicity from a dense set**: a continuous function that is strictly increasing
on a set meeting every open interval is strictly increasing.

* `f`: the function (implicit)
* `D`: the set (implicit)
* `hf`: `f` is continuous
* `hD`: `D` meets every interval `(a, b)` with `a < b`
* `hmono`: `f` is strictly increasing on `D`

The result is `StrictMono f`. -/
theorem firstTSC_strictMono_of_dense {f : ℝ → ℝ} {D : Set ℝ} (hf : Continuous f)
    (hD : ∀ a b : ℝ, a < b → ∃ d ∈ D, a < d ∧ d < b)
    (hmono : ∀ d ∈ D, ∀ d' ∈ D, d < d' → f d < f d') : StrictMono f := by
  -- `f x ≤ f d` for `x < d ∈ D`, and `f d ≤ f y` for `D ∋ d < y`
  have hle : ∀ x, ∀ d ∈ D, x < d → f x ≤ f d := by
    intro x d hd hxd
    by_contra h
    push Not at h
    obtain ⟨δ, hδ, H⟩ := Metric.continuous_iff.1 hf x (f x - f d) (by linarith)
    obtain ⟨e, he, hxe, hed⟩ := hD x (min d (x + δ)) (lt_min hxd (by linarith))
    have h1 := H e (by rw [Real.dist_eq, abs_lt]; constructor <;>
      linarith [min_le_right d (x + δ)])
    rw [Real.dist_eq, abs_lt] at h1
    have h2 := hmono e he d hd (lt_of_lt_of_le hed (min_le_left _ _))
    linarith [h1.1]
  have hge : ∀ y, ∀ d ∈ D, d < y → f d ≤ f y := by
    intro y d hd hdy
    by_contra h
    push Not at h
    obtain ⟨δ, hδ, H⟩ := Metric.continuous_iff.1 hf y (f d - f y) (by linarith)
    obtain ⟨e, he, hde, hey⟩ := hD (max d (y - δ)) y (max_lt hdy (by linarith))
    have h1 := H e (by rw [Real.dist_eq, abs_lt]; constructor <;>
      linarith [le_max_right d (y - δ)])
    rw [Real.dist_eq, abs_lt] at h1
    have h2 := hmono d hd e he (lt_of_le_of_lt (le_max_left _ _) hde)
    linarith [h1.2]
  intro x y hxy
  obtain ⟨d, hd, hxd, hdy⟩ := hD x y hxy
  obtain ⟨d', hd', hdd', hd'y⟩ := hD d y hdy
  exact (hle x d hd hxd).trans_lt ((hmono d hd d' hd' hdd').trans_le (hge y d' hd' hd'y))

/-- **A value fixed by a dense set**: if `f` is continuous at `v`, below `w` at the points of `D`
below `v` and above `w` at the points of `D` above `v`, then `f v = w`.

* `f`: the function (implicit)
* `D`: the set (implicit)
* `v`: the point (implicit)
* `w`: the value (implicit)
* `hf`: `f` is continuous at `v`
* `hD`: `D` meets every interval `(a, b)` with `a < b`
* `hlo`: `f d < w` for `d ∈ D` with `d < v`
* `hhi`: `w < f d` for `d ∈ D` with `v < d`

The result is `w = f v`. -/
theorem firstTSC_squeeze {f : ℝ → ℝ} {D : Set ℝ} {v w : ℝ} (hf : ContinuousAt f v)
    (hD : ∀ a b : ℝ, a < b → ∃ d ∈ D, a < d ∧ d < b)
    (hlo : ∀ d ∈ D, d < v → f d < w) (hhi : ∀ d ∈ D, v < d → w < f d) : w = f v := by
  rcases lt_trichotomy w (f v) with h | h | h
  · obtain ⟨δ, hδ, H⟩ := Metric.continuousAt_iff.1 hf (f v - w) (by linarith)
    obtain ⟨d, hd, h1, h2⟩ := hD (v - δ) v (by linarith)
    have := H (show dist d v < δ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at this
    linarith [hlo d hd h2, this.1]
  · exact h
  · obtain ⟨δ, hδ, H⟩ := Metric.continuousAt_iff.1 hf (w - f v) (by linarith)
    obtain ⟨d, hd, h1, h2⟩ := hD v (v + δ) (by linarith)
    have := H (show dist d v < δ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at this
    linarith [hhi d hd h1, this.2]


/-- **The values `e(N, k) = −κ ld N + c ld k`**: in the application, the present aggregate power
of a static state with `N` counted humans and `k` goals under the log-sum aggregate
(`κ` its coefficient, `c = κ ξ λ`).

* `κ`: the coefficient of `ld N`
* `c`: the coefficient of `ld k`
* `N`: the number of counted humans
* `k`: the number of goals

The result is the real number `−κ ld N + c ld k`. -/
noncomputable def firstTSCe (κ c : ℝ) (N k : ℕ) : ℝ := -κ * Real.logb 2 N + c * Real.logb 2 k

/-- **`e(1, k) = c ld k`.**

* `κ`, `c`: the coefficients
* `k`: the number of goals

The result is `firstTSCe κ c 1 k = c ld k`. -/
theorem firstTSCe_one (κ c : ℝ) (k : ℕ) : firstTSCe κ c 1 k = c * Real.logb 2 k := by
  simp [firstTSCe]

/-- **`e(N, k j) = e(N, k) + c ld j`.**

* `κ`, `c`: the coefficients
* `N`: the number of counted humans
* `k`, `j`: the numbers of goals (implicit)
* `hk`: `1 ≤ k`
* `hj`: `1 ≤ j`

The result is `firstTSCe κ c N (k * j) = firstTSCe κ c N k + c ld j`. -/
theorem firstTSCe_mul (κ c : ℝ) (N : ℕ) {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    firstTSCe κ c N (k * j) = firstTSCe κ c N k + c * Real.logb 2 j := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hj' : (j : ℝ) ≠ 0 := by positivity
  simp only [firstTSCe, Nat.cast_mul, Real.logb_mul hk' hj']
  ring

/-- **`e(N, ·)` is strictly increasing** on the numbers of goals `≥ 1`, for `c > 0`.

* `κ`, `c`: the coefficients (implicit)
* `hc`: `0 < c`
* `N`: the number of counted humans
* `k`, `j`: the numbers of goals (implicit)
* `hk`: `1 ≤ k`
* `hkj`: `k < j`

The result is `firstTSCe κ c N k < firstTSCe κ c N j`. -/
theorem firstTSCe_lt {κ c : ℝ} (hc : 0 < c) (N : ℕ) {k j : ℕ} (hk : 1 ≤ k) (hkj : k < j) :
    firstTSCe κ c N k < firstTSCe κ c N j := by
  have : Real.logb 2 k < Real.logb 2 j :=
    Real.logb_lt_logb one_lt_two (by exact_mod_cast hk) (by exact_mod_cast hkj)
  simp only [firstTSCe]; nlinarith

/-- **`−κ ld N` lies below any given value** for all large `N`, for `κ > 0`.

* `κ`: the coefficient (implicit)
* `hκ`: `0 < κ`
* `z`: the value

The result is the existence of `N₀ ≥ 1` with `−κ ld N ≤ z` for every `N ≥ N₀`. -/
theorem firstTSC_lowN {κ : ℝ} (hκ : 0 < κ) (z : ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → -κ * Real.logb 2 N ≤ z := by
  obtain ⟨i, hi⟩ := exists_nat_ge (-z / κ)
  refine ⟨2 ^ i, Nat.one_le_two_pow, fun N hN => ?_⟩
  have h1 : (i : ℝ) ≤ Real.logb 2 N := by
    rw [← firstP_logb_two_pow i]
    exact Real.logb_le_logb_of_le one_lt_two (by positivity) (by exact_mod_cast hN)
  rw [div_le_iff₀ hκ] at hi
  nlinarith

/-- **The values `e(N, k)` with `N ≥ N₀` are dense**: every open interval contains one.

* `κ`, `c`: the coefficients (implicit)
* `hκ`: `0 < κ`
* `hc`: `0 < c`
* `N₀`: the least number of counted humans
* `a`, `b`: the end points of the interval (implicit)
* `hab`: `a < b`

The result is the existence of `N ≥ N₀`, `N ≥ 1` and `k ≥ 1` with `a < e(N, k) < b`. -/
theorem firstTSC_dense {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) (N₀ : ℕ) {a b : ℝ} (hab : a < b) :
    ∃ N k : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧ 1 ≤ k ∧ a < firstTSCe κ c N k ∧ firstTSCe κ c N k < b := by
  obtain ⟨V₀, hV₀⟩ := firstTSC_window hc (sub_pos.2 hab)
  obtain ⟨i, hi⟩ := exists_nat_ge (max (N₀ : ℝ) ((V₀ - a) / κ))
  have hiN : N₀ ≤ 2 ^ i := by
    have : (N₀ : ℝ) ≤ i := (le_max_left _ _).trans hi
    have h1 : N₀ ≤ i := by exact_mod_cast this
    exact h1.trans Nat.lt_two_pow_self.le
  have hiV : V₀ ≤ a + κ * i := by
    have := (le_max_right _ _).trans hi
    rw [div_le_iff₀ hκ] at this; linarith
  obtain ⟨k, hk, h1, h2⟩ := hV₀ _ hiV
  refine ⟨2 ^ i, k, hiN, Nat.one_le_two_pow, hk, ?_, ?_⟩ <;>
    simp only [firstTSCe, firstP_logb_two_pow] <;> linarith

/-! ### The hypotheses of the analytic core -/

/-- **The hypotheses of the analytic core**: what the hypotheses of `FirstTheoremTRoundSC`, with
`IPLogForm` and `PPLogSumForm`, give a function `Φ` of the finite sequences of reals on a set
`Rl` of realised sequences (`firstTSC_hyp`; there `Φ` is the trajectory-specific power of a
sequence of values of present aggregate power, and `Rl` the set of the realised sequences).

* `Φ`: the function of the sequences
* `Rl`: the set of the realised sequences
* `κ`, `c`: the coefficients of the values `firstTSCe κ c N k`

The result is the proposition that the fields below hold. -/
structure FirstTSCHyp (Φ : List ℝ → ℝ) (Rl : List ℝ → Prop) (κ c : ℝ) : Prop where
  /-- `0 < κ`. -/
  hκ : 0 < κ
  /-- `0 < c`. -/
  hc : 0 < c
  /-- The sequences `ys ++ [e(N, k)]`, `N, k ≥ 1`, with entries `≥ −κ ld N` are realised
  (the chain models of step X7). -/
  chain : ∀ (N k : ℕ) (ys : List ℝ), 1 ≤ N → 1 ≤ k → (∀ y ∈ ys, -κ * Real.logb 2 N ≤ y) →
    Rl (ys ++ [firstTSCe κ c N k])
  /-- A shift of all entries of `ys ++ [e(N, k)]` by `c ld j` changes `Φ` by an amount that
  depends on `N` and `j` only (from (T8-SC), with the static components). -/
  shift : ∀ (N k k' j : ℕ) (ys ys' : List ℝ), 1 ≤ N → 1 ≤ k → 1 ≤ k' → 1 ≤ j →
    (∀ y ∈ ys, -κ * Real.logb 2 N ≤ y) → (∀ y ∈ ys', -κ * Real.logb 2 N ≤ y) →
    Φ ((ys ++ [firstTSCe κ c N k]).map (· + c * Real.logb 2 j)) - Φ (ys ++ [firstTSCe κ c N k]) =
      Φ ((ys' ++ [firstTSCe κ c N k']).map (· + c * Real.logb 2 j)) -
        Φ (ys' ++ [firstTSCe κ c N k'])
  /-- A realised sequence is not empty. -/
  ne : ∀ xs, Rl xs → xs ≠ []
  /-- The tail of a realised sequence with at least two entries is realised. -/
  tail : ∀ (z : ℝ) (xs : List ℝ), Rl (z :: xs) → xs ≠ [] → Rl xs
  /-- `Φ` is strictly increasing in each entry on the realised sequences ((T2a)). -/
  mono : ∀ (a b : List ℝ) (x y : ℝ), Rl (a ++ x :: b) → Rl (a ++ y :: b) → x < y →
    Φ (a ++ x :: b) < Φ (a ++ y :: b)
  /-- `Φ` is continuous in the entries on the realised sequences ((T2a)). -/
  cont : ∀ xs, Rl xs → ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ ys, Rl ys → NearList δ xs ys →
    |Φ ys - Φ xs| < ε
  /-- The order of two realised sequences with a common entry at the same place does not
  depend on that entry ((T3a)). -/
  indep : ∀ (a b a' b' : List ℝ) (z z' : ℝ), a.length = a'.length → Rl (a ++ z :: b) →
    Rl (a' ++ z :: b') → Rl (a ++ z' :: b) → Rl (a' ++ z' :: b') →
    (Φ (a ++ z :: b) < Φ (a' ++ z :: b') ↔ Φ (a ++ z' :: b) < Φ (a' ++ z' :: b'))
  /-- A common first entry keeps the order of two realised sequences ((T5b)). -/
  pre : ∀ (xs ys : List ℝ) (z : ℝ), Rl xs → Rl ys → Rl (z :: xs) → Rl (z :: ys) →
    (Φ xs < Φ ys ↔ Φ (z :: xs) < Φ (z :: ys))
  /-- The larger of two entries is better placed first ((T6)). -/
  impat : ∀ (zs : List ℝ) (x y : ℝ), x < y → Rl (x :: y :: zs) → Rl (y :: x :: zs) →
    Φ (x :: y :: zs) < Φ (y :: x :: zs)
  /-- `Φ [0] = 0` ((T8-S)). -/
  zero : Φ [0] = 0

/-- **The scale `s`**: `s = Φ [e(1, 2)] / c`, the factor of `Φ [e] = s e` on the singletons
(`firstTSC_single`).

* `Φ`: the function of the sequences
* `κ`, `c`: the coefficients

The result is the real number `Φ [firstTSCe κ c 1 2] / c`. -/
noncomputable def firstTSCs (Φ : List ℝ → ℝ) (κ c : ℝ) : ℝ := Φ [firstTSCe κ c 1 2] / c

section Core

variable {Φ : List ℝ → ℝ} {Rl : List ℝ → Prop} {κ c : ℝ}

/-- **The singletons `[e(N, k)]` are realised.**

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `N`, `k`: the numbers of counted humans and of goals
* `hN`: `1 ≤ N`
* `hk`: `1 ≤ k`

The result is `Rl [firstTSCe κ c N k]`. -/
theorem firstTSC_real1 (H : FirstTSCHyp Φ Rl κ c) (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) :
    Rl [firstTSCe κ c N k] := by
  simpa using H.chain N k [] hN hk (by simp)

/-- **The pairs `[z, e(N, k)]` with `z ≥ −κ ld N` are realised.**

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `N`, `k`: the numbers of counted humans and of goals
* `hN`: `1 ≤ N`
* `hk`: `1 ≤ k`
* `z`: the first entry (implicit)
* `hz`: `−κ ld N ≤ z`

The result is `Rl [z, firstTSCe κ c N k]`. -/
theorem firstTSC_real2 (H : FirstTSCHyp Φ Rl κ c) (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) {z : ℝ}
    (hz : -κ * Real.logb 2 N ≤ z) : Rl [z, firstTSCe κ c N k] := by
  simpa using H.chain N k [z] hN hk (by simpa using hz)

/-- **The shift on singletons**: `Φ [e(N, k j)] − Φ [e(N, k)] = Φ [e(N, j)] − Φ [e(N, 1)]`, by
the field `shift` with `ys = []`.

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `N`, `k`, `j`: the number of counted humans and two numbers of goals
* `hN`: `1 ≤ N`
* `hk`: `1 ≤ k`
* `hj`: `1 ≤ j`

The result is that equation. -/
theorem firstTSC_shift_single (H : FirstTSCHyp Φ Rl κ c) (N k j : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hj : 1 ≤ j) :
    Φ [firstTSCe κ c N (k * j)] - Φ [firstTSCe κ c N k] =
      Φ [firstTSCe κ c N j] - Φ [firstTSCe κ c N 1] := by
  have := H.shift N k 1 j [] [] hN hk le_rfl hj (by simp) (by simp)
  simp only [List.nil_append, List.map_cons, List.map_nil] at this
  rw [firstTSCe_mul κ c N hk hj, this, ← firstTSCe_mul κ c N le_rfl hj, one_mul]

/-- **The singletons at one `N` are affine in `ld k`**: by `firstTSC_additive_log`.

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `N`: the number of counted humans
* `hN`: `1 ≤ N`
* `k`: the number of goals
* `hk`: `1 ≤ k`

The result is `Φ [e(N, k)] − Φ [e(N, 1)] = (Φ [e(N, 2)] − Φ [e(N, 1)]) · ld k`. -/
theorem firstTSC_single_log (H : FirstTSCHyp Φ Rl κ c) (N : ℕ) (hN : 1 ≤ N) (k : ℕ)
    (hk : 1 ≤ k) :
    Φ [firstTSCe κ c N k] - Φ [firstTSCe κ c N 1] =
      (Φ [firstTSCe κ c N 2] - Φ [firstTSCe κ c N 1]) * Real.logb 2 k := by
  refine firstTSC_additive_log (τ := fun k => Φ [firstTSCe κ c N k] - Φ [firstTSCe κ c N 1])
    (fun k j hk hj => ?_) (fun k j hk hkj => ?_) k hk
  · have := firstTSC_shift_single H N k j hN hk hj
    linarith
  · rcases hkj.lt_or_eq with h | rfl
    · have := H.mono [] [] _ _ (firstTSC_real1 H N k hN hk)
        (firstTSC_real1 H N j hN (hk.trans h.le)) (firstTSCe_lt H.hc N hk h)
      simp only [List.nil_append] at this
      linarith
    · exact le_rfl

/-- **The scale is positive**: `Φ [e(1, 2)] > Φ [e(1, 1)] = Φ [0] = 0`.

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)

The result is `0 < firstTSCs Φ κ c`. -/
theorem firstTSC_s_pos (H : FirstTSCHyp Φ Rl κ c) : 0 < firstTSCs Φ κ c := by
  have h0 : Φ [firstTSCe κ c 1 1] = 0 := by simpa [firstTSCe] using H.zero
  have := H.mono [] [] _ _ (firstTSC_real1 H 1 1 le_rfl le_rfl)
    (firstTSC_real1 H 1 2 le_rfl (by norm_num)) (firstTSCe_lt H.hc 1 le_rfl (by norm_num))
  simp only [List.nil_append, h0] at this
  exact div_pos this H.hc

/-- **The singletons with one counted human**: `Φ [e(1, k)] = s e(1, k)`.

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `k`: the number of goals
* `hk`: `1 ≤ k`

The result is `Φ [firstTSCe κ c 1 k] = firstTSCs Φ κ c * firstTSCe κ c 1 k`. -/
theorem firstTSC_single_one (H : FirstTSCHyp Φ Rl κ c) (k : ℕ) (hk : 1 ≤ k) :
    Φ [firstTSCe κ c 1 k] = firstTSCs Φ κ c * firstTSCe κ c 1 k := by
  have h0 : Φ [firstTSCe κ c 1 1] = 0 := by simpa [firstTSCe] using H.zero
  have := firstTSC_single_log H 1 le_rfl k hk
  rw [h0, sub_zero, sub_zero] at this
  rw [this, firstTSCs, firstTSCe_one, firstTSCe_one]
  have h2 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]
  rw [h2]
  field_simp [H.hc.ne']

/-- **A uniform bound on the singletons**: for large values, `Φ [e]` is within `s ε` of `s e`,
from the singletons with one counted human, the windows of `firstTSC_window` and (T2a).

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `ε`: the bound, divided by `s` (implicit)
* `hε`: `0 < ε`

The result is the existence of `V` with `|Φ [e(N, k)] − s e(N, k)| < s ε` for all `N, k ≥ 1`
with `V ≤ e(N, k)`. -/
theorem firstTSC_single_bound (H : FirstTSCHyp Φ Rl κ c) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : ℝ, ∀ N k : ℕ, 1 ≤ N → 1 ≤ k → V ≤ firstTSCe κ c N k →
      |Φ [firstTSCe κ c N k] - firstTSCs Φ κ c * firstTSCe κ c N k| < firstTSCs Φ κ c * ε := by
  obtain ⟨V₀, hV₀⟩ := firstTSC_window H.hc hε
  have hs := firstTSC_s_pos H
  refine ⟨V₀ + ε, fun N k hN hk hV => ?_⟩
  obtain ⟨j, hj, hj1, hj2⟩ := hV₀ (firstTSCe κ c N k - ε) (by linarith)
  obtain ⟨j', hj', hj'1, hj'2⟩ := hV₀ (firstTSCe κ c N k) (by linarith)
  have l1 := H.mono [] [] _ _ (firstTSC_real1 H 1 j le_rfl hj) (firstTSC_real1 H N k hN hk)
    (by rw [firstTSCe_one]; linarith)
  have l2 := H.mono [] [] _ _ (firstTSC_real1 H N k hN hk) (firstTSC_real1 H 1 j' le_rfl hj')
    (by rw [firstTSCe_one]; linarith)
  simp only [List.nil_append] at l1 l2
  rw [firstTSC_single_one H j hj, firstTSCe_one] at l1
  rw [firstTSC_single_one H j' hj', firstTSCe_one] at l2
  rw [abs_lt]
  constructor <;> nlinarith

/-- **The singletons**: `Φ [e(N, k)] = s e(N, k)` for all `N, k ≥ 1`; the singletons at one `N`
are affine in `ld k` (`firstTSC_single_log`), and the bound of `firstTSC_single_bound` at large
`k` fixes the slope and the constant.

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `N`, `k`: the numbers of counted humans and of goals
* `hN`: `1 ≤ N`
* `hk`: `1 ≤ k`

The result is `Φ [firstTSCe κ c N k] = firstTSCs Φ κ c * firstTSCe κ c N k`. -/
theorem firstTSC_single (H : FirstTSCHyp Φ Rl κ c) (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) :
    Φ [firstTSCe κ c N k] = firstTSCs Φ κ c * firstTSCe κ c N k := by
  set s := firstTSCs Φ κ c
  have hs := firstTSC_s_pos H
  set A := Φ [firstTSCe κ c N 1] - s * firstTSCe κ c N 1
  set B := (Φ [firstTSCe κ c N 2] - Φ [firstTSCe κ c N 1]) - s * c
  have hform : ∀ k : ℕ, 1 ≤ k → Φ [firstTSCe κ c N k] - s * firstTSCe κ c N k =
      A + B * Real.logb 2 k := by
    intro k hk
    have := firstTSC_single_log H N hN k hk
    have e : firstTSCe κ c N k = firstTSCe κ c N 1 + c * Real.logb 2 k := by
      simp [firstTSCe]
    have e' : s * firstTSCe κ c N k = s * firstTSCe κ c N 1 + s * c * Real.logb 2 k := by
      rw [e]; ring
    simp only [A, B]
    linarith
  -- large `k = 2^n`
  have hlarge : ∀ V : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → V ≤ firstTSCe κ c N (2 ^ n) := by
    intro V
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge ((V + κ * Real.logb 2 N) / c)
    refine ⟨n₀, fun n hn => ?_⟩
    simp only [firstTSCe]
    rw [show ((2 ^ n : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) from rfl, firstP_logb_two_pow]
    rw [div_le_iff₀ H.hc] at hn₀
    have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [H.hc]
  have hB : B = 0 := by
    by_contra hB
    have hB' : 0 < |B| := abs_pos.2 hB
    obtain ⟨V, hV⟩ := firstTSC_single_bound H one_pos
    obtain ⟨n₀, hn₀⟩ := hlarge V
    obtain ⟨n, hn⟩ := exists_nat_gt (max (n₀ : ℝ) ((s + |A|) / |B|))
    have hn1 : n₀ ≤ n := by
      have : (n₀ : ℝ) < n := (le_max_left _ _).trans_lt hn
      exact_mod_cast this.le
    have := hV N (2 ^ n) hN Nat.one_le_two_pow (hn₀ n hn1)
    rw [hform _ Nat.one_le_two_pow, firstP_logb_two_pow, mul_one] at this
    have h2 : (s + |A|) / |B| < n := (le_max_right _ _).trans_lt hn
    rw [div_lt_iff₀ hB'] at h2
    have h3 : |B * n| ≤ |A + B * n| + |A| := by
      have := abs_sub (A + B * n) A
      rwa [add_sub_cancel_left] at this
    rw [abs_mul, Nat.abs_cast] at h3
    nlinarith
  have hA : A = 0 := by
    by_contra hA
    have hA' : 0 < |A| := abs_pos.2 hA
    obtain ⟨V, hV⟩ := firstTSC_single_bound H (show 0 < |A| / (2 * s) by positivity)
    obtain ⟨n₀, hn₀⟩ := hlarge V
    have := hV N (2 ^ n₀) hN Nat.one_le_two_pow (hn₀ n₀ le_rfl)
    rw [hform _ Nat.one_le_two_pow, hB, zero_mul, add_zero] at this
    have e : s * (|A| / (2 * s)) = |A| / 2 := by
      rw [show s * (|A| / (2 * s)) = (s / s) * (|A| / 2) by ring, div_self hs.ne', one_mul]
    linarith
  have := hform k hk
  rw [hA, hB, zero_mul, add_zero] at this
  linarith

/-- **The shift in terms of the scale**: a shift by `c ld j` of all entries of `ys ++ [e(N, k)]`
adds `s c ld j` to `Φ`.

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `N`, `k`, `j`: the number of counted humans, of goals, and the factor of the shift
* `ys`: the first entries
* `hN`: `1 ≤ N`
* `hk`: `1 ≤ k`
* `hj`: `1 ≤ j`
* `hys`: the entries of `ys` are `≥ −κ ld N`

The result is `Φ ((ys ++ [e(N, k)]).map (· + c ld j)) = Φ (ys ++ [e(N, k)]) + s c ld j`. -/
theorem firstTSC_shift_s (H : FirstTSCHyp Φ Rl κ c) (N k j : ℕ) (ys : List ℝ) (hN : 1 ≤ N)
    (hk : 1 ≤ k) (hj : 1 ≤ j) (hys : ∀ y ∈ ys, -κ * Real.logb 2 N ≤ y) :
    Φ ((ys ++ [firstTSCe κ c N k]).map (· + c * Real.logb 2 j)) =
      Φ (ys ++ [firstTSCe κ c N k]) + firstTSCs Φ κ c * (c * Real.logb 2 j) := by
  have := H.shift N k 1 j ys [] hN hk le_rfl hj hys (by simp)
  simp only [List.nil_append, List.map_cons, List.map_nil] at this
  have e : firstTSCe κ c N 1 + c * Real.logb 2 j = firstTSCe κ c N j := by
    rw [← firstTSCe_mul κ c N le_rfl hj, one_mul]
  rw [e, firstTSC_single H N j hN hj, firstTSC_single H N 1 hN le_rfl] at this
  have e2 : firstTSCe κ c N j - firstTSCe κ c N 1 = c * Real.logb 2 j := by
    rw [← e]; ring
  rw [← mul_sub, e2] at this
  linarith

/-! ### The function `ω` and the aggregator `Θ` -/

/-- **A number of goals that makes `y + e(1, k) ≥ 0`**, chosen.

* `κ`, `c`: the coefficients
* `y`: the difference

The result is a natural number `k`, with `1 ≤ k` and `0 ≤ y + e(1, k)` for `c > 0`
(`firstTSCk_spec`). -/
noncomputable def firstTSCk (κ c y : ℝ) : ℕ :=
  Classical.epsilon fun k : ℕ => 1 ≤ k ∧ 0 ≤ y + firstTSCe κ c 1 k

/-- **Such a number of goals exists**, for `c > 0`.

* `κ`, `c`: the coefficients (implicit)
* `hc`: `0 < c`
* `y`: the difference

The result is the existence of `k ≥ 1` with `0 ≤ y + e(1, k)`. -/
theorem firstTSC_exists_k {κ c : ℝ} (hc : 0 < c) (y : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ 0 ≤ y + firstTSCe κ c 1 k := by
  obtain ⟨n, hn⟩ := exists_nat_ge (-y / c)
  refine ⟨2 ^ n, Nat.one_le_two_pow, ?_⟩
  rw [firstTSCe_one, firstP_logb_two_pow]
  rw [div_le_iff₀ hc] at hn
  linarith

/-- **The chosen number of goals has the property.**

* `κ`, `c`: the coefficients (implicit)
* `hc`: `0 < c`
* `y`: the difference

The result is `1 ≤ firstTSCk κ c y ∧ 0 ≤ y + e(1, firstTSCk κ c y)`. -/
theorem firstTSCk_spec {κ c : ℝ} (hc : 0 < c) (y : ℝ) :
    1 ≤ firstTSCk κ c y ∧ 0 ≤ y + firstTSCe κ c 1 (firstTSCk κ c y) :=
  Classical.epsilon_spec (firstTSC_exists_k hc y)

/-- **The function `ω`**: `ω y = Φ [y + g, g] / s − g` with `g = e(1, k)` for the chosen `k`;
by the shift it does not depend on the choice (`firstTSC_omega_eq`).

* `Φ`: the function of the sequences
* `κ`, `c`: the coefficients
* `y`: the difference of the two entries

The result is the real number `ω y`. -/
noncomputable def firstTSCω (Φ : List ℝ → ℝ) (κ c y : ℝ) : ℝ :=
  Φ [y + firstTSCe κ c 1 (firstTSCk κ c y), firstTSCe κ c 1 (firstTSCk κ c y)] /
    firstTSCs Φ κ c - firstTSCe κ c 1 (firstTSCk κ c y)

/-- **The aggregator `Θ`**: `Θ z v = v + ω (z − v)`, the value (divided by `s`) of a sequence
with first entry `z` and a tail of value `s v` (`firstTSC_cons`).

* `Φ`: the function of the sequences
* `κ`, `c`: the coefficients
* `z`: the first entry
* `v`: the value of the tail, divided by `s`

The result is the real number `v + ω (z − v)`. -/
noncomputable def firstTSCΘ (Φ : List ℝ → ℝ) (κ c z v : ℝ) : ℝ :=
  v + firstTSCω Φ κ c (z - v)

/-- **The definition of `Θ`**, as an equation.

* `Φ`: the function of the sequences
* `κ`, `c`: the coefficients
* `z`, `v`: the arguments

The result is `firstTSCΘ Φ κ c z v = v + firstTSCω Φ κ c (z − v)`. -/
theorem firstTSC_theta_def (Φ : List ℝ → ℝ) (κ c z v : ℝ) :
    firstTSCΘ Φ κ c z v = v + firstTSCω Φ κ c (z - v) := rfl

/-- **`ω` does not depend on the choice of `k`**: by the shift, for every `k ≥ 1` with
`y + e(1, k) ≥ 0`.

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `y`: the difference
* `k`: the number of goals
* `hk`: `1 ≤ k`
* `hy`: `0 ≤ y + e(1, k)`

The result is `ω y = Φ [y + e(1, k), e(1, k)] / s − e(1, k)`. -/
theorem firstTSC_omega_eq (H : FirstTSCHyp Φ Rl κ c) (y : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hy : 0 ≤ y + firstTSCe κ c 1 k) :
    firstTSCω Φ κ c y = Φ [y + firstTSCe κ c 1 k, firstTSCe κ c 1 k] / firstTSCs Φ κ c -
      firstTSCe κ c 1 k := by
  obtain ⟨hk₀, hy₀⟩ := firstTSCk_spec (κ := κ) H.hc y
  set k₀ := firstTSCk κ c y
  have hs := firstTSC_s_pos H
  have h0 : ∀ y' ∈ [y + firstTSCe κ c 1 k], -κ * Real.logb 2 ((1 : ℕ) : ℝ) ≤ y' := by
    simpa using hy
  have h0' : ∀ y' ∈ [y + firstTSCe κ c 1 k₀], -κ * Real.logb 2 ((1 : ℕ) : ℝ) ≤ y' := by
    simpa using hy₀
  have e1 := firstTSC_shift_s H 1 k k₀ _ le_rfl hk hk₀ h0
  have e2 := firstTSC_shift_s H 1 k₀ k _ le_rfl hk₀ hk h0'
  have hl : ([y + firstTSCe κ c 1 k] ++ [firstTSCe κ c 1 k]).map (· + c * Real.logb 2 k₀) =
      ([y + firstTSCe κ c 1 k₀] ++ [firstTSCe κ c 1 k₀]).map (· + c * Real.logb 2 k) := by
    simp only [firstTSCe_one, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    congr 1 <;> [ring_nf; (congr 1; ring)]
  rw [hl, e2] at e1
  simp only [List.cons_append, List.nil_append] at e1
  unfold firstTSCω
  simp only [firstTSCe_one] at e1 ⊢
  rw [div_sub' hs.ne', div_sub' hs.ne', div_left_inj₀ hs.ne']
  linarith

/-- **`ω` is continuous**: locally one `k` serves, and `Φ` is continuous ((T2a)).

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)

The result is `Continuous (firstTSCω Φ κ c)`. -/
theorem firstTSC_omega_cont (H : FirstTSCHyp Φ Rl κ c) : Continuous (firstTSCω Φ κ c) := by
  rw [Metric.continuous_iff]
  intro y₀ ε hε
  obtain ⟨k, hk, hy⟩ := firstTSC_exists_k (κ := κ) H.hc (y₀ - 1)
  set g := firstTSCe κ c 1 k with hg
  set s := firstTSCs Φ κ c with hs_def
  have hs := firstTSC_s_pos H
  have hR : ∀ y, 0 ≤ y + g → Rl [y + g, g] := fun y hy => by
    simpa using firstTSC_real2 H 1 k le_rfl hk (z := y + g) (by simpa using hy)
  obtain ⟨δ, hδ, hδc⟩ := H.cont _ (hR y₀ (by linarith)) (s * ε) (mul_pos hs hε)
  refine ⟨min δ 1, lt_min hδ one_pos, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hy1 : |y - y₀| < 1 := hy.trans_le (min_le_right _ _)
  have hyδ : |y - y₀| < δ := hy.trans_le (min_le_left _ _)
  have hyg : 0 ≤ y + g := by rw [abs_lt] at hy1; linarith
  have h := hδc [y + g, g] (hR y hyg) (by
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · rw [show y₀ + g - (y + g) = -(y - y₀) by ring, abs_neg]; exact hyδ
    · simpa using hδ)
  rw [firstTSC_omega_eq H y k hk hyg, firstTSC_omega_eq H y₀ k hk (by linarith), ← hg, ← hs_def]
  rw [show Φ [y + g, g] / s - g - (Φ [y₀ + g, g] / s - g) = (Φ [y + g, g] - Φ [y₀ + g, g]) / s
    by ring, abs_div, abs_of_pos hs, div_lt_iff₀ hs]
  linarith

/-- **`ω` is strictly increasing**: by (T2a) in the first entry.

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)

The result is `StrictMono (firstTSCω Φ κ c)`. -/
theorem firstTSC_omega_strictMono (H : FirstTSCHyp Φ Rl κ c) : StrictMono (firstTSCω Φ κ c) := by
  intro y y' hyy'
  obtain ⟨k, hk, hy⟩ := firstTSC_exists_k (κ := κ) H.hc y
  set g := firstTSCe κ c 1 k with hg
  have hs := firstTSC_s_pos H
  have hR : ∀ y, 0 ≤ y + g → Rl [y + g, g] := fun y hy => by
    simpa using firstTSC_real2 H 1 k le_rfl hk (z := y + g) (by simpa using hy)
  have h := H.mono [] [g] _ _ (hR y hy) (hR y' (by linarith)) (by linarith)
  simp only [List.nil_append] at h
  rw [firstTSC_omega_eq H y k hk hy, firstTSC_omega_eq H y' k hk (by linarith), ← hg]
  have := div_lt_div_of_pos_right h hs
  linarith

/-- **`Θ` is continuous**, composed with continuous functions.

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `α`: the domain (implicit)
* `[TopologicalSpace α]`: its topology (instance)
* `f`, `g`: the functions (implicit)
* `hf`: `f` is continuous
* `hg`: `g` is continuous

The result is the continuity of `u ↦ Θ (f u) (g u)`. -/
theorem firstTSC_theta_cont (H : FirstTSCHyp Φ Rl κ c) {α : Type*} [TopologicalSpace α]
    {f g : α → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun u => firstTSCΘ Φ κ c (f u) (g u) :=
  hg.add ((firstTSC_omega_cont H).comp (hf.sub hg))

/-- **`Θ` commutes with translations**: `Θ (z + t) (v + t) = Θ z v + t`, for every `Φ`.

* `Φ`: the function of the sequences
* `κ`, `c`: the coefficients
* `z`, `v`: the arguments
* `t`: the translation

The result is that equation. -/
theorem firstTSC_theta_shift (Φ : List ℝ → ℝ) (κ c z v t : ℝ) :
    firstTSCΘ Φ κ c (z + t) (v + t) = firstTSCΘ Φ κ c z v + t := by
  unfold firstTSCΘ
  rw [show z + t - (v + t) = z - v by ring]
  ring

/-- **`Θ` is strictly increasing in its first argument.**

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `v`: the second argument

The result is `StrictMono fun z => Θ z v`. -/
theorem firstTSC_theta_left (H : FirstTSCHyp Φ Rl κ c) (v : ℝ) :
    StrictMono fun z => firstTSCΘ Φ κ c z v := fun z z' h => by
  unfold firstTSCΘ
  have := firstTSC_omega_strictMono H (show z - v < z' - v by linarith)
  linarith

/-- **A comparison of pairs**: `Φ [w + T, T] < Φ [w + T', T']` for `T < T'`, through
`[w + T, T']`, by (T2a) in each entry.

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `w`: the difference (implicit)
* `T`, `T'`: the second entries (implicit)
* `hT`: `T < T'`
* `h1`, `h2`, `h3`: the three pairs are realised

The result is that inequality. -/
theorem firstTSC_pair_lt (H : FirstTSCHyp Φ Rl κ c) {w T T' : ℝ} (hT : T < T')
    (h1 : Rl [w + T, T]) (h2 : Rl [w + T, T']) (h3 : Rl [w + T', T']) :
    Φ [w + T, T] < Φ [w + T', T'] := by
  have l1 := H.mono [w + T] [] T T' h1 h2 hT
  have l2 := H.mono [] [T'] (w + T) (w + T') h2 h3 (by linarith)
  simp only [List.cons_append, List.nil_append] at l1 l2
  exact l1.trans l2

/-- **`1 ≤ k j`** for `k, j ≥ 1`.

* `k`, `j`: the numbers (implicit)
* `hk`: `1 ≤ k`
* `hj`: `1 ≤ j`

The result is `1 ≤ k * j`. -/
theorem firstTSC_one_le_mul {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : 1 ≤ k * j := by
  simpa using Nat.mul_le_mul hk hj

/-- **The pairs `[z, e(1, k)]` with `z ≥ 0` are realised.**

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `k`: the number of goals
* `hk`: `1 ≤ k`
* `z`: the first entry (implicit)
* `hz`: `0 ≤ z`

The result is `Rl [z, firstTSCe κ c 1 k]`. -/
theorem firstTSC_real2_one (H : FirstTSCHyp Φ Rl κ c) (k : ℕ) (hk : 1 ≤ k) {z : ℝ}
    (hz : 0 ≤ z) : Rl [z, firstTSCe κ c 1 k] :=
  firstTSC_real2 H 1 k le_rfl hk (by simpa using hz)

/-- **`−κ ld N ≤ 0`** for `N ≥ 1`.

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `N`: the number of counted humans (implicit)
* `hN`: `1 ≤ N`

The result is that inequality. -/
theorem firstTSC_ldN_nonpos (H : FirstTSCHyp Φ Rl κ c) {N : ℕ} (hN : 1 ≤ N) :
    -κ * Real.logb 2 N ≤ 0 := by
  have : 0 ≤ Real.logb 2 N := Real.logb_nonneg one_lt_two (by exact_mod_cast hN)
  nlinarith [H.hκ]

/-- **`0 ≤ ld j`** for `j ≥ 1`.

* `j`: the number (implicit)
* `hj`: `1 ≤ j`

The result is that inequality. -/
theorem firstTSC_ld_nonneg {j : ℕ} (hj : 1 ≤ j) : 0 ≤ Real.logb 2 j :=
  Real.logb_nonneg one_lt_two (by exact_mod_cast hj)

/-- **The pair law**: `Φ [z, e(N, k)] = s Θ z (e(N, k))` for `z ≥ −κ ld N`: shifts by `c ld j`
(the field `shift`), the windows of `firstTSC_window` and (T2a) compare the pair with the pairs
with one counted human that define `ω`.

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `N`, `k`: the numbers of counted humans and of goals
* `hN`: `1 ≤ N`
* `hk`: `1 ≤ k`
* `z`: the first entry (implicit)
* `hz`: `−κ ld N ≤ z`

The result is that equation. -/
theorem firstTSC_pair (H : FirstTSCHyp Φ Rl κ c) (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) {z : ℝ}
    (hz : -κ * Real.logb 2 N ≤ z) :
    Φ [z, firstTSCe κ c N k] = firstTSCs Φ κ c * firstTSCΘ Φ κ c z (firstTSCe κ c N k) := by
  obtain ⟨hk₀, hy₀⟩ := firstTSCk_spec (κ := κ) H.hc (z - firstTSCe κ c N k)
  have hΘ : firstTSCΘ Φ κ c z (firstTSCe κ c N k) = firstTSCe κ c N k +
      (Φ [z - firstTSCe κ c N k + firstTSCe κ c 1 (firstTSCk κ c (z - firstTSCe κ c N k)),
        firstTSCe κ c 1 (firstTSCk κ c (z - firstTSCe κ c N k))] / firstTSCs Φ κ c -
        firstTSCe κ c 1 (firstTSCk κ c (z - firstTSCe κ c N k))) := rfl
  rw [hΘ]
  generalize firstTSCk κ c (z - firstTSCe κ c N k) = k₀ at hk₀ hy₀ ⊢
  set e := firstTSCe κ c N k with he
  set g := firstTSCe κ c 1 k₀ with hg
  set s := firstTSCs Φ κ c with hs_def
  set y := z - e with hy
  have hs : 0 < s := firstTSC_s_pos H
  have hκN := firstTSC_ldN_nonpos H hN
  have hA : ∀ j : ℕ, 1 ≤ j → Rl [z + c * Real.logb 2 j, e + c * Real.logb 2 j] ∧
      Φ [z + c * Real.logb 2 j, e + c * Real.logb 2 j] = Φ [z, e] + s * (c * Real.logb 2 j) := by
    intro j hj
    have hl := firstTSC_ld_nonneg hj
    constructor
    · have := firstTSC_real2 H N (k * j) hN (firstTSC_one_le_mul hk hj)
        (z := z + c * Real.logb 2 j) (by nlinarith [H.hc])
      rwa [firstTSCe_mul κ c N hk hj] at this
    · have := firstTSC_shift_s H N k j [z] hN hk hj (by simpa using hz)
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil] at this
      exact this
  have key : ∀ ε, 0 < ε → Φ [z, e] < Φ [y + g, g] + s * (e - g) + s * ε ∧
      Φ [y + g, g] + s * (e - g) < Φ [z, e] + s * ε := by
    intro ε hε
    obtain ⟨V₀, hV₀⟩ := firstTSC_window H.hc hε
    obtain ⟨i, hi⟩ := exists_nat_ge (max (V₀ + e - g + ε) ε / c)
    rw [div_le_iff₀ H.hc] at hi
    have hi1 : V₀ + e - g + ε ≤ i * c := (le_max_left _ _).trans hi
    have hi2 : ε ≤ i * c := (le_max_right _ _).trans hi
    have hj' : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    have hTB : firstTSCe κ c 1 (k₀ * 2 ^ i) = g + c * i := by
      rw [firstTSCe_mul κ c 1 hk₀ hj', firstP_logb_two_pow]
    have RB : Rl [y + (g + c * i), g + c * i] := by
      have := firstTSC_real2_one H (k₀ * 2 ^ i) (firstTSC_one_le_mul hk₀ hj')
        (z := y + (g + c * i)) (by linarith)
      rwa [hTB] at this
    have ΦB : Φ [y + (g + c * i), g + c * i] = Φ [y + g, g] + s * (c * i) := by
      have := firstTSC_shift_s H 1 k₀ (2 ^ i) [y + g] le_rfl hk₀ hj' (by simpa using hy₀)
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        firstP_logb_two_pow] at this
      rw [show y + g + c * i = y + (g + c * i) by ring] at this
      exact this
    constructor
    · obtain ⟨j, hj, hj1, hj2⟩ := hV₀ (g + c * i - e - ε) (by linarith)
      obtain ⟨RA, ΦA⟩ := hA j hj
      have R2 : Rl [z + c * Real.logb 2 j, g + c * i] := by
        have := firstTSC_real2_one H (k₀ * 2 ^ i) (firstTSC_one_le_mul hk₀ hj')
          (z := z + c * Real.logb 2 j) (by linarith)
        rwa [hTB] at this
      have e1 : y + (e + c * Real.logb 2 j) = z + c * Real.logb 2 j := by rw [hy]; ring
      have lt := firstTSC_pair_lt H (w := y) (T := e + c * Real.logb 2 j) (T' := g + c * i)
        (by linarith) (by rwa [e1]) (by rwa [e1]) RB
      rw [e1, ΦA, ΦB] at lt
      have := mul_lt_mul_of_pos_left hj1 hs
      linarith
    · obtain ⟨j, hj, hj1, hj2⟩ := hV₀ (g + c * i - e) (by linarith)
      obtain ⟨RA, ΦA⟩ := hA j hj
      have R2 : Rl [y + (g + c * i), e + c * Real.logb 2 j] := by
        have := firstTSC_real2 H N (k * j) hN (firstTSC_one_le_mul hk hj)
          (z := y + (g + c * i)) (by linarith)
        rwa [firstTSCe_mul κ c N hk hj] at this
      have e1 : y + (e + c * Real.logb 2 j) = z + c * Real.logb 2 j := by rw [hy]; ring
      have lt := firstTSC_pair_lt H (w := y) (T := g + c * i) (T' := e + c * Real.logb 2 j)
        (by linarith) RB R2 (by rwa [e1])
      rw [e1, ΦA, ΦB] at lt
      have := mul_lt_mul_of_pos_left hj2 hs
      linarith
  have h1 : Φ [z, e] ≤ Φ [y + g, g] + s * (e - g) := le_of_forall_pos_lt_add fun ε hε => by
    have := (key (ε / s) (div_pos hε hs)).1
    have e2 : s * (ε / s) = ε := by field_simp
    linarith
  have h2 : Φ [y + g, g] + s * (e - g) ≤ Φ [z, e] := le_of_forall_pos_lt_add fun ε hε => by
    have := (key (ε / s) (div_pos hε hs)).2
    have e2 : s * (ε / s) = ε := by field_simp
    linarith
  have e3 : s * (Φ [y + g, g] / s) = Φ [y + g, g] := by field_simp
  rw [mul_add, mul_sub, e3]
  linarith

/-- **`Θ z` is continuous.**

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `z`: the first argument

The result is `Continuous (firstTSCΘ Φ κ c z)`. -/
theorem firstTSC_theta_cont_right (H : FirstTSCHyp Φ Rl κ c) (z : ℝ) :
    Continuous (firstTSCΘ Φ κ c z) :=
  firstTSC_theta_cont H (f := fun _ => z) continuous_const continuous_id

/-- **The values `e(N, k)` with `N ≥ N₀` meet every open interval**, in the form that
`firstTSC_strictMono_of_dense` and `firstTSC_squeeze` take.

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `N₀`: the least number of counted humans
* `a`, `b`: the end points of the interval

The result is that every interval `(a, b)` with `a < b` contains a value `e(N, k)` with `N ≥ N₀`,
`N ≥ 1` and `k ≥ 1`. -/
theorem firstTSC_dense_D (H : FirstTSCHyp Φ Rl κ c) (N₀ : ℕ) :
    ∀ a b : ℝ, a < b → ∃ d ∈ {d : ℝ | ∃ N k : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧ 1 ≤ k ∧
      d = firstTSCe κ c N k}, a < d ∧ d < b := fun a b hab => by
  obtain ⟨N, k, hN₀, hN, hk, h1, h2⟩ := firstTSC_dense H.hκ H.hc N₀ hab
  exact ⟨_, ⟨N, k, hN₀, hN, hk, rfl⟩, h1, h2⟩

/-- **`Θ z` is strictly increasing**: by the pair law and (T2a) in the last entry, on the dense
set of the values `e(N, k)`.

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `z`: the first argument

The result is `StrictMono (firstTSCΘ Φ κ c z)`. -/
theorem firstTSC_theta_right (H : FirstTSCHyp Φ Rl κ c) (z : ℝ) :
    StrictMono (firstTSCΘ Φ κ c z) := by
  obtain ⟨N₀, -, hN₀⟩ := firstTSC_lowN H.hκ z
  have hs := firstTSC_s_pos H
  refine firstTSC_strictMono_of_dense (firstTSC_theta_cont_right H z)
    (firstTSC_dense_D H N₀) ?_
  rintro _ ⟨N, k, hN₀', hN, hk, rfl⟩ _ ⟨N', k', hN₀'', hN', hk', rfl⟩ hlt
  have h := H.mono [z] [] _ _ (firstTSC_real2 H N k hN hk (hN₀ N hN₀'))
    (firstTSC_real2 H N' k' hN' hk' (hN₀ N' hN₀'')) hlt
  simp only [List.cons_append, List.nil_append] at h
  rw [firstTSC_pair H N k hN hk (hN₀ N hN₀'), firstTSC_pair H N' k' hN' hk' (hN₀ N' hN₀'')] at h
  exact lt_of_mul_lt_mul_left h hs.le

/-- **The cons law**: `Φ (z :: xs) = s Θ z (Φ xs / s)` on the realised sequences; the tail is
compared, by (T5b), with the singletons `[e(N, k)]` of value `s e(N, k)`, and the pair law and
`firstTSC_squeeze` give the value.

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `z`: the first entry (implicit)
* `xs`: the tail (implicit)
* `h`: `z :: xs` is realised
* `hxs`: `xs ≠ []`

The result is that equation. -/
theorem firstTSC_cons (H : FirstTSCHyp Φ Rl κ c) {z : ℝ} {xs : List ℝ} (h : Rl (z :: xs))
    (hxs : xs ≠ []) :
    Φ (z :: xs) = firstTSCs Φ κ c * firstTSCΘ Φ κ c z (Φ xs / firstTSCs Φ κ c) := by
  obtain ⟨N₀, -, hN₀⟩ := firstTSC_lowN H.hκ z
  have hs := firstTSC_s_pos H
  have hR := H.tail z xs h hxs
  have := firstTSC_squeeze (f := firstTSCΘ Φ κ c z) (v := Φ xs / firstTSCs Φ κ c)
    (w := Φ (z :: xs) / firstTSCs Φ κ c) ((firstTSC_theta_cont_right H z).continuousAt)
    (firstTSC_dense_D H N₀) ?_ ?_
  · rw [div_eq_iff hs.ne'] at this
    rw [this, mul_comm]
  · rintro _ ⟨N, k, hN₀', hN, hk, rfl⟩ hd
    have h1 := firstTSC_real1 H N k hN hk
    have h2 := firstTSC_real2 H N k hN hk (hN₀ N hN₀')
    have l := (H.pre _ _ z h1 hR h2 h).1 (by
      rw [firstTSC_single H N k hN hk]; rwa [lt_div_iff₀ hs, mul_comm] at hd)
    rw [firstTSC_pair H N k hN hk (hN₀ N hN₀')] at l
    rwa [lt_div_iff₀ hs, mul_comm]
  · rintro _ ⟨N, k, hN₀', hN, hk, rfl⟩ hd
    have h1 := firstTSC_real1 H N k hN hk
    have h2 := firstTSC_real2 H N k hN hk (hN₀ N hN₀')
    have l := (H.pre _ _ z hR h1 h h2).1 (by
      rw [firstTSC_single H N k hN hk]; rwa [div_lt_iff₀ hs, mul_comm] at hd)
    rw [firstTSC_pair H N k hN hk (hN₀ N hN₀')] at l
    rwa [div_lt_iff₀ hs, mul_comm]

/-- **Every realised singleton**: `Φ [d] = s d`, by `firstTSC_single`, (T2a) and density.

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `d`: the entry (implicit)
* `h`: `[d]` is realised

The result is `Φ [d] = firstTSCs Φ κ c * d`. -/
theorem firstTSC_single_real (H : FirstTSCHyp Φ Rl κ c) {d : ℝ} (h : Rl [d]) :
    Φ [d] = firstTSCs Φ κ c * d := by
  have hs := firstTSC_s_pos H
  have := firstTSC_squeeze (f := id) (v := d) (w := Φ [d] / firstTSCs Φ κ c)
    continuousAt_id (firstTSC_dense_D H 1) ?_ ?_
  · rw [div_eq_iff hs.ne'] at this
    rw [this, mul_comm]; rfl
  · rintro _ ⟨N, k, -, hN, hk, rfl⟩ hd
    have l := H.mono [] [] _ _ (firstTSC_real1 H N k hN hk) h hd
    simp only [List.nil_append] at l
    rw [firstTSC_single H N k hN hk] at l
    rwa [id, lt_div_iff₀ hs, mul_comm]
  · rintro _ ⟨N, k, -, hN, hk, rfl⟩ hd
    have l := H.mono [] [] _ _ h (firstTSC_real1 H N k hN hk) hd
    simp only [List.nil_append] at l
    rw [firstTSC_single H N k hN hk] at l
    rwa [id, div_lt_iff₀ hs, mul_comm]

/-- **The triples `[x₀, x₁, e(N, k)]` with entries `≥ −κ ld N` are realised.**

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `N`, `k`: the numbers of counted humans and of goals
* `hN`: `1 ≤ N`
* `hk`: `1 ≤ k`
* `x₀`, `x₁`: the first entries (implicit)
* `h₀`, `h₁`: `−κ ld N ≤ x₀` and `−κ ld N ≤ x₁`

The result is `Rl [x₀, x₁, firstTSCe κ c N k]`. -/
theorem firstTSC_real3 (H : FirstTSCHyp Φ Rl κ c) (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k)
    {x₀ x₁ : ℝ} (h₀ : -κ * Real.logb 2 N ≤ x₀) (h₁ : -κ * Real.logb 2 N ≤ x₁) :
    Rl [x₀, x₁, firstTSCe κ c N k] := by
  have := H.chain N k [x₀, x₁] hN hk (by
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> assumption)
  simpa using this

/-- **The value of the triples**: `Φ [x₀, x₁, e(N, k)] = s Θ x₀ (Θ x₁ (e(N, k)))`.

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `N`, `k`: the numbers of counted humans and of goals
* `hN`: `1 ≤ N`
* `hk`: `1 ≤ k`
* `x₀`, `x₁`: the first entries (implicit)
* `h₀`, `h₁`: `−κ ld N ≤ x₀` and `−κ ld N ≤ x₁`

The result is that equation. -/
theorem firstTSC_val3 (H : FirstTSCHyp Φ Rl κ c) (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k)
    {x₀ x₁ : ℝ} (h₀ : -κ * Real.logb 2 N ≤ x₀) (h₁ : -κ * Real.logb 2 N ≤ x₁) :
    Φ [x₀, x₁, firstTSCe κ c N k] =
      firstTSCs Φ κ c * firstTSCΘ Φ κ c x₀ (firstTSCΘ Φ κ c x₁ (firstTSCe κ c N k)) := by
  have hs := firstTSC_s_pos H
  rw [firstTSC_cons H (firstTSC_real3 H N k hN hk h₀ h₁) (by simp),
    firstTSC_pair H N k hN hk h₁]
  rw [mul_div_cancel_left₀ _ hs.ne']

/-! ### Transfer of the independence conditions from realised arguments to all reals -/

/-- **A strict inequality of continuous functions holds near a point.**

* `F₁`, `F₂`: the functions (implicit)
* `h₁`, `h₂`: they are continuous
* `x`: the point (implicit)
* `h`: `F₁ x < F₂ x`

The result is the existence of `δ > 0` with `F₁ u < F₂ u` for `|u − x| < δ`. -/
theorem firstTSC_open_lt {F₁ F₂ : ℝ → ℝ} (h₁ : Continuous F₁) (h₂ : Continuous F₂) {x : ℝ}
    (h : F₁ x < F₂ x) : ∃ δ, 0 < δ ∧ ∀ u, |u - x| < δ → F₁ u < F₂ u := by
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.1 (h₂.sub h₁) x (F₂ x - F₁ x) (by linarith)
  refine ⟨δ, hδ, fun u hu => ?_⟩
  have := hδ' u (by rwa [Real.dist_eq])
  rw [Real.dist_eq, abs_lt] at this
  simp only [Pi.sub_apply] at this
  linarith [this.1]

/-- **Every real is near a value `e(N, k)`.**

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `u`: the real
* `δ`: the distance (implicit)
* `hδ`: `0 < δ`

The result is the existence of `N, k ≥ 1` with `|e(N, k) − u| < δ`. -/
theorem firstTSC_approx (H : FirstTSCHyp Φ Rl κ c) (u : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N k : ℕ, 1 ≤ N ∧ 1 ≤ k ∧ |firstTSCe κ c N k - u| < δ := by
  obtain ⟨N, k, -, hN, hk, h1, h2⟩ :=
    firstTSC_dense H.hκ H.hc 1 (show u - δ < u + δ by linarith)
  exact ⟨N, k, hN, hk, by rw [abs_lt]; constructor <;> linarith⟩

/-- **`e(1, k)` exceeds any given value** for some `k ≥ 1`, for `c > 0`.

* `κ`, `c`: the coefficients (implicit)
* `hc`: `0 < c`
* `m`: the value

The result is the existence of `k ≥ 1` with `m ≤ e(1, k)`. -/
theorem firstTSC_lift {κ c : ℝ} (hc : 0 < c) (m : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧ m ≤ firstTSCe κ c 1 k := by
  obtain ⟨k, hk, h⟩ := firstTSC_exists_k (κ := κ) hc (-m)
  exact ⟨k, hk, by linarith⟩

/-- **The pairs `[x, e(N, k)]` with `x ≥ 0`**: realised, with the pair law.

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `N`, `k`: the numbers of counted humans and of goals
* `hN`: `1 ≤ N`
* `hk`: `1 ≤ k`
* `x`: the first entry (implicit)
* `hx`: `0 ≤ x`

The result is `Rl [x, e(N, k)] ∧ Φ [x, e(N, k)] = s Θ x (e(N, k))`. -/
theorem firstTSC_pair0 (H : FirstTSCHyp Φ Rl κ c) (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) {x : ℝ}
    (hx : 0 ≤ x) : Rl [x, firstTSCe κ c N k] ∧
      Φ [x, firstTSCe κ c N k] = firstTSCs Φ κ c * firstTSCΘ Φ κ c x (firstTSCe κ c N k) :=
  ⟨firstTSC_real2 H N k hN hk ((firstTSC_ldN_nonpos H hN).trans hx),
    firstTSC_pair H N k hN hk ((firstTSC_ldN_nonpos H hN).trans hx)⟩

/-- **The triples `[x₀, x₁, e(N, k)]` with `x₀, x₁ ≥ 0`**: realised, with their value.

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `N`, `k`: the numbers of counted humans and of goals
* `hN`: `1 ≤ N`
* `hk`: `1 ≤ k`
* `x₀`, `x₁`: the first entries (implicit)
* `h₀`, `h₁`: `0 ≤ x₀` and `0 ≤ x₁`

The result is `Rl [x₀, x₁, e(N, k)] ∧ Φ [x₀, x₁, e(N, k)] = s Θ x₀ (Θ x₁ (e(N, k)))`. -/
theorem firstTSC_val30 (H : FirstTSCHyp Φ Rl κ c) (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k)
    {x₀ x₁ : ℝ} (h₀ : 0 ≤ x₀) (h₁ : 0 ≤ x₁) : Rl [x₀, x₁, firstTSCe κ c N k] ∧
      Φ [x₀, x₁, firstTSCe κ c N k] =
        firstTSCs Φ κ c * firstTSCΘ Φ κ c x₀ (firstTSCΘ Φ κ c x₁ (firstTSCe κ c N k)) :=
  ⟨firstTSC_real3 H N k hN hk ((firstTSC_ldN_nonpos H hN).trans h₀)
      ((firstTSC_ldN_nonpos H hN).trans h₁),
    firstTSC_val3 H N k hN hk ((firstTSC_ldN_nonpos H hN).trans h₀)
      ((firstTSC_ldN_nonpos H hN).trans h₁)⟩

/-- **Two-fold `Θ` commutes with translations**, for every `Φ`.

* `Φ`: the function of the sequences
* `κ`, `c`: the coefficients
* `z`, `w`, `v`: the arguments
* `t`: the translation

The result is `Θ (z + t) (Θ (w + t) (v + t)) = Θ z (Θ w v) + t`. -/
theorem firstTSC_theta_shift2 (Φ : List ℝ → ℝ) (κ c z w v t : ℝ) :
    firstTSCΘ Φ κ c (z + t) (firstTSCΘ Φ κ c (w + t) (v + t)) =
      firstTSCΘ Φ κ c z (firstTSCΘ Φ κ c w v) + t := by
  rw [firstTSC_theta_shift, firstTSC_theta_shift]

/-- **A strict lower bound survives a small decrease of the argument**, by continuity of `Θ`.

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `w`: the bound (implicit)
* `y₀`: the argument (implicit)
* `g`: the second argument as a function of the first (implicit)
* `hg`: `g` is continuous
* `h`: `w < Θ y₀ (g y₀)`

The result is the existence of `y₀' < y₀` with `w < Θ y₀' (g y₀')`. -/
theorem firstTSC_dec (H : FirstTSCHyp Φ Rl κ c) {w y₀ : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (h : w < firstTSCΘ Φ κ c y₀ (g y₀)) :
    ∃ y₀', y₀' < y₀ ∧ w < firstTSCΘ Φ κ c y₀' (g y₀') := by
  obtain ⟨δ, hδ, hδ'⟩ := firstTSC_open_lt (F₁ := fun _ => w)
    (F₂ := fun u => firstTSCΘ Φ κ c u (g u)) continuous_const
    (firstTSC_theta_cont H continuous_id hg) (x := y₀) h
  refine ⟨y₀ - δ / 2, by linarith, hδ' _ ?_⟩
  rw [show y₀ - δ / 2 - y₀ = -(δ / 2) by ring, abs_neg, abs_of_pos (by linarith)]
  linarith

/-- **Independence of the last argument**: the order of `Θ x₀ (Θ x₁ a)` and `Θ y₀ (Θ y₁ a)`
does not depend on `a`; on realised triples by (T3a), for all reals by translation, a small
perturbation and continuity.

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `x₀`, `x₁`, `y₀`, `y₁`: the first two arguments of the two sides (implicit)
* `a`, `b`: the two last arguments (implicit)
* `h`: the inequality at `a`

The result is the inequality at `b`. -/
theorem firstTSC_transfer_last (H : FirstTSCHyp Φ Rl κ c) {x₀ x₁ y₀ y₁ a b : ℝ}
    (h : firstTSCΘ Φ κ c x₀ (firstTSCΘ Φ κ c x₁ a) <
      firstTSCΘ Φ κ c y₀ (firstTSCΘ Φ κ c y₁ a)) :
    firstTSCΘ Φ κ c x₀ (firstTSCΘ Φ κ c x₁ b) < firstTSCΘ Φ κ c y₀ (firstTSCΘ Φ κ c y₁ b) := by
  set Θ := firstTSCΘ Φ κ c with hΘ
  have hs := firstTSC_s_pos H
  by_contra hb
  push Not at hb
  obtain ⟨y₀', hy₀', h'⟩ := firstTSC_dec H (g := fun _ => Θ y₁ a) continuous_const h
  have hb' : Θ y₀' (Θ y₁ b) < Θ x₀ (Θ x₁ b) :=
    (firstTSC_theta_left H _ hy₀').trans_le hb
  obtain ⟨k, hk, hkm⟩ := firstTSC_lift (κ := κ) H.hc (a - min (min x₀ x₁) (min y₀' y₁))
  set t := firstTSCe κ c 1 k - a with ht
  have m1 := min_le_left (min x₀ x₁) (min y₀' y₁)
  have m2 := min_le_right (min x₀ x₁) (min y₀' y₁)
  have hx₀ : 0 ≤ x₀ + t := by linarith [min_le_left x₀ x₁]
  have hx₁ : 0 ≤ x₁ + t := by linarith [min_le_right x₀ x₁]
  have hy₀ : 0 ≤ y₀' + t := by linarith [min_le_left y₀' y₁]
  have hy₁ : 0 ≤ y₁ + t := by linarith [min_le_right y₀' y₁]
  obtain ⟨δ, hδ, hδ'⟩ := firstTSC_open_lt (F₁ := fun u => Θ (y₀' + t) (Θ (y₁ + t) u))
    (F₂ := fun u => Θ (x₀ + t) (Θ (x₁ + t) u))
    (firstTSC_theta_cont H continuous_const (firstTSC_theta_cont_right H _))
    (firstTSC_theta_cont H continuous_const (firstTSC_theta_cont_right H _)) (x := b + t)
    (by simp only [hΘ, firstTSC_theta_shift2]; linarith)
  obtain ⟨N, k', hN, hk', hbN⟩ := firstTSC_approx H (b + t) hδ
  have l1 := hδ' _ hbN
  obtain ⟨R1, V1⟩ := firstTSC_val30 H 1 k le_rfl hk hx₀ hx₁
  obtain ⟨R2, V2⟩ := firstTSC_val30 H 1 k le_rfl hk hy₀ hy₁
  obtain ⟨R3, V3⟩ := firstTSC_val30 H N k' hN hk' hx₀ hx₁
  obtain ⟨R4, V4⟩ := firstTSC_val30 H N k' hN hk' hy₀ hy₁
  have ind := H.indep [x₀ + t, x₁ + t] [] [y₀' + t, y₁ + t] [] _ _ rfl R1 R2 R3 R4
  simp only [List.cons_append, List.nil_append] at ind
  rw [V1, V2, V3, V4, mul_lt_mul_iff_right₀ hs, mul_lt_mul_iff_right₀ hs] at ind
  have e1 : firstTSCe κ c 1 k = a + t := by rw [ht]; ring
  rw [e1, firstTSC_theta_shift2, firstTSC_theta_shift2] at ind
  exact lt_asymm l1 (ind.1 (by linarith))

/-- **Independence of the middle argument**: the order of `Θ x₀ (Θ a x₂)` and `Θ y₀ (Θ a y₂)`
does not depend on `a`; on realised triples by (T3a), for all reals by translation, a small
perturbation and continuity.

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `x₀`, `x₂`, `y₀`, `y₂`: the other arguments of the two sides (implicit)
* `a`, `b`: the two middle arguments (implicit)
* `h`: the inequality at `a`

The result is the inequality at `b`. -/
theorem firstTSC_transfer_mid (H : FirstTSCHyp Φ Rl κ c) {x₀ x₂ y₀ y₂ a b : ℝ}
    (h : firstTSCΘ Φ κ c x₀ (firstTSCΘ Φ κ c a x₂) <
      firstTSCΘ Φ κ c y₀ (firstTSCΘ Φ κ c a y₂)) :
    firstTSCΘ Φ κ c x₀ (firstTSCΘ Φ κ c b x₂) < firstTSCΘ Φ κ c y₀ (firstTSCΘ Φ κ c b y₂) := by
  set Θ := firstTSCΘ Φ κ c with hΘ
  have hs := firstTSC_s_pos H
  by_contra hb
  push Not at hb
  obtain ⟨y₀', hy₀', h'⟩ := firstTSC_dec H (g := fun _ => Θ a y₂) continuous_const h
  have hb' : Θ y₀' (Θ b y₂) < Θ x₀ (Θ b x₂) :=
    (firstTSC_theta_left H _ hy₀').trans_le hb
  obtain ⟨k, hk, hkm⟩ := firstTSC_lift (κ := κ) H.hc (x₂ - min (min x₀ y₀') (min a b))
  set t := firstTSCe κ c 1 k - x₂ with ht
  have m1 := min_le_left (min x₀ y₀') (min a b)
  have m2 := min_le_right (min x₀ y₀') (min a b)
  have hx₀ : 0 ≤ x₀ + t := by linarith [min_le_left x₀ y₀']
  have hy₀ : 0 ≤ y₀' + t := by linarith [min_le_right x₀ y₀']
  have ha : 0 ≤ a + t := by linarith [min_le_left a b]
  have hb0 : 0 ≤ b + t := by linarith [min_le_right a b]
  have e1 : firstTSCe κ c 1 k = x₂ + t := by rw [ht]; ring
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := firstTSC_open_lt (F₁ := fun _ => Θ (x₀ + t) (Θ (a + t) (x₂ + t)))
    (F₂ := fun u => Θ (y₀' + t) (Θ (a + t) u)) continuous_const
    (firstTSC_theta_cont H continuous_const (firstTSC_theta_cont_right H _)) (x := y₂ + t)
    (by simp only [hΘ, firstTSC_theta_shift2]; linarith)
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := firstTSC_open_lt (F₁ := fun u => Θ (y₀' + t) (Θ (b + t) u))
    (F₂ := fun _ => Θ (x₀ + t) (Θ (b + t) (x₂ + t)))
    (firstTSC_theta_cont H continuous_const (firstTSC_theta_cont_right H _)) continuous_const
    (x := y₂ + t) (by simp only [hΘ, firstTSC_theta_shift2]; linarith)
  obtain ⟨N, k', hN, hk', hyN⟩ := firstTSC_approx H (y₂ + t) (lt_min hδ₁ hδ₂)
  have l1 := hδ₁' _ (hyN.trans_le (min_le_left _ _))
  have l2 := hδ₂' _ (hyN.trans_le (min_le_right _ _))
  obtain ⟨R1, V1⟩ := firstTSC_val30 H 1 k le_rfl hk hx₀ ha
  obtain ⟨R2, V2⟩ := firstTSC_val30 H N k' hN hk' hy₀ ha
  obtain ⟨R3, V3⟩ := firstTSC_val30 H 1 k le_rfl hk hx₀ hb0
  obtain ⟨R4, V4⟩ := firstTSC_val30 H N k' hN hk' hy₀ hb0
  have ind := H.indep [x₀ + t] [firstTSCe κ c 1 k] [y₀' + t] [firstTSCe κ c N k'] _ _ rfl
    R1 R2 R3 R4
  simp only [List.cons_append, List.nil_append] at ind
  rw [V1, V2, V3, V4, mul_lt_mul_iff_right₀ hs, mul_lt_mul_iff_right₀ hs, e1] at ind
  exact lt_asymm l2 (ind.1 l1)

/-- **Independence across lengths**: the order of `Θ x z` (a pair) and `Θ x' (Θ z y)` (a triple)
does not depend on the common entry `z`; by (T3a) for sequences of different lengths, then
for all reals as in `firstTSC_transfer_last`.

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `x`, `x'`, `y`: the other arguments (implicit)
* `z`, `z'`: the two common entries (implicit)
* `h`: the inequality at `z`

The result is the inequality at `z'`. -/
theorem firstTSC_transfer_cross (H : FirstTSCHyp Φ Rl κ c) {x x' y z z' : ℝ}
    (h : firstTSCΘ Φ κ c x z < firstTSCΘ Φ κ c x' (firstTSCΘ Φ κ c z y)) :
    firstTSCΘ Φ κ c x z' < firstTSCΘ Φ κ c x' (firstTSCΘ Φ κ c z' y) := by
  set Θ := firstTSCΘ Φ κ c with hΘ
  have hs := firstTSC_s_pos H
  by_contra hb
  push Not at hb
  obtain ⟨x'', hx'', h'⟩ := firstTSC_dec H (g := fun _ => Θ z y) continuous_const h
  have hb' : Θ x'' (Θ z' y) < Θ x z' := (firstTSC_theta_left H _ hx'').trans_le hb
  obtain ⟨k, hk, hkm⟩ := firstTSC_lift (κ := κ) H.hc (y - min (min x x'') (min z z') + 1)
  set t := firstTSCe κ c 1 k - y with ht
  have m1 := min_le_left (min x x'') (min z z')
  have m2 := min_le_right (min x x'') (min z z')
  have hx : 0 ≤ x + t := by linarith [min_le_left x x'']
  have hx' : 0 ≤ x'' + t := by linarith [min_le_right x x'']
  have hz : 1 ≤ z + t := by linarith [min_le_left z z']
  have hz' : 1 ≤ z' + t := by linarith [min_le_right z z']
  have e1 : firstTSCe κ c 1 k = y + t := by rw [ht]; ring
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := firstTSC_open_lt (F₁ := fun u => Θ (x + t) u)
    (F₂ := fun u => Θ (x'' + t) (Θ u (y + t))) (firstTSC_theta_cont_right H _)
    (firstTSC_theta_cont H continuous_const (firstTSC_theta_cont H continuous_id
      continuous_const)) (x := z + t)
    (by simp only [hΘ, firstTSC_theta_shift]; linarith)
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := firstTSC_open_lt (F₁ := fun u => Θ (x'' + t) (Θ u (y + t)))
    (F₂ := fun u => Θ (x + t) u)
    (firstTSC_theta_cont H continuous_const (firstTSC_theta_cont H continuous_id
      continuous_const)) (firstTSC_theta_cont_right H _) (x := z' + t)
    (by simp only [hΘ, firstTSC_theta_shift]; linarith)
  obtain ⟨N, k₁, hN, hk₁, hzN⟩ := firstTSC_approx H (z + t) (lt_min hδ₁ one_pos)
  obtain ⟨N', k₂, hN', hk₂, hzN'⟩ := firstTSC_approx H (z' + t) (lt_min hδ₂ one_pos)
  have l1 := hδ₁' _ (hzN.trans_le (min_le_left _ _))
  have l2 := hδ₂' _ (hzN'.trans_le (min_le_left _ _))
  have hZ : 0 ≤ firstTSCe κ c N k₁ := by
    have := (abs_lt.1 (hzN.trans_le (min_le_right _ _))).1; linarith
  have hZ' : 0 ≤ firstTSCe κ c N' k₂ := by
    have := (abs_lt.1 (hzN'.trans_le (min_le_right _ _))).1; linarith
  obtain ⟨R1, V1⟩ := firstTSC_pair0 H N k₁ hN hk₁ hx
  obtain ⟨R2, V2⟩ := firstTSC_val30 H 1 k le_rfl hk hx' hZ
  obtain ⟨R3, V3⟩ := firstTSC_pair0 H N' k₂ hN' hk₂ hx
  obtain ⟨R4, V4⟩ := firstTSC_val30 H 1 k le_rfl hk hx' hZ'
  have ind := H.indep [x + t] [] [x'' + t] [firstTSCe κ c 1 k] _ _ rfl R1 R2 R3 R4
  simp only [List.cons_append, List.nil_append] at ind
  rw [V1, V2, V3, V4, mul_lt_mul_iff_right₀ hs, mul_lt_mul_iff_right₀ hs, e1] at ind
  exact lt_asymm l2 (ind.1 l1)

/-! ### An additive representation of the order of `Θ` (Q1) -/

/-- **An additive representation of the order of `Θ`** (step (3) of the note's Section 6.3): Q1
for the function `G x = Θ x₀ (Θ x₁ x₂)` of three reals, whose coordinates are independent
(`firstTSC_transfer_last`, `firstTSC_transfer_mid`, and the first as `Θ x₀` is strictly
increasing), read at `x₀ = 0`.

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `hQ1`: the named hypothesis Q1 (`QuasiArithRepSeq`)

The result is the existence of continuous strictly increasing `f₁`, `f₂` with
`Θ x₁ x₂ < Θ y₁ y₂ ↔ f₁ x₁ + f₂ x₂ < f₁ y₁ + f₂ y₂`. -/
theorem firstTSC_additive (H : FirstTSCHyp Φ Rl κ c) (hQ1 : QuasiArithRepSeq) :
    ∃ f₁ f₂ : ℝ → ℝ, Continuous f₁ ∧ StrictMono f₁ ∧ Continuous f₂ ∧ StrictMono f₂ ∧
      ∀ x₁ x₂ y₁ y₂ : ℝ, firstTSCΘ Φ κ c x₁ x₂ < firstTSCΘ Φ κ c y₁ y₂ ↔
        f₁ x₁ + f₂ x₂ < f₁ y₁ + f₂ y₂ := by
  set Θ := firstTSCΘ Φ κ c with hΘ
  set G : (Fin 3 → ℝ) → ℝ := fun x => Θ (x 0) (Θ (x 1) (x 2)) with hG
  have hGc : Continuous G := firstTSC_theta_cont H (continuous_apply 0)
    (firstTSC_theta_cont H (continuous_apply 1) (continuous_apply 2))
  obtain ⟨f, F, hf, -, hFm, hrep⟩ := hQ1 3 le_rfl univ ordConnected_univ G hGc.continuousOn
    (fun i x a b _ _ _ hab => by
      fin_cases i <;> simp [G]
      · exact firstTSC_theta_left H _ hab
      · exact firstTSC_theta_right H _ (firstTSC_theta_left H _ hab)
      · exact firstTSC_theta_right H _ (firstTSC_theta_right H _ hab))
    (fun i x y a b _ _ _ _ => by
      fin_cases i <;> simp [G]
      · exact ((firstTSC_theta_right H a).lt_iff_lt).trans
          ((firstTSC_theta_right H b).lt_iff_lt).symm
      · exact ⟨firstTSC_transfer_mid H, firstTSC_transfer_mid H⟩
      · exact ⟨firstTSC_transfer_last H, firstTSC_transfer_last H⟩)
  refine ⟨f 1, f 2, continuousOn_univ.1 (hf 1).1, strictMonoOn_univ.1 (hf 1).2,
    continuousOn_univ.1 (hf 2).1, strictMonoOn_univ.1 (hf 2).2, fun x₁ x₂ y₁ y₂ => ?_⟩
  have hx := hrep ![0, x₁, x₂] (fun _ => mem_univ _)
  have hy := hrep ![0, y₁, y₂] (fun _ => mem_univ _)
  simp only [G, Fin.sum_univ_three] at hx hy
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hx hy
  rw [← (firstTSC_theta_right H 0).lt_iff_lt, ← hΘ, hx, hy,
    hFm.lt_iff_lt ⟨![0, x₁, x₂], fun _ => mem_univ _, by simp [Fin.sum_univ_three]⟩
      ⟨![0, y₁, y₂], fun _ => mem_univ _, by simp [Fin.sum_univ_three]⟩]
  constructor <;> intro h <;> linarith

/-! ### Uniqueness of an additive representation -/

/-- **Uniqueness of an additive representation** (U4, `jensen_pairs_unique`): if every equation
`f₁ x₁ + f₂ x₂ = f₁ y₁ + f₂ y₂` gives `g₁ x₁ + g₂ x₂ = g₁ y₁ + g₂ y₂`, then `g₁` is affine in
`f₁` on `[0, ∞)`.

* `f₁`, `f₂`: the first representation (implicit)
* `g₁`, `g₂`: the second (implicit)
* `hf₁`, `hf₁m`: `f₁` is continuous and strictly increasing
* `hf₂`, `hf₂m`: `f₂` is continuous and strictly increasing
* `hg₁`: `g₁` is continuous
* `hrel`: the equations of `f₁, f₂` give those of `g₁, g₂`

The result is the existence of `A` and `B` with `g₁ x = A f₁ x + B` for every `x ≥ 0`. -/
theorem firstTSC_unique {f₁ f₂ g₁ g₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₁m : StrictMono f₁)
    (hf₂ : Continuous f₂) (hf₂m : StrictMono f₂) (hg₁ : Continuous g₁)
    (hrel : ∀ x₁ x₂ y₁ y₂ : ℝ, f₁ x₁ + f₂ x₂ = f₁ y₁ + f₂ y₂ →
      g₁ x₁ + g₂ x₂ = g₁ y₁ + g₂ y₂) :
    ∃ A B : ℝ, ∀ x, 0 ≤ x → g₁ x = A * f₁ x + B := by
  set ℓ := f₂ 1 - f₂ 0 with hℓ
  have hℓ0 : 0 < ℓ := sub_pos.2 (hf₂m zero_lt_one)
  -- equal differences of `f₁` up to `ℓ` give equal differences of `g₁`
  have step1 : ∀ z z' u u' : ℝ, f₁ z' - f₁ z = f₁ u' - f₁ u → 0 ≤ f₁ z' - f₁ z →
      f₁ z' - f₁ z ≤ ℓ → g₁ z' - g₁ z = g₁ u' - g₁ u := by
    intro z z' u u' he h0 hl
    obtain ⟨w, -, hw⟩ := intermediate_value_Icc zero_le_one hf₂.continuousOn
      (show f₂ 0 + (f₁ z' - f₁ z) ∈ Icc (f₂ 0) (f₂ 1) from ⟨by linarith, by linarith⟩)
    have e1 := hrel z' 0 z w (by linarith)
    have e2 := hrel u' 0 u w (by linarith)
    linarith
  have step2 : ∀ m : ℕ, ∀ z z' u u' : ℝ, f₁ z' - f₁ z = f₁ u' - f₁ u → 0 ≤ f₁ z' - f₁ z →
      f₁ z' - f₁ z ≤ (m + 1) * ℓ → g₁ z' - g₁ z = g₁ u' - g₁ u := by
    intro m
    induction m with
    | zero => intro z z' u u' he h0 hl; exact step1 z z' u u' he h0 (by simpa using hl)
    | succ m ih =>
      intro z z' u u' he h0 hl
      by_cases hm : f₁ z' - f₁ z ≤ (m + 1) * ℓ
      · exact ih z z' u u' he h0 hm
      push Not at hm
      have hm0 : (0 : ℝ) ≤ m * ℓ := mul_nonneg (Nat.cast_nonneg m) hℓ0.le
      have hzz : z ≤ z' := hf₁m.le_iff_le.1 (by linarith)
      have huu : u ≤ u' := hf₁m.le_iff_le.1 (by linarith)
      obtain ⟨p, hp, hfp⟩ := intermediate_value_Icc hzz hf₁.continuousOn
        (show f₁ z + (f₁ z' - f₁ z - ℓ) ∈ Icc (f₁ z) (f₁ z') from ⟨by linarith, by linarith⟩)
      obtain ⟨q, hq, hfq⟩ := intermediate_value_Icc huu hf₁.continuousOn
        (show f₁ u + (f₁ z' - f₁ z - ℓ) ∈ Icc (f₁ u) (f₁ u') from ⟨by linarith, by linarith⟩)
      have e1 := ih z p u q (by linarith) (by linarith) (by push_cast at hl ⊢; linarith)
      have e2 := step1 p z' q u' (by linarith) (by linarith) (by linarith)
      linarith
  have step3 : ∀ z z' u u' : ℝ, f₁ z' - f₁ z = f₁ u' - f₁ u → 0 ≤ f₁ z' - f₁ z →
      g₁ z' - g₁ z = g₁ u' - g₁ u := by
    intro z z' u u' he h0
    obtain ⟨m, hm⟩ := exists_nat_ge ((f₁ z' - f₁ z) / ℓ)
    rw [div_le_iff₀ hℓ0] at hm
    exact step2 m z z' u u' he h0 (by nlinarith)
  -- Jensen pairs, then `U4` on every `[0, γ₀]`
  set A := (g₁ 1 - g₁ 0) / (f₁ 1 - f₁ 0) with hA
  have hf10 : 0 < f₁ 1 - f₁ 0 := sub_pos.2 (hf₁m zero_lt_one)
  refine ⟨A, g₁ 0 - A * f₁ 0, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := jensen_pairs_unique (f := fun x => f₁ x - f₁ 0) (g := fun x => g₁ x - g₁ 0)
    (γ₀ := max x 1) (hf₁.sub continuous_const).continuousOn
    (fun u _ v _ huv => by simp only; linarith [hf₁m huv]) (by simp)
    (hg₁.sub continuous_const).continuousOn (by simp) (fun u _ v _ w _ h => by
      rcases le_total (f₁ u) (f₁ w) with huw | huw
      · have := step3 u w w v (by linarith) (by linarith); linarith
      · have := step3 w u v w (by linarith) (by linarith); linarith)
  have h1 := ha 1 ⟨zero_le_one, le_max_right _ _⟩
  have h2 := ha x ⟨hx, le_max_left _ _⟩
  have haA : a = A := by rw [hA, eq_div_iff hf10.ne']; linarith
  rw [haA] at h2
  linarith

/-! ### The shape of `Θ` -/

/-- **`x ↦ r e^(r x)` is strictly increasing** for `r ≠ 0`.

* `r`: the rate (implicit)
* `hr`: `r ≠ 0`
* `a`, `b`: the arguments (implicit)

The result is `a < b ↔ r e^(r a) < r e^(r b)`. -/
theorem firstTSC_rexp_lt {r : ℝ} (hr : r ≠ 0) {a b : ℝ} :
    a < b ↔ r * Real.exp (r * a) < r * Real.exp (r * b) := by
  rcases lt_or_gt_of_ne hr with h | h
  · constructor
    · intro hab
      have := Real.exp_lt_exp.2 (show r * b < r * a by nlinarith)
      nlinarith
    · intro h'
      by_contra hab
      push Not at hab
      have := Real.exp_le_exp.2 (show r * a ≤ r * b by nlinarith)
      nlinarith
  · constructor
    · intro hab
      have := Real.exp_lt_exp.2 (show r * a < r * b by nlinarith)
      nlinarith
    · intro h'
      by_contra hab
      push Not at hab
      have := Real.exp_le_exp.2 (show r * b ≤ r * a by nlinarith)
      nlinarith

/-- **`e^(r (log w / r)) = w`** for `r ≠ 0` and `w > 0`.

* `r`: the rate (implicit)
* `w`: the value (implicit)
* `hr`: `r ≠ 0`
* `hw`: `0 < w`

The result is that equation. -/
theorem firstTSC_exp_log {r w : ℝ} (hr : r ≠ 0) (hw : 0 < w) :
    Real.exp (r * (Real.log w / r)) = w := by
  rw [mul_div_cancel₀ _ hr, Real.exp_log hw]

/-- **`e^r ≠ 1`** for `r ≠ 0`.

* `r`: the rate (implicit)
* `hr`: `r ≠ 0`

The result is that inequality. -/
theorem firstTSC_exp_ne_one {r : ℝ} (hr : r ≠ 0) : Real.exp r ≠ 1 := fun h =>
  hr (Real.exp_eq_one_iff r |>.1 h)

/-- **The shape of `Θ`** (steps (4) and (5) of the note's Section 6.3): the translation property
of `Θ` and the uniqueness of the additive representation make each `fᵢ` affine or exponential
(`translation_affine_or_exp`, X2); the mixed cases contradict a nontrivial indifference, so
`e^(r Θ z v) = p e^(r z) + q e^(r v)` or `Θ z v = C + p z + q v` with `p + q = 1`.

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `hQ1`: the named hypothesis Q1 (`QuasiArithRepSeq`)

The result is that disjunction, with `r ≠ 0` and `p, q > 0`. -/
theorem firstTSC_shape (H : FirstTSCHyp Φ Rl κ c) (hQ1 : QuasiArithRepSeq) :
    (∃ r p q : ℝ, r ≠ 0 ∧ 0 < p ∧ 0 < q ∧ ∀ z v : ℝ,
      Real.exp (r * firstTSCΘ Φ κ c z v) = p * Real.exp (r * z) + q * Real.exp (r * v)) ∨
    (∃ C p q : ℝ, 0 < p ∧ 0 < q ∧ p + q = 1 ∧ ∀ z v : ℝ,
      firstTSCΘ Φ κ c z v = C + p * z + q * v) := by
  obtain ⟨f₁, f₂, hf₁, hf₁m, hf₂, hf₂m, hrep⟩ := firstTSC_additive H hQ1
  set Θ := firstTSCΘ Φ κ c with hΘ
  set ω₀ := firstTSCω Φ κ c 0 with hω₀
  have heq : ∀ x₁ x₂ y₁ y₂, f₁ x₁ + f₂ x₂ = f₁ y₁ + f₂ y₂ → Θ x₁ x₂ = Θ y₁ y₂ :=
    fun x₁ x₂ y₁ y₂ h => le_antisymm
      (not_lt.1 fun h' => by have := (hrep _ _ _ _).1 h'; linarith)
      (not_lt.1 fun h' => by have := (hrep _ _ _ _).1 h'; linarith)
  have heq' : ∀ x₁ x₂ y₁ y₂, Θ x₁ x₂ = Θ y₁ y₂ → f₁ x₁ + f₂ x₂ = f₁ y₁ + f₂ y₂ :=
    fun x₁ x₂ y₁ y₂ h => le_antisymm
      (not_lt.1 fun h' => by have := (hrep _ _ _ _).2 h'; linarith)
      (not_lt.1 fun h' => by have := (hrep _ _ _ _).2 h'; linarith)
  have htr : ∀ t x₁ x₂ y₁ y₂, f₁ x₁ + f₂ x₂ = f₁ y₁ + f₂ y₂ →
      f₁ (x₁ + t) + f₂ (x₂ + t) = f₁ (y₁ + t) + f₂ (y₂ + t) := fun t x₁ x₂ y₁ y₂ h =>
    heq' _ _ _ _ (by rw [hΘ, firstTSC_theta_shift, firstTSC_theta_shift, ← hΘ,
      heq _ _ _ _ h])
  have hu₁ : ∀ t, ∃ A B : ℝ, ∀ x, 0 ≤ x → f₁ (x + t) = A * f₁ x + B := fun t =>
    firstTSC_unique (g₁ := fun x => f₁ (x + t)) (g₂ := fun x => f₂ (x + t)) hf₁ hf₁m hf₂ hf₂m
      (by fun_prop) (htr t)
  have hu₂ : ∀ t, ∃ A B : ℝ, ∀ x, 0 ≤ x → f₂ (x + t) = A * f₂ x + B := fun t =>
    firstTSC_unique (g₁ := fun x => f₂ (x + t)) (g₂ := fun x => f₁ (x + t)) hf₂ hf₂m hf₁ hf₁m
      (by fun_prop) (fun x₁ x₂ y₁ y₂ h => by
        have := htr t x₂ x₁ y₂ y₁ (by linarith); linarith)
  choose A₁ B₁ hAB₁ using hu₁
  choose A₂ B₂ hAB₂ using hu₂
  have T₁ := translation_affine_or_exp (f := f₁) (A := A₁) (B := B₁) hf₁.continuousOn
    (hf₁m.strictMonoOn _) (fun y hy t _ => hAB₁ t y hy)
  have T₂ := translation_affine_or_exp (f := f₂) (A := A₂) (B := B₂) hf₂.continuousOn
    (hf₂m.strictMonoOn _) (fun y hy t _ => hAB₂ t y hy)
  -- the diagonal point
  have hdiag : ∀ x₁ x₂, ∃ M, min x₁ x₂ ≤ M ∧ Θ x₁ x₂ = M + ω₀ ∧
      f₁ M + f₂ M = f₁ x₁ + f₂ x₂ := by
    intro x₁ x₂
    obtain ⟨M, hM, hfM⟩ := intermediate_value_Icc min_le_max (hf₁.add hf₂).continuousOn
      (show f₁ x₁ + f₂ x₂ ∈ Icc ((f₁ + f₂) (min x₁ x₂)) ((f₁ + f₂) (max x₁ x₂)) from
        ⟨by simp only [Pi.add_apply]; linarith [hf₁m.monotone (min_le_left x₁ x₂),
            hf₂m.monotone (min_le_right x₁ x₂)],
          by simp only [Pi.add_apply]; linarith [hf₁m.monotone (le_max_left x₁ x₂),
            hf₂m.monotone (le_max_right x₁ x₂)]⟩)
    simp only [Pi.add_apply] at hfM
    refine ⟨M, hM.1, ?_, hfM⟩
    rw [heq x₁ x₂ M M hfM.symm, hΘ, firstTSC_theta_def, sub_self]
  -- a nontrivial indifference
  obtain ⟨h, y₂, hh, hy₂, hind⟩ : ∃ h y₂ : ℝ, 0 < h ∧ 0 < y₂ ∧
      ∀ t, f₁ (h + t) + f₂ t = f₁ t + f₂ (y₂ + t) := by
    have hm₁ : 0 < f₁ 1 - f₁ 0 := sub_pos.2 (hf₁m zero_lt_one)
    have hℓ : 0 < f₂ 1 - f₂ 0 := sub_pos.2 (hf₂m zero_lt_one)
    rcases le_total (f₁ 1 - f₁ 0) (f₂ 1 - f₂ 0) with hle | hle
    · obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc zero_le_one hf₂.continuousOn
        (show f₂ 0 + (f₁ 1 - f₁ 0) ∈ Icc (f₂ 0) (f₂ 1) from ⟨by linarith, by linarith⟩)
      have hw0 : 0 < w := lt_of_le_of_ne hw.1 (by rintro rfl; linarith)
      refine ⟨1, w, one_pos, hw0, fun t => ?_⟩
      have := htr t 1 0 0 w (by linarith)
      simpa only [zero_add] using this
    · obtain ⟨u, hu, hfu⟩ := intermediate_value_Icc zero_le_one hf₁.continuousOn
        (show f₁ 0 + (f₂ 1 - f₂ 0) ∈ Icc (f₁ 0) (f₁ 1) from ⟨by linarith, by linarith⟩)
      have hu0 : 0 < u := lt_of_le_of_ne hu.1 (by rintro rfl; linarith)
      refine ⟨u, 1, hu0, one_pos, fun t => ?_⟩
      have := htr t u 0 0 1 (by linarith)
      simpa only [zero_add] using this
  have i0 := hind 0
  have i1 := hind 1
  simp only [add_zero] at i0
  -- translating to nonnegative arguments
  have hpos : ∀ z v : ℝ, 0 ≤ z + (|z| + |v|) ∧ 0 ≤ v + (|z| + |v|) := fun z v =>
    ⟨by linarith [neg_abs_le z, abs_nonneg v], by linarith [neg_abs_le v, abs_nonneg z]⟩
  have hback : ∀ z v : ℝ, Θ z v = Θ (z + (|z| + |v|)) (v + (|z| + |v|)) - (|z| + |v|) :=
    fun z v => by rw [hΘ, firstTSC_theta_shift]; ring
  rcases T₁ with ⟨a₁, b₁, ha₁, hf₁e⟩ | ⟨a₁, r₁, b₁, ha₁, hf₁e⟩ <;>
    rcases T₂ with ⟨a₂, b₂, ha₂, hf₂e⟩ | ⟨a₂, r₂, b₂, ha₂, hf₂e⟩
  · -- both affine
    right
    refine ⟨ω₀, a₁ / (a₁ + a₂), a₂ / (a₁ + a₂), by positivity, by positivity, by
      field_simp, fun z v => ?_⟩
    obtain ⟨hz, hv⟩ := hpos z v
    obtain ⟨M, hM, hΘM, hfM⟩ := hdiag (z + (|z| + |v|)) (v + (|z| + |v|))
    have hM0 : 0 ≤ M := (le_min hz hv).trans hM
    rw [hf₁e M hM0, hf₂e M hM0, hf₁e _ hz, hf₂e _ hv] at hfM
    rw [hback, hΘM]
    have hM' : M = (a₁ * (z + (|z| + |v|)) + a₂ * (v + (|z| + |v|))) / (a₁ + a₂) := by
      field_simp; linarith
    rw [hM']
    field_simp
    ring
  · -- affine and exponential
    exfalso
    have hr₂ : r₂ ≠ 0 := by rintro rfl; simp at ha₂
    have ha₂' : a₂ ≠ 0 := by rintro rfl; simp at ha₂
    rw [hf₁e _ hh.le, hf₂e _ le_rfl, hf₁e _ le_rfl, hf₂e _ hy₂.le] at i0
    rw [hf₁e _ (by linarith), hf₂e _ zero_le_one, hf₁e _ zero_le_one,
      hf₂e _ (by linarith)] at i1
    simp only [mul_add, Real.exp_add, mul_one, mul_zero, Real.exp_zero] at i0 i1
    have : a₂ * (Real.exp r₂ - 1) * (1 - Real.exp (r₂ * y₂)) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact ha₂' h2
      · exact firstTSC_exp_ne_one hr₂ (by linarith)
    · exact firstTSC_exp_ne_one (mul_ne_zero hr₂ hy₂.ne') (by linarith)
  · -- exponential and affine
    exfalso
    have hr₁ : r₁ ≠ 0 := by rintro rfl; simp at ha₁
    have ha₁' : a₁ ≠ 0 := by rintro rfl; simp at ha₁
    rw [hf₁e _ hh.le, hf₂e _ le_rfl, hf₁e _ le_rfl, hf₂e _ hy₂.le] at i0
    rw [hf₁e _ (by linarith), hf₂e _ zero_le_one, hf₁e _ zero_le_one,
      hf₂e _ (by linarith)] at i1
    simp only [mul_add, Real.exp_add, mul_one, mul_zero, Real.exp_zero] at i0 i1
    have : a₁ * (Real.exp r₁ - 1) * (Real.exp (r₁ * h) - 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact ha₁' h2
      · exact firstTSC_exp_ne_one hr₁ (by linarith)
    · exact firstTSC_exp_ne_one (mul_ne_zero hr₁ hh.ne') (by linarith)
  · -- both exponential
    left
    have hr₁ : r₁ ≠ 0 := by rintro rfl; simp at ha₁
    have ha₁' : a₁ ≠ 0 := by rintro rfl; simp at ha₁
    have hr₂ : r₂ ≠ 0 := by rintro rfl; simp at ha₂
    rw [hf₁e _ hh.le, hf₂e _ le_rfl, hf₁e _ le_rfl, hf₂e _ hy₂.le] at i0
    rw [hf₁e _ (by linarith), hf₂e _ zero_le_one, hf₁e _ zero_le_one,
      hf₂e _ (by linarith)] at i1
    simp only [mul_add, Real.exp_add, mul_one, mul_zero, Real.exp_zero] at i0 i1
    have hX : a₁ * (Real.exp (r₁ * h) - 1) ≠ 0 :=
      mul_ne_zero ha₁' (sub_ne_zero.2 (firstTSC_exp_ne_one (mul_ne_zero hr₁ hh.ne')))
    have hX0 : a₁ * (Real.exp (r₁ * h) - 1) = a₂ * (Real.exp (r₂ * y₂) - 1) := by linarith
    have hX1 : a₁ * (Real.exp (r₁ * h) - 1) * Real.exp r₁ =
        a₂ * (Real.exp (r₂ * y₂) - 1) * Real.exp r₂ := by linarith
    rw [← hX0] at hX1
    have hr : r₁ = r₂ := Real.exp_injective (mul_left_cancel₀ hX hX1)
    subst hr
    have hpq : 0 < a₁ * r₁ + a₂ * r₁ := by linarith
    have ha : a₁ + a₂ ≠ 0 := fun h0 => by
      have : a₁ * r₁ + a₂ * r₁ = (a₁ + a₂) * r₁ := by ring
      rw [this, h0, zero_mul] at hpq; exact lt_irrefl _ hpq
    have hp : 0 < a₁ / (a₁ + a₂) := by
      rw [show a₁ / (a₁ + a₂) = (a₁ * r₁) / (a₁ * r₁ + a₂ * r₁) by field_simp]
      exact div_pos ha₁ hpq
    have hq : 0 < a₂ / (a₁ + a₂) := by
      rw [show a₂ / (a₁ + a₂) = (a₂ * r₁) / (a₁ * r₁ + a₂ * r₁) by field_simp]
      exact div_pos ha₂ hpq
    refine ⟨r₁, Real.exp (r₁ * ω₀) * (a₁ / (a₁ + a₂)),
      Real.exp (r₁ * ω₀) * (a₂ / (a₁ + a₂)), hr₁, by positivity, by positivity,
      fun z v => ?_⟩
    obtain ⟨hz, hv⟩ := hpos z v
    set t := |z| + |v|
    obtain ⟨M, hM, hΘM, hfM⟩ := hdiag (z + t) (v + t)
    have hM0 : 0 ≤ M := (le_min hz hv).trans hM
    rw [hf₁e M hM0, hf₂e M hM0, hf₁e _ hz, hf₂e _ hv, show r₁ * (z + t) = r₁ * z + r₁ * t by ring,
      show r₁ * (v + t) = r₁ * v + r₁ * t by ring, Real.exp_add, Real.exp_add] at hfM
    have hu : Real.exp (r₁ * M) = Real.exp (r₁ * t) *
        (a₁ * Real.exp (r₁ * z) + a₂ * Real.exp (r₁ * v)) / (a₁ + a₂) := by
      field_simp; linarith
    rw [hback, hΘM, show r₁ * (M + ω₀ - t) = r₁ * M + r₁ * ω₀ - r₁ * t by ring, Real.exp_sub,
      Real.exp_add, hu]
    field_simp

/-! ### The analytic core -/

/-- **The analytic core** (steps (6) and (7) of the note's Section 6.3): `Φ = s · firstTCE γ η` on
the realised sequences, with `s > 0`, `0 < γ < 1` and `η ≠ 0`. The comparison of a pair with a
triple (`firstTSC_transfer_cross`) excludes the affine shape and gives `p = 1` in the
exponential one; (T6) gives `γ = q < 1`, and `η = −r / log 2`; the cons law gives all lengths by
induction.

* `Φ`, `Rl`, `κ`, `c`: the function, the set of realised sequences and the coefficients of
  the core (implicit)
* `H`: the hypotheses of the core (`FirstTSCHyp`)
* `hQ1`: the named hypothesis Q1 (`QuasiArithRepSeq`)

The result is the existence of `s`, `γ` and `η` with those bounds and
`Φ xs = s · firstTCE γ η xs` for every realised `xs`. -/
theorem firstTSC_core (H : FirstTSCHyp Φ Rl κ c) (hQ1 : QuasiArithRepSeq) :
    ∃ s γ η : ℝ, 0 < s ∧ 0 < γ ∧ γ < 1 ∧ η ≠ 0 ∧
      ∀ xs, Rl xs → Φ xs = s * firstTCE γ η xs := by
  have hs := firstTSC_s_pos H
  have hcross : ∀ x x' y z z' : ℝ,
      firstTSCΘ Φ κ c x z < firstTSCΘ Φ κ c x' (firstTSCΘ Φ κ c z y) ↔
        firstTSCΘ Φ κ c x z' < firstTSCΘ Φ κ c x' (firstTSCΘ Φ κ c z' y) :=
    fun _ _ _ _ _ => ⟨firstTSC_transfer_cross H, firstTSC_transfer_cross H⟩
  rcases firstTSC_shape H hQ1 with ⟨r, p, q, hr, hp, hq, hE⟩ | ⟨C, p, q, hp, hq, hpq, hA⟩
  swap
  · -- the affine shape contradicts the cross-length condition
    exfalso
    obtain rfl : p = 1 - q := by linarith
    set w := C / q
    have hqw : q * w = C := mul_div_cancel₀ C hq.ne'
    have hc := hcross 0 0 0 (w - 1) (w + 1)
    simp only [hA, ← hqw] at hc
    have hq2 := mul_pos hq hq
    have a1 : q * w + (1 - q) * 0 + q * (w - 1) <
        q * w + (1 - q) * 0 + q * (q * w + (1 - q) * (w - 1) + q * 0) := by nlinarith
    have a2 := hc.1 a1
    nlinarith
  have hlt : ∀ a b : ℝ, a < b ↔ r * Real.exp (r * a) < r * Real.exp (r * b) :=
    fun a b => firstTSC_rexp_lt hr
  -- `p = 1`, from the cross-length condition
  have hp1 : p = 1 := by
    by_contra hp1
    have hd : r * (1 - p) ≠ 0 := mul_ne_zero hr (sub_ne_zero.2 (Ne.symm hp1))
    have key : ∀ x z : ℝ, Real.exp (r * x) = 1 + q ^ 2 →
        (firstTSCΘ Φ κ c x z < firstTSCΘ Φ κ c 0 (firstTSCΘ Φ κ c z 0) ↔
          0 < r * (1 - p) * (q * (q - Real.exp (r * z)))) := by
      intro x z hx
      rw [hlt]
      simp only [hE, hx, mul_zero, Real.exp_zero]
      constructor <;> intro h <;> linarith
    have hx := firstTSC_exp_log hr (show 0 < 1 + q ^ 2 by positivity)
    have h1 := key _ (Real.log (q / 2) / r) hx
    have h2 := key _ (Real.log (2 * q) / r) hx
    rw [firstTSC_exp_log hr (by positivity)] at h1 h2
    have hc := hcross (Real.log (1 + q ^ 2) / r) 0 0 (Real.log (q / 2) / r)
      (Real.log (2 * q) / r)
    have hq2 := pow_pos hq 2
    rcases lt_or_gt_of_ne hd with hd | hd
    · have a2 := h2.2 (by nlinarith [mul_neg_of_neg_of_pos hd hq2])
      have := h1.1 (hc.2 a2)
      nlinarith [mul_neg_of_neg_of_pos hd hq2]
    · have a1 := h1.2 (by nlinarith [mul_pos hd hq2])
      have := h2.1 (hc.1 a1)
      nlinarith [mul_pos hd hq2]
  subst hp1
  -- `q < 1`, from impatience
  have hq1 : q < 1 := by
    have he : firstTSCe κ c 1 1 = 0 := by simp [firstTSCe]
    obtain ⟨R1, V1⟩ := firstTSC_val30 H 1 1 le_rfl le_rfl (le_refl (0 : ℝ)) zero_le_one
    obtain ⟨R2, V2⟩ := firstTSC_val30 H 1 1 le_rfl le_rfl zero_le_one (le_refl (0 : ℝ))
    have himp := H.impat _ 0 1 one_pos R1 R2
    rw [V1, V2, mul_lt_mul_iff_right₀ hs, he, hlt] at himp
    simp only [hE, mul_zero, Real.exp_zero, mul_one, one_mul] at himp
    have h01 := (hlt 0 1).1 one_pos
    simp only [mul_zero, Real.exp_zero, mul_one] at h01
    by_contra hq1
    push Not at hq1
    nlinarith
  -- the certainty equivalent
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  set η := -r / Real.log 2 with hη_def
  have hη : η ≠ 0 := div_ne_zero (neg_ne_zero.2 hr) hl2
  have hE2 : ∀ x, Real.exp (r * x) = (2 : ℝ) ^ (-(η * x)) := fun x => by
    rw [Real.rpow_def_of_pos two_pos, hη_def]
    congr 1
    field_simp
  have hW : ∀ xs : List ℝ, xs ≠ [] → Real.exp (r * firstTCE q η xs) = firstTW q η xs :=
    fun xs hxs => by
      rw [hE2, firstTCE, show -(η * (-Real.logb 2 (firstTW q η xs) / η)) =
        Real.logb 2 (firstTW q η xs) by field_simp]
      exact Real.rpow_logb two_pos (by norm_num) (firstTW_pos hq η hxs)
  have hstep : ∀ (z : ℝ) (xs : List ℝ), xs ≠ [] →
      firstTSCΘ Φ κ c z (firstTCE q η xs) = firstTCE q η (z :: xs) := fun z xs hxs => by
    have e1 : Real.exp (r * firstTSCΘ Φ κ c z (firstTCE q η xs)) =
        Real.exp (r * firstTCE q η (z :: xs)) := by
      rw [hE, hW xs hxs, hW _ (List.cons_ne_nil _ _), firstTW_cons, hE2, one_mul]
    exact mul_left_cancel₀ hr (Real.exp_injective e1)
  refine ⟨firstTSCs Φ κ c, q, η, hs, hq, hq1, hη, fun xs => ?_⟩
  induction xs with
  | nil => intro h; exact absurd rfl (H.ne _ h)
  | cons z xs ih =>
    intro h
    by_cases hxs : xs = []
    · subst hxs
      rw [firstTSC_single_real H h, firstTCE_singleton _ hη]
    · rw [firstTSC_cons H h hxs, ih (H.tail z xs h hxs), mul_div_cancel_left₀ _ hs.ne',
        hstep z xs hxs]

end Core

end SafeAgents
