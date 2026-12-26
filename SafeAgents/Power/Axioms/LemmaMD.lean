import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SafeAgents.Axiomatics.Steps

/-!
# Lemma M, Lemma D and the shift lemma on the whole line

The steps on values of the first theorems on the SemiMarkov domain (`notes/phase-a-g-semimarkov.md`,
Section 2; step Y3 of its Section 6): statements on real functions, with Mathlib only, over ℝ.
No statement here speaks of models, capabilities or axioms.

* **Lemma M** `lemmaM` (Section 2.2): a continuous strictly increasing `H` on `[0, b]` with
  `H 0 = 0` and `H (q t) H b = H (q b) H t` is `H b (t / b)^ζ` with `ζ > 0`.
* **Lemma D** `lemmaD` (Section 2.3): `w (d + d') = w d + γ^d w d'` for `d, d' ≥ 0` gives
  `w d = w 1 [d]`, `[d] = (1 − γ^d) / (1 − γ)`; and its multiplicative part `lemmaD_mul`:
  `δ (d + d') = δ d δ d'` with `δ` positive and monotone gives `δ d = (δ 1)^d`, through
  `additive_monotoneOn_linear` (an additive function on `[0, ∞)` that is monotone there is
  linear).
* **The shift lemma on the whole line** `shift_linear_line` (Section 2.1): X1
  (`shift_linear`) for a function continuous on ℝ with the relation at every point.
-/

namespace SafeAgents
open Set

/-! ### An additive monotone function on the half-line is linear -/

/-- **An additive function on `[0, ∞)` that is monotone there is linear**: if
`G (x + y) = G x + G y` for `x, y ≥ 0` and `G` is monotone on `[0, ∞)`, then `G x = G 1 · x` for
`x ≥ 0`.  No continuity is asked: `G (m / n) = (m / n) G 1` for natural `m`, `n ≥ 1` by additivity,
and monotonicity squeezes `G x` between `(⌊n x⌋ / n) G 1` and `((⌊n x⌋ + 1) / n) G 1`.

* `x`: a number
* `G`: the real function (implicit)
* `hmono`: `G` is monotone on `[0, ∞)`
* `hadd`: `G (x + y) = G x + G y` for `x, y ≥ 0`

The result is `∀ x, 0 ≤ x → G x = G 1 * x`. -/
theorem additive_monotoneOn_linear {G : ℝ → ℝ} (hmono : MonotoneOn G (Ici 0))
    (hadd : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y → G (x + y) = G x + G y) :
    ∀ x, 0 ≤ x → G x = G 1 * x := by
  have h0 : G 0 = 0 := by have := hadd 0 le_rfl 0 le_rfl; simp at this; linarith
  -- multiples
  have hnat : ∀ (n : ℕ) (x : ℝ), 0 ≤ x → G (n * x) = n * G x := by
    intro n x hx
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have hnx : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx
      rw [Nat.cast_succ, add_mul, one_mul, hadd _ hnx _ hx, ih, add_mul, one_mul]
  -- fractions `m / n`
  have hfrac : ∀ (m n : ℕ), 0 < n → G (m / n) = m / n * G 1 := by
    intro m n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : G 1 = n * G (1 / n) := by
      rw [← hnat n _ (by positivity), mul_one_div_cancel hn'.ne']
    have h2 : G (m / n) = m * G (1 / n) := by
      rw [← hnat m _ (by positivity), mul_one_div]
    rw [h2, h1]; field_simp
  have hG1 : 0 ≤ G 1 := h0 ▸ hmono (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_le_one
  intro x hx
  -- the squeeze, for every `n ≥ 1`
  have hsq : ∀ n : ℕ, 0 < n → |G x - G 1 * x| ≤ G 1 / n := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    set m := ⌊(n : ℝ) * x⌋₊ with hm
    have hnx : 0 ≤ (n : ℝ) * x := mul_nonneg hn'.le hx
    have hlo : (m : ℝ) ≤ n * x := Nat.floor_le hnx
    have hhi : (n : ℝ) * x < m + 1 := Nat.lt_floor_add_one _
    have hlo' : (m : ℝ) / n ≤ x := by rw [div_le_iff₀ hn']; linarith
    have hhi' : x ≤ ((m + 1 : ℕ) : ℝ) / n := by
      rw [le_div_iff₀ hn']; push_cast; linarith
    have e1 := hmono (mem_Ici.2 (by positivity)) (mem_Ici.2 hx) hlo'
    have e2 := hmono (mem_Ici.2 hx) (mem_Ici.2 (by positivity)) hhi'
    rw [hfrac m n hn] at e1
    rw [hfrac (m + 1) n hn] at e2
    push_cast at e2
    have k1 : G 1 * ((m : ℝ) / n) ≥ G 1 * (x - 1 / n) := by
      apply mul_le_mul_of_nonneg_left _ hG1
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn']; linarith
    have k2 : G 1 * (((m : ℝ) + 1) / n) ≤ G 1 * (x + 1 / n) := by
      apply mul_le_mul_of_nonneg_left _ hG1
      rw [show x + 1 / (n : ℝ) = (n * x + 1) / n by field_simp,
        div_le_div_iff_of_pos_right hn']
      linarith
    rw [abs_le]
    constructor
    · have : G 1 * (x - 1 / n) = G 1 * x - G 1 / n := by ring
      nlinarith
    · have : G 1 * (x + 1 / n) = G 1 * x + G 1 / n := by ring
      nlinarith
  by_contra hne
  have hpos : 0 < |G x - G 1 * x| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (G 1 / |G x - G 1 * x|)
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp only [Nat.cast_zero] at hn
      exact absurd hn (not_lt.2 (div_nonneg hG1 hpos.le))
    · exact h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have := hsq n hn0
  rw [div_lt_iff₀ hpos] at hn
  rw [le_div_iff₀ hn'] at this
  linarith

/-! ### Lemma D -/

/-- **Lemma D, the merge of a wait** (`notes/phase-a-g-semimarkov.md`, Section 2.3): if
`w (d + d') = w d + γ^d w d'` for all `d, d' ≥ 0`, with `γ ≠ 1`, then `w d = w 1 [d]` with the time
weight `[d] = (1 − γ^d) / (1 − γ)`.  No regularity is needed: exchanging `d` and `1` gives
`w d (1 − γ) = w 1 (1 − γ^d)`.

* `d`: a number
* `w`: the weight of a wait of each duration (implicit)
* `γ`: the discount factor (implicit)
* `hγ`: `γ ≠ 1`
* `hw`: `w (d + d') = w d + γ^d w d'` for `d, d' ≥ 0` (real powers)

The result is `∀ d, 0 ≤ d → w d = w 1 * ((1 − γ^d) / (1 − γ))`. -/
theorem lemmaD {w : ℝ → ℝ} {γ : ℝ} (hγ : γ ≠ 1)
    (hw : ∀ d, 0 ≤ d → ∀ d', 0 ≤ d' → w (d + d') = w d + γ ^ d * w d') :
    ∀ d, 0 ≤ d → w d = w 1 * ((1 - γ ^ d) / (1 - γ)) := by
  intro d hd
  have e1 := hw d hd 1 zero_le_one
  have e2 := hw 1 zero_le_one d hd
  rw [add_comm 1 d, Real.rpow_one] at e2
  have hγ' : 1 - γ ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  rw [mul_div_assoc', eq_div_iff hγ']
  linarith

/-- **Lemma D, the multiplicative part** (`notes/phase-a-g-semimarkov.md`, Section 2.3): if
`δ (d + d') = δ d δ d'` for all `d, d' ≥ 0`, `δ` is positive and monotone (in either direction)
on `[0, ∞)`, then `δ d = (δ 1)^d`.  Its logarithm is additive and monotone there
(`additive_monotoneOn_linear`).

* `d`: a number
* `δ`: the factor of a wait of each duration (implicit)
* `hpos`: `δ d > 0` for `d ≥ 0`
* `hmono`: `δ` is monotone or antitone on `[0, ∞)`
* `hmul`: `δ (d + d') = δ d * δ d'` for `d, d' ≥ 0`

The result is `∀ d, 0 ≤ d → δ d = δ 1 ^ d` (a real power). -/
theorem lemmaD_mul {δ : ℝ → ℝ} (hpos : ∀ d, 0 ≤ d → 0 < δ d)
    (hmono : MonotoneOn δ (Ici 0) ∨ AntitoneOn δ (Ici 0))
    (hmul : ∀ d, 0 ≤ d → ∀ d', 0 ≤ d' → δ (d + d') = δ d * δ d') :
    ∀ d, 0 ≤ d → δ d = δ 1 ^ d := by
  have hadd : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y →
      Real.log (δ (x + y)) = Real.log (δ x) + Real.log (δ y) := fun x hx y hy => by
    rw [hmul x hx y hy, Real.log_mul (hpos x hx).ne' (hpos y hy).ne']
  have hlin : ∀ x, 0 ≤ x → Real.log (δ x) = Real.log (δ 1) * x := by
    rcases hmono with hm | hm
    · exact additive_monotoneOn_linear
        (fun x hx y hy hxy => Real.log_le_log (hpos x hx) (hm hx hy hxy)) hadd
    · have := additive_monotoneOn_linear (G := fun x => -Real.log (δ x))
        (fun x hx y hy hxy => neg_le_neg (Real.log_le_log (hpos y hy) (hm hx hy hxy)))
        (fun x hx y hy => by simp only [hadd x hx y hy]; ring)
      intro x hx
      have := this x hx
      linarith
  intro d hd
  rw [Real.rpow_def_of_pos (hpos 1 zero_le_one), ← hlin d hd, Real.exp_log (hpos d hd)]

/-! ### Lemma M -/

/-- **Lemma M, the multiplicative equation on an interval** (`notes/phase-a-g-semimarkov.md`,
Section 2.2): if `H` is continuous and strictly increasing on `[0, b]`, `b > 0`, `H 0 = 0`, and
`H (q t) H b = H (q b) H t` for `q ∈ [0, 1]` and `t ∈ [0, b]`, then `H t = H b (t / b)^ζ` on
`[0, b]` for some `ζ > 0`.  The proof of the note: `G x = ln (H (b e^{−x}) / H b)` is continuous
on `[0, ∞)`, `G 0 = 0` and `G (x + y) = G x + G y`, so it is linear (F3, `halfLine_affine`),
`G x = −ζ x`, with `ζ > 0` since `H` is strictly increasing.

* `H`: the real function (implicit)
* `b`: the right end of the interval (implicit)
* `hb`: `0 < b`
* `hc`: `H` is continuous on `[0, b]`
* `hm`: `H` is strictly increasing on `[0, b]`
* `h0`: `H 0 = 0`
* `hmul`: `H (q t) H b = H (q b) H t` for `q ∈ [0, 1]`, `t ∈ [0, b]`

The result is the existence of `ζ > 0` with `H t = H b * (t / b)^ζ` for every `t ∈ [0, b]`. -/
theorem lemmaM {H : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hc : ContinuousOn H (Icc 0 b))
    (hm : StrictMonoOn H (Icc 0 b)) (h0 : H 0 = 0)
    (hmul : ∀ q ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 b, H (q * t) * H b = H (q * b) * H t) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ t ∈ Icc 0 b, H t = H b * (t / b) ^ ζ := by
  have hb0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
  have hbb : b ∈ Icc 0 b := ⟨hb.le, le_rfl⟩
  -- `H` is positive on `(0, b]`
  have hpos : ∀ t ∈ Icc 0 b, 0 < t → 0 < H t := fun t ht ht0 => h0 ▸ hm hb0 ht ht0
  have hcb : 0 < H b := hpos b hbb hb
  -- the points `b e^{−x}`
  have hexp : ∀ x : ℝ, 0 ≤ x → b * Real.exp (-x) ∈ Icc 0 b := fun x hx =>
    ⟨by positivity, mul_le_of_le_one_right hb.le (Real.exp_le_one_iff.2 (by linarith))⟩
  have hexp0 : ∀ x : ℝ, 0 < b * Real.exp (-x) := fun x => by positivity
  set G : ℝ → ℝ := fun x => Real.log (H (b * Real.exp (-x)) / H b) with hG
  have hGc : ContinuousOn G (Ici 0) := by
    refine ContinuousOn.log ?_ fun x hx => (div_pos (hpos _ (hexp x hx) (hexp0 x)) hcb).ne'
    refine ContinuousOn.div_const ?_ _
    exact hc.comp (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
      fun x hx => hexp x hx
  have hGadd : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y → G (x + y) = G x + G y := by
    intro x hx y hy
    have hq : Real.exp (-x) ∈ Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
    have e := hmul _ hq _ (hexp y hy)
    have e' : H (b * Real.exp (-(x + y))) * H b = H (b * Real.exp (-x)) * H (b * Real.exp (-y)) :=
      by
        rw [show b * Real.exp (-(x + y)) = Real.exp (-x) * (b * Real.exp (-y)) by
          rw [neg_add, Real.exp_add]; ring, e, mul_comm (Real.exp (-x)) b]
    simp only [hG]
    rw [← Real.log_mul (div_pos (hpos _ (hexp x hx) (hexp0 x)) hcb).ne'
      (div_pos (hpos _ (hexp y hy) (hexp0 y)) hcb).ne']
    congr 1
    field_simp
    linarith [e']
  have hG0 : G 0 = 0 := by simp [hG, div_self hcb.ne']
  obtain ⟨a, c, hac⟩ := halfLine_affine (s₀ := 0) hGc fun t ht u hu v hv => by
    rw [hGadd u hu t ht.le, hGadd v hv t ht.le]; ring
  have hc0 : c = 0 := by have := hac 0 le_rfl; rw [hG0] at this; linarith
  subst hc0
  -- `a < 0`
  have hG1 : G 1 < 0 := by
    simp only [hG]
    refine Real.log_neg (div_pos (hpos _ (hexp 1 zero_le_one) (hexp0 1)) hcb) ?_
    rw [div_lt_one hcb]
    refine hm (hexp 1 zero_le_one) hbb ?_
    exact mul_lt_of_lt_one_right hb (Real.exp_lt_one_iff.2 (by norm_num))
  have ha : a < 0 := by have := hac 1 zero_le_one; linarith
  refine ⟨-a, by linarith, fun t ht => ?_⟩
  rcases eq_or_lt_of_le ht.1 with h | ht0
  · subst h
    rw [h0, zero_div, Real.zero_rpow (by linarith), mul_zero]
  · set x := Real.log (b / t) with hx
    have hbt : 0 < b / t := div_pos hb ht0
    have hx0 : 0 ≤ x := Real.log_nonneg ((one_le_div ht0).2 ht.2)
    have hbx : b * Real.exp (-x) = t := by
      rw [hx, Real.exp_neg, Real.exp_log hbt]; field_simp
    have e := hac x hx0
    simp only [hG, hbx, add_zero] at e
    have hHt : H t = H b * Real.exp (a * x) := by
      rw [← e, Real.exp_log (div_pos (hpos t ht ht0) hcb)]; field_simp
    rw [hHt, Real.rpow_def_of_pos (div_pos ht0 hb), hx, Real.log_div ht0.ne' hb.ne',
      Real.log_div hb.ne' ht0.ne']
    congr 2
    ring

/-! ### The shift lemma on the whole line -/

/-- **The shift lemma on the whole line** (`notes/phase-a-g-semimarkov.md`, Section 2.1): X1
(`shift_linear`) for a function continuous on ℝ with the relation
`F (x + c ld k) = F x + F (c ld k)` at every real `x` and every integer `k ≥ 1` (`ld = log₂`):
then `F x = κ x` on the whole line.
On `[0, ∞)` this is `shift_linear`; a point `x < 0` is moved to `x + c ld 2^n ≥ 0`.

* `F`: the real function (implicit)
* `c`: the factor of the shifts `c ld k` (implicit)
* `hF`: `F` is continuous
* `hc`: `0 < c`
* `hshift`: for every real `x` and integer `k ≥ 1`, `F (x + c ld k) = F x + F (c ld k)`

The result is the existence of `κ` with `F x = κ x` for every real `x`. -/
theorem shift_linear_line {F : ℝ → ℝ} {c : ℝ} (hF : Continuous F) (hc : 0 < c)
    (hshift : ∀ x : ℝ, ∀ k : ℕ, 1 ≤ k →
      F (x + c * Real.logb 2 k) = F x + F (c * Real.logb 2 k)) :
    ∃ κ : ℝ, ∀ x, F x = κ * x := by
  obtain ⟨κ, hκ⟩ := shift_linear hF.continuousOn hc fun x _ k hk => hshift x k hk
  refine ⟨κ, fun x => ?_⟩
  rcases le_or_gt 0 x with hx | hx
  · exact hκ x hx
  · obtain ⟨n, hn⟩ := exists_nat_ge (-x / c)
    have hld : Real.logb 2 ((2 ^ n : ℕ) : ℝ) = n := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
        mul_one]
    have hk : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have e := hshift x (2 ^ n) hk
    rw [hld] at e
    have hcn : 0 ≤ c * n := mul_nonneg hc.le (Nat.cast_nonneg n)
    have hxn : 0 ≤ x + c * n := by rw [div_le_iff₀ hc] at hn; linarith
    rw [hκ _ hxn, hκ _ hcn] at e
    linarith

end SafeAgents
