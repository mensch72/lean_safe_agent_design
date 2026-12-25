import SafeAgents.Axiomatics.Steps
import SafeAgents.Power.Axioms.LemmaMD

/-!
# The algebra of (I7-Z): the inner function is a power, the outer one a logarithm

The real analysis behind (M13) and (PE3) with (I7-Z) asked at products along a matching (wave 12,
task S3TC).  Let the individual power be `F (∑ g E)`, with `E` the mean discounts of the hitting
times of the goals and `g` the inner function read at them.  At a product with a component decided
at once the mean discounts multiply, so (I7-Z) at the gadgets of `TickZ2Gadget.lean` reads
`F (∑ᵢⱼ g (Eᵢ E'ⱼ)) = F (∑ᵢ g Eᵢ) + F (∑ⱼ g E'ⱼ)`.  If `g ≥ 0`, (I5a) makes `g` strictly
increasing (`strictMonoOn_of_super`).  Then:

* `outer_log`: one component with `k` goals that hold already gives
  `F (k S) = F S + F (k g(1))` for every `S > 0`, hence `F S = λ ld (S / g(1))` for every `S > 0`;
* `inner_power`: one further goal in each component makes `g / g(1)` multiplicative, hence a power;
* `power_of_pairs`: both together.
-/

namespace SafeAgents

namespace Z2Gadget

open Set

/-- **A strictly superadditive function that is not negative is strictly increasing**: if
`f x + f y < f (x + y)` for `0 < x < y` with `x + y ≤ B`, and `f ≥ 0` on `[0, B]` with `f 0 = 0`,
then `f` is strictly increasing on `[0, B]`.

* `f`: the function (implicit)
* `B`: the right end (implicit)
* `hf0`: `f 0 = 0`
* `hnn`: `f ≥ 0` on `[0, B]`
* `hsup`: the strict inequality for two different positive summands

The result is that `f` is strictly increasing on `[0, B]`. -/
theorem strictMonoOn_of_super {f : ℝ → ℝ} {B : ℝ} (hf0 : f 0 = 0)
    (hnn : ∀ x ∈ Icc 0 B, 0 ≤ f x)
    (hsup : ∀ x y : ℝ, 0 < x → x < y → x + y ≤ B → f x + f y < f (x + y)) :
    StrictMonoOn f (Icc 0 B) := by
  intro x hx y hy hxy
  have hx0 := hx.1
  have hyB := hy.2
  have hy0 : 0 < y := hx0.trans_lt hxy
  rcases hx0.eq_or_lt with h0 | h0
  · have h1 := hsup (y / 3) (2 * y / 3) (by linarith) (by linarith) (by linarith)
    have h2 := hnn (y / 3) ⟨by linarith, by linarith⟩
    have h3 := hnn (2 * y / 3) ⟨by linarith, by linarith⟩
    rw [show y / 3 + 2 * y / 3 = y by ring] at h1
    rw [← h0, hf0]
    linarith
  · have hd := hnn (y - x) ⟨by linarith, by linarith⟩
    rcases lt_trichotomy (y - x) x with h | h | h
    · have h1 := hsup (y - x) x (by linarith) h (by linarith)
      rw [show y - x + x = y by ring] at h1
      linarith
    · have h1 := hsup (x / 2) (3 * x / 2) (by linarith) (by linarith) (by linarith)
      have h2 := hsup (x / 2) x (by linarith) (by linarith) (by linarith)
      have h3 := hnn (x / 2) ⟨by linarith, by linarith⟩
      rw [show x / 2 + 3 * x / 2 = y by linarith] at h1
      rw [show x / 2 + x = 3 * x / 2 by ring] at h2
      linarith
    · have h1 := hsup x (y - x) h0 h (by linarith)
      rw [show x + (y - x) = y by ring] at h1
      linarith

/-- **Every positive number is a multiple of a value**: for `g` continuous on `[0, 1]` with
`g 0 = 0` and `g 1 > 0`, every `S > 0` is `n * g u` for some `n ≥ 1` and some `u ∈ (0, 1]`.

* `g`: the function (implicit)
* `hg`: it is continuous on `[0, 1]`
* `hg0`: `g 0 = 0`
* `hg1`: `g 1 > 0`
* `S`: the number (implicit)
* `hS`: it is positive

The result is the existence of such `n` and `u`. -/
theorem exists_nat_mul_eq {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) (hg0 : g 0 = 0)
    (hg1 : 0 < g 1) {S : ℝ} (hS : 0 < S) :
    ∃ (n : ℕ) (u : ℝ), 1 ≤ n ∧ u ∈ Ioc (0 : ℝ) 1 ∧ n * g u = S := by
  obtain ⟨n, hn⟩ := exists_nat_ge (S / g 1)
  have hn0 : (0 : ℝ) < n := (div_pos hS hg1).trans_le hn
  have hiv : Icc (g 0) (g 1) ⊆ g '' Icc 0 1 := intermediate_value_Icc zero_le_one hg
  obtain ⟨u, hu, huv⟩ := hiv (show S / n ∈ Icc (g 0) (g 1) from
    ⟨by rw [hg0]; exact (div_pos hS hn0).le, (div_le_iff₀ hn0).2 (by
      have := (div_le_iff₀ hg1).1 hn
      linarith)⟩)
  refine ⟨n, u, by exact_mod_cast hn0, ⟨hu.1.lt_of_ne fun h => ?_, hu.2⟩, ?_⟩
  · rw [← h, hg0] at huv
    exact (div_pos hS hn0).ne huv
  · rw [huv]
    field_simp

/-- **The outer function is a logarithm on the positive numbers**: if `F` is continuous and
strictly increasing on `(0, ∞)` and `F (k S) = F S + F (k α)` for every integer `k ≥ 1` and every
`S > 0`, then `F S = λ ld (S / α)` for every `S > 0`.  From `logOuter_of_multipliers` on `[α, ∞)`,
extended to `S < α` by a multiplier `k` with `k S ≥ α`.

* `hAO`: the named hypothesis Q3 (`AdditiveOuter`)
* `F`: the outer function (implicit)
* `α`: the number `α` (implicit)
* `hα`: it is positive
* `hc`: `F` is continuous on `(0, ∞)`
* `hm`: `F` is strictly increasing there
* `hmul`: the equation for the multipliers

The result is the existence of `λ > 0` with `F S = λ ld (S / α)` for every `S > 0`. -/
theorem outer_log (hAO : AdditiveOuter) {F : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hc : ContinuousOn F (Ioi 0)) (hm : StrictMonoOn F (Ioi 0))
    (hmul : ∀ k : ℕ, 1 ≤ k → ∀ S : ℝ, 0 < S → F (k * S) = F S + F (k * α)) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ S : ℝ, 0 < S → F S = lam * Real.logb 2 (S / α) := by
  have hsub : Ici α ⊆ Ioi 0 := fun x hx => hα.trans_le hx
  obtain ⟨lam, hlam, hF⟩ := logOuter_of_multipliers hAO hα (hc.mono hsub) (hm.mono hsub)
    fun k hk X hX => hmul k hk X (hα.trans_le hX)
  refine ⟨lam, hlam, fun S hS => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (α / S)
  have hn0 : (0 : ℝ) < n := (div_pos hα hS).trans_le hn
  have hn1 : 1 ≤ n := by exact_mod_cast hn0
  have hle : α ≤ n * S := (div_le_iff₀ hS).1 hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h2 := hF _ hle
  have h3 := hF (n * α) (le_mul_of_one_le_left hα.le h1)
  have h4 := hmul n hn1 S hS
  rw [mul_div_assoc, Real.logb_mul hn0.ne' (div_pos hS hα).ne'] at h2
  rw [mul_div_assoc, div_self hα.ne', mul_one] at h3
  linarith

/-- **The inner function is a power**: if `g` is strictly increasing on `[0, 1]` with `g 0 = 0`
and `g 1 * g (a u v) = g (a u) * g v` for `u`, `v` in `[0, 1]`, with `0 < a ≤ 1`, then
`g x = g 1 * x ^ η` on `[0, 1]` for some `η > 0`.  The function `g / g 1` is multiplicative, and in
the variable `t = -log x` it is an exponential (`lemmaD_mul`).

* `g`: the inner function (implicit)
* `a`: the discount of the longer event (implicit)
* `ha`: `0 < a`
* `ha1`: `a ≤ 1`
* `hg0`: `g 0 = 0`
* `hgm`: `g` is strictly increasing on `[0, 1]`
* `hmul`: the equation

The result is the existence of `η > 0` with `g x = g 1 * x ^ η` on `[0, 1]`. -/
theorem inner_power {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hg0 : g 0 = 0)
    (hgm : StrictMonoOn g (Icc 0 1))
    (hmul : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      g 1 * g (a * u * v) = g (a * u) * g v) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ Icc (0 : ℝ) 1, g x = g 1 * x ^ η := by
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hpos : ∀ x, 0 < x → x ≤ 1 → 0 < g x := fun x hx hx1 =>
    hg0 ▸ hgm h0m ⟨hx.le, hx1⟩ hx
  have hg1 : 0 < g 1 := hpos 1 one_pos le_rfl
  have hga : 0 < g a := hpos a ha ha1
  have hmm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, g 1 * g (u * v) = g u * g v := by
    intro u hu v hv
    have huv : u * v ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hu.1 hv.1, (mul_le_of_le_one_right hu.1 hv.2).trans hu.2⟩
    have h1 := hmul u hu v hv
    have h2 := hmul 1 h1m u hu
    have h3 := hmul 1 h1m (u * v) huv
    rw [mul_one] at h2 h3
    rw [← mul_assoc] at h3
    have h4 : g a * (g 1 * g (u * v)) = g a * (g u * g v) := by
      calc g a * (g 1 * g (u * v)) = g 1 * (g a * g (u * v)) := by ring
        _ = g 1 * (g 1 * g (a * u * v)) := by rw [h3]
        _ = g 1 * g (a * u) * g v := by rw [h1]; ring
        _ = g a * (g u * g v) := by rw [h2]; ring
    exact mul_left_cancel₀ hga.ne' h4
  have hexp : ∀ d : ℝ, 0 ≤ d → Real.exp (-d) ∈ Icc (0 : ℝ) 1 := fun d hd =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  have hD := lemmaD_mul (δ := fun d => g (Real.exp (-d)) / g 1)
    (fun d hd => div_pos (hpos _ (Real.exp_pos _) (hexp d hd).2) hg1)
    (Or.inr fun x hx y hy hxy => (div_le_div_iff_of_pos_right hg1).2
      (hgm.monotoneOn (hexp y hy) (hexp x hx) (Real.exp_le_exp.2 (by linarith))))
    (fun d hd d' hd' => by
      have := hmm _ (hexp d hd) _ (hexp d' hd')
      rw [← Real.exp_add, ← neg_add] at this
      rw [div_mul_div_comm, ← this]
      field_simp)
  have hb0 : 0 < g (Real.exp (-1)) / g 1 := div_pos (hpos _ (Real.exp_pos _)
    (hexp 1 zero_le_one).2) hg1
  have hb1 : g (Real.exp (-1)) / g 1 < 1 := (div_lt_one hg1).2
    (hgm (hexp 1 zero_le_one) h1m (Real.exp_lt_one_iff.2 (by norm_num)))
  refine ⟨-Real.log (g (Real.exp (-1)) / g 1), neg_pos.2 (Real.log_neg hb0 hb1), fun x hx => ?_⟩
  rcases hx.1.eq_or_lt with h0 | h0
  · rw [← h0, hg0, Real.zero_rpow (neg_pos.2 (Real.log_neg hb0 hb1)).ne', mul_zero]
  · have h2 := hD (-Real.log x) (neg_nonneg.2 (Real.log_nonpos hx.1 hx.2))
    rw [neg_neg, Real.exp_log h0, div_eq_iff hg1.ne'] at h2
    rw [h2, mul_comm (g 1), Real.rpow_def_of_pos hb0, Real.rpow_def_of_pos h0]
    congr 2
    ring

/-- **(I7-Z) at the gadgets gives the logarithm of a power sum**: if `g` is continuous and strictly
increasing on `[0, 1]` with `g 0 = 0`, `F` is continuous and strictly increasing on `(0, ∞)`, and
the equation of (I7-Z) holds for a first component with `k ≥ 1` goals of the mean discount 1 and
`n₁` goals of the mean discount `a u`, and a second component with one goal of the mean discount 1
or 0 (the flag `β`) and `n₂` goals of the mean discount `v`, then `g x = g 1 * x ^ η` on `[0, 1]`
and `F S = λ ld (S / g 1)` on `(0, ∞)` for some `λ > 0` and `η > 0`.

* `hAO`: the named hypothesis Q3 (`AdditiveOuter`)
* `g`: the inner function, read at the mean discount (implicit)
* `F`: the outer function (implicit)
* `a`: the discount of the longer event (implicit)
* `ha`: `0 < a`
* `ha1`: `a ≤ 1`
* `hgc`: `g` is continuous on `[0, 1]`
* `hg0`: `g 0 = 0`
* `hgm`: `g` is strictly increasing on `[0, 1]`
* `hFc`: `F` is continuous on `(0, ∞)`
* `hFm`: `F` is strictly increasing there
* `hpair`: the equation of (I7-Z), asked where the second component has a goal of positive mean
  discount

The result is the existence of `λ` and `η`. -/
theorem power_of_pairs (hAO : AdditiveOuter) {g F : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hgc : ContinuousOn g (Icc 0 1)) (hg0 : g 0 = 0) (hgm : StrictMonoOn g (Icc 0 1))
    (hFc : ContinuousOn F (Ioi 0)) (hFm : StrictMonoOn F (Ioi 0))
    (hpair : ∀ (k n₁ n₂ : ℕ) (β : Bool) (u v : ℝ), 1 ≤ k → u ∈ Icc (0 : ℝ) 1 →
      v ∈ Icc (0 : ℝ) 1 → (β = true ∨ (1 ≤ n₂ ∧ 0 < v)) →
      F (k * ((if β then g 1 else 0) + n₂ * g v) +
          n₁ * ((if β then g (a * u) else 0) + n₂ * g (a * u * v))) =
        F (k * g 1 + n₁ * g (a * u)) + F ((if β then g 1 else 0) + n₂ * g v)) :
    ∃ lam η : ℝ, 0 < lam ∧ 0 < η ∧ (∀ x ∈ Icc (0 : ℝ) 1, g x = g 1 * x ^ η) ∧
      ∀ S : ℝ, 0 < S → F S = lam * Real.logb 2 (S / g 1) := by
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g x := fun x hx => hg0 ▸ hgm.monotoneOn h0m hx hx.1
  have hg1 : 0 < g 1 := hg0 ▸ hgm h0m h1m one_pos
  obtain ⟨lam, hlam, hF⟩ := outer_log hAO hg1 hFc hFm fun k hk S hS => by
    obtain ⟨n, v, hn, hv, rfl⟩ := exists_nat_mul_eq hgc hg0 hg1 hS
    have h := hpair k 0 n false 0 v hk h0m ⟨hv.1.le, hv.2⟩ (Or.inr ⟨hn, hv.1⟩)
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul, zero_add, add_zero] at h
    rw [h, add_comm]
  have hmul : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      g 1 * g (a * u * v) = g (a * u) * g v := by
    intro u hu v hv
    have hau : a * u ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg ha.le hu.1, (mul_le_of_le_one_right ha.le hu.2).trans ha1⟩
    have hauv : a * u * v ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hau.1 hv.1, (mul_le_of_le_one_right hau.1 hv.2).trans hau.2⟩
    have h := hpair 1 1 1 true u v le_rfl hu hv (Or.inl rfl)
    simp only [↓reduceIte, Nat.cast_one, one_mul] at h
    have e1 := hnn _ hau
    have e2 := hnn _ hv
    have e3 := hnn _ hauv
    have p1 : 0 < g 1 + g (a * u) := by linarith
    have p2 : 0 < g 1 + g v := by linarith
    have p3 : 0 < g 1 + g v + (g (a * u) + g (a * u * v)) := by linarith
    rw [hF _ p1, hF _ p2, hF _ p3, ← mul_add] at h
    have h' := mul_left_cancel₀ hlam.ne' h
    rw [← Real.logb_mul (div_pos p1 hg1).ne' (div_pos p2 hg1).ne'] at h'
    have h'' : (g 1 + g v + (g (a * u) + g (a * u * v))) / g 1 =
        (g 1 + g (a * u)) / g 1 * ((g 1 + g v) / g 1) :=
      Real.logb_injOn_pos one_lt_two (div_pos p3 hg1)
        (mul_pos (div_pos p1 hg1) (div_pos p2 hg1)) h'
    rw [div_mul_div_comm, div_eq_div_iff hg1.ne' (mul_pos hg1 hg1).ne'] at h''
    have h3 := mul_left_cancel₀ hg1.ne' (show g 1 * ((g 1 + g v + (g (a * u) +
      g (a * u * v))) * g 1) = g 1 * ((g 1 + g (a * u)) * (g 1 + g v)) by linarith)
    linarith
  obtain ⟨η, hη, hgη⟩ := inner_power ha ha1 hg0 hgm hmul
  exact ⟨lam, η, hlam, hη, hgη, hF⟩

end Z2Gadget

end SafeAgents
