import SafeAgents.Axiomatics.ClassicalProofsShift

/-!
# The scaling form of Q2 on `(0, 1]` (`InvariantGeneratorScale`), with its proof

The claim `InvariantGeneratorScale` (moved here from `Trial/Power/Axioms/FirstTheorems.lean`) is on
`(0, 1]` with factors in `(0, 1)`, so with `x = e^{-s}` it is a statement on the half-line
`s ≥ 0` with shifts `e > 0`, and `invariantGeneratorShift_holds` (whole line) does not apply
directly.  This file repeats the chain of `ClassicalProofsShift` on the half-line:

1. `exists_nat_div_of_pos_rat`, `halfline_additive_linear`: monotone Cauchy on `[0, ∞)`;
2. `halfline_two_weights`, `halfline_shift_ratio`: a shift keeps the ratios of differences;
3. `halfline_cauchy_twisted`: `g (x + y) = g x + g y + k g x g y` on `[0, ∞)`;
4. `halfline_shift_forms`: the forms on the half-line;
5. `InvariantGeneratorScale` and `invariantGeneratorScale_holds : InvariantGeneratorScale`.

Continuity is not used.
-/

namespace SafeAgents

/-- A positive rational is a quotient of natural numbers.

* `ρ`, `hρ`: the rational, positive.

The result: `k > 0` and `m` with `ρ = m / k` in the reals. -/
theorem exists_nat_div_of_pos_rat (ρ : ℚ) (hρ : 0 < ρ) :
    ∃ k m : ℕ, 0 < k ∧ (ρ : ℝ) = m / k := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.mpr hρ).le
  refine ⟨ρ.den, m, ρ.den_pos, ?_⟩
  rw [Rat.cast_def, hm]
  simp

/-- A strictly increasing additive function on the half-line `[0, ∞)` is linear there.

* `g`: the function;
* `hmono`: `g` is strictly increasing on `[0, ∞)`;
* `hadd`: `g (x + y) = g x + g y` for all `x, y ≥ 0`.

The result: `0 < g 1`, and `g t = g 1 * t` for every `t ≥ 0`. -/
theorem halfline_additive_linear (g : ℝ → ℝ) (hmono : StrictMonoOn g (Set.Ici 0))
    (hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → g (x + y) = g x + g y) :
    0 < g 1 ∧ ∀ t : ℝ, 0 ≤ t → g t = g 1 * t := by
  have h0 : g 0 = 0 := by
    have := hadd 0 0 le_rfl le_rfl
    simp only [add_zero] at this
    linarith
  have hc : 0 < g 1 := by
    have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_lt_one
    rwa [h0] at this
  have hnat : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x → g (n * x) = n * g x := by
    intro n x hx
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      push_cast
      rw [add_mul, one_mul, hadd _ _ (mul_nonneg (Nat.cast_nonneg n) hx) hx, ih]
      ring
  have hq : ∀ m k : ℕ, 0 < k → g ((m : ℝ) / k) = g 1 * ((m : ℝ) / k) := by
    intro m k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have e1 := hnat k ((m : ℝ) / k) (by positivity)
    have e3 : (k : ℝ) * ((m : ℝ) / k) = m := by field_simp
    rw [e3] at e1
    have e2 := hnat m 1 zero_le_one
    rw [mul_one] at e2
    have e4 : g ((m : ℝ) / k) = (m * g 1) / k := by
      rw [eq_div_iff hk'.ne']
      linarith
    rw [e4]
    ring
  refine ⟨hc, fun t ht => ?_⟩
  have hgt : 0 ≤ g t := by
    have := hmono.monotoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    rwa [h0] at this
  rcases lt_trichotomy (g t) (g 1 * t) with h | h | h
  · exfalso
    have h1 : g t / g 1 < t := by rw [div_lt_iff₀ hc]; linarith
    obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn h1
    have hρ0 : (0 : ℝ) < ρ := lt_of_le_of_lt (div_nonneg hgt hc.le) hρ1
    obtain ⟨k, m, hk, hkm⟩ := exists_nat_div_of_pos_rat ρ (by exact_mod_cast hρ0)
    have h2 := hmono (Set.mem_Ici.mpr hρ0.le) (Set.mem_Ici.mpr ht) hρ2
    rw [hkm, hq m k hk, ← hkm] at h2
    rw [div_lt_iff₀ hc] at hρ1
    linarith
  · exact h
  · exfalso
    have h1 : t < g t / g 1 := by rw [lt_div_iff₀ hc]; linarith
    obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn h1
    have hρ0 : (0 : ℝ) < ρ := lt_of_le_of_lt ht hρ1
    obtain ⟨k, m, hk, hkm⟩ := exists_nat_div_of_pos_rat ρ (by exact_mod_cast hρ0)
    have h2 := hmono (Set.mem_Ici.mpr ht) (Set.mem_Ici.mpr hρ0.le) hρ1
    rw [hkm, hq m k hk, ← hkm] at h2
    rw [lt_div_iff₀ hc] at hρ2
    linarith

/-- The half-line shift hypothesis for tuples with two distinct entries.

* `ψ`: the generator;
* `H`: for tuples with entries `≥ 0`, a shift of all entries by `e > 0` keeps the strict
  ordering of the sums `∑ ψ (xᵢ)`;
* `p`, `q`: the numbers of copies;
* `u₁`, `u₂`, `v₁`, `v₂`: the entries;
* `hu₁`, `hu₂`, `hv₁`, `hv₂`: they are non-negative;
* `e`, `he`: the shift, positive;
* `h`: the strict inequality of the weighted sums.

The result: the same inequality after the shift. -/
theorem halfline_two_weights (ψ : ℝ → ℝ)
    (H : ∀ (n : ℕ) (x y : Fin n → ℝ) (e : ℝ), (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) → 0 < e →
      (Finset.univ.sum fun i => ψ (x i)) < (Finset.univ.sum fun i => ψ (y i)) →
      (Finset.univ.sum fun i => ψ (x i + e)) < (Finset.univ.sum fun i => ψ (y i + e)))
    (p q : ℕ) (u₁ u₂ v₁ v₂ e : ℝ) (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (he : 0 < e) (h : p * ψ u₁ + q * ψ u₂ < p * ψ v₁ + q * ψ v₂) :
    p * ψ (u₁ + e) + q * ψ (u₂ + e) < p * ψ (v₁ + e) + q * ψ (v₂ + e) := by
  have key : ∀ s t e : ℝ, (Finset.univ.sum fun i : Fin (p + q) =>
      ψ (Fin.append (fun _ : Fin p => s) (fun _ : Fin q => t) i + e))
      = p * ψ (s + e) + q * ψ (t + e) := by
    intro s t e
    rw [Fin.sum_univ_add]
    simp
  have k0 : ∀ s t : ℝ, (Finset.univ.sum fun i : Fin (p + q) =>
      ψ (Fin.append (fun _ : Fin p => s) (fun _ : Fin q => t) i)) = p * ψ s + q * ψ t := by
    intro s t
    have := key s t 0
    simpa using this
  have nn : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      ∀ i, 0 ≤ Fin.append (fun _ : Fin p => s) (fun _ : Fin q => t) i := by
    intro s t hs ht i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hs
    · simpa using ht
  have h' := H (p + q) (Fin.append (fun _ : Fin p => u₁) (fun _ : Fin q => u₂))
    (Fin.append (fun _ : Fin p => v₁) (fun _ : Fin q => v₂)) e (nn _ _ hu₁ hu₂)
    (nn _ _ hv₁ hv₂) he
  rw [k0, k0, key, key] at h'
  exact h' h

/-- On the half-line a shift keeps the ratios of differences of `ψ`.

* `ψ`, `hψ`: the generator, strictly increasing on `[0, ∞)`;
* `H`: the half-line shift hypothesis (as in `halfline_two_weights`);
* `a`, `b`, `c`: three points;
* `ha`, `hb`, `hac`: `0 ≤ a`, `0 ≤ b` and `a < c`;
* `e`, `he`: the shift, non-negative.

The result: `(ψ (b + e) - ψ (a + e)) (ψ c - ψ a) = (ψ b - ψ a) (ψ (c + e) - ψ (a + e))`. -/
theorem halfline_shift_ratio (ψ : ℝ → ℝ) (hψ : StrictMonoOn ψ (Set.Ici 0))
    (H : ∀ (n : ℕ) (x y : Fin n → ℝ) (e : ℝ), (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) → 0 < e →
      (Finset.univ.sum fun i => ψ (x i)) < (Finset.univ.sum fun i => ψ (y i)) →
      (Finset.univ.sum fun i => ψ (x i + e)) < (Finset.univ.sum fun i => ψ (y i + e)))
    (a b c e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a < c) (he : 0 ≤ e) :
    (ψ (b + e) - ψ (a + e)) * (ψ c - ψ a) = (ψ b - ψ a) * (ψ (c + e) - ψ (a + e)) := by
  have lt : ∀ u v : ℝ, 0 ≤ u → u < v → 0 < ψ v - ψ u := fun u v hu huv =>
    sub_pos.mpr (hψ (Set.mem_Ici.mpr hu) (Set.mem_Ici.mpr (hu.trans huv.le)) huv)
  have pos : ∀ a b c e : ℝ, 0 ≤ a → a < b → a < c → 0 < e →
      (ψ (b + e) - ψ (a + e)) * (ψ c - ψ a) = (ψ b - ψ a) * (ψ (c + e) - ψ (a + e)) := by
    intro a b c e ha hab hac he
    have hb : 0 ≤ b := ha.trans hab.le
    have hc : 0 ≤ c := ha.trans hac.le
    refine ratio_eq_of_nat_cuts (lt a b ha hab)
      (lt (a + e) (b + e) (by linarith) (by linarith)) (lt a c ha hac)
      (lt (a + e) (c + e) (by linarith) (by linarith)) ?_ ?_
    · intro k m h
      have := halfline_two_weights ψ H k m b a a c e hb ha ha hc he (by linarith)
      linarith
    · intro k m h
      have := halfline_two_weights ψ H k m a c b a e ha hc hb ha he (by linarith)
      linarith
  rcases eq_or_lt_of_le he with he | he
  · subst he; simp
  rcases lt_trichotomy a b with hab | hab | hab
  · exact pos a b c e ha hab hac he
  · subst hab; simp
  · have := pos b a c e hb hab (hab.trans hac) he
    linear_combination (-1 : ℝ) * this

/-- The strictly increasing solutions on the half-line of
`g (x + y) = g x + g y + k g x g y`.

* `g`, `hg`: the function, strictly increasing on `[0, ∞)`;
* `k`: the constant of the equation;
* `hadd`: the equation, for all `x, y ≥ 0`.

The result, for `x ≥ 0`: `k = 0` and `g x = g 1 · x`; or `k > 0` and `1 + k g x = e^{r x}`
for some `r > 0`; or `k < 0` and `1 + k g x = e^{-r x}` for some `r > 0`. -/
theorem halfline_cauchy_twisted (g : ℝ → ℝ) (hg : StrictMonoOn g (Set.Ici 0))
    (k : ℝ) (hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → g (x + y) = g x + g y + k * g x * g y) :
    (k = 0 ∧ ∀ x, 0 ≤ x → g x = g 1 * x) ∨
    (0 < k ∧ ∃ r : ℝ, 0 < r ∧ ∀ x, 0 ≤ x → 1 + k * g x = Real.exp (r * x)) ∨
    (k < 0 ∧ ∃ r : ℝ, 0 < r ∧ ∀ x, 0 ≤ x → 1 + k * g x = Real.exp (-(r * x))) := by
  have hmul : ∀ x y, 0 ≤ x → 0 ≤ y →
      1 + k * g (x + y) = (1 + k * g x) * (1 + k * g y) := fun x y hx hy => by
    rw [hadd x y hx hy]; ring
  have hpos : ∀ x, 0 ≤ x → 0 < 1 + k * g x := by
    intro x hx
    have h1 := hmul (x / 2) (x / 2) (by linarith) (by linarith)
    rw [add_halves] at h1
    have hne : 1 + k * g x ≠ 0 := fun h => by
      have e1 : 1 + k * g (x + 1) = 0 := by rw [hmul x 1 hx zero_le_one, h, zero_mul]
      have e2 : k * (g (x + 1) - g x) = 0 := by linarith
      rcases mul_eq_zero.mp e2 with hk | hG
      · rw [hk] at h; simp at h
      · have := hg (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ x + 1))
          (lt_add_one x)
        linarith
    have : 0 ≤ 1 + k * g x := by rw [h1]; exact mul_self_nonneg _
    exact lt_of_le_of_ne this (Ne.symm hne)
  have hlog : ∀ x y, 0 ≤ x → 0 ≤ y → Real.log (1 + k * g (x + y))
      = Real.log (1 + k * g x) + Real.log (1 + k * g y) := fun x y hx hy => by
    rw [hmul x y hx hy, Real.log_mul (hpos x hx).ne' (hpos y hy).ne']
  rcases lt_trichotomy k 0 with hk | hk | hk
  · right; right
    have hm : StrictMonoOn (fun x => -Real.log (1 + k * g x)) (Set.Ici 0) := by
      intro x hx y hy hxy
      have h3 := mul_pos (neg_pos.mpr hk) (sub_pos.mpr (hg hx hy hxy))
      have : 1 + k * g y < 1 + k * g x := by linarith
      exact neg_lt_neg (Real.log_lt_log (hpos y hy) this)
    obtain ⟨hr, hlin⟩ := halfline_additive_linear _ hm (fun s t hs ht => by
      show -Real.log (1 + k * g (s + t))
        = -Real.log (1 + k * g s) + -Real.log (1 + k * g t)
      rw [hlog s t hs ht]; ring)
    refine ⟨hk, -Real.log (1 + k * g 1), hr, fun x hx => ?_⟩
    have h4 : -Real.log (1 + k * g x) = -Real.log (1 + k * g 1) * x := hlin x hx
    calc 1 + k * g x = Real.exp (Real.log (1 + k * g x)) := (Real.exp_log (hpos x hx)).symm
      _ = _ := by congr 1; linarith
  · left
    subst hk
    exact ⟨rfl, (halfline_additive_linear g hg (fun s t hs ht => by
      rw [hadd s t hs ht]; ring)).2⟩
  · right; left
    have hm : StrictMonoOn (fun x => Real.log (1 + k * g x)) (Set.Ici 0) := by
      intro x hx y hy hxy
      have h3 := mul_pos hk (sub_pos.mpr (hg hx hy hxy))
      have : 1 + k * g x < 1 + k * g y := by linarith
      exact Real.log_lt_log (hpos x hx) this
    obtain ⟨hr, hlin⟩ := halfline_additive_linear _ hm (fun s t hs ht => hlog s t hs ht)
    refine ⟨hk, Real.log (1 + k * g 1), hr, fun x hx => ?_⟩
    have h4 : Real.log (1 + k * g x) = Real.log (1 + k * g 1) * x := hlin x hx
    calc 1 + k * g x = Real.exp (Real.log (1 + k * g x)) := (Real.exp_log (hpos x hx)).symm
      _ = _ := by rw [h4]

/-- **Q2 on the half-line**: a strictly increasing `ψ` on `[0, ∞)` for which a positive shift
of all entries keeps the strict ordering of the sums `∑ ψ (xᵢ)` is there affine or exponential
up to an affine change.

* `ψ`, `hψ`: the generator, strictly increasing on `[0, ∞)`;
* `H`: for every `n`, tuples `x`, `y` with entries `≥ 0` and every `e > 0`,
  `∑ ψ (xᵢ) < ∑ ψ (yᵢ)` gives `∑ ψ (xᵢ + e) < ∑ ψ (yᵢ + e)`.

The result: for some `a > 0`, `b` and `r > 0`, on `[0, ∞)` the function `ψ` is `a x + b`, or
`a e^{r x} + b`, or `-a e^{-r x} + b`. -/
theorem halfline_shift_forms (ψ : ℝ → ℝ) (hψ : StrictMonoOn ψ (Set.Ici 0))
    (H : ∀ (n : ℕ) (x y : Fin n → ℝ) (e : ℝ), (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) → 0 < e →
      (Finset.univ.sum fun i => ψ (x i)) < (Finset.univ.sum fun i => ψ (y i)) →
      (Finset.univ.sum fun i => ψ (x i + e)) < (Finset.univ.sum fun i => ψ (y i + e))) :
    (∃ a b : ℝ, 0 < a ∧ ∀ x, 0 ≤ x → ψ x = a * x + b) ∨
    (∃ a b r : ℝ, 0 < a ∧ 0 < r ∧ ∀ x, 0 ≤ x → ψ x = a * Real.exp (r * x) + b) ∨
    (∃ a b r : ℝ, 0 < a ∧ 0 < r ∧ ∀ x, 0 ≤ x → ψ x = -a * Real.exp (-(r * x)) + b) := by
  have hD : 0 < ψ 1 - ψ 0 :=
    sub_pos.mpr (hψ (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_lt_one)
  have hadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ψ (x + y) - ψ 0 = (ψ x - ψ 0) + (ψ y - ψ 0)
      + ((ψ 2 - ψ 1) - (ψ 1 - ψ 0)) / (ψ 1 - ψ 0) ^ 2 * (ψ x - ψ 0) * (ψ y - ψ 0) := by
    intro x y hx hy
    have E := halfline_shift_ratio ψ hψ H 0 x 1 y le_rfl hx zero_lt_one hy
    rw [zero_add] at E
    have E' := halfline_shift_ratio ψ hψ H 0 y 1 1 le_rfl hy zero_lt_one zero_le_one
    rw [zero_add, show (1 : ℝ) + 1 = 2 by norm_num, add_comm y 1] at E'
    have key : (ψ 1 - ψ 0) ^ 2 * (ψ (x + y) - ψ 0)
        = (ψ 1 - ψ 0) ^ 2 * ((ψ x - ψ 0) + (ψ y - ψ 0))
        + ((ψ 2 - ψ 1) - (ψ 1 - ψ 0)) * (ψ x - ψ 0) * (ψ y - ψ 0) := by
      linear_combination (ψ 1 - ψ 0) * E + (ψ x - ψ 0) * E'
    field_simp
    linear_combination key
  have hg : StrictMonoOn (fun x => ψ x - ψ 0) (Set.Ici 0) := fun x hx y hy hxy =>
    sub_lt_sub_right (hψ hx hy hxy) _
  rcases halfline_cauchy_twisted (fun x => ψ x - ψ 0) hg _ hadd with
    ⟨-, h⟩ | ⟨hk, r, hr, h⟩ | ⟨hk, r, hr, h⟩
  · left
    exact ⟨ψ 1 - ψ 0, ψ 0, hD, fun x hx => by
      have h5 : ψ x - ψ 0 = (ψ 1 - ψ 0) * x := h x hx
      linarith⟩
  · right; left
    refine ⟨(((ψ 2 - ψ 1) - (ψ 1 - ψ 0)) / (ψ 1 - ψ 0) ^ 2)⁻¹,
      ψ 0 - (((ψ 2 - ψ 1) - (ψ 1 - ψ 0)) / (ψ 1 - ψ 0) ^ 2)⁻¹, r, inv_pos.mpr hk, hr,
      fun x hx => ?_⟩
    rw [← h x hx, mul_add, inv_mul_cancel_left₀ hk.ne']
    ring
  · right; right
    refine ⟨-(((ψ 2 - ψ 1) - (ψ 1 - ψ 0)) / (ψ 1 - ψ 0) ^ 2)⁻¹,
      ψ 0 - (((ψ 2 - ψ 1) - (ψ 1 - ψ 0)) / (ψ 1 - ψ 0) ^ 2)⁻¹, r,
      neg_pos.mpr (inv_lt_zero.mpr hk), hr, fun x hx => ?_⟩
    rw [← h x hx, neg_neg, mul_add, inv_mul_cancel_left₀ hk.ne]
    ring

/-- **Q2, scaling** (moved from `Trial/Power/Axioms/FirstTheorems.lean`, statement unchanged;
proved below, so it is a theorem and not a named hypothesis).
A continuous strictly increasing `f` on `(0, 1]` for which scaling all
entries by a factor in `(0, 1)` keeps the ordering of the sums `∑ f (xᵢ)` is a power function
or a logarithm, up to an affine change.

Source: the EMPO paper cites K. W. S. Roberts, "Possibility theorems with interpersonally
comparable welfare levels", *Review of Economic Studies* 47 (1980); the functional equation is
of the type `f (c x) = A c · f x + B c`, J. Aczél, *Lectures on Functional Equations and Their
Applications*, Academic Press, 1966, Section 3.1 (not seen).  Checked (14 December 2026):
stronger than the results seen (M. Nagumo, "Über eine Klasse der Mittelwerte", *Japanese Journal
of Mathematics* 7 (1930), §6; G. H. Hardy, J. E. Littlewood, G. Pólya, *Inequalities*, 1934,
Theorem 84), which assume invariance on (0, ∞) under all factors; true by a direct argument:
proved in Lean, `invariantGeneratorScale_holds` below (the continuity is not used).

The claim has no parameters; inside it, for every `f : ℝ → ℝ` the hypotheses are: `f` is
continuous and strictly increasing on `(0, 1]`, and for every `n`, all `x, y ∈ (0, 1]ⁿ` and every
factor `c ∈ (0, 1)`, `∑ᵢ f(xᵢ) < ∑ᵢ f(yᵢ)` gives `∑ᵢ f(c xᵢ) < ∑ᵢ f(c yᵢ)`.  The conclusion: on
`(0, 1]`, `f x = a x^r + b`, or `f x = −a x^(−r) + b`, with `a, r > 0`, or `f x = a ln x + b`
with `a > 0`. -/
def InvariantGeneratorScale : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ioc 0 1) → StrictMonoOn f (Set.Ioc 0 1) →
    (∀ (n : ℕ) (x y : Fin n → ℝ) (c : ℝ), (∀ i, x i ∈ Set.Ioc (0 : ℝ) 1) →
      (∀ i, y i ∈ Set.Ioc (0 : ℝ) 1) → 0 < c → c < 1 →
      (Finset.univ.sum fun i => f (x i)) < (Finset.univ.sum fun i => f (y i)) →
      (Finset.univ.sum fun i => f (c * x i)) < (Finset.univ.sum fun i => f (c * y i))) →
    (∃ a b r : ℝ, 0 < a ∧ 0 < r ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1, f x = a * x ^ r + b) ∨
    (∃ a b r : ℝ, 0 < a ∧ 0 < r ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1, f x = -a * x ^ (-r) + b) ∨
    (∃ a b : ℝ, 0 < a ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1, f x = a * Real.log x + b)

/-- **Q2, scaling, holds**: `InvariantGeneratorScale` is a theorem.  A strictly increasing `f`
on `(0, 1]` for which scaling all entries by a factor in `(0, 1)` keeps the strict ordering of
the sums `∑ f (xᵢ)` is there a power function or a logarithm, up to an affine change.

No parameters.  The result: the closed statement `InvariantGeneratorScale`.  The continuity of
`f`, a hypothesis of the statement, is not used in the proof. -/
theorem invariantGeneratorScale_holds : InvariantGeneratorScale := by
  intro f _ hf H
  have mem : ∀ s : ℝ, 0 ≤ s → Real.exp (-s) ∈ Set.Ioc (0 : ℝ) 1 := fun s hs =>
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩
  have hψ : StrictMonoOn (fun s => -f (Real.exp (-s))) (Set.Ici 0) := by
    intro x hx y hy hxy
    exact neg_lt_neg (hf (mem y hy) (mem x hx) (Real.exp_lt_exp.mpr (by linarith)))
  have Hψ : ∀ (n : ℕ) (x y : Fin n → ℝ) (e : ℝ), (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) → 0 < e →
      (Finset.univ.sum fun i => -f (Real.exp (-(x i)))) <
        (Finset.univ.sum fun i => -f (Real.exp (-(y i)))) →
      (Finset.univ.sum fun i => -f (Real.exp (-(x i + e)))) <
        (Finset.univ.sum fun i => -f (Real.exp (-(y i + e)))) := by
    intro n x y e hx hy he h
    simp only [Finset.sum_neg_distrib] at h ⊢
    have := H n (fun i => Real.exp (-(y i))) (fun i => Real.exp (-(x i))) (Real.exp (-e))
      (fun i => mem _ (hy i)) (fun i => mem _ (hx i)) (Real.exp_pos _)
      (Real.exp_lt_one_iff.mpr (by linarith)) (by linarith)
    have e1 : ∀ t : ℝ, Real.exp (-(t + e)) = Real.exp (-e) * Real.exp (-t) := fun t => by
      rw [← Real.exp_add]; congr 1; ring
    simp only [e1]
    linarith
  have key : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ -Real.log x ∧ Real.exp (-(-Real.log x)) = x :=
    fun x hx => ⟨by linarith [Real.log_nonpos hx.1.le hx.2], by rw [neg_neg, Real.exp_log hx.1]⟩
  rcases halfline_shift_forms (fun s => -f (Real.exp (-s))) hψ Hψ with
    ⟨a, b, ha, h⟩ | ⟨a, b, r, ha, hr, h⟩ | ⟨a, b, r, ha, hr, h⟩
  · right; right
    refine ⟨a, -b, ha, fun x hx => ?_⟩
    have hs : -f (Real.exp (-(-Real.log x))) = a * -Real.log x + b := h _ (key x hx).1
    rw [(key x hx).2] at hs
    linarith
  · right; left
    refine ⟨a, -b, r, ha, hr, fun x hx => ?_⟩
    have hs : -f (Real.exp (-(-Real.log x))) = a * Real.exp (r * -Real.log x) + b :=
      h _ (key x hx).1
    rw [(key x hx).2, show r * -Real.log x = Real.log x * -r by ring] at hs
    rw [Real.rpow_def_of_pos hx.1]
    linarith
  · left
    refine ⟨a, -b, r, ha, hr, fun x hx => ?_⟩
    have hs : -f (Real.exp (-(-Real.log x))) = -a * Real.exp (-(r * -Real.log x)) + b :=
      h _ (key x hx).1
    rw [(key x hx).2, show -(r * -Real.log x) = Real.log x * r by ring] at hs
    rw [Real.rpow_def_of_pos hx.1]
    linarith

end SafeAgents
