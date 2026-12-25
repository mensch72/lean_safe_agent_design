import SafeAgents.Axiomatics.ClassicalProofs

/-!
# Proofs of named hypotheses: Q2 (`InvariantGeneratorShift`)

The chain (the named hypothesis itself is unchanged, plan rule 8a; ruling 112, variant):

1. `shift_two_weights`: the hypothesis of Q2 for the two tuples with `p` copies of one entry and
   `q` copies of another;
2. `ratio_eq_of_nat_cuts`: two positive ratios with the same rational upper and lower bounds
   are equal;
3. `shift_ratio`: so a shift keeps every ratio of differences of `f`:
   `(f (b + d) - f (a + d)) (f c - f a) = (f b - f a) (f (c + d) - f (a + d))`;
4. `cauchy_twisted`: a strictly increasing solution of `g (x + y) = g x + g y + k g x g y` with
   `g 0 = 0` is linear (`k = 0`) or `(e^{± r x} - 1) / k`;
5. `invariantGeneratorShift_holds : InvariantGeneratorShift`.

Continuity of `f` is not used.
-/

namespace SafeAgents

/-- The shift hypothesis of Q2 for tuples with two distinct entries.

* `f`: the generator;
* `H`: the hypothesis of Q2: a shift of all entries by `d < 0` keeps the strict ordering of the
  sums `∑ f (xᵢ)`;
* `p`, `q`: the numbers of copies;
* `u₁`, `u₂`, `v₁`, `v₂`: the entries of the two tuples (`p` copies of `u₁` and `q` of `u₂`
  against `p` copies of `v₁` and `q` of `v₂`);
* `d`, `hd`: the shift, negative;
* `h`: the strict inequality of the weighted sums.

The result: the same inequality after the shift. -/
theorem shift_two_weights (f : ℝ → ℝ)
    (H : ∀ (n : ℕ) (x y : Fin n → ℝ) (d : ℝ), d < 0 →
      (Finset.univ.sum fun i => f (x i)) < (Finset.univ.sum fun i => f (y i)) →
      (Finset.univ.sum fun i => f (x i + d)) < (Finset.univ.sum fun i => f (y i + d)))
    (p q : ℕ) (u₁ u₂ v₁ v₂ d : ℝ) (hd : d < 0)
    (h : p * f u₁ + q * f u₂ < p * f v₁ + q * f v₂) :
    p * f (u₁ + d) + q * f (u₂ + d) < p * f (v₁ + d) + q * f (v₂ + d) := by
  have key : ∀ s t e : ℝ, (Finset.univ.sum fun i : Fin (p + q) =>
      f (Fin.append (fun _ : Fin p => s) (fun _ : Fin q => t) i + e))
      = p * f (s + e) + q * f (t + e) := by
    intro s t e
    rw [Fin.sum_univ_add]
    simp
  have k0 : ∀ s t : ℝ, (Finset.univ.sum fun i : Fin (p + q) =>
      f (Fin.append (fun _ : Fin p => s) (fun _ : Fin q => t) i)) = p * f s + q * f t := by
    intro s t
    have := key s t 0
    simpa using this
  have h' := H (p + q) (Fin.append (fun _ : Fin p => u₁) (fun _ : Fin q => u₂))
    (Fin.append (fun _ : Fin p => v₁) (fun _ : Fin q => v₂)) d hd
  rw [k0, k0, key, key] at h'
  exact h' h

/-- Two positive ratios with the same rational cuts are equal.

* `N`, `D`, `N'`, `D'`: the numerators and denominators;
* `hN`, `hN'`, `hD`, `hD'`: they are positive;
* `h₁`: every upper bound `m / k` of `N / D` (written `k N < m D`) bounds `N' / D'`;
* `h₂`: every lower bound `m / k` of `N / D` bounds `N' / D'` from below.

The result: `N' D = N D'`. -/
theorem ratio_eq_of_nat_cuts {N D N' D' : ℝ} (hN : 0 < N) (hN' : 0 < N') (hD : 0 < D)
    (hD' : 0 < D')
    (h₁ : ∀ k m : ℕ, k * N < m * D → k * N' < m * D')
    (h₂ : ∀ k m : ℕ, m * D < k * N → m * D' < k * N') : N' * D = N * D' := by
  have aux : ∀ ρ : ℚ, 0 < ρ → ∃ k m : ℕ, 0 < k ∧ (ρ : ℝ) = m / k := by
    intro ρ hρ
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.mpr hρ).le
    refine ⟨ρ.den, m, ρ.den_pos, ?_⟩
    rw [Rat.cast_def, hm]
    simp
  rcases lt_trichotomy (N' / D') (N / D) with h | h | h
  · exfalso
    obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn h
    have hρ : (0 : ℚ) < ρ := by
      have : (0 : ℝ) < ρ := lt_trans (div_pos hN' hD') hρ1
      exact_mod_cast this
    obtain ⟨k, m, hk, hkm⟩ := aux ρ hρ
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [hkm] at hρ1 hρ2
    rw [div_lt_div_iff₀ hD' hk'] at hρ1
    rw [div_lt_div_iff₀ hk' hD] at hρ2
    have := h₂ k m (by linarith)
    linarith
  · rw [div_eq_div_iff hD'.ne' hD.ne'] at h
    exact h
  · exfalso
    obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn h
    have hρ : (0 : ℚ) < ρ := by
      have : (0 : ℝ) < ρ := lt_trans (div_pos hN hD) hρ1
      exact_mod_cast this
    obtain ⟨k, m, hk, hkm⟩ := aux ρ hρ
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [hkm] at hρ1 hρ2
    rw [div_lt_div_iff₀ hD hk'] at hρ1
    rw [div_lt_div_iff₀ hk' hD'] at hρ2
    have := h₁ k m (by linarith)
    linarith

/-- Under the hypothesis of Q2 a shift keeps the ratios of differences of `f`.

* `f`, `hf`: the generator, strictly increasing;
* `H`: the hypothesis of Q2 (shifts by `d < 0` keep the strict ordering of sums);
* `a`, `b`, `c`: three points;
* `hac`: `a < c`;
* `d`: the shift, of any sign.

The result: `(f (b + d) - f (a + d)) (f c - f a) = (f b - f a) (f (c + d) - f (a + d))`. -/
theorem shift_ratio (f : ℝ → ℝ) (hf : StrictMono f)
    (H : ∀ (n : ℕ) (x y : Fin n → ℝ) (d : ℝ), d < 0 →
      (Finset.univ.sum fun i => f (x i)) < (Finset.univ.sum fun i => f (y i)) →
      (Finset.univ.sum fun i => f (x i + d)) < (Finset.univ.sum fun i => f (y i + d)))
    (a b c d : ℝ) (hac : a < c) :
    (f (b + d) - f (a + d)) * (f c - f a) = (f b - f a) * (f (c + d) - f (a + d)) := by
  have pos : ∀ a b c d : ℝ, a < b → a < c → d < 0 →
      (f (b + d) - f (a + d)) * (f c - f a) = (f b - f a) * (f (c + d) - f (a + d)) := by
    intro a b c d hab hac hd
    refine ratio_eq_of_nat_cuts (sub_pos.mpr (hf hab))
      (sub_pos.mpr (hf (by linarith : a + d < b + d))) (sub_pos.mpr (hf hac))
      (sub_pos.mpr (hf (by linarith : a + d < c + d))) ?_ ?_
    · intro k m h
      have := shift_two_weights f H k m b a a c d hd (by linarith)
      linarith
    · intro k m h
      have := shift_two_weights f H k m a c b a d hd (by linarith)
      linarith
  have neg : ∀ a b c d : ℝ, a < c → d < 0 →
      (f (b + d) - f (a + d)) * (f c - f a) = (f b - f a) * (f (c + d) - f (a + d)) := by
    intro a b c d hac hd
    rcases lt_trichotomy a b with hab | hab | hab
    · exact pos a b c d hab hac hd
    · subst hab; simp
    · have := pos b a c d hab (hab.trans hac) hd
      linear_combination (-1 : ℝ) * this
  rcases lt_trichotomy d 0 with hd | hd | hd
  · exact neg a b c d hac hd
  · subst hd; simp
  · have := neg (a + d) (b + d) (c + d) (-d) (by linarith : a + d < c + d) (neg_lt_zero.mpr hd)
    simp only [add_neg_cancel_right] at this
    linear_combination (-1 : ℝ) * this

/-- The strictly increasing solutions of `g (x + y) = g x + g y + k g x g y` with `g 0 = 0`.

* `g`, `hg`: the function, strictly increasing;
* `h0`: `g 0 = 0`;
* `k`: the constant of the equation;
* `hadd`: the equation, for all real `x`, `y`.

The result: `k = 0` and `g x = g 1 · x`; or `k > 0` and `1 + k g x = e^{r x}` for some `r > 0`;
or `k < 0` and `1 + k g x = e^{-r x}` for some `r > 0`. -/
theorem cauchy_twisted (g : ℝ → ℝ) (hg : StrictMono g) (h0 : g 0 = 0) (k : ℝ)
    (hadd : ∀ x y : ℝ, g (x + y) = g x + g y + k * g x * g y) :
    (k = 0 ∧ ∀ x, g x = g 1 * x) ∨
    (0 < k ∧ ∃ r : ℝ, 0 < r ∧ ∀ x, 1 + k * g x = Real.exp (r * x)) ∨
    (k < 0 ∧ ∃ r : ℝ, 0 < r ∧ ∀ x, 1 + k * g x = Real.exp (-(r * x))) := by
  have hmul : ∀ x y, 1 + k * g (x + y) = (1 + k * g x) * (1 + k * g y) := fun x y => by
    rw [hadd]; ring
  have hpos : ∀ x, 0 < 1 + k * g x := by
    intro x
    have h1 := hmul (x / 2) (x / 2)
    rw [add_halves] at h1
    have h2 := hmul x (-x)
    rw [add_neg_cancel, h0, mul_zero, add_zero] at h2
    have hne : 1 + k * g x ≠ 0 := fun h => by
      rw [h, zero_mul] at h2
      exact one_ne_zero h2
    have : 0 ≤ 1 + k * g x := by rw [h1]; exact mul_self_nonneg _
    exact lt_of_le_of_ne this (Ne.symm hne)
  have hlog : ∀ x y, Real.log (1 + k * g (x + y))
      = Real.log (1 + k * g x) + Real.log (1 + k * g y) := fun x y => by
    rw [hmul, Real.log_mul (hpos x).ne' (hpos y).ne']
  rcases lt_trichotomy k 0 with hk | hk | hk
  · right; right
    have hm : StrictMono fun x => -Real.log (1 + k * g x) := by
      intro x y hxy
      have h3 := mul_pos (neg_pos.mpr hk) (sub_pos.mpr (hg hxy))
      have : 1 + k * g y < 1 + k * g x := by linarith
      exact neg_lt_neg (Real.log_lt_log (hpos y) this)
    obtain ⟨hr, hlin⟩ := additive_strictMono_linear _ hm (fun s t => by
      show -Real.log (1 + k * g (s + t))
        = -Real.log (1 + k * g s) + -Real.log (1 + k * g t)
      rw [hlog]; ring)
    refine ⟨hk, -Real.log (1 + k * g 1), hr, fun x => ?_⟩
    have h4 : -Real.log (1 + k * g x) = -Real.log (1 + k * g 1) * x := hlin x
    calc 1 + k * g x = Real.exp (Real.log (1 + k * g x)) := (Real.exp_log (hpos x)).symm
      _ = _ := by congr 1; linarith
  · left
    subst hk
    exact ⟨rfl, (additive_strictMono_linear g hg (fun s t => by rw [hadd]; ring)).2⟩
  · right; left
    have hm : StrictMono fun x => Real.log (1 + k * g x) := by
      intro x y hxy
      have h3 := mul_pos hk (sub_pos.mpr (hg hxy))
      have : 1 + k * g x < 1 + k * g y := by linarith
      exact Real.log_lt_log (hpos x) this
    obtain ⟨hr, hlin⟩ := additive_strictMono_linear _ hm (fun s t => hlog s t)
    refine ⟨hk, Real.log (1 + k * g 1), hr, fun x => ?_⟩
    have h4 : Real.log (1 + k * g x) = Real.log (1 + k * g 1) * x := hlin x
    calc 1 + k * g x = Real.exp (Real.log (1 + k * g x)) := (Real.exp_log (hpos x)).symm
      _ = _ := by rw [h4]

/-- **Q2 holds**: the named hypothesis `InvariantGeneratorShift` is a theorem.  A strictly
increasing `f` on the real line for which a shift of all entries by a negative number keeps
the strict ordering of the sums `∑ f (xᵢ)` is affine or exponential up to an affine change.

No parameters.  The result: the closed statement `InvariantGeneratorShift`.  The continuity of
`f`, a hypothesis of the statement, is not used in the proof. -/
theorem invariantGeneratorShift_holds : InvariantGeneratorShift := by
  intro f _ hf H
  have hD : 0 < f 1 - f 0 := sub_pos.mpr (hf zero_lt_one)
  have hadd : ∀ x y : ℝ, f (x + y) - f 0 = (f x - f 0) + (f y - f 0)
      + ((f 2 - f 1) - (f 1 - f 0)) / (f 1 - f 0) ^ 2 * (f x - f 0) * (f y - f 0) := by
    intro x y
    have E := shift_ratio f hf H 0 x 1 y zero_lt_one
    rw [zero_add] at E
    have E' := shift_ratio f hf H 0 y 1 1 zero_lt_one
    rw [zero_add, show (1 : ℝ) + 1 = 2 by norm_num, add_comm y 1] at E'
    have key : (f 1 - f 0) ^ 2 * (f (x + y) - f 0)
        = (f 1 - f 0) ^ 2 * ((f x - f 0) + (f y - f 0))
        + ((f 2 - f 1) - (f 1 - f 0)) * (f x - f 0) * (f y - f 0) := by
      linear_combination (f 1 - f 0) * E + (f x - f 0) * E'
    field_simp
    linear_combination key
  have hg : StrictMono fun x => f x - f 0 := fun x y hxy => sub_lt_sub_right (hf hxy) _
  rcases cauchy_twisted (fun x => f x - f 0) hg (sub_self _) _ hadd with
    ⟨-, h⟩ | ⟨hk, r, hr, h⟩ | ⟨hk, r, hr, h⟩
  · left
    exact ⟨f 1 - f 0, f 0, hD, fun x => by
      have h5 : f x - f 0 = (f 1 - f 0) * x := h x
      linarith⟩
  · right; left
    refine ⟨(((f 2 - f 1) - (f 1 - f 0)) / (f 1 - f 0) ^ 2)⁻¹,
      f 0 - (((f 2 - f 1) - (f 1 - f 0)) / (f 1 - f 0) ^ 2)⁻¹, r, inv_pos.mpr hk, hr,
      fun x => ?_⟩
    rw [← h x, mul_add, inv_mul_cancel_left₀ hk.ne']
    ring
  · right; right
    refine ⟨-(((f 2 - f 1) - (f 1 - f 0)) / (f 1 - f 0) ^ 2)⁻¹,
      f 0 - (((f 2 - f 1) - (f 1 - f 0)) / (f 1 - f 0) ^ 2)⁻¹, r,
      neg_pos.mpr (inv_lt_zero.mpr hk), hr, fun x => ?_⟩
    rw [← h x, neg_neg, mul_add, inv_mul_cancel_left₀ hk.ne]
    ring

end SafeAgents
