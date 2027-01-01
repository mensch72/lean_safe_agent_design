import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Outward Taylor intervals for the real exponential

For `|x| ≤ 1`, Mathlib's `Real.exp_bound` bounds the error of a finite
exponential Taylor sum.  The definitions below package that estimate as a
lower/upper pair.  Evaluating the lower endpoint at `a` and the upper endpoint
at `b` gives an outward interval for `exp x` whenever `x ∈ [a,b] ⊆ [-1,1]`.
If `a`, `b`, and `n` are rational data, `norm_num` can evaluate both endpoints.
-/

namespace SafeAgents.Rough.ExpInterval

open Set

/-- The sum of the first `n` terms of the exponential series. -/
noncomputable def taylorSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range n, x ^ m / m.factorial

/-- Mathlib's explicit absolute-error bound for `taylorSum n x`. -/
noncomputable def taylorError (n : ℕ) (x : ℝ) : ℝ :=
  |x| ^ n * (n.succ / (n.factorial * n))

/-- A rigorous lower endpoint obtained by subtracting the Taylor error. -/
noncomputable def taylorLower (n : ℕ) (x : ℝ) : ℝ :=
  taylorSum n x - taylorError n x

/-- A rigorous upper endpoint obtained by adding the Taylor error. -/
noncomputable def taylorUpper (n : ℕ) (x : ℝ) : ℝ :=
  taylorSum n x + taylorError n x

/-- The packaged Taylor error is exactly Mathlib's exponential bound. -/
lemma abs_exp_sub_taylorSum_le {x : ℝ} (hx : |x| ≤ 1) {n : ℕ} (hn : 0 < n) :
    |Real.exp x - taylorSum n x| ≤ taylorError n x := by
  simpa only [taylorSum, taylorError] using
    (Real.exp_bound (x := x) hx (n := n) hn)

/-- The Taylor lower endpoint is below the exponential. -/
lemma taylorLower_le_exp {x : ℝ} (hx : |x| ≤ 1) {n : ℕ} (hn : 0 < n) :
    taylorLower n x ≤ Real.exp x := by
  have h := (abs_le.mp (abs_exp_sub_taylorSum_le hx hn))
  dsimp [taylorLower]
  linarith [h.1]

/-- The Taylor upper endpoint is above the exponential. -/
lemma exp_le_taylorUpper {x : ℝ} (hx : |x| ≤ 1) {n : ℕ} (hn : 0 < n) :
    Real.exp x ≤ taylorUpper n x := by
  have h := (abs_le.mp (abs_exp_sub_taylorSum_le hx hn))
  dsimp [taylorUpper]
  linarith [h.2]

/-- At a fixed point, the exponential lies between its Taylor endpoints. -/
lemma exp_mem_taylor_Icc {x : ℝ} (hx : |x| ≤ 1) {n : ℕ} (hn : 0 < n) :
    Real.exp x ∈ Icc (taylorLower n x) (taylorUpper n x) :=
  ⟨taylorLower_le_exp hx hn, exp_le_taylorUpper hx hn⟩

/-- Exponential monotonicity packages an interval mapped by `Real.exp`. -/
lemma exp_mem_Icc_of_mem_Icc {a b x : ℝ} (hx : x ∈ Icc a b) :
    Real.exp x ∈ Icc (Real.exp a) (Real.exp b) :=
  ⟨Real.exp_le_exp.mpr hx.1, Real.exp_le_exp.mpr hx.2⟩

/-- An outward Taylor interval on `[a,b] ⊆ [-1,1]`.  The lower endpoint is
computed at `a` and the upper endpoint at `b`, so no monotonicity assumption
on the Taylor polynomial itself is needed. -/
lemma exp_mem_taylor_Icc_of_mem_Icc {a b x : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hx : x ∈ Icc a b) {n : ℕ} (hn : 0 < n) :
    Real.exp x ∈ Icc (taylorLower n a) (taylorUpper n b) := by
  constructor
  · exact (taylorLower_le_exp ha hn).trans (Real.exp_le_exp.mpr hx.1)
  · exact (Real.exp_le_exp.mpr hx.2).trans (exp_le_taylorUpper hb hn)

/-- Scaling identity used to move a Taylor certificate from `[-1,1]` to an
arbitrary bounded interval. -/
lemma exp_eq_exp_div_pow (x : ℝ) {k : ℕ} (hk : 0 < k) :
    Real.exp x = (Real.exp (x / (k : ℝ))) ^ k := by
  rw [← Real.exp_nat_mul (x / (k : ℝ)) k]
  congr 1
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

/-- An outward Taylor interval on an arbitrary bounded interval, obtained by
scaling its endpoints into `[-1,1]` and taking the `k`-th power.  The hypothesis
`hlower` is the only additional condition needed for monotonicity of the lower
power; the upper base is nonnegative because it bounds a positive exponential. -/
lemma exp_mem_scaled_taylor_Icc_of_mem_Icc {a b x : ℝ} {k n : ℕ}
    (hk : 0 < k) (hn : 0 < n)
    (ha : |a / (k : ℝ)| ≤ 1) (hb : |b / (k : ℝ)| ≤ 1)
    (hlower : 0 ≤ taylorLower n (a / (k : ℝ))) (hx : x ∈ Icc a b) :
    Real.exp x ∈ Icc ((taylorLower n (a / (k : ℝ))) ^ k)
      ((taylorUpper n (b / (k : ℝ))) ^ k) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hax : a / (k : ℝ) ≤ x / (k : ℝ) := by
    apply (div_le_div_iff_of_pos_right hkpos).2
    exact hx.1
  have hxb : x / (k : ℝ) ≤ b / (k : ℝ) := by
    apply (div_le_div_iff_of_pos_right hkpos).2
    exact hx.2
  have hbaseLower : taylorLower n (a / (k : ℝ)) ≤ Real.exp (x / (k : ℝ)) :=
    (taylorLower_le_exp ha hn).trans (Real.exp_le_exp.mpr hax)
  have hbaseUpper : Real.exp (x / (k : ℝ)) ≤ taylorUpper n (b / (k : ℝ)) :=
    (Real.exp_le_exp.mpr hxb).trans (exp_le_taylorUpper hb hn)
  rw [exp_eq_exp_div_pow x hk]
  constructor
  · exact pow_le_pow_left₀ hlower hbaseLower k
  · exact pow_le_pow_left₀ (Real.exp_pos _).le hbaseUpper k

/-- The outward interval has width twice the explicit Taylor error at a fixed
point. -/
lemma taylorUpper_sub_taylorLower (n : ℕ) (x : ℝ) :
    taylorUpper n x - taylorLower n x = 2 * taylorError n x := by
  dsimp [taylorUpper, taylorLower]
  ring

/-- A fully rational `norm_num` certificate for `exp (1/2)`.  This is an
example of evaluating the general interval theorem, not a numerical approximation
used without proof. -/
lemma exp_one_half_mem_certified_interval :
    Real.exp (1 / 2) ∈ Icc (164872127 / 100000000 : ℝ)
      (164872128 / 100000000 : ℝ) := by
  have h := exp_mem_taylor_Icc_of_mem_Icc
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (x := (1 / 2 : ℝ))
    (n := 10) (by norm_num) (by norm_num) ⟨le_rfl, le_rfl⟩ (by norm_num)
  norm_num [taylorLower, taylorUpper, taylorSum, taylorError,
    Finset.sum_range_succ, Nat.factorial] at h
  constructor <;> linarith [h.1, h.2]

end SafeAgents.Rough.ExpInterval
