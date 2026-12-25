import SafeAgents.Power.Axioms.CertEquivChain
import SafeAgents.Core.Dist.Meas
import Trial.Power.DecisionVerdictsLaw

/-!
# Certainty equivalents of laws of `L` (trial; plan task 3.2, ruling 71, question B2)

The forms (a), (b), (c) of question B2 differ in how an uncertain successor is summed up before
the decision: by `E 2^(−L)` or by `E 2^(−ηρ L)`. This file asks which ways of summing up there
are. A **certainty equivalent** `m` gives each law of `L` at the successors of an action the sure
value of `L` that is as good. Four candidate axioms, for review (none is required, ruling 46):

* (M1) `AxiomM1`: a sure value is its own equivalent.
* (M2) `AxiomM2`: a higher value of `L` on a part of the law gives a higher equivalent.
* (M3) `AxiomM3`: independence; a part of the law can be replaced by a law that is as good.
* (M4) `AxiomM4`: a shift of `L` shifts the equivalent (the zero of `L` has no meaning here).

**Results.**

* `certEquiv_iff`: the four axioms together (`IsCertEquiv`) hold exactly for the family
  `certEquiv lam`: `−(1/λ) log₂ E 2^(−λL)` for `λ ≠ 0`, and the mean `E L` for `λ = 0`. No
  continuity is assumed. The two classical theorems behind it are cited in
  `SafeAgents/Power/Axioms/CertEquivChain.lean`.
* `certEquiv_unique`: the number `λ` is determined.
* `certEquiv_tower`: every member of the family can be computed in stages, so that a law of laws
  does not single out a `λ`. What does is in `Trial/Power/CertEquivConsistent.lean`.

For `λ > 0` the equivalent is below the mean (caution), for `λ < 0` above it. The decision rules
that read `L` in this way are in `Trial/Power/CertEquivRule.lean`.

**Status**: every theorem is proved in Lean, with the standard axioms only; no `sorry`.
-/

namespace SafeAgents

open Set

/-! ### The axioms -/

/-- **(M1), sure values**: the equivalent of a sure value is that value.

* `m`: the certainty equivalent, a function of laws of `L`

The result is that proposition. -/
def AxiomM1 (m : Meas ℝ ℝ → ℝ) : Prop := ∀ x : ℝ, m (Meas.pure x) = x

/-- **(M2), strict monotonicity**: if a part of the law with the weight `α ∈ (0, 1)` is a sure
value, raising that value raises the equivalent.

* `m`: the certainty equivalent

The result is that proposition; `ρ` is the rest of the law, `x < y` are the two values. -/
def AxiomM2 (m : Meas ℝ ℝ → ℝ) : Prop :=
  ∀ ρ : Meas ℝ ℝ, ρ.IsProb → ∀ x y : ℝ, x < y → ∀ α ∈ Ioo (0 : ℝ) 1,
    m (α • Meas.pure x + (1 - α) • ρ) < m (α • Meas.pure y + (1 - α) • ρ)

/-- **(M3), independence**: replacing a part of a mixture by a law with the same equivalent
changes nothing.

* `m`: the certainty equivalent

The result is that proposition; `ℓ₁` and `ℓ₂` are the two parts, `ρ` the rest, `α` the weight. -/
def AxiomM3 (m : Meas ℝ ℝ → ℝ) : Prop :=
  ∀ ℓ₁ ℓ₂ ρ : Meas ℝ ℝ, ℓ₁.IsProb → ℓ₂.IsProb → ρ.IsProb → ∀ α ∈ Ioo (0 : ℝ) 1,
    m ℓ₁ = m ℓ₂ → m (α • ℓ₁ + (1 - α) • ρ) = m (α • ℓ₂ + (1 - α) • ρ)

/-- **(M4), shifts**: if `t` is added to every value of `L`, the equivalent goes up by `t`.

* `m`: the certainty equivalent

The result is that proposition. -/
def AxiomM4 (m : Meas ℝ ℝ → ℝ) : Prop :=
  ∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → ∀ t : ℝ, m (ℓ.map fun x => x + t) = m ℓ + t

/-- A **certainty equivalent** in the sense of the four axioms (M1) to (M4).

* `m`: a function of laws of `L`

The result is the conjunction. -/
structure IsCertEquiv (m : Meas ℝ ℝ → ℝ) : Prop where
  /-- (M1): a sure value is its own equivalent. -/
  sure : AxiomM1 m
  /-- (M2): raising the value on a part raises the equivalent. -/
  mono : AxiomM2 m
  /-- (M3): a part can be replaced by a law that is as good. -/
  subst : AxiomM3 m
  /-- (M4): a shift of `L` shifts the equivalent. -/
  shift : AxiomM4 m

/-! ### The family -/

/-- **The certainty equivalents with the parameter `λ`**: the mean `E L` for `λ = 0`, and
`−(1/λ) log₂ E 2^(−λL)` for `λ ≠ 0`. With `λ = ηρ` this is how the long-term power metric itself
sums up the successors (`notes/normalisation.md`, Section 2.2), with `λ = 1` it is what form (a)
of question B2 reads.

* `lam`: the parameter `λ`
* `ℓ`: the law of `L`

The result is the sure value of `L` that is as good as `ℓ`. -/
noncomputable def certEquiv (lam : ℝ) (ℓ : Meas ℝ ℝ) : ℝ :=
  if lam = 0 then ℓ.expect fun x => x
  else -(1 / lam) * Real.logb 2 (ℓ.expect fun x => (2 : ℝ) ^ (-(lam * x)))

/-- The **generator** of `certEquiv lam`: the strictly increasing function whose expectation it
keeps, `x` for `λ = 0` and `−(1/λ) 2^(−λx)` for `λ ≠ 0`. A device for the proofs.

* `lam`: the parameter `λ`
* `x`: a value of `L`

The result is a real number. -/
noncomputable def certGen (lam x : ℝ) : ℝ :=
  if lam = 0 then x else -(1 / lam) * (2 : ℝ) ^ (-(lam * x))

/-- The laws of `L` are the lotteries on the real line.

* `ℓ`: a finite measure on the reals

The result is the equivalence of the two descriptions. -/
theorem mem_finLotteries_univ {ℓ : Meas ℝ ℝ} : ℓ ∈ finLotteries univ ↔ ℓ.IsProb :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun _ _ => mem_univ _⟩⟩

/-- A mixture of two probabilities is one.

* `ℓ₁`, `ℓ₂`: the two laws
* `h₁`, `h₂`: they are probabilities
* `α`: the weight of the first
* `hα`: `α` is in `[0, 1]`

The result is that the mixture is a probability. -/
theorem isProb_mix {ℓ₁ ℓ₂ : Meas ℝ ℝ} (h₁ : ℓ₁.IsProb) (h₂ : ℓ₂.IsProb) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) : Meas.IsProb (α • ℓ₁ + (1 - α) • ℓ₂) :=
  mem_finLotteries_univ.1
    (mix_mem_finLotteries (mem_finLotteries_univ.2 h₁) (mem_finLotteries_univ.2 h₂) hα)

/-- The expectation under a mixture.

* `ℓ₁`, `ℓ₂`: the two laws
* `α`: the weight of the first
* `f`: the function

The result is `α E₁ f + (1 − α) E₂ f`. -/
theorem expect_mix (ℓ₁ ℓ₂ : Meas ℝ ℝ) (α : ℝ) (f : ℝ → ℝ) :
    (α • ℓ₁ + (1 - α) • ℓ₂ : Meas ℝ ℝ).expect f = α * ℓ₁.expect f + (1 - α) * ℓ₂.expect f := by
  rw [Meas.expect_add, Meas.expect_smul, Meas.expect_smul, smul_eq_mul, smul_eq_mul]

/-- The expectation of an affine function of `f` under a probability.

* `ℓ`: the law
* `hℓ`: it is a probability
* `A`, `B`: the coefficients
* `f`: the function

The result is `E (A f + B) = A E f + B`. -/
theorem expect_affine {ℓ : Meas ℝ ℝ} (hℓ : ℓ.IsProb) (A B : ℝ) (f : ℝ → ℝ) :
    (ℓ.expect fun x => A * f x + B) = A * ℓ.expect f + B :=
  lotteryExp_affine f A B hℓ.2

/-- The expectation of a positive function under a probability is positive.

* `ℓ`: the law
* `hℓ`: it is a probability
* `f`: the function
* `hf`: `f` is positive

The result is `0 < ℓ.expect f`. -/
theorem expect_pos_of_pos {ℓ : Meas ℝ ℝ} (hℓ : ℓ.IsProb) {f : ℝ → ℝ} (hf : ∀ x, 0 < f x) :
    0 < ℓ.expect f := by
  have hne : ℓ.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h1 := hℓ.2
    rw [Meas.mass, Finsupp.sum, h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  exact Finset.sum_pos (fun x hx => mul_pos (lt_of_le_of_ne (hℓ.1 x)
    (Finsupp.mem_support_iff.1 hx).symm) (hf x)) hne

/-- The generator is strictly increasing.

* `lam`: the parameter

The result is `StrictMono (certGen lam)`. -/
theorem certGen_strictMono (lam : ℝ) : StrictMono (certGen lam) := by
  intro x y hxy
  by_cases h : lam = 0
  · simpa only [certGen, ite_eq_left h] using hxy
  · simp only [certGen, ite_eq_right h, neg_mul, neg_lt_neg_iff]
    rcases lt_or_gt_of_ne h with h0 | h0
    · refine mul_lt_mul_of_neg_left ?_ (one_div_neg.2 h0)
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by nlinarith)
    · refine mul_lt_mul_of_pos_left ?_ (one_div_pos.2 h0)
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by nlinarith)

/-- A shift of the argument is an affine change of the generator.

* `lam`: the parameter
* `t`: the shift

The result is two coefficients with `certGen lam (x + t) = A * certGen lam x + B`. -/
theorem certGen_shift (lam t : ℝ) :
    ∃ A B : ℝ, ∀ x, certGen lam (x + t) = A * certGen lam x + B := by
  by_cases h : lam = 0
  · exact ⟨1, t, fun x => by simp only [certGen, ite_eq_left h, one_mul]⟩
  · refine ⟨(2 : ℝ) ^ (-(lam * t)), 0, fun x => ?_⟩
    simp only [certGen, ite_eq_right h]
    rw [mul_add, neg_add, Real.rpow_add two_pos]
    ring

/-- **The certainty equivalent keeps the expectation of the generator.**

* `lam`: the parameter
* `ℓ`: the law
* `hℓ`: it is a probability

The result is `certGen lam (certEquiv lam ℓ) = E_ℓ (certGen lam)`. -/
theorem certGen_certEquiv (lam : ℝ) {ℓ : Meas ℝ ℝ} (hℓ : ℓ.IsProb) :
    certGen lam (certEquiv lam ℓ) = ℓ.expect (certGen lam) := by
  by_cases h : lam = 0
  · have e : certGen lam = fun x => x := funext fun x => by simp only [certGen, ite_eq_left h]
    rw [e, certEquiv, ite_eq_left h]
  · have hpos := expect_pos_of_pos hℓ fun x => Real.rpow_pos_of_pos two_pos (-(lam * x))
    have e : certGen lam = fun x => -(1 / lam) * (2 : ℝ) ^ (-(lam * x)) + 0 := funext fun x => by
      simp only [certGen, ite_eq_right h, add_zero]
    rw [e, expect_affine hℓ, certEquiv, ite_eq_right h]
    beta_reduce
    rw [show -(lam * (-(1 / lam) * Real.logb 2 (ℓ.expect fun x => (2 : ℝ) ^ (-(lam * x))))) =
      Real.logb 2 (ℓ.expect fun x => (2 : ℝ) ^ (-(lam * x))) by field_simp,
      Real.rpow_logb two_pos (by norm_num) hpos]

/-! ### The characterisation -/

/-- A function that keeps the expectation of a strictly increasing generator, for which a shift is
an affine change, meets (M1) to (M4).

* `m`: a function of laws
* `f`: the generator
* `hf`: `f` is strictly increasing
* `hsh`: a shift of the argument of `f` is an affine change of `f`
* `h`: `f (m ℓ) = E_ℓ f` for every law

The result is `IsCertEquiv m`. -/
theorem isCertEquiv_of_generator {m : Meas ℝ ℝ → ℝ} {f : ℝ → ℝ} (hf : StrictMono f)
    (hsh : ∀ t, ∃ A B : ℝ, ∀ x, f (x + t) = A * f x + B)
    (h : ∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → f (m ℓ) = ℓ.expect f) : IsCertEquiv m where
  sure x := hf.injective (by rw [h _ (Meas.isProb_pure x), Meas.expect_pure])
  mono ρ hρ x y hxy α hα := by
    have hI : α ∈ Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2.le⟩
    rw [← hf.lt_iff_lt, h _ (isProb_mix (Meas.isProb_pure x) hρ hI),
      h _ (isProb_mix (Meas.isProb_pure y) hρ hI), expect_mix, expect_mix, Meas.expect_pure,
      Meas.expect_pure]
    have := mul_lt_mul_of_pos_left (hf hxy) hα.1
    linarith
  subst ℓ₁ ℓ₂ ρ h₁ h₂ hρ α hα e := by
    have hI : α ∈ Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2.le⟩
    refine hf.injective ?_
    rw [h _ (isProb_mix h₁ hρ hI), h _ (isProb_mix h₂ hρ hI), expect_mix, expect_mix, ← h _ h₁,
      ← h _ h₂, e]
  shift ℓ hℓ t := by
    obtain ⟨A, B, hAB⟩ := hsh t
    refine hf.injective ?_
    rw [h _ (hℓ.map _), Meas.expect_map, hAB, h _ hℓ, ← expect_affine hℓ]
    exact Meas.expect_congr fun x _ => hAB x

/-- Every member of the family is a certainty equivalent.

* `lam`: the parameter

The result is `IsCertEquiv (certEquiv lam)`. -/
theorem certEquiv_isCertEquiv (lam : ℝ) : IsCertEquiv (certEquiv lam) :=
  isCertEquiv_of_generator (certGen_strictMono lam) (certGen_shift lam) fun _ hℓ =>
    certGen_certEquiv lam hℓ

/-- **The certainty equivalents of laws of `L`**: the axioms (M1) to (M4) hold exactly for the
family `−(1/λ) log₂ E 2^(−λL)`, with the mean for `λ = 0`.

* `m`: a function of laws of `L`

The result is the equivalence; `m` is a member of the family at every law. -/
theorem certEquiv_iff (m : Meas ℝ ℝ → ℝ) :
    IsCertEquiv m ↔ ∃ lam : ℝ, ∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → m ℓ = certEquiv lam ℓ := by
  constructor
  · intro h
    rcases certEquiv_forms_uncond (m := m) h.sure
      (fun ρ hρ x y hxy α hα => h.mono ρ (mem_finLotteries_univ.1 hρ) x y hxy α hα)
      (fun ℓ₁ h₁ ℓ₂ h₂ ρ hρ α hα e => h.subst ℓ₁ ℓ₂ ρ (mem_finLotteries_univ.1 h₁)
        (mem_finLotteries_univ.1 h₂) (mem_finLotteries_univ.1 hρ) α hα e)
      (fun ℓ hℓ t => h.shift ℓ (mem_finLotteries_univ.1 hℓ) t) with h0 | ⟨lam, hl, h1⟩
    · refine ⟨0, fun ℓ hℓ => ?_⟩
      rw [certEquiv, ite_eq_left rfl]
      exact h0 ℓ (mem_finLotteries_univ.2 hℓ)
    · refine ⟨lam, fun ℓ hℓ => ?_⟩
      rw [certEquiv, ite_eq_right hl]
      exact h1 ℓ (mem_finLotteries_univ.2 hℓ)
  · rintro ⟨lam, h⟩
    exact isCertEquiv_of_generator (certGen_strictMono lam) (certGen_shift lam) fun ℓ hℓ => by
      rw [h ℓ hℓ, certGen_certEquiv lam hℓ]

/-! ### The parameter is determined; laws of laws -/

/-- For `λ ≠ 0` the equivalent, read at the count level, is the expected count.

* `lam`: the parameter
* `h`: `lam` is not 0
* `ℓ`: the law
* `hℓ`: it is a probability

The result is `2 ^ (−(λ m)) = E 2 ^ (−(λ L))` for `m = certEquiv lam ℓ`. -/
theorem two_rpow_certEquiv {lam : ℝ} (h : lam ≠ 0) {ℓ : Meas ℝ ℝ} (hℓ : ℓ.IsProb) :
    (2 : ℝ) ^ (-(lam * certEquiv lam ℓ)) = ℓ.expect fun x => (2 : ℝ) ^ (-(lam * x)) := by
  have hpos := expect_pos_of_pos hℓ fun x => Real.rpow_pos_of_pos two_pos (-(lam * x))
  rw [certEquiv, ite_eq_right h, show -(lam * (-(1 / lam) *
    Real.logb 2 (ℓ.expect fun x => (2 : ℝ) ^ (-(lam * x))))) =
      Real.logb 2 (ℓ.expect fun x => (2 : ℝ) ^ (-(lam * x))) by field_simp,
    Real.rpow_logb two_pos (by norm_num) hpos]

/-- The power of the mean of 1 and 3 is the mean of the powers for the exponents 0 and 1 only.

* `p`: the exponent
* `h0`, `h1`: `p` is not 0 and not 1

The result is `2 ^ p ≠ (1 + 3 ^ p) / 2`. -/
theorem two_rpow_ne_mean {p : ℝ} (h0 : p ≠ 0) (h1 : p ≠ 1) :
    (2 : ℝ) ^ p ≠ (1 + (3 : ℝ) ^ p) / 2 := by
  intro e
  have h3 : (0 : ℝ) < 3 := by norm_num
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · have hs : 0 < √(3 : ℝ) := Real.sqrt_pos.2 h3
    have h1 := Real.rpow_lt_rpow_of_neg hs ((Real.sqrt_lt' two_pos).2 (by norm_num)) hneg
    have h2 : (3 : ℝ) ^ p = √(3 : ℝ) ^ p * √(3 : ℝ) ^ p := by
      rw [← Real.mul_rpow hs.le hs.le, Real.mul_self_sqrt h3.le]
    rw [h2] at e
    linarith [sq_nonneg (√(3 : ℝ) ^ p - 1)]
  · rcases lt_or_gt_of_ne h1 with h | h
    · exact ((two_rpow_mean hpos).2 h).ne e.symm
    · exact ((two_rpow_mean hpos).1 h).ne e

/-- **The parameter `λ` is determined** by the certainty equivalent; a fair coin on two values of
`L` tells any two parameters apart.

* `lam`, `lam'`: two parameters
* `h`: the two certainty equivalents agree at every law

The result is `lam = lam'`. -/
theorem certEquiv_unique {lam lam' : ℝ}
    (h : ∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → certEquiv lam ℓ = certEquiv lam' ℓ) : lam = lam' := by
  -- the coin on `0` and `x`
  obtain ⟨C, hC⟩ : ∃ C : ℝ → Meas ℝ ℝ, ∀ x, C x =
      (1 / 2 : ℝ) • Meas.pure 0 + (1 - 1 / 2 : ℝ) • Meas.pure x := ⟨_, fun _ => rfl⟩
  have hCp : ∀ x, (C x).IsProb := fun x => by
    rw [hC]
    exact isProb_mix (Meas.isProb_pure 0) (Meas.isProb_pure x) ⟨by norm_num, by norm_num⟩
  have hCe : ∀ x (f : ℝ → ℝ), (C x).expect f = (f 0 + f x) / 2 := fun x f => by
    rw [hC, expect_mix, Meas.expect_pure, Meas.expect_pure]
    ring
  -- the mean against another member
  have zero : ∀ mu : ℝ, mu ≠ 0 → certEquiv 0 (C 1) ≠ certEquiv mu (C 1) := by
    intro mu hmu e
    have e1 := two_rpow_certEquiv hmu (hCp 1)
    rw [← e, certEquiv, ite_eq_left rfl, hCe, hCe] at e1
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (2 : ℝ) ^ (-(mu * ((0 + 1) / 2))) := ⟨_, rfl⟩
    have huu : (2 : ℝ) ^ (-(mu * 1)) = u * u := by
      rw [hu, ← Real.rpow_add two_pos]
      congr 1
      ring
    rw [huu, ← hu, mul_zero, neg_zero, Real.rpow_zero] at e1
    have hsq : (u - 1) ^ 2 = 0 := by linear_combination -2 * e1
    have h1 : u = 1 := by linarith [pow_eq_zero_iff two_ne_zero |>.1 hsq]
    have h2 := (Real.rpow_right_inj two_pos (by norm_num)).1
      ((hu.symm.trans h1).trans (Real.rpow_zero 2).symm)
    exact hmu (by linarith)
  by_cases h0 : lam = 0
  · by_contra hne
    exact zero lam' (fun e => hne (h0.trans e.symm)) (h0 ▸ h _ (hCp 1))
  by_cases h0' : lam' = 0
  · exact absurd (h0' ▸ h _ (hCp 1)).symm (zero lam h0)
  -- two parameters that are not 0: at the count level the coin has the values 1 and 3
  by_contra hne
  have hp : lam' / lam ≠ 1 := fun e => hne ((div_eq_one_iff_eq h0).1 e).symm
  have hp0 : lam' / lam ≠ 0 := div_ne_zero h0' h0
  have h3 : (0 : ℝ) < 3 := by norm_num
  obtain ⟨x, hx⟩ : ∃ x : ℝ, (2 : ℝ) ^ (-(lam * x)) = 3 := ⟨-(Real.logb 2 3 / lam), by
    rw [show -(lam * -(Real.logb 2 3 / lam)) = Real.logb 2 3 by field_simp,
      Real.rpow_logb two_pos (by norm_num) h3]⟩
  have hpow : ∀ y : ℝ, (2 : ℝ) ^ (-(lam' * y)) = ((2 : ℝ) ^ (-(lam * y))) ^ (lam' / lam) :=
    fun y => by
      rw [← Real.rpow_mul two_pos.le]
      congr 1
      field_simp
  have e1 := two_rpow_certEquiv h0 (hCp x)
  have e2 := two_rpow_certEquiv h0' (hCp x)
  rw [hCe, hx, mul_zero, neg_zero, Real.rpow_zero, h _ (hCp x)] at e1
  rw [hpow, e1, hCe, hpow x, hx, mul_zero, neg_zero, Real.rpow_zero] at e2
  rw [show ((1 : ℝ) + 3) / 2 = 2 by norm_num] at e2
  exact two_rpow_ne_mean hp0 hp e2

/-- **Laws of laws**: every member of the family can be computed in stages. If a first draw picks
one of several laws of `L`, the equivalent of the whole is that of the equivalents of the parts.
So this kind of recursion singles out no parameter `λ`.

* `ι`: the outcomes of the first draw
* `lam`: the parameter `λ`
* `P`: the law of the first draw
* `hP`: it is a probability
* `k`: the law of `L` after each outcome of the first draw
* `hk`: these laws are probabilities

The result is `m (P.bind k) = m (P.map (m ∘ k))` for `m = certEquiv lam`. -/
theorem certEquiv_tower {ι : Type} (lam : ℝ) {P : Meas ℝ ι} (hP : P.IsProb) {k : ι → Meas ℝ ℝ}
    (hk : ∀ i, (k i).IsProb) :
    certEquiv lam (P.bind k) = certEquiv lam (P.map fun i => certEquiv lam (k i)) := by
  refine (certGen_strictMono lam).injective ?_
  rw [certGen_certEquiv lam (hP.bind fun i _ => hk i), certGen_certEquiv lam (hP.map _),
    Meas.expect_bind, Meas.expect_map]
  exact Meas.expect_congr fun i _ => (certGen_certEquiv lam (hk i)).symm

end SafeAgents
