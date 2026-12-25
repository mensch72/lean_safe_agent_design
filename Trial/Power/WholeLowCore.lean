import Trial.Power.WholeLowCut

/-!
# Trial: from the axioms on long-term power to the rule of the note

For the definitions of `WholeLowRule.lean`. The theorem `lowRule_of_axioms`: a rule for one move
that meets the axioms (L1) to (L6) is, on every law of a move, the rule of the note,
`2^(−η L) = E[(1 − a(D)) 2^(−η P) + a(D) 2^(−η L′)]`, for some `η > 0` and some discount `a`.

The steps, in this order:

1. A sure landing without a wait has its own value (`valueSure_zero`): from the cut axiom and
   (L4), so it is not an axiom of its own.
2. Chance alone (`isCertEquiv_chance`): the value of a chance move without a wait is a certainty
   equivalent in the sense of (M1) to (M4) of `CertEquiv.lean`. So it is the mean, or
   `−(1/λ) log₂ E 2^(−λ x)` for a number `λ ≠ 0`. No continuity is assumed.
3. Chance after and before a wait (`exists_affine`): the generator of that mean, read after a
   sure wait at constant power, is an affine function of the generator before it.
4. The common shift and the steady state fix the coefficients (`exists_coef`):
   `φ(W(p, d, x)) = A φ(x) + (1 − A) φ(p)` with `φ(x) = 2^(−λ x)` and one number `A` for each wait.
5. The cut of a wait makes `A` a product, (L4) puts it between 0 and 1, and (L6) excludes the mean
   and `λ < 0`.

The exponent of the chance and that of the wait are the same number `η`: this is step 3, not an
assumption.

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace WholeLow

/-! ### The powerlessness of a power -/

/-- powerlessness is positive.

* `η`: the exponent
* `x`: the power

The result is `0 < lowOf η x`. -/
theorem lowOf_pos (η x : ℝ) : 0 < lowOf η x := Real.rpow_pos_of_pos two_pos _

/-- the powerlessness of the power 0 is 1.

* `η`: the exponent

The result is `lowOf η 0 = 1`. -/
theorem lowOf_zero (η : ℝ) : lowOf η 0 = 1 := by simp [lowOf]

/-- the powerlessness of a sum is the product.

* `η`: the exponent
* `x`, `y`: two powers

The result is `lowOf η (x + y) = lowOf η x * lowOf η y`. -/
theorem lowOf_add (η x y : ℝ) : lowOf η (x + y) = lowOf η x * lowOf η y := by
  unfold lowOf
  rw [← Real.rpow_add two_pos]
  congr 1
  ring

/-- the logarithm gives the power back.

* `η`: the exponent (implicit)
* `hη`: it is not 0
* `x`: the power

The result is `levelL η (lowOf η x) = x`. -/
theorem levelL_lowOf {η : ℝ} (hη : η ≠ 0) (x : ℝ) : levelL η (lowOf η x) = x := by
  unfold levelL lowOf
  rw [Real.logb_rpow two_pos (by norm_num)]
  field_simp

/-- every positive number is the powerlessness of a power, that of its level L.

* `η`: the exponent (implicit)
* `hη`: it is not 0
* `y`: the number (implicit)
* `hy`: it is positive

The result is `lowOf η (levelL η y) = y`. -/
theorem lowOf_levelL {η : ℝ} (hη : η ≠ 0) {y : ℝ} (hy : 0 < y) : lowOf η (levelL η y) = y :=
  two_rpow_neg_levelL hη hy

/-- powerlessness determines the power.

* `η`: the exponent (implicit)
* `hη`: it is not 0
* `x`, `y`: two powers (implicit)
* `h`: their powerlessness is the same

The result is `x = y`. -/
theorem lowOf_inj {η : ℝ} (hη : η ≠ 0) {x y : ℝ} (h : lowOf η x = lowOf η y) : x = y := by
  rw [← levelL_lowOf hη x, h, levelL_lowOf hη]

/-- for a positive exponent more power is less powerlessness.

* `η`: the exponent (implicit)
* `hη`: it is positive
* `x`, `y`: two powers (implicit)

The result is `lowOf η y < lowOf η x ↔ x < y`. -/
theorem lowOf_lt_iff {η : ℝ} (hη : 0 < η) {x y : ℝ} : lowOf η y < lowOf η x ↔ x < y := by
  unfold lowOf
  rw [Real.rpow_lt_rpow_left_iff one_lt_two, neg_lt_neg_iff, mul_lt_mul_iff_right₀ hη]

/-- for a negative exponent `lowOf` increases with the power.

* `η`: the exponent (implicit)
* `hη`: it is negative
* `x`, `y`: two powers (implicit)

The result is `lowOf η x < lowOf η y ↔ x < y`. -/
theorem lowOf_lt_iff_neg {η : ℝ} (hη : η < 0) {x y : ℝ} : lowOf η x < lowOf η y ↔ x < y := by
  unfold lowOf
  rw [Real.rpow_lt_rpow_left_iff one_lt_two, neg_lt_neg_iff]
  exact mul_lt_mul_left_of_neg hη

/-! ### Mixtures -/

/-- a mixture of two probabilities is one, on any outcomes.

* `α`: the outcomes (implicit)
* `d`, `d'`: the two laws (implicit)
* `h`, `h'`: they are probabilities
* `q`: the weight of the first (implicit)
* `hq`: it is in `[0, 1]`

The result is `Meas.IsProb (q • d + (1 - q) • d')`. -/
theorem isProb_mixture {α : Type} {d d' : Meas ℝ α} (h : Meas.IsProb d) (h' : Meas.IsProb d')
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) : Meas.IsProb (q • d + (1 - q) • d') := by
  refine ⟨fun a => ?_, ?_⟩
  · have h1 : 0 ≤ q * d a := mul_nonneg hq.1 (h.1 a)
    have h2 : 0 ≤ (1 - q) * d' a := mul_nonneg (by linarith [hq.2]) (h'.1 a)
    simpa using add_nonneg h1 h2
  · rw [Meas.mass_eq_expect, Meas.expect_add, Meas.expect_smul, Meas.expect_smul,
      ← Meas.mass_eq_expect, ← Meas.mass_eq_expect, h.2, h'.2]
    simp

/-- an outcome of a mixture of two sure outcomes is one of them.

* `α`: the outcomes (implicit)
* `x`, `y`: the two sure outcomes (implicit)
* `q`, `r`: their weights (implicit)
* `b`: an outcome (implicit)
* `h`: `b` is in the support of the mixture

The result is `b = x ∨ b = y`. -/
theorem eq_or_eq_of_mem_support {α : Type} {x y b : α} {q r : ℝ}
    (h : b ∈ (q • (Meas.pure x : Meas ℝ α) + r • Meas.pure y).support) : b = x ∨ b = y := by
  classical
  rcases Finset.mem_union.1 (Finsupp.support_add h) with h | h
  · exact Or.inl (eq_of_mem_support_pure (Finsupp.support_smul h))
  · exact Or.inr (eq_of_mem_support_pure (Finsupp.support_smul h))

/-- the image of a mixture is the mixture of the images.

* `α`, `β`: the outcomes (implicit)
* `f`: the map
* `d`, `d'`: the two laws
* `q`, `r`: their weights

The result is that equation. -/
theorem map_mixture {α β : Type} (f : α → β) (d d' : Meas ℝ α) (q r : ℝ) :
    Meas.map f (q • d + r • d') = q • Meas.map f d + r • Meas.map f d' := by
  simp only [Meas.map, Finsupp.mapDomain_add, Finsupp.mapDomain_smul]

/-! ### Step 1: a sure landing without a wait -/

variable {D : Type} [AddCommMonoid D] [PartialOrder D] {R : MoveRule D}

/-- the value of a sure move increases with the later value.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `R`: the rule (implicit)
* `h`: (L4) for the later value
* `p`: the present power
* `d`: the wait (implicit)
* `hd`: it is not negative

The result is `StrictMono (valueSure R p d)`. -/
theorem valueSure_strictMono (h : AxiomMonoLater R) (p : ℝ) {d : D} (hd : 0 ≤ d) :
    StrictMono (valueSure R p d) := by
  intro x y hxy
  have e : ∀ z : ℝ, (0 : Meas ℝ (D × ℝ)) + (1 : ℝ) • Meas.pure (d, z) = Meas.pure (d, z) :=
    fun z => by rw [zero_add, one_smul]
  have := h p 0 1 d x y one_pos hxy (by rw [e]; exact isMoveLaw_pure hd x)
    (by rw [e]; exact isMoveLaw_pure hd y)
  rwa [e, e] at this

/-- **A sure landing without a wait has its own value**: `W(p, 0, x) = x`. It follows from the cut
of a wait (`0 = 0 + 0`) and (L4).

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `R`: the rule (implicit)
* `h2`: a wait may be cut in two
* `h4`: (L4) for the later value
* `p`: the present power
* `x`: the later value

The result is `valueSure R p 0 x = x`. -/
theorem valueSure_zero (h2 : AxiomCutWait R) (h4 : AxiomMonoLater R) (p x : ℝ) :
    valueSure R p (0 : D) x = x := by
  have e := h2 p 0 0 x le_rfl le_rfl
  rw [add_zero] at e
  exact ((valueSure_strictMono h4 p le_rfl).injective e).symm

/-! ### Step 2: chance alone -/

/-- **Chance alone is a certainty equivalent**: under the axioms, the value of a chance move without
a wait meets (M1) to (M4) of `CertEquiv.lean`.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `R`: the rule (implicit)
* `h`: the axioms (L1) to (L6)
* `p`: the present power

The result is `IsCertEquiv (valueChance R p)`. -/
theorem isCertEquiv_chance (h : LowAxioms R) (p : ℝ) : IsCertEquiv (valueChance R p) where
  sure x := by
    rw [valueChance, afterWait, map_pure]
    exact valueSure_zero h.cut.cutWait h.monoLater p x
  mono ρ hρ x y hxy α hα := by
    have hI : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2.le⟩
    have e : ∀ z : ℝ, afterWait (0 : D) (α • Meas.pure z + (1 - α) • ρ) =
        (1 - α) • afterWait (0 : D) ρ + α • Meas.pure ((0 : D), z) := fun z => by
      rw [afterWait, map_mixture, map_pure, add_comm]
      rfl
    have hl : ∀ z : ℝ, IsMoveLaw
        ((1 - α) • afterWait (0 : D) ρ + α • Meas.pure ((0 : D), z)) := fun z => by
      rw [← e]
      exact isMoveLaw_afterWait le_rfl (isProb_mixture (Meas.isProb_pure z) hρ hI)
    have := h.monoLater p ((1 - α) • afterWait (0 : D) ρ) α 0 x y hα.1 hxy (hl x) (hl y)
    rwa [← e, ← e] at this
  subst ℓ₁ ℓ₂ ρ h₁ h₂ hρ α hα e := by
    have hI : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα.1.le, hα.2.le⟩
    have key : ∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → valueChance R p (α • ℓ + (1 - α) • ρ) =
        valueChance R p (α • Meas.pure (valueChance R p ℓ) +
          (1 - α) • Meas.pure (valueChance R p ρ)) := fun ℓ hℓ => by
      have e := h.cut.twoChances p (α • Meas.pure ℓ + (1 - α) • Meas.pure ρ)
        (isProb_mixture (Meas.isProb_pure _) (Meas.isProb_pure _) hI) fun μ hμ => by
          rcases eq_or_eq_of_mem_support hμ with rfl | rfl
          · exact hℓ
          · exact hρ
      rw [map_mixture, map_pure, map_pure] at e
      rw [← e]
      congr 1
      show _ = Meas.expect (α • Meas.pure ℓ + (1 - α) • Meas.pure ρ) id
      rw [Meas.expect_add, Meas.expect_smul, Meas.expect_smul, Meas.expect_pure,
        Meas.expect_pure]
      rfl
    rw [key ℓ₁ h₁, key ℓ₂ h₂, e]
  shift ℓ hℓ t := by
    have e := h.shift p t (afterWait 0 ℓ) (isMoveLaw_afterWait le_rfl hℓ)
    rw [afterWait, Meas.map_map] at e
    rw [h.noTime p (p + t) _ (hℓ.map _), valueChance, afterWait, Meas.map_map]
    exact e

/-! ### Step 3: chance after and before a wait -/

/-- a function `h` that keeps every mean that `g` keeps is an affine function of `g`.

* `g`, `h`: the two functions (implicit)
* `hg`: `g` is strictly increasing
* `H`: if `g z` is the expectation of `g` under a probability, then `h z` is that of `h`

The result is two numbers with `h x = A * g x + B` for all `x`. -/
theorem exists_affine {g h : ℝ → ℝ} (hg : StrictMono g)
    (H : ∀ (μ : Meas ℝ ℝ) (z : ℝ), μ.IsProb → g z = μ.expect g → h z = μ.expect h) :
    ∃ A B : ℝ, ∀ x, h x = A * g x + B := by
  -- three points in a row have values on a line
  have col : ∀ u v w : ℝ, u ≤ v → v ≤ w → u < w →
      (h v - h u) * (g w - g u) = (h w - h u) * (g v - g u) := fun u v w huv hvw huw => by
    have hpos : 0 < g w - g u := sub_pos.2 (hg huw)
    have h1 : 0 ≤ g v - g u := sub_nonneg.2 (hg.monotone huv)
    have h2 : g v - g u ≤ g w - g u := by linarith [hg.monotone hvw]
    have hq : (g v - g u) / (g w - g u) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg h1 hpos.le, (div_le_one hpos).2 h2⟩
    have hmul : (g v - g u) / (g w - g u) * (g w - g u) = g v - g u := div_mul_cancel₀ _ hpos.ne'
    have e := H _ v (isProb_mixture (Meas.isProb_pure w) (Meas.isProb_pure u) hq) (by
      rw [expect_mix, Meas.expect_pure, Meas.expect_pure]
      linarith)
    rw [expect_mix, Meas.expect_pure, Meas.expect_pure] at e
    calc (h v - h u) * (g w - g u)
        = (g v - g u) / (g w - g u) * (g w - g u) * (h w - h u) := by rw [e]; ring
      _ = (h w - h u) * (g v - g u) := by rw [hmul]; ring
  have hδ : g 1 - g 0 ≠ 0 := (sub_pos.2 (hg one_pos)).ne'
  refine ⟨(h 1 - h 0) / (g 1 - g 0), h 0 - (h 1 - h 0) / (g 1 - g 0) * g 0, fun x => ?_⟩
  have main : (h x - h 0) * (g 1 - g 0) = (h 1 - h 0) * (g x - g 0) := by
    rcases le_total x 0 with hx | hx
    · linarith [col x 0 1 hx zero_le_one (by linarith)]
    · rcases le_total x 1 with hx1 | hx1
      · exact col 0 x 1 hx hx1 one_pos
      · exact (col 0 1 x zero_le_one hx1 (by linarith)).symm
  have : h x - h 0 = (h 1 - h 0) / (g 1 - g 0) * (g x - g 0) := by
    rw [div_mul_eq_mul_div, eq_div_iff hδ, main]
  linarith

/-- **The generator after a sure wait**: under the axioms, if the value of chance alone keeps the
expectation of the strictly increasing function `g`, then `g` of the value of a sure move is an
affine function of `g` of the later value.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `R`: the rule (implicit)
* `h`: the axioms (L1) to (L6)
* `g`: the generator (implicit)
* `hg`: `g` is strictly increasing
* `p`: the present power
* `hgen`: `g` of the value of a chance move is the expectation of `g`
* `d`: the wait (implicit)
* `hd`: it is not negative

The result is two numbers with `g (valueSure R p d x) = A * g x + B` for all `x`. -/
theorem exists_affine_sure (h : LowAxioms R) {g : ℝ → ℝ} (hg : StrictMono g) (p : ℝ)
    (hgen : ∀ μ : Meas ℝ ℝ, μ.IsProb → g (valueChance R p μ) = μ.expect g) {d : D} (hd : 0 ≤ d) :
    ∃ A B : ℝ, ∀ x, g (valueSure R p d x) = A * g x + B := by
  refine exists_affine (h := fun x => g (valueSure R p d x)) hg fun μ z hμ hz => ?_
  have ez : z = valueChance R p μ := hg.injective (hz.trans (hgen μ hμ).symm)
  have e := (h.cut.chanceAfter p d μ hd hμ).symm.trans
    (h.cut.chanceBefore p _ (isMoveLaw_afterWait hd hμ))
  rw [afterWait, Meas.map_map] at e
  show g (valueSure R p d z) = _
  rw [ez, e, hgen _ (hμ.map _), Meas.expect_map]
  rfl

/-! ### Step 4: the coefficients -/

/-- the value of a sure move at the present power `p` from that at the present power 0.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `R`: the rule (implicit)
* `h`: (L3)
* `p`: the present power
* `d`: the wait (implicit)
* `hd`: it is not negative
* `x`: the later value

The result is `valueSure R p d x = valueSure R 0 d (x - p) + p`. -/
theorem valueSure_shift (h : AxiomShift R) (p : ℝ) {d : D} (hd : 0 ≤ d) (x : ℝ) :
    valueSure R p d x = valueSure R 0 d (x - p) + p := by
  have e := h 0 p _ (isMoveLaw_pure hd (x - p))
  rw [map_pure, zero_add] at e
  simp only [sub_add_cancel] at e
  exact e

/-- **The coefficients of a sure move**: under the axioms, if the value of chance alone is that of
the exponent `lam ≠ 0`, then for each wait there is one number `A` with
`φ(W(p, d, x)) = A φ(x) + (1 − A) φ(p)`, `φ = lowOf lam`.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `R`: the rule (implicit)
* `h`: the axioms (L1) to (L6)
* `lam`: the exponent (implicit)
* `hl`: it is not 0
* `hgen`: `φ` of the value of a chance move is the expectation of `φ`
* `d`: the wait
* `hd`: it is not negative

The result is that number. -/
theorem exists_coef (h : LowAxioms R) {lam : ℝ} (hl : lam ≠ 0)
    (hgen : ∀ μ : Meas ℝ ℝ, μ.IsProb → valueChance R 0 μ = certEquiv lam μ) (d : D)
    (hd : 0 ≤ d) : ∃ A : ℝ, ∀ p x : ℝ,
      lowOf lam (valueSure R p d x) = A * lowOf lam x + (1 - A) * lowOf lam p := by
  obtain ⟨A, B, hAB⟩ := exists_affine_sure h (certGen_strictMono lam) 0
    (fun μ hμ => by rw [hgen μ hμ, certGen_certEquiv lam hμ]) hd
  have hg : ∀ x, certGen lam x = -(1 / lam) * lowOf lam x := fun x => by
    simp only [certGen, ite_eq_right hl]
    rfl
  have h1 : ∀ x, lowOf lam (valueSure R 0 d x) = A * lowOf lam x + -(lam * B) := fun x => by
    have e := hAB x
    rw [hg, hg] at e
    have e' : -lam * (-(1 / lam) * lowOf lam (valueSure R 0 d x)) =
        -lam * (A * (-(1 / lam) * lowOf lam x) + B) := by rw [e]
    have hc : -lam * -(1 / lam) = 1 := by field_simp
    calc lowOf lam (valueSure R 0 d x)
        = -lam * -(1 / lam) * lowOf lam (valueSure R 0 d x) := by rw [hc, one_mul]
      _ = -lam * -(1 / lam) * (A * lowOf lam x) + -lam * B := by linarith
      _ = A * lowOf lam x + -(lam * B) := by rw [hc]; ring
  have h0 : 1 = A + -(lam * B) := by
    have e := h1 0
    rwa [h.steady 0 d hd, lowOf_zero, mul_one] at e
  refine ⟨A, fun p x => ?_⟩
  rw [valueSure_shift h.shift p hd x, lowOf_add, h1 (x - p)]
  have hx : lowOf lam (x - p) * lowOf lam p = lowOf lam x := by
    rw [← lowOf_add, sub_add_cancel]
  calc (A * lowOf lam (x - p) + -(lam * B)) * lowOf lam p
      = A * (lowOf lam (x - p) * lowOf lam p) + -(lam * B) * lowOf lam p := by ring
    _ = A * lowOf lam x + (1 - A) * lowOf lam p := by rw [hx, show -(lam * B) = 1 - A by linarith]

/-! ### Step 5: the exponent is positive, the coefficients are a discount -/

/-- the mean is excluded by (L6): the value of chance alone is not the expectation.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `R`: the rule (implicit)
* `h`: the axioms (L1) to (L6)
* `hgen`: the value of a chance move is the expectation

The result is a contradiction. -/
theorem not_mean (h : LowAxioms R)
    (hgen : ∀ μ : Meas ℝ ℝ, μ.IsProb → valueChance R 0 μ = certEquiv 0 μ) : False := by
  obtain ⟨d, hd, x, C, hC⟩ := h.noComp
  obtain ⟨A, B, hAB⟩ := exists_affine_sure h (g := fun x => x) strictMono_id 0
    (fun μ hμ => by rw [hgen μ hμ, certEquiv, ite_eq_left rfl]) hd.le
  have hB : B = 0 := by
    have e := hAB 0
    rw [h.steady 0 d hd.le] at e
    linarith
  have hW : ∀ p y, valueSure R p d y = A * (y - p) + p := fun p y => by
    rw [valueSure_shift h.shift p hd.le y]
    linarith [hAB (y - p)]
  have hA : A < 1 := by
    have e := h.monoPower 0 1 d x one_pos hd
    rw [hW, hW] at e
    linarith
  have e := hC ((C - A * x + 1) / (1 - A))
  rw [hW] at e
  have e1 : (C - A * x + 1) / (1 - A) * (1 - A) = C - A * x + 1 :=
    div_mul_cancel₀ _ (by linarith)
  linarith

/-- a negative exponent is excluded by (L6).

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `R`: the rule (implicit)
* `h`: the axioms (L1) to (L6)
* `lam`: the exponent (implicit)
* `hl`: it is negative
* `d`: the wait of (L6) (implicit)
* `hd`: it is positive
* `x`, `C`: the later value and the bound of (L6) (implicit)
* `hC`: the bound holds
* `A`: the coefficient of that wait (implicit)
* `hA`: the equation of the coefficient

The result is a contradiction. -/
theorem not_neg_exponent (h : LowAxioms R) {lam : ℝ} (hl : lam < 0) {d : D} (hd : 0 < d)
    {x C : ℝ} (hC : ∀ p, valueSure R p d x ≤ C) {A : ℝ}
    (hA : ∀ p y : ℝ,
      lowOf lam (valueSure R p d y) = A * lowOf lam y + (1 - A) * lowOf lam p) : False := by
  have hlt : lowOf lam 0 < lowOf lam 1 := (lowOf_lt_iff_neg hl).2 one_pos
  have hA0 : 0 < A := by
    have e := (lowOf_lt_iff_neg hl).2 (valueSure_strictMono h.monoLater 0 hd.le one_pos)
    rw [hA, hA] at e
    by_contra hneg
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (sub_pos.2 hlt).le]
  have hA1 : 0 < 1 - A := by
    have e := (lowOf_lt_iff_neg hl).2 (h.monoPower 0 1 d x one_pos hd)
    rw [hA, hA] at e
    by_contra hneg
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (sub_pos.2 hlt).le]
  have hy : 0 < (lowOf lam C + 1) / (1 - A) := div_pos (by linarith [lowOf_pos lam C]) hA1
  have e := (lowOf_lt_iff_neg hl).not.2 (not_lt.2 (hC (levelL lam ((lowOf lam C + 1) / (1 - A)))))
  rw [hA, lowOf_levelL hl.ne hy, mul_div_cancel₀ _ hA1.ne'] at e
  linarith [mul_pos hA0 (lowOf_pos lam x)]

/-- **From the axioms to the rule of the note**: a rule for one move that meets (L1) to (L6) is, on
every law of a move, `L = −(1/η) log₂ E[(1 − a(D)) 2^(−η P) + a(D) 2^(−η L′)]` for some exponent
`η > 0` and some discount `a`.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`, `[IsOrderedAddMonoid D]`: the durations
* `R`: the rule (implicit)
* `h`: the axioms (L1) to (L6)

The result is `η`, `a` and that equation. -/
theorem lowRule_of_axioms [IsOrderedAddMonoid D] (h : LowAxioms R) :
    ∃ (η : ℝ) (a : D → ℝ), 0 < η ∧ IsDisc a ∧
      ∀ (p : ℝ) (lam : Meas ℝ (D × ℝ)), IsMoveLaw lam → R p lam = lowRule η a p lam := by
  obtain ⟨η, hgen⟩ := (certEquiv_iff _).1 (isCertEquiv_chance h 0)
  rcases eq_or_ne η 0 with rfl | hne
  · exact absurd hgen fun hgen => not_mean h hgen
  choose! a ha using exists_coef h hne hgen
  have hη : 0 < η := by
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · obtain ⟨d, hd, x, C, hC⟩ := h.noComp
      exact absurd (ha d hd.le) fun e => not_neg_exponent h hneg hd hC e
    · exact hpos
  have hlt : lowOf η 1 < lowOf η 0 := (lowOf_lt_iff hη).2 one_pos
  refine ⟨η, a, hη, ⟨?_, fun d d' hd hd' => ?_, fun d hd => ?_, fun d hd => ?_⟩,
    fun p lam hlam => ?_⟩
  · have e := ha 0 le_rfl 0 1
    rw [valueSure_zero h.cut.cutWait h.monoLater] at e
    have e' : (1 - a 0) * (lowOf η 0 - lowOf η 1) = 0 := by linarith
    rcases mul_eq_zero.1 e' with e' | e'
    · linarith
    · linarith
  · have e := ha (d + d') (add_nonneg hd hd') 0 1
    rw [h.cut.cutWait 0 d d' 1 hd hd', ha d hd, ha d' hd'] at e
    have e' : (a (d + d') - a d * a d') * (lowOf η 0 - lowOf η 1) = 0 := by linarith
    rcases mul_eq_zero.1 e' with e' | e'
    · linarith
    · linarith
  · have e := (lowOf_lt_iff hη).2 (valueSure_strictMono h.monoLater 0 hd.le one_pos)
    rw [ha d hd.le, ha d hd.le] at e
    by_contra hneg
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (sub_pos.2 hlt).le]
  · have e := (lowOf_lt_iff hη).2 (h.monoPower 0 1 d 0 one_pos hd)
    rw [ha d hd.le, ha d hd.le] at e
    by_contra hneg
    nlinarith [mul_nonneg (by linarith [not_lt.1 hneg] : 0 ≤ a d - 1) (sub_pos.2 hlt).le]
  · have hν : Meas.IsProb (Meas.map (fun m : D × ℝ => valueSure R p m.1 m.2) lam) := hlam.prob.map _
    have hg : ∀ x, certGen η x = -(1 / η) * lowOf η x := fun x => by
      simp only [certGen, ite_eq_right hne]
      rfl
    have e : certGen η (R p lam) =
        Meas.expect lam fun m => certGen η (valueSure R p m.1 m.2) := by
      rw [h.cut.chanceBefore p lam hlam, h.noTime p 0 _ hν, hgen _ hν, certGen_certEquiv η hν,
        Meas.expect_map]
    have e1 : lowOf η (R p lam) = lowMean η a p lam := by
      have hc : -(1 / η) ≠ 0 := neg_ne_zero.2 (one_div_ne_zero hne)
      refine mul_left_cancel₀ hc ?_
      rw [← hg, e, lowMean, ← smul_eq_mul, ← Meas.expect_smul_fun]
      refine Meas.expect_congr fun m hm => ?_
      rw [hg, ha m.1 (hlam.wait_nonneg m hm), smul_eq_mul]
      ring
    rw [lowRule, ← e1, levelL_lowOf hne]

end WholeLow

end SafeAgents
