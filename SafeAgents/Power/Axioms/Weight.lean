import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.NumberTheory.Real.Irrational

/-!
# The weight theorem (plan task 3.4)

Plan task 3.4 (Stage 3, Phase A; plan Section 5, "The weight theorem"), a characterisation in
the sense of task 3.8 for step G2 of `notes/power-axiomatics.md` (Section 3, weights on states):
if a weight `W ≥ 0` satisfies calibration (W1), `W p₀ = 1`, and invariance under unresolvable
refinement (W2) for all masses in `(0, 1]`, then `W p = (p / p₀) ^ (1 − ζ)` (the
trajectory-power note, Proposition 2). (W1) and (W2) are the *weight axioms* (default, register
GL-3). The version over ordered fields, for integer `ζ`, is in `WeightField.lean`.

* **The axioms.** `AxiomW1`, calibration, over any type with a one; `AxiomW2`, over ℝ with a
  real exponent `ζ`: a target of mass `p`, reached with discounted probability `q`, split into
  parts of masses `ps i > 0` with `∑ᵢ ps i = p`, each reached with `q ps i / p`, keeps its
  contribution, `W p q ^ ζ = ∑ᵢ W (ps i) (q ps i / p) ^ ζ`; `AxiomW2Binary`, the same for splits
  into two parts only.
* **The ranges.** `ζ` is any real number (the exponent of individual power): the proof uses no bound
  on it. `p₀ ∈ (0, 1]`, the human's precision; `p₀ ≤ 1` is needed, since for `p₀ > 1` (W1) says
  nothing on `(0, 1]` (`weightTheorem_counter_gt_one`). `q ∈ (0, 1]`, a discounted probability of a
  target that is reached; `q = 0` is left out, since `0 ^ ζ` is no real number for `ζ < 0`
  (Mathlib's value 0 there is a convention) and for `ζ > 0` it makes (W2) say nothing. The proof
  uses (W2) at `q = 1` only; the form meets it for every `q > 0`.
* **The Archimedean step** `weightAdditive_linear`, over any Archimedean ordered field: a
  function `H` that is additive on `(0, 1]` (`WeightAdditive`) and not negative there is linear
  there, `H p = p H 1`; with `weightAdditive_sum` (additivity over finite splits).
* **The theorem** `WeightTheorem`, proved as `weightTheorem`; (W2) as additivity of
  `H p = W p p ^ ζ` (`axiomW2_iff_additive`), the binary reading gives the same
  (`axiomW2_iff_binary`, `weightTheorem_binary`); without (W1), `W ≥ 0` and (W2) give exactly the
  weights `c p ^ (1 − ζ)`, `c ≥ 0` (`weight_nonneg_axiomW2_iff`).
* **Necessity** `weightTheorem_necessity`, and `weightTheorem_iff`: on `(0, 1]` the three
  hypotheses hold exactly for the form. **Independence**: without (W1) the weight 0
  (`weightTheorem_indep_W1`; every `c p ^ (1 − ζ)` with `c ≠ p₀ ^ (ζ − 1)`); without (W2) the
  indicator of `p₀` (`weightTheorem_indep_W2`); without `W ≥ 0` a weight from an additive
  non-linear `H`, the projection of ℝ onto `ℚ p₀` along a complement of ℚ-vector spaces (a Hamel
  basis; `weightTheorem_indep_nonneg`).

**Status**: every result is proved in Lean, with the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`).

**Proof**: (W2) makes `H p = W p p ^ ζ` additive on `(0, 1]`, and `W ≥ 0` makes
it not negative, hence linear; (W1) fixes the constant. The linearity is the Archimedean step:
`H` is monotone, `H r = r H 1` for rationals `r ∈ (0, 1]`, and a rational between `H p / H 1` and
`p` contradicts monotonicity unless `H p = p H 1`. The continuous Cauchy-type steps of
`Axiomatics/Steps.lean` (F2, F3, X1) and Mathlib's `map_real_smul` do not apply, since they ask
continuity, which the weight axioms do not give; monotonicity takes its place.
-/

namespace SafeAgents

/-! ### The axioms and additivity -/

/-- **Axiom (W1), calibration** (the trajectory-power note, Proposition 2; a weight axiom,
register GL-3): the weight is 1 at the precision `p₀`, `W p₀ = 1`.

* `K`: the scalars (ℝ in `WeightTheorem`, an ordered field in `WeightTheoremInt`)
* `[One K]`: `K` has a one
* `p₀`: the precision, the mass at which a target counts once
* `W`: the weight, a function of the mass

The result is that proposition. -/
def AxiomW1 {K : Type*} [One K] (p₀ : K) (W : K → K) : Prop :=
  W p₀ = 1

/-- **Additivity on `(0, 1]`**: `H (a + b) = H a + H b` for `a, b > 0` with `a + b ≤ 1`. Under
(W2) the function `H p = W p p ^ ζ` has it (`axiomW2_iff_additive`).

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `H`: the function

The result is that proposition. -/
def WeightAdditive {K : Type*} [Field K] [LinearOrder K] (H : K → K) : Prop :=
  ∀ a b : K, 0 < a → 0 < b → a + b ≤ 1 → H (a + b) = H a + H b

/-- **Additivity over finite splits**: a function additive on `(0, 1]` turns a sum of `n + 1`
positive masses of sum at most 1 into the sum of its values, by induction on `n`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `H`: the function
* `hH`: `H` is additive on `(0, 1]`
* `n`: the number of parts less one
* `ps`: the masses of the parts
* `hps`: every part has positive mass
* `hsum`: the masses sum to at most 1

The result is `H (∑ᵢ ps i) = ∑ᵢ H (ps i)`. -/
theorem weightAdditive_sum {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {H : K → K} (hH : WeightAdditive H) (n : ℕ) (ps : Fin (n + 1) → K) (hps : ∀ i, 0 < ps i)
    (hsum : ∑ i, ps i ≤ 1) : H (∑ i, ps i) = ∑ i, H (ps i) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hrest : 0 < ∑ i : Fin (m + 1), ps i.succ :=
      Finset.sum_pos (fun i _ => hps _) Finset.univ_nonempty
    rw [Fin.sum_univ_succ] at hsum
    rw [Fin.sum_univ_succ (f := ps), Fin.sum_univ_succ (f := fun i => H (ps i)),
      hH _ _ (hps 0) hrest hsum,
      ih (fun i => ps i.succ) (fun i => hps _) (by linarith [hps 0])]

/-- a function additive and not negative on `(0, 1]` is monotone there: `H b = H a + H (b − a)`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `H`: the function
* `hH`: `H` is additive on `(0, 1]`
* `hnn`: `H` is not negative on `(0, 1]`
* `a`, `b`: the two masses
* `ha`: `0 < a`
* `hab`: `a ≤ b`
* `hb`: `b ≤ 1`

The result is `H a ≤ H b`. -/
private theorem weight_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {H : K → K} (hH : WeightAdditive H) (hnn : ∀ p, 0 < p → p ≤ 1 → 0 ≤ H p) {a b : K}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) : H a ≤ H b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have h := hH a (b - a) ha (sub_pos.2 hlt) (by linarith)
    rw [add_sub_cancel] at h
    rw [h]
    linarith [hnn (b - a) (sub_pos.2 hlt) (by linarith)]

/-- a function additive on `(0, 1]` takes `(m + 1) x` to `(m + 1) H x` while `(m + 1) x ≤ 1`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `H`: the function
* `hH`: `H` is additive on `(0, 1]`
* `x`: the mass
* `hx`: `0 < x`
* `m`: the multiplier less one
* `hm`: `(m + 1) x ≤ 1`

The result is `H ((m + 1) x) = (m + 1) H x`. -/
private theorem weight_natMul {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {H : K → K} (hH : WeightAdditive H) {x : K} (hx : 0 < x) (m : ℕ)
    (hm : ((m : K) + 1) * x ≤ 1) : H (((m : K) + 1) * x) = ((m : K) + 1) * H x := by
  induction m with
  | zero => simp
  | succ k ih =>
    push_cast at hm ⊢
    have hk' : ((k : K) + 1) * x ≤ 1 := by nlinarith
    have hpos : 0 < ((k : K) + 1) * x := by positivity
    have h := hH (((k : K) + 1) * x) x hpos hx (by linarith)
    rw [show ((k : K) + 1 + 1) * x = ((k : K) + 1) * x + x by ring, h, ih hk']
    ring

/-- a function additive on `(0, 1]` is linear on the rationals there: with `r = (k + 1) / (j + 1)`,
`H 1 = (j + 1) H (1 / (j + 1))` and `H r = (k + 1) H (1 / (j + 1))`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `H`: the function
* `hH`: `H` is additive on `(0, 1]`
* `r`: the rational
* `hr`: `0 < r`
* `hr1`: `r ≤ 1` in `K`

The result is `H r = r H 1`. -/
private theorem weight_ratCast {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {H : K → K} (hH : WeightAdditive H) (r : ℚ) (hr : 0 < r) (hr1 : (r : K) ≤ 1) :
    H r = r * H 1 := by
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.2 hr).le
  have ha0 : a ≠ 0 := by
    rintro rfl
    have := Rat.num_pos.2 hr
    omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero r.den_nz
  have hrK : (r : K) = ((k : K) + 1) * (1 / ((j : K) + 1)) := by
    rw [Rat.cast_def, ha, hj]
    push_cast
    ring
  have hx : (0 : K) < 1 / ((j : K) + 1) := by positivity
  have h1 : ((j : K) + 1) * (1 / ((j : K) + 1)) = 1 := by field_simp
  have hH1 := weight_natMul hH hx j (by rw [h1])
  rw [h1] at hH1
  rw [hrK, weight_natMul hH hx k (by rw [← hrK]; exact hr1), hH1]
  field_simp

/-- **The Archimedean step**: over an Archimedean ordered field, a function that is additive and
not negative on `(0, 1]` is linear there. New here (Mathlib's Cauchy equation `map_real_smul`
asks continuity on the whole space); the proof: `H` is monotone, `H r = r H 1` for rationals
`r ∈ (0, 1]`, and if `H p ≠ p H 1` (with `H 1 > 0`; `H 1 = 0` gives `H = 0` by monotonicity) a
rational between `H p / H 1` and `p` contradicts monotonicity (`exists_rat_btwn`).

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[Archimedean K]`: `K` is Archimedean
* `H`: the function
* `hH`: `H` is additive on `(0, 1]`
* `hnn`: `H` is not negative on `(0, 1]`
* `p`: the mass
* `hp`: `0 < p`
* `hp1`: `p ≤ 1`

The result is `H p = p H 1`. -/
theorem weightAdditive_linear {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] {H : K → K} (hH : WeightAdditive H)
    (hnn : ∀ p, 0 < p → p ≤ 1 → 0 ≤ H p) (p : K) (hp : 0 < p) (hp1 : p ≤ 1) :
    H p = p * H 1 := by
  have hc : 0 ≤ H 1 := hnn 1 one_pos le_rfl
  rcases hc.eq_or_lt with hc0 | hcpos
  · have h1 := weight_mono hH hnn hp hp1 le_rfl
    rw [← hc0] at h1 ⊢
    linarith [hnn p hp hp1]
  rcases lt_trichotomy (H p) (p * H 1) with hlt | heq | hgt
  · exfalso
    have hlt' : max 0 (H p / H 1) < p := by
      refine max_lt hp ?_
      rw [div_lt_iff₀ hcpos]
      exact hlt
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt'
    have hr0 : (0 : K) < r := lt_of_le_of_lt (le_max_left _ _) hr1
    have hrq : H (r : K) = r * H 1 := weight_ratCast hH r (by exact_mod_cast hr0) (by linarith)
    have hmono := weight_mono hH hnn hr0 hr2.le hp1
    have : H p / H 1 < r := lt_of_le_of_lt (le_max_right _ _) hr1
    rw [div_lt_iff₀ hcpos] at this
    linarith
  · exact heq
  · exfalso
    have hp1' : p < 1 := by
      rcases hp1.eq_or_lt with rfl | h
      · simp at hgt
      · exact h
    have hlt' : p < min 1 (H p / H 1) := by
      refine lt_min hp1' ?_
      rw [lt_div_iff₀ hcpos]
      exact hgt
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt'
    have hr0 : (0 : K) < r := lt_trans hp hr1
    have hr1' : (r : K) ≤ 1 := (lt_of_lt_of_le hr2 (min_le_left _ _)).le
    have hrq : H (r : K) = r * H 1 := weight_ratCast hH r (by exact_mod_cast hr0) hr1'
    have hmono := weight_mono hH hnn hp hr1.le hr1'
    have : (r : K) < H p / H 1 := lt_of_lt_of_le hr2 (min_le_right _ _)
    rw [lt_div_iff₀ hcpos] at this
    linarith

/-! ### (W2) over ℝ -/

/-- **Axiom (W2), invariance under unresolvable refinement** (the trajectory-power note,
Proposition 2; a weight axiom, register GL-3), over ℝ with a real exponent: a target of mass
`p ∈ (0, 1]`, reached with discounted probability `q ∈ (0, 1]`, contributes `W p q ^ ζ`; split
into `n` parts of masses `ps i > 0` with `∑ᵢ ps i = p`, each reached with `q ps i / p`, it keeps
its total contribution: `W p q ^ ζ = ∑ᵢ W (ps i) (q ps i / p) ^ ζ`. The parts' masses lie in
`(0, p]`. The ranges are discussed in the module docstring.

* `ζ`: the exponent of the contributions (the EMPO paper's `ζ`)
* `W`: the weight, a function of the mass

The result is that proposition. -/
def AxiomW2 (ζ : ℝ) (W : ℝ → ℝ) : Prop :=
  ∀ (p q : ℝ) (n : ℕ) (ps : Fin n → ℝ), 0 < p → p ≤ 1 → 0 < q → q ≤ 1 → (∀ i, 0 < ps i) →
    ∑ i, ps i = p → W p * q ^ ζ = ∑ i, W (ps i) * (q * ps i / p) ^ ζ

/-- **Axiom (W2), binary reading** (ruling 112): `AxiomW2` for splits into two parts only, of
masses `p₁, p₂ > 0` with `p₁ + p₂ ≤ 1`. It is equivalent to `AxiomW2` (`axiomW2_iff_binary`).

* `ζ`: the exponent of the contributions
* `W`: the weight, a function of the mass

The result is that proposition. -/
def AxiomW2Binary (ζ : ℝ) (W : ℝ → ℝ) : Prop :=
  ∀ p₁ p₂ q : ℝ, 0 < p₁ → 0 < p₂ → p₁ + p₂ ≤ 1 → 0 < q → q ≤ 1 →
    W (p₁ + p₂) * q ^ ζ =
      W p₁ * (q * p₁ / (p₁ + p₂)) ^ ζ + W p₂ * (q * p₂ / (p₁ + p₂)) ^ ζ

/-- the contribution of a part splits: `(q x / p) ^ ζ = q ^ ζ x ^ ζ / p ^ ζ` for positive `q`,
`x`, `p`.

* `ζ`: the exponent
* `q`, `x`, `p`: the discounted probability, the part's mass and the target's mass
* `hq`: `0 < q`
* `hx`: `0 < x`
* `hp`: `0 < p`

The result is that equation. -/
private theorem weight_rpow_split {ζ q x p : ℝ} (hq : 0 < q) (hx : 0 < x) (hp : 0 < p) :
    (q * x / p) ^ ζ = q ^ ζ * x ^ ζ / p ^ ζ := by
  rw [Real.div_rpow (by positivity) hp.le, Real.mul_rpow hq.le hx.le]

/-- **(W2) for two parts is additivity of `W p p ^ ζ`**: dividing by `q ^ ζ` and multiplying by
`(p₁ + p₂) ^ ζ`; one `q`, `q = 1`, suffices.

* `ζ`: the exponent
* `W`: the weight

The result is `AxiomW2Binary ζ W ↔ WeightAdditive (fun p => W p * p ^ ζ)`. -/
theorem axiomW2Binary_iff_additive (ζ : ℝ) (W : ℝ → ℝ) :
    AxiomW2Binary ζ W ↔ WeightAdditive (fun p => W p * p ^ ζ) := by
  constructor
  · intro hW a b ha hb hab
    have hs : 0 < a + b := by positivity
    have h := hW a b 1 ha hb hab one_pos le_rfl
    rw [weight_rpow_split one_pos ha hs, weight_rpow_split one_pos hb hs, Real.one_rpow] at h
    have hsz : 0 < (a + b) ^ ζ := Real.rpow_pos_of_pos hs ζ
    show W (a + b) * (a + b) ^ ζ = W a * a ^ ζ + W b * b ^ ζ
    rw [mul_one] at h
    rw [h]
    field_simp
  · intro hH p₁ p₂ q h₁ h₂ hs hq _
    have hs0 : 0 < p₁ + p₂ := by positivity
    have h := hH p₁ p₂ h₁ h₂ hs
    rw [weight_rpow_split hq h₁ hs0, weight_rpow_split hq h₂ hs0]
    have hsz : 0 < (p₁ + p₂) ^ ζ := Real.rpow_pos_of_pos hs0 ζ
    field_simp
    linear_combination h

/-- **(W2) is additivity of `H p = W p p ^ ζ` on `(0, 1]`**: the split into two parts gives it,
and conversely additivity over finite splits (`weightAdditive_sum`) gives (W2) for every `n`.

* `ζ`: the exponent
* `W`: the weight

The result is `AxiomW2 ζ W ↔ WeightAdditive (fun p => W p * p ^ ζ)`. -/
theorem axiomW2_iff_additive (ζ : ℝ) (W : ℝ → ℝ) :
    AxiomW2 ζ W ↔ WeightAdditive (fun p => W p * p ^ ζ) := by
  constructor
  · intro hW
    refine (axiomW2Binary_iff_additive ζ W).1 ?_
    intro p₁ p₂ q h₁ h₂ hs hq hq1
    have h := hW (p₁ + p₂) q 2 ![p₁, p₂] (by positivity) hs hq hq1
      (by intro i; fin_cases i <;> simpa) (by simp)
    simpa [Fin.sum_univ_two] using h
  · intro hH p q n ps hp hp1 hq _ hps hsum
    cases n with
    | zero => simp at hsum; linarith
    | succ m =>
      have hHs := weightAdditive_sum hH m ps hps (by rw [hsum]; exact hp1)
      rw [hsum] at hHs
      have hpz : 0 < p ^ ζ := Real.rpow_pos_of_pos hp ζ
      have : ∑ i, W (ps i) * (q * ps i / p) ^ ζ =
          q ^ ζ / p ^ ζ * ∑ i, W (ps i) * ps i ^ ζ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [weight_rpow_split hq (hps i) hp]
        ring
      rw [this, ← hHs]
      field_simp

/-- **The binary reading of (W2) is (W2)** (ruling 112): both are additivity of `W p p ^ ζ`.

* `ζ`: the exponent
* `W`: the weight

The result is `AxiomW2 ζ W ↔ AxiomW2Binary ζ W`. -/
theorem axiomW2_iff_binary (ζ : ℝ) (W : ℝ → ℝ) : AxiomW2 ζ W ↔ AxiomW2Binary ζ W :=
  (axiomW2_iff_additive ζ W).trans (axiomW2Binary_iff_additive ζ W).symm

/-- `p ^ (1 − ζ) p ^ ζ = p` for `p > 0`.

* `ζ`: the exponent
* `p`: the mass
* `hp`: `0 < p`

The result is that equation. -/
private theorem weight_rpow_mul {ζ p : ℝ} (hp : 0 < p) : p ^ (1 - ζ) * p ^ ζ = p := by
  rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]

/-- **The weights without calibration** (ruling 112): a weight not negative on `(0, 1]` meets
(W2) exactly if it is `c p ^ (1 − ζ)` on `(0, 1]` with a constant `c ≥ 0`; (W1) then fixes
`c = p₀ ^ (ζ − 1)`. By `axiomW2_iff_additive` and `weightAdditive_linear`, with `c = W 1`.

* `ζ`: the exponent
* `W`: the weight

The result is that equivalence. -/
theorem weight_nonneg_axiomW2_iff (ζ : ℝ) (W : ℝ → ℝ) :
    ((∀ p, 0 < p → p ≤ 1 → 0 ≤ W p) ∧ AxiomW2 ζ W) ↔
      ∃ c, 0 ≤ c ∧ ∀ p, 0 < p → p ≤ 1 → W p = c * p ^ (1 - ζ) := by
  rw [axiomW2_iff_additive]
  constructor
  · rintro ⟨hnn, hH⟩
    have hHnn : ∀ p, 0 < p → p ≤ 1 → 0 ≤ W p * p ^ ζ := fun p hp hp1 =>
      mul_nonneg (hnn p hp hp1) (Real.rpow_nonneg hp.le ζ)
    refine ⟨W 1, hnn 1 one_pos le_rfl, fun p hp hp1 => ?_⟩
    have h := weightAdditive_linear hH hHnn p hp hp1
    simp only [Real.one_rpow, mul_one] at h
    have hpz : 0 < p ^ ζ := Real.rpow_pos_of_pos hp ζ
    have hw : W p = p * W 1 / p ^ ζ := by rw [← h]; field_simp
    rw [hw, Real.rpow_sub hp, Real.rpow_one]
    ring
  · rintro ⟨c, hc, hW⟩
    refine ⟨fun p hp hp1 => ?_, fun a b ha hb hab => ?_⟩
    · rw [hW p hp hp1]
      exact mul_nonneg hc (Real.rpow_nonneg hp.le _)
    · simp only
      rw [hW a ha (by linarith), hW b hb (by linarith), hW (a + b) (by positivity) hab,
        mul_assoc, mul_assoc, mul_assoc, weight_rpow_mul ha, weight_rpow_mul hb,
        weight_rpow_mul (by positivity)]
      ring

/-! ### The weight theorem -/

/-- **The weight theorem** (plan task 3.4; the trajectory-power note, Proposition 2): a weight
`W ≥ 0` on `(0, 1]` that satisfies (W1) and (W2) is `W p = (p / p₀) ^ (1 − ζ)` on `(0, 1]`.
Status [proved in Lean, standard axioms only]: `weightTheorem` below.

The claim has no parameters. Inside it: `ζ`, the exponent, any real number; `p₀`, the precision,
in `(0, 1]`; `W`, the weight; the hypotheses `W ≥ 0` on `(0, 1]`, `AxiomW1 p₀ W` and
`AxiomW2 ζ W`; the conclusion for every mass `p ∈ (0, 1]`.

The result is that proposition. -/
def WeightTheorem : Prop :=
  ∀ (ζ p₀ : ℝ) (W : ℝ → ℝ), 0 < p₀ → p₀ ≤ 1 → (∀ p, 0 < p → p ≤ 1 → 0 ≤ W p) →
    AxiomW1 p₀ W → AxiomW2 ζ W → ∀ p, 0 < p → p ≤ 1 → W p = (p / p₀) ^ (1 - ζ)

/-- **The weight theorem, proved**: by `weight_nonneg_axiomW2_iff`, `W = c p ^ (1 − ζ)` on
`(0, 1]`, and (W1) gives `c p₀ ^ (1 − ζ) = 1`.

The result is `WeightTheorem`. -/
theorem weightTheorem : WeightTheorem := by
  intro ζ p₀ W h0 h1 hnn hW1 hW2 p hp hp1
  obtain ⟨c, -, hc⟩ := (weight_nonneg_axiomW2_iff ζ W).1 ⟨hnn, hW2⟩
  have hc0 := hc p₀ h0 h1
  rw [AxiomW1] at hW1
  rw [hW1] at hc0
  have hy : 0 < p₀ ^ (1 - ζ) := Real.rpow_pos_of_pos h0 _
  rw [hc p hp hp1, Real.div_rpow hp.le h0.le, eq_div_iff hy.ne', mul_assoc,
    mul_comm (p ^ (1 - ζ)), ← mul_assoc, ← hc0, one_mul]

/-- **The weight theorem from binary splits** (ruling 112): (W2) for splits into two parts gives
the same form (`axiomW2_iff_binary`).

* `ζ`: the exponent
* `p₀`: the precision
* `W`: the weight
* `h0`: `0 < p₀`
* `h1`: `p₀ ≤ 1`
* `hnn`: `W` is not negative on `(0, 1]`
* `hW1`: (W1)
* `hW2`: (W2) for two parts
* `p`: the mass
* `hp`: `0 < p`
* `hp1`: `p ≤ 1`

The result is `W p = (p / p₀) ^ (1 − ζ)`. -/
theorem weightTheorem_binary (ζ p₀ : ℝ) (W : ℝ → ℝ) (h0 : 0 < p₀) (h1 : p₀ ≤ 1)
    (hnn : ∀ p, 0 < p → p ≤ 1 → 0 ≤ W p) (hW1 : AxiomW1 p₀ W) (hW2 : AxiomW2Binary ζ W)
    (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) : W p = (p / p₀) ^ (1 - ζ) :=
  weightTheorem ζ p₀ W h0 h1 hnn hW1 ((axiomW2_iff_binary ζ W).2 hW2) p hp hp1

/-- the form is `c p ^ (1 − ζ)` with `c = 1 / p₀ ^ (1 − ζ)`.

* `ζ`: the exponent
* `p₀`: the precision
* `p`: the mass
* `h0`: `0 < p₀`
* `hp`: `0 < p`

The result is `(p / p₀) ^ (1 − ζ) = 1 / p₀ ^ (1 − ζ) * p ^ (1 − ζ)`. -/
private theorem weightForm_eq {ζ p₀ p : ℝ} (h0 : 0 < p₀) (hp : 0 < p) :
    (p / p₀) ^ (1 - ζ) = (1 / p₀ ^ (1 - ζ)) * p ^ (1 - ζ) := by
  rw [Real.div_rpow hp.le h0.le]
  ring

/-- **Necessity**: the form `(p / p₀) ^ (1 − ζ)` is not negative on `(0, 1]` and meets (W1) and
(W2), for every real `ζ` and every `p₀ > 0`.

* `ζ`: the exponent
* `p₀`: the precision
* `h0`: `0 < p₀`

The result is the conjunction of the three. -/
theorem weightTheorem_necessity (ζ p₀ : ℝ) (h0 : 0 < p₀) :
    (∀ p, 0 < p → p ≤ 1 → 0 ≤ (p / p₀) ^ (1 - ζ)) ∧
      AxiomW1 p₀ (fun p => (p / p₀) ^ (1 - ζ)) ∧ AxiomW2 ζ (fun p => (p / p₀) ^ (1 - ζ)) := by
  have h := (weight_nonneg_axiomW2_iff ζ (fun p => (p / p₀) ^ (1 - ζ))).2
    ⟨1 / p₀ ^ (1 - ζ), by positivity, fun p hp _ => weightForm_eq h0 hp⟩
  exact ⟨h.1, by simp [AxiomW1, div_self h0.ne'], h.2⟩

/-- **The characterisation**: for `p₀ ∈ (0, 1]`, a weight is not negative on `(0, 1]` and meets
(W1) and (W2) exactly if it is the form on `(0, 1]` (`weightTheorem`, `weightTheorem_necessity`;
the hypotheses read `W` on `(0, 1]` only).

* `ζ`: the exponent
* `p₀`: the precision
* `W`: the weight
* `h0`: `0 < p₀`
* `h1`: `p₀ ≤ 1`

The result is that equivalence. -/
theorem weightTheorem_iff (ζ p₀ : ℝ) (W : ℝ → ℝ) (h0 : 0 < p₀) (h1 : p₀ ≤ 1) :
    ((∀ p, 0 < p → p ≤ 1 → 0 ≤ W p) ∧ AxiomW1 p₀ W ∧ AxiomW2 ζ W) ↔
      ∀ p, 0 < p → p ≤ 1 → W p = (p / p₀) ^ (1 - ζ) := by
  constructor
  · rintro ⟨hnn, hW1, hW2⟩
    exact weightTheorem ζ p₀ W h0 h1 hnn hW1 hW2
  · intro hW
    obtain ⟨hnn, hW1, -⟩ := weightTheorem_necessity ζ p₀ h0
    refine ⟨fun p hp hp1 => hW p hp hp1 ▸ hnn p hp hp1, ?_, ?_⟩
    · rw [AxiomW1, hW p₀ h0 h1]; exact hW1
    · exact ((weight_nonneg_axiomW2_iff ζ W).2 ⟨1 / p₀ ^ (1 - ζ), by positivity,
        fun p hp hp1 => (hW p hp hp1).trans (weightForm_eq h0 hp)⟩).2

/-! ### Independence, and the range of `p₀` -/

/-- **Independence of (W1)**: the weight 0 is not negative and meets (W2), but not (W1); so does
every `c p ^ (1 − ζ)` with `c ≥ 0`, `c ≠ p₀ ^ (ζ − 1)` (`weight_nonneg_axiomW2_iff`).

* `ζ`: the exponent
* `p₀`: the precision

The result is a weight with `W ≥ 0` on `(0, 1]`, (W2) and not (W1). -/
theorem weightTheorem_indep_W1 (ζ p₀ : ℝ) :
    ∃ W : ℝ → ℝ, (∀ p, 0 < p → p ≤ 1 → 0 ≤ W p) ∧ AxiomW2 ζ W ∧ ¬ AxiomW1 p₀ W := by
  refine ⟨fun _ => 0, fun _ _ _ => le_rfl, ?_, by simp [AxiomW1]⟩
  intro p q n ps _ _ _ _ _ _
  simp

/-- **Independence of (W2)**: the indicator of `p₀` (1 at `p₀`, 0 elsewhere) is not negative and
meets (W1), but not (W2): the split of `p₀` into two halves, with `q = 1`, would give `1 = 0`.

* `ζ`: the exponent
* `p₀`: the precision
* `h0`: `0 < p₀`
* `h1`: `p₀ ≤ 1`

The result is a weight with `W ≥ 0` on `(0, 1]`, (W1) and not (W2). -/
theorem weightTheorem_indep_W2 (ζ p₀ : ℝ) (h0 : 0 < p₀) (h1 : p₀ ≤ 1) :
    ∃ W : ℝ → ℝ, (∀ p, 0 < p → p ≤ 1 → 0 ≤ W p) ∧ AxiomW1 p₀ W ∧ ¬ AxiomW2 ζ W := by
  refine ⟨fun p => if p = p₀ then 1 else 0, fun p _ _ => by dsimp only; split_ifs <;> norm_num,
    by simp [AxiomW1], fun hW2 => ?_⟩
  have hp1 : p₀ / 2 + p₀ / 2 ≤ 1 := by rw [add_halves]; exact h1
  have h := (axiomW2_iff_binary ζ _).1 hW2 (p₀ / 2) (p₀ / 2) 1 (by positivity) (by positivity)
    hp1 one_pos le_rfl
  have hne : p₀ / 2 ≠ p₀ := (half_lt_self h0).ne
  simp [add_halves, hne] at h

/-- **Independence of `W ≥ 0`** (a Hamel basis, in Lean): with a complement `C` of the ℚ-line
`ℚ p₀` in ℝ, the projection `H` onto `ℚ p₀` along `C` is additive, `H p₀ = p₀`, and its values
are rational multiples of `p₀`; the weight `W p = H p p₀ ^ ζ / (p₀ p ^ ζ)` meets (W1) and (W2)
(`W p p ^ ζ` is a multiple of `H`), but at `x = p₀ (√2 − 1)` it differs from the form, since
`H x = x` would make `√2` rational. By `weightTheorem`, `W` is negative somewhere on `(0, 1]`.

* `ζ`: the exponent
* `p₀`: the precision
* `h0`: `0 < p₀`
* `h1`: `p₀ ≤ 1`

The result is a weight with (W1) and (W2), negative somewhere on `(0, 1]`, and not the form at
some mass in `(0, 1]`. -/
theorem weightTheorem_indep_nonneg (ζ p₀ : ℝ) (h0 : 0 < p₀) (h1 : p₀ ≤ 1) :
    ∃ W : ℝ → ℝ, AxiomW1 p₀ W ∧ AxiomW2 ζ W ∧ ¬ (∀ p, 0 < p → p ≤ 1 → 0 ≤ W p) ∧
      ∃ p, 0 < p ∧ p ≤ 1 ∧ W p ≠ (p / p₀) ^ (1 - ζ) := by
  obtain ⟨C, hSC⟩ := Submodule.exists_isCompl (Submodule.span ℚ {p₀})
  set H := (Submodule.span ℚ {p₀}).projection C hSC with hHdef
  have hHp₀ : H p₀ = p₀ :=
    Submodule.projection_apply_of_mem_left hSC (Submodule.mem_span_singleton_self p₀)
  set k : ℝ := p₀ ^ ζ / p₀ with hk
  have hk0 : 0 < k := by positivity
  set W : ℝ → ℝ := fun p => H p * k / p ^ ζ with hW
  have hWH : ∀ p, 0 < p → W p * p ^ ζ = H p * k := fun p hp => by
    simp only [hW]
    have : 0 < p ^ ζ := Real.rpow_pos_of_pos hp ζ
    field_simp
  have hW1 : AxiomW1 p₀ W := by
    simp only [AxiomW1, hW, hHp₀, hk]
    have : 0 < p₀ ^ ζ := Real.rpow_pos_of_pos h0 ζ
    field_simp
  have hW2 : AxiomW2 ζ W := by
    rw [axiomW2_iff_additive]
    intro a b ha hb _
    beta_reduce
    rw [hWH a ha, hWH b hb, hWH (a + b) (by positivity), map_add]
    ring
  set x : ℝ := p₀ * (√2 - 1) with hx
  have hs1 : 1 < √2 := Real.one_lt_sqrt_two
  have hs2 : √2 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
  have hx0 : 0 < x := mul_pos h0 (by linarith)
  have hx1 : x ≤ 1 := by
    have : x ≤ p₀ := by
      rw [hx]; nlinarith
    linarith
  have hne : W x ≠ (x / p₀) ^ (1 - ζ) := by
    intro heq
    have h1 : W x * x ^ ζ = (x / p₀) ^ (1 - ζ) * x ^ ζ := by rw [heq]
    rw [hWH x hx0, Real.div_rpow hx0.le h0.le, div_mul_eq_mul_div, weight_rpow_mul hx0,
      Real.rpow_sub h0, Real.rpow_one] at h1
    have h2 : H x = x := by
      rw [hk] at h1
      have : 0 < p₀ ^ ζ := Real.rpow_pos_of_pos h0 ζ
      field_simp at h1
      exact h1
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1
      (Submodule.projection_apply_mem hSC x)
    rw [← hHdef, h2, Rat.smul_def, hx] at hr
    have : √2 = ((r + 1 : ℚ) : ℝ) := by
      push_cast
      have := mul_right_cancel₀ h0.ne' (hr.trans (mul_comm _ _))
      linarith
    exact irrational_sqrt_two.ne_rat _ this
  refine ⟨W, hW1, hW2, fun hnn => hne (weightTheorem ζ p₀ W h0 h1 hnn hW1 hW2 x hx0 hx1),
    x, hx0, hx1, hne⟩

/-- **The range of `p₀`**: for `p₀ > 1` the conclusion fails. The indicator of `p₀` is 0 on
`(0, 1]`, so it is not negative there and meets (W2), and it meets (W1); at `p = 1` the form is
`(1 / p₀) ^ (1 − ζ) > 0`.

* `ζ`: the exponent
* `p₀`: the precision
* `h1`: `1 < p₀`

The result is a weight with `W ≥ 0` on `(0, 1]`, (W1), (W2), and not the form at `p = 1`. -/
theorem weightTheorem_counter_gt_one (ζ p₀ : ℝ) (h1 : 1 < p₀) :
    ∃ W : ℝ → ℝ, (∀ p, 0 < p → p ≤ 1 → 0 ≤ W p) ∧ AxiomW1 p₀ W ∧ AxiomW2 ζ W ∧
      ∃ p, 0 < p ∧ p ≤ 1 ∧ W p ≠ (p / p₀) ^ (1 - ζ) := by
  have hz : ∀ p, p ≤ 1 → (if p = p₀ then (1 : ℝ) else 0) = 0 := fun p hp =>
    ite_eq_right_iff.2 fun h => by linarith
  refine ⟨fun p => if p = p₀ then 1 else 0, fun p _ hp1 => by simp only [hz p hp1, le_rfl],
    by simp [AxiomW1], ?_, 1, one_pos, le_rfl, ?_⟩
  · intro p q n ps hp hp1 _ _ hps hsum
    have hle : ∀ i, ps i ≤ 1 := fun i => by
      have := Finset.single_le_sum (fun j _ => (hps j).le) (Finset.mem_univ i)
      linarith
    simp only [hz p hp1, hz _ (hle _), zero_mul, Finset.sum_const_zero]
  · simp only [hz 1 le_rfl]
    exact (Real.rpow_pos_of_pos (div_pos one_pos (by linarith)) _).ne

end SafeAgents
