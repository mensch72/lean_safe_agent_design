import SafeAgents.Power.Axioms.Weight

/-!
# The weight theorem over ordered fields, integer exponent (plan task 3.4)

The plan's remark on task 3.4 (plan Section 5, "The weight theorem"): the weight theorem
(`WeightTheorem`, `Weight.lean`) is stated over ℝ, which its proof needs for the Archimedean step
and not only for real powers; a version for natural `ζ` over Archimedean ordered fields may be
possible, and there is a non-Archimedean counterexample. Both are here (ruling 112), for integer
`ζ` (which contains natural `ζ`; integer powers `zpow` exist in every field).

* **The axiom** `AxiomW2Int`, (W2) with an integer exponent over an ordered field `K`; on ℝ it
  is `AxiomW2` at the integer (`axiomW2_intCast_iff`); (W1) is `AxiomW1` of `Weight.lean`. As
  over ℝ, it is additivity of `W p p ^ ζ` on `(0, 1]` (`axiomW2Int_iff_additive`).
* **The theorem** `WeightTheoremInt K`, the statement of `WeightTheorem` over `K` with an
  integer `ζ`; proved for every Archimedean `K` (`weightTheoremInt`, by the Archimedean step
  `weightAdditive_linear`); necessity over every ordered field (`weightTheoremInt_necessity`).
* **The counterexample** `weightTheoremInt_counter`: over every non-Archimedean ordered field,
  for every integer `ζ` and every `p₀ ∈ (0, 1]`, a weight `W ≥ 0` with (W1) and (W2) that is not
  the form. The elements `x` with `n |x| ≤ |p₀|` for every natural `n` (negligible against `p₀`)
  form a ℚ-subspace `I` that contains a positive `ε ≤ 1` (here the field is not Archimedean); the
  projection `H` along `I` onto a complement is additive, not negative on positive elements, and
  `H ε = 0`, `H p₀ > 0`; the weight `W p = H p p₀ ^ ζ / (H p₀ p ^ ζ)` meets (W1) and (W2) and
  vanishes at `ε`. So `WeightTheoremInt K` holds exactly when `K` is Archimedean
  (`weightTheoremInt_iff_archimedean`; `not_weightTheoremInt`).

**Status**: every result is proved in Lean, with the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`).
-/

namespace SafeAgents

/-! ### (W2) with an integer exponent -/

/-- **Axiom (W2), integer exponent, over an ordered field** (ruling 112; the plan's remark on
task 3.4): `AxiomW2` with `ζ : ℤ` and integer powers, over `K`. A target of mass `p ∈ (0, 1]`,
reached with discounted probability `q ∈ (0, 1]`, split into `n` parts of masses `ps i > 0` with
`∑ᵢ ps i = p`, each reached with `q ps i / p`, keeps its total contribution:
`W p q ^ ζ = ∑ᵢ W (ps i) (q ps i / p) ^ ζ`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `ζ`: the exponent of the contributions, an integer
* `W`: the weight, a function of the mass

The result is that proposition. -/
def AxiomW2Int {K : Type*} [Field K] [LinearOrder K] (ζ : ℤ) (W : K → K) : Prop :=
  ∀ (p q : K) (n : ℕ) (ps : Fin n → K), 0 < p → p ≤ 1 → 0 < q → q ≤ 1 → (∀ i, 0 < ps i) →
    ∑ i, ps i = p → W p * q ^ ζ = ∑ i, W (ps i) * (q * ps i / p) ^ ζ

/-- **(W2) with an integer exponent is additivity of `H p = W p p ^ ζ` on `(0, 1]`**, as over ℝ
(`axiomW2_iff_additive`): the split into two parts with `q = 1` gives it, and additivity over
finite splits (`weightAdditive_sum`) gives (W2) for every `n`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `ζ`: the exponent
* `W`: the weight

The result is `AxiomW2Int ζ W ↔ WeightAdditive (fun p => W p * p ^ ζ)`. -/
theorem axiomW2Int_iff_additive {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ζ : ℤ) (W : K → K) : AxiomW2Int ζ W ↔ WeightAdditive (fun p => W p * p ^ ζ) := by
  constructor
  · intro hW a b ha hb hab
    have hs : 0 < a + b := by positivity
    have h := hW (a + b) 1 2 ![a, b] hs hab one_pos le_rfl
      (by intro i; fin_cases i <;> simpa) (by simp)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_zpow, mul_one,
      one_mul, div_zpow] at h
    have hsz : 0 < (a + b) ^ ζ := zpow_pos hs ζ
    show W (a + b) * (a + b) ^ ζ = W a * a ^ ζ + W b * b ^ ζ
    rw [h]
    field_simp
  · intro hH p q n ps hp hp1 hq _ hps hsum
    cases n with
    | zero => simp at hsum; linarith
    | succ m =>
      have hHs := weightAdditive_sum hH m ps hps (by rw [hsum]; exact hp1)
      rw [hsum] at hHs
      have hpz : 0 < p ^ ζ := zpow_pos hp ζ
      have : ∑ i, W (ps i) * (q * ps i / p) ^ ζ =
          q ^ ζ / p ^ ζ * ∑ i, W (ps i) * ps i ^ ζ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [div_zpow, mul_zpow]
        ring
      rw [this, ← hHs]
      field_simp

/-- **On ℝ, (W2) at an integer exponent is `AxiomW2Int`**: real powers at an integer are integer
powers (`Real.rpow_intCast`).

* `ζ`: the exponent, an integer
* `W`: the weight

The result is `AxiomW2 (ζ : ℝ) W ↔ AxiomW2Int ζ W`. -/
theorem axiomW2_intCast_iff (ζ : ℤ) (W : ℝ → ℝ) : AxiomW2 (ζ : ℝ) W ↔ AxiomW2Int ζ W := by
  simp only [AxiomW2, AxiomW2Int, Real.rpow_intCast]

/-- the form times `p ^ ζ` is linear: `(p / p₀) ^ (1 − ζ) p ^ ζ = p p₀ ^ ζ / p₀`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `ζ`: the exponent
* `p₀`: the precision
* `p`: the mass
* `h0`: `0 < p₀`
* `hp`: `0 < p`

The result is that equation. -/
private theorem weightFormInt_mul_zpow {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {ζ : ℤ} {p₀ p : K} (h0 : 0 < p₀) (hp : 0 < p) :
    (p / p₀) ^ (1 - ζ) * p ^ ζ = p * (p₀ ^ ζ / p₀) := by
  rw [div_zpow, zpow_sub₀ hp.ne', zpow_sub₀ h0.ne', zpow_one, zpow_one]
  have : 0 < p ^ ζ := zpow_pos hp ζ
  have : 0 < p₀ ^ ζ := zpow_pos h0 ζ
  field_simp

/-! ### The theorem over Archimedean fields -/

/-- **The weight theorem over an ordered field, integer exponent** (the plan's remark on task
3.4; ruling 112): the statement of `WeightTheorem` over `K` with `ζ : ℤ` and `AxiomW2Int`.
Status [proved in Lean, standard axioms only] for Archimedean `K` (`weightTheoremInt`), false
for every other `K` (`not_weightTheoremInt`).

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order

Inside it: `ζ`, the exponent, any integer; `p₀`, the precision, in `(0, 1]`; `W`, the weight;
the hypotheses `W ≥ 0` on `(0, 1]`, `AxiomW1 p₀ W` and `AxiomW2Int ζ W`; the conclusion
`W p = (p / p₀) ^ (1 − ζ)` for every mass `p ∈ (0, 1]`.

The result is that proposition. -/
def WeightTheoremInt (K : Type*) [Field K] [LinearOrder K] : Prop :=
  ∀ (ζ : ℤ) (p₀ : K) (W : K → K), 0 < p₀ → p₀ ≤ 1 → (∀ p, 0 < p → p ≤ 1 → 0 ≤ W p) →
    AxiomW1 p₀ W → AxiomW2Int ζ W → ∀ p, 0 < p → p ≤ 1 → W p = (p / p₀) ^ (1 - ζ)

/-- **The weight theorem over an Archimedean ordered field, integer exponent**: as over ℝ,
`H p = W p p ^ ζ` is additive and not negative on `(0, 1]`, so `H p = p H 1`
(`weightAdditive_linear`), and (W1) gives `H 1 = p₀ ^ ζ / p₀`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[Archimedean K]`: `K` is Archimedean

The result is `WeightTheoremInt K`. -/
theorem weightTheoremInt (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] : WeightTheoremInt K := by
  intro ζ p₀ W h0 h1 hnn hW1 hW2 p hp hp1
  have hH := (axiomW2Int_iff_additive ζ W).1 hW2
  have hHnn : ∀ p, 0 < p → p ≤ 1 → 0 ≤ W p * p ^ ζ := fun p hp hp1 =>
    mul_nonneg (hnn p hp hp1) (zpow_pos hp ζ).le
  have hp₀ := weightAdditive_linear hH hHnn p₀ h0 h1
  have hpp := weightAdditive_linear hH hHnn p hp hp1
  simp only [AxiomW1] at hW1
  simp only [hW1, one_mul] at hp₀
  have hpz : 0 < p ^ ζ := zpow_pos hp ζ
  have hc : W 1 * 1 ^ ζ = p₀ ^ ζ / p₀ := by
    rw [eq_div_iff h0.ne', mul_comm, ← hp₀]
  rw [hc] at hpp
  rw [← mul_div_cancel_right₀ (W p) hpz.ne', hpp, ← weightFormInt_mul_zpow h0 hp,
    mul_div_cancel_right₀ _ hpz.ne']

/-- **Necessity over every ordered field**: the form `(p / p₀) ^ (1 − ζ)` is not negative on
`(0, 1]` and meets (W1) and (W2) with the integer exponent `ζ`, for every `p₀ > 0`; no
Archimedean property is needed.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `ζ`: the exponent, an integer
* `p₀`: the precision
* `h0`: `0 < p₀`

The result is the conjunction of the three. -/
theorem weightTheoremInt_necessity {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ζ : ℤ) (p₀ : K) (h0 : 0 < p₀) :
    (∀ p, 0 < p → p ≤ 1 → 0 ≤ (p / p₀) ^ (1 - ζ)) ∧
      AxiomW1 p₀ (fun p => (p / p₀) ^ (1 - ζ)) ∧ AxiomW2Int ζ (fun p => (p / p₀) ^ (1 - ζ)) := by
  refine ⟨fun p hp _ => (zpow_pos (div_pos hp h0) _).le, by simp [AxiomW1, div_self h0.ne'], ?_⟩
  rw [axiomW2Int_iff_additive]
  intro a b ha hb _
  beta_reduce
  rw [weightFormInt_mul_zpow h0 ha, weightFormInt_mul_zpow h0 hb,
    weightFormInt_mul_zpow h0 (by positivity)]
  ring

/-! ### The counterexample over non-Archimedean fields -/

/-- the elements negligible against `p₀`, those `x` with `n |x| ≤ |p₀|` for every natural `n`,
as a ℚ-subspace of `K`. In an Archimedean field it is `{0}` for `p₀ ≠ 0`; otherwise it holds a
positive element below `p₀`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `p₀`: the precision

The result is that subspace. -/
private def weightNegligible {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p₀ : K) : Submodule ℚ K where
  carrier := {x | ∀ n : ℕ, (n : K) * |x| ≤ |p₀|}
  add_mem' := by
    intro x y hx hy n
    have hx' := (hx : ∀ n : ℕ, (n : K) * |x| ≤ |p₀|) (2 * n)
    have hy' := (hy : ∀ n : ℕ, (n : K) * |y| ≤ |p₀|) (2 * n)
    push_cast at hx' hy'
    have hn : (0 : K) ≤ n := Nat.cast_nonneg n
    have := abs_add_le x y
    nlinarith
  zero_mem' := by intro n; simp
  smul_mem' := by
    intro r x hx n
    have hx' : ∀ n : ℕ, (n : K) * |x| ≤ |p₀| := hx
    show (n : K) * |r • x| ≤ |p₀|
    rw [Rat.smul_def, abs_mul]
    have hc := Nat.le_ceil ((n : ℚ) * |r|)
    have hcK : (n : K) * |(r : K)| ≤ (⌈(n : ℚ) * |r|⌉₊ : K) := by
      have := (Rat.cast_le (K := K)).2 hc
      push_cast at this
      exact this
    calc (n : K) * (|(r : K)| * |x|) = ((n : K) * |(r : K)|) * |x| := by ring
      _ ≤ (⌈(n : ℚ) * |r|⌉₊ : K) * |x| := mul_le_mul_of_nonneg_right hcK (abs_nonneg x)
      _ ≤ |p₀| := hx' _

/-- **The non-Archimedean counterexample** (the plan's remark on task 3.4): over an ordered field
that is not Archimedean, for every integer `ζ` and every `p₀ ∈ (0, 1]`, there is a weight `W ≥ 0`
on `(0, 1]` with (W1) and (W2) that is not the form. Construction (module docstring): the
projection `H` of `K` along the ℚ-subspace of the elements negligible against `p₀` onto a
complement, and `W p = H p p₀ ^ ζ / (H p₀ p ^ ζ)`; at a positive negligible `ε ≤ 1`, `W ε = 0`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `hK`: `K` is not Archimedean
* `ζ`: the exponent, an integer
* `p₀`: the precision
* `h0`: `0 < p₀`
* `h1`: `p₀ ≤ 1`

The result is such a weight, with a mass `p ∈ (0, 1]` at which it differs from the form. -/
theorem weightTheoremInt_counter {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (hK : ¬ Archimedean K) (ζ : ℤ) (p₀ : K) (h0 : 0 < p₀) (h1 : p₀ ≤ 1) :
    ∃ W : K → K, (∀ p, 0 < p → p ≤ 1 → 0 ≤ W p) ∧ AxiomW1 p₀ W ∧ AxiomW2Int ζ W ∧
      ∃ p, 0 < p ∧ p ≤ 1 ∧ W p ≠ (p / p₀) ^ (1 - ζ) := by
  set I := weightNegligible p₀ with hI
  obtain ⟨C, hIC⟩ := Submodule.exists_isCompl I
  set H := C.projection I hIC.symm with hHdef
  have hmemI : ∀ x, x - H x ∈ I := fun x => by
    have h := Submodule.projection_add_projection_eq_self hIC x
    have : x - H x = I.projection C hIC x := by rw [hHdef]; linear_combination -h
    rw [this]
    exact Submodule.projection_apply_mem hIC x
  have hzero : ∀ x, H x = 0 ↔ x ∈ I := fun x => Submodule.projection_apply_eq_zero_iff hIC.symm
  have hp₀I : p₀ ∉ I := by
    intro h
    have := h 2
    rw [abs_of_pos h0] at this
    push_cast at this
    linarith
  have hHnn : ∀ p, 0 < p → 0 ≤ H p := by
    intro p hp
    by_contra hneg
    have hneg : H p < 0 := lt_of_not_ge hneg
    have hpI : ¬ ∀ n : ℕ, (n : K) * |p| ≤ |p₀| := fun h => hneg.ne ((hzero p).2 h)
    simp only [not_forall, not_le] at hpI
    obtain ⟨n, hn⟩ := hpI
    have hi := hmemI p n
    rw [abs_of_pos hp] at hn
    rw [abs_of_pos (by linarith)] at hi
    have hn0 : (0 : K) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hHp₀ : 0 < H p₀ := lt_of_le_of_ne (hHnn p₀ h0) (fun h => hp₀I ((hzero p₀).1 h.symm))
  set k : K := p₀ ^ ζ / H p₀ with hk
  have h0z : 0 < p₀ ^ ζ := zpow_pos h0 ζ
  have hk0 : 0 < k := div_pos h0z hHp₀
  set W : K → K := fun p => H p * k / p ^ ζ with hW
  have hWH : ∀ p, 0 < p → W p * p ^ ζ = H p * k := fun p hp => by
    simp only [hW]
    have : 0 < p ^ ζ := zpow_pos hp ζ
    field_simp
  have hW1 : AxiomW1 p₀ W := by
    simp only [AxiomW1, hW, hk]
    field_simp
  have hW2 : AxiomW2Int ζ W := by
    rw [axiomW2Int_iff_additive]
    intro a b ha hb _
    beta_reduce
    rw [hWH a ha, hWH b hb, hWH (a + b) (by positivity), map_add]
    ring
  rw [archimedean_iff_nat_le] at hK
  simp only [not_forall, not_exists, not_le] at hK
  obtain ⟨x, hx⟩ := hK
  have hx0 : 0 ≤ x := by simpa using (hx 0).le
  set ε : K := p₀ / (x + 1) with hε
  have hε0 : 0 < ε := div_pos h0 (by linarith)
  have hεp : ε ≤ p₀ := div_le_self h0.le (by linarith)
  have hεI : ε ∈ I := by
    intro n
    rw [abs_of_pos hε0, abs_of_pos h0, hε, mul_div_assoc', div_le_iff₀ (by linarith)]
    have := (hx n).le
    nlinarith
  refine ⟨W, fun p hp _ => ?_, hW1, hW2, ε, hε0, hεp.trans h1, ?_⟩
  · exact div_nonneg (mul_nonneg (hHnn p hp) hk0.le) (zpow_pos hp ζ).le
  · have hHε : H ε = 0 := (hzero ε).2 hεI
    simp only [hW, hHε, zero_mul, zero_div]
    exact (zpow_ne_zero _ (div_pos hε0 h0).ne').symm

/-- **The weight theorem fails over every non-Archimedean ordered field**: the counterexample at
`ζ = 0`, `p₀ = 1`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `hK`: `K` is not Archimedean

The result is `¬ WeightTheoremInt K`. -/
theorem not_weightTheoremInt {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (hK : ¬ Archimedean K) : ¬ WeightTheoremInt K := by
  intro hT
  obtain ⟨W, hnn, hW1, hW2, p, hp, hp1, hne⟩ := weightTheoremInt_counter hK 0 1 one_pos le_rfl
  exact hne (hT 0 1 W one_pos le_rfl hnn hW1 hW2 p hp hp1)

/-- **The weight theorem over an ordered field holds exactly when the field is Archimedean**
(`weightTheoremInt`, `not_weightTheoremInt`).

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result is `WeightTheoremInt K ↔ Archimedean K`. -/
theorem weightTheoremInt_iff_archimedean (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : WeightTheoremInt K ↔ Archimedean K :=
  ⟨fun hT => by_contra fun hK => not_weightTheoremInt hK hT, fun _ => weightTheoremInt K⟩

end SafeAgents
