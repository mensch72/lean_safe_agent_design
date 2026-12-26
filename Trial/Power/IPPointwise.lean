import SafeAgents.Power.Axioms.FirstTheorems

/-!
# Trial: Individual power at a state as a function of the goal-attainment capabilities there

Task 3.2 (a) of the plan (Phase B).  The EMPO paper's individual power is
`I_h(s) = ld ∑_{g ∈ 𝒢_h} C_h^g(s)^ζ` (its equation (2)): at each state it is a function of the
values of goal-attainment capability at that state alone.  This file states that function in
two layers, as `notes/normalisation.md` (Sections 2.2 and 6) lays out.

* **The exact layer**: the count `∑_g C^z` with a natural exponent `z`, over a semiring
  (`listPowSum` on a list of values, `RoundGACObject.powerCount` on the Round domain), with its
  laws: not negative, at least `1` if some goal is certain (coverage (G1)), at most the number
  of goals, the factor `γ^z` under a common delay `C ↦ γ C`, the plain sum at `z = 1`,
  transfer along a homomorphism of the scalars.
* **Over `ℝ`**: individual power is `lam · ld` of the count, with a scale factor `lam` (ruling
  70: `lam = 1` on the paper's scale, `lam = 1/ζ` on the rescaled scale).  The count with the
  real exponent `(z : ℝ)` of the paper's form is the count of the exact layer
  (`RoundGACObject.rpow_sum_eq_powerCount`); the count is recovered as a power of two
  (`two_rpow_scaledLogb`);
  the scaled logarithm keeps the order, is not negative for a count of at least `1`, and a
  common delay shifts it by `lam · z · ld γ`: by `ζ ld γ` on the paper's scale and by `ld γ` on
  the rescaled scale.

The definitions are for review (plan rule 37).  The note is `notes/phase-b-ip-lp.md`.
-/

namespace SafeAgents

/-! ### The exact layer -/

section Exact

variable {K : Type}

/-- **The power sum of a list of values**: `∑_i x_i^z`.  Read with `xs` the values of
goal-attainment capability of one human for the goals of a goal set at one state, it is the
argument of the logarithm in the EMPO paper's individual power, `∑_g C^ζ` with `ζ = z`: a
quantity on the scale of a number of goals (`k` certain goals and no other give `k`).  The
exponent is a natural number, so that the quantity exists over every semiring and is computed
exactly over the rationals.

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the scalars
* `z`: the exponent `ζ`, a natural number
* `xs`: the list of values

The result is the sum of the `z`-th powers of the entries. -/
def listPowSum [Semiring K] (z : ℕ) (xs : List K) : K := (xs.map fun x => x ^ z).sum

/-- **The count-level individual power on the Round domain**:
`∑_{g ∈ 𝒢_h} C_h^g(s)^z`, the power sum of the capabilities of human `h` for the listed goals
at the state `s`.  The EMPO paper's individual power is its binary logarithm; the count itself
is the quantity that the exact layer computes and compares.

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the scalars
* `C`: goal-attainment capability
* `z`: the exponent `ζ`, a natural number
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions and the goal labels of the model (implicit)
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is that sum, a scalar. -/
def RoundGACObject.powerCount [Semiring K] (C : RoundGACObject K) (z : ℕ) {n : ℕ}
    {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar) (h : Fin n)
    (s : St) : K :=
  ((M.goals h).map fun g => C.val M πr h g s ^ z).sum

/-- The power sum of the empty list is `0`.

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the scalars
* `z`: the exponent

The result is `listPowSum z [] = 0`. -/
theorem listPowSum_nil [Semiring K] (z : ℕ) : listPowSum z ([] : List K) = 0 := rfl

/-- The power sum, one entry at a time.

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the scalars
* `z`: the exponent
* `x`: the first entry
* `xs`: the later entries

The result is `listPowSum z (x :: xs) = x ^ z + listPowSum z xs`. -/
theorem listPowSum_cons [Semiring K] (z : ℕ) (x : K) (xs : List K) :
    listPowSum z (x :: xs) = x ^ z + listPowSum z xs := by
  unfold listPowSum
  rw [List.map_cons, List.sum_cons]

/-- **The count-level individual power is the power sum of the capabilities.**

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the scalars
* `C`: goal-attainment capability
* `z`: the exponent
* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `RoundGACObject.powerCount` (implicit)
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is `C.powerCount z M πr h s = listPowSum z` of the list of the values `C.val M πr h g s`
for `g` in `M.goals h`. -/
theorem RoundGACObject.powerCount_eq_listPowSum [Semiring K] (C : RoundGACObject K) (z : ℕ) {n : ℕ}
    {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar) (h : Fin n)
    (s : St) :
    C.powerCount z M πr h s = listPowSum z ((M.goals h).map fun g => C.val M πr h g s) := by
  unfold RoundGACObject.powerCount listPowSum
  rw [List.map_map]
  rfl

/-- **The linear case**: for `z = 1` the power sum is the sum.

* `K`: the scalars (implicit)
* `[Semiring K]`: the arithmetic of the scalars
* `xs`: the list of values

The result is `listPowSum 1 xs = xs.sum`. -/
theorem listPowSum_one [Semiring K] (xs : List K) : listPowSum 1 xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [listPowSum_cons, ih, pow_one, List.sum_cons]

/-- **A common delay**: if every value is multiplied by `γ`, the power sum is multiplied by
`γ^z`.

* `K`: the scalars (implicit)
* `[CommSemiring K]`: the arithmetic of the scalars
* `z`: the exponent
* `γ`: the common factor
* `xs`: the list of values

The result is `listPowSum z (xs.map fun x => γ * x) = γ ^ z * listPowSum z xs`. -/
theorem listPowSum_map_mul [CommSemiring K] (z : ℕ) (γ : K) (xs : List K) :
    listPowSum z (xs.map fun x => γ * x) = γ ^ z * listPowSum z xs := by
  induction xs with
  | nil => rw [List.map_nil, listPowSum_nil, mul_zero]
  | cons x xs ih => rw [List.map_cons, listPowSum_cons, listPowSum_cons, ih, mul_pow, mul_add]

/-- **Transfer along a homomorphism of the scalars** (for example from the rationals to the
reals).

* `K`, `K'`: the scalars (implicit)
* `[Semiring K]`, `[Semiring K']`: their arithmetic
* `f`: the homomorphism
* `z`: the exponent
* `xs`: the list of values

The result is `f (listPowSum z xs) = listPowSum z (xs.map f)`. -/
theorem map_listPowSum {K' : Type} [Semiring K] [Semiring K'] (f : K →+* K') (z : ℕ)
    (xs : List K) : f (listPowSum z xs) = listPowSum z (xs.map f) := by
  induction xs with
  | nil => rw [List.map_nil, listPowSum_nil, listPowSum_nil, map_zero]
  | cons x xs ih => rw [List.map_cons, listPowSum_cons, listPowSum_cons, map_add, map_pow, ih]

section Order

variable [Semiring K] [PartialOrder K] [IsOrderedRing K]

/-- The power sum of values that are not negative is not negative.

* `K`: the scalars (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `z`: the exponent
* `xs`: the list of values (implicit)
* `h0`: every entry is `≥ 0`

The result is `0 ≤ listPowSum z xs`. -/
theorem listPowSum_nonneg (z : ℕ) {xs : List K} (h0 : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ listPowSum z xs := by
  induction xs with
  | nil => exact le_of_eq (listPowSum_nil z).symm
  | cons x xs ih =>
    rw [listPowSum_cons]
    exact add_nonneg (pow_nonneg (h0 x (List.mem_cons_self ..)) z)
      (ih fun y hy => h0 y (List.mem_cons_of_mem _ hy))

/-- **A certain goal gives a count of at least one**: if some value is `1` and none is
negative, the power sum is at least `1`.  Under coverage (G1) the state lies in a goal, whose
capability is `1`; hence individual power is not negative.

* `K`: the scalars (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `z`: the exponent
* `xs`: the list of values (implicit)
* `h0`: every entry is `≥ 0`
* `h1`: `1` is an entry

The result is `1 ≤ listPowSum z xs`. -/
theorem one_le_listPowSum (z : ℕ) {xs : List K} (h0 : ∀ x ∈ xs, 0 ≤ x) (h1 : (1 : K) ∈ xs) :
    1 ≤ listPowSum z xs := by
  induction xs with
  | nil => simp at h1
  | cons x xs ih =>
    have h0' : ∀ y ∈ xs, 0 ≤ y := fun y hy => h0 y (List.mem_cons_of_mem _ hy)
    rw [listPowSum_cons]
    rcases List.mem_cons.1 h1 with h | h
    · rw [← h, one_pow]
      exact le_add_of_nonneg_right (listPowSum_nonneg z h0')
    · exact le_trans (ih h0' h)
        (le_add_of_nonneg_left (pow_nonneg (h0 x (List.mem_cons_self ..)) z))

/-- **The count is at most the number of goals**: the power sum of values in `[0, 1]` is at
most the length of the list.

* `K`: the scalars (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `z`: the exponent
* `xs`: the list of values (implicit)
* `h0`: every entry is `≥ 0`
* `h1`: every entry is `≤ 1`

The result is `listPowSum z xs ≤ xs.length`. -/
theorem listPowSum_le_length (z : ℕ) {xs : List K} (h0 : ∀ x ∈ xs, 0 ≤ x)
    (h1 : ∀ x ∈ xs, x ≤ 1) : listPowSum z xs ≤ (xs.length : K) := by
  induction xs with
  | nil => rw [listPowSum_nil, List.length_nil, Nat.cast_zero]
  | cons x xs ih =>
    rw [listPowSum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (add_comm _ _).trans_le (add_le_add
      (ih (fun y hy => h0 y (List.mem_cons_of_mem _ hy))
        fun y hy => h1 y (List.mem_cons_of_mem _ hy))
      (pow_le_one₀ (h0 x (List.mem_cons_self ..)) (h1 x (List.mem_cons_self ..))))

end Order

end Exact

/-! ### Over the reals: the scaled logarithm of the count -/

/-- **The paper's sum with a natural exponent is the count of the exact layer**: for the real
exponent `(z : ℝ)`, the sum `∑_g C^ζ` in the paper's form of individual power (`IPPaperForm`)
is `C.powerCount z`.

* `C`: goal-attainment capability
* `z`: the exponent, a natural number
* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `RoundGACObject.powerCount` (implicit)
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is that equation between the real sum and the count. -/
theorem RoundGACObject.rpow_sum_eq_powerCount (C : RoundGACObject ℝ) (z : ℕ) {n : ℕ}
    {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar) (h : Fin n)
    (s : St) :
    ((M.goals h).map fun g => C.val M πr h g s ^ (z : ℝ)).sum = C.powerCount z M πr h s := by
  unfold RoundGACObject.powerCount
  simp only [Real.rpow_natCast]

/-- **The count is recovered from the scaled logarithm** as a power of two:
`2^(κ · lam · ld X) = X` for `κ · lam = 1` and `X > 0`.  With `X` the count, `lam · ld X` is
individual power on the scale `lam`.

* `κ`: the factor that undoes the scale (implicit)
* `lam`: the scale factor (implicit)
* `X`: the count (implicit)
* `h`: `κ * lam = 1`
* `hX`: `0 < X`

The result is `2 ^ (κ * (lam * Real.logb 2 X)) = X`. -/
theorem two_rpow_scaledLogb {κ lam X : ℝ} (h : κ * lam = 1) (hX : 0 < X) :
    (2 : ℝ) ^ (κ * (lam * Real.logb 2 X)) = X := by
  rw [← mul_assoc, h, one_mul, Real.rpow_logb two_pos (by norm_num) hX]

/-- **The scaled logarithm keeps the order of the counts**, for a positive scale factor.

* `lam`: the scale factor (implicit)
* `X`, `Y`: the counts (implicit)
* `hlam`: `0 < lam`
* `hX`: `0 < X`
* `hY`: `0 < Y`

The result is `lam * Real.logb 2 X ≤ lam * Real.logb 2 Y ↔ X ≤ Y`. -/
theorem scaledLogb_le_iff {lam X Y : ℝ} (hlam : 0 < lam) (hX : 0 < X) (hY : 0 < Y) :
    lam * Real.logb 2 X ≤ lam * Real.logb 2 Y ↔ X ≤ Y :=
  ⟨fun h => (Real.logb_le_logb one_lt_two hX hY).1 (le_of_mul_le_mul_left h hlam),
    fun h => mul_le_mul_of_nonneg_left ((Real.logb_le_logb one_lt_two hX hY).2 h) hlam.le⟩

/-- **Individual power is not negative for a count of at least one** (coverage (G1) and
`one_le_listPowSum`).

* `lam`: the scale factor (implicit)
* `X`: the count (implicit)
* `hlam`: `0 ≤ lam`
* `hX`: `1 ≤ X`

The result is `0 ≤ lam * Real.logb 2 X`. -/
theorem scaledLogb_nonneg {lam X : ℝ} (hlam : 0 ≤ lam) (hX : 1 ≤ X) :
    0 ≤ lam * Real.logb 2 X :=
  mul_nonneg hlam (Real.logb_nonneg one_lt_two hX)

/-- **A common delay shifts individual power by a constant**: by `listPowSum_map_mul` the count is
multiplied by `γ^z`, and the scaled logarithm moves by `lam · z · ld γ`: by `ζ ld γ` on the
paper's scale (`lam = 1`) and by `ld γ` on the rescaled scale (`lam = 1/ζ`).

* `lam`: the scale factor
* `z`: the exponent
* `γ`: the common factor (implicit)
* `X`: the count (implicit)
* `hγ`: `0 < γ`
* `hX`: `0 < X`

The result is
`lam * Real.logb 2 (γ ^ z * X) = lam * z * Real.logb 2 γ + lam * Real.logb 2 X`. -/
theorem scaledLogb_delay (lam : ℝ) (z : ℕ) {γ X : ℝ} (hγ : 0 < γ) (hX : 0 < X) :
    lam * Real.logb 2 (γ ^ z * X) = lam * z * Real.logb 2 γ + lam * Real.logb 2 X := by
  rw [Real.logb_mul (pow_pos hγ z).ne' hX.ne', Real.logb_pow]
  ring

end SafeAgents
