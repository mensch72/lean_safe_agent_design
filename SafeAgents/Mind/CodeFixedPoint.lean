import SafeAgents.Mind.CodeInner
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# MARKED fixed-point construction for models that contain themselves (plan task 5.4, HX-4)

**This file is the separate fixed-point construction** of plan Section 5.11, extension point A.  The
theorems on well nested codes (`SafeAgents/Mind/CodeOrder.lean`, `CodeDepth.lean`, `CodeInner.lean`)
do not use it.  Here a code may contain itself, directly or through other codes, and its value is
defined by an equation that has to be solved: nothing is evaluated bottom-up.

For finitely many codes and an inner value that enters linearly the equation is `v = b + A v`: the
value of `c` is `b c` plus, for every code `c'`, the weight `A c c'` times the value of `c'`.

* **The equation.**  `IsFixedPointOfCodes A b v`.
* **When it has exactly one solution.**  `fixedPoint_existsUnique_of_zero`: if `v = A v` has only
  the solution 0 (an injective linear map on a finite-dimensional space is onto; no limits, so it
  holds over ℚ).  `fixedPoint_alternative`: whether there is exactly one solution depends on the
  weights `A` alone, not on `b`.
* **Discounting.**  `fixedPoint_eq_zero_of_bound`, `fixedPoint_existsUnique`: exactly one solution
  if the total weight `∑ c', |A c c'|` is at most some `q < 1` (by the maximum of `|v|`).
  `fixedPoint_abs_le`: a bound on it; `fixedPoint_cut`: the evaluation cut off after `n` levels
  misses it by at most `qⁿ R`.
* **The construction.**  `fixedPointValue A b = (1 - A)⁻¹ b`, with `fixedPointValue_spec`.
* **Agreement with the evaluation along an order** (goal (d)).  `fixedPointValue_eq_innerBelow`: for
  well nested codes the construction gives the value of `innerBelow`, without any bound.
-/

namespace SafeAgents
namespace Mind

open Matrix

variable {C K : Type}

/-! ### The equation -/

/-- **(fixed-point construction) `v` solves the equation of codes that may contain themselves**:
`v = b + A v`.

* `K`: the scalars
* `C`: the codes
* `[Semiring K]`, `[Fintype C]`: the finite sums
* `A`: the weights: the value of `c` counts the value of `c'` with the weight `A c c'`; the entry
  `A c c` is the weight with which a code counts its own value
* `b`: the part of the value of each code that reads no inner value
* `v`: the candidate values

The result is the proposition `v c = b c + ∑ c', A c c' * v c'` for every code `c`. -/
def IsFixedPointOfCodes [Semiring K] [Fintype C] (A : Matrix C C K) (b v : C → K) : Prop :=
  ∀ c, v c = b c + ∑ c', A c c' * v c'

/-- (fixed-point construction) the equation as an equation of vectors.

* `K`: the scalars
* `C`: the codes
* `[Field K]`, `[Fintype C]`, `[DecidableEq C]`: matrices over `K` indexed by the codes
* `A`: the weights
* `b`: the part without inner values
* `v`: the candidate values

The result is the equivalence of the equation and `(1 - A) v = b`. -/
theorem isFixedPointOfCodes_iff [Field K] [Fintype C] [DecidableEq C] (A : Matrix C C K)
    (b v : C → K) : IsFixedPointOfCodes A b v ↔ (1 - A) *ᵥ v = b := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add]
  exact ⟨fun h => funext h, fun h c => congrFun h c⟩

/-- (fixed-point construction) the difference of two solutions solves the equation without `b`.

* `K`: the scalars
* `C`: the codes
* `[Field K]`, `[Fintype C]`: the finite sums and differences
* `A`: the weights
* `b`: the part without inner values
* `v`, `v'`: two solutions
* `h`, `h'`: they solve the equation

The result is `IsFixedPointOfCodes A 0 (v - v')`. -/
theorem IsFixedPointOfCodes.sub [Field K] [Fintype C] {A : Matrix C C K} {b v v' : C → K}
    (h : IsFixedPointOfCodes A b v) (h' : IsFixedPointOfCodes A b v') :
    IsFixedPointOfCodes A 0 (v - v') := by
  intro c
  simp only [Pi.sub_apply, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib]
  rw [h c, h' c]
  ring

/-! ### When there is exactly one solution -/

/-- **(fixed-point construction) existence from uniqueness**: if the equation without `b` has only
the solution 0, then the equation has exactly one solution, for every `b`.

An injective linear map on a finite-dimensional space is onto; no limit is taken, so this holds
over ℚ.

* `K`: the scalars, a field (no order is needed)
* `C`: the codes, finitely many
* `[Field K]`, `[Fintype C]`: as in `IsFixedPointOfCodes`
* `A`: the weights
* `h`: `v = A v` holds for `v = 0` only
* `b`: the part without inner values

The result is `∃! v, IsFixedPointOfCodes A b v`. -/
theorem fixedPoint_existsUnique_of_zero [Field K] [Fintype C] {A : Matrix C C K}
    (h : ∀ v, IsFixedPointOfCodes A 0 v → v = 0) (b : C → K) :
    ∃! v, IsFixedPointOfCodes A b v := by
  classical
  have hinj : Function.Injective (Matrix.mulVecLin (1 - A)) :=
    (injective_iff_map_eq_zero _).2 fun v hv => h v ((isFixedPointOfCodes_iff A 0 v).2 hv)
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hinj b
  refine ⟨v, (isFixedPointOfCodes_iff A b v).2 hv, fun v' hv' => hinj ?_⟩
  exact ((isFixedPointOfCodes_iff A b v').1 hv').trans hv.symm

/-- **(fixed-point construction) the weights alone decide**: either the equation has exactly one
solution for every `b`, or for no `b` (then it has none or several).

* `K`: the scalars, a field
* `C`: the codes, finitely many
* `[Field K]`, `[Fintype C]`: as in `IsFixedPointOfCodes`
* `A`: the weights with which the codes count the values of codes

The result is the disjunction of the two cases. -/
theorem fixedPoint_alternative [Field K] [Fintype C] (A : Matrix C C K) :
    (∀ b, ∃! v, IsFixedPointOfCodes A b v) ∨ ∀ b, ¬ ∃! v, IsFixedPointOfCodes A b v := by
  by_cases h : ∀ v, IsFixedPointOfCodes A 0 v → v = 0
  · exact Or.inl (fixedPoint_existsUnique_of_zero h)
  · refine Or.inr fun b ⟨v, hv, hu⟩ => h fun v₀ hv₀ => ?_
    have hs : IsFixedPointOfCodes A b (v + v₀) := by
      intro c
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [hv c, hv₀ c]
      simp only [Pi.zero_apply]
      ring
    simpa using hu _ hs

/-! ### Discounting -/

section Bound

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype C]

/-- **(fixed-point construction) uniqueness under discounting**: if the total weight that every
code puts on inner values is at most `q < 1`, then `v = A v` only for `v = 0`.

At a code where `|v|` is largest, `|v| ≤ q |v|`.

* `K`: the scalars, an ordered field
* `C`: the codes, finitely many
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[Fintype C]`: the sums and the bound
* `A`: the weights
* `q`: the bound
* `hq`: `q < 1`
* `hA`: `∑ c', |A c c'| ≤ q` for every code `c`
* `v`: a solution of the equation without `b`
* `hv`: it solves the equation

The result is `v = 0`. -/
theorem fixedPoint_eq_zero_of_bound {A : Matrix C C K} {q : K} (hq : q < 1)
    (hA : ∀ c, ∑ c', |A c c'| ≤ q) {v : C → K} (hv : IsFixedPointOfCodes A 0 v) : v = 0 := by
  funext c
  have : Nonempty C := ⟨c⟩
  obtain ⟨c₀, hc₀⟩ := Finite.exists_max fun c => |v c|
  have h1 : |v c₀| ≤ q * |v c₀| := by
    calc |v c₀| = |∑ c', A c₀ c' * v c'| := congrArg _ ((hv c₀).trans (zero_add _))
      _ ≤ ∑ c', |A c₀ c' * v c'| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c', |A c₀ c'| * |v c₀| := Finset.sum_le_sum fun c' _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hc₀ c') (abs_nonneg _)
      _ = (∑ c', |A c₀ c'|) * |v c₀| := (Finset.sum_mul _ _ _).symm
      _ ≤ q * |v c₀| := mul_le_mul_of_nonneg_right (hA c₀) (abs_nonneg _)
  have h2 : |v c₀| ≤ 0 := by
    by_contra h
    have := mul_pos (sub_pos.2 hq) (not_le.1 h)
    linarith
  exact abs_nonpos_iff.1 ((hc₀ c).trans h2)

/-- **(fixed-point construction) existence and uniqueness under discounting**: a model may contain
itself, if every code puts a total weight of at most `q < 1` on inner values.

* `K`: the scalars, an ordered field (for example ℚ)
* `C`: the codes, finitely many
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[Fintype C]`: the sums and the bound
* `A`: the weights
* `q`: the bound
* `hq`: `q < 1`
* `hA`: `∑ c', |A c c'| ≤ q` for every code `c`
* `b`: the part without inner values

The result is `∃! v, IsFixedPointOfCodes A b v`. -/
theorem fixedPoint_existsUnique {A : Matrix C C K} {q : K} (hq : q < 1)
    (hA : ∀ c, ∑ c', |A c c'| ≤ q) (b : C → K) : ∃! v, IsFixedPointOfCodes A b v :=
  fixedPoint_existsUnique_of_zero (fun _ hv => fixedPoint_eq_zero_of_bound hq hA hv) b

/-- (fixed-point construction) **the solution is bounded** by the bound on `b`, divided by `1 - q`.

* `K`: the scalars, an ordered field
* `C`: the codes, finitely many
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[Fintype C]`: the sums and the bound
* `A`: the weights
* `q`: the bound on the weights
* `hq`: `q < 1`
* `hA`: `∑ c', |A c c'| ≤ q` for every code `c`
* `b`: the part without inner values
* `B`: a bound on it
* `hb`: `|b c| ≤ B` for every code
* `v`: the solution
* `hv`: it solves the equation
* `c`: the code

The result is `|v c| ≤ B / (1 - q)`. -/
theorem fixedPoint_abs_le {A : Matrix C C K} {q : K} (hq : q < 1)
    (hA : ∀ c, ∑ c', |A c c'| ≤ q) {b : C → K} {B : K} (hb : ∀ c, |b c| ≤ B) {v : C → K}
    (hv : IsFixedPointOfCodes A b v) (c : C) : |v c| ≤ B / (1 - q) := by
  have : Nonempty C := ⟨c⟩
  obtain ⟨c₀, hc₀⟩ := Finite.exists_max fun c => |v c|
  refine (hc₀ c).trans ((le_div_iff₀ (sub_pos.2 hq)).2 ?_)
  have h1 : |v c₀| ≤ B + q * |v c₀| := by
    calc |v c₀| = |b c₀ + ∑ c', A c₀ c' * v c'| := congrArg _ (hv c₀)
      _ ≤ |b c₀| + |∑ c', A c₀ c' * v c'| := abs_add_le _ _
      _ ≤ B + ∑ c', |A c₀ c'| * |v c₀| := add_le_add (hb c₀)
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c' _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hc₀ c') (abs_nonneg _)))
      _ = B + (∑ c', |A c₀ c'|) * |v c₀| := by rw [Finset.sum_mul]
      _ ≤ B + q * |v c₀| := by gcongr; exact hA c₀
  linarith

/-- **(fixed-point construction) finitely many levels come close to the fixed point**: the
evaluation cut off after `n` levels of nesting, with any default, misses the value of the model
that contains itself by at most `qⁿ R`.

So a model that contains itself is approached by models of finite nesting depth, if inner values are
discounted.

* `K`: the scalars, an ordered field
* `C`: the codes, finitely many
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[Fintype C]`: the sums and the bound
* `A`: the weights
* `q`: the bound on the weights
* `hA`: `∑ c', |A c c'| ≤ q` for every code `c`
* `b`: the part without inner values
* `v`: a solution
* `hv`: it solves the equation
* `bot`: the default values
* `R`: a bound on the error of the default
* `hR`: `|v c - bot c| ≤ R` for every code
* `n`: the number of levels
* `c`: the code

The result is the bound on `|v c - rankRec (c ↦ b c + ∑ c', A c c' * u c') bot n c|`. -/
theorem fixedPoint_cut {A : Matrix C C K} {q : K} (hA : ∀ c, ∑ c', |A c c'| ≤ q) {b v : C → K}
    (hv : IsFixedPointOfCodes A b v) {bot : C → K} {R : K} (hR : ∀ c, |v c - bot c| ≤ R) (n : ℕ)
    (c : C) : |v c - rankRec (fun c u => b c + ∑ c', A c c' * u c') bot n c| ≤ q ^ n * R := by
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR c)
  have hq0 : 0 ≤ q := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hA c)
  induction n generalizing c with
  | zero => simpa [rankRec] using hR c
  | succ n ih =>
    set u := rankRec (fun c u => b c + ∑ c', A c c' * u c') bot n with hu
    have he : v c - (b c + ∑ c', A c c' * u c') = ∑ c', A c c' * (v c' - u c') := by
      conv_lhs => rw [hv c]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    show |v c - (b c + ∑ c', A c c' * u c')| ≤ _
    rw [he]
    calc |∑ c', A c c' * (v c' - u c')|
        ≤ ∑ c', |A c c'| * (q ^ n * R) := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun c' _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ih c') (abs_nonneg _))
      _ = (∑ c', |A c c'|) * (q ^ n * R) := (Finset.sum_mul _ _ _).symm
      _ ≤ q * (q ^ n * R) :=
          mul_le_mul_of_nonneg_right (hA c) (mul_nonneg (pow_nonneg hq0 n) hR0)
      _ = q ^ (n + 1) * R := by ring

end Bound

/-! ### The construction, and its agreement with the evaluation along an order -/

/-- **(fixed-point construction) the value of codes that may contain themselves**: `(1 - A)⁻¹ b`.

It is the solution of `v = b + A v` where there is exactly one (`fixedPointValue_spec`); where the
matrix has no inverse it is 0, by the convention of Mathlib, and means nothing.

* `K`: the scalars, a field
* `C`: the codes, finitely many
* `[Field K]`, `[Fintype C]`, `[DecidableEq C]`: the inverse of a matrix indexed by the codes
* `A`: the weights
* `b`: the part without inner values

The result is the value of every code, a function `C → K`. -/
noncomputable def fixedPointValue [Field K] [Fintype C] [DecidableEq C] (A : Matrix C C K)
    (b : C → K) : C → K :=
  (1 - A)⁻¹ *ᵥ b

/-- **(fixed-point construction) the construction solves the equation**, and nothing else does, if
`v = A v` has only the solution 0.

* `K`: the scalars, a field
* `C`: the codes, finitely many
* `[Field K]`, `[Fintype C]`, `[DecidableEq C]`: as in `fixedPointValue`
* `A`: the weights
* `h`: `v = A v` holds for `v = 0` only (for example by `fixedPoint_eq_zero_of_bound`)
* `b`: the part without inner values
* `v`: the candidate values

The result is the equivalence of `IsFixedPointOfCodes A b v` and `v = fixedPointValue A b`. -/
theorem fixedPointValue_spec [Field K] [Fintype C] [DecidableEq C] {A : Matrix C C K}
    (h : ∀ v, IsFixedPointOfCodes A 0 v → v = 0) (b v : C → K) :
    IsFixedPointOfCodes A b v ↔ v = fixedPointValue A b := by
  have hinj : Function.Injective (Matrix.mulVec (1 - A)) :=
    (injective_iff_map_eq_zero (Matrix.mulVecLin (1 - A))).2 fun v hv =>
      h v ((isFixedPointOfCodes_iff A 0 v).2 hv)
  have hdet : IsUnit (1 - A).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)
  have hs : (1 - A) *ᵥ fixedPointValue A b = b := by
    rw [fixedPointValue, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rw [isFixedPointOfCodes_iff]
  exact ⟨fun hv => hinj (hv.trans hs.symm), fun hv => hv ▸ hs⟩

/-- (fixed-point construction) the step of the equation reads only along the references, if a code
puts no weight on codes that it does not refer to.

* `K`: the scalars
* `C`: the codes
* `[Semiring K]`, `[Fintype C]`: the finite sums
* `A`: the weights
* `b`: the part without inner values
* `R`: the references
* `hR`: `R c c'` wherever `A c c' ≠ 0`

The result is `ReadsOnly R` for the step `(c, u) ↦ b c + ∑ c', A c c' * u c'`. -/
theorem fixedPointStep_readsOnly [Semiring K] [Fintype C] {A : Matrix C C K} (b : C → K)
    {R : C → C → Prop} (hR : ∀ c c', A c c' ≠ 0 → R c c') :
    ReadsOnly R fun c u => b c + ∑ c', A c c' * u c' := by
  intro c u u' h
  refine congrArg (b c + ·) (Finset.sum_congr rfl fun c' _ => ?_)
  by_cases h0 : A c c' = 0
  · rw [h0, zero_mul, zero_mul]
  · rw [h c' (hR c c' h0)]

/-- **(fixed-point construction) agreement with the evaluation along an order**: for well nested
codes the construction gives the same values as `innerBelow`, along every order that contains the
references, and without any bound on the weights.

* `K`: the scalars, a field
* `C`: the codes, finitely many
* `[Field K]`, `[Fintype C]`, `[DecidableEq C]`: as in `fixedPointValue`
* `A`: the weights
* `b`: the part without inner values
* `R`: the references
* `hR`: `R c c'` wherever `A c c' ≠ 0`
* `lt`: an order on the codes
* `wf`: `lt` is well founded
* `hlt`: every code referred to is below the code that refers to it
* `bot`: the default values (any)

The result is `fixedPointValue A b = innerBelow wf (c ↦ b c + ∑ c', A c c' * u c') bot`. -/
theorem fixedPointValue_eq_innerBelow [Field K] [Fintype C] [DecidableEq C] {A : Matrix C C K}
    (b : C → K) {R lt : C → C → Prop} (hR : ∀ c c', A c c' ≠ 0 → R c c') (wf : WellFounded lt)
    (hlt : ∀ c c', R c c' → lt c' c) (bot : C → K) :
    fixedPointValue A b = innerBelow wf (fun c u => b c + ∑ c', A c c' * u c') bot := by
  have hW : WellNested R := (wellNested_iff_exists_order R).2 ⟨lt, wf, hlt⟩
  have h0 : ∀ v, IsFixedPointOfCodes A 0 v → v = 0 := fun v hv =>
    solution_unique hW (fixedPointStep_readsOnly 0 hR) hv fun c => by simp
  exact ((fixedPointValue_spec h0 b _).1
    (innerBelow_eq wf hlt (fixedPointStep_readsOnly b hR) bot)).symm

end Mind
end SafeAgents
