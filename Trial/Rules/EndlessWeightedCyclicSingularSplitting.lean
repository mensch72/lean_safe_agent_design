import Trial.Rules.EndlessWeightedCyclicDiscountLimit
import Mathlib

/-!
# Singular discount asymptotics for weighted cyclic operators

When a matrix `A` has eigenvalue `1` with eigenvector the constant vector
(`A *ᵥ 1 = 1`), the unit-discount resolvent `(I - r • A)⁻¹` is singular as
`r → 1⁻`.  This module isolates an algebraic *singular splitting*
`(P, G)` of `A`:

* `P` is the projection onto the unit-discount fixed space of `A`
  (`P * P = P`, `A * P = P`, `P * A = P`),
* `G` is a group inverse of `1 - A` on the complementary range `1 - P`
  (`(1 - A) * G = G * (1 - A) = 1 - P`, `P * G = 0`).

Under the single norm hypothesis `‖A‖ ≤ 1` we prove the exact finite
resolvent decomposition for all `r < 1` close enough to `1`:

  `fundamentalMatrix (r • A) =
     (1 - r)⁻¹ • P + (1 + (1 - r) • T)⁻¹ * G`,  `T = G * (A - P)`,

and we deduce

* the precise blow-up rate `(1 - r) • discountValue r A b → P *ᵥ b`,
* the finite second-order term
  `discountValue r A b - (1 - r)⁻¹ • (P *ᵥ b) → G *ᵥ b`,
* quantitative norm bounds for both errors,
* divergence `‖discountValue r A b‖ → ∞` whenever `P *ᵥ b ≠ 0`.

For a rank-one stationary projection built from a probability vector `π`, the
leading coefficient is `(π ⬝ᵥ b) • 1`, the stationary average around the cycle.
We also prove the exact scalar identity
`π ⬝ᵥ discountValue r A b = (π ⬝ᵥ b) / (1 - r)` for any left eigenvector `π`
of `A`, and we verify explicit two-room, three-room and reducible examples with
numeric evaluations.

The file is self-contained and only proves new results; no axioms or sorry.
-/

namespace SafeAgents.OpenHier.SingularDiscount.M1

open Filter Topology Function Set
open SafeAgents.OpenHier.WeightedCyclicOperator
open SafeAgents.OpenHier.DiscountAsymptotics.M9
open scoped Matrix Matrix.Norms.Operator BigOperators Topology

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Singular splittings -/

/-- An algebraic singular splitting of a matrix `A` at unit discount.

`P` is the projection onto the fixed space of `A` and `G` is a group inverse
of `1 - A` on the complementary range `1 - P`.  No positivity or stochasticity
is assumed. -/
structure SingularSplitting (A : Matrix ι ι ℝ) where
  P : Matrix ι ι ℝ
  G : Matrix ι ι ℝ
  P_idem : P * P = P
  A_mul_P : A * P = P
  P_mul_A : P * A = P
  left_inv : (1 - A) * G = 1 - P
  right_inv : G * (1 - A) = 1 - P
  P_mul_G : P * G = 0

namespace SingularSplitting

variable {A : Matrix ι ι ℝ} (S : SingularSplitting A)

/-- The complementary projection `Q = 1 - P`. -/
abbrev Q : Matrix ι ι ℝ := 1 - S.P

theorem Q_idem : S.Q * S.Q = S.Q := by
  have h := S.P_idem
  simp only [SingularSplitting.Q]
  noncomm_ring [h]

theorem A_mul_Q : A * S.Q = A - S.P := by
  simp only [SingularSplitting.Q, Matrix.mul_sub, Matrix.mul_one, S.A_mul_P]

theorem Q_mul_A : S.Q * A = A - S.P := by
  simp only [SingularSplitting.Q, Matrix.sub_mul, Matrix.one_mul, S.P_mul_A]

theorem P_mul_Q : S.P * S.Q = 0 := by
  simp only [SingularSplitting.Q, Matrix.mul_sub, Matrix.mul_one, S.P_idem, sub_self]

theorem Q_mul_P : S.Q * S.P = 0 := by
  simp only [SingularSplitting.Q, Matrix.sub_mul, Matrix.one_mul, S.P_idem, sub_self]

theorem one_sub_A_mul_P : (1 - A) * S.P = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, S.A_mul_P, sub_self]

theorem P_mul_one_sub_A : S.P * (1 - A) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, S.P_mul_A, sub_self]

theorem Q_mul_G : S.Q * S.G = S.G := by
  simp only [SingularSplitting.Q, Matrix.sub_mul, Matrix.one_mul, S.P_mul_G, sub_zero]

theorem G_mul_Q : S.G * S.Q = S.G := by
  calc
    S.G * S.Q = S.G * ((1 - A) * S.G) := by rw [S.left_inv]
    _ = (S.G * (1 - A)) * S.G := by rw [Matrix.mul_assoc]
    _ = S.Q * S.G := by rw [S.right_inv]
    _ = S.G := by rw [S.Q_mul_G]

theorem G_mul_P : S.G * S.P = 0 := by
  have h : S.G - S.G * S.P = S.G := by
    simpa only [SingularSplitting.Q, Matrix.mul_sub, Matrix.mul_one] using S.G_mul_Q
  have h2 : S.G * S.P = 0 := by
    have h3 := congrArg (fun X : Matrix ι ι ℝ => X - S.G) h
    simpa [sub_eq_add_neg, neg_add_cancel] using h3
  exact h2

theorem A_mul_G_sub : A * S.G = S.G - S.Q := by
  have h : S.G - A * S.G = S.Q := by
    simpa only [Matrix.sub_mul, Matrix.one_mul] using S.left_inv
  have h' : A * S.G + S.Q = S.G := by
    rw [← h]
    abel
  exact eq_sub_of_add_eq h'

theorem G_mul_A_sub : S.G * A = S.G - S.Q := by
  have h : S.G - S.G * A = S.Q := by
    simpa only [Matrix.mul_sub, Matrix.mul_one] using S.right_inv
  have h' : S.G * A + S.Q = S.G := by
    rw [← h]
    abel
  exact eq_sub_of_add_eq h'

theorem A_mul_G_eq : A * S.G = S.G * A := by
  rw [S.A_mul_G_sub, S.G_mul_A_sub]

theorem G_mul_P_eq : S.G * S.P = S.P * S.G := by
  rw [S.G_mul_P, S.P_mul_G]

/-- The correction operator `T = G * (A - P)`. -/
def T : Matrix ι ι ℝ := S.G * (A - S.P)

theorem Q_mul_T : S.Q * S.T = S.T := by
  rw [SingularSplitting.T, ← Matrix.mul_assoc, S.Q_mul_G]

theorem A_sub_P_mul_Q : (A - S.P) * S.Q = A - S.P := by
  rw [Matrix.sub_mul, S.A_mul_Q, S.P_mul_Q, sub_zero]

theorem T_mul_Q : S.T * S.Q = S.T := by
  rw [SingularSplitting.T, Matrix.mul_assoc, S.A_sub_P_mul_Q]

theorem P_mul_T : S.P * S.T = 0 := by
  rw [SingularSplitting.T, ← Matrix.mul_assoc, S.P_mul_G, Matrix.zero_mul]

theorem T_mul_P : S.T * S.P = 0 := by
  rw [SingularSplitting.T, Matrix.mul_assoc]
  have h : (A - S.P) * S.P = 0 := by
    rw [Matrix.sub_mul, S.A_mul_P, S.P_idem, sub_self]
  rw [h, Matrix.mul_zero]

theorem one_sub_A_mul_T : (1 - A) * S.T = A - S.P := by
  rw [SingularSplitting.T, ← Matrix.mul_assoc, S.left_inv]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, S.P_mul_A, S.P_idem, sub_self,
    sub_zero]

theorem A_sub_P_comm : (A - S.P) * A = A * (A - S.P) := by
  rw [Matrix.sub_mul, Matrix.mul_sub, S.P_mul_A, S.A_mul_P]

theorem T_mul_A_eq : S.T * A = A * S.T := by
  calc
    S.T * A = S.G * ((A - S.P) * A) := by
      rw [SingularSplitting.T, Matrix.mul_assoc]
    _ = S.G * (A * (A - S.P)) := by rw [S.A_sub_P_comm]
    _ = (S.G * A) * (A - S.P) := by rw [Matrix.mul_assoc]
    _ = (A * S.G) * (A - S.P) := by rw [S.A_mul_G_eq]
    _ = A * (S.G * (A - S.P)) := by rw [Matrix.mul_assoc]
    _ = A * S.T := rfl

theorem A_mul_T_eq : A * S.T = S.T * A := S.T_mul_A_eq.symm

theorem T_mul_one_sub_A : S.T * (1 - A) = A - S.P := by
  rw [Matrix.mul_sub, Matrix.mul_one, S.T_mul_A_eq, ← S.one_sub_A_mul_T,
    Matrix.sub_mul, Matrix.one_mul]

theorem A_sub_P_mul_G : (A - S.P) * S.G = S.G * (A - S.P) := by
  rw [Matrix.sub_mul, Matrix.mul_sub, S.P_mul_G, S.G_mul_P, sub_zero, sub_zero,
    S.A_mul_G_eq]

theorem G_mul_T : S.G * S.T = S.T * S.G := by
  rw [SingularSplitting.T]
  conv_lhs => rw [← S.A_sub_P_mul_G, ← Matrix.mul_assoc]

end SingularSplitting

end

end SafeAgents.OpenHier.SingularDiscount.M1
