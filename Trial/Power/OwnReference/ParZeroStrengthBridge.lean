import Trial.Power.OwnReference.ParZeroStrength

/-!
# Exact bridges between the two zero-strength operations

The residual shortfall penalty is invisible when its coefficient vanishes.  On an
affine-present two-action menu, the converse is also explicit: at a fully zeroed own
reference, the residual-penalty fibre agrees precisely when the penalty vanishes or
the two shortfalls agree.
-/

namespace SafeAgents.Constrained.ParOwnBranch

open Set Filter Topology
open SafeAgents.Constrained
open SafeAgents.Constrained.ParGeneralOwnHomotopy

variable {A : Type}

/-- If the residual penalty vanishes at `r`, scaling only assistance and power to zero
gives the same law as scaling all three score strengths to zero. -/
theorem parScale_zero_law_eq_of_penalty_eq_zero {P : Par} (hβ : 0 < P.beta)
    (c : ChoicePoint A) (r : ℝ) (hpen : P.penalty r = 0) :
    (parScale P 0).law c r = zeroStrengthUniformLaw c := by
  rw [← withStrengthScale_zero_law hβ c r]
  have hβ0 : 0 < (parScale P 0).beta := by
    simpa only [parScale, Par.withStrengths] using hβ
  have hβ1 : 0 < (P.withStrengthScale 0).beta := by
    rw [Par.withStrengthScale_beta]
    exact hβ
  apply law_congr hβ0 hβ1 rfl 0
  intro a ha
  rw [parScale_zero_net, Par.withStrengthScale_zero_net, hpen]
  simp

/-- Vanishing residual penalty makes the two zero-strength own fibres agree at `r`. -/
theorem own_parScale_zero_iff_of_penalty_eq_zero {P : Par} (hβ : 0 < P.beta)
    (c : ChoicePoint A) (r : ℝ) (hpen : P.penalty r = 0) :
    own (parScale P 0) c r ↔ own (P.withStrengthScale 0) c r := by
  change c.present ((parScale P 0).law c r) = r ↔
    c.present ((P.withStrengthScale 0).law c r) = r
  rw [parScale_zero_law_eq_of_penalty_eq_zero hβ c r hpen,
    withStrengthScale_zero_law hβ c r]

/-- At a fully zeroed own reference on an affine-present two-action menu, the
residual-penalty operation has the same own reference exactly when its penalty is
zero or the two residual shortfalls agree.  The hypothesis `δ ≠ 0` says that the
present value genuinely depends on the choice probability. -/
theorem own_parScale_zero_pair_affine_iff_of_full_zero
    {P : Par} (hβ : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (α δ : ℝ)
    (hpres : ∀ p ∈ lawsOn c.menu, c.present p = α + δ * p a) (r : ℝ)
    (hδ : δ ≠ 0) (hfull : own (P.withStrengthScale 0) c r) :
    own (parScale P 0) c r ↔
      P.penalty r = 0 ∨ max 0 (r - c.after a) = max 0 (r - c.after b) := by
  have hfull' := (own_withStrengthScale_zero_pair_affine_iff
    hβ hab hm α δ hpres r).1 hfull
  have hpar_iff := own_parScale_zero_pair_affine_iff hβ hab hm α δ hpres r
  constructor
  · intro hpar
    have hpar' := hpar_iff.1 hpar
    by_cases hpen : P.penalty r = 0
    · exact Or.inl hpen
    · right
      have heq : α + δ * Real.sigmoid (-P.penalty r *
          (max 0 (r - c.after a) - max 0 (r - c.after b))) = α + δ / 2 :=
        hpar'.symm.trans hfull'
      have hmul : δ * Real.sigmoid (-P.penalty r *
          (max 0 (r - c.after a) - max 0 (r - c.after b))) = δ * (1 / 2) := by
        have h := add_left_cancel heq
        calc
          _ = δ / 2 := h
          _ = _ := by ring
      have hs : Real.sigmoid (-P.penalty r *
          (max 0 (r - c.after a) - max 0 (r - c.after b))) = 1 / 2 :=
        mul_left_cancel₀ hδ hmul
      have hx : -P.penalty r *
          (max 0 (r - c.after a) - max 0 (r - c.after b)) = 0 := by
        apply Real.sigmoid_injective
        rw [Real.sigmoid_zero]
        simpa only [one_div] using hs
      rcases mul_eq_zero.mp hx with hneg | hdiff
      · exfalso
        apply hpen
        linarith
      · exact sub_eq_zero.mp hdiff
  · rintro (hpen | hshort)
    · apply hpar_iff.2
      rw [hpen]
      simp only [neg_zero, zero_mul, Real.sigmoid_zero]
      simpa [div_eq_mul_inv] using hfull'
    · exact (own_parScale_zero_pair_affine_iff_of_shortfall_eq
        hβ hab hm α δ hpres r hshort).2 hfull'

/-- When the residual penalty is nonzero, agreement at a fully zeroed own reference
is equivalent to equality of the two shortfalls. -/
theorem own_parScale_zero_pair_affine_iff_of_full_zero_of_penalty_ne_zero
    {P : Par} (hβ : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (α δ : ℝ)
    (hpres : ∀ p ∈ lawsOn c.menu, c.present p = α + δ * p a) (r : ℝ)
    (hδ : δ ≠ 0) (hpen : P.penalty r ≠ 0)
    (hfull : own (P.withStrengthScale 0) c r) :
    own (parScale P 0) c r ↔
      max 0 (r - c.after a) = max 0 (r - c.after b) := by
  rw [own_parScale_zero_pair_affine_iff_of_full_zero
    hβ hab hm α δ hpres r hδ hfull]
  exact or_iff_right hpen

end SafeAgents.Constrained.ParOwnBranch
