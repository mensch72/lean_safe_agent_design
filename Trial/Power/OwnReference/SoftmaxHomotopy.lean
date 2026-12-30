import SafeAgents.Rules.ProposalExists
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Homotopy of a fixed-reference finite softmax rule

The menu and the action values are fixed.  Only the scores, or a scalar strength
multiplying fixed values, vary.  No fixed-point equation is involved.
-/

namespace SafeAgents.SoftmaxHomotopy

open Filter Topology
open SafeAgents.Constrained

variable {A : Type}

/-- The whole Boltzmann policy depends continuously on the whole score vector. -/
theorem continuous_policy {l : List A} (hl : l ≠ []) (hn : l.Nodup) :
    Continuous (fun s : A → ℝ => fun a => (boltz l s).toFinsupp a) := by
  refine continuous_pi fun a => ?_
  exact continuous_boltz hl hn (s := fun s : A → ℝ => s)
    (fun b _ => continuous_apply b) a

/-- The odds of two available actions are the exponential of their score difference. -/
theorem odds {l : List A} (hn : l.Nodup) (s : A → ℝ) {a b : A}
    (ha : a ∈ l) (hb : b ∈ l) :
    (boltz l s).toFinsupp a = Real.exp (s a - s b) * (boltz l s).toFinsupp b := by
  rw [boltz_apply hn s ha, boltz_apply hn s hb, ← mul_div_assoc, ← Real.exp_add]
  congr 2
  ring

/-- At a fixed menu, probabilities have exactly the order of the scores. -/
theorem apply_lt_apply_iff {l : List A} (hn : l.Nodup) (s : A → ℝ) {a b : A}
    (ha : a ∈ l) (hb : b ∈ l) :
    (boltz l s).toFinsupp a < (boltz l s).toFinsupp b ↔ s a < s b := by
  rw [boltz_apply hn s ha, boltz_apply hn s hb,
    div_lt_div_iff_of_pos_right (sum_exp_pos (List.ne_nil_of_mem ha) s), Real.exp_lt_exp]

/-- At zero strength every available action has probability one over the menu size. -/
theorem apply_zero {l : List A} (hn : l.Nodup) (q : A → ℝ) {a : A} (ha : a ∈ l) :
    (boltz l (fun b => (0 : ℝ) * q b)).toFinsupp a = 1 / (l.length : ℝ) := by
  rw [boltz_apply hn _ ha]
  simp [List.map_const', List.sum_replicate, nsmul_eq_mul]

/-- Normalize a strength-ray probability by the exponential weight of `a`. -/
theorem apply_smul_eq_one_div {l : List A} (hn : l.Nodup) (q : A → ℝ)
    {a : A} (ha : a ∈ l) (β : ℝ) :
    (boltz l (fun b => β * q b)).toFinsupp a =
      1 / (l.map fun b => Real.exp (β * (q b - q a))).sum := by
  rw [boltz_apply hn _ ha]
  have hfac : ∀ b ∈ l, Real.exp (β * q b) =
      Real.exp (β * q a) * Real.exp (β * (q b - q a)) := by
    intro b _
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfac a ha, List.map_congr_left hfac, List.sum_map_mul_left]
  have h := Real.exp_ne_zero (β * q a)
  field_simp
  rw [show β * q a * (1 - 1) = 0 by ring, Real.exp_zero]

/-- Along a strength ray, the probability of a highest-valued action is monotone. -/
theorem apply_smul_monotone {l : List A} (hl : l ≠ []) (hn : l.Nodup) (q : A → ℝ)
    {a : A} (ha : a ∈ l) (hmax : ∀ b ∈ l, q b ≤ q a) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    (boltz l (fun b => β₁ * q b)).toFinsupp a ≤
      (boltz l (fun b => β₂ * q b)).toFinsupp a := by
  rw [apply_smul_eq_one_div hn q ha β₁, apply_smul_eq_one_div hn q ha β₂]
  have hterm : ∀ b ∈ l, Real.exp (β₂ * (q b - q a)) ≤
      Real.exp (β₁ * (q b - q a)) := by
    intro b hb
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonpos_right hβ (sub_nonpos.2 (hmax b hb))
  have hsum : (l.map fun b => Real.exp (β₂ * (q b - q a))).sum ≤
      (l.map fun b => Real.exp (β₁ * (q b - q a))).sum := List.sum_le_sum hterm
  have hpos₁ : 0 < (l.map fun b => Real.exp (β₁ * (q b - q a))).sum := sum_exp_pos hl _
  have hpos₂ : 0 < (l.map fun b => Real.exp (β₂ * (q b - q a))).sum := sum_exp_pos hl _
  exact (div_le_div_iff₀ hpos₁ hpos₂).2 (by simpa using hsum)

/-- The monotonicity is strict when the strength increases and some action has lower value. -/
theorem apply_smul_strictMono {l : List A} (hl : l ≠ []) (hn : l.Nodup) (q : A → ℝ)
    {a : A} (ha : a ∈ l) (hmax : ∀ b ∈ l, q b ≤ q a)
    (hex : ∃ b ∈ l, q b < q a) {β₁ β₂ : ℝ} (hβ : β₁ < β₂) :
    (boltz l (fun b => β₁ * q b)).toFinsupp a <
      (boltz l (fun b => β₂ * q b)).toFinsupp a := by
  rw [apply_smul_eq_one_div hn q ha β₁, apply_smul_eq_one_div hn q ha β₂]
  have hterm : ∀ b ∈ l, Real.exp (β₂ * (q b - q a)) ≤
      Real.exp (β₁ * (q b - q a)) := by
    intro b hb
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonpos_right hβ.le (sub_nonpos.2 (hmax b hb))
  obtain ⟨b, hb, hba⟩ := hex
  have hlt : Real.exp (β₂ * (q b - q a)) < Real.exp (β₁ * (q b - q a)) := by
    apply Real.exp_lt_exp.2
    exact mul_lt_mul_of_neg_right hβ (sub_neg.2 hba)
  have hsum : (l.map fun b => Real.exp (β₂ * (q b - q a))).sum <
      (l.map fun b => Real.exp (β₁ * (q b - q a))).sum :=
    List.sum_lt_sum _ _ hterm ⟨b, hb, hlt⟩
  have hpos₁ : 0 < (l.map fun b => Real.exp (β₁ * (q b - q a))).sum := sum_exp_pos hl _
  have hpos₂ : 0 < (l.map fun b => Real.exp (β₂ * (q b - q a))).sum := sum_exp_pos hl _
  exact (div_lt_div_iff₀ hpos₁ hpos₂).2 (by simpa using hsum)

end SafeAgents.SoftmaxHomotopy
