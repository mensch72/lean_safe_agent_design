import RevealingGoals.Channel

/-!
# Finite information theory: basic facts

Entropy bounds, the data-processing facts used in the paper, conditional independence from
a factorisation, and the agreement of the entropy-difference definitions of `Basic.lean`
with the textbook sum forms.

Proof strategy. Every entropy is written as an expectation over the sample space,
`H(V) = -∑_ω p(ω) log₂ P(V = V ω)` (`H_eq_neg_expect_log`). Two consequences do most of the work:
* entropy only depends on the partition of `Ω` into the fibres of `V`
  (`H_eq_of_fiber_iff`), and coarsening the partition lowers it (`H_le_of_fiber_imp`);
* a finite Gibbs inequality in expectation form (`gibbs_expect`) gives the nonnegativity
  of conditional mutual information, and from it every other inequality.
Points of zero mass are handled by the observation that `P(V = V ω) ≥ p(ω)`.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RevealingGoals

namespace FinProb

variable {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
variable (μ : FinProb Ω)

/-! ### Helpers -/

private theorem pair_apply' (X : Ω → α) (Y : Ω → β) (ω : Ω) : pair X Y ω = (X ω, Y ω) := rfl

/-- The mass of a point is at most the law of its value. -/
theorem p_le_law_apply (V : Ω → α) (ω : Ω) : μ.p ω ≤ μ.law V (V ω) := by
  unfold law
  have h := Finset.single_le_sum (f := fun ω' => if V ω' = V ω then μ.p ω' else 0)
    (fun ω' _ => by split_ifs <;> simp [μ.nonneg]) (Finset.mem_univ ω)
  simpa using h

/-- On the support, the law of the observed value is positive. -/
theorem law_apply_pos_of_pos (V : Ω → α) {ω : Ω} (h : 0 < μ.p ω) : 0 < μ.law V (V ω) :=
  lt_of_lt_of_le h (μ.p_le_law_apply V ω)

/-- A joint probability is at most the marginal of its second coordinate. -/
theorem law_pair_le_snd (X : Ω → α) (Y : Ω → β) (x : α) (y : β) :
    μ.law (pair X Y) (x, y) ≤ μ.law Y y := by
  rw [← μ.law_pair_sum_fst X Y y]
  exact Finset.single_le_sum (f := fun x' => μ.law (pair X Y) (x', y))
    (fun _ _ => μ.law_nonneg _ _) (Finset.mem_univ x)

/-- Marginalising the middle coordinate of a triple. -/
theorem law_triple_sum_mid (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (x : α) (z : γ) :
    ∑ y, μ.law (pair X (pair Y Z)) (x, (y, z)) = μ.law (pair X Z) (x, z) := by
  unfold law
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (Y ω)]
  · simp [pair]
  · intro y _ hy
    simp only [pair, Prod.mk.injEq]
    rw [ite_eq_right_iff]
    rintro ⟨-, h, -⟩
    exact absurd h.symm hy
  · simp

/-- Entropy as an expectation over the sample space: `H(V) = -E[log₂ P(V = V ω)]`. -/
theorem H_eq_neg_expect_log (V : Ω → α) :
    μ.H V = -∑ ω, μ.p ω * log2 (μ.law V (V ω)) := by
  unfold H entropy
  rw [Finset.sum_neg_distrib]
  congr 1
  exact μ.sum_law_mul V (fun x => log2 (μ.law V x))

/-- Two random variables with the same fibres have the same law at the observed value. -/
theorem law_apply_congr {X : Ω → α} {Y : Ω → β} (ω : Ω)
    (h : ∀ ω', X ω' = X ω ↔ Y ω' = Y ω) : μ.law X (X ω) = μ.law Y (Y ω) := by
  unfold law
  exact Finset.sum_congr rfl fun ω' _ => by simp only [h ω']

/-- If the fibres of `X` refine those of `Y`, the law of `Y` at the observed value is larger. -/
theorem law_apply_mono {X : Ω → α} {Y : Ω → β} (ω : Ω)
    (h : ∀ ω', X ω' = X ω → Y ω' = Y ω) : μ.law X (X ω) ≤ μ.law Y (Y ω) := by
  unfold law
  refine Finset.sum_le_sum fun ω' _ => ?_
  by_cases hx : X ω' = X ω
  · simp [hx, h ω' hx]
  · simp only [hx, ↓reduceIte]
    split_ifs <;> simp [μ.nonneg]

/-- Entropy depends only on the partition of the sample space into fibres. -/
theorem H_eq_of_fiber_iff {X : Ω → α} {Y : Ω → β}
    (h : ∀ ω ω', X ω' = X ω ↔ Y ω' = Y ω) : μ.H X = μ.H Y := by
  rw [μ.H_eq_neg_expect_log, μ.H_eq_neg_expect_log]
  congr 1
  exact Finset.sum_congr rfl fun ω _ => by rw [μ.law_apply_congr ω (h ω)]

/-- Coarsening the partition into fibres lowers the entropy. -/
theorem H_le_of_fiber_imp {X : Ω → α} {Y : Ω → β}
    (h : ∀ ω ω', X ω' = X ω → Y ω' = Y ω) : μ.H Y ≤ μ.H X := by
  rw [μ.H_eq_neg_expect_log, μ.H_eq_neg_expect_log, neg_le_neg_iff]
  refine Finset.sum_le_sum fun ω _ => ?_
  rcases (μ.nonneg ω).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · exact mul_le_mul_of_nonneg_left
      (Real.logb_le_logb_of_le one_lt_two (μ.law_apply_pos_of_pos X h0) (μ.law_apply_mono ω (h ω)))
      h0.le

/-- A constant has zero entropy. -/
theorem H_const (c : α) : μ.H (fun _ : Ω => c) = 0 := by
  rw [H_eq_neg_expect_log]
  have h1 : μ.law (fun _ : Ω => c) c = 1 := by
    unfold law
    simp [μ.sum_one]
  simp [h1]

/-- Gibbs' inequality in expectation form: if `E[r] ≤ 1` and `r > 0` on the support,
then `E[log₂ r] ≤ 0`. -/
theorem gibbs_expect (r : Ω → ℝ) (hr : ∀ ω, 0 < μ.p ω → 0 < r ω)
    (hsum : ∑ ω, μ.p ω * r ω ≤ 1) : ∑ ω, μ.p ω * log2 (r ω) ≤ 0 := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have key : ∀ ω, μ.p ω * log2 (r ω) ≤ (μ.p ω * r ω - μ.p ω) / Real.log 2 := by
    intro ω
    rcases (μ.nonneg ω).eq_or_lt with h | h
    · rw [← h]; simp
    · have hr' := hr ω h
      rw [le_div_iff₀ hl]
      have hlog : Real.log (r ω) ≤ r ω - 1 := Real.log_le_sub_one_of_pos hr'
      have e : log2 (r ω) * Real.log 2 = Real.log (r ω) := by
        simp only [log2, Real.logb]
        field_simp
      calc μ.p ω * log2 (r ω) * Real.log 2 = μ.p ω * Real.log (r ω) := by rw [mul_assoc, e]
        _ ≤ μ.p ω * (r ω - 1) := mul_le_mul_of_nonneg_left hlog h.le
        _ = μ.p ω * r ω - μ.p ω := by ring
  calc ∑ ω, μ.p ω * log2 (r ω) ≤ ∑ ω, (μ.p ω * r ω - μ.p ω) / Real.log 2 :=
        Finset.sum_le_sum fun ω _ => key ω
    _ = (∑ ω, μ.p ω * r ω - 1) / Real.log 2 := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, μ.sum_one]
    _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hl.le

/-- Conditional mutual information as an expectation of a log-ratio over the sample space. -/
theorem condMI_eq_expect_log (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    μ.condMI X Y Z = ∑ ω, μ.p ω * log2 (μ.law (pair X (pair Y Z)) (X ω, (Y ω, Z ω)) *
      μ.law Z (Z ω) / (μ.law (pair X Z) (X ω, Z ω) * μ.law (pair Y Z) (Y ω, Z ω))) := by
  have key : ∀ ω, μ.p ω * log2 (μ.law (pair X (pair Y Z)) (X ω, (Y ω, Z ω)) *
      μ.law Z (Z ω) / (μ.law (pair X Z) (X ω, Z ω) * μ.law (pair Y Z) (Y ω, Z ω))) =
      μ.p ω * log2 (μ.law (pair X (pair Y Z)) (pair X (pair Y Z) ω)) +
        μ.p ω * log2 (μ.law Z (Z ω)) - μ.p ω * log2 (μ.law (pair X Z) (pair X Z ω)) -
        μ.p ω * log2 (μ.law (pair Y Z) (pair Y Z ω)) := by
    intro ω
    rcases (μ.nonneg ω).eq_or_lt with h | h
    · rw [← h]; simp
    · have ha := μ.law_apply_pos_of_pos (pair X (pair Y Z)) h
      have hb := μ.law_apply_pos_of_pos Z h
      have hc := μ.law_apply_pos_of_pos (pair X Z) h
      have hd := μ.law_apply_pos_of_pos (pair Y Z) h
      simp only [pair_apply'] at ha hc hd ⊢
      simp only [log2]
      rw [Real.logb_div (mul_pos ha hb).ne' (mul_pos hc hd).ne', Real.logb_mul ha.ne' hb.ne',
        Real.logb_mul hc.ne' hd.ne']
      ring
  rw [Finset.sum_congr rfl fun ω _ => key ω]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  unfold condMI
  rw [μ.H_eq_neg_expect_log (pair X Z), μ.H_eq_neg_expect_log (pair Y Z),
    μ.H_eq_neg_expect_log (pair X (pair Y Z)), μ.H_eq_neg_expect_log Z]
  ring

private theorem ratio_term_le {a A B C : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) : a * (A * B / (a * C)) ≤ A * (B / C) := by
  rcases ha.eq_or_lt with h | h
  · rw [← h]; simp only [zero_mul]; positivity
  · rw [mul_div_assoc', mul_div_mul_left _ _ h.ne', mul_div_assoc]

/-- The normalisation that makes Gibbs' inequality apply to conditional mutual information. -/
theorem condMI_ratio_sum_le_one (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    ∑ ω, μ.p ω * (μ.law (pair X Z) (X ω, Z ω) * μ.law (pair Y Z) (Y ω, Z ω) /
      (μ.law (pair X (pair Y Z)) (X ω, (Y ω, Z ω)) * μ.law Z (Z ω))) ≤ 1 := by
  have h := μ.sum_law_mul (pair X (pair Y Z)) (fun t => μ.law (pair X Z) (t.1, t.2.2) *
    μ.law (pair Y Z) t.2 / (μ.law (pair X (pair Y Z)) t * μ.law Z t.2.2))
  simp only [Fintype.sum_prod_type_right] at h
  calc ∑ ω, μ.p ω * (μ.law (pair X Z) (X ω, Z ω) * μ.law (pair Y Z) (Y ω, Z ω) /
      (μ.law (pair X (pair Y Z)) (X ω, (Y ω, Z ω)) * μ.law Z (Z ω)))
      = ∑ z, ∑ y, ∑ x, μ.law (pair X (pair Y Z)) (x, (y, z)) *
          (μ.law (pair X Z) (x, z) * μ.law (pair Y Z) (y, z) /
            (μ.law (pair X (pair Y Z)) (x, (y, z)) * μ.law Z z)) := h.symm
    _ ≤ ∑ z, ∑ y, ∑ x, μ.law (pair X Z) (x, z) * (μ.law (pair Y Z) (y, z) / μ.law Z z) :=
        Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ =>
          ratio_term_le (μ.law_nonneg _ _) (μ.law_nonneg _ _) (μ.law_nonneg _ _)
            (μ.law_nonneg _ _)
    _ = ∑ z, ∑ y, μ.law Z z * (μ.law (pair Y Z) (y, z) / μ.law Z z) := by
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_mul, μ.law_pair_sum_fst]
    _ = ∑ z, μ.law Z z * (μ.law Z z / μ.law Z z) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.mul_sum, ← Finset.sum_div, μ.law_pair_sum_fst]
    _ = ∑ z, μ.law Z z := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← mul_div_assoc, mul_self_div_self]
    _ = 1 := μ.law_sum_one Z

private theorem cond_term_aux {a b : ℝ} (hab : b = 0 → a = 0) :
    b * -((a / b) * log2 (a / b)) = -(a * log2 a) + a * log2 b := by
  by_cases hb : b = 0
  · simp [hb, hab hb]
  by_cases ha0 : a = 0
  · simp [ha0]
  simp only [log2]
  rw [Real.logb_div ha0 hb]
  field_simp
  ring

/-! ### The stated facts -/

/-- The law of the identity is the mass function itself. -/
theorem law_id : μ.law id = μ.p := by
  funext x
  unfold law
  simp

/-- Two random variables with the same law have the same entropy. -/
theorem H_congr {Ω' : Type*} [Fintype Ω'] (ν : FinProb Ω') (X : Ω → α) (Y : Ω' → α)
    (h : μ.law X = ν.law Y) : μ.H X = ν.H Y := by
  unfold H
  rw [h]

theorem H_nonneg (X : Ω → α) : 0 ≤ μ.H X := by
  have h := μ.H_le_of_fiber_imp (X := X) (Y := fun _ : Ω => ()) fun _ _ _ => rfl
  rwa [μ.H_const] at h

/-- Entropy is at most the log of the alphabet size. -/
theorem H_le_log_card [Nonempty α] (X : Ω → α) : μ.H X ≤ log2 (Fintype.card α) := by
  have hn0 : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  set n : ℝ := (Fintype.card α : ℝ) with hn
  have hsum : ∑ ω, μ.p ω * (n * μ.law X (X ω))⁻¹ ≤ 1 := by
    calc ∑ ω, μ.p ω * (n * μ.law X (X ω))⁻¹ = ∑ x, μ.law X x * (n * μ.law X x)⁻¹ :=
          (μ.sum_law_mul X (fun x => (n * μ.law X x)⁻¹)).symm
      _ ≤ ∑ _x : α, n⁻¹ := Finset.sum_le_sum fun x _ => by
          rcases (μ.law_nonneg X x).eq_or_lt with h | h
          · rw [← h]; simp only [zero_mul]; positivity
          · rw [mul_inv, ← mul_assoc, mul_comm (μ.law X x), mul_assoc, mul_inv_cancel₀ h.ne',
              mul_one]
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]
          exact mul_inv_cancel₀ hn0.ne'
  have hg := μ.gibbs_expect (fun ω => (n * μ.law X (X ω))⁻¹)
    (fun ω h => inv_pos.mpr (mul_pos hn0 (μ.law_apply_pos_of_pos X h))) hsum
  have e : ∀ ω, μ.p ω * log2 ((n * μ.law X (X ω))⁻¹) =
      -(μ.p ω * log2 n) - μ.p ω * log2 (μ.law X (X ω)) := by
    intro ω
    rcases (μ.nonneg ω).eq_or_lt with h | h
    · rw [← h]; simp
    · have hp := μ.law_apply_pos_of_pos X h
      simp only [log2]
      rw [Real.logb_inv, Real.logb_mul hn0.ne' hp.ne']
      ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, μ.sum_one,
    one_mul] at hg
  rw [μ.H_eq_neg_expect_log]
  linarith

/-- A function of a random variable has no more entropy. -/
theorem H_comp_le (X : Ω → α) (f : α → β) : μ.H (f ∘ X) ≤ μ.H X :=
  μ.H_le_of_fiber_imp fun ω ω' h => by simp only [Function.comp_apply, h]

/-- Relabelling by an injective map preserves entropy. -/
theorem H_comp_of_injective (X : Ω → α) (f : α → β) (hf : Function.Injective f) :
    μ.H (f ∘ X) = μ.H X :=
  μ.H_eq_of_fiber_iff fun ω ω' => by simp only [Function.comp_apply]; exact hf.eq_iff

theorem H_pair_comm (X : Ω → α) (Y : Ω → β) : μ.H (pair X Y) = μ.H (pair Y X) :=
  μ.H_eq_of_fiber_iff fun ω ω' => by simp only [pair, Prod.mk.injEq]; exact and_comm

/-- Adjoining a function of `X` to `X` does not change the entropy. -/
theorem H_pair_comp (X : Ω → α) (f : α → β) : μ.H (pair X (f ∘ X)) = μ.H X :=
  μ.H_eq_of_fiber_iff fun ω ω' => by
    simp only [pair, Function.comp_apply, Prod.mk.injEq]
    exact ⟨And.left, fun h => ⟨h, by rw [h]⟩⟩

theorem condH_nonneg (X : Ω → α) (Y : Ω → β) : 0 ≤ μ.condH X Y := by
  have h := μ.H_le_of_fiber_imp (X := pair X Y) (Y := Y) fun ω ω' h => by
    simp only [pair, Prod.mk.injEq] at h
    exact h.2
  unfold condH
  linarith

/-- Conditional mutual information is nonnegative (strong subadditivity). -/
theorem condMI_nonneg (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : 0 ≤ μ.condMI X Y Z := by
  rw [condMI_eq_expect_log]
  have e : ∀ ω, μ.p ω * log2 (μ.law (pair X (pair Y Z)) (X ω, (Y ω, Z ω)) * μ.law Z (Z ω) /
      (μ.law (pair X Z) (X ω, Z ω) * μ.law (pair Y Z) (Y ω, Z ω))) =
      -(μ.p ω * log2 (μ.law (pair X Z) (X ω, Z ω) * μ.law (pair Y Z) (Y ω, Z ω) /
      (μ.law (pair X (pair Y Z)) (X ω, (Y ω, Z ω)) * μ.law Z (Z ω)))) := by
    intro ω
    rw [← inv_div]
    simp only [log2]
    rw [Real.logb_inv]
    ring
  rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_neg_distrib, neg_nonneg]
  refine μ.gibbs_expect _ (fun ω h => ?_) (μ.condMI_ratio_sum_le_one X Y Z)
  have ha := μ.law_apply_pos_of_pos (pair X (pair Y Z)) h
  have hb := μ.law_apply_pos_of_pos Z h
  have hc := μ.law_apply_pos_of_pos (pair X Z) h
  have hd := μ.law_apply_pos_of_pos (pair Y Z) h
  simp only [pair_apply'] at ha hc hd
  exact div_pos (mul_pos hc hd) (mul_pos ha hb)

theorem MI_nonneg (X : Ω → α) (Y : Ω → β) : 0 ≤ μ.MI X Y := by
  have h := μ.condMI_nonneg X Y (fun _ : Ω => ())
  have e1 : μ.H (pair X (fun _ : Ω => ())) = μ.H X :=
    μ.H_eq_of_fiber_iff fun ω ω' => by simp [pair]
  have e2 : μ.H (pair Y (fun _ : Ω => ())) = μ.H Y :=
    μ.H_eq_of_fiber_iff fun ω ω' => by simp [pair]
  have e3 : μ.H (pair X (pair Y (fun _ : Ω => ()))) = μ.H (pair X Y) :=
    μ.H_eq_of_fiber_iff fun ω ω' => by simp [pair]
  have e4 : μ.H (fun _ : Ω => ()) = 0 := μ.H_const ()
  unfold condMI at h
  unfold MI
  linarith

theorem MI_comm (X : Ω → α) (Y : Ω → β) : μ.MI X Y = μ.MI Y X := by
  unfold MI
  rw [μ.H_pair_comm X Y]
  ring

/-- `I(X; Y) = H(X) - H(X | Y)`, the form used in Definition 2. -/
theorem MI_eq_H_sub_condH (X : Ω → α) (Y : Ω → β) : μ.MI X Y = μ.H X - μ.condH X Y := by
  unfold MI condH
  ring

/-- Conditioning reduces entropy. -/
theorem condH_le_H (X : Ω → α) (Y : Ω → β) : μ.condH X Y ≤ μ.H X := by
  have h := μ.MI_nonneg X Y
  rw [MI_eq_H_sub_condH] at h
  linarith

/-- Data processing on the conditioning side: knowing `Y` leaves no more uncertainty about
`X` than knowing a function of `Y`. -/
theorem condH_le_condH_comp (X : Ω → α) (Y : Ω → β) (f : β → γ) :
    μ.condH X Y ≤ μ.condH X (f ∘ Y) := by
  have h := μ.condMI_nonneg X Y (f ∘ Y)
  have e1 : μ.H (pair Y (f ∘ Y)) = μ.H Y := μ.H_pair_comp Y f
  have e2 : μ.H (pair X (pair Y (f ∘ Y))) = μ.H (pair X Y) :=
    μ.H_eq_of_fiber_iff fun ω ω' => by
      simp only [pair, Function.comp_apply, Prod.mk.injEq]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, by rw [h.2]⟩⟩
  unfold condMI at h
  unfold condH
  linarith

/-- A function of `Y` has zero entropy given `Y`. -/
theorem condH_comp_self (Y : Ω → β) (f : β → α) : μ.condH (f ∘ Y) Y = 0 := by
  have e : μ.H (pair (f ∘ Y) Y) = μ.H Y :=
    μ.H_eq_of_fiber_iff fun ω ω' => by
      simp only [pair, Function.comp_apply, Prod.mk.injEq]
      exact ⟨And.right, fun h => ⟨by rw [h], h⟩⟩
  unfold condH
  rw [e, sub_self]

/-- If `X` is a function of the conditioning variable then `I(X; Y | Z) = 0`. -/
theorem condMI_eq_zero_of_fn_left (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (f : γ → α)
    (h : X = f ∘ Z) : μ.condMI X Y Z = 0 := by
  subst h
  have e1 : μ.H (pair (f ∘ Z) Z) = μ.H Z :=
    μ.H_eq_of_fiber_iff fun ω ω' => by
      simp only [pair, Function.comp_apply, Prod.mk.injEq]
      exact ⟨And.right, fun h => ⟨by rw [h], h⟩⟩
  have e2 : μ.H (pair (f ∘ Z) (pair Y Z)) = μ.H (pair Y Z) :=
    μ.H_eq_of_fiber_iff fun ω ω' => by
      simp only [pair, Function.comp_apply, Prod.mk.injEq]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h.2], h⟩⟩
  unfold condMI
  linarith

/-- If `Y` is a function of the conditioning variable then `I(X; Y | Z) = 0`. -/
theorem condMI_eq_zero_of_fn_right (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (f : γ → β)
    (h : Y = f ∘ Z) : μ.condMI X Y Z = 0 := by
  subst h
  have e1 : μ.H (pair (f ∘ Z) Z) = μ.H Z :=
    μ.H_eq_of_fiber_iff fun ω ω' => by
      simp only [pair, Function.comp_apply, Prod.mk.injEq]
      exact ⟨And.right, fun h => ⟨by rw [h], h⟩⟩
  have e2 : μ.H (pair X (pair (f ∘ Z) Z)) = μ.H (pair X Z) :=
    μ.H_eq_of_fiber_iff fun ω ω' => by
      simp only [pair, Function.comp_apply, Prod.mk.injEq]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by rw [h.2], h.2⟩⟩
  unfold condMI
  linarith

/-- Conditional independence from a factorisation: if `p(x, y, z) = F(x, z) K(y, z)` then
`I(X; Y | Z) = 0`. -/
theorem condMI_eq_zero_of_factor (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (F : α → γ → ℝ)
    (K : β → γ → ℝ)
    (h : ∀ x y z, μ.law (pair X (pair Y Z)) (x, (y, z)) = F x z * K y z) :
    μ.condMI X Y Z = 0 := by
  have hxz : ∀ x z, μ.law (pair X Z) (x, z) = F x z * ∑ y, K y z := by
    intro x z
    rw [← μ.law_triple_sum_mid X Y Z x z, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => h x y z
  have hyz : ∀ y z, μ.law (pair Y Z) (y, z) = (∑ x, F x z) * K y z := by
    intro y z
    rw [← μ.law_pair_sum_fst X (pair Y Z) (y, z), Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => h x y z
  have hz : ∀ z, μ.law Z z = (∑ x, F x z) * ∑ y, K y z := by
    intro z
    rw [← μ.law_pair_sum_fst Y Z z, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => hyz y z
  have hfac : ∀ x y z, μ.law (pair X (pair Y Z)) (x, (y, z)) * μ.law Z z =
      μ.law (pair X Z) (x, z) * μ.law (pair Y Z) (y, z) := by
    intro x y z
    rw [h, hz, hxz, hyz]
    ring
  rw [condMI_eq_expect_log]
  refine Finset.sum_eq_zero fun ω _ => ?_
  rw [hfac]
  by_cases ht : μ.law (pair X Z) (X ω, Z ω) * μ.law (pair Y Z) (Y ω, Z ω) = 0
  · rw [ht]; simp
  · rw [div_self ht]; simp

/-- Chain rule: `I(X, W; Y | Z) = I(X; Y | Z) + I(W; Y | X, Z)`. -/
theorem condMI_chain (X : Ω → α) (W : Ω → δ) (Y : Ω → β) (Z : Ω → γ) :
    μ.condMI (pair X W) Y Z = μ.condMI X Y Z + μ.condMI W Y (pair X Z) := by
  have e1 : μ.H (pair (pair X W) Z) = μ.H (pair W (pair X Z)) :=
    μ.H_eq_of_fiber_iff fun ω ω' => by simp only [pair, Prod.mk.injEq]; tauto
  have e2 : μ.H (pair (pair X W) (pair Y Z)) = μ.H (pair W (pair Y (pair X Z))) :=
    μ.H_eq_of_fiber_iff fun ω ω' => by simp only [pair, Prod.mk.injEq]; tauto
  have e3 : μ.H (pair X (pair Y Z)) = μ.H (pair Y (pair X Z)) :=
    μ.H_eq_of_fiber_iff fun ω ω' => by simp only [pair, Prod.mk.injEq]; tauto
  unfold condMI
  linarith

/-- Sum form of conditional entropy: `H(X | Y) = ∑_y p(y) H(X | Y = y)`. -/
theorem condH_eq_sum (X : Ω → α) (Y : Ω → β) :
    μ.condH X Y = ∑ y, μ.law Y y * entropy (fun x => μ.law (pair X Y) (x, y) / μ.law Y y) := by
  have hY : ∀ y, ∑ x, μ.law (pair X Y) (x, y) * log2 (μ.law Y y) =
      μ.law Y y * log2 (μ.law Y y) := by
    intro y
    rw [← Finset.sum_mul, μ.law_pair_sum_fst]
  have hterm : ∀ x y, μ.law Y y * -((μ.law (pair X Y) (x, y) / μ.law Y y) *
      log2 (μ.law (pair X Y) (x, y) / μ.law Y y)) =
      -(μ.law (pair X Y) (x, y) * log2 (μ.law (pair X Y) (x, y))) +
        μ.law (pair X Y) (x, y) * log2 (μ.law Y y) := by
    intro x y
    exact cond_term_aux fun h0 =>
      le_antisymm ((μ.law_pair_le_snd X Y x y).trans h0.le) (μ.law_nonneg _ _)
  unfold condH H entropy
  rw [Fintype.sum_prod_type_right]
  simp only [Finset.mul_sum]
  simp only [hterm, Finset.sum_add_distrib, hY, Finset.sum_neg_distrib]
  ring

/-- Sum form of conditional mutual information. -/
theorem condMI_eq_sum (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    μ.condMI X Y Z = ∑ x, ∑ y, ∑ z, μ.law (pair X (pair Y Z)) (x, (y, z)) *
      log2 (μ.law (pair X (pair Y Z)) (x, (y, z)) * μ.law Z z /
        (μ.law (pair X Z) (x, z) * μ.law (pair Y Z) (y, z))) := by
  rw [condMI_eq_expect_log]
  have h := μ.sum_law_mul (pair X (pair Y Z)) (fun t => log2 (μ.law (pair X (pair Y Z)) t *
    μ.law Z t.2.2 / (μ.law (pair X Z) (t.1, t.2.2) * μ.law (pair Y Z) t.2)))
  simp only [Fintype.sum_prod_type] at h
  exact h.symm

end FinProb

/-- The entropy of the uniform distribution. -/
theorem entropy_uniform (α : Type*) [Fintype α] [Nonempty α] :
    entropy (uniform α).p = log2 (Fintype.card α) := by
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  unfold entropy uniform
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div, log2, Real.logb_inv]
  field_simp

section Joint

variable {𝒢 Ξ : Type*} [Fintype 𝒢] [Fintype Ξ] (prior : FinProb 𝒢) (P : 𝒢 → FinProb Ξ)

theorem joint_law_fst : (joint prior P).law Prod.fst = prior.p := by
  funext g
  unfold FinProb.law
  rw [Fintype.sum_prod_type, Finset.sum_eq_single g]
  · simp [joint, ← Finset.mul_sum, FinProb.sum_one]
  · intro b _ hb
    simp [hb]
  · simp

theorem joint_law_snd (ξ : Ξ) : (joint prior P).law Prod.snd ξ = ∑ g, prior.p g * (P g).p ξ := by
  unfold FinProb.law
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [joint]

theorem joint_law_pair (g : 𝒢) (ξ : Ξ) :
    (joint prior P).law (pair Prod.fst Prod.snd) (g, ξ) = prior.p g * (P g).p ξ := by
  have h : (pair Prod.fst Prod.snd : 𝒢 × Ξ → 𝒢 × Ξ) = id := rfl
  rw [h, FinProb.law_id]
  rfl

/-- Revelation is the prior entropy minus the equivocation (Equation revelation). -/
theorem Rev_eq_H_sub_equivocation :
    Rev prior P = entropy prior.p - equivocation prior P := by
  unfold Rev equivocation
  rw [FinProb.MI_eq_H_sub_condH]
  unfold FinProb.H
  rw [joint_law_fst]

/-- Revelation is nonnegative and capped by the prior entropy. -/
theorem Rev_nonneg : 0 ≤ Rev prior P :=
  FinProb.MI_nonneg _ _ _

theorem Rev_le_entropy_prior : Rev prior P ≤ entropy prior.p := by
  rw [Rev_eq_H_sub_equivocation]
  have h := FinProb.condH_nonneg (joint prior P) Prod.fst Prod.snd
  unfold equivocation
  linarith

/-- The ceiling `Rev ≤ log₂ N` under the uniform prior. -/
theorem Rev_le_log_card [Nonempty 𝒢] : Rev (uniform 𝒢) P ≤ log2 (Fintype.card 𝒢) :=
  (Rev_le_entropy_prior _ P).trans (entropy_uniform 𝒢).le

end Joint

end RevealingGoals
