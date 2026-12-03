import RevealingGoals.Channel

/-!
# Relative entropy and Fano's inequality on finite sets

Gibbs' inequality, data processing for relative entropy under a deterministic map,
mutual information as a relative entropy, and Fano's inequality.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RevealingGoals

variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]

/-! ### Pointwise and finite-sum Gibbs inequalities

Helper lemmas live in the namespace `RevealingGoals.InfoKL` so that their names cannot clash
with helpers of other files (`InfoBasic.lean` has its own `FinProb.condH_eq_sum`, etc.). -/

namespace InfoKL

/-- `a log₂ (a / b) = a (log₂ a - log₂ b)` whenever `b = 0` forces `a = 0`. -/
theorem mul_log2_div (a b : ℝ) (hab : b = 0 → a = 0) :
    a * log2 (a / b) = a * (log2 a - log2 b) := by
  by_cases ha : a = 0
  · simp [ha]
  · have hb : b ≠ 0 := fun h => ha (hab h)
    simp only [log2]
    rw [Real.logb_div ha hb]

/-- The pointwise Gibbs bound, from `ln t ≤ t - 1`:
`a log₂ c - a (log₂ a - log₂ b) ≤ (b c - a) / ln 2` for `a, b, c ≥ 0`,
whenever `b = 0` or `c = 0` forces `a = 0`. -/
theorem gibbs_pt (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : b = 0 → a = 0) (hac : c = 0 → a = 0) :
    a * log2 c - a * (log2 a - log2 b) ≤ (b * c - a) / Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases ha.eq_or_lt with rfl | ha'
  · simp only [zero_mul, sub_zero]
    exact div_nonneg (mul_nonneg hb hc) h2.le
  · have hb' : 0 < b := hb.lt_of_ne (fun h => ha'.ne' (hab h.symm))
    have hc' : 0 < c := hc.lt_of_ne (fun h => ha'.ne' (hac h.symm))
    have hl := Real.log_le_sub_one_of_pos (div_pos (mul_pos hb' hc') ha')
    rw [Real.log_div (mul_pos hb' hc').ne' ha'.ne', Real.log_mul hb'.ne' hc'.ne'] at hl
    have hm : a * (Real.log b + Real.log c - Real.log a) ≤ a * (b * c / a - 1) :=
      mul_le_mul_of_nonneg_left hl ha
    have e : a * (b * c / a - 1) = b * c - a := by field_simp
    simp only [log2, Real.logb]
    rw [le_div_iff₀ h2]
    have e2 : (a * (Real.log c / Real.log 2) -
        a * (Real.log a / Real.log 2 - Real.log b / Real.log 2)) * Real.log 2 =
        a * (Real.log b + Real.log c - Real.log a) := by
      field_simp
      ring
    rw [e2]
    linarith

/-- The log-sum inequality on a finite set:
`(∑ p) log₂ (∑ p / ∑ q) ≤ ∑ p log₂ (p / q)` for nonnegative `p, q` with `p ≪ q`. -/
theorem log_sum_le (s : Finset α) (p q : α → ℝ) (hp : ∀ x ∈ s, 0 ≤ p x)
    (hq : ∀ x ∈ s, 0 ≤ q x) (hac : ∀ x ∈ s, q x = 0 → p x = 0) :
    (∑ x ∈ s, p x) * log2 ((∑ x ∈ s, p x) / ∑ x ∈ s, q x) ≤
      ∑ x ∈ s, p x * log2 (p x / q x) := by
  by_cases hB0 : ∑ x ∈ s, q x = 0
  · have hq0 : ∀ x ∈ s, q x = 0 := (Finset.sum_eq_zero_iff_of_nonneg hq).mp hB0
    have hp0 : ∀ x ∈ s, p x = 0 := fun x hx => hac x hx (hq0 x hx)
    rw [Finset.sum_eq_zero hp0, zero_mul]
    exact le_of_eq (Finset.sum_eq_zero fun x hx => by rw [hp0 x hx, zero_mul]).symm
  · have hBpos : 0 < ∑ x ∈ s, q x := lt_of_le_of_ne (Finset.sum_nonneg hq) (Ne.symm hB0)
    have hA0 : 0 ≤ ∑ x ∈ s, p x := Finset.sum_nonneg hp
    have hc0 : 0 ≤ (∑ x ∈ s, p x) / ∑ x ∈ s, q x := div_nonneg hA0 hBpos.le
    have hcp : (∑ x ∈ s, p x) / ∑ x ∈ s, q x = 0 → ∀ x ∈ s, p x = 0 := by
      intro h
      have hA : ∑ x ∈ s, p x = 0 := by
        rcases div_eq_zero_iff.mp h with h | h
        · exact h
        · exact absurd h hB0
      exact (Finset.sum_eq_zero_iff_of_nonneg hp).mp hA
    have key := Finset.sum_le_sum fun x hx =>
      gibbs_pt (p x) (q x) ((∑ x ∈ s, p x) / ∑ x ∈ s, q x) (hp x hx) (hq x hx) hc0
        (hac x hx) (fun h => hcp h x hx)
    have e1 : ∑ x ∈ s, (p x * log2 ((∑ x ∈ s, p x) / ∑ x ∈ s, q x) -
        p x * (log2 (p x) - log2 (q x))) =
        (∑ x ∈ s, p x) * log2 ((∑ x ∈ s, p x) / ∑ x ∈ s, q x) -
          ∑ x ∈ s, p x * log2 (p x / q x) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun x hx => (mul_log2_div _ _ (hac x hx)).symm
    have e2 : ∑ x ∈ s, (q x * ((∑ x ∈ s, p x) / ∑ x ∈ s, q x) - p x) / Real.log 2 = 0 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul,
        mul_div_cancel₀ _ hB0, sub_self, zero_div]
    rw [e1, e2] at key
    linarith

end InfoKL

open InfoKL

/-- Gibbs' inequality: relative entropy is nonnegative, for `p` absolutely continuous
with respect to `q`. -/
theorem klDiv_nonneg (p q : FinProb α) (hac : ∀ x, q.p x = 0 → p.p x = 0) :
    0 ≤ klDiv p.p q.p := by
  have h := log_sum_le Finset.univ p.p q.p (fun x _ => p.nonneg x) (fun x _ => q.nonneg x)
    (fun x _ => hac x)
  rw [p.sum_one, q.sum_one, div_one, one_mul] at h
  unfold klDiv
  simpa [log2] using h

/-- Data processing: relative entropy cannot increase when the same map is applied to
both arguments. -/
theorem klDiv_map_le (p q : FinProb α) (f : α → β) (hac : ∀ x, q.p x = 0 → p.p x = 0) :
    klDiv (p.law f) (q.law f) ≤ klDiv p.p q.p := by
  have hlaw : ∀ (r : FinProb α) (y : β),
      r.law f y = ∑ x ∈ Finset.univ.filter (fun x => f x = y), r.p x := by
    intro r y
    unfold FinProb.law
    rw [Finset.sum_filter]
  unfold klDiv
  rw [← Finset.sum_fiberwise Finset.univ f (fun x => p.p x * log2 (p.p x / q.p x))]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [hlaw p y, hlaw q y]
  exact log_sum_le _ _ _ (fun x _ => p.nonneg x) (fun x _ => q.nonneg x) (fun x _ => hac x)

/-! ### Entropies of marginals as sums over the joint law -/

namespace InfoKL

/-- `H(X) = -∑_{x,y} p(x,y) log₂ p(x)`. -/
theorem H_eq_sum_pair_fst (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) :
    μ.H X = ∑ xy : α × β, -(μ.law (pair X Y) xy * log2 (μ.law X xy.1)) := by
  unfold FinProb.H entropy
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul, μ.law_pair_sum_snd]

/-- `H(Y) = -∑_{x,y} p(x,y) log₂ p(y)`. -/
theorem H_eq_sum_pair_snd (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) :
    μ.H Y = ∑ xy : α × β, -(μ.law (pair X Y) xy * log2 (μ.law Y xy.2)) := by
  unfold FinProb.H entropy
  simp only [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul, μ.law_pair_sum_fst]

/-- A joint mass is at most the first marginal mass. -/
theorem law_pair_le_fst (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (x : α) (y : β) :
    μ.law (pair X Y) (x, y) ≤ μ.law X x := by
  rw [← μ.law_pair_sum_snd X Y x]
  exact Finset.single_le_sum (f := fun y => μ.law (pair X Y) (x, y))
    (fun y _ => μ.law_nonneg _ _) (Finset.mem_univ y)

/-- A joint mass is at most the second marginal mass. -/
theorem law_pair_le_snd (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (x : α) (y : β) :
    μ.law (pair X Y) (x, y) ≤ μ.law Y y := by
  rw [← μ.law_pair_sum_fst X Y y]
  exact Finset.single_le_sum (f := fun x => μ.law (pair X Y) (x, y))
    (fun x _ => μ.law_nonneg _ _) (Finset.mem_univ x)

/-- Sum form of conditional entropy:
`H(X | Y) = ∑_{x,y} p(x,y) (log₂ p(y) - log₂ p(x,y))`. -/
theorem condH_eq_sum_log (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) :
    μ.condH X Y = ∑ xy : α × β,
      μ.law (pair X Y) xy * (log2 (μ.law Y xy.2) - log2 (μ.law (pair X Y) xy)) := by
  unfold FinProb.condH
  rw [H_eq_sum_pair_snd μ X Y]
  unfold FinProb.H entropy
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun xy _ => ?_
  ring

/-- Expectation under the joint law of `(X, Y)` of a function that only sees whether the
two coordinates agree: `E[c₁ 1(X = Y) + c₂ 1(X ≠ Y)] = c₁ (1 - P(X ≠ Y)) + c₂ P(X ≠ Y)`. -/
theorem sum_law_pair_ite (μ : FinProb Ω) (X Y : Ω → α) (c₁ c₂ : ℝ) :
    ∑ xy, μ.law (pair X Y) xy * (if xy.1 = xy.2 then c₁ else c₂) =
      c₁ * (1 - μ.prob (fun ω => X ω ≠ Y ω)) + c₂ * μ.prob (fun ω => X ω ≠ Y ω) := by
  rw [μ.sum_law_mul (pair X Y) (fun xy => if xy.1 = xy.2 then c₁ else c₂)]
  unfold FinProb.prob
  calc ∑ ω, μ.p ω * (if X ω = Y ω then c₁ else c₂)
      = ∑ ω, (c₁ * μ.p ω + (c₂ - c₁) * (if X ω ≠ Y ω then μ.p ω else 0)) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : X ω = Y ω
        · simp [h, mul_comm]
        · simp [h]; ring
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, μ.sum_one]
        ring_nf

end InfoKL

/-! ### Mutual information and Bernoulli laws -/

/-- Mutual information is the relative entropy between the joint law and the product of
its marginals. -/
theorem MI_eq_klDiv (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) :
    μ.MI X Y =
      klDiv (μ.law (pair X Y)) (fun xy => μ.law X xy.1 * μ.law Y xy.2) := by
  unfold FinProb.MI klDiv
  rw [H_eq_sum_pair_fst μ X Y, H_eq_sum_pair_snd μ X Y]
  unfold FinProb.H entropy
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun xy _ => ?_
  obtain ⟨x, y⟩ := xy
  have hP : 0 ≤ μ.law (pair X Y) (x, y) := μ.law_nonneg _ _
  rcases hP.eq_or_lt with h | h
  · rw [← h]; simp
  · have ha : 0 < μ.law X x := h.trans_le (InfoKL.law_pair_le_fst μ X Y x y)
    have hb : 0 < μ.law Y y := h.trans_le (InfoKL.law_pair_le_snd μ X Y x y)
    simp only [log2]
    rw [Real.logb_div h.ne' (mul_pos ha hb).ne', Real.logb_mul ha.ne' hb.ne']
    ring

/-- The Bernoulli mass function on `Bool` with success probability `p`. -/
def bernoulli (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : FinProb Bool where
  p := fun b => if b then p else 1 - p
  nonneg := fun b => by split_ifs <;> linarith
  sum_one := by simp

/-- The relative entropy between two Bernoulli laws is the binary relative entropy `d`. -/
theorem klDiv_bernoulli (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    klDiv (bernoulli p hp0 hp1).p (bernoulli q hq0 hq1).p = dbin p q := by
  unfold klDiv dbin bernoulli
  simp

/-! ### Fano's inequality -/

namespace InfoKL

/-- The analytic core of Fano's inequality. `P` is a joint mass function on `α × α`
(true value, estimate), `Q` its second marginal, and `Pe` its off-diagonal mass. Then
`∑ P (log₂ Q - log₂ P) ≤ h₂(Pe) + Pe log₂(|α| - 1)`. The proof compares `P` with the
reference law `Q(x̂) r(x | x̂)`, `r = 1 - Pe` on the diagonal and `Pe / (|α| - 1)` off it,
by the pointwise Gibbs bound. -/
theorem fano_core [Nonempty α] (P : α × α → ℝ) (Q : α → ℝ) (Pe : ℝ)
    (hP0 : ∀ xy, 0 ≤ P xy) (hPsum : ∑ xy, P xy = 1) (hQ : ∀ y, ∑ x, P (x, y) = Q y)
    (hite : ∀ c₁ c₂ : ℝ,
      ∑ xy, P xy * (if xy.1 = xy.2 then c₁ else c₂) = c₁ * (1 - Pe) + c₂ * Pe) :
    ∑ xy, P xy * (log2 (Q xy.2) - log2 (P xy)) ≤
      h2 Pe + Pe * log2 ((Fintype.card α : ℝ) - 1) := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card α := ⟨_, rfl⟩
  rw [← hN]
  have h2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hQ0 : ∀ y, 0 ≤ Q y := fun y => hQ y ▸ Finset.sum_nonneg fun x _ => hP0 _
  have hQsum : ∑ y, Q y = 1 := by
    rw [← hPsum, Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun y _ => (hQ y).symm
  have hPQ : ∀ x y, P (x, y) ≤ Q y := fun x y => hQ y ▸
    Finset.single_le_sum (f := fun x => P (x, y)) (fun x _ => hP0 _) (Finset.mem_univ x)
  have hd : ∑ xy, P xy * (if xy.1 = xy.2 then (1 : ℝ) else 0) = 1 - Pe := by
    have := hite 1 0; linarith
  have ho : ∑ xy, P xy * (if xy.1 = xy.2 then (0 : ℝ) else 1) = Pe := by
    have := hite 0 1; linarith
  have hd0 : ∀ xy, 0 ≤ P xy * (if xy.1 = xy.2 then (1 : ℝ) else 0) := fun xy =>
    mul_nonneg (hP0 xy) (by split_ifs <;> norm_num)
  have ho0 : ∀ xy, 0 ≤ P xy * (if xy.1 = xy.2 then (0 : ℝ) else 1) := fun xy =>
    mul_nonneg (hP0 xy) (by split_ifs <;> norm_num)
  have hPe0 : 0 ≤ Pe := ho ▸ Finset.sum_nonneg fun xy _ => ho0 xy
  have hPe1 : Pe ≤ 1 := by
    have := Finset.sum_nonneg fun xy (_ : xy ∈ Finset.univ) => hd0 xy
    linarith
  have hdiag : ∀ x, P (x, x) ≤ 1 - Pe := by
    intro x
    have := Finset.single_le_sum (fun xy _ => hd0 xy) (Finset.mem_univ (x, x))
    rw [hd] at this
    simpa using this
  have hoff : ∀ x y, x ≠ y → P (x, y) ≤ Pe := by
    intro x y hxy
    have := Finset.single_le_sum (fun xy _ => ho0 xy) (Finset.mem_univ (x, y))
    rw [ho] at this
    simpa [hxy] using this
  -- the reference conditional law
  obtain ⟨w, hw⟩ : ∃ w : α × α → ℝ,
      ∀ xy, w xy = if xy.1 = xy.2 then 1 - Pe else Pe / (N - 1) := ⟨_, fun _ => rfl⟩
  have hw0 : ∀ xy, 0 ≤ w xy := by
    intro xy
    rw [hw]
    split_ifs
    · linarith
    · exact div_nonneg hPe0 (by linarith)
  have hwP : ∀ xy, w xy = 0 → P xy = 0 := by
    rintro ⟨x, y⟩ h
    rw [hw] at h
    by_cases hxy : x = y
    · subst hxy
      have h' : 1 - Pe = 0 := by simpa using h
      exact le_antisymm (by linarith [hdiag x]) (hP0 _)
    · have h' : Pe / (N - 1) = 0 := by simpa [hxy] using h
      rcases div_eq_zero_iff.mp h' with h'' | h''
      · exact le_antisymm (by linarith [hoff x y hxy]) (hP0 _)
      · exfalso
        have hc : Fintype.card α = 1 := by
          exact_mod_cast (show (Fintype.card α : ℝ) = 1 by linarith)
        exact hxy (Fintype.card_le_one_iff.mp hc.le x y)
  have hcol : ∀ y, ∑ x, w (x, y) ≤ 1 := by
    intro y
    have e : ∀ x, w (x, y) = Pe / (N - 1) + (if x = y then 1 - Pe - Pe / (N - 1) else 0) := by
      intro x
      rw [hw]
      dsimp only
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Finset.sum_ite_eq' Finset.univ y, ite_eq_left (Finset.mem_univ y),
      nsmul_eq_mul, ← hN]
    have : (N - 1) * (Pe / (N - 1)) ≤ Pe := by
      rcases (sub_nonneg.mpr hN1).eq_or_lt with h | h
      · rw [← h]; simp [hPe0]
      · rw [mul_div_cancel₀ _ h.ne']
    linarith
  have hwsum : ∑ xy, Q xy.2 * w xy ≤ 1 := by
    rw [Fintype.sum_prod_type_right]
    calc ∑ y, ∑ x, Q (x, y).2 * w (x, y) = ∑ y, Q y * ∑ x, w (x, y) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
      _ ≤ ∑ y, Q y * 1 :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hcol y) (hQ0 y)
      _ = 1 := by simp [hQsum]
  -- Gibbs, summed
  have key := Finset.sum_le_sum fun (xy : α × α) (_ : xy ∈ Finset.univ) =>
    gibbs_pt (P xy) (Q xy.2) (w xy) (hP0 xy) (hQ0 _) (hw0 xy)
      (fun h => le_antisymm (by simpa [h] using hPQ xy.1 xy.2) (hP0 xy)) (hwP xy)
  have e1 : ∑ xy, (P xy * log2 (w xy) - P xy * (log2 (P xy) - log2 (Q xy.2))) =
      ∑ xy, P xy * log2 (w xy) + ∑ xy, P xy * (log2 (Q xy.2) - log2 (P xy)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun xy _ => ?_
    ring
  have e2 : ∑ xy, (Q xy.2 * w xy - P xy) / Real.log 2 =
      (∑ xy, Q xy.2 * w xy - 1) / Real.log 2 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hPsum]
  have e3 : (∑ xy, Q xy.2 * w xy - 1) / Real.log 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) h2pos.le
  -- the cross term against the reference law
  have hcross : ∑ xy, P xy * log2 (w xy) =
      (1 - Pe) * log2 (1 - Pe) + Pe * log2 (Pe / (N - 1)) := by
    have : ∀ xy, P xy * log2 (w xy) =
        P xy * (if xy.1 = xy.2 then log2 (1 - Pe) else log2 (Pe / (N - 1))) := by
      intro xy
      rw [hw]
      split_ifs <;> rfl
    rw [Finset.sum_congr rfl fun xy _ => this xy, hite]
    ring
  have hfin : -(Pe * log2 (Pe / (N - 1))) ≤ -(Pe * log2 Pe) + Pe * log2 (N - 1) := by
    rcases hPe0.eq_or_lt with h | hPe
    · rw [← h]; simp
    rcases (sub_nonneg.mpr hN1).eq_or_lt with h | h
    · rw [← h, div_zero]
      have : log2 Pe ≤ 0 := Real.logb_nonpos one_lt_two hPe0 hPe1
      simp only [log2, Real.logb_zero, mul_zero, neg_zero, add_zero] at this ⊢
      nlinarith
    · simp only [log2]
      rw [Real.logb_div hPe.ne' h.ne']
      ring_nf
      exact le_refl _
  unfold h2
  linarith [key, e1, e2, e3, hcross, hfin]

end InfoKL

/-- Fano's inequality: for an estimate `Xhat` of `X` with error probability
`Pe = P(X ≠ Xhat)`, `H(X | Xhat) ≤ h₂(Pe) + Pe log₂(|α| - 1)`. -/
theorem fano [Nonempty α] (μ : FinProb Ω) (X Xhat : Ω → α) :
    μ.condH X Xhat ≤ h2 (μ.prob (fun ω => X ω ≠ Xhat ω)) +
      μ.prob (fun ω => X ω ≠ Xhat ω) * log2 ((Fintype.card α : ℝ) - 1) := by
  rw [InfoKL.condH_eq_sum_log μ X Xhat]
  exact InfoKL.fano_core _ _ _ (μ.law_nonneg _) (μ.law_sum_one _) (μ.law_pair_sum_fst X Xhat)
    (InfoKL.sum_law_pair_ite μ X Xhat)

end RevealingGoals
