import RevealingGoals.InfoBasic
import RevealingGoals.InfoKL
import RevealingGoals.Analytic

/-!
# Theorem 1, lower inequality: the Fano floor `B(s) ≤ Rev(s)`

Stated at the level of the goal channel. The satisfaction decoder guesses the goal whose
satisfaction set contains the trajectory; disjointness makes it single-valued.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RevealingGoals

variable {𝒢 Ξ : Type*} [Fintype 𝒢] [Fintype Ξ]

/-- Satisfaction probabilities are at most one. -/
theorem satProb_le_one (P : 𝒢 → FinProb Ξ) (sat : 𝒢 → Finset Ξ) (g g' : 𝒢) :
    satProb P sat g g' ≤ 1 := by
  simp only [satProb, FinProb.prob]
  calc _ ≤ ∑ ξ, (P g).p ξ :=
        Finset.sum_le_sum fun ξ _ => by split_ifs <;> simp [(P g).nonneg ξ]
    _ = 1 := (P g).sum_one

/-- A capability whose per-trajectory weight lies between `0` and the satisfaction
indicator is between `0` and the satisfaction probability. In the paper the weight is
`γ^{τ_g} 1(ξ ∈ Ξ_g)` with `γ ≤ 1`. -/
theorem capW_bounds (P : 𝒢 → FinProb Ξ) (sat : 𝒢 → Finset Ξ) (w : 𝒢 → Ξ → ℝ)
    (hw0 : ∀ g ξ, 0 ≤ w g ξ) (hw1 : ∀ g ξ, w g ξ ≤ if ξ ∈ sat g then 1 else 0) (g : 𝒢) :
    0 ≤ capW P w g ∧ capW P w g ≤ satProb P sat g g ∧ satProb P sat g g ≤ 1 := by
  refine ⟨?_, ?_, satProb_le_one P sat g g⟩
  · simp only [capW, FinProb.expect]
    exact Finset.sum_nonneg fun ξ _ => mul_nonneg ((P g).nonneg ξ) (hw0 g ξ)
  · simp only [capW, FinProb.expect, satProb, FinProb.prob]
    refine Finset.sum_le_sum fun ξ _ => ?_
    have h := mul_le_mul_of_nonneg_left (hw1 g ξ) ((P g).nonneg ξ)
    split_ifs at h ⊢
    · simpa using h
    · simpa using h

/-- The paper's form of the error bound, `P_e^max = 1 - 2^(I_h - log₂ N)`, valid when some
capability is positive (so that `I_h` is finite). -/
theorem peMax_eq_of_pos [Nonempty 𝒢] (ζ : ℝ) (c : 𝒢 → ℝ) (hpos : 0 < ∑ g, c g ^ ζ) :
    peMax ζ c = 1 - (2 : ℝ) ^ (indPower ζ c - log2 (Fintype.card 𝒢)) := by
  have hN : (0 : ℝ) < Fintype.card 𝒢 := by exact_mod_cast Fintype.card_pos
  simp only [peMax, indPower, log2]
  rw [Real.rpow_sub two_pos, Real.rpow_logb two_pos (by norm_num) hpos,
    Real.rpow_logb two_pos (by norm_num) hN]

/-- The floor of Theorem 1 is the function of individual power studied in Lemma 1. -/
theorem floorB_eq_floorOfPower [Nonempty 𝒢] (ζ : ℝ) (c : 𝒢 → ℝ) (hpos : 0 < ∑ g, c g ^ ζ) :
    floorB ζ c = floorOfPower (Fintype.card 𝒢) (indPower ζ c) := by
  unfold floorB floorOfPower
  rw [peMax_eq_of_pos ζ c hpos]

/-- Individual power never exceeds `log₂ N` (capabilities are in `[0,1]`), so the domain
of Lemma 1 is the whole range on which the clamp is inactive. -/
theorem indPower_le_log_card [Nonempty 𝒢] (ζ : ℝ) (hζ : 0 ≤ ζ) (c : 𝒢 → ℝ)
    (hc0 : ∀ g, 0 ≤ c g) (hc1 : ∀ g, c g ≤ 1) :
    indPower ζ c ≤ log2 (Fintype.card 𝒢) := by
  have hN1 : (1 : ℝ) ≤ Fintype.card 𝒢 := by exact_mod_cast Fintype.card_pos
  have hS0 : 0 ≤ ∑ g, c g ^ ζ := Finset.sum_nonneg fun g _ => Real.rpow_nonneg (hc0 g) ζ
  have hS1 : ∑ g, c g ^ ζ ≤ Fintype.card 𝒢 := by
    calc ∑ g, c g ^ ζ ≤ ∑ _g : 𝒢, (1 : ℝ) :=
          Finset.sum_le_sum fun g _ => Real.rpow_le_one (hc0 g) (hc1 g) hζ
      _ = Fintype.card 𝒢 := by simp
  unfold indPower
  rcases hS0.eq_or_lt with h | h
  · rw [← h]
    simp only [log2, Real.logb_zero]
    exact Real.logb_nonneg one_lt_two hN1
  · exact Real.logb_le_logb_of_le one_lt_two h hS1

/-- When every capability is zero the floor is zero (the clamp). -/
theorem floorB_zero [Nonempty 𝒢] (ζ : ℝ) (hζ : 1 ≤ ζ) : floorB ζ (fun _ : 𝒢 => (0 : ℝ)) = 0 := by
  have hN1 : 1 ≤ Fintype.card 𝒢 := Fintype.card_pos
  have hNpos : (0 : ℝ) < Fintype.card 𝒢 := by exact_mod_cast hN1
  have hpe : peMax ζ (fun _ : 𝒢 => (0 : ℝ)) = 1 := by
    simp [peMax, Real.zero_rpow (by linarith : ζ ≠ 0)]
  unfold floorB
  rw [hpe]
  apply floorOfErr_eq_zero hN1
  rw [div_le_one hNpos]
  linarith

/-! ### The satisfaction decoder -/

/-- The satisfaction decoder: the goal whose satisfaction set contains the trajectory, or a
fixed default goal when the trajectory satisfies none. -/
def satDecoder [Nonempty 𝒢] (sat : 𝒢 → Finset Ξ) (ξ : Ξ) : 𝒢 :=
  if h : ∃ g, ξ ∈ sat g then h.choose else Classical.arbitrary 𝒢

/-- Under disjointness the decoder returns the satisfied goal. -/
theorem satDecoder_eq [Nonempty 𝒢] (sat : 𝒢 → Finset Ξ)
    (hdisj : ∀ g g', g ≠ g' → Disjoint (sat g) (sat g')) {g : 𝒢} {ξ : Ξ} (h : ξ ∈ sat g) :
    satDecoder sat ξ = g := by
  unfold satDecoder
  split_ifs with hex
  · by_contra hne
    exact Finset.disjoint_left.mp (hdisj _ _ hne) hex.choose_spec h
  · exact absurd ⟨g, h⟩ hex

/-- The decoding error under the uniform prior is at most one minus the average
satisfaction probability. -/
theorem satDecoder_err_le [Nonempty 𝒢] (P : 𝒢 → FinProb Ξ) (sat : 𝒢 → Finset Ξ)
    (hdisj : ∀ g g', g ≠ g' → Disjoint (sat g) (sat g')) :
    (joint (uniform 𝒢) P).prob (fun ω => ω.1 ≠ satDecoder sat ω.2) ≤
      1 - (∑ g, satProb P sat g g) / Fintype.card 𝒢 := by
  have hsat : ∑ ω : 𝒢 × Ξ, (if ω.2 ∈ sat ω.1 then (joint (uniform 𝒢) P).p ω else 0) =
      (∑ g, satProb P sat g g) / Fintype.card 𝒢 := by
    rw [Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [satProb, FinProb.prob, joint, uniform]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    split_ifs <;> ring
  calc (joint (uniform 𝒢) P).prob (fun ω => ω.1 ≠ satDecoder sat ω.2)
      ≤ ∑ ω, ((joint (uniform 𝒢) P).p ω -
          (if ω.2 ∈ sat ω.1 then (joint (uniform 𝒢) P).p ω else 0)) := by
        unfold FinProb.prob
        refine Finset.sum_le_sum fun ω _ => ?_
        by_cases h : ω.2 ∈ sat ω.1
        · have hne : ¬ (ω.1 ≠ satDecoder sat ω.2) := not_not.mpr (satDecoder_eq sat hdisj h).symm
          simp only [hne, h, ↓reduceIte, sub_self, le_refl]
        · simp only [h, ↓reduceIte, sub_zero]
          split_ifs
          · exact le_rfl
          · exact (joint (uniform 𝒢) P).nonneg ω
    _ = 1 - (∑ g, satProb P sat g g) / Fintype.card 𝒢 := by
      rw [Finset.sum_sub_distrib, (joint (uniform 𝒢) P).sum_one, hsat]

/-- **Theorem 1, lower inequality (Fano floor).** Under the uniform prior, for pairwise
disjoint satisfaction sets, and capabilities `c g` between `0` and the probability that
pursuit of `g` satisfies `g`, the floor is at most the revelation, for every `ζ ≥ 1`. -/
theorem fano_floor [Nonempty 𝒢] (P : 𝒢 → FinProb Ξ) (sat : 𝒢 → Finset Ξ)
    (hdisj : ∀ g g', g ≠ g' → Disjoint (sat g) (sat g')) (c : 𝒢 → ℝ) (hc0 : ∀ g, 0 ≤ c g)
    (hc : ∀ g, c g ≤ satProb P sat g g) (ζ : ℝ) (hζ : 1 ≤ ζ) :
    floorB ζ c ≤ Rev (uniform 𝒢) P := by
  have hN1 : 1 ≤ Fintype.card 𝒢 := Fintype.card_pos
  have hNpos : (0 : ℝ) < Fintype.card 𝒢 := by exact_mod_cast hN1
  -- the decoding error of the satisfaction decoder
  have hPe0 : 0 ≤ (joint (uniform 𝒢) P).prob (fun ω => ω.1 ≠ satDecoder sat ω.2) :=
    Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [(joint (uniform 𝒢) P).nonneg ω]
  have hsum : (∑ g, c g ^ ζ) ≤ ∑ g, satProb P sat g g := Finset.sum_le_sum fun g _ =>
    (Real.rpow_le_self_of_le_one (hc0 g) ((hc g).trans (satProb_le_one P sat g g)) hζ).trans
      (hc g)
  have hPeMax : (joint (uniform 𝒢) P).prob (fun ω => ω.1 ≠ satDecoder sat ω.2) ≤
      peMax ζ c := by
    refine (satDecoder_err_le P sat hdisj).trans ?_
    unfold peMax
    have := div_le_div_of_nonneg_right hsum hNpos.le
    linarith
  -- data processing and Fano
  have hequiv : equivocation (uniform 𝒢) P ≤ fanoF (Fintype.card 𝒢)
      ((joint (uniform 𝒢) P).prob (fun ω => ω.1 ≠ satDecoder sat ω.2)) := by
    calc equivocation (uniform 𝒢) P = (joint (uniform 𝒢) P).condH Prod.fst Prod.snd := rfl
      _ ≤ (joint (uniform 𝒢) P).condH Prod.fst (satDecoder sat ∘ Prod.snd) :=
          (joint (uniform 𝒢) P).condH_le_condH_comp _ _ _
      _ ≤ _ := fano (joint (uniform 𝒢) P) Prod.fst (satDecoder sat ∘ Prod.snd)
  have hRev : Rev (uniform 𝒢) P = log2 (Fintype.card 𝒢) - equivocation (uniform 𝒢) P := by
    rw [Rev_eq_H_sub_equivocation, entropy_uniform]
  have hRev0 := Rev_nonneg (uniform 𝒢) P
  unfold floorB
  by_cases hcase : ((Fintype.card 𝒢 : ℝ) - 1) / Fintype.card 𝒢 ≤ peMax ζ c
  · rw [floorOfErr_eq_zero hN1 hcase]
    exact hRev0
  · push Not at hcase
    have hN2 : 2 ≤ Fintype.card 𝒢 := by
      by_contra h
      have h1 : Fintype.card 𝒢 = 1 := by omega
      have h0 : ((Fintype.card 𝒢 : ℝ) - 1) / Fintype.card 𝒢 = 0 := by rw [h1]; simp
      linarith
    have hmono := (fanoF_strictMonoOn hN2).monotoneOn ⟨hPe0, hPeMax.trans hcase.le⟩
      ⟨hPe0.trans hPeMax, hcase.le⟩ hPeMax
    unfold floorOfErr
    rw [min_eq_left hcase.le]
    refine max_le hRev0 ?_
    rw [hRev]
    linarith

end RevealingGoals
