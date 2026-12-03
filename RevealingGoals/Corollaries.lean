import RevealingGoals.Bridge
import RevealingGoals.CapacitySeparation
import RevealingGoals.Extras

/-!
# Corollaries that tie the general results to the paper's instances

* Proposition 3's final claim for any number of goals.
* The cap `Rev ≤ log₂ (number of behaviour classes)`.
* Tables 1 and 2 as instances of the general theorems.
* Under the toggle board a deterministic pursuer generates no influence-information.
* The correct-guess probability of the satisfaction decoder under the scramble of Table 2.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RevealingGoals

variable {𝒢 : Type*} [Fintype 𝒢]

/-! ### Proposition 3, final claim, for any number of goals -/

/-- The aligned interface on any goal set: pursuit of `g` produces the outcome `some g` with
probability `c` and the goal-independent failure trajectory `none` otherwise. -/
def alignedFam (𝒢 : Type*) [Fintype 𝒢] (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (g : 𝒢) :
    FinProb (Option 𝒢) where
  p := fun ξ => if ξ = some g then c else if ξ = none then 1 - c else 0
  nonneg := fun ξ => by split_ifs <;> linarith
  sum_one := by
    rw [Fintype.sum_option]
    simp

/-- Satisfaction sets of the aligned interface: goal `g` is satisfied by `some g` only. -/
def alignedFamSat (𝒢 : Type*) [Fintype 𝒢] : 𝒢 → Finset (Option 𝒢) := fun g => {some g}

/-- The satisfaction indicator, the capability weight at `γ = 1`. -/
def alignedFamW (𝒢 : Type*) [Fintype 𝒢] : 𝒢 → Option 𝒢 → ℝ :=
  fun g ξ => if ξ ∈ alignedFamSat 𝒢 g then 1 else 0

/-- **Proposition 3, final claim.** For any goal set, any `c ∈ [0,1]` and any
fixed-point-free relabelling `σ`, the aligned interface and its scramble have the same
revelation, while the capability profiles are `(c, …, c)` and `(0, …, 0)` and the scrambled
floor is zero. -/
theorem no_converse_general [Nonempty 𝒢] (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1)
    (σ : Equiv.Perm 𝒢) (hσ : ∀ g, σ g ≠ g) :
    Rev (uniform 𝒢) (fun g => alignedFam 𝒢 c h0 h1 (σ g)) =
        Rev (uniform 𝒢) (alignedFam 𝒢 c h0 h1) ∧
      (∀ g, capW (alignedFam 𝒢 c h0 h1) (alignedFamW 𝒢) g = c) ∧
      (∀ g, capW (fun g => alignedFam 𝒢 c h0 h1 (σ g)) (alignedFamW 𝒢) g = 0) ∧
      floorB 1 (capW (fun g => alignedFam 𝒢 c h0 h1 (σ g)) (alignedFamW 𝒢)) = 0 := by
  have hw : ∀ (g : 𝒢) (ξ : Option 𝒢), ξ ∉ alignedFamSat 𝒢 g → alignedFamW 𝒢 g ξ = 0 := by
    intro g ξ h
    simp [alignedFamW, h]
  have hcross : ∀ g g' : 𝒢, g' ≠ g →
      satProb (alignedFam 𝒢 c h0 h1) (alignedFamSat 𝒢) g g' = 0 := by
    intro g g' h
    simp [satProb, FinProb.prob, alignedFamSat, alignedFam, h]
  have hfp := scramble_fixed_point_free (alignedFam 𝒢 c h0 h1) (alignedFamSat 𝒢)
    (alignedFamW 𝒢) hw hcross σ hσ 1 le_rfl
  refine ⟨Rev_scramble _ σ, ?_, hfp.1, hfp.2⟩
  intro g
  simp [capW, FinProb.expect, alignedFam, alignedFamW, alignedFamSat]

/-- A fixed-point-free relabelling exists whenever there are at least two goals: for
`N = n + 2` goals the cyclic shift is one. -/
theorem no_converse_fin (n : ℕ) (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    ∃ P Q : Fin (n + 2) → FinProb (Option (Fin (n + 2))),
      Rev (uniform (Fin (n + 2))) Q = Rev (uniform (Fin (n + 2))) P ∧
      (∀ g, capW P (alignedFamW (Fin (n + 2))) g = c) ∧
      (∀ g, capW Q (alignedFamW (Fin (n + 2))) g = 0) := by
  have hσ : ∀ g : Fin (n + 2), finRotate (n + 2) g ≠ g := by
    intro g h
    rcases Fin.eq_or_lt_of_le (Fin.le_last g) with hg | hg
    · subst hg
      rw [finRotate_last] at h
      exact absurd (congrArg Fin.val h) (by simp)
    · have hk : g.val < n + 1 := hg
      have e : finRotate (n + 2) g = ⟨g.val + 1, by omega⟩ := finRotate_of_lt hk
      rw [e] at h
      exact absurd (congrArg Fin.val h) (by simp)
  obtain ⟨h1', h2, h3, -⟩ := no_converse_general (𝒢 := Fin (n + 2)) c h0 h1 (finRotate (n + 2)) hσ
  exact ⟨_, _, h1', h2, h3⟩

/-! ### Revelation is capped by the number of behaviour classes -/

/-- "If a hundred goals induce two observable behaviours, interaction can reveal at most one
bit": `Rev ≤ H(Z) ≤ log₂ (number of behaviour classes)`. -/
theorem Game.rev_le_log_card_behClass {S Ah : Type*} [Fintype S] [Fintype Ah] {T : ℕ}
    (G : Game S Ah 𝒢 T) [Nonempty 𝒢] :
    G.rev ≤ log2 (Fintype.card G.BehClass) := by
  have : Nonempty G.BehClass := ⟨G.classOf (Classical.arbitrary 𝒢)⟩
  exact (G.z_decomposition.2.2.2).trans (FinProb.H_le_log_card _ _)

/-! ### Table 1 as an instance of Proposition 2 -/

/-- Table 1: at `N = 4` goals, `m = 7` toggles, `T = 3` steps, the capacities are
`9` bits and `log₂ 13` bits. -/
theorem table1_instance :
    empow (CapSep.κTog 2 7) (CapSep.s₀ 2 7) 3 = 9 ∧
      empow (CapSep.κAss 2 7) (CapSep.s₀ 2 7) 3 = log2 13 := by
  constructor
  · rw [CapSep.tog_empow]
    have := table1_values.1
    norm_num at this ⊢
    linarith
  · rw [CapSep.ass_empow]
    norm_num

/-- Under the toggle board the deterministic pursuer generates no influence-information at
all (Section 5.1): `I(A_h → ξ) = Rev = 0`. -/
theorem CapSep.tog_dirInfo (n m T : ℕ) : (CapSep.gameTog n m T).dirInfo = 0 := by
  have h := (CapSep.gameTog n m T).deterministic_pursuit (by
    intro g t ma mx
    exact ⟨Sum.inl g, by simp [CapSep.gameTog, CapSep.pursuit, dirac]⟩)
  rw [← h.2, CapSep.tog_rev]

/-! ### Table 2 as an instance of the floor -/

/-- Table 2: the floor computed from the capabilities of the aligned interface at `c = 0.9`,
`ζ = 1`, is `1 - h₂(0.1) ≈ 0.531` bits, and the floor of the swapped interface is `0`. -/
theorem table2_instance (h0 : (0 : ℝ) ≤ 0.9) (h1 : (0.9 : ℝ) ≤ 1) :
    |floorB 1 (capW (alignedP 0.9 h0 h1) alignedW) - 0.531| < 0.0005 ∧
      floorB 1 (capW (fun g => alignedP 0.9 h0 h1 (!g)) alignedW) = 0 := by
  have e1 : capW (alignedP 0.9 h0 h1) alignedW = fun _ : Bool => (0.9 : ℝ) :=
    funext fun g => capW_alignedP 0.9 h0 h1 g
  have e2 : capW (fun g => alignedP 0.9 h0 h1 (!g)) alignedW = fun _ : Bool => (0 : ℝ) :=
    funext fun g => capW_alignedP_swap 0.9 h0 h1 g
  rw [e1, e2]
  exact ⟨floorB_alignedP.2, floorB_alignedP_swap⟩

/-! ### The satisfaction decoder under a scramble

The first version of Section 5.2 said that a scramble sends the decoder's correct-guess
probability to zero; version 2 corrects the sentence. What goes to zero is the satisfaction
probability, the lower bound the proof of Theorem 1 places under the correct-guess
probability, and with it the floor. The decoder itself still guesses its default goal on the
failure trajectory, and that guess is right when the default goal was pursued. -/

/-- Under the swapped interface of Table 2 (`c = 0.9`) the satisfaction decoder is correct
with probability `1/20`. -/
theorem table2_swap_correct_guess (h0 : (0 : ℝ) ≤ 9 / 10) (h1 : (9 / 10 : ℝ) ≤ 1) :
    (joint (uniform Bool) (fun g => alignedP (9 / 10) h0 h1 (!g))).prob
      (fun ω => ω.1 = satDecoder alignedSat ω.2) = 1 / 20 := by
  have hdisj : ∀ g g' : Bool, g ≠ g' → Disjoint (alignedSat g) (alignedSat g') := by
    intro g g' h
    simp [alignedSat, h]
  have hsome : ∀ b : Bool, satDecoder alignedSat (some b) = b := fun b =>
    satDecoder_eq alignedSat hdisj (by simp [alignedSat])
  have hnone : satDecoder alignedSat (none : Option Bool) = Classical.arbitrary Bool := by
    unfold satDecoder
    rw [dite_eq_right]
    rintro ⟨g, hg⟩
    simp [alignedSat] at hg
  unfold FinProb.prob
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fintype.sum_option, hsome, hnone]
  simp only [joint, uniform, alignedP, Fintype.card_bool]
  rcases Bool.eq_false_or_eq_true (Classical.arbitrary Bool) with h | h <;>
    · rw [h]; norm_num

end RevealingGoals
