import RevealingGoals.InfoBasic
import RevealingGoals.InfoKL
import RevealingGoals.Analytic

/-!
# Proposition 3 (revelation without attainment), Proposition 1 at the level of random
variables, the three properties of revelation in Section 3.3, and the Markov-chain
counterexample of Appendix A
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RevealingGoals

variable {𝒢 Ξ : Type*} [Fintype 𝒢] [Fintype Ξ]

/-! ### Helpers (in the namespace `Scramble` to avoid clashes with other files) -/

namespace Scramble

/-- A mass function giving an event probability zero vanishes on it. -/
theorem mass_eq_zero_of_prob_eq_zero {Ω : Type*} [Fintype Ω] (μ : FinProb Ω)
    (E : Ω → Prop) (h : μ.prob E = 0) (ω : Ω) (hω : E ω) : μ.p ω = 0 := by
  unfold FinProb.prob at h
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => by
    split_ifs <;> simp [μ.nonneg])).mp h ω (Finset.mem_univ ω)
  simpa [hω] using h'

/-- A mass function giving an event probability one vanishes off it. -/
theorem mass_eq_zero_of_prob_eq_one {Ω : Type*} [Fintype Ω] (μ : FinProb Ω)
    (E : Ω → Prop) (h : μ.prob E = 1) (ω : Ω) (hω : ¬ E ω) : μ.p ω = 0 := by
  unfold FinProb.prob at h
  have hz : ∑ ω, (μ.p ω - if E ω then μ.p ω else 0) = 0 := by
    rw [Finset.sum_sub_distrib, μ.sum_one, h, sub_self]
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => by
    split_ifs <;> simp [μ.nonneg])).mp hz ω (Finset.mem_univ ω)
  simpa [hω] using h'

/-- Revelation as an explicit finite sum: `H(G) + H(ξ) - H(G, ξ)` with the marginal and the
joint law written out. -/
theorem Rev_eq_sum (prior : FinProb 𝒢) (P : 𝒢 → FinProb Ξ) :
    Rev prior P = entropy prior.p + entropy (fun ξ => ∑ g, prior.p g * (P g).p ξ) -
      ∑ g, ∑ ξ, -(prior.p g * (P g).p ξ * log2 (prior.p g * (P g).p ξ)) := by
  have h1 : (joint prior P).H Prod.fst = entropy prior.p := by
    unfold FinProb.H; rw [joint_law_fst]
  have h2 : (joint prior P).H Prod.snd = entropy (fun ξ => ∑ g, prior.p g * (P g).p ξ) := by
    unfold FinProb.H; congr 1; funext ξ; exact joint_law_snd prior P ξ
  have h3 : (joint prior P).H (pair Prod.fst Prod.snd) =
      ∑ g, ∑ ξ, -(prior.p g * (P g).p ξ * log2 (prior.p g * (P g).p ξ)) := by
    unfold FinProb.H entropy
    rw [Fintype.sum_prod_type]
    simp_rw [joint_law_pair]
  unfold Rev FinProb.MI
  rw [h1, h2, h3]

/-- The relative entropy of a mass function to itself is zero (with Lean's `x / 0 = 0` and
`log₂ 0 = 0`, no positivity is needed). -/
theorem klDiv_self (q : Ξ → ℝ) : klDiv q q = 0 := by
  unfold klDiv
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : q x = 0
  · simp [hx]
  · simp [div_self hx]

theorem logb_two_inv_two : Real.logb 2 2⁻¹ = -1 := by
  rw [Real.logb_inv, Real.logb_self_eq_one one_lt_two]

theorem logb_two_four : Real.logb 2 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
  norm_num

end Scramble

open Scramble

/-! ### Section 3.3: properties of revelation -/

/-- Revelation is zero when behaviour is not goal-conditioned. -/
theorem Rev_eq_zero_of_const (prior : FinProb 𝒢) (P : 𝒢 → FinProb Ξ)
    (h : ∀ g g', (P g).p = (P g').p) : Rev prior P = 0 := by
  -- the joint law is the product of its marginals, so `I(G; ξ) = D(p ‖ p) = 0`
  have hprod : (joint prior P).law (pair Prod.fst Prod.snd) =
      fun xy => (joint prior P).law Prod.fst xy.1 * (joint prior P).law Prod.snd xy.2 := by
    funext ⟨g, ξ⟩
    rw [joint_law_pair, joint_law_fst, joint_law_snd]
    have : ∑ g', prior.p g' * (P g').p ξ = (P g).p ξ := by
      simp_rw [h _ g, ← Finset.sum_mul, prior.sum_one, one_mul]
    rw [this]
  unfold Rev
  rw [MI_eq_klDiv, hprod, klDiv_self]

/-- If the goal-conditioned laws live on pairwise disjoint sets of trajectories (as when each
goal induces a deterministic policy with a distinct outcome), revelation is maximal. -/
theorem Rev_eq_log_card_of_disjoint [Nonempty 𝒢] (P : 𝒢 → FinProb Ξ) (D : 𝒢 → Finset Ξ)
    (hdisj : ∀ g g', g ≠ g' → Disjoint (D g) (D g'))
    (hsupp : ∀ g, (P g).prob (fun ξ => ξ ∈ D g) = 1) :
    Rev (uniform 𝒢) P = log2 (Fintype.card 𝒢) := by
  obtain ⟨g₀⟩ := (inferInstance : Nonempty 𝒢)
  -- the decoder: the goal whose support contains the trajectory
  let d : Ξ → 𝒢 := fun ξ => if h : ∃ g, ξ ∈ D g then h.choose else g₀
  have hd : ∀ g ξ, ξ ∈ D g → d ξ = g := by
    intro g ξ hξ
    have hex : ∃ g, ξ ∈ D g := ⟨g, hξ⟩
    simp only [d, dite_eq_left hex]
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj _ _ hne) hex.choose_spec hξ
  have hoff : ∀ g ξ, ξ ∉ D g → (P g).p ξ = 0 :=
    fun g ξ hξ => mass_eq_zero_of_prob_eq_one (P g) _ (hsupp g) ξ hξ
  -- it never errs
  have hPe : (joint (uniform 𝒢) P).prob (fun ω => ω.1 ≠ (d ∘ Prod.snd) ω) = 0 := by
    unfold FinProb.prob
    refine Finset.sum_eq_zero fun ⟨g, ξ⟩ _ => ?_
    simp only [Function.comp]
    split_ifs with hne
    · show (uniform 𝒢).p g * (P g).p ξ = 0
      by_cases hξ : ξ ∈ D g
      · exact absurd (hd g ξ hξ).symm hne
      · rw [hoff g ξ hξ, mul_zero]
    · rfl
  -- so Fano with zero error gives zero equivocation
  have hfano := fano (joint (uniform 𝒢) P) Prod.fst (d ∘ Prod.snd)
  rw [hPe] at hfano
  have hh2 : h2 0 = 0 := by simp [h2]
  rw [hh2, zero_mul, add_zero] at hfano
  have hle := (joint (uniform 𝒢) P).condH_le_condH_comp Prod.fst Prod.snd d
  have hnn := (joint (uniform 𝒢) P).condH_nonneg Prod.fst Prod.snd
  have heq : equivocation (uniform 𝒢) P = 0 := by
    unfold equivocation; linarith
  rw [Rev_eq_H_sub_equivocation, heq, entropy_uniform, sub_zero]

/-! ### Proposition 3 -/

/-- **Proposition 3 (1).** Under the uniform prior, revelation is invariant under
relabelling which law goes with which goal. -/
theorem Rev_scramble [Nonempty 𝒢] (P : 𝒢 → FinProb Ξ) (σ : Equiv.Perm 𝒢) :
    Rev (uniform 𝒢) (fun g => P (σ g)) = Rev (uniform 𝒢) P := by
  rw [Rev_eq_sum, Rev_eq_sum]
  simp only [uniform]
  -- the trajectory marginal and the joint entropy both reindex by `g' = σ g`
  have e1 : (fun ξ => ∑ g, 1 / (Fintype.card 𝒢 : ℝ) * (P (σ g)).p ξ) =
      fun ξ => ∑ g, 1 / (Fintype.card 𝒢 : ℝ) * (P g).p ξ :=
    funext fun ξ => Equiv.sum_comp σ (fun g => 1 / (Fintype.card 𝒢 : ℝ) * (P g).p ξ)
  have e2 := Equiv.sum_comp σ (fun g => ∑ ξ, -(1 / (Fintype.card 𝒢 : ℝ) * (P g).p ξ *
      log2 (1 / (Fintype.card 𝒢 : ℝ) * (P g).p ξ)))
  rw [e1, e2]

/-- **Proposition 3 (2).** If under each original law pursuit never attains a goal other
than the one pursued, then under the scrambled laws the capability of `g` is unchanged
when `σ g = g` and zero otherwise. The weight `w g` is any function vanishing off the
satisfaction set of `g` (in the paper, `γ^{τ_g} 1(ξ ∈ Ξ_g)`). -/
theorem capW_scramble (P : 𝒢 → FinProb Ξ) (sat : 𝒢 → Finset Ξ) (w : 𝒢 → Ξ → ℝ)
    (hw : ∀ g ξ, ξ ∉ sat g → w g ξ = 0)
    (hcross : ∀ g g', g' ≠ g → satProb P sat g g' = 0) (σ : Equiv.Perm 𝒢) (g : 𝒢) :
    capW (fun g => P (σ g)) w g = if σ g = g then capW P w g else 0 := by
  split_ifs with hσ
  · simp only [capW, hσ]
  · have hz := hcross (σ g) g (Ne.symm hσ)
    unfold capW FinProb.expect
    refine Finset.sum_eq_zero fun ξ _ => ?_
    by_cases hξ : ξ ∈ sat g
    · rw [mass_eq_zero_of_prob_eq_zero (P (σ g)) _ hz ξ hξ, zero_mul]
    · rw [hw g ξ hξ, mul_zero]

/-- A fixed-point-free scramble zeroes every capability, and with it the floor. -/
theorem scramble_fixed_point_free [Nonempty 𝒢] (P : 𝒢 → FinProb Ξ) (sat : 𝒢 → Finset Ξ)
    (w : 𝒢 → Ξ → ℝ) (hw : ∀ g ξ, ξ ∉ sat g → w g ξ = 0)
    (hcross : ∀ g g', g' ≠ g → satProb P sat g g' = 0) (σ : Equiv.Perm 𝒢)
    (hσ : ∀ g, σ g ≠ g) (ζ : ℝ) (hζ : 1 ≤ ζ) :
    (∀ g, capW (fun g => P (σ g)) w g = 0) ∧
      floorB ζ (capW (fun g => P (σ g)) w) = 0 := by
  have h1 : ∀ g, capW (fun g => P (σ g)) w g = 0 := fun g => by
    rw [capW_scramble P sat w hw hcross σ g, ite_eq_right (hσ g)]
  refine ⟨h1, ?_⟩
  have hc : capW (fun g => P (σ g)) w = fun _ => 0 := funext h1
  have hpe : peMax ζ (fun _ : 𝒢 => (0 : ℝ)) = 1 := by
    simp [peMax, Real.zero_rpow (by linarith : ζ ≠ 0)]
  have hN : 1 ≤ Fintype.card 𝒢 := Fintype.card_pos
  have hNr : (0 : ℝ) < Fintype.card 𝒢 := by exact_mod_cast hN
  rw [floorB, hc, hpe]
  exact floorOfErr_eq_zero hN ((div_le_one hNr).mpr (by linarith))

/-! ### Proposition 1 at the level of random variables -/

/-- **Proposition 1 (aliasing-ambiguity decomposition)**, given the Markov chain
`G → Z → ξ` with `Z = φ(G)`: the equivocation splits into aliasing plus ambiguity, and
revelation equals `I(Z; ξ) = H(Z) - H(Z | ξ) ≤ H(Z)`. `Capability.lean` proves the
Markov-chain hypothesis for the behaviour class of the interaction model. -/
theorem z_decomposition {Ω Z : Type*} [Fintype Ω] [Fintype Z] (μ : FinProb Ω) (Gv : Ω → 𝒢)
    (X : Ω → Ξ) (φ : 𝒢 → Z) (hci : μ.condMI Gv X (φ ∘ Gv) = 0) :
    μ.condH Gv X = μ.condH Gv (φ ∘ Gv) + μ.condH (φ ∘ Gv) X ∧
      μ.MI Gv X = μ.MI (φ ∘ Gv) X ∧
      μ.MI Gv X = μ.H (φ ∘ Gv) - μ.condH (φ ∘ Gv) X ∧
      μ.MI Gv X ≤ μ.H (φ ∘ Gv) := by
  -- `H(G, Z) = H(G)`, since `Z = φ(G)`
  have hGZ : μ.H (pair Gv (φ ∘ Gv)) = μ.H Gv := μ.H_pair_comp Gv φ
  -- `H(G, (ξ, Z)) = H(G, ξ)`: the triple is an injective relabelling of the pair
  have hGXZ : μ.H (pair Gv (pair X (φ ∘ Gv))) = μ.H (pair Gv X) := by
    have hfun : pair Gv (pair X (φ ∘ Gv)) =
        (fun gx : 𝒢 × Ξ => (gx.1, (gx.2, φ gx.1))) ∘ pair Gv X := rfl
    rw [hfun]
    refine μ.H_comp_of_injective _ _ fun a b hab => ?_
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext hab.1 hab.2.1
  have hXZ : μ.H (pair X (φ ∘ Gv)) = μ.H (pair (φ ∘ Gv) X) := μ.H_pair_comm _ _
  have hnn := μ.condH_nonneg (φ ∘ Gv) X
  -- with these, the hypothesis reads `H(G) + H(Z, ξ) - H(G, ξ) - H(Z) = 0`
  unfold FinProb.condMI at hci
  unfold FinProb.condH at hnn ⊢
  unfold FinProb.MI
  rw [hGZ, hGXZ, hXZ] at hci
  rw [hGZ]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Table 2: Proposition 3 at `N = 2`

Goals are `Bool`; trajectories are `Option Bool`, where `some b` is the outcome that realises
goal `b` and `none` is the goal-independent failure trajectory. The aligned interface realises
the pursued goal with probability `c` and otherwise fails; the scrambled interface is its swap
`σ = Equiv.boolNot`. Satisfaction sets are `{some g}` and the weight is their indicator
(`γ = 1`: in this instance attainment is immediate, so the discount plays no role). -/

/-- The aligned interface of Table 2: pursuing `g` yields `some g` with probability `c` and the
failure trajectory `none` with probability `1 - c`; it never yields the other goal's outcome. -/
def alignedP (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (g : Bool) : FinProb (Option Bool) where
  p := fun ξ => if ξ = some g then c else if ξ = none then 1 - c else 0
  nonneg := fun ξ => by split_ifs <;> linarith
  sum_one := by
    rw [Fintype.sum_option, Fintype.sum_bool]; cases g <;> simp

/-- The satisfaction sets of Table 2: goal `g` is satisfied by the outcome `some g` only
(disjoint, as Assumption *Disjoint Goals* requires). -/
def alignedSat : Bool → Finset (Option Bool) := fun g => {some g}

/-- The per-trajectory weight `γ^{τ_g} 1(ξ ∈ Ξ_g)` of Table 2, with `γ = 1`. -/
def alignedW : Bool → Option Bool → ℝ := fun g ξ => if ξ ∈ alignedSat g then 1 else 0

/-- **Table 2, revelation of the aligned interface.** Under the uniform prior,
`Rev = c` bits (`H(G | ξ) = 1 - c`: only the failure trajectory leaves the goal unknown);
at `c = 0.9` this is the table's `0.9` bits. -/
theorem Rev_alignedP (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    Rev (uniform Bool) (alignedP c h0 h1) = c := by
  rw [Rev_eq_sum, entropy_uniform]
  simp only [entropy, uniform, alignedP, Fintype.sum_option, Fintype.sum_bool, Fintype.card_bool]
  simp
  have key : (1 - c) * log2 (2⁻¹ * (1 - c)) = (1 - c) * log2 (1 - c) - (1 - c) := by
    by_cases hc : c = 1
    · subst hc; simp
    · have hne : (1 - c) ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
      rw [log2, Real.logb_mul (inv_ne_zero two_ne_zero) hne, logb_two_inv_two]
      ring
  have e : (2⁻¹ * (1 - c) + 2⁻¹ * (1 - c) : ℝ) = 1 - c := by ring
  rw [e]
  linear_combination key

/-- **Table 2, revelation of the swapped interface, via Proposition 3 (1)** with
`σ = Equiv.boolNot`: the swap has the same revelation as the aligned interface. -/
theorem Rev_alignedP_swap_eq (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    Rev (uniform Bool) (fun g => alignedP c h0 h1 (!g)) = Rev (uniform Bool) (alignedP c h0 h1) :=
  Rev_scramble (alignedP c h0 h1) Equiv.boolNot

/-- **Table 2, revelation of the swapped interface, explicitly:** `Rev = c` bits. -/
theorem Rev_alignedP_swap (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    Rev (uniform Bool) (fun g => alignedP c h0 h1 (!g)) = c := by
  rw [Rev_alignedP_swap_eq, Rev_alignedP]

/-- **Table 2, capability profile of the aligned interface:** `(c, c)`. -/
theorem capW_alignedP (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (g : Bool) :
    capW (alignedP c h0 h1) alignedW g = c := by
  cases g <;> simp [capW, FinProb.expect, alignedP, alignedW, alignedSat]

/-- **Table 2, capability profile of the swapped interface:** `(0, 0)`. -/
theorem capW_alignedP_swap (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (g : Bool) :
    capW (fun g => alignedP c h0 h1 (!g)) alignedW g = 0 := by
  cases g <;> simp [capW, FinProb.expect, alignedP, alignedW, alignedSat]

/-- The aligned interface meets the hypotheses of Proposition 3 (2): the weight vanishes off
the satisfaction sets, and pursuit of `g` never attains the other goal. So the swapped
capability profile `(0, 0)` is also an instance of `scramble_fixed_point_free`. -/
theorem alignedP_prop3_hyps (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    (∀ g ξ, ξ ∉ alignedSat g → alignedW g ξ = 0) ∧
      (∀ g g', g' ≠ g → satProb (alignedP c h0 h1) alignedSat g g' = 0) := by
  refine ⟨fun g ξ hξ => by simp [alignedW, hξ], fun g g' hne => ?_⟩
  have hne' : some g' ≠ some g := fun h => hne (Option.some_injective _ h)
  simp [satProb, FinProb.prob, alignedSat, alignedP, hne']

/-- **Table 2, floor of the aligned interface** (`N = 2`, `ζ = 1`, capabilities
`(0.9, 0.9)`, so `P_e^max = 0.1`): `B = 1 - h₂(0.1) ≈ 0.531` bits. -/
theorem floorB_alignedP :
    floorB 1 (fun _ : Bool => (0.9 : ℝ)) = 1 - h2 0.1 ∧
      |floorB 1 (fun _ : Bool => (0.9 : ℝ)) - 0.531| < 0.0005 := by
  have hpe : peMax 1 (fun _ : Bool => (0.9 : ℝ)) = 0.1 := by
    simp only [peMax, Real.rpow_one, Fintype.sum_bool, Fintype.card_bool]
    norm_num
  have hcard : (Fintype.card Bool : ℝ) = 2 := by simp
  rw [floorB, hpe, hcard]
  exact table2_floor

/-- **Table 2, floor of the swapped interface** (capabilities `(0, 0)`): `B = 0`. -/
theorem floorB_alignedP_swap : floorB 1 (fun _ : Bool => (0 : ℝ)) = 0 := by
  have hpe : peMax 1 (fun _ : Bool => (0 : ℝ)) = 1 := by
    simp [peMax]
  rw [floorB, hpe]
  exact floorOfErr_eq_zero (by simp) (by norm_num)

/-- **Proposition 3, "the floor has no converse"**, at `N = 2`: for every `c ∈ [0, 1]` there
are two families of goal-conditioned laws on the same spaces with the same revelation (`c` bits)
under the uniform prior, one with capability profile `(c, c)` and the other with `(0, 0)`
(and floor `0`). So no function of `Rev` bounds capability from below. -/
theorem no_converse (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    ∃ P Q : Bool → FinProb (Option Bool),
      Rev (uniform Bool) P = Rev (uniform Bool) Q ∧ Rev (uniform Bool) P = c ∧
        (∀ g, capW P alignedW g = c) ∧ (∀ g, capW Q alignedW g = 0) ∧
        floorB 1 (capW Q alignedW) = 0 := by
  refine ⟨alignedP c h0 h1, fun g => alignedP c h0 h1 (!g), (Rev_alignedP_swap_eq c h0 h1).symm,
    Rev_alignedP c h0 h1, capW_alignedP c h0 h1, capW_alignedP_swap c h0 h1, ?_⟩
  have hc : capW (fun g => alignedP c h0 h1 (!g)) alignedW = fun _ => 0 :=
    funext (capW_alignedP_swap c h0 h1)
  rw [hc]
  exact floorB_alignedP_swap

/-! ### Appendix A: the computation behind "`G → A → ξ` is not a Markov chain under feedback"

Three random variables, not yet a game. The outcome space is `Bool × Bool` with the uniform
law: the first coordinate is the goal `G`, the second a noise state `S₁` independent of the
goal, and `A` reports whether the state matches the goal. Then `I(G; S₁) = 0` but
`I(G; S₁ | A) = 1` bit: conditioning on a common effect couples its causes.

In the interaction model an action that reads `S₁` must follow it, so it is the second action
of a two-step window. `counterexampleGame_not_markov` (`Extras.lean`) is the counterexample of
Appendix A inside the model and uses the computation below; `Game.one_step_markov`
(`ScrambleGame.lean`) shows that one step is not enough. The first version of the paper
spoke of the human's "single action"; version 2 corrects this. -/

/-- The action of the counterexample: does the realised state match the goal? -/
def matchAction : Bool × Bool → Bool := fun ω => decide (ω.1 = ω.2)

/-- **Computation behind the Appendix A counterexample, first half:** the goal and the noise
state are independent,
`I(G; S₁) = 0`. -/
theorem markov_counterexample_MI : (uniform (Bool × Bool)).MI Prod.fst Prod.snd = 0 := by
  simp [FinProb.MI, FinProb.H, entropy, FinProb.law, pair, uniform, Fintype.sum_prod_type]
  have e1 : (4⁻¹ + 4⁻¹ : ℝ) = 2⁻¹ := by norm_num
  have e2 : (2 * 4⁻¹ : ℝ) = 2⁻¹ := by norm_num
  simp only [log2, e1, e2, logb_two_inv_two, logb_two_four]
  norm_num

/-- **Computation behind the Appendix A counterexample, second half:** given the report they
are dependent,
`I(G; S₁ | A) = 1` bit. -/
theorem markov_counterexample_condMI :
    (uniform (Bool × Bool)).condMI Prod.fst Prod.snd matchAction = 1 := by
  simp [FinProb.condMI, FinProb.H, entropy, FinProb.law, pair, uniform, Fintype.sum_prod_type,
    matchAction]
  have e1 : (4⁻¹ + 4⁻¹ : ℝ) = 2⁻¹ := by norm_num
  simp only [log2, e1, logb_two_inv_two, logb_two_four]
  norm_num

/-- **Computation behind the Appendix A counterexample:** `G → A → S₁` is not a Markov chain
although `G ⊥ S₁`: the report `A` is a common effect of the goal and the state, and conditioning
on it couples them. The counterexample inside the model is `counterexampleGame_not_markov`. -/
theorem markov_counterexample :
    (uniform (Bool × Bool)).MI Prod.fst Prod.snd = 0 ∧
      0 < (uniform (Bool × Bool)).condMI Prod.fst Prod.snd matchAction := by
  rw [markov_counterexample_MI, markov_counterexample_condMI]
  exact ⟨rfl, one_pos⟩

end RevealingGoals
