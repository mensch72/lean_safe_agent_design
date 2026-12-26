import SafeAgents.Power.Axioms.FirstT
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# The step of level T per event where the counter-model X8 does not carry

On the Round domain the counter-model X8 (`firstTCounterTP`, `firstTRound_counter`) is `Ψ ∘ E`
with the kink `Ψ = firstTKink`, which differs from the identity only below `−1`, where no play
with one counted human has its value: there (T8-S) holds, as `T` is the third form. On the
SemiMarkov domain (`notes/phase-a-g-semimarkov.md`, Section 3.5) the powers of one counted human
take every real value (a capability of a goal is any number in `(0, 1]` under the discount), and
a static component with one counted human in `k` of its goals adds `κ ξ λ ld k` to the aggregate
(`smWLogSumPP_axiomP5SC`). (T8-S) then asks, of the outer function `Ψ`, the shift identity
`Ψ(v + s ld k) = Ψ v + Ψ(s ld k)` for every real `v` and every `k ≥ 1`, with `s = κ ξ λ`.

* `linear_of_shift_logb`: a continuous function with that identity is linear: the shifts along
  which it adds form a closed subgroup, which holds `s (ld (k + 1) − ld k)`, positive and as small
  as one likes, so it is dense, hence the whole line.
* `not_shift_firstTKink`: the kink of X8 does not meet the identity (at `v = −2`, `k = 2`).

So X8 does not extend to the SemiMarkov domain, and the hypotheses of `SMFirstTheoremTEv` appear
to force the linear outer function, as (T8-SC) does on the Round domain [a sketch].
-/

namespace SafeAgents

open Set

/-- **a continuous function that adds along the shifts `s ld k` is linear**: if
`Ψ(v + s ld k) = Ψ v + Ψ(s ld k)` for every real `v` and every whole `k ≥ 1`, with `s ≠ 0`, then
`Ψ v = Ψ 1 · v`.

* `v`: a number
* `Ψ`: the function (implicit)
* `hc`: `Ψ` is continuous
* `s`: the factor of the shifts (implicit)
* `hs`: `s ≠ 0`
* `hΨ`: the shift identity

The result is `∀ v, Ψ v = Ψ 1 * v`. -/
theorem linear_of_shift_logb {Ψ : ℝ → ℝ} (hc : Continuous Ψ) {s : ℝ} (hs : s ≠ 0)
    (hΨ : ∀ (v : ℝ) (k : ℕ), 0 < k →
      Ψ (v + s * Real.logb 2 k) = Ψ v + Ψ (s * Real.logb 2 k)) :
    ∀ v, Ψ v = Ψ 1 * v := by
  have h0 : Ψ 0 = 0 := by
    have := hΨ 0 1 one_pos
    simp only [Nat.cast_one, Real.logb_one, mul_zero, add_zero] at this
    linarith
  let G : AddSubgroup ℝ :=
    { carrier := {c | ∀ v, Ψ (v + c) = Ψ v + Ψ c}
      zero_mem' := fun v => by simp [h0]
      add_mem' := fun {a b} ha hb v => by
        have hab : Ψ (a + b) = Ψ a + Ψ b := hb a
        rw [← add_assoc, hb, ha, hab, add_assoc]
      neg_mem' := fun {a} ha v => by
        have h1 := ha (v - a)
        have h2 := ha (-a)
        simp only [sub_add_cancel, neg_add_cancel, h0] at h1 h2
        rw [← sub_eq_add_neg]
        linarith }
  have hmemG : ∀ c, c ∈ G ↔ ∀ v, Ψ (v + c) = Ψ v + Ψ c := fun _ => Iff.rfl
  have hclosed : IsClosed (G : Set ℝ) := by
    have e : (G : Set ℝ) = ⋂ v, {c | Ψ (v + c) = Ψ v + Ψ c} := by
      ext c
      simp only [mem_iInter, mem_ofPred_eq, SetLike.mem_coe, hmemG]
    rw [e]
    exact isClosed_iInter fun v =>
      isClosed_eq (hc.comp (continuous_const.add continuous_id)) (continuous_const.add hc)
  have hgen : ∀ k : ℕ, 0 < k → s * Real.logb 2 k ∈ G := fun k hk v => hΨ v k hk
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsmall : ∀ ε > 0, ∃ g ∈ G, g ∈ Ioo 0 ε := by
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (|s| / (ε * Real.log 2))
    have hk0 : (0 : ℝ) < k :=
      lt_of_le_of_lt (div_nonneg (abs_nonneg s) (mul_pos hε hlog2).le) hk
    have hkpos : 0 < k := by exact_mod_cast hk0
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hd : 0 < Real.logb 2 ((k + 1 : ℕ) : ℝ) - Real.logb 2 k :=
      sub_pos.2 (Real.logb_lt_logb one_lt_two hk0 (by push_cast; linarith))
    have hmem : s * (Real.logb 2 ((k + 1 : ℕ) : ℝ) - Real.logb 2 k) ∈ G := by
      rw [mul_sub]
      exact G.sub_mem (hgen (k + 1) (Nat.succ_pos k)) (hgen k hkpos)
    refine ⟨|s| * (Real.logb 2 ((k + 1 : ℕ) : ℝ) - Real.logb 2 k), ?_,
      mul_pos (abs_pos.2 hs) hd, ?_⟩
    · rcases abs_choice s with h | h <;> rw [h]
      · exact hmem
      · rw [neg_mul]
        exact G.neg_mem hmem
    · have hL : Real.log ((k + 1 : ℕ) : ℝ) - Real.log k ≤ 1 / k := by
        rw [← Real.log_div hk1.ne' hk0.ne']
        have := Real.log_le_sub_one_of_pos (div_pos hk1 hk0)
        have e : ((k + 1 : ℕ) : ℝ) / k - 1 = 1 / k := by
          push_cast
          field_simp
          ring
        linarith
      have e : |s| * (Real.logb 2 ((k + 1 : ℕ) : ℝ) - Real.logb 2 k)
          = |s| * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log k) / Real.log 2 := by
        simp only [Real.logb]
        ring
      have hk' := (div_lt_iff₀ (mul_pos hε hlog2)).1 hk
      rw [e, div_lt_iff₀ hlog2]
      calc |s| * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log k) ≤ |s| * (1 / k) :=
            mul_le_mul_of_nonneg_left hL (abs_nonneg s)
        _ < ε * Real.log 2 := by
            rw [mul_one_div, div_lt_iff₀ hk0]
            linarith
  have hD := AddSubgroup.dense_of_not_isolated_zero G hsmall
  have hall : ∀ c, c ∈ G := fun c => by
    have e := hD.closure_eq
    rw [hclosed.closure_eq] at e
    change c ∈ (G : Set ℝ)
    rw [e]
    exact mem_univ c
  let f : ℝ →+ ℝ :=
    { toFun := Ψ
      map_zero' := h0
      map_add' := fun a b => hall b a }
  intro v
  have := map_real_smul f hc v 1
  simp only [smul_eq_mul, mul_one] at this
  rw [mul_comm]
  exact this

/-- **the kink of the counter-model X8 does not add along the shifts `ld k`**: at `v = −2` and
`k = 2`, `Ψ(−1) = −1` while `Ψ(−2) + Ψ(1) = −3 + 1`.

It has no parameters. The result is the negation of the shift identity for `firstTKink` with
`s = 1`. -/
theorem not_shift_firstTKink :
    ¬ ∀ (v : ℝ) (k : ℕ), 0 < k →
      firstTKink (v + Real.logb 2 k) = firstTKink v + firstTKink (Real.logb 2 k) := by
  intro h
  have := h (-2) 2 two_pos
  simp only [Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two] at this
  rw [firstTKink_of_ge (by norm_num : (-1 : ℝ) ≤ -2 + 1),
    firstTKink_of_lt (by norm_num : (-2 : ℝ) < -1), firstTKink_of_ge (by norm_num : (-1 : ℝ) ≤ 1)]
    at this
  norm_num at this

end SafeAgents
