import SafeAgents.Axiomatics.ClassicalProofsSeq
import SafeAgents.Power.Axioms.FirstPRoundMean
import Trial.Steer.StrategicFleetShift

/-!
# Trial: the axioms imply the form of the fleet aggregate (plan task 4.5, part (A))

The necessity part of the characterisation of F in the sense of decision 15 of the plan: over ℝ,
for functionals on lists of arbitrary reals, the axioms of `StrategicFleetAxioms.lean` imply the
form.  No named hypothesis is needed, since Q1 is a theorem (`quasiArithRepSeq_holds`).

* **Sum form** (`fleetSumForm_of_axioms`): (sP1a), the monotonicity part of (sP2a), (sP3a),
  (sP4b), (sP5n) and (sP8) give `Φ = κ · fleet ξ` with `κ, ξ > 0`, the aggregate (5) of the note.
* **Mean form** (`fleetMeanForm_of_axioms`): (sP1b), the monotonicity part of (sP2a), (sP3a),
  (sP5n), one of (sP6a) and (sP7a), and (sP8) give `Φ = κ · fleetMean ξ`.

**The proof.**  `StrategicFleetShift.lean` gives `Φ [x] = κ x`, the shift law
`Φ (l + d) = Φ l + κ d` and the continuity of `Φ`.  In the sum form a list is compared with a single
robot behind which robots of very large steerability stand ((sP4b)), in the mean form with a
constant list ((sP1b)).  On the lists with values at least 0 the analytic theorems of the level P
apply (`pRound_logSum`, `pRound_logMean`), and the shift law carries the form to all reals.
-/

namespace SafeAgents

namespace Steerability

open Set

variable {Φ : List ℝ → ℝ}

/-! ### The functional on multisets -/

/-- the functional read on multisets, with (sP1a).

* `Φ`: the fleet functional (implicit)
* `h1`: (sP1a) on all reals
* `l`: the list

The result is `Φ (l : Multiset ℝ).toList = Φ l`. -/
theorem AxiomSP1a.toList (h1 : AxiomSP1a univ Φ) (l : List ℝ) :
    Φ (l : Multiset ℝ).toList = Φ l :=
  h1 _ _ (valuesIn_univ _) (Multiset.coe_eq_coe.1 (Multiset.coe_toList _))

/-- the hypotheses of `pRound_logSum` and `pRound_logMean` that both theorems share, for the
functional read on multisets.

* `Φ`: the fleet functional (implicit)
* `h1`: (sP1a) on all reals
* `h2`: the monotonicity part of (sP2a) on all reals
* `h3`: (sP3a) on all reals
* `κ`: the factor (implicit)
* `hκ`: `0 < κ`
* `hsh`: the shift law `Φ (l + d) = Φ l + κ d`

The result is that `m ↦ Φ m.toList` is strictly increasing in each entry, continuous at every
non-empty profile in the sense of `NearProfile`, and that the order of two profiles of one size
with a common entry does not depend on that entry. -/
theorem multiset_hyps (h1 : AxiomSP1a univ Φ) (h2 : SPIncreasing univ Φ) (h3 : AxiomSP3a univ Φ)
    {κ : ℝ} (hκ : 0 < κ)
    (hsh : ∀ l : List ℝ, l ≠ [] → ∀ d : ℝ, Φ (l.map (· + d)) = Φ l + κ * d) :
    (∀ (r : Multiset ℝ) (x y : ℝ), x < y → Φ (x ::ₘ r).toList < Φ (y ::ₘ r).toList) ∧
    (∀ m : Multiset ℝ, m ≠ 0 → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ m' : Multiset ℝ, NearProfile δ m m' → |Φ m'.toList - Φ m.toList| < ε) ∧
    (∀ (r₁ r₂ : Multiset ℝ) (z z' : ℝ), Multiset.card r₁ = Multiset.card r₂ →
      (Φ (z ::ₘ r₁).toList < Φ (z ::ₘ r₂).toList
        ↔ Φ (z' ::ₘ r₁).toList < Φ (z' ::ₘ r₂).toList)) := by
  refine ⟨fun r x y hxy => ?_, fun m hm ε hε => ?_, fun r₁ r₂ z z' hc => ?_⟩
  · obtain ⟨l, rfl⟩ := Quot.exists_rep r
    change Φ (x ::ₘ (l : Multiset ℝ)).toList < Φ (y ::ₘ (l : Multiset ℝ)).toList
    rw [Multiset.cons_coe, Multiset.cons_coe, h1.toList, h1.toList]
    exact h2 [] l x y (valuesIn_univ _) (valuesIn_univ _) (mem_univ _) (mem_univ _) hxy
  · refine ⟨ε / (2 * κ), by positivity, ?_⟩
    rintro m' ⟨xs, ys, rfl, rfl, hn⟩
    rw [h1.toList, h1.toList]
    refine (abs_sub_le_of_nearList h2 hsh (fun e => hm (by rw [e]; rfl)) hn).trans_lt ?_
    rw [show κ * (ε / (2 * κ)) = ε / 2 by field_simp]
    exact half_lt_self hε
  · obtain ⟨l₁, rfl⟩ := Quot.exists_rep r₁
    obtain ⟨l₂, rfl⟩ := Quot.exists_rep r₂
    change Φ (z ::ₘ (l₁ : Multiset ℝ)).toList < Φ (z ::ₘ (l₂ : Multiset ℝ)).toList
      ↔ Φ (z' ::ₘ (l₁ : Multiset ℝ)).toList < Φ (z' ::ₘ (l₂ : Multiset ℝ)).toList
    simp only [Multiset.cons_coe, h1.toList]
    exact h3 [] l₁ [] l₂ z z' rfl hc (valuesIn_univ _) (valuesIn_univ _) (valuesIn_univ _)
      (valuesIn_univ _) (mem_univ _) (mem_univ _)

/-! ### The two theorems -/

/-- **The axioms imply the sum form** (necessity in the sense of decision 15; the note's equation
(5) and Observation 1): a fleet functional on lists of arbitrary reals with (sP1a), the
monotonicity part of (sP2a), (sP3a), (sP4b), (sP5n) and (sP8) is a positive multiple of F.  Not
used, since they follow: the continuity part of (sP2a), (sP6a) and (sP7a).  Status [proved in Lean,
standard axioms only].

* `Φ`: the fleet functional (implicit)
* `h1`: (sP1a), anonymity
* `h2`: the monotonicity part of (sP2a)
* `h3`: (sP3a), independence
* `h4`: (sP4b), a robot with `S_r → ∞` does not matter
* `h5`: (sP5n), ordinal delay invariance for fleets of one size
* `h8`: (sP8), additivity for a single robot

The result is `FleetSumForm univ Φ`: there are `κ, ξ > 0` with `Φ l = κ · fleet ξ l` for every
non-empty list `l` of reals. -/
theorem fleetSumForm_of_axioms (h1 : AxiomSP1a univ Φ) (h2 : SPIncreasing univ Φ)
    (h3 : AxiomSP3a univ Φ) (h4 : AxiomSP4b univ Φ) (h5 : AxiomSP5n univ Φ)
    (h8 : AxiomSP8 univ Φ) : FleetSumForm univ Φ := by
  obtain ⟨κ, hκ, hone⟩ := sP8_linear h2 h8
  have hsh : ∀ l : List ℝ, l ≠ [] → ∀ d : ℝ, Φ (l.map (· + d)) = Φ l + κ * d := by
    refine shift_of_compare h5 fun n hn v d ε hε => ?_
    obtain ⟨Z, hZ, h₁, h₂⟩ := sP4b_exists_tail h4 (List.cons_ne_nil (v / κ) []) d (n - 1) ε hε
    rw [hone, mul_div_cancel₀ _ hκ.ne'] at h₁
    rw [List.map_singleton, hone, mul_add, mul_div_cancel₀ _ hκ.ne'] at h₂
    exact ⟨[v / κ] ++ Z, by simp [hZ]; omega, h₁, h₂⟩
  obtain ⟨hmono, hcont, hind⟩ := multiset_hyps h1 h2 h3 hκ hsh
  obtain ⟨κ', ξ, hκ', hξ, hform⟩ := pRound_logSum (Φ := fun m => Φ m.toList)
    quasiArithRepSeq_holds (fun r x y _ _ hxy => hmono r x y hxy)
    (fun m hm _ ε hε => by
      obtain ⟨δ, hδ, H⟩ := hcont m hm ε hε
      exact ⟨δ, hδ, fun m' _ _ hn => H m' hn⟩)
    (fun r₁ r₂ z z' hc _ _ _ _ => hind r₁ r₂ z z' hc) one_pos
    (fun m m' k hm _ _ hc _ => by
      obtain ⟨l, rfl⟩ := Quot.exists_rep m
      obtain ⟨l', rfl⟩ := Quot.exists_rep m'
      change Φ (Multiset.map (· + 1 * Real.logb 2 k) (l : Multiset ℝ)).toList
          - Φ (l : Multiset ℝ).toList
        = Φ (Multiset.map (· + 1 * Real.logb 2 k) (l' : Multiset ℝ)).toList
          - Φ (l' : Multiset ℝ).toList
      have hl : l ≠ [] := fun e => hm (by rw [e]; rfl)
      have hl' : l' ≠ [] := fun e => hl (List.length_eq_zero_iff.1 (by
        rw [show l.length = l'.length from hc, e]; rfl))
      rw [Multiset.map_coe, Multiset.map_coe, h1.toList, h1.toList, h1.toList, h1.toList,
        hsh l hl, hsh l' hl']
      ring)
    (fun m hm _ ε hε => by
      obtain ⟨l, rfl⟩ := Quot.exists_rep m
      obtain ⟨B, hB⟩ := h4 l (fun e => hm (by rw [e]; rfl)) (valuesIn_univ _) ε hε
      refine ⟨B, fun k _ hk => ?_⟩
      have e := hB _ (mem_univ _) hk
      rwa [h1 _ _ (valuesIn_univ _) (List.perm_append_singleton _ l), ← h1.toList l,
        ← h1.toList (_ :: l), ← Multiset.cons_coe] at e)
    hκ (fun x _ => by rw [Multiset.toList_singleton]; exact hone x)
  have hκξ : κ' * ξ = κ := by
    have := hform {1} (Multiset.singleton_ne_zero 1) (fun x hx => by
      rw [Multiset.mem_singleton.1 hx]; exact zero_le_one)
    rw [Multiset.toList_singleton, hone, Multiset.map_singleton, Multiset.sum_singleton,
      Real.logb_rpow two_pos (by norm_num)] at this
    linarith
  refine ⟨κ, ξ, hκ, hξ, fun l hl _ => ?_⟩
  have e := form_of_nonneg hsh (fun _ => 1) (fun _ _ => one_pos) hκξ (fun l hl hp => by
    have := hform (l : Multiset ℝ) (by simpa using hl) (by simpa using hp)
    rw [h1.toList, Multiset.map_coe, Multiset.sum_coe] at this
    rw [div_one, this]) l hl
  rw [e, div_one, fleet, ← hκξ]
  simp only [neg_mul]
  field_simp

/-- **The axioms imply the mean form** (necessity in the sense of decision 15; renames
`FirstTheoremPRoundMeanNonneg`): a fleet functional on lists of arbitrary reals with (sP1b), the
monotonicity part of (sP2a), (sP3a), (sP5n), one of (sP6a) and (sP7a), and (sP8) is a positive
multiple of `fleetMean ξ`.  Status [proved in Lean, standard axioms only].

* `Φ`: the fleet functional (implicit)
* `h1`: (sP1b), only relative frequencies matter
* `h2`: the monotonicity part of (sP2a)
* `h3`: (sP3a), independence
* `h5`: (sP5n), ordinal delay invariance for fleets of one size
* `h67`: (sP6a), inequality aversion, or (sP7a), limited trade-off
* `h8`: (sP8), additivity for a single robot

The result is `FleetMeanForm univ Φ`: there are `κ, ξ > 0` with `Φ l = κ · fleetMean ξ l` for
every non-empty list `l` of reals. -/
theorem fleetMeanForm_of_axioms (h1 : AxiomSP1b univ Φ) (h2 : SPIncreasing univ Φ)
    (h3 : AxiomSP3a univ Φ) (h5 : AxiomSP5n univ Φ) (h67 : AxiomSP6a univ Φ ∨ AxiomSP7a univ Φ)
    (h8 : AxiomSP8 univ Φ) : FleetMeanForm univ Φ := by
  obtain ⟨κ, hκ, hone⟩ := sP8_linear h2 h8
  have hrep : ∀ n : ℕ, 0 < n → ∀ u : ℝ, Φ (List.replicate n u) = κ * u := by
    intro n hn u
    rw [← hone u]
    refine h1 _ _ (by simpa using hn.ne') (List.cons_ne_nil _ _) (valuesIn_univ _)
      (valuesIn_univ _) ?_
    rw [List.length_singleton, one_smul, List.length_replicate, Multiset.coe_replicate,
      Multiset.coe_singleton, Multiset.nsmul_singleton]
  have hsh : ∀ l : List ℝ, l ≠ [] → ∀ d : ℝ, Φ (l.map (· + d)) = Φ l + κ * d := by
    refine shift_of_compare h5 fun n hn v d ε hε =>
      ⟨List.replicate n (v / κ), List.length_replicate, ?_, ?_⟩
    · rw [hrep n hn, mul_div_cancel₀ _ hκ.ne', sub_self, abs_zero]; exact hε
    · rw [List.map_replicate, hrep n hn, mul_add, mul_div_cancel₀ _ hκ.ne', sub_self, abs_zero]
      exact hε
  have h1a := h1.sP1a
  obtain ⟨hmono, hcont, hind⟩ := multiset_hyps h1a h2 h3 hκ hsh
  have hcoe : ∀ (x y : ℝ) (l : List ℝ), Φ (x ::ₘ y ::ₘ (l : Multiset ℝ)).toList = Φ (x :: y :: l) :=
    fun x y l => by rw [Multiset.cons_coe, Multiset.cons_coe, h1a.toList]
  obtain ⟨κ', ξ, hκ', hξ, hform⟩ := pRound_logMean (Φ := fun m => Φ m.toList)
    quasiArithRepSeq_holds (fun r x y _ _ hxy => hmono r x y hxy)
    (fun m hm _ ε hε => by
      obtain ⟨δ, hδ, H⟩ := hcont m hm ε hε
      exact ⟨δ, hδ, fun m' _ _ hn => H m' hn⟩)
    (fun r₁ r₂ z z' hc _ _ _ _ => hind r₁ r₂ z z' hc) one_pos
    (fun m m' k hc _ _ _ he => by
      obtain ⟨l, rfl⟩ := Quot.exists_rep m
      obtain ⟨l', rfl⟩ := Quot.exists_rep m'
      change Φ (Multiset.map (· + 1 * Real.logb 2 k) (l : Multiset ℝ)).toList
        = Φ (Multiset.map (· + 1 * Real.logb 2 k) (l' : Multiset ℝ)).toList
      change Φ (l : Multiset ℝ).toList = Φ (l' : Multiset ℝ).toList at he
      have hc : l.length = l'.length := hc
      rw [Multiset.map_coe, Multiset.map_coe, h1a.toList, h1a.toList]
      rw [h1a.toList, h1a.toList] at he
      rcases eq_or_ne l [] with rfl | hl
      · rw [List.length_eq_zero_iff.1 hc.symm]
      · have hl' : l' ≠ [] := fun e => hl (List.length_eq_zero_iff.1 (by rw [hc, e]; rfl))
        rw [hsh l hl, hsh l' hl', he])
    (by
      rcases h67 with h6 | ⟨x₁, -, x₂, -, h12, h7⟩
      · refine Or.inl fun r x y δ _ _ _ hδ hle => ?_
        obtain ⟨l, rfl⟩ := Quot.exists_rep r
        change Φ (x ::ₘ y ::ₘ (l : Multiset ℝ)).toList
          < Φ ((x - δ) ::ₘ (y + δ) ::ₘ (l : Multiset ℝ)).toList
        rw [hcoe, hcoe]
        exact h6 _ _ (valuesIn_univ _) (valuesIn_univ _)
          ⟨1, 0, δ, by simp, by simp, hδ, by simpa using hle, by simp⟩
      · refine Or.inr ⟨x₁ + |x₁|, x₂ + |x₁|, by linarith [neg_abs_le x₁], by linarith,
          fun x₃ r _ hx₃ hlt => ?_⟩
        obtain ⟨l, rfl⟩ := Quot.exists_rep r
        change Φ ((x₂ + |x₁|) ::ₘ (x₂ + |x₁|) ::ₘ (l : Multiset ℝ)).toList
          < Φ ((x₁ + |x₁|) ::ₘ x₃ ::ₘ (l : Multiset ℝ)).toList at hlt
        rw [hcoe, hcoe] at hlt
        have e₁ := hsh ((x₂ + |x₁|) :: (x₂ + |x₁|) :: l) (List.cons_ne_nil _ _) (-|x₁|)
        have e₂ := hsh ((x₁ + |x₁|) :: x₃ :: l) (List.cons_ne_nil _ _) (-|x₁|)
        simp only [List.map_cons, add_neg_cancel_right] at e₁ e₂
        refine h7 (x₃ + -|x₁|) (mem_univ _) (by linarith)
          (x₂ :: x₂ :: l.map (· + -|x₁|)) 0 1 (valuesIn_univ _) (by simp) (by simp) (by simp)
          (by simp) (by simp) ?_
        simp only [List.set_cons_zero, List.set_cons_succ]
        rw [e₁, e₂]
        linarith)
    (fun m hm _ k hk => by
      refine h1 _ _ (fun e => ?_) (fun e => hm (Multiset.toList_eq_nil.1 e)) (valuesIn_univ _)
        (valuesIn_univ _) ?_
      · have := congrArg List.length e
        rw [Multiset.length_toList, Multiset.card_nsmul, List.length_nil] at this
        rcases Nat.mul_eq_zero.1 this with h | h
        · omega
        · exact hm (Multiset.card_eq_zero.1 h)
      · rw [Multiset.coe_toList, Multiset.coe_toList, Multiset.length_toList,
          Multiset.length_toList, Multiset.card_nsmul, smul_smul, mul_comm])
    hκ (fun x _ => by rw [Multiset.toList_singleton]; exact hone x)
  have hκξ : κ' * ξ = κ := by
    have := hform {1} (Multiset.singleton_ne_zero 1) (fun x hx => by
      rw [Multiset.mem_singleton.1 hx]; exact zero_le_one)
    rw [Multiset.toList_singleton, hone, Multiset.map_singleton, Multiset.sum_singleton,
      Multiset.card_singleton, Nat.cast_one, div_one,
      Real.logb_rpow two_pos (by norm_num)] at this
    linarith
  refine ⟨κ, ξ, hκ, hξ, fun l hl _ => ?_⟩
  have e := form_of_nonneg hsh (fun n => (n : ℝ)) (fun n hn => by exact_mod_cast hn) hκξ
    (fun l hl hp => by
      have := hform (l : Multiset ℝ) (by simpa using hl) (by simpa using hp)
      rwa [h1a.toList, Multiset.map_coe, Multiset.sum_coe, Multiset.coe_card] at this) l hl
  rw [e, fleetMean, ← hκξ]
  simp only [neg_mul]
  field_simp

end Steerability

end SafeAgents
