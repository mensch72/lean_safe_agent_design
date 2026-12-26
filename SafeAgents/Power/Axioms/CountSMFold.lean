import SafeAgents.Power.Axioms.CountDuration

/-!
# Step G3 on models: the fold of a rule that reads the state

Technical devices of the step G3 of `notes/phase-a-g-semimarkov.md`, Section 5.3, read on models
(the counts are in `SafeAgents/Power/CountSMCounts.lean`). Nothing here carries a meaning of its
own.

* **The fold** `RoundModel.stateFold` and its value `RoundModel.stateVal`: as
  `RoundModel.treeFold` and `RoundModel.treeVal`, with a rule that also reads the state (its
  wait, in the use). `stateVal_eq` is the recursion over the successors; `stateVal_unique`: a
  function on the states that meets the recursion is the value.
* **The rules with a wait, without side conditions**: `durRule_one_eq_n2Rule` (a rule with
  `c(1) = 1` and `δ(1) = a^ζ` is N2 at the wait 1, for pairs with probabilities at least 0),
  `dtRule_split_all` and `dtRule_zero_all` (the split of a wait and (R0) for D-t at every
  multiset of pairs), `dt_delta_mono` (the discount of D-t is monotone or antitone).

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Set

namespace RoundModel

/- `n`: the number of humans; `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans'
actions and the goal labels. -/
variable {n : ℕ} {St Ar Ah Γ : Type}

/-- **The fold of a rule that reads the state**, with fuel: with no fuel the rule of the state
at no successor; with fuel `k + 1` the rule of the state at the multiset of the pairs
`(q_h(s, c), fold with fuel k at c)` over the successors `c` of `s` (`treeFold` with a rule that
depends on the state).

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `f`: the rule, from the state and the multiset of pairs (probability, value)
* the fuel and the state

The result is a real number. -/
noncomputable def stateFold (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (h : Fin n) (f : St → Multiset (ℝ × ℝ) → ℝ) : ℕ → St → ℝ
  | 0, s => f s 0
  | k + 1, s =>
    f s ((M.children s).val.map fun c => (M.aimProb πr h s c, stateFold M πr h f k c))

/-- **The value of a rule that reads the state**: `stateFold` with the rank of the state as
fuel.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `f`: the rule
* `s`: the state

The result is `M.stateFold πr h f (M.rank s) s`. -/
noncomputable def stateVal (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (h : Fin n) (f : St → Multiset (ℝ × ℝ) → ℝ) (s : St) : ℝ :=
  M.stateFold πr h f (M.rank s) s

/-- the fold does not depend on the fuel once the fuel is at least the rank.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `πr`: the robot's policy
* `h`: the human
* `f`: the rule
* `k`, `j`: two fuels
* `s`: the state
* the two hypotheses: `M.rank s ≤ k` and `M.rank s ≤ j`

The result is `M.stateFold πr h f k s = M.stateFold πr h f j s`. -/
theorem stateFold_eq_of_le {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF)
    (πr : St → FinDist ℝ Ar) (h : Fin n) (f : St → Multiset (ℝ × ℝ) → ℝ) :
    ∀ (k j : ℕ) (s : St), M.rank s ≤ k → M.rank s ≤ j →
      M.stateFold πr h f k s = M.stateFold πr h f j s := by
  intro k
  induction k with
  | zero =>
    intro j s hk _
    cases j with
    | zero => rfl
    | succ j => simp [stateFold, children_eq_empty_of_rank hM (Nat.le_zero.1 hk)]
  | succ k ih =>
    intro j s hk hj
    cases j with
    | zero => simp [stateFold, children_eq_empty_of_rank hM (Nat.le_zero.1 hj)]
    | succ j =>
      simp only [stateFold]
      congr 1
      refine Multiset.map_congr rfl fun c hc => ?_
      have := rank_lt_of_isChild hM (mem_children.1 hc)
      rw [ih j c (by omega) (by omega)]

/-- **The recursion of a rule that reads the state**: the value at `s` is the rule of `s` at the
multiset of the pairs `(q_h(s, c), value at c)` over the successors `c` of `s`.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `πr`: the robot's policy
* `h`: the human
* `f`: the rule
* `s`: the state

The result is `M.stateVal πr h f s = f s m`, with `m` the multiset of the pairs
`(M.aimProb πr h s c, M.stateVal πr h f c)`. -/
theorem stateVal_eq {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF)
    (πr : St → FinDist ℝ Ar) (h : Fin n) (f : St → Multiset (ℝ × ℝ) → ℝ) (s : St) :
    M.stateVal πr h f s =
      f s ((M.children s).val.map fun c => (M.aimProb πr h s c, M.stateVal πr h f c)) := by
  unfold stateVal
  rcases hr : M.rank s with _ | k
  · simp [stateFold, children_eq_empty_of_rank hM hr]
  · simp only [stateFold]
    congr 1
    refine Multiset.map_congr rfl fun c hc => ?_
    have := rank_lt_of_isChild hM (mem_children.1 hc)
    rw [stateFold_eq_of_le hM πr h f k (M.rank c) c (by omega) le_rfl]

/-- **A function that meets the recursion is the value**: the recursion over the successors has
one solution, by induction on the rank.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `πr`: the robot's policy
* `h`: the human
* `f`: the rule
* `g`: a function on the states
* `hg`: `g s` is the rule of `s` at the multiset of the pairs `(q_h(s, c), g c)`, for every `s`
* `s`: the state

The result is `g s = M.stateVal πr h f s`. -/
theorem stateVal_unique {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF)
    (πr : St → FinDist ℝ Ar) (h : Fin n) (f : St → Multiset (ℝ × ℝ) → ℝ) (g : St → ℝ)
    (hg : ∀ s, g s = f s ((M.children s).val.map fun c => (M.aimProb πr h s c, g c)))
    (s : St) : g s = M.stateVal πr h f s := by
  have key : ∀ (k : ℕ) (s : St), M.rank s ≤ k → g s = M.stateVal πr h f s := by
    intro k
    induction k with
    | zero =>
      intro s hs
      rw [hg s, stateVal_eq hM πr h f s]
      congr 1
      refine Multiset.map_congr rfl fun c hc => ?_
      have := rank_lt_of_isChild hM (mem_children.1 hc)
      omega
    | succ k ih =>
      intro s hs
      rw [hg s, stateVal_eq hM πr h f s]
      congr 1
      refine Multiset.map_congr rfl fun c hc => ?_
      have := rank_lt_of_isChild hM (mem_children.1 hc)
      rw [ih c (by omega)]
  exact key (M.rank s) s le_rfl

end RoundModel

/-- **A rule with `c(1) = 1` and `δ(1) = a^ζ` is N2 at the wait 1**, at every multiset of pairs
whose probabilities are at least 0 (`AxiomG3Unit` without the bounds on the values).

* `c`, `δ`: the own term and the discount of a wait (implicit)
* `a`, `ζ`: the discount per step and the exponent (implicit)
* `ha`: `0 ≤ a`
* `hc`: `c 1 = 1`
* `hδ`: `δ 1 = a ^ ζ`
* `m`: the multiset of pairs (implicit)
* `hm`: `0 ≤ p.1` for every pair `p` of `m`

The result is `durRule c δ ζ 1 m = n2Rule a ζ m`. -/
theorem durRule_one_eq_n2Rule {c δ : ℝ → ℝ} {a ζ : ℝ} (ha : 0 ≤ a) (hc : c 1 = 1)
    (hδ : δ 1 = a ^ ζ) {m : Multiset (ℝ × ℝ)} (hm : ∀ p ∈ m, 0 ≤ p.1) :
    durRule c δ ζ 1 m = n2Rule a ζ m := by
  simp only [durRule, n2Rule, hc, hδ]
  congr 1
  rw [← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => ?_)
  rw [Real.mul_rpow ha (hm p hp)]
  ring

/-- **D-t meets the split of a wait at every multiset of pairs** (`dtRule_split` without the
side conditions, which its proof does not use), for `a > 0` and `a^ζ ≠ 1`.

* `a`, `ζ`: the discount per step and the exponent (implicit)
* `ha`: `0 < a`
* `hγ`: `a ^ ζ ≠ 1`
* `d₁`, `d₂`: the two parts of the wait
* `m`: the multiset of pairs

The result is `dtRule a ζ (d₁ + d₂) m = dtRule a ζ d₁ ((1, dtRule a ζ d₂ m) ::ₘ 0)`. -/
theorem dtRule_split_all {a ζ : ℝ} (ha : 0 < a) (hγ : a ^ ζ ≠ 1) (d₁ d₂ : ℝ)
    (m : Multiset (ℝ × ℝ)) :
    dtRule a ζ (d₁ + d₂) m = dtRule a ζ d₁ ((1, dtRule a ζ d₂ m) ::ₘ 0) := by
  have h1 : (1 : ℝ) - a ^ ζ ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  simp only [dtRule, durRule, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
    Multiset.sum_zero, Real.one_rpow, add_zero, one_mul]
  rw [mul_add, Real.rpow_add ha]
  field_simp
  ring

/-- **D-t meets (R0) at every count** (`dtRule_zero` without the side condition).

* `a`, `ζ`: the discount per step and the exponent
* `x`: the count of the only successor

The result is `dtRule a ζ 0 ((1, x) ::ₘ 0) = x`. -/
theorem dtRule_zero_all (a ζ x : ℝ) : dtRule a ζ 0 ((1, x) ::ₘ 0) = x := by
  simp [dtRule, durRule]

/-- **The discount of D-t is monotone or antitone in the wait**: `d ↦ a^(ζd)` is monotone for
`a ≥ 1` and antitone for `a ≤ 1`, for `ζ > 0`.

* `a`, `ζ`: the discount per step and the exponent (implicit)
* `ha`: `0 < a`
* `hζ`: `0 < ζ`

The result is that `fun d => a ^ (ζ * d)` is monotone or antitone on `[0, ∞)`. -/
theorem dt_delta_mono {a ζ : ℝ} (ha : 0 < a) (hζ : 0 < ζ) :
    MonotoneOn (fun d : ℝ => a ^ (ζ * d)) (Ici 0) ∨
      AntitoneOn (fun d : ℝ => a ^ (ζ * d)) (Ici 0) := by
  rcases le_total 1 a with h | h
  · exact Or.inl fun x _ y _ hxy =>
      Real.rpow_le_rpow_of_exponent_le h (mul_le_mul_of_nonneg_left hxy hζ.le)
  · exact Or.inr fun x _ y _ hxy =>
      Real.rpow_le_rpow_of_exponent_ge ha h (mul_le_mul_of_nonneg_left hxy hζ.le)

end SafeAgents
