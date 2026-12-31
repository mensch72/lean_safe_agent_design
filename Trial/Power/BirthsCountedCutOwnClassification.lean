import Trial.Power.BirthsCountedDivisorClassification

/-!
# Exact `CutOwn` classification for one positive player

On a three-state chain, the own-values cut axiom forces a two-by-two minor of
the divisor to vanish.  Using every such chain shows that all rows of a
positive divisor are proportional, hence that the divisor is separated.
Conversely, separated divisors satisfy `CutOwn` by the existing general
theorem.  The construction uses a zero first wait and a second wait `log 2`,
so every recursion coefficient is rational.
-/

namespace SafeAgents.CountedTime.CutOwnClassification

open WholeLow Births Relation
open SafeAgents.CountedTime.DivisorClassification

variable {S : Type}

/-- One player with effective weight one, independent of the evaluation. -/
def unitWeightS (S : Type) : S → Unit → S → ℝ := fun _ _ _ => 1

/-- The power profile whose powerlessness is a prescribed positive function. -/
noncomputable def baseProfile (a : S → ℝ) : Unit → S → ℝ :=
  fun _ s => levelL 1 (a s)

/-- A deterministic chain `r → t → u`, with `u` and all other states at the
edge.  The first wait is zero and the second is `log 2`. -/
noncomputable def tripleFlow (r t u : S) (hrt : r ≠ t) (hru : r ≠ u)
    (htu : t ≠ u) : Flow S := by
  classical
  exact
    { next := fun s =>
        if s = r then Meas.pure (0, t)
        else if s = t then Meas.pure (Real.log 2, u)
        else 0
      edge := fun s => s ≠ r ∧ s ≠ t
      rank := fun s => if s = r then 2 else if s = t then 1 else 0
      prob := by
        intro s hs
        by_cases hsr : s = r
        · subst s
          simpa using (Meas.isProb_pure (0, t) :
            Meas.IsProb (Meas.pure (0, t) : Meas ℝ (ℝ × S)))
        · by_cases hst : s = t
          · subst s
            simpa [hsr] using (Meas.isProb_pure (Real.log 2, u) :
              Meas.IsProb (Meas.pure (Real.log 2, u) : Meas ℝ (ℝ × S)))
          · exact (hs ⟨hsr, hst⟩).elim
      wait_nonneg := by
        intro s hs m hm
        by_cases hsr : s = r
        · subst s
          have hm' : m = (0, t) := eq_of_mem_support_pure (by simpa using hm)
          rw [hm']
        · by_cases hst : s = t
          · subst s
            have hm' : m = (Real.log 2, u) :=
              eq_of_mem_support_pure (by simpa [hsr] using hm)
            rw [hm']
            exact Real.log_nonneg (by norm_num)
          · exact (hs ⟨hsr, hst⟩).elim
      lower := by
        intro s hs m hm
        by_cases hsr : s = r
        · subst s
          have hm' : m = (0, t) := eq_of_mem_support_pure (by simpa using hm)
          rw [hm']
          simp [hrt, Ne.symm hrt]
        · by_cases hst : s = t
          · subst s
            have hm' : m = (Real.log 2, u) :=
              eq_of_mem_support_pure (by simpa [hsr] using hm)
            rw [hm']
            simp [hrt, hru, htu, Ne.symm hrt, Ne.symm hru, Ne.symm htu]
          · exact (hs ⟨hsr, hst⟩).elim }

theorem tripleFlow_not_edge_r (r t u : S) (hrt : r ≠ t) (hru : r ≠ u)
    (htu : t ≠ u) : ¬ (tripleFlow r t u hrt hru htu).edge r := by
  simp [tripleFlow]

theorem tripleFlow_not_edge_t (r t u : S) (hrt : r ≠ t) (hru : r ≠ u)
    (htu : t ≠ u) : ¬ (tripleFlow r t u hrt hru htu).edge t := by
  simp [tripleFlow]

theorem tripleFlow_edge_u (r t u : S) (hrt : r ≠ t) (hru : r ≠ u)
    (htu : t ≠ u) : (tripleFlow r t u hrt hru htu).edge u := by
  exact ⟨Ne.symm hru, Ne.symm htu⟩

theorem tripleFlow_next_r (r t u : S) (hrt : r ≠ t) (hru : r ≠ u)
    (htu : t ≠ u) :
    (tripleFlow r t u hrt hru htu).next r = Meas.pure (0, t) := by
  classical
  simp [tripleFlow]

theorem tripleFlow_next_t (r t u : S) (hrt : r ≠ t) (hru : r ≠ u)
    (htu : t ≠ u) :
    (tripleFlow r t u hrt hru htu).next t = Meas.pure (Real.log 2, u) := by
  classical
  simp [tripleFlow, Ne.symm hrt]

theorem tripleFlow_moves_r (r t u : S) (hrt : r ≠ t) (hru : r ≠ u)
    (htu : t ≠ u) : (tripleFlow r t u hrt hru htu).Moves r t := by
  refine ⟨tripleFlow_not_edge_r r t u hrt hru htu, 0, ?_⟩
  rw [tripleFlow_next_r]
  rw [Finsupp.mem_support_iff]
  simp [Meas.pure]

theorem tripleFlow_moves_t (r t u : S) (hrt : r ≠ t) (hru : r ≠ u)
    (htu : t ≠ u) : (tripleFlow r t u hrt hru htu).Moves t u := by
  refine ⟨tripleFlow_not_edge_t r t u hrt hru htu, Real.log 2, ?_⟩
  rw [tripleFlow_next_t]
  rw [Finsupp.mem_support_iff]
  simp [Meas.pure]

theorem eq_t_of_tripleFlow_moves_r {r t u v : S} {hrt : r ≠ t} {hru : r ≠ u}
    {htu : t ≠ u} (hv : (tripleFlow r t u hrt hru htu).Moves r v) : v = t := by
  obtain ⟨-, d, hd⟩ := hv
  rw [tripleFlow_next_r] at hd
  exact congrArg Prod.snd (eq_of_mem_support_pure hd)

theorem eq_u_of_tripleFlow_moves_t {r t u v : S} {hrt : r ≠ t} {hru : r ≠ u}
    {htu : t ≠ u} (hv : (tripleFlow r t u hrt hru htu).Moves t v) : v = u := by
  obtain ⟨-, d, hd⟩ := hv
  rw [tripleFlow_next_t] at hd
  exact congrArg Prod.snd (eq_of_mem_support_pure hd)

/-- The discount at rate one after a wait `log 2` is one half. -/
theorem expFactor_one_log_two : expFactor 1 (Real.log 2) = 1 / 2 := by
  rw [expFactor]
  norm_num only [one_mul]
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- The middle value on the chain, with all parameters equal to one. -/
theorem longLow_tripleFlow_t (r t u : S) (hrt : r ≠ t) (hru : r ≠ u)
    (htu : t ≠ u) (y : S → ℝ) :
    longLow (tripleFlow r t u hrt hru htu) onePar y t =
      (1 / 2 : ℝ) * y t + (1 / 2 : ℝ) * y u := by
  rw [longLow_step (tripleFlow_not_edge_t r t u hrt hru htu), tripleFlow_next_t,
    Meas.expect_pure, longLow_edge (tripleFlow_edge_u r t u hrt hru htu)]
  norm_num [onePar, expFactor_one_log_two]

/-- The root value on the chain.  The zero first wait removes the root's own
present value from the recursion. -/
theorem longLow_tripleFlow_r (r t u : S) (hrt : r ≠ t) (hru : r ≠ u)
    (htu : t ≠ u) (y : S → ℝ) :
    longLow (tripleFlow r t u hrt hru htu) onePar y r =
      (1 / 2 : ℝ) * y t + (1 / 2 : ℝ) * y u := by
  rw [longLow_step (tripleFlow_not_edge_r r t u hrt hru htu), tripleFlow_next_r,
    Meas.expect_pure, longLow_tripleFlow_t r t u hrt hru htu]
  norm_num [onePar, expFactor_zero]

/-- Counted sum for a profile prescribed by its positive powerlessness. -/
theorem countedSum_unitWeightS_baseProfile (n : S → S → ℝ) {a : S → ℝ}
    (ha : ∀ s, 0 < a s) (s u : S) :
    countedSum onePar.ξ (unitWeightS S) n (baseProfile a) s u = a u / n s u := by
  simp [countedSum, unitWeightS, baseProfile, onePar,
    lowOf_levelL one_ne_zero (ha u)]

/-- Present lack for a profile prescribed by its positive powerlessness;
`onePar` makes the outer exponent one. -/
theorem present_unitWeightS_baseProfile (n : S → S → ℝ) {a : S → ℝ}
    (ha : ∀ s, 0 < a s) (s u : S) :
    present onePar.ξ onePar.η (unitWeightS S) n (baseProfile a) s u = a u / n s u := by
  rw [present, countedSum_unitWeightS_baseProfile n ha]
  norm_num [onePar]

/-- Own value at the middle state, explicitly in terms of the divisor. -/
theorem lowAt_tripleFlow_t (r t u : S) (hrt : r ≠ t) (hru : r ≠ u)
    (htu : t ≠ u) (n : S → S → ℝ) {a : S → ℝ} (ha : ∀ s, 0 < a s) :
    lowAt (tripleFlow r t u hrt hru htu) onePar (unitWeightS S) n (baseProfile a) t =
      (1 / 2 : ℝ) * (a t / n t t) + (1 / 2 : ℝ) * (a u / n t u) := by
  unfold lowAt lowFrom
  rw [longLow_tripleFlow_t]
  rw [present_unitWeightS_baseProfile n ha, present_unitWeightS_baseProfile n ha]

/-- Own value at the root, explicitly in terms of the divisor. -/
theorem lowAt_tripleFlow_r (r t u : S) (hrt : r ≠ t) (hru : r ≠ u)
    (htu : t ≠ u) (n : S → S → ℝ) {a : S → ℝ} (ha : ∀ s, 0 < a s) :
    lowAt (tripleFlow r t u hrt hru htu) onePar (unitWeightS S) n (baseProfile a) r =
      (1 / 2 : ℝ) * (a t / n r t) + (1 / 2 : ℝ) * (a u / n r u) := by
  unfold lowAt lowFrom
  rw [longLow_tripleFlow_r]
  rw [present_unitWeightS_baseProfile n ha, present_unitWeightS_baseProfile n ha]

/-- `CutOwn` on one three-state chain forces the corresponding two-by-two
minor of the divisor to vanish. -/
theorem cutOwn_tripleFlow_cross {r t u : S} (hrt : r ≠ t) (hru : r ≠ u)
    (htu : t ≠ u) (n : S → S → ℝ) (hn : ∀ s u, 0 < n s u)
    (hcut : CutOwn onePar (unitWeightS S) n) :
    n r t * n t u = n r u * n t t := by
  classical
  let A : ℝ := (n t t)⁻¹
  let B : ℝ := (n t u)⁻¹
  have hA : 0 < A := inv_pos.2 (hn t t)
  have hB : 0 < B := inv_pos.2 (hn t u)
  let a : S → ℝ := fun v => if v = t then B + 1 else 1
  let a' : S → ℝ := fun v => if v = t then 1 else if v = u then A + 1 else 1
  have ha : ∀ v, 0 < a v := by
    intro v
    dsimp [a]
    split_ifs <;> positivity
  have ha' : ∀ v, 0 < a' v := by
    intro v
    dsimp [a']
    split_ifs <;> positivity
  have hcount :
      countedSum onePar.ξ (unitWeightS S) n (baseProfile a) r r =
        countedSum onePar.ξ (unitWeightS S) n (baseProfile a') r r := by
    rw [countedSum_unitWeightS_baseProfile n ha,
      countedSum_unitWeightS_baseProfile n ha']
    simp [a, a', hrt, hru]
  have hnext : ∀ v, (tripleFlow r t u hrt hru htu).Moves r v →
      lowAt (tripleFlow r t u hrt hru htu) onePar (unitWeightS S) n (baseProfile a) v =
        lowAt (tripleFlow r t u hrt hru htu) onePar (unitWeightS S) n (baseProfile a') v := by
    intro v hv
    have hvt : v = t := eq_t_of_tripleFlow_moves_r hv
    subst v
    rw [lowAt_tripleFlow_t r t u hrt hru htu n ha,
      lowAt_tripleFlow_t r t u hrt hru htu n ha']
    simp [a, a', Ne.symm htu]
    dsimp [A, B]
    field_simp [(hn t t).ne', (hn t u).ne'] <;> ring
  have hconcl := hcut (tripleFlow r t u hrt hru htu) (baseProfile a) (baseProfile a') r
    (tripleFlow_not_edge_r r t u hrt hru htu) hcount hnext
  rw [lowAt_tripleFlow_r r t u hrt hru htu n ha,
    lowAt_tripleFlow_r r t u hrt hru htu n ha'] at hconcl
  simp [a, a', Ne.symm htu] at hconcl
  have hrec : B / n r t = A / n r u := by
    linear_combination 2 * hconcl
  dsimp [A, B] at hrec
  field_simp [(hn r t).ne', (hn r u).ne', (hn t t).ne', (hn t u).ne'] at hrec
  linear_combination -hrec

/-- Two chain minors through a third state also force the diagonal minor. -/
theorem diagonal_minor_of_tripleCross {s b v : S} (n : S → S → ℝ)
    (hn : ∀ s u, 0 < n s u)
    (h₁ : n s b * n b v = n s v * n b b)
    (h₂ : n b s * n s v = n b v * n s s) :
    n s s * n b b = n s b * n b s := by
  apply mul_left_cancel₀ (hn b v).ne'
  linear_combination -(n b s) * h₁ - (n b b) * h₂

/-- If every three-state chain minor vanishes, a positive divisor is
separated.  `third` chooses a state distinct from any two distinct states. -/
theorem separatedDivisor_of_tripleCross [Nonempty S] (n : S → S → ℝ)
    (hn : ∀ s u, 0 < n s u) (third : S → S → S)
    (hthird : ∀ a b : S, a ≠ b → third a b ≠ a ∧ third a b ≠ b)
    (hcross : ∀ r t u : S, r ≠ t → r ≠ u → t ≠ u →
      n r t * n t u = n r u * n t t) :
    SeparatedDivisor n := by
  classical
  let b : S := Classical.arbitrary S
  let c : S → ℝ := fun s => n s b / n b b
  let d : S → ℝ := fun u => n b u
  have hc : ∀ s, 0 < c s := fun s => div_pos (hn s b) (hn b b)
  have hd : ∀ u, 0 < d u := fun u => hn b u
  refine ⟨c, d, hc, hd, ?_⟩
  intro s u
  dsimp [c, d]
  by_cases hsb : s = b
  · subst s
    field_simp [(hn b b).ne']
  · by_cases hub : u = b
    · subst u
      field_simp [(hn b b).ne']
    · by_cases hsu : u = s
      · subst u
        let v : S := third s b
        have hv : v ≠ s ∧ v ≠ b := hthird s b hsb
        have h₁ := hcross s b v hsb (Ne.symm hv.1) (Ne.symm hv.2)
        have h₂ := hcross b s v (Ne.symm hsb) (Ne.symm hv.2) (Ne.symm hv.1)
        have hdiag := diagonal_minor_of_tripleCross n hn h₁ h₂
        field_simp [(hn b b).ne']
        linear_combination hdiag
      · have h := hcross s b u hsb (Ne.symm hsu) (Ne.symm hub)
        field_simp [(hn b b).ne']
        linear_combination -h

/-- **Exact `CutOwn` classification for one positive player.**  For `onePar`
and unit evaluation-independent weights, a positive divisor satisfies
`CutOwn` for every flow exactly when it is separated. -/
theorem cutOwn_unitWeightS_iff_separatedDivisor [Nonempty S] (n : S → S → ℝ)
    (hn : ∀ s u, 0 < n s u) (third : S → S → S)
    (hthird : ∀ a b : S, a ≠ b → third a b ≠ a ∧ third a b ≠ b) :
    CutOwn onePar (unitWeightS S) n ↔ SeparatedDivisor n := by
  constructor
  · intro hcut
    apply separatedDivisor_of_tripleCross n hn third hthird
    intro r t u hrt hru htu
    exact cutOwn_tripleFlow_cross hrt hru htu n hn hcut
  · intro hsep
    have hwpos : ∀ s h u, 0 < unitWeightS S s h u := by
      intros
      norm_num [unitWeightS]
    have hw : EvalIndependent (unitWeightS S) := by
      unfold EvalIndependent
      intros
      rfl
    exact (cutOwn_and_sameOrder_of_separated_evalIndependent
      onePar (unitWeightS S) n hwpos hw hsep).1

/-- A positive divisor depending only on the summed situation preserves
`CutOwn`. -/
theorem cutOwn_situationOnlyDivisor [Nonempty S] (d : S → ℝ) (hd : ∀ u, 0 < d u) :
    CutOwn onePar (unitWeightS S) (fun _ u => d u) := by
  have hwpos : ∀ s h u, 0 < unitWeightS S s h u := by
    intros
    norm_num [unitWeightS]
  have hw : EvalIndependent (unitWeightS S) := by
    unfold EvalIndependent
    intros
    rfl
  apply (cutOwn_and_sameOrder_of_separated_evalIndependent onePar (unitWeightS S)
    (fun _ u => d u) hwpos hw ?_).1
  exact ⟨fun _ => 1, d, fun _ => one_pos, hd, fun _ _ => (one_mul _).symm⟩

/-- A positive divisor depending only on the evaluation preserves `CutOwn`. -/
theorem cutOwn_evaluationOnlyDivisor [Nonempty S] (c : S → ℝ) (hc : ∀ s, 0 < c s) :
    CutOwn onePar (unitWeightS S) (fun s _ => c s) := by
  have hwpos : ∀ s h u, 0 < unitWeightS S s h u := by
    intros
    norm_num [unitWeightS]
  have hw : EvalIndependent (unitWeightS S) := by
    unfold EvalIndependent
    intros
    rfl
  apply (cutOwn_and_sameOrder_of_separated_evalIndependent onePar (unitWeightS S)
    (fun s _ => c s) hwpos hw ?_).1
  exact ⟨c, fun _ => 1, hc, fun _ => one_pos, fun _ _ => (mul_one _).symm⟩

/-- A third four-state situation for every ordered pair of distinct states. -/
def fourThird : Four → Four → Four
  | .before, .before => .now
  | .before, .now => .left
  | .before, .left => .now
  | .before, .right => .now
  | .now, .before => .left
  | .now, .now => .before
  | .now, .left => .before
  | .now, .right => .before
  | .left, .before => .now
  | .left, .now => .before
  | .left, .left => .before
  | .left, .right => .before
  | .right, .before => .now
  | .right, .now => .before
  | .right, .left => .before
  | .right, .right => .before

theorem fourThird_ne (a b : Four) (hab : a ≠ b) :
    fourThird a b ≠ a ∧ fourThird a b ≠ b := by
  cases a <;> cases b <;> simp_all [fourThird]

/-- The exact classification on the four situations used by the existing
counterexamples. -/
theorem cutOwn_unitWeight_four_iff_separatedDivisor (n : Four → Four → ℝ)
    (hn : ∀ s u, 0 < n s u) :
    CutOwn onePar unitWeight n ↔ SeparatedDivisor n := by
  letI : Nonempty Four := ⟨.before⟩
  change CutOwn onePar (unitWeightS Four) n ↔ SeparatedDivisor n
  exact cutOwn_unitWeightS_iff_separatedDivisor n hn fourThird fourThird_ne

/-- **The diagonal example separates the two over-time axioms.**  Changing a
single diagonal entry preserves `SameOrder`, but destroys `CutOwn`. -/
theorem not_cutOwn_diagonalDivisor : ¬ CutOwn onePar unitWeight diagonalDivisor := by
  intro hcut
  exact diagonalDivisor_not_separated
    ((cutOwn_unitWeight_four_iff_separatedDivisor diagonalDivisor diagonalDivisor_pos).1 hcut)

theorem sameOrder_but_not_cutOwn_diagonalDivisor :
    SameOrder onePar unitWeight diagonalDivisor ∧ ¬ CutOwn onePar unitWeight diagonalDivisor := by
  refine ⟨sameOrder_diagonalDivisor_evalIndependent unitWeight
    unitWeight_pos_and_evalIndependent.1 unitWeight_pos_and_evalIndependent.2, ?_⟩
  exact not_cutOwn_diagonalDivisor

end SafeAgents.CountedTime.CutOwnClassification
