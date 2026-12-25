import Trial.Power.DecisionFormsLaw
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# The forms (a), (b), (c) of question B2 against the axioms (trial; plan task 3.2)

The verdicts on the three forms of `Trial/Power/DecisionFormsLaw.lean`, for `κ = ηρ > 0`,
`β > 0` and at least two actions. The cost of an action is `E 2^(−κL)`, the count-level cost by
which `L` itself weighs an uncertain future.

| axiom | (a) | (b) | (c) |
|---|---|---|---|
| (D1) for the law of `L`: equal laws are treated equally | yes | yes | yes |
| (D1), (D6) for that cost | only for `κ = 1` | yes | yes |
| (D2), (D3), (D4), (D5) on laws | yes | yes | yes |
| (D7) for actions with one successor | yes | yes | yes |
| (D7) for a change of the unit of `L`, `β` measured in it | no | yes | no |
| (D7) for a change of the unit of `L`, `β` a number | no | no | yes |

* The "yes" of the first three rows are `ruleOnLaws_axiomD1_law`, `ruleOnLaws_axiomD1` and
  `ruleOnLaws_powerLaw_axioms`, with `policyFormA_eq`: form (a) meets (D1) and (D6) for its own
  cost `E 2^(−L)` (`policyFormA_axioms`). The rows on (D7) are `policyForms_axiomD7Det`,
  `policyFormB_axiomD7Unit` and `policyFormC_axiomD7Unitless`, and the theorems `…_not_…`.
* **Form (a) can favour the action with the lower long-term power** (`policyFormA_reversal`): for
  `κ ≠ 1` there are two actions `a`, `b` with `E 2^(−κL)` lower after `a`, so with a higher
  long-term power after `a`, of which `b` gets the higher probability. So (a) fails (D6), and
  (D1) (`policyFormA_not_axiomD1`), and it is no rule on the count-level cost
  (`policyFormA_not_ruleOnLaws`).
* So the choice between (b) and (c) is whether `β` carries the unit of `L`; form (a) meets neither
  reading, since it weighs an uncertain successor by `2^(−L)` in whatever unit `L` has.
* The three forms are one rule for `κ = 1` (`policyForms_one`), and (a) and (b) agree wherever
  every action has one successor (`policyFormA_eq_policyFormB_pure`).

**Status**: every verdict is proved in Lean, with the standard axioms only; no `sorry`.
-/

namespace SafeAgents

variable {A : Type}

/-! ### Two laws that the costs order in opposite ways -/

/-- The law of a **fair coin** with the values `x` and `y`: a device for the counterexamples.

* `x`, `y`: the two values

The result is the weighted list with weight 1/2 at `x` and at `y`. -/
noncomputable def coinLaw (x y : ℝ) : FinDist ℝ ℝ := ⟨[(x, 1 / 2), (y, 1 / 2)]⟩

/-- The law of a fair coin is a probability.

* `x`, `y`: the two values

The result is `(coinLaw x y).IsProb`. -/
theorem coinLaw_isProb (x y : ℝ) : (coinLaw x y).IsProb := by
  refine ⟨fun p hp => ?_, ?_⟩
  · simp only [coinLaw, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
  · norm_num [FinDist.mass, coinLaw]

/-- The cost of a fair coin is the mean of the two costs.

* `κ`: the exponent
* `x`, `y`: the two values

The result is `countCost κ (coinLaw x y) = (2^(−κx) + 2^(−κy)) / 2`. -/
theorem countCost_coinLaw (κ x y : ℝ) :
    countCost κ (coinLaw x y) = ((2 : ℝ) ^ (-(κ * x)) + (2 : ℝ) ^ (-(κ * y))) / 2 := by
  simp only [countCost, coinLaw, FinDist.expect, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, smul_eq_mul]
  ring

/-- The two costs of the value `−(log₂ c / κ)` of `L`: `c` with the exponent `κ`, and `c^(1/κ)`
with the exponent 1.

* `κ`: the exponent
* `hκ`: `κ` is positive
* `c`: the cost
* `hc`: `c` is positive

The result: the two equations. -/
theorem two_rpow_logb_div {κ : ℝ} (hκ : 0 < κ) {c : ℝ} (hc : 0 < c) :
    (2 : ℝ) ^ (-(κ * -(Real.logb 2 c / κ))) = c ∧
      (2 : ℝ) ^ (-(1 * -(Real.logb 2 c / κ))) = c ^ κ⁻¹ := by
  refine ⟨by rw [← countCost_pure, countCost_pure_logb hκ hc], ?_⟩
  have e : -(1 * -(Real.logb 2 c / κ)) = Real.logb 2 c * κ⁻¹ := by
    rw [div_eq_mul_inv]
    ring
  rw [e, Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hc]

/-- The power of the mean of 1 and 3 against the mean of the powers.

* `p`: the exponent
* `hp`: `p` is positive

The result: `2^p < (1 + 3^p)/2` for `p > 1`, and the opposite for `p < 1`. -/
theorem two_rpow_mean {p : ℝ} (hp : 0 < p) :
    (1 < p → (2 : ℝ) ^ p < (1 + (3 : ℝ) ^ p) / 2) ∧
      (p < 1 → (1 + (3 : ℝ) ^ p) / 2 < (2 : ℝ) ^ p) := by
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  have h13 : (1 : ℝ) ≠ 3 := by norm_num
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have e : (1 / 2 : ℝ) + 1 / 2 * 3 = 2 := by norm_num
  constructor
  · intro h
    have h' := (strictConvexOn_rpow h).2 (Set.mem_Ici.2 zero_le_one) (Set.mem_Ici.2 h3) h13 hh hh
      (by norm_num)
    simp only [smul_eq_mul, Real.one_rpow, mul_one, e] at h'
    linarith
  · intro h
    have h' := (Real.strictConcaveOn_rpow hp h).2 (Set.mem_Ici.2 zero_le_one) (Set.mem_Ici.2 h3)
      h13 hh hh (by norm_num)
    simp only [smul_eq_mul, Real.one_rpow, mul_one, e] at h'
    linarith

/-- For `κ ≠ 1` two laws of `L` can have the same cost `E 2^(−κL)` and different costs
`E 2^(−L)`: a sure value against a fair coin.

* `κ`: the exponent
* `hκ`: `κ` is positive
* `h1`: `κ` is not 1

The result is such a pair of laws. -/
theorem exists_laws_equal_cost {κ : ℝ} (hκ : 0 < κ) (h1 : κ ≠ 1) :
    ∃ d ∈ succLaws, ∃ d' ∈ succLaws,
      countCost κ d = countCost κ d' ∧ countCost 1 d ≠ countCost 1 d' := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  refine ⟨FinDist.pure (-(Real.logb 2 2 / κ)), FinDist.isProb_pure _,
    coinLaw (-(Real.logb 2 1 / κ)) (-(Real.logb 2 3 / κ)), coinLaw_isProb _ _, ?_, ?_⟩
  · rw [countCost_pure_logb hκ two_pos, countCost_coinLaw, (two_rpow_logb_div hκ one_pos).1,
      (two_rpow_logb_div hκ h3).1]
    norm_num
  · rw [countCost_pure, (two_rpow_logb_div hκ two_pos).2, countCost_coinLaw,
      (two_rpow_logb_div hκ one_pos).2, (two_rpow_logb_div hκ h3).2, Real.one_rpow]
    rcases lt_or_gt_of_ne h1 with h | h
    · exact ((two_rpow_mean (inv_pos.2 hκ)).1 ((one_lt_inv₀ hκ).2 h)).ne
    · exact ((two_rpow_mean (inv_pos.2 hκ)).2 (inv_lt_one_of_one_lt₀ h)).ne'

/-- **The two costs can order two laws in opposite ways**, for `κ ≠ 1`: the same coin against a
sure value a little off the one of equal cost.

* `κ`: the exponent
* `hκ`: `κ` is positive
* `h1`: `κ` is not 1

The result: two laws `d`, `d'` with `E_d 2^(−κL) < E_{d'} 2^(−κL)` and
`E_{d'} 2^(−L) < E_d 2^(−L)`. -/
theorem exists_laws_reversed {κ : ℝ} (hκ : 0 < κ) (h1 : κ ≠ 1) :
    ∃ d ∈ succLaws, ∃ d' ∈ succLaws,
      countCost κ d < countCost κ d' ∧ countCost 1 d' < countCost 1 d := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hp : 0 < κ⁻¹ := inv_pos.2 hκ
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (1 + (3 : ℝ) ^ κ⁻¹) / 2 := ⟨_, rfl⟩
  have hS0 : 0 < S := by
    have := Real.rpow_pos_of_pos h3 κ⁻¹
    rw [hS]
    linarith
  have hM : 0 < S ^ κ := Real.rpow_pos_of_pos hS0 κ
  have hMS : (S ^ κ) ^ κ⁻¹ = S := Real.rpow_rpow_inv hS0.le hκ.ne'
  -- the coin and the sure value of cost `W = (2 + S^κ)/2`
  have hW : 0 < (2 + S ^ κ) / 2 := by linarith
  have c1 : countCost κ (coinLaw (-(Real.logb 2 1 / κ)) (-(Real.logb 2 3 / κ))) = 2 := by
    rw [countCost_coinLaw, (two_rpow_logb_div hκ one_pos).1, (two_rpow_logb_div hκ h3).1]
    norm_num
  have c2 : countCost 1 (coinLaw (-(Real.logb 2 1 / κ)) (-(Real.logb 2 3 / κ))) = S := by
    rw [countCost_coinLaw, (two_rpow_logb_div hκ one_pos).2, (two_rpow_logb_div hκ h3).2,
      Real.one_rpow, hS]
  have p1 := countCost_pure_logb hκ hW
  have p2 : countCost 1 (FinDist.pure (-(Real.logb 2 ((2 + S ^ κ) / 2) / κ))) =
      ((2 + S ^ κ) / 2) ^ κ⁻¹ := by rw [countCost_pure, (two_rpow_logb_div hκ hW).2]
  rcases lt_or_gt_of_ne h1 with h | h
  · have hlt : 2 < S ^ κ := (Real.rpow_lt_rpow_iff two_pos.le hM.le hp).1 (by
      rw [hMS, hS]
      exact (two_rpow_mean hp).1 ((one_lt_inv₀ hκ).2 h))
    refine ⟨_, coinLaw_isProb _ _, _, FinDist.isProb_pure _,
      lt_of_eq_of_lt c1 (lt_of_lt_of_eq ?_ p1.symm),
      lt_of_eq_of_lt p2 (lt_of_lt_of_eq ?_ c2.symm)⟩
    · linarith
    · calc ((2 + S ^ κ) / 2) ^ κ⁻¹ < (S ^ κ) ^ κ⁻¹ :=
            Real.rpow_lt_rpow hW.le (by linarith) hp
        _ = S := hMS
  · have hlt : S ^ κ < 2 := (Real.rpow_lt_rpow_iff hM.le two_pos.le hp).1 (by
      rw [hMS, hS]
      exact (two_rpow_mean hp).2 (inv_lt_one_of_one_lt₀ h))
    refine ⟨_, FinDist.isProb_pure _, _, coinLaw_isProb _ _,
      lt_of_eq_of_lt p1 (lt_of_lt_of_eq ?_ c1.symm),
      lt_of_eq_of_lt c2 (lt_of_lt_of_eq ?_ p2.symm)⟩
    · linarith
    · calc S = (S ^ κ) ^ κ⁻¹ := hMS.symm
        _ < ((2 + S ^ κ) / 2) ^ κ⁻¹ := Real.rpow_lt_rpow hM.le (by linarith) hp

/-! ### Form (a) -/

/-- **Form (a) can favour the action with the lower long-term power**: for `κ = ηρ ≠ 1` and
`β > 0` there are two actions `a`, `b` on one menu with `E 2^(−κL)` lower after `a`, that is, with
the higher long-term power after `a`, of which `b` gets the higher probability.

* `A`: the actions
* `hA`: there are two different actions
* `κ`: the exponent `ηρ`
* `β`: the parameter
* `hκ`: `κ` is positive
* `h1`: `κ` is not 1
* `hβ`: `β` is positive

The result is such a menu `l`, `d` with the two actions. -/
theorem policyFormA_reversal (hA : ∃ a b : A, a ≠ b) {κ β : ℝ} (hκ : 0 < κ) (h1 : κ ≠ 1)
    (hβ : 0 < β) :
    ∃ (l : List A) (d : A → FinDist ℝ ℝ) (a b : A), IsMenu succLaws l d ∧ a ∈ l ∧ b ∈ l ∧
      countCost κ (d a) < countCost κ (d b) ∧
        actProb (policyFormA β) l d a < actProb (policyFormA β) l d b := by
  obtain ⟨a, b, hab⟩ := hA
  obtain ⟨d₁, hd₁, d₂, hd₂, hlt, hgt⟩ := exists_laws_reversed hκ h1
  obtain ⟨d, da, db⟩ := exists_pair_data hab d₁ d₂
  have hm : IsMenu succLaws [a, b] d :=
    isMenu_pair hab (by rw [da]; exact hd₁) (by rw [db]; exact hd₂)
  have hc : IsMenu costs [a, b] fun c => countCost 1 (d c) :=
    ⟨hm.ne_nil, hm.nodup, fun c hc => countCost_pos 1 (hm.mem c hc)⟩
  refine ⟨[a, b], d, a, b, hm, by simp, by simp, by rw [da, db]; exact hlt, ?_⟩
  rw [policyFormA_eq]
  exact powerLaw_axiomD6Strict hβ [a, b] (fun c => countCost 1 (d c)) hc b (by simp) a (by simp)
    (by simp only [id, da, db]; exact hgt)

/-- Form (a) does not meet (D6) for the cost `E 2^(−κL)`, for `κ ≠ 1`.

* `A`: the actions
* `hA`: there are two different actions
* `κ`: the exponent `ηρ`
* `β`: the parameter
* `hκ`: `κ` is positive
* `h1`: `κ` is not 1
* `hβ`: `β` is positive

The result is `¬ AxiomD6 succLaws (countCost κ) (policyFormA β)`. -/
theorem policyFormA_not_axiomD6 (hA : ∃ a b : A, a ≠ b) {κ β : ℝ} (hκ : 0 < κ) (h1 : κ ≠ 1)
    (hβ : 0 < β) :
    ¬ AxiomD6 succLaws (countCost κ) (policyFormA β : DataRule (FinDist ℝ ℝ) A) := by
  intro h
  obtain ⟨l, d, a, b, hm, ha, hb, hlt, hp⟩ := policyFormA_reversal hA hκ h1 hβ
  exact absurd (h l d hm a ha b hb hlt.le) (not_le.2 hp)

/-- **Form (a) does not enter only through the count-level cost**: (D1) fails for the cost
`E 2^(−κL)`, for `κ ≠ 1`. Two laws with the same cost, a sure value and a coin, get different
probabilities.

* `A`: the actions
* `hA`: there are two different actions
* `κ`: the exponent `ηρ`
* `β`: the parameter
* `hκ`: `κ` is positive
* `h1`: `κ` is not 1
* `hβ`: `β` is not 0

The result is `¬ AxiomD1 succLaws (countCost κ) (policyFormA β)`. -/
theorem policyFormA_not_axiomD1 (hA : ∃ a b : A, a ≠ b) {κ β : ℝ} (hκ : 0 < κ) (h1 : κ ≠ 1)
    (hβ : β ≠ 0) :
    ¬ AxiomD1 succLaws (countCost κ) (policyFormA β : DataRule (FinDist ℝ ℝ) A) := by
  intro h
  rw [policyFormA_eq] at h
  obtain ⟨a, b, hab⟩ := hA
  obtain ⟨d, hd, d', hd', he, hne⟩ := exists_laws_equal_cost hκ h1
  obtain ⟨x, xa, xb⟩ := exists_pair_data hab d (FinDist.pure 0)
  obtain ⟨x', xa', xb'⟩ := exists_pair_data hab d' (FinDist.pure 0)
  have h0 : (FinDist.pure 0 : FinDist ℝ ℝ) ∈ succLaws := FinDist.isProb_pure 0
  have e := h [a, b] x x' (isMenu_pair hab (by rw [xa]; exact hd) (by rw [xb]; exact h0))
    (isMenu_pair hab (by rw [xa']; exact hd') (by rw [xb']; exact h0))
    (fun c hc => by
      rcases List.mem_pair.1 hc with h | h
      · rw [h, xa, xa', he]
      · rw [h, xb, xb']) a (by simp)
  have e' := ((actProb_luceRule_pair (fun d => powerWeight β (countCost 1 d)) hab x).1.symm.trans
    e).trans (actProb_luceRule_pair (fun d => powerWeight β (countCost 1 d)) hab x').1
  simp only [xa, xb, xa', xb'] at e'
  have w0 := powerWeight_pos β (countCost 1 (FinDist.pure 0))
  rw [div_eq_div_iff (add_pos (powerWeight_pos _ _) w0).ne'
    (add_pos (powerWeight_pos _ _) w0).ne'] at e'
  have e2 : powerWeight β (countCost 1 d) = powerWeight β (countCost 1 d') :=
    mul_right_cancel₀ w0.ne' (by linarith)
  rw [powerWeight_of_pos β (countCost_pos 1 hd), powerWeight_of_pos β (countCost_pos 1 hd')] at e2
  exact hne ((Real.rpow_left_inj (countCost_pos 1 hd).le (countCost_pos 1 hd').le
    (neg_ne_zero.2 hβ)).1 e2)

/-- A rule on costs, read on the cost of laws, meets (D1) for that cost.

* `A`: the actions
* `κ`: the exponent of the cost
* `r`: the rule on costs
* `hr`: `r` obeys the laws of a decision rule

The result is `AxiomD1 succLaws (countCost κ) (ruleOnLaws κ r)`. -/
theorem ruleOnLaws_axiomD1 (κ : ℝ) {r : DecisionRule ℝ A} (hr : r.IsRule) :
    AxiomD1 succLaws (countCost κ) (ruleOnLaws κ r) :=
  (axiomD1_iff_factor _ _ _).2 ⟨r, fun l y y' h => hr.reads l y y' h, fun _ _ _ _ _ => rfl⟩

/-- **The law of `L` decides**: a rule on costs, read on the cost of laws, treats equal laws
equally, whatever weighted lists represent them. This is (D1) with the law, as a function with
finite support, in place of the cost: an action enters only through the law of `L` at its
successors, a candidate axiom of ruling 71. The forms (a), (b) and (c) are of this kind.

* `A`: the actions
* `κ`: the exponent of the cost
* `r`: the rule on costs
* `hr`: `r` obeys the laws of a decision rule

The result is `AxiomD1 succLaws FinDist.toFinsupp (ruleOnLaws κ r)`. -/
theorem ruleOnLaws_axiomD1_law (κ : ℝ) {r : DecisionRule ℝ A} (hr : r.IsRule) :
    AxiomD1 succLaws FinDist.toFinsupp (ruleOnLaws κ r) := by
  intro l d d' _ _ h a _
  have e : r l (fun b => countCost κ (d b)) = r l fun b => countCost κ (d' b) :=
    hr.reads l _ _ fun b hb => by
      rw [countCost, countCost, ← FinDist.expect_toFinsupp, h b hb, FinDist.expect_toFinsupp]
  show (r l fun b => countCost κ (d b)).toFinsupp a = (r l fun b => countCost κ (d' b)).toFinsupp a
  rw [e]

/-- **Form (a) is no rule on the count-level cost** `E 2^(−κL)`, for `κ ≠ 1`: no decision rule on
that cost gives its probabilities, whatever its form.

* `A`: the actions
* `hA`: there are two different actions
* `κ`: the exponent `ηρ`
* `β`: the parameter
* `hκ`: `κ` is positive
* `h1`: `κ` is not 1
* `hβ`: `β` is not 0
* `r`: a decision rule on costs
* `hr`: `r` obeys the laws of a decision rule

The result: form (a) and `ruleOnLaws κ r` are not the same on laws. -/
theorem policyFormA_not_ruleOnLaws (hA : ∃ a b : A, a ≠ b) {κ β : ℝ} (hκ : 0 < κ) (h1 : κ ≠ 1)
    (hβ : β ≠ 0) {r : DecisionRule ℝ A} (hr : r.IsRule) :
    ¬ SameOn succLaws (policyFormA β) (ruleOnLaws κ r) := fun hs =>
  policyFormA_not_axiomD1 hA hκ h1 hβ
    ((axiomD1_iff_factor _ _ _).2 ⟨r, fun l y y' h => hr.reads l y y' h, hs⟩)

/-- Form (a) meets (D2), (D3), (D4), (D5) on laws and, for `β ≥ 0`, (D6) for its own cost
`E 2^(−L)`.

* `A`: the actions
* `β`: the parameter

The result is the conjunction; for (D6) under the hypothesis `0 ≤ β`. -/
theorem policyFormA_axioms (β : ℝ) :
    AxiomD2 succLaws (policyFormA β : DataRule (FinDist ℝ ℝ) A) ∧
      AxiomD3 succLaws (policyFormA β : DataRule (FinDist ℝ ℝ) A) ∧
        AxiomD4 succLaws (policyFormA β : DataRule (FinDist ℝ ℝ) A) ∧
          AxiomD5Law (policyFormA β : DataRule (FinDist ℝ ℝ) A) ∧
            (0 ≤ β → AxiomD6 succLaws (countCost 1)
              (policyFormA β : DataRule (FinDist ℝ ℝ) A)) := by
  rw [policyFormA_eq]
  exact ruleOnLaws_powerLaw_axioms 1 β

/-! ### Where the forms agree -/

/-- For `κ = 1` the three forms are one rule.

* `A`: the actions
* `β`: the parameter

The result: forms (b) and (c) at `κ = 1` are form (a). -/
theorem policyForms_one (β : ℝ) :
    (policyFormB 1 β : DataRule (FinDist ℝ ℝ) A) = policyFormA β ∧
      (policyFormC 1 β : DataRule (FinDist ℝ ℝ) A) = policyFormA β := by
  rw [policyFormA_eq, policyFormB, policyFormC, div_one]
  exact ⟨rfl, rfl⟩

/-- **Forms (a) and (b) agree where every action has one successor**: both are then
`π(a) ∝ 2^(β L)` with the value of `L` after the action.

* `A`: the actions
* `κ`: the exponent `ηρ`
* `hκ`: `κ` is not 0
* `β`: the parameter
* `l`: the available actions
* `hl`: `l` is not empty
* `hn`: `l` lists no action twice
* `x`: the value of `L` after each action
* `a`: an action
* `ha`: `a` is available

The result: `a` has the same probability under both forms. -/
theorem policyFormA_eq_policyFormB_pure {κ : ℝ} (hκ : κ ≠ 0) (β : ℝ) {l : List A} (hl : l ≠ [])
    (hn : l.Nodup) (x : A → ℝ) {a : A} (ha : a ∈ l) :
    actProb (policyFormA β) l (fun b => FinDist.pure (x b)) a =
      actProb (policyFormB κ β) l (fun b => FinDist.pure (x b)) a := by
  rw [policyFormA_eq, policyFormB, actProb_ruleOnLaws_pure 1 β hl hn x ha,
    actProb_ruleOnLaws_pure κ (β / κ) hl hn x ha, one_mul, mul_div_cancel₀ β hκ]

/-! ### (D7) on laws -/

/-- The power laws with the exponents `m β`, read on the cost `E 2^(−κL)`, meet (D7) for actions
with one successor.

* `A`: the actions
* `κ`: the exponent of the cost
* `m`: the constant

The result is `AxiomD7Det fun β => ruleOnLaws κ (powerLaw (m * β))`. -/
theorem ruleOnLaws_axiomD7Det (κ m : ℝ) :
    AxiomD7Det fun β => (ruleOnLaws κ (powerLaw (m * β)) : DataRule (FinDist ℝ ℝ) A) := by
  intro β t hβ ht l x hl hn a ha
  have h1 := actProb_ruleOnLaws_pure κ (m * (β / t)) hl hn (fun b => t * x b) ha
  have e : ∀ y : ℝ, κ * (m * (β / t)) * (t * y) = κ * (m * β) * y := fun y => by field_simp
  simp only [e] at h1
  exact h1.trans (actProb_ruleOnLaws_pure κ (m * β) hl hn x ha).symm

/-- The forms (a), (b) and (c) meet (D7) for actions with one successor.

* `A`: the actions
* `κ`: the exponent `ηρ`

The result is the conjunction. -/
theorem policyForms_axiomD7Det (κ : ℝ) :
    AxiomD7Det (fun β => (policyFormA β : DataRule (FinDist ℝ ℝ) A)) ∧
      AxiomD7Det (fun β => (policyFormB κ β : DataRule (FinDist ℝ ℝ) A)) ∧
        AxiomD7Det (fun β => (policyFormC κ β : DataRule (FinDist ℝ ℝ) A)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := ruleOnLaws_axiomD7Det (A := A) 1 1
    simpa only [one_mul, policyFormA_eq] using h
  · have h := ruleOnLaws_axiomD7Det (A := A) κ κ⁻¹
    simpa only [policyFormB, div_eq_inv_mul] using h
  · have h := ruleOnLaws_axiomD7Det (A := A) κ 1
    simpa only [one_mul, policyFormC] using h

/-- **Form (b) meets (D7) for a change of the unit of `L`**, with any constant unit of `β`.

* `A`: the actions
* `k`: the constant

The result is `AxiomD7Unit fun κ β => policyFormB κ (k * β)`. -/
theorem policyFormB_axiomD7Unit (k : ℝ) :
    AxiomD7Unit fun κ β => (policyFormB κ (k * β) : DataRule (FinDist ℝ ℝ) A) := by
  intro κ β t hκ hβ ht l d hm a ha
  have hc : (fun b => countCost (κ / t) ((d b).map fun x => t * x)) =
      fun b => countCost κ (d b) := funext fun b => countCost_unit κ ht.ne' (d b)
  have e : k * (β / t) / (κ / t) = k * β / κ := by field_simp
  show actProb (powerLaw (k * (β / t) / (κ / t))) l
      (fun b => countCost (κ / t) ((d b).map fun x => t * x)) a =
    actProb (powerLaw (k * β / κ)) l (fun b => countCost κ (d b)) a
  rw [hc, e]

/-- **Form (c) does not meet (D7) for a change of the unit of `L`**: its exponent `β` is a number
without a unit.

* `A`: the actions
* `hA`: there are two different actions

The result is `¬ AxiomD7Unit fun κ β => policyFormC κ β`. -/
theorem policyFormC_not_axiomD7Unit (hA : ∃ a b : A, a ≠ b) :
    ¬ AxiomD7Unit fun κ β => (policyFormC κ β : DataRule (FinDist ℝ ℝ) A) := by
  intro h
  obtain ⟨a, b, hab⟩ := hA
  obtain ⟨x, xa, xb⟩ := exists_pair_data hab (1 : ℝ) 0
  have hl : [a, b] ≠ [] := List.cons_ne_nil _ _
  have hnd : [a, b].Nodup := by simp [hab]
  have ha : a ∈ [a, b] := by simp
  have e : actProb (policyFormC (1 / 2) (1 / 2)) [a, b]
      (fun c => (FinDist.pure (x c) : FinDist ℝ ℝ).map fun y => 2 * y) a =
      actProb (policyFormC 1 1) [a, b] (fun c => FinDist.pure (x c)) a :=
    h 1 1 2 one_pos one_pos two_pos [a, b] (fun c => FinDist.pure (x c))
      ⟨hl, hnd, fun c _ => FinDist.isProb_pure (x c)⟩ a ha
  have e' := ((actProb_ruleOnLaws_pure (1 / 2) (1 / 2) hl hnd (fun c => 2 * x c) ha).symm.trans
    e).trans (actProb_ruleOnLaws_pure 1 1 hl hnd x ha)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, xa, xb, mul_zero,
    Real.rpow_zero, add_zero, mul_one] at e'
  have h2 := two_rpow_ratio_inj e'
  norm_num at h2

/-- **Form (a) does not meet (D7) for a change of the unit of `L`**: it weighs an uncertain
successor by `2^(−L)`, whatever the unit of `L`.

* `A`: the actions
* `hA`: there are two different actions

The result is `¬ AxiomD7Unit fun _ β => policyFormA β`. -/
theorem policyFormA_not_axiomD7Unit (hA : ∃ a b : A, a ≠ b) :
    ¬ AxiomD7Unit fun _ β => (policyFormA β : DataRule (FinDist ℝ ℝ) A) := by
  intro h
  refine policyFormA_not_axiomD1 hA (κ := 2) (β := 1) two_pos (by norm_num) one_ne_zero
    ((axiomD1_iff_factor _ _ _).2 ⟨powerLaw (1 / 2),
      fun l y y' hy => (powerLaw_isRule _).reads l y y' hy, fun l d hm a ha => ?_⟩)
  have e : actProb (policyFormA (1 / 2)) l (fun b => (d b).map fun x => 2 * x) a =
      actProb (policyFormA 1) l d a := h 2 1 2 two_pos one_pos two_pos l d hm a ha
  have hc : (fun b => countCost 1 ((d b).map fun x => 2 * x)) = fun b => countCost 2 (d b) :=
    funext fun b => by
      have h := countCost_unit 2 two_ne_zero (d b)
      rwa [div_self two_ne_zero] at h
  rw [← e, policyFormA_eq]
  show actProb (powerLaw (1 / 2)) l (fun b => countCost 1 ((d b).map fun x => 2 * x)) a =
    actProb (powerLaw (1 / 2)) l (fun b => countCost 2 (d b)) a
  rw [hc]

/-- **Form (c) meets (D7) for a change of the unit of `L` where `β` is a number**, with any
constant unit of `β`.

* `A`: the actions
* `k`: the constant

The result is `AxiomD7Unitless fun κ β => policyFormC κ (k * β)`. -/
theorem policyFormC_axiomD7Unitless (k : ℝ) :
    AxiomD7Unitless fun κ β => (policyFormC κ (k * β) : DataRule (FinDist ℝ ℝ) A) := by
  intro κ β t _ _ ht l d _ a _
  show (policyFormC (κ / t) (k * β) l fun b => (d b).map fun x => t * x).toFinsupp a =
    (policyFormC κ (k * β) l d).toFinsupp a
  rw [policyFormC_unit κ (k * β) ht.ne' l d]

/-- **Forms (a) and (b) do not meet (D7) for a change of the unit of `L` where `β` is a number**:
their log-odds are `β` times a difference of values of `L`, so `β` carries the unit of `L`.

* `A`: the actions
* `hA`: there are two different actions

The result is the conjunction of the two negations. -/
theorem policyFormAB_not_axiomD7Unitless (hA : ∃ a b : A, a ≠ b) :
    ¬ AxiomD7Unitless (fun _ β => (policyFormA β : DataRule (FinDist ℝ ℝ) A)) ∧
      ¬ AxiomD7Unitless (fun κ β => (policyFormB κ β : DataRule (FinDist ℝ ℝ) A)) := by
  obtain ⟨a, b, hab⟩ := hA
  obtain ⟨x, xa, xb⟩ := exists_pair_data hab (1 : ℝ) 0
  have hl : [a, b] ≠ [] := List.cons_ne_nil _ _
  have hnd : [a, b].Nodup := by simp [hab]
  have ha : a ∈ [a, b] := by simp
  have hm : IsMenu succLaws [a, b] fun c => FinDist.pure (x c) :=
    ⟨hl, hnd, fun c _ => FinDist.isProb_pure (x c)⟩
  -- where every action has one successor, both forms are `2^(L)` at `β = 1`
  have key : ∀ κ κ' n n' : ℝ, κ * n = 1 → κ' * n' = 1 →
      actProb (ruleOnLaws κ (powerLaw n)) [a, b]
          (fun c => (FinDist.pure (x c) : FinDist ℝ ℝ).map fun y => 2 * y) a =
        actProb (ruleOnLaws κ' (powerLaw n')) [a, b] (fun c => FinDist.pure (x c)) a → False := by
    intro κ κ' n n' h1 h2 e
    have e' := ((actProb_ruleOnLaws_pure κ n hl hnd (fun c => 2 * x c) ha).symm.trans e).trans
      (actProb_ruleOnLaws_pure κ' n' hl hnd x ha)
    simp only [h1, h2, one_mul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, xa, xb,
      mul_zero, mul_one, Real.rpow_zero, add_zero] at e'
    have h := two_rpow_ratio_inj e'
    norm_num at h
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e := h 1 1 2 one_pos one_pos two_pos [a, b] _ hm a ha
    simp only [policyFormA_eq] at e
    exact key 1 1 1 1 (one_mul 1) (one_mul 1) e
  · exact key (1 / 2) 1 (1 / (1 / 2)) (1 / 1) (by norm_num) (by norm_num)
      (h 1 1 2 one_pos one_pos two_pos [a, b] _ hm a ha)

end SafeAgents
