import Trial.Rules.RoughTables

/-!
# Own tables can defeat the linear common-table error bound

The pile in `Trial.Rules.RoughTables` already has two robots whose own models
misplace at most `ε` in a round.  This file makes the consequence for the
*linear* error expression explicit: own tables can violate the bound obtained
by using the common-table error `5 * D`, even after allowing the usual budget
term.  Here `D = n * ε` is the total per-model error over the play.
-/

namespace SafeAgents.Pile

open Hierarchy Constrained Finset OpenHier
open Constrained.TeamRule (together)
open Team

/-- **Own tables refute the linear common-table estimate.**

For two robots, put `D = n * ε`.  If each robot uses only its own risk table,
then, for every positive strength `B` chosen as below, every careful behaviour
has actual harm strictly larger than

`ownRisk false + n * ∑ i, (u + log 2) / B + n * (2 * ∑ i, ε + ε)`.

The last term is `5 * D`, the linear error term for two models and the selected
table.  The hypotheses `6 * D < h` leave room for the budget term; the
construction chooses `B` after `n`, so this is not a restriction on the
strengths in the original pile example.
-/
theorem own_tables_linear_bound_fail
    {D h u : ℝ} (hD : 0 < D) (hD1 : D ≤ 1) (hh : h < 1)
    (hu : 0 ≤ u) (hmargin : 6 * D < h) :
    ∃ (n : ℕ) (ε B : ℝ), 0 < ε ∧ 0 < B ∧ (n : ℝ) * ε = D ∧
      (∀ i, (pile (fun j => (j : ℝ)) ε).asWorld.Near (models ε i) ε) ∧
      (∀ i, ownRisk ε i () (sit (some (n, 0))) ≤ D) ∧
      ∀ (p : Sit Unit (One Stand) → Bool → Bool → ℝ),
        (robots (fun j => (j : ℝ)) ε).CarefulBy (models ε) stay (ownRisk ε)
          (fun _ _ => B) (fun _ _ x => if x then u else 0) p →
        ownRisk ε false () (sit (some (n, 0))) +
            (n : ℝ) * (∑ _i : Bool, (u + Real.log 2) / B) +
            (n : ℝ) * (2 * (∑ _i : Bool, ε) + ε) <
          (pile (fun j => (j : ℝ)) ε).endMean harm (together p) (sit (some (n, 0))) := by
  obtain ⟨n, ε, hε, hnε, hnear, hrisk, hfail⟩ := own_tables_fail hD hD1 hh u
  let margin : ℝ := h - 6 * D
  have hmargin0 : 0 < margin := by
    dsimp [margin]
    linarith
  let x : ℝ := u + Real.log 2
  let B : ℝ := 4 * ((n + 1 : ℕ) : ℝ) * (x + 1) / margin
  have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hx : 0 ≤ x := by
    dsimp [x]
    exact add_nonneg hu hlog
  have hx1 : 0 < x + 1 := by linarith
  have hB : 0 < B := by
    dsimp [B]
    positivity
  refine ⟨n, ε, B, hε, hB, hnε, hnear, hrisk, ?_⟩
  intro p hp
  have hactual : h ≤ (pile (fun j => (j : ℝ)) ε).endMean harm (together p)
      (sit (some (n, 0))) := hfail (fun _ _ => B) p hp
  have hsum : (∑ _i : Bool, (u + Real.log 2) / B) = 2 * (x / B) := by
    rw [Fintype.sum_bool]
    dsimp [x]
    ring
  have hprod : (n : ℝ) * x ≤ ((n + 1 : ℕ) : ℝ) * (x + 1) := by
    apply mul_le_mul
    · exact_mod_cast Nat.le_succ n
    · linarith
    · exact hx
    · positivity
  have hB_eq : margin / 2 * B = 2 * ((n + 1 : ℕ) : ℝ) * (x + 1) := by
    dsimp [B]
    field_simp [ne_of_gt hmargin0]
    ring
  have hbudget : (n : ℝ) * (∑ _i : Bool, (u + Real.log 2) / B) ≤ margin / 2 := by
    rw [hsum]
    have hrewrite : (n : ℝ) * (2 * (x / B)) = (2 * (n : ℝ) * x) / B := by ring
    rw [hrewrite, div_le_iff₀ hB, hB_eq]
    nlinarith [hprod]
  have herror : (n : ℝ) * (2 * (∑ _i : Bool, ε) + ε) = 5 * D := by
    calc
      (n : ℝ) * (2 * (∑ _i : Bool, ε) + ε) = 5 * ((n : ℝ) * ε) := by
        rw [Fintype.sum_bool]
        ring
      _ = 5 * D := by rw [hnε]
  rw [herror]
  have hright : ownRisk ε false () (sit (some (n, 0))) +
      (n : ℝ) * (∑ _i : Bool, (u + Real.log 2) / B) + 5 * D < h := by
    have hmargin_eq : margin = h - 6 * D := rfl
    linarith [hrisk false, hbudget, hmargin_eq]
  exact hright.trans_le hactual

end SafeAgents.Pile
