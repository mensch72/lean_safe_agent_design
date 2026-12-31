import Trial.Power.BirthsCountedSeenDeath

/-!
# The counted `deathSame` axiom with a varying divisor

For a pointwise positive divisor family, the counted over-time `deathSame`
axiom has exactly the same two coefficient identities as the ordinary seen
power axiom.  No evaluation-only or separation assumption on the divisor is
needed.  The reverse implication holds for an arbitrary common divisor.
-/

namespace SafeAgents.CountedSeen

open WholeAgg WholeLow Lives Relation Births CountedTime

/-- Three situations for the death counterexample: an unused past, the
 evaluation, and the unique edge successor. -/
inductive DeathStep where
  | past
  | before
  | after
  deriving DecidableEq

/-- A deterministic zero-wait step from `before` to the edge `after`. -/
noncomputable def deathStepFlow : Flow DeathStep where
  next
    | .before => Meas.pure (0, .after)
    | _ => 0
  edge s := s = .past ∨ s = .after
  rank
    | .before => 1
    | _ => 0
  prob s h := by
    cases s with
    | before => exact Meas.isProb_pure _
    | past => exact absurd (Or.inl rfl) h
    | after => exact absurd (Or.inr rfl) h
  wait_nonneg s h m hm := by
    cases s with
    | before => rw [eq_of_mem_support_pure hm]
    | past => exact absurd (Or.inl rfl) h
    | after => exact absurd (Or.inr rfl) h
  lower s h m hm := by
    cases s with
    | before => rw [eq_of_mem_support_pure hm]; exact Nat.zero_lt_one
    | past => exact absurd (Or.inl rfl) h
    | after => exact absurd (Or.inr rfl) h

/-- The evaluation situation is not an edge. -/
theorem deathStepFlow_not_edge_before : ¬ deathStepFlow.edge .before := by
  simp [deathStepFlow]

/-- The successor is an edge. -/
theorem deathStepFlow_edge_after : deathStepFlow.edge .after := by
  simp [deathStepFlow]

/-- At `before`, the zero-wait recursion is exactly the edge value at `after`. -/
theorem longLow_deathStepFlow_before (p : LongPar) (y : DeathStep → ℝ) :
    longLow deathStepFlow p y .before = p.κ * y .after := by
  rw [longLow_step deathStepFlow_not_edge_before]
  change Meas.expect (Meas.pure (0, DeathStep.after)) _ = _
  rw [Meas.expect_pure, longLow_edge deathStepFlow_edge_after, expFactor_zero]
  ring

/-- A zero-power life, alive in the unused past, alive at the evaluation
 exactly when `a` is true, and alive at the successor exactly when `e` is true. -/
def deathLife (a e : Bool) : Life DeathStep :=
  ⟨fun _ => 0, fun
    | .past => True
    | .before => a = true
    | .after => e = true⟩

/-- Earliest death at the unique successor, for either evaluation status `a`. -/
theorem shorter_deathLife (a : Bool) :
    Shorter deathStepFlow (deathLife a true) (deathLife a false)
      (fun s => s = .after) .before where
  closed u v hu hv := by
    subst u
    exact (hv.1 deathStepFlow_edge_after).elim
  lived := ⟨.past, trivial, by simp⟩
  power := rfl
  alive u := by
    cases u <;> simp [deathLife]
  before := by simp

/-- The background person makes the divided sum at the successor equal to
 `c (a, e) + 1` before division. -/
theorem kindLow_deathLife_after {p : LongPar} {c : SeenKind → ℝ}
    (h1 : c (true, true) = 1) (a e : Bool) :
    kindLow p.ξ c (seenGroup ((1, deathLife a e) ::ₘ
      {(1, always fun _ => 0)} : Population (Life DeathStep)) .before .after) =
        c (a, e) + 1 := by
  rw [kindLow_two p.ξ h1]
  have hs : seen (deathLife a e) .before .after = (a, e) :=
    seen_eq Iff.rfl Iff.rfl
  rw [hs]
  simp [deathLife, lowOf_zero]

/-- For every pointwise positive, possibly fully varying divisor family,
 counted `deathSame` is equivalent to the two usual table identities. -/
theorem populationDeathSame_iff_table_of_positive {p : LongPar} {c : SeenKind → ℝ}
    (hc : ∀ k, 0 ≤ c k) (h1 : c (true, true) = 1)
    (n : (S : Type) → S → S → ℝ) (hn : ∀ (S : Type) (s u : S), 0 < n S s u) :
    PopulationDeathSame p c n ↔
      c (true, false) = 1 ∧ c (false, true) = c (false, false) := by
  constructor
  · intro h
    have key : ∀ a : Bool, c (a, false) = c (a, true) := by
      intro a
      have hm : Populated ({(1, always fun _ => 0)} : Population (Life DeathStep)) :=
        populated_always one_pos fun _ => le_rfl
      have e := h DeathStep deathStepFlow {(1, always fun _ => 0)} 1
        (deathLife a true) (deathLife a false) (fun s => s = .after) .before
        one_pos hm (fun _ => le_rfl) (shorter_deathLife a)
      simp only [populationLowAt, populationLowFrom, longLow_deathStepFlow_before] at e
      have ep := mul_left_cancel₀ p.κ_pos.ne' e
      unfold populationPresent populationSum at ep
      rw [kindLow_deathLife_after h1, kindLow_deathLife_after h1] at ep
      have hfalse : 0 < (c (a, false) + 1) / n DeathStep .before .after :=
        div_pos (by linarith [hc (a, false)]) (hn DeathStep .before .after)
      have htrue : 0 < (c (a, true) + 1) / n DeathStep .before .after :=
        div_pos (by linarith [hc (a, true)]) (hn DeathStep .before .after)
      have hbase := (Real.rpow_left_inj hfalse.le htrue.le
        (div_ne_zero p.η_pos.ne' p.ξ_pos.ne')).1 ep
      have hsum := (div_left_inj₀ (hn DeathStep .before .after).ne').1 hbase
      linarith
    exact ⟨(key true).trans h1, (key false).symm⟩
  · rintro ⟨h10, h01⟩ S F m ω l l' D s hω hm hl hs
    exact populationLowAt_deathSame_of_table h1 h10 h01 F m ω l l' D s hs (n S)

/-- The table identities suffice for an arbitrary common divisor family;
 positivity is needed only for the necessity direction above. -/
theorem populationDeathSame_of_table_arbitraryDivisor {p : LongPar} {c : SeenKind → ℝ}
    (h1 : c (true, true) = 1) (h10 : c (true, false) = 1)
    (h01 : c (false, true) = c (false, false))
    (n : (S : Type) → S → S → ℝ) : PopulationDeathSame p c n := by
  intro S F m ω l l' D s hω hm hl hs
  exact populationLowAt_deathSame_of_table h1 h10 h01 F m ω l l' D s hs (n S)

/-- With divisor zero, every present population value collapses to zero. -/
theorem populationPresent_zeroDivisor {p : LongPar} {S : Type} {c : SeenKind → ℝ}
    (m : Population (Life S)) (s u : S) :
    populationPresent p.ξ p.η c (fun _ _ => 0) m s u = 0 := by
  unfold populationPresent populationSum
  rw [div_zero]
  exact Real.zero_rpow (div_ne_zero p.η_pos.ne' p.ξ_pos.ne')

/-- The zero divisor satisfies `deathSame` for every coefficient table,
 including tables for which the positive-divisor classification fails. -/
theorem populationDeathSame_zeroDivisor (p : LongPar) (c : SeenKind → ℝ) :
    PopulationDeathSame p c (fun (S : Type) (_ _ : S) => (0 : ℝ)) := by
  intro S F m ω l l' D s hω hm hl hs
  unfold populationLowAt populationLowFrom
  apply longLow_congr p s
  intro u _
  rw [populationPresent_zeroDivisor, populationPresent_zeroDivisor]

/-- Nonpositive divisors can hide a failure of the table identities. -/
def badSeenWeights : SeenKind → ℝ
  | (true, true) => 1
  | _ => 0

/-- The counterexample coefficients are nonnegative. -/
theorem badSeenWeights_nonneg : ∀ k, 0 ≤ badSeenWeights k := by
  rintro ⟨a, b⟩
  cases a <;> cases b <;> norm_num [badSeenWeights]

/-- The counterexample has full weight at `(true, true)`. -/
theorem badSeenWeights_one : badSeenWeights (true, true) = 1 := rfl

/-- A concrete counterexample showing that positivity cannot be dropped from
 the necessity theorem: all weighted-table hypotheses hold and the zero
 divisor preserves `deathSame`, although the required table conjunction fails. -/
theorem zeroDivisor_deathSame_despite_bad_table (p : LongPar) :
    (∀ k, 0 ≤ badSeenWeights k) ∧ badSeenWeights (true, true) = 1 ∧
      PopulationDeathSame p badSeenWeights
        (fun (S : Type) (_ _ : S) => (0 : ℝ)) ∧
      ¬(badSeenWeights (true, false) = 1 ∧
        badSeenWeights (false, true) = badSeenWeights (false, false)) := by
  refine ⟨badSeenWeights_nonneg, badSeenWeights_one,
    populationDeathSame_zeroDivisor p badSeenWeights, ?_⟩
  norm_num [badSeenWeights]

end SafeAgents.CountedSeen
