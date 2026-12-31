import Trial.Power.Axioms.TwoRatesInitialAccount

/-!
# Section 9: required initial capital for every intermediate floor

This file extends `TwoRatesInitialAccount` from one terminal target to a lower
bound at every date.  For positive step factors, `requiredFloor ρ u b N` is the
least initial account for which `b n ≤ accountFrom ρ u m₀ n` for every `n ≤ N`.
The backward step takes the maximum of the current floor and the initial capital
required by the tail.  The infinite-horizon threshold is the supremum of these
finite-horizon thresholds.
-/

namespace SafeAgents.TwoRates.Section9RequiredFloor

open SafeAgents.TwoRates.Section9InitialAccount

/-- All lower bounds through horizon `N` are met by the forward account. -/
def FeasibleThrough (ρ u b : ℕ → ℝ) (m₀ : ℝ) (N : ℕ) : Prop :=
  ∀ n : ℕ, n ≤ N → b n ≤ accountFrom ρ u m₀ n

/-- The least initial account meeting every floor through the given horizon.
Positivity of the step factors is needed for the inverse forward step; see
`feasibleThrough_iff_requiredFloor_le`. -/
noncomputable def requiredFloor (ρ u b : ℕ → ℝ) : ℕ → ℝ
  | 0 => b 0
  | N + 1 =>
      max (b 0)
        ((requiredFloor (fun k => ρ (k + 1)) (fun k => u (k + 1))
          (fun k => b (k + 1)) N - u 1) / ρ 0)

@[simp] theorem requiredFloor_zero (ρ u b : ℕ → ℝ) :
    requiredFloor ρ u b 0 = b 0 := rfl

theorem requiredFloor_succ (ρ u b : ℕ → ℝ) (N : ℕ) :
    requiredFloor ρ u b (N + 1) =
      max (b 0)
        ((requiredFloor (fun k => ρ (k + 1)) (fun k => u (k + 1))
          (fun k => b (k + 1)) N - u 1) / ρ 0) := rfl

/-- Separating the current floor from the tail problem after one forward step. -/
theorem feasibleThrough_succ_iff (ρ u b : ℕ → ℝ) (m₀ : ℝ) (N : ℕ) :
    FeasibleThrough ρ u b m₀ (N + 1) ↔
      b 0 ≤ m₀ ∧ FeasibleThrough (fun k => ρ (k + 1)) (fun k => u (k + 1))
        (fun k => b (k + 1)) (u 1 + ρ 0 * m₀) N := by
  constructor
  · intro h
    refine ⟨h 0 (Nat.zero_le _), ?_⟩
    intro n hn
    rw [accountFrom_tail]
    exact h (n + 1) (Nat.succ_le_succ hn)
  · rintro ⟨h0, htail⟩
    intro n hn
    cases n with
    | zero => exact h0
    | succ n =>
        rw [← accountFrom_tail ρ u m₀ n]
        exact htail n (by omega)

/-- **Finite-horizon required-initial duality for all intermediate floors.** -/
theorem feasibleThrough_iff_requiredFloor_le (ρ u b : ℕ → ℝ) (m₀ : ℝ)
    (hρ : ∀ n, 0 < ρ n) (N : ℕ) :
    FeasibleThrough ρ u b m₀ N ↔ requiredFloor ρ u b N ≤ m₀ := by
  induction N generalizing ρ u b m₀ with
  | zero => simp [FeasibleThrough, requiredFloor]
  | succ N ih =>
      rw [feasibleThrough_succ_iff]
      have ih' := ih (fun k => ρ (k + 1)) (fun k => u (k + 1))
        (fun k => b (k + 1)) (u 1 + ρ 0 * m₀) (fun n => hρ (n + 1))
      constructor
      · rintro ⟨h0, htail⟩
        rw [requiredFloor_succ]
        refine max_le h0 ?_
        apply (div_le_iff₀ (hρ 0)).2
        have htail' := ih'.1 htail
        nlinarith
      · intro h
        rw [requiredFloor_succ, max_le_iff] at h
        refine ⟨h.1, ih'.2 ?_⟩
        have hdiv := (div_le_iff₀ (hρ 0)).1 h.2
        nlinarith

/-- Raising any floor cannot lower the required initial account. -/
theorem requiredFloor_mono (ρ u b b' : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n)
    (hbb' : ∀ n, b n ≤ b' n) (N : ℕ) :
    requiredFloor ρ u b N ≤ requiredFloor ρ u b' N := by
  apply (feasibleThrough_iff_requiredFloor_le ρ u b
    (requiredFloor ρ u b' N) hρ N).1
  intro n hn
  refine (hbb' n).trans ?_
  exact (feasibleThrough_iff_requiredFloor_le ρ u b'
    (requiredFloor ρ u b' N) hρ N).2 le_rfl n hn

/-- A longer horizon implies more constraints, so its threshold is larger. -/
theorem requiredFloor_monotone (ρ u b : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) :
    Monotone (requiredFloor ρ u b) := by
  intro N M hNM
  apply (feasibleThrough_iff_requiredFloor_le ρ u b
    (requiredFloor ρ u b M) hρ N).1
  intro n hn
  exact (feasibleThrough_iff_requiredFloor_le ρ u b
    (requiredFloor ρ u b M) hρ M).2 le_rfl n (hn.trans hNM)

/-- The infinite-horizon required initial account, when the finite thresholds
are bounded above. -/
noncomputable def infiniteRequiredFloor (ρ u b : ℕ → ℝ) : ℝ :=
  sSup (Set.range (requiredFloor ρ u b))

theorem requiredFloor_le_infiniteRequiredFloor (ρ u b : ℕ → ℝ)
    (hbdd : BddAbove (Set.range (requiredFloor ρ u b))) (N : ℕ) :
    requiredFloor ρ u b N ≤ infiniteRequiredFloor ρ u b := by
  unfold infiniteRequiredFloor
  exact le_csSup hbdd ⟨N, rfl⟩

/-- At the supremum threshold, every finite-horizon collection of floors is met. -/
theorem feasibleThrough_infiniteRequiredFloor (ρ u b : ℕ → ℝ)
    (hρ : ∀ n, 0 < ρ n) (hbdd : BddAbove (Set.range (requiredFloor ρ u b)))
    (N : ℕ) :
    FeasibleThrough ρ u b (infiniteRequiredFloor ρ u b) N :=
  (feasibleThrough_iff_requiredFloor_le ρ u b
    (infiniteRequiredFloor ρ u b) hρ N).2
      (requiredFloor_le_infiniteRequiredFloor ρ u b hbdd N)

/-- **Infinite-horizon duality.**  When the finite thresholds are bounded, an
initial account meets every floor at every date exactly when it is at least the
supremum of the finite-horizon required initial accounts. -/
theorem feasible_infinite_iff_infiniteRequiredFloor_le (ρ u b : ℕ → ℝ)
    (hρ : ∀ n, 0 < ρ n) (hbdd : BddAbove (Set.range (requiredFloor ρ u b)))
    (m₀ : ℝ) :
    (∀ n, b n ≤ accountFrom ρ u m₀ n) ↔ infiniteRequiredFloor ρ u b ≤ m₀ := by
  constructor
  · intro h
    unfold infiniteRequiredFloor
    apply csSup_le (Set.range_nonempty _)
    intro y hy
    obtain ⟨N, rfl⟩ := hy
    exact (feasibleThrough_iff_requiredFloor_le ρ u b m₀ hρ N).1
      (fun n _ => h n)
  · intro hm n
    have hfinite : FeasibleThrough ρ u b m₀ n :=
      (feasibleThrough_iff_requiredFloor_le ρ u b m₀ hρ n).2
        ((requiredFloor_le_infiniteRequiredFloor ρ u b hbdd n).trans hm)
    exact hfinite n le_rfl

/-- An infinite-horizon feasible initial account exists exactly when the finite
required initial accounts have an upper bound. -/
theorem exists_feasible_infinite_iff_bddAbove (ρ u b : ℕ → ℝ)
    (hρ : ∀ n, 0 < ρ n) :
    (∃ m₀, ∀ n, b n ≤ accountFrom ρ u m₀ n) ↔
      BddAbove (Set.range (requiredFloor ρ u b)) := by
  constructor
  · rintro ⟨m₀, hm⟩
    refine ⟨m₀, ?_⟩
    intro y hy
    obtain ⟨N, rfl⟩ := hy
    exact (feasibleThrough_iff_requiredFloor_le ρ u b m₀ hρ N).1
      (fun n _ => hm n)
  · intro hbdd
    refine ⟨infiniteRequiredFloor ρ u b, fun n => ?_⟩
    exact feasibleThrough_infiniteRequiredFloor ρ u b hρ hbdd n n le_rfl

/-- A two-step numerical check of the indexing: with factor `2`, unit increments,
and floors `0, 0, 7`, the least initial account is `1`. -/
theorem requiredFloor_example :
    requiredFloor (fun _ => (2 : ℝ)) (fun _ => 1)
      (fun n => if n = 2 then 7 else 0) 2 = 1 := by
  norm_num [requiredFloor]

theorem feasibleThrough_example (m₀ : ℝ) :
    FeasibleThrough (fun _ => (2 : ℝ)) (fun _ => 1)
      (fun n => if n = 2 then 7 else 0) m₀ 2 ↔ 1 ≤ m₀ := by
  rw [feasibleThrough_iff_requiredFloor_le _ _ _ _ (fun _ => by norm_num) 2,
    requiredFloor_example]

/-- Strict positivity cannot simply be dropped from the real-valued iff.  With
zero factors and increments, the date-one floor `1` is impossible, although the
backward expression involves division by zero and gives the nonpositive threshold
`0`. -/
theorem zero_factor_counterexample :
    (¬ FeasibleThrough (fun _ => (0 : ℝ)) (fun _ => 0)
      (fun n => if n = 1 then 1 else 0) 0 1) ∧
    requiredFloor (fun _ => (0 : ℝ)) (fun _ => 0)
      (fun n => if n = 1 then 1 else 0) 1 ≤ 0 := by
  constructor
  · intro h
    have h1 := h 1 le_rfl
    norm_num [accountFrom] at h1
  · norm_num [requiredFloor]

end SafeAgents.TwoRates.Section9RequiredFloor
