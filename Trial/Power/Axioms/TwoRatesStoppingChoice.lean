import Mathlib

/-!
# Section 9(C): finite-horizon Bellman choice on a finite chain

On the finite chain `0, 1, ..., N`, at date `n` a plan may stop and receive
`u n`, or wait one step and receive `r n` times the value of a plan from
`n + 1`.  The account from a stopping plan stopping at date `k ≥ n` is

`discProd r n k * u k = (r n * r (n+1) * ... * r (k-1)) * u k`.

`bestValue N u r n` is the best value over all stopping dates (and hence over
all stopping plans).  This file proves:

* `bestValue_succ`: `bestValue N u r n = max (u n) (r n * bestValue N u r (n+1))`
  for `n < N`, and `bestValue_at_horizon` at `N`;
* `planValue_le_bestValue` / `exists_planValue_eq_bestValue`: the Bellman value
  is exactly the maximum over all stopping plans;
* `bellmanValue_eq_bestValue`: the backward recursion `V_n = max(u_n, r_n V_{n+1})`
  agrees with the plan-value supremum;
* `greedyPlan_value`: the step-by-step plan which stops exactly when
  `u n ≥ r n * bestValue N u r (n + 1)` attains the best value, so the local
  step-by-step choice equals the whole optimal plan.
-/

namespace SafeAgents.TwoRates.SectionNineChoice

open Finset

/-- The discount product over the dates `n, n+1, ..., k-1`. -/
noncomputable def discProd (r : ℕ → ℝ) (n k : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ico n k, r j

@[simp] theorem discProd_self (r : ℕ → ℝ) (n : ℕ) : discProd r n n = 1 := by
  simp [discProd]

/-- Splitting off the first factor of a nonempty discount product. -/
theorem discProd_succ {r : ℕ → ℝ} {n k : ℕ} (hnk : n < k) :
    discProd r n k = r n * discProd r (n + 1) k := by
  have hIco : Finset.Ico n k = insert n (Finset.Ico (n + 1) k) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [discProd, hIco, Finset.prod_insert]
  · simp [discProd]
  · simp

theorem discProd_nonneg {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n) (n k : ℕ) :
    0 ≤ discProd r n k := by
  exact Finset.prod_nonneg (fun j _ => hr j)

/-- A stopping plan on the finite chain with horizon `N`, starting at `n`.
It either stops immediately, or waits one step while `n < N` and continues
with a plan from `n + 1`.  (When `n ≤ N`, every plan stops at some date
`k ∈ [n, N]`; see `Plan.value_eq_stopValue`.) -/
inductive Plan (N : ℕ) : ℕ → Type where
  | stop {n : ℕ} : Plan N n
  | wait {n : ℕ} (h : n < N) (p : Plan N (n + 1)) : Plan N n

/-- The value of a stopping plan: stop gives `u n`; wait gives `r n` times
the value of the continuation. -/
noncomputable def Plan.value {N : ℕ} (u r : ℕ → ℝ) : {n : ℕ} → Plan N n → ℝ
  | n, .stop => u n
  | n, .wait _ p => r n * Plan.value u r p

@[simp] theorem Plan.value_stop {N n : ℕ} (u r : ℕ → ℝ) :
    (Plan.stop (N := N) (n := n)).value u r = u n := rfl

@[simp] theorem Plan.value_wait {N n : ℕ} (u r : ℕ → ℝ) (h : n < N)
    (p : Plan N (n + 1)) :
    (Plan.wait (N := N) (n := n) h p).value u r = r n * p.value u r := rfl

/-- Every stopping plan has a stopping date `k ∈ [n, N]`, and its value is the
discounted reward at that date. -/
theorem Plan.value_eq_stopValue {N : ℕ} (u r : ℕ → ℝ) :
    ∀ {n : ℕ} (p : Plan N n), n ≤ N →
      ∃ k, n ≤ k ∧ k ≤ N ∧ p.value u r = discProd r n k * u k
  | n, .stop, hn => ⟨n, le_rfl, hn, by simp [discProd]⟩
  | n, .wait h p, _ => by
      obtain ⟨k, hnk, hkN, hval⟩ :=
        Plan.value_eq_stopValue (N := N) u r (n := n + 1) p (Nat.succ_le_of_lt h)
      refine ⟨k, by omega, hkN, ?_⟩
      rw [Plan.value_wait, hval]
      have hlt : n < k := by omega
      rw [discProd_succ (r := r) hlt]
      ring

/-- A plan that waits `d` times and then stops at `n + d`. -/
def Plan.ofDepth (N : ℕ) (n : ℕ) : (d : ℕ) → n + d ≤ N → Plan N n
  | 0, _ => .stop
  | d + 1, h => .wait (by omega) (Plan.ofDepth N (n + 1) d (by omega))

theorem Plan.ofDepth_value (u r : ℕ → ℝ) (N n d : ℕ) (h : n + d ≤ N) :
    (Plan.ofDepth N n d h).value u r =
      discProd r n (n + d) * u (n + d) := by
  induction d generalizing n with
  | zero => simp [Plan.ofDepth, discProd]
  | succ d ih =>
      rw [Plan.ofDepth]
      rw [Plan.value_wait]
      have hcall := ih (n + 1) (by omega)
      rw [hcall]
      have hsum : n + 1 + d = n + (d + 1) := by omega
      rw [hsum]
      rw [← mul_assoc, ← discProd_succ (r := r) (n := n) (k := n + (d + 1)) (by omega)]

/-- The plan that goes directly to stopping date `k ∈ [n, N]`. -/
def Plan.ofDate (N n k : ℕ) (hnk : n ≤ k) (hkN : k ≤ N) : Plan N n :=
  Plan.ofDepth N n (k - n) (by omega)

theorem Plan.ofDate_value (u r : ℕ → ℝ) (N n k : ℕ)
    (hnk : n ≤ k) (hkN : k ≤ N) :
    (Plan.ofDate N n k hnk hkN).value u r = discProd r n k * u k := by
  unfold Plan.ofDate
  rw [Plan.ofDepth_value]
  have hnk' : n + (k - n) = k := by omega
  rw [hnk']

/-- The best value over all stopping dates `k ∈ [n, N]`. -/
noncomputable def bestValue (N : ℕ) (u r : ℕ → ℝ) (n : ℕ) : ℝ :=
  if hn : n ≤ N then
    (Finset.Icc n N).sup' ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
      (fun k => discProd r n k * u k)
  else 0

theorem bestValue_of_le {N n : ℕ} (hn : n ≤ N) (u r : ℕ → ℝ) :
    bestValue N u r n =
      (Finset.Icc n N).sup' ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
        (fun k => discProd r n k * u k) := by
  simp [bestValue, hn]

/-- Any stopping date gives a value no larger than `bestValue`. -/
theorem le_bestValue {N n k : ℕ} (hn : n ≤ N) (hnk : n ≤ k) (hkN : k ≤ N)
    (u r : ℕ → ℝ) :
    discProd r n k * u k ≤ bestValue N u r n := by
  rw [bestValue_of_le hn]
  exact Finset.le_sup' (fun k => discProd r n k * u k)
    (Finset.mem_Icc.mpr ⟨hnk, hkN⟩)

/-- `bestValue` is the least upper bound of all stopping-date values. -/
theorem bestValue_le {N n : ℕ} (hn : n ≤ N) (u r : ℕ → ℝ) {C : ℝ}
    (hC : ∀ k, n ≤ k → k ≤ N → discProd r n k * u k ≤ C) :
    bestValue N u r n ≤ C := by
  rw [bestValue_of_le hn]
  exact Finset.sup'_le _ _ (fun k hk =>
    hC k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)

@[simp] theorem bestValue_at_horizon (N : ℕ) (u r : ℕ → ℝ) :
    bestValue N u r N = u N := by
  rw [bestValue_of_le le_rfl]
  simp [discProd]

/-- **The Bellman recursion** on the finite chain: with nonnegative factors,
`V n = max (u n) (r n * V (n + 1))`. -/
theorem bestValue_succ {N n : ℕ} (hn : n < N) (u r : ℕ → ℝ)
    (hr : 0 ≤ r n) :
    bestValue N u r n = max (u n) (r n * bestValue N u r (n + 1)) := by
  have hnN : n ≤ N := le_of_lt hn
  have hn1N : n + 1 ≤ N := hn
  apply le_antisymm
  · apply bestValue_le hnN u r
    intro k hnk hkN
    rcases eq_or_lt_of_le hnk with rfl | hlt
    · simp only [discProd_self, one_mul]
      exact le_max_left (u n) (r n * bestValue N u r (n + 1))
    · have hk1 : n + 1 ≤ k := hlt
      have hval : discProd r n k * u k =
          r n * (discProd r (n + 1) k * u k) := by
        rw [discProd_succ (r := r) hlt]
        ring
      rw [hval]
      calc r n * (discProd r (n + 1) k * u k)
          ≤ r n * bestValue N u r (n + 1) := by
              exact mul_le_mul_of_nonneg_left
                (le_bestValue hn1N hk1 hkN u r) hr
        _ ≤ max (u n) (r n * bestValue N u r (n + 1)) := le_max_right _ _
  · apply max_le
    · have h := le_bestValue (N := N) (n := n) (k := n) hnN le_rfl hnN u r
      simpa [discProd] using h
    · by_cases hr0 : r n = 0
      · rw [hr0, zero_mul]
        have h := le_bestValue (N := N) (n := n) (k := n + 1) hnN
          (Nat.le_succ n) hn1N u r
        have hzero : discProd r n (n + 1) = 0 := by
          rw [discProd_succ (r := r) (Nat.lt_succ_self n), hr0, zero_mul]
        rwa [hzero, zero_mul] at h
      · have hdiv : bestValue N u r (n + 1) ≤ bestValue N u r n / r n := by
          apply bestValue_le hn1N u r
          intro k hk1 hkN
          have hval : discProd r (n + 1) k * u k =
              (discProd r n k * u k) / r n := by
            have hlt : n < k := by omega
            rw [discProd_succ (r := r) hlt]
            field_simp [hr0]
          rw [hval]
          exact div_le_div_of_nonneg_right
            (le_bestValue hnN (by omega) hkN u r) hr
        calc r n * bestValue N u r (n + 1)
            ≤ r n * (bestValue N u r n / r n) :=
                mul_le_mul_of_nonneg_left hdiv hr
          _ = bestValue N u r n := by
                field_simp [hr0]

/-- **All plans are dominated by `bestValue`.** -/
theorem planValue_le_bestValue {N n : ℕ} (hn : n ≤ N) (u r : ℕ → ℝ)
    (p : Plan N n) :
    p.value u r ≤ bestValue N u r n := by
  obtain ⟨k, hnk, hkN, hval⟩ := Plan.value_eq_stopValue u r p hn
  rw [hval]
  exact le_bestValue hn hnk hkN u r

/-- **Some plan attains `bestValue`** (the best stopping date). -/
theorem exists_planValue_eq_bestValue {N n : ℕ} (hn : n ≤ N) (u r : ℕ → ℝ) :
    ∃ p : Plan N n, p.value u r = bestValue N u r n := by
  classical
  let s : Finset ℕ := Finset.Icc n N
  have hs : s.Nonempty := ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  obtain ⟨k, hks, hkmax⟩ := Finset.exists_mem_eq_sup' hs (fun k => discProd r n k * u k)
  have hk := Finset.mem_Icc.mp hks
  refine ⟨Plan.ofDate N n k hk.1 hk.2, ?_⟩
  rw [Plan.ofDate_value]
  have hbv : bestValue N u r n = s.sup' hs (fun k => discProd r n k * u k) :=
    bestValue_of_le hn u r
  rw [hbv]
  exact hkmax.symm

/-- **`bestValue` is exactly the best value over all stopping plans**: it is
the least upper bound of plan values. -/
theorem bestValue_le_iff {N n : ℕ} (hn : n ≤ N) (u r : ℕ → ℝ) {C : ℝ} :
    bestValue N u r n ≤ C ↔ ∀ p : Plan N n, p.value u r ≤ C := by
  constructor
  · intro h p
    exact (planValue_le_bestValue hn u r p).trans h
  · intro h
    obtain ⟨p, hp⟩ := exists_planValue_eq_bestValue hn u r
    rw [← hp]
    exact h p

/-- **`bestValue` is the greatest value over all stopping plans**: it dominates
every plan value and is attained by a plan. -/
theorem bestValue_isGreatest {N n : ℕ} (hn : n ≤ N) (u r : ℕ → ℝ) :
    (∀ p : Plan N n, p.value u r ≤ bestValue N u r n) ∧
      ∃ p : Plan N n, p.value u r = bestValue N u r n :=
  ⟨planValue_le_bestValue hn u r, exists_planValue_eq_bestValue hn u r⟩

/-- The backward Bellman recursion `V_N = u N`, `V_n = max(u_n, r_n V_{n+1})`,
indexed by the number `d` of remaining steps after `n`. -/
noncomputable def bellmanValue (u r : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => u n
  | d + 1, n => max (u n) (r n * bellmanValue u r d (n + 1))

/-- The backward recursion over `d` steps equals the best value over all
stopping plans with horizon `n + d`. -/
theorem bellmanValue_eq_bestValue (u r : ℕ → ℝ) (hr : ∀ k, 0 ≤ r k) :
    ∀ (d n : ℕ), bellmanValue u r d n = bestValue (n + d) u r n
  | 0, n => by
      simp [bellmanValue, bestValue_at_horizon]
  | d + 1, n => by
      rw [bellmanValue]
      rw [bellmanValue_eq_bestValue u r hr d (n + 1)]
      have hstep := bestValue_succ (N := n + (d + 1)) (n := n) (u := u) (r := r)
        (by omega) (hr n)
      have hidx : n + 1 + d = n + (d + 1) := by omega
      rw [hidx]
      exact hstep.symm

/-- The greedy decision tree, indexed by the number `d` of dates remaining
after `n`: stop if `u n ≥ r n * bestValue (n + 1)`, otherwise wait and use
the greedy plan from `n + 1`. -/
noncomputable def greedyAux (N : ℕ) (u r : ℕ → ℝ) :
    (d : ℕ) → (n : ℕ) → n + d = N → Plan N n
  | 0, _, _ => Plan.stop
  | d + 1, n, h =>
      if _hstop : r n * bestValue N u r (n + 1) ≤ u n then
        Plan.stop
      else
        Plan.wait (by omega) (greedyAux N u r d (n + 1) (by omega))

/-- The step-by-step greedy plan from date `n`, defined whenever `n ≤ N`. -/
noncomputable def greedyPlan (N : ℕ) (u r : ℕ → ℝ) (n : ℕ) : Plan N n :=
  if hn : n ≤ N then greedyAux N u r (N - n) n (by omega) else Plan.stop

theorem greedyAux_value (N : ℕ) (u r : ℕ → ℝ) (hr : ∀ k, 0 ≤ r k) :
    ∀ (d n : ℕ) (h : n + d = N),
      (greedyAux N u r d n h).value u r = bestValue N u r n
  | 0, n, h => by
      have hnN : n = N := by omega
      subst hnN
      simp [greedyAux, bestValue_at_horizon]
  | d + 1, n, h => by
      have hlt : n < N := by omega
      simp only [greedyAux]
      by_cases hstop : r n * bestValue N u r (n + 1) ≤ u n
      · rw [dite_eq_left hstop, Plan.value_stop]
        have hstep := bestValue_succ (N := N) (n := n) (u := u) (r := r) hlt (hr n)
        rw [hstep, max_eq_left hstop]
      · rw [dite_eq_right hstop, Plan.value_wait]
        have ih := greedyAux_value N u r hr d (n + 1) (by omega)
        rw [ih]
        have hstep := bestValue_succ (N := N) (n := n) (u := u) (r := r) hlt (hr n)
        rw [hstep, max_eq_right (le_of_not_ge hstop)]

/-- **Step-by-step equals the whole plan**: the greedy plan, deciding at each
date whether to stop or wait using only `u n`, `r n`, and the Bellman value
`bestValue (n + 1)`, attains `bestValue`. -/
theorem greedyPlan_value (N : ℕ) (u r : ℕ → ℝ) (hr : ∀ k, 0 ≤ r k) :
    ∀ n : ℕ, n ≤ N → (greedyPlan N u r n).value u r = bestValue N u r n := by
  intro n hn
  simp only [greedyPlan]
  rw [dite_eq_left hn]
  exact greedyAux_value N u r hr (N - n) n (by omega)

/-- **The Bellman principle of optimality for a waiting step**: if a plan that
waits at `n < N` is optimal from `n`, and `r n > 0`, then its continuation is
optimal from `n + 1`. -/
theorem optimalPlan_wait_tail {N n : ℕ} (hn : n < N) (u r : ℕ → ℝ)
    (hrpos : 0 < r n) (p : Plan N (n + 1))
    (hp : (Plan.wait hn p).value u r = bestValue N u r n) :
    p.value u r = bestValue N u r (n + 1) := by
  have hstep := bestValue_succ (N := N) (n := n) (u := u) (r := r) hn hrpos.le
  rw [Plan.value_wait, hstep] at hp
  have hle_p : p.value u r ≤ bestValue N u r (n + 1) :=
    planValue_le_bestValue (Nat.succ_le_of_lt hn) u r p
  have hge_r : r n * bestValue N u r (n + 1) ≤ r n * p.value u r := by
    rw [hp]
    exact le_max_right (u n) (r n * bestValue N u r (n + 1))
  have hge : bestValue N u r (n + 1) ≤ p.value u r :=
    le_of_mul_le_mul_left hge_r hrpos
  exact le_antisymm hle_p hge

end SafeAgents.TwoRates.SectionNineChoice


