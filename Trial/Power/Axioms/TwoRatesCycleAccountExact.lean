import Trial.Power.Axioms.TwoRatesCycleAccountCriticalBounded

/-!
# Exactly when the accounts on a finite graph are bounded

The account of `notes/two-rates.md`, Section 9, on a finite directed graph: increments `u ≥ 0` at
the states and factors `ρ ≥ 0` at the steps. `TwoRatesCycleAccountCriticalBounded.lean` has a
sufficient condition for a common bound of the accounts of all finite plays from `s₀`, and
`TwoRatesCycleAccountUnbounded.lean` a sufficient condition for its absence. They leave a gap: a
cycle with a product above one does no harm if it is only ever entered with the account zero and
adds nothing itself. This file closes the gap.

* `account_bounded_iff_cycles`: the accounts have a common bound exactly if no closed play at a
  state that some play reaches with a positive account has a product above one, or the product one
  and a positive gain.
* `account_bounded_iff_simpleCycles`: for the products it is enough to look at simple cycles.
* `account_bounded_iff_of_pos`: if all increments are positive, the accounts have a common bound
  exactly if every simple cycle that can be reached has a product below one. On a mere wait this is
  Axiom A (`account_mere_wait_bounded_iff`).
* `account_bounded_iff_weight_lt`: the same with the factors `w / (g * p)` of the model: each
  round has to weigh less in the count than its discount times its probability.
* `chanceFactor`, `account_le_of_chance`: if goals are courses of events, a step by chance with the
  probability `p` and the length `D` has the weight `e^(−ζ ω_H D) p^ζ`. For `ζ ≥ 1` Axiom A then
  bounds the account on every play, however unlikely its steps are; for `ζ < 1` a round that is
  unlikely enough has a product above one (`exists_one_lt_chanceFactor`).
-/

namespace SafeAgents.TwoRates.CycleAccountExact

open SafeAgents.TwoRates.FiniteHeightAccount
open SafeAgents.TwoRates.CycleErasure
open SafeAgents.TwoRates.CycleAccountBounded
open SafeAgents.TwoRates.CycleAccountUnbounded (prod cycleGain append account_append_cycle
  cycleGain_nonneg account_pos_of_cycleGain_pos unbounded_of_prod_eq_one prod_nonneg
  repeatCycle account_repeatCycle_succ)
open SafeAgents.TwoRates.CycleAccountCritical
open SafeAgents.TwoRates.CriticalContribution

universe u

variable {σ : Type u} {step : σ → σ → Prop}

/-- The accounts of all finite plays from `s₀` have a common bound.
Arguments: `step` the steps of the graph, `u` the increments, `ρ` the factors, `s₀` the start. -/
def AccountsBounded (step : σ → σ → Prop) (u : σ → ℝ) (ρ : σ → σ → ℝ) (s₀ : σ) : Prop :=
  ∃ C : ℝ, ∀ t : σ, ∀ p : FinitePlay step s₀ t, p.account u ρ ≤ C

/-- Some finite play from `s₀` reaches `v` with a positive account.
Arguments: `step`, `u`, `ρ`, `s₀` as above, `v` the state. -/
def ReachedWithCredit (step : σ → σ → Prop) (u : σ → ℝ) (ρ : σ → σ → ℝ) (s₀ v : σ) : Prop :=
  ∃ p : FinitePlay step s₀ v, 0 < p.account u ρ

/-- The factors with zero on every step that leaves a state which is never reached with a positive
account. Arguments: `step`, `u`, `ρ`, `s₀` as above. -/
noncomputable def creditFactor (step : σ → σ → Prop) (u : σ → ℝ) (ρ : σ → σ → ℝ) (s₀ : σ) :
    σ → σ → ℝ := by
  classical
  exact fun s t => if ReachedWithCredit step u ρ s₀ s then ρ s t else 0

theorem creditFactor_of_reached {u : σ → ℝ} {ρ : σ → σ → ℝ} {s₀ s : σ}
    (h : ReachedWithCredit step u ρ s₀ s) (t : σ) :
    creditFactor step u ρ s₀ s t = ρ s t := by
  simp [creditFactor, h]

theorem creditFactor_of_not_reached {u : σ → ℝ} {ρ : σ → σ → ℝ} {s₀ s : σ}
    (h : ¬ ReachedWithCredit step u ρ s₀ s) (t : σ) :
    creditFactor step u ρ s₀ s t = 0 := by
  simp [creditFactor, h]

theorem creditFactor_nonneg {u : σ → ℝ} {ρ : σ → σ → ℝ} (hρ : ∀ s t, 0 ≤ ρ s t) (s₀ s t : σ) :
    0 ≤ creditFactor step u ρ s₀ s t := by
  by_cases h : ReachedWithCredit step u ρ s₀ s
  · rw [creditFactor_of_reached h]; exact hρ s t
  · rw [creditFactor_of_not_reached h]

/-- **The changed factors give every play from the start the same account.** Where a factor was
changed, the account that it multiplies is zero.
Arguments: `hu`, `hρ` increments and factors are not negative; `p` a play from `s₀`. -/
theorem account_creditFactor (u : σ → ℝ) (ρ : σ → σ → ℝ) (hu : ∀ s, 0 ≤ u s)
    (hρ : ∀ s t, 0 ≤ ρ s t) {s₀ t : σ} (p : FinitePlay step s₀ t) :
    p.account u (creditFactor step u ρ s₀) = p.account u ρ := by
  induction p with
  | start => rfl
  | @extend t v p h ih =>
      rw [FinitePlay.account_extend, FinitePlay.account_extend, ih]
      by_cases hr : ReachedWithCredit step u ρ s₀ t
      · rw [creditFactor_of_reached hr]
      · have h0 : p.account u ρ = 0 :=
          le_antisymm (not_lt.mp fun hp => hr ⟨p, hp⟩) (p.account_nonneg u ρ hu hρ)
        rw [h0]; ring

/-- A play whose product under the changed factors is not zero has the product and the account of
the old factors, and it starts with credit unless it has no step.
Arguments: `c` a play from any state, `h` its changed product is not zero. -/
theorem creditFactor_play (u : σ → ℝ) (ρ : σ → σ → ℝ) (s₀ : σ) {s t : σ}
    (c : FinitePlay step s t) (h : prod (creditFactor step u ρ s₀) c ≠ 0) :
    prod (creditFactor step u ρ s₀) c = prod ρ c ∧
      c.account u (creditFactor step u ρ s₀) = c.account u ρ ∧
      (0 < c.length → ReachedWithCredit step u ρ s₀ s) := by
  induction c with
  | start => exact ⟨rfl, rfl, fun h0 => absurd h0 (by simp)⟩
  | @extend t v c hstep ih =>
      rw [CycleAccountUnbounded.prod_extend] at h
      have hf : creditFactor step u ρ s₀ t v ≠ 0 := left_ne_zero_of_mul h
      have hc : prod (creditFactor step u ρ s₀) c ≠ 0 := right_ne_zero_of_mul h
      have hr : ReachedWithCredit step u ρ s₀ t := by
        by_contra hn
        exact hf (creditFactor_of_not_reached hn v)
      obtain ⟨h1, h2, h3⟩ := ih hc
      refine ⟨?_, ?_, fun _ => ?_⟩
      · rw [CycleAccountUnbounded.prod_extend, CycleAccountUnbounded.prod_extend, h1,
          creditFactor_of_reached hr]
      · rw [FinitePlay.account_extend, FinitePlay.account_extend, h2, creditFactor_of_reached hr]
      · rcases Nat.eq_zero_or_pos c.length with h0 | h0
        · cases c with
          | start => exact hr
          | extend c' h' => simp at h0
        · exact h3 h0

/-- **A product above one at a state that is reached with credit.** The round multiplies the
credit each time, so the accounts have no common bound.
Arguments: `hu`, `hρ` nonnegative data; `hr` the state is reached with credit; `c` the round,
`hP` its product is above one. -/
theorem not_bounded_of_one_lt_prod (u : σ → ℝ) (ρ : σ → σ → ℝ) (hu : ∀ s, 0 ≤ u s)
    (hρ : ∀ s t, 0 ≤ ρ s t) {s₀ v : σ} (hr : ReachedWithCredit step u ρ s₀ v)
    (c : FinitePlay step v v) (hP : 1 < prod ρ c) : ¬ AccountsBounded step u ρ s₀ := by
  rintro ⟨C, hC⟩
  obtain ⟨p, hp⟩ := hr
  have hgrow : ∀ n : ℕ, prod ρ c ^ n * p.account u ρ ≤ (repeatCycle p c n).account u ρ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [account_repeatCycle_succ]
        have hg := cycleGain_nonneg u ρ hu hρ c
        have := mul_le_mul_of_nonneg_left ih (prod_nonneg ρ hρ c)
        rw [pow_succ]
        nlinarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / p.account u ρ) hP
  have h1 : C < prod ρ c ^ n * p.account u ρ := (div_lt_iff₀ hp).mp hn
  exact absurd (hC v (repeatCycle p c n)) (not_le.mpr (h1.trans_le (hgrow n)))

/-- **Sufficient, for simple cycles.** If every simple cycle whose states are all reached with
credit has a product of at most one, and a round with the product one at such a state adds
nothing, then the accounts have a common bound.
Arguments: `hu`, `hρ` nonnegative data; `hcycles`, `hcritical` the two conditions. -/
theorem accountsBounded_of_simpleCycles [Fintype σ] (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (hu : ∀ s, 0 ≤ u s) (hρ : ∀ s t, 0 ≤ ρ s t) {s₀ : σ}
    (hcycles : ∀ c : List σ, IsSimpleCycle step c →
      (∀ v ∈ c, ReachedWithCredit step u ρ s₀ v) → edgeProd ρ (closeCycle c) ≤ 1)
    (hcritical : ∀ (v : σ) (c : FinitePlay step v v), ReachedWithCredit step u ρ s₀ v →
      0 < c.length → prod ρ c = 1 → cycleGain u ρ c = 0) :
    AccountsBounded step u ρ s₀ := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, ∀ v, u v ≤ M := by
    obtain ⟨M, hM⟩ := (Set.finite_range u).bddAbove
    exact ⟨M, fun v => hM ⟨v, rfl⟩⟩
  obtain ⟨R, hR⟩ : ∃ R, ∀ x : σ × σ, creditFactor step u ρ s₀ x.1 x.2 ≤ R := by
    obtain ⟨R, hR⟩ := (Set.finite_range
      fun x : σ × σ => creditFactor step u ρ s₀ x.1 x.2).bddAbove
    exact ⟨R, fun x => hR ⟨x, rfl⟩⟩
  suffices hmain : AccountsBounded step u (creditFactor step u ρ s₀) s₀ by
    obtain ⟨C, hC⟩ := hmain
    exact ⟨C, fun t p => (account_creditFactor u ρ hu hρ p) ▸ hC t p⟩
  refine CriticalBoundedDone.account_bounded_of_reachable_simpleCycles_le_one_of_cycleGain_eq_zero
    step u (creditFactor step u ρ s₀) s₀ hu hM (creditFactor_nonneg hρ s₀)
    (fun a b => hR (a, b)) ?_ ?_
  · -- simple cycles: either all states are reached with credit, or the product is zero
    intro c hc _
    by_cases hall : ∀ v ∈ c, ReachedWithCredit step u ρ s₀ v
    · have heq : ∀ l : List σ, (∀ v ∈ l, ReachedWithCredit step u ρ s₀ v) →
          edgeProd (creditFactor step u ρ s₀) l = edgeProd ρ l := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons a l ih =>
            intro hl
            cases l with
            | nil => rfl
            | cons b l =>
                rw [edgeProd_cons_cons, edgeProd_cons_cons,
                  ih fun v hv => hl v (List.mem_cons_of_mem a hv),
                  creditFactor_of_reached (hl a (by simp))]
      rw [heq _ fun v hv => ?_]
      · exact hcycles c hc hall
      · rcases List.mem_append.mp hv with h | h
        · exact hall v h
        · exact hall v (List.mem_of_mem_take h)
    · push Not at hall
      obtain ⟨w, hw, hwn⟩ := hall
      have hzero : ∀ l : List σ, ∀ z : σ, w ∈ l →
          edgeProd (creditFactor step u ρ s₀) (l ++ [z]) = 0 := by
        intro l z
        induction l with
        | nil => intro h; simp at h
        | cons a l ih =>
            intro h
            rcases List.mem_cons.mp h with rfl | h
            · cases l with
              | nil => simp [creditFactor_of_not_reached hwn]
              | cons b l =>
                  simp only [List.cons_append, edgeProd_cons_cons,
                    creditFactor_of_not_reached hwn, zero_mul]
            · cases l with
              | nil => simp at h
              | cons b l =>
                  have := ih h
                  simp only [List.cons_append] at this ⊢
                  rw [edgeProd_cons_cons, this, mul_zero]
      cases c with
      | nil => simp at hw
      | cons a l =>
          have h0 := hzero (a :: l) a hw
          rw [closeCycle_cons]
          simp only [List.cons_append] at h0
          rw [h0]
          exact zero_le_one
  · intro v c _ hlen hone
    obtain ⟨h1, h2, h3⟩ := creditFactor_play u ρ s₀ c (by rw [hone]; exact one_ne_zero)
    have hg := hcritical v c (h3 hlen) hlen (h1 ▸ hone)
    unfold cycleGain at hg ⊢
    rw [h1, h2]
    exact hg

/-- **Exactly when the accounts are bounded.** On a finite graph with increments and factors that
are not negative, the accounts of all finite plays from `s₀` have a common bound if and only if
every round at a state that is reached with a positive account has a product of at most one, and
adds nothing if its product is one.
Arguments: `hu`, `hρ` nonnegative data; `s₀` the start. -/
theorem account_bounded_iff_cycles [Fintype σ] (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (hu : ∀ s, 0 ≤ u s) (hρ : ∀ s t, 0 ≤ ρ s t) (s₀ : σ) :
    AccountsBounded step u ρ s₀ ↔
      ∀ (v : σ) (c : FinitePlay step v v), ReachedWithCredit step u ρ s₀ v → 0 < c.length →
        prod ρ c ≤ 1 ∧ (prod ρ c = 1 → cycleGain u ρ c = 0) := by
  constructor
  · intro hb v c hr _
    refine ⟨not_lt.mp fun hP => not_bounded_of_one_lt_prod u ρ hu hρ hr c hP hb, fun hP => ?_⟩
    by_contra hg
    have hpos : 0 < cycleGain u ρ c := lt_of_le_of_ne (cycleGain_nonneg u ρ hu hρ c) (Ne.symm hg)
    obtain ⟨C, hC⟩ := hb
    obtain ⟨p, _⟩ := hr
    obtain ⟨t, q, hq⟩ := unbounded_of_prod_eq_one u ρ p c hP hpos C
    exact absurd (hC t q) (not_le.mpr hq)
  · intro h
    refine accountsBounded_of_simpleCycles u ρ hu hρ ?_ fun v c hr hlen => (h v c hr hlen).2
    intro c hc hr
    obtain ⟨_, hne, hchain⟩ := hc
    cases c with
    | nil => exact absurd rfl hne
    | cons a l =>
        rw [closeCycle_cons] at hchain ⊢
        have hend : endpoint a (l ++ [a]) = a := endpoint_append_singleton a a l
        have hplay : ∃ c : FinitePlay step a a, prod ρ c = edgeProd ρ (a :: (l ++ [a])) ∧
            0 < c.length := by
          refine ⟨@Eq.rec σ (endpoint a (l ++ [a])) (fun b _ => FinitePlay step a b)
            (playOfChain a (l ++ [a]) hchain) a hend, ?_, ?_⟩
          · rw [eqRec_target_prod, prod_playOfChain]
          · rw [eqRec_target_length, length_playOfChain]; simp
        obtain ⟨c, hcp, hcl⟩ := hplay
        rw [← hcp]
        exact (h a c (hr a (by simp)) hcl).1

/-- **Simple cycles are enough for the products.** The same criterion with the first condition
asked only for simple cycles (lists of distinct states) whose states are reached with credit.
Arguments: `hu`, `hρ` nonnegative data; `s₀` the start. -/
theorem account_bounded_iff_simpleCycles [Fintype σ] (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (hu : ∀ s, 0 ≤ u s) (hρ : ∀ s t, 0 ≤ ρ s t) (s₀ : σ) :
    AccountsBounded step u ρ s₀ ↔
      (∀ c : List σ, IsSimpleCycle step c → (∀ v ∈ c, ReachedWithCredit step u ρ s₀ v) →
        edgeProd ρ (closeCycle c) ≤ 1) ∧
      ∀ (v : σ) (c : FinitePlay step v v), ReachedWithCredit step u ρ s₀ v → 0 < c.length →
        prod ρ c = 1 → cycleGain u ρ c = 0 := by
  refine ⟨fun hb => ?_, fun h => accountsBounded_of_simpleCycles u ρ hu hρ h.1 h.2⟩
  have h := (account_bounded_iff_cycles u ρ hu hρ s₀).mp hb
  refine ⟨?_, fun v c hr hlen => (h v c hr hlen).2⟩
  intro c hc hr
  obtain ⟨_, hne, hchain⟩ := hc
  cases c with
  | nil => exact absurd rfl hne
  | cons a l =>
      rw [closeCycle_cons] at hchain ⊢
      have hend : endpoint a (l ++ [a]) = a := endpoint_append_singleton a a l
      have := (h a (@Eq.rec σ (endpoint a (l ++ [a])) (fun b _ => FinitePlay step a b)
        (playOfChain a (l ++ [a]) hchain) a hend) (hr a (by simp))
        (by rw [eqRec_target_length, length_playOfChain]; simp)).1
      rwa [eqRec_target_prod, prod_playOfChain] at this

/-- **Positive increments.** If every increment is positive, the accounts of all finite plays from
`s₀` have a common bound exactly if every simple cycle that can be reached from `s₀` has a product
below one.
Arguments: `hu` the increments are positive, `hρ0` the factors are not negative; `s₀` the start. -/
theorem account_bounded_iff_of_pos [Fintype σ] (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (hu : ∀ s, 0 < u s) (hρ0 : ∀ s t, 0 ≤ ρ s t) (s₀ : σ) :
    AccountsBounded step u ρ s₀ ↔
      ∀ c : List σ, IsSimpleCycle step c → (∀ v ∈ c, Relation.ReflTransGen step s₀ v) →
        edgeProd ρ (closeCycle c) < 1 := by
  have hu0 : ∀ s, 0 ≤ u s := fun s => (hu s).le
  have hcredit : ∀ {v : σ}, Relation.ReflTransGen step s₀ v →
      ReachedWithCredit step u ρ s₀ v := by
    intro v hv
    have : Nonempty (FinitePlay step s₀ v) := by
      induction hv with
      | refl => exact ⟨.start s₀⟩
      | tail _ h ih => exact ih.elim fun p => ⟨p.extend h⟩
    obtain ⟨p⟩ := this
    exact ⟨p, (hu v).trans_le (CycleAccountUnbounded.increment_target_le_account u ρ hu0 hρ0 p)⟩
  have hgain : ∀ {v : σ} (c : FinitePlay step v v), 0 < c.length → 0 < cycleGain u ρ c := by
    intro v c hlen
    cases c with
    | start => simp at hlen
    | @extend t _ q h =>
        unfold cycleGain
        rw [FinitePlay.account_extend, CycleAccountUnbounded.prod_extend]
        have h1 := CycleAccountUnbounded.account_sub_prod_mul_source_nonneg u ρ hu0 hρ0 q
        have h2 := mul_nonneg (hρ0 t v) h1
        nlinarith [hu v]
  constructor
  · intro hb c hc hreach
    obtain ⟨h1, h2⟩ := (account_bounded_iff_simpleCycles u ρ hu0 hρ0 s₀).mp hb
    refine lt_of_le_of_ne (h1 c hc fun v hv => hcredit (hreach v hv)) fun hone => ?_
    obtain ⟨_, hne, hchain⟩ := hc
    cases c with
    | nil => exact absurd rfl hne
    | cons a l =>
        rw [closeCycle_cons] at hchain hone
        have hend : endpoint a (l ++ [a]) = a := endpoint_append_singleton a a l
        have hlen : 0 < (@Eq.rec σ (endpoint a (l ++ [a])) (fun b _ => FinitePlay step a b)
            (playOfChain a (l ++ [a]) hchain) a hend).length := by
          rw [eqRec_target_length, length_playOfChain]; simp
        have h0 := h2 a _ (hcredit (hreach a (by simp))) hlen
          (by rw [eqRec_target_prod, prod_playOfChain]; exact hone)
        exact absurd h0 (hgain _ hlen).ne'
  · intro h
    obtain ⟨M, hM⟩ : ∃ M, ∀ v, u v ≤ M := by
      obtain ⟨M, hM⟩ := (Set.finite_range u).bddAbove
      exact ⟨M, fun v => hM ⟨v, rfl⟩⟩
    obtain ⟨R, hR⟩ : ∃ R, ∀ x : σ × σ, ρ x.1 x.2 ≤ R := by
      obtain ⟨R, hR⟩ := (Set.finite_range fun x : σ × σ => ρ x.1 x.2).bddAbove
      exact ⟨R, fun x => hR ⟨x, rfl⟩⟩
    exact account_bounded_of_reachable_simpleCycles_lt_one step u ρ s₀ hu0 hM hρ0
      (fun a b => hR (a, b)) h

/-- The product of the factors `w / (g * p)` along a list of states. -/
theorem edgeProd_div (w g p : σ → σ → ℝ) (l : List σ) :
    edgeProd (fun s t => w s t / (g s t * p s t)) l =
      edgeProd w l / (edgeProd g l * edgeProd p l) := by
  induction l with
  | nil => simp
  | cons a l ih =>
      cases l with
      | nil => simp
      | cons b l =>
          rw [edgeProd_cons_cons, edgeProd_cons_cons, edgeProd_cons_cons, edgeProd_cons_cons, ih,
            div_mul_div_comm]
          ring_nf

/-- A product of factors that are positive on steps is positive along a walk. -/
theorem edgeProd_pos_of_chain (f : σ → σ → ℝ) (hf : ∀ s t, step s t → 0 < f s t) (l : List σ)
    (hl : l.IsChain step) : 0 < edgeProd f l := by
  induction l with
  | nil => simp
  | cons a l ih =>
      cases l with
      | nil => simp
      | cons b l => exact mul_pos (hf a b hl.rel) (ih hl.tail)

/-- **The condition in the terms of the model.** A step has the weight `w` in the count, the
discount `g` and the probability `p` in the forecast, so the factor of the account is
`w / (g * p)`. If every increment is positive, the accounts of all finite plays from `s₀` have a
common bound exactly if every simple cycle that can be reached from `s₀` weighs less in the count
than its discount times its probability.
Arguments: `hu` the increments are positive; `hw` the weights are not negative; `hg0`, `hp0`
discounts and probabilities are not negative, and by `hg`, `hp` they are positive on steps;
`s₀` the start. -/
theorem account_bounded_iff_weight_lt [Fintype σ] (u : σ → ℝ) (w g p : σ → σ → ℝ)
    (hu : ∀ s, 0 < u s) (hw : ∀ s t, 0 ≤ w s t) (hg0 : ∀ s t, 0 ≤ g s t) (hp0 : ∀ s t, 0 ≤ p s t)
    (hg : ∀ s t, step s t → 0 < g s t) (hp : ∀ s t, step s t → 0 < p s t) (s₀ : σ) :
    AccountsBounded step u (fun s t => w s t / (g s t * p s t)) s₀ ↔
      ∀ c : List σ, IsSimpleCycle step c → (∀ v ∈ c, Relation.ReflTransGen step s₀ v) →
        edgeProd w (closeCycle c) < edgeProd g (closeCycle c) * edgeProd p (closeCycle c) := by
  rw [account_bounded_iff_of_pos u _ hu
    (fun s t => div_nonneg (hw s t) (mul_nonneg (hg0 s t) (hp0 s t))) s₀]
  refine forall_congr' fun c => forall_congr' fun hc => forall_congr' fun _ => ?_
  rw [edgeProd_div, div_lt_one (mul_pos (edgeProd_pos_of_chain g hg _ hc.2.2)
    (edgeProd_pos_of_chain p hp _ hc.2.2))]

/-- The factor of the account on a step by chance, if goals are courses of events: the weight
`e^(−ζ ω_H D) p^ζ` in the count, over the discount `e^(−ω_r D)` times the probability `p`.
Arguments: `ζ`, `ωH`, `ωr` the numbers of the metric, `D` the length and `p` the probability of
the step. -/
noncomputable def chanceFactor (ζ ωH ωr D p : ℝ) : ℝ :=
  Real.exp (-(ζ * ωH * D)) * p ^ ζ / (Real.exp (-(ωr * D)) * p)

theorem chanceFactor_eq {ζ ωH ωr D p : ℝ} (hp : 0 < p) :
    chanceFactor ζ ωH ωr D p = Real.exp (-((ζ * ωH - ωr) * D)) * p ^ (ζ - 1) := by
  unfold chanceFactor
  rw [Real.rpow_sub_one hp.ne', mul_div_mul_comm, ← Real.exp_sub]
  congr 2
  ring

/-- **For `ζ ≥ 1` a step by chance has at most the factor of a certain step.**
Arguments: `hζ` the exponent is at least one; `hp`, `hp1` the probability is positive and at most
one. -/
theorem chanceFactor_le {ζ ωH ωr D p : ℝ} (hζ : 1 ≤ ζ) (hp : 0 < p) (hp1 : p ≤ 1) :
    chanceFactor ζ ωH ωr D p ≤ Real.exp (-((ζ * ωH - ωr) * D)) := by
  rw [chanceFactor_eq hp]
  exact mul_le_of_le_one_right (Real.exp_nonneg _)
    (Real.rpow_le_one hp.le hp1 (sub_nonneg.mpr hζ))

/-- **Axiom A bounds the account on every play if `ζ ≥ 1`.** In any graph whose steps last at
least `D₀ > 0` and have probabilities in `(0, 1]`, increments of at most `M` give accounts of at
most `M / (1 − e^(−(ζ ω_H − ω_r) D₀))`.
Arguments: `hζ`; `hA` Axiom A; `hD₀`, `hD` the steps are not arbitrarily short; `hp`, `hp1` the
probabilities; `hu`, `huM`, `hM` the increments are in `[0, M]`; `q` the play. -/
theorem account_le_of_chance {ζ ωH ωr D₀ M : ℝ} (hζ : 1 ≤ ζ) (hA : ωr < ζ * ωH) (hD₀ : 0 < D₀)
    {D p : σ → σ → ℝ} (hD : ∀ s t, D₀ ≤ D s t) (hp : ∀ s t, 0 < p s t) (hp1 : ∀ s t, p s t ≤ 1)
    {u : σ → ℝ} (hu : ∀ s, 0 ≤ u s) (huM : ∀ s, u s ≤ M) (hM : 0 ≤ M) {s t : σ}
    (q : FinitePlay step s t) :
    q.account u (fun a b => chanceFactor ζ ωH ωr (D a b) (p a b)) ≤
      M * (1 / (1 - Real.exp (-((ζ * ωH - ωr) * D₀)))) := by
  have hpos : 0 < ζ * ωH - ωr := sub_pos.mpr hA
  refine FinitePlay.account_le_inv u _ hu huM hM (Real.exp_nonneg _)
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hpos hD₀)))
    (fun a b => ?_) (fun a b => (chanceFactor_le hζ (hp a b) (hp1 a b)).trans ?_) q
  · rw [chanceFactor_eq (hp a b)]
    exact mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (hp a b).le _)
  · exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hD a b) hpos.le))

/-- **For `ζ < 1` unlikely steps drive the account up.** Whatever the rates and the length of a
step are, there is a probability with which its factor is above one.
Arguments: `hζ` the exponent is below one. -/
theorem exists_one_lt_chanceFactor {ζ : ℝ} (hζ : ζ < 1) (ωH ωr D : ℝ) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ 1 < chanceFactor ζ ωH ωr D p := by
  set E := Real.exp (-((ζ * ωH - ωr) * D)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have h1 : 0 < 1 - ζ := sub_pos.mpr hζ
  -- the probability `min 1 ((E / 2) ^ (1 / (1 − ζ)))`
  refine ⟨min 1 ((E / 2) ^ (1 / (1 - ζ))), lt_min one_pos (Real.rpow_pos_of_pos (by linarith) _),
    min_le_left _ _, ?_⟩
  set p := min 1 ((E / 2) ^ (1 / (1 - ζ))) with hpdef
  have hp : 0 < p := lt_min one_pos (Real.rpow_pos_of_pos (by linarith) _)
  rw [chanceFactor_eq hp, ← hE]
  have hle : p ^ (1 - ζ) ≤ E / 2 := by
    calc p ^ (1 - ζ) ≤ ((E / 2) ^ (1 / (1 - ζ))) ^ (1 - ζ) :=
          Real.rpow_le_rpow hp.le (min_le_right _ _) h1.le
      _ = E / 2 := by
          rw [← Real.rpow_mul (by linarith), one_div, inv_mul_cancel₀ h1.ne', Real.rpow_one]
  have hinv : p ^ (ζ - 1) = (p ^ (1 - ζ))⁻¹ := by
    rw [← Real.rpow_neg hp.le]; congr 1; ring
  have hpow : 0 < p ^ (1 - ζ) := Real.rpow_pos_of_pos hp _
  rw [hinv, ← div_eq_mul_inv, lt_div_iff₀ hpow]
  linarith

end SafeAgents.TwoRates.CycleAccountExact
