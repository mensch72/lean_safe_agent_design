import Mathlib
import Trial.Power.Axioms.TwoRatesCriticalContribution

/-!
# Boundedness in the critical two-rates case

The proof bounds the contribution of each vertex separately.  At a vertex with
positive increment, every nonempty reachable closed walk has product at most a
uniform `q < 1`.  Appending a return to that vertex therefore gives a scalar
geometric recurrence for its contribution.  Cycle erasure bounds the residual
suffix, and finitely many vertex contributions sum to the account.
-/

namespace SafeAgents.TwoRates.CriticalBoundedDone

open SafeAgents.TwoRates.FiniteHeightAccount
open SafeAgents.TwoRates.CycleErasure
open SafeAgents.TwoRates.CycleAccountBounded
open SafeAgents.TwoRates.CycleAccountUnbounded
open SafeAgents.TwoRates.CycleAccountCritical
open SafeAgents.TwoRates.CriticalContribution

universe u

variable {σ : Type u}
variable {step : σ → σ → Prop}

/-- Split at the last occurrence of a vertex. -/
theorem exists_last_split {w : σ} {l : List σ} (h : w ∈ l) :
    ∃ pre post : List σ, l = pre ++ w :: post ∧ w ∉ post := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
      by_cases ha : a = w
      · subst a
        by_cases hw : w ∈ l
        · obtain ⟨pre, post, hp, hpost⟩ := ih hw
          exact ⟨w :: pre, post, by simp [hp], hpost⟩
        · exact ⟨[], l, by simp, hw⟩
      · have hw : w ∈ l := by
          rcases List.mem_cons.mp h with h' | h'
          · exact (ha h'.symm).elim
          · exact h'
        obtain ⟨pre, post, hp, hpost⟩ := ih hw
        exact ⟨a :: pre, post, by simp [hp], hpost⟩

/-- Append a suffix after a list ending in `w`.  The endpoint of the prefix is
definitionally the last `w`, so the old contributions are scaled by `factorProd w suf`. -/
theorem contrib_append_scale_snoc (u : σ → ℝ) (ρ : σ → σ → ℝ) (w : σ)
    (pre suf : List σ) :
    contrib u ρ w ((pre ++ [w]) ++ suf) =
      factorProd ρ w suf * contrib u ρ w (pre ++ [w]) + contrib u ρ w suf := by
  cases pre with
  | nil => simpa using contrib_append_scale u ρ w w [] suf
  | cons a pre =>
      simpa only [List.cons_append, List.singleton_append, endpoint_append_singleton] using
        contrib_append_scale u ρ w a (pre ++ [w]) suf

/-- A finite maximum over reachable simple cycles whose products are strictly below one.
Unit-product cycles are assigned score zero. -/
theorem exists_strict_reachable_cycle_max [Fintype σ] (step : σ → σ → Prop)
    (ρ : σ → σ → ℝ) (s₀ : σ) (hρ : ∀ a b, 0 ≤ ρ a b) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ c : List σ, IsSimpleCycle step c →
      (∀ v ∈ c, Relation.ReflTransGen step s₀ v) →
      edgeProd ρ (closeCycle c) < 1 → edgeProd ρ (closeCycle c) ≤ q := by
  classical
  let score (c : List σ) : ℝ :=
    if IsSimpleCycle step c ∧ (∀ v ∈ c, Relation.ReflTransGen step s₀ v) ∧
      edgeProd ρ (closeCycle c) < 1
    then edgeProd ρ (closeCycle c) else 0
  obtain ⟨c, hc⟩ := exists_nodup_max score
  by_cases h : IsSimpleCycle step c.val ∧
      (∀ v ∈ c.val, Relation.ReflTransGen step s₀ v) ∧
      edgeProd ρ (closeCycle c.val) < 1
  · refine ⟨score c.val, ?_, ?_, ?_⟩
    · simpa only [score, if_pos h] using edgeProd_nonneg ρ hρ (closeCycle c.val)
    · simpa only [score, if_pos h] using h.2.2
    · intro l hl hreach hlt
      have hle := hc l hl.1
      have h' : IsSimpleCycle step l ∧
          (∀ v ∈ l, Relation.ReflTransGen step s₀ v) ∧
          edgeProd ρ (closeCycle l) < 1 := ⟨hl, hreach, hlt⟩
      simpa only [score, if_pos h'] using hle
  · have hscore : score c.val = 0 := by simp [score, h]
    refine ⟨score c.val, ?_, ?_, ?_⟩
    · rw [hscore]
    · rw [hscore]
      exact zero_lt_one
    · intro l hl hreach hlt
      have hle := hc l hl.1
      have h' : IsSimpleCycle step l ∧
          (∀ v ∈ l, Relation.ReflTransGen step s₀ v) ∧
          edgeProd ρ (closeCycle l) < 1 := ⟨hl, hreach, hlt⟩
      rw [hscore] at hle ⊢
      simpa only [score, if_pos h'] using hle

/-- Products of nonnegative lists of reals bounded by one are at most one. -/
theorem list_prod_le_one : ∀ (l : List ℝ), (∀ x ∈ l, 0 ≤ x) →
    (∀ x ∈ l, x ≤ 1) → l.prod ≤ 1 := by
  intro l
  induction l with
  | nil => intros; simp
  | cons x l ih =>
      intro h0 h1
      have hx1 : x ≤ 1 := h1 x (by simp)
      have hl0 : ∀ y ∈ l, 0 ≤ y := fun y hy => h0 y (by simp [hy])
      have hl1 : ∀ y ∈ l, y ≤ 1 := fun y hy => h1 y (by simp [hy])
      have ih' := ih hl0 hl1
      simp only [List.prod_cons]
      simpa using mul_le_mul hx1 ih' (List.prod_nonneg hl0) zero_le_one

/-- Cycle erasure and the simple-cycle hypothesis give a uniform bound on every
reachable walk, including walks that are not closed. -/
theorem exists_reachable_edgeProd_max [Fintype σ] (ρ : σ → σ → ℝ) (s₀ : σ)
    (hρ : ∀ a b, 0 ≤ ρ a b)
    (hcycles : ∀ c : List σ, IsSimpleCycle step c →
      (∀ v ∈ c, Relation.ReflTransGen step s₀ v) → edgeProd ρ (closeCycle c) ≤ 1) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ l : List σ, l.IsChain step →
      (∀ v ∈ l, Relation.ReflTransGen step s₀ v) → edgeProd ρ l ≤ D := by
  obtain ⟨D, hD, hDmax⟩ := exists_nodup_edgeProd_max ρ
  refine ⟨D, hD, ?_⟩
  intro l hchain hreach
  obtain ⟨r, cs, d⟩ := exists_decomposition step ρ l hchain
  rw [d.prod_eq]
  have hres : edgeProd ρ r ≤ D := hDmax r d.residual_nodup
  have hcyc0 : 0 ≤ (cs.map (fun c => edgeProd ρ (closeCycle c))).prod := by
    apply List.prod_nonneg
    intro x hx
    rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
    exact edgeProd_nonneg ρ hρ _
  have hcyc1 : (cs.map (fun c => edgeProd ρ (closeCycle c))).prod ≤ 1 := by
    apply list_prod_le_one
    · intro x hx
      rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
      exact edgeProd_nonneg ρ hρ _
    · intro x hx
      rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
      apply hcycles c (d.simple_cycles c hc)
      intro v hv
      exact hreach v (d.cycles_subset c hc v hv)
  calc
    edgeProd ρ r * (cs.map (fun c => edgeProd ρ (closeCycle c))).prod ≤ D * 1 :=
      mul_le_mul hres hcyc1 hcyc0 (zero_le_one.trans hD)
    _ = D := mul_one D

/-- A reachable nonempty closed walk through a positive-increment vertex has
product strictly below one. -/
theorem edgeProd_closed_lt_one_of_increment_pos
    (u : σ → ℝ) (ρ : σ → σ → ℝ) (s₀ : σ)
    (hu : ∀ s, 0 ≤ u s) (hρ : ∀ s t, 0 ≤ ρ s t)
    (hcycles : ∀ c : List σ, IsSimpleCycle step c →
      (∀ v ∈ c, Relation.ReflTransGen step s₀ v) → edgeProd ρ (closeCycle c) ≤ 1)
    (hcritical : ∀ {v : σ} (c : FinitePlay step v v),
      Relation.ReflTransGen step s₀ v → 0 < c.length →
        prod ρ c = 1 → cycleGain u ρ c = 0)
    {w : σ} {pre : List σ} (hw : 0 < u w)
    (hchain : (w :: (pre ++ [w])).IsChain step)
    (hreach : ∀ v ∈ w :: (pre ++ [w]), Relation.ReflTransGen step s₀ v) :
    edgeProd ρ (w :: (pre ++ [w])) < 1 := by
  have hle := edgeProd_closed_le_one ρ s₀ hρ hcycles w pre hchain hreach
  by_contra hnot
  have heq : edgeProd ρ (w :: (pre ++ [w])) = 1 :=
    le_antisymm hle (le_of_not_gt hnot)
  have hz := increment_eq_zero_of_mem_closed_of_prod_eq_one
    u ρ s₀ hu hρ hcritical hchain hreach heq (w := w) (by simp)
  linarith

/-- The contribution at `w` of a walk ending at `w` satisfies the geometric
bound `u w / (1 - q)`.  The induction splits at the last earlier occurrence of
`w`; the segment between that occurrence and the final one has product at most
`q`, and contributes exactly `u w` at its final endpoint. -/
theorem contrib_end_le (u : σ → ℝ) (ρ : σ → σ → ℝ) (s₀ : σ)
    (hu : ∀ s, 0 ≤ u s) (hρ : ∀ s t, 0 ≤ ρ s t)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hreturn : ∀ (w : σ) (pre : List σ), 0 < u w →
      (w :: (pre ++ [w])).IsChain step →
      (∀ v ∈ w :: (pre ++ [w]), Relation.ReflTransGen step s₀ v) →
      edgeProd ρ (w :: (pre ++ [w])) ≤ q)
    (w : σ) (hw : 0 < u w) :
    ∀ pre : List σ, (pre ++ [w]).IsChain step →
      (∀ v ∈ pre ++ [w], Relation.ReflTransGen step s₀ v) →
      contrib u ρ w (pre ++ [w]) ≤ u w / (1 - q) := by
  intro pre
  induction hlen : pre.length using Nat.strong_induction_on generalizing pre with
  | _ n ih =>
      intro hchain hreach
      by_cases hwpre : w ∈ pre
      · obtain ⟨pre₀, mid, hp, hwmid⟩ := exists_last_split hwpre
        subst pre
        have hfull : (pre₀ ++ w :: mid) ++ [w] =
            pre₀ ++ (w :: (mid ++ [w])) := by
          simp [List.append_assoc]
        have hfull' : (pre₀ ++ w :: mid) ++ [w] =
            (pre₀ ++ [w]) ++ (mid ++ [w]) := by
          simp [List.append_assoc]
        have hchainClosed : (pre₀ ++ (w :: (mid ++ [w]))).IsChain step := by
          rwa [← hfull]
        have hclosed : (w :: (mid ++ [w])).IsChain step :=
          hchainClosed.right_of_append
        have hchainPrefix : ((pre₀ ++ [w]) ++ (mid ++ [w])).IsChain step := by
          rwa [← hfull']
        have hprefix : (pre₀ ++ [w]).IsChain step := hchainPrefix.left_of_append
        have hclosedreach : ∀ v ∈ w :: (mid ++ [w]),
            Relation.ReflTransGen step s₀ v := by
          intro v hv
          apply hreach
          rw [hfull]
          simp only [List.mem_append] at hv ⊢
          exact Or.inr hv
        have hprefixreach : ∀ v ∈ pre₀ ++ [w],
            Relation.ReflTransGen step s₀ v := by
          intro v hv
          apply hreach
          rw [hfull']
          simp only [List.mem_append] at hv ⊢
          exact Or.inl hv
        have hprelen : pre₀.length < n := by
          rw [← hlen]
          simp only [List.length_append, List.length_cons]
          omega
        have hrec := ih pre₀.length hprelen pre₀ rfl hprefix hprefixreach
        have hfactor : factorProd ρ w (mid ++ [w]) ≤ q := by
          rw [factorProd_eq_edgeProd]
          exact hreturn w mid hw hclosed hclosedreach
        have hmidcontrib : contrib u ρ w (mid ++ [w]) = u w := by
          rw [contrib_append_of_not_mem u ρ hwmid]
          simp [contrib_cons]
        rw [hfull', contrib_append_scale_snoc, hmidcontrib]
        have hmul : factorProd ρ w (mid ++ [w]) * contrib u ρ w (pre₀ ++ [w]) ≤
            q * (u w / (1 - q)) :=
          mul_le_mul hfactor hrec (contrib_nonneg u ρ hu hρ w _) hq0
        calc
          factorProd ρ w (mid ++ [w]) * contrib u ρ w (pre₀ ++ [w]) + u w ≤
              q * (u w / (1 - q)) + u w := add_le_add hmul le_rfl
          _ = u w / (1 - q) := by
            field_simp [ne_of_gt (sub_pos.mpr hq1)]
            ring
      · rw [contrib_append_of_not_mem u ρ hwpre]
        simp [contrib_cons]
        apply (le_div_iff₀ (sub_pos.mpr hq1)).2
        nlinarith [mul_nonneg hw.le hq0]

/-- Bound the contribution at an arbitrary vertex on an arbitrary reachable walk.
After the last visit to `w`, the old contribution is only scaled by the residual
suffix product, which is at most `D`. -/
theorem contrib_le (u : σ → ℝ) (ρ : σ → σ → ℝ) (s₀ : σ)
    (hu : ∀ s, 0 ≤ u s) (hρ : ∀ s t, 0 ≤ ρ s t)
    {D q : ℝ} (hD : 1 ≤ D) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hDbound : ∀ l : List σ, l.IsChain step →
      (∀ v ∈ l, Relation.ReflTransGen step s₀ v) → edgeProd ρ l ≤ D)
    (hreturn : ∀ (w : σ) (pre : List σ), 0 < u w →
      (w :: (pre ++ [w])).IsChain step →
      (∀ v ∈ w :: (pre ++ [w]), Relation.ReflTransGen step s₀ v) →
      edgeProd ρ (w :: (pre ++ [w])) ≤ q)
    (w : σ) :
    ∀ l : List σ, l.IsChain step →
      (∀ v ∈ l, Relation.ReflTransGen step s₀ v) →
      contrib u ρ w l ≤ D * (u w / (1 - q)) := by
  by_cases hw0 : u w = 0
  · intro l _ _
    rw [contrib_eq_zero_of_increment_eq_zero u ρ hw0, hw0]
    simp
  · have hw : 0 < u w := lt_of_le_of_ne (hu w) (Ne.symm hw0)
    intro l hchain hreach
    by_cases hwl : w ∈ l
    · obtain ⟨pre, post, hp, hwpost⟩ := exists_last_split hwl
      subst l
      have hfull : pre ++ w :: post = (pre ++ [w]) ++ post := by
        simp [List.append_assoc]
      have hchainPrefixFull : ((pre ++ [w]) ++ post).IsChain step := by
        rwa [← hfull]
      have hprefix : (pre ++ [w]).IsChain step := hchainPrefixFull.left_of_append
      have hsuffix : (w :: post).IsChain step := hchain.right_of_append
      have hprefixreach : ∀ v ∈ pre ++ [w],
          Relation.ReflTransGen step s₀ v := by
        intro v hv
        apply hreach
        rw [hfull]
        simp only [List.mem_append] at hv ⊢
        exact Or.inl hv
      have hsuffixreach : ∀ v ∈ w :: post,
          Relation.ReflTransGen step s₀ v := by
        intro v hv
        apply hreach
        simp only [List.mem_append, List.mem_cons] at hv ⊢
        tauto
      have hrec := contrib_end_le u ρ s₀ hu hρ hq0 hq1 hreturn w hw
        pre hprefix hprefixreach
      have hfactor : factorProd ρ w post ≤ D := by
        rw [factorProd_eq_edgeProd]
        exact hDbound (w :: post) hsuffix hsuffixreach
      rw [hfull, contrib_append_scale_snoc,
        contrib_eq_zero_of_not_mem u ρ hwpost, add_zero]
      exact mul_le_mul hfactor hrec (contrib_nonneg u ρ hu hρ w _)
        (zero_le_one.trans hD)
    · rw [contrib_eq_zero_of_not_mem u ρ hwl]
      exact mul_nonneg (zero_le_one.trans hD)
        (div_nonneg (hu w) (sub_pos.mpr hq1).le)

/-- Uniform contraction of all nonempty reachable closed walks at a vertex with
positive increment. -/
theorem edgeProd_closed_le_of_increment_pos
    (u : σ → ℝ) (ρ : σ → σ → ℝ) (s₀ : σ)
    (hu : ∀ s, 0 ≤ u s) (hρ : ∀ s t, 0 ≤ ρ s t)
    {q : ℝ} (hq0 : 0 ≤ q)
    (hcycles : ∀ c : List σ, IsSimpleCycle step c →
      (∀ v ∈ c, Relation.ReflTransGen step s₀ v) → edgeProd ρ (closeCycle c) ≤ 1)
    (hqsimple : ∀ c : List σ, IsSimpleCycle step c →
      (∀ v ∈ c, Relation.ReflTransGen step s₀ v) →
      edgeProd ρ (closeCycle c) < 1 → edgeProd ρ (closeCycle c) ≤ q)
    (hcritical : ∀ {v : σ} (c : FinitePlay step v v),
      Relation.ReflTransGen step s₀ v → 0 < c.length →
        prod ρ c = 1 → cycleGain u ρ c = 0)
    {w : σ} {pre : List σ} (hw : 0 < u w)
    (hchain : (w :: (pre ++ [w])).IsChain step)
    (hreach : ∀ v ∈ w :: (pre ++ [w]), Relation.ReflTransGen step s₀ v) :
    edgeProd ρ (w :: (pre ++ [w])) ≤ q := by
  apply edgeProd_closed_le_of_lt_one ρ s₀ hρ hq0
    (edgeProd_closed_le_one ρ s₀ hρ hcycles) hqsimple w pre hchain hreach
  exact edgeProd_closed_lt_one_of_increment_pos u ρ s₀ hu hρ hcycles hcritical
    hw hchain hreach

/-- **Critical boundedness.**  If every reachable simple cycle has product at
most one and every reachable positive-length unit-product cycle has zero gain,
then all finite plays from `s₀` have a uniform account bound. -/
theorem account_bounded_of_reachable_simpleCycles_le_one_of_cycleGain_eq_zero
    [Fintype σ] (step : σ → σ → Prop) (u : σ → ℝ) (ρ : σ → σ → ℝ) (s₀ : σ)
    {M R : ℝ} (hu0 : ∀ v, 0 ≤ u v) (_huM : ∀ v, u v ≤ M)
    (hρ0 : ∀ a b, 0 ≤ ρ a b) (_hρR : ∀ a b, ρ a b ≤ R)
    (hcycles : ∀ c : List σ, IsSimpleCycle step c →
      (∀ v ∈ c, Relation.ReflTransGen step s₀ v) → edgeProd ρ (closeCycle c) ≤ 1)
    (hcritical : ∀ {v : σ} (c : FinitePlay step v v),
      Relation.ReflTransGen step s₀ v → 0 < c.length →
        prod ρ c = 1 → cycleGain u ρ c = 0) :
    ∃ C : ℝ, ∀ t : σ, ∀ p : FinitePlay step s₀ t, p.account u ρ ≤ C := by
  obtain ⟨q, hq0, hq1, hqsimple⟩ :=
    exists_strict_reachable_cycle_max step ρ s₀ hρ0
  obtain ⟨D, hD, hDbound⟩ := exists_reachable_edgeProd_max ρ s₀ hρ0 hcycles
  have hreturn : ∀ (w : σ) (pre : List σ), 0 < u w →
      (w :: (pre ++ [w])).IsChain step →
      (∀ v ∈ w :: (pre ++ [w]), Relation.ReflTransGen step s₀ v) →
      edgeProd ρ (w :: (pre ++ [w])) ≤ q := by
    intro w pre hw hchain hreach
    exact edgeProd_closed_le_of_increment_pos u ρ s₀ hu0 hρ0 hq0 hcycles hqsimple
      hcritical hw hchain hreach
  refine ⟨∑ w : σ, D * (u w / (1 - q)), ?_⟩
  intro t p
  rw [account_eq_listAccount, listAccount_eq_sum_contrib]
  apply Finset.sum_le_sum
  intro w _
  exact contrib_le u ρ s₀ hu0 hρ0 hD hq0 hq1 hDbound hreturn w
    (s₀ :: targets p) (chain_targets p) (reachable_targets p)

end SafeAgents.TwoRates.CriticalBoundedDone
