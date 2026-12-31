import Mathlib
import Trial.Power.Axioms.TwoRatesCycleAccountBounded
import Trial.Power.Axioms.TwoRatesCycleAccountBoundedAux

/-!
# The critical case for cyclic two-rate accounts

The proof expands an account into contributions indexed by vertices.  A vertex with
zero increment has zero contribution.  At a vertex with positive increment, every
return has product strictly below one; finiteness gives a uniform bound `q < 1` for
these returns.  A strengthened geometric estimate then bounds each contribution.
-/

namespace SafeAgents.TwoRates.CycleAccountCritical

open SafeAgents.TwoRates.FiniteHeightAccount
open SafeAgents.TwoRates.CycleErasure
open SafeAgents.TwoRates.CycleAccountBounded

universe u

variable {σ : Type u}
variable {step : σ → σ → Prop}

noncomputable local instance : DecidableEq σ := Classical.decEq σ

/-- The account expansion on a vertex list.  The term at a vertex is its increment
multiplied by the product of all following edges. -/
noncomputable def listAccount (u : σ → ℝ) (ρ : σ → σ → ℝ) : List σ → ℝ
  | [] => 0
  | a :: l => listAccount u ρ l + u a * edgeProd ρ (a :: l)

/-- The part of the account expansion contributed by visits to `w`. -/
noncomputable def contrib (u : σ → ℝ) (ρ : σ → σ → ℝ) (w : σ) : List σ → ℝ
  | [] => 0
  | a :: l => (if a = w then u a * edgeProd ρ (a :: l) else 0) + contrib u ρ w l

@[simp] theorem listAccount_nil (u : σ → ℝ) (ρ : σ → σ → ℝ) :
    listAccount u ρ [] = 0 := rfl

@[simp] theorem listAccount_cons (u : σ → ℝ) (ρ : σ → σ → ℝ) (a : σ) (l : List σ) :
    listAccount u ρ (a :: l) = listAccount u ρ l + u a * edgeProd ρ (a :: l) := rfl

@[simp] theorem contrib_nil (u : σ → ℝ) (ρ : σ → σ → ℝ) (w : σ) :
    contrib u ρ w [] = 0 := rfl

@[simp] theorem contrib_cons (u : σ → ℝ) (ρ : σ → σ → ℝ) (w a : σ) (l : List σ) :
    contrib u ρ w (a :: l) =
      (if a = w then u a * edgeProd ρ (a :: l) else 0) + contrib u ρ w l := rfl

theorem contrib_nonneg (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (hu : ∀ v, 0 ≤ u v) (hρ : ∀ a b, 0 ≤ ρ a b) (w : σ) (l : List σ) :
    0 ≤ contrib u ρ w l := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [contrib_cons]
      apply add_nonneg _ ih
      by_cases h : a = w
      · subst a
        simp only [ite_true]
        exact mul_nonneg (hu w) (edgeProd_nonneg ρ hρ _)
      · simp [h]

theorem contrib_eq_zero_of_not_mem (u : σ → ℝ) (ρ : σ → σ → ℝ) {w : σ}
    {l : List σ} (h : w ∉ l) : contrib u ρ w l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      have haw : a ≠ w := by
        intro ha
        subst a
        exact h (by simp)
      have hw : w ∉ l := by
        intro hw
        exact h (by simp [hw])
      simp [contrib_cons, haw, ih hw]

theorem contrib_eq_zero_of_increment_eq_zero (u : σ → ℝ) (ρ : σ → σ → ℝ)
    {w : σ} (hw : u w = 0) (l : List σ) : contrib u ρ w l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      by_cases h : a = w
      · subst a
        simp [contrib_cons, hw, ih]
      · simp [contrib_cons, h, ih]

/-- Split at the first occurrence of `w`. -/
theorem exists_first_split {w : σ} {l : List σ} (h : w ∈ l) :
    ∃ pre post : List σ, l = pre ++ w :: post ∧ w ∉ pre := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
      by_cases ha : a = w
      · subst a
        exact ⟨[], l, by simp, by simp⟩
      · have hw : w ∈ l := by
          rcases List.mem_cons.mp h with h' | h'
          · exact (ha h'.symm).elim
          · exact h'
        obtain ⟨pre, post, rfl, hp⟩ := ih hw
        refine ⟨a :: pre, post, by simp, ?_⟩
        simp only [List.mem_cons, not_or]
        exact ⟨Ne.symm ha, hp⟩

theorem contrib_append_of_not_mem (u : σ → ℝ) (ρ : σ → σ → ℝ) {w : σ}
    {pre post : List σ} (h : w ∉ pre) :
    contrib u ρ w (pre ++ post) = contrib u ρ w post := by
  induction pre with
  | nil => rfl
  | cons a pre ih =>
      have haw : a ≠ w := by
        intro ha
        subst a
        exact h (by simp)
      have hp : w ∉ pre := by
        intro hw
        exact h (by simp [hw])
      simp only [List.cons_append, contrib_cons, if_neg haw, zero_add]
      exact ih hp

theorem listAccount_eq_sum_contrib [Fintype σ] (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (l : List σ) : listAccount u ρ l = ∑ w : σ, contrib u ρ w l := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [listAccount_cons]
      simp_rw [contrib_cons]
      rw [Finset.sum_add_distrib]
      have hsum : (∑ w : σ, if a = w then u a * edgeProd ρ (a :: l) else 0) =
          u a * edgeProd ρ (a :: l) := by
        simp
      rw [hsum, ih]
      ring

theorem listAccount_cons_eq_transfer (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (s : σ) (ts : List σ) :
    listAccount u ρ (s :: ts) = transfer u ρ s (u s) ts := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
      rw [listAccount_cons, ih (s := t), transfer_cons]
      rw [transfer_eq_offset_add_prod_mul u ρ t (u t) ts,
        transfer_eq_offset_add_prod_mul u ρ t (u t + ρ s t * u s) ts]
      rw [factorProd_eq_edgeProd, edgeProd_cons_cons]
      ring

theorem account_eq_listAccount (u : σ → ℝ) (ρ : σ → σ → ℝ)
    {s t : σ} (p : FinitePlay step s t) :
    p.account u ρ = listAccount u ρ (s :: targets p) := by
  rw [account_eq_transfer_targets, listAccount_cons_eq_transfer]

/-- Removing the middle of two occurrences of `x` multiplies the edge product by
the product of the removed closed segment (up to commutativity). -/
theorem edgeProd_erase_middle' (ρ : σ → σ → ℝ) (x : σ) (pre mid post : List σ) :
    edgeProd ρ (pre ++ (x :: (mid ++ (x :: post)))) =
      edgeProd ρ (pre ++ (x :: post)) * edgeProd ρ (x :: (mid ++ [x])) := by
  cases pre with
  | nil =>
      simpa only [List.nil_append, mul_comm] using
        (edgeProd_split ρ x x mid post)
  | cons a pre =>
      simp only [List.cons_append]
      rw [show a :: (pre ++ (x :: (mid ++ (x :: post)))) =
        a :: ((pre ++ (x :: mid)) ++ (x :: post)) by
          simp only [List.cons_append, List.append_assoc]]
      rw [edgeProd_split ρ a x (pre ++ (x :: mid)) post]
      rw [show a :: ((pre ++ (x :: mid)) ++ [x]) =
        a :: (pre ++ (x :: (mid ++ [x]))) by
          simp only [List.cons_append, List.append_assoc]]
      rw [edgeProd_split ρ a x pre (mid ++ [x])]
      rw [edgeProd_split ρ a x pre post]
      ring

/-- A duplicate gives an explicit pair of occurrences. -/
theorem duplicate_split {x : σ} {l : List σ} (h : List.Duplicate x l) :
    ∃ pre mid post : List σ, l = pre ++ (x :: (mid ++ (x :: post))) := by
  induction h with
  | cons_mem h =>
      obtain ⟨pre, post, hp⟩ := List.append_of_mem h
      refine ⟨[], pre, post, ?_⟩
      simp only [List.nil_append]
      rw [hp]
  | @cons_duplicate yv lv h ih =>
      obtain ⟨pre, mid, post, hp⟩ := ih
      refine ⟨yv :: pre, mid, post, ?_⟩
      simp only [List.cons_append]
      rw [hp]

/-- The residual after erasing a duplicated segment has the same closed form. -/
theorem closed_residual_rep {w x : σ} {pre pre₀ mid post : List σ}
    (h : w :: pre = pre₀ ++ (x :: (mid ++ (x :: post)))) :
    ∃ preRes : List σ, pre₀ ++ (x :: (post ++ [w])) = w :: (preRes ++ [w]) := by
  cases pre₀ with
  | nil =>
      have hwx : w = x := by
        have hh := congrArg List.head? h
        simpa using hh
      subst x
      refine ⟨post, ?_⟩
      simp only [List.nil_append, List.append_assoc]
  | cons a pre₀ =>
      have haw : a = w := by
        have hh := congrArg List.head? h
        simpa using hh.symm
      subst a
      refine ⟨pre₀ ++ (x :: post), ?_⟩
      simp only [List.cons_append, List.append_assoc]

/-- Every reachable closed walk has edge product at most one. -/
theorem edgeProd_closed_le_one (ρ : σ → σ → ℝ) (s₀ : σ)
    (hρ : ∀ a b, 0 ≤ ρ a b)
    (hcycles : ∀ c : List σ, IsSimpleCycle step c →
      (∀ v ∈ c, Relation.ReflTransGen step s₀ v) → edgeProd ρ (closeCycle c) ≤ 1) :
    ∀ (w : σ) (pre : List σ), (w :: (pre ++ [w])).IsChain step →
      (∀ v ∈ w :: (pre ++ [w]), Relation.ReflTransGen step s₀ v) →
      edgeProd ρ (w :: (pre ++ [w])) ≤ 1 := by
  intro w pre
  induction hlen : pre.length using Nat.strong_induction_on generalizing w pre with
  | _ n ih =>
      intro hchain hreach
      by_cases hnodup : (w :: pre).Nodup
      · have hsimple : IsSimpleCycle step (w :: pre) := by
          refine ⟨hnodup, by simp, ?_⟩
          rwa [closeCycle_cons]
        have hreachc : ∀ v ∈ w :: pre, Relation.ReflTransGen step s₀ v := by
          intro v hv
          apply hreach
          simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hv ⊢
          tauto
        simpa only [closeCycle_cons] using hcycles (w :: pre) hsimple hreachc
      · obtain ⟨x, hx⟩ := List.exists_duplicate_iff_not_nodup.mpr hnodup
        obtain ⟨pre₀, mid, post, hsplit⟩ := duplicate_split hx
        have horig : w :: (pre ++ [w]) =
            pre₀ ++ (x :: (mid ++ (x :: (post ++ [w])))) := by
          rw [← List.cons_append, hsplit]
          simp only [List.cons_append, List.append_assoc]
        have hchain' : (pre₀ ++ (x :: (mid ++ (x :: (post ++ [w]))))).IsChain step := by
          rwa [← horig]
        have hsplit₁ := List.isChain_split.mp hchain'
        have hsplit₂ := List.isChain_cons_split.mp hsplit₁.2
        have hchainCycle : (x :: (mid ++ [x])).IsChain step := hsplit₂.1
        have hchainSuffix : (x :: (post ++ [w])).IsChain step := hsplit₂.2
        have hchainRes : (pre₀ ++ (x :: (post ++ [w]))).IsChain step := by
          have hh := List.IsChain.append_overlap (R := step) (l₁ := pre₀) (l₂ := [x])
            (l₃ := post ++ [w]) hsplit₁.1 (by simpa using hchainSuffix) (by simp)
          simpa only [List.nil_append, List.singleton_append, List.cons_append, List.append_assoc] using hh
        have hreachCycle : ∀ v ∈ x :: (mid ++ [x]), Relation.ReflTransGen step s₀ v := by
          intro v hv
          apply hreach
          rw [horig]
          simp only [List.mem_append, List.mem_cons, List.mem_singleton] at hv ⊢
          tauto
        have hreachRes : ∀ v ∈ pre₀ ++ (x :: (post ++ [w])),
            Relation.ReflTransGen step s₀ v := by
          intro v hv
          apply hreach
          rw [horig]
          simp only [List.mem_append, List.mem_cons, List.mem_singleton] at hv ⊢
          tauto
        obtain ⟨preRes, hresrep⟩ := closed_residual_rep hsplit
        have hsplitlen := congrArg List.length hsplit
        have hreslen := congrArg List.length hresrep
        simp only [List.length_cons, List.length_append, List.length_singleton] at hsplitlen hreslen
        have hpreRes : preRes.length < n := by omega
        have hmid : mid.length < n := by omega
        rw [hresrep] at hchainRes hreachRes
        have hres := ih preRes.length hpreRes w preRes rfl hchainRes hreachRes
        have hcycle := ih mid.length hmid x mid rfl hchainCycle hreachCycle
        rw [horig, edgeProd_erase_middle', hresrep]
        simpa using mul_le_mul hres hcycle
          (edgeProd_nonneg ρ hρ _) zero_le_one

/-- A closed walk with product below one has product at most the uniform bound
for strict reachable simple cycles. -/
theorem edgeProd_closed_le_of_lt_one (ρ : σ → σ → ℝ) (s₀ : σ)
    (hρ : ∀ a b, 0 ≤ ρ a b) {q : ℝ} (hq0 : 0 ≤ q)
    (hclosed : ∀ (w : σ) (pre : List σ), (w :: (pre ++ [w])).IsChain step →
      (∀ v ∈ w :: (pre ++ [w]), Relation.ReflTransGen step s₀ v) →
      edgeProd ρ (w :: (pre ++ [w])) ≤ 1)
    (hsimple : ∀ c : List σ, IsSimpleCycle step c →
      (∀ v ∈ c, Relation.ReflTransGen step s₀ v) →
      edgeProd ρ (closeCycle c) < 1 → edgeProd ρ (closeCycle c) ≤ q) :
    ∀ (w : σ) (pre : List σ), (w :: (pre ++ [w])).IsChain step →
      (∀ v ∈ w :: (pre ++ [w]), Relation.ReflTransGen step s₀ v) →
      edgeProd ρ (w :: (pre ++ [w])) < 1 →
      edgeProd ρ (w :: (pre ++ [w])) ≤ q := by
  intro w pre
  induction hlen : pre.length using Nat.strong_induction_on generalizing w pre with
  | _ n ih =>
      intro hchain hreach hlt
      by_cases hnodup : (w :: pre).Nodup
      · have hs : IsSimpleCycle step (w :: pre) := by
          refine ⟨hnodup, by simp, ?_⟩
          rwa [closeCycle_cons]
        have hreachc : ∀ v ∈ w :: pre, Relation.ReflTransGen step s₀ v := by
          intro v hv
          apply hreach
          simp only [List.mem_cons, List.mem_append] at hv ⊢
          tauto
        apply hsimple (w :: pre) hs hreachc
        simpa only [closeCycle_cons] using hlt
      · obtain ⟨x, hx⟩ := List.exists_duplicate_iff_not_nodup.mpr hnodup
        obtain ⟨pre₀, mid, post, hsplit⟩ := duplicate_split hx
        have horig : w :: (pre ++ [w]) =
            pre₀ ++ (x :: (mid ++ (x :: (post ++ [w])))) := by
          rw [← List.cons_append, hsplit]
          simp only [List.cons_append, List.append_assoc]
        have hchain' : (pre₀ ++ (x :: (mid ++ (x :: (post ++ [w]))))).IsChain step := by
          rwa [← horig]
        have hsplit₁ := List.isChain_split.mp hchain'
        have hsplit₂ := List.isChain_cons_split.mp hsplit₁.2
        have hchainCycle : (x :: (mid ++ [x])).IsChain step := hsplit₂.1
        have hchainSuffix : (x :: (post ++ [w])).IsChain step := hsplit₂.2
        have hchainRes : (pre₀ ++ (x :: (post ++ [w]))).IsChain step := by
          have hh := List.IsChain.append_overlap (R := step) (l₁ := pre₀) (l₂ := [x])
            (l₃ := post ++ [w]) hsplit₁.1 (by simpa using hchainSuffix) (by simp)
          simpa only [List.nil_append, List.singleton_append, List.cons_append,
            List.append_assoc] using hh
        have hreachCycle : ∀ v ∈ x :: (mid ++ [x]), Relation.ReflTransGen step s₀ v := by
          intro v hv
          apply hreach
          rw [horig]
          simp only [List.mem_append, List.mem_cons] at hv ⊢
          tauto
        have hreachRes : ∀ v ∈ pre₀ ++ (x :: (post ++ [w])),
            Relation.ReflTransGen step s₀ v := by
          intro v hv
          apply hreach
          rw [horig]
          simp only [List.mem_append, List.mem_cons] at hv ⊢
          tauto
        obtain ⟨preRes, hresrep⟩ := closed_residual_rep hsplit
        have hsplitlen := congrArg List.length hsplit
        have hreslen := congrArg List.length hresrep
        simp only [List.length_cons, List.length_append] at hsplitlen hreslen
        have hpreRes : preRes.length < n := by omega
        have hmid : mid.length < n := by omega
        rw [hresrep] at hchainRes hreachRes
        have hres1 := hclosed w preRes hchainRes hreachRes
        have hcycle1 := hclosed x mid hchainCycle hreachCycle
        rw [horig, edgeProd_erase_middle', hresrep] at hlt ⊢
        by_cases hreslt : edgeProd ρ (w :: (preRes ++ [w])) < 1
        · have hresq := ih preRes.length hpreRes w preRes rfl hchainRes hreachRes hreslt
          simpa using mul_le_mul hresq hcycle1 (edgeProd_nonneg ρ hρ _) hq0
        · have hresEq : edgeProd ρ (w :: (preRes ++ [w])) = 1 :=
            le_antisymm hres1 (le_of_not_gt hreslt)
          have hcyclelt : edgeProd ρ (x :: (mid ++ [x])) < 1 := by
            rwa [hresEq, one_mul] at hlt
          have hcycleq := ih mid.length hmid x mid rfl hchainCycle hreachCycle hcyclelt
          simpa using mul_le_mul hres1 hcycleq (edgeProd_nonneg ρ hρ _) zero_le_one

end SafeAgents.TwoRates.CycleAccountCritical
