import Trial.AxiomPool.OthersTwoStateGeneral

/-!
# Finite saddle-point proof of two-state mean-payoff determinacy

For a finite arena on `Bool` with `false` owned by Max and `true` owned by Min,
`profileValue_eq_cycleMeanOf` identifies the value of a memoryless profile with
the explicit cycle mean `cycleMeanOf`.  This file proves a finite pure
saddle-point theorem for the resulting two-by-two orbit pattern and deduces
finite memoryless determinacy without using the general mean-payoff API beyond
`maxMinValue`/`minMaxValue` and their finite envelope lemmas.
-/

namespace SafeAgents.Others.TwoStateSaddle

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.MemorylessMeanPayoff
open SafeAgents.Others.MemorylessProfileEnergy
open SafeAgents.Others.TwoStateGeneral

variable {A : Type*} [Fintype A]

/-! ## Explicit cycle-mean values for the two start states -/

lemma cycleMeanOf_false (nf : Bool) (rf : ℝ) (nt : Bool) (rt : ℝ) :
    cycleMeanOf nf rf nt rt false =
      if nf = false then rf else if nt = false then (rf + rt) / 2 else rt := by
  cases nf <;> cases nt <;> rfl

lemma cycleMeanOf_true (nf : Bool) (rf : ℝ) (nt : Bool) (rt : ℝ) :
    cycleMeanOf nf rf nt rt true =
      if nt = true then rt else if nf = false then rf else (rf + rt) / 2 := by
  cases nf <;> cases nt <;> rfl

/-! ## Strategies on the canonical two-state ownership -/

section Strategies

variable {G : Arena Bool A}

lemma valid_false_of_mem_maxStrategies
    (hF : G.owner false = .max) (_hT : G.owner true = .min)
    {σ : Bool → A} (hσ : σ ∈ maxStrategies G) :
    G.valid false (σ false) := by
  have h : MaxValid G σ := (mem_maxStrategies).mp hσ
  exact h false hF

lemma valid_true_of_mem_minStrategies
    (_hF : G.owner false = .max) (hT : G.owner true = .min)
    {τ : Bool → A} (hτ : τ ∈ minStrategies G) :
    G.valid true (τ true) := by
  have h : MinValid G τ := (mem_minStrategies).mp hτ
  exact h true hT

lemma constMaxStrategy_mem_maxStrategies
    (_hF : G.owner false = .max) (hT : G.owner true = .min)
    {a : A} (ha : G.valid false a) :
    (fun _ : Bool => a) ∈ maxStrategies G := by
  apply mem_maxStrategies.mpr
  intro s hs
  cases s with
  | false => simpa using ha
  | true =>
      rw [hT] at hs
      cases hs

lemma constMinStrategy_mem_minStrategies
    (hF : G.owner false = .max) (_hT : G.owner true = .min)
    {b : A} (hb : G.valid true b) :
    (fun _ : Bool => b) ∈ minStrategies G := by
  apply mem_minStrategies.mpr
  intro s hs
  cases s with
  | false =>
      rw [hF] at hs
      cases hs
  | true => simpa using hb

end Strategies

/-! ## The finite saddle for the start state `false` -/

section StartFalse

variable (G : Arena Bool A)

/-- Actions at `true` paired with a fixed reward at `false`: the payoff when
Max moves from `false` to `true`. -/
noncomputable def rowFromTrue (rT : ℝ) (b : A) : ℝ :=
  if G.step true b = false then (rT + G.reward true b) / 2 else G.reward true b

lemma cycleMeanOf_eq_rowFromTrue {nf : Bool} (hnf : nf = true) (rf : ℝ) (b : A) :
    cycleMeanOf nf rf (G.step true b) (G.reward true b) false =
      rowFromTrue G rf b := by
  subst hnf
  rw [cycleMeanOf_false]
  simp [rowFromTrue]

lemma cycleMeanOf_eq_reward_of_step_false_false {nf : Bool} (hnf : nf = false)
    (rf : ℝ) (b : A) :
    cycleMeanOf nf rf (G.step true b) (G.reward true b) false = rf := by
  subst hnf
  rw [cycleMeanOf_false]
  simp

theorem exists_false_saddle
    (hF : G.owner false = .max) (hT : G.owner true = .min) :
    ∃ (v : ℝ) (aStar bStar : A),
      G.valid false aStar ∧ G.valid true bStar ∧
      (∀ b, G.valid true b →
        v ≤ cycleMeanOf (G.step false aStar) (G.reward false aStar)
          (G.step true b) (G.reward true b) false) ∧
      (∀ a, G.valid false a →
        cycleMeanOf (G.step false a) (G.reward false a)
          (G.step true bStar) (G.reward true bStar) false ≤ v) := by
  classical
  let F : Finset A := G.actions false
  let T : Finset A := G.actions true
  have hFne : F.Nonempty := G.actions_nonempty false
  have hTne : T.Nonempty := G.actions_nonempty true
  let F0 : Finset A := F.filter (fun a => G.step false a = false)
  let F1 : Finset A := F.filter (fun a => G.step false a = true)
  have memF_iff {a : A} : a ∈ F ↔ G.valid false a := by
    simp [F, Arena.mem_actions]
  have memT_iff {b : A} : b ∈ T ↔ G.valid true b := by
    simp [T, Arena.mem_actions]
  have memF0_iff {a : A} : a ∈ F0 ↔ G.valid false a ∧ G.step false a = false := by
    simp [F0, memF_iff]
  have memF1_iff {a : A} : a ∈ F1 ↔ G.valid false a ∧ G.step false a = true := by
    simp [F1, memF_iff]
  have step_partition {a : A} (ha : G.valid false a) :
      G.step false a = false ∨ G.step false a = true := by
    cases G.step false a <;> simp
  by_cases hF1 : F1.Nonempty
  · -- Max has a valid action moving from `false` to `true`.
    obtain ⟨aT, haT_mem, haT_max⟩ :=
      Finset.exists_max_image F1 (fun a => G.reward false a) hF1
    have haT_valid : G.valid false aT := (memF1_iff.mp haT_mem).1
    have haT_step : G.step false aT = true := (memF1_iff.mp haT_mem).2
    let rT : ℝ := G.reward false aT
    let w : ℝ := T.inf' hTne (fun b => rowFromTrue G rT b)
    obtain ⟨bT, hbT_mem, hbT_eq⟩ :=
      Finset.exists_mem_eq_inf' hTne (fun b => rowFromTrue G rT b)
    have hbT_valid : G.valid true bT := memT_iff.mp hbT_mem
    -- The infimum `w` is the best Min response value against `aT`.
    have hrow_aT_bT : cycleMeanOf (G.step false aT) (G.reward false aT)
        (G.step true bT) (G.reward true bT) false = w := by
      rw [cycleMeanOf_eq_rowFromTrue G haT_step]
      exact hbT_eq.symm
    -- Bound actions in `F1` by the maximal reward action `aT`.
    have hF1_le : ∀ a ∈ F1, G.reward false a ≤ rT := by
      intro a ha
      exact haT_max a ha
    -- All Min actions against `aT` are at least `w`.
    have hw_le : ∀ b ∈ T, w ≤ rowFromTrue G rT b := by
      intro b hb
      change T.inf' hTne (fun b => rowFromTrue G rT b) ≤ rowFromTrue G rT b
      exact Finset.inf'_le (fun b => rowFromTrue G rT b) hb
    -- Define the candidate value and the optimal Max action.
    let rF : ℝ := if h0 : F0.Nonempty then F0.sup' h0 (fun a => G.reward false a) else w
    let v : ℝ := max rF w
    have hv_w_le : w ≤ v := le_max_right rF w
    -- Min's action `bT` caps every valid Max action at `v`.
    have hmin_cap : ∀ a, G.valid false a →
        cycleMeanOf (G.step false a) (G.reward false a)
          (G.step true bT) (G.reward true bT) false ≤ v := by
      intro a ha
      rcases step_partition ha with hstep | hstep
      · -- `a ∈ F0`: payoff is its immediate reward, bounded by `rF ≤ v`.
        have haF0 : a ∈ F0 := memF0_iff.mpr ⟨ha, hstep⟩
        rw [cycleMeanOf_eq_reward_of_step_false_false G hstep (G.reward false a) bT]
        have hle_rF : G.reward false a ≤ rF := by
          by_cases h0 : F0.Nonempty
          · have hval : rF = F0.sup' h0 (fun a => G.reward false a) := by
              simp [rF, h0]
            rw [hval]
            exact Finset.le_sup' (fun a => G.reward false a) haF0
          · have h0empty : F0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h0
            simp [h0empty] at haF0
        exact hle_rF.trans (le_max_left rF w)
      · -- `a ∈ F1`: payoff at `bT` is monotone in Max's reward.
        have haF1 : a ∈ F1 := memF1_iff.mpr ⟨ha, hstep⟩
        rw [cycleMeanOf_eq_rowFromTrue G hstep (G.reward false a) bT]
        have hr_le : G.reward false a ≤ rT := hF1_le a haF1
        have hmono : rowFromTrue G (G.reward false a) bT ≤ rowFromTrue G rT bT := by
          unfold rowFromTrue
          split_ifs <;> linarith
        calc
          rowFromTrue G (G.reward false a) bT ≤ rowFromTrue G rT bT := hmono
          _ = w := hbT_eq.symm
          _ ≤ v := hv_w_le
    -- Construct the optimal Max action.
    by_cases hcmp : rF ≤ w
    · -- `aT` already achieves `v = w`.
      have hv_eq : v = w := max_eq_right hcmp
      refine ⟨v, aT, bT, haT_valid, hbT_valid, ?_, hmin_cap⟩
      intro b hb
      have hbT : b ∈ T := memT_iff.mpr hb
      rw [cycleMeanOf_eq_rowFromTrue G haT_step rT b, hv_eq]
      exact hw_le b hbT
    · -- `aF` attains `rF > w`, hence `v = rF`.
      have hw_lt : w < rF := lt_of_not_ge hcmp
      have h0 : F0.Nonempty := by
        by_contra h0
        have hrF_w : rF = w := by simp [rF, h0]
        linarith
      obtain ⟨aF, haF_mem, haF_eq⟩ :=
        Finset.exists_mem_eq_sup' h0 (fun a => G.reward false a)
      have haF_valid : G.valid false aF := (memF0_iff.mp haF_mem).1
      have haF_step : G.step false aF = false := (memF0_iff.mp haF_mem).2
      have hv_eq : v = rF := max_eq_left (le_of_lt hw_lt)
      refine ⟨v, aF, bT, haF_valid, hbT_valid, ?_, hmin_cap⟩
      intro b hb
      rw [cycleMeanOf_eq_reward_of_step_false_false G haF_step (G.reward false aF) b, hv_eq]
      have hrF_eq : rF = G.reward false aF := by
        have hval : rF = F0.sup' h0 (fun a => G.reward false a) := by
          simp [rF, h0]
        rw [hval, haF_eq]
      rw [hrF_eq]
  · -- All valid Max actions stay at `false`.
    have hF0_all : ∀ a ∈ F, G.step false a = false := by
      intro a ha
      rcases step_partition (memF_iff.mp ha) with hstep | hstep
      · exact hstep
      · exfalso
        apply hF1
        exact ⟨a, memF1_iff.mpr ⟨memF_iff.mp ha, hstep⟩⟩
    obtain ⟨aStar, haStar_mem, haStar_max⟩ :=
      Finset.exists_max_image F (fun a => G.reward false a) hFne
    have haStar_valid : G.valid false aStar := memF_iff.mp haStar_mem
    have haStar_step : G.step false aStar = false := hF0_all aStar haStar_mem
    obtain ⟨bStar, hbStar_mem⟩ := hTne
    have hbStar_valid : G.valid true bStar := memT_iff.mp hbStar_mem
    let v : ℝ := G.reward false aStar
    refine ⟨v, aStar, bStar, haStar_valid, hbStar_valid, ?_, ?_⟩
    · intro b hb
      rw [cycleMeanOf_eq_reward_of_step_false_false G haStar_step (G.reward false aStar) b]
    · intro a ha
      have ha_step : G.step false a = false := hF0_all a (memF_iff.mpr ha)
      rw [cycleMeanOf_eq_reward_of_step_false_false G ha_step (G.reward false a) bStar]
      exact haStar_max a (memF_iff.mpr ha)

end StartFalse

end SafeAgents.Others.TwoStateSaddle
