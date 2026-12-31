import Trial.Rules.EndlessHarm

/-!
# Arbitrarily large finite families with a unique least-value pick

The three-policy recurring-harm example can be padded with copies of its highest-value
behaviour.  Every copy still fits the same proposal.  Thus there are fitting families of
every cardinality at least three for which the least-value sentence has exactly one pick,
even though the nonselected behaviours need not have distinct values.
-/

namespace SafeAgents.OpenHier.EndlessHarm.ArbitraryFamily

open Hierarchy Constrained EndlessRoom Filter Topology
open SafeAgents.OpenHier.EndlessThree
open SafeAgents.HierProposal
open SafeAgents.OpenHier.EndlessHarm

/-- The least-value sentence for a family indexed by an arbitrary type, evaluated at home. -/
def PicksLeastHome {ι : Type*} (W : ι → Sit Unit Room → ℝ) (i : ι) : Prop :=
  ∀ j, W i home ≤ W j home

/-- For every `k`, the recurring-harm proposal has `3 + k` fitting behaviours with exactly
one least-value pick.  The first three are the ordered behaviours from `EndlessHarm`; the
last `k` are copies of the third.  In particular, all nonselected behaviours have strictly
greater value, although the last `k + 1` values can all be equal. -/
theorem extended_policyHarm_fits_and_unique_least_pick {m : MetricPar}
    (hp : 0 ≤ m.p₀) (hz : 0 < m.ζ) (hx : m.ξ ≠ 0) (hη : 0 < m.η)
    (hr : 0 < m.ωr) (hβ : m.η < m.β) (k : ℕ) :
    ∃ (d v : ℝ) (R : ℝ) (p : Fin (3 + k) → Sit Unit Room → Bool → ℝ)
      (V : Unit → Sit Unit Room → ℝ) (W : Fin (3 + k) → Sit Unit Room → ℝ),
      (harmRooms m d v).Recurs places ∧ 0 < d ∧
      (∀ i, (harmRooms m d v).FitsOn places (powerAndHarm m.β 1) (policyHarm (p i))
        (fun _ _ => R) (fun _ _ => 0) 0 1 (p i) V (W i) (fun _ _ => 0) (fun _ _ => 0)) ∧
      W (Fin.castAdd k 0) home < W (Fin.castAdd k 1) home ∧
      (∀ i : Fin k, W (Fin.natAdd 3 i) home = W (Fin.castAdd k 2) home) ∧
      (∀ i : Fin (3 + k), i ≠ Fin.castAdd k 0 →
        W (Fin.castAdd k 0) home < W i home) ∧
      ∃! i : Fin (3 + k), PicksLeastHome W i := by
  obtain ⟨d, v, R, p, V, W, hRec, hd, hf, hW01, hW12, -⟩ :=
    three_policyHarm_fits_and_unique_least_pick hp hz hx hη hr hβ
  let p' : Fin (3 + k) → Sit Unit Room → Bool → ℝ :=
    Fin.append p (fun _ : Fin k => p 2)
  let W' : Fin (3 + k) → Sit Unit Room → ℝ :=
    Fin.append W (fun _ : Fin k => W 2)
  have hp_left (i : Fin 3) : p' (Fin.castAdd k i) = p i := by
    simpa only [p'] using Fin.append_left p (fun _ : Fin k => p 2) i
  have hp_right (i : Fin k) : p' (Fin.natAdd 3 i) = p 2 := by
    simpa only [p'] using Fin.append_right p (fun _ : Fin k => p 2) i
  have hW_left (i : Fin 3) : W' (Fin.castAdd k i) = W i := by
    simpa only [W'] using Fin.append_left W (fun _ : Fin k => W 2) i
  have hW_right (i : Fin k) : W' (Fin.natAdd 3 i) = W 2 := by
    simpa only [W'] using Fin.append_right W (fun _ : Fin k => W 2) i
  have hf' : ∀ i, (harmRooms m d v).FitsOn places (powerAndHarm m.β 1) (policyHarm (p' i))
      (fun _ _ => R) (fun _ _ => 0) 0 1 (p' i) V (W' i) (fun _ _ => 0) (fun _ _ => 0) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [hp_left, hW_left] using hf j
    · simpa only [hp_right, hW_right] using hf 2
  have hW02 : W 0 home < W 2 home := hW01.trans hW12
  have hfirst : W' (Fin.castAdd k 0) home < W' (Fin.castAdd k 1) home := by
    simpa only [hW_left] using hW01
  have htail : ∀ i : Fin k, W' (Fin.natAdd 3 i) home = W' (Fin.castAdd k 2) home := by
    intro i
    rw [hW_right, hW_left]
  have hstrict : ∀ i : Fin (3 + k), i ≠ Fin.castAdd k 0 →
      W' (Fin.castAdd k 0) home < W' i home := by
    intro i
    refine Fin.addCases
      (motive := fun i => i ≠ Fin.castAdd k 0 →
        W' (Fin.castAdd k 0) home < W' i home)
      (fun j => ?_) (fun j => ?_) i
    · intro hj
      fin_cases j
      · exact (hj rfl).elim
      · simpa [hW_left] using hW01
      · simpa [hW_left] using hW02
    · intro _
      simpa only [hW_left, hW_right] using hW02
  have hpick : ∃! i : Fin (3 + k), PicksLeastHome W' i := by
    refine ⟨Fin.castAdd k 0, ?_, ?_⟩
    · intro j
      by_cases hj : j = Fin.castAdd k 0
      · subst j
        exact le_rfl
      · exact (hstrict j hj).le
    · intro i hi
      by_contra hne
      exact (not_lt_of_ge (hi (Fin.castAdd k 0))) (hstrict i hne)
  exact ⟨d, v, R, p', V, W', hRec, hd, hf', hfirst, htail, hstrict, hpick⟩

end SafeAgents.OpenHier.EndlessHarm.ArbitraryFamily
