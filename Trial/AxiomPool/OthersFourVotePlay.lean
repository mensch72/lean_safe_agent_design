import Trial.AxiomPool.OthersManyVotePlay

/-!
# Forcing results in the four-sided whole-play vote game

This file adds tally-recursion forcing theorems to the general vote-play foundation in
`OthersManyVotePlay`.  The main four-sided consequence is that any three voters, acting as one
coalition, can force either terminal result against the remaining voter.
-/

namespace SafeAgents.VoteManyPlay

open Finset
open SafeAgents
open SafeAgents.Others

/-- Against a pure plan of the left coalition, `reachSplit` sums only over the right
coalition's actions. -/
theorem reachSplit_purePlan_left {k : ℕ} {Ω : Type} (S : Finset (Fin k))
    (u : Ω → ℝ) (a : CoalitionAction S) (next : Profile k → VoteContestK k Ω)
    (y : CoalitionPlan Sᶜ (.vote next)) :
    reachSplit S u (.vote next) (purePlan S a (.vote next)) y =
      ∑ b : CoalitionAction Sᶜ, y.1 b *
        reachSplit S u (next (joinProfile S a b))
          (purePlan S a (next (joinProfile S a b)))
          (y.2 (joinProfile S a b)) := by
  simp only [reachSplit, purePlan]
  rw [pure_sum]

/-- If every round under the all-`false` pure plan lowers the tally by at least `c`, then the
left coalition forces the terminal result `false` whenever `d ≤ c * r`. -/
theorem reachSplit_purePlan_false_zero {k : ℕ} (S : Finset (Fin k)) (c : ℤ)
    (hmargin : ∀ b : CoalitionAction Sᶜ,
      marginK (joinProfile S (fun _ => false) b) ≤ -c) :
    ∀ (r : ℕ) (d : ℤ), d ≤ c * (r : ℤ) →
      ∀ y : CoalitionPlan Sᶜ (tallyK k r d),
        reachSplit S (payoffK true) (tallyK k r d)
          (purePlan S (fun _ => false) (tallyK k r d)) y = 0 := by
  intro r
  induction r with
  | zero =>
      intro d hd y
      have hd0 : d ≤ 0 := by simpa using hd
      have hnot : ¬ (0 : ℤ) < d := not_lt.mpr hd0
      simp [tallyK, reachSplit, payoffK, decide_eq_false hnot]
  | succ r ih =>
      intro d hd y
      simp only [tallyK] at y ⊢
      rw [reachSplit_purePlan_left]
      apply Finset.sum_eq_zero
      intro b _
      have hm := hmargin b
      have hd' : d + marginK (joinProfile S (fun _ => false) b) ≤ c * (r : ℤ) := by
        push_cast at hd
        ring_nf at hd ⊢
        omega
      rw [ih (d + marginK (joinProfile S (fun _ => false) b)) hd' (y.2 _)]
      ring

/-- If every round under the all-`true` pure plan raises the tally by at least `c`, then the
left coalition forces the terminal result `true` whenever `0 < d + c * r`. -/
theorem reachSplit_purePlan_true_one {k : ℕ} (S : Finset (Fin k)) (c : ℤ)
    (hmargin : ∀ b : CoalitionAction Sᶜ,
      c ≤ marginK (joinProfile S (fun _ => true) b)) :
    ∀ (r : ℕ) (d : ℤ), 0 < d + c * (r : ℤ) →
      ∀ y : CoalitionPlan Sᶜ (tallyK k r d),
        CoalitionOk Sᶜ (tallyK k r d) y →
        reachSplit S (payoffK true) (tallyK k r d)
          (purePlan S (fun _ => true) (tallyK k r d)) y = 1 := by
  intro r
  induction r with
  | zero =>
      intro d hd y _
      have hd0 : 0 < d := by simpa using hd
      simp [tallyK, reachSplit, payoffK, decide_eq_true hd0]
  | succ r ih =>
      intro d hd y hy
      simp only [tallyK] at y hy ⊢
      rw [reachSplit_purePlan_left]
      have hrec : ∀ b : CoalitionAction Sᶜ,
          reachSplit S (payoffK true) (tallyK k r
              (d + marginK (joinProfile S (fun _ => true) b)))
            (purePlan S (fun _ => true) _)
            (y.2 (joinProfile S (fun _ => true) b)) = 1 := by
        intro b
        apply ih (d + marginK (joinProfile S (fun _ => true) b)) ?_
          (y.2 (joinProfile S (fun _ => true) b)) (hy.2 _)
        have hm := hmargin b
        push_cast at hd
        ring_nf at hd ⊢
        omega
      simp_rw [hrec]
      simpa using hy.1.2

/-- The three voters other than `i` can lower the four-voter tally by at least two per round,
whatever the remaining voter does. -/
theorem marginK_join_compl_false_four (i : Fin 4) :
    ∀ b : CoalitionAction ({i}ᶜ : Finset (Fin 4))ᶜ,
      marginK (joinProfile ({i}ᶜ : Finset (Fin 4)) (fun _ => false) b) ≤ -2 := by
  fin_cases i <;> decide

/-- The three voters other than `i` can raise the four-voter tally by at least two per round,
whatever the remaining voter does. -/
theorem marginK_join_compl_true_four (i : Fin 4) :
    ∀ b : CoalitionAction ({i}ᶜ : Finset (Fin 4))ᶜ,
      (2 : ℤ) ≤ marginK (joinProfile ({i}ᶜ : Finset (Fin 4)) (fun _ => true) b) := by
  fin_cases i <;> decide

/-- In the four-voter tally play, the three voters other than `i` force result `false` from
every tally `d ≤ 2 * r` with `r` rounds remaining, against every plan of the remaining voter. -/
theorem four_others_force_false (i : Fin 4) (r : ℕ) (d : ℤ)
    (hd : d ≤ 2 * (r : ℤ)) (y : CoalitionPlan ({i}ᶜ : Finset (Fin 4))ᶜ (tallyK 4 r d)) :
    reachSplit ({i}ᶜ : Finset (Fin 4)) (payoffK true) (tallyK 4 r d)
      (purePlan ({i}ᶜ : Finset (Fin 4)) (fun _ => false) (tallyK 4 r d)) y = 0 :=
  reachSplit_purePlan_false_zero ({i}ᶜ : Finset (Fin 4)) 2
    (marginK_join_compl_false_four i) r d hd y

/-- In the four-voter tally play, the three voters other than `i` force result `true` from
every tally `d` with `0 < d + 2 * r` and `r` rounds remaining, against every valid plan of the
remaining voter. -/
theorem four_others_force_true (i : Fin 4) (r : ℕ) (d : ℤ)
    (hd : 0 < d + 2 * (r : ℤ))
    (y : CoalitionPlan ({i}ᶜ : Finset (Fin 4))ᶜ (tallyK 4 r d))
    (hy : CoalitionOk ({i}ᶜ : Finset (Fin 4))ᶜ (tallyK 4 r d) y) :
    reachSplit ({i}ᶜ : Finset (Fin 4)) (payoffK true) (tallyK 4 r d)
      (purePlan ({i}ᶜ : Finset (Fin 4)) (fun _ => true) (tallyK 4 r d)) y = 1 :=
  reachSplit_purePlan_true_one ({i}ᶜ : Finset (Fin 4)) 2
    (marginK_join_compl_true_four i) r d hd y hy

/-- Starting from tally zero, three of the four voters force `false` in every finite round
count, against every plan of the remaining voter. -/
theorem four_others_force_false_votePlay (i : Fin 4) (r : ℕ)
    (y : CoalitionPlan ({i}ᶜ : Finset (Fin 4))ᶜ (votePlayK 4 r)) :
    reachSplit ({i}ᶜ : Finset (Fin 4)) (payoffK true) (votePlayK 4 r)
      (purePlan ({i}ᶜ : Finset (Fin 4)) (fun _ => false) (votePlayK 4 r)) y = 0 := by
  simpa only [votePlayK] using four_others_force_false i r 0 (by simp) y

/-- Starting from tally zero, three of the four voters force `true` in every positive finite
round count, against every valid plan of the remaining voter. -/
theorem four_others_force_true_votePlay (i : Fin 4) {r : ℕ} (hr : 0 < r)
    (y : CoalitionPlan ({i}ᶜ : Finset (Fin 4))ᶜ (votePlayK 4 r))
    (hy : CoalitionOk ({i}ᶜ : Finset (Fin 4))ᶜ (votePlayK 4 r) y) :
    reachSplit ({i}ᶜ : Finset (Fin 4)) (payoffK true) (votePlayK 4 r)
      (purePlan ({i}ᶜ : Finset (Fin 4)) (fun _ => true) (votePlayK 4 r)) y = 1 := by
  simp only [votePlayK] at y hy ⊢
  apply four_others_force_true i r 0 ?_ y hy
  have hr' : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr
  omega

/-- **Three of four voters control either whole-play result.**  From tally zero and in any
positive number of rounds, the same three-voter coalition has a pure plan forcing `false` and a
pure plan forcing `true`, regardless of the remaining voter's history-dependent plan. -/
theorem four_three_voters_force_either (i : Fin 4) {r : ℕ} (hr : 0 < r) :
    (∀ y : CoalitionPlan ({i}ᶜ : Finset (Fin 4))ᶜ (votePlayK 4 r),
      reachSplit ({i}ᶜ : Finset (Fin 4)) (payoffK true) (votePlayK 4 r)
        (purePlan ({i}ᶜ : Finset (Fin 4)) (fun _ => false) (votePlayK 4 r)) y = 0) ∧
    (∀ y : CoalitionPlan ({i}ᶜ : Finset (Fin 4))ᶜ (votePlayK 4 r),
      CoalitionOk ({i}ᶜ : Finset (Fin 4))ᶜ (votePlayK 4 r) y →
      reachSplit ({i}ᶜ : Finset (Fin 4)) (payoffK true) (votePlayK 4 r)
        (purePlan ({i}ᶜ : Finset (Fin 4)) (fun _ => true) (votePlayK 4 r)) y = 1) :=
  ⟨four_others_force_false_votePlay i r, four_others_force_true_votePlay i hr⟩

end SafeAgents.VoteManyPlay
