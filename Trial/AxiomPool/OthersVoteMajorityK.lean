import Trial.AxiomPool.OthersFourVoteAtOnce
import Trial.AxiomPool.OthersFourVotePlay

/-!
# Majority coalitions in the whole-play vote contest with `k` voters

`OthersFourVotePlay.lean` proves that in the four-voter tally play a coalition of
three voters can force either terminal result.  Here we identify the exact threshold
for an arbitrary `k`: any strict-majority coalition (more than half of the voters)
can force either result, while a non-majority coalition cannot.  The proof uses the
elementary formula `marginK a = 2 * #yes(a) - k`.
-/

namespace SafeAgents.VoteManyPlay

open Finset
open SafeAgents
open SafeAgents.Others

/-- The signed margin is twice the number of yes votes minus the total number of voters. -/
theorem marginK_eq_two_mul_card_yes {k : ℕ} (a : Profile k) :
    marginK a = 2 * ((Finset.univ.filter (fun j => a j = true)).card : ℤ) - (k : ℤ) := by
  unfold marginK
  have hterm : ∀ j : Fin k,
      (if a j then (1 : ℤ) else -1) =
        2 * (if a j then (1 : ℤ) else 0) - 1 := by
    intro j
    cases a j <;> norm_num
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp [Fintype.card_fin]

/-- If a coalition `S` votes all `false`, the margin is at most `k - 2|S|`. -/
theorem marginK_join_majority_false {k : ℕ} (S : Finset (Fin k))
    (b : CoalitionAction Sᶜ) :
    marginK (joinProfile S (fun _ => false) b) ≤
      (k : ℤ) - 2 * (S.card : ℤ) := by
  rw [marginK_eq_two_mul_card_yes]
  have hsub : Finset.univ.filter (fun j : Fin k =>
      joinProfile S (fun _ => false) b j = true) ⊆ Sᶜ := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hmem
    have hmem' : j ∈ S := by simpa using hmem
    rw [joinProfile_apply_of_mem S _ b hmem'] at hj
    exact Bool.false_ne_true hj
  have hle : (Finset.univ.filter (fun j : Fin k =>
      joinProfile S (fun _ => false) b j = true)).card ≤ (Sᶜ).card :=
    Finset.card_le_card hsub
  have hcompl : (Sᶜ).card = k - S.card := by
    rw [Finset.card_compl]
    simp
  have hcard : S.card ≤ k := by simpa using Finset.card_le_univ S
  omega

/-- If a coalition `S` votes all `true`, the margin is at least `2|S| - k`. -/
theorem marginK_join_majority_true {k : ℕ} (S : Finset (Fin k))
    (b : CoalitionAction Sᶜ) :
    2 * (S.card : ℤ) - (k : ℤ) ≤
      marginK (joinProfile S (fun _ => true) b) := by
  rw [marginK_eq_two_mul_card_yes]
  have hsup : S ⊆ Finset.univ.filter (fun j : Fin k =>
      joinProfile S (fun _ => true) b j = true) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [joinProfile_apply_of_mem S _ b hj]
  have hge : S.card ≤ (Finset.univ.filter (fun j : Fin k =>
      joinProfile S (fun _ => true) b j = true)).card :=
    Finset.card_le_card hsup
  omega



/-- Against a pure plan on the right, `reachSplit` sums only over the left coalition. -/
theorem reachSplit_purePlan_right {k : ℕ} {Ω : Type} (S : Finset (Fin k))
    (u : Ω → ℝ) (b : CoalitionAction Sᶜ) (next : Profile k → VoteContestK k Ω)
    (x : CoalitionPlan S (.vote next)) :
    reachSplit S u (.vote next) x (purePlan Sᶜ b (.vote next)) =
      ∑ a : CoalitionAction S, x.1 a *
        reachSplit S u (next (joinProfile S a b))
          (x.2 (joinProfile S a b))
          (purePlan Sᶜ b (next (joinProfile S a b))) := by
  simp only [reachSplit, purePlan]
  apply Finset.sum_congr rfl
  intro a _
  rw [pure_sum]

/-- If the right coalition uses the all-`false` pure plan and the margin is at most `-c`
against every left action, then the left coalition cannot reach `true` from `d ≤ c * r`. -/
theorem reachSplit_purePlan_right_false_zero {k : ℕ} (S : Finset (Fin k)) (c : ℤ)
    (hmargin : ∀ a : CoalitionAction S,
      marginK (joinProfile S a (fun _ => false)) ≤ -c) :
    ∀ (r : ℕ) (d : ℤ), d ≤ c * (r : ℤ) →
      ∀ x : CoalitionPlan S (tallyK k r d),
        reachSplit S (payoffK true) (tallyK k r d) x
          (purePlan Sᶜ (fun _ => false) (tallyK k r d)) = 0 := by
  intro r
  induction r with
  | zero =>
      intro d hd x
      have hd0 : d ≤ 0 := by simpa using hd
      have hnot : ¬ (0 : ℤ) < d := not_lt.mpr hd0
      simp [tallyK, reachSplit, payoffK, decide_eq_false hnot]
  | succ r ih =>
      intro d hd x
      simp only [tallyK] at x ⊢
      rw [reachSplit_purePlan_right S (payoffK true)
        (fun _ => false) _ x]
      apply Finset.sum_eq_zero
      intro a _
      have hm := hmargin a
      have hd' : d + marginK (joinProfile S a (fun _ => false)) ≤ c * (r : ℤ) := by
        push_cast at hd
        ring_nf at hd ⊢
        omega
      rw [ih (d + marginK (joinProfile S a (fun _ => false))) hd'
        (x.2 (joinProfile S a (fun _ => false)))]
      ring

/-- If the right coalition uses the all-`true` pure plan and the margin is at least `c`
against every left action, then every valid left plan reaches `true` from `0 < d + c * r`. -/
theorem reachSplit_purePlan_right_true_one {k : ℕ} (S : Finset (Fin k)) (c : ℤ)
    (hmargin : ∀ a : CoalitionAction S,
      c ≤ marginK (joinProfile S a (fun _ => true))) :
    ∀ (r : ℕ) (d : ℤ), 0 < d + c * (r : ℤ) →
      ∀ x : CoalitionPlan S (tallyK k r d),
        CoalitionOk S (tallyK k r d) x →
        reachSplit S (payoffK true) (tallyK k r d) x
          (purePlan Sᶜ (fun _ => true) (tallyK k r d)) = 1 := by
  intro r
  induction r with
  | zero =>
      intro d hd x _
      have hd0 : 0 < d := by simpa using hd
      simp [tallyK, reachSplit, payoffK, decide_eq_true hd0]
  | succ r ih =>
      intro d hd x hx
      simp only [tallyK] at x hx ⊢
      rw [reachSplit_purePlan_right S (payoffK true)
        (fun _ => true) _ x]
      have hrec : ∀ a : CoalitionAction S,
          reachSplit S (payoffK true)
            (tallyK k r (d + marginK (joinProfile S a (fun _ => true))))
            (x.2 (joinProfile S a (fun _ => true)))
            (purePlan Sᶜ (fun _ => true)
              (tallyK k r (d + marginK (joinProfile S a (fun _ => true))))) = 1 := by
        intro a
        apply ih (d + marginK (joinProfile S a (fun _ => true))) ?_
          (x.2 (joinProfile S a (fun _ => true))) (hx.2 _)
        have hm := hmargin a
        push_cast at hd
        ring_nf at hd ⊢
        omega
      simp_rw [hrec]
      simpa using hx.1.2

/-- With an arbitrary left action and an all-`false` right coalition, the margin is at most
`2|S| - k`. -/
theorem marginK_join_right_false_le {k : ℕ} (S : Finset (Fin k))
    (a : CoalitionAction S) :
    marginK (joinProfile S a (fun _ => false)) ≤
      2 * (S.card : ℤ) - (k : ℤ) := by
  rw [marginK_eq_two_mul_card_yes]
  have hsub : Finset.univ.filter (fun j : Fin k =>
      joinProfile S a (fun _ => false) j = true) ⊆ S := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hmem
    have hmem' : j ∈ Sᶜ := by simpa using hmem
    have hmemS : j ∉ S := by simpa using hmem'
    rw [joinProfile_apply_of_not_mem S a (fun _ => false) hmemS] at hj
    exact Bool.false_ne_true hj
  have hle : (Finset.univ.filter (fun j : Fin k =>
      joinProfile S a (fun _ => false) j = true)).card ≤ S.card :=
    Finset.card_le_card hsub
  omega

/-- With an arbitrary left action and an all-`true` right coalition, the margin is at least
`k - 2|S|`. -/
theorem marginK_join_right_true_ge {k : ℕ} (S : Finset (Fin k))
    (a : CoalitionAction S) :
    (k : ℤ) - 2 * (S.card : ℤ) ≤
      marginK (joinProfile S a (fun _ => true)) := by
  rw [marginK_eq_two_mul_card_yes]
  have hsup : Sᶜ ⊆ Finset.univ.filter (fun j : Fin k =>
      joinProfile S a (fun _ => true) j = true) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hmem : j ∉ S := by simpa using hj
    rw [joinProfile_apply_of_not_mem S a (fun _ => true) hmem]
  have hge : (Sᶜ).card ≤ (Finset.univ.filter (fun j : Fin k =>
      joinProfile S a (fun _ => true) j = true)).card :=
    Finset.card_le_card hsup
  have hcompl : (Sᶜ).card = k - S.card := by
    rw [Finset.card_compl]
    simp
  have hcard : S.card ≤ k := by simpa using Finset.card_le_univ S
  omega

/-- A non-majority coalition `S` cannot force `true`: the complement's all-`false` pure plan
holds the terminal result at `false` against every plan of `S`. -/
theorem nonmajority_blocks_true {k : ℕ} (S : Finset (Fin k))
    (hle : 2 * S.card ≤ k) {r : ℕ} (hr : 0 < r) :
    ∀ x : CoalitionPlan S (votePlayK k r),
      reachSplit S (payoffK true) (votePlayK k r) x
        (purePlan Sᶜ (fun _ => false) (votePlayK k r)) = 0 := by
  intro x
  have hc : (0 : ℤ) ≤ (k : ℤ) - 2 * (S.card : ℤ) := by omega
  have hr' : (0 : ℤ) ≤ (r : ℤ) := by positivity
  have h0 : (0 : ℤ) ≤ ((k : ℤ) - 2 * (S.card : ℤ)) * (r : ℤ) :=
    mul_nonneg hc hr'
  have hm : ∀ a : CoalitionAction S,
      marginK (joinProfile S a (fun _ => false)) ≤
        -((k : ℤ) - 2 * (S.card : ℤ)) := by
    intro a
    have h := marginK_join_right_false_le S a
    linarith
  have hres := reachSplit_purePlan_right_false_zero S
    ((k : ℤ) - 2 * (S.card : ℤ)) hm r 0 (by simpa using h0) x
  simpa only [votePlayK] using hres

/-- A strictly minority coalition `S` cannot force `false`: the complement's all-`true` pure
plan holds the terminal result at `true` against every valid plan of `S`. -/
theorem minority_blocks_false {k : ℕ} (S : Finset (Fin k))
    (hlt : 2 * S.card < k) {r : ℕ} (hr : 0 < r) :
    ∀ x : CoalitionPlan S (votePlayK k r),
      CoalitionOk S (votePlayK k r) x →
      reachSplit S (payoffK true) (votePlayK k r) x
        (purePlan Sᶜ (fun _ => true) (votePlayK k r)) = 1 := by
  intro x hx
  have hc : 0 < (k : ℤ) - 2 * (S.card : ℤ) := by omega
  have hr' : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr
  have h0 : (0 : ℤ) < (0 : ℤ) + ((k : ℤ) - 2 * (S.card : ℤ)) * (r : ℤ) := by
    simpa using mul_pos hc hr'
  have hm : ∀ a : CoalitionAction S,
      ((k : ℤ) - 2 * (S.card : ℤ)) ≤
        marginK (joinProfile S a (fun _ => true)) := by
    intro a
    have h := marginK_join_right_true_ge S a
    linarith
  have hres := reachSplit_purePlan_right_true_one S
    ((k : ℤ) - 2 * (S.card : ℤ)) hm r 0 h0 x (by simpa only [votePlayK] using hx)
  simpa only [votePlayK] using hres

/-- No non-majority coalition has a valid plan forcing `true` against all valid complement
plans. -/
theorem nonmajority_not_force_true {k : ℕ} (S : Finset (Fin k))
    (hle : 2 * S.card ≤ k) {r : ℕ} (hr : 0 < r) :
    ¬ ∃ x : CoalitionPlan S (votePlayK k r),
        CoalitionOk S (votePlayK k r) x ∧
          ∀ y : CoalitionPlan Sᶜ (votePlayK k r),
            CoalitionOk Sᶜ (votePlayK k r) y →
            reachSplit S (payoffK true) (votePlayK k r) x y = 1 := by
  rintro ⟨x, _, hx⟩
  have hy : CoalitionOk Sᶜ (votePlayK k r)
      (purePlan Sᶜ (fun _ => false) (votePlayK k r)) :=
    purePlan_ok Sᶜ (fun _ => false) (votePlayK k r)
  have h1 := hx _ hy
  have h0 := nonmajority_blocks_true S hle hr x
  linarith

/-- No strictly minority coalition has a valid plan forcing `false` against all valid
complement plans. -/
theorem minority_not_force_false {k : ℕ} (S : Finset (Fin k))
    (hlt : 2 * S.card < k) {r : ℕ} (hr : 0 < r) :
    ¬ ∃ x : CoalitionPlan S (votePlayK k r),
        CoalitionOk S (votePlayK k r) x ∧
          ∀ y : CoalitionPlan Sᶜ (votePlayK k r),
            CoalitionOk Sᶜ (votePlayK k r) y →
            reachSplit S (payoffK true) (votePlayK k r) x y = 0 := by
  rintro ⟨x, hxok, hx⟩
  have hy : CoalitionOk Sᶜ (votePlayK k r)
      (purePlan Sᶜ (fun _ => true) (votePlayK k r)) :=
    purePlan_ok Sᶜ (fun _ => true) (votePlayK k r)
  have h1 := hx _ hy
  have h0 := minority_blocks_false S hlt hr x hxok
  linarith

/-- **Majority forcing theorem.**  In the `k`-voter whole-play tally game, any coalition
with strictly more than half of the voters can force either terminal result from tally zero
in every positive number of rounds. -/
theorem majority_force_either {k : ℕ} (S : Finset (Fin k))
    (hmaj : (k : ℤ) < 2 * (S.card : ℤ)) {r : ℕ} (hr : 0 < r) :
    (∀ y : CoalitionPlan Sᶜ (votePlayK k r),
      reachSplit S (payoffK true) (votePlayK k r)
        (purePlan S (fun _ => false) (votePlayK k r)) y = 0) ∧
    (∀ y : CoalitionPlan Sᶜ (votePlayK k r),
      CoalitionOk Sᶜ (votePlayK k r) y →
      reachSplit S (payoffK true) (votePlayK k r)
        (purePlan S (fun _ => true) (votePlayK k r)) y = 1) := by
  have hc : 0 < 2 * (S.card : ℤ) - (k : ℤ) := by omega
  have hr' : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr
  constructor
  · intro y
    have hd : (0 : ℤ) ≤ (2 * (S.card : ℤ) - (k : ℤ)) * (r : ℤ) :=
      le_of_lt (mul_pos hc hr')
    have hm : ∀ b : CoalitionAction Sᶜ,
        marginK (joinProfile S (fun _ => false) b) ≤
          -((2 * (S.card : ℤ) - (k : ℤ))) := by
      intro b
      have h := marginK_join_majority_false S b
      linarith
    have hres := reachSplit_purePlan_false_zero S
      (2 * (S.card : ℤ) - (k : ℤ)) hm r 0 (by simpa using hd) y
    simpa only [votePlayK] using hres
  · intro y hy
    have hd : 0 < (0 : ℤ) + ((2 * (S.card : ℤ) - (k : ℤ)) * (r : ℤ)) := by
      simpa using mul_pos hc hr'
    have hm : ∀ b : CoalitionAction Sᶜ,
        (2 * (S.card : ℤ) - (k : ℤ)) ≤
          marginK (joinProfile S (fun _ => true) b) := by
      intro b
      have h := marginK_join_majority_true S b
      linarith
    have hres := reachSplit_purePlan_true_one S
      (2 * (S.card : ℤ) - (k : ℤ)) hm r 0 hd y (by simpa only [votePlayK] using hy)
    simpa only [votePlayK] using hres



/-- **Five-voter majority.**  Any three of the five voters can force either terminal result
from tally zero in every positive number of rounds. -/
theorem five_three_voters_force_either (S : Finset (Fin 5)) (hS : S.card = 3)
    {r : ℕ} (hr : 0 < r) :
    (∀ y : CoalitionPlan Sᶜ (votePlayK 5 r),
      reachSplit S (payoffK true) (votePlayK 5 r)
        (purePlan S (fun _ => false) (votePlayK 5 r)) y = 0) ∧
    (∀ y : CoalitionPlan Sᶜ (votePlayK 5 r),
      CoalitionOk Sᶜ (votePlayK 5 r) y →
      reachSplit S (payoffK true) (votePlayK 5 r)
        (purePlan S (fun _ => true) (votePlayK 5 r)) y = 1) := by
  apply majority_force_either S
  · omega
  · exact hr

/-- In the five-voter game, no two-voter coalition can force either terminal result from
tally zero in a positive number of rounds. -/
theorem five_two_voters_cannot_force_either (S : Finset (Fin 5)) (hS : S.card = 2)
    {r : ℕ} (hr : 0 < r) :
    (¬ ∃ x : CoalitionPlan S (votePlayK 5 r),
        CoalitionOk S (votePlayK 5 r) x ∧
          ∀ y : CoalitionPlan Sᶜ (votePlayK 5 r),
            CoalitionOk Sᶜ (votePlayK 5 r) y →
            reachSplit S (payoffK true) (votePlayK 5 r) x y = 1) ∧
    (¬ ∃ x : CoalitionPlan S (votePlayK 5 r),
        CoalitionOk S (votePlayK 5 r) x ∧
          ∀ y : CoalitionPlan Sᶜ (votePlayK 5 r),
            CoalitionOk Sᶜ (votePlayK 5 r) y →
            reachSplit S (payoffK true) (votePlayK 5 r) x y = 0) := by
  constructor
  · exact nonmajority_not_force_true S (by omega) hr
  · exact minority_not_force_false S (by omega) hr

/-- **Correlated whole-play vote for every positive number of voters.**  For any `k ≥ 1`
and any positive number of rounds there is a valid correlated plan under which both terminal
results have probability exactly `1/2`. -/
theorem many_vote_atOnce {k : ℕ} (hk : 0 < k) {r : ℕ} (hr : 0 < r) :
    ∃ σ : JointPlanK k (votePlayK k r), JointOkK (votePlayK k r) σ ∧
      ∀ g : Bool, jointReachK (payoffK g) (votePlayK k r) σ = 1 / 2 := by
  cases k with
  | zero => omega
  | succ j =>
      cases r with
      | zero => omega
      | succ r =>
          refine ⟨commonJointPlan (k := j) (r + 1) 0, ?_, ?_⟩
          · simpa only [votePlayK] using commonJointPlan_ok (k := j) (r + 1) 0
          · intro g
            simpa only [votePlayK] using jointReachK_common_votePlay (k := j) r g

/-- The five-voter correlated vote: in every positive number of rounds there is a valid joint
plan of all five voters giving each terminal result probability `1/2`. -/
theorem five_vote_atOnce {r : ℕ} (hr : 0 < r) :
    ∃ σ : JointPlanK 5 (votePlayK 5 r), JointOkK (votePlayK 5 r) σ ∧
      ∀ g : Bool, jointReachK (payoffK g) (votePlayK 5 r) σ = 1 / 2 :=
  many_vote_atOnce (k := 5) (by norm_num) hr

end SafeAgents.VoteManyPlay
