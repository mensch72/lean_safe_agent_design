import SafeAgents.Power.CompoundAxioms

/-!
# What refining one stretch of a model does to the count

For the axioms of `SafeAgents/Power/CompoundAxioms.lean`.

* **Where a refinement adds** (`WayModel.count_eq_within_add`): the count of the new model at an
  entry is the count of the goals that end inside it (`WayModel.within`, at least 1, and exactly 1
  when each move ends at an exit), plus the passage sum with the values at the exits. The passage
  sum is what the coarse move contributed: equal to it under `Consistent` and `Proportional`
  (`passage_of_proportional`), at least as much under `SubConsistent` when `ζ ≥ 1`
  (`le_passage_of_subConsistent`). So a consistent and proportional refinement adds exactly the
  goals that end inside the new model, which is why (H1) fails as worded.
* **Verdicts**: `axiomH1Step_compoundCount` (every multiplicative term that splits, every ordered
  field) and `axiomH3_compoundCount` (the note's term with `ζ ≥ 1`). Both rest on one induction,
  `AddsModel.count_rel`.
* (H3) is about the count of a human. The level L can rise or fall under a consistent refinement,
  also if durations and landings stay the same: L adds up the power at every event over time, and a
  finer model shows events in the middle of a coarse move, at which a person has other power than at
  its start (`TwoTab.chain_level`, `TwoTab.fork_level`, `Trial/Power/CompoundExamples.lean`).
-/

namespace SafeAgents

namespace WayModel

variable {K D H A Ar X : Type}

/-- **The goals that end inside a model**: the count with the weight 0 at the terminal states.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`: the scalars form a field
* `M`: the model
* `term`, `p₀`, `disc`: as in `WayModel.wayTerm`
* `h`: the human

The result is a function on the states. -/
noncomputable def within [Field K] (M : WayModel K D H A Ar X) (term : K → K → K) (p₀ : K)
    (disc : D → K) (h : H) : X → K :=
  linSolve M.rank (M.endVal (fun _ => 0) 1) (M.countKern term p₀ disc h)

/-- **The count is the count of the goals that end inside plus the passage sum** with the
continuation counts at the terminal states.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`: the scalars form a field
* `M`: the model (implicit)
* `hM`: the rank law of `M`
* `term`, `p₀`, `disc`, `Vbar`: as in `WayModel.count`
* `h`: the human
* `x`: the state

The result is `M.count … h x = M.within … h x + M.passage … (Vbar h) h x`. -/
theorem count_eq_within_add [Field K] {M : WayModel K D H A Ar X} (hM : M.RankLaw)
    (term : K → K → K) (p₀ : K) (disc : D → K) (Vbar : H → X → K) (h : H) (x : X) :
    M.count term p₀ disc Vbar h x =
      M.within term p₀ disc h x + M.passage term p₀ disc (Vbar h) h x := by
  have e : M.countConst (Vbar h) =
      fun x => M.endVal (fun _ => 0) 1 x + M.endVal (Vbar h) 0 x := funext fun x => by
    unfold countConst endVal
    split_ifs <;> simp
  unfold count within passage
  rw [e]
  exact congrFun (linSolve_add (countKern_rankDecreasing hM term p₀ disc h) _ _) x

/-- where each move ends at a terminal state, only the empty goal ends inside.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`: the scalars form a field
* `M`: the model (implicit)
* `hM`: the rank law of `M`
* `term`, `p₀`, `disc`: as in `WayModel.wayTerm`
* `h`: the human
* `x`: the state (implicit)
* `hx`: `x` is not terminal
* `h1`: each move from `x` ends at a terminal state

The result is `M.within term p₀ disc h x = 1`. -/
theorem within_of_oneMove [Field K] {M : WayModel K D H A Ar X} (hM : M.RankLaw)
    (term : K → K → K) (p₀ : K) (disc : D → K) (h : H) {x : X} (hx : M.terminal x = false)
    (h1 : ∀ y ∈ M.ways h x, M.terminal y.2 = true) : M.within term p₀ disc h x = 1 := by
  unfold within
  rw [linSolve_eq (countKern_rankDecreasing hM term p₀ disc h)]
  have hk : M.countKern term p₀ disc h x = ∑ y ∈ M.ways h x,
      M.wayTerm term p₀ disc h x y • Meas.pure y.2 := by simp [countKern, hx]
  rw [hk, compound_expect_sum, Finset.sum_eq_zero, add_zero]
  · simp [endVal, hx]
  · intro y hy
    have hk0 : M.countKern term p₀ disc h y.2 = 0 := by simp [countKern, h1 y hy]
    rw [Meas.expect_smul, Meas.expect_pure, linSolve_of_zero _ _ hk0]
    simp [endVal, h1 y hy]

section Order

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {M : WayModel K D H A Ar X}

/-- the terms of the goals are not negative, for sound data.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `M`: the model (implicit)
* `hs`: the data of `M` are sound
* `term`: the term (implicit)
* `ht`: `term` is not negative on arguments that are not negative
* `p₀`: the yardstick (implicit)
* `hp`: `p₀` is not negative
* `disc`: the discount (implicit)
* `hd`: `disc` is not negative
* `h`: the human
* `g`: the itinerary
* `x`: the state from which it starts

The result is `0 ≤ M.goalTerm term p₀ disc h x g`. -/
theorem goalTerm_nonneg (hs : M.Sound) {term : K → K → K}
    (ht : ∀ w q, 0 ≤ w → 0 ≤ q → 0 ≤ term w q) {p₀ : K} (hp : 0 ≤ p₀) {disc : D → K}
    (hd : ∀ d, 0 ≤ disc d) (h : H) (g : List (Option A × X)) (x : X) :
    0 ≤ M.goalTerm term p₀ disc h x g := by
  induction g generalizing x with
  | nil => exact zero_le_one
  | cons y g ih =>
    refine mul_nonneg (ht _ _ (div_nonneg (mul_nonneg ?_ (hs.stateW_pos y.2).le) hp)
      (Meas.expect_nonneg (hs.aim_sub h x y).1 fun d _ => hd d)) (ih y.2)
    cases y.1 with
    | none => exact zero_le_one
    | some a => exact (hs.actW_pos h a).le

/-- at least the empty goal ends inside a model at a state that is not terminal.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `M`: the model (implicit)
* `hM`: the rank law of `M`
* `hs`: the data of `M` are sound
* `term`, `ht`, `p₀`, `hp`, `disc`, `hd`: as in `goalTerm_nonneg`
* `h`: the human
* `x`: the state (implicit)
* `hx`: `x` is not terminal

The result is `1 ≤ M.within term p₀ disc h x`. -/
theorem one_le_within (hM : M.RankLaw) (hs : M.Sound) {term : K → K → K}
    (ht : ∀ w q, 0 ≤ w → 0 ≤ q → 0 ≤ term w q) {p₀ : K} (hp : 0 ≤ p₀) {disc : D → K}
    (hd : ∀ d, 0 ≤ disc d) (h : H) {x : X} (hx : M.terminal x = false) :
    1 ≤ M.within term p₀ disc h x := by
  unfold within
  rw [solve_eq_sum_goals hM]
  have h0 : ∀ g ∈ M.goals h x,
      0 ≤ M.goalTerm term p₀ disc h x g * M.endVal (fun _ => 0) 1 (goalEnd x g) := fun g _ => by
    refine mul_nonneg (goalTerm_nonneg hs ht hp hd h g x) ?_
    unfold endVal
    split_ifs
    · exact le_rfl
    · exact zero_le_one
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum h0 ((mem_goals hM h [] x).2 trivial))
  simp [goalTerm, goalEnd, endVal, hx]

end Order

/-- **The passage sum is linear in the weights of the ends.**

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`: the scalars form a field
* `ι`: the indices of the weights (implicit)
* `M`: the model (implicit)
* `hM`: the rank law of `M`
* `term`, `p₀`, `disc`: as in `WayModel.wayTerm`
* `h`: the human
* `t`: a finite set of indices
* `g`: a family of weights of the ends
* `v`: the coefficients
* `x`: the state

The result is `∑ i ∈ t, M.passage … (g i) h x * v i = M.passage … (∑ i ∈ t, g i · * v i) h x`. -/
theorem sum_passage [Field K] {ι : Type} {M : WayModel K D H A Ar X} (hM : M.RankLaw)
    (term : K → K → K) (p₀ : K) (disc : D → K) (h : H) (t : Finset ι) (g : ι → X → K)
    (v : ι → K) (x : X) :
    ∑ i ∈ t, M.passage term p₀ disc (g i) h x * v i =
      M.passage term p₀ disc (fun e => ∑ i ∈ t, g i e * v i) h x := by
  unfold passage
  simp only [solve_eq_sum_goals hM, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  unfold endVal
  split_ifs
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  · simp

end WayModel

section Exit

variable {K A X Z : Type} [Field K]

/-- the shares of an exit in the waypoints `(act e, x′)`, one for each state `x′` that the exit law
charges, are the exit law.

* `K`, `A`, `X`, `Z`: as in `exitShare` (implicit)
* `[Field K]`: the scalars form a field
* `[DecidableEq (Option A × X)]`: the waypoints can be compared
* `ε`, `act`: the exit law and the action that each exit stands for
* `e`: the exit
* `v`: a function on the states

The result is `∑ y ∈ …, exitShare ε act y e * v y.2 = Meas.expect (ε e) v`. -/
theorem sum_exitShare_image [DecidableEq (Option A × X)] (ε : Z → Meas K X) (act : Z → Option A)
    (e : Z) (v : X → K) :
    ∑ y ∈ (ε e).support.image (fun x' => (act e, x')), exitShare ε act y e * v y.2 =
      Meas.expect (ε e) v := by
  rw [Finset.sum_image fun x _ x' _ hx => (Prod.mk.injEq _ _ _ _ ▸ hx).2]
  refine Finset.sum_congr rfl fun x' _ => ?_
  simp [exitShare]

/-- the share of an exit in a waypoint outside those of `sum_exitShare_image` is 0.

* `K`, `A`, `X`, `Z`: as in `exitShare` (implicit)
* `[Field K]`: the scalars form a field
* `[DecidableEq (Option A × X)]`: the waypoints can be compared
* `ε`, `act`: the exit law and the action that each exit stands for (implicit)
* `e`: the exit (implicit)
* `y`: the waypoint (implicit)
* `hy`: `y` is not one of these waypoints

The result is `exitShare ε act y e = 0`. -/
theorem exitShare_eq_zero [DecidableEq (Option A × X)] {ε : Z → Meas K X} {act : Z → Option A}
    {e : Z} {y : Option A × X} (hy : y ∉ (ε e).support.image (fun x' => (act e, x'))) :
    exitShare ε act y e = 0 := by
  unfold exitShare
  split_ifs with ha
  · by_contra hne
    exact hy (Finset.mem_image.2 ⟨y.2, Finsupp.mem_support_iff.2 hne, by rw [ha]⟩)
  · rfl

/-- **The value after an exit, by coarse waypoints**, when the exit leads to waypoints of `W` only.

* `K`, `A`, `X`, `Z`: as in `exitShare` (implicit)
* `[Field K]`: the scalars form a field
* `ε`, `act`: the exit law and the action that each exit stands for
* `W`: a set of coarse waypoints
* `e`: the exit (implicit)
* `he`: `e` leads to `W`
* `v`: a function on the coarse states

The result is `∑ y ∈ W, exitShare ε act y e * v y.2 = Meas.expect (ε e) v`. -/
theorem sum_exitShare (ε : Z → Meas K X) (act : Z → Option A) (W : Finset (Option A × X)) {e : Z}
    (he : ∀ x' ∈ (ε e).support, (act e, x') ∈ W) (v : X → K) :
    ∑ y ∈ W, exitShare ε act y e * v y.2 = Meas.expect (ε e) v := by
  classical
  rw [← sum_exitShare_image ε act e v]
  symm
  refine Finset.sum_subset (fun y hy => ?_) fun y _ hy => by rw [exitShare_eq_zero hy, zero_mul]
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hy
  exact he x' hx'

/-- the value after an exit is at least its part on a set `W` of coarse waypoints.

* `K`, `A`, `X`, `Z`: as in `exitShare` (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `ε`, `act`: the exit law and the action that each exit stands for
* `W`: a set of coarse waypoints
* `e`: the exit (implicit)
* `he`: the weights of `ε e` are not negative
* `v`: a function on the coarse states (implicit)
* `hv`: `v` is not negative

The result is `∑ y ∈ W, exitShare ε act y e * v y.2 ≤ Meas.expect (ε e) v`. -/
theorem sum_exitShare_le [LinearOrder K] [IsStrictOrderedRing K] (ε : Z → Meas K X)
    (act : Z → Option A) (W : Finset (Option A × X)) {e : Z} (he : Meas.NonNeg (ε e))
    {v : X → K} (hv : ∀ x, 0 ≤ v x) :
    ∑ y ∈ W, exitShare ε act y e * v y.2 ≤ Meas.expect (ε e) v := by
  classical
  have h0 : ∀ y, 0 ≤ exitShare ε act y e * v y.2 := fun y => by
    refine mul_nonneg ?_ (hv y.2)
    unfold exitShare
    split_ifs
    · exact (Meas.nonNeg_iff _).1 he y.2
    · exact le_rfl
  rw [← sum_exitShare_image ε act e v]
  refine le_trans (le_of_eq (Finset.sum_subset (Finset.inter_subset_left
    (s₂ := (ε e).support.image fun x' => (act e, x'))) fun y hy hy' => ?_).symm)
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun y _ _ => h0 y)
  rw [exitShare_eq_zero fun hm => hy' (Finset.mem_inter.2 ⟨hy, hm⟩), zero_mul]

end Exit

end SafeAgents
