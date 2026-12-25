import Trial.Levels.FamilyCount

/-!
# Trial: what the human knows in the two ways of counting at a hand-over (plan task 6.1)

`FamilyCount.lean` has two counts at a hand-over with the entry law `ε`: `inside`, the count of the
mean row, and `mean`, the mean of the counts of the entry states. They differ in whether the entry
state is known when a goal is **fixed**: in `inside` a goal is one sequence of waypoints for all
entry states, in `mean` it names the entry state (`FamilyCountGoals.lean`).

**They do not differ in whether the human sees the entry state before acting.** In both the
probability `q(y, w)` is that of the behaviour at `y`. For a human who chooses an action, this is
the best action for `w` at `y` (`seen`), and the mean of these probabilities is the capability of
the best plan that reads the entry state (`seen_isGreatest`). A human who does not see the entry
state has one action for all entry states (`unseen`), and a third count:

* `unseen_le_inside`: it is at most `inside`, and so at most `mean` for `ζ ≥ 1`; for positive
  volumes and counts it equals `inside` exactly if for every waypoint one action is the best at all
  entry states of the law (`unseen_eq_inside_iff`), for example if the human has no choice.
* So "in the first way the human does not learn which state was entered before they go on" is right
  if *go on* means *fix a goal*, and false if it means *act* (`UnseenIsInside`,
  `not_UnseenIsInside`). Example with three different numbers (`Three.counts`): 3/2, 9/4 and 5/2.

None of the three is chosen here.
-/

namespace SafeAgents.EntryCount

variable {Y W A : Type}

/-- **The best aim of a human who sees the entry state.**

* `Y`, `W`, `A`: the entry states, the waypoints and the actions (implicit)
* `acts`, `hne`: the menu, not empty; it is the same at all entry states, so it tells nothing
* `P`: the discounted probability that the move from `y` under `a` ends at `w`
* `y`, `w`: the entry state and the waypoint aimed at

The result is the greatest of the probabilities of `w` from `y` over the menu. -/
noncomputable def seen (acts : Finset A) (hne : acts.Nonempty) (P : Y → A → W → ℝ) (y : Y)
    (w : W) : ℝ :=
  acts.sup' hne fun a => P y a w

/-- **The best aim of a human who does not see the entry state**: one action for all entry states.

* `Y`, `W`, `A`, `acts`, `hne`, `P`: as in `EntryCount.seen`
* `ε`: the entry law
* `w`: the waypoint aimed at

The result is the greatest over the menu of the mean probabilities of `w`. -/
noncomputable def unseen (acts : Finset A) (hne : acts.Nonempty) (ε : Meas ℝ Y) (P : Y → A → W → ℝ)
    (w : W) : ℝ :=
  acts.sup' hne fun a => Meas.expect ε fun y => P y a w

variable {acts : Finset A} (hne : acts.Nonempty) {ε : Meas ℝ Y}

/-- **The mean of the best aims is the capability of the best plan that reads the entry state**: so
the probability in `inside` is that of a human who fixes the goal, then sees the entry state, then
acts.

* `Y`, `W`, `A`, `acts`, `hne`: as in `EntryCount.seen`
* `ε`, `hε`: the entry law, with weights that are not negative
* `P`, `w`: the probabilities and the waypoint aimed at

The result is that the mean of `seen` is the greatest mean probability of `w` over the plans
`σ : Y → A` on the menu. -/
theorem seen_isGreatest (hε : Meas.NonNeg ε) (P : Y → A → W → ℝ) (w : W) :
    IsGreatest {c | ∃ σ : Y → A, (∀ y, σ y ∈ acts) ∧ c = Meas.expect ε fun y => P y (σ y) w}
      (Meas.expect ε fun y => seen acts hne P y w) := by
  constructor
  · choose σ hσ e using fun y => acts.exists_mem_eq_sup' hne fun a => P y a w
    exact ⟨σ, hσ, Meas.expect_congr fun y _ => e y⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    exact Meas.expect_mono hε fun y _ => Finset.le_sup' (fun a => P y a w) (hσ y)

/-- **Not seeing the entry state never raises a capability.**

* `Y`, `W`, `A`, `acts`, `hne`, `ε`, `hε`, `P`, `w`: as in `seen_isGreatest`

The result is `unseen … w ≤ E_ε[seen … · w]`. -/
theorem unseen_le (hε : Meas.NonNeg ε) (P : Y → A → W → ℝ) (w : W) :
    unseen acts hne ε P w ≤ Meas.expect ε fun y => seen acts hne P y w :=
  Finset.sup'_le hne _ fun _ ha =>
    Meas.expect_mono hε fun y _ => Finset.le_sup' (fun a => P y a w) ha

/-- **When seeing the entry state does not matter for a waypoint**: exactly if one action is the
best for it at every entry state that the law charges.

* `Y`, `W`, `A`, `acts`, `hne`, `ε`, `hε`, `P`, `w`: as in `seen_isGreatest`

The result is the equivalence. -/
theorem unseen_eq_iff (hε : Meas.NonNeg ε) (P : Y → A → W → ℝ) (w : W) :
    unseen acts hne ε P w = Meas.expect ε (fun y => seen acts hne P y w) ↔
      ∃ a ∈ acts, ∀ y ∈ ε.support, P y a w = seen acts hne P y w := by
  constructor
  · intro h
    obtain ⟨a, ha, e⟩ := acts.exists_mem_eq_sup' hne fun a => Meas.expect ε fun y => P y a w
    refine ⟨a, ha, fun y hy => ?_⟩
    have h1 : ∑ y ∈ ε.support, ε y • P y a w = ∑ y ∈ ε.support, ε y • seen acts hne P y w :=
      e.symm.trans h
    have h2 := (Finset.sum_eq_sum_iff_of_le fun y _ => mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun a => P y a w) ha) (hε y)).1 h1 y hy
    exact mul_left_cancel₀ (Finsupp.mem_support_iff.1 hy) h2
  · rintro ⟨a, ha, e⟩
    refine le_antisymm (unseen_le hne hε P w) ?_
    rw [← Meas.expect_congr fun y hy => e y hy]
    exact Finset.le_sup' (fun a => Meas.expect ε fun y => P y a w) ha

/-- a mean probability under the best single action is not negative.

* `Y`, `W`, `A`, `acts`, `hne`, `ε`, `hε`, `P`, `w`: as in `seen_isGreatest`
* `hP`: the probabilities are not negative

The result is `0 ≤ unseen … w`. -/
theorem unseen_nonneg (hε : Meas.NonNeg ε) {P : Y → A → W → ℝ} (hP : ∀ y a w, 0 ≤ P y a w)
    (w : W) : 0 ≤ unseen acts hne ε P w := by
  obtain ⟨a, ha⟩ := hne
  exact (Meas.expect_nonneg hε fun y _ => hP y a w).trans
    (Finset.le_sup' (fun a => Meas.expect ε fun y => P y a w) ha)

/-- one waypoint in the count of a human who does not see the entry state and in `inside`.

* `Y`, `W`, `A`, `acts`, `hne`, `ε`, `hε`, `P`, `hP`, `w`: as in `unseen_nonneg`
* `ζ`, `hζ`: the exponent, not negative
* `m`, `v`, `hm`, `hv`: the volume of the waypoint and its count, not negative

The result is the inequality of the two terms. -/
theorem unseen_term_le {ζ : ℝ} (hζ : 0 ≤ ζ) (hε : Meas.NonNeg ε) {P : Y → A → W → ℝ}
    (hP : ∀ y a w, 0 ≤ P y a w) (w : W) {m v : ℝ} (hm : 0 ≤ m) (hv : 0 ≤ v) :
    termReal ζ m (unseen acts hne ε P w) * v ≤
      termReal ζ m (Meas.expect ε fun y => seen acts hne P y w) * v :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (unseen_nonneg hne hε hP w) (unseen_le hne hε P w) hζ) (Real.rpow_nonneg hm _)) hv

/-- **The count of a human who never sees the entry state is at most `inside`.**

* `Y`, `W`, `A`, `acts`, `hne`, `ε`, `hε`, `P`: as in `seen_isGreatest`
* `hP`: the probabilities are not negative
* `ζ`, `hζ`: the exponent, not negative
* `t`, `μ`, `V`, `hμ`, `hV`: the waypoints, their volumes and counts, not negative

The result is the inequality of the two counts. -/
theorem unseen_le_inside {ζ : ℝ} (hζ : 0 ≤ ζ) (hε : Meas.NonNeg ε) {P : Y → A → W → ℝ}
    (hP : ∀ y a w, 0 ≤ P y a w) {t : Finset W} {μ V : W → ℝ} (hμ : ∀ w ∈ t, 0 ≤ μ w)
    (hV : ∀ w ∈ t, 0 ≤ V w) :
    row ζ t μ (unseen acts hne ε P) V ≤ inside ζ ε t μ (seen acts hne P) V :=
  add_le_add le_rfl (Finset.sum_le_sum fun w hw =>
    unseen_term_le hne hζ hε hP w (hμ w hw) (hV w hw))

/-- **When `inside` is the count of a human who never sees the entry state**: exactly if for every
waypoint one action is the best at all entry states of the law.

* `Y`, `W`, `A`, `acts`, `hne`, `ε`, `hε`, `P`, `hP`: as in `unseen_le_inside`
* `ζ`, `hζ`: the exponent, positive
* `t`, `μ`, `V`, `hμ`, `hV`: the waypoints, their volumes and counts, positive

The result is the equivalence. -/
theorem unseen_eq_inside_iff {ζ : ℝ} (hζ : 0 < ζ) (hε : Meas.NonNeg ε) {P : Y → A → W → ℝ}
    (hP : ∀ y a w, 0 ≤ P y a w) {t : Finset W} {μ V : W → ℝ} (hμ : ∀ w ∈ t, 0 < μ w)
    (hV : ∀ w ∈ t, 0 < V w) :
    row ζ t μ (unseen acts hne ε P) V = inside ζ ε t μ (seen acts hne P) V ↔
      ∀ w ∈ t, ∃ a ∈ acts, ∀ y ∈ ε.support, P y a w = seen acts hne P y w := by
  rw [inside, row, row, add_right_inj, Finset.sum_eq_sum_iff_of_le fun w hw =>
    unseen_term_le hne hζ.le hε hP w (hμ w hw).le (hV w hw).le]
  refine forall₂_congr fun w hw => ?_
  rw [mul_left_inj' (hV w hw).ne', termReal, termReal,
    mul_right_inj' (Real.rpow_pos_of_pos (hμ w hw) _).ne',
    Real.rpow_left_inj (unseen_nonneg hne hε hP w)
      ((unseen_nonneg hne hε hP w).trans (unseen_le hne hε P w)) hζ.ne',
    unseen_eq_iff hne hε P w]

/-- the claim that in the first way of counting the human does not see which state was entered
before they act: that `inside`, with the best aims at the entry states, is the count of a human with
one action for all entry states. It is false (`not_UnseenIsInside`); `unseen_eq_inside_iff` says
when it holds.

The result is a proposition on all data that are positive (the volumes and the counts) or not
negative (the probabilities). -/
def UnseenIsInside : Prop :=
  ∀ (Y W A : Type) (acts : Finset A) (hne : acts.Nonempty) (ζ : ℝ) (ε : Meas ℝ Y)
    (P : Y → A → W → ℝ) (t : Finset W) (μ V : W → ℝ), 1 ≤ ζ → Meas.IsProb ε →
      (∀ y a w, 0 ≤ P y a w) → (∀ w, 0 < μ w) → (∀ w, 0 < V w) →
        row ζ t μ (unseen acts hne ε P) V = inside ζ ε t μ (seen acts hne P) V

namespace Three

/-- the probabilities of the example. From the entry state `false` the action `false` leads for sure
to the waypoint `false`, and `true` to none that counts; from the entry state `true` the action
`true` leads for sure to the waypoint `false` and `false` to the waypoint `true`.

* `y`, `a`, `w`: the entry state, the action and the waypoint

The result is 1 or 0. -/
def prob (y a w : Bool) : ℝ :=
  if (y = false ∧ a = false ∧ w = false) ∨ (y = true ∧ a = !w) then 1 else 0

/-- **Three different counts**: with the law (1/2, 1/2), `ζ = 2` and all volumes and counts 1, a
human who never sees the entry state has the count 3/2, one who sees it after the goal is fixed 9/4,
one who sees it before the goal is fixed 5/2.

The result is the three equations. -/
theorem counts :
    row 2 Finset.univ (fun _ => 1) (unseen Finset.univ Finset.univ_nonempty Halves.law prob)
        (fun _ => 1) = 3 / 2 ∧
      inside 2 Halves.law Finset.univ (fun _ => 1) (seen Finset.univ Finset.univ_nonempty prob)
        (fun _ => 1) = 9 / 4 ∧
      mean 2 Halves.law Finset.univ (fun _ => 1) (seen Finset.univ Finset.univ_nonempty prob)
        (fun _ => 1) = 5 / 2 := by
  have hu : ∀ f : Bool → ℝ, Finset.univ.sup' Finset.univ_nonempty f = max (f true) (f false) :=
    fun f => by
      refine le_antisymm (Finset.sup'_le _ _ fun b _ => ?_) (max_le ?_ ?_)
      · cases b
        · exact le_max_right _ _
        · exact le_max_left _ _
      · exact Finset.le_sup' f (Finset.mem_univ _)
      · exact Finset.le_sup' f (Finset.mem_univ _)
  simp only [mean, inside, row, termReal, unseen, seen, hu, Halves.expect_law, prob,
    Fintype.sum_bool]
  norm_num

end Three

/-- **In the first way the human may see the entry state before acting**: the claim
`UnseenIsInside` is false, by the example `Three` (3/2 against 9/4).

The result is the negation of the claim. -/
theorem not_UnseenIsInside : ¬ UnseenIsInside := fun h => by
  have e := h Bool Bool Bool Finset.univ Finset.univ_nonempty 2 Halves.law Three.prob Finset.univ
    (fun _ => 1) (fun _ => 1) one_le_two Halves.law_isProb
    (fun y a w => by unfold Three.prob; split_ifs <;> norm_num) (fun _ => one_pos) fun _ => one_pos
  rw [Three.counts.1, Three.counts.2.1] at e
  norm_num at e

end SafeAgents.EntryCount
