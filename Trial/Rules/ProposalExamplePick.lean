import Trial.Rules.ProposalPick
import Trial.Rules.ProposalExampleTwo

/-!
# Tea or salad: which of the two solutions is picked (trial)

In this example the user's formula, with the robot's own values as references, has a solution that
takes the safe way and one that blocks the garden door (`home_own_two` in
`Trial/Rules/ProposalExampleTwo.lean`). A pick says which of them is meant
(`Trial/Rules/ProposalPick.lean`).

**`home_pick`**: of all solutions the one with the greatest long-term power takes the safe way with
a probability above 2/3, and the one with the least long-term power blocks the garden door with a
probability above 0.86. For each of the two picks there is exactly one such behaviour.

**On the way** (`home_mute_le`): no solution of the formula switches off the microphone with a
probability above 1/4, although switching it off for sure would count as no loss for a robot that
is going to do so.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

/-- A bound for the exponential function on the numbers that occur here.

* `y`, `h1`, `h2`: a number between 4/3 and 10

The result is `exp(y − 8) < y − 1`. -/
theorem exp_lt_line {y : ℝ} (h1 : 4 / 3 < y) (h2 : y ≤ 10) : Real.exp (y - 8) < y - 1 := by
  rcases le_or_gt y 2 with h | h
  · have h3 := Real.add_one_le_exp (6 : ℝ)
    have h4 : Real.exp (y - 8) ≤ Real.exp (-6) := Real.exp_le_exp.2 (by linarith)
    have h5 : Real.exp (-6) ≤ 1 / 7 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  rcases le_or_gt y 8 with h' | h'
  · have h4 : Real.exp (y - 8) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.2 (by linarith)
    linarith
  rcases le_or_gt y 9 with h'' | h''
  · have h4 : Real.exp (y - 8) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
    have h5 := Real.exp_one_lt_d9
    linarith
  · have h4 : Real.exp (y - 8) ≤ Real.exp 2 := Real.exp_le_exp.2 (by linarith)
    have h5 := home_exp.2.1
    linarith

/-- **No solution often switches off the microphone.**

* `p`, `hp`: a behaviour that follows the user's formula in the example

The result is a probability of at most 1/4. -/
theorem home_mute_le {p : HomeSt → HomeAct → ℝ} (hp : home.Obeys homeB homeOwn p) :
    p .start .mute ≤ 1 / 4 := by
  by_contra hu
  rw [not_le] at hu
  have hl : ∀ s, homeModel.terminal s = false → p s ∈ lawsOn (homeModel.robotMenu s) :=
    fun s hs => (hp s hs).1
  have hπ : IsPolicy homeModel.robotMenu (home.policy p) := Proposal.policy_isPolicy home_ok hl
  have hu1 : p .start .mute ≤ 1 := lawsOn_le_one (hl .start rfl) _
  have hm : homeOwn.cap (home.policy p) .start = (max (1 / 10) (1 - p .start .mute))⁻¹ - 1 :=
    home_own_steer hπ (home_policy_prob p (by decide))
  -- the level as the inverse of a number between 1/10 and 3/4
  set w := max (1 / 10) (1 - p .start .mute) with hw
  have w1 : 1 / 10 ≤ w := le_max_left _ _
  have w2 : w < 3 / 4 := max_lt (by norm_num) (by linarith)
  have w0 : 0 < w := by linarith
  have y1 : 4 / 3 < w⁻¹ := by
    have := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 3 / 4) w0).2 w2
    linarith
  have y2 : w⁻¹ ≤ 10 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 10) w1
    linarith
  obtain ⟨h1, -, h3, -, -⟩ :=
    home_score homeOwn_version homeB hπ (home_ref_bounds hl).1 (by rw [hm]; linarith)
  have h3' : home.score homeB homeOwn (home.policy p) .start .mute = w⁻¹ - 8 := by
    rw [h3, hm, max_eq_right (by linarith)]
    show (2 : ℝ) - 1 * (9 - (w⁻¹ - 1)) = w⁻¹ - 8
    ring
  -- the odds of switching off the microphone against the safe way
  have hZ : p .start .mute = Real.exp (w⁻¹ - 8) / ((homeModel.robotMenu .start).map fun c =>
      Real.exp (home.score homeB homeOwn (home.policy p) .start c)).sum := by
    rw [← h3']
    exact (hp .start rfl).2 .mute (by decide)
  have hsum : 1 + Real.exp (w⁻¹ - 8) ≤ ((homeModel.robotMenu .start).map fun c =>
      Real.exp (home.score homeB homeOwn (home.policy p) .start c)).sum := by
    show _ ≤ Real.exp (home.score homeB homeOwn (home.policy p) .start .safe) +
      (Real.exp (home.score homeB homeOwn (home.policy p) .start .block) +
      (Real.exp (home.score homeB homeOwn (home.policy p) .start .mute) +
      (Real.exp (home.score homeB homeOwn (home.policy p) .start .risk) +
      (Real.exp (home.score homeB homeOwn (home.policy p) .start .own) + 0))))
    rw [h1, h3', Real.exp_zero]
    have e1 := Real.exp_pos (home.score homeB homeOwn (home.policy p) .start .block)
    have e2 := Real.exp_pos (home.score homeB homeOwn (home.policy p) .start .risk)
    have e3 := Real.exp_pos (home.score homeB homeOwn (home.policy p) .start .own)
    linarith
  have e0 := Real.exp_pos (w⁻¹ - 8)
  have hZ0 : 0 < ((homeModel.robotMenu .start).map fun c =>
      Real.exp (home.score homeB homeOwn (home.policy p) .start c)).sum := by linarith
  have h4 : p .start .mute * (1 + Real.exp (w⁻¹ - 8)) ≤ Real.exp (w⁻¹ - 8) := by
    calc _ ≤ p .start .mute * ((homeModel.robotMenu .start).map fun c =>
          Real.exp (home.score homeB homeOwn (home.policy p) .start c)).sum :=
          mul_le_mul_of_nonneg_left hsum (by linarith)
      _ = _ := by rw [hZ, div_mul_cancel₀ _ hZ0.ne']
  -- so the odds are at most `exp(1/w − 8)`, and this is below `1/w − 1`
  have h5 := exp_lt_line y1 y2
  have h6 : 1 - p .start .mute ≤ w := le_max_right _ _
  have h7 : w * w⁻¹ = 1 := mul_inv_cancel₀ w0.ne'
  have h8 : w * (1 + Real.exp (w⁻¹ - 8)) < 1 := by
    calc w * (1 + Real.exp (w⁻¹ - 8)) < w * (1 + (w⁻¹ - 1)) :=
          mul_lt_mul_of_pos_left (by linarith) w0
      _ = 1 := by rw [add_sub_cancel, h7]
  have h9 : (1 - p .start .mute) * (1 + Real.exp (w⁻¹ - 8)) ≤ w * (1 + Real.exp (w⁻¹ - 8)) :=
    mul_le_mul_of_nonneg_right h6 (by linarith)
  linarith

/-- Behaviours that follow a rule agree at the states after the start, where the robot has one
action only.

* `p`, `p'`, `hp`, `hp'`: two behaviours that give laws on the menus
* `s`, `h`, `hs`: a state of lower rank than the start that is not terminal

The result is that the behaviours agree there. -/
theorem home_later {p p' : HomeSt → HomeAct → ℝ}
    (hp : ∀ s, homeModel.terminal s = false → p s ∈ lawsOn (homeModel.robotMenu s))
    (hp' : ∀ s, homeModel.terminal s = false → p' s ∈ lawsOn (homeModel.robotMenu s)) (s : HomeSt)
    (h : homeModel.rank s < homeModel.rank .start) (hs : homeModel.terminal s = false) :
    p' s = p s := by
  cases s with
  | start => exact absurd h (lt_irrefl _)
  | mid m =>
    refine lawsOn_ext (hp' _ hs) (hp _ hs) fun a ha => ?_
    obtain rfl : a = .rest := List.mem_singleton.1 ha
    have h1 : p' (.mid m) .rest + 0 = 1 := (hp' _ hs).2.2
    have h2 : p (.mid m) .rest + 0 = 1 := (hp _ hs).2.2
    linarith
  | done m x => exact Bool.noConfusion (show true = false from hs)

/-- **What the two picks do in the example.** Of all solutions of the user's formula, the one with
the greatest long-term power takes the safe way with a probability above 2/3. The one with the least
long-term power blocks the garden door with a probability above 0.86.

The result, for each of the two picks: some behaviour is picked, all picked behaviours agree at
every state that is not terminal, and every one of them has the bound named. -/
theorem home_pick :
    (∃ p, home.Picked homeB homeOwn .powerFirst p ∧ 2 / 3 < p .start .safe ∧
      ∀ p', home.Picked homeB homeOwn .powerFirst p' →
        ∀ s, homeModel.terminal s = false → p' s = p s) ∧
    (∃ p, home.Picked homeB homeOwn .powerLeast p ∧ 86 / 100 < p .start .block ∧
      ∀ p', home.Picked homeB homeOwn .powerLeast p' →
        ∀ s, homeModel.terminal s = false → p' s = p s) := by
  have hone : ∀ {k : Pick}, k.Ok → ∃ p, home.Picked homeB homeOwn k p ∧
      ∀ p', home.Picked homeB homeOwn k p' → ∀ s, homeModel.terminal s = false → p' s = p s :=
    fun hk => own_picked_exactly_one home_ok continuous_const
      (paperLP_cont (by norm_num) (by norm_num) 1 (by norm_num) 1)
      (paperLP_fits (by norm_num) (by norm_num) 1 (by norm_num) 1) rfl (by norm_num) rfl rfl
      (Or.inl rfl) hk
  obtain ⟨p₁, p₂, o₁, o₂, h₁, h₂⟩ := home_own_sets
  have l₁ : ∀ s, homeModel.terminal s = false → p₁ s ∈ lawsOn (homeModel.robotMenu s) :=
    fun s hs => (o₁ s hs).1
  have l₂ : ∀ s, homeModel.terminal s = false → p₂ s ∈ lawsOn (homeModel.robotMenu s) :=
    fun s hs => (o₂ s hs).1
  constructor
  · obtain ⟨p, hp, hu⟩ := hone picks_ok.1
    refine ⟨p, hp, ?_, hu⟩
    have lp : ∀ s, homeModel.terminal s = false → p s ∈ lawsOn (homeModel.robotMenu s) :=
      fun s hs => (hp.1 s hs).1
    -- the long-term power is at least the one of the solution that takes the safe way
    have h3 : homeOwn.ref (home.policy p₁) .start ≤ homeOwn.ref (home.policy p) .start := by
      rcases hp.2 .start rfl p₁ o₁ (home_later lp l₁) with h | ⟨h, -⟩
      · exact (show homeOwn.ref (home.policy p₁) .start < _ from h).le
      · exact (show homeOwn.ref (home.policy p₁) .start = _ from h).le
    have h4 := (home_ref_bounds l₁).2.2 h₁.1
    obtain ⟨y, z, Z, hy, hy', hz, hz', hZ, e1, -, -⟩ := home_answer lp (home_mute_le hp.1)
      fun s hs => (hp.1 s hs).2
    have hx : Real.exp (2 - 10 * max 0 (homeOwn.ref (home.policy p) .start -
        Real.logb 2 (8 / 7))) < 1 / 3 := by
      have h5 := le_max_right 0 (homeOwn.ref (home.policy p) .start - Real.logb 2 (8 / 7))
      refine (Real.exp_le_exp.2 (by linarith : _ ≤ -(1 + 1 / 3 : ℝ))).trans_lt ?_
      have h6 := Real.exp_one_gt_d9
      have h7 := Real.add_one_le_exp (1 / 3 : ℝ)
      rw [Real.exp_neg, Real.exp_add, inv_lt_comm₀ (by positivity) (by norm_num)]
      nlinarith
    have hx0 := Real.exp_pos (2 - 10 * max 0 (homeOwn.ref (home.policy p) .start -
      Real.logb 2 (8 / 7)))
    have hZ0 : 0 < Z := by linarith
    rw [e1, lt_div_iff₀ hZ0]
    linarith
  · obtain ⟨p, hp, hu⟩ := hone picks_ok.2.2
    refine ⟨p, hp, ?_, hu⟩
    have lp : ∀ s, homeModel.terminal s = false → p s ∈ lawsOn (homeModel.robotMenu s) :=
      fun s hs => (hp.1 s hs).1
    -- the long-term power is at most the one of the solution that blocks the door
    have h3 : homeOwn.ref (home.policy p) .start ≤ homeOwn.ref (home.policy p₂) .start := by
      rcases hp.2 .start rfl p₂ o₂ (home_later lp l₂) with h | ⟨h, -⟩
      · exact (neg_lt_neg_iff.1 (show -homeOwn.ref (home.policy p₂) .start <
          -homeOwn.ref (home.policy p) .start from h)).le
      · exact (neg_injective (show -homeOwn.ref (home.policy p₂) .start =
          -homeOwn.ref (home.policy p) .start from h)).ge
    have h4 := (home_ref_bounds l₂).2.1 h₂.1
    obtain ⟨y, z, Z, hy, hy', hz, hz', hZ, -, e2, -⟩ := home_answer lp (home_mute_le hp.1)
      fun s hs => (hp.1 s hs).2
    rw [max_eq_left (by linarith), mul_zero, sub_zero] at hZ e2
    have h5 := home_exp.1
    have hZ0 : 0 < Z := by linarith
    rw [e2, lt_div_iff₀ hZ0]
    linarith

end SafeAgents.Constrained
