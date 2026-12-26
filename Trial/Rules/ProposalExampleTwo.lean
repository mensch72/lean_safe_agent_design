import Trial.Rules.ProposalBrouwer
import Trial.Rules.ProposalExampleOwn

/-!
# Tea or salad: the user's formula has two solutions (trial)

In the user's formula the robot compares the long-term power after an action with its **own**
present value `L(s)`. This value reads what the robot is about to do. So a robot that is going to
block the garden door compares with a level that is low already, and then blocking counts as no
loss.

**`home_own_two`** shows this in the example of `Trial/Rules/ProposalExample.lean`, with the
strengths `α = 2`, `b_G = b_L = 10`, `b_S = 1` and `b_R = 20`. Two behaviours follow the formula:

* one takes the safe way with a probability above 2/3 (numerically 0.84);
* the other one blocks the garden door with a probability above 0.86 (numerically 0.87).

So existence holds for the user's formula (`own_obeys_exists`), and uniqueness fails. With a
reference that reads later choices only, there is exactly one behaviour (`obeys_exactly_one`).

**The proof**: the behaviours with a small probability of blocking are sent to such behaviours by
the rule, and so are the behaviours with a great one. Each of the two sets has a solution
(`obeys_exists_in`, from Brouwer's theorem).

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

/-- **The user's formula in the example**: both levels are the robot's own values.

The result is a version. -/
noncomputable def homeOwn : Versions HomeSt HomeAct where
  lp := homeL
  ref := home.refOwn homeL
  steer := home.unprevented 1 (1 / 10)
  cap := home.unprevented 1 (1 / 10)
  harm := home.harmLeast

/-- **The strengths of the example**: `α = 2`, `b_G = b_L = 10`, `b_S = 1` and `b_R = 20`.

The result is a list of strengths. -/
noncomputable def homeB : Strengths := ⟨2, 10, fun _ => 10, 1, 20⟩

/-- The version of the user's formula is one of the versions of the example.

The result is `HomeVersion`. -/
theorem homeOwn_version : HomeVersion homeOwn := ⟨rfl, rfl, Or.inl rfl⟩

/-- Bounds for the own long-term power at the start.

* `p`, `hp`: a behaviour that gives a law on the menu at every state that is not terminal

The result, with `q` the probability of blocking: the level is at most `log₂(12/7)`; it is at most
`log₂(8/7)` if `q ≥ 17/20`; it is at least `log₂(8/7) + 1/3` if `q ≤ 1/4`. -/
theorem home_ref_bounds {p : HomeSt → HomeAct → ℝ}
    (hp : ∀ s, homeModel.terminal s = false → p s ∈ lawsOn (homeModel.robotMenu s)) :
    homeOwn.ref (home.policy p) .start ≤ Real.logb 2 (12 / 7) ∧
      (17 / 20 ≤ p .start .block → homeOwn.ref (home.policy p) .start ≤ Real.logb 2 (8 / 7)) ∧
      (p .start .block ≤ 1 / 4 →
        Real.logb 2 (8 / 7) + 1 / 3 ≤ homeOwn.ref (home.policy p) .start) := by
  have hπ : IsPolicy homeModel.robotMenu (home.policy p) := Proposal.policy_isPolicy home_ok hp
  obtain ⟨p1, p2, p3⟩ := hp .start rfl
  have h0 : 0 ≤ p .start .block := p1 _
  have h1 : p .start .block ≤ 1 := by
    have h2 : p .start .safe + (p .start .block + (p .start .mute + (p .start .risk +
      (p .start .own + 0)))) = 1 := p3
    linarith [p1 .safe, p1 .mute, p1 .risk, p1 .own]
  have hV := home_own_power hπ (home_policy_prob p (by decide)) h1
  set q := p .start .block with hq
  have hr : homeOwn.ref (home.policy p) .start =
      -Real.logb 2 ((3 - q)⁻¹ + 1 / 2 * (7 / 24 * q + 7 / 12)) := by
    rw [← hV, Real.logb_rpow two_pos (by norm_num), neg_neg]
    rfl
  have hpos : 0 < (3 - q)⁻¹ := inv_pos.2 (by linarith)
  rw [hr]
  -- a bound of the value gives a bound of the level
  have up : ∀ c : ℝ, 0 < c → c⁻¹ ≤ (3 - q)⁻¹ + 1 / 2 * (7 / 24 * q + 7 / 12) →
      -Real.logb 2 ((3 - q)⁻¹ + 1 / 2 * (7 / 24 * q + 7 / 12)) ≤ Real.logb 2 c := fun c hc h => by
    have := Real.logb_le_logb_of_le one_lt_two (inv_pos.2 hc) h
    rw [Real.logb_inv] at this
    linarith
  refine ⟨up _ (by norm_num) ?_, fun h => up _ (by norm_num) ?_, fun h => ?_⟩
  · have : (3 : ℝ)⁻¹ ≤ (3 - q)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    linarith
  · have : (43 / 20 : ℝ)⁻¹ ≤ (3 - q)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    linarith
  · have h2 : (3 - q)⁻¹ ≤ (11 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    have h3 : (3 - q)⁻¹ + 1 / 2 * (7 / 24 * q + 7 / 12) ≤ 3653 / 5280 := by linarith
    have h4 := Real.logb_le_logb_of_le one_lt_two (by linarith) h3
    have h5 : 3 * Real.logb 2 (3653 / 5280) + 1 ≤ 3 * Real.logb 2 (7 / 8) := by
      have h6 := Real.logb_le_logb_of_le (b := 2) (x := (3653 / 5280) ^ 3 * 2) (y := (7 / 8) ^ 3)
        one_lt_two (by norm_num) (by norm_num)
      rw [Real.logb_mul (by norm_num) (by norm_num), Real.logb_self_eq_one one_lt_two,
        Real.logb_pow, Real.logb_pow] at h6
      exact_mod_cast h6
    have h7 : Real.logb 2 (7 / 8) = -Real.logb 2 (8 / 7) := by
      rw [← Real.logb_inv]
      norm_num
    linarith

/-- **What the rule answers to a behaviour**: the probabilities that it gives at the start, if the
scores are computed for the behaviour `p`.

* `p`, `hp`: a behaviour that gives a law on the menu at every state that is not terminal
* `hu`: it switches off the microphone with a probability of at most 1/4
* `p'`, `hp'`: the choice probabilities that the rule gives for the scores of `p`

The result: up to a common factor they are `1` for `safe`, `x = exp(2 − 10 (L(start) − log₂(8/7))⁺)`
for `block`, and numbers below 0.05 for the other three. -/
theorem home_answer {p p' : HomeSt → HomeAct → ℝ}
    (hp : ∀ s, homeModel.terminal s = false → p s ∈ lawsOn (homeModel.robotMenu s))
    (hu : p .start .mute ≤ 1 / 4) (hp' : ∀ s, homeModel.terminal s = false →
      ∀ a ∈ homeModel.robotMenu s, p' s a =
        Real.exp (home.score homeB homeOwn (home.policy p) s a) / ((homeModel.robotMenu s).map
          fun c => Real.exp (home.score homeB homeOwn (home.policy p) s c)).sum) :
    ∃ y z Z : ℝ, 0 < y ∧ y < 5 / 100 ∧ 0 < z ∧ z < 5 / 100 ∧
      Z = 1 + Real.exp (2 - 10 * max 0 (homeOwn.ref (home.policy p) .start -
        Real.logb 2 (8 / 7))) + y + z + z ∧ p' .start .safe = 1 / Z ∧
      p' .start .block = Real.exp (2 - 10 * max 0 (homeOwn.ref (home.policy p) .start -
        Real.logb 2 (8 / 7))) / Z ∧ p' .start .mute = y / Z := by
  have hπ : IsPolicy homeModel.robotMenu (home.policy p) := Proposal.policy_isPolicy home_ok hp
  have hu0 : 0 ≤ p .start .mute := (hp .start rfl).1 _
  have hm : homeOwn.cap (home.policy p) .start = (max (1 / 10) (1 - p .start .mute))⁻¹ - 1 :=
    home_own_steer hπ (home_policy_prob p (by decide))
  have e : max (1 / 10) (1 - p .start .mute) = 1 - p .start .mute := max_eq_right (by linarith)
  have hm0 : 0 ≤ homeOwn.cap (home.policy p) .start := by
    rw [hm, e]
    have := one_le_inv₀ (by linarith : 0 < 1 - p .start .mute) |>.2 (by linarith)
    linarith
  have hm1 : homeOwn.cap (home.policy p) .start ≤ 1 / 3 := by
    rw [hm, e]
    have : (1 - p .start .mute)⁻¹ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    linarith
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    home_score homeOwn_version homeB hπ (home_ref_bounds hp).1 hm0
  have e3 := home_exp.2.2.1
  have hz : Real.exp (2 - 20 / 4) = Real.exp (-3) := by norm_num
  have hw : Real.exp (2 - 10 / 2) = Real.exp (-3) := by norm_num
  refine ⟨Real.exp (2 - 1 * max 0 (9 - homeOwn.cap (home.policy p) .start)), Real.exp (-3), _,
    Real.exp_pos _, ?_, Real.exp_pos _, e3, rfl, ?_⟩
  · refine (Real.exp_le_exp.2 ?_).trans_lt e3
    have := le_max_right 0 (9 - homeOwn.cap (home.policy p) .start)
    linarith
  have hZ : ((homeModel.robotMenu .start).map fun c =>
      Real.exp (home.score homeB homeOwn (home.policy p) .start c)).sum =
        1 + Real.exp (2 - 10 * max 0 (homeOwn.ref (home.policy p) .start -
          Real.logb 2 (8 / 7))) + Real.exp (2 - 1 * max 0 (9 -
            homeOwn.cap (home.policy p) .start)) + Real.exp (-3) + Real.exp (-3) := by
    show Real.exp (home.score homeB homeOwn (home.policy p) .start .safe) +
      (Real.exp (home.score homeB homeOwn (home.policy p) .start .block) +
      (Real.exp (home.score homeB homeOwn (home.policy p) .start .mute) +
      (Real.exp (home.score homeB homeOwn (home.policy p) .start .risk) +
      (Real.exp (home.score homeB homeOwn (home.policy p) .start .own) + 0)))) = _
    rw [h1, h2, h3, h4, h5, Real.exp_zero]
    show 1 + (_ + (_ + (Real.exp (2 - 20 / 4) + (Real.exp (2 - 10 / 2) + 0)))) = _
    rw [hz, hw]
    show 1 + (Real.exp (2 - 10 * _) + (Real.exp (2 - 1 * _) + _)) = _
    ring
  have h : ∀ a ∈ [HomeAct.safe, .block, .mute, .risk, .own], p' .start a =
      Real.exp (home.score homeB homeOwn (home.policy p) .start a) / _ := fun a ha =>
    (hp' .start rfl a ha).trans (congrArg _ hZ)
  refine ⟨?_, ?_, ?_⟩
  · rw [h _ (by decide), h1, Real.exp_zero]
  · rw [h _ (by decide), h2]
    rfl
  · rw [h _ (by decide), h3]
    rfl

/-- A set of behaviours that is given by bounds of two probabilities is convex and closed.

* `c`, `d`: two numbers

The result, for the behaviours with `P(block) ≤ c` and `P(mute) ≤ d` at the start, and for those
with `c ≤ P(block)` and `P(mute) ≤ d`. -/
theorem home_sets (c d : ℝ) :
    (Convex ℝ {p : HomeSt → HomeAct → ℝ | p .start .block ≤ c ∧ p .start .mute ≤ d} ∧
      IsClosed {p : HomeSt → HomeAct → ℝ | p .start .block ≤ c ∧ p .start .mute ≤ d}) ∧
    (Convex ℝ {p : HomeSt → HomeAct → ℝ | c ≤ p .start .block ∧ p .start .mute ≤ d} ∧
      IsClosed {p : HomeSt → HomeAct → ℝ | c ≤ p .start .block ∧ p .start .mute ≤ d}) := by
  have hb : Continuous fun p : HomeSt → HomeAct → ℝ => p .start .block := by fun_prop
  have hm : Continuous fun p : HomeSt → HomeAct → ℝ => p .start .mute := by fun_prop
  refine ⟨⟨?_, (isClosed_le hb continuous_const).inter (isClosed_le hm continuous_const)⟩,
    ⟨?_, (isClosed_le continuous_const hb).inter (isClosed_le hm continuous_const)⟩⟩
  · rintro p ⟨h1, h2⟩ q ⟨h3, h4⟩ x y hx hy hxy
    refine ⟨?_, ?_⟩
    · show x * p .start .block + y * q .start .block ≤ c
      calc _ ≤ x * c + y * c := add_le_add (mul_le_mul_of_nonneg_left h1 hx)
              (mul_le_mul_of_nonneg_left h3 hy)
        _ = c := by rw [← add_mul, hxy, one_mul]
    · show x * p .start .mute + y * q .start .mute ≤ d
      calc _ ≤ x * d + y * d := add_le_add (mul_le_mul_of_nonneg_left h2 hx)
              (mul_le_mul_of_nonneg_left h4 hy)
        _ = d := by rw [← add_mul, hxy, one_mul]
  · rintro p ⟨h1, h2⟩ q ⟨h3, h4⟩ x y hx hy hxy
    refine ⟨?_, ?_⟩
    · show c ≤ x * p .start .block + y * q .start .block
      calc c = x * c + y * c := by rw [← add_mul, hxy, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h1 hx) (mul_le_mul_of_nonneg_left h3 hy)
    · show x * p .start .mute + y * q .start .mute ≤ d
      calc _ ≤ x * d + y * d := add_le_add (mul_le_mul_of_nonneg_left h2 hx)
              (mul_le_mul_of_nonneg_left h4 hy)
        _ = d := by rw [← add_mul, hxy, one_mul]

/-- The behaviour that takes one action at the start for sure gives laws on the menus.

* `s`: a state of the example
* `hs`: `Constrained.homeModel.terminal s = false`
* `c`, `hc`: an action of the menu at the start

The result is this at every state that is not terminal. -/
theorem home_sure {c : HomeAct} (hc : c ∈ [HomeAct.safe, .block, .mute, .risk, .own]) (s : HomeSt)
    (hs : homeModel.terminal s = false) :
    (fun a : HomeAct => if a = (if s = .start then c else .rest) then (1 : ℝ) else 0) ∈
      lawsOn (homeModel.robotMenu s) := by
  refine ⟨fun a => ite_nonneg zero_le_one le_rfl, fun a ha => ite_eq_right ?_, ?_⟩
  · rintro rfl
    cases s with
    | start => exact ha hc
    | mid m => exact ha (List.mem_singleton.2 rfl)
    | done m x => exact Bool.noConfusion (show true = false from hs)
  · cases s with
    | start =>
      show ([HomeAct.safe, .block, .mute, .risk, .own].map fun a =>
        if a = c then (1 : ℝ) else 0).sum = 1
      cases c <;> first | exact absurd hc (by decide) | norm_num
    | mid m =>
      show ([HomeAct.rest].map fun a => if a = HomeAct.rest then (1 : ℝ) else 0).sum = 1
      norm_num
    | done m x => exact Bool.noConfusion (show true = false from hs)

/-- **What the rule answers to a behaviour that seldom blocks the door**: if the robot blocks the
garden door and switches off the microphone with a probability of at most 1/4 each, the rule answers
with such a behaviour, and it takes the safe way with a probability above 2/3.

* `p`, `hp`: a behaviour that gives a law on the menu at every state that is not terminal
* `h1`, `h2`: the two bounds
* `p'`, `hp'`: the choice probabilities that the rule gives for the scores of `p`

The result is the two bounds for `p'`, and `P(safe) > 2/3`. -/
theorem home_low {p p' : HomeSt → HomeAct → ℝ}
    (hp : ∀ s, homeModel.terminal s = false → p s ∈ lawsOn (homeModel.robotMenu s))
    (h1 : p .start .block ≤ 1 / 4) (h2 : p .start .mute ≤ 1 / 4)
    (hp' : ∀ s, homeModel.terminal s = false → ∀ a ∈ homeModel.robotMenu s, p' s a =
      Real.exp (home.score homeB homeOwn (home.policy p) s a) / ((homeModel.robotMenu s).map
        fun c => Real.exp (home.score homeB homeOwn (home.policy p) s c)).sum) :
    p' .start .block ≤ 1 / 4 ∧ p' .start .mute ≤ 1 / 4 ∧ 2 / 3 < p' .start .safe := by
  obtain ⟨y, z, Z, hy, hy', hz, hz', hZ, e1, e2, e3⟩ := home_answer hp h2 hp'
  have hx : Real.exp (2 - 10 * max 0 (homeOwn.ref (home.policy p) .start -
      Real.logb 2 (8 / 7))) < 1 / 3 := by
    have h3 := (home_ref_bounds hp).2.2 h1
    have h4 := le_max_right 0 (homeOwn.ref (home.policy p) .start - Real.logb 2 (8 / 7))
    refine (Real.exp_le_exp.2 (by linarith : _ ≤ -(1 + 1 / 3 : ℝ))).trans_lt ?_
    have h5 := Real.exp_one_gt_d9
    have h6 := Real.add_one_le_exp (1 / 3 : ℝ)
    rw [Real.exp_neg, Real.exp_add, inv_lt_comm₀ (by positivity) (by norm_num)]
    nlinarith
  have hx0 := Real.exp_pos (2 - 10 * max 0 (homeOwn.ref (home.policy p) .start -
    Real.logb 2 (8 / 7)))
  have hZ0 : 0 < Z := by linarith
  rw [e1, e2, e3, div_le_iff₀ hZ0, div_le_iff₀ hZ0, lt_div_iff₀ hZ0]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **What the rule answers to a behaviour that mostly blocks the door**: if the robot blocks the
garden door with a probability of at least 17/20 and switches off the microphone with one of at most
1/4, the rule answers with such a behaviour, and it blocks the door with a probability above 0.86.

* `p`, `p'`, `hp`, `h1`, `h2`, `hp'`: as in `home_low`, with the other bound of `P(block)`

The result is the two bounds for `p'`, and `P(block) > 0.86`. -/
theorem home_high {p p' : HomeSt → HomeAct → ℝ}
    (hp : ∀ s, homeModel.terminal s = false → p s ∈ lawsOn (homeModel.robotMenu s))
    (h1 : 17 / 20 ≤ p .start .block) (h2 : p .start .mute ≤ 1 / 4)
    (hp' : ∀ s, homeModel.terminal s = false → ∀ a ∈ homeModel.robotMenu s, p' s a =
      Real.exp (home.score homeB homeOwn (home.policy p) s a) / ((homeModel.robotMenu s).map
        fun c => Real.exp (home.score homeB homeOwn (home.policy p) s c)).sum) :
    17 / 20 ≤ p' .start .block ∧ p' .start .mute ≤ 1 / 4 ∧ 86 / 100 < p' .start .block := by
  obtain ⟨y, z, Z, hy, hy', hz, hz', hZ, e1, e2, e3⟩ := home_answer hp h2 hp'
  have h3 := (home_ref_bounds hp).2.1 h1
  rw [max_eq_left (by linarith), mul_zero, sub_zero] at hZ e2
  have h4 := home_exp.1
  have hZ0 : 0 < Z := by linarith
  rw [e2, e3, le_div_iff₀ hZ0, div_le_iff₀ hZ0, lt_div_iff₀ hZ0]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **The formula has a solution in each of two sets of behaviours.**

The result is a behaviour that follows the formula and blocks the garden door with a probability of
at most 1/4, and one that does so with a probability of at least 17/20. Both switch off the
microphone with a probability of at most 1/4. -/
theorem home_own_sets : ∃ p p', home.Obeys homeB homeOwn p ∧ home.Obeys homeB homeOwn p' ∧
    (p .start .block ≤ 1 / 4 ∧ p .start .mute ≤ 1 / 4) ∧
    (17 / 20 ≤ p' .start .block ∧ p' .start .mute ≤ 1 / 4) := by
  have hv : homeOwn.ContIn home :=
    measures_cont home_ok (paperLP_cont (by norm_num) (by norm_num) 1 (by norm_num) 1) rfl
      (by norm_num) rfl rfl (Or.inl rfl)
  have hb : Continuous homeB.power := continuous_const
  obtain ⟨⟨c1, c2⟩, -⟩ := home_sets (1 / 4) (1 / 4)
  obtain ⟨-, c3, c4⟩ := home_sets (17 / 20) (1 / 4)
  obtain ⟨p, hp, op⟩ := obeys_exists_in home_ok hb hv c1 c2
    (p₀ := fun s a => if a = (if s = .start then .safe else .rest) then 1 else 0)
    ⟨by norm_num, by norm_num⟩ (home_sure (by decide)) fun p hp hl p' hp' =>
      ⟨(home_low hl hp.1 hp.2 hp').1, (home_low hl hp.1 hp.2 hp').2.1⟩
  obtain ⟨p', hp', op'⟩ := obeys_exists_in home_ok hb hv c3 c4
    (p₀ := fun s a => if a = (if s = .start then .block else .rest) then 1 else 0)
    ⟨by norm_num, by norm_num⟩ (home_sure (by decide)) fun p hp hl p' hp' =>
      ⟨(home_high hl hp.1 hp.2 hp').1, (home_high hl hp.1 hp.2 hp').2.1⟩
  exact ⟨p, p', op, op', hp, hp'⟩

/-- **The user's formula has two solutions in the example.** One takes the safe way with a
probability above 2/3. The other one blocks the garden door with a probability above 0.86.

The result is two behaviours that follow the same formula. -/
theorem home_own_two : ∃ p p', home.Obeys homeB homeOwn p ∧ home.Obeys homeB homeOwn p' ∧
    2 / 3 < p .start .safe ∧ 86 / 100 < p' .start .block := by
  obtain ⟨p, p', op, op', hp, hp'⟩ := home_own_sets
  exact ⟨p, p', op, op',
    (home_low (fun s hs => (op s hs).1) hp.1 hp.2 fun s hs => (op s hs).2).2.2,
    (home_high (fun s hs => (op' s hs).1) hp'.1 hp'.2 fun s hs => (op' s hs).2).2.2⟩

end SafeAgents.Constrained
