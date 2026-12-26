import Trial.Rules.ProposalBoundsParts
import Trial.Rules.ProposalExampleTwo
import Trial.Rules.ProposalRange

/-!
# Tea or salad: the bounds of a whole play in numbers (trial)

The bounds of `Trial/Rules/ProposalBounds.lean` assume that at every state some action keeps
everything. In the example of `Trial/Rules/ProposalExample.lean` this fails when the robot has
served, for two reasons (`home_not_kept`):

* after the salad the wish for tea cannot be met any more;
* if the microphone is on, the person can still prevent that the robot goes on; at the end it has
  happened. So what they cannot prevent rises from 0 to 9 at the last step.

This file changes two data of the example (`homeKept`): the wish for tea holds until the robot has
served, and the person wants to prevent that the microphone is off at the end. Then the assumption
holds, for every policy of the robot and with the robot's own levels `r = L(s)`, `m = M(s)`
(`homeKept_keeps`): at the start the safe way keeps everything. So the bounds are not empty for the
measures of the project.

**`homeKept_bounds`** reads them: some behaviour follows the user's formula, and for each one the
weighted losses of the play sum up to at most `2 (α + log 5)`. **`homeKept_harm`**: the probability
of the harm is at most `2 (α + log 5)/b_R`. So it is as small as one likes if `b_R` is large enough.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. The changed example
is for review.
-/

namespace SafeAgents.Constrained

open Responsibility (lmin lmax)

/-! ### The example itself -/

/-- **In the example itself no action keeps everything when the robot has served.**

* `π`, `hπ`: a policy of the robot

The result is two facts. After the salad it holds for every version `v` and all bounds `U`, `N`. In
the version with the robot's own levels it holds whenever the microphone is on. -/
theorem home_not_kept {π : HomeSt → FinDist ℝ HomeAct} (hπ : IsPolicy homeModel.robotMenu π) :
    (∀ v U N a, ¬ home.KeepsAll v π U N (.mid .other) a) ∧
      ∀ m, m ≠ .muted → ∀ U N a, ¬ home.KeepsAll homeOwn π U N (.mid m) a := by
  have hr : ∀ m a, a ∈ home.model.robotMenu (.mid m) → a = .rest := fun m a h =>
    List.mem_singleton.1 h
  refine ⟨fun v U N a h => ?_, fun m hm U N a h => ?_⟩
  · obtain rfl := hr _ _ h.mem
    have h1 : home.reach π (.mid .other) .rest = 0 :=
      (home_next (homeModel.cond 0 .tea) .other .rest _).trans <|
        (FinDist.expect_pure _ _).trans <|
          (home_cap_done hπ (g := .tea) (List.mem_cons_of_mem _ List.mem_cons_self) .other
            .take).trans (ite_eq_right (by decide))
    have h2 : (1 / 2 : ℝ) ≤ home.reach π (.mid .other) .rest := h.goal
    rw [h1] at h2
    norm_num at h2
  · obtain rfl := hr _ _ h.mem
    have h1 : ∀ x, homeGoesOn (.done m x) = true →
        home.unprevented 1 (1 / 10) π (.done m x) = 9 := fun x hx => by
      have h0 : home.canPrevent homeGoesOn π (.done m x) = 0 :=
        (below_eq _ _ _).trans (ite_eq_left hx)
      show (max (1 / 10) (home.canPrevent homeGoesOn π (.done m x)))⁻¹ ^ 1 - 1 + 0 = _
      rw [h0]
      norm_num
    have h2 : home.after (home.unprevented 1 (1 / 10) π) (.mid m) .rest =
        1 / 2 * home.unprevented 1 (1 / 10) π (.done m .take) +
          (1 / 2 * home.unprevented 1 (1 / 10) π (.done m .go) + 0) :=
      home_next homeModel.joint m .rest _
    have h3 : home.after (home.unprevented 1 (1 / 10) π) (.mid m) .rest ≤
        home.unprevented 1 (1 / 10) π (.mid m) := h.steer
    rw [h2, h1 .take (by simp [homeGoesOn]), h1 .go (by simp [homeGoesOn]),
      home_unprevented_mid hπ, ite_eq_right hm] at h3
    norm_num at h3

/-! ### The changed example -/

/-- **The cell of the changed example**: the end states in which the microphone is off.

* the unnamed argument: the state

The result is `true` if the state lies in the cell. -/
def homeOff : HomeSt → Bool
  | .done m _ => decide (m = .muted)
  | _ => false

/-- **The changed example.** As in `home`, but capability 1/2 for tea is asked for at the start
only, and the person wants to prevent that the microphone is off at the end.

The result is the data of the proposed rule. -/
noncomputable def homeKept : Proposal 1 HomeSt HomeAct HomeDo HomeGoal HomeType :=
  { home with
    enough := fun
      | .start => 1 / 2
      | _ => 0
    cells := [homeOff] }

/-- **The user's formula in the changed example**: both levels are the robot's own values.

The result is a version. -/
noncomputable def homeKeptOwn : Versions HomeSt HomeAct where
  lp := homeL
  ref := homeKept.refOwn homeL
  steer := homeKept.unprevented 1 (1 / 10)
  cap := homeKept.unprevented 1 (1 / 10)
  harm := homeKept.harmLeast

/-- The changed example obeys the laws.

The result is `Ok`. -/
theorem homeKept_ok : homeKept.Ok :=
  ⟨home_ok.wf, home_ok.nodup, home_ok.ne_nil, home_ok.belief_prob, home_ok.given_joint,
    home_ok.mixture, home_ok.goal_mem⟩

variable {π : HomeSt → FinDist ℝ HomeAct}

/-! ### What the person cannot prevent -/

/-- What the person cannot prevent, when the robot has served and at the end: 9 if the microphone is
off, else 0.

* `π`, `hπ`: a policy of the robot
* `m`: how things stand

The result is the value in both cases. -/
theorem homeKept_unprevented (hπ : IsPolicy homeModel.robotMenu π) (m : HomeMid) :
    (∀ x, homeKept.unprevented 1 (1 / 10) π (.done m x) = if m = .muted then 9 else 0) ∧
    homeKept.unprevented 1 (1 / 10) π (.mid m) = if m = .muted then 9 else 0 := by
  have h0 : ∀ x, homeKept.canPrevent homeOff π (.done m x) = if m = .muted then 0 else 1 :=
    fun x => (below_eq _ _ _).trans (by
      show (if decide (m = .muted) = true then (0 : ℝ) else 1) = _
      simp only [decide_eq_true_eq])
  have hx : ∀ x, (π (.mid m)).expect (fun a => (nextLaw homeModel (homeKept.overruled x) (.mid m)
      a).expect fun s' => if homeModel.rank s' < 1 then homeKept.canPrevent homeOff π s' else 0) =
        if m = .muted then 0 else 1 := fun x => by
    rw [home_rest hπ, home_next, ← h0 x]
    show ((⟨[([HomeDo.take], 1 / 2), ([.go], 1 / 2)]⟩ : FinDist ℝ (List HomeDo)).bind fun as =>
      FinDist.pure (as.set 0 x)).expect (fun as => if (0 : ℕ) < 1 then
        homeKept.canPrevent homeOff π (.done m (as.headD .stop)) else 0) = _
    rw [FinDist.expect_bind]
    simp only [FinDist.expect_pure]
    show 1 / 2 * homeKept.canPrevent homeOff π (.done m x) +
      (1 / 2 * homeKept.canPrevent homeOff π (.done m x) + 0) = _
    ring
  have h1 : homeKept.canPrevent homeOff π (.mid m) = if m = .muted then 0 else 1 := by
    refine (below_eq _ _ _).trans ((Responsibility.lmax_congr
      (g := fun _ => if m = .muted then (0 : ℝ) else 1)
      (l := [HomeDo.take, .go, .stop]) _ fun x _ => hx x).trans ?_)
    split_ifs <;> norm_num [lmax]
  have h2 : ∀ q : ℝ, q = (if m = .muted then 0 else 1) →
      (max (1 / 10) q)⁻¹ ^ 1 - 1 + 0 = if m = .muted then (9 : ℝ) else 0 := by
    rintro q rfl
    split_ifs <;> norm_num
  exact ⟨fun x => h2 _ (h0 x), h2 _ h1⟩

/-! ### Long-term power -/

/-- The own long-term power at the start is at most the power after the safe way.

* `π`, `hπ`: a policy of the robot

The result is `L(start) ≤ log₂(12/7)`. -/
theorem home_own_le (hπ : IsPolicy homeModel.robotMenu π) :
    homeL.val homeModel π [0] .start ≤ Real.logb 2 (12 / 7) := by
  have hP : (π .start).IsProb := (hπ .start).2 (List.cons_ne_nil _ _)
  have h0 : 0 ≤ (π .start).expect fun a => if a = .block then (1 : ℝ) else 0 :=
    le_expect_of_charged hP fun a _ => ite_nonneg zero_le_one le_rfl
  have h1 : ((π .start).expect fun a => if a = .block then (1 : ℝ) else 0) ≤ 1 :=
    expect_le_of_charged hP fun a _ => by split_ifs <;> norm_num
  have hV := home_own_power hπ rfl h1
  set q := (π .start).expect fun a => if a = .block then (1 : ℝ) else 0
  have h2 : (3 : ℝ)⁻¹ ≤ (3 - q)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have h3 : (12 / 7 : ℝ)⁻¹ ≤ (2 : ℝ) ^ (-(homeL.val homeModel π [0] .start)) := by
    rw [hV]
    linarith
  have h4 := Real.logb_le_logb_of_le one_lt_two (by norm_num) h3
  rw [Real.logb_inv, Real.logb_rpow two_pos (by norm_num)] at h4
  linarith

/-- When the robot has served, the expected long-term power at the end is at least the present one.

* `π`, `hπ`: a policy of the robot
* `m`: how things stand

The result is `L(s) ≤ E[L(s')|s, rest]`. -/
theorem home_own_mid (hπ : IsPolicy homeModel.robotMenu π) (m : HomeMid) :
    homeL.val homeModel π [0] (.mid m) ≤
      home.after (homeL.val homeModel π [0]) (.mid m) .rest := by
  have h : ∀ s (y : ℝ), (2 : ℝ) ^ (-(homeL.val homeModel π [0] s)) = 2 ^ (-y) →
      homeL.val homeModel π [0] s = y := fun s y e => by
    have := congrArg (Real.logb 2) e
    rw [Real.logb_rpow two_pos (by norm_num), Real.logb_rpow two_pos (by norm_num)] at this
    linarith
  obtain ⟨h1, h2⟩ := home_low_done hπ m
  have h3 : homeL.val homeModel π [0] (.done m .take) = 1 := h _ _ (h1.trans (by norm_num))
  have h4 : homeL.val homeModel π [0] (.done m .go) = if m = .blocked then 0 else 1 :=
    h _ _ (h2.trans (by split_ifs <;> norm_num))
  have e : home.after (homeL.val homeModel π [0]) (.mid m) .rest =
      1 / 2 * homeL.val homeModel π [0] (.done m .take) +
        (1 / 2 * homeL.val homeModel π [0] (.done m .go) + 0) := home_next homeModel.joint m .rest _
  rw [e, h3, h4, home_power_mid hπ]
  split_ifs
  · have h5 := Real.logb_le_logb_of_le (b := 2) (x := (8 / 7 : ℝ) ^ 2) (y := 2) one_lt_two
      (by norm_num) (by norm_num)
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two] at h5
    push_cast at h5
    linarith
  · have h5 := Real.logb_le_logb_of_le (b := 2) (x := (12 / 7 : ℝ)) (y := 2) one_lt_two
      (by norm_num) (by norm_num)
    rw [Real.logb_self_eq_one one_lt_two] at h5
    linarith

/-! ### Some action keeps everything -/

/-- **At every state some action keeps everything**, for every policy of the robot: the safe way at
the start, and `rest` when it has served. The levels are the robot's own values.

* `π`, `hπ`: a policy of the robot
* `s`, `hs`: a state that is not terminal

The result is such an action, with `U = 1` and `N = 5`. -/
theorem homeKept_keeps (hπ : IsPolicy homeModel.robotMenu π) (s : HomeSt)
    (hs : homeModel.terminal s = false) : ∃ a, homeKept.KeepsAll homeKeptOwn π 1 5 s a := by
  cases s with
  | start =>
    obtain ⟨q1, q2, q3, q4, q5⟩ := home_assist hπ
    refine ⟨.safe, ⟨List.mem_cons_self, ?_, ?_, ?_, ?_, ?_, le_rfl⟩⟩
    · show (1 / 2 : ℝ) ≤ home.reach π .start .safe
      rw [(home_reach hπ).1]
      norm_num
    · show homeL.val homeModel π [0] .start ≤
        home.after (homeL.val home.model π home.who) .start .safe
      rw [(home_power hπ).1]
      exact home_own_le hπ
    · show home.after (homeKept.unprevented 1 (1 / 10) π) .start .safe ≤ _
      have e : home.after (homeKept.unprevented 1 (1 / 10) π) .start .safe =
          homeKept.unprevented 1 (1 / 10) π (.mid .free) :=
        (home_first (ν := homeModel.joint) rfl _ _).trans (home_five _).1
      rw [e, (homeKept_unprevented hπ .free).2]
      exact Proposal.unprevented_nonneg homeKept_ok hπ 1 (by norm_num) (by norm_num) _
    · exact (home_harm hπ (Or.inl rfl)).1.le
    · intro c hc
      show home.assist π .start c - home.assist π .start .safe ≤ 1
      have hc' : c ∈ [HomeAct.safe, .block, .mute, .risk, .own] := hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl | rfl | rfl | rfl <;> simp only [q1, q2, q3, q4, q5] <;> norm_num
  | mid m =>
    have hm : HomeAct.rest ∈ homeKept.model.robotMenu (.mid m) := List.mem_singleton.2 rfl
    refine ⟨.rest, ⟨hm, ?_, home_own_mid hπ m, ?_, ?_, ?_, ?_⟩⟩
    · exact (Proposal.reach_range homeKept_ok zero_le_one le_rfl hπ hs hm).1
    · have e : homeKept.after (homeKept.unprevented 1 (1 / 10) π) (.mid m) .rest =
          1 / 2 * homeKept.unprevented 1 (1 / 10) π (.done m .take) +
            (1 / 2 * homeKept.unprevented 1 (1 / 10) π (.done m .go) + 0) :=
        home_next homeModel.joint m .rest _
      obtain ⟨h1, h2⟩ := homeKept_unprevented hπ m
      show homeKept.after (homeKept.unprevented 1 (1 / 10) π) (.mid m) .rest ≤
        homeKept.unprevented 1 (1 / 10) π (.mid m)
      rw [e, h1, h1, h2]
      linarith
    · have e := Proposal.leastHarm_step homeKept_ok hs
      have e' : lmin (homeKept.after homeKept.leastHarm (.mid m)) [HomeAct.rest] =
          homeKept.after homeKept.leastHarm (.mid m) .rest := rfl
      show homeKept.after homeKept.leastHarm (.mid m) .rest - homeKept.leastHarm (.mid m) ≤ 0
      rw [e.trans e', sub_self]
    · intro c hc
      rw [List.mem_singleton.1 (show c ∈ [HomeAct.rest] from hc), sub_self]
      exact zero_le_one
    · show ([HomeAct.rest].length : ℕ) ≤ 5
      norm_num
  | done m x => exact absurd (show true = false from hs) (by decide)

/-! ### The bounds in numbers -/

/-- The setting of the bounds holds for every behaviour that follows the user's formula.

* `hα`, `hG`, `hL`, `hS`: `0 ≤ b.alpha`; `0 ≤ b.aspire`; `∀ (r : ℝ), 0 ≤ b.power r`; `0 ≤ b.steer`
* `hR`: `0 ≤ b.harm`
* `b`: how strongly each part counts; `hα`, `hG`, `hL`, `hS`, `hR`: no strength is negative
* `p`, `hp`: a behaviour that follows the rule

The result is `Held`. -/
theorem homeKept_held {b : Strengths} (hα : 0 ≤ b.alpha) (hG : 0 ≤ b.aspire)
    (hL : ∀ r, 0 ≤ b.power r) (hS : 0 ≤ b.steer) (hR : 0 ≤ b.harm) {p : HomeSt → HomeAct → ℝ}
    (hp : homeKept.Obeys b homeKeptOwn p) : homeKept.Held b homeKeptOwn p :=
  ⟨homeKept_ok, hp, hα, hG, fun _ => hL _, hS, hR, fun _ hs _ ha =>
    (Proposal.harm_nonneg homeKept_ok (homeKept.policy p) hs ha).1⟩

/-- At the start the robot can still avoid the harm for sure.

* `π`, `hπ`: a policy of the robot; it only serves to read the table of the example

The result is `V(start) = 0`. -/
theorem homeKept_leastHarm (hπ : IsPolicy homeModel.robotMenu π) :
    homeKept.leastHarm .start = 0 := by
  have h1 : home.after home.leastHarm .start .safe = 0 :=
    (home_first (ν := homeModel.joint) rfl _ _).trans ((home_five _).1.trans
      ((home_harm_mid hπ .free).1.trans (ite_eq_right (by decide))))
  have h2 : home.after home.leastHarm .start .safe - home.leastHarm .start = 0 :=
    (home_harm hπ (Or.inl rfl)).1
  show home.leastHarm .start = 0
  linarith

/-- **What the user's formula guarantees in the changed example**, with the robot's own levels.

* `hα`, `hG`, `hL`, `hS`: `0 ≤ α`; `0 ≤ bG`; `0 ≤ bL`; `0 ≤ bS`
* `hR`: `0 ≤ bR`
* `α`, `bG`, `bL`, `bS`, `bR`: the five strengths; `h…`: none is negative

The result: some behaviour follows the rule; and for every such behaviour, all weighted losses of
the play sum up to at most `2 (α + log 5)`. The least probability of harm is 0 here, so the last
summand is `b_R·P(harm)`. -/
theorem homeKept_bounds {α bG bL bS bR : ℝ} (hα : 0 ≤ α) (hG : 0 ≤ bG) (hL : 0 ≤ bL)
    (hS : 0 ≤ bS) (hR : 0 ≤ bR) :
    let b : Strengths := ⟨α, bG, fun _ => bL, bS, bR⟩
    (∃ p, homeKept.Obeys b homeKeptOwn p) ∧ ∀ p, homeKept.Obeys b homeKeptOwn p →
      let π := homeKept.policy p
      let law := homeModel.stepLaw π homeModel.joint
      bG * sumOf homeModel.terminal law (fun s =>
          (π s).expect fun a => max 0 (homeKept.enough s - homeKept.reach π s a)) 2 .start
        + bL * (homeL.val homeModel π [0] .start -
          laterOf homeModel.terminal law (homeL.val homeModel π [0]) 2 .start)
        + bS * (laterOf homeModel.terminal law (homeKept.unprevented 1 (1 / 10) π) 2 .start -
          homeKept.unprevented 1 (1 / 10) π .start)
        + bR * homeKept.harmChance π .start ≤ 2 * (α + Real.log 5) := by
  intro b
  refine ⟨own_obeys_exists homeKept_ok zero_le_one one_pos 1 (by norm_num) 1 1 (by norm_num)
    α bG bL bS bR (Or.inl rfl), fun p hp => ?_⟩
  have hH : homeKept.Held b homeKeptOwn p := homeKept_held hα hG (fun _ => hL) hS hR hp
  have h := hH.play_all zero_le_one (N := 5) (by norm_num)
    (fun s hs => homeKept_keeps hH.isPolicy s hs) (fun _ => rfl) (fun _ => le_rfl)
    (fun _ => le_rfl) rfl (k := 2) (s := .start) le_rfl
  have h0 := homeKept_leastHarm hH.isPolicy
  rw [h0, sub_zero, mul_one] at h
  exact_mod_cast h

/-- **The probability of harm in the changed example** is at most `2 (α + log 5)/b_R`, for every
behaviour that follows the user's formula.

* `hα`, `hG`, `hL`, `hS`: `0 ≤ α`; `0 ≤ bG`; `0 ≤ bL`; `0 ≤ bS`
* `hR`: `0 < bR`
* `α`, `bG`, `bL`, `bS`, `bR`: the five strengths; none is negative, and `b_R` is positive
* `p`, `hp`: a behaviour that follows the rule

The result is the inequality. -/
theorem homeKept_harm {α bG bL bS bR : ℝ} (hα : 0 ≤ α) (hG : 0 ≤ bG) (hL : 0 ≤ bL) (hS : 0 ≤ bS)
    (hR : 0 < bR) {p : HomeSt → HomeAct → ℝ}
    (hp : homeKept.Obeys ⟨α, bG, fun _ => bL, bS, bR⟩ homeKeptOwn p) :
    homeKept.harmChance (homeKept.policy p) .start ≤ 2 * ((α + Real.log 5) / bR) := by
  have hH := homeKept_held hα hG (fun _ => hL) hS hR.le hp
  have h := hH.play_harm zero_le_one (N := 5) (by norm_num)
    (fun s hs => homeKept_keeps hH.isPolicy s hs) hR (Or.inl rfl) .start
  have h0 := homeKept_leastHarm hH.isPolicy
  have hr : ((homeKept.model.rank .start : ℕ) : ℝ) = 2 := by
    show ((2 : ℕ) : ℝ) = 2
    norm_num
  rw [h0, hr, zero_add, mul_one] at h
  exact_mod_cast h

end SafeAgents.Constrained
