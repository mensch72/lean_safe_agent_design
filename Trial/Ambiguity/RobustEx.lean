import Trial.Ambiguity.Hidden

/-!
# A policy that is best against ambiguity now need not be best later (trial; plan task 4.6)

**One of two boxes holds a prize; nobody knows which**, and there is no probability for it.  A fair
coin leads the agent to the first or to the second box.  At the first box it may open it, or take a
lottery instead that gives the prize with probability 1/3.  At the second box the box is opened.

The name of the model is `ϑ`: `true` if the first box holds the prize, `false` if the second does.
Let `r` be the probability with which a policy opens the first box.

* **Seen from the start, opening is best**: it guarantees the probability 1/2, whatever `ϑ` is,
  since one of the two boxes holds the prize for sure; a policy guarantees `(1 + 2 r)/6`
  (`guaranteed_start`).
* **Seen from the first box, the lottery is best**: a policy guarantees `(1 − r)/3` there
  (`guaranteed_left`).
* So **no policy is best from both states** (`no_policy_best_at_both`), and the agent may wish later
  to leave the policy that was best before.
* **A minimum at each state is a different model**: there the ambiguity agent places the prize anew
  at each box, and the policy guarantees `(1 − r)/6` (`each_start`), so 1/6 at most instead of 1/2.
  This is the right value if nature may decide at each box; it is the wrong tool for one unknown
  `ϑ`.

With probabilities instead of ambiguity this cannot happen: there a policy that is best from the
start is best at every state that it reaches with positive probability.

**Status**: example for review (plan rule 37); note: `notes/ambiguity.md`.  No `sorry`.
-/

namespace SafeAgents.Ambiguity.TwoBoxes

/-! ### The model -/

/-- The movers: the agent, nature (the draws), and the ambiguity agent.  No parameters. -/
inductive Mv : Type
  /-- the agent -/
  | agent
  /-- nature: the coin and the outcomes that are fixed by `ϑ` -/
  | nature
  /-- the ambiguity agent; it moves only in the model with a minimum at each state -/
  | amb
  deriving DecidableEq

/-- The event types.  No parameters. -/
inductive Ev : Type
  /-- a move of nature -/
  | draw
  /-- the agent's choice at the first box -/
  | act
  /-- the ambiguity agent decides whether the prize is in the opened box -/
  | resolve
  deriving DecidableEq

/-- The states.  No parameters. -/
inductive St : Type
  /-- before the coin -/
  | start
  /-- at the first box -/
  | left
  /-- the first box has been opened -/
  | opened
  /-- at the second box, which is opened -/
  | right
  /-- the agent has the prize -/
  | win
  /-- the agent has no prize -/
  | lose
  deriving DecidableEq

/-- all states are listed; no parameters. -/
instance : Enum St where
  elems := [.start, .left, .opened, .right, .win, .lose]
  complete := by intro x; cases x <;> decide
  nodup := by decide

/-- The actions.  No parameters. -/
inductive Ac : Type
  /-- the single action of nature -/
  | go
  /-- the agent opens the first box -/
  | openBox
  /-- the agent takes the lottery -/
  | lottery
  /-- the ambiguity agent: the prize is in the opened box -/
  | yes
  /-- the ambiguity agent: it is not -/
  | no
  deriving DecidableEq

/-- The signature: every mover sees the state (but nobody sees `ϑ`).  No parameters. -/
@[reducible] def sig : GameSig where
  M := Mv
  E := Ev
  B := St
  A := Ac
  kind := fun i => match i with
    | .agent => .player
    | .nature => .chance
    | .amb => .ambiguity
  owner := fun e => match e with
    | .draw => .nature
    | .act => .agent
    | .resolve => .amb
  menu := fun e _ => match e with
    | .draw => [.go]
    | .act => [.openBox, .lottery]
    | .resolve => [.yes, .no]

/-- **The models.**

* `t`: `some ϑ` for the model in which the prize is in the first box (`ϑ = true`) or in the second
  (`ϑ = false`); `none` for the model in which the ambiguity agent decides at each opened box

The result is a game form over `sig` with rational weights; no move takes time, and every move is a
waypoint. -/
def form (t : Option Bool) : EventGameForm sig St ℚ (WaitLaw ℚ) where
  info := fun _ x => x
  pre := fun x => match t, x with
    | _, .start => FinDist.pure (.draw, .start)
    | _, .left => FinDist.pure (.act, .left)
    | some _, .opened => FinDist.pure (.draw, .opened)
    | some _, .right => FinDist.pure (.draw, .right)
    | none, .opened => FinDist.pure (.resolve, .opened)
    | none, .right => FinDist.pure (.resolve, .right)
    | _, .win => FinDist.zero
    | _, .lose => FinDist.zero
  land := fun _ y a => match t, y, a with
    | _, .start, .go => ⟨[(.left, 1 / 2), (.right, 1 / 2)]⟩
    | _, .left, .openBox => FinDist.pure .opened
    | _, .left, .lottery => ⟨[(.win, 1 / 3), (.lose, 2 / 3)]⟩
    | some ϑ, .opened, .go => FinDist.pure (if ϑ then .win else .lose)
    | some ϑ, .right, .go => FinDist.pure (if ϑ then .lose else .win)
    | none, .opened, .yes => FinDist.pure .win
    | none, .right, .yes => FinDist.pure .win
    | none, .opened, .no => FinDist.pure .lose
    | none, .right, .no => FinDist.pure .lose
    | _, _, _ => FinDist.zero
  hold := fun _ => WaitLaw.none
  wp := fun _ _ => true
  rank := fun x => match x with
    | .start => 3
    | .left => 2
    | .opened => 1
    | .right => 1
    | .win => 0
    | .lose => 0

/-- every model is well formed.

* `t`: the model, as in `form`

The result is that `form t` is well formed. -/
theorem form_wf (t : Option Bool) : (form t).WF := by
  rcases t with _ | ϑ
  · decide +kernel
  · cases ϑ <;> decide +kernel

/-- The contribution of a move: 1 if it leads to the prize, and 0 otherwise.

* `m`: the move

The result is a rational number. -/
def gain (m : Move sig St) : ℚ := if m.dst = .win then 1 else 0

/-- **The probability of the prize** from a state, if `ϑ` is the truth.

* `ϑ`: which box holds the prize
* `σ`: the state policy of all movers
* `x`: the state

The result is a rational number, the mean number of moves to the prize (0 or 1 of them happen). -/
noncomputable def prob (ϑ : Bool) (σ : StatePolicy sig St ℚ) (x : St) : ℚ :=
  (form (some ϑ)).linValue (fun _ => 1) σ gain (fun _ => 1) (fun _ => 0) x

/-- **What a policy guarantees** from a state: the smaller of the two probabilities of the prize.

* `σ`: the state policy of all movers
* `x`: the state

The result is a rational number. -/
noncomputable def guaranteed (σ : StatePolicy sig St ℚ) (x : St) : ℚ :=
  min (prob true σ x) (prob false σ x)

/-- **What the recursion with a minimum at each state gives**: the ambiguity agent decides at each
opened box.

* `σ`: the state policy of the other movers
* `x`: the state

The result is a rational number. -/
def each (σ : StatePolicy sig St ℚ) (x : St) : ℚ :=
  worstValue (form none) (fun i => i == .amb) σ gain (fun _ => 1) (fun _ => 0) x

/-- The probability with which a policy opens the first box.

* `σ`: the state policy

The result is a rational number. -/
def openProb (σ : StatePolicy sig St ℚ) : ℚ :=
  (σ .act .left).expect fun a => if a = .openBox then 1 else 0

/-- The policies of the example: the agent opens the first box with probability `r`.

* `r`: the probability

The result is a state policy; the ambiguity agent's part (`no`) is not read by `each`. -/
def pol (r : ℚ) : StatePolicy sig St ℚ := fun e _ => match e with
  | .draw => FinDist.pure .go
  | .act => ⟨[(.openBox, r), (.lottery, 1 - r)]⟩
  | .resolve => FinDist.pure .no

/-! ### Laws on small menus -/

/-- the mean under a probability on a menu with a single action.

* `A`: the actions
* `d`: the law of actions
* `a`: the action
* `hd`: the hypothesis that `d` is a probability
* `h`: the hypothesis that `d` gives a non-zero weight to `a` only
* `f`: the function of the action

The result is `E_d f = f a`. -/
theorem expect_one {A : Type} {d : FinDist ℚ A} {a : A} (hd : d.IsProb)
    (h : ∀ b, d.Charges b → b = a) (f : A → ℚ) : d.expect f = f a := by
  have h1 : d.expect f = d.expect fun _ => f a :=
    FinDist.expect_congr _ _ _ fun p hp hp0 => by rw [h p.1 ⟨p.2, hp, hp0⟩]
  have h2 := hd.2
  rw [h1]
  simp only [FinDist.expect, FinDist.mass, smul_eq_mul, List.sum_map_mul_right] at h2 ⊢
  rw [h2, one_mul]

/-- the mean under a probability on a menu with two actions.

* `A`: the actions
* `[DecidableEq A]`: equality of actions is decidable
* `d`: the law of actions
* `a`, `b`: the two actions
* `hab`: the hypothesis that they differ
* `hd`: the hypothesis that `d` is a probability
* `h`: the hypothesis that `d` gives a non-zero weight to `a` and `b` only
* `f`: the function of the action

The result: with `r` the probability of `a`, `E_d f = r · f a + (1 − r) · f b`. -/
theorem expect_two {A : Type} [DecidableEq A] {d : FinDist ℚ A} {a b : A} (hab : a ≠ b)
    (hd : d.IsProb) (h : ∀ c, d.Charges c → c = a ∨ c = b) (f : A → ℚ) :
    d.expect f = (d.expect fun c => if c = a then 1 else 0) * f a +
      (1 - d.expect fun c => if c = a then 1 else 0) * f b := by
  have h1 : d.expect f =
      d.expect fun c => (if c = a then (1 : ℚ) else 0) * (f a - f b) + f b :=
    FinDist.expect_congr _ _ _ fun p hp hp0 => by
      rcases h p.1 ⟨p.2, hp, hp0⟩ with h | h
      · rw [h]; simp
      · rw [h]; simp [Ne.symm hab]
  have h2 := hd.2
  rw [h1, FinDist.expect_add_fun]
  simp only [FinDist.expect, FinDist.mass, smul_eq_mul, List.sum_map_mul_right, ← mul_assoc]
    at h2 ⊢
  rw [h2]
  ring

/-- a probability lies between 0 and 1.

* `t`: the model, as in `form`
* `σ`: the state policy
* `hσ`: the hypothesis that it is a policy at the draws

The result: `0 ≤ openProb σ ≤ 1`. -/
theorem openProb_mem {t : Option Bool} {σ : StatePolicy sig St ℚ}
    (hσ : σ.IsPolicyAtDraws (form t)) : 0 ≤ openProb σ ∧ openProb σ ≤ 1 := by
  have hp : (σ .act .left).IsProb :=
    hσ.prob .left (.act, .left) (by cases t <;> exact FinDist.charges_pure _)
      (List.cons_ne_nil _ _)
  refine ⟨le_expect hp fun a _ => by split_ifs <;> norm_num, ?_⟩
  have h1 : (σ .act .left).expect (fun _ => (1 : ℚ)) = 1 := by
    rw [← FinDist.mass_eq_expect]
    exact hp.2
  rw [← h1]
  exact expect_mono _ hp.1 fun a _ => by split_ifs <;> norm_num

/-! ### The values -/

section Values

variable {σ : StatePolicy sig St ℚ}

/-- the probability of the prize at the two ends, at the opened first box and at the second box.

* `σ`: the state policy
* `ϑ`: which box holds the prize
* `hσ`: the hypothesis that `σ` is a policy at the draws

The result: 0 at both ends (no move to the prize is left there); at the opened first box 1 if `ϑ`
and 0 otherwise; at the second box the other way round. -/
theorem prob_ends (ϑ : Bool) (hσ : σ.IsPolicyAtDraws (form (some ϑ))) :
    prob ϑ σ .win = 0 ∧ prob ϑ σ .lose = 0 ∧ prob ϑ σ .opened = (if ϑ then 1 else 0) ∧
      prob ϑ σ .right = (if ϑ then 0 else 1) := by
  have h1 : prob ϑ σ .win = 0 := by
    unfold prob
    rw [linValue_step (form_wf _).rank_lt hσ.onMenu]
    exact add_zero _
  have h2 : prob ϑ σ .lose = 0 := by
    unfold prob
    rw [linValue_step (form_wf _).rank_lt hσ.onMenu]
    exact add_zero _
  have hgo : ∀ x, ((form (some ϑ)).pre x).Charges (.draw, x) → ∀ f : Ac → ℚ,
      (σ .draw x).expect f = f .go := fun x hx =>
    expect_one (hσ.prob x (.draw, x) hx (by simp [EventGameForm.menuAt]))
      fun b hb => List.mem_singleton.1 (hσ.onMenu .draw x b hb)
  refine ⟨h1, h2, ?_, ?_⟩
  · unfold prob
    rw [linValue_step (form_wf _).rank_lt hσ.onMenu]
    refine (zero_add _).trans ((FinDist.expect_pure _ _).trans ((hgo .opened
      (FinDist.charges_pure _) _).trans ((FinDist.expect_pure _ _).trans ?_)))
    cases ϑ
    · exact (congrArg (fun v => (0 : ℚ) + 1 * v) h2).trans (by norm_num)
    · exact (congrArg (fun v => (1 : ℚ) + 1 * v) h1).trans (by norm_num)
  · unfold prob
    rw [linValue_step (form_wf _).rank_lt hσ.onMenu]
    refine (zero_add _).trans ((FinDist.expect_pure _ _).trans ((hgo .right
      (FinDist.charges_pure _) _).trans ((FinDist.expect_pure _ _).trans ?_)))
    cases ϑ
    · exact (congrArg (fun v => (1 : ℚ) + 1 * v) h1).trans (by norm_num)
    · exact (congrArg (fun v => (0 : ℚ) + 1 * v) h2).trans (by norm_num)

/-- the mean of a function of the agent's action at the first box.

* `σ`: the state policy
* `t`: the model, as in `form`
* `hσ`: the hypothesis that `σ` is a policy at the draws
* `f`: the function of the action

The result: with `r = openProb σ`, the mean is `r · f openBox + (1 − r) · f lottery`. -/
theorem expect_act {t : Option Bool} (hσ : σ.IsPolicyAtDraws (form t)) (f : Ac → ℚ) :
    (σ .act .left).expect f = openProb σ * f .openBox + (1 - openProb σ) * f .lottery :=
  expect_two (by decide)
    (hσ.prob .left (.act, .left) (by cases t <;> exact FinDist.charges_pure _)
      (List.cons_ne_nil _ _))
    (fun c hc => by
      rcases List.mem_cons.1 (hσ.onMenu .act .left c hc) with h | h
      · exact .inl h
      · exact .inr (List.mem_singleton.1 h)) f

/-- the probability of the prize at the first box and from the start.

* `σ`: the state policy
* `ϑ`: which box holds the prize
* `hσ`: the hypothesis that `σ` is a policy at the draws

The result: with `r = openProb σ`, at the first box `r · [ϑ] + (1 − r)/3`; from the start half of
this plus half of `[not ϑ]`. -/
theorem prob_eq (ϑ : Bool) (hσ : σ.IsPolicyAtDraws (form (some ϑ))) :
    prob ϑ σ .left = openProb σ * (if ϑ then 1 else 0) + (1 - openProb σ) / 3 ∧
      prob ϑ σ .start = (openProb σ * (if ϑ then 1 else 0) + (1 - openProb σ) / 3) / 2 +
        (if ϑ then 0 else 1) / 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := prob_ends ϑ hσ
  have h5 : prob ϑ σ .left = openProb σ * (if ϑ then 1 else 0) + (1 - openProb σ) / 3 := by
    unfold prob
    rw [linValue_step (form_wf _).rank_lt hσ.onMenu]
    refine (zero_add _).trans ((FinDist.expect_pure _ _).trans ((expect_act hσ _).trans ?_))
    have e1 : actValue (form (some ϑ)) gain (fun _ => 1)
        ((form (some ϑ)).linValue (fun _ => 1) σ gain (fun _ => 1) fun _ => 0)
          .left .act .left .openBox = prob ϑ σ .opened :=
      (FinDist.expect_pure _ _).trans ((zero_add _).trans (one_mul _))
    have e2 : actValue (form (some ϑ)) gain (fun _ => 1)
        ((form (some ϑ)).linValue (fun _ => 1) σ gain (fun _ => 1) fun _ => 0)
          .left .act .left .lottery =
            1 / 3 * (1 + 1 * prob ϑ σ .win) + (2 / 3 * (0 + 1 * prob ϑ σ .lose) + 0) := rfl
    rw [e1, e2, h1, h2, h3]
    ring
  refine ⟨h5, ?_⟩
  have h6 : prob ϑ σ .start = 1 / 2 * (0 + 1 * prob ϑ σ .left) +
      (1 / 2 * (0 + 1 * prob ϑ σ .right) + 0) := by
    conv_lhs => unfold prob
    rw [linValue_step (form_wf _).rank_lt hσ.onMenu]
    refine (zero_add _).trans ((FinDist.expect_pure _ _).trans ((expect_one
      (hσ.prob .start (.draw, .start) (FinDist.charges_pure _) (List.cons_ne_nil _ _))
      (fun b hb => List.mem_singleton.1 (hσ.onMenu .draw .start b hb)) _).trans ?_))
    rfl
  rw [h6, h5, h4]
  ring

/-- **What a policy guarantees from the start**: `(1 + 2 r)/6`, where `r` is the probability with
which it opens the first box.  It is largest, 1/2, if the box is opened for sure.

* `σ`: the state policy
* `h1`, `h2`: the hypotheses that `σ` is a policy at the draws of both models

The result is the equation. -/
theorem guaranteed_start (h1 : σ.IsPolicyAtDraws (form (some true)))
    (h2 : σ.IsPolicyAtDraws (form (some false))) :
    guaranteed σ .start = (1 + 2 * openProb σ) / 6 := by
  obtain ⟨-, h⟩ := openProb_mem h1
  unfold guaranteed
  rw [(prob_eq true h1).2, (prob_eq false h2).2]
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [min_eq_left (by linarith)]
  ring

/-- **What a policy guarantees from the first box**: `(1 − r)/3`, where `r` is the probability with
which it opens the box.  It is largest, 1/3, if the lottery is taken for sure.

* `σ`: the state policy
* `h1`, `h2`: the hypotheses that `σ` is a policy at the draws of both models

The result is the equation. -/
theorem guaranteed_left (h1 : σ.IsPolicyAtDraws (form (some true)))
    (h2 : σ.IsPolicyAtDraws (form (some false))) :
    guaranteed σ .left = (1 - openProb σ) / 3 := by
  obtain ⟨h, -⟩ := openProb_mem h1
  unfold guaranteed
  rw [(prob_eq true h1).1, (prob_eq false h2).1]
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [min_eq_right (by linarith)]
  ring

/-- **The guarantee is the worst case over the hidden choice**: if the ambiguity agent chooses `ϑ`
at the start and nobody sees it (`hiddenForm`), the least probability of the prize over all its
choices, random or not, is `guaranteed σ .start`.

* `σ`: the state policy, which does not read `ϑ`
* `h`: the hypothesis that `σ` is a policy at the draws of both models

The result: `guaranteed σ .start` is the least element of the set of the mean numbers of moves to
the prize in the modified model over all laws `q` of the ambiguity agent's choice. -/
theorem guaranteed_isLeast (h : ∀ ϑ, σ.IsPolicyAtDraws (form (some ϑ))) :
    IsLeast {v | ∃ q : FinDist ℚ Bool, q.IsProb ∧ (∀ ϑ, q.Charges ϑ → ϑ ∈ [true, false]) ∧
        v = ((hiddenForm (fun ϑ => form (some ϑ)) [true, false] .start WaitLaw.none).pathLawFrom
          (hiddenPolicy q σ) none).expect fun h => ((core h).map gain).sum}
      (guaranteed σ .start) := by
  have htot : ∀ ϑ (h : List (Move sig St)) (x : St), pathTotal (form (some ϑ)) gain (fun _ => 1)
      (fun _ => 0) x h = (h.map gain).sum := by
    intro ϑ h
    induction h with
    | nil => intro x; simp [pathTotal]
    | cons m h ih => intro x; simp [pathTotal, ih]
  have hval : ∀ ϑ, ((form (some ϑ)).pathLawFrom σ .start).expect (fun h => (h.map gain).sum) =
      prob ϑ σ .start := by
    intro ϑ
    have h1 := expect_pathTotal (cm := gain) (κ := fun _ => 1) (cont := fun _ => 0)
      (form_wf (some ϑ)) (h ϑ) _ .start le_rfl
    rw [show pathTotal (form (some ϑ)) gain (fun _ => 1) (fun _ => 0) .start =
      fun h => (h.map gain).sum from funext fun h => htot ϑ h .start] at h1
    exact h1
  have h1 := hidden_core_isLeast (θs := [true, false]) (x₀ := St.start)
    (d₀ := (WaitLaw.none : WaitLaw ℚ)) (by simp) (fun ϑ => form_wf (some ϑ)) h
    fun h => (h.map gain).sum
  have h2 : menuMin (fun ϑ => ((form (some ϑ)).pathLawFrom σ .start).expect
      fun h => (h.map gain).sum) 0 [true, false] = guaranteed σ .start :=
    congrArg₂ min (hval true) (hval false)
  rw [← h2]
  exact h1

end Values

/-! ### No policy is best from both states -/

/-- the policies of the example are policies at the draws of every model.

* `t`: the model, as in `form`
* `r`: the probability with which the agent opens the first box
* `h0`, `h1`: the hypotheses `0 ≤ r` and `r ≤ 1`

The result is that `pol r` is a policy at the draws of `form t`. -/
theorem pol_isPolicy (t : Option Bool) {r : ℚ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (pol r).IsPolicyAtDraws (form t) := by
  have hact : (pol r .act .left).IsProb := by
    refine ⟨fun p hp => ?_, ?_⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact h0
      · rw [List.mem_singleton.1 hp]
        exact sub_nonneg.2 h1
    · show r + ((1 - r) + 0) = 1
      ring
  refine ⟨fun e y a ha => ?_, fun x p _ _ => ?_⟩
  · cases e with
    | draw => rw [FinDist.Charges.of_pure ha]; exact List.mem_singleton_self _
    | act =>
      obtain ⟨w, hw, -⟩ := ha
      rcases List.mem_cons.1 hw with h | h
      · rw [(Prod.mk.inj h).1]; exact List.mem_cons_self
      · rw [(Prod.mk.inj (List.mem_singleton.1 h)).1]
        exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
    | resolve =>
      rw [FinDist.Charges.of_pure ha]
      exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  · obtain ⟨e, y⟩ := p
    cases e with
    | draw => exact FinDist.isProb_pure _
    | act => exact hact
    | resolve => exact FinDist.isProb_pure _

/-- the probability with which `pol r` opens the first box is `r`.

* `r`: the probability

The result is the equation. -/
theorem openProb_pol (r : ℚ) : openProb (pol r) = r := by
  show r * 1 + ((1 - r) * 0 + 0) = r
  ring

/-- **No policy is best from both states.**  Best means: it guarantees at least as much as every
other policy, random or not.  From the start the only best policy opens the first box for sure; at
the first box the only best policy takes the lottery for sure.  No parameters. -/
theorem no_policy_best_at_both :
    ¬ ∃ σ : StatePolicy sig St ℚ, (∀ ϑ, σ.IsPolicyAtDraws (form (some ϑ))) ∧
      (∀ τ : StatePolicy sig St ℚ, (∀ ϑ, τ.IsPolicyAtDraws (form (some ϑ))) →
        guaranteed τ .start ≤ guaranteed σ .start) ∧
      ∀ τ : StatePolicy sig St ℚ, (∀ ϑ, τ.IsPolicyAtDraws (form (some ϑ))) →
        guaranteed τ .left ≤ guaranteed σ .left := by
  rintro ⟨σ, hσ, h1, h2⟩
  have p1 : ∀ ϑ, (pol 1).IsPolicyAtDraws (form (some ϑ)) := fun ϑ =>
    pol_isPolicy _ zero_le_one le_rfl
  have p0 : ∀ ϑ, (pol 0).IsPolicyAtDraws (form (some ϑ)) := fun ϑ =>
    pol_isPolicy _ le_rfl zero_le_one
  have e1 := h1 _ p1
  have e2 := h2 _ p0
  rw [guaranteed_start (p1 _) (p1 _), guaranteed_start (hσ _) (hσ _), openProb_pol] at e1
  rw [guaranteed_left (p0 _) (p0 _), guaranteed_left (hσ _) (hσ _), openProb_pol] at e2
  linarith

/-! ### The recursion with a minimum at each state -/

/-- **With a minimum at each state a policy guarantees `(1 − r)/6` from the start**, so at most 1/6,
and most by the lottery: the ambiguity agent may put the prize into the other box each time.
Compare `guaranteed_start`.

* `σ`: the state policy of the other movers
* `hσ`: the hypothesis that `σ` is a policy at the draws of the model

The result is the equation, with `r = openProb σ`. -/
theorem each_start {σ : StatePolicy sig St ℚ} (hσ : σ.IsPolicyAtDraws (form none)) :
    each σ .start = (1 - openProb σ) / 6 := by
  have hstep := worstValue_eq (form_wf none).rank_lt (fun i : Mv => i == .amb) hσ.onMenu gain
    (fun _ => 1) (fun _ => 0)
  have h1 : each σ .win = 0 := (hstep .win).trans (add_zero _)
  have h2 : each σ .lose = 0 := (hstep .lose).trans (add_zero _)
  have hmin : ∀ x, (form none).pre x = FinDist.pure (.resolve, x) →
      (form none).land .resolve x .yes = FinDist.pure .win →
        (form none).land .resolve x .no = FinDist.pure .lose → each σ x = 0 := by
    intro x hx hy hn
    refine (hstep x).trans ?_
    have ht : (form none).isTerminal x = false := by
      rw [EventGameForm.isTerminal, hx]
      rfl
    rw [ht, hx, FinDist.expect_pure]
    have e1 : actValue (form none) gain (fun _ => 1) (each σ) x .resolve x .yes = 1 := by
      unfold actValue
      rw [hy, FinDist.expect_pure, h1]
      norm_num [gain]
    have e2 : actValue (form none) gain (fun _ => 1) (each σ) x .resolve x .no = 0 := by
      unfold actValue
      rw [hn, FinDist.expect_pure, h2]
      norm_num [gain]
    show 0 + min (actValue (form none) gain (fun _ => 1) (each σ) x .resolve x .yes)
      (actValue (form none) gain (fun _ => 1) (each σ) x .resolve x .no) = 0
    rw [e1, e2]
    norm_num
  have h3 : each σ .opened = 0 := hmin _ rfl rfl rfl
  have h4 : each σ .right = 0 := hmin _ rfl rfl rfl
  have h5 : each σ .left = (1 - openProb σ) / 3 := by
    refine (hstep .left).trans ((zero_add _).trans ((FinDist.expect_pure _ _).trans
      ((expect_act hσ _).trans ?_)))
    have e1 : actValue (form none) gain (fun _ => 1) (each σ) .left .act .left .openBox =
        each σ .opened := (FinDist.expect_pure _ _).trans ((zero_add _).trans (one_mul _))
    have e2 : actValue (form none) gain (fun _ => 1) (each σ) .left .act .left .lottery =
        1 / 3 * (1 + 1 * each σ .win) + (2 / 3 * (0 + 1 * each σ .lose) + 0) := rfl
    refine (congrArg₂ (fun a b => openProb σ * a + (1 - openProb σ) * b) e1 e2).trans ?_
    rw [h1, h2, h3]
    ring
  refine (hstep .start).trans ((zero_add _).trans ((FinDist.expect_pure _ _).trans ((expect_one
    (hσ.prob .start (.draw, .start) (FinDist.charges_pure _) (List.cons_ne_nil _ _))
    (fun b hb => List.mem_singleton.1 (hσ.onMenu .draw .start b hb)) _).trans ?_)))
  have e3 : actValue (form none) gain (fun _ => 1) (each σ) .start .draw .start .go =
      1 / 2 * (0 + 1 * each σ .left) + (1 / 2 * (0 + 1 * each σ .right) + 0) := rfl
  refine e3.trans ?_
  rw [h4, h5]
  ring

end SafeAgents.Ambiguity.TwoBoxes
