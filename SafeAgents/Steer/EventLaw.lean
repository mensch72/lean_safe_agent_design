import SafeAgents.Steer.EventCap

/-!
# The law of one event and the recursion from event to event (ruling 52; task 4.5)

The capability of a goal read event by event is computed move by move in
`SafeAgents/Steer/EventCap.lean`.  This file gives the recursion from event to event, the form of
the displays of Section 4 of the steerability note.

* `eventRest`: the joint law of the robot's behaviour in the event in progress and of the state in
  which the event ends; `eventRest_sound` says that it is the law of the moves up to the first
  waypoint move.
* `eventValue_some_eq`, `eventValue_none_eq`: the value under a family of policies is the
  expectation, over one event, of the value of the remaining goal, on the event that the behaviour
  avoids the first cell.
* `eventOptValue_some_isGreatest`, `eventOptValue_none_isGreatest`: the optimum over the overseer's
  policies is the largest such expectation over the overseer's plans for this event.  A plan may
  depend on the robot's moves made so far in the event.
-/

namespace SafeAgents

namespace Steerability

open EventGameForm

variable {S : GameSig} {X K D C : Type}

/-- **the law of the rest of an event**: of the robot's behaviour in the event in progress and of
the state in which the event ends, under a plan for the event.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `[Semiring K]`: the arithmetic of the scalars
* `G`: the game form
* `r`: the robot
* `ρ`: the plan, a state policy for each behaviour made so far in the event

The three unnamed arguments are the number of moves that are followed at most, the behaviour made so
far in the event, and the state.  The result is a list of weighted pairs of a behaviour and a state;
if the number is at least the rank of the state, every event is followed to its end. -/
def eventRest [Semiring K] (G : EventGameForm S X K D) (r : S.M)
    (ρ : EventBehaviour S → StatePolicy S X K) :
    ℕ → EventBehaviour S → X → FinDist K (EventBehaviour S × X)
  | 0, _, _ => FinDist.zero
  | n + 1, b, x => (G.moveLaw (ρ b) x).bind fun m =>
      if G.wp m.e m.y then FinDist.pure (b ++ robotPart r [m], m.dst)
      else eventRest G r ρ n (b ++ robotPart r [m]) m.dst

/-- **the law of the rest of an event is the law of the moves up to the first waypoint move.**

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `[Semiring K]`: the arithmetic of the scalars
* `G`: the game form
* `r`: the robot
* `ρ`: the plan for the event
* `hρ`: the hypothesis that it charges menu actions only
* `n`: the number of moves
* `b`: the behaviour made so far
* `x`: the state
* `p`: a charged pair

The result: there is a history from `x` whose last move is its only waypoint move; `p` consists of
`b` followed by the robot's part of this history, and of its last state. -/
theorem eventRest_sound [Semiring K] (G : EventGameForm S X K D) (r : S.M)
    (ρ : EventBehaviour S → StatePolicy S X K) (hρ : ∀ b, (ρ b).OnMenu G) :
    ∀ n b x p, (eventRest G r ρ n b x).Charges p → ∃ ev m, G.IsHistory x (ev ++ [m]) ∧
      (∀ m' ∈ ev, G.wp m'.e m'.y = false) ∧ G.wp m.e m.y = true ∧
        p = (b ++ robotPart r (ev ++ [m]), m.dst)
  | 0, _, _, _, h => by
      obtain ⟨w, hw, -⟩ := h
      simp [eventRest, FinDist.zero] at hw
  | n + 1, b, x, p, h => by
      rw [eventRest] at h
      obtain ⟨m, hm, hp⟩ := FinDist.Charges.of_bind h
      obtain ⟨hs, hmv, -⟩ := G.moveLaw_charges (hρ b) hm
      cases hw : G.wp m.e m.y with
      | true =>
        rw [hw] at hp
        refine ⟨[], m, ⟨hs, hmv, trivial⟩, by simp, hw, ?_⟩
        rw [FinDist.Charges.of_pure hp, List.nil_append]
      | false =>
        rw [hw] at hp
        obtain ⟨ev, m', h1, h2, h3, h4⟩ := eventRest_sound G r ρ hρ n _ _ p hp
        refine ⟨m :: ev, m', ⟨hs, hmv, h1⟩, fun a ha => ?_, h3, ?_⟩
        · rcases List.mem_cons.1 ha with rfl | ha
          · exact hw
          · exact h2 a ha
        · rw [h4, List.append_assoc, ← robotPart_append, List.singleton_append, List.cons_append]

/-- a composition of laws without negative weights has none.

* `α`, `β`: the points of the two laws
* `K`, `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the scalars form an ordered semiring
* `d`: the first law
* `f`: the second laws
* `hd`, `hf`: the hypotheses that their weights are not negative

The result is that the weights of `d.bind f` are not negative. -/
theorem nonNeg_bind {α β : Type} [Semiring K] [PartialOrder K] [IsOrderedRing K] {d : FinDist K α}
    {f : α → FinDist K β} (hd : d.NonNeg) (hf : ∀ a, (f a).NonNeg) : (d.bind f).NonNeg := by
  intro q hq
  simp only [FinDist.bind, List.mem_flatMap, List.mem_map] at hq
  obtain ⟨p, hp, p', hp', rfl⟩ := hq
  exact mul_nonneg (hd p hp) (hf p.1 p' hp')

/-- the law of the rest of an event has no negative weights.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`, `[WaitWF D]`: the scalars form an ordered
  semiring, and laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `r`: the robot
* `ρ`: the plan for the event
* `hρ`: the hypothesis that every `ρ b` is a policy at the draws of `G`
* `n`: the number of moves
* `b`: the behaviour made so far
* `x`: the state

The result is that the weights are not negative. -/
theorem eventRest_nonNeg [Semiring K] [PartialOrder K] [IsOrderedRing K] [WaitWF D]
    (G : EventGameForm S X K D) (hG : G.WF) (r : S.M) (ρ : EventBehaviour S → StatePolicy S X K)
    (hρ : ∀ b, (ρ b).IsPolicyAtDraws G) : ∀ n b x, (eventRest G r ρ n b x).NonNeg
  | 0, _, _ => fun p hp => by simp [eventRest, FinDist.zero] at hp
  | n + 1, b, x => by
      rw [eventRest]
      refine nonNeg_bind ?_ fun m => ?_
      · by_cases ht : G.isTerminal x = true
        · intro p hp
          rw [isTerminal, List.isEmpty_iff] at ht
          simp [moveLaw, FinDist.bind, ht] at hp
        · exact (G.moveLaw_isProb hG (hρ b) (by simpa using ht)).1
      · split_ifs
        · intro p hp
          simp only [FinDist.pure, List.mem_singleton] at hp
          rw [hp]
          exact zero_le_one
        · exact eventRest_nonNeg G hG r ρ hρ n _ _

/-- one event of a layered form takes one step of the layer function.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `[Zero K]`: the zero weight
* `G`: the game form
* `L`: the layer function
* `hL`: the hypothesis that `G` is layered by `L`
* `m`: the waypoint move that ends the event
* `hw`: the hypothesis that it is a waypoint move
* `ev`: the other moves of the event
* `x`: the state

The unnamed hypotheses say that the moves are a history from `x` and that no other move is a
waypoint move.  The result is `L m.dst + 1 = L x`. -/
theorem layered_event [Zero K] {G : EventGameForm S X K D} {L : X → ℕ} (hL : Layered G L)
    {m : Move S X} (hw : G.wp m.e m.y = true) : ∀ (ev : List (Move S X)) (x : X),
      G.IsHistory x (ev ++ [m]) → (∀ m' ∈ ev, G.wp m'.e m'.y = false) → L m.dst + 1 = L x
  | [], x, hh, _ => by
      have h := hL.1 m hh.2.1
      rw [hw, hh.1] at h
      simpa using h
  | m' :: ev, x, hh, hev => by
      have h := hL.1 m' hh.2.1
      rw [hev m' List.mem_cons_self, hh.1] at h
      have ih := layered_event hL hw ev m'.dst hh.2.2 fun a ha => hev a (List.mem_cons_of_mem _ ha)
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h
      omega

section Value

variable [DecidableEq C]

/-- **the recursion from event to event under given policies**: in a counted event the value of a
goal is the expectation of the value of the remaining goal at the start of the next event, on the
event that the behaviour avoids the first cell.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Semiring K]`: the arithmetic of the scalars
* `G`: the game form
* `hG`: the rank law of `G`
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `τ`: the family of state policies
* `hτ`: the hypothesis that every `τ q` charges menu actions only
* `c`: the first cell of the goal
* `g`: the remaining goal
* `n`: the number of moves, which is at least the rank of the state
* `b`: the behaviour made so far in the event
* `x`: the state

The result is the equation. -/
theorem eventValue_some_eq [Semiring K] (G : EventGameForm S X K D) (hG : G.RankLaw) (r : S.M)
    (cellOf : EventBehaviour S → C) (τ : EventState S C → StatePolicy S X K)
    (hτ : ∀ q, (τ q).OnMenu G) (c : C) (g : List C) : ∀ n b x, G.rank x ≤ n →
      eventValue G r cellOf τ x (some b, c :: g)
        = (eventRest G r (fun b => τ (some b, c :: g)) n b x).expect fun p =>
            if cellOf p.1 = c then 0 else eventValue G r cellOf τ p.2 (some [], g) := by
  intro n
  induction n with
  | zero =>
    intro b x hx
    rw [eventValue_counted G hG r cellOf τ hτ x b c g]
    refine (expect_congr_of_charges _ _ (fun _ => 0) fun m hm => ?_).trans ?_
    · obtain ⟨hs, hmv, -⟩ := G.moveLaw_charges (hτ _) hm
      have := hG m hmv
      rw [hs] at this
      omega
    · rw [expect_const', mul_zero]
      rfl
  | succ n ih =>
    intro b x hx
    rw [eventValue_counted G hG r cellOf τ hτ x b c g, eventRest, FinDist.expect_bind]
    refine expect_congr_of_charges _ _ _ fun m hm => ?_
    obtain ⟨hs, hmv, -⟩ := G.moveLaw_charges (hτ _) hm
    have hr := hG m hmv
    rw [hs] at hr
    cases G.wp m.e m.y with
    | true => simp only [ite_true, FinDist.expect_pure]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact ih _ m.dst (by omega)

/-- **the recursion from event to event for the event in progress that is not counted**: the value
of a goal is the expected value at the start of the next event.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Semiring K]`: the arithmetic of the scalars
* `G`: the game form
* `hG`: the rank law of `G`
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `τ`: the family of state policies
* `hτ`: the hypothesis that every `τ q` charges menu actions only
* `c`: the first cell of the goal
* `g`: the remaining goal
* `n`: the number of moves, which is at least the rank of the state
* `b`: a behaviour, which is not read
* `x`: the state

The result is the equation. -/
theorem eventValue_none_eq [Semiring K] (G : EventGameForm S X K D) (hG : G.RankLaw) (r : S.M)
    (cellOf : EventBehaviour S → C) (τ : EventState S C → StatePolicy S X K)
    (hτ : ∀ q, (τ q).OnMenu G) (c : C) (g : List C) : ∀ n b x, G.rank x ≤ n →
      eventValue G r cellOf τ x (none, c :: g)
        = (eventRest G r (fun _ => τ (none, c :: g)) n b x).expect fun p =>
            eventValue G r cellOf τ p.2 (some [], c :: g) := by
  intro n
  induction n with
  | zero =>
    intro b x hx
    rw [eventValue_eq G hG r cellOf τ hτ x (none, c :: g)]
    simp only [eventAcc, List.isEmpty_cons, Bool.false_eq_true, ite_false]
    refine (expect_congr_of_charges _ _ (fun _ => 0) fun m hm => ?_).trans ?_
    · obtain ⟨hs, hmv, -⟩ := G.moveLaw_charges (hτ _) hm
      have := hG m hmv
      rw [hs] at this
      omega
    · rw [expect_const', mul_zero]
      rfl
  | succ n ih =>
    intro b x hx
    rw [eventValue_eq G hG r cellOf τ hτ x (none, c :: g), eventRest, FinDist.expect_bind]
    simp only [eventAcc, List.isEmpty_cons, Bool.false_eq_true, ite_false]
    refine expect_congr_of_charges _ _ _ fun m hm => ?_
    obtain ⟨hs, hmv, -⟩ := G.moveLaw_charges (hτ _) hm
    have hr := hG m hmv
    rw [hs] at hr
    simp only [eventNext, Option.elim_some]
    cases G.wp m.e m.y with
    | true => simp only [ite_true, FinDist.expect_pure]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact ih _ m.dst (by omega)

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]

/-- every plan of the overseer for a counted event gives at most the optimum.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the scalars form an
  ordered field, and laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `τ`: the family of state policies of the other movers
* `hτ`: the hypothesis that every `τ q` is a policy at the draws of `G`
* `c`: the first cell of the goal
* `g`: the remaining goal
* `ρ`: the plan
* `hρ`: the hypothesis that every `ρ b` is a policy at the draws of `G`
* `hoff`: the hypothesis that the plan agrees with `τ` off the overseer
* `n`: the number of moves
* `b`: the behaviour made so far
* `x`: the state

The result is the inequality. -/
theorem eventRest_le_some (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (τ : EventState S C → StatePolicy S X K)
    (hτ : ∀ q, (τ q).IsPolicyAtDraws G) (c : C) (g : List C)
    (ρ : EventBehaviour S → StatePolicy S X K) (hρ : ∀ b, (ρ b).IsPolicyAtDraws G)
    (hoff : ∀ b e, S.owner e ≠ h → ρ b e = τ (some b, c :: g) e) : ∀ n b x,
      ((eventRest G r ρ n b x).expect fun p => if cellOf p.1 = c then 0
          else eventOptValue G h r cellOf τ p.2 (some [], g))
        ≤ eventOptValue G h r cellOf τ x (some b, c :: g) := by
  intro n
  induction n with
  | zero => exact fun b x => (eventOptValue_bounds G hG h r cellOf τ hτ x _).1
  | succ n ih =>
    intro b x
    rw [eventRest, FinDist.expect_bind,
      eventOptValue_counted G hG h r cellOf τ (fun q => (hτ q).onMenu) x b c g]
    refine le_trans ?_ (moveLaw_le_moveOpt G hG _ (hρ b) (fun p _ hp => by
      rw [hoff b p.1 (of_decide_eq_false hp)]) _)
    by_cases ht : G.isTerminal x = true
    · refine (expect_congr_of_charges _ _ _ fun m hm => ?_).le
      obtain ⟨hs, hmv, -⟩ := G.moveLaw_charges (hρ b).onMenu hm
      have hp := hmv.1
      rw [hs] at hp
      obtain ⟨w, hw, -⟩ := hp
      rw [isTerminal, List.isEmpty_iff] at ht
      rw [ht] at hw
      simp at hw
    · have hp := G.moveLaw_isProb hG (hρ b) (x := x) (by simpa using ht)
      refine expect_mono_of_charges _ hp.1 _ _ fun m _ => ?_
      cases G.wp m.e m.y with
      | true => simp only [ite_true, FinDist.expect_pure, le_refl]
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact ih _ m.dst

/-- every state policy of the overseer for the event in progress that is not counted gives at most
the optimum.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the scalars form an
  ordered field, and laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `τ`: the family of state policies of the other movers
* `hτ`: the hypothesis that every `τ q` is a policy at the draws of `G`
* `c`: the first cell of the goal
* `g`: the remaining goal
* `ρ`: the state policy
* `hρ`: the hypothesis that it is a policy at the draws of `G`
* `hoff`: the hypothesis that it agrees with `τ` off the overseer
* `n`: the number of moves
* `b`: a behaviour, which is not read
* `x`: the state

The result is the inequality. -/
theorem eventRest_le_none (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (τ : EventState S C → StatePolicy S X K)
    (hτ : ∀ q, (τ q).IsPolicyAtDraws G) (c : C) (g : List C) (ρ : StatePolicy S X K)
    (hρ : ρ.IsPolicyAtDraws G) (hoff : ∀ e, S.owner e ≠ h → ρ e = τ (none, c :: g) e) : ∀ n b x,
      ((eventRest G r (fun _ => ρ) n b x).expect fun p =>
          eventOptValue G h r cellOf τ p.2 (some [], c :: g))
        ≤ eventOptValue G h r cellOf τ x (none, c :: g) := by
  intro n
  induction n with
  | zero => exact fun b x => (eventOptValue_bounds G hG h r cellOf τ hτ x _).1
  | succ n ih =>
    intro b x
    rw [eventRest, FinDist.expect_bind,
      eventOptValue_eq G hG h r cellOf τ (fun q => (hτ q).onMenu) x (none, c :: g)]
    simp only [eventAcc, List.isEmpty_cons, Bool.false_eq_true, ite_false, eventNext,
      Option.elim_some]
    refine le_trans ?_ (moveLaw_le_moveOpt G hG _ hρ (fun p _ hp => by
      rw [hoff p.1 (of_decide_eq_false hp)]) _)
    by_cases ht : G.isTerminal x = true
    · refine (expect_congr_of_charges _ _ _ fun m hm => ?_).le
      obtain ⟨hs, hmv, -⟩ := G.moveLaw_charges hρ.onMenu hm
      have hp := hmv.1
      rw [hs] at hp
      obtain ⟨w, hw, -⟩ := hp
      rw [isTerminal, List.isEmpty_iff] at ht
      rw [ht] at hw
      simp at hw
    · have hp := G.moveLaw_isProb hG hρ (x := x) (by simpa using ht)
      refine expect_mono_of_charges _ hp.1 _ _ fun m _ => ?_
      cases G.wp m.e m.y with
      | true => simp only [ite_true, FinDist.expect_pure, le_refl]
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact ih _ m.dst

/-- **the optimum from event to event, in a counted event** (the exact recursion of Section 4 of the
steerability note, with a plan for the event in place of an action): the optimal value is the
largest expectation, over the overseer's plans for this event, of the optimal value of the remaining
goal, on the event that the behaviour avoids the first cell.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the scalars form an
  ordered field, and laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `σ`: the state policy of the other movers
* `hσ`: the hypothesis that it is a policy at the draws of `G`
* `c`: the first cell of the goal
* `g`: the remaining goal
* `b`: the behaviour made so far in the event
* `x`: the state

The result: the optimal value is the greatest element of the set of these expectations, in which `ρ`
ranges over the plans that agree with `σ` off the overseer. -/
theorem eventOptValue_some_isGreatest (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (σ : StatePolicy S X K) (hσ : σ.IsPolicyAtDraws G) (c : C)
    (g : List C) (b : EventBehaviour S) (x : X) :
    IsGreatest {v | ∃ ρ : EventBehaviour S → StatePolicy S X K, (∀ b, (ρ b).IsPolicyAtDraws G) ∧
        (∀ b e, S.owner e ≠ h → ρ b e = σ e) ∧
        v = (eventRest G r ρ (G.rank x) b x).expect fun p => if cellOf p.1 = c then 0
          else eventOptValue G h r cellOf (fun _ => σ) p.2 (some [], g)}
      (eventOptValue G h r cellOf (fun _ => σ) x (some b, c :: g)) := by
  constructor
  · obtain ⟨τ', h1, h2, h3⟩ := eventOptValue_attained_state G hG h r cellOf (fun _ => σ)
      fun _ => hσ
    refine ⟨fun b => τ' (some b, c :: g), fun b => h1 _, fun b e he => h2 _ e he, ?_⟩
    rw [← h3]
    exact eventValue_some_eq G hG.rank_lt r cellOf τ' (fun q => (h1 q).onMenu) c g _ b x le_rfl
  · rintro v ⟨ρ, h1, h2, rfl⟩
    exact eventRest_le_some G hG h r cellOf (fun _ => σ) (fun _ => hσ) c g ρ h1 h2 _ b x

/-- **the optimum in the event in progress that is not counted**: the optimal value is the largest
expectation, over the overseer's state policies for this event, of the optimal value at the start of
the next event.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the scalars form an
  ordered field, and laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `σ`: the state policy of the other movers
* `hσ`: the hypothesis that it is a policy at the draws of `G`
* `c`: the first cell of the goal
* `g`: the remaining goal
* `x`: the state

The result: the optimal value is the greatest element of the set of these expectations, in which `ρ`
ranges over the state policies that agree with `σ` off the overseer. -/
theorem eventOptValue_none_isGreatest (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (σ : StatePolicy S X K) (hσ : σ.IsPolicyAtDraws G) (c : C)
    (g : List C) (x : X) :
    IsGreatest {v | ∃ ρ : StatePolicy S X K, ρ.IsPolicyAtDraws G ∧
        (∀ e, S.owner e ≠ h → ρ e = σ e) ∧
        v = (eventRest G r (fun _ => ρ) (G.rank x) [] x).expect fun p =>
          eventOptValue G h r cellOf (fun _ => σ) p.2 (some [], c :: g)}
      (eventOptValue G h r cellOf (fun _ => σ) x (none, c :: g)) := by
  constructor
  · obtain ⟨τ', h1, h2, h3⟩ := eventOptValue_attained_state G hG h r cellOf (fun _ => σ)
      fun _ => hσ
    refine ⟨τ' (none, c :: g), h1 _, fun e he => h2 _ e he, ?_⟩
    rw [← h3]
    exact eventValue_none_eq G hG.rank_lt r cellOf τ' (fun q => (h1 q).onMenu) c g _ [] x le_rfl
  · rintro v ⟨ρ, h1, h2, rfl⟩
    exact eventRest_le_none G hG h r cellOf (fun _ => σ) (fun _ => hσ) c g ρ h1 h2 _ [] x

end Value

end Steerability

end SafeAgents
