import Trial.Steer.EventAgree
import Trial.Steer.EventProp3

/-!
# Trial: steerability with goals read event by event (ruling 52; task 4.5)

* `eventSteerCountAt`, `eventSteerAt`, `eventSteerGivenAt`: the steerability functional over the
  goals read event by event, next to `steerCountAt`, `steerAt`, `steerGivenAt` for goals read move
  by move.
* `eventSteerCountAt_eq_steerCountAt`, `eventSteerAt_eq_steerAt`: they agree on forms with one robot
  move per event in which no event is cut in the middle.
* `eventProp3b_real`, `eventProp3c_real`, `eventProp3d`, `eventProp3e_log`: parts (b) to (e) of
  Proposition 3 of the steerability note over the reals, with real exponents and logarithms.
* `eventSteerAt_ge`: on a layered form the recursion gives a lower bound of the steerability, if in
  each event that can start the overseer can avoid each listed cell with positive probability.
-/

namespace SafeAgents

namespace Steerability

open EventGameForm

variable {S : GameSig} {X K D C : Type} [DecidableEq C]

/-- the steerability in count form, over the goals read event by event of at most `n` cells, under
an overseer who optimises.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `κ`: the natural exponent
* `G`: the game form
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `τ`: the family of state policies of the other movers
* `cells`: the cells that goals list
* `n`: the largest number of cells of a goal
* `x`: the state; the event in progress is not counted

The result is `prevCount κ` of the list of the capabilities `eventCapOpt … g x`. -/
def eventSteerCountAt [Field K] [LinearOrder K] [IsStrictOrderedRing K] (κ : ℕ)
    (G : EventGameForm S X K D) (h r : S.M) (cellOf : EventBehaviour S → C)
    (τ : EventState S C → StatePolicy S X K) (cells : List C) (n : ℕ) (x : X) : K :=
  prevCount κ ((goalsUpTo cells n).map fun g => eventCapOpt G h r cellOf τ g x)

/-- **the steerability of a robot with goals read event by event**, under an overseer who optimises.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `ζ'`: the parameter of the functional
* `G`: the game form
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `τ`: the family of state policies of the other movers
* `cells`: the cells that goals list
* `n`: the largest number of cells of a goal
* `x`: the state; the event in progress is not counted

The result is `steer ζ'` of the list of the capabilities `eventCapOpt … g x`. -/
noncomputable def eventSteerAt (ζ' : ℝ) (G : EventGameForm S X ℝ D) (h r : S.M)
    (cellOf : EventBehaviour S → C) (τ : EventState S C → StatePolicy S X ℝ) (cells : List C)
    (n : ℕ) (x : X) : ℝ :=
  steer ζ' ((goalsUpTo cells n).map fun g => eventCapOpt G h r cellOf τ g x)

/-- the steerability of a robot with goals read event by event, under a given family of policies.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `ζ'`: the parameter of the functional
* `G`: the game form
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `τ`: the family of state policies, the overseer's included
* `cells`: the cells that goals list
* `n`: the largest number of cells of a goal
* `x`: the state; the event in progress is not counted

The result is `steer ζ'` of the list of the capabilities `eventCap … g x`. -/
noncomputable def eventSteerGivenAt (ζ' : ℝ) (G : EventGameForm S X ℝ D) (r : S.M)
    (cellOf : EventBehaviour S → C) (τ : EventState S C → StatePolicy S X ℝ) (cells : List C)
    (n : ℕ) (x : X) : ℝ :=
  steer ζ' ((goalsUpTo cells n).map fun g => eventCap G r cellOf τ g x)

/-- **the two steerabilities agree** in count form, under the hypotheses of the agreement of the
capabilities (`eventCapOpt_eq_prevCapOpt`).

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells, which are compared
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the scalars form an
  ordered field, and laws of waiting times have a well-formedness
* `κ`: the natural exponent
* `G`: the game form
* `hG`: the well-formedness of `G`
* `hend`: the hypothesis that every move into a terminal state is a waypoint move
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each single action
* `cellE`: the cell of each behaviour in an event
* `hcell`: the hypothesis that a behaviour of one move lies in the cell of its action
* `τ`: the family of state policies of the other movers, as `prevCapOpt` takes it
* `hτ`: the hypothesis that every `τ q` is a policy at the draws of `G`
* `cells`: the cells that goals list
* `n`: the largest number of cells of a goal
* `x₀`: the state
* `hone`: the hypothesis that every event of a history from `x₀` has one robot move

The result is the equation. -/
theorem eventSteerCountAt_eq_steerCountAt [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [WaitWF D] (κ : ℕ) (G : EventGameForm S X K D) (hG : G.WF) (hend : G.WaypointBeforeEnd)
    (h r : S.M) (cellOf : S.A → C) (cellE : EventBehaviour S → C)
    (hcell : ∀ e a, S.owner e = r → cellE [(e, a)] = cellOf a)
    (τ : PrevState C → StatePolicy S X K) (hτ : ∀ q, (τ q).IsPolicyAtDraws G) (cells : List C)
    (n : ℕ) {x₀ : X} (hone : OneRobotMovePerEvent G r x₀) :
    eventSteerCountAt κ G h r cellE (fun q => τ (toPrevState q)) cells n x₀
      = steerCountAt κ G h r cellOf τ cells n x₀ :=
  congrArg (prevCount κ) (List.map_congr_left fun g _ =>
    eventCapOpt_eq_prevCapOpt G hG hend h r cellOf cellE hcell τ hτ hone g)

/-- **the two steerabilities agree**, under the hypotheses of the agreement of the capabilities
(`eventCapOpt_eq_prevCapOpt`).

* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells, which are compared
* `[WaitWF D]`: laws of waiting times have a well-formedness
* `ζ'`: the parameter of the functional
* `G`: the game form
* `hG`: the well-formedness of `G`
* `hend`: the hypothesis that every move into a terminal state is a waypoint move
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each single action
* `cellE`: the cell of each behaviour in an event
* `hcell`: the hypothesis that a behaviour of one move lies in the cell of its action
* `τ`: the family of state policies of the other movers, as `prevCapOpt` takes it
* `hτ`: the hypothesis that every `τ q` is a policy at the draws of `G`
* `cells`: the cells that goals list
* `n`: the largest number of cells of a goal
* `x₀`: the state
* `hone`: the hypothesis that every event of a history from `x₀` has one robot move

The result is the equation. -/
theorem eventSteerAt_eq_steerAt [WaitWF D] (ζ' : ℝ) (G : EventGameForm S X ℝ D) (hG : G.WF)
    (hend : G.WaypointBeforeEnd) (h r : S.M) (cellOf : S.A → C) (cellE : EventBehaviour S → C)
    (hcell : ∀ e a, S.owner e = r → cellE [(e, a)] = cellOf a)
    (τ : PrevState C → StatePolicy S X ℝ) (hτ : ∀ q, (τ q).IsPolicyAtDraws G) (cells : List C)
    (n : ℕ) {x₀ : X} (hone : OneRobotMovePerEvent G r x₀) :
    eventSteerAt ζ' G h r cellE (fun q => τ (toPrevState q)) cells n x₀
      = steerAt ζ' G h r cellOf τ cells n x₀ :=
  congrArg (steer ζ') (List.map_congr_left fun g _ =>
    eventCapOpt_eq_prevCapOpt G hG hend h r cellOf cellE hcell τ hτ hone g)

/-! ### Proposition 3 with real exponents -/

section Real

variable [WaitWF D]

/-- **Proposition 3 (c) for goals read event by event, real exponents**: the recursion bounds the
sum over the goals from above for `e ≥ 1` and for `e < 0`, and from below for `0 < e ≤ 1`.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[WaitWF D]`: laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `σ`: the state policy of the other movers
* `hσ`: the hypothesis that it is a policy at the draws of `G`
* `ρ`: the plans
* `hρ`: the hypothesis that they are greedy
* `cells`: the cells that goals list
* `e`: the exponent
* `n`: the number of counted events
* `b`: the memory of the automaton
* `x`: the state
* `hpos`: the hypothesis that along the next `n` events each listed cell is avoided with positive
  probability

The result is the pair of inequalities. -/
theorem eventProp3c_real (G : EventGameForm S X ℝ D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (σ : StatePolicy S X ℝ) (hσ : σ.IsPolicyAtDraws G)
    (ρ : C → Option (EventBehaviour S) → StatePolicy S X ℝ) (hρ : IsEventGreedy G h r cellOf σ ρ)
    (cells : List C) (e : ℝ) (n : ℕ) (b : Option (EventBehaviour S)) (x : X)
    (hpos : ChainAlong (eventChain G r cellOf ρ) cells (CanAvoid (eventChain G r cellOf ρ)) n
      (b, x)) :
    ((1 ≤ e ∨ e < 0) → ((goalsUpTo cells n).map fun g =>
        eventValue G r cellOf (eventGreedy σ ρ) x (b, g) ^ e).sum
          ≤ eventRec G r cellOf ρ cells (fun y => y ^ e) n b x) ∧
      ((0 < e ∧ e ≤ 1) → eventRec G r cellOf ρ cells (fun y => y ^ e) n b x
        ≤ ((goalsUpTo cells n).map fun g =>
          eventValue G r cellOf (eventGreedy σ ρ) x (b, g) ^ e).sum) := by
  obtain ⟨h0, -, hcap⟩ := eventChain_facts G hG h r cellOf σ hσ ρ hρ
  simp only [← hcap]
  exact chainRec_rpow _ h0 cells e n (b, x) hpos

/-- **Proposition 3 (b) for goals read event by event, real exponents.**

* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[WaitWF D]`: laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `σ`: the state policy of the other movers
* `hσ`: the hypothesis that it is a policy at the draws of `G`
* `ρ`: the plans
* `hρ`: the hypothesis that they are greedy
* `cells`: the cells that goals list
* `e`: the exponent
* `n`: the number of counted events
* `b`: the memory of the automaton
* `x`: the state
* `hpos`: the hypothesis that along the next `n` events each listed cell is avoided with positive
  probability
* `hdet`: the hypothesis that the exponent is 1 or that each event ends in a determined state, given
  that its cell is avoided

The result is the equation. -/
theorem eventProp3b_real (G : EventGameForm S X ℝ D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (σ : StatePolicy S X ℝ) (hσ : σ.IsPolicyAtDraws G)
    (ρ : C → Option (EventBehaviour S) → StatePolicy S X ℝ) (hρ : IsEventGreedy G h r cellOf σ ρ)
    (cells : List C) (e : ℝ) (n : ℕ) (b : Option (EventBehaviour S)) (x : X)
    (hpos : ChainAlong (eventChain G r cellOf ρ) cells (CanAvoid (eventChain G r cellOf ρ)) n
      (b, x))
    (hdet : e = 1 ∨ ChainAlong (eventChain G r cellOf ρ) cells
      (NextDetermined (eventChain G r cellOf ρ)) n (b, x)) :
    eventRec G r cellOf ρ cells (fun y => y ^ e) n b x = ((goalsUpTo cells n).map fun g =>
      eventValue G r cellOf (eventGreedy σ ρ) x (b, g) ^ e).sum := by
  obtain ⟨h0, -, hcap⟩ := eventChain_facts G hG h r cellOf σ hσ ρ hρ
  simp only [← hcap]
  exact chainRec_rpow_eq_sum _ h0 cells e n (b, x) hpos hdet

/-- **Proposition 3 (d) for goals read event by event**: the recursion with the exponent `-1 / ζ'`
gives a lower bound of the steerability under the greedy overseer, and this is a lower bound of the
steerability under the optimal one.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[WaitWF D]`: laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `σ`: the state policy of the other movers
* `hσ`: the hypothesis that it is a policy at the draws of `G`
* `ρ`: the plans
* `hρ`: the hypothesis that they are greedy
* `cells`: the cells that goals list
* `ζ'`: the parameter of the functional
* `hζ`: the hypothesis that it is positive
* `n`: the number of counted events
* `b`: the memory of the automaton
* `x`: the state
* `hpos`: the hypothesis that along the next `n` events each listed cell is avoided with positive
  probability

The result is the pair of inequalities. -/
theorem eventProp3d (G : EventGameForm S X ℝ D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (σ : StatePolicy S X ℝ) (hσ : σ.IsPolicyAtDraws G)
    (ρ : C → Option (EventBehaviour S) → StatePolicy S X ℝ) (hρ : IsEventGreedy G h r cellOf σ ρ)
    (cells : List C) (ζ' : ℝ) (hζ : 0 < ζ') (n : ℕ) (b : Option (EventBehaviour S)) (x : X)
    (hpos : ChainAlong (eventChain G r cellOf ρ) cells (CanAvoid (eventChain G r cellOf ρ)) n
      (b, x)) :
    -ζ' * Real.logb 2 (1 + eventRec G r cellOf ρ cells (fun y => y ^ (-1 / ζ')) n b x
          - (goalsUpTo cells n).length)
        ≤ steer ζ' ((goalsUpTo cells n).map fun g =>
          eventValue G r cellOf (eventGreedy σ ρ) x (b, g)) ∧
      steer ζ' ((goalsUpTo cells n).map fun g => eventValue G r cellOf (eventGreedy σ ρ) x (b, g))
        ≤ steer ζ' ((goalsUpTo cells n).map fun g =>
          eventOptValue G h r cellOf (fun _ => σ) x (b, g)) := by
  obtain ⟨h0, h1, hcap⟩ := eventChain_facts G hG h r cellOf σ hσ ρ hρ
  constructor
  · simp only [← hcap]
    exact chain_steer _ h0 h1 cells ζ' hζ n (b, x) hpos
  · refine steer_mono hζ _ _ _ fun g hg => ?_
    obtain ⟨hl, hc⟩ := (mem_goalsUpTo _ _ _).1 hg
    refine ⟨?_, eventProp3a G hG h r cellOf σ hσ ρ hρ x (b, g),
      (eventOptValue_bounds G hG h r cellOf (fun _ => σ) (fun _ => hσ) x (b, g)).2⟩
    rw [← hcap]
    exact chainCap_pos _ h0 cells g n (b, x) hc hl hpos

/-- **the recursion as a lower bound of the steerability on layered forms**, over the goals of all
lengths up to the number `L x - 1` of events after the one in progress.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[WaitWF D]`: laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `L`: the layer function, the number of events to the end
* `hL`: the hypothesis that `G` is layered by `L`
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `σ`: the state policy of the other movers
* `hσ`: the hypothesis that it is a policy at the draws of `G`
* `ρ`: the plans
* `hρ`: the hypothesis that they are greedy
* `cells`: the cells that goals list
* `hq`: the hypothesis `q > 0`: at every state in which an event ends and another one starts, the
  overseer can avoid each listed cell in the starting event with positive probability
* `ζ'`: the parameter of the functional
* `hζ`: the hypothesis that it is positive
* `x`: the state; the event in progress is not counted

The result is the inequality with `eventSteerAt`. -/
theorem eventSteerAt_ge (G : EventGameForm S X ℝ D) (hG : G.WF) (L : X → ℕ) (hL : Layered G L)
    (h r : S.M) (cellOf : EventBehaviour S → C) (σ : StatePolicy S X ℝ)
    (hσ : σ.IsPolicyAtDraws G) (ρ : C → Option (EventBehaviour S) → StatePolicy S X ℝ)
    (hρ : IsEventGreedy G h r cellOf σ ρ) (cells : List C)
    (hq : ∀ m, G.IsMove m → G.wp m.e m.y = true → 0 < L m.dst → ∀ c ∈ cells,
      0 < eventOptValue G h r cellOf (fun _ => σ) m.dst (some [], [c])) (ζ' : ℝ) (hζ : 0 < ζ')
    (x : X) :
    -ζ' * Real.logb 2 (1 + eventRec G r cellOf ρ cells (fun y => y ^ (-1 / ζ')) (L x - 1) none x
        - (goalsUpTo cells (L x - 1)).length)
      ≤ eventSteerAt ζ' G h r cellOf (fun _ => σ) cells (L x - 1) x := by
  have hpos := chainAlong_canAvoid_none G hG L hL h r cellOf σ hσ ρ hρ cells hq x (L x - 1)
    (by omega)
  obtain ⟨h1, h2⟩ := eventProp3d G hG h r cellOf σ hσ ρ hρ cells ζ' hζ (L x - 1) none x hpos
  exact h1.trans h2

/-- **Proposition 3 (e) for goals read event by event, with logarithms**, as in the steerability
note: the logarithm of the worst path is a lower bound of the steerability functional for `ζ' → 0`
under the greedy overseer, and this is at most the one of the optimal overseer.

* `S`, `X`, `D`: the signature, states and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[WaitWF D]`: laws of waiting times have a well-formedness
* `G`: the game form with real scalars
* `hG`: the well-formedness of `G`
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `σ`: the state policy of the other movers
* `hσ`: the hypothesis that it is a policy at the draws of `G`
* `ρ`: the plans of the greedy overseer
* `hρ`: the hypothesis that they are greedy
* `cells`: the cells that goals list
* `n`: the number of counted events
* `b`: the memory of the automaton (`none`: the event in progress is not counted)
* `x`: the state
* `hpos`: the hypothesis that each listed cell can be avoided along the chain of events

The result is the pair of inequalities. -/
theorem eventProp3e_log (G : EventGameForm S X ℝ D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (σ : StatePolicy S X ℝ) (hσ : σ.IsPolicyAtDraws G)
    (ρ : C → Option (EventBehaviour S) → StatePolicy S X ℝ) (hρ : IsEventGreedy G h r cellOf σ ρ)
    (cells : List C) (n : ℕ) (b : Option (EventBehaviour S)) (x : X)
    (hpos : ChainAlong (eventChain G r cellOf ρ) cells (CanAvoid (eventChain G r cellOf ρ)) n
      (b, x)) :
    Real.logb 2 (eventWorst G r cellOf ρ cells n b x)
        ≤ steerMin ((goalsUpTo cells n).map fun g =>
          eventValue G r cellOf (eventGreedy σ ρ) x (b, g)) ∧
      steerMin ((goalsUpTo cells n).map fun g => eventValue G r cellOf (eventGreedy σ ρ) x (b, g))
        ≤ steerMin ((goalsUpTo cells n).map fun g =>
          eventOptValue G h r cellOf (fun _ => σ) x (b, g)) := by
  have h0 := chainWorst_pos (eventChain G r cellOf ρ) cells n (b, x) hpos
  obtain ⟨h1, h2⟩ := eventProp3e G hG h r cellOf σ hσ ρ hρ cells n b x
  exact ⟨Real.logb_le_logb_of_le one_lt_two h0 h1,
    Real.logb_le_logb_of_le one_lt_two (h0.trans_le h1) h2⟩

end Real

end Steerability

end SafeAgents
