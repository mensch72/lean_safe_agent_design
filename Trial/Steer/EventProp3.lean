import Trial.Steer.EventGreedy

/-!
# Trial: Proposition 3 of the steerability note for goals read event by event (ruling 52; task 4.5)

The note's Proposition 3 compares a greedy overseer, a recursion without a sum over goals and the
optimal overseer in a sequential model with one robot action per step.  Here a step is an event, a
cell is a cell of the robot's whole behaviour in an event, and the greedy overseer has a plan for
each event (`IsEventGreedy`).  All five parts hold, for every number `n` of events and for both
start conventions: the memory `b = none` says that the event in progress is not counted,
`b = some []` that it starts now and is counted.

* `eventProp3a`: the capability of a greedy overseer is at most the optimal one.
* `eventProp3b`: the recursion is the sum over the goals if the exponent is 1 or if each event ends
  in a state that is determined, given that its cell is avoided.  This follows from the note's
  hypothesis of deterministic transitions, in which the robot's random moves are integrated out
  (`chainAlong_nextDetermined`).
* `eventProp3c`: the recursion bounds this sum from above, for every integer exponent.
* `eventProp3d_count`: with a negative exponent it bounds the sum of the optimal overseer as well.
* `eventProp3e`: the worst path gives a lower bound of the smallest capability.

Real exponents and the steerability functional (parts (c) and (d)) are in
`Trial/Steer/EventSteer.lean`.  The hypothesis `q > 0` is needed only along the chain of events; on
layered forms it follows from its validity in each event that can start
(`chainAlong_canAvoid_none`).

The parts need the greedy plans to last until the event ends.  If the overseer passes to the next
cell at the start of the event in which the current cell is tested, part (a) fails:
`Trial/Steer/EventLiteral.lean`.
-/

namespace SafeAgents

namespace Steerability

open EventGameForm

variable {S : GameSig} {X K D C : Type} [DecidableEq C]

/-! ### The recursion and the worst path -/

/-- **the recursion of the steerability note for goals read event by event.**

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Field K]`: the scalars
* `G`: the game form
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `ρ`: the greedy plans
* `cells`: the cells that goals list
* `φ`: the power, for example `fun x => x ^ e`
* `n`: the number of counted events
* `b`: the memory of the automaton
* `x`: the state

The result is a scalar; `eventRec_succ` is its equation. -/
def eventRec [Field K] (G : EventGameForm S X K D) (r : S.M) (cellOf : EventBehaviour S → C)
    (ρ : C → Option (EventBehaviour S) → StatePolicy S X K) (cells : List C) (φ : K → K) (n : ℕ)
    (b : Option (EventBehaviour S)) (x : X) : K :=
  chainRec (eventChain G r cellOf ρ) cells φ n (b, x)

/-- the worst path of events: the product of the probabilities to avoid a cell, along the worst
choice of cells and of the states in which events end.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Field K]`, `[LinearOrder K]`: the scalars
* `G`: the game form
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `ρ`: the greedy plans
* `cells`: the cells that goals list
* `n`: the number of counted events
* `b`: the memory of the automaton
* `x`: the state

The result is a scalar. -/
def eventWorst [Field K] [LinearOrder K] (G : EventGameForm S X K D) (r : S.M)
    (cellOf : EventBehaviour S → C) (ρ : C → Option (EventBehaviour S) → StatePolicy S X K)
    (cells : List C) (n : ℕ) (b : Option (EventBehaviour S)) (x : X) : K :=
  chainWorst (eventChain G r cellOf ρ) cells n (b, x)

section Parts

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]

omit [IsStrictOrderedRing K] in
/-- **the equation of the recursion**: `R(x) = 1 + ∑_c φ(q(x, c)) E[R(x') | c is avoided]`, where
`q(x, c)` is the largest probability to avoid `c` in the next counted event.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Field K]`, `[LinearOrder K]`, `[WaitWF D]`: the scalars form a field with a linear order, and
  laws of waiting times have a well-formedness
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
* `φ`: the power
* `n`: the number of counted events after the next one
* `b`: the memory of the automaton
* `x`: the state

The result is the equation. -/
theorem eventRec_succ (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (σ : StatePolicy S X K) (hσ : σ.IsPolicyAtDraws G)
    (ρ : C → Option (EventBehaviour S) → StatePolicy S X K) (hρ : IsEventGreedy G h r cellOf σ ρ)
    (cells : List C) (φ : K → K) (n : ℕ) (b : Option (EventBehaviour S)) (x : X) :
    eventRec G r cellOf ρ cells φ (n + 1) b x = 1 + (cells.map fun c =>
      φ (eventOptValue G h r cellOf (fun _ => σ) x (b, [c])) *
        (condLaw (eventChain G r cellOf ρ (b, x) c)).expect fun s =>
          eventRec G r cellOf ρ cells φ n s.1 s.2).sum := by
  rw [eventRec, chainRec]
  refine congrArg (1 + ·) (congrArg List.sum (List.map_congr_left fun c _ => ?_))
  rw [eventChain_mass G hG h r cellOf σ hσ ρ hρ b x c]
  rfl

/-- **Proposition 3 (a) for goals read event by event**: the capability of a greedy overseer is at
most the optimal one.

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
* `ρ`: the plans
* `hρ`: the hypothesis that they are greedy
* `x`: the state
* `q`: the memory of the automaton and the goal

The result is the inequality. -/
theorem eventProp3a (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (σ : StatePolicy S X K) (hσ : σ.IsPolicyAtDraws G)
    (ρ : C → Option (EventBehaviour S) → StatePolicy S X K) (hρ : IsEventGreedy G h r cellOf σ ρ)
    (x : X) (q : EventState S C) :
    eventValue G r cellOf (eventGreedy σ ρ) x q ≤ eventOptValue G h r cellOf (fun _ => σ) x q := by
  refine eventCap_le_eventCapOpt G hG h r cellOf (fun _ => σ) (fun _ => hσ.onMenu) _ ?_ ?_ x q
  · rintro ⟨b, _ | ⟨c, g⟩⟩
    · exact hσ
    · exact hρ.policy c b
  · rintro ⟨b, _ | ⟨c, g⟩⟩ e he
    · rfl
    · exact hρ.others c b e he

/-- the facts on the chain of events that the other parts use.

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
* `ρ`: the plans
* `hρ`: the hypothesis that they are greedy

The result: the laws of the chain have no negative weights and a mass of at most 1, and its
capabilities are those of the greedy overseer. -/
theorem eventChain_facts (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (σ : StatePolicy S X K) (hσ : σ.IsPolicyAtDraws G)
    (ρ : C → Option (EventBehaviour S) → StatePolicy S X K) (hρ : IsEventGreedy G h r cellOf σ ρ) :
    (∀ s c, (eventChain G r cellOf ρ s c).NonNeg) ∧
      (∀ s c, (eventChain G r cellOf ρ s c).mass ≤ 1) ∧
        ∀ g b x, chainCap (eventChain G r cellOf ρ) g (b, x)
          = eventValue G r cellOf (eventGreedy σ ρ) x (b, g) := by
  refine ⟨eventChain_nonNeg G hG r cellOf ρ hρ.policy, fun s c => ?_,
    chainCap_eventChain G hG.rank_lt r cellOf σ hσ.onMenu ρ fun c b => (hρ.policy c b).onMenu⟩
  rw [eventChain_mass G hG h r cellOf σ hσ ρ hρ s.1 s.2 c]
  exact (eventOptValue_bounds G hG h r cellOf (fun _ => σ) (fun _ => hσ) s.2 _).2

/-- **Proposition 3 (b) for goals read event by event**: the recursion is the sum over the goals of
the powers of the greedy overseer's capabilities, if the exponent is 1 or each event ends in a
determined state, given that its cell is avoided.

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
* `ρ`: the plans
* `hρ`: the hypothesis that they are greedy
* `cells`: the cells that goals list
* `e`: the exponent
* `n`: the number of counted events
* `b`: the memory of the automaton
* `x`: the state
* `hpos`: the hypothesis that along the next `n` events each listed cell is avoided with positive
  probability
* `hdet`: the hypothesis of part (b)

The result is the equation. -/
theorem eventProp3b (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (σ : StatePolicy S X K) (hσ : σ.IsPolicyAtDraws G)
    (ρ : C → Option (EventBehaviour S) → StatePolicy S X K) (hρ : IsEventGreedy G h r cellOf σ ρ)
    (cells : List C) (e : ℤ) (n : ℕ) (b : Option (EventBehaviour S)) (x : X)
    (hpos : ChainAlong (eventChain G r cellOf ρ) cells (CanAvoid (eventChain G r cellOf ρ)) n
      (b, x))
    (hdet : e = 1 ∨ ChainAlong (eventChain G r cellOf ρ) cells
      (NextDetermined (eventChain G r cellOf ρ)) n (b, x)) :
    eventRec G r cellOf ρ cells (fun y => y ^ e) n b x = ((goalsUpTo cells n).map fun g =>
      eventValue G r cellOf (eventGreedy σ ρ) x (b, g) ^ e).sum := by
  obtain ⟨h0, -, hcap⟩ := eventChain_facts G hG h r cellOf σ hσ ρ hρ
  simp only [← hcap]
  exact chainRec_zpow_eq_sum _ h0 cells e n (b, x) hpos hdet

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- **the note's hypothesis of deterministic transitions** gives the second case of part (b): if
under each plan an event ends in a state that is determined by the state in which it starts, the
chain of events is determined.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Field K]`: the scalars
* `G`: the game form
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `ρ`: the plans
* `cells`: the cells that goals list
* `hsome`: the hypothesis for counted events, under the plan of each listed cell
* `hnone`: the hypothesis for the event in progress that is not counted
* `n`: the number of counted events
* `b`: the memory of the automaton
* `hb`: the hypothesis that the event in progress is not counted or has just started
* `x`: the state

The result is the condition along the next `n` events. -/
theorem chainAlong_nextDetermined (G : EventGameForm S X K D) (r : S.M)
    (cellOf : EventBehaviour S → C) (ρ : C → Option (EventBehaviour S) → StatePolicy S X K)
    (cells : List C)
    (hsome : ∀ x, ∀ c ∈ cells, ∀ p p',
      (eventRest G r (fun b => ρ c (some b)) (G.rank x) [] x).Charges p →
        (eventRest G r (fun b => ρ c (some b)) (G.rank x) [] x).Charges p' → p.2 = p'.2)
    (hnone : ∀ x, ∀ c ∈ cells, ∀ p p',
      (eventRest G r (fun _ => ρ c none) (G.rank x) [] x).Charges p →
        (eventRest G r (fun _ => ρ c none) (G.rank x) [] x).Charges p' → p.2 = p'.2)
    (n : ℕ) (b : Option (EventBehaviour S)) (hb : b = none ∨ b = some []) (x : X) :
    ChainAlong (eventChain G r cellOf ρ) cells (NextDetermined (eventChain G r cellOf ρ)) n
      (b, x) := by
  -- the points charged by the law of one counted event
  have havoid : ∀ x c t, (avoidLaw G r cellOf ρ [] x c).Charges t →
      ∃ p, (eventRest G r (fun b => ρ c (some b)) (G.rank x) [] x).Charges p ∧
        t = (some [], p.2) := by
    intro x c t ht
    obtain ⟨p, ⟨w, hw, hw0⟩, rfl⟩ := FinDist.charges_map_iff.1 ht
    simp only [FinDist.filter, List.mem_filter] at hw
    exact ⟨p, ⟨w, hw.1, hw0⟩, rfl⟩
  refine ChainAlong.of_invariant (fun _ s => s.1 = none ∨ s.1 = some []) ?_ n (b, x) hb
  rintro n ⟨b, x⟩ hb c hc
  rcases hb with rfl | rfl
  · constructor
    · intro t t' ht ht'
      obtain ⟨p, hp, h1⟩ := FinDist.Charges.of_bind ht
      obtain ⟨p', hp', h1'⟩ := FinDist.Charges.of_bind ht'
      rw [← hnone x c hc p p' hp hp'] at h1'
      obtain ⟨u, hu, rfl⟩ := havoid p.2 c t h1
      obtain ⟨u', hu', rfl⟩ := havoid p.2 c t' h1'
      rw [hsome p.2 c hc u u' hu hu']
    · intro s' hs'
      obtain ⟨p, hp, h1⟩ := FinDist.Charges.of_bind hs'
      obtain ⟨u, -, rfl⟩ := havoid p.2 c s' h1
      exact Or.inr rfl
  · constructor
    · intro t t' ht ht'
      obtain ⟨u, hu, rfl⟩ := havoid x c t ht
      obtain ⟨u', hu', rfl⟩ := havoid x c t' ht'
      rw [hsome x c hc u u' hu hu']
    · intro s' hs'
      obtain ⟨u, -, rfl⟩ := havoid x c s' hs'
      exact Or.inr rfl

/-- **Proposition 3 (c) for goals read event by event, integer exponents**: the recursion is an
upper bound of the sum over the goals.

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
* `ρ`: the plans
* `hρ`: the hypothesis that they are greedy
* `cells`: the cells that goals list
* `e`: the exponent, any integer
* `n`: the number of counted events
* `b`: the memory of the automaton
* `x`: the state
* `hpos`: the hypothesis that along the next `n` events each listed cell is avoided with positive
  probability

The result is the inequality. -/
theorem eventProp3c (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (σ : StatePolicy S X K) (hσ : σ.IsPolicyAtDraws G)
    (ρ : C → Option (EventBehaviour S) → StatePolicy S X K) (hρ : IsEventGreedy G h r cellOf σ ρ)
    (cells : List C) (e : ℤ) (n : ℕ) (b : Option (EventBehaviour S)) (x : X)
    (hpos : ChainAlong (eventChain G r cellOf ρ) cells (CanAvoid (eventChain G r cellOf ρ)) n
      (b, x)) :
    ((goalsUpTo cells n).map fun g => eventValue G r cellOf (eventGreedy σ ρ) x (b, g) ^ e).sum
      ≤ eventRec G r cellOf ρ cells (fun y => y ^ e) n b x := by
  obtain ⟨h0, -, hcap⟩ := eventChain_facts G hG h r cellOf σ hσ ρ hρ
  simp only [← hcap]
  exact sum_le_chainRec_zpow _ h0 cells e n (b, x) hpos

/-- **Proposition 3 (d) for goals read event by event, count form**: with the exponent `-κ` the sum
over the goals is at most that of the greedy overseer, and this is at most the recursion.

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
* `ρ`: the plans
* `hρ`: the hypothesis that they are greedy
* `cells`: the cells that goals list
* `κ`: the natural exponent
* `n`: the number of counted events
* `b`: the memory of the automaton
* `x`: the state
* `hpos`: the hypothesis that along the next `n` events each listed cell is avoided with positive
  probability

The result is the pair of inequalities. -/
theorem eventProp3d_count (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (σ : StatePolicy S X K) (hσ : σ.IsPolicyAtDraws G)
    (ρ : C → Option (EventBehaviour S) → StatePolicy S X K) (hρ : IsEventGreedy G h r cellOf σ ρ)
    (cells : List C) (κ n : ℕ) (b : Option (EventBehaviour S)) (x : X)
    (hpos : ChainAlong (eventChain G r cellOf ρ) cells (CanAvoid (eventChain G r cellOf ρ)) n
      (b, x)) :
    ((goalsUpTo cells n).map fun g =>
        eventOptValue G h r cellOf (fun _ => σ) x (b, g) ^ (-(κ : ℤ))).sum
      ≤ ((goalsUpTo cells n).map fun g =>
          eventValue G r cellOf (eventGreedy σ ρ) x (b, g) ^ (-(κ : ℤ))).sum ∧
    ((goalsUpTo cells n).map fun g =>
        eventValue G r cellOf (eventGreedy σ ρ) x (b, g) ^ (-(κ : ℤ))).sum
      ≤ eventRec G r cellOf ρ cells (fun y => y ^ (-(κ : ℤ))) n b x := by
  obtain ⟨h0, -, hcap⟩ := eventChain_facts G hG h r cellOf σ hσ ρ hρ
  refine ⟨List.sum_le_sum fun g hg => ?_, eventProp3c G hG h r cellOf σ hσ ρ hρ cells _ n b x hpos⟩
  obtain ⟨hl, hc⟩ := (mem_goalsUpTo _ _ _).1 hg
  have h1 := chainCap_pos _ h0 cells g n (b, x) hc hl hpos
  rw [hcap] at h1
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (pow_pos h1 κ)
    (pow_le_pow_left₀ h1.le (eventProp3a G hG h r cellOf σ hσ ρ hρ x (b, g)) κ)

/-- **Proposition 3 (e) for goals read event by event**: the worst path is at most the smallest
capability of the greedy overseer, and this is at most the smallest optimal capability.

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
* `ρ`: the plans
* `hρ`: the hypothesis that they are greedy
* `cells`: the cells that goals list
* `n`: the number of counted events
* `b`: the memory of the automaton
* `x`: the state

The result is the pair of inequalities; no hypothesis `q > 0` is needed. -/
theorem eventProp3e (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (σ : StatePolicy S X K) (hσ : σ.IsPolicyAtDraws G)
    (ρ : C → Option (EventBehaviour S) → StatePolicy S X K) (hρ : IsEventGreedy G h r cellOf σ ρ)
    (cells : List C) (n : ℕ) (b : Option (EventBehaviour S)) (x : X) :
    eventWorst G r cellOf ρ cells n b x
        ≤ minD 1 ((goalsUpTo cells n).map fun g =>
          eventValue G r cellOf (eventGreedy σ ρ) x (b, g)) ∧
      minD 1 ((goalsUpTo cells n).map fun g => eventValue G r cellOf (eventGreedy σ ρ) x (b, g))
        ≤ minD 1 ((goalsUpTo cells n).map fun g =>
          eventOptValue G h r cellOf (fun _ => σ) x (b, g)) := by
  obtain ⟨h0, h1, hcap⟩ := eventChain_facts G hG h r cellOf σ hσ ρ hρ
  refine ⟨le_minD_of_forall _ _ _ (fun _ => (chainWorst_bounds _ h0 h1 cells n (b, x)).2)
    fun y hy => ?_, minD_map_mono _ _ _ _ fun g _ =>
      eventProp3a G hG h r cellOf σ hσ ρ hρ x (b, g)⟩
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy
  obtain ⟨hl, hc⟩ := (mem_goalsUpTo _ _ _).1 hg
  rw [← hcap]
  exact chainWorst_le _ h0 h1 cells g n (b, x) hc hl

end Parts

end Steerability

end SafeAgents
