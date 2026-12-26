import SafeAgents.Steer.EventLaw
import SafeAgents.Steer.EventChainPow

/-!
# The greedy overseer for goals read event by event (ruling 52; task 4.5)

Section 4 of the steerability note has an overseer who prevents only the next listed action.  For
goals read event by event the overseer's moves inside an event can change both the robot's behaviour
in this event and the state in which it ends.  So the greedy overseer has a plan for each cell, for
the whole event in which the cell is tested (and for an event in progress before it), and passes to
the next cell when the event ends.

* `IsEventGreedy`: the plans that maximise the probability to avoid their cell; they exist
  (`exists_isEventGreedy`, and `exists_isEventGreedy_informed` for plans that read the overseer's
  information).
* `eventGreedy`: the family of policies that carries the plans out.
* `eventChain`: the law of the state in which the event ends, on the event that its cell is avoided;
  the capabilities of the greedy overseer are those of this chain (`chainCap_eventChain`), and its
  mass is the note's `q` (`eventChain_mass`).
* `chainAlong_canAvoid_none`, `chainAlong_canAvoid_some`: on layered forms the note's hypothesis
  `q > 0` is needed only at the states in which an event starts.

`SafeAgents/Steer/EventProp3.lean` draws the consequences.
-/

namespace SafeAgents

namespace Steerability

open EventGameForm

variable {S : GameSig} {X K D C : Type}

/-- **the family of policies of a greedy overseer**: at a goal that begins with `c` the plan for
`c`, and the given policy once the goal is finished.

* `S`, `X`, `K`, `C`: the signature, the states, the scalars and the cells
* `σ`: the state policy that is followed after the last cell
* `ρ`: for each cell the plan for avoiding it; the plan reads whether the event in progress is
  counted and which moves the robot has made in it
* `q`: the state of the automaton of events

The result is the state policy at `q`. -/
def eventGreedy (σ : StatePolicy S X K) (ρ : C → Option (EventBehaviour S) → StatePolicy S X K)
    (q : EventState S C) : StatePolicy S X K :=
  match q.2 with
  | [] => σ
  | c :: _ => ρ c q.1

variable [DecidableEq C]

/-- **greedy plans**: for each cell a plan of the overseer that maximises the probability that the
robot's behaviour in the next counted event avoids the cell, whatever the goal lists after it.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Semiring K]`, `[LinearOrder K]`: the arithmetic and the order of the scalars
* `G`: the game form
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `σ`: the state policy of the other movers
* `ρ`: for each cell the plan, which reads whether the event in progress is counted and which moves
  the robot has made in it

The result is a proposition with the three fields below. -/
structure IsEventGreedy [Semiring K] [LinearOrder K] (G : EventGameForm S X K D) (h r : S.M)
    (cellOf : EventBehaviour S → C) (σ : StatePolicy S X K)
    (ρ : C → Option (EventBehaviour S) → StatePolicy S X K) : Prop where
  /-- the plans consist of policies at the draws -/
  policy : ∀ c b, (ρ c b).IsPolicyAtDraws G
  /-- the plans fix only the overseer's moves -/
  others : ∀ c b e, S.owner e ≠ h → ρ c b e = σ e
  /-- the plan for a cell maximises the probability of avoiding it in the next counted event -/
  best : ∀ c b x, eventValue G r cellOf (fun q => ρ c q.1) x (b, [c])
    = eventOptValue G h r cellOf (fun _ => σ) x (b, [c])

/-- the finished goal has the value 1.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Semiring K]`: the arithmetic of the scalars
* `G`: the game form
* `hG`: the rank law of `G`
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `τ`: the family of state policies
* `hτ`: the hypothesis that every `τ q` charges menu actions only
* `x`: the state
* `b`: the memory of the automaton

The result is the equation. -/
theorem eventValue_nil [Semiring K] (G : EventGameForm S X K D) (hG : G.RankLaw) (r : S.M)
    (cellOf : EventBehaviour S → C) (τ : EventState S C → StatePolicy S X K)
    (hτ : ∀ q, (τ q).OnMenu G) (x : X) (b : Option (EventBehaviour S)) :
    eventValue G r cellOf τ x (b, []) = 1 := by
  rw [eventValue_eq G hG r cellOf τ hτ x (b, [])]
  rfl

/-- the probability to avoid one cell depends only on the plan for this cell.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Semiring K]`: the arithmetic of the scalars
* `G`: the game form
* `hG`: the rank law of `G`
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `τ`, `τ'`: the two families of state policies
* `hτ`, `hτ'`: the hypotheses that they charge menu actions only
* `c`: the cell
* `h`: the hypothesis that the families agree while the goal is `[c]`
* `b`: the memory of the automaton
* `x`: the state

The result is the equation of the two values of the goal `[c]`. -/
theorem eventValue_single_congr [Semiring K] (G : EventGameForm S X K D) (hG : G.RankLaw)
    (r : S.M) (cellOf : EventBehaviour S → C) (τ τ' : EventState S C → StatePolicy S X K)
    (hτ : ∀ q, (τ q).OnMenu G) (hτ' : ∀ q, (τ' q).OnMenu G) (c : C)
    (h : ∀ b, τ (b, [c]) = τ' (b, [c])) (b : Option (EventBehaviour S)) (x : X) :
    eventValue G r cellOf τ x (b, [c]) = eventValue G r cellOf τ' x (b, [c]) := by
  have hsome : ∀ b x, eventValue G r cellOf τ x (some b, [c])
      = eventValue G r cellOf τ' x (some b, [c]) := by
    intro b x
    rw [eventValue_some_eq G hG r cellOf τ hτ c [] _ b x le_rfl,
      eventValue_some_eq G hG r cellOf τ' hτ' c [] _ b x le_rfl]
    simp only [h, eventValue_nil G hG r cellOf τ hτ, eventValue_nil G hG r cellOf τ' hτ']
  cases b with
  | some b => exact hsome b x
  | none =>
    rw [eventValue_none_eq G hG r cellOf τ hτ c [] _ [] x le_rfl,
      eventValue_none_eq G hG r cellOf τ' hτ' c [] _ [] x le_rfl]
    simp only [h, hsome]

section Exists

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]

/-- **greedy plans exist**: plans that read the state.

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

The result is the existence of greedy plans `ρ`. -/
theorem exists_isEventGreedy (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (σ : StatePolicy S X K) (hσ : σ.IsPolicyAtDraws G) :
    ∃ ρ, IsEventGreedy G h r cellOf σ ρ := by
  obtain ⟨τ', h1, h2, h3⟩ := eventOptValue_attained_state G hG h r cellOf (fun _ => σ) fun _ => hσ
  refine ⟨fun c b => τ' (b, [c]), fun c b => h1 _, fun c b e he => h2 _ e he, fun c b x => ?_⟩
  rw [← h3]
  exact eventValue_single_congr G hG.rank_lt r cellOf _ τ' (fun q => (h1 _).onMenu)
    (fun q => (h1 q).onMenu) c (fun _ => rfl) b x

/-- **greedy plans that read the overseer's information exist**, if this information determines the
overseer's pre-event state at its moves.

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
* `hinj`: the hypothesis that the information of `h` determines its pre-event state at its moves

The result is the existence of greedy plans `ρ`, each of which reads the overseer's information, the
memory of the automaton and the cell. -/
theorem exists_isEventGreedy_informed (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (σ : StatePolicy S X K) (hσ : σ.IsPolicyAtDraws G)
    (hinj : ∀ x x' p p', (G.pre x).Charges p → (G.pre x').Charges p' → S.owner p.1 = h →
      S.owner p'.1 = h → G.info h p.2 = G.info h p'.2 → p.2 = p'.2) :
    ∃ ρ, IsEventGreedy G h r cellOf σ ρ ∧
      ∀ c b, (ρ c b).ReadsInfo G fun i => decide (i = h) := by
  obtain ⟨τ', h1, h2, h3, h4⟩ := eventCapOpt_attained G hG h r cellOf (fun _ => σ) (fun _ => hσ)
    hinj
  refine ⟨fun c b => τ' (b, [c]), ⟨fun c b => h1 _, fun c b e he => h3 _ e he, fun c b x => ?_⟩,
    fun c b => h2 _⟩
  rw [← h4]
  exact eventValue_single_congr G hG.rank_lt r cellOf _ τ' (fun q => (h1 _).onMenu)
    (fun q => (h1 q).onMenu) c (fun _ => rfl) b x

end Exists

/-! ### The chain of events under greedy plans -/

/-- the last move of a history is a move of the form.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `[Zero K]`: the zero weight
* `G`: the game form
* `ev`: the moves before the last one
* `m`: the last move
* `x`: the start state

The unnamed hypothesis says that the moves are a history.  The result is that `m` is a move of
`G`. -/
theorem isMove_of_isHistory [Zero K] (G : EventGameForm S X K D) :
    ∀ (ev : List (Move S X)) (m : Move S X) (x : X), G.IsHistory x (ev ++ [m]) → G.IsMove m
  | [], _, _, h => h.2.1
  | _ :: ev, m, _, h => isMove_of_isHistory G ev m _ h.2.2

/-- the law of the state in which a counted event ends, on the event that the behaviour avoids a
cell, under the plan for this cell.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Semiring K]`: the arithmetic of the scalars
* `G`: the game form
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `ρ`: the plans
* `b`: the behaviour made so far in the event
* `x`: the state
* `c`: the cell

The result is a list of weighted points; each point is the start of the next counted event. -/
def avoidLaw [Semiring K] (G : EventGameForm S X K D) (r : S.M) (cellOf : EventBehaviour S → C)
    (ρ : C → Option (EventBehaviour S) → StatePolicy S X K) (b : EventBehaviour S) (x : X) (c : C) :
    FinDist K (Option (EventBehaviour S) × X) :=
  ((eventRest G r (fun b => ρ c (some b)) (G.rank x) b x).filter fun p =>
    !decide (cellOf p.1 = c)).map fun p => (some [], p.2)

/-- **the chain of events under greedy plans**: the law of the start of the event after the next
counted event, on the event that the behaviour in the next counted event avoids a cell.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Semiring K]`: the arithmetic of the scalars
* `G`: the game form
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `ρ`: the plans
* `s`: the memory of the automaton and the state; the memory `none` says that the event in progress
  is not counted
* `c`: the cell

The result is a list of weighted points of the same kind as `s`. -/
def eventChain [Semiring K] (G : EventGameForm S X K D) (r : S.M) (cellOf : EventBehaviour S → C)
    (ρ : C → Option (EventBehaviour S) → StatePolicy S X K) (s : Option (EventBehaviour S) × X)
    (c : C) : FinDist K (Option (EventBehaviour S) × X) :=
  match s.1 with
  | some b => avoidLaw G r cellOf ρ b s.2 c
  | none => (eventRest G r (fun _ => ρ c none) (G.rank s.2) [] s.2).bind fun p =>
      avoidLaw G r cellOf ρ [] p.2 c

/-- **the capabilities of the greedy overseer are those of the chain of events.**

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Semiring K]`: the arithmetic of the scalars
* `G`: the game form
* `hG`: the rank law of `G`
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `σ`: the state policy that is followed after the last cell
* `hσ`: the hypothesis that it charges menu actions only
* `ρ`: the plans
* `hρ`: the hypothesis that they charge menu actions only
* `g`: the goal
* `b`: the memory of the automaton
* `x`: the state

The result is the equation of the capability in the chain with the value of the family `eventGreedy
σ ρ`. -/
theorem chainCap_eventChain [Semiring K] (G : EventGameForm S X K D) (hG : G.RankLaw) (r : S.M)
    (cellOf : EventBehaviour S → C) (σ : StatePolicy S X K) (hσ : σ.OnMenu G)
    (ρ : C → Option (EventBehaviour S) → StatePolicy S X K) (hρ : ∀ c b, (ρ c b).OnMenu G) :
    ∀ (g : List C) (b : Option (EventBehaviour S)) (x : X),
      chainCap (eventChain G r cellOf ρ) g (b, x)
        = eventValue G r cellOf (eventGreedy σ ρ) x (b, g) := by
  have hτ : ∀ q, (eventGreedy σ ρ q).OnMenu G := by
    rintro ⟨b, _ | ⟨c, g⟩⟩
    · exact hσ
    · exact hρ c b
  intro g
  induction g with
  | nil => exact fun b x => (eventValue_nil G hG r cellOf _ hτ x b).symm
  | cons c g ih =>
    have hsome : ∀ b x, (avoidLaw G r cellOf ρ b x c).expect (chainCap (eventChain G r cellOf ρ) g)
        = eventValue G r cellOf (eventGreedy σ ρ) x (some b, c :: g) := by
      intro b x
      rw [eventValue_some_eq G hG r cellOf _ hτ c g _ b x le_rfl, avoidLaw, FinDist.expect_map,
        expect_filter_eq]
      refine expect_congr_of_charges _ _ _ fun p _ => ?_
      by_cases hp : cellOf p.1 = c
      · simp [hp]
      · simp [hp, ih]
    intro b x
    cases b with
    | some b => exact hsome b x
    | none =>
      rw [eventValue_none_eq G hG r cellOf _ hτ c g _ [] x le_rfl, chainCap, eventChain,
        FinDist.expect_bind]
      exact expect_congr_of_charges _ _ _ fun p _ => hsome [] p.2

section Greedy

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]

/-- the laws of the chain of events have no negative weights.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the scalars form an
  ordered field, and laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `ρ`: the plans
* `hρ`: the hypothesis that they consist of policies at the draws of `G`
* `s`: the memory of the automaton and the state
* `c`: the cell

The result is that the weights are not negative. -/
theorem eventChain_nonNeg (G : EventGameForm S X K D) (hG : G.WF) (r : S.M)
    (cellOf : EventBehaviour S → C) (ρ : C → Option (EventBehaviour S) → StatePolicy S X K)
    (hρ : ∀ c b, (ρ c b).IsPolicyAtDraws G) (s : Option (EventBehaviour S) × X) (c : C) :
    (eventChain G r cellOf ρ s c).NonNeg := by
  have havoid : ∀ b x, (avoidLaw G r cellOf ρ b x c).NonNeg := by
    intro b x p hp
    simp only [avoidLaw, FinDist.map, FinDist.filter, List.mem_map, List.mem_filter] at hp
    obtain ⟨p', ⟨hp', -⟩, rfl⟩ := hp
    exact eventRest_nonNeg G hG r _ (fun b => hρ c (some b)) _ b x p' hp'
  obtain ⟨b, x⟩ := s
  cases b with
  | some b => exact havoid b x
  | none =>
    exact nonNeg_bind (eventRest_nonNeg G hG r _ (fun _ => hρ c none) _ [] x) fun p =>
      havoid [] p.2

omit [IsStrictOrderedRing K] in
/-- **the mass of the chain is the note's `q`**: the largest probability with which the overseer can
make the robot's behaviour in the next counted event avoid the cell.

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
* `b`: the memory of the automaton
* `x`: the state
* `c`: the cell

The result is the equation. -/
theorem eventChain_mass (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (σ : StatePolicy S X K) (hσ : σ.IsPolicyAtDraws G)
    (ρ : C → Option (EventBehaviour S) → StatePolicy S X K) (hρ : IsEventGreedy G h r cellOf σ ρ)
    (b : Option (EventBehaviour S)) (x : X) (c : C) :
    (eventChain G r cellOf ρ (b, x) c).mass
      = eventOptValue G h r cellOf (fun _ => σ) x (b, [c]) := by
  have h1 := chainCap_eventChain G hG.rank_lt r cellOf σ hσ.onMenu ρ
    (fun c b => (hρ.policy c b).onMenu) [c] b x
  have h2 : (eventChain G r cellOf ρ (b, x) c).mass
      = chainCap (eventChain G r cellOf ρ) [c] (b, x) := by
    rw [FinDist.mass_eq_expect]
    rfl
  rw [h2, h1, ← hρ.best c b x]
  refine eventValue_single_congr G hG.rank_lt r cellOf _ _ ?_
    (fun q => (hρ.policy c q.1).onMenu) c (fun _ => rfl) b x
  rintro ⟨b, _ | ⟨c, g⟩⟩
  · exact hσ.onMenu
  · exact (hρ.policy c b).onMenu

/-- an event can start only with positive probability of avoiding each listed cell; then the same
holds in the event before it.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the scalars form an
  ordered field, and laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `L`: the layer function, the number of events to the end
* `hL`: the hypothesis that `G` is layered by `L`
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `σ`: the state policy of the other movers
* `hσ`: the hypothesis that it is a policy at the draws of `G`
* `c`: the cell
* `hq`: the hypothesis that at every state in which an event ends and another one starts, the
  overseer can avoid `c` in the starting event with positive probability
* `x`: the state, at which at least two events are to come, the one in progress included

The result: from `x`, with the event in progress not counted, the overseer can avoid `c` in the next
event with positive probability. -/
theorem eventOptValue_none_pos (G : EventGameForm S X K D) (hG : G.WF) (L : X → ℕ)
    (hL : Layered G L) (h r : S.M) (cellOf : EventBehaviour S → C) (σ : StatePolicy S X K)
    (hσ : σ.IsPolicyAtDraws G) (c : C)
    (hq : ∀ m, G.IsMove m → G.wp m.e m.y = true → 0 < L m.dst →
      0 < eventOptValue G h r cellOf (fun _ => σ) m.dst (some [], [c])) :
    ∀ x, 2 ≤ L x → 0 < eventOptValue G h r cellOf (fun _ => σ) x (none, [c]) := by
  intro x
  induction hn : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  intro hx
  have ht : G.isTerminal x = false := by
    cases ht : G.isTerminal x with
    | false => rfl
    | true => have := (hL.2 x).1 ht; omega
  rw [eventOptValue_eq G hG h r cellOf (fun _ => σ) (fun _ => hσ.onMenu) x (none, [c])]
  simp only [eventAcc, List.isEmpty_cons, Bool.false_eq_true, ite_false, eventNext,
    Option.elim_some]
  refine lt_of_lt_of_le ?_ (moveLaw_le_moveOpt G hG _ hσ (fun _ _ _ => rfl) _)
  refine expect_pos_of_isProb _ (G.moveLaw_isProb hG hσ ht) _ fun m hm => ?_
  obtain ⟨hs, hmv, -⟩ := G.moveLaw_charges hσ.onMenu hm
  have hr := hG.rank_lt m hmv
  have hl := hL.1 m hmv
  rw [hs] at hr hl
  cases hw : G.wp m.e m.y with
  | true =>
    simp only [hw, ite_true] at hl ⊢
    exact hq m hmv hw (by omega)
  | false =>
    simp only [hw, Bool.false_eq_true, ite_false] at hl ⊢
    exact ih _ (by omega) m.dst rfl (by omega)

omit [IsStrictOrderedRing K] in
/-- **the note's hypothesis `q > 0`, along the chain of events from a counted event**: on a layered
form it is enough that it holds in each event that can start.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Field K]`, `[LinearOrder K]`, `[WaitWF D]`: the scalars form a field with a linear order, and
  laws of waiting times have a well-formedness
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
* `hq`: the hypothesis that at every state in which an event ends and another one starts, the
  overseer can avoid each listed cell in the starting event with positive probability
* `x`: the state
* `hx`: the same hypothesis at `x` itself
* `n`: the number of events
* `hn`: the hypothesis that at least `n` events are to come at `x`

The result is the condition along the next `n` events from `x`, the first of them counted. -/
theorem chainAlong_canAvoid_some (G : EventGameForm S X K D) (hG : G.WF) (L : X → ℕ)
    (hL : Layered G L) (h r : S.M) (cellOf : EventBehaviour S → C) (σ : StatePolicy S X K)
    (hσ : σ.IsPolicyAtDraws G) (ρ : C → Option (EventBehaviour S) → StatePolicy S X K)
    (hρ : IsEventGreedy G h r cellOf σ ρ) (cells : List C)
    (hq : ∀ m, G.IsMove m → G.wp m.e m.y = true → 0 < L m.dst → ∀ c ∈ cells,
      0 < eventOptValue G h r cellOf (fun _ => σ) m.dst (some [], [c])) (x : X)
    (hx : 0 < L x → ∀ c ∈ cells, 0 < eventOptValue G h r cellOf (fun _ => σ) x (some [], [c]))
    (n : ℕ) (hn : n ≤ L x) :
    ChainAlong (eventChain G r cellOf ρ) cells (CanAvoid (eventChain G r cellOf ρ)) n
      (some [], x) := by
  refine ChainAlong.of_invariant (fun n s => ∃ x, s = (some [], x) ∧ n ≤ L x ∧
    (0 < L x → ∀ c ∈ cells, 0 < eventOptValue G h r cellOf (fun _ => σ) x (some [], [c])))
    ?_ n _ ⟨x, rfl, hn, hx⟩
  rintro n _ ⟨x, rfl, hn, hx⟩ c hc
  refine ⟨?_, fun s' hs' => ?_⟩
  · rw [CanAvoid, eventChain_mass G hG h r cellOf σ hσ ρ hρ (some []) x c]
    exact hx (by omega) c hc
  · obtain ⟨p, hp, rfl⟩ := FinDist.charges_map_iff.1 hs'
    obtain ⟨w, hw, hw0⟩ := hp
    simp only [FinDist.filter, List.mem_filter] at hw
    obtain ⟨ev, m, h1, h2, h3, h4⟩ := eventRest_sound G r _ (fun b => (hρ.policy c (some b)).onMenu)
      _ [] x p ⟨w, hw.1, hw0⟩
    have hl := layered_event hL h3 ev x h1 h2
    have hm : G.IsMove m := isMove_of_isHistory G ev m x h1
    refine ⟨p.2, rfl, ?_, ?_⟩
    · rw [h4]
      simp only
      omega
    · rw [h4]
      exact hq m hm h3

/-- **the note's hypothesis `q > 0`, along the chain of events, with the event in progress not
counted.**

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the scalars form an
  ordered field, and laws of waiting times have a well-formedness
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
* `hq`: the hypothesis that at every state in which an event ends and another one starts, the
  overseer can avoid each listed cell in the starting event with positive probability
* `x`: the state
* `n`: the number of events
* `hn`: the hypothesis that at least `n` events are to come after the event in progress at `x`

The result is the condition along the next `n` events after the event in progress. -/
theorem chainAlong_canAvoid_none (G : EventGameForm S X K D) (hG : G.WF) (L : X → ℕ)
    (hL : Layered G L) (h r : S.M) (cellOf : EventBehaviour S → C) (σ : StatePolicy S X K)
    (hσ : σ.IsPolicyAtDraws G) (ρ : C → Option (EventBehaviour S) → StatePolicy S X K)
    (hρ : IsEventGreedy G h r cellOf σ ρ) (cells : List C)
    (hq : ∀ m, G.IsMove m → G.wp m.e m.y = true → 0 < L m.dst → ∀ c ∈ cells,
      0 < eventOptValue G h r cellOf (fun _ => σ) m.dst (some [], [c])) (x : X) (n : ℕ)
    (hn : n = 0 ∨ n + 1 ≤ L x) :
    ChainAlong (eventChain G r cellOf ρ) cells (CanAvoid (eventChain G r cellOf ρ)) n
      (none, x) := by
  cases n with
  | zero => trivial
  | succ n =>
    have hn' : n + 1 + 1 ≤ L x := by omega
    intro c hc
    refine ⟨?_, fun s' hs' => ?_⟩
    · rw [CanAvoid, eventChain_mass G hG h r cellOf σ hσ ρ hρ none x c]
      exact eventOptValue_none_pos G hG L hL h r cellOf σ hσ c
        (fun m hm hw hl => hq m hm hw hl c hc) x (by omega)
    · obtain ⟨p, hp, hs''⟩ := FinDist.Charges.of_bind hs'
      obtain ⟨ev, m, h1, h2, h3, h4⟩ := eventRest_sound G r _ (fun _ => (hρ.policy c none).onMenu)
        _ [] x p hp
      have hl := layered_event hL h3 ev x h1 h2
      have hm : G.IsMove m := isMove_of_isHistory G ev m x h1
      have hstart := chainAlong_canAvoid_some G hG L hL h r cellOf σ hσ ρ hρ cells hq m.dst
        (hq m hm h3) (n + 1) (by omega)
      rw [h4] at hs''
      exact (hstart c hc).2 s' hs''

end Greedy

end Steerability

end SafeAgents
