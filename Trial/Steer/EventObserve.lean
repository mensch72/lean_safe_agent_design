import Trial.Steer.EventEx

/-!
# Trial: what the overseer has to observe for goals read event by event (ruling 52, D11; task 4.5)

The optimum `eventCapOpt` ranges over overseers who may use the state of the automaton: the robot's
moves made so far in the event in progress and the number of events completed so far.  Decision D11
asks for optima over the policies that read the overseer's information.

* `ObservesEvents`: at the overseer's moves its information determines its pre-event state and this
  memory, along all histories from the start.
* `eventCapOpt_attained_by_info`: then one state policy that reads only the overseer's information
  attains the optimum, and `eventCapOpt_isGreatest`: the optimal capability is the largest
  probability, over these policies, that the goal is met.
* `EventEx.AttainedByState` states the same for an overseer who only observes every state, and
  `EventEx.not_attainedByState` refutes it.  In the example the robot makes two moves in one event,
  the state forgets the first, and the overseer moves between them: with memory it can keep the two
  moves from being equal with certainty (`EventEx.blind_optimum`), and without memory only with
  probability 1/2, whatever it does (`EventEx.blind_value`).
-/

namespace SafeAgents

namespace Steerability

open EventGameForm

variable {S : GameSig} {X K D C : Type}

/-- **what a goal read event by event needs to remember of a history**: the robot's moves made so
far in the event in progress, if this event is counted, and the number of counted events that have
ended.

* `S`: the signature of the game form

The result is a type. -/
abbrev EventMemory (S : GameSig) : Type := Option (EventBehaviour S) × ℕ

/-- one move updates the memory.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `G`: the game form
* `r`: the robot
* `u`: the memory before the move
* `m`: the move

The result is the memory after the move. -/
def memNext (G : EventGameForm S X K D) (r : S.M) (u : EventMemory S) (m : Move S X) :
    EventMemory S :=
  match u.1 with
  | none => (if G.wp m.e m.y then some [] else none, u.2)
  | some b => if G.wp m.e m.y then (some [], u.2 + 1) else (some (b ++ robotPart r [m]), u.2)

/-- the memory of a history.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `G`: the game form
* `r`: the robot
* `h`: the moves

The result is the memory after these moves; at the start the event in progress is not counted. -/
def eventMemory (G : EventGameForm S X K D) (r : S.M) (h : List (Move S X)) : EventMemory S :=
  h.foldl (memNext G r) (none, 0)

/-- **the overseer observes what goals read event by event need**: at its moves its information
determines its pre-event state and the memory, along all histories from the start.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `[Zero K]`: the zero weight
* `G`: the game form
* `h`: the overseer
* `r`: the robot
* `x₀`: the start state

The result is a proposition: two histories from `x₀` with the same event type and the same
information of `h` at the next draw have the same pre-event state and the same memory. -/
def ObservesEvents [Zero K] (G : EventGameForm S X K D) (h r : S.M) (x₀ : X) : Prop :=
  ∀ h₁ h₂ p₁ p₂, G.IsHistory x₀ h₁ → G.IsHistory x₀ h₂ →
    (G.pre (endState x₀ h₁)).Charges p₁ → (G.pre (endState x₀ h₂)).Charges p₂ →
      S.owner p₁.1 = h → p₁.1 = p₂.1 → G.info h p₁.2 = G.info h p₂.2 →
        p₁.2 = p₂.2 ∧ eventMemory G r h₁ = eventMemory G r h₂

/-- a history followed by a move is a history.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `[Zero K]`: the zero weight
* `G`: the game form
* `m`: the move
* `hm`: the hypothesis that it is a move of `G`
* `h`: the history
* `x`: its start

The unnamed hypotheses say that `h` is a history from `x` and that `m` starts where `h` ends.  The
result: `h ++ [m]` is a history from `x` that ends in the landing state of `m`. -/
theorem history_append_move [Zero K] (G : EventGameForm S X K D) (m : Move S X) (hm : G.IsMove m) :
    ∀ (h : List (Move S X)) (x : X), G.IsHistory x h → m.src = endState x h →
      G.IsHistory x (h ++ [m]) ∧ endState x (h ++ [m]) = m.dst
  | [], _, _, hs => ⟨⟨hs, hm, trivial⟩, rfl⟩
  | m' :: h, x, hh, hs => by
      rw [endState_cons] at hs
      obtain ⟨h1, h2⟩ := history_append_move G m hm h m'.dst hh.2.2 hs
      exact ⟨⟨hh.1, hh.2.1, h1⟩, by rw [List.cons_append, endState_cons, h2]⟩

variable [DecidableEq C]

/-- the state of the automaton is a function of the memory, as long as the goal is not lost.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `C`, `[DecidableEq C]`: the cells of behaviours, which are compared
* `G`: the game form
* `r`: the robot
* `cellOf`: the cell of each behaviour in an event
* `g`: the goal
* `u`: the memory
* `m`: the move

The result: from the automaton state that belongs to `u` the move `m` loses the goal or leads to the
automaton state that belongs to the next memory. -/
theorem eventNext_memory (G : EventGameForm S X K D) (r : S.M) (cellOf : EventBehaviour S → C)
    (g : List C) (u : EventMemory S) (m : Move S X) :
    eventNext G r cellOf (u.1, g.drop u.2) m = none ∨
      eventNext G r cellOf (u.1, g.drop u.2) m
        = some ((memNext G r u m).1, g.drop (memNext G r u m).2) := by
  obtain ⟨b, k⟩ := u
  cases b with
  | none => exact Or.inr rfl
  | some b =>
    cases hw : G.wp m.e m.y with
    | false => right; simp [eventNext, memNext, hw]
    | true =>
      have hdrop : g.drop (k + 1) = (g.drop k).tail := by
        rw [← List.drop_drop, List.drop_one]
      cases hd : g.drop k with
      | nil => right; simp [eventNext, memNext, hw, hdrop, hd]
      | cons c cs =>
        by_cases hc : cellOf (b ++ robotPart r [m]) = c
        · left; simp [eventNext, hw, hc]
        · right; simp [eventNext, memNext, hw, hdrop, hd, hc]

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]

/-- **the optimum is attained by one state policy that reads only the overseer's information**, if
this information determines the overseer's pre-event state, the number of events completed so far
and the robot's moves in the event in progress.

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
* `x₀`: the start state
* `hobs`: the hypothesis on the overseer's information
* `g`: the goal

The result is a policy at the draws that reads the information of `h` at the moves of `h`, agrees
with `σ` at the other moves, and gives the goal the optimal capability at `x₀`. -/
theorem eventCapOpt_attained_by_info (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (σ : StatePolicy S X K) (hσ : σ.IsPolicyAtDraws G) (x₀ : X)
    (hobs : ObservesEvents G h r x₀) (g : List C) :
    ∃ σ' : StatePolicy S X K, σ'.IsPolicyAtDraws G ∧
      σ'.ReadsInfo G (fun i => decide (i = h)) ∧ (∀ e, S.owner e ≠ h → σ' e = σ e) ∧
        eventCap G r cellOf (fun _ => σ') g x₀ = eventCapOpt G h r cellOf (fun _ => σ) g x₀ := by
  classical
  obtain ⟨τ', h1, h2, h3⟩ := eventOptValue_attained_state G hG h r cellOf (fun _ => σ) fun _ => hσ
  -- the histories with a given event type and information at the next draw
  obtain ⟨R, hR⟩ : ∃ R : S.E → S.B → List (Move S X) × (S.E × X) → Prop, ∀ e β t, R e β t ↔
      G.IsHistory x₀ t.1 ∧ (G.pre (endState x₀ t.1)).Charges t.2 ∧ t.2.1 = e ∧
        G.info h t.2.2 = β := ⟨_, fun _ _ _ => Iff.rfl⟩
  -- the law at each event type and information of the overseer
  obtain ⟨F, hF1, hF2⟩ : ∃ F : S.E → S.B → FinDist K S.A,
      (∀ e β, (∃ t, R e β t) → ∃ t, R e β t ∧
        F e β = τ' ((eventMemory G r t.1).1, g.drop (eventMemory G r t.1).2) e t.2.2) ∧
      ∀ e β, (¬ ∃ t, R e β t) → (S.menu e β ≠ [] → (F e β).IsProb) ∧
        ∀ a, (F e β).Charges a → a ∈ S.menu e β := by
    refine ⟨fun e β => if hex : ∃ t, R e β t then
        τ' ((eventMemory G r hex.choose.1).1, g.drop (eventMemory G r hex.choose.1).2) e
          hex.choose.2.2
      else match S.menu e β with
        | [] => FinDist.zero
        | a :: _ => FinDist.pure a, fun e β hex => ⟨hex.choose, hex.choose_spec, ?_⟩,
      fun e β hex => ?_⟩
    · simp only [hex, dite_true]
    · simp only [hex, dite_false]
      cases S.menu e β with
      | nil =>
        refine ⟨fun h => absurd rfl h, fun a ha => ?_⟩
        obtain ⟨w, hw, -⟩ := ha
        simp [FinDist.zero] at hw
      | cons a l =>
        refine ⟨fun _ => FinDist.isProb_pure a, fun a' ha => ?_⟩
        rw [FinDist.Charges.of_pure ha]
        exact List.mem_cons_self
  -- the policy
  obtain ⟨σ', hσ1, hσ2⟩ : ∃ σ' : StatePolicy S X K,
      (∀ e y, S.owner e = h → σ' e y = F e (G.info h y)) ∧ ∀ e, S.owner e ≠ h → σ' e = σ e :=
    ⟨fun e y => if S.owner e = h then F e (G.info h y) else σ e y, fun e y he => by simp [he],
      fun e he => by funext y; simp [he]⟩
  have hmenu : ∀ e y, S.owner e = h → G.menuAt e y = S.menu e (G.info h y) := by
    rintro e y rfl
    rfl
  have hpol : σ'.IsPolicyAtDraws G := by
    constructor
    · intro e y a ha
      by_cases he : S.owner e = h
      · rw [hσ1 e y he] at ha
        rw [hmenu e y he]
        by_cases hex : ∃ t, R e (G.info h y) t
        · obtain ⟨t, ht, hFt⟩ := hF1 e _ hex
          rw [hFt] at ha
          have := (h1 _).onMenu e t.2.2 a ha
          rwa [hmenu e _ he, ((hR _ _ _).1 ht).2.2.2] at this
        · exact (hF2 e _ hex).2 a ha
      · rw [hσ2 e he] at ha
        exact hσ.onMenu e y a ha
    · intro x p hp hne
      by_cases he : S.owner p.1 = h
      · rw [hσ1 p.1 p.2 he]
        rw [hmenu p.1 p.2 he] at hne
        by_cases hex : ∃ t, R p.1 (G.info h p.2) t
        · obtain ⟨t, ht, hFt⟩ := hF1 p.1 _ hex
          obtain ⟨-, ht2, ht3, ht4⟩ := (hR _ _ _).1 ht
          rw [hFt, ← ht3]
          refine (h1 _).prob _ t.2 ht2 ?_
          rw [ht3, hmenu p.1 _ he, ht4]
          exact hne
        · exact (hF2 p.1 _ hex).1 hne
      · rw [hσ2 p.1 he]
        exact hσ.prob x p hp hne
  -- the policy plays the attaining family along every history
  have hkey : ∀ (h₁ : List (Move S X)) p, G.IsHistory x₀ h₁ →
      (G.pre (endState x₀ h₁)).Charges p →
        σ' p.1 p.2 = τ' ((eventMemory G r h₁).1, g.drop (eventMemory G r h₁).2) p.1 p.2 := by
    intro h₁ p hh hp
    by_cases he : S.owner p.1 = h
    · obtain ⟨t, ht, hFt⟩ := hF1 p.1 (G.info h p.2)
        ⟨(h₁, p), (hR _ _ _).2 ⟨hh, hp, rfl, rfl⟩⟩
      obtain ⟨ht1, ht2, ht3, ht4⟩ := (hR _ _ _).1 ht
      obtain ⟨h4, h5⟩ := hobs h₁ t.1 p t.2 hh ht1 hp ht2 he ht3.symm ht4.symm
      rw [hσ1 p.1 p.2 he, hFt, ← h4, ← h5]
    · rw [hσ2 p.1 he, h2 _ p.1 he]
  -- so the values agree along every history
  have hval : ∀ n (h₁ : List (Move S X)), G.IsHistory x₀ h₁ → G.rank (endState x₀ h₁) = n →
      eventValue G r cellOf (fun _ => σ') (endState x₀ h₁)
          ((eventMemory G r h₁).1, g.drop (eventMemory G r h₁).2)
        = eventValue G r cellOf τ' (endState x₀ h₁)
          ((eventMemory G r h₁).1, g.drop (eventMemory G r h₁).2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro h₁ hh hn
    rw [eventValue_eq G hG.rank_lt r cellOf (fun _ => σ') (fun _ => hpol.onMenu),
      eventValue_eq G hG.rank_lt r cellOf τ' fun q => (h1 q).onMenu]
    split_ifs with hq
    · rfl
    rw [← moveOpt_false G, ← moveOpt_false G]
    refine moveOpt_congr G _ hpol.onMenu (fun p hp _ => hkey h₁ p hh hp) fun m hm hs => ?_
    rcases eventNext_memory G r cellOf g (eventMemory G r h₁) m with h4 | h4
    · rw [h4]
      rfl
    · obtain ⟨h5, h6⟩ := history_append_move G m hm h₁ x₀ hh hs
      have hr := hG.rank_lt m hm
      rw [hs] at hr
      have h7 : eventMemory G r (h₁ ++ [m]) = memNext G r (eventMemory G r h₁) m := by
        rw [eventMemory, List.foldl_append]
        rfl
      rw [h4, ← h7]
      have := ih _ (by rw [← hn]; exact hr) (h₁ ++ [m]) h5 (by rw [h6])
      rw [h6] at this
      exact this
  refine ⟨σ', hpol, ?_, hσ2, ?_⟩
  · intro e he y y' hy
    have he' : S.owner e = h := of_decide_eq_true he
    rw [hσ1 e y he', hσ1 e y' he', hy h (decide_eq_true rfl)]
  · exact (hval _ [] trivial rfl).trans (congrFun (congrFun h3 x₀) (none, g))

/-- **the optimal capability is the largest probability that the goal is met**, over the overseer's
policies that read its information, if this information determines the overseer's pre-event state,
the number of events completed so far and the robot's moves in the event in progress.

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
* `x₀`: the start state
* `hobs`: the hypothesis on the overseer's information
* `g`: the goal

The result: `eventCapOpt … g x₀` is the greatest element of the set of the masses of the histories
that meet the goal, under the law of the path of the policies `σ'` that read the information of `h`
and agree with `σ` at the moves of the others. -/
theorem eventCapOpt_isGreatest (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M)
    (cellOf : EventBehaviour S → C) (σ : StatePolicy S X K) (hσ : σ.IsPolicyAtDraws G) (x₀ : X)
    (hobs : ObservesEvents G h r x₀) (g : List C) :
    IsGreatest {v | ∃ σ' : StatePolicy S X K, σ'.IsPolicyAtDraws G ∧
        σ'.ReadsInfo G (fun i => decide (i = h)) ∧ (∀ e, S.owner e ≠ h → σ' e = σ e) ∧
          v = ((G.pathLawFrom σ' x₀).filter fun t => decide (EventGoalMet G r cellOf g t)).mass}
      (eventCapOpt G h r cellOf (fun _ => σ) g x₀) := by
  constructor
  · obtain ⟨σ', h1, h2, h3, h4⟩ := eventCapOpt_attained_by_info G hG h r cellOf σ hσ x₀ hobs g
    exact ⟨σ', h1, h2, h3, by rw [← h4, eventCap_eq_pathLaw G hG r cellOf σ' h1 g x₀]⟩
  · rintro v ⟨σ', h1, -, h3, rfl⟩
    rw [← eventCap_eq_pathLaw G hG r cellOf σ' h1 g x₀]
    exact eventCap_le_eventCapOpt G hG h r cellOf (fun _ => σ) (fun _ => hσ.onMenu) (fun _ => σ')
      (fun _ => h1) (fun _ e he => h3 e he) x₀ (none, g)

/-! ### An overseer who sees every state but forgets the robot's moves -/

namespace EventEx

open LayeredModel

/-- the script of the example: the robot ends the event in progress; in the counted event it moves
first, then the overseer moves, then the robot again.  It has no parameters. -/
def blind : EventGameForm sig (ℕ × Bool) ℚ :=
  form [(.robot, true), (.robot, false), (.overseer, false), (.robot, true)]

/-- the robot's policy in the example: a fair coin at its first move of the counted event, the
overseer's action at its second.  It has no parameters; the overseer's part is not read. -/
def blindPolicy : StatePolicy sig (ℕ × Bool) ℚ := fun _ x =>
  if x.1 = 1 then ⟨[(false, 1 / 2), (true, 1 / 2)]⟩ else if x.1 = 3 then FinDist.pure x.2
    else FinDist.pure false

/-- the cell of the behaviours that consist of two equal moves, and the cell of all others.

* `b`: the behaviour

The result is `true` for the first cell and `false` for the second. -/
def sameMoves (b : EventBehaviour sig) : Bool :=
  match b with
  | [p, p'] => decide (p.2 = p'.2)
  | _ => false

/-- an overseer who remembers the robot's first move can keep its two moves from being equal with
certainty.  It has no parameters. -/
theorem blind_optimum :
    eventCapOpt blind .overseer .robot sameMoves (fun _ => blindPolicy) [true] (0, false) = 1 := by
  decide +kernel

/-- the expectation over one move of a script.

* `script`: the script
* `x`: the state
* `w`: the script's move at `x`
* `hw`: the hypothesis that this is the move
* `σ`: the state policy
* `f`: the function of the move

The result is the equation with the expectation over the action. -/
theorem form_expect {script : List (StepMover × Bool)} {x : ℕ × Bool} {w : StepMover × Bool}
    (hw : script[x.1]? = some w) (σ : StatePolicy sig (ℕ × Bool) ℚ)
    (f : Move sig (ℕ × Bool) → ℚ) : ((form script).moveLaw σ x).expect f
      = (σ w.1 x).expect fun a => f ⟨x, w.1, x, a, (x.1 + 1, match w.1 with
          | .overseer => a
          | .robot => x.2)⟩ := by
  rw [expect_moveLaw]
  simp only [form, hw, FinDist.expect_pure]
  rfl

/-- **an overseer who reads the state alone does no better than chance**: every state policy of the
overseer keeps the robot's two moves from being equal with probability 1/2, although the overseer
observes every state; the optimum with memory is 1 (`blind_optimum`).

* `σ`: the state policy
* `hσ`: the hypothesis that it is a policy at the draws
* `hoff`: the hypothesis that the robot follows `blindPolicy`

The result is the capability of the goal "the two moves are not equal". -/
theorem blind_value (σ : StatePolicy sig (ℕ × Bool) ℚ) (hσ : σ.IsPolicyAtDraws blind)
    (hoff : σ .robot = blindPolicy .robot) :
    eventCap blind .robot sameMoves (fun _ => σ) [true] (0, false) = 1 / 2 := by
  have hr : blind.RankLaw := (form_wf _).rank_lt
  have hon : ∀ _ : EventState sig Bool, σ.OnMenu blind := fun _ => hσ.onMenu
  obtain ⟨V, hV⟩ : ∃ V, V = eventValue blind .robot sameMoves (fun _ => σ) := ⟨_, rfl⟩
  have hstep : ∀ x q w, [(StepMover.robot, true), (.robot, false), (.overseer, false),
      (.robot, true)][x.1]? = some w → V x q = if eventAcc q then 1 else
        (σ w.1 x).expect fun a => (eventNext blind .robot sameMoves q ⟨x, w.1, x, a, (x.1 + 1,
          match w.1 with
          | .overseer => a
          | .robot => x.2)⟩).elim 0 (V (x.1 + 1, match w.1 with
            | .overseer => a
            | .robot => x.2)) := by
    intro x q w hw
    rw [hV, eventValue_eq blind hr .robot sameMoves _ hon]
    split_ifs
    · rfl
    · exact form_expect hw σ _
  have h4 : ∀ x b, V x (b, []) = 1 := fun x b => by
    rw [hV, eventValue_eq blind hr .robot sameMoves _ hon]; rfl
  -- the robot's second move copies the overseer's action
  have h3 : ∀ a u : Bool, V (3, u) (some [(.robot, a)], [true]) = if a = u then 0 else 1 := by
    intro a u
    rw [hstep (3, u) _ (.robot, true) rfl, hoff, show blindPolicy .robot (3, u) = FinDist.pure u
      from rfl, FinDist.expect_pure]
    cases a <;> cases u <;> first | rfl | exact h4 _ _
  -- the overseer's move
  have h2 : ∀ a : Bool, V (2, false) (some [(.robot, a)], [true])
      = (σ .overseer (2, false)).expect fun u => if a = u then 0 else 1 := by
    intro a
    rw [hstep (2, false) _ (.overseer, false) rfl]
    show (σ .overseer (2, false)).expect
      (fun u => V (3, u) (some [(.robot, a)], [true])) = _
    simp only [h3]
  -- the robot's first move is a fair coin
  have h1 : V (1, false) (some [], [true]) = 1 / 2 := by
    rw [hstep (1, false) _ (.robot, false) rfl, hoff]
    have hd := (hσ.prob (2, false) (.overseer, (2, false))
      (FinDist.charges_pure _) (by decide)).2
    have hsum : (σ .overseer (2, false)).expect (fun u => if false = u then (0 : ℚ) else 1)
        + (σ .overseer (2, false)).expect (fun u => if true = u then 0 else 1) = 1 := by
      rw [← FinDist.expect_add_fun]
      refine (congrArg _ (funext fun u => ?_)).trans ((FinDist.mass_eq_expect _).symm.trans hd)
      cases u
      · exact zero_add 1
      · exact add_zero 1
    show 1 / 2 * V (2, false) (some [(.robot, false)], [true])
      + (1 / 2 * V (2, false) (some [(.robot, true)], [true]) + 0) = 1 / 2
    rw [h2, h2]
    linarith
  show eventValue blind .robot sameMoves (fun _ => σ) (0, false) (none, [true]) = 1 / 2
  rw [← hV, hstep (0, false) _ (.robot, true) rfl, hoff,
    show blindPolicy .robot (0, false) = FinDist.pure false from rfl, FinDist.expect_pure]
  exact h1

/-- the robot's policy of the example is a policy at the draws.  It has no parameters. -/
theorem blindPolicy_policy : blindPolicy.IsPolicyAtDraws blind := by
  refine policy_form _ _ fun _ x => ?_
  unfold blindPolicy
  split_ifs
  · constructor
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> norm_num
    · simp only [FinDist.mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      norm_num
  · exact FinDist.isProb_pure _
  · exact FinDist.isProb_pure _

/-- **the claim that an overseer who observes every state attains the optimum by a policy that reads
the state alone.**  It is false (`not_attainedByState`); the repaired statement is
`eventCapOpt_attained_by_info`.  It has no parameters; the leading ∀ binds the signature `S`, the
states `X`, the cells `C` (compared), the game form, the overseer, the robot, the cells of the
behaviours, the policy of the other movers, the goal and the start state. -/
def AttainedByState : Prop :=
  ∀ (S : GameSig) (X C : Type) [DecidableEq C] (G : EventGameForm S X ℚ), G.WF → ∀ (h r : S.M)
    (cellOf : EventBehaviour S → C) (σ : StatePolicy S X ℚ), σ.IsPolicyAtDraws G →
      (∀ y y', G.info h y = G.info h y' → y = y') → ∀ (g : List C) (x₀ : X),
        ∃ σ' : StatePolicy S X ℚ, σ'.IsPolicyAtDraws G ∧ (∀ e, S.owner e ≠ h → σ' e = σ e) ∧
          eventCap G r cellOf (fun _ => σ') g x₀ = eventCapOpt G h r cellOf (fun _ => σ) g x₀

/-- **an overseer who observes every state need not attain the optimum by a policy that reads the
state alone**: in the example such policies reach 1/2 and the optimum is 1.  It has no
parameters. -/
theorem not_attainedByState : ¬ AttainedByState := by
  intro h
  obtain ⟨σ, h1, h2, h3⟩ := h _ _ _ blind (form_wf _) .overseer .robot sameMoves blindPolicy
    blindPolicy_policy (fun _ _ h => h) [true] (0, false)
  rw [blind_optimum, blind_value σ h1 (h2 .robot (by decide))] at h3
  norm_num at h3

/-- in the example the overseer's information does not determine the robot's moves in the event in
progress, although the overseer reads every state.  It has no parameters. -/
theorem blind_not_observes : ¬ ObservesEvents blind .overseer .robot (0, false) := by
  intro hobs
  obtain ⟨σ, h1, -, h3, h4⟩ := eventCapOpt_attained_by_info blind (form_wf _) .overseer .robot
    sameMoves blindPolicy blindPolicy_policy (0, false) hobs [true]
  rw [blind_optimum, blind_value σ h1 (h3 .robot (by decide))] at h4
  norm_num at h4

end EventEx

end Steerability

end SafeAgents
