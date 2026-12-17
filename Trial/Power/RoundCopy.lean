import SafeAgents.Power.Axioms.RoundCopy
import Trial.Power.SemiMarkovExamples
import Trial.Power.SemiMarkovReadings

/-!
# Trial: the copying by round count (plan tasks 2.20 and 2.1 (b); ruling 84 (c))

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Models/Domains/RoundCopy.lean` and
`SafeAgents/Power/Axioms/RoundCopy.lean`. What stays here: the paper's formulas and what reads them
(Phase B) and the examples.

The specification is `notes/semi-markov-domain.md`, Section 11.3.  The copy of an event game form
has the states `X × ℕ`: a state and the number of rounds so far.  Its draws, menus, information,
laws of waiting and rank are those of the state; a move that ends an event raises the count by 1,
a move inside an event keeps it (`EventGameForm.roundCopy`, `WorldModel.roundCopy`).  The
record's goals read the state (`Meaning.comap`, `GoalSet.comap`, `HumanModel.roundCopy`); its
joint policies read information states, which the copy keeps, so they and the robot's profile
serve the copy as they are.

On a member of the Round domain the count is the round count, and the copy is a member of the
Tick domain with the time `t (x, n) = n` and the event time `n + 1`
(`IsRound.roundCopy_isTick`), whether or not the member has a time function: the copy of example
(S1) (`SemiMarkovExample.Ungraded`) is in the Tick domain
(`SemiMarkovExample.Ungraded.copy_isTick`).

**The metrics are unchanged.**  The copy is an exact lumping along `Prod.fst`: the law of a move at
`(x, n)` is the law at `x` with the counts attached (`roundCopy_moveLaw`), so every linear metric
whose data are read through the projection of the moves has at `(x, n)` its value at `x`
(`roundCopy_linValue`, by the core's `linSolve_lump_toKern`).  Proved: GAC for every weight
(`roundCopy_gacBelow`, `roundCopy_gac`), the capability of a waypoint sequence
(`roundCopy_seqCap`), the capabilities of the record's goals of both kinds
(`HumanModel.roundCopy_cap`), the path law (`roundCopy_pathLaw`: its image along the projection
is the path law at the state), and the concrete forms of `SMConcrete` (`smC`, `smIP`, `smPP`, both
readings of T, `smTPEv` and `smTPInst`, along the projection of the history, and L, `smLP`), for
listed goals whose aims have policies on the menus (`SMConcrete.CopyOK`).

**The abstract objects.**  For an object of part (e) invariance under the copying is not a
theorem: an object is any function on models.  It is the candidate axiom `AxiomRoundCopy` (the
levels C, I, P, T and L, on the members of the Round domain; a definition, not an axiom of Lean).
Under it the copy of every member with a robot policy is an admissible situation of the Tick
domain with the same values at `(x, n)` (`RoundCopy.reaches`), so every statement on the Tick
domain about the values at admissible situations reaches every member of the Round domain.

## Choices to revisit

* The invariance of the capabilities asks the policies of the aims to be on the menus
  (`SMConcrete.CopyOK`), a hypothesis, not derived from the well-formedness of the record.
* The count is a natural number from 0 at the importance's support; the copy has every count at
  every state, most of them unreachable.
-/

namespace SafeAgents

variable {S : GameSig} {X K D : Type}

/-! ### The concrete forms are unchanged -/

namespace SMConcrete

variable {Γ : Type}

/-- the hypothesis under which the capabilities of the listed goals `gl` transfer: the rank law,
and policies of the aims on the menus.

* `S`: the signature of the model (movers, event types, information states, actions)
* `X`: the states
* `Γ`: the goal labels, which are also the aims
* `gl`: the listed goals of each mover
* `W`: the world model over ℝ (its copy is `W.roundCopy`, on the states `X × ℕ`)
* `H`: the record, with goal sets over the labels `Γ` (its copy is `H.roundCopy`)
* `π`: the robot's profile, which serves the copy as it is

The result is the proposition: `W` has the rank law (`RankLaw`), and for every human `h`, goal
`g ∈ gl h` and aim `a` of `g` the policy `H.aimed W π h a` charges only actions of the menus. -/
def CopyOK (gl : S.M → List Γ) (W : WorldModel S X ℝ) (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ)
    (π : Profile S ℝ) : Prop :=
  W.toEventGameForm.RankLaw ∧ ∀ h, ∀ g ∈ gl h,
    ∀ a ∈ (H.goals h).aims g, (H.aimed W.toEventGameForm π h a).OnMenu W.toEventGameForm

variable {gl : S.M → List Γ} {W : WorldModel S X ℝ} {H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ}
  {π : Profile S ℝ}

/-- **the capability is unchanged**.


* `S`: the signature of the model (movers, event types, information states, actions)
* `X`: the states
* `Γ`: the goal labels, which are also the aims
* `gl`: the listed goals of each mover
* `W`: the world model over ℝ (its copy is `W.roundCopy`, on the states `X × ℕ`)
* `H`: the record, with goal sets over the labels `Γ` (its copy is `H.roundCopy`)
* `π`: the robot's profile, which serves the copy as it is
* `hok`: the hypothesis `CopyOK gl W H π` (the rank law, and policies of the aims on the menus)
* `δ`: the weight of a law of waiting time
* `h`: the human
* `g`: the goal label
* `hg`: `g` is a listed goal of `h`
* `x`: a state of `W`
* `n`: the round count of the state `(x, n)` of the copy

The result is `smC` of the copy at `(x, n)` equal to `smC` of `W` at `x`. -/
theorem smC_roundCopy (hok : CopyOK gl W H π) (δ : WaitLaw ℝ → ℝ) {h : S.M} {g : Γ}
    (hg : g ∈ gl h) (x : X) (n : ℕ) :
    smC δ W.roundCopy H.roundCopy π h g (x, n) = smC δ W H π h g x :=
  HumanModel.roundCopy_cap hok.1 (W.weight δ) π h (fun _ _ => 0) g (hok.2 h g hg) x n

/-- **individual power is unchanged**.


* `S`: the signature of the model (movers, event types, information states, actions)
* `X`: the states
* `Γ`: the goal labels, which are also the aims
* `gl`: the listed goals of each mover
* `W`: the world model over ℝ (its copy is `W.roundCopy`, on the states `X × ℕ`)
* `H`: the record, with goal sets over the labels `Γ` (its copy is `H.roundCopy`)
* `π`: the robot's profile, which serves the copy as it is
* `hok`: the hypothesis `CopyOK gl W H π` (the rank law, and policies of the aims on the menus)
* `δ`: the weight of a law of waiting time
* `ζ`: the exponent of the capabilities
* `h`: the human
* `x`: a state of `W`
* `n`: the round count of the state `(x, n)` of the copy

The result is `smIP` of the copy at `(x, n)` equal to `smIP` of `W` at `x`. -/
theorem smIP_roundCopy (hok : CopyOK gl W H π) (δ : WaitLaw ℝ → ℝ) (ζ : ℝ) (h : S.M) (x : X)
    (n : ℕ) : smIP δ ζ gl W.roundCopy H.roundCopy π h (x, n) = smIP δ ζ gl W H π h x := by
  unfold smIP
  congr 2
  exact List.map_congr_left fun g hg => by rw [smC_roundCopy hok δ hg]

/-- **the aggregate is unchanged**, with the counted humans read at the state.


* `S`: the signature of the model (movers, event types, information states, actions)
* `X`: the states
* `Γ`: the goal labels, which are also the aims
* `gl`: the listed goals of each mover
* `W`: the world model over ℝ (its copy is `W.roundCopy`, on the states `X × ℕ`)
* `H`: the record, with goal sets over the labels `Γ` (its copy is `H.roundCopy`)
* `π`: the robot's profile, which serves the copy as it is
* `hok`: the hypothesis `CopyOK gl W H π` (the rank law, and policies of the aims on the menus)
* `δ`: the weight of a law of waiting time
* `ζ`: the exponent of the capabilities
* `ξ`: the weight of individual power in the aggregate
* `who`: the counted humans at each state of `W` (read at the first component in the copy)
* `x`: a state of `W`
* `n`: the round count of the state `(x, n)` of the copy

The result is `smPP` of the copy at `(x, n)`, with the counted humans `who y.1`, equal to `smPP`
of `W` at `x`. -/
theorem smPP_roundCopy (hok : CopyOK gl W H π) (δ : WaitLaw ℝ → ℝ) (ζ ξ : ℝ)
    (who : X → List S.M) (x : X) (n : ℕ) :
    smPP δ ζ ξ gl W.roundCopy H.roundCopy π (fun y => who y.1) (x, n)
      = smPP δ ζ ξ gl W H π who x := by
  unfold smPP
  have : (fun h => smIP δ ζ gl W.roundCopy H.roundCopy π h (x, n))
      = fun h => smIP δ ζ gl W H π h x := funext fun h => smIP_roundCopy hok δ ζ h x n
  rw [this]

/-- **the value of a start state in T is unchanged**: `tv` of the copy at `y` is `tv` of `W` at the
first component `y.1`.

* `S`: the signature of the model (movers, event types, information states, actions)
* `X`: the states
* `Γ`: the goal labels, which are also the aims
* `gl`: the listed goals of each mover
* `W`: the world model over ℝ (its copy is `W.roundCopy`, on the states `X × ℕ`)
* `H`: the record, with goal sets over the labels `Γ` (its copy is `H.roundCopy`)
* `π`: the robot's profile, which serves the copy as it is
* `hok`: the hypothesis `CopyOK gl W H π` (the rank law, and policies of the aims on the menus)
* `δ`: the weight of a law of waiting time
* `ζ`: the exponent of the capabilities
* `ξ`: the weight of individual power in the aggregate
* `η`: the weight of present power in the exponent
* `who`: the counted humans at each state of `W` (read at the first component in the copy)
* `y`: a state of the copy

The result is that equation. -/
theorem tv_roundCopy (hok : CopyOK gl W H π) (δ : WaitLaw ℝ → ℝ) (ζ ξ η : ℝ)
    (who : X → List S.M) (y : X × ℕ) :
    tv δ ζ ξ η gl W.roundCopy H.roundCopy π (fun y => who y.1) y = tv δ ζ ξ η gl W H π who y.1 := by
  unfold tv
  rw [smPP_roundCopy hok]

/-- the sum over the events, along the projection of the moves.


* `S`: the signature
* `X`: the states of the original (those of the copy are `X × ℕ`)
* `w`, `term`, `last`: the weight of a move, the term of an event and the last value on `X` (as in
  `evFold`)
* `w'`, `term'`, `last'`: the same on the copy
* `hw`: `w'` reads the projection of the move (`w' m = w m.fst`)
* `ht`: `term'` reads the projections of the state and of the move
* `hl`: `last'` reads the projection of the state
* `ms`: the list of moves of the copy
* `y`: the state of the copy at which the fold starts

The result: for every list `ms` of moves of the copy and every state `y` of the copy, the sum
over the events along `ms` from `y` equals the sum along the projected moves from `y.1`. -/
theorem evFold_fst (w : Move S X → ℝ) (term : X → Move S X → ℝ) (last : X → ℝ)
    (w' : Move S (X × ℕ) → ℝ) (term' : X × ℕ → Move S (X × ℕ) → ℝ) (last' : X × ℕ → ℝ)
    (hw : ∀ m, w' m = w m.fst) (ht : ∀ y m, term' y m = term y.1 m.fst)
    (hl : ∀ y, last' y = last y.1) :
    ∀ (ms : List (Move S (X × ℕ))) (y : X × ℕ),
      evFold w' term' last' y ms = evFold w term last y.1 (ms.map Move.fst) := by
  intro ms
  induction ms with
  | nil => intro y; simp only [evFold, hl, List.map_nil]
  | cons m ms ih =>
    intro y
    simp only [evFold, List.map_cons, hw, ht, ih]
    rfl

/-- **the moves that end an event commute with the projection**: filtering the moves of the copy
that end an event and projecting them is projecting and then filtering in `W`.

* `S`: the signature of the model (movers, event types, information states, actions)
* `X`: the states
* `W`: the world model over ℝ (its copy is `W.roundCopy`, on the states `X × ℕ`)
* `hist`: a list of moves of the copy

The result is that equation of lists of moves of `W`. -/
theorem filter_wp_fst (hist : List (Move S (X × ℕ))) :
    (hist.filter fun m => W.roundCopy.wp m.e m.y).map Move.fst
      = (hist.map Move.fst).filter fun m => W.wp m.e m.y := by
  rw [List.filter_map]
  rfl

/-- **trajectory-specific power per event is unchanged** along the projection of the history.


* `S`: the signature of the model (movers, event types, information states, actions)
* `X`: the states
* `Γ`: the goal labels, which are also the aims
* `gl`: the listed goals of each mover
* `W`: the world model over ℝ (its copy is `W.roundCopy`, on the states `X × ℕ`)
* `H`: the record, with goal sets over the labels `Γ` (its copy is `H.roundCopy`)
* `π`: the robot's profile, which serves the copy as it is
* `hok`: the hypothesis `CopyOK gl W H π` (the rank law, and policies of the aims on the menus)
* `δ`: the weight of a law of waiting time
* `ζ`: the exponent of the capabilities
* `ξ`: the weight of individual power in the aggregate
* `δr`: the robot's weight of a law of waiting time
* `η`: the weight of present power in the exponent
* `who`: the counted humans at each state of `W` (read at the first component in the copy)
* `x`: a state of `W`
* `n`: the round count of the state `(x, n)` of the copy
* `hist`: the moves of the play in the copy

The result is `smTPEv` of the copy at `(x, n)` along `hist` equal to `smTPEv` of `W` at `x` along
the projected moves `hist.map Move.fst`. -/
theorem smTPEv_roundCopy (hok : CopyOK gl W H π) (δ : WaitLaw ℝ → ℝ) (ζ ξ : ℝ)
    (δr : WaitLaw ℝ → ℝ) (η : ℝ) (who : X → List S.M) (x : X) (n : ℕ)
    (hist : List (Move S (X × ℕ))) :
    smTPEv δ ζ ξ δr η gl W.roundCopy H.roundCopy π (fun y => who y.1) (x, n) hist
      = smTPEv δ ζ ξ δr η gl W H π who x (hist.map Move.fst) := by
  unfold smTPEv
  rw [← filter_wp_fst]
  congr 2
  exact evFold_fst (fun m => δr (W.hold m))
    (fun y m => (1 - δr (W.hold m)) / (1 - δr (WaitLaw.fixed 1)) * tv δ ζ ξ η gl W H π who y)
    (tv δ ζ ξ η gl W H π who) _ _ _ (fun _ => rfl)
    (fun y m => by rw [tv_roundCopy hok]; rfl) (fun y => tv_roundCopy hok δ ζ ξ η who y) _ (x, n)

/-- **the capability at an instant state is unchanged**.


* `S`: the signature of the model (movers, event types, information states, actions)
* `X`: the states
* `Γ`: the goal labels, which are also the aims
* `gl`: the listed goals of each mover
* `W`: the world model over ℝ (its copy is `W.roundCopy`, on the states `X × ℕ`)
* `H`: the record, with goal sets over the labels `Γ` (its copy is `H.roundCopy`)
* `π`: the robot's profile, which serves the copy as it is
* `hok`: the hypothesis `CopyOK gl W H π` (the rank law, and policies of the aims on the menus)
* `δ`: the weight of a law of waiting time
* `h`: the human
* `g`: the goal label
* `hg`: `g` is a listed goal of `h`
* `m`: a move of the copy, whose wait is read
* `d`, `u`: the fixed duration of the wait and the age of the instant state

The result is `instCap` of the copy at `m` equal to `instCap` of `W` at the projected move
`m.fst`. -/
theorem instCap_roundCopy (hok : CopyOK gl W H π) (δ : WaitLaw ℝ → ℝ) {h : S.M} {g : Γ}
    (hg : g ∈ gl h) (m : Move S (X × ℕ)) (d u : ℝ) :
    instCap δ W.roundCopy H.roundCopy π h g m d u = instCap δ W H π h g m.fst d u := by
  unfold instCap
  congr 1
  show ((W.land m.e m.y.1 m.a).map fun x' =>
      (x', if W.wp m.e m.y.1 then m.y.2 + 1 else m.y.2)).expect _ = _
  rw [FinDist.expect_map]
  congr 1
  funext x'
  rw [smC_roundCopy hok δ hg]
  exact congrArg (fun b => if b = true then (1 : ℝ) else smC δ W H π h g x')
    (Meaning.reachTarget_comap Prod.fst _ _)

/-- **P at an instant state is unchanged**: `instP` of the copy at a move `m` equals `instP` of `W`
at the projected move `m.fst`.

* `S`: the signature of the model (movers, event types, information states, actions)
* `X`: the states
* `Γ`: the goal labels, which are also the aims
* `gl`: the listed goals of each mover
* `W`: the world model over ℝ (its copy is `W.roundCopy`, on the states `X × ℕ`)
* `H`: the record, with goal sets over the labels `Γ` (its copy is `H.roundCopy`)
* `π`: the robot's profile, which serves the copy as it is
* `hok`: the hypothesis `CopyOK gl W H π` (the rank law, and policies of the aims on the menus)
* `δ`: the weight of a law of waiting time
* `ζ`: the exponent of the capabilities
* `ξ`: the weight of individual power in the aggregate
* `who`: the counted humans at each state of `W` (read at the first component in the copy)
* `m`: a move of the copy, whose wait is read
* `d`, `u`: the fixed duration of the wait and the age of the instant state

The result is that equation. -/
theorem instP_roundCopy (hok : CopyOK gl W H π) (δ : WaitLaw ℝ → ℝ) (ζ ξ : ℝ)
    (who : X → List S.M) (m : Move S (X × ℕ)) (d u : ℝ) :
    instP δ ζ ξ gl W.roundCopy H.roundCopy π (fun y => who y.1) m d u
      = instP δ ζ ξ gl W H π who m.fst d u := by
  unfold instP
  have : (fun h => Real.logb 2 ((gl h).map fun g =>
        instCap δ W.roundCopy H.roundCopy π h g m d u ^ ζ).sum)
      = fun h => Real.logb 2 ((gl h).map fun g => instCap δ W H π h g m.fst d u ^ ζ).sum := by
    funext h
    rw [List.map_congr_left fun g hg => by rw [instCap_roundCopy hok δ hg]]
  rw [this]
  rfl

/-- **the term of an event under the instant reading is unchanged**: `instTerm` of the copy at `y`
and `m` equals `instTerm` of `W` at `y.1` and `m.fst`.

* `S`: the signature of the model (movers, event types, information states, actions)
* `X`: the states
* `Γ`: the goal labels, which are also the aims
* `gl`: the listed goals of each mover
* `W`: the world model over ℝ (its copy is `W.roundCopy`, on the states `X × ℕ`)
* `H`: the record, with goal sets over the labels `Γ` (its copy is `H.roundCopy`)
* `π`: the robot's profile, which serves the copy as it is
* `hok`: the hypothesis `CopyOK gl W H π` (the rank law, and policies of the aims on the menus)
* `δ`: the weight of a law of waiting time
* `ζ`: the exponent of the capabilities
* `ξ`: the weight of individual power in the aggregate
* `ω`: the robot's discount rate
* `η`: the weight of present power in the exponent
* `who`: the counted humans at each state of `W` (read at the first component in the copy)
* `y`: the start state of the event, in the copy
* `m`: the move of the copy that ends the event

The result is that equation. -/
theorem instTerm_roundCopy (hok : CopyOK gl W H π) (δ : WaitLaw ℝ → ℝ) (ζ ξ ω η : ℝ)
    (who : X → List S.M) (y : X × ℕ) (m : Move S (X × ℕ)) :
    instTerm δ ζ ξ ω η gl W.roundCopy H.roundCopy π (fun y => who y.1) y m
      = instTerm δ ζ ξ ω η gl W H π who y.1 m.fst := by
  unfold instTerm
  show (match fixedDur? (W.hold m.fst) with
      | some d => _ | none => _) = (match fixedDur? (W.hold m.fst) with | some d => _ | none => _)
  split
  · simp only [instP_roundCopy hok]
  · rw [tv_roundCopy hok]
    rfl

/-- **trajectory-specific power, instant reading, is unchanged** along the projection of the
history.


* `S`: the signature of the model (movers, event types, information states, actions)
* `X`: the states
* `Γ`: the goal labels, which are also the aims
* `gl`: the listed goals of each mover
* `W`: the world model over ℝ (its copy is `W.roundCopy`, on the states `X × ℕ`)
* `H`: the record, with goal sets over the labels `Γ` (its copy is `H.roundCopy`)
* `π`: the robot's profile, which serves the copy as it is
* `hok`: the hypothesis `CopyOK gl W H π` (the rank law, and policies of the aims on the menus)
* `δ`: the weight of a law of waiting time
* `ζ`: the exponent of the capabilities
* `ξ`: the weight of individual power in the aggregate
* `ω`: the robot's discount rate
* `η`: the weight of present power in the exponent
* `who`: the counted humans at each state of `W` (read at the first component in the copy)
* `x`: a state of `W`
* `n`: the round count of the state `(x, n)` of the copy
* `hist`: the moves of the play in the copy

The result is `smTPInst` of the copy at `(x, n)` along `hist` equal to `smTPInst` of `W` at `x`
along `hist.map Move.fst`. -/
theorem smTPInst_roundCopy (hok : CopyOK gl W H π) (δ : WaitLaw ℝ → ℝ) (ζ ξ ω η : ℝ)
    (who : X → List S.M) (x : X) (n : ℕ) (hist : List (Move S (X × ℕ))) :
    smTPInst δ ζ ξ ω η gl W.roundCopy H.roundCopy π (fun y => who y.1) (x, n) hist
      = smTPInst δ ζ ξ ω η gl W H π who x (hist.map Move.fst) := by
  unfold smTPInst
  rw [← filter_wp_fst]
  congr 2
  exact evFold_fst (fun m => expWeight ω (W.hold m)) (instTerm δ ζ ξ ω η gl W H π who)
    (tv δ ζ ξ η gl W H π who) _ _ _ (fun _ => rfl) (instTerm_roundCopy hok δ ζ ξ ω η who)
    (fun y => tv_roundCopy hok δ ζ ξ η who y) _ (x, n)

/-- **long-term power is unchanged**, for a reading of T that is unchanged along the projection of
the histories.


* `S`: the signature of the model (movers, event types, information states, actions)
* `X`: the states
* `Γ`: the goal labels, which are also the aims
* `W`: the world model over ℝ (its copy is `W.roundCopy`, on the states `X × ℕ`)
* `H`: the record, with goal sets over the labels `Γ` (its copy is `H.roundCopy`)
* `π`: the robot's profile, which serves the copy as it is
* `ρ`: the weight of trajectory power in the exponent
* `tp`: the reading of T on `W`, from a start state along the moves of a path
* `tp'`: the reading of T on the copy
* `htp`: `tp'` reads the projections: `tp' y hist = tp y.1 (hist.map Move.fst)`
* `x`: a state of `W`
* `n`: the round count of the state `(x, n)` of the copy

The result is `smLP` of the copy at `(x, n)` with `tp'` equal to `smLP` of `W` at `x` with `tp`. -/
theorem smLP_roundCopy (ρ : ℝ) (tp : X → List (Move S X) → ℝ)
    (tp' : X × ℕ → List (Move S (X × ℕ)) → ℝ)
    (htp : ∀ y hist, tp' y hist = tp y.1 (hist.map Move.fst)) (x : X) (n : ℕ) :
    smLP ρ tp' W.roundCopy H.roundCopy π (x, n) = smLP ρ tp W H π x := by
  unfold smLP
  congr 2
  have hl := W.toEventGameForm.roundCopy_pathLawFrom (H.plain W.toEventGameForm π) x n
  rw [← hl, FinDist.expect_map]
  congr 1
  funext hist
  rw [htp]

end SMConcrete

/-! ### The candidate axiom for the abstract objects, and the reach of the Tick domain -/

/-- **the copy of example (S1) is in the Tick domain**, although (S1) has no time function
(`SemiMarkovExample.Ungraded.no_time`).


It has no parameters: `W`, `H`, `Mv` and `stage` are those of example (S1).  The result is
`IsTick` of the copy (`W.roundCopy`, `H.roundCopy`) with the robot, the single human, the start
states `(x, n)` with `stage x = 0`, the time `t(x, n) = n` and the event time `n + 1`. -/
theorem SemiMarkovExample.Ungraded.copy_isTick :
    IsTick W.roundCopy H.roundCopy Mv.robot [Mv.human] (fun x => stage x.1 == 0)
      (fun x => (x.2 : ℤ)) fun y => (y.2 : ℤ) + 1 :=
  isRound.roundCopy_isTick

end SafeAgents
