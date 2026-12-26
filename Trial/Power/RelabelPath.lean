import Trial.Power.RelabelModels
import SafeAgents.Power.Axioms.SemiMarkovReadings

/-!
# Trial: relabelling of moves, histories and path laws (plan task 3.3)

What the metrics above GAC read of a model besides capabilities: the law of one move, the law
of the histories, the histories themselves, the start states along a history and the hitting
time of a target.  Each is carried along a relabelling of event game forms
(`EventGameForm.RelabelledAlong`), entry by entry: the image of a move is `Move.map`, the image
of a history is the list of the images of its moves.

* Laws: `moveLaw_map`, `pathLaw_map`, `pathLawFrom_map`.
* Histories: `isMove_map`, `isHistory_map`, `endState_map`, `startSeq_map`.
* Hitting times: `hitTimeIn_map` (times in the scalars, SemiMarkov domain), `hitTime_map`
  (integer times, Tick domain).
* The policy when nobody's goal is conditioned on: `HumanModel.RelabelledAlong.plain_relabelled`.

Nothing here is a new meaning-carrying definition.
-/

namespace SafeAgents

variable {S S' : GameSig} {X X' K D : Type}

namespace EventGameForm.RelabelledAlong

variable {ρ : S.Relabelling S'} {f : X ≃ X'} {G : EventGameForm S X K D}
  {G' : EventGameForm S' X' K D}

/-! ### Laws -/

/-- **the law of one move is carried entry by entry**.

* `hσ`: `StatePolicy.RelabelledAlong ρ f σ σ'`
* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, the states, the scalars and the laws of waiting
  times
* `[Semiring K]`: the scalars form a semiring
* `ρ`, `f`, `G`, `G'`: the relabelling of the signatures, the bijection of the states and the two
  game forms
* `h`: `G'` is `G` relabelled along `ρ` and `f`
* `σ`, `σ'`: the two state policies, with `hσ`: `σ'` is `σ` relabelled
* `x`: the state

The result is `G'.moveLaw σ' (f x) = (G.moveLaw σ x).map (Move.map ρ.E ρ.A f)`. -/
theorem moveLaw_map [Semiring K] (h : G.RelabelledAlong ρ f G') {σ : StatePolicy S X K}
    {σ' : StatePolicy S' X' K} (hσ : σ.RelabelledAlong ρ f σ') (x : X) :
    G'.moveLaw σ' (f x) = (G.moveLaw σ x).map (Move.map ρ.E ρ.A f) := by
  unfold EventGameForm.moveLaw
  rw [h.pre, FinDist.bind_map', FinDist.map_bind']
  congr 1
  funext p
  show ((σ' (ρ.E p.1) (f p.2)).bind fun a =>
      (G'.land (ρ.E p.1) (f p.2) a).map fun x' =>
        (⟨f x, ρ.E p.1, f p.2, a, x'⟩ : Move S' X')) = _
  rw [hσ, FinDist.bind_map', FinDist.map_bind']
  congr 1
  funext a
  rw [h.land, FinDist.map_map', FinDist.map_map']
  rfl

/-- **the law of the histories, cut after `n` moves, is carried entry by entry**.

* `n`: the number of steps after which the play is cut
* `x`: the start state
* `hσ`: `StatePolicy.RelabelledAlong ρ f σ σ'`
* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, the states, the scalars and the laws of waiting
  times
* `[Semiring K]`: the scalars form a semiring
* `ρ`, `f`, `G`, `G'`: the relabelling of the signatures, the bijection of the states and the two
  game forms
* `h`: `G'` is `G` relabelled along `ρ` and `f`
* `σ`, `σ'`: the two state policies, with `hσ`: `σ'` is `σ` relabelled
* the two unnamed arguments: the cut `n` and the start state `x`

The result is
`G'.pathLaw σ' n (f x) = (G.pathLaw σ n x).map (List.map (Move.map ρ.E ρ.A f))`. -/
theorem pathLaw_map [Semiring K] (h : G.RelabelledAlong ρ f G') {σ : StatePolicy S X K}
    {σ' : StatePolicy S' X' K} (hσ : σ.RelabelledAlong ρ f σ') : ∀ (n : ℕ) (x : X),
      G'.pathLaw σ' n (f x) = (G.pathLaw σ n x).map (List.map (Move.map ρ.E ρ.A f))
  | 0, _ => rfl
  | n + 1, x => by
    simp only [EventGameForm.pathLaw, h.isTerminal_eq]
    split
    · rfl
    · rw [h.moveLaw_map hσ, FinDist.bind_map', FinDist.map_bind']
      congr 1
      funext m
      show (G'.pathLaw σ' n (f m.dst)).map _ = _
      rw [h.pathLaw_map hσ n m.dst, FinDist.map_map', FinDist.map_map']
      rfl

/-- **the law of the histories is carried entry by entry**: `pathLaw_map` at the rank of the
start state, which the relabelling keeps.

* `hσ`: `StatePolicy.RelabelledAlong ρ f σ σ'`
* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, the states, the scalars and the laws of waiting
  times
* `[Semiring K]`: the scalars form a semiring
* `ρ`, `f`, `G`, `G'`: the relabelling of the signatures, the bijection of the states and the two
  game forms
* `h`: `G'` is `G` relabelled along `ρ` and `f`
* `σ`, `σ'`: the two state policies, with `hσ`: `σ'` is `σ` relabelled
* `x`: the start state

The result is
`G'.pathLawFrom σ' (f x) = (G.pathLawFrom σ x).map (List.map (Move.map ρ.E ρ.A f))`. -/
theorem pathLawFrom_map [Semiring K] (h : G.RelabelledAlong ρ f G') {σ : StatePolicy S X K}
    {σ' : StatePolicy S' X' K} (hσ : σ.RelabelledAlong ρ f σ') (x : X) :
    G'.pathLawFrom σ' (f x) = (G.pathLawFrom σ x).map (List.map (Move.map ρ.E ρ.A f)) := by
  unfold EventGameForm.pathLawFrom
  rw [h.rank]
  exact h.pathLaw_map hσ _ x

/-! ### Histories -/

/-- **a move is carried to a move**.

* `hm`: `G.IsMove m`
* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, the states, the scalars and the laws of waiting
  times
* `[Zero K]`: the weight 0
* `ρ`, `f`, `G`, `G'`: the relabelling of the signatures, the bijection of the states and the two
  game forms
* `h`: `G'` is `G` relabelled along `ρ` and `f`
* `m`: the move, with `hm`: it is a move of `G`

The result is `G'.IsMove (m.map ρ.E ρ.A f)`. -/
theorem isMove_map [Zero K] (h : G.RelabelledAlong ρ f G') {m : Move S X} (hm : G.IsMove m) :
    G'.IsMove (m.map ρ.E ρ.A f) := by
  obtain ⟨h1, h2, h3⟩ := hm
  refine ⟨?_, ?_, ?_⟩
  · show (G'.pre (f m.src)).Charges (ρ.E m.e, f m.y)
    rw [h.pre]
    exact FinDist.charges_map_iff.2 ⟨(m.e, m.y), h1, rfl⟩
  · show ρ.A m.a ∈ S'.menu (ρ.E m.e) (G'.info (S'.owner (ρ.E m.e)) (f m.y))
    rw [ρ.owner_eq, h.info, ρ.menu_eq]
    exact List.mem_map_of_mem h2
  · show (G'.land (ρ.E m.e) (f m.y) (ρ.A m.a)).Charges (f m.dst)
    rw [h.land]
    exact FinDist.charges_map_iff.2 ⟨m.dst, h3, rfl⟩

/-- **a history is carried to a history**.

* `x`: the start state
* `hist`: the history
* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, the states, the scalars and the laws of waiting
  times
* `[Zero K]`: the weight 0
* `ρ`, `f`, `G`, `G'`: the relabelling of the signatures, the bijection of the states and the two
  game forms
* `h`: `G'` is `G` relabelled along `ρ` and `f`
* the unnamed arguments: the start state `x`, the list `hist` of moves, and the hypothesis that
  `hist` is a history of `G` from `x`

The result is `G'.IsHistory (f x) (hist.map (Move.map ρ.E ρ.A f))`. -/
theorem isHistory_map [Zero K] (h : G.RelabelledAlong ρ f G') :
    ∀ (x : X) (hist : List (Move S X)), G.IsHistory x hist →
      G'.IsHistory (f x) (hist.map (Move.map ρ.E ρ.A f))
  | _, [], _ => trivial
  | _, m :: l, hh =>
    ⟨congrArg f hh.1, h.isMove_map hh.2.1, h.isHistory_map m.dst l hh.2.2⟩

/-- **the end of a history is carried**.

* `S`, `S'`, `X`, `X'`: the signatures and the states
* `ρ`, `f`: the relabelling of the signatures and the bijection of the states
* `x`: the start state
* `hist`: the history

The result is
`endState (f x) (hist.map (Move.map ρ.E ρ.A f)) = f (endState x hist)`. -/
theorem _root_.SafeAgents.EventGameForm.endState_map (ρ : S.Relabelling S') (f : X ≃ X') (x : X)
    (hist : List (Move S X)) :
    EventGameForm.endState (f x) (hist.map (Move.map ρ.E ρ.A f))
      = f (EventGameForm.endState x hist) := by
  unfold EventGameForm.endState
  rw [List.getLast?_map]
  cases hist.getLast? <;> rfl

/-- **the start states along a history are carried**.

* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, the states, the scalars and the laws of waiting
  times
* `ρ`, `f`, `G`, `G'`: the relabelling of the signatures, the bijection of the states and the two
  game forms
* `h`: `G'` is `G` relabelled along `ρ` and `f`
* `x`: the start state
* `hist`: the history

The result is
`G'.startSeq (f x) (hist.map (Move.map ρ.E ρ.A f)) = (G.startSeq x hist).map f`. -/
theorem startSeq_map (h : G.RelabelledAlong ρ f G') (x : X) (hist : List (Move S X)) :
    G'.startSeq (f x) (hist.map (Move.map ρ.E ρ.A f)) = (G.startSeq x hist).map f := by
  unfold EventGameForm.startSeq
  rw [List.map_cons, List.filter_map, List.map_map, List.map_map]
  have hp : ((fun m : Move S' X' => G'.wp m.e m.y) ∘ Move.map ρ.E ρ.A f)
      = fun m : Move S X => G.wp m.e m.y := funext fun m => h.wp m.e m.y
  rw [hp]
  rfl

/-! ### Hitting times -/

/-- **the hitting time of a target is carried**, for times in the scalars: with times and
targets that agree at a state and its image, the first time of the target along the image of a
history is that along the history.

* `ht`, `hg`: `∀ (x : X), t' (f x) = t x`; `∀ (x : X), g' (f x) = g x`
* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, the states, the scalars and the laws of waiting
  times
* `[Sub K]`: the subtraction of times
* `ρ`, `f`, `G`, `G'`: the relabelling of the signatures, the bijection of the states and the two
  game forms
* `h`: `G'` is `G` relabelled along `ρ` and `f`
* `t`, `t'`: the times at the states, with `ht`: `t' (f x) = t x`
* `g`, `g'`: the targets, with `hg`: `g' (f x) = g x`
* `x`: the start state
* `hist`: the history

The result is
`G'.hitTimeIn t' g' (f x) (hist.map (Move.map ρ.E ρ.A f)) = G.hitTimeIn t g x hist`. -/
theorem hitTimeIn_map [Sub K] (h : G.RelabelledAlong ρ f G') {t : X → K} {t' : X' → K}
    (ht : ∀ x, t' (f x) = t x) {g : X → Bool} {g' : X' → Bool} (hg : ∀ x, g' (f x) = g x)
    (x : X) (hist : List (Move S X)) :
    G'.hitTimeIn t' g' (f x) (hist.map (Move.map ρ.E ρ.A f)) = G.hitTimeIn t g x hist := by
  unfold EventGameForm.hitTimeIn
  rw [h.startSeq_map, List.find?_map, show g' ∘ f = g from funext hg, Option.map_map, ht]
  exact congrArg (fun φ => Option.map φ _) (funext fun y => by simp [ht])

/-- **the hitting time of a target is carried**, for integer times (the Tick domain).

* `ht`, `hg`: `∀ (x : X), t' (f x) = t x`; `∀ (x : X), g' (f x) = g x`
* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, the states, the scalars and the laws of waiting
  times
* `ρ`, `f`, `G`, `G'`: the relabelling of the signatures, the bijection of the states and the two
  game forms
* `h`: `G'` is `G` relabelled along `ρ` and `f`
* `t`, `t'`: the times at the states, with `ht`: `t' (f x) = t x`
* `g`, `g'`: the targets, with `hg`: `g' (f x) = g x`
* `x`: the start state
* `hist`: the history

The result is
`G'.hitTime t' g' (f x) (hist.map (Move.map ρ.E ρ.A f)) = G.hitTime t g x hist`. -/
theorem hitTime_map (h : G.RelabelledAlong ρ f G') {t : X → ℤ} {t' : X' → ℤ}
    (ht : ∀ x, t' (f x) = t x) {g : X → Bool} {g' : X' → Bool} (hg : ∀ x, g' (f x) = g x)
    (x : X) (hist : List (Move S X)) :
    G'.hitTime t' g' (f x) (hist.map (Move.map ρ.E ρ.A f)) = G.hitTime t g x hist := by
  unfold EventGameForm.hitTime
  rw [h.startSeq_map, List.find?_map, show g' ∘ f = g from funext hg, Option.map_map, ht]
  exact congrArg (fun φ => Option.map φ _) (funext fun y => by simp [ht])

end EventGameForm.RelabelledAlong

/-! ### The policy when nobody's goal is conditioned on -/

/-- **the plain policy is carried**: the state policy under which the model is evaluated when
nobody's goal is conditioned on, in the relabelled model, is the one of the first model,
relabelled.

* `hH`, `hG`, `hπ`: `HumanModel.RelabelledAlong ρ γ α f H H'`; `EventGameForm.RelabelledAlong ρ f G
  G'`; `Profile.RelabelledAlong ρ π π'`
* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, the states, the scalars and the laws of waiting
  times
* `Γ`, `Γ'`, `A`, `A'`: the goal labels and the aims
* `ρ`, `γ`, `α`, `f`: the relabelling of the signatures and the bijections of the goal labels,
  the aims and the states
* `H`, `H'`: the two records, with `hH`: `H'` is `H` relabelled
* `G`, `G'`: the two game forms, with `hG`: `G'` is `G` relabelled
* `π`, `π'`: the two profiles, with `hπ`: `π'` is `π` relabelled

The result is `(H.plain G π).RelabelledAlong ρ f (H'.plain G' π')`. -/
theorem HumanModel.RelabelledAlong.plain_relabelled {Γ Γ' A A' : Type} {ρ : S.Relabelling S'}
    {γ : Γ ≃ Γ'} {α : A ≃ A'} {f : X ≃ X'} {H : HumanModel S (GoalSet Γ A X K) A X K}
    {H' : HumanModel S' (GoalSet Γ' A' X' K) A' X' K} {G : EventGameForm S X K D}
    {G' : EventGameForm S' X' K D} {π : Profile S K} {π' : Profile S' K}
    (hH : H.RelabelledAlong ρ γ α f H') (hG : G.RelabelledAlong ρ f G')
    (hπ : π.RelabelledAlong ρ π') :
    (H.plain G π).RelabelledAlong ρ f (H'.plain G' π') :=
  hG.closeWith_relabelled hH.own hπ hH.joint

end SafeAgents
