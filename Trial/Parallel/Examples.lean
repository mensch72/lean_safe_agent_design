import Trial.Parallel.Clocks

/-!
# Examples of the parallel product over ℚ (plan task 2.19 (b) to (d))

Specification: `notes/parallel-evolution.md`, Section 6, with ties by ruling 55 (one joint event).
Every number is evaluated by the kernel.

* `ClockExample`: two clocks (rates 1 and 2): the race at the first state, the weighted law of the
  next state, the pair of persistent goals above the product of the capabilities ((PE1) strict),
  the disjunction identity, equality at the rate 0, and a component decided at once ((PE2)).
* `FixedExample`: fixed durations; the pending draw of the loser is kept, and its remaining wait
  is a fixed duration.
* `TieExample`: an event of duration 0 against a component decided at once: one joint event, the
  same capability 0 for both orders of the components; also as a clock product.
* `ObserveExample`: a human who reads the other component at a tie sees it before the instant: the
  observing profile does no better than the best blind one.
-/

namespace SafeAgents

namespace ParallelExample

/-! ### Two clocks -/

namespace ClockExample

/-- component 1: `a` with a clock of rate 1, a human's event (up to `G`, down to `B`) -/
inductive St1 : Type
  | a
  | G
  | B
  deriving DecidableEq, Repr

/-- component 2: `c` with a clock of rate 2, chance to `H` (3/4) or `L` (1/4) -/
inductive St2 : Type
  | c
  | H
  | L
  deriving DecidableEq, Repr

/-- the movers -/
inductive Mv : Type
  | human
  | chance
  deriving DecidableEq, Repr

/-- the actions -/
inductive Act : Type
  | up
  | down
  | go
  deriving DecidableEq, Repr

/-- the signature of a component with information states `B` -/
def sig (B : Type) [DecidableEq B] : GameSig where
  M := Mv
  E := Mv
  B := B
  A := Act
  kind := fun m => match m with
    | .human => Kind.player
    | .chance => Kind.chance
  owner := id
  menu := fun e _ => match e with
    | .human => [.up, .down]
    | .chance => [.go]

/-- component 1 -/
def G1 : EventGameForm (sig St1) St1 ℚ where
  info := fun _ x => x
  pre := fun x => match x with
    | .a => FinDist.pure ((Mv.human : (sig St1).E), St1.a)
    | _ => FinDist.zero
  land := fun _ y a => match y, a with
    | .a, .up => FinDist.pure .G
    | .a, .down => FinDist.pure .B
    | _, _ => FinDist.zero
  hold := fun m => match m.src with
    | .a => clockLaw 1
    | _ => WaitLaw.none
  wp := fun _ _ => true
  rank := fun x => match x with
    | .a => 1
    | _ => 0

/-- component 2 -/
def G2 : EventGameForm (sig St2) St2 ℚ where
  info := fun _ x => x
  pre := fun x => match x with
    | .c => FinDist.pure ((Mv.chance : (sig St2).E), St2.c)
    | _ => FinDist.zero
  land := fun _ y _ => match y with
    | .c => ⟨[(.H, 3 / 4), (.L, 1 / 4)]⟩
    | _ => FinDist.zero
  hold := fun m => match m.src with
    | .c => clockLaw 2
    | _ => WaitLaw.none
  wp := fun _ _ => true
  rank := fun x => match x with
    | .c => 1
    | _ => 0

/-- the rates -/
def Λ1 : St1 → ℚ := fun x => match x with
  | .a => 1
  | _ => 0

/-- the rates -/
def Λ2 : St2 → ℚ := fun x => match x with
  | .c => 2
  | _ => 0

/-- the product -/
def P : EventGameForm (GameSig.par (sig St1) (sig St2) id) (ClockState St1 St2) ℚ :=
  EventGameForm.parC G1 G2 id id clockLaw Λ1 (fun _ => false) Λ2 (fun _ => false)

/-- the profile of a component: the human plays up -/
def pol (B : Type) [DecidableEq B] : Profile (sig B) ℚ := fun e _ => match e with
  | .human => FinDist.pure .up
  | .chance => FinDist.pure .go

/-- the product profile -/
def polP : Profile (GameSig.par (sig St1) (sig St2) id) ℚ :=
  Profile.par (sig St1) (sig St2) id (pol St1) (pol St2)

/-- the race at `(a, c)`: the human's draw with 1/3, chance's draw with 2/3 -/
example : ((P.pre (.a, .c, .idle)).entries.map Prod.snd) = [1 / 3, 2 / 3] := by
  decide +kernel

/-- the weight of the clock of rate 3 at the rate 1 -/
example : WaitLaw.discount (1 : ℚ) (fun _ => 1) (clockLaw 3) = 3 / 4 := by
  rw [discount_clockLaw]; norm_num

/-- the states of the product, by decreasing rank -/
def states : List (ClockState St1 St2) :=
  [(.a, .c, .idle), (.a, .H, .idle), (.a, .L, .idle), (.G, .c, .idle), (.B, .c, .idle),
    (.G, .H, .idle), (.G, .L, .idle), (.B, .H, .idle), (.B, .L, .idle)]

example : P.closedB states = true := by decide +kernel

/-- the weighted law of the next state at `(a, c)`, at the rate 1 -/
example : ((P.stepAt (P.weight (WaitLaw.discount 1 fun _ => 1)) (P.lift polP)
      (.a, .c, .idle)).entries)
    = [((.G, .c, .idle), 1 / 4), ((.a, .H, .idle), 3 / 8), ((.a, .L, .idle), 1 / 8)] := by
  decide +kernel

/-- the pair of persistent goals `{G} × {H}` at the rate 1: 5/16, above 1/2 · 1/2 -/
example : P.gacTable (P.weight (WaitLaw.discount 1 fun _ => 1)) (P.lift polP)
    (fun x => decide (x.1 = .G ∧ x.2.1 = .H)) (fun _ => 0) states (.a, .c, .idle) = 5 / 16 := by
  decide +kernel

/-- the disjunction at the rate 1: 11/16, and 5/16 + 11/16 = 1/2 + 1/2 -/
example : P.gacTable (P.weight (WaitLaw.discount 1 fun _ => 1)) (P.lift polP)
    (fun x => decide (x.1 = .G ∨ x.2.1 = .H)) (fun _ => 0) states (.a, .c, .idle)
      = 11 / 16 := by
  decide +kernel

/-- the pair at the rate 0: 3/4 = 1 · 3/4 -/
example : P.gacTable (P.weight (WaitLaw.discount 0 fun _ => 1)) (P.lift polP)
    (fun x => decide (x.1 = .G ∧ x.2.1 = .H)) (fun _ => 0) states (.a, .c, .idle) = 3 / 4 := by
  decide +kernel

/-- the components at the rate 1: 1/2 and 1/2 -/
example : G1.gacTable (G1.weight (WaitLaw.discount 1 fun _ => 1)) (G1.lift (pol St1))
    (fun x => decide (x = .G)) (fun _ => 0) [.a, .G, .B] .a = 1 / 2 := by
  decide +kernel

example : G2.gacTable (G2.weight (WaitLaw.discount 1 fun _ => 1)) (G2.lift (pol St2))
    (fun x => decide (x = .H)) (fun _ => 0) [.c, .H, .L] .c = 1 / 2 := by
  decide +kernel

/-- component 2 decided at once: `c` is left at once by chance -/
def G2z : EventGameForm (sig St2) St2 ℚ :=
  { G2 with hold := fun _ => WaitLaw.none }

/-- the product with component 2 decided at once -/
def Pz : EventGameForm (GameSig.par (sig St1) (sig St2) id) (ClockState St1 St2) ℚ :=
  EventGameForm.parC G1 G2z id id clockLaw Λ1 (fun _ => false) (fun _ => 0)
    (fun x => decide (x = .c))

example : Pz.closedB states = true := by decide +kernel

/-- (PE2) in the example: 3/8 = (1/2) · (3/4) -/
example : Pz.gacTable (Pz.weight (WaitLaw.discount 1 fun _ => 1)) (Pz.lift polP)
    (fun x => decide (x.1 = .G ∧ x.2.1 = .H)) (fun _ => 0) states (.a, .c, .idle) = 3 / 8 := by
  decide +kernel

end ClockExample

/-! ### Fixed durations: the pending draw -/

namespace FixedExample

/-- component 1: from `x` (time 0) chance draws `p1` (event time 1) or `p2` (event time 2) -/
inductive St1 : Type
  | x
  | p1
  | p2
  | y1
  | y2
  deriving DecidableEq, Repr

/-- component 2: from `z` (time 0) one draw `q` (event time 3/2) -/
inductive St2 : Type
  | z
  | q
  | w
  deriving DecidableEq, Repr

/-- a signature with one chance mover -/
def sig : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Unit
  kind := fun _ => Kind.chance
  owner := id
  menu := fun _ _ => [()]

/-- the times of component 1 -/
def t1 : St1 → ℚ := fun s => match s with
  | .y1 => 1
  | .y2 => 2
  | _ => 0

/-- the event times of component 1 -/
def τ1 : St1 → ℚ := fun s => match s with
  | .p1 => 1
  | .p2 => 2
  | _ => 0

/-- the times of component 2 -/
def t2 : St2 → ℚ := fun s => match s with
  | .w => 3 / 2
  | _ => 0

/-- the event times of component 2 -/
def τ2 : St2 → ℚ := fun s => match s with
  | .q => 3 / 2
  | _ => 0

/-- component 1 -/
def G1 : EventGameForm sig St1 ℚ where
  info := fun _ _ => ()
  pre := fun s => match s with
    | .x => ⟨[(((), St1.p1), 1 / 2), (((), St1.p2), 1 / 2)]⟩
    | _ => FinDist.zero
  land := fun _ y _ => match y with
    | .p1 => FinDist.pure .y1
    | .p2 => FinDist.pure .y2
    | _ => FinDist.zero
  hold := fun m => WaitLaw.fixed (t1 m.dst - t1 m.src)
  wp := fun _ _ => true
  rank := fun s => match s with
    | .x => 1
    | _ => 0

/-- component 2 -/
def G2 : EventGameForm sig St2 ℚ where
  info := fun _ _ => ()
  pre := fun s => match s with
    | .z => FinDist.pure ((), St2.q)
    | _ => FinDist.zero
  land := fun _ y _ => match y with
    | .q => FinDist.pure .w
    | _ => FinDist.zero
  hold := fun m => WaitLaw.fixed (t2 m.dst - t2 m.src)
  wp := fun _ _ => true
  rank := fun s => match s with
    | .z => 1
    | _ => 0

/-- the product -/
def P : EventGameForm (GameSig.par sig sig id) (ParState sig sig St1 St2) ℚ :=
  EventGameForm.parA G1 G2 id id WaitLaw.fixed t1 τ1 t2 τ2

/-- the factors of the occurring durations -/
def χ : ℚ → ℚ := fun d =>
  if d = 0 then 1 else if d = 1 / 2 then 9 / 10 else if d = 1 then 81 / 100
  else if d = 3 / 2 then 729 / 1000 else if d = 2 then 6561 / 10000 else 0

/-- the only profile -/
def pol : Profile (GameSig.par sig sig id) ℚ :=
  Profile.par sig sig id (fun _ _ => FinDist.pure ()) (fun _ _ => FinDist.pure ())

/-- the states of the product, by decreasing rank -/
def states : List (ParState sig sig St1 St2) :=
  [(.x, .z, .fresh), (.y1, .z, .pend₂ ((), .q)), (.x, .w, .pend₁ ((), .p2)), (.y2, .w, .fresh),
    (.y1, .w, .fresh)]

example : P.closedB states = true := by decide +kernel

/-- the race at the start: component 1's `p1` beats `q`; `q` beats `p2`, which is stored -/
example : (P.pre (.x, .z, .fresh)).points =
    [(.inl (), (.p1, .z, .in₁ (some ((), .q)))), (.inr (), (.x, .q, .in₂ (some ((), .p2))))] := by
  decide +kernel

example : (P.pre (.x, .z, .fresh)).entries.map Prod.snd = [1 / 2, 1 / 2] := by
  decide +kernel

/-- at the time 3/2 component 1's stored draw `p2` is executed, with the weight 1 -/
example : (P.pre (.x, .w, .pend₁ ((), .p2))).points = [(.inl (), (.p2, .w, .in₁ none))] := by
  decide +kernel

example : (P.pre (.x, .w, .pend₁ ((), .p2))).entries.map Prod.snd = [1] := by
  decide +kernel

/-- the fixed duration of a law, -1 if it is not one fixed duration -/
def fixedDur : WaitLaw ℚ → ℚ := fun l => match l.entries with
  | [([.fixed d], 1)] => d
  | _ => -1

/-- its remaining wait is the fixed duration 1/2 -/
example : fixedDur (P.hold ⟨(.x, .w, .pend₁ ((), .p2)), .inl (), (.p2, .w, .in₁ none), .inl (),
    (.y2, .w, .fresh)⟩) = 1 / 2 := by
  decide +kernel

/-- the pair `{y2} × {w}`: 6561/20000 = (1/2) χ(3/2) χ(1/2), equal to the first capability -/
example : P.gacTable (P.weight (WaitLaw.discount 0 χ)) (P.lift pol)
    (fun s => decide (s.1 = .y2 ∧ s.2.1 = .w)) (fun _ => 0) states (.x, .z, .fresh)
      = 6561 / 20000 := by
  decide +kernel

example : G1.gacTable (G1.weight (WaitLaw.discount 0 χ)) (G1.lift fun _ _ => FinDist.pure ())
    (fun s => decide (s = .y2)) (fun _ => 0) [.x, .y1, .y2] .x = 6561 / 20000 := by
  decide +kernel

example : G2.gacTable (G2.weight (WaitLaw.discount 0 χ)) (G2.lift fun _ _ => FinDist.pure ())
    (fun s => decide (s = .w)) (fun _ => 0) [.z, .w] .z = 729 / 1000 := by
  decide +kernel

end FixedExample

/-! ### A tie: one joint event -/

namespace TieExample

/-- component 1: an event of duration 0 at `s`, which leaves `s` -/
inductive St1 : Type
  | s
  | ps
  | s'
  deriving DecidableEq, Repr

/-- component 2: decided at once at `r` -/
inductive St2 : Type
  | r
  | pr
  | ta
  | tb
  deriving DecidableEq, Repr

/-- the signature -/
abbrev sig : GameSig := FixedExample.sig

/-- component 1 -/
def G1 : EventGameForm sig St1 ℚ where
  info := fun _ _ => ()
  pre := fun x => match x with
    | .s => FinDist.pure ((), St1.ps)
    | _ => FinDist.zero
  land := fun _ y _ => match y with
    | .ps => FinDist.pure .s'
    | _ => FinDist.zero
  hold := fun _ => WaitLaw.fixed 0
  wp := fun _ _ => true
  rank := fun x => match x with
    | .s => 1
    | _ => 0

/-- component 2 -/
def G2 : EventGameForm sig St2 ℚ where
  info := fun _ _ => ()
  pre := fun x => match x with
    | .r => FinDist.pure ((), St2.pr)
    | _ => FinDist.zero
  land := fun _ y _ => match y with
    | .pr => ⟨[(.ta, 1 / 2), (.tb, 1 / 2)]⟩
    | _ => FinDist.zero
  hold := fun _ => WaitLaw.fixed 0
  wp := fun _ _ => true
  rank := fun x => match x with
    | .r => 1
    | _ => 0

/-- the product, component 1 first -/
def P12 : EventGameForm (GameSig.par sig sig id) (ParState sig sig St1 St2) ℚ :=
  EventGameForm.parA G1 G2 id id WaitLaw.fixed (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0)

/-- the product, component 2 first -/
def P21 : EventGameForm (GameSig.par sig sig id) (ParState sig sig St2 St1) ℚ :=
  EventGameForm.parA G2 G1 id id WaitLaw.fixed (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0)

/-- the only profile -/
def pol : Profile (GameSig.par sig sig id) ℚ :=
  Profile.par sig sig id (fun _ _ => FinDist.pure ()) (fun _ _ => FinDist.pure ())

/-- the states, component 1 first -/
def states12 : List (ParState sig sig St1 St2) :=
  [(.s, .r, .fresh), (.s, .r, .jointMid .s' ((), .pr)), (.s', .ta, .fresh), (.s', .tb, .fresh)]

/-- the states, component 2 first -/
def states21 : List (ParState sig sig St2 St1) :=
  [(.r, .s, .fresh), (.r, .s, .jointMid .ta ((), .ps)), (.r, .s, .jointMid .tb ((), .ps)),
    (.ta, .s', .fresh), (.tb, .s', .fresh)]

example : P12.closedB states12 = true := by decide +kernel

example : P21.closedB states21 = true := by decide +kernel

/-- the two events of the instant form one joint event -/
example : (P12.pre (.s, .r, .fresh)).points = [(.inl (), (.ps, .r, .joint₁ .s ((), .pr)))] := by
  decide +kernel

/-- the pair `{s} × {ta}`: 0, in both orders of the components -/
example : P12.gacTable (P12.weight (WaitLaw.discount 0 fun _ => 1)) (P12.lift pol)
    (fun x => decide (x.1 = .s ∧ x.2.1 = .ta)) (fun _ => 0) states12 (.s, .r, .fresh) = 0 := by
  decide +kernel

example : P21.gacTable (P21.weight (WaitLaw.discount 0 fun _ => 1)) (P21.lift pol)
    (fun x => decide (x.1 = .ta ∧ x.2.1 = .s)) (fun _ => 0) states21 (.r, .s, .fresh) = 0 := by
  decide +kernel

/-- the same tie as a product of instants: component 1 instant at `s`, component 2 decided at
once at `r` -/
def C12 : EventGameForm (GameSig.par sig sig id) (ClockState St1 St2) ℚ :=
  EventGameForm.parC G1 G2 id id clockLaw (fun _ => 0) (fun x => decide (x = .s))
    (fun _ => 0) (fun x => decide (x = .r))

/-- the states of the product of instants -/
def statesC : List (ClockState St1 St2) :=
  [(.s, .r, .idle), (.s, .r, .joint₂ .s'), (.s', .ta, .idle), (.s', .tb, .idle)]

example : C12.closedB statesC = true := by decide +kernel

/-- the pair: 0, where `C¹(s) C²(r) = 1/2`; (PE2) needs that no event of duration 0 is
pending -/
example : C12.gacTable (C12.weight (WaitLaw.discount 0 fun _ => 1)) (C12.lift pol)
    (fun x => decide (x.1 = .s ∧ x.2.1 = .ta)) (fun _ => 0) statesC (.s, .r, .idle) = 0 := by
  decide +kernel

end TieExample

/-! ### Observation at a tie -/

namespace ObserveExample

/-- component 1: chance at the time 1 to `G` or `N`; `G` is left at 3/2, `N` leads to `G2` at 2 -/
inductive St1 : Type
  | x
  | x1
  | G
  | N
  | gp
  | np
  | N2
  | G2
  deriving DecidableEq, Repr

/-- component 2: a human at the time 1, now (`P`, left at 3/2) or later (`Q'`, to `P2` at 2) -/
inductive St2 : Type
  | r
  | r1
  | P
  | Q'
  | pp
  | qp
  | Q
  | P2
  deriving DecidableEq, Repr

/-- the movers -/
inductive Mv : Type
  | human
  | chance
  deriving DecidableEq, Repr

/-- the actions -/
inductive Act : Type
  | now
  | later
  | go
  deriving DecidableEq, Repr

/-- the signature of a component with information states `B` -/
def sig (B : Type) [DecidableEq B] : GameSig where
  M := Mv
  E := Mv
  B := B
  A := Act
  kind := fun m => match m with
    | .human => Kind.player
    | .chance => Kind.chance
  owner := id
  menu := fun e _ => match e with
    | .human => [.now, .later]
    | .chance => [.go]

/-- the times of component 1 -/
def t1 : St1 → ℚ := fun s => match s with
  | .G | .N => 1
  | .N2 => 3 / 2
  | .G2 => 2
  | _ => 0

/-- the event times of component 1 -/
def τ1 : St1 → ℚ := fun s => match s with
  | .x1 => 1
  | .gp => 3 / 2
  | .np => 2
  | _ => 0

/-- the times of component 2 -/
def t2 : St2 → ℚ := fun s => match s with
  | .P | .Q' => 1
  | .Q => 3 / 2
  | .P2 => 2
  | _ => 0

/-- the event times of component 2 -/
def τ2 : St2 → ℚ := fun s => match s with
  | .r1 => 1
  | .pp => 3 / 2
  | .qp => 2
  | _ => 0

/-- component 1 -/
def G1 : EventGameForm (sig St1) St1 ℚ where
  info := fun _ s => s
  pre := fun s => match s with
    | .x => FinDist.pure ((Mv.chance : (sig St1).E), St1.x1)
    | .G => FinDist.pure ((Mv.chance : (sig St1).E), St1.gp)
    | .N => FinDist.pure ((Mv.chance : (sig St1).E), St1.np)
    | _ => FinDist.zero
  land := fun _ y _ => match y with
    | .x1 => ⟨[(.G, 1 / 2), (.N, 1 / 2)]⟩
    | .gp => FinDist.pure .N2
    | .np => FinDist.pure .G2
    | _ => FinDist.zero
  hold := fun m => WaitLaw.fixed (t1 m.dst - t1 m.src)
  wp := fun _ _ => true
  rank := fun s => match s with
    | .x => 2
    | .G | .N => 1
    | _ => 0

/-- component 2 -/
def G2 : EventGameForm (sig St2) St2 ℚ where
  info := fun _ s => s
  pre := fun s => match s with
    | .r => FinDist.pure ((Mv.human : (sig St2).E), St2.r1)
    | .P => FinDist.pure ((Mv.chance : (sig St2).E), St2.pp)
    | .Q' => FinDist.pure ((Mv.chance : (sig St2).E), St2.qp)
    | _ => FinDist.zero
  land := fun _ y a => match y, a with
    | .r1, .now => FinDist.pure .P
    | .r1, .later => FinDist.pure .Q'
    | .pp, _ => FinDist.pure .Q
    | .qp, _ => FinDist.pure .P2
    | _, _ => FinDist.zero
  hold := fun m => WaitLaw.fixed (t2 m.dst - t2 m.src)
  wp := fun _ _ => true
  rank := fun s => match s with
    | .r => 2
    | .P | .Q' => 1
    | _ => 0

/-- the product -/
def P : EventGameForm (GameSig.par (sig St1) (sig St2) id) (ParState (sig St1) (sig St2) St1 St2)
    ℚ :=
  EventGameForm.parA G1 G2 id id WaitLaw.fixed t1 τ1 t2 τ2

/-- the factors -/
def χ : ℚ → ℚ := fun d => if d = 0 then 1 else if d = 1 then 9 / 10 else 0

/-- the human reads component 1: now at `G`, later otherwise -/
def observe : Profile (GameSig.par (sig St1) (sig St2) id) ℚ := fun e b => match e with
  | .inl _ => FinDist.pure (.inl .go)
  | .inr .chance => FinDist.pure (.inr .go)
  | .inr .human => match (b.1 : St1) with
    | .G => FinDist.pure (.inr .now)
    | _ => FinDist.pure (.inr .later)

/-- the human plays `a` without reading component 1 -/
def blind (a : Act) : Profile (GameSig.par (sig St1) (sig St2) id) ℚ := fun e _ => match e with
  | .inl _ => FinDist.pure (.inl .go)
  | .inr .chance => FinDist.pure (.inr .go)
  | .inr .human => FinDist.pure (.inr a)

/-- the states of the product, by decreasing rank -/
def states : List (ParState (sig St1) (sig St2) St1 St2) :=
  [(.x, .r, .fresh), (.x, .r, .jointMid .G (.human, .r1)), (.x, .r, .jointMid .N (.human, .r1)),
    (.G, .P, .fresh), (.G, .Q', .fresh), (.N, .P, .fresh), (.N, .Q', .fresh),
    (.G, .P, .jointMid .N2 (.chance, .pp)), (.N2, .Q', .pend₂ (.chance, .qp)),
    (.N, .Q, .pend₁ (.chance, .np)), (.N, .Q', .jointMid .G2 (.chance, .qp)),
    (.N2, .Q, .fresh), (.N2, .P2, .fresh), (.G2, .Q, .fresh), (.G2, .P2, .fresh)]

example : P.closedB states = true := by decide +kernel

/-- at the tie the human's information shows component 1 before the instant (`x`, not `G`) -/
example : P.infoAt (.inr .human) (.x, .r1, .joint₂ .G) = (.x, .r1) := rfl

/-- the pair goal `{G, G2} × {P, P2}` -/
def goal : ParState (sig St1) (sig St2) St1 St2 → Bool := fun s =>
  decide ((s.1 = .G ∨ s.1 = .G2) ∧ (s.2.1 = .P ∨ s.2.1 = .P2))

/-- the observing profile: 81/200 (it reads `x` and plays later) -/
example : P.gacTable (P.weight (WaitLaw.discount 0 χ)) (P.lift observe) goal (fun _ => 0)
    states (.x, .r, .fresh) = 81 / 200 := by
  decide +kernel

/-- the blind profiles: 9/20 (now) and 81/200 (later) -/
example : P.gacTable (P.weight (WaitLaw.discount 0 χ)) (P.lift (blind .now)) goal (fun _ => 0)
    states (.x, .r, .fresh) = 9 / 20 := by
  decide +kernel

example : P.gacTable (P.weight (WaitLaw.discount 0 χ)) (P.lift (blind .later)) goal (fun _ => 0)
    states (.x, .r, .fresh) = 81 / 200 := by
  decide +kernel

end ObserveExample

end ParallelExample

end SafeAgents
