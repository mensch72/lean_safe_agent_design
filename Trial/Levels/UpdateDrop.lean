import Trial.Levels.UpdateAccum

/-!
# Trial: a replaced input can lower the computed lower bound (task 6.5, the example `ex:drop`)

`ReplaceNarrows` is the claim that a lower value never falls when the kept input of a step is
replaced by the input of a choice that is optimal at the current values.  `not_ReplaceNarrows`
refutes it over ℚ.

The coarse model (`chain`): from `s` one step, whose exits are `p` (terminal, value 0) and `q`; from
`q` a second step to `r` (terminal).  Beneath the step at `s` lies `sub`: its optimiser picks the
arm `A` or `B`; in `A` the ambiguity agent picks `low` (collect −1/5, exit `p`) or `high` (collect
−11/5, exit `q`); `B` collects −1 and exits at `p` with 9/10, at `q` with 1/10.  The input kept of
an arm is `kept`: exact for `B`; for `A` it bounds what is collected and where the arm exits
separately, so it forgets that the two go together.

| lower values at `(p, q)` | guarantee of `A` | of `B` | input kept of `A` | of `B` |
|---|---|---|---|---|
| (0, 0), before `q` is refined | −11/5 | −1 (optimal) | −11/5 | −1 |
| (0, 5), after | −1/5 (optimal) | −1/2 | −11/5 | −1/2 |

So after the refinement at `q` the replaced input lowers the value at `s` from −1/2 to −11/5, while
the accumulated one keeps −1/2; the refined value is −1/5 (`values`).
-/

namespace SafeAgents

open EventGameForm (Staged)

/-- the claim that **replacing narrows**: a lower value does not fall when the kept input of a step
is replaced by the input of a choice that is optimal at the current values.  It is false
(`not_ReplaceNarrows`); `optValue_replace_le` has the hypothesis that repairs it, and
`accumulate_bracket` the other repair, accumulation.

* `S`, `X`, `G`, `σ`, `bd`: a coarse model over ℚ with a fixed policy and boundary values
* `Lo`: the lower reading, monotone and reading states of lower rank only
* `x₀`, `e₀`, `y₀`, `a₀`: the refined step
* `I`: the choices inside the refinement; `g i` is the guarantee of the choice `i` and `lo i` the
  input kept of it, both functions of the continuation values; `lo i` is monotone, reads states
  below the step only and is at most `g i`
* `i₀`, `v₀`: the choice whose input `Lo` has at the step, optimal at the earlier values `v₀`
* `i₁`: a choice that is optimal at the current values, those of `Lo`

The result is a closed proposition: the values of `Lo` are at most those with `lo i₁` at the
step. -/
def ReplaceNarrows : Prop :=
  ∀ (S : GameSig) (X I : Type) (_ : DecidableEq X) (G : EventGameForm S X ℚ)
    (σ : StatePolicy S X ℚ) (bd : X → ℚ) (Lo : StepReading S X ℚ) (x₀ : X) (e₀ : S.E) (y₀ : X)
    (a₀ : S.A) (g lo : I → (X → ℚ) → ℚ) (i₀ i₁ : I) (v₀ : X → ℚ),
    let V := G.optValue σ bd (fun _ => false) (fun _ => false) Lo
    G.WF → σ.IsPolicyAtDraws G → G.ReadsLE Lo Lo → G.StepsReadBelow Lo →
    (∀ i, ∀ v v' : X → ℚ, (∀ z, v z ≤ v' z) → lo i v ≤ lo i v') →
    (∀ i, G.StepReadsBelow x₀ (lo i)) → (∀ i v, lo i v ≤ g i v) →
    Lo x₀ e₀ y₀ a₀ = lo i₀ → (∀ i, g i v₀ ≤ g i₀ v₀) → (∀ z, v₀ z ≤ V z) →
    (∀ i, g i V ≤ g i₁ V) →
    ∀ x, V x ≤ G.optValue σ bd (fun _ => false) (fun _ => false) (Lo.set x₀ e₀ y₀ a₀ (lo i₁)) x

namespace DropExample

/-- the coarse states.  No parameters; the result is the type of states. -/
inductive St
  /-- the start, with the refined step -/
  | s
  /-- an exit whose own step is refined first -/
  | q
  /-- a terminal exit -/
  | p
  /-- the end after `q` -/
  | r
  deriving DecidableEq, Repr

/-- the coarse states, enumerated.  No parameters. -/
instance : Enum St := ⟨[.s, .q, .p, .r], fun x => by cases x <;> decide, by decide⟩

/-- the coarse model: `s` has one step to `p` or `q`, `q` one step to `r`.  No parameters; the
result is the form over ℚ. -/
def chain : EventGameForm RevisionExample.sigC St ℚ where
  info _ _ := ()
  pre x := match x with
    | .s => FinDist.pure (.go, .s)
    | .q => FinDist.pure (.go, .q)
    | _ => FinDist.zero
  land _ y _ := match y with
    | .s => ⟨[(.p, 1 / 2), (.q, 1 / 2)]⟩
    | _ => FinDist.pure .r
  hold _ := WaitLaw.fixed 1
  wp _ _ := true
  rank x := match x with
    | .s => 2
    | .q => 1
    | _ => 0

/-- the movers of the sub-model.  No parameters; the result is the type of movers. -/
inductive Mv
  /-- the optimiser -/
  | opt
  /-- the ambiguity agent -/
  | amb
  deriving DecidableEq, Repr

/-- the event types of the sub-model.  No parameters; the result is their type. -/
inductive Ev
  /-- the optimiser picks an arm -/
  | pick
  /-- the ambiguity agent moves in `A` -/
  | nature
  /-- `B` runs -/
  | run
  deriving DecidableEq, Repr

/-- the actions of the sub-model.  No parameters; the result is their type. -/
inductive Ac
  /-- the arm `A` -/
  | A
  /-- the arm `B` -/
  | B
  /-- in `A`: collect −1/5, exit at `p` -/
  | low
  /-- in `A`: collect −11/5, exit at `q` -/
  | high
  /-- the only action of `B` -/
  | go
  deriving DecidableEq, Repr

/-- the states of the sub-model.  No parameters; the result is their type. -/
inductive Sub
  /-- the entry -/
  | t
  /-- in the arm `A` -/
  | tA
  /-- in the arm `B` -/
  | tB
  /-- the exit sent to `p` -/
  | ep
  /-- the exit sent to `q` -/
  | eq
  deriving DecidableEq, Repr

/-- the signature of the sub-model.  No parameters; the result is the signature. -/
def sigD : GameSig where
  M := Mv
  E := Ev
  B := Unit
  A := Ac
  kind i := match i with
    | .opt => .player
    | .amb => .ambiguity
  owner e := match e with
    | .pick => .opt
    | _ => .amb
  menu e _ := match e with
    | .pick => [.A, .B]
    | .nature => [.low, .high]
    | .run => [.go]

/-- the sub-model beneath the step at `s`.  No parameters; the result is the form over ℚ. -/
def sub : EventGameForm sigD Sub ℚ where
  info _ _ := ()
  pre x := match x with
    | .t => FinDist.pure (.pick, .t)
    | .tA => FinDist.pure (.nature, .tA)
    | .tB => FinDist.pure (.run, .tB)
    | _ => FinDist.zero
  land _ _ a := match a with
    | .A => FinDist.pure .tA
    | .B => FinDist.pure .tB
    | .low => FinDist.pure .ep
    | .high => FinDist.pure .eq
    | .go => ⟨[(.ep, 9 / 10), (.eq, 1 / 10)]⟩
  hold _ := WaitLaw.none
  wp _ _ := false
  rank x := match x with
    | .t => 2
    | .tA => 1
    | .tB => 1
    | _ => 0

/-- what a move of the sub-model collects.

* `m`: the move

The result is −1/5 for `low`, −11/5 for `high`, −1 for `go` and 0 else. -/
def cms (m : Move sigD Sub) : ℚ := match m.a with
  | .low => -1 / 5
  | .high => -11 / 5
  | .go => -1
  | _ => 0

/-- the exit map, read at `ep` and `eq` only.

* `z`: a state of the sub-model

The result is `q` for `eq` and `p` else. -/
def exit (z : Sub) : St := match z with
  | .eq => .q
  | _ => .p

/-- the set with one mover of the sub-model.

* `i`, `m`: two movers

The result is `true` iff they are equal. -/
def is (i m : Mv) : Bool := decide (m = i)

/-- the guarantee of an arm: the optimiser picks it and the ambiguity agent minimises.

* `i`: the arm, an action of the sub-model
* `v`: the continuation values

The result is the value of the sub-model. -/
def arm (i : Ac) (v : St → ℚ) : ℚ :=
  subOpt sub (FinDist.pure .t) exit (fun _ _ => FinDist.pure i) (is .amb)
    (fun _ => false) (sub.ownRead (fun _ => 1) cms fun _ => 1) v

/-- the refined reader of the step at `s`: the optimiser of the sub-model maximises, the ambiguity
agent minimises.

* `v`: the continuation values

The result is the value of the sub-model. -/
def best (v : St → ℚ) : ℚ :=
  subOpt sub (FinDist.pure .t) exit (fun _ _ => FinDist.zero) (is .amb)
    (is .opt) (sub.ownRead (fun _ => 1) cms fun _ => 1) v

/-- the input kept of an arm.

* `i`: the arm (`A`; every other action stands for `B`)
* `v`: the continuation values

The result is `−11/5 + min (v p) (v q)` for `A` (the worst collection and the worst exit, taken
separately) and the guarantee itself for `B`. -/
def kept (i : Ac) (v : St → ℚ) : ℚ := match i with
  | .A => -11 / 5 + min (v .p) (v .q)
  | _ => -1 + 9 / 10 * v .p + 1 / 10 * v .q

/-- the guarantees of the two arms and the refined reader, as formulas.

* `v`: the continuation values

The result is the conjunction of the three equations. -/
theorem formulas (v : St → ℚ) :
    arm .A v = min (-1 / 5 + v .p) (-11 / 5 + v .q)
      ∧ arm .B v = -1 + 9 / 10 * v .p + 1 / 10 * v .q
      ∧ best v = max (arm .A v) (arm .B v) := by
  have hA : arm .A v = min (-1 / 5 + v .p) (-11 / 5 + v .q) := by
    simp [arm, subOpt, EventGameForm.optValue, EventGameForm.optStaged, Staged.value, rankFix,
      rankRec, Staged.step, Staged.withChoice, Staged.linear, sub, exit, cms, sigD,
      EventGameForm.isTerminal, EventGameForm.menuAt, FinDist.expect, FinDist.pure, FinDist.zero,
      EventGameForm.ownRead, is]
  have hB : arm .B v = -1 + 9 / 10 * v .p + 1 / 10 * v .q := by
    simp [arm, subOpt, EventGameForm.optValue, EventGameForm.optStaged, Staged.value, rankFix,
      rankRec, Staged.step, Staged.withChoice, Staged.linear, sub, exit, cms, sigD,
      EventGameForm.isTerminal, EventGameForm.menuAt, FinDist.expect, FinDist.pure, FinDist.zero,
      EventGameForm.ownRead, is]
    ring
  refine ⟨hA, hB, ?_⟩
  rw [hA, hB]
  simp [best, subOpt, EventGameForm.optValue, EventGameForm.optStaged, Staged.value, rankFix,
    rankRec, Staged.step, Staged.withChoice, Staged.linear, sub, exit, cms, sigD,
    EventGameForm.isTerminal, EventGameForm.menuAt, FinDist.expect, FinDist.pure, FinDist.zero,
    EventGameForm.ownRead, is]
  congr 1
  ring

/-- a reading of the coarse model: `F` at `s` and the number `c` at `q`.

* `F`, `c`: the reader of the step at `s` and the value of the step at `q`

The result is the reading. -/
def rd (F : (St → ℚ) → ℚ) (c : ℚ) : StepReading RevisionExample.sigC St ℚ := fun x _ _ _ v =>
  match x with
  | .s => F v
  | _ => c

/-- the coarse values under a reading: no mover optimises, the only action is `go`.

* `R`: the reading

The result is the function of the coarse state. -/
def val (R : StepReading RevisionExample.sigC St ℚ) : St → ℚ :=
  chain.optValue (fun _ _ => FinDist.pure .go) 0 (fun _ => false) (fun _ => false) R

/-- **the values at `s`**: with the input of `B`, before (−1) and after (−1/2) the refinement at
`q`; after it with the input replaced by that of `A` (−11/5), with the two accumulated (−1/2), and
with the sub-model itself (−1/5).  No parameters. -/
theorem values : val (rd (kept .B) 0) .s = -1 ∧ val (rd (kept .B) 5) .s = -1 / 2
    ∧ val (rd (kept .A) 5) .s = -11 / 5
    ∧ val (rd (fun v => max (kept .B v) (kept .A v)) 5) .s = -1 / 2
    ∧ val (rd best 5) .s = -1 / 5 := by
  decide +kernel

/-- the two refinements in the order of the table: at `q` the number 5, at `s` the input of `A` (its
upper input is the sub-model itself).  No parameters; the result is the list. -/
def ups : List (StepUpdate RevisionExample.sigC St ℚ) :=
  [⟨.q, .go, .q, .go, fun _ => 5, fun _ => 5⟩, ⟨.s, .go, .s, .go, kept .A, best⟩]

/-- **the hypotheses of `accumulate_bracket` hold here**: both refinements are sound for the refined
reading, and the lower values at `s` after none, one and both are −1, −1/2 and −1/2.  No
parameters. -/
theorem ups_sound : (∀ u ∈ ups, u.Sound (rd best 5))
    ∧ [ups.take 0, ups.take 1, ups].map (fun l =>
        val (l.foldl StepUpdate.accLow (rd (kept .B) 0)) .s) = [-1, -1 / 2, -1 / 2] := by
  refine ⟨fun u hu => ?_, by decide +kernel⟩
  simp only [ups, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact ⟨fun _ _ _ => ⟨le_rfl, le_rfl⟩, fun _ => ⟨le_rfl, le_rfl⟩⟩
  · refine ⟨fun v v' hv => ?_, fun v => ⟨?_, le_rfl⟩⟩
    · have h1 := hv .p
      have h2 := hv .q
      obtain ⟨a1, b1, c1⟩ := formulas v
      obtain ⟨a2, b2, c2⟩ := formulas v'
      refine ⟨add_le_add le_rfl (min_le_min h1 h2), ?_⟩
      show best v ≤ best v'
      rw [c1, c2, a1, a2, b1, b2]
      exact max_le_max (min_le_min (by linarith) (by linarith)) (by linarith)
    · obtain ⟨a1, -, c1⟩ := formulas v
      show kept .A v ≤ best v
      rw [c1, a1]
      have h1 := min_le_left (v .p) (v .q)
      have h2 := min_le_right (v .p) (v .q)
      exact (le_min (by simp only [kept]; linarith) (by simp only [kept]; linarith)).trans
        (le_max_left _ _)

/-- the coarse model is well formed.  No parameters. -/
theorem chain_wf : chain.WF := chain.wfB_iff.1 (by decide +kernel)

end DropExample

open DropExample in
/-- **a replaced input can lower the computed lower bound**: `ReplaceNarrows` is false.  No
parameters; the witnesses are `chain`, the two arms, the input of `B` kept from the values before
the refinement at `q`, and the arm `A`, which is optimal after it. -/
theorem not_ReplaceNarrows : ¬ ReplaceNarrows := by
  intro h
  have hV : val (rd (kept .B) 5) = fun x => match x with
      | .s => -1 / 2
      | .q => 5
      | _ => 0 := by
    funext x; cases x <;> decide +kernel
  have hk : ∀ i, ∀ v v' : St → ℚ, (∀ z, v z ≤ v' z) → kept i v ≤ kept i v' := by
    intro i v v' hv
    have h1 := hv .p
    have h2 := hv .q
    cases i <;> simp only [kept] <;> first | linarith | linarith [min_le_min h1 h2]
  have hb : ∀ i, chain.StepReadsBelow .s (kept i) := by
    intro i v v' hv
    have h1 := hv .p (by decide)
    have h2 := hv .q (by decide)
    cases i <;> simp only [kept, h1, h2]
  -- the arms: `A` and `B`, indexed by `Bool`
  have h' := h RevisionExample.sigC St Bool inferInstance chain (fun _ _ => FinDist.pure .go) 0
    (rd (kept .B) 5) .s .go .s .go (fun i => arm (if i then .A else .B))
    (fun i => kept (if i then .A else .B)) false true (val (rd (kept .B) 0)) chain_wf
    ⟨fun e b a ha => by
        rw [FinDist.Charges.of_pure ha]
        exact List.Mem.head _,
      fun _ _ _ _ => FinDist.isProb_pure _⟩
    (fun x e y a _ v v' hv => by cases x <;> first | exact hk .B v v' hv | exact le_rfl)
    (fun x e y a _ v v' hv => by cases x <;> first | exact hb .B v v' hv | rfl)
    (fun i => hk _) (fun i => hb _)
    (fun i v => by
      obtain ⟨h1, h2, -⟩ := formulas v
      cases i
      · exact h2.ge
      · refine le_trans ?_ h1.ge
        refine le_min ?_ ?_
        · have := min_le_left (v .p) (v .q); simp only [ite_true, kept]; linarith
        · have := min_le_right (v .p) (v .q); simp only [ite_true, kept]; linarith)
    rfl (by intro i; cases i <;> decide +kernel)
    (by intro z; cases z <;> decide +kernel) (by intro i; cases i <;> decide +kernel) .s
  revert h'
  decide +kernel

end SafeAgents
