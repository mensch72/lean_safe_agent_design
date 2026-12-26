import Trial.Analyst.Several
import SafeAgents.Analyst.Partial
import Trial.Analyst.Compose

/-!
# Two AI players in one reality, with different models and memories (plan tasks 8.1, 8.2)

A path must be cleared before a person can walk to town.  The AI player `a` clears it; with
probability 1/10 ice is left.  The AI player `b` may then salt the path, which removes ice with
probability 3/4.  The person walks, and arrives if there is no ice.

* **Reality** (`reality`) has both minds in the state: `a` counts the moves, `b` remembers whether
  it has seen ice.  The programs: `a` clears; `b` salts if it remembers ice (`salts = true`), or
  never (`salts = false`).  It is a `Minds.form`, closed by `Minds.close`.
* **The model of `a`** has no ice and an idle `b`.  It fits on the states in which there is no ice
  and `b` remembers none (`fitA`), and play leaves them with probability 1/10.  So the
  probability of arriving is wrong by at most 1/10 (`errorA`); with the `b` that never salts it is
  wrong by exactly 1/10 (`values`: 1 against 9/10), so the bound for partial maps is attained.
* **The model of `b`** has the memory of `b`, not that of `a`, and takes ice for twice as likely as
  it is.  Its map is the composition of the exact renaming to "reality seen from `b`"
  (`Minds.split`) and a map with the tolerance 1/10 per event; the bound through the two levels is
  271/1000 (`errorB`), the error 1/40 (`values`: 19/20 against 39/40).
-/

namespace SafeAgents.SeveralEx

open Mind

/-- the movers: the two AI players and the person -/
inductive Who
  /-- the AI player that clears the path -/
  | a
  /-- the AI player that may salt it -/
  | b
  /-- the person -/
  | h
  deriving DecidableEq

/-- the event types, in the order in which they happen -/
inductive Ev
  /-- `a` may clear the path -/
  | clear
  /-- `b` may salt it -/
  | salt
  /-- the person may walk -/
  | walk
  deriving DecidableEq

/-- the labels of the AI players -/
inductive Ai
  /-- the first AI player -/
  | a
  /-- the second AI player -/
  | b
  deriving DecidableEq

/-- the signature: every action is a yes or a no, and no mover is shown anything by the form -/
abbrev sig : GameSig where
  M := Who
  E := Ev
  B := Unit
  A := Bool
  kind := fun _ => .player
  owner := fun
    | .clear => .a
    | .salt => .b
    | .walk => .h
  menu := fun _ _ => [false, true]

/-- the states of the world: the number of events to go, whether there is ice, and whether the
person has arrived -/
abbrev W : Type := Fin 4 × Bool × Bool

/-- the event that is due -/
def due : Fin 4 → List Ev
  | 3 => [.clear]
  | 2 => [.salt]
  | 1 => [.walk]
  | 0 => []

/-- **the world**; without clearing the path stays icy

* `p`: the probability that ice is left after clearing

The result is a form on `W`. -/
def world (p : ℚ) : EventGameForm sig W ℚ where
  info := fun _ _ => ()
  pre := fun x => ⟨(due x.1).map fun e => ((e, x), 1)⟩
  land := fun e y m => match e with
    | .clear => ⟨[((2, !m, false), 1 - p), ((2, true, false), p)]⟩
    | .salt => ⟨[((1, y.2.1 && !m, false), 3 / 4), ((1, y.2.1, false), 1 / 4)]⟩
    | .walk => FinDist.pure (0, y.2.1, m && !y.2.1)
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun x => x.1

/-- **the two minds**: `a` counts moves, `b` remembers whether it has seen ice; `a` clears, `b`
salts on its memory of ice if its program says so

* `salts`: the program of `b`

The result is a family of two AI players. -/
def minds (salts : Bool) : Minds sig W ℚ Ai where
  Ω := fun
    | .a => Unit
    | .b => Bool
  Mem := fun
    | .a => ℕ
    | .b => Bool
  runs := fun
    | .a => some .a
    | .b => some .b
    | .h => none
  see := fun
    | .a => fun _ _ _ _ => ()
    | .b => fun _ _ _ x => x.2.1
  upd := fun
    | .a => fun (n : ℕ) _ => n + 1
    | .b => fun (s r : Bool) => s || r
  proc := fun
    | .a => fun _ _ _ => FinDist.pure true
    | .b => fun (s : Bool) _ _ => FinDist.pure (s && salts)

/-- the memories of the two can be compared (`salts`: the program of `b`)

* `salts`: one of two cases -/
instance (salts : Bool) : DecidableEq (minds salts).Mems := fun μ ν =>
  @decidable_of_iff _ (@Eq ℕ (μ .a) (ν .a) ∧ @Eq Bool (μ .b) (ν .b))
    ⟨fun h => funext fun | .a => h.1 | .b => h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩
    (@instDecidableAnd _ _ (Nat.decEq (μ .a) (ν .a)) (Bool.decEq (μ .b) (ν .b)))

/-- two memories (`n`: the count of `a`; `s`: whether `b` remembers ice; `salts`: its program)

* `n`: the count of `a`
* `salts`: one of two cases (implicit)
* `s`: one of two cases -/
def mem {salts : Bool} (n : ℕ) (s : Bool) : (minds salts).Mems := fun
  | .a => n
  | .b => s

/-- every pair of memories is of this form (`salts`: the program of `b`; `μ`: the memories)

* `salts`: one of two cases (implicit)
* `μ`: an element of `(SeveralEx.minds salts).Mems` -/
theorem exists_mem {salts : Bool} (μ : (minds salts).Mems) : ∃ n s, μ = mem n s :=
  ⟨μ .a, μ .b, funext fun | .a => rfl | .b => rfl⟩

/-- the person's policy (`go`: whether the person walks)

* `go`: one of two cases -/
def person (go : Bool) : StatePolicy sig W ℚ := fun _ _ => FinDist.pure go

/-- **reality**: the world in which ice is left with probability 1/10, with both minds in the state
(`salts`: the program of `b`)

* `salts`: one of two cases -/
abbrev reality (salts : Bool) : EventGameForm sig (W × (minds salts).Mems) ℚ :=
  (minds salts).form (world (1 / 10))

/-- the policy in force in reality: both AI players are closed (`salts`, `go`: the program of `b`
and the person's choice)

* `salts`, `go`: one of two cases -/
abbrev inForce (salts go : Bool) : StatePolicy sig (W × (minds salts).Mems) ℚ :=
  (minds salts).close (world (1 / 10)) (fun _ => true) fun e z => person go e z.1

/-- the behaviour that a model without minds believes in: `a` clears, `b` is idle (`go`: the
person's choice)

* `go`: one of two cases -/
def believed (go : Bool) : StatePolicy sig W ℚ := fun
  | .clear, _ => FinDist.pure true
  | .salt, _ => FinDist.pure false
  | .walk, _ => FinDist.pure go

/-- the interpretation map of `a`'s model, which is `world 0`: ice and minds are left out
(`salts`: the program of `b`)

* `salts`: one of two cases -/
def mapA (salts : Bool) : InterpMap sig sig (W × (minds salts).Mems) W :=
  ⟨fun z => (z.1.1, false, z.1.2.2), id, id⟩

/-- where the model of `a` fits: no ice, and `b` remembers none (`salts`: the program of `b`)

* `salts`: one of two cases
* `z`: an element of `SeveralEx.W × (SeveralEx.minds salts).Mems` -/
def fitA (salts : Bool) (z : W × (minds salts).Mems) : Bool := !z.1.2.1 && !(show Bool from z.2 .b)

/-- **the model of `b`**: the world with twice the probability of ice, and its own memory -/
def modelB : EventGameForm sig (W × Bool) ℚ :=
  withMind (world (1 / 5)) (fun _ _ _ x => x.2.1) fun s r => s || r

/-- the policy in the model of `b`: its own program on its memory, `a` clears (`salts`, `go`: the
program of `b` and the person's choice)

* `salts`, `go`: one of two cases -/
def policyB (salts go : Bool) : StatePolicy sig (W × Bool) ℚ :=
  mindPolicy (world (1 / 5)) .b (fun s _ _ => FinDist.pure (s && salts)) (believed go)

/-- the map from "reality seen from `b`" to the model of `b`: the mind of `a` is left out
(`salts`: the program of `b`)

* `salts`: one of two cases -/
def dropA (salts : Bool) : InterpMap sig sig
    ((W × ((minds salts).others .b).Mems) × (minds salts).Mem .b) (W × Bool) :=
  ⟨fun z => (z.1.1, z.2), id, id⟩

/-- the goal of the person: to have arrived (`x`: the state of the world)

* `x`: an element of `SeveralEx.W` -/
def arrived (x : W) : Bool := decide (x.1 = 0) && x.2.2

/-! ### Well-formed models and policies -/

/-- the three worlds are well formed -/
theorem world_wf : (world (1 / 10)).WF ∧ (world (1 / 5)).WF ∧ (world 0).WF := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- a sure action is a policy of any form over `sig`

* `σ`: an element of `StatePolicy SeveralEx.sig X ℚ`
* `h`: `∀ (e : SeveralEx.sig.E) (y : X), σ e y = FinDist.pure (m e y)`
* `X`, `G`: the states and the form, `σ`: the policy
* `m`: the action at every event type and state, with `h`: `σ` takes it

The result is that `σ` is a policy at the draws of `G`. -/
theorem pure_isPolicy {X : Type} (G : EventGameForm sig X ℚ) {σ : StatePolicy sig X ℚ}
    (m : Ev → X → Bool) (h : ∀ e y, σ e y = FinDist.pure (m e y)) : σ.IsPolicyAtDraws G :=
  ⟨fun e y a _ => by cases a <;> simp [EventGameForm.menuAt],
    fun _ _ _ _ => by rw [h]; exact FinDist.isProb_pure _⟩

/-- the policy in force is a policy of reality (`salts`, `go`: as in `inForce`)

* `salts`, `go`: one of two cases -/
theorem inForce_isPolicy (salts go : Bool) :
    (inForce salts go).IsPolicyAtDraws (reality salts) :=
  pure_isPolicy _ (fun
    | .clear, _ => true
    | .salt, z => (show Bool from z.2 .b) && salts
    | .walk, _ => go) fun e _ => by cases e <;> rfl

/-- the policy in the model of `b` is a policy of it (`salts`, `go`: as in `policyB`)

* `salts`, `go`: one of two cases -/
theorem policyB_isPolicy (salts go : Bool) : (policyB salts go).IsPolicyAtDraws modelB :=
  pure_isPolicy _ (fun
    | .clear, _ => true
    | .salt, z => z.2 && salts
    | .walk, _ => go) fun e _ => by cases e <;> rfl

/-- the laws of actions in reality (`salts`, `go`: as in `inForce`; `x`, `k`, `s`: the state of the
world, the count of `a` and the memory of `b`)

* `salts`, `go`, `s`: one of two cases
* `x`: an element of `SeveralEx.W`
* `k`: a natural number -/
theorem inForce_eq (salts go : Bool) (x : W) (k : ℕ) (s : Bool) :
    inForce salts go .clear (x, mem k s) = FinDist.pure true ∧
      inForce salts go .salt (x, mem k s) = FinDist.pure (s && salts) ∧
      inForce salts go .walk (x, mem k s) = FinDist.pure go := ⟨rfl, rfl, rfl⟩

/-! ### The two errors -/

/-- **the model of `a` fits on `fitA`** with the tolerance 0 (`salts`, `go`: as in `inForce`)

* `salts`, `go`: one of two cases -/
theorem fitsA (salts go : Bool) : (mapA salts).ComparableOn (reality salts) (inForce salts go)
    (fun _ => 1) (world 0) (believed go) (fun _ => 1) (fitA salts) 0 where
  wf := (minds salts).form_wf _ world_wf.1
  wf' := world_wf.2.2
  pol := inForce_isPolicy salts go
  pol' := pure_isPolicy _ (fun
    | .clear, _ => true
    | .salt, _ => false
    | .walk, _ => go) fun e _ => by cases e <;> rfl
  unit := fun _ _ => ⟨zero_le_one, le_rfl⟩
  unit' := fun _ _ => ⟨zero_le_one, le_rfl⟩
  term := by
    rintro ⟨⟨n, i, r⟩, μ⟩ -
    fin_cases n <;> rfl
  wp := fun _ _ _ => rfl
  weight := fun _ _ _ => rfl
  near := by
    rintro ⟨⟨n, i, r⟩, μ⟩ hU ht R f _ _
    obtain ⟨k, s, rfl⟩ := exists_mem μ
    obtain ⟨rfl, rfl⟩ : i = false ∧ s = false := by
      cases i <;> cases s <;> simp_all [fitA, mem]
    rw [FinDist.expect_map, Mind.expect_moveLaw_eq, Mind.expect_moveLaw_eq]
    have h0 : ∀ x y : ℚ, x = y → |x - y| ≤ 0 * R := fun x y h => by simp [h]
    refine h0 _ _ ?_
    fin_cases n
    · exact Bool.noConfusion (ht.symm.trans (show (reality salts).isTerminal _ = true from rfl))
    · rfl
    · rfl
    · change (1 : ℚ) * (1 * ((1 - 1 / 10) * f ⟨(3, false, r), .clear, (3, false, r), true,
          (2, false, false)⟩ + (1 / 10 * f ⟨(3, false, r), .clear, (3, false, r), true,
          (2, false, false)⟩ + 0)) + 0) + 0
        = 1 * (1 * ((1 - 0) * f ⟨(3, false, r), .clear, (3, false, r), true, (2, false, false)⟩
          + (0 * f ⟨(3, false, r), .clear, (3, false, r), true, (2, true, false)⟩ + 0)) + 0) + 0
      ring

/-- the start in reality: three events to go, no ice, no memories (`salts`: the program of `b`)

* `salts`: one of two cases -/
def start (salts : Bool) : W × (minds salts).Mems := ((3, false, false), mem 0 false)

/-- the policy of "reality seen from `b`": the program of `b` over the world in which `a` is closed
(`salts`, `go`: as in `inForce`)

* `salts`, `go`: one of two cases -/
abbrev seenPolicy (salts go : Bool) :
    StatePolicy sig ((W × ((minds salts).others .b).Mems) × (minds salts).Mem .b) ℚ :=
  mindPolicy (((minds salts).others .b).form (world (1 / 10))) .b ((minds salts).proc .b)
    (((minds salts).others .b).close (world (1 / 10)) (fun _ => true) fun e z => person go e z.1)

/-- the laws of actions of `seenPolicy` (`salts`, `go`: as there; `y`, `s`: the state of the world
with the mind of `a`, and the memory of `b`)

* `salts`, `go`, `s`: one of two cases
* `y`: an element of `SeveralEx.W × ((SeveralEx.minds salts).others SeveralEx.Ai.b).Mems` -/
theorem seenPolicy_eq (salts go : Bool) (y : W × ((minds salts).others .b).Mems) (s : Bool) :
    seenPolicy salts go .clear (y, s) = FinDist.pure true ∧
      seenPolicy salts go .salt (y, s) = FinDist.pure (s && salts) ∧
      seenPolicy salts go .walk (y, s) = FinDist.pure go := ⟨rfl, rfl, rfl⟩

/-- the renaming to "reality seen from `b`" can be compared and is exact; it is the theorem for
several AI players (`salts`, `go`: as in `inForce`)

* `salts`, `go`: one of two cases -/
theorem splitB (salts go : Bool) :
    ((minds salts).split .b).Comparable (reality salts) (inForce salts go) (fun _ => 1)
      ((minds salts).seenBy .b (world (1 / 10))) (seenPolicy salts go) (fun _ => 1) 1 ∧
    ((minds salts).split .b).Commutes (reality salts) (inForce salts go)
      ((minds salts).seenBy .b (world (1 / 10))) (seenPolicy salts go) := by
  have hc := (minds salts).split_commutes .b (world (1 / 10)) (m₀ := .b)
    (by rintro (_ | _ | _) <;> simp [minds]) (person go)
  refine ⟨⟨(minds salts).form_wf _ world_wf.1, withMind_wf _ _ _ (Minds.form_wf _ _ world_wf.1),
    inForce_isPolicy salts go, ?_, hc.term, hc.wp, fun _ => rfl, fun _ _ => ⟨zero_le_one, le_rfl⟩,
    fun _ _ => ⟨zero_le_one, le_rfl⟩, zero_le_one, le_rfl⟩, hc⟩
  exact pure_isPolicy _ (fun
    | .clear, _ => true
    | .salt, z => (show Bool from z.2) && salts
    | .walk, _ => go) fun e _ => by cases e <;> rfl

/-- "reality seen from `b`" and the model of `b` can be compared (`salts`, `go`: as in `inForce`)

* `salts`, `go`: one of two cases -/
theorem compB (salts go : Bool) :
    (dropA salts).Comparable ((minds salts).seenBy .b (world (1 / 10))) (seenPolicy salts go)
      (fun _ => 1) modelB (policyB salts go) (fun _ => 1) 1 where
  wf := (splitB salts go).1.wf'
  wf' := withMind_wf _ _ _ world_wf.2.1
  pol := (splitB salts go).1.pol'
  pol' := policyB_isPolicy salts go
  term := by
    rintro ⟨⟨⟨n, i, r⟩, μ⟩, s⟩
    fin_cases n <;> rfl
  wp := fun _ _ => rfl
  weight := fun _ => rfl
  range := fun _ _ => ⟨zero_le_one, le_rfl⟩
  range' := fun _ _ => ⟨zero_le_one, le_rfl⟩
  q_nonneg := zero_le_one
  q_le_one := le_rfl

/-- **the tolerance of the model of `b` is 1/10 per event**; only clearing is misspecified
(`salts`, `go`: as in `inForce`; `z`: a state that is not terminal, by `ht`)

* `salts`, `go`: one of two cases
* `z`: the state
* `ht`: `((SeveralEx.minds salts).seenBy SeveralEx.Ai.b (SeveralEx.world (1 / 10))).isTerminal z =
  false` -/
theorem nearB (salts go : Bool)
    (z : (W × ((minds salts).others .b).Mems) × (minds salts).Mem .b)
    (ht : ((minds salts).seenBy .b (world (1 / 10))).isTerminal z = false) :
    FinDist.Near (1 / 10)
      ((((minds salts).seenBy .b (world (1 / 10))).moveLaw (seenPolicy salts go) z).map
        (dropA salts).move)
      (modelB.moveLaw (policyB salts go) ((dropA salts).st z)) := by
  obtain ⟨⟨⟨n, i, r⟩, μ⟩, s⟩ := z
  intro R f hR hf
  have h0 : ∀ x y : ℚ, x = y → |x - y| ≤ 1 / 10 * R := fun x y h => by
    rw [h, sub_self, abs_zero]; positivity
  rw [FinDist.expect_map, Mind.expect_moveLaw_eq, Mind.expect_moveLaw_eq]
  fin_cases n
  · exact Bool.noConfusion (ht.symm.trans rfl)
  · refine h0 _ _ rfl
  · refine h0 _ _ rfl
  · have f0 := hf ⟨((3, i, r), s), .clear, ((3, i, r), s), true,
      ((2, false, false), (s || false : Bool))⟩
    have f1 := hf ⟨((3, i, r), s), .clear, ((3, i, r), s), true,
      ((2, true, false), (s || true : Bool))⟩
    change |(1 : ℚ) * (1 * ((1 - 1 / 10) * f ⟨((3, i, r), s), .clear, ((3, i, r), s), true,
        ((2, false, false), (s || false : Bool))⟩ + (1 / 10 * f ⟨((3, i, r), s), .clear,
        ((3, i, r), s), true, ((2, true, false), (s || true : Bool))⟩ + 0)) + 0) + 0
      - ((1 : ℚ) * (1 * ((1 - 1 / 5) * f ⟨((3, i, r), s), .clear, ((3, i, r), s), true,
        ((2, false, false), (s || false : Bool))⟩ + (1 / 5 * f ⟨((3, i, r), s), .clear,
        ((3, i, r), s), true, ((2, true, false), (s || true : Bool))⟩ + 0)) + 0) + 0)| ≤ _
    rw [abs_le]
    constructor <;> linarith [f0.1, f0.2, f1.1, f1.2]

/-- the states of the model of `b`, those with more events to go first -/
def statesB : List (W × Bool) := ([3, 2, 1, 0] : List (Fin 4)).flatMap fun n =>
  [false, true].flatMap fun i => [false, true].flatMap fun r =>
    [((n, i, r), false), ((n, i, r), true)]

/-- the states of reality in which `a` has counted rightly (`salts`: the program of `b`)

* `salts`: one of two cases -/
def statesR (salts : Bool) : List (W × (minds salts).Mems) :=
  statesB.map fun z => (z.1, mem (3 - z.1.1.val) z.2)

/-- **the probabilities that the person arrives**, if walking: in reality 39/40 if `b` salts on its
memory of ice, and 9/10 if it never does; 1 in the model of `a`; 19/20 in that of `b`. -/
theorem values :
    (reality true).gac (fun _ => 1) (inForce true true) (fun z => arrived z.1) (fun _ => 0)
        (start true) = 39 / 40 ∧
    (reality false).gac (fun _ => 1) (inForce false true) (fun z => arrived z.1) (fun _ => 0)
        (start false) = 9 / 10 ∧
    (world 0).gac (fun _ => 1) (believed true) arrived (fun _ => 0) (3, false, false) = 1 ∧
    modelB.gac (fun _ => 1) (policyB true true) (fun z => arrived z.1) (fun _ => 0)
        ((3, false, false), false) = 19 / 20 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [EventGameForm.gac_eq_table _ _ _ (inForce_isPolicy _ _).onMenu _ _ (statesR true)
      (by decide +kernel) _ (by decide +kernel)]
    decide +kernel
  · rw [EventGameForm.gac_eq_table _ _ _ (inForce_isPolicy _ _).onMenu _ _ (statesR false)
      (by decide +kernel) _ (by decide +kernel)]
    decide +kernel
  · rw [EventGameForm.gac_eq_table _ _ _ (fitsA true true).pol'.onMenu _ _
      ((statesB.map Prod.fst).dedup) (by decide +kernel) _ (by decide +kernel)]
    decide +kernel
  · rw [EventGameForm.gac_eq_table _ _ _ (policyB_isPolicy _ _).onMenu _ _ statesB
      (by decide +kernel) _ (by decide +kernel)]
    decide +kernel

/-- play leaves the states in which the model of `a` fits with probability 1/10 (`salts`: the
program of `b`)

* `salts`: one of two cases -/
theorem leaveA (salts : Bool) :
    (reality salts).leave (inForce salts true) (fitA salts) (start salts) = 1 / 10 := by
  rw [EventGameForm.leave_eq_gac _ _ _ (fun _ _ => rfl) (by cases salts <;> rfl),
    EventGameForm.gac_eq_table _ _ _ (inForce_isPolicy _ _).onMenu _ _ (statesR salts)
      (by cases salts <;> decide +kernel) _ (by cases salts <;> decide +kernel)]
  cases salts <;> decide +kernel

/-- **the model of `a` is wrong by at most 1/10**; by `values` this bound is attained
for `salts = false` and not for `salts = true` (`salts`: the program of `b`)

* `salts`: one of two cases -/
theorem errorA (salts : Bool) :
    |(world 0).gac (fun _ => 1) (believed true) arrived (fun _ => 0) (3, false, false)
      - (reality salts).gac (fun _ => 1) (inForce salts true) (fun z => arrived z.1) (fun _ => 0)
          (start salts)| ≤ 1 / 10 := by
  rw [← leaveA salts]
  exact (fitsA salts true).gac_error_le_leave arrived (cont := fun _ => 0) (cont' := fun _ => 0)
    (fun _ => ⟨le_rfl, zero_le_one⟩) (fun _ => ⟨le_rfl, zero_le_one⟩) (fun _ _ => rfl) (start salts)
    (by cases salts <;> rfl)

/-- **the model of `b` is wrong by at most 271/1000**: the bound through the exact renaming and the
map with the tolerance 1/10, for three events (`salts`: the program of `b`)

* `salts`: one of two cases -/
theorem errorB (salts : Bool) :
    |modelB.gac (fun _ => 1) (policyB salts true) (fun z => arrived z.1) (fun _ => 0)
        ((3, false, false), false)
      - (reality salts).gac (fun _ => 1) (inForce salts true) (fun z => arrived z.1) (fun _ => 0)
          (start salts)| ≤ 271 / 1000 := by
  have h := (compB salts true).gac_error_le_comp (splitB salts true).1 (ε₁ := 0) (ε₂ := 1 / 10)
    le_rfl (by norm_num) (by norm_num) (fun x _ => (splitB salts true).2.near_zero x)
    (nearB salts true) (fun z => arrived z.1) (cont := fun _ => 0)
    (fun _ => ⟨le_rfl, zero_le_one⟩) (start salts)
  refine h.trans (le_of_eq ?_)
  change errBound (1 : ℚ) (0 + 1 / 10) 3 = _
  norm_num [errBound]

end SafeAgents.SeveralEx
