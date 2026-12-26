import SafeAgents.Mind.Code

/-!
# Which references between codes allow inner models to be evaluated (task 5.4, HX-4)

The standing hypothesis on codes is stated in `SafeAgents/Mind/Code.lean` as `RefersBelow lt` with
`lt` well-founded.  This file shows what it asks, and states variants that can be met.

* **The start state.**  `isEmpty_of_refersBelow`: since every state holds a code and the start
  state counts, `RefersBelow lt` with `lt` well-founded holds only if there is no code at all;
  `not_refersBelow_of_start` is the natural case, a model that starts in the state holding its own
  code.  A theorem that assumes both holds only emptily.
* **References after the start.**  `RefersAfter`: only states reached by at least one move count,
  and a state may hold no code.  `refers_iff_after`: the start state is the whole difference.
* **Well nested.**  `WellNested R`: there is no infinite chain of codes, each read by the one
  before.  `wellNested_iff_exists_order`: this is the existence of a well-founded order, whatever
  the order; `wellNested_iff_no_cycle`: for finitely many codes, no code contains itself, not even
  through others; `regress_not_wellNested`: for infinitely many codes this is not enough.
* **Evaluation along the references.**  For a step `Φ` that reads only the codes referred to
  (`ReadsOnly`): `solution_unique`, `existsUnique_solution`; `innerBelow`, built with `evalInner`,
  with its equation `innerBelow_eq`, and `innerBelow_irrel` (the order does not matter).
* **The hypothesis is the right one.**  `wellNested_iff_existsUnique`: `WellNested R` holds if and
  only if every step that reads along `R` has exactly one solution.
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D C β : Type}

/-! ### The start state counts in `RefersBelow` -/

/-- **`RefersBelow` with a well-founded order holds only if there is no code**: the start state of
the meaning of `c` holds a code, which is then below `c`, and so on without end.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  meanings
* `C`: the codes
* `[Zero K]`: the 0 of the weights (for the moves)
* `cs`: the meaning map
* `start`: the start state of the meaning of each code (any)
* `codeOf`: the code held in each state (any)
* `lt`: the order on the codes
* `wf`: `lt` is well founded
* `h`: every code refers only to codes below it

The result is `IsEmpty C`. -/
theorem isEmpty_of_refersBelow [Zero K] (cs : CodeSpec C S X K D) (start : C → X)
    (codeOf : X → C) {lt : C → C → Prop} (wf : WellFounded lt)
    (h : RefersBelow cs start codeOf lt) : IsEmpty C := by
  refine ⟨fun c => ?_⟩
  induction c using wf.induction with
  | _ c ih => exact ih _ (h c _ ⟨start c, Relation.ReflTransGen.refl, rfl⟩)

/-- **the natural case**: if the meaning of one code starts in a state that holds this code, then
`RefersBelow` fails for every well-founded order.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  meanings
* `C`: the codes
* `[Zero K]`: the 0 of the weights (for the moves)
* `cs`: the meaning map
* `start`: the start state of the meaning of each code
* `codeOf`: the code held in each state
* `c`: the code
* `h`: the start state of `c` holds `c`
* `lt`: the order on the codes
* `wf`: `lt` is well founded

The result is `¬ RefersBelow cs start codeOf lt`. -/
theorem not_refersBelow_of_start [Zero K] (cs : CodeSpec C S X K D) (start : C → X)
    (codeOf : X → C) {c : C} (h : codeOf (start c) = c) {lt : C → C → Prop}
    (wf : WellFounded lt) : ¬ RefersBelow cs start codeOf lt :=
  fun hb => refers_irrefl_of_wf wf hb c (refers_of_start cs start codeOf c h)

/-! ### References after the start -/

/-- **`c` refers to `c'` after the start**: some state reached in the meaning of `c` by at least
one move holds `c'`.

These are the codes at the landing states of the moves, which a contribution of a move can read.
A state may hold no code (`none`), so that the innermost models can have moves too: if every state
held a code, a code that refers to none would mean a model without any move.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  meanings
* `C`: the codes
* `[Zero K]`: the 0 of the weights (for the moves, `Succ`)
* `cs`: the meaning map
* `start`: the start state of the meaning of each code
* `codeOf`: the code held in each state, if any
* `c`: the code whose meaning is searched
* `c'`: the code referred to

The result is the proposition: some `x` with `codeOf x = some c'` is reached in `cs.mean c` from
`start c` by one move or more. -/
def RefersAfter [Zero K] (cs : CodeSpec C S X K D) (start : C → X) (codeOf : X → Option C)
    (c c' : C) : Prop :=
  ∃ x, Relation.TransGen (cs.mean c).Succ (start c) x ∧ codeOf x = some c'

/-- the references of `Refers` are the code at the start state and the references after the start.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  meanings
* `C`: the codes
* `[Zero K]`: the 0 of the weights (for the moves)
* `cs`: the meaning map
* `start`: the start state of the meaning of each code
* `codeOf`: the code held in each state (every state holds one)
* `c`: the code whose meaning is searched
* `c'`: the code referred to

The result is: `c` refers to `c'` iff the start state of `c` holds `c'` or `c` refers to `c'` after
the start. -/
theorem refers_iff_after [Zero K] (cs : CodeSpec C S X K D) (start : C → X) (codeOf : X → C)
    (c c' : C) : Refers cs start codeOf c c' ↔
      codeOf (start c) = c' ∨ RefersAfter cs start (fun x => some (codeOf x)) c c' := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 hx with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr ⟨x, h, rfl⟩
  · rintro (h | ⟨x, hx, h⟩)
    · exact ⟨_, Relation.ReflTransGen.refl, h⟩
    · exact ⟨x, hx.to_reflTransGen, Option.some.inj h⟩

/-! ### Well nested codes -/

/-- **the codes are well nested along `R`**: there is no infinite chain `c₀, c₁, …` in which each
code reads the next.

It speaks of the references alone and names no order, since every order that contains them does
(`wellNested_iff_exists_order`).

* `C`: the codes
* `R`: the references: `R c c'` says that `c` reads `c'` (for example `RefersAfter`)

The result is the proposition that the relation "`c'` is read by `c`" is well founded. -/
def WellNested (R : C → C → Prop) : Prop := WellFounded fun c' c => R c c'

/-- the codes are well nested iff some well-founded order has every code read below its reader.

* `C`: the codes
* `R`: the references

The result is the equivalence of `WellNested R` and the existence of a well-founded `lt` with
`lt c' c` whenever `R c c'`. -/
theorem wellNested_iff_exists_order (R : C → C → Prop) :
    WellNested R ↔ ∃ lt : C → C → Prop, WellFounded lt ∧ ∀ c c', R c c' → lt c' c :=
  ⟨fun h => ⟨_, h, fun _ _ hr => hr⟩,
    fun ⟨_, wf, h⟩ => Subrelation.wf (fun {_ _} hr => h _ _ hr) wf⟩

/-- **finitely many codes are well nested iff no code contains itself**, directly or through
other codes.

* `C`: the codes
* `[Finite C]`: there are finitely many
* `R`: the references

The result is the equivalence of `WellNested R` and the absence of a chain of references from a
code back to itself. -/
theorem wellNested_iff_no_cycle [Finite C] (R : C → C → Prop) :
    WellNested R ↔ ∀ c, ¬ Relation.TransGen R c c := by
  constructor
  · intro h c hc
    exact not_rel_self_of_wf (WellFounded.transGen h) c (Relation.transGen_swap.2 hc)
  · intro h
    have : IsTrans C fun a b => Relation.TransGen R b a := ⟨fun _ _ _ hab hbc => hbc.trans hab⟩
    have : Std.Irrefl fun a b => Relation.TransGen R b a := ⟨h⟩
    exact Subrelation.wf (fun {_ _} hr => Relation.TransGen.single hr)
      (Finite.wellFounded_of_trans_of_irrefl fun a b => Relation.TransGen R b a)

/-- without finiteness the absence of cycles is not enough: if the code `n` reads the code `n + 1`,
no code contains itself, and still the models are nested without end.

The result is: no chain of references leads from a number back to itself, and the codes are not
well nested. -/
theorem regress_not_wellNested :
    (∀ n : ℕ, ¬ Relation.TransGen (fun n m : ℕ => m = n + 1) n n) ∧
      ¬ WellNested fun n m : ℕ => m = n + 1 := by
  constructor
  · have key : ∀ a b : ℕ, Relation.TransGen (fun n m : ℕ => m = n + 1) a b → a < b := by
      intro a b h
      induction h with
      | single h => omega
      | tail _ h ih => omega
    exact fun n h => lt_irrefl n (key n n h)
  · intro h
    have : ∀ _ : ℕ, False := fun n => by
      induction n using h.induction with
      | _ n ih => exact ih (n + 1) rfl
    exact this 0

/-! ### Evaluation along the references -/

/-- **the step `Φ` reads only along `R`**: the new value of `c` depends on the old values only at
the codes that `c` reads.

It is `RankLocal` of the core with references in the place of a rank.

* `C`: the codes
* `β`: the values
* `R`: the references
* `Φ`: the step: the value of `c` from the values of all codes

The result is the proposition: old values that agree at the codes read by `c` give the same new
value of `c`, for every `c`. -/
def ReadsOnly (R : C → C → Prop) (Φ : C → (C → β) → β) : Prop :=
  ∀ c q q', (∀ c', R c c' → q c' = q' c') → Φ c q = Φ c q'

/-- **uniqueness**: well nested codes have at most one solution of `q c = Φ c q`.

* `C`: the codes
* `β`: the values
* `R`: the references
* `hW`: the codes are well nested along `R`
* `Φ`: the step
* `hΦ`: `Φ` reads only along `R`
* `q`, `q'`: two solutions
* `hq`, `hq'`: they solve the equation

The result is `q = q'`. -/
theorem solution_unique {R : C → C → Prop} (hW : WellNested R) {Φ : C → (C → β) → β}
    (hΦ : ReadsOnly R Φ) {q q' : C → β} (hq : ∀ c, q c = Φ c q) (hq' : ∀ c, q' c = Φ c q') :
    q = q' := by
  funext c
  induction c using hW.induction with
  | _ c ih => rw [hq c, hq' c]; exact hΦ c q q' ih

open Classical in
/-- **the inner evaluation along an order**: `evalInner` for a step on the values of all codes;
where `lt` does not put a code below `c`, the step of `c` finds the default value there.

* `C`: the codes
* `β`: the values
* `lt`: the order on the codes
* `wf`: `lt` is well founded
* `Φ`: the step: the value of `c` from the values of all codes
* `bot`: the default values (they do not matter where the order contains the references,
  `innerBelow_irrel`)

The result is the value of every code, a function `C → β`. -/
noncomputable def innerBelow {lt : C → C → Prop} (wf : WellFounded lt) (Φ : C → (C → β) → β)
    (bot : C → β) : C → β :=
  evalInner wf fun c rec => Φ c fun c' => if h : lt c' c then rec c' h else bot c'

/-- **existence**: the inner evaluation solves the equation, if the order contains the references.

* `C`: the codes
* `β`: the values
* `R`: the references
* `lt`: the order on the codes
* `wf`: `lt` is well founded
* `hlt`: every code read by `c` is below `c`
* `Φ`: the step
* `hΦ`: `Φ` reads only along `R`
* `bot`: the default values
* `c`: the code

The result is `innerBelow wf Φ bot c = Φ c (innerBelow wf Φ bot)`. -/
theorem innerBelow_eq {R lt : C → C → Prop} (wf : WellFounded lt)
    (hlt : ∀ c c', R c c' → lt c' c) {Φ : C → (C → β) → β} (hΦ : ReadsOnly R Φ) (bot : C → β)
    (c : C) : innerBelow wf Φ bot c = Φ c (innerBelow wf Φ bot) := by
  conv_lhs => unfold innerBelow
  rw [evalInner_eq]
  exact hΦ c _ _ fun c' hc' => dite_eq_left (hlt c c' hc')

/-- **existence and uniqueness of inner values** for well nested codes.

* `C`: the codes
* `β`: the values
* `[Nonempty β]`: there is a value (for the default)
* `R`: the references
* `hW`: the codes are well nested along `R`
* `Φ`: the step
* `hΦ`: `Φ` reads only along `R`

The result is that exactly one `q` satisfies `q c = Φ c q` at every code. -/
theorem existsUnique_solution [Nonempty β] {R : C → C → Prop} (hW : WellNested R)
    {Φ : C → (C → β) → β} (hΦ : ReadsOnly R Φ) : ∃! q : C → β, ∀ c, q c = Φ c q := by
  obtain ⟨b⟩ := ‹Nonempty β›
  refine ⟨innerBelow hW Φ fun _ => b, innerBelow_eq hW (fun _ _ hr => hr) hΦ _, fun q hq => ?_⟩
  exact solution_unique hW hΦ hq (innerBelow_eq hW (fun _ _ hr => hr) hΦ _)

/-- **the order does not matter**: two well-founded orders that contain the references give the
same inner evaluation, with any default values.

* `C`: the codes
* `β`: the values
* `R`: the references
* `lt`, `lt'`: the two orders
* `wf`, `wf'`: they are well founded
* `hlt`, `hlt'`: they contain the references
* `Φ`: the step
* `hΦ`: `Φ` reads only along `R`
* `bot`, `bot'`: the two default values

The result is `innerBelow wf Φ bot = innerBelow wf' Φ bot'`. -/
theorem innerBelow_irrel {R lt lt' : C → C → Prop} (wf : WellFounded lt) (wf' : WellFounded lt')
    (hlt : ∀ c c', R c c' → lt c' c) (hlt' : ∀ c c', R c c' → lt' c' c)
    {Φ : C → (C → β) → β} (hΦ : ReadsOnly R Φ) (bot bot' : C → β) :
    innerBelow wf Φ bot = innerBelow wf' Φ bot' :=
  solution_unique ((wellNested_iff_exists_order R).2 ⟨lt, wf, hlt⟩) hΦ
    (innerBelow_eq wf hlt hΦ bot) (innerBelow_eq wf' hlt' hΦ bot')

/-! ### The hypothesis is the right one -/

open Classical in
/-- the step "some code that `c` reads has the value true" (a test step, for the converses).

* `C`: the codes
* `R`: the references
* `c`: the code
* `q`: the old truth values

The result is the new truth value of `c`. -/
noncomputable def chainStep (R : C → C → Prop) (c : C) (q : C → Bool) : Bool :=
  decide (∃ c', R c c' ∧ q c' = true)

/-- the test step reads only along `R`.

* `C`: the codes
* `R`: the references

The result is `ReadsOnly R (chainStep R)`. -/
theorem chainStep_readsOnly (R : C → C → Prop) : ReadsOnly R (chainStep R) := by
  intro c q q' h
  unfold chainStep
  congr 1
  exact propext (exists_congr fun c' => and_congr_right fun hr => by rw [h c' hr])

/-- "false everywhere" solves the test step.

* `C`: the codes
* `R`: the references
* `c`: the code

The result is `false = chainStep R c (fun _ => false)`. -/
theorem chainStep_false (R : C → C → Prop) (c : C) :
    false = chainStep R c fun _ => false := by
  simp [chainStep]

/-- **well nested is exactly what inner evaluation needs**: the codes are well nested along `R` if
and only if every step that reads along `R` has exactly one solution (truth values are enough).

So no weaker hypothesis on the references serves for all quantities; for one quantity a solution
can exist without it (the fixed-point construction, `SafeAgents/Mind/CodeFixedPoint.lean`).

* `C`: the codes
* `R`: the references

The result is the equivalence. -/
theorem wellNested_iff_existsUnique (R : C → C → Prop) :
    WellNested R ↔ ∀ Φ : C → (C → Bool) → Bool, ReadsOnly R Φ →
      ∃! q : C → Bool, ∀ c, q c = Φ c q := by
  refine ⟨fun h Φ hΦ => existsUnique_solution h hΦ, fun h => ⟨fun c => ?_⟩⟩
  classical
  have hs : ∀ c, decide (¬ Acc (fun c' c => R c c') c)
      = chainStep R c fun c => decide (¬ Acc (fun c' c => R c c') c) := by
    intro c
    unfold chainStep
    congr 1
    refine propext ⟨fun hc => ?_, fun ⟨c', hr, hc'⟩ hc => ?_⟩
    · by_contra hn
      refine hc ⟨c, fun c' hr => ?_⟩
      by_contra hc'
      exact hn ⟨c', hr, by simpa using hc'⟩
    · exact (of_decide_eq_true hc') (hc.inv hr)
  have he := (h _ (chainStep_readsOnly R)).unique hs (chainStep_false R)
  by_contra hc
  simpa [hc] using congrFun he c

end Mind
end SafeAgents
