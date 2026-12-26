import SafeAgents.Levels.Revision

/-!
# A coarse model whose steps are read by functions, with state-wise optima (task 6.4)

`EventGameForm.readValue` (`SafeAgents/Levels/Revision.lean`) reads one step of a coarse model by a
function of the continuation values, under a fixed policy.  Here every step has such a reader (a
`StepReading`: the model's own landing law, an input, a sub-model, one end of a bracket), and the
action stage of some movers is a minimum or a maximum over the menu, state by state (question D11:
the optimiser observes the state).

* `optValue`: the value; `optValue_eq`: its defining equation; `readValue_eq_optValue`: the old
  reader is the case of one step and no optimiser.
* `optValue_mono`: readings that lie below others give values below, for every set of minimisers
  and maximisers.  All brackets of tasks 6.4 and 6.5 follow from it.
* `optValue_le_of_at`, `le_optValue_of_at`: it is enough to compare the readings at one vector, the
  values of the other recursion.
* `optValue_congr_on`: values on a set of states that the readings do not leave.

The names are proposals.  No reading and no rule for an unresolved choice is chosen here.
-/

namespace SafeAgents

open EventGameForm (Staged)

variable {S Ss : GameSig} {X Xs K D Ds : Type}

/-- **the comparison principle on the rank**: if one application of the operator to `u` stays on
one side of `u`, then so does the solution of the recursion.

* `X`, `β`: the states and the values
* `r`, `hrefl`, `htr`: a relation on the values, reflexive and transitive (in use `≤` or `≥`)
* `rank`, `F`, `hloc`: the rank and an operator that reads values of lower rank only
* `hmono`: `F` keeps the relation
* `bot`: the starting values of the recursion (irrelevant by `hloc`)
* `u`, `hu`: a vector with `r (F x u) (u x)` at every state
* `x`: the state

The result is `r (rankFix rank F bot x) (u x)`. -/
theorem rankFix_rel_of_step {β : Type} (r : β → β → Prop) (hrefl : ∀ a, r a a)
    (htr : ∀ a b c, r a b → r b c → r a c) {rank : X → ℕ} {F : X → (X → β) → β}
    (hloc : RankLocal rank F) (hmono : ∀ x v v', (∀ z, r (v z) (v' z)) → r (F x v) (F x v'))
    (bot u : X → β) (hu : ∀ x, r (F x u) (u x)) (x : X) : r (rankFix rank F bot x) (u x) := by
  rw [rankFix_unique hloc u _ fun z => rankFix_eq hloc bot z]
  have key : ∀ n x, r (rankRec F u n x) (u x) := by
    intro n
    induction n with
    | zero => exact fun x => hrefl _
    | succ n ih => intro x; exact htr _ _ _ (hmono x _ _ ih) (hu x)
  exact key _ x

/-! ## Readings of the steps -/

/-- **a reading of the steps**: for each step `(x; e, y, a)` the function of the continuation values
that gives the value after the action `a`.  The model's own landing law gives one
(`EventGameForm.ownRead`), an input `(c*, K*)` another, a sub-model beneath the step a third.

* `S`: the signature of the coarse model
* `X`: the coarse states
* `K`: the scalars, which are also the values

The result is the type of such families. -/
abbrev StepReading (S : GameSig) (X K : Type) : Type := X → S.E → X → S.A → (X → K) → K

/-- the steps of a model: the draw `(e, y)` is charged at `x` and `a` is on its menu.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Zero K]`: the weight 0
* `G`: the game form
* `x`, `e`, `y`, `a`: the source state, the event type, the pre-event state and the action

The result is a proposition. -/
def EventGameForm.IsStep [Zero K] (G : EventGameForm S X K D) (x : X) (e : S.E) (y : X)
    (a : S.A) : Prop :=
  (G.pre x).Charges (e, y) ∧ a ∈ G.menuAt e y

/-- the reading `R` lies below `R'` at every step of the model, also when the continuation values
rise; `G.ReadsLE R R` says that `R` is monotone.

* `S`, `X`, `K`, `D`, `[Zero K]`, `G`: as in `EventGameForm.IsStep`
* `[LE K]`: the order of the scalars
* `R`, `R'`: the two readings

The result is the proposition `v ≤ v' → R x e y a v ≤ R' x e y a v'` for all steps. -/
def EventGameForm.ReadsLE [Zero K] [LE K] (G : EventGameForm S X K D) (R R' : StepReading S X K) :
    Prop :=
  ∀ x e y a, G.IsStep x e y a → ∀ v v' : X → K, (∀ z, v z ≤ v' z) → R x e y a v ≤ R' x e y a v'

/-- every step is read at states of lower rank only (`EventGameForm.StepReadsBelow` at each step),
so that the recursion on the rank is well founded.

* `S`, `X`, `K`, `D`, `[Zero K]`, `G`: as in `EventGameForm.IsStep`
* `R`: the reading

The result is a proposition. -/
def EventGameForm.StepsReadBelow [Zero K] (G : EventGameForm S X K D) (R : StepReading S X K) :
    Prop :=
  ∀ x e y a, G.IsStep x e y a → G.StepReadsBelow x (R x e y a)

/-- the reading `R` with the one step `(x₀; e₀, y₀, a₀)` read by `F`.

* `S`, `X`, `K`: as in `StepReading`
* `[DecidableEq X]`: equality of states, to recognise the step
* `R`: the reading of all other steps
* `x₀`, `e₀`, `y₀`, `a₀`: the step, as in `EventGameForm.readValue`
* `F`: its new reader, a function of the continuation values

The result is a reading. -/
def StepReading.set [DecidableEq X] (R : StepReading S X K) (x₀ : X) (e₀ : S.E) (y₀ : X)
    (a₀ : S.A) (F : (X → K) → K) : StepReading S X K :=
  fun x e y a => if x = x₀ ∧ e = e₀ ∧ y = y₀ ∧ a = a₀ then F else R x e y a

/-! ## The value with state-wise optima -/

/-- the recursion of `optValue` as a staged recursion.

* `S`, `X`, `K`, `D`, `G`: the signature, the states, the scalars, the laws of waiting times and
  the coarse form
* `[Semiring K]`, `[LinearOrder K]`: the scalars, a semiring with a linear order
* `σ`: the state policy of the movers that do not optimise (chance, believed behaviour, the
  option profile under study)
* `bd`: the values at the terminal states
* `lows`: the movers that take the minimum over their menu
* `highs`: the movers that take the maximum (a mover in both sets takes the maximum)
* `R`: the reading of the steps

The result is the staged recursion. -/
def EventGameForm.optStaged [Semiring K] [LinearOrder K] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (bd : X → K) (lows highs : S.M → Bool) (R : StepReading S X K) :
    Staged G K K K :=
  (({ Staged.linear G σ (0 : Move S X → K) (0 : Move S X → K) bd with land := R } :
    Staged G K K K).withChoice lows min).withChoice highs max

/-- **the coarse value with the steps read by `R`**: at a terminal state `bd`; elsewhere the mean
over the draws of the minimum (movers in `lows`), the maximum (movers in `highs`) or the mean under
`σ` (all others) of the values after the actions, which `R` gives.  The optima are taken state by
state.

* all arguments: as in `EventGameForm.optStaged`

* `X`, `K`, `D`: the coarse states; the scalars, which are also the values; the laws of waiting
  times (implicit)
* `[Semiring K]`, `[LinearOrder K]`: `K` is a semiring; `K` is linearly ordered
* `S`: the signature of the coarse model (implicit)
* `G`: the game form
* `σ`: the state policy of the movers that do not optimise (chance, believed behaviour, the option
  profile under study)
* `bd`: the values at the terminal states
* `lows`: the movers that take the minimum over their menu
* `highs`: an element of `S.M → Bool`
* `R`: a reading of the steps

The result is the value, a function on the coarse states. -/
def EventGameForm.optValue [Semiring K] [LinearOrder K] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (bd : X → K) (lows highs : S.M → Bool) (R : StepReading S X K) :
    X → K :=
  (G.optStaged σ bd lows highs R).value 0

section Act

variable [Semiring K] [LinearOrder K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
  (bd : X → K) (lows highs : S.M → Bool) (R : StepReading S X K)

/-- the action stage of a maximiser is the maximum over the menu.

* `S`, `X`, `K`, `D`, `[Semiring K]`, `[LinearOrder K]`, `G`, `σ`, `bd`, `lows`, `highs`, `R`: as in
  `EventGameForm.optStaged`
* `x`, `e`, `y`: the state and its draw
* `a`, `l`, `hm`: the menu of the draw as a list `a :: l`
* `q`: the values of the actions
* `hh`: the owner of `e` maximises

The result is the equation. -/
theorem EventGameForm.optStaged_act_high (x : X) {e : S.E} {y : X} {a : S.A} {l : List S.A}
    (q : S.A → K) (hh : highs (S.owner e) = true) (hm : G.menuAt e y = a :: l) :
    (G.optStaged σ bd lows highs R).act x e y q = l.foldl (fun acc b => max acc (q b)) (q a) := by
  simp only [optStaged, Staged.withChoice, hh, hm, ↓reduceIte]

/-- the action stage of a minimiser is the minimum over the menu.

* all arguments but the next two: as in `EventGameForm.optStaged_act_high`
* `X`, `K`, `D`: the coarse states; the scalars, which are also the values; the laws of waiting
  times (implicit)
* `[Semiring K]`, `[LinearOrder K]`: `K` is a semiring; `K` is linearly ordered
* `S`: the signature of the coarse model (implicit)
* `G`: the game form
* `σ`: the state policy of the movers that do not optimise (chance, believed behaviour, the option
  profile under study)
* `bd`: the values at the terminal states
* `lows`: the movers that take the minimum over their menu
* `highs`: an element of `S.M → Bool`
* `R`: a reading of the steps
* `x`: the state
* `e`: an event (implicit)
* `y`: a state (implicit)
* `a`: an action (implicit)
* `l`: an element of `List S.A`
* `q`: the values of the actions
* `hm`: `G.menuAt e y = a :: l`
* `hh`, `hl`: the owner of `e` does not maximise, and minimises

The result is the equation. -/
theorem EventGameForm.optStaged_act_low (x : X) {e : S.E} {y : X} {a : S.A} {l : List S.A}
    (q : S.A → K) (hh : highs (S.owner e) = false) (hl : lows (S.owner e) = true)
    (hm : G.menuAt e y = a :: l) :
    (G.optStaged σ bd lows highs R).act x e y q = l.foldl (fun acc b => min acc (q b)) (q a) := by
  simp only [optStaged, Staged.withChoice, hh, hl, hm, Bool.false_eq_true, ↓reduceIte]

/-- the action stage of every other mover is the mean under the state policy.

* all arguments but the next: as in `EventGameForm.optStaged_act_high`
* `X`, `K`, `D`: the coarse states; the scalars, which are also the values; the laws of waiting
  times (implicit)
* `[Semiring K]`, `[LinearOrder K]`: `K` is a semiring; `K` is linearly ordered
* `S`: the signature of the coarse model (implicit)
* `G`: the game form
* `σ`: the state policy of the movers that do not optimise (chance, believed behaviour, the option
  profile under study)
* `bd`: the values at the terminal states
* `lows`: the movers that take the minimum over their menu
* `highs`: an element of `S.M → Bool`
* `R`: a reading of the steps
* `x`: the state
* `e`: an event (implicit)
* `y`: a state
* `q`: the values of the actions
* `hh`, `hl`: the owner of `e` neither maximises nor minimises

The result is the equation. -/
theorem EventGameForm.optStaged_act_fixed (x : X) {e : S.E} (y : X) (q : S.A → K)
    (hh : highs (S.owner e) = false) (hl : lows (S.owner e) = false) :
    (G.optStaged σ bd lows highs R).act x e y q = (σ e y).expect q := by
  simp only [optStaged, Staged.withChoice, hh, hl, Bool.false_eq_true, ↓reduceIte, Staged.linear]

end Act

/-- needed to compile: a weighted mean is monotone at the charged points.

* `K`: the scalars, which are also the values (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered semiring
* `α`, `d`, `hd`: the points and a weighted list whose weights are not negative
* `f`, `g`, `h`: two functions with `f ≤ g` at the charged points

The result is the inequality of the means. -/
theorem expect_le_of_charged [Semiring K] [PartialOrder K] [IsOrderedRing K] {α : Type}
    {d : FinDist K α} (hd : d.NonNeg) {f g : α → K} (h : ∀ a, d.Charges a → f a ≤ g a) :
    d.expect f ≤ d.expect g := by
  obtain ⟨l⟩ := d
  simp only [FinDist.expect]
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons]
    apply add_le_add
    · by_cases hp : p.2 = 0
      · simp [hp]
      · simp only [smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (h p.1 ⟨p.2, by simp, hp⟩) (hd p (by simp))
    · exact ih (fun q hq => hd q (by simp [hq]))
        (fun a ⟨w, hw, hw0⟩ => h a ⟨w, by simp [hw], hw0⟩)

/-- needed to compile: a fold of a monotone operation is monotone.

* `K`: the scalars, which are also the values (implicit)
* `[LE K]`, `α`: the order of the values and the listed points
* `op`, `hop`: the operation and its monotonicity
* `q`, `q'`, `l`, `i`, `i'`: two functions, the list and two starts

The result is the inequality of the folds, if `i ≤ i'` and `q ≤ q'` on the list. -/
theorem foldl_op_mono [LE K] {α : Type} (op : K → K → K)
    (hop : ∀ a a' b b', a ≤ a' → b ≤ b' → op a b ≤ op a' b') {q q' : α → K} :
    ∀ (l : List α) (i i' : K), i ≤ i' → (∀ b ∈ l, q b ≤ q' b) →
      l.foldl (fun acc b => op acc (q b)) i ≤ l.foldl (fun acc b => op acc (q' b)) i'
  | [], _, _, h, _ => h
  | c :: l, i, i', h, hq => foldl_op_mono op hop l _ _ (hop _ _ _ _ h (hq c (by simp)))
      fun b hb => hq b (by simp [hb])

section Order

variable [Semiring K] [LinearOrder K] {G : EventGameForm S X K D} {σ : StatePolicy S X K}
  {bd bd' : X → K} (lows highs : S.M → Bool) {R R' : StepReading S X K}

/-- **one step compares** if the readings compare at the two vectors, at the steps from `x`.

* `S`, `X`, `K`, `D`, `[Semiring K]`, `[LinearOrder K]`, `G`, `σ`, `lows`, `highs`: as in
  `EventGameForm.optStaged`
* `[IsOrderedRing K]`, `[WaitWF D]`: an ordered semiring; the well-formedness of the laws of
  waiting times, which `WF` asks
* `hG`, `hσ`: `G` is well formed and `σ` a policy at its draws
* `bd`, `bd'`, `hbd`: two boundary values with `bd ≤ bd'` at the terminal states
* `R`, `R'`: the two readings
* `x`, `v`, `v'`, `h`: the state and two vectors with `R x e y a v ≤ R' x e y a v'` at the steps

The result is the inequality of the one-step operators at `x`. -/
theorem EventGameForm.optStep_mono [IsOrderedRing K] [WaitWF D] (hG : G.WF)
    (hσ : σ.IsPolicyAtDraws G) (hbd : ∀ x, G.isTerminal x = true → bd x ≤ bd' x) (x : X)
    (v v' : X → K) (h : ∀ e y a, G.IsStep x e y a → R x e y a v ≤ R' x e y a v') :
    (G.optStaged σ bd lows highs R).step x v ≤ (G.optStaged σ bd' lows highs R').step x v' := by
  show (if G.isTerminal x then bd x else 0) + (G.pre x).expect (fun p =>
      (G.optStaged σ bd lows highs R).act x p.1 p.2 fun a => R x p.1 p.2 a v)
    ≤ (if G.isTerminal x then bd' x else 0) + (G.pre x).expect (fun p =>
      (G.optStaged σ bd' lows highs R').act x p.1 p.2 fun a => R' x p.1 p.2 a v')
  refine add_le_add ?_ (expect_le_of_charged (hG.pre_nonneg x) fun p hp => ?_)
  · split_ifs with ht
    · exact hbd x ht
    · exact le_rfl
  · have hne := (hG.menu_ok x p hp).1
    obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
    have hq : ∀ b ∈ a :: l, R x p.1 p.2 b v ≤ R' x p.1 p.2 b v' := fun b hb =>
      h _ _ _ ⟨hp, by rw [hal]; exact hb⟩
    cases hh : highs (S.owner p.1)
    · cases hl : lows (S.owner p.1)
      · rw [optStaged_act_fixed _ _ _ _ _ _ _ _ _ hh hl,
          optStaged_act_fixed _ _ _ _ _ _ _ _ _ hh hl]
        exact expect_le_of_charged (hσ.prob x p hp hne).1 fun b hb =>
          hq b (hal ▸ hσ.onMenu _ _ b hb)
      · rw [optStaged_act_low _ _ _ _ _ _ _ _ hh hl hal,
          optStaged_act_low _ _ _ _ _ _ _ _ hh hl hal]
        exact foldl_op_mono min (fun _ _ _ _ => min_le_min) l _ _ (hq a (by simp))
          fun b hb => hq b (by simp [hb])
    · rw [optStaged_act_high _ _ _ _ _ _ _ _ hh hal, optStaged_act_high _ _ _ _ _ _ _ _ hh hal]
      exact foldl_op_mono max (fun _ _ _ _ => max_le_max) l _ _ (hq a (by simp))
        fun b hb => hq b (by simp [hb])

/-- **readings below give values below**, at every state, for every set of minimisers and
maximisers.

* all arguments but the next two: as in `EventGameForm.optStep_mono`
* `X`, `K`, `D`: the coarse states; the scalars, which are also the values; the laws of waiting
  times (implicit)
* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`, `[WaitWF D]`: `K` is a semiring; `K` is
  linearly ordered; sums and products in `K` respect the order; the laws of waits of `D`
* `S`: the signature of the coarse model (implicit)
* `G`: the game form (implicit)
* `σ`: the state policy of the movers that do not optimise (chance, believed behaviour, the option
  profile under study) (implicit)
* `bd`: the values at the terminal states (implicit)
* `bd'`: a number for each state (implicit)
* `lows`: the movers that take the minimum over their menu
* `highs`: an element of `S.M → Bool`
* `R`, `R'`: a reading of the steps (implicit)
* `hG`, `hσ`, `hbd`: `G.WF`; `σ.IsPolicyAtDraws G`; `∀ (x : X), G.isTerminal x = true → bd x ≤ bd'
  x`
* `h`: `R` lies below `R'` at every step of the model (`EventGameForm.ReadsLE`)
* `x`: the state

The result is `optValue … R x ≤ optValue … R' x`. -/
theorem EventGameForm.optValue_mono [IsOrderedRing K] [WaitWF D] (hG : G.WF)
    (hσ : σ.IsPolicyAtDraws G) (hbd : ∀ x, G.isTerminal x = true → bd x ≤ bd' x)
    (h : G.ReadsLE R R') (x : X) :
    G.optValue σ bd lows highs R x ≤ G.optValue σ bd' lows highs R' x :=
  rankFix_rel (· ≤ ·) G.rank (fun _ => le_rfl) (fun x v v' hv =>
    EventGameForm.optStep_mono lows highs hG hσ hbd x v v' fun e y a hs => h x e y a hs v v' hv) x

/-- one step of the recursion reads the readings only at the steps of the model.

* `[Semiring K]`, `[LinearOrder K]`: `K` is a semiring; `K` is linearly ordered
* `S`, `X`, `K`, `D`, `G`, `σ`, `bd`, `lows`, `highs`, `R`, `R'`, `x`, `v`, `v'`: as in
  `EventGameForm.optStep_mono`
* `hσ`: `σ` charges menu actions only
* `h`: `R` at `v` and `R'` at `v'` agree at the steps from `x`

The result is the equation of the one-step operators at `x`. -/
theorem EventGameForm.optStep_congr (hσ : σ.OnMenu G) (x : X) (v v' : X → K)
    (h : ∀ e y a, G.IsStep x e y a → R x e y a v = R' x e y a v') :
    (G.optStaged σ bd lows highs R).step x v = (G.optStaged σ bd lows highs R').step x v' := by
  have hloc := Staged.withChoice_local (Staged.withChoice_local (Staged.linear_local G σ hσ
    (0 : Move S X → K) (0 : Move S X → K) bd) lows min) highs max
  refine hloc.draw x (fun e y => (G.optStaged σ bd lows highs R).act x e y fun a => R x e y a v)
    (fun e y => (G.optStaged σ bd lows highs R').act x e y fun a => R' x e y a v') fun p hp => ?_
  exact hloc.act x p.1 p.2 (fun a => R x p.1 p.2 a v) (fun a => R' x p.1 p.2 a v')
    fun a ha => h _ _ _ ⟨hp, ha⟩

/-- needed to compile: the recursion is well founded on the rank if the steps are read below.

* `[Semiring K]`, `[LinearOrder K]`: `K` is a semiring; `K` is linearly ordered
* `S`, `X`, `K`, `D`, `G`, `σ`, `bd`, `lows`, `highs`, `R`, `hσ`: as in
  `EventGameForm.optStep_congr`
* `hR`: every step is read at states of lower rank only

The result is `RankLocal` for the one-step operator. -/
theorem EventGameForm.optStep_local (hσ : σ.OnMenu G) (hR : G.StepsReadBelow R) :
    RankLocal G.rank (G.optStaged σ bd lows highs R).step := fun x v v' hv =>
  EventGameForm.optStep_congr lows highs hσ x v v' fun e y a hs => hR x e y a hs v v' hv

/-- **the defining equation** of the value.

* all arguments but the next: as in `EventGameForm.optStep_local`
* `X`, `K`, `D`: the coarse states; the scalars, which are also the values; the laws of waiting
  times (implicit)
* `[Semiring K]`, `[LinearOrder K]`: `K` is a semiring; `K` is linearly ordered
* `S`: the signature of the coarse model (implicit)
* `G`: the game form (implicit)
* `σ`: the state policy of the movers that do not optimise (chance, believed behaviour, the option
  profile under study) (implicit)
* `bd`: the values at the terminal states (implicit)
* `lows`: the movers that take the minimum over their menu
* `highs`: an element of `S.M → Bool`
* `R`: a reading of the steps (implicit)
* `hR`: every step is read at states of lower rank only
* `hσ`: `σ.OnMenu G`
* `x`: the state

The result is that the value at `x` is one step applied to the values. -/
theorem EventGameForm.optValue_eq (hσ : σ.OnMenu G) (hR : G.StepsReadBelow R) (x : X) :
    G.optValue σ bd lows highs R x
      = (G.optStaged σ bd lows highs R).step x (G.optValue σ bd lows highs R) :=
  rankFix_eq (EventGameForm.optStep_local lows highs hσ hR) 0 x

/-- **a lower bound needs to be valid at one vector only**: if the monotone reading `R` lies below
`R'` at the values that `R'` gives, then its values lie below those.

* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`, `[WaitWF D]`: `K` is a semiring; `K` is
  linearly ordered; sums and products in `K` respect the order; the laws of waits of `D`
* `S`, `X`, `K`, `D`, `G`, `σ`, `bd`, `bd'`, `lows`, `highs`, `R`, `R'`, `hG`, `hσ`, `hbd`: as in
  `EventGameForm.optStep_mono`
* `hm`: `R` is monotone at the steps
* `hR`, `hR'`: both readings read states of lower rank only
* `h`: at every step, `R` at the values of `R'` is at most `R'` there
* `x`: the state

The result is `optValue … R x ≤ optValue … R' x`. -/
theorem EventGameForm.optValue_le_of_at [IsOrderedRing K] [WaitWF D] (hG : G.WF)
    (hσ : σ.IsPolicyAtDraws G) (hbd : ∀ x, G.isTerminal x = true → bd x ≤ bd' x)
    (hm : G.ReadsLE R R) (hR : G.StepsReadBelow R) (hR' : G.StepsReadBelow R')
    (h : ∀ x e y a, G.IsStep x e y a → R x e y a (G.optValue σ bd' lows highs R')
      ≤ R' x e y a (G.optValue σ bd' lows highs R')) (x : X) :
    G.optValue σ bd lows highs R x ≤ G.optValue σ bd' lows highs R' x :=
  rankFix_rel_of_step (· ≤ ·) (fun _ => le_rfl) (fun _ _ _ => le_trans)
    (EventGameForm.optStep_local lows highs hσ.onMenu hR) (fun x v v' hv =>
      EventGameForm.optStep_mono lows highs hG hσ (fun _ _ => le_rfl) x v v'
        fun e y a hs => hm x e y a hs v v' hv) 0 _
    (fun x => (EventGameForm.optStep_mono lows highs hG hσ hbd x _ _ (h x)).trans
      (EventGameForm.optValue_eq lows highs hσ.onMenu hR' x).ge) x

/-- **an upper bound needs to be valid at one vector only**: the dual of
`EventGameForm.optValue_le_of_at`.

* all arguments but the next: as in `EventGameForm.optValue_le_of_at`
* `X`, `K`, `D`: the coarse states; the scalars, which are also the values; the laws of waiting
  times (implicit)
* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`, `[WaitWF D]`: `K` is a semiring; `K` is
  linearly ordered; sums and products in `K` respect the order; the laws of waits of `D`
* `S`: the signature of the coarse model (implicit)
* `G`: the game form (implicit)
* `σ`: the state policy of the movers that do not optimise (chance, believed behaviour, the option
  profile under study) (implicit)
* `bd`: the values at the terminal states (implicit)
* `bd'`: a number for each state (implicit)
* `lows`: the movers that take the minimum over their menu
* `highs`: an element of `S.M → Bool`
* `R`, `R'`: a reading of the steps (implicit)
* `hR`: every step is read at states of lower rank only
* `x`: the state
* `hG`, `hσ`, `hbd`, `hm`: `G.WF`; `σ.IsPolicyAtDraws G`; `∀ (x : X), G.isTerminal x = true → bd' x
  ≤ bd x`; `G.ReadsLE R R`
* `hR'`: `G.StepsReadBelow R'`
* `h`: at every step, `R'` at its own values is at most the monotone reading `R` there

The result is `optValue … R' x ≤ optValue … R x`. -/
theorem EventGameForm.le_optValue_of_at [IsOrderedRing K] [WaitWF D] (hG : G.WF)
    (hσ : σ.IsPolicyAtDraws G) (hbd : ∀ x, G.isTerminal x = true → bd' x ≤ bd x)
    (hm : G.ReadsLE R R) (hR : G.StepsReadBelow R) (hR' : G.StepsReadBelow R')
    (h : ∀ x e y a, G.IsStep x e y a → R' x e y a (G.optValue σ bd' lows highs R')
      ≤ R x e y a (G.optValue σ bd' lows highs R')) (x : X) :
    G.optValue σ bd' lows highs R' x ≤ G.optValue σ bd lows highs R x :=
  rankFix_rel_of_step (fun a b => b ≤ a) (fun _ => le_rfl) (fun _ _ _ h1 h2 => le_trans h2 h1)
    (EventGameForm.optStep_local lows highs hσ.onMenu hR) (fun x v v' hv =>
      EventGameForm.optStep_mono lows highs hG hσ (fun _ _ => le_rfl) x v' v
        fun e y a hs => hm x e y a hs v' v hv) 0 _
    (fun x => (EventGameForm.optValue_eq lows highs hσ.onMenu hR' x).le.trans
      (EventGameForm.optStep_mono lows highs hG hσ hbd x _ _ (h x))) x

/-- **states whose steps do not leave a set keep their values** if the readings agree there.

* `[Semiring K]`, `[LinearOrder K]`: `K` is a semiring; `K` is linearly ordered
* `S`, `X`, `K`, `D`, `G`, `σ`, `bd`, `lows`, `highs`, `R`, `R'`, `hσ`: as in
  `EventGameForm.optStep_congr`
* `A`: a set of states
* `h`: at the steps from `A`, `R` and `R'` give the same at vectors that agree on `A`
* `x`, `hx`: a state of `A`

The result is `optValue … R x = optValue … R' x`. -/
theorem EventGameForm.optValue_congr_on (hσ : σ.OnMenu G) (A : X → Prop)
    (h : ∀ x, A x → ∀ e y a, G.IsStep x e y a → ∀ v v' : X → K, (∀ z, A z → v z = v' z) →
      R x e y a v = R' x e y a v') (x : X) (hx : A x) :
    G.optValue σ bd lows highs R x = G.optValue σ bd lows highs R' x := by
  have key : ∀ n x, A x → rankRec (G.optStaged σ bd lows highs R).step 0 n x
      = rankRec (G.optStaged σ bd lows highs R').step 0 n x := by
    intro n
    induction n with
    | zero => exact fun x _ => rfl
    | succ n ih =>
      intro x hx
      exact EventGameForm.optStep_congr lows highs hσ x _ _
        fun e y a hs => h x hx e y a hs _ _ ih
  exact key _ x hx

end Order

/-! ## The model's own steps, and one replaced step -/

/-- the model's own landing laws give a monotone reading, if weights and factors are not negative.

* `S`, `X`, `K`, `D`, `G`: the signature, the states, the scalars, the laws and the form
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`, `[WaitWF D]`, `hG`: an ordered semiring;
  `G` is well formed
* `w`, `cm`, `κ`: the weight, the contribution and the factor of each move, as in
  `EventGameForm.ownRead`
* `hw`, `hκ`: weights and factors are not negative

The result is `G.ReadsLE (G.ownRead w cm κ) (G.ownRead w cm κ)`. -/
theorem EventGameForm.readsLE_own [Semiring K] [PartialOrder K] [IsOrderedRing K] [WaitWF D]
    {G : EventGameForm S X K D} (hG : G.WF) {w : Move S X → K} (hw : ∀ m, 0 ≤ w m)
    (cm : Move S X → K) {κ : Move S X → K} (hκ : ∀ m, 0 ≤ κ m) :
    G.ReadsLE (G.ownRead w cm κ) (G.ownRead w cm κ) := fun x e y a hs _ _ hv =>
  expect_le_of_charged (hG.land_prob x (e, y) hs.1 a hs.2).1 fun x' _ =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (hv x') (mul_nonneg (hw _) (hκ _)))

/-- the model's own landing laws read states of lower rank only.

* `S`, `X`, `K`, `D`, `G`, `w`, `cm`, `κ`: as in `EventGameForm.readsLE_own`
* `[Semiring K]`: the scalars, a semiring
* `hG`: the rank law of `G`

The result is `G.StepsReadBelow (G.ownRead w cm κ)`. -/
theorem EventGameForm.stepsReadBelow_own [Semiring K] {G : EventGameForm S X K D}
    (hG : G.RankLaw) (w cm κ : Move S X → K) : G.StepsReadBelow (G.ownRead w cm κ) := by
  intro x e y a hs v v' hv
  refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
  rw [hv p.1 (hG ⟨x, e, y, a, p.1⟩ ⟨hs.1, hs.2, p.2, hp, hp0⟩)]

/-- a step set to the reader it has keeps the reading.

* `S`, `X`, `K`, `[DecidableEq X]`, `R`, `x₀`, `e₀`, `y₀`, `a₀`: as in `StepReading.set`

The result is the equation. -/
theorem StepReading.set_self [DecidableEq X] (R : StepReading S X K) (x₀ : X) (e₀ : S.E) (y₀ : X)
    (a₀ : S.A) : R.set x₀ e₀ y₀ a₀ (R x₀ e₀ y₀ a₀) = R := by
  funext x e y a
  unfold StepReading.set
  split_ifs with h
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
  · rfl

/-- the order of two readings after both change the same step.

* `S`, `X`, `K`, `D`, `G`, `R`, `R'`: as in `EventGameForm.ReadsLE`
* `[Zero K]`, `[LE K]`, `[DecidableEq X]`: the zero, the order and equality of states
* `h`: `R` lies below `R'`
* `x₀`, `e₀`, `y₀`, `a₀`: the step
* `F`, `F'`, `hF`: the new readers, with `F v ≤ F' v'` for `v ≤ v'`

The result is that the changed `R` lies below the changed `R'`. -/
theorem EventGameForm.ReadsLE.set [Zero K] [LE K] [DecidableEq X] {G : EventGameForm S X K D}
    {R R' : StepReading S X K} (h : G.ReadsLE R R') (x₀ : X) (e₀ : S.E) (y₀ : X) (a₀ : S.A)
    {F F' : (X → K) → K} (hF : ∀ v v' : X → K, (∀ z, v z ≤ v' z) → F v ≤ F' v') :
    G.ReadsLE (R.set x₀ e₀ y₀ a₀ F) (R'.set x₀ e₀ y₀ a₀ F') := by
  intro x e y a hs v v' hv
  unfold StepReading.set
  split_ifs
  · exact hF v v' hv
  · exact h x e y a hs v v' hv

/-- a changed step that reads states of lower rank keeps the recursion well founded.

* `S`, `X`, `K`, `D`, `G`, `R`: as in `EventGameForm.StepsReadBelow`
* `[Zero K]`, `[DecidableEq X]`: the zero and equality of states
* `h`: `R` reads below
* `x₀`, `e₀`, `y₀`, `a₀`: the step
* `F`, `hF`: the new reader, which reads states of rank below that of `x₀` only

The result is that the changed reading reads below. -/
theorem EventGameForm.StepsReadBelow.set [Zero K] [DecidableEq X] {G : EventGameForm S X K D}
    {R : StepReading S X K} (h : G.StepsReadBelow R) (x₀ : X) (e₀ : S.E) (y₀ : X) (a₀ : S.A)
    {F : (X → K) → K} (hF : G.StepReadsBelow x₀ F) :
    G.StepsReadBelow (R.set x₀ e₀ y₀ a₀ F) := by
  intro x e y a hs
  unfold StepReading.set
  split_ifs with hc
  · rw [hc.1]; exact hF
  · exact h x e y a hs

/-- **the reader of `Revision.lean` is the case of one changed step and no optimiser.**

* all arguments: as in `EventGameForm.readValue`

* `X`, `K`, `D`: the coarse states; the scalars, which are also the values; the laws of waiting
  times (implicit)
* `[Semiring K]`, `[LinearOrder K]`, `[DecidableEq X]`: `K` is a semiring; `K` is linearly ordered;
  equality in `X` can be decided
* `S`: the signature of the coarse model (implicit)
* `G`: the game form
* `w`, `cm`, `κ`: a number for each move
* `σ`: the state policy of the movers that do not optimise (chance, believed behaviour, the option
  profile under study)
* `bd`: the values at the terminal states
* `x₀`, `y₀`: a state
* `e₀`: an event
* `a₀`: an action
* `F`: an element of `(X → K) → K`

The result is the equation of the two values. -/
theorem EventGameForm.readValue_eq_optValue [Semiring K] [LinearOrder K] [DecidableEq X]
    (G : EventGameForm S X K D) (w : Move S X → K) (σ : StatePolicy S X K) (cm κ : Move S X → K)
    (bd : X → K) (x₀ : X) (e₀ : S.E) (y₀ : X) (a₀ : S.A) (F : (X → K) → K) :
    G.readValue w σ cm κ bd x₀ e₀ y₀ a₀ F
      = G.optValue σ bd (fun _ => false) (fun _ => false)
          (StepReading.set (G.ownRead w cm κ) x₀ e₀ y₀ a₀ F) := by
  unfold readValue optValue Staged.value
  congr 1
  funext x v
  show _ = (if G.isTerminal x then bd x else 0) + (G.pre x).expect (fun p =>
      (σ p.1 p.2).expect fun a => StepReading.set (G.ownRead w cm κ) x₀ e₀ y₀ a₀ F
        x p.1 p.2 a v)
  unfold readStep
  congr 1
  refine congrArg _ (funext fun p => congrArg _ (funext fun a => ?_))
  unfold StepReading.set ownRead
  split_ifs <;> rfl

end SafeAgents
