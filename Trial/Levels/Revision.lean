import Trial.Models.Inputs

/-!
# Trial: model revision at one blind spot (plan task 2.15)

*Ported to `main` on 19 December 2026 from the other branch of `notes/branch-merge-2026-12-19.md`
(public commit `5f51507`): `LegalAtDraws` is now `IsPolicyAtDraws` (ruling 61), and every
docstring has the form of ruling 102.  No statement and no proof changed.*

The specification is `notes/model-revision.md`; its Section 1.1 lists the declarations in this
order.  One step (x₀; e₀, y₀, a₀) of a coarse model, the *pair*, is refined by a sub-model with
an entry law, an exit map read at its terminal states and a predicate `who` of unresolved movers.

* `readValue` is the coarse value in which the step at the pair is read by a function of the
  continuation values; the replacement candidate of `Trial/Models/Inputs.lean` is its affine case
  (`readValue_repl`).
* For one resolution the sub-model gives a replacement input (`subValue_eq_input`); the guarantee
  and the ceiling (`subGuar`, `subCeil`) are the state-wise minimum and maximum over the unresolved
  choices, bracket every resolution (`subGuar_le`, `le_subCeil`, `readValue_bracket`) and are not
  of the replacement form (`RevisionExample.guar_not_input`).
* The ends are attained by pure state resolutions where every draw of the sub-model is made from
  one state (`OneSource`; `subGuar_attained`, `readValue_attained`), and need not be otherwise
  (`RevisionExample.guar_not_attained`): the minimum of `withChoice` is taken at each move
  `(x; e, y)`, a state policy reads `(e, y)`.  The result is `notes/model-revision.md`, Section 9.
* **The ends are state-wise (ruling 65).**  The minimum and the maximum are taken state by state,
  the case of an optimiser who observes the state (indeed the source state of each move, above);
  the resolutions they bound are the state policies that are policies at the draws, the lifts of
  policies on information states (`EventGameForm.liftInfo`) among them.  So for optima on
  information states the ends are bounds: the guarantee a lower bound for the minimum, the
  ceiling an upper bound for the maximum.  No statement on information states is made here.
* No rule for ambiguity is fixed (ruling 24): the minimum and the maximum are the two ends of a
  bracket.  No form of the inputs is fixed (ruling 30).
-/

namespace SafeAgents

variable {S Ss : GameSig} {X Xs K V D Ds : Type}

/-! ## The reader of a step given as a function of the continuation values -/

/-- the affine map of an input: what it collects inside the step, plus its kernel applied to `f`,
`c* + ∑_{x′} K*(x′) f(x′)`.

* `X`: the states on which the kernel of the input lives
* `K`: the scalars
* `V`: the values collected
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `s`: the input `(c*, K*)`
* `f`: the values at the landing states (in use, the arrival terms of the pair)

The result is `s.const + s.kern.expect f`, an element of `V`. -/
def StepInput.read [Semiring K] [AddCommMonoid V] [Module K V] (s : StepInput X K V)
    (f : X → V) : V :=
  s.const + s.kern.expect f

/-- the inputs with the one replaced step `s` at the pair and the boundary values `bd`; no input at
any other step.

* `S`: the signature of the coarse form
* `X`: the coarse states
* `K`: the scalars
* `V`: the values collected
* `[DecidableEq X]`: equality of states, to recognise the pair
* `x₀`: the source state of the pair
* `e₀`, `y₀`: the draw of the pair, its event type and pre-event state
* `a₀`: the action of the pair
* `s`: the input at the pair
* `bd`: the boundary value at a terminal state for each number of cells passed

The result is the inputs whose step is `some s` exactly at `(x₀; e₀, y₀, a₀)`. -/
def StepInputs.only [DecidableEq X] (x₀ : X) (e₀ : S.E) (y₀ : X) (a₀ : S.A)
    (s : StepInput X K V) (bd : X → ℕ → V) : StepInputs S X K V where
  step x e y a := if x = x₀ ∧ e = e₀ ∧ y = y₀ ∧ a = a₀ then some s else Option.none
  boundary := bd

/-- the arrival terms of the coarse move at the pair, as a function on the states: what the move
collects and the factor applied to the continuation value at the landing state,
`x′ ↦ cm(x₀; e₀, y₀, a₀, x′) + κ(x₀; e₀, y₀, a₀, x′) • v(x′)`; no weight, since an input
replaces it.

* `S`: the signature of the coarse form
* `X`: the coarse states
* `K`: the scalars
* `V`: the values collected
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `cm`: the contribution of each coarse move, collected at its landing
* `κ`: the factor of each coarse move on the value of its landing state
* `x₀`: the source state of the pair
* `e₀`, `y₀`: the draw of the pair, its event type and pre-event state
* `a₀`: the action of the pair
* `v`: the continuation values, the coarse values at the landing states

The result is the function of the landing state above, from `X` to `V`. -/
def arrivalAt [Semiring K] [AddCommMonoid V] [Module K V] (cm : Move S X → V) (κ : Move S X → K)
    (x₀ : X) (e₀ : S.E) (y₀ : X) (a₀ : S.A) (v : X → V) : X → V :=
  fun x' => cm ⟨x₀, e₀, y₀, a₀, x'⟩ + κ ⟨x₀, e₀, y₀, a₀, x'⟩ • v x'

/-- needed to compile: the one-step operator of `readValue`.  At a state `x` it gives the boundary
value if `x` is terminal, plus the mean over the draw and the action of `F v` at the pair and of
the model's own weighted terms `w • cm + (w * κ) • v` at every other step.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  coarse form
* `V`: the values collected
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `[DecidableEq X]`: equality of states, to recognise the pair
* `G`: the coarse game form
* `w`: the weight of each coarse move (the metric's discounting, usually `G.weight δ`)
* `σ`: the coarse state policy under which the model is evaluated (the closed model)
* `cm`: the contribution of each coarse move, collected at its landing
* `κ`: the factor of each coarse move on the value of its landing state
* `bd`: the boundary values at the terminal states
* `x₀`: the source state of the pair
* `e₀`, `y₀`: the draw of the pair, its event type and pre-event state
* `a₀`: the action of the pair
* `F`: the reader of the pair, a function of the continuation values
* `x`: the state at which the operator is applied
* `v`: the values at the landing states

The result is the value at `x`, an element of `V`. -/
def EventGameForm.readStep [Semiring K] [AddCommMonoid V] [Module K V] [DecidableEq X]
    (G : EventGameForm S X K D) (w : Move S X → K) (σ : StatePolicy S X K) (cm : Move S X → V)
    (κ : Move S X → K) (bd : X → V) (x₀ : X) (e₀ : S.E) (y₀ : X) (a₀ : S.A)
    (F : (X → V) → V) (x : X) (v : X → V) : V :=
  (if G.isTerminal x then bd x else 0)
    + (G.pre x).expect fun p => (σ p.1 p.2).expect fun a =>
        if x = x₀ ∧ p.1 = e₀ ∧ p.2 = y₀ ∧ a = a₀ then F v
        else (G.land p.1 p.2 a).expect fun x' =>
          w ⟨x, p.1, p.2, a, x'⟩ • cm ⟨x, p.1, p.2, a, x'⟩
            + (w ⟨x, p.1, p.2, a, x'⟩ * κ ⟨x, p.1, p.2, a, x'⟩) • v x'

/-- **The coarse value with the step at the pair read by `F`**, a function of the continuation
values; every other step is read with the model's own landing law, the contribution `w • cm` and
the factor `w * κ`; terminal states read `bd`.  It is the solution of the recursion of `readStep`
on the rank (`rankFix`).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  coarse form
* `V`: the values collected
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `[DecidableEq X]`: equality of states, to recognise the pair
* `G`: the coarse game form
* `w`: the weight of each coarse move (the metric's discounting, usually `G.weight δ`)
* `σ`: the coarse state policy under which the model is evaluated (the closed model)
* `cm`: the contribution of each coarse move, collected at its landing
* `κ`: the factor of each coarse move on the value of its landing state
* `bd`: the boundary values at the terminal states
* `x₀`: the source state of the pair
* `e₀`, `y₀`: the draw of the pair, its event type and pre-event state
* `a₀`: the action of the pair
* `F`: the reader of the pair, a function of the continuation values

The result is the value, a function from the coarse states to `V`. -/
def EventGameForm.readValue [Semiring K] [AddCommMonoid V] [Module K V] [DecidableEq X]
    (G : EventGameForm S X K D) (w : Move S X → K) (σ : StatePolicy S X K) (cm : Move S X → V)
    (κ : Move S X → K) (bd : X → V) (x₀ : X) (e₀ : S.E) (y₀ : X) (a₀ : S.A)
    (F : (X → V) → V) : X → V :=
  rankFix G.rank (G.readStep w σ cm κ bd x₀ e₀ y₀ a₀ F) 0

/-- named hypothesis: `F` reads the continuation values only at states of rank below `x₀`; two
vectors that agree there have the same image.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  coarse form
* `V`: the values collected
* `G`: the coarse game form, read for its rank
* `x₀`: the source state of the pair
* `F`: the reader of the pair

The result is the proposition `∀ v v', (∀ x′, rank x′ < rank x₀ → v x′ = v' x′) → F v = F v'`. -/
def EventGameForm.StepReadsBelow (G : EventGameForm S X K D) (x₀ : X) (F : (X → V) → V) :
    Prop :=
  ∀ v v' : X → V, (∀ x', G.rank x' < G.rank x₀ → v x' = v' x') → F v = F v'

/-! ### Auxiliary facts on weighted lists (needed to compile) -/

/-- the expectation of a constant is the mass times the constant.

* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `α`: the points of the weighted list
* `d`: the weighted list
* `c`: the constant

The result is the equation `(d.expect fun _ => c) = d.mass • c`. -/
private theorem expect_const' [Semiring K] [AddCommMonoid V] [Module K V] {α : Type}
    (d : FinDist K α) (c : V) : (d.expect fun _ => c) = d.mass • c := by
  obtain ⟨l⟩ := d
  simp only [FinDist.expect, FinDist.mass]
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.sum_cons, ih, add_smul]

/-- a law of mass one that charges only `a` has the expectation of a point mass.

* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `α`: the points
* `d`: the law
* `hd`: `d` has mass 1
* `a`: the point
* `h`: every point that `d` charges is `a`
* `q`: the function whose expectation is taken

The result is the equation `d.expect q = q a`. -/
private theorem expect_of_charges_eq [Semiring K] [AddCommMonoid V] [Module K V] {α : Type}
    {d : FinDist K α} (hd : d.mass = 1) {a : α} (h : ∀ b, d.Charges b → b = a) (q : α → V) :
    d.expect q = q a := by
  rw [FinDist.expect_congr d q (fun _ => q a) fun p hp hp0 => by rw [h p.1 ⟨p.2, hp, hp0⟩],
    expect_const', hd, one_smul]

/-- monotonicity of the expectation, read at the charged points: for a weighted list with weights
that are not negative, `f ≤ g` at the points it charges gives `E f ≤ E g`.

* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered semiring
* `α`: the points
* `d`: the weighted list
* `hd`: the weights of `d` are not negative
* `f`, `g`: the two functions
* `h`: `f a ≤ g a` at every point `a` that `d` charges

The result is `d.expect f ≤ d.expect g`. -/
private theorem expect_le_charged [Semiring K] [PartialOrder K] [IsOrderedRing K] {α : Type}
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

/-- a probability law averages above a lower bound at its charged points.

* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered semiring
* `α`: the points
* `d`: the law
* `hd`: `d` is a probability
* `m`: the lower bound
* `g`: the function
* `h`: `m ≤ g a` at every point `a` that `d` charges

The result is `m ≤ d.expect g`. -/
private theorem le_expect_of_prob [Semiring K] [PartialOrder K] [IsOrderedRing K] {α : Type}
    {d : FinDist K α} (hd : d.IsProb) {m : K} {g : α → K} (h : ∀ a, d.Charges a → m ≤ g a) :
    m ≤ d.expect g :=
  calc m = d.expect fun _ => m := by rw [expect_const', hd.2, one_smul]
    _ ≤ d.expect g := expect_le_charged hd.1 h

/-- a probability law averages below an upper bound at its charged points.

* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered semiring
* `α`: the points
* `d`: the law
* `hd`: `d` is a probability
* `m`: the upper bound
* `g`: the function
* `h`: `g a ≤ m` at every point `a` that `d` charges

The result is `d.expect g ≤ m`. -/
private theorem expect_le_of_prob [Semiring K] [PartialOrder K] [IsOrderedRing K] {α : Type}
    {d : FinDist K α} (hd : d.IsProb) {m : K} {g : α → K} (h : ∀ a, d.Charges a → g a ≤ m) :
    d.expect g ≤ m :=
  calc d.expect g ≤ d.expect fun _ => m := expect_le_charged hd.1 h
    _ = m := by rw [expect_const', hd.2, one_smul]

/-- the canonical form of a weighted list has the expectation of the data.

* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `α`: the points
* `[DecidableEq α]`, `[DecidableEq K]`: equality of points and of weights, for the canonical form
* `d`: the weighted list
* `f`: the function

The result is the equation `d.normal.expect f = d.expect f`. -/
private theorem expect_normal [Semiring K] [AddCommMonoid V] [Module K V] {α : Type}
    [DecidableEq α] [DecidableEq K] (d : FinDist K α) (f : α → V) :
    d.normal.expect f = d.expect f := by
  rw [← FinDist.expect_toFinsupp, FinDist.toFinsupp_normal, FinDist.expect_toFinsupp]

/-- a point charged by the canonical form is charged by the data.

* `K`: the scalars
* `[AddMonoid K]`: the sums of weights in the canonical form
* `[DecidableEq K]`: equality of weights, for the canonical form
* `α`: the points
* `[DecidableEq α]`: equality of points, for the canonical form
* `d`: the weighted list
* `a`: the point
* `h`: `d.normal` charges `a`

The result is `d.Charges a`. -/
private theorem charges_of_normal [AddMonoid K] [DecidableEq K] {α : Type} [DecidableEq α]
    {d : FinDist K α} {a : α} (h : d.normal.Charges a) : d.Charges a := by
  obtain ⟨w, hw, -⟩ := h
  simp only [FinDist.normal, List.mem_map, Prod.mk.injEq] at hw
  obtain ⟨b, hb, rfl, -⟩ := hw
  exact (FinDist.mem_support_iff d b).1 (List.mem_dedup.1 hb)

/-- the fold of `min` lies below its start and below every listed value.

* `K`: the values
* `[LinearOrder K]`: the order of the values, for `min`
* `α`: the listed elements
* `q`: the value of each element
* `l`: the list
* `i`: the start of the fold

The result is the conjunction: the fold is at most `i`, and at most `q b` for every `b ∈ l`. -/
private theorem foldl_min_le [LinearOrder K] {α : Type} (q : α → K) :
    ∀ (l : List α) (i : K), l.foldl (fun acc b => min acc (q b)) i ≤ i ∧
      ∀ b ∈ l, l.foldl (fun acc b => min acc (q b)) i ≤ q b
  | [], _ => ⟨le_rfl, fun _ hb => by simp at hb⟩
  | c :: l, i => by
    obtain ⟨h1, h2⟩ := foldl_min_le q l (min i (q c))
    refine ⟨h1.trans (min_le_left _ _), fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h1.trans (min_le_right _ _)
    · exact h2 b hb

/-- the fold of `max` lies above its start and above every listed value.

* `K`: the values
* `[LinearOrder K]`: the order of the values, for `max`
* `α`: the listed elements
* `q`: the value of each element
* `l`: the list
* `i`: the start of the fold

The result is the conjunction: the fold is at least `i`, and at least `q b` for every `b ∈ l`. -/
private theorem le_foldl_max [LinearOrder K] {α : Type} (q : α → K) :
    ∀ (l : List α) (i : K), i ≤ l.foldl (fun acc b => max acc (q b)) i ∧
      ∀ b ∈ l, q b ≤ l.foldl (fun acc b => max acc (q b)) i
  | [], _ => ⟨le_rfl, fun _ hb => by simp at hb⟩
  | c :: l, i => by
    obtain ⟨h1, h2⟩ := le_foldl_max q l (max i (q c))
    refine ⟨(le_max_left _ _).trans h1, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact (le_max_right _ _).trans h1
    · exact h2 b hb

/-- the fold of a selective operation (`min`, `max`) is its start or one of the listed values.

* `K`: the values
* `α`: the listed elements
* `op`: the binary operation
* `hop`: `op` is selective: `op a b` is `a` or `b`
* `q`: the value of each element
* `l`: the list
* `i`: the start of the fold

The result is the disjunction: the fold is `i`, or it is `q b` for some `b ∈ l`. -/
private theorem foldl_attained {α : Type} (op : K → K → K) (hop : ∀ a b, op a b = a ∨ op a b = b)
    (q : α → K) : ∀ (l : List α) (i : K),
      l.foldl (fun acc b => op acc (q b)) i = i
        ∨ ∃ b ∈ l, l.foldl (fun acc b => op acc (q b)) i = q b
  | [], _ => Or.inl rfl
  | c :: l, i => by
    rcases foldl_attained op hop q l (op i (q c)) with h | ⟨b, hb, h⟩
    · rcases hop i (q c) with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr ⟨c, by simp, h.trans h'⟩
    · exact Or.inr ⟨b, List.mem_cons_of_mem c hb, h⟩

section Reader

variable [Semiring K] [AddCommMonoid V] [Module K V] [DecidableEq X]

/-- needed to compile: the one-step operator of `readValue` is local, that is, it reads the values
only at states of lower rank, under the rank law, a policy on the menu and `StepReadsBelow`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  coarse form
* `V`: the values collected
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `[DecidableEq X]`: equality of states, to recognise the pair
* `G`: the coarse game form
* `hG`: the rank law of `G` (every move lowers the rank)
* `σ`: the coarse state policy
* `hσ`: `σ` charges menu actions only
* `w`: the weight of each coarse move (the metric's discounting, usually `G.weight δ`)
* `cm`: the contribution of each coarse move, collected at its landing
* `κ`: the factor of each coarse move on the value of its landing state
* `bd`: the boundary values at the terminal states
* `x₀`: the source state of the pair
* `e₀`, `y₀`: the draw of the pair, its event type and pre-event state
* `a₀`: the action of the pair
* `F`: the reader of the pair
* `hF`: `F` reads the continuation values only below `x₀` (`StepReadsBelow`)

The result is `RankLocal G.rank (G.readStep w σ cm κ bd x₀ e₀ y₀ a₀ F)`. -/
theorem EventGameForm.readStep_local (G : EventGameForm S X K D) (hG : G.RankLaw)
    {σ : StatePolicy S X K} (hσ : σ.OnMenu G) (w : Move S X → K) (cm : Move S X → V)
    (κ : Move S X → K) (bd : X → V) (x₀ : X) (e₀ : S.E) (y₀ : X) (a₀ : S.A)
    {F : (X → V) → V} (hF : G.StepReadsBelow x₀ F) :
    RankLocal G.rank (G.readStep w σ cm κ bd x₀ e₀ y₀ a₀ F) := by
  intro x v v' hvv
  unfold readStep
  congr 1
  refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
  refine FinDist.expect_congr _ _ _ fun a ha ha0 => ?_
  have hpc : (G.pre x).Charges p.1 := ⟨p.2, hp, hp0⟩
  have hac : a.1 ∈ G.menuAt p.1.1 p.1.2 := hσ _ _ a.1 ⟨a.2, ha, ha0⟩
  split_ifs with h
  · exact hF v v' fun y hy => hvv y (by rw [h.1]; exact hy)
  · refine FinDist.expect_congr _ _ _ fun q hq hq0 => ?_
    rw [hvv q.1 (hG ⟨x, p.1.1, p.1.2, a.1, q.1⟩ ⟨hpc, hac, ⟨q.2, hq, hq0⟩⟩)]

/-- the defining equation of `readValue`: at a state `x`, the boundary value if `x` is terminal,
plus the mean over the draw and the action of `F` applied to the value function at the pair, and
of the model's own weighted terms with the value at the landing state at every other step.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  coarse form
* `V`: the values collected
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `[DecidableEq X]`: equality of states, to recognise the pair
* `G`: the coarse game form
* `hG`: the rank law of `G`
* `σ`: the coarse state policy
* `hσ`: `σ` charges menu actions only
* `w`: the weight of each coarse move (the metric's discounting, usually `G.weight δ`)
* `cm`: the contribution of each coarse move, collected at its landing
* `κ`: the factor of each coarse move on the value of its landing state
* `bd`: the boundary values at the terminal states
* `x₀`: the source state of the pair
* `e₀`, `y₀`: the draw of the pair, its event type and pre-event state
* `a₀`: the action of the pair
* `F`: the reader of the pair
* `hF`: `F` reads the continuation values only below `x₀` (`StepReadsBelow`)
* `x`: the state at which the equation is read

The result is the equation of `G.readValue w σ cm κ bd x₀ e₀ y₀ a₀ F x` with its one-step form. -/
theorem EventGameForm.readValue_eq (G : EventGameForm S X K D) (hG : G.RankLaw)
    {σ : StatePolicy S X K} (hσ : σ.OnMenu G) (w : Move S X → K) (cm : Move S X → V)
    (κ : Move S X → K) (bd : X → V) (x₀ : X) (e₀ : S.E) (y₀ : X) (a₀ : S.A)
    {F : (X → V) → V} (hF : G.StepReadsBelow x₀ F) (x : X) :
    G.readValue w σ cm κ bd x₀ e₀ y₀ a₀ F x
      = (if G.isTerminal x then bd x else 0)
        + (G.pre x).expect fun p => (σ p.1 p.2).expect fun a =>
            if x = x₀ ∧ p.1 = e₀ ∧ p.2 = y₀ ∧ a = a₀ then
              F (G.readValue w σ cm κ bd x₀ e₀ y₀ a₀ F)
            else (G.land p.1 p.2 a).expect fun x' =>
              w ⟨x, p.1, p.2, a, x'⟩ • cm ⟨x, p.1, p.2, a, x'⟩
                + (w ⟨x, p.1, p.2, a, x'⟩ * κ ⟨x, p.1, p.2, a, x'⟩)
                  • G.readValue w σ cm κ bd x₀ e₀ y₀ a₀ F x' :=
  rankFix_eq (G.readStep_local hG hσ w cm κ bd x₀ e₀ y₀ a₀ hF) 0 x

/-- at states of rank below the pair the value does not depend on the reader of the pair (no
hypothesis on the readers is needed).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  coarse form
* `V`: the values collected
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `[DecidableEq X]`: equality of states, to recognise the pair
* `G`: the coarse game form
* `hG`: the rank law of `G`
* `σ`: the coarse state policy
* `hσ`: `σ` charges menu actions only
* `w`: the weight of each coarse move (the metric's discounting, usually `G.weight δ`)
* `cm`: the contribution of each coarse move, collected at its landing
* `κ`: the factor of each coarse move on the value of its landing state
* `bd`: the boundary values at the terminal states
* `x₀`: the source state of the pair
* `e₀`, `y₀`: the draw of the pair, its event type and pre-event state
* `a₀`: the action of the pair
* `F`, `F'`: the two readers of the pair
* `x`: the state
* `hx`: `x` has rank below `x₀`

The result is the equation of the values at `x` with the readers `F` and `F'`. -/
theorem EventGameForm.readValue_below (G : EventGameForm S X K D) (hG : G.RankLaw)
    {σ : StatePolicy S X K} (hσ : σ.OnMenu G) (w : Move S X → K) (cm : Move S X → V)
    (κ : Move S X → K) (bd : X → V) (x₀ : X) (e₀ : S.E) (y₀ : X) (a₀ : S.A)
    (F F' : (X → V) → V) (x : X) (hx : G.rank x < G.rank x₀) :
    G.readValue w σ cm κ bd x₀ e₀ y₀ a₀ F x = G.readValue w σ cm κ bd x₀ e₀ y₀ a₀ F' x := by
  -- away from the pair the one-step operator does not read `F` and is local
  have hne : ∀ z, z ≠ x₀ → ∀ (H : (X → V) → V) v,
      G.readStep w σ cm κ bd x₀ e₀ y₀ a₀ H z v = G.readStep w σ cm κ bd x₀ e₀ y₀ a₀ F' z v := by
    intro z hz H v
    simp only [readStep, hz, false_and, ↓reduceIte]
  have hloc : ∀ z, z ≠ x₀ → ∀ v v' : X → V, (∀ y, G.rank y < G.rank z → v y = v' y) →
      G.readStep w σ cm κ bd x₀ e₀ y₀ a₀ F' z v = G.readStep w σ cm κ bd x₀ e₀ y₀ a₀ F' z v' := by
    intro z hz v v' hvv
    simp only [readStep, hz, false_and, ↓reduceIte]
    congr 1
    refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
    refine FinDist.expect_congr _ _ _ fun a ha ha0 => ?_
    refine FinDist.expect_congr _ _ _ fun q hq hq0 => ?_
    rw [hvv q.1 (hG ⟨z, p.1.1, p.1.2, a.1, q.1⟩
      ⟨⟨p.2, hp, hp0⟩, hσ _ _ a.1 ⟨a.2, ha, ha0⟩, ⟨q.2, hq, hq0⟩⟩)]
  have key : ∀ n z, G.rank z < G.rank x₀ →
      rankRec (G.readStep w σ cm κ bd x₀ e₀ y₀ a₀ F) 0 n z
        = rankRec (G.readStep w σ cm κ bd x₀ e₀ y₀ a₀ F') 0 n z := by
    intro n
    induction n with
    | zero => intro z _; rfl
    | succ n ih =>
      intro z hz
      have hz' : z ≠ x₀ := fun h => by rw [h] at hz; exact lt_irrefl _ hz
      show G.readStep w σ cm κ bd x₀ e₀ y₀ a₀ F z (rankRec _ 0 n)
        = G.readStep w σ cm κ bd x₀ e₀ y₀ a₀ F' z (rankRec _ 0 n)
      rw [hne z hz' F]
      exact hloc z hz' _ _ fun y hy => ih y (lt_trans hy hz)
  exact key _ x hx

omit [AddCommMonoid V] [Module K V] in
/-- needed to compile: the inputs with one replaced step obey `InputsLower` when the input charges
only states below the pair.

* `S`: the signature of the coarse form
* `X`: the coarse states
* `K`: the scalars
* `V`: the values of the input
* `[Semiring K]`: the weight 0 (to say which states are charged)
* `[DecidableEq X]`: equality of states, to recognise the pair
* `G`: the coarse game form, with the default type of laws of waiting times
* `x₀`: the source state of the pair
* `e₀`, `y₀`: the draw of the pair, its event type and pre-event state
* `a₀`: the action of the pair
* `s`: the input at the pair
* `bd`: the boundary values
* `hs`: every state that the kernel of `s` charges has rank below `x₀`

The result is `G.InputsLower (StepInputs.only x₀ e₀ y₀ a₀ s bd)`. -/
theorem EventGameForm.inputsLower_only (G : EventGameForm S X K) (x₀ : X) (e₀ : S.E) (y₀ : X)
    (a₀ : S.A) (s : StepInput X K V) (bd : X → ℕ → V)
    (hs : ∀ x', s.kern.Charges x' → G.rank x' < G.rank x₀) :
    G.InputsLower (StepInputs.only x₀ e₀ y₀ a₀ s bd) := by
  intro x e y a s' h x' hx'
  by_cases hc : x = x₀ ∧ e = e₀ ∧ y = y₀ ∧ a = a₀
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
    simp only [StepInputs.only, and_self, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact hs x' hx'
  · simp [StepInputs.only, hc] at h

omit [DecidableEq X] in
/-- needed to compile: the reader of an input that charges only states below the pair reads the
continuation values only there.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  coarse form
* `V`: the values collected
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `G`: the coarse game form, read for its rank
* `cm`: the contribution of each coarse move, collected at its landing
* `κ`: the factor of each coarse move on the value of its landing state
* `x₀`: the source state of the pair
* `e₀`, `y₀`: the draw of the pair, its event type and pre-event state
* `a₀`: the action of the pair
* `s`: the input at the pair
* `hs`: every state that the kernel of `s` charges has rank below `x₀`

The result is `G.StepReadsBelow x₀ fun v => s.read (arrivalAt cm κ x₀ e₀ y₀ a₀ v)`. -/
theorem EventGameForm.stepReadsBelow_read (G : EventGameForm S X K D) (cm : Move S X → V)
    (κ : Move S X → K) (x₀ : X) (e₀ : S.E) (y₀ : X) (a₀ : S.A) (s : StepInput X K V)
    (hs : ∀ x', s.kern.Charges x' → G.rank x' < G.rank x₀) :
    G.StepReadsBelow x₀ fun v => s.read (arrivalAt cm κ x₀ e₀ y₀ a₀ v) := by
  intro v v' hv
  simp only [StepInput.read]
  congr 1
  refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
  unfold arrivalAt
  rw [hv p.1 (hs p.1 ⟨p.2, hp, hp0⟩)]

/-- **the replacement candidate is the affine case of the reader**: `linValueRepl` with the one
replaced step `s` is `readValue` with the reader `s.read` of the arrival terms.

* `S`: the signature of the coarse form
* `X`: the coarse states
* `K`: the scalars
* `V`: the values collected
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `[DecidableEq X]`: equality of states, to recognise the pair
* `G`: the coarse game form, with the default type of laws of waiting times
* `hG`: the rank law of `G`
* `σ`: the coarse state policy
* `hσ`: `σ` charges menu actions only
* `w`: the weight of each coarse move (the metric's discounting, usually `G.weight δ`)
* `cm`: the contribution of each coarse move, collected at its landing
* `κ`: the factor of each coarse move on the value of its landing state
* `bd`: the boundary value at a terminal state for each number of cells passed (read with 0)
* `x₀`: the source state of the pair
* `e₀`, `y₀`: the draw of the pair, its event type and pre-event state
* `a₀`: the action of the pair
* `s`: the input at the pair
* `hs`: every state that the kernel of `s` charges has rank below `x₀`

The result is the equation of `G.linValueRepl w (StepInputs.only x₀ e₀ y₀ a₀ s bd) σ cm κ` and
`G.readValue` with the boundary values `bd x 0` and the reader
`s.read ∘ arrivalAt cm κ x₀ e₀ y₀ a₀`. -/
theorem EventGameForm.readValue_repl (G : EventGameForm S X K) (hG : G.RankLaw)
    {σ : StatePolicy S X K} (hσ : σ.OnMenu G) (w : Move S X → K) (cm : Move S X → V)
    (κ : Move S X → K) (bd : X → ℕ → V) (x₀ : X) (e₀ : S.E) (y₀ : X) (a₀ : S.A)
    (s : StepInput X K V) (hs : ∀ x', s.kern.Charges x' → G.rank x' < G.rank x₀) :
    G.linValueRepl w (StepInputs.only x₀ e₀ y₀ a₀ s bd) σ cm κ
      = G.readValue w σ cm κ (fun x => bd x 0) x₀ e₀ y₀ a₀
          fun v => s.read (arrivalAt cm κ x₀ e₀ y₀ a₀ v) := by
  have hI := G.inputsLower_only x₀ e₀ y₀ a₀ s bd hs
  apply rankFix_unique (G.readStep_local hG hσ w cm κ _ x₀ e₀ y₀ a₀
    (G.stepReadsBelow_read cm κ x₀ e₀ y₀ a₀ s hs)) 0
  intro x
  rw [G.linValueRepl_eq hG hσ w hI cm κ x]
  unfold readStep
  congr 1
  refine congrArg _ (funext fun p => congrArg _ (funext fun a => ?_))
  by_cases hc : x = x₀ ∧ p.1 = e₀ ∧ p.2 = y₀ ∧ a = a₀
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
    simp only [EventGameForm.stepWith, StepInputs.only, and_self, ↓reduceIte, Option.getD_some,
      StepInput.read]
    rfl
  · simp only [EventGameForm.stepWith, StepInputs.only, hc, ↓reduceIte, Option.getD_none,
      EventGameForm.ownStep, zero_add, FinDist.expect_reweight, smul_add, mul_smul]

/-- the model's own step at the pair, as a function of the continuation values: the mean under the
landing law of the pair of `w • cm + (w * κ) • v`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  coarse form
* `V`: the values collected
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `G`: the coarse game form, read for its landing law
* `w`: the weight of each coarse move (the metric's discounting, usually `G.weight δ`)
* `cm`: the contribution of each coarse move, collected at its landing
* `κ`: the factor of each coarse move on the value of its landing state
* `x₀`: the source state of the pair
* `e₀`, `y₀`: the draw of the pair, its event type and pre-event state
* `a₀`: the action of the pair
* `v`: the continuation values

The result is the value of the model's own step at `v`, an element of `V`. -/
def EventGameForm.ownRead (G : EventGameForm S X K D) (w : Move S X → K) (cm : Move S X → V)
    (κ : Move S X → K) (x₀ : X) (e₀ : S.E) (y₀ : X) (a₀ : S.A) (v : X → V) : V :=
  (G.land e₀ y₀ a₀).expect fun x' =>
    w ⟨x₀, e₀, y₀, a₀, x'⟩ • cm ⟨x₀, e₀, y₀, a₀, x'⟩
      + (w ⟨x₀, e₀, y₀, a₀, x'⟩ * κ ⟨x₀, e₀, y₀, a₀, x'⟩) • v x'

/-- with the model's own step at the pair, `readValue` is the linear value with the continuation
`bd` (no law needed).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  coarse form
* `V`: the values collected
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `[DecidableEq X]`: equality of states, to recognise the pair
* `G`: the coarse game form
* `w`: the weight of each coarse move (the metric's discounting, usually `G.weight δ`)
* `σ`: the coarse state policy under which the model is evaluated (the closed model)
* `cm`: the contribution of each coarse move, collected at its landing
* `κ`: the factor of each coarse move on the value of its landing state
* `bd`: the boundary values at the terminal states
* `x₀`: the source state of the pair
* `e₀`, `y₀`: the draw of the pair, its event type and pre-event state
* `a₀`: the action of the pair

The result is the equation `G.readValue w σ cm κ bd x₀ e₀ y₀ a₀ (G.ownRead w cm κ x₀ e₀ y₀ a₀)
= G.linValue w σ cm κ bd`. -/
theorem EventGameForm.readValue_own (G : EventGameForm S X K D) (w : Move S X → K)
    (σ : StatePolicy S X K) (cm : Move S X → V) (κ : Move S X → K) (bd : X → V) (x₀ : X)
    (e₀ : S.E) (y₀ : X) (a₀ : S.A) :
    G.readValue w σ cm κ bd x₀ e₀ y₀ a₀ (G.ownRead w cm κ x₀ e₀ y₀ a₀)
      = G.linValue w σ cm κ bd := by
  unfold readValue linValue linSolve
  congr 1
  funext x v
  simp only [readStep, linStep, linConst, linKernel, moveLaw, FinKernel.toKern,
    FinDist.expect_toFinsupp, FinDist.expect_map, FinDist.expect_reweight, FinDist.expect_bind,
    add_assoc, ← FinDist.expect_add_fun]
  refine congrArg _ (congrArg _ (funext fun p => congrArg _ (funext fun a => ?_)))
  split_ifs with hc
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
    rfl
  · rfl

end Reader

/-- `readValue` is monotone in the reader of the pair, for a well-formed coarse form, a policy at
the draws, and weights and factors that are not negative.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  coarse form
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered semiring
* `[DecidableEq X]`: equality of states, to recognise the pair
* `[WaitWF D]`: the well-formedness of the laws of waiting times, which `WF` asks
* `G`: the coarse game form
* `hG`: `G` is well formed
* `σ`: the coarse state policy
* `hσ`: `σ` is a policy at the draws of `G`
* `w`: the weight of each coarse move (the metric's discounting, usually `G.weight δ`)
* `hw`: the weights are not negative
* `cm`: the contribution of each coarse move, a scalar
* `κ`: the factor of each coarse move on the value of its landing state
* `hκ`: the factors are not negative
* `bd`: the boundary values at the terminal states
* `x₀`: the source state of the pair
* `e₀`, `y₀`: the draw of the pair, its event type and pre-event state
* `a₀`: the action of the pair
* `F`, `F'`: the two readers of the pair
* `hF`: `F v ≤ F' v'` whenever `v ≤ v'` pointwise
* `x`: the state

The result is `G.readValue w σ cm κ bd x₀ e₀ y₀ a₀ F x
≤ G.readValue w σ cm κ bd x₀ e₀ y₀ a₀ F' x`. -/
theorem EventGameForm.readValue_mono [Semiring K] [PartialOrder K] [IsOrderedRing K]
    [DecidableEq X] [WaitWF D] (G : EventGameForm S X K D) (hG : G.WF) {σ : StatePolicy S X K}
    (hσ : σ.IsPolicyAtDraws G) {w : Move S X → K} (hw : ∀ m, 0 ≤ w m) (cm : Move S X → K)
    {κ : Move S X → K} (hκ : ∀ m, 0 ≤ κ m) (bd : X → K) (x₀ : X) (e₀ : S.E) (y₀ : X)
    (a₀ : S.A) {F F' : (X → K) → K} (hF : ∀ v v' : X → K, (∀ x, v x ≤ v' x) → F v ≤ F' v')
    (x : X) :
    G.readValue w σ cm κ bd x₀ e₀ y₀ a₀ F x ≤ G.readValue w σ cm κ bd x₀ e₀ y₀ a₀ F' x := by
  refine rankFix_rel (· ≤ ·) G.rank (fun _ => le_rfl) (fun x v v' hv => ?_) x
  unfold EventGameForm.readStep
  apply add_le_add le_rfl
  refine expect_le_charged (hG.pre_nonneg x) fun p hp => ?_
  refine expect_le_charged (hσ.prob x p hp (hG.menu_ok x p hp).1).1 fun a ha => ?_
  split_ifs
  · exact hF v v' hv
  · refine expect_le_charged (hG.land_prob x p hp a (hσ.onMenu _ _ _ ha)).1 fun x' _ => ?_
    simp only [smul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hv x') (mul_nonneg (hw _) (hκ _)))

/-! ## The values that a sub-model gives at the pair -/

/-- named hypothesis: every terminal state of the sub-model is sent below the pair by the exit map,
so that the coarse recursion stays well founded.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  coarse form
* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the sub-model
* `G`: the coarse game form, read for its rank
* `Gs`: the sub-model, read for its terminal states
* `exit`: the exit map from the states of the sub-model to the coarse states
* `x₀`: the source state of the pair

The result is the proposition `∀ s, Gs.isTerminal s = true → G.rank (exit s) < G.rank x₀`. -/
def ExitsBelow (G : EventGameForm S X K D) (Gs : EventGameForm Ss Xs K Ds) (exit : Xs → X)
    (x₀ : X) : Prop :=
  ∀ s, Gs.isTerminal s = true → G.rank (exit s) < G.rank x₀

/-- **the value at the pair for one resolution**: the mean under the entry law of the staged linear
value of the sub-model under `σs`, with the contributions `ws • cms`, the factors `ws * κs` and
the continuation `f (exit s)` at its terminal states `s`.

* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the sub-model
* `X`: the coarse states
* `K`: the scalars
* `V`: the values collected
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `Gs`: the sub-model, a game form beneath the pair
* `entry`: the entry law, where `Gs` is entered when the action of the pair is taken
* `exit`: the exit map, read at the terminal states of `Gs`
* `ws`: the weight of each move of the sub-model (the metric's discounting, usually
  `Gs.weight δ`)
* `σs`: the state policy that closes the sub-model, the resolution included
* `cms`: the contribution of each move of the sub-model
* `κs`: the factor of each move of the sub-model
* `f`: the arrival terms at the exits' images, a function on the coarse states

The result is the value at the pair, an element of `V`. -/
def subValue [Semiring K] [AddCommMonoid V] [Module K V] (Gs : EventGameForm Ss Xs K Ds)
    (entry : FinDist K Xs) (exit : Xs → X) (ws : Move Ss Xs → K) (σs : StatePolicy Ss Xs K)
    (cms : Move Ss Xs → V) (κs : Move Ss Xs → K) (f : X → V) : V :=
  entry.expect ((EventGameForm.Staged.linear Gs σs (fun m => ws m • cms m)
    (fun m => ws m * κs m) fun s => f (exit s)).value 0)

/-- **the replacement input computed from the sub-model**: its constant is the same mean with the
continuation `0`; its kernel is the image under `exit` of the first-arrival law at the terminal
states, averaged under the entry law (an entry state that is terminal is its own exit), in
canonical form.

* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the sub-model
* `X`: the coarse states
* `K`: the scalars
* `V`: the values collected
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `[DecidableEq X]`, `[DecidableEq K]`: equality of states and of weights, for the canonical form
* `Gs`: the sub-model, a game form beneath the pair
* `entry`: the entry law, where `Gs` is entered when the action of the pair is taken
* `exit`: the exit map, read at the terminal states of `Gs`
* `ws`: the weight of each move of the sub-model (the metric's discounting, usually
  `Gs.weight δ`)
* `σs`: the state policy that closes the sub-model, the resolution included
* `cms`: the contribution of each move of the sub-model
* `κs`: the factor of each move of the sub-model

The result is the input `(c*, K*)` at the pair. -/
def subInput [Semiring K] [AddCommMonoid V] [Module K V] [DecidableEq X] [DecidableEq K]
    (Gs : EventGameForm Ss Xs K Ds) (entry : FinDist K Xs) (exit : Xs → X)
    (ws : Move Ss Xs → K) (σs : StatePolicy Ss Xs K) (cms : Move Ss Xs → V)
    (κs : Move Ss Xs → K) : StepInput X K V :=
  ⟨entry.expect ((EventGameForm.Staged.linear Gs σs (fun m => ws m • cms m)
      (fun m => ws m * κs m) 0).value 0),
    ((entry.bind fun s => if Gs.isTerminal s then FinDist.pure s
      else elimKernelL Gs.rank (Gs.linKernel σs fun m => ws m * κs m) Gs.isTerminal s).map
        exit).normal⟩

/-- needed to compile: the first-arrival kernel on lists charges only retained points.

* `K`: the scalars
* `[Semiring K]`: the arithmetic of the weights
* `α`: the points
* `rank`: the rank on which the elimination recurses
* `k`: the kernel, given by lists
* `keep`: the retained points
* `x`: the start point
* `y`: the charged point
* `h`: `elimKernelL rank k keep x` charges `y`

The result is `keep y = true`. -/
private theorem elimKernelL_keep [Semiring K] {α : Type} (rank : α → ℕ) (k : FinKernel K α α)
    (keep : α → Bool) (x y : α) (h : (elimKernelL rank k keep x).Charges y) : keep y = true := by
  have key : ∀ n x, (rankRec (elimStepL k keep) (fun _ => FinDist.zero) n x).Charges y →
      keep y = true := by
    intro n
    induction n with
    | zero => intro x h; obtain ⟨w, hw, -⟩ := h; simp [rankRec, FinDist.zero] at hw
    | succ n ih =>
      intro x h
      have h' : ((k x).bind fun z => if keep z then FinDist.pure z
          else rankRec (elimStepL k keep) (fun _ => FinDist.zero) n z).Charges y := h
      obtain ⟨z, -, hz⟩ := FinDist.Charges.of_bind h'
      by_cases hk : keep z = true
      · simp only [hk, ↓reduceIte] at hz
        rw [FinDist.Charges.of_pure hz]
        exact hk
      · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hz
        exact ih z hz
  exact key _ x h

/-- the kernel of the input charges only states below the pair (no law of the sub-model is needed).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  coarse form
* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the sub-model
* `V`: the values collected
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `[DecidableEq X]`, `[DecidableEq K]`: as in `subInput`
* `G`: the coarse game form, read for its rank
* `Gs`: the sub-model
* `entry`: the entry law
* `exit`: the exit map
* `x₀`: the source state of the pair
* `hex`: every terminal state of `Gs` is sent below `x₀` (`ExitsBelow`)
* `ws`: the weight of each move of the sub-model
* `σs`: the state policy that closes the sub-model
* `cms`: the contribution of each move of the sub-model
* `κs`: the factor of each move of the sub-model
* `x'`: a coarse state

The result is: if the kernel of `subInput Gs entry exit ws σs cms κs` charges `x'`, then
`G.rank x' < G.rank x₀`. -/
theorem subInput_charges [Semiring K] [AddCommMonoid V] [Module K V] [DecidableEq X]
    [DecidableEq K] (G : EventGameForm S X K D) (Gs : EventGameForm Ss Xs K Ds)
    (entry : FinDist K Xs) (exit : Xs → X) (x₀ : X) (hex : ExitsBelow G Gs exit x₀)
    (ws : Move Ss Xs → K) (σs : StatePolicy Ss Xs K) (cms : Move Ss Xs → V)
    (κs : Move Ss Xs → K) :
    ∀ x', (subInput Gs entry exit ws σs cms κs).kern.Charges x' → G.rank x' < G.rank x₀ := by
  intro x' hx'
  obtain ⟨s, hs, rfl⟩ := FinDist.charges_map_iff.1 (charges_of_normal hx')
  obtain ⟨t, -, ht⟩ := FinDist.Charges.of_bind hs
  apply hex
  by_cases hterm : Gs.isTerminal t = true
  · simp only [hterm, ↓reduceIte] at ht
    rw [FinDist.Charges.of_pure ht]
    exact hterm
  · simp only [hterm, Bool.false_eq_true, ↓reduceIte] at ht
    exact elimKernelL_keep _ _ _ _ _ ht

/-- needed to compile: a linear system whose constant is read only at the terminal states, where the
kernel vanishes, is solved by the first-arrival kernel at the terminal states.

* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `α`: the states of the system
* `rank`: the rank on which the system is solved
* `k`: the kernel, with values in measures
* `hk`: `k` lowers the rank
* `term`: the terminal states
* `hterm`: `k` vanishes at the terminal states
* `cont`: the continuation at the terminal states
* `x`: the state

The result is: the solution at `x` is `cont x` if `x` is terminal, else the expectation of
`cont` under the first-arrival law of `k` at the terminal states. -/
private theorem linSolve_terminal [Semiring K] [AddCommMonoid V] [Module K V] {α : Type}
    {rank : α → ℕ} {k : Kern K α α} (hk : RankDecreasing rank k) (term : α → Bool)
    (hterm : ∀ x, term x = true → k x = 0) (cont : α → V) (x : α) :
    linSolve rank (fun x => if term x then cont x else 0) k x
      = if term x then cont x else Meas.expect (elimKernel rank k {y | term y = false} x) cont := by
  have h := linSolve_unique hk (fun x => if term x then cont x else 0)
    (fun x => if term x then cont x else Meas.expect (elimKernel rank k {y | term y = false} x)
      cont) ?_
  · exact (congrFun h x).symm
  intro x
  by_cases ht : term x = true
  · simp [ht, hterm x ht]
  · simp only [ht, Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [elimKernel_eq _ hk, Meas.expect_bind]
    refine Meas.expect_congr fun y _ => ?_
    by_cases hy : term y = true
    · simp [hy]
    · simp [hy]

/-- **superposition**: for one resolution the value at the pair is the affine map of the input
computed from the sub-model (commutative scalars).

* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the sub-model
* `X`: the coarse states
* `K`: the scalars
* `V`: the values collected
* `[CommSemiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the commutative
  semiring `K`
* `[DecidableEq X]`, `[DecidableEq K]`: as in `subInput`
* `Gs`: the sub-model
* `hGs`: the rank law of `Gs`
* `entry`: the entry law
* `exit`: the exit map
* `ws`: the weight of each move of the sub-model
* `σs`: the state policy that closes the sub-model, the resolution included
* `hσ`: `σs` charges menu actions only
* `cms`: the contribution of each move of the sub-model
* `κs`: the factor of each move of the sub-model
* `f`: the arrival terms at the exits' images

The result is the equation `subValue Gs entry exit ws σs cms κs f
= (subInput Gs entry exit ws σs cms κs).read f`. -/
theorem subValue_eq_input [CommSemiring K] [AddCommMonoid V] [Module K V] [DecidableEq X]
    [DecidableEq K] (Gs : EventGameForm Ss Xs K Ds) (hGs : Gs.RankLaw) (entry : FinDist K Xs)
    (exit : Xs → X) (ws : Move Ss Xs → K) {σs : StatePolicy Ss Xs K} (hσ : σs.OnMenu Gs)
    (cms : Move Ss Xs → V) (κs : Move Ss Xs → K) (f : X → V) :
    subValue Gs entry exit ws σs cms κs f = (subInput Gs entry exit ws σs cms κs).read f := by
  have hrank : RankDecreasing Gs.rank (Gs.linKernel σs fun m => ws m * κs m).toKern :=
    (Gs.linKernel_rankDecreasing hGs σs hσ _).toKern
  have hterm : ∀ s, Gs.isTerminal s = true →
      (Gs.linKernel σs fun m => ws m * κs m).toKern s = 0 := by
    intro s hs
    have he : Gs.pre s = FinDist.zero := FinDist.ext (List.isEmpty_iff.1 hs)
    show (Gs.linKernel σs (fun m => ws m * κs m) s).toFinsupp = 0
    simp only [EventGameForm.linKernel, EventGameForm.moveLaw, he]
    rfl
  -- the value splits into the part with the continuation `0` and the part read at the exits
  have hsplit : (EventGameForm.Staged.linear Gs σs (fun m => ws m • cms m) (fun m => ws m * κs m)
      fun s => f (exit s)).value 0
        = fun s => Gs.linValue ws σs cms κs 0 s
          + linSolve Gs.rank (fun s => if Gs.isTerminal s then f (exit s) else 0)
              (Gs.linKernel σs fun m => ws m * κs m).toKern s := by
    rw [EventGameForm.Staged.linear_value]
    unfold EventGameForm.linValue
    rw [← linSolve_add hrank]
    congr 1
    funext s
    simp only [EventGameForm.linConst, Pi.zero_apply, ite_self, zero_add]
    exact add_comm _ _
  unfold subValue subInput StepInput.read
  rw [hsplit, EventGameForm.Staged.linear_value, FinDist.expect_add_fun]
  congr 1
  rw [expect_normal, FinDist.expect_map, FinDist.expect_bind]
  refine congrArg _ (funext fun s => ?_)
  rw [linSolve_terminal hrank Gs.isTerminal hterm (fun s => f (exit s)) s]
  split_ifs
  · simp
  · rw [← FinDist.expect_toFinsupp, elimKernelL_toFinsupp]

/-- with no mover, `withChoice` is the recursion itself.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `G`: the game form
* `β`, `γ`: the values of states and of state–action pairs
* `T`: the combinators of the staged recursion
* `op`: the binary operation, not read

The result is the equation `T.withChoice (fun _ => false) op = T`. -/
theorem EventGameForm.Staged.withChoice_none {G : EventGameForm S X K D} {β γ : Type}
    (T : EventGameForm.Staged G β γ γ) (op : γ → γ → γ) :
    T.withChoice (fun _ => false) op = T := by
  cases T; rfl

/-- needed to compile: the action stage of the movers `who` at a non-empty menu is the fold of `op`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `G`: the game form
* `β`, `γ`: the values of states and of state–action pairs
* `T`: the combinators of the staged recursion
* `who`: the movers whose action stage is replaced
* `op`: the binary operation
* `x`: the state
* `e`, `y`: the draw, its event type and pre-event state
* `q`: the value of each action
* `h`: the owner of `e` is in `who`
* `a`, `l`: the first action of the menu and the others
* `hm`: the menu at `(e, y)` is `a :: l`

The result is the equation of the action stage with the fold of `op` over `l` started at `q a`. -/
private theorem act_choice_cons {G : EventGameForm S X K D} {β γ : Type}
    (T : EventGameForm.Staged G β γ γ) (who : S.M → Bool) (op : γ → γ → γ) (x : X) {e : S.E}
    {y : X} (q : S.A → γ) (h : who (S.owner e) = true) {a : S.A} {l : List S.A}
    (hm : G.menuAt e y = a :: l) :
    (T.withChoice who op).act x e y q = l.foldl (fun acc b => op acc (q b)) (q a) := by
  simp only [EventGameForm.Staged.withChoice, h, ↓reduceIte, hm]

/-- needed to compile: the action stage of the other movers is left as it is.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `G`: the game form
* `β`, `γ`: the values of states and of state–action pairs
* `T`: the combinators of the staged recursion
* `who`: the movers whose action stage is replaced
* `op`: the binary operation
* `x`: the state
* `e`, `y`: the draw, its event type and pre-event state
* `q`: the value of each action
* `h`: the owner of `e` is not in `who`

The result is the equation of the action stage with that of `T`. -/
private theorem act_choice_off {G : EventGameForm S X K D} {β γ : Type}
    (T : EventGameForm.Staged G β γ γ) (who : S.M → Bool) (op : γ → γ → γ) (x : X) {e : S.E}
    {y : X} (q : S.A → γ) (h : who (S.owner e) = false) :
    (T.withChoice who op).act x e y q = T.act x e y q := by
  simp only [EventGameForm.Staged.withChoice, h, Bool.false_eq_true, ↓reduceIte]

/-- needed to compile: two staged linear recursions with choice compare state by state when their
action stages compare at the charged draws.

* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the form
* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered semiring
* `[WaitWF Ds]`: the well-formedness of the laws of waiting times, which `WF` asks
* `Gs`: the game form
* `hGs`: `Gs` is well formed
* `σ`, `σ'`: the state policies of the two recursions
* `c`: the contribution of each move
* `k`: the factor of each move
* `hk`: the factors are not negative
* `cont`, `cont'`: the continuations at the terminal states of the two recursions
* `hcont`: `cont ≤ cont'` pointwise
* `who`, `who'`: the movers whose action stage is replaced in each
* `op`, `op'`: the binary operations of the two
* `hact`: at every charged draw the action stage of the first is at most that of the second, for
  values of the actions that compare on the menu
* `x`: the state

The result is the comparison of the two values at `x`. -/
private theorem choice_value_le [Semiring K] [PartialOrder K] [IsOrderedRing K] [WaitWF Ds]
    {Gs : EventGameForm Ss Xs K Ds} (hGs : Gs.WF) {σ σ' : StatePolicy Ss Xs K}
    {c k : Move Ss Xs → K} (hk : ∀ m, 0 ≤ k m) {cont cont' : Xs → K}
    (hcont : ∀ s, cont s ≤ cont' s) {who who' : Ss.M → Bool} {op op' : K → K → K}
    (hact : ∀ x p, (Gs.pre x).Charges p → ∀ q q' : Ss.A → K,
      (∀ a ∈ Gs.menuAt p.1 p.2, q a ≤ q' a) →
        ((EventGameForm.Staged.linear Gs σ c k cont).withChoice who op).act x p.1 p.2 q
          ≤ ((EventGameForm.Staged.linear Gs σ' c k cont').withChoice who' op').act x p.1 p.2 q')
    (x : Xs) :
    ((EventGameForm.Staged.linear Gs σ c k cont).withChoice who op).value 0 x
      ≤ ((EventGameForm.Staged.linear Gs σ' c k cont').withChoice who' op').value 0 x := by
  unfold EventGameForm.Staged.value
  refine rankFix_rel (· ≤ ·) Gs.rank (fun _ => le_rfl) (fun x v v' hv => ?_) x
  show (if Gs.isTerminal x then cont x else 0)
      + (Gs.pre x).expect (fun p =>
          ((EventGameForm.Staged.linear Gs σ c k cont).withChoice who op).act x p.1 p.2
            fun a => (Gs.land p.1 p.2 a).expect fun x' =>
              c ⟨x, p.1, p.2, a, x'⟩ + k ⟨x, p.1, p.2, a, x'⟩ • v x')
    ≤ (if Gs.isTerminal x then cont' x else 0)
      + (Gs.pre x).expect (fun p =>
          ((EventGameForm.Staged.linear Gs σ' c k cont').withChoice who' op').act x p.1 p.2
            fun a => (Gs.land p.1 p.2 a).expect fun x' =>
              c ⟨x, p.1, p.2, a, x'⟩ + k ⟨x, p.1, p.2, a, x'⟩ • v' x')
  apply add_le_add
  · split_ifs
    · exact hcont x
    · exact le_rfl
  · refine expect_le_charged (hGs.pre_nonneg x) fun p hp => hact x p hp _ _ fun a ha => ?_
    refine expect_le_charged (hGs.land_prob x p hp a ha).1 fun x' _ => ?_
    simp only [smul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hv x') (hk _))

/-- needed to compile: the action stage of a closed linear recursion is monotone at a charged draw
when the state policy is a policy at the draws.

* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the form
* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered semiring
* `[WaitWF Ds]`: the well-formedness of the laws of waiting times, which `WF` asks
* `Gs`: the game form
* `hGs`: `Gs` is well formed
* `σ`: the state policy
* `hσ`: `σ` is a policy at the draws of `Gs`
* `x`: the state
* `p`: the draw
* `hp`: `p` is charged from `x`
* `q`, `q'`: the two values of the actions
* `hq`: `q ≤ q'` on the menu at `p`

The result is `(σ p.1 p.2).expect q ≤ (σ p.1 p.2).expect q'`. -/
private theorem act_linear_le [Semiring K] [PartialOrder K] [IsOrderedRing K] [WaitWF Ds]
    {Gs : EventGameForm Ss Xs K Ds} (hGs : Gs.WF) {σ : StatePolicy Ss Xs K}
    (hσ : σ.IsPolicyAtDraws Gs) {x : Xs} {p : Ss.E × Xs} (hp : (Gs.pre x).Charges p)
    {q q' : Ss.A → K} (hq : ∀ a ∈ Gs.menuAt p.1 p.2, q a ≤ q' a) :
    (σ p.1 p.2).expect q ≤ (σ p.1 p.2).expect q' :=
  expect_le_charged (hσ.prob x p hp (hGs.menu_ok x p hp).1).1 fun a ha =>
    hq a (hσ.onMenu _ _ _ ha)

/-- `subValue` is monotone in the arrival terms, for a well-formed sub-model, a policy at its draws,
and an entry law, weights and factors that are not negative.

* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the sub-model
* `X`: the coarse states
* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered semiring
* `[WaitWF Ds]`: the well-formedness of the laws of waiting times, which `WF` asks
* `Gs`: the sub-model
* `hGs`: `Gs` is well formed
* `entry`: the entry law
* `hen`: the weights of the entry law are not negative
* `exit`: the exit map
* `ws`: the weight of each move of the sub-model
* `hws`: the weights are not negative
* `σs`: the state policy that closes the sub-model
* `hσ`: `σs` is a policy at the draws of `Gs`
* `cms`: the contribution of each move of the sub-model, a scalar
* `κs`: the factor of each move of the sub-model
* `hκs`: the factors are not negative
* `f`, `f'`: the two functions of arrival terms
* `hf`: `f ≤ f'` pointwise

The result is `subValue Gs entry exit ws σs cms κs f ≤ subValue Gs entry exit ws σs cms κs f'`. -/
theorem subValue_mono [Semiring K] [PartialOrder K] [IsOrderedRing K] [WaitWF Ds]
    (Gs : EventGameForm Ss Xs K Ds) (hGs : Gs.WF) {entry : FinDist K Xs} (hen : entry.NonNeg)
    (exit : Xs → X) {ws : Move Ss Xs → K} (hws : ∀ m, 0 ≤ ws m) {σs : StatePolicy Ss Xs K}
    (hσ : σs.IsPolicyAtDraws Gs) (cms : Move Ss Xs → K) {κs : Move Ss Xs → K}
    (hκs : ∀ m, 0 ≤ κs m) {f f' : X → K} (hf : ∀ x, f x ≤ f' x) :
    subValue Gs entry exit ws σs cms κs f ≤ subValue Gs entry exit ws σs cms κs f' := by
  unfold subValue
  refine expect_le_charged hen fun s _ => ?_
  have h := choice_value_le hGs (σ := σs) (σ' := σs) (c := fun m => ws m • cms m)
    (fun m => mul_nonneg (hws m) (hκs m)) (cont := fun s => f (exit s))
    (cont' := fun s => f' (exit s)) (fun s => hf _) (who := fun _ => false)
    (who' := fun _ => false) (op := fun a _ => a) (op' := fun a _ => a)
    (fun x p hp q q' hq => by
      rw [act_choice_off _ _ _ x q rfl, act_choice_off _ _ _ x q' rfl]
      exact act_linear_le hGs hσ hp hq) s
  simpa only [EventGameForm.Staged.withChoice_none] using h

/-- **the guarantee**: the action stage of the movers `who` is the minimum over the menu, state by
state; the other movers follow `σs`.  The minimum is state-wise (ruling 65): it is taken at each
move, the case of an optimiser who observes the state (indeed the source state of the move).
Under the hypotheses of `subGuar_le` it is at most the value of every resolution that gives a
policy at the draws, the lifts of policies on information states among them, so it is a lower
bound for the minimum over resolutions on information states.

* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the sub-model
* `X`: the coarse states
* `K`: the scalars
* `[Semiring K]`, `[LinearOrder K]`: the scalars, a semiring with a linear order for the minimum
* `Gs`: the sub-model, a game form beneath the pair
* `entry`: the entry law, where `Gs` is entered when the action of the pair is taken
* `exit`: the exit map, read at the terminal states of `Gs`
* `ws`: the weight of each move of the sub-model (the metric's discounting, usually
  `Gs.weight δ`)
* `σs`: the state policy of the movers other than `who`
* `cms`: the contribution of each move of the sub-model, a scalar
* `κs`: the factor of each move of the sub-model
* `who`: the unresolved movers of the sub-model
* `f`: the arrival terms at the exits' images, a function on the coarse states

The result is the guarantee at the pair, an element of `K`. -/
def subGuar [Semiring K] [LinearOrder K] (Gs : EventGameForm Ss Xs K Ds)
    (entry : FinDist K Xs) (exit : Xs → X) (ws : Move Ss Xs → K) (σs : StatePolicy Ss Xs K)
    (cms : Move Ss Xs → K) (κs : Move Ss Xs → K) (who : Ss.M → Bool) (f : X → K) : K :=
  entry.expect (((EventGameForm.Staged.linear Gs σs (fun m => ws m • cms m)
    (fun m => ws m * κs m) fun s => f (exit s)).withChoice who min).value 0)

/-- **the ceiling**: the same with the maximum.  It is state-wise likewise (ruling 65): under the
hypotheses of `le_subCeil` it is at least the value of every resolution that gives a policy at
the draws, the lifts of policies on information states among them, so it is a ceiling for the
maximum over resolutions on information states.

* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the sub-model
* `X`: the coarse states
* `K`: the scalars
* `[Semiring K]`, `[LinearOrder K]`: the scalars, a semiring with a linear order for the maximum
* `Gs`: the sub-model, a game form beneath the pair
* `entry`: the entry law, where `Gs` is entered when the action of the pair is taken
* `exit`: the exit map, read at the terminal states of `Gs`
* `ws`: the weight of each move of the sub-model (the metric's discounting, usually
  `Gs.weight δ`)
* `σs`: the state policy of the movers other than `who`
* `cms`: the contribution of each move of the sub-model, a scalar
* `κs`: the factor of each move of the sub-model
* `who`: the unresolved movers of the sub-model
* `f`: the arrival terms at the exits' images, a function on the coarse states

The result is the ceiling at the pair, an element of `K`. -/
def subCeil [Semiring K] [LinearOrder K] (Gs : EventGameForm Ss Xs K Ds)
    (entry : FinDist K Xs) (exit : Xs → X) (ws : Move Ss Xs → K) (σs : StatePolicy Ss Xs K)
    (cms : Move Ss Xs → K) (κs : Move Ss Xs → K) (who : Ss.M → Bool) (f : X → K) : K :=
  entry.expect (((EventGameForm.Staged.linear Gs σs (fun m => ws m • cms m)
    (fun m => ws m * κs m) fun s => f (exit s)).withChoice who max).value 0)

section Bracket

variable [Semiring K] [LinearOrder K]

/-- with no unresolved mover the guarantee is the value of `σs`.

* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the sub-model
* `X`: the coarse states
* `K`: the scalars
* `[Semiring K]`, `[LinearOrder K]`: the scalars, a semiring with a linear order
* `Gs`: the sub-model
* `entry`: the entry law
* `exit`: the exit map
* `ws`: the weight of each move of the sub-model
* `σs`: the state policy that closes the sub-model
* `cms`: the contribution of each move of the sub-model
* `κs`: the factor of each move of the sub-model
* `f`: the arrival terms at the exits' images

The result is the equation `subGuar Gs entry exit ws σs cms κs (fun _ => false) f
= subValue Gs entry exit ws σs cms κs f`. -/
theorem subGuar_none (Gs : EventGameForm Ss Xs K Ds) (entry : FinDist K Xs) (exit : Xs → X)
    (ws : Move Ss Xs → K) (σs : StatePolicy Ss Xs K) (cms κs : Move Ss Xs → K) (f : X → K) :
    subGuar Gs entry exit ws σs cms κs (fun _ => false) f
      = subValue Gs entry exit ws σs cms κs f := by
  simp only [subGuar, subValue, EventGameForm.Staged.withChoice_none]

/-- with no unresolved mover the ceiling is the value of `σs`.

* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the sub-model
* `X`: the coarse states
* `K`: the scalars
* `[Semiring K]`, `[LinearOrder K]`: the scalars, a semiring with a linear order
* `Gs`: the sub-model
* `entry`: the entry law
* `exit`: the exit map
* `ws`: the weight of each move of the sub-model
* `σs`: the state policy that closes the sub-model
* `cms`: the contribution of each move of the sub-model
* `κs`: the factor of each move of the sub-model
* `f`: the arrival terms at the exits' images

The result is the equation `subCeil Gs entry exit ws σs cms κs (fun _ => false) f
= subValue Gs entry exit ws σs cms κs f`. -/
theorem subCeil_none (Gs : EventGameForm Ss Xs K Ds) (entry : FinDist K Xs) (exit : Xs → X)
    (ws : Move Ss Xs → K) (σs : StatePolicy Ss Xs K) (cms κs : Move Ss Xs → K) (f : X → K) :
    subCeil Gs entry exit ws σs cms κs (fun _ => false) f
      = subValue Gs entry exit ws σs cms κs f := by
  simp only [subCeil, subValue, EventGameForm.Staged.withChoice_none]

omit [LinearOrder K] in
/-- needed to compile: a staged linear recursion with choice reads the continuation only at the
terminal states.

* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the form
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `Gs`: the game form
* `σs`: the state policy
* `c`: the contribution of each move
* `k`: the factor of each move
* `who`: the movers whose action stage is replaced
* `op`: the binary operation
* `cont`, `cont'`: the two continuations
* `h`: `cont` and `cont'` agree at the terminal states of `Gs`

The result is the equation of the two value functions. -/
private theorem value_cont_congr [AddCommMonoid V] [Module K V] (Gs : EventGameForm Ss Xs K Ds)
    (σs : StatePolicy Ss Xs K) (c : Move Ss Xs → V) (k : Move Ss Xs → K) (who : Ss.M → Bool)
    (op : V → V → V) {cont cont' : Xs → V}
    (h : ∀ s, Gs.isTerminal s = true → cont s = cont' s) :
    ((EventGameForm.Staged.linear Gs σs c k cont).withChoice who op).value 0
      = ((EventGameForm.Staged.linear Gs σs c k cont').withChoice who op).value 0 := by
  funext x
  unfold EventGameForm.Staged.value
  refine rankFix_rel (fun a b : V => a = b) Gs.rank (fun _ => rfl) (fun x v v' hv => ?_) x
  obtain rfl : v = v' := funext hv
  show (if Gs.isTerminal x then cont x else 0) + _ = (if Gs.isTerminal x then cont' x else 0) + _
  congr 1
  split_ifs with ht
  · exact h x ht
  · rfl

omit [LinearOrder K] in
/-- the value of one resolution reads the continuation values only below the pair.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  coarse form
* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the sub-model
* `V`: the values collected
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `G`: the coarse game form, read for its rank
* `Gs`: the sub-model
* `entry`: the entry law
* `exit`: the exit map
* `x₀`: the source state of the pair
* `hex`: every terminal state of `Gs` is sent below `x₀` (`ExitsBelow`)
* `ws`: the weight of each move of the sub-model
* `σs`: the state policy that closes the sub-model
* `cms`: the contribution of each move of the sub-model
* `κs`: the factor of each move of the sub-model
* `cm`: the contribution of each coarse move
* `κ`: the factor of each coarse move
* `e₀`, `y₀`: the draw of the pair, its event type and pre-event state
* `a₀`: the action of the pair

The result is `G.StepReadsBelow x₀` for the reader `v ↦ subValue Gs entry exit ws σs cms κs
(arrivalAt cm κ x₀ e₀ y₀ a₀ v)`. -/
theorem stepReadsBelow_subValue [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D)
    (Gs : EventGameForm Ss Xs K Ds) (entry : FinDist K Xs) (exit : Xs → X) (x₀ : X)
    (hex : ExitsBelow G Gs exit x₀) (ws : Move Ss Xs → K) (σs : StatePolicy Ss Xs K)
    (cms : Move Ss Xs → V) (κs : Move Ss Xs → K) (cm : Move S X → V) (κ : Move S X → K)
    (e₀ : S.E) (y₀ : X) (a₀ : S.A) :
    G.StepReadsBelow x₀ fun v =>
      subValue Gs entry exit ws σs cms κs (arrivalAt cm κ x₀ e₀ y₀ a₀ v) := by
  intro v v' hv
  have h := value_cont_congr Gs σs (fun m => ws m • cms m) (fun m => ws m * κs m)
    (fun _ => false) (fun a _ => a)
    (cont := fun s => arrivalAt cm κ x₀ e₀ y₀ a₀ v (exit s))
    (cont' := fun s => arrivalAt cm κ x₀ e₀ y₀ a₀ v' (exit s))
    fun s hs => by simp only [arrivalAt, hv _ (hex s hs)]
  simp only [EventGameForm.Staged.withChoice_none] at h
  simp only [subValue, h]

/-- the guarantee reads the continuation values only below the pair.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  coarse form
* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the sub-model
* `[Semiring K]`, `[LinearOrder K]`: the scalars, a semiring with a linear order
* `G`: the coarse game form, read for its rank
* `Gs`: the sub-model
* `entry`: the entry law
* `exit`: the exit map
* `x₀`: the source state of the pair
* `hex`: every terminal state of `Gs` is sent below `x₀` (`ExitsBelow`)
* `ws`: the weight of each move of the sub-model
* `σs`: the state policy of the movers other than `who`
* `cms`: the contribution of each move of the sub-model
* `κs`: the factor of each move of the sub-model
* `who`: the unresolved movers of the sub-model
* `cm`: the contribution of each coarse move
* `κ`: the factor of each coarse move
* `e₀`, `y₀`: the draw of the pair, its event type and pre-event state
* `a₀`: the action of the pair

The result is `G.StepReadsBelow x₀` for the reader `v ↦ subGuar Gs entry exit ws σs cms κs who
(arrivalAt cm κ x₀ e₀ y₀ a₀ v)`. -/
theorem stepReadsBelow_subGuar (G : EventGameForm S X K D) (Gs : EventGameForm Ss Xs K Ds)
    (entry : FinDist K Xs) (exit : Xs → X) (x₀ : X) (hex : ExitsBelow G Gs exit x₀)
    (ws : Move Ss Xs → K) (σs : StatePolicy Ss Xs K) (cms κs : Move Ss Xs → K) (who : Ss.M → Bool)
    (cm : Move S X → K) (κ : Move S X → K) (e₀ : S.E) (y₀ : X) (a₀ : S.A) :
    G.StepReadsBelow x₀ fun v =>
      subGuar Gs entry exit ws σs cms κs who (arrivalAt cm κ x₀ e₀ y₀ a₀ v) := by
  intro v v' hv
  simp only [subGuar, value_cont_congr Gs σs (fun m => ws m • cms m) (fun m => ws m * κs m) who min
    (cont := fun s => arrivalAt cm κ x₀ e₀ y₀ a₀ v (exit s))
    (cont' := fun s => arrivalAt cm κ x₀ e₀ y₀ a₀ v' (exit s))
    fun s hs => by simp only [arrivalAt, hv _ (hex s hs)]]

/-- the ceiling reads the continuation values only below the pair.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  coarse form
* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the sub-model
* `[Semiring K]`, `[LinearOrder K]`: the scalars, a semiring with a linear order
* `G`: the coarse game form, read for its rank
* `Gs`: the sub-model
* `entry`: the entry law
* `exit`: the exit map
* `x₀`: the source state of the pair
* `hex`: every terminal state of `Gs` is sent below `x₀` (`ExitsBelow`)
* `ws`: the weight of each move of the sub-model
* `σs`: the state policy of the movers other than `who`
* `cms`: the contribution of each move of the sub-model
* `κs`: the factor of each move of the sub-model
* `who`: the unresolved movers of the sub-model
* `cm`: the contribution of each coarse move
* `κ`: the factor of each coarse move
* `e₀`, `y₀`: the draw of the pair, its event type and pre-event state
* `a₀`: the action of the pair

The result is `G.StepReadsBelow x₀` for the reader `v ↦ subCeil Gs entry exit ws σs cms κs who
(arrivalAt cm κ x₀ e₀ y₀ a₀ v)`. -/
theorem stepReadsBelow_subCeil (G : EventGameForm S X K D) (Gs : EventGameForm Ss Xs K Ds)
    (entry : FinDist K Xs) (exit : Xs → X) (x₀ : X) (hex : ExitsBelow G Gs exit x₀)
    (ws : Move Ss Xs → K) (σs : StatePolicy Ss Xs K) (cms κs : Move Ss Xs → K) (who : Ss.M → Bool)
    (cm : Move S X → K) (κ : Move S X → K) (e₀ : S.E) (y₀ : X) (a₀ : S.A) :
    G.StepReadsBelow x₀ fun v =>
      subCeil Gs entry exit ws σs cms κs who (arrivalAt cm κ x₀ e₀ y₀ a₀ v) := by
  intro v v' hv
  simp only [subCeil, value_cont_congr Gs σs (fun m => ws m • cms m) (fun m => ws m * κs m) who max
    (cont := fun s => arrivalAt cm κ x₀ e₀ y₀ a₀ v (exit s))
    (cont' := fun s => arrivalAt cm κ x₀ e₀ y₀ a₀ v' (exit s))
    fun s hs => by simp only [arrivalAt, hv _ (hex s hs)]]

variable [IsOrderedRing K]

omit [IsOrderedRing K] in
/-- where every charged draw of an unresolved mover has a menu of one action, both ends are the
value of every resolution that gives a policy at the draws.

* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the sub-model
* `X`: the coarse states
* `K`: the scalars
* `[Semiring K]`, `[LinearOrder K]`: the scalars, a semiring with a linear order
* `Gs`: the sub-model
* `entry`: the entry law
* `exit`: the exit map
* `ws`: the weight of each move of the sub-model
* `σs`: the state policy of the movers other than `who`
* `cms`: the contribution of each move of the sub-model
* `κs`: the factor of each move of the sub-model
* `who`: the unresolved movers of the sub-model
* `hone`: at every draw charged from a state and owned by a mover of `who`, the menu has one
  action
* `ρ`: the resolution, a state policy whose part for `who` is used
* `hρ`: `σs` with the part of `ρ` for `who` is a policy at the draws of `Gs`
* `f`: the arrival terms at the exits' images

The result is the conjunction: the guarantee and the ceiling both equal
`subValue Gs entry exit ws (σs.updateGroup who ρ) cms κs f`. -/
theorem subGuar_forced (Gs : EventGameForm Ss Xs K Ds) (entry : FinDist K Xs) (exit : Xs → X)
    (ws : Move Ss Xs → K) (σs : StatePolicy Ss Xs K) (cms κs : Move Ss Xs → K)
    (who : Ss.M → Bool)
    (hone : ∀ x p, (Gs.pre x).Charges p → who (Ss.owner p.1) = true →
      (Gs.menuAt p.1 p.2).length = 1)
    {ρ : StatePolicy Ss Xs K} (hρ : (σs.updateGroup who ρ).IsPolicyAtDraws Gs) (f : X → K) :
    subGuar Gs entry exit ws σs cms κs who f
        = subValue Gs entry exit ws (σs.updateGroup who ρ) cms κs f
      ∧ subCeil Gs entry exit ws σs cms κs who f
        = subValue Gs entry exit ws (σs.updateGroup who ρ) cms κs f := by
  have key : ∀ (op : K → K → K) (cont : Xs → K),
      ((EventGameForm.Staged.linear Gs σs (fun m => ws m • cms m) (fun m => ws m * κs m)
        cont).withChoice who op).value 0
      = (EventGameForm.Staged.linear Gs (σs.updateGroup who ρ) (fun m => ws m • cms m)
          (fun m => ws m * κs m) cont).value 0 := by
    intro op cont
    unfold EventGameForm.Staged.value
    congr 1
    funext x v
    show (if Gs.isTerminal x then cont x else 0) + (Gs.pre x).expect (fun p =>
        ((EventGameForm.Staged.linear Gs σs (fun m => ws m • cms m) (fun m => ws m * κs m)
          cont).withChoice who op).act x p.1 p.2 fun a => (Gs.land p.1 p.2 a).expect fun x' =>
            ws ⟨x, p.1, p.2, a, x'⟩ • cms ⟨x, p.1, p.2, a, x'⟩
              + (ws ⟨x, p.1, p.2, a, x'⟩ * κs ⟨x, p.1, p.2, a, x'⟩) • v x')
      = (if Gs.isTerminal x then cont x else 0) + (Gs.pre x).expect (fun p =>
          ((σs.updateGroup who ρ) p.1 p.2).expect fun a => (Gs.land p.1 p.2 a).expect fun x' =>
            ws ⟨x, p.1, p.2, a, x'⟩ • cms ⟨x, p.1, p.2, a, x'⟩
              + (ws ⟨x, p.1, p.2, a, x'⟩ * κs ⟨x, p.1, p.2, a, x'⟩) • v x')
    congr 1
    refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
    have hpc : (Gs.pre x).Charges p.1 := ⟨p.2, hp, hp0⟩
    by_cases hw : who (Ss.owner p.1.1) = true
    · obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 (hone x p.1 hpc hw)
      rw [act_choice_cons _ who op x _ hw ha, List.foldl_nil,
        expect_of_charges_eq (V := K) (hρ.prob x p.1 hpc (by simp [ha])).2 fun b hb => by
          have := hρ.onMenu _ _ _ hb
          simpa [ha] using this]
    · have hw' : who (Ss.owner p.1.1) = false := by simpa using hw
      rw [act_choice_off _ who op x _ hw']
      simp only [EventGameForm.Staged.linear, StatePolicy.updateGroup, hw', Bool.false_eq_true,
        ↓reduceIte]
  simp only [subGuar, subCeil, subValue, key, and_self]

variable [WaitWF Ds]

/-- **the bracket at the step, lower end**: the guarantee is at most the value of every resolution
that gives a policy at the draws.

* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the sub-model
* `X`: the coarse states
* `K`: the scalars
* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered semiring with
  a linear order
* `[WaitWF Ds]`: the well-formedness of the laws of waiting times, which `WF` asks
* `Gs`: the sub-model
* `hGs`: `Gs` is well formed
* `entry`: the entry law
* `hen`: the weights of the entry law are not negative
* `exit`: the exit map
* `ws`: the weight of each move of the sub-model
* `hws`: the weights are not negative
* `σs`: the state policy of the movers other than `who`
* `cms`: the contribution of each move of the sub-model
* `κs`: the factor of each move of the sub-model
* `hκs`: the factors are not negative
* `who`: the unresolved movers of the sub-model
* `ρ`: the resolution, a state policy whose part for `who` is used
* `hρ`: `σs` with the part of `ρ` for `who` is a policy at the draws of `Gs`
* `f`: the arrival terms at the exits' images

The result is `subGuar Gs entry exit ws σs cms κs who f
≤ subValue Gs entry exit ws (σs.updateGroup who ρ) cms κs f`. -/
theorem subGuar_le (Gs : EventGameForm Ss Xs K Ds) (hGs : Gs.WF) {entry : FinDist K Xs}
    (hen : entry.NonNeg) (exit : Xs → X) {ws : Move Ss Xs → K} (hws : ∀ m, 0 ≤ ws m)
    (σs : StatePolicy Ss Xs K) (cms : Move Ss Xs → K) {κs : Move Ss Xs → K}
    (hκs : ∀ m, 0 ≤ κs m) (who : Ss.M → Bool) {ρ : StatePolicy Ss Xs K}
    (hρ : (σs.updateGroup who ρ).IsPolicyAtDraws Gs) (f : X → K) :
    subGuar Gs entry exit ws σs cms κs who f
      ≤ subValue Gs entry exit ws (σs.updateGroup who ρ) cms κs f := by
  unfold subGuar subValue
  refine expect_le_charged hen fun s _ => ?_
  have h := choice_value_le hGs (σ := σs) (σ' := σs.updateGroup who ρ)
    (c := fun m => ws m • cms m) (fun m => mul_nonneg (hws m) (hκs m))
    (cont := fun s => f (exit s)) (cont' := fun s => f (exit s)) (fun s => le_rfl) (who := who)
    (who' := fun _ => false) (op := min) (op' := fun a _ => a) (fun x p hp q q' hq => by
      rw [act_choice_off _ _ _ x q' rfl]
      have hne := (hGs.menu_ok x p hp).1
      by_cases hw : who (Ss.owner p.1) = true
      · obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
        rw [act_choice_cons _ who min x q hw hal]
        refine le_expect_of_prob (hρ.prob x p hp hne) fun b hb => ?_
        have hbm := hρ.onMenu _ _ _ hb
        rw [hal] at hbm hq
        obtain ⟨h1, h2⟩ := foldl_min_le q l (q a)
        rcases List.mem_cons.1 hbm with rfl | hb'
        · exact h1.trans (hq _ (by simp))
        · exact (h2 b hb').trans (hq b (List.mem_cons_of_mem _ hb'))
      · have hw' : who (Ss.owner p.1) = false := by simpa using hw
        rw [act_choice_off _ who min x q hw']
        show (σs p.1 p.2).expect q ≤ ((σs.updateGroup who ρ) p.1 p.2).expect q'
        have := act_linear_le hGs hρ hp hq
        simp only [StatePolicy.updateGroup, hw', Bool.false_eq_true, ↓reduceIte] at this ⊢
        exact this) s
  simpa only [EventGameForm.Staged.withChoice_none] using h

/-- **the bracket at the step, upper end**: the ceiling is at least the value of every resolution
that gives a policy at the draws.

* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the sub-model
* `X`: the coarse states
* `K`: the scalars
* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered semiring with
  a linear order
* `[WaitWF Ds]`: the well-formedness of the laws of waiting times, which `WF` asks
* `Gs`: the sub-model
* `hGs`: `Gs` is well formed
* `entry`: the entry law
* `hen`: the weights of the entry law are not negative
* `exit`: the exit map
* `ws`: the weight of each move of the sub-model
* `hws`: the weights are not negative
* `σs`: the state policy of the movers other than `who`
* `cms`: the contribution of each move of the sub-model
* `κs`: the factor of each move of the sub-model
* `hκs`: the factors are not negative
* `who`: the unresolved movers of the sub-model
* `ρ`: the resolution, a state policy whose part for `who` is used
* `hρ`: `σs` with the part of `ρ` for `who` is a policy at the draws of `Gs`
* `f`: the arrival terms at the exits' images

The result is `subValue Gs entry exit ws (σs.updateGroup who ρ) cms κs f
≤ subCeil Gs entry exit ws σs cms κs who f`. -/
theorem le_subCeil (Gs : EventGameForm Ss Xs K Ds) (hGs : Gs.WF) {entry : FinDist K Xs}
    (hen : entry.NonNeg) (exit : Xs → X) {ws : Move Ss Xs → K} (hws : ∀ m, 0 ≤ ws m)
    (σs : StatePolicy Ss Xs K) (cms : Move Ss Xs → K) {κs : Move Ss Xs → K}
    (hκs : ∀ m, 0 ≤ κs m) (who : Ss.M → Bool) {ρ : StatePolicy Ss Xs K}
    (hρ : (σs.updateGroup who ρ).IsPolicyAtDraws Gs) (f : X → K) :
    subValue Gs entry exit ws (σs.updateGroup who ρ) cms κs f
      ≤ subCeil Gs entry exit ws σs cms κs who f := by
  unfold subCeil subValue
  refine expect_le_charged hen fun s _ => ?_
  have h := choice_value_le hGs (σ := σs.updateGroup who ρ) (σ' := σs)
    (c := fun m => ws m • cms m) (fun m => mul_nonneg (hws m) (hκs m))
    (cont := fun s => f (exit s)) (cont' := fun s => f (exit s)) (fun s => le_rfl)
    (who := fun _ => false) (who' := who) (op := fun a _ => a) (op' := max)
    (fun x p hp q q' hq => by
      rw [act_choice_off _ _ _ x q rfl]
      have hne := (hGs.menu_ok x p hp).1
      by_cases hw : who (Ss.owner p.1) = true
      · obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
        rw [act_choice_cons _ who max x q' hw hal]
        refine expect_le_of_prob (hρ.prob x p hp hne) fun b hb => ?_
        have hbm := hρ.onMenu _ _ _ hb
        rw [hal] at hbm hq
        obtain ⟨h1, h2⟩ := le_foldl_max q' l (q' a)
        rcases List.mem_cons.1 hbm with rfl | hb'
        · exact (hq _ (by simp)).trans h1
        · exact (hq b (List.mem_cons_of_mem _ hb')).trans (h2 b hb')
      · have hw' : who (Ss.owner p.1) = false := by simpa using hw
        rw [act_choice_off _ who max x q' hw']
        show ((σs.updateGroup who ρ) p.1 p.2).expect q ≤ (σs p.1 p.2).expect q'
        have := act_linear_le hGs hρ hp hq
        simp only [StatePolicy.updateGroup, hw', Bool.false_eq_true, ↓reduceIte] at this ⊢
        exact this) s
  simpa only [EventGameForm.Staged.withChoice_none] using h

end Bracket

/-! ## Attainment

The state-wise minimum of `withChoice` is taken at each move `(x; e, y)`, whereas a state policy
reads `(e, y)` only.  The ends are attained by pure state resolutions where every draw is made
from one state (`OneSource`); `RevisionExample.guar_not_attained` shows that they need not be
otherwise. -/

/-- named hypothesis on a form: every draw `(e, y)` is made from at most one state.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Zero K]`: the weight 0 (to say which draws are charged)
* `G`: the game form

The result is the proposition: if `G.pre x` and `G.pre x'` both charge a draw, then `x = x'`. -/
def EventGameForm.OneSource [Zero K] (G : EventGameForm S X K D) : Prop :=
  ∀ x x' p, (G.pre x).Charges p → (G.pre x').Charges p → x = x'

/-- needed to compile: the state that makes a draw, where there is one (else `y`).

* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the form
* `K`: the scalars
* `[Zero K]`: the weight 0 (to say which draws are charged)
* `Gs`: the game form
* `e`, `y`: the draw, its event type and pre-event state

The result is a state of `Gs`, chosen among those that charge the draw. -/
private noncomputable def srcOf [Zero K] (Gs : EventGameForm Ss Xs K Ds) (e : Ss.E) (y : Xs) :
    Xs := by
  classical
  exact if h : ∃ x, (Gs.pre x).Charges (e, y) then h.choose else y

/-- needed to compile: under `OneSource` the state chosen by `srcOf` for a charged draw is its
source.

* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the form
* `K`: the scalars
* `[Zero K]`: the weight 0 (to say which draws are charged)
* `Gs`: the game form
* `hone`: every draw of `Gs` is made from at most one state (`OneSource`)
* `x`: the state
* `p`: the draw
* `hp`: `p` is charged from `x`

The result is the equation `srcOf Gs p.1 p.2 = x`. -/
private theorem srcOf_eq [Zero K] {Gs : EventGameForm Ss Xs K Ds} (hone : Gs.OneSource) {x : Xs}
    {p : Ss.E × Xs} (hp : (Gs.pre x).Charges p) : srcOf Gs p.1 p.2 = x := by
  unfold srcOf
  split
  · rename_i h
    exact hone _ _ _ h.choose_spec hp
  · rename_i h
    exact absurd ⟨x, hp⟩ h

/-- needed to compile: the first listed element at which a fold of a selective operation is
attained.

* `K`: the values
* `[DecidableEq K]`: equality of values, to compare with the fold
* `α`: the listed elements
* `op`: the binary operation
* `q`: the value of each element
* `a`: the start element
* `l`: the list

The result is an element of `a :: l`. -/
private def argFold [DecidableEq K] {α : Type} (op : K → K → K) (q : α → K) (a : α)
    (l : List α) : α :=
  l.foldl (fun b c => if op (q b) (q c) = q b then b else c) a

/-- needed to compile: `argFold` attains the fold and lies in the list.

* `K`: the values
* `[DecidableEq K]`: equality of values, to compare with the fold
* `α`: the listed elements
* `op`: the binary operation
* `hop`: `op` is selective: `op a b` is `a` or `b`
* `q`: the value of each element
* `l`: the list
* `a`: the start element

The result is the conjunction: `q (argFold op q a l)` is the fold of `op` over `l` started at
`q a`, and `argFold op q a l ∈ a :: l`. -/
private theorem argFold_spec [DecidableEq K] {α : Type} (op : K → K → K)
    (hop : ∀ a b, op a b = a ∨ op a b = b) (q : α → K) :
    ∀ (l : List α) (a : α), q (argFold op q a l) = l.foldl (fun acc b => op acc (q b)) (q a)
      ∧ argFold op q a l ∈ a :: l
  | [], _ => ⟨rfl, by simp [argFold]⟩
  | c :: l, a => by
    have hq : q (if op (q a) (q c) = q a then a else c) = op (q a) (q c) := by
      split_ifs with h
      · exact h.symm
      · rcases hop (q a) (q c) with h' | h'
        · exact absurd h' h
        · exact h'.symm
    obtain ⟨h1, h2⟩ := argFold_spec op hop q l (if op (q a) (q c) = q a then a else c)
    refine ⟨?_, ?_⟩
    · show q (argFold op q (if op (q a) (q c) = q a then a else c) l)
        = l.foldl (fun acc b => op acc (q b)) (op (q a) (q c))
      rw [h1, hq]
    · show argFold op q (if op (q a) (q c) = q a then a else c) l ∈ a :: c :: l
      rcases List.mem_cons.1 h2 with h | h
      · rw [h]
        split_ifs <;> simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-- needed to compile: the pure resolution that picks, at each draw, a first optimal action of the
menu, read at the state that makes the draw.

* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the form
* `K`: the scalars
* `[Semiring K]`: the arithmetic of the weights
* `[DecidableEq K]`: equality of values, for `argFold`
* `Gs`: the game form
* `σs`: the state policy of the other movers
* `c`: the contribution of each move
* `k`: the factor of each move
* `cont`: the continuation at the terminal states
* `who`: the unresolved movers
* `op`: the selective operation (`min` or `max`)

The result is a state policy of `Gs`, a point mass at every draw with a non-empty menu. -/
private noncomputable def attainRes [Semiring K] [DecidableEq K] (Gs : EventGameForm Ss Xs K Ds)
    (σs : StatePolicy Ss Xs K) (c k : Move Ss Xs → K) (cont : Xs → K) (who : Ss.M → Bool)
    (op : K → K → K) : StatePolicy Ss Xs K := fun e y =>
  match Gs.menuAt e y with
  | [] => FinDist.zero
  | a :: l => FinDist.pure (argFold op (fun b => (EventGameForm.Staged.linear Gs σs c k cont).land
      (srcOf Gs e y) e y b
        (((EventGameForm.Staged.linear Gs σs c k cont).withChoice who op).value 0)) a l)

/-- needed to compile: the state-wise optimum of a selective operation is attained by a pure state
resolution where every draw is made from one state.

* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the form
* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered semiring
* `[WaitWF Ds]`: the well-formedness of the laws of waiting times, which `WF` asks
* `Gs`: the game form
* `hGs`: `Gs` is well formed
* `hone`: every draw of `Gs` is made from at most one state (`OneSource`)
* `σs`: the state policy of the other movers
* `hσ`: `σs` is a policy at the draws of `Gs`
* `c`: the contribution of each move
* `k`: the factor of each move
* `cont`: the continuation at the terminal states
* `who`: the unresolved movers
* `op`: the binary operation
* `hop`: `op` is selective: `op a b` is `a` or `b`

The result is a resolution `ρ`, a point mass where the menu is not empty, with which `σs` is a
policy at the draws and whose linear value is the value of the recursion with choice. -/
private theorem choice_attained [Semiring K] [PartialOrder K] [IsOrderedRing K] [WaitWF Ds]
    {Gs : EventGameForm Ss Xs K Ds} (hGs : Gs.WF) (hone : Gs.OneSource)
    {σs : StatePolicy Ss Xs K} (hσ : σs.IsPolicyAtDraws Gs) (c k : Move Ss Xs → K) (cont : Xs → K)
    (who : Ss.M → Bool) (op : K → K → K) (hop : ∀ a b, op a b = a ∨ op a b = b) :
    ∃ ρ : StatePolicy Ss Xs K, (∀ e y, Gs.menuAt e y ≠ [] → ∃ a, ρ e y = FinDist.pure a)
      ∧ (σs.updateGroup who ρ).IsPolicyAtDraws Gs
      ∧ (EventGameForm.Staged.linear Gs (σs.updateGroup who ρ) c k cont).value 0
        = ((EventGameForm.Staged.linear Gs σs c k cont).withChoice who op).value 0 := by
  classical
  have hlegal : (σs.updateGroup who (attainRes Gs σs c k cont who op)).IsPolicyAtDraws Gs := by
    refine ⟨fun e y b hb => ?_, fun x p hp hne => ?_⟩
    · by_cases hw : who (Ss.owner e) = true
      · simp only [StatePolicy.updateGroup, hw, ↓reduceIte] at hb
        rcases hal : Gs.menuAt e y with _ | ⟨a, l⟩
        · simp only [attainRes, hal] at hb
          obtain ⟨w, hw', -⟩ := hb
          simp [FinDist.zero] at hw'
        · simp only [attainRes, hal] at hb
          rw [FinDist.Charges.of_pure hb]
          exact (argFold_spec op hop _ l a).2
      · have hw' : who (Ss.owner e) = false := by simpa using hw
        simp only [StatePolicy.updateGroup, hw', Bool.false_eq_true, ↓reduceIte] at hb
        exact hσ.onMenu e y b hb
    · by_cases hw : who (Ss.owner p.1) = true
      · obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
        simp only [StatePolicy.updateGroup, hw, ↓reduceIte, attainRes, hal]
        exact FinDist.isProb_pure _
      · have hw' : who (Ss.owner p.1) = false := by simpa using hw
        simp only [StatePolicy.updateGroup, hw', Bool.false_eq_true, ↓reduceIte]
        exact hσ.prob x p hp hne
  refine ⟨attainRes Gs σs c k cont who op, fun e y hm => ?_, hlegal, ?_⟩
  · obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hm
    simp only [attainRes, hal]
    exact ⟨_, rfl⟩
  · have hloc := EventGameForm.Staged.withChoice_local
      (EventGameForm.Staged.linear_local Gs σs hσ.onMenu c k cont) who op
    symm
    apply EventGameForm.Staged.value_unique hGs.rank_lt
      (EventGameForm.Staged.linear_local Gs _ hlegal.onMenu c k cont) 0
    intro x
    rw [EventGameForm.Staged.value_eq hGs.rank_lt hloc 0 x]
    show (if Gs.isTerminal x then cont x else 0) + (Gs.pre x).expect (fun p =>
        ((EventGameForm.Staged.linear Gs σs c k cont).withChoice who op).act x p.1 p.2 fun a =>
          (EventGameForm.Staged.linear Gs σs c k cont).land x p.1 p.2 a
            (((EventGameForm.Staged.linear Gs σs c k cont).withChoice who op).value 0))
      = (if Gs.isTerminal x then cont x else 0) + (Gs.pre x).expect (fun p =>
          ((σs.updateGroup who (attainRes Gs σs c k cont who op)) p.1 p.2).expect fun a =>
            (EventGameForm.Staged.linear Gs σs c k cont).land x p.1 p.2 a
              (((EventGameForm.Staged.linear Gs σs c k cont).withChoice who op).value 0))
    congr 1
    refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
    have hpc : (Gs.pre x).Charges p.1 := ⟨p.2, hp, hp0⟩
    by_cases hw : who (Ss.owner p.1.1) = true
    · obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil (hGs.menu_ok x p.1 hpc).1
      rw [act_choice_cons _ who op x _ hw hal]
      simp only [StatePolicy.updateGroup, hw, ↓reduceIte, attainRes, hal, FinDist.expect_pure,
        srcOf_eq hone hpc]
      exact ((argFold_spec op hop (fun b => (EventGameForm.Staged.linear Gs σs c k cont).land x
        p.1.1 p.1.2 b (((EventGameForm.Staged.linear Gs σs c k cont).withChoice who op).value 0))
          l a).1).symm
    · have hw' : who (Ss.owner p.1.1) = false := by simpa using hw
      rw [act_choice_off _ who op x _ hw']
      simp only [EventGameForm.Staged.linear, StatePolicy.updateGroup, hw', Bool.false_eq_true,
        ↓reduceIte]

/-- **the guarantee is attained** by a pure resolution that gives a policy at the draws, where every
draw of the sub-model is made from one state.

* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the sub-model
* `X`: the coarse states
* `K`: the scalars
* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered semiring with
  a linear order
* `[WaitWF Ds]`: the well-formedness of the laws of waiting times, which `WF` asks
* `Gs`: the sub-model
* `hGs`: `Gs` is well formed
* `hone`: every draw of `Gs` is made from at most one state (`OneSource`)
* `entry`: the entry law
* `exit`: the exit map
* `ws`: the weight of each move of the sub-model
* `σs`: the state policy of the movers other than `who`
* `hσ`: `σs` is a policy at the draws of `Gs`
* `cms`: the contribution of each move of the sub-model
* `κs`: the factor of each move of the sub-model
* `who`: the unresolved movers of the sub-model
* `f`: the arrival terms at the exits' images

The result is a resolution `ρ`, a point mass where the menu is not empty, with which `σs` is a
policy at the draws and whose value at the pair is the guarantee. -/
theorem subGuar_attained [Semiring K] [LinearOrder K] [IsOrderedRing K] [WaitWF Ds]
    (Gs : EventGameForm Ss Xs K Ds) (hGs : Gs.WF) (hone : Gs.OneSource) (entry : FinDist K Xs)
    (exit : Xs → X) (ws : Move Ss Xs → K) {σs : StatePolicy Ss Xs K} (hσ : σs.IsPolicyAtDraws Gs)
    (cms κs : Move Ss Xs → K) (who : Ss.M → Bool) (f : X → K) :
    ∃ ρ : StatePolicy Ss Xs K, (∀ e y, Gs.menuAt e y ≠ [] → ∃ a, ρ e y = FinDist.pure a)
      ∧ (σs.updateGroup who ρ).IsPolicyAtDraws Gs
      ∧ subValue Gs entry exit ws (σs.updateGroup who ρ) cms κs f
        = subGuar Gs entry exit ws σs cms κs who f := by
  obtain ⟨ρ, h1, h2, h3⟩ := choice_attained hGs hone hσ (fun m => ws m • cms m)
    (fun m => ws m * κs m) (fun s => f (exit s)) who min min_choice
  exact ⟨ρ, h1, h2, by simp only [subValue, subGuar, h3]⟩

/-- **the ceiling is attained** likewise.

* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the sub-model
* `X`: the coarse states
* `K`: the scalars
* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered semiring with
  a linear order
* `[WaitWF Ds]`: the well-formedness of the laws of waiting times, which `WF` asks
* `Gs`: the sub-model
* `hGs`: `Gs` is well formed
* `hone`: every draw of `Gs` is made from at most one state (`OneSource`)
* `entry`: the entry law
* `exit`: the exit map
* `ws`: the weight of each move of the sub-model
* `σs`: the state policy of the movers other than `who`
* `hσ`: `σs` is a policy at the draws of `Gs`
* `cms`: the contribution of each move of the sub-model
* `κs`: the factor of each move of the sub-model
* `who`: the unresolved movers of the sub-model
* `f`: the arrival terms at the exits' images

The result is a resolution `ρ`, a point mass where the menu is not empty, with which `σs` is a
policy at the draws and whose value at the pair is the ceiling. -/
theorem subCeil_attained [Semiring K] [LinearOrder K] [IsOrderedRing K] [WaitWF Ds]
    (Gs : EventGameForm Ss Xs K Ds) (hGs : Gs.WF) (hone : Gs.OneSource) (entry : FinDist K Xs)
    (exit : Xs → X) (ws : Move Ss Xs → K) {σs : StatePolicy Ss Xs K} (hσ : σs.IsPolicyAtDraws Gs)
    (cms κs : Move Ss Xs → K) (who : Ss.M → Bool) (f : X → K) :
    ∃ ρ : StatePolicy Ss Xs K, (∀ e y, Gs.menuAt e y ≠ [] → ∃ a, ρ e y = FinDist.pure a)
      ∧ (σs.updateGroup who ρ).IsPolicyAtDraws Gs
      ∧ subValue Gs entry exit ws (σs.updateGroup who ρ) cms κs f
        = subCeil Gs entry exit ws σs cms κs who f := by
  obtain ⟨ρ, h1, h2, h3⟩ := choice_attained hGs hone hσ (fun m => ws m • cms m)
    (fun m => ws m * κs m) (fun s => f (exit s)) who max max_choice
  exact ⟨ρ, h1, h2, by simp only [subValue, subCeil, h3]⟩

/-! ## The coarse value with a refined step -/

/-- **the refined value for one resolution is the replacement value** with the input computed from
the sub-model.

* `S`: the signature of the coarse form
* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the sub-model
* `X`: the coarse states
* `K`: the scalars
* `V`: the values collected
* `[CommSemiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the commutative
  semiring `K`
* `[DecidableEq X]`, `[DecidableEq K]`: equality of states and of weights, for the pair and the
  canonical form
* `G`: the coarse game form, with the default type of laws of waiting times
* `hG`: the rank law of `G`
* `σ`: the coarse state policy
* `hσ`: `σ` charges menu actions only
* `w`: the weight of each coarse move (the metric's discounting, usually `G.weight δ`)
* `cm`: the contribution of each coarse move, collected at its landing
* `κ`: the factor of each coarse move on the value of its landing state
* `bd`: the boundary value at a terminal state for each number of cells passed (read with 0)
* `x₀`: the source state of the pair
* `e₀`, `y₀`: the draw of the pair, its event type and pre-event state
* `a₀`: the action of the pair
* `Gs`: the sub-model
* `hGs`: the rank law of `Gs`
* `entry`: the entry law
* `exit`: the exit map
* `hex`: every terminal state of `Gs` is sent below `x₀` (`ExitsBelow`)
* `ws`: the weight of each move of the sub-model
* `τ`: the state policy that closes the sub-model, the resolution included
* `hτ`: `τ` charges menu actions only
* `cms`: the contribution of each move of the sub-model
* `κs`: the factor of each move of the sub-model

The result is the equation of `G.readValue` with the reader `subValue … τ … ∘ arrivalAt` and
`G.linValueRepl` with the single input `subInput Gs entry exit ws τ cms κs` at the pair. -/
theorem refined_eq_repl [CommSemiring K] [AddCommMonoid V] [Module K V] [DecidableEq X]
    [DecidableEq K] (G : EventGameForm S X K) (hG : G.RankLaw) {σ : StatePolicy S X K}
    (hσ : σ.OnMenu G) (w : Move S X → K) (cm : Move S X → V) (κ : Move S X → K)
    (bd : X → ℕ → V) (x₀ : X) (e₀ : S.E) (y₀ : X) (a₀ : S.A) (Gs : EventGameForm Ss Xs K Ds)
    (hGs : Gs.RankLaw) (entry : FinDist K Xs) (exit : Xs → X) (hex : ExitsBelow G Gs exit x₀)
    (ws : Move Ss Xs → K) {τ : StatePolicy Ss Xs K} (hτ : τ.OnMenu Gs) (cms : Move Ss Xs → V)
    (κs : Move Ss Xs → K) :
    G.readValue w σ cm κ (fun x => bd x 0) x₀ e₀ y₀ a₀
        (fun v => subValue Gs entry exit ws τ cms κs (arrivalAt cm κ x₀ e₀ y₀ a₀ v))
      = G.linValueRepl w (StepInputs.only x₀ e₀ y₀ a₀ (subInput Gs entry exit ws τ cms κs) bd)
          σ cm κ := by
  rw [G.readValue_repl hG hσ w cm κ bd x₀ e₀ y₀ a₀ _
    (subInput_charges G Gs entry exit x₀ hex ws τ cms κs)]
  simp only [subValue_eq_input Gs hGs entry exit ws hτ cms κs]

/-- **the coarse value with the bracket inputs bounds the refined value**, at every coarse state,
for every resolution that gives a policy at the draws.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  coarse form
* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the sub-model
* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered semiring with
  a linear order
* `[DecidableEq X]`: equality of states, to recognise the pair
* `[WaitWF D]`, `[WaitWF Ds]`: the well-formedness of the laws of waiting times of both forms
* `G`: the coarse game form
* `hG`: `G` is well formed
* `σ`: the coarse state policy
* `hσ`: `σ` is a policy at the draws of `G`
* `w`: the weight of each coarse move (the metric's discounting, usually `G.weight δ`)
* `hw`: the weights are not negative
* `cm`: the contribution of each coarse move, a scalar
* `κ`: the factor of each coarse move on the value of its landing state
* `hκ`: the factors are not negative
* `bd`: the boundary values at the terminal states
* `x₀`: the source state of the pair
* `e₀`, `y₀`: the draw of the pair, its event type and pre-event state
* `a₀`: the action of the pair
* `Gs`: the sub-model
* `hGs`: `Gs` is well formed
* `entry`: the entry law
* `hen`: the weights of the entry law are not negative
* `exit`: the exit map
* `ws`: the weight of each move of the sub-model
* `hws`: the weights are not negative
* `σs`: the state policy of the movers other than `who`
* `cms`: the contribution of each move of the sub-model
* `κs`: the factor of each move of the sub-model
* `hκs`: the factors are not negative
* `who`: the unresolved movers of the sub-model
* `ρ`: the resolution, a state policy whose part for `who` is used
* `hρ`: `σs` with the part of `ρ` for `who` is a policy at the draws of `Gs`
* `x`: the coarse state

The result is the conjunction: the coarse value at `x` read with the guarantee is at most the
refined value for `ρ`, which is at most the coarse value read with the ceiling. -/
theorem readValue_bracket [Semiring K] [LinearOrder K] [IsOrderedRing K] [DecidableEq X]
    [WaitWF D] [WaitWF Ds] (G : EventGameForm S X K D) (hG : G.WF) {σ : StatePolicy S X K}
    (hσ : σ.IsPolicyAtDraws G) {w : Move S X → K} (hw : ∀ m, 0 ≤ w m) (cm : Move S X → K)
    {κ : Move S X → K} (hκ : ∀ m, 0 ≤ κ m) (bd : X → K) (x₀ : X) (e₀ : S.E) (y₀ : X)
    (a₀ : S.A) (Gs : EventGameForm Ss Xs K Ds) (hGs : Gs.WF) {entry : FinDist K Xs}
    (hen : entry.NonNeg) (exit : Xs → X) {ws : Move Ss Xs → K} (hws : ∀ m, 0 ≤ ws m)
    (σs : StatePolicy Ss Xs K) (cms : Move Ss Xs → K) {κs : Move Ss Xs → K}
    (hκs : ∀ m, 0 ≤ κs m) (who : Ss.M → Bool) {ρ : StatePolicy Ss Xs K}
    (hρ : (σs.updateGroup who ρ).IsPolicyAtDraws Gs) (x : X) :
    G.readValue w σ cm κ bd x₀ e₀ y₀ a₀
        (fun v => subGuar Gs entry exit ws σs cms κs who (arrivalAt cm κ x₀ e₀ y₀ a₀ v)) x
      ≤ G.readValue w σ cm κ bd x₀ e₀ y₀ a₀ (fun v => subValue Gs entry exit ws
          (σs.updateGroup who ρ) cms κs (arrivalAt cm κ x₀ e₀ y₀ a₀ v)) x
    ∧ G.readValue w σ cm κ bd x₀ e₀ y₀ a₀ (fun v => subValue Gs entry exit ws
          (σs.updateGroup who ρ) cms κs (arrivalAt cm κ x₀ e₀ y₀ a₀ v)) x
      ≤ G.readValue w σ cm κ bd x₀ e₀ y₀ a₀
          (fun v => subCeil Gs entry exit ws σs cms κs who (arrivalAt cm κ x₀ e₀ y₀ a₀ v)) x := by
  have harr : ∀ v v' : X → K, (∀ x, v x ≤ v' x) →
      ∀ x', arrivalAt cm κ x₀ e₀ y₀ a₀ v x' ≤ arrivalAt cm κ x₀ e₀ y₀ a₀ v' x' := by
    intro v v' hv x'
    simp only [arrivalAt, smul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hv x') (hκ _))
  refine ⟨G.readValue_mono hG hσ hw cm hκ bd x₀ e₀ y₀ a₀ (fun v v' hv => ?_) x,
    G.readValue_mono hG hσ hw cm hκ bd x₀ e₀ y₀ a₀ (fun v v' hv => ?_) x⟩
  · exact (subGuar_le Gs hGs hen exit hws σs cms hκs who hρ _).trans
      (subValue_mono Gs hGs hen exit hws hρ cms hκs (harr v v' hv))
  · exact (subValue_mono Gs hGs hen exit hws hρ cms hκs (harr v v' hv)).trans
      (le_subCeil Gs hGs hen exit hws σs cms hκs who hρ _)

/-- **with no unresolved mover the bracket is exact**: both ends are the replacement value with the
input of the sub-model.

* `S`: the signature of the coarse form
* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the sub-model
* `X`: the coarse states
* `K`: the scalars
* `[CommSemiring K]`, `[LinearOrder K]`: the scalars, a commutative semiring with a linear order
* `[DecidableEq X]`, `[DecidableEq K]`: equality of states and of weights, for the pair and the
  canonical form
* `G`: the coarse game form, with the default type of laws of waiting times
* `hG`: the rank law of `G`
* `σ`: the coarse state policy
* `hσ`: `σ` charges menu actions only
* `w`: the weight of each coarse move (the metric's discounting, usually `G.weight δ`)
* `cm`: the contribution of each coarse move, a scalar
* `κ`: the factor of each coarse move on the value of its landing state
* `bd`: the boundary value at a terminal state for each number of cells passed (read with 0)
* `x₀`: the source state of the pair
* `e₀`, `y₀`: the draw of the pair, its event type and pre-event state
* `a₀`: the action of the pair
* `Gs`: the sub-model
* `hGs`: the rank law of `Gs`
* `entry`: the entry law
* `exit`: the exit map
* `hex`: every terminal state of `Gs` is sent below `x₀` (`ExitsBelow`)
* `ws`: the weight of each move of the sub-model
* `σs`: the state policy that closes the sub-model
* `hσs`: `σs` charges menu actions only
* `cms`: the contribution of each move of the sub-model
* `κs`: the factor of each move of the sub-model

The result is the conjunction: the coarse values read with the guarantee and with the ceiling
for no unresolved mover both equal `G.linValueRepl` with the input `subInput … σs …` at the pair. -/
theorem readValue_exact [CommSemiring K] [LinearOrder K] [DecidableEq X] [DecidableEq K]
    (G : EventGameForm S X K) (hG : G.RankLaw) {σ : StatePolicy S X K} (hσ : σ.OnMenu G)
    (w : Move S X → K) (cm : Move S X → K) (κ : Move S X → K) (bd : X → ℕ → K) (x₀ : X)
    (e₀ : S.E) (y₀ : X) (a₀ : S.A) (Gs : EventGameForm Ss Xs K Ds) (hGs : Gs.RankLaw)
    (entry : FinDist K Xs) (exit : Xs → X) (hex : ExitsBelow G Gs exit x₀) (ws : Move Ss Xs → K)
    {σs : StatePolicy Ss Xs K} (hσs : σs.OnMenu Gs) (cms κs : Move Ss Xs → K) :
    G.readValue w σ cm κ (fun x => bd x 0) x₀ e₀ y₀ a₀ (fun v =>
        subGuar Gs entry exit ws σs cms κs (fun _ => false) (arrivalAt cm κ x₀ e₀ y₀ a₀ v))
      = G.linValueRepl w (StepInputs.only x₀ e₀ y₀ a₀ (subInput Gs entry exit ws σs cms κs) bd)
          σ cm κ
    ∧ G.readValue w σ cm κ (fun x => bd x 0) x₀ e₀ y₀ a₀ (fun v =>
        subCeil Gs entry exit ws σs cms κs (fun _ => false) (arrivalAt cm κ x₀ e₀ y₀ a₀ v))
      = G.linValueRepl w (StepInputs.only x₀ e₀ y₀ a₀ (subInput Gs entry exit ws σs cms κs) bd)
          σ cm κ := by
  simp only [subGuar_none, subCeil_none]
  exact ⟨refined_eq_repl G hG hσ w cm κ bd x₀ e₀ y₀ a₀ Gs hGs entry exit hex ws hσs cms κs,
    refined_eq_repl G hG hσ w cm κ bd x₀ e₀ y₀ a₀ Gs hGs entry exit hex ws hσs cms κs⟩

/-- **each end is the refined value of a resolution** that gives a policy at the draws, where every
draw of the sub-model is made from one state.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  coarse form
* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the sub-model
* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered semiring with
  a linear order
* `[DecidableEq X]`: equality of states, to recognise the pair
* `[WaitWF Ds]`: the well-formedness of the laws of waiting times of the sub-model
* `G`: the coarse game form
* `hG`: the rank law of `G`
* `σ`: the coarse state policy
* `hσ`: `σ` charges menu actions only
* `w`: the weight of each coarse move (the metric's discounting, usually `G.weight δ`)
* `cm`: the contribution of each coarse move, a scalar
* `κ`: the factor of each coarse move on the value of its landing state
* `bd`: the boundary values at the terminal states
* `x₀`: the source state of the pair
* `e₀`, `y₀`: the draw of the pair, its event type and pre-event state
* `a₀`: the action of the pair
* `Gs`: the sub-model
* `hGs`: `Gs` is well formed
* `hone`: every draw of `Gs` is made from at most one state (`OneSource`)
* `entry`: the entry law
* `exit`: the exit map
* `hex`: every terminal state of `Gs` is sent below `x₀` (`ExitsBelow`)
* `ws`: the weight of each move of the sub-model
* `σs`: the state policy of the movers other than `who`
* `hσs`: `σs` is a policy at the draws of `Gs`
* `cms`: the contribution of each move of the sub-model
* `κs`: the factor of each move of the sub-model
* `who`: the unresolved movers of the sub-model

The result is the conjunction: for each end there is a resolution `ρ` with which `σs` is a
policy at the draws and whose refined value equals the coarse value read with that end, at every
coarse state. -/
theorem readValue_attained [Semiring K] [LinearOrder K] [IsOrderedRing K] [DecidableEq X]
    [WaitWF Ds] (G : EventGameForm S X K D) (hG : G.RankLaw) {σ : StatePolicy S X K}
    (hσ : σ.OnMenu G) (w : Move S X → K) (cm : Move S X → K) (κ : Move S X → K) (bd : X → K)
    (x₀ : X) (e₀ : S.E) (y₀ : X) (a₀ : S.A) (Gs : EventGameForm Ss Xs K Ds) (hGs : Gs.WF)
    (hone : Gs.OneSource) (entry : FinDist K Xs) (exit : Xs → X) (hex : ExitsBelow G Gs exit x₀)
    (ws : Move Ss Xs → K) {σs : StatePolicy Ss Xs K} (hσs : σs.IsPolicyAtDraws Gs)
    (cms κs : Move Ss Xs → K) (who : Ss.M → Bool) :
    (∃ ρ : StatePolicy Ss Xs K, (σs.updateGroup who ρ).IsPolicyAtDraws Gs ∧ ∀ x,
      G.readValue w σ cm κ bd x₀ e₀ y₀ a₀
          (fun v => subGuar Gs entry exit ws σs cms κs who (arrivalAt cm κ x₀ e₀ y₀ a₀ v)) x
        = G.readValue w σ cm κ bd x₀ e₀ y₀ a₀ (fun v => subValue Gs entry exit ws
            (σs.updateGroup who ρ) cms κs (arrivalAt cm κ x₀ e₀ y₀ a₀ v)) x)
    ∧ (∃ ρ : StatePolicy Ss Xs K, (σs.updateGroup who ρ).IsPolicyAtDraws Gs ∧ ∀ x,
      G.readValue w σ cm κ bd x₀ e₀ y₀ a₀
          (fun v => subCeil Gs entry exit ws σs cms κs who (arrivalAt cm κ x₀ e₀ y₀ a₀ v)) x
        = G.readValue w σ cm κ bd x₀ e₀ y₀ a₀ (fun v => subValue Gs entry exit ws
            (σs.updateGroup who ρ) cms κs (arrivalAt cm κ x₀ e₀ y₀ a₀ v)) x) := by
  constructor
  · obtain ⟨ρ, -, h2, h3⟩ := subGuar_attained Gs hGs hone entry exit ws hσs cms κs who
      (arrivalAt cm κ x₀ e₀ y₀ a₀ (G.readValue w σ cm κ bd x₀ e₀ y₀ a₀
        fun v => subGuar Gs entry exit ws σs cms κs who (arrivalAt cm κ x₀ e₀ y₀ a₀ v)))
    refine ⟨ρ, h2, fun x => congrFun (rankFix_unique (G.readStep_local hG hσ w cm κ bd x₀ e₀ y₀ a₀
      (stepReadsBelow_subValue G Gs entry exit x₀ hex ws _ cms κs cm κ e₀ y₀ a₀)) 0 _
        fun x => ?_) x⟩
    rw [G.readValue_eq hG hσ w cm κ bd x₀ e₀ y₀ a₀
      (stepReadsBelow_subGuar G Gs entry exit x₀ hex ws σs cms κs who cm κ e₀ y₀ a₀) x]
    simp only [EventGameForm.readStep, h3]
  · obtain ⟨ρ, -, h2, h3⟩ := subCeil_attained Gs hGs hone entry exit ws hσs cms κs who
      (arrivalAt cm κ x₀ e₀ y₀ a₀ (G.readValue w σ cm κ bd x₀ e₀ y₀ a₀
        fun v => subCeil Gs entry exit ws σs cms κs who (arrivalAt cm κ x₀ e₀ y₀ a₀ v)))
    refine ⟨ρ, h2, fun x => congrFun (rankFix_unique (G.readStep_local hG hσ w cm κ bd x₀ e₀ y₀ a₀
      (stepReadsBelow_subValue G Gs entry exit x₀ hex ws _ cms κs cm κ e₀ y₀ a₀)) 0 _
        fun x => ?_) x⟩
    rw [G.readValue_eq hG hσ w cm κ bd x₀ e₀ y₀ a₀
      (stepReadsBelow_subCeil G Gs entry exit x₀ hex ws σs cms κs who cm κ e₀ y₀ a₀) x]
    simp only [EventGameForm.readStep, h3]

/-! ## The forms of inputs -/

/-- the minimum of the affine maps of a list of inputs at `f`, `d` if the list is empty: the
finitely generated set of plan Section 5.4.

* `X`: the coarse states
* `K`: the scalars, which are also the values
* `[Semiring K]`, `[LinearOrder K]`: the scalars, a semiring with a linear order for the minimum
* `d`: the value for the empty list
* `l`: the list of inputs
* `f`: the arrival terms at which the inputs are read

The result is the minimum of `s.read f` over the members `s` of `l`, an element of `K`. -/
def inputsGuar [Semiring K] [LinearOrder K] (d : K) (l : List (StepInput X K K)) (f : X → K) :
    K :=
  match l with
  | [] => d
  | s :: t => t.foldl (fun acc s' => min acc (s'.read f)) (s.read f)

/-- the maximum of the affine maps of a list of inputs at `f`, `d` if the list is empty.

* `X`: the coarse states
* `K`: the scalars, which are also the values
* `[Semiring K]`, `[LinearOrder K]`: the scalars, a semiring with a linear order for the maximum
* `d`: the value for the empty list
* `l`: the list of inputs
* `f`: the arrival terms at which the inputs are read

The result is the maximum of `s.read f` over the members `s` of `l`, an element of `K`. -/
def inputsCeil [Semiring K] [LinearOrder K] (d : K) (l : List (StepInput X K K)) (f : X → K) :
    K :=
  match l with
  | [] => d
  | s :: t => t.foldl (fun acc s' => max acc (s'.read f)) (s.read f)

section Inputs

variable [Semiring K] [LinearOrder K]

/-- the minimum over the list lies below every member.

* `X`: the coarse states
* `K`: the scalars
* `[Semiring K]`, `[LinearOrder K]`: the scalars, a semiring with a linear order
* `d`: the value for the empty list
* `l`: the list of inputs
* `f`: the arrival terms
* `s`: an input

The result is: if `s ∈ l`, then `inputsGuar d l f ≤ s.read f`. -/
theorem inputsGuar_le (d : K) (l : List (StepInput X K K)) (f : X → K) :
    ∀ s ∈ l, inputsGuar d l f ≤ s.read f := by
  intro s hs
  cases l with
  | nil => simp at hs
  | cons s₀ t =>
    obtain ⟨h1, h2⟩ := foldl_min_le (fun s' : StepInput X K K => s'.read f) t (s₀.read f)
    rcases List.mem_cons.1 hs with rfl | hs
    · exact h1
    · exact h2 s hs

/-- the maximum over the list lies above every member.

* `X`: the coarse states
* `K`: the scalars
* `[Semiring K]`, `[LinearOrder K]`: the scalars, a semiring with a linear order
* `d`: the value for the empty list
* `l`: the list of inputs
* `f`: the arrival terms
* `s`: an input

The result is: if `s ∈ l`, then `s.read f ≤ inputsCeil d l f`. -/
theorem le_inputsCeil (d : K) (l : List (StepInput X K K)) (f : X → K) :
    ∀ s ∈ l, s.read f ≤ inputsCeil d l f := by
  intro s hs
  cases l with
  | nil => simp at hs
  | cons s₀ t =>
    obtain ⟨h1, h2⟩ := le_foldl_max (fun s' : StepInput X K K => s'.read f) t (s₀.read f)
    rcases List.mem_cons.1 hs with rfl | hs
    · exact h1
    · exact h2 s hs

omit [LinearOrder K] in
/-- needed to compile: the minimum and the maximum over a non-empty list are attained by members.

* `X`: the coarse states
* `K`: the scalars
* `[Semiring K]`: the arithmetic of `StepInput.read`
* `op`: the binary operation
* `hop`: `op` is selective: `op a b` is `a` or `b`
* `s₀`: the first input of the list
* `t`: the other inputs
* `f`: the arrival terms

The result is a member `s` of `s₀ :: t` whose `s.read f` is the fold of `op` over `t` started at
`s₀.read f`. -/
private theorem inputs_attained (op : K → K → K)
    (hop : ∀ a b, op a b = a ∨ op a b = b) (s₀ : StepInput X K K) (t : List (StepInput X K K))
    (f : X → K) :
    ∃ s ∈ s₀ :: t, t.foldl (fun acc s' => op acc (s'.read f)) (s₀.read f) = s.read f := by
  rcases foldl_attained op hop (fun s' : StepInput X K K => s'.read f) t (s₀.read f) with
    h | ⟨s, hs, h⟩
  · exact ⟨s₀, by simp, h⟩
  · exact ⟨s, List.mem_cons_of_mem _ hs, h⟩

end Inputs

/-- **the list of the resolutions' inputs gives the guarantee** at `f` when one member attains it.

* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the sub-model
* `X`: the coarse states
* `K`: the scalars
* `[CommSemiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered
  commutative semiring with a linear order
* `[DecidableEq X]`, `[DecidableEq K]`: as in `subInput`
* `[WaitWF Ds]`: the well-formedness of the laws of waiting times, which `WF` asks
* `Gs`: the sub-model
* `hGs`: `Gs` is well formed
* `entry`: the entry law
* `hen`: the weights of the entry law are not negative
* `exit`: the exit map
* `ws`: the weight of each move of the sub-model
* `hws`: the weights are not negative
* `σs`: the state policy of the movers other than `who`
* `cms`: the contribution of each move of the sub-model
* `κs`: the factor of each move of the sub-model
* `hκs`: the factors are not negative
* `who`: the unresolved movers of the sub-model
* `d`: the value for the empty list
* `l`: the list of inputs
* `f`: the arrival terms at the exits' images
* `hl`: every member of `l` is the input of a resolution that gives a policy at the draws
* `hatt`: some member of `l` reads the guarantee at `f`

The result is the equation `inputsGuar d l f = subGuar Gs entry exit ws σs cms κs who f`. -/
theorem inputsGuar_eq [CommSemiring K] [LinearOrder K] [IsOrderedRing K] [DecidableEq X]
    [DecidableEq K] [WaitWF Ds] (Gs : EventGameForm Ss Xs K Ds) (hGs : Gs.WF)
    {entry : FinDist K Xs} (hen : entry.NonNeg) (exit : Xs → X) {ws : Move Ss Xs → K}
    (hws : ∀ m, 0 ≤ ws m) (σs : StatePolicy Ss Xs K) (cms : Move Ss Xs → K)
    {κs : Move Ss Xs → K} (hκs : ∀ m, 0 ≤ κs m) (who : Ss.M → Bool) (d : K)
    (l : List (StepInput X K K)) (f : X → K)
    (hl : ∀ s ∈ l, ∃ ρ : StatePolicy Ss Xs K, (σs.updateGroup who ρ).IsPolicyAtDraws Gs
      ∧ s = subInput Gs entry exit ws (σs.updateGroup who ρ) cms κs)
    (hatt : ∃ s ∈ l, s.read f = subGuar Gs entry exit ws σs cms κs who f) :
    inputsGuar d l f = subGuar Gs entry exit ws σs cms κs who f := by
  obtain ⟨s₀, hs₀, hs₀eq⟩ := hatt
  refine le_antisymm ((inputsGuar_le d l f s₀ hs₀).trans hs₀eq.le) ?_
  cases l with
  | nil => simp at hs₀
  | cons s t =>
    obtain ⟨m, hm, hmeq⟩ := inputs_attained min min_choice s t f
    obtain ⟨ρ, hρ, rfl⟩ := hl m hm
    show _ ≤ t.foldl _ _
    rw [hmeq, ← subValue_eq_input Gs hGs.rank_lt entry exit ws hρ.onMenu cms κs f]
    exact subGuar_le Gs hGs hen exit hws σs cms hκs who hρ f

/-- the list of the resolutions' inputs gives the ceiling at `f` when one member attains it.

* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the sub-model
* `X`: the coarse states
* `K`: the scalars
* `[CommSemiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered
  commutative semiring with a linear order
* `[DecidableEq X]`, `[DecidableEq K]`: as in `subInput`
* `[WaitWF Ds]`: the well-formedness of the laws of waiting times, which `WF` asks
* `Gs`: the sub-model
* `hGs`: `Gs` is well formed
* `entry`: the entry law
* `hen`: the weights of the entry law are not negative
* `exit`: the exit map
* `ws`: the weight of each move of the sub-model
* `hws`: the weights are not negative
* `σs`: the state policy of the movers other than `who`
* `cms`: the contribution of each move of the sub-model
* `κs`: the factor of each move of the sub-model
* `hκs`: the factors are not negative
* `who`: the unresolved movers of the sub-model
* `d`: the value for the empty list
* `l`: the list of inputs
* `f`: the arrival terms at the exits' images
* `hl`: every member of `l` is the input of a resolution that gives a policy at the draws
* `hatt`: some member of `l` reads the ceiling at `f`

The result is the equation `inputsCeil d l f = subCeil Gs entry exit ws σs cms κs who f`. -/
theorem inputsCeil_eq [CommSemiring K] [LinearOrder K] [IsOrderedRing K] [DecidableEq X]
    [DecidableEq K] [WaitWF Ds] (Gs : EventGameForm Ss Xs K Ds) (hGs : Gs.WF)
    {entry : FinDist K Xs} (hen : entry.NonNeg) (exit : Xs → X) {ws : Move Ss Xs → K}
    (hws : ∀ m, 0 ≤ ws m) (σs : StatePolicy Ss Xs K) (cms : Move Ss Xs → K)
    {κs : Move Ss Xs → K} (hκs : ∀ m, 0 ≤ κs m) (who : Ss.M → Bool) (d : K)
    (l : List (StepInput X K K)) (f : X → K)
    (hl : ∀ s ∈ l, ∃ ρ : StatePolicy Ss Xs K, (σs.updateGroup who ρ).IsPolicyAtDraws Gs
      ∧ s = subInput Gs entry exit ws (σs.updateGroup who ρ) cms κs)
    (hatt : ∃ s ∈ l, s.read f = subCeil Gs entry exit ws σs cms κs who f) :
    inputsCeil d l f = subCeil Gs entry exit ws σs cms κs who f := by
  obtain ⟨s₀, hs₀, hs₀eq⟩ := hatt
  refine le_antisymm ?_ (hs₀eq.symm.le.trans (le_inputsCeil d l f s₀ hs₀))
  cases l with
  | nil => simp at hs₀
  | cons s t =>
    obtain ⟨m, hm, hmeq⟩ := inputs_attained max max_choice s t f
    obtain ⟨ρ, hρ, rfl⟩ := hl m hm
    show t.foldl _ _ ≤ _
    rw [hmeq, ← subValue_eq_input Gs hGs.rank_lt entry exit ws hρ.onMenu cms κs f]
    exact le_subCeil Gs hGs hen exit hws σs cms hκs who hρ f

/-- named property: the constant and the kernel (as measures, pointwise) of `s` are at most those
of `s'`.

* `X`: the states of the kernels
* `K`: the scalars, which are also the values
* `[Semiring K]`, `[PartialOrder K]`: the scalars, a semiring with an order
* `s`, `s'`: the two inputs

The result is the proposition `s.const ≤ s'.const ∧ s.kern.toFinsupp ≤ s'.kern.toFinsupp`. -/
def StepInput.Below [Semiring K] [PartialOrder K] (s s' : StepInput X K K) : Prop :=
  s.const ≤ s'.const ∧ s.kern.toFinsupp ≤ s'.kern.toFinsupp

/-- **a pair of inputs as a range**: an input below another reads below it at arrival terms that are
not negative.

* `X`: the states of the kernels
* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered semiring
* `s`, `s'`: the two inputs
* `h`: `s` is below `s'` (`StepInput.Below`)
* `f`: the arrival terms
* `hf`: `f` is not negative

The result is `s.read f ≤ s'.read f`. -/
theorem read_mono_input [Semiring K] [PartialOrder K] [IsOrderedRing K] {s s' : StepInput X K K}
    (h : s.Below s') {f : X → K} (hf : ∀ x, 0 ≤ f x) : s.read f ≤ s'.read f := by
  unfold StepInput.read
  rw [← FinDist.expect_toFinsupp s.kern, ← FinDist.expect_toFinsupp s'.kern]
  exact add_le_add h.1 (Meas.expect_mono_measure h.2 hf)

/-- named property: the coarse model's own step at the pair has the denotation of the input of some
resolution that gives a policy at the draws (ruling 15 puts no constraint between the two
models).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  coarse form
* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the sub-model
* `V`: the values collected
* `[Semiring K]`, `[PartialOrder K]`: the scalars, a semiring with an order
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `[DecidableEq X]`, `[DecidableEq K]`: as in `subInput`
* `G`: the coarse game form, read for its landing law
* `w`: the weight of each coarse move
* `x₀`: the source state of the pair
* `e₀`, `y₀`: the draw of the pair, its event type and pre-event state
* `a₀`: the action of the pair
* `Gs`: the sub-model
* `entry`: the entry law
* `exit`: the exit map
* `ws`: the weight of each move of the sub-model
* `σs`: the state policy of the movers other than `who`
* `cms`: the contribution of each move of the sub-model
* `κs`: the factor of each move of the sub-model
* `who`: the unresolved movers of the sub-model

The result is the proposition: some resolution `ρ` gives a policy at the draws, and the input of
`ρ` has the constant 0 and the kernel of the weighted landing law of the pair. -/
def OwnAmong [Semiring K] [PartialOrder K] [AddCommMonoid V] [Module K V] [DecidableEq X]
    [DecidableEq K] (G : EventGameForm S X K D) (w : Move S X → K) (x₀ : X) (e₀ : S.E) (y₀ : X)
    (a₀ : S.A) (Gs : EventGameForm Ss Xs K Ds) (entry : FinDist K Xs) (exit : Xs → X)
    (ws : Move Ss Xs → K) (σs : StatePolicy Ss Xs K) (cms : Move Ss Xs → V)
    (κs : Move Ss Xs → K) (who : Ss.M → Bool) : Prop :=
  ∃ ρ : StatePolicy Ss Xs K, (σs.updateGroup who ρ).IsPolicyAtDraws Gs
    ∧ (subInput Gs entry exit ws (σs.updateGroup who ρ) cms κs).const = 0
    ∧ (subInput Gs entry exit ws (σs.updateGroup who ρ) cms κs).kern.toFinsupp
      = ((G.land e₀ y₀ a₀).reweight fun x' => w ⟨x₀, e₀, y₀, a₀, x'⟩).toFinsupp

/-- under `OwnAmong`, the coarse value without inputs lies between the two ends.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  coarse form
* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the sub-model
* `[CommSemiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered
  commutative semiring with a linear order
* `[DecidableEq X]`, `[DecidableEq K]`: as in `subInput`
* `[WaitWF D]`, `[WaitWF Ds]`: the well-formedness of the laws of waiting times of both forms
* `G`: the coarse game form
* `hG`: `G` is well formed
* `σ`: the coarse state policy
* `hσ`: `σ` is a policy at the draws of `G`
* `w`: the weight of each coarse move (the metric's discounting, usually `G.weight δ`)
* `hw`: the weights are not negative
* `cm`: the contribution of each coarse move, a scalar
* `κ`: the factor of each coarse move on the value of its landing state
* `hκ`: the factors are not negative
* `bd`: the boundary values at the terminal states
* `x₀`: the source state of the pair
* `e₀`, `y₀`: the draw of the pair, its event type and pre-event state
* `a₀`: the action of the pair
* `Gs`: the sub-model
* `hGs`: `Gs` is well formed
* `entry`: the entry law
* `hen`: the weights of the entry law are not negative
* `exit`: the exit map
* `ws`: the weight of each move of the sub-model
* `hws`: the weights are not negative
* `σs`: the state policy of the movers other than `who`
* `cms`: the contribution of each move of the sub-model
* `κs`: the factor of each move of the sub-model
* `hκs`: the factors are not negative
* `who`: the unresolved movers of the sub-model
* `hown`: the coarse model's own step is among the inputs of the resolutions (`OwnAmong`)
* `x`: the coarse state

The result is the conjunction: the coarse value read with the guarantee is at most
`G.linValue w σ cm κ bd x`, which is at most the coarse value read with the ceiling. -/
theorem own_in_bracket [CommSemiring K] [LinearOrder K] [IsOrderedRing K] [DecidableEq X]
    [DecidableEq K] [WaitWF D] [WaitWF Ds] (G : EventGameForm S X K D) (hG : G.WF)
    {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G) {w : Move S X → K} (hw : ∀ m, 0 ≤ w m)
    (cm : Move S X → K) {κ : Move S X → K} (hκ : ∀ m, 0 ≤ κ m) (bd : X → K) (x₀ : X)
    (e₀ : S.E) (y₀ : X) (a₀ : S.A) (Gs : EventGameForm Ss Xs K Ds) (hGs : Gs.WF)
    {entry : FinDist K Xs} (hen : entry.NonNeg) (exit : Xs → X) {ws : Move Ss Xs → K}
    (hws : ∀ m, 0 ≤ ws m) (σs : StatePolicy Ss Xs K) (cms : Move Ss Xs → K)
    {κs : Move Ss Xs → K} (hκs : ∀ m, 0 ≤ κs m) (who : Ss.M → Bool)
    (hown : OwnAmong G w x₀ e₀ y₀ a₀ Gs entry exit ws σs cms κs who) (x : X) :
    G.readValue w σ cm κ bd x₀ e₀ y₀ a₀
        (fun v => subGuar Gs entry exit ws σs cms κs who (arrivalAt cm κ x₀ e₀ y₀ a₀ v)) x
      ≤ G.linValue w σ cm κ bd x
    ∧ G.linValue w σ cm κ bd x
      ≤ G.readValue w σ cm κ bd x₀ e₀ y₀ a₀
          (fun v => subCeil Gs entry exit ws σs cms κs who (arrivalAt cm κ x₀ e₀ y₀ a₀ v)) x := by
  obtain ⟨ρ, hρ, h0, hk⟩ := hown
  have hF : G.ownRead w cm κ x₀ e₀ y₀ a₀ = fun v => subValue Gs entry exit ws
      (σs.updateGroup who ρ) cms κs (arrivalAt cm κ x₀ e₀ y₀ a₀ v) := by
    funext v
    rw [subValue_eq_input Gs hGs.rank_lt entry exit ws hρ.onMenu cms κs]
    unfold StepInput.read
    rw [h0, zero_add, ← FinDist.expect_toFinsupp, hk, FinDist.expect_toFinsupp,
      FinDist.expect_reweight]
    simp only [EventGameForm.ownRead, arrivalAt, smul_add, mul_smul]
  rw [← G.readValue_own w σ cm κ bd x₀ e₀ y₀ a₀, hF]
  exact readValue_bracket G hG hσ hw cm hκ bd x₀ e₀ y₀ a₀ Gs hGs hen exit hws σs cms hκs who hρ x

/-- **for responsibility, the bracket bounds the likelihood** of a set of undesired terminal states
under a fixed profile: the instance with nothing collected, the factor 1, the weight 1 and the
indicator of the set as boundary values.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  coarse form
* `Ss`, `Xs`, `Ds`: the signature, the states and the laws of waiting times of the sub-model
* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered semiring with
  a linear order
* `[DecidableEq X]`: equality of states, to recognise the pair
* `[WaitWF D]`, `[WaitWF Ds]`: the well-formedness of the laws of waiting times of both forms
* `G`: the coarse game form
* `hG`: `G` is well formed
* `σ`: the coarse state policy, the fixed profile
* `hσ`: `σ` is a policy at the draws of `G`
* `bad`: the undesired terminal states
* `x₀`: the source state of the pair
* `e₀`, `y₀`: the draw of the pair, its event type and pre-event state
* `a₀`: the action of the pair
* `Gs`: the sub-model
* `hGs`: `Gs` is well formed
* `entry`: the entry law
* `hen`: the weights of the entry law are not negative
* `exit`: the exit map
* `σs`: the state policy of the movers other than `who`
* `who`: the unresolved movers of the sub-model
* `ρ`: the resolution, a state policy whose part for `who` is used
* `hρ`: `σs` with the part of `ρ` for `who` is a policy at the draws of `Gs`
* `x`: the coarse state

The result is the conjunction: the likelihood read with the guarantee is at most the likelihood
for `ρ`, which is at most the likelihood read with the ceiling. -/
theorem likelihood_bracket [Semiring K] [LinearOrder K] [IsOrderedRing K] [DecidableEq X]
    [WaitWF D] [WaitWF Ds] (G : EventGameForm S X K D) (hG : G.WF) {σ : StatePolicy S X K}
    (hσ : σ.IsPolicyAtDraws G) (bad : X → Bool) (x₀ : X) (e₀ : S.E) (y₀ : X) (a₀ : S.A)
    (Gs : EventGameForm Ss Xs K Ds) (hGs : Gs.WF) {entry : FinDist K Xs} (hen : entry.NonNeg)
    (exit : Xs → X) (σs : StatePolicy Ss Xs K) (who : Ss.M → Bool) {ρ : StatePolicy Ss Xs K}
    (hρ : (σs.updateGroup who ρ).IsPolicyAtDraws Gs) (x : X) :
    let bd : X → K := fun x => if bad x then 1 else 0
    let arr : (X → K) → X → K := arrivalAt (0 : Move S X → K) (1 : Move S X → K) x₀ e₀ y₀ a₀
    G.readValue 1 σ 0 1 bd x₀ e₀ y₀ a₀ (fun v => subGuar Gs entry exit 1 σs 0 1 who (arr v)) x
        ≤ G.readValue 1 σ 0 1 bd x₀ e₀ y₀ a₀
            (fun v => subValue Gs entry exit 1 (σs.updateGroup who ρ) 0 1 (arr v)) x
      ∧ G.readValue 1 σ 0 1 bd x₀ e₀ y₀ a₀
            (fun v => subValue Gs entry exit 1 (σs.updateGroup who ρ) 0 1 (arr v)) x
        ≤ G.readValue 1 σ 0 1 bd x₀ e₀ y₀ a₀
            (fun v => subCeil Gs entry exit 1 σs 0 1 who (arr v)) x :=
  readValue_bracket G hG hσ (fun _ => zero_le_one) 0 (fun _ => zero_le_one) _ x₀ e₀ y₀ a₀ Gs hGs
    hen exit (fun _ => zero_le_one) σs 0 (fun _ => zero_le_one) who hρ x

/-! ## The worked example (`notes/model-revision.md`, Section 1.2), over ℚ

The coarse model has one step from `s0`, landing at `p` or `q` with 1/2 each; the sub-model
beneath it has one draw of the ambiguity agent with the menu `[left, mix]`: `left` lands at `ep`
(duration 2), `mix` at `ep` or `eq` with 1/2 each (no wait); the exits `ep`, `eq` are sent to `p`,
`q`.  The metric is the value below the target `g` (`B`, read at the entry): `readValue` with the
contribution `goal g` (the indicator of `hit g`), the factor `kill g` (`1 − hit`) and the boundary
values 0, which is `linValueRepl` with these terms (`refined_eq_repl`); inside the sub-model
nothing is collected.  Two weights: 1, and `δ` with the piece weights 1/2 and 1/4 for the
durations 1 and 2.  All numbers are evaluated by the kernel through the semiring and linear-order
instances of ℚ. -/

namespace RevisionExample

/-- the coarse movers: one human.  It has no parameters; the result is the type of movers. -/
inductive CMv
  /-- the human, who owns the coarse step -/
  | human
  deriving DecidableEq, Repr
/-- the coarse event types: one.  It has no parameters; the result is the type of event types. -/
inductive CEv
  /-- the human's step from `s0` -/
  | go
  deriving DecidableEq, Repr
/-- the coarse actions: one.  It has no parameters; the result is the type of actions. -/
inductive CAct
  /-- the single action of the coarse step -/
  | go
  deriving DecidableEq, Repr
/-- the coarse states.  It has no parameters; the result is the type of coarse states. -/
inductive Cs
  /-- the start state, the source of the pair -/
  | s0
  /-- the first landing state, terminal -/
  | p
  /-- the second landing state, terminal -/
  | q
  deriving DecidableEq, Repr

/-- the coarse states, enumerated as `s0`, `p`, `q`.  It has no parameters. -/
instance : Enum Cs := ⟨[.s0, .p, .q], fun x => by cases x <;> decide, by decide⟩

/-- the coarse signature: one human, a player, with the single action `go`.  It has no parameters;
the result is the signature. -/
def sigC : GameSig where
  M := CMv
  E := CEv
  B := Unit
  A := CAct
  kind _ := .player
  owner _ := .human
  menu _ _ := [.go]

/-- the coarse model: from `s0` one draw of the human, landing at `p` or `q` with 1/2 each after the
wait `fixed 1`, a waypoint move; `p` and `q` are terminal.  It has no parameters; the result is
the coarse form over ℚ. -/
def coarse : EventGameForm sigC Cs ℚ where
  info _ _ := ()
  pre x := match x with
    | .s0 => FinDist.pure (.go, .s0)
    | _ => FinDist.zero
  land _ _ _ := ⟨[(.p, 1 / 2), (.q, 1 / 2)]⟩
  hold _ := WaitLaw.fixed 1
  wp _ _ := true
  rank x := match x with
    | .s0 => 1
    | _ => 0

/-- the movers of the sub-model: the ambiguity agent.  It has no parameters; the result is the
type of movers. -/
inductive SMv
  /-- the ambiguity agent, the unresolved mover -/
  | amb
  deriving DecidableEq, Repr
/-- the event types of the sub-model: one.  It has no parameters; the result is the type of event
types. -/
inductive SEv
  /-- the choice of the ambiguity agent -/
  | choose
  deriving DecidableEq, Repr
/-- the actions of the sub-model.  It has no parameters; the result is the type of actions. -/
inductive SAct
  /-- land at `ep` after the wait `fixed 2` -/
  | left
  /-- land at `ep` or `eq` with 1/2 each, without a wait -/
  | mix
  deriving DecidableEq, Repr
/-- the states of the sub-model.  It has no parameters; the result is the type of states. -/
inductive SubSt
  /-- the entry state -/
  | t0
  /-- the exit sent to `p` -/
  | ep
  /-- the exit sent to `q` -/
  | eq
  deriving DecidableEq, Repr

/-- the states of the sub-model, enumerated as `t0`, `ep`, `eq`.  It has no parameters. -/
instance : Enum SubSt := ⟨[.t0, .ep, .eq], fun x => by cases x <;> decide, by decide⟩

/-- the sub-model's signature: the ambiguity agent with the menu `[left, mix]`.  It has no
parameters; the result is the signature. -/
def sigS : GameSig where
  M := SMv
  E := SEv
  B := Unit
  A := SAct
  kind _ := .ambiguity
  owner _ := .amb
  menu _ _ := [.left, .mix]

/-- the sub-model beneath the pair `(s0; go, s0, go)`: from `t0` one draw of the ambiguity agent;
`left` lands at `ep` after the wait `fixed 2`, `mix` at `ep` or `eq` with 1/2 each without a
wait; no waypoint flag.  It has no parameters; the result is the form over ℚ. -/
def sub : EventGameForm sigS SubSt ℚ where
  info _ _ := ()
  pre x := match x with
    | .t0 => FinDist.pure (.choose, .t0)
    | _ => FinDist.zero
  land _ _ a := match a with
    | .left => FinDist.pure .ep
    | .mix => ⟨[(.ep, 1 / 2), (.eq, 1 / 2)]⟩
  hold m := match m.a with
    | .left => WaitLaw.fixed 2
    | .mix => WaitLaw.none
  wp _ _ := false
  rank x := match x with
    | .t0 => 1
    | _ => 0

/-- the coarse form is well formed, by the kernel.  It has no parameters. -/
theorem coarse_wf : coarse.WF := coarse.wfB_iff.1 (by decide +kernel)

/-- the sub-model is well formed, by the kernel.  It has no parameters. -/
theorem sub_wf : sub.WF := sub.wfB_iff.1 (by decide +kernel)

/-- the entry law, the point mass at `t0`.  It has no parameters; the result is a law on the states
of the sub-model. -/
def entry : FinDist ℚ SubSt := FinDist.pure .t0

/-- the exit map: `eq` to `q`, every other state to `p` (`t0` is not terminal, so its image is not
read).  It has no parameters; the result is a map from the states of the sub-model to the coarse
states. -/
def exit : SubSt → Cs
  | .eq => .q
  | _ => .p

/-- every terminal state of the sub-model is sent below `s0`.  It has no parameters. -/
theorem exits_below : ExitsBelow coarse sub exit .s0 := by
  intro s _
  cases s <;> decide

/-- the piece weights of the weight `δ`: 1/2 for the duration 1, 1/4 for the duration 2, else 1.

* `d`: the duration of a fixed wait

The result is the weight of the piece, an element of ℚ. -/
def chi (d : ℚ) : ℚ := if d = 1 then 1 / 2 else if d = 2 then 1 / 4 else 1

/-- the piece weight of `δ` for each piece of a law of waiting times: `chi d` for a fixed wait of
duration `d`, 1 otherwise.  It has no parameters; the result is a function on the pieces. -/
def pw : WaitPiece ℚ → ℚ
  | .fixed d => chi d
  | _ => 1

/-- the weight `δ` of a law of waiting times, through `WaitLaw.weightOf` of the piece weights `pw`.
It has no parameters; the result is a function on the laws. -/
def δ : WaitLaw ℚ → ℚ := WaitLaw.weightOf pw

/-- the coarse state policy: the human takes `go`.  It has no parameters; the result is a state
policy of the coarse form. -/
def σc : StatePolicy sigC Cs ℚ := fun _ _ => FinDist.pure .go
/-- the state policy of the other movers of the sub-model (there are none), the zero list.  It has
no parameters; the result is a state policy of the sub-model. -/
def σs : StatePolicy sigS SubSt ℚ := fun _ _ => FinDist.zero
/-- the pure resolution `left`.  It has no parameters; the result is a state policy of the
sub-model. -/
def ρL : StatePolicy sigS SubSt ℚ := fun _ _ => FinDist.pure .left
/-- the pure resolution `mix`.  It has no parameters; the result is a state policy of the
sub-model. -/
def ρM : StatePolicy sigS SubSt ℚ := fun _ _ => FinDist.pure .mix

/-- the contribution of the metric: the indicator of `hit g`, read with the coarse waypoint flag.

* `g`: the goal, a set of coarse states as its indicator

The result is a function on the coarse moves. -/
def goal (g : Cs → Bool) : Move sigC Cs → ℚ := fun m => if coarse.hit g m then 1 else 0
/-- the factor of the metric: `1 − hit g`.

* `g`: the goal, a set of coarse states as its indicator

The result is a function on the coarse moves. -/
def kill (g : Cs → Bool) : Move sigC Cs → ℚ := fun m => if coarse.hit g m then 0 else 1

/-- the empty goal.  It has no parameters; the result is the indicator of ∅. -/
def g0 : Cs → Bool := fun _ => false
/-- the goal {p}.  It has no parameters; the result is its indicator. -/
def g1 : Cs → Bool := fun x => decide (x = .p)
/-- the goal {q}.  It has no parameters; the result is its indicator. -/
def g2 : Cs → Bool := fun x => decide (x = .q)
/-- the goal {p, q}.  It has no parameters; the result is its indicator. -/
def g12 : Cs → Bool := fun x => decide (x = .p) || decide (x = .q)

/-- the arrival terms of the goal `g` at the pair.

* `g`: the goal
* `v`: the continuation values

The result is `arrivalAt (goal g) (kill g) .s0 .go .s0 .go v`, a function on the coarse states. -/
def arr (g : Cs → Bool) (v : Cs → ℚ) : Cs → ℚ := arrivalAt (goal g) (kill g) .s0 .go .s0 .go v

/-- the weight of the moves of the sub-model: 1 (`false`) or `sub.weight δ` (`true`).

* `r`: which weight

The result is a function on the moves of the sub-model. -/
def ws (r : Bool) : Move sigS SubSt → ℚ := if r then sub.weight δ else fun _ => 1
/-- the weight of the coarse moves: 1 (`false`) or `coarse.weight δ` (`true`).

* `r`: which weight

The result is a function on the coarse moves. -/
def wc (r : Bool) : Move sigC Cs → ℚ := if r then coarse.weight δ else fun _ => 1

/-- the guarantee at the pair, the ambiguity agent unresolved; nothing is collected inside the
sub-model (`cms = 0`, `κs = 1`).

* `r`: which weight
* `g`: the goal
* `v`: the continuation values

The result is `subGuar` of the arrival terms of `g`, an element of ℚ. -/
def lo (r : Bool) (g : Cs → Bool) (v : Cs → ℚ) : ℚ :=
  subGuar sub entry exit (ws r) σs 0 1 (fun _ => true) (arr g v)
/-- the ceiling at the pair, likewise.

* `r`: which weight
* `g`: the goal
* `v`: the continuation values

The result is `subCeil` of the arrival terms of `g`, an element of ℚ. -/
def hi (r : Bool) (g : Cs → Bool) (v : Cs → ℚ) : ℚ :=
  subCeil sub entry exit (ws r) σs 0 1 (fun _ => true) (arr g v)
/-- the value at the pair of a resolution.

* `r`: which weight
* `ρ`: the resolution, a state policy of the sub-model
* `g`: the goal
* `v`: the continuation values

The result is `subValue` under `ρ` of the arrival terms of `g`, an element of ℚ. -/
def val (r : Bool) (ρ : StatePolicy sigS SubSt ℚ) (g : Cs → Bool) (v : Cs → ℚ) : ℚ :=
  subValue sub entry exit (ws r) ρ 0 1 (arr g v)

/-- the coarse value at `s0` (the value below the target) with the step at the pair read by `F`.

* `r`: which weight
* `g`: the goal
* `F`: the reader of the pair

The result is `coarse.readValue (wc r) σc (goal g) (kill g) 0 .s0 .go .s0 .go F .s0`. -/
def coarseAt (r : Bool) (g : Cs → Bool) (F : (Cs → ℚ) → ℚ) : ℚ :=
  coarse.readValue (wc r) σc (goal g) (kill g) 0 .s0 .go .s0 .go F .s0

/-- the input of the resolution `left`.

* `r`: which weight

The result is `subInput` under `ρL`, with nothing collected inside. -/
def inL (r : Bool) : StepInput Cs ℚ ℚ := subInput sub entry exit (ws r) ρL 0 1
/-- the input of the resolution `mix`.

* `r`: which weight

The result is `subInput` under `ρM`, with nothing collected inside. -/
def inM (r : Bool) : StepInput Cs ℚ ℚ := subInput sub entry exit (ws r) ρM 0 1

/-- the inputs (T7): the kernels of `left` and of `mix` at both weights, with the constant 0.
It has no parameters. -/
theorem inputs :
    (inL false).kern.entries = [(Cs.p, 1)] ∧ (inM false).kern.entries = [(.p, 1 / 2), (.q, 1 / 2)]
      ∧ (inL true).kern.entries = [(Cs.p, 1 / 4)]
      ∧ (inM true).kern.entries = [(.p, 1 / 2), (.q, 1 / 2)]
      ∧ (inL false).const = 0 ∧ (inM false).const = 0 := by
  decide +kernel

/-- the coarse model's own step at the pair, read by `ownRead`.

* `r`: which weight
* `g`: the goal

The result is a reader of the pair, a function of the continuation values. -/
def own (r : Bool) (g : Cs → Bool) : (Cs → ℚ) → ℚ :=
  coarse.ownRead (wc r) (goal g) (kill g) .s0 .go .s0 .go

/-- weight 1: the brackets of the goals {p}, {q}, {p, q}, ∅, the values of the resolutions and the
coarse model's own value.  It has no parameters. -/
theorem weight_one :
    coarseAt false g1 (lo false g1) = 1 / 2 ∧ coarseAt false g1 (hi false g1) = 1
    ∧ coarseAt false g1 (val false ρL g1) = 1 ∧ coarseAt false g1 (val false ρM g1) = 1 / 2
    ∧ coarseAt false g1 (own false g1) = 1 / 2
    ∧ coarseAt false g2 (lo false g2) = 0 ∧ coarseAt false g2 (hi false g2) = 1 / 2
    ∧ coarseAt false g2 (val false ρL g2) = 0 ∧ coarseAt false g2 (own false g2) = 1 / 2
    ∧ coarseAt false g12 (lo false g12) = 1 ∧ coarseAt false g12 (hi false g12) = 1
    ∧ coarseAt false g12 (own false g12) = 1
    ∧ coarseAt false g0 (lo false g0) = 0 ∧ coarseAt false g0 (hi false g0) = 0 := by
  decide +kernel

/-- weight `δ`: the brackets, the values of the resolutions and the coarse model's own value.
It has no parameters. -/
theorem weight_delta :
    coarseAt true g1 (lo true g1) = 1 / 4 ∧ coarseAt true g1 (hi true g1) = 1 / 2
    ∧ coarseAt true g1 (val true ρL g1) = 1 / 4 ∧ coarseAt true g1 (val true ρM g1) = 1 / 2
    ∧ coarseAt true g1 (own true g1) = 1 / 4
    ∧ coarseAt true g2 (lo true g2) = 0 ∧ coarseAt true g2 (hi true g2) = 1 / 2
    ∧ coarseAt true g2 (own true g2) = 1 / 4
    ∧ coarseAt true g12 (lo true g12) = 1 / 4 ∧ coarseAt true g12 (hi true g12) = 1
    ∧ coarseAt true g12 (own true g12) = 1 / 2 := by
  decide +kernel

/-- T1 at `s0`: the three-way order of `readValue_bracket` for both resolutions and both weights,
goal {p}.  It has no parameters. -/
theorem bracket_order :
    coarseAt false g1 (lo false g1) ≤ coarseAt false g1 (val false ρL g1)
    ∧ coarseAt false g1 (val false ρL g1) ≤ coarseAt false g1 (hi false g1)
    ∧ coarseAt false g1 (lo false g1) ≤ coarseAt false g1 (val false ρM g1)
    ∧ coarseAt false g1 (val false ρM g1) ≤ coarseAt false g1 (hi false g1)
    ∧ coarseAt true g1 (lo true g1) ≤ coarseAt true g1 (val true ρL g1)
    ∧ coarseAt true g1 (val true ρL g1) ≤ coarseAt true g1 (hi true g1)
    ∧ coarseAt true g1 (lo true g1) ≤ coarseAt true g1 (val true ρM g1)
    ∧ coarseAt true g1 (val true ρM g1) ≤ coarseAt true g1 (hi true g1) := by
  decide +kernel

/-- T4: the bracket of {p} does not contain the value of {q} under left; mix attains the guarantee
of {p} at the weight 1, and its input gives {q} more than the guarantee of {q}; at the weight `δ`
left attains it; the list of both inputs gives both guarantees.  It has no parameters. -/
theorem one_vector_only :
    val false ρL g2 0 < lo false g1 0
    ∧ val false ρM g1 0 = lo false g1 0 ∧ (inM false).read (arr g2 0) = 1 / 2
    ∧ lo false g2 0 = 0
    ∧ val true ρL g1 0 = lo true g1 0 ∧ val true ρM g1 0 ≠ lo true g1 0
    ∧ inputsGuar 0 [inL false, inM false] (arr g1 0) = lo false g1 0
    ∧ inputsGuar 0 [inL true, inM true] (arr g1 0) = lo true g1 0 := by
  decide +kernel

/-- the pointwise lower input of left and mix at the weight 1, `(0, {p: 1/2})`.  It has no
parameters. -/
def inLow : StepInput Cs ℚ ℚ := ⟨0, ⟨[(.p, 1 / 2)]⟩⟩

/-- T5: the pair of inputs as a range is loose: 1/2 against the guarantee 1 for {p, q}.  It has no
parameters. -/
theorem range_loose : inLow.read (arr g12 0) = 1 / 2 ∧ lo false g12 0 = 1 := by
  decide +kernel

/-- the boundary values of T6: the indicator of `q`.  It has no parameters; the result is a function
on the coarse states. -/
def bdq : Cs → ℚ := fun x => if x = .q then 1 else 0

/-- T6: the likelihood of ending at `q` (nothing collected, the factor 1, the weight 1, the
indicator of `q` as boundary values) lies in [0, 1/2].  It has no parameters. -/
theorem likelihood :
    coarse.readValue (fun _ => 1) σc 0 1 bdq .s0 .go .s0 .go (fun v =>
        subGuar sub entry exit (fun _ => 1) σs 0 1 (fun _ => true)
          (arrivalAt (0 : Move sigC Cs → ℚ) (1 : Move sigC Cs → ℚ) .s0 .go .s0 .go v)) .s0 = 0
    ∧ coarse.readValue (fun _ => 1) σc 0 1 bdq .s0 .go .s0 .go (fun v =>
        subCeil sub entry exit (fun _ => 1) σs 0 1 (fun _ => true)
          (arrivalAt (0 : Move sigC Cs → ℚ) (1 : Move sigC Cs → ℚ) .s0 .go .s0 .go v)) .s0
        = 1 / 2 := by
  decide +kernel

/-- T2: with no unresolved mover (the ambiguity resolved by mix) both ends are the value.  It has no
parameters. -/
theorem exact_mix :
    subGuar sub entry exit (ws false) ρM 0 1 (fun _ => false) (arr g1 0) = 1 / 2
    ∧ subCeil sub entry exit (ws false) ρM 0 1 (fun _ => false) (arr g1 0) = 1 / 2 := by
  decide +kernel

/-- T3: **the guarantee is no input of the replacement form**: no input reads the guarantee at the
four arrival vectors of ∅, {p}, {q} and {p, q}, since its reader is affine and 1 + 0 ≠ 1/2 + 0.
It has no parameters. -/
theorem guar_not_input :
    ¬ ∃ s : StepInput Cs ℚ ℚ, ∀ g ∈ [g0, g1, g2, g12], s.read (arr g 0) = lo false g 0 := by
  rintro ⟨s, hs⟩
  have h0 := hs g0 (by simp)
  have h1 := hs g1 (by simp)
  have h2 := hs g2 (by simp)
  have h12 := hs g12 (by simp)
  have hv : lo false g0 0 = 0 ∧ lo false g1 0 = 1 / 2 ∧ lo false g2 0 = 0 ∧ lo false g12 0 = 1 := by
    decide +kernel
  have harr : arr g12 0 = fun x => arr g1 0 x + arr g2 0 x := by
    funext x
    cases x <;> decide +kernel
  have harr0 : arr g0 0 = fun _ => 0 := by
    funext x
    cases x <;> decide +kernel
  have hadd : s.read (arr g12 0) + s.read (arr g0 0) = s.read (arr g1 0) + s.read (arr g2 0) := by
    simp only [StepInput.read, harr, harr0, FinDist.expect_add_fun]
    have : (s.kern.expect fun _ => (0 : ℚ)) = 0 := by
      rw [expect_const', smul_zero]
    rw [this]
    ring
  rw [h0, h1, h2, h12, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2] at hadd
  norm_num at hadd

/-- a hypothesis of the general statements at the example: the coarse state policy charges menu
actions only.  It has no parameters. -/
theorem σc_onMenu : σc.OnMenu coarse := by
  intro e y a h
  rw [FinDist.Charges.of_pure h]
  exact List.Mem.head _

/-- a hypothesis of the general statements at the example: the resolution `left` charges menu
actions only.  It has no parameters. -/
theorem ρL_onMenu : ρL.OnMenu sub := by
  intro e y a h
  rw [FinDist.Charges.of_pure h]
  exact List.Mem.head _

/-- T7 at the example: the refined value for left, `linValueRepl` with the input computed from the
sub-model, is 1 for the goal {p} at the weight 1.  It has no parameters. -/
theorem refined_left :
    coarse.linValueRepl (wc false) (StepInputs.only .s0 .go .s0 .go (inL false) fun _ _ => 0) σc
      (goal g1) (kill g1) .s0 = 1 := by
  rw [inL, ← refined_eq_repl coarse coarse_wf.rank_lt σc_onMenu (wc false) (goal g1) (kill g1)
    (fun _ _ => 0) .s0 .go .s0 .go sub sub_wf.rank_lt entry exit exits_below (ws false) ρL_onMenu
    0 1]
  decide +kernel

/-! ### Two states make the same draw: the ends need not be attained

The state-wise minimum of `withChoice` reads the source state of a move, a state resolution only
the draw.  In `two` the states `s1` and `s2` both draw `(choose, y)`; what is collected depends on
the source: left gives 0 from `s1` and 1 from `s2`, mix the reverse.  The guarantee is 0, but every
resolution that gives a policy at the draws has the value 1/2. -/

/-- the states of the form `two`.  It has no parameters; the result is the type of states. -/
inductive TSt
  /-- the first source of the draw `(choose, y)` -/
  | s1
  /-- the second source of the same draw -/
  | s2
  /-- the pre-event state of the draw -/
  | y
  /-- the landing state, terminal -/
  | z
  deriving DecidableEq, Repr

/-- the states of `two`, enumerated as `s1`, `s2`, `y`, `z`.  It has no parameters. -/
instance : Enum TSt := ⟨[.s1, .s2, .y, .z], fun x => by cases x <;> decide, by decide⟩

/-- the form with two sources of one draw: `s1` and `s2` both draw `(choose, y)`, and every action
lands at `z`.  It has no parameters; the result is a form over ℚ. -/
def two : EventGameForm sigS TSt ℚ where
  info _ _ := ()
  pre x := match x with
    | .s1 => FinDist.pure (.choose, .y)
    | .s2 => FinDist.pure (.choose, .y)
    | _ => FinDist.zero
  land _ _ _ := FinDist.pure .z
  hold _ := WaitLaw.none
  wp _ _ := false
  rank x := match x with
    | .s1 => 1
    | .s2 => 1
    | _ => 0

/-- the form `two` is well formed, by the kernel.  It has no parameters. -/
theorem two_wf : two.WF := two.wfB_iff.1 (by decide +kernel)

/-- `two` is not of `OneSource`.  It has no parameters. -/
theorem two_not_oneSource : ¬ two.OneSource := by
  intro h
  have := h .s1 .s2 (.choose, .y) ⟨1, by simp [two, FinDist.pure], one_ne_zero⟩
    ⟨1, by simp [two, FinDist.pure], one_ne_zero⟩
  exact absurd this (by decide)

/-- what is collected, by the source: `mix` from `s1` and `left` from `s2` collect 1, the other
moves 0.  It has no parameters; the result is a function on the moves of `two`. -/
def cms2 : Move sigS TSt → ℚ := fun m => match m.src, m.a with
  | .s1, .mix => 1
  | .s2, .left => 1
  | _, _ => 0

/-- the entry law of `two`: `s1` and `s2` with 1/2 each.  It has no parameters. -/
def entry2 : FinDist ℚ TSt := ⟨[(.s1, 1 / 2), (.s2, 1 / 2)]⟩

/-- the state policy of the other movers (there are none), the zero list.  It has no parameters. -/
def σ2 : StatePolicy sigS TSt ℚ := fun _ _ => FinDist.zero

/-- **the guarantee is 0, and every resolution that gives a policy at the draws has the value 1/2**.
It has no parameters. -/
theorem guar_not_attained :
    subGuar two entry2 (fun _ => Cs.p) (fun _ => 1) σ2 cms2 0 (fun _ => true) 0 = 0
    ∧ ∀ ρ : StatePolicy sigS TSt ℚ, (σ2.updateGroup (fun _ => true) ρ).IsPolicyAtDraws two →
      subValue two entry2 (fun _ => Cs.p) (fun _ => 1) (σ2.updateGroup (fun _ => true) ρ) cms2 0
        0 = 1 / 2 := by
  refine ⟨by decide +kernel, fun ρ hρ => ?_⟩
  have hc : (two.pre .s1).Charges (.choose, .y) := ⟨1, by simp [two, FinDist.pure], one_ne_zero⟩
  have hprob : (ρ .choose .y).IsProb := by
    have := hρ.prob .s1 (.choose, .y) hc (by decide)
    simpa [StatePolicy.updateGroup] using this
  have hloc := EventGameForm.Staged.linear_local two _ hρ.onMenu (fun m => (1 : ℚ) • cms2 m)
    (fun m => (1 : ℚ) * (0 : Move sigS TSt → ℚ) m) fun s => (0 : Cs → ℚ) ((fun _ => Cs.p) s)
  have hv : ∀ x : TSt, x = .s1 ∨ x = .s2 →
      (EventGameForm.Staged.linear two (σ2.updateGroup (fun _ => true) ρ)
        (fun m => (1 : ℚ) • cms2 m) (fun m => (1 : ℚ) * (0 : Move sigS TSt → ℚ) m)
          fun s => (0 : Cs → ℚ) ((fun _ => Cs.p) s)).value 0 x
        = (ρ .choose .y).expect fun a => cms2 ⟨x, .choose, .y, a, .z⟩ := by
    intro x hx
    rw [EventGameForm.Staged.value_eq two_wf.rank_lt hloc 0 x]
    rcases hx with rfl | rfl <;>
      simp [EventGameForm.Staged.step, EventGameForm.Staged.linear, two,
        EventGameForm.isTerminal, FinDist.pure, StatePolicy.updateGroup, FinDist.expect]
  have hsum : ((ρ .choose .y).expect fun a => cms2 ⟨.s1, .choose, .y, a, .z⟩)
      + ((ρ .choose .y).expect fun a => cms2 ⟨.s2, .choose, .y, a, .z⟩) = 1 := by
    rw [← FinDist.expect_add_fun]
    have : (fun a => cms2 ⟨.s1, .choose, .y, a, .z⟩ + cms2 ⟨.s2, .choose, .y, a, .z⟩)
        = fun _ => (1 : ℚ) := by
      funext a
      cases a <;> simp [cms2]
    rw [this, expect_const', hprob.2, smul_eq_mul, one_mul]
  unfold subValue
  simp only [entry2, FinDist.expect, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [hv .s1 (Or.inl rfl), hv .s2 (Or.inr rfl)]
  simp only [smul_eq_mul]
  linear_combination (1 / 2 : ℚ) * hsum

end RevisionExample

end SafeAgents
