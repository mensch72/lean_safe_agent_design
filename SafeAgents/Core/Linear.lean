import SafeAgents.Core.Dist.Meas

/-!
# The recursion on the rank and the linear solution operator: reference layer (choice L5)

* `rankRec F bot n` iterates a one-step operator `F : X → (X → β) → β` with fuel `n`.
* `rankFix rank F bot x := rankRec F bot (rank x + 1) x`.  If `F x v` reads `v` only at states of
  smaller rank (`RankLocal`), `rankFix` is the unique solution of `v x = F x v` (`rankFix_eq`,
  `rankFix_unique`).  `β` is arbitrary: scalars, vectors, sets of vectors, measures.
* `rankFix_rel` carries a relation through two recursions without any rank law; monotonicity,
  homogeneity and transfer of every instance follow from it.
* The linear solver `linSolve rank c k` is the instance `F x v = c x + Meas.expect (k x) v`, for a
  kernel `k : Kern K X X` of finitely supported functions, with values in a module over a
  semiring (C12, F10).  No subtraction and no order are used.  It is the reference; examples are
  evaluated by the table evaluator of `SafeAgents/Core/Eval.lean`.
* Exact lumping (`linSolve_lump`) and elimination (`elimination`, `elimKernel_trans`) are
  equations between solutions and between kernels.
-/

namespace SafeAgents

variable {X Y β : Type}

/-! ### The generic recursion on the rank (C28) -/

/-- iterate the one-step operator `F` with fuel `n`, starting from `bot`.  Mathematically, with
the operator `T v = (x ↦ F x v)` on functions `X → β`, `rankRec F bot n = Tⁿ bot`:
`rankRec F bot 0 = bot` and `rankRec F bot (n + 1) x = F x (rankRec F bot n)`.

* `X`: the states
* `β`: the values (scalars, vectors, sets of vectors, measures)
* `F`: the one-step operator: `F x v` is the new value at `x` given the old values `v`
* `bot`: the starting values

The result is a function of the fuel `n : ℕ` and the state `x : X`, with value in `β`. -/
def rankRec (F : X → (X → β) → β) (bot : X → β) : ℕ → X → β
  | 0, x => bot x
  | n + 1, x => F x (rankRec F bot n)

/-- `F x v` depends on `v` only at states of rank below the rank of `x`: the one-step operator
looks only into the strict past `{y | rank y < rank x}` (a well-founded backward induction).

* `X`: the states
* `β`: the values
* `rank`: the rank of each state (for example the number of steps left)
* `F`: the one-step operator

The result is the proposition: `v = v'` below the rank of `x` gives `F x v = F x v'`. -/
def RankLocal (rank : X → ℕ) (F : X → (X → β) → β) : Prop :=
  ∀ x v v', (∀ y, rank y < rank x → v y = v' y) → F x v = F x v'

/-- the solution by backward induction on the rank: `rankFix rank F bot x` is
`(T^(rank x + 1) bot)(x)`, enough steps for the induction to reach `x` from the states of rank
0; for a `RankLocal` operator it is the unique fixed point `v = T v` (`rankFix_eq`,
`rankFix_unique`), and `bot` does not matter.

* `X`: the states
* `β`: the values
* `rank`: the rank of each state
* `F`: the one-step operator
* `bot`: the starting values (irrelevant under `RankLocal`)
* `x`: the state

The result is the value at `x`, an element of `β`. -/
def rankFix (rank : X → ℕ) (F : X → (X → β) → β) (bot : X → β) (x : X) : β :=
  rankRec F bot (rank x + 1) x

/-- Under `RankLocal`, enough fuel gives the same value: the iterates agree at `x` once the fuel
exceeds the rank of `x`.

* `X`: the states
* `β`: the values
* `rank`: the rank of each state
* `F`: the one-step operator
* `h`: `F` is local for `rank`
* `bot`: the starting values
* `n`, `m`: two fuels above the rank of `x`
* `x`: the state

The result is: for all fuels `n`, `m` above `rank x`, `rankRec F bot n x = rankRec F bot m x`. -/
theorem rankRec_stable {rank : X → ℕ} {F : X → (X → β) → β} (h : RankLocal rank F)
    (bot : X → β) :
    ∀ n m x, rank x < n → rank x < m → rankRec F bot n x = rankRec F bot m x := by
  intro n
  induction n with
  | zero => intro m x hn; exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro m x hn hm
    cases m with
    | zero => exact absurd hm (Nat.not_lt_zero _)
    | succ m =>
      show F x (rankRec F bot n) = F x (rankRec F bot m)
      apply h
      intro y hy
      exact ih m y (by omega) (by omega)

/-- **Defining equation** of the recursion on the rank.

* `X`: the states
* `β`: the values
* `rank`: the rank of each state
* `F`: the one-step operator
* `h`: `F` is local for `rank`
* `bot`: the starting values
* `x`: the state

The result is `rankFix rank F bot x = F x (rankFix rank F bot)`. -/
theorem rankFix_eq {rank : X → ℕ} {F : X → (X → β) → β} (h : RankLocal rank F) (bot : X → β)
    (x : X) : rankFix rank F bot x = F x (rankFix rank F bot) := by
  show F x (rankRec F bot (rank x)) = _
  apply h
  intro y hy
  exact rankRec_stable h bot _ _ y hy (Nat.lt_succ_self _)

/-- **Uniqueness**: every solution of `v x = F x v` is the one computed by the recursion.

* `X`: the states
* `β`: the values
* `rank`: the rank of each state
* `F`: the one-step operator
* `h`: `F` is local for `rank`
* `bot`: the starting values
* `v`: a candidate solution
* `hv`: `v` solves `v x = F x v` at every state

The result is `v = rankFix rank F bot`. -/
theorem rankFix_unique {rank : X → ℕ} {F : X → (X → β) → β} (h : RankLocal rank F)
    (bot : X → β) (v : X → β) (hv : ∀ x, v x = F x v) : v = rankFix rank F bot := by
  funext x
  induction hn : rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [hv x, rankFix_eq h bot x]
    apply h
    intro y hy
    exact ih (rank y) (hn ▸ hy) y rfl

/-- a relation carried through two fuel recursions step by step.

* `X`: the states
* `β`, `γ`: the values of the first and of the second recursion
* `R`: the relation between values
* `F`, `F'`: the two one-step operators
* `bot`, `bot'`: the two starting values
* `hbot`: `R (bot x) (bot' x)` at every state
* `hF`: `F` and `F'` preserve `R`: related old values give related new values
* `n`: the fuel
* `x`: the state

The result is `R (rankRec F bot n x) (rankRec F' bot' n x)` for every fuel `n` and state `x`. -/
theorem rankRec_rel {γ : Type} (R : β → γ → Prop) {F : X → (X → β) → β}
    {F' : X → (X → γ) → γ} {bot : X → β} {bot' : X → γ} (hbot : ∀ x, R (bot x) (bot' x))
    (hF : ∀ x v v', (∀ y, R (v y) (v' y)) → R (F x v) (F' x v')) :
    ∀ n x, R (rankRec F bot n x) (rankRec F' bot' n x)
  | 0 => hbot
  | n + 1 => fun x => hF x _ _ (rankRec_rel R hbot hF n)

/-- **Relational induction**: a relation that the two one-step operators preserve holds between
the two solutions.  No rank law is needed.

* `X`: the states
* `β`, `γ`: the values of the first and of the second recursion
* `R`: the relation between values
* `rank`: the rank of each state (the same for both)
* `F`, `F'`: the two one-step operators
* `bot`, `bot'`: the two starting values
* `hbot`: `R (bot x) (bot' x)` at every state
* `hF`: `F` and `F'` preserve `R`: related old values give related new values
* `x`: the state

The result is `R (rankFix rank F bot x) (rankFix rank F' bot' x)`. -/
theorem rankFix_rel {γ : Type} (R : β → γ → Prop) (rank : X → ℕ) {F : X → (X → β) → β}
    {F' : X → (X → γ) → γ} {bot : X → β} {bot' : X → γ} (hbot : ∀ x, R (bot x) (bot' x))
    (hF : ∀ x v v', (∀ y, R (v y) (v' y)) → R (F x v) (F' x v')) (x : X) :
    R (rankFix rank F bot x) (rankFix rank F' bot' x) := by
  have key : ∀ n x, R (rankRec F bot n x) (rankRec F' bot' n x) := by
    intro n
    induction n with
    | zero => exact hbot
    | succ n ih => intro x; exact hF x _ _ ih
  exact key _ x

/-! ### The linear system `V = c + K V` -/

section Linear

variable {K V : Type} [Semiring K] [AddCommMonoid V] [Module K V]

/-- one step of the linear system: `c x + ∑ y, k x y • v y`, the affine operator
`T v = c + K v` read at `x`.

* `X`: the states
* `K`: the scalars, the weights of the kernel
* `V`: the values (a module over `K`)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `c`: the constant, the value collected at each state (for example a reward)
* `k`: the kernel, from each state to the weighted next states
* `x`: the state
* `v`: the values of the next states

The result is the new value at `x`, an element of `V`. -/
def linStep (c : X → V) (k : Kern K X X) (x : X) (v : X → V) : V := c x + Meas.expect (k x) v

/-- the rank law of a kernel: every transition of non-zero weight lowers the rank (C9), so the
system has no cycles and backward induction on the rank solves it.

* `X`: the states
* `K`: the scalars, the weights of the kernel
* `[Semiring K]`: the scalars form a semiring
* `rank`: the rank of each state
* `k`: the kernel

The result is the proposition `∀ x, ∀ y ∈ supp (k x), rank y < rank x`. -/
def RankDecreasing (rank : X → ℕ) (k : Kern K X X) : Prop :=
  ∀ x, ∀ y ∈ (k x).support, rank y < rank x

/-- Under the rank law the one-step operator of the linear system is local for the rank.

* `X`: the states
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `rank`: the rank of each state
* `k`: the kernel
* `h`: `k` lowers the rank
* `c`: the constant

The result is `RankLocal rank (linStep c k)`. -/
theorem linStep_local {rank : X → ℕ} {k : Kern K X X} (h : RankDecreasing rank k) (c : X → V) :
    RankLocal rank (linStep c k) := fun x _ _ hvv =>
  congrArg (c x + ·) (Meas.expect_congr fun y hy => hvv y (h x y hy))

/-- **The linear solution operator**: the solution of `V = c + K V` by backward induction on the
rank, with values in a module.  Mathematically `V = ∑ₙ Kⁿ c = (I − K)⁻¹ c`, a finite sum under the
rank law: the total of the constants collected along the paths, weighted by the kernel.

* `X`: the states
* `K`: the scalars, the weights of the kernel
* `V`: the values (a module over `K`)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `rank`: the rank of each state, the order of the backward induction
* `c`: the constant collected at each state
* `k`: the kernel from each state to the weighted next states

The result is the solution, a function from the states to `V`. -/
def linSolve (rank : X → ℕ) (c : X → V) (k : Kern K X X) : X → V :=
  rankFix rank (linStep c k) 0

/-- **Defining equation**: `V x = c x + ∑ y, k x y • V y`.

* `X`: the states
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `rank`: the rank of each state
* `k`: the kernel
* `h`: `k` lowers the rank
* `c`: the constant
* `x`: the state

The result is `linSolve rank c k x = c x + Meas.expect (k x) (linSolve rank c k)`. -/
theorem linSolve_eq {rank : X → ℕ} {k : Kern K X X} (h : RankDecreasing rank k) (c : X → V)
    (x : X) : linSolve rank c k x = c x + Meas.expect (k x) (linSolve rank c k) :=
  rankFix_eq (linStep_local h c) 0 x

/-- **Uniqueness** of the solution of `V = c + K V`.

* `X`: the states
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `rank`: the rank of each state
* `k`: the kernel
* `h`: `k` lowers the rank
* `c`: the constant
* `v`: a candidate solution
* `hv`: `v x = c x + ∑ y, k x y • v y` at every state

The result is `v = linSolve rank c k`. -/
theorem linSolve_unique {rank : X → ℕ} {k : Kern K X X} (h : RankDecreasing rank k)
    (c : X → V) (v : X → V) (hv : ∀ x, v x = c x + Meas.expect (k x) v) :
    v = linSolve rank c k :=
  rankFix_unique (linStep_local h c) 0 v hv

/-- the solution does not depend on the rank function.

* `X`: the states
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `rank`, `rank'`: two rank functions
* `k`: the kernel
* `h`, `h'`: `k` lowers both ranks
* `c`: the constant

The result is `linSolve rank c k = linSolve rank' c k`. -/
theorem linSolve_rank_irrel {rank rank' : X → ℕ} {k : Kern K X X} (h : RankDecreasing rank k)
    (h' : RankDecreasing rank' k) (c : X → V) : linSolve rank c k = linSolve rank' c k :=
  linSolve_unique h' c _ (linSolve_eq h c)

/-- at a state without outgoing weight the value is the constant (no rank law needed).

* `X`: the states
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `rank`: the rank of each state
* `k`: the kernel
* `c`: the constant
* `x`: the state
* `hx`: `k x = 0`, no transition leaves `x`

The result is `linSolve rank c k x = c x`. -/
theorem linSolve_of_zero {rank : X → ℕ} {k : Kern K X X} (c : X → V) (x : X) (hx : k x = 0) :
    linSolve rank c k x = c x := by
  show c x + Meas.expect (k x) _ = c x
  rw [hx, Meas.expect_zero, add_zero]

/-- the solution is additive in the constant.

* `X`: the states
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `rank`: the rank of each state
* `k`: the kernel
* `h`: `k` lowers the rank
* `c`, `c'`: the two constants

The result is `linSolve rank (c + c') k = linSolve rank c k + linSolve rank c' k`
(pointwise). -/
theorem linSolve_add {rank : X → ℕ} {k : Kern K X X} (h : RankDecreasing rank k) (c c' : X → V) :
    linSolve rank (fun x => c x + c' x) k
      = fun x => linSolve rank c k x + linSolve rank c' k x := by
  symm
  apply linSolve_unique h
  intro x
  rw [linSolve_eq h c x, linSolve_eq h c' x, Meas.expect_add_fun]
  abel

/-- the solution is homogeneous in the constant (no rank law needed).

* `X`: the states
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `S`: the factors that act on the values
* `[Monoid S]`, `[DistribMulAction S V]`: `S` acts on `V`, distributing over addition
* `[SMulCommClass S K V]`: the actions of `S` and of `K` on `V` commute
* `s`: the factor
* `rank`: the rank of each state
* `c`: the constant
* `k`: the kernel
* `x`: the state

The result is `linSolve rank (s • c) k x = s • linSolve rank c k x`. -/
theorem linSolve_smul {S : Type} [Monoid S] [DistribMulAction S V] [SMulCommClass S K V] (s : S)
    (rank : X → ℕ) (c : X → V) (k : Kern K X X) (x : X) :
    linSolve rank (fun x => s • c x) k x = s • linSolve rank c k x :=
  rankFix_rel (fun w v => w = s • v) rank (fun _ => (smul_zero s).symm)
    (fun x v v' hv => by rw [linStep, linStep, funext hv, Meas.expect_smul_fun, smul_add]) x

/-- **Exact lumping.**  If `p` pushes the kernel `k` forward to `k'` (an equation between
kernels) and `c = c' ∘ p`, the solution of the fine system is the solution of the coarse system
composed with `p`.

* `X`: the fine states
* `Y`: the coarse states (the lumps)
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `p`: the map from each fine state to its lump
* `rank`, `rank'`: the ranks of the fine and of the coarse states
* `k`, `k'`: the fine and the coarse kernel
* `hk`, `hk'`: `k` lowers `rank`, `k'` lowers `rank'`
* `c'`: the constant on the lumps
* `hp`: the image of `k x` under `p` is `k' (p x)` for every fine state `x`

The result is `linSolve rank (c' ∘ p) k = linSolve rank' c' k' ∘ p`. -/
theorem linSolve_lump (p : X → Y) {rank : X → ℕ} {rank' : Y → ℕ} {k : Kern K X X}
    {k' : Kern K Y Y} (hk : RankDecreasing rank k) (hk' : RankDecreasing rank' k') (c' : Y → V)
    (hp : ∀ x, Meas.map p (k x) = k' (p x)) :
    linSolve rank (c' ∘ p) k = linSolve rank' c' k' ∘ p := by
  refine (linSolve_unique hk _ _ fun x => ?_).symm
  rw [Function.comp_apply, linSolve_eq hk' c' (p x), ← hp x, Meas.expect_map]
  rfl

end Linear

/-! ### Monotonicity (the only place where an order is needed) -/

/-- the solution is monotone in the constant when the kernel has non-negative weights; values in
an ordered module; no rank law needed.

* `X`: the states
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[PartialOrder K]`: the scalars, ordered
* `[AddCommMonoid V]`, `[PartialOrder V]`, `[IsOrderedAddMonoid V]`: the values, an ordered
  additive monoid
* `[Module K V]`: `V` is a module over `K`
* `[PosSMulMono K V]`: a non-negative weight preserves the order of values
* `rank`: the rank of each state
* `k`: the kernel
* `hk`: every `k x` has non-negative weights
* `c`, `c'`: the smaller and the larger constant
* `hc`: `c x ≤ c' x` at every state
* `x`: the state

The result is `linSolve rank c k x ≤ linSolve rank c' k x`. -/
theorem linSolve_mono {K V : Type} [Semiring K] [PartialOrder K] [AddCommMonoid V]
    [PartialOrder V] [IsOrderedAddMonoid V] [Module K V] [PosSMulMono K V] (rank : X → ℕ)
    (k : Kern K X X) (hk : ∀ x, Meas.NonNeg (k x)) (c c' : X → V) (hc : ∀ x, c x ≤ c' x) (x : X) :
    linSolve rank c k x ≤ linSolve rank c' k x :=
  rankFix_rel (· ≤ ·) rank (fun _ => le_rfl)
    (fun x _ _ hv => add_le_add (hc x) (Meas.expect_mono (hk x) fun a _ => hv a)) x

/-- non-negative constants and kernel weights give a non-negative solution.

* `X`: the states
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[PartialOrder K]`: the scalars, ordered
* `[AddCommMonoid V]`, `[PartialOrder V]`, `[IsOrderedAddMonoid V]`: the values, an ordered
  additive monoid
* `[Module K V]`: `V` is a module over `K`
* `[PosSMulMono K V]`: a non-negative weight preserves the order of values
* `rank`: the rank of each state
* `k`: the kernel
* `hk`: every `k x` has non-negative weights
* `c`: the constant
* `hc`: `0 ≤ c x` at every state
* `x`: the state

The result is `0 ≤ linSolve rank c k x`. -/
theorem linSolve_nonneg {K V : Type} [Semiring K] [PartialOrder K] [AddCommMonoid V]
    [PartialOrder V] [IsOrderedAddMonoid V] [Module K V] [PosSMulMono K V] (rank : X → ℕ)
    (k : Kern K X X) (hk : ∀ x, Meas.NonNeg (k x)) (c : X → V) (hc : ∀ x, 0 ≤ c x) (x : X) :
    0 ≤ linSolve rank c k x :=
  rankFix_rel (fun (v _ : V) => 0 ≤ v) rank (F' := linStep c k) (bot' := 0) (fun _ => le_rfl)
    (fun x _ _ hv => add_nonneg (hc x) (Meas.expect_nonneg (hk x) fun a _ => hv a)) x

/-- with non-negative constants, the solution is monotone in the kernel (pointwise order of
weights); no rank law needed.

* `X`: the states
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[PartialOrder K]`: the scalars, ordered
* `[AddCommMonoid V]`, `[PartialOrder V]`, `[IsOrderedAddMonoid V]`: the values, an ordered
  additive monoid
* `[Module K V]`: `V` is a module over `K`
* `[PosSMulMono K V]`: a non-negative weight preserves the order of values
* `[SMulPosMono K V]`: a non-negative value preserves the order of weights
* `rank`: the rank of each state
* `k`, `k'`: the smaller and the larger kernel
* `hk`: every `k x` has non-negative weights
* `hkk`: `k x ≤ k' x`, weight by weight, at every state
* `c`: the constant
* `hc`: `0 ≤ c x` at every state
* `x`: the state

The result is `linSolve rank c k x ≤ linSolve rank c k' x`. -/
theorem linSolve_mono_kernel {K V : Type} [Semiring K] [PartialOrder K] [AddCommMonoid V]
    [PartialOrder V] [IsOrderedAddMonoid V] [Module K V] [PosSMulMono K V] [SMulPosMono K V]
    (rank : X → ℕ) (k k' : Kern K X X) (hk : ∀ x, Meas.NonNeg (k x)) (hkk : ∀ x, k x ≤ k' x)
    (c : X → V) (hc : ∀ x, 0 ≤ c x) (x : X) :
    linSolve rank c k x ≤ linSolve rank c k' x :=
  (rankFix_rel (fun (v v' : V) => 0 ≤ v ∧ v ≤ v') rank (fun _ => ⟨le_rfl, le_rfl⟩)
    (fun x _ _ hv =>
      ⟨add_nonneg (hc x) (Meas.expect_nonneg (hk x) fun a _ => (hv a).1),
        add_le_add le_rfl ((Meas.expect_mono (hk x) fun a _ => (hv a).2).trans
          (Meas.expect_mono_measure (hkk x) fun a => (hv a).1.trans (hv a).2))⟩) x).2

/-! ### Aggregation with weights (task 1.6)

Cells are the fibres of `p : X → Y`, with weights `μ s` (a measure, usually supported on the cell
`s` with mass one).  The kernel is *unresolvable* if from every state the mass landing in a cell is
spread over the cell by its weights.  Then the weighted cell averages of the solution solve the
aggregated system of cell averages (the trajectory-power note's Lemma 14), and an aggregated
system built from a smaller unresolvable kernel bounds the averages from below (the step of its
Proposition 20 that does not depend on the form of the kernel). -/

section Aggregation

variable {K V : Type} [Semiring K] [AddCommMonoid V] [Module K V]

/-- the kernel spreads the mass that lands in a cell over the cell by the cell's weights:
`k x = (p_* k x) >>= μ`, so `k x` is determined by the mass it sends to each cell.

* `X`: the states
* `Y`: the cells
* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring
* `p`: the map from each state to its cell
* `μ`: the weights of each cell, a measure on the states (usually on the cell, of mass one)
* `k`: the kernel

The result is the proposition `∀ x, k x = Meas.bind (Meas.map p (k x)) μ`. -/
def Unresolvable (p : X → Y) (μ : Y → Meas K X) (k : Kern K X X) : Prop :=
  ∀ x, k x = Meas.bind (Meas.map p (k x)) μ

/-- the aggregated constant: the weighted cell averages, `s ↦ E_{μ s}[c]`.

* `X`: the states
* `Y`: the cells
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `μ`: the weights of each cell
* `c`: the constant on the states
* `s`: the cell

The result is the weighted average of `c` over the cell `s`, an element of `V`. -/
def aggConst (μ : Y → Meas K X) (c : X → V) (s : Y) : V := Meas.expect (μ s) c

/-- the aggregated kernel: the weighted cell averages of the mass sent to each cell, the kernel
`s ↦ μ s >>= (x ↦ p_* k x)` on the cells.

* `X`: the states
* `Y`: the cells
* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring
* `p`: the map from each state to its cell
* `μ`: the weights of each cell
* `k`: the kernel on the states

The result is a kernel on the cells. -/
noncomputable def aggKernel (p : X → Y) (μ : Y → Meas K X) (k : Kern K X X) : Kern K Y Y :=
  fun s => Meas.bind (μ s) fun x => Meas.map p (k x)

/-- **the cell averages solve the aggregated system** (no rank law on cells needed).

* `X`: the states
* `Y`: the cells
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `p`: the map from each state to its cell
* `μ`: the weights of each cell
* `k`: the kernel on the states
* `hU`: `k` is unresolvable for `p` and `μ`
* `rank`: the rank of each state
* `hk`: `k` lowers the rank
* `c`: the constant on the states
* `s`: the cell

The result is: the average `E_{μ s}[V]` of the solution equals `aggConst μ c s` plus the
expectation under `aggKernel p μ k s` of the averages. -/
theorem aggregation_step (p : X → Y) (μ : Y → Meas K X) {k : Kern K X X}
    (hU : Unresolvable p μ k) {rank : X → ℕ} (hk : RankDecreasing rank k) (c : X → V) (s : Y) :
    Meas.expect (μ s) (linSolve rank c k)
      = aggConst μ c s
        + Meas.expect (aggKernel p μ k s) fun s' => Meas.expect (μ s') (linSolve rank c k) := by
  conv_lhs => rw [show linSolve rank c k = fun x => c x + Meas.expect (k x) (linSolve rank c k)
    from funext (linSolve_eq hk c)]
  rw [Meas.expect_add_fun, aggConst, aggKernel, Meas.expect_bind]
  congr 1
  refine Meas.expect_congr fun x _ => ?_
  rw [Meas.expect_map]
  conv_lhs => rw [hU x]
  rw [Meas.expect_bind, Meas.expect_map]

/-- **Aggregation** (Lemma 14 of the trajectory-power note): where the aggregated kernel obeys a
rank law on cells, the cell averages of the solution are the solution of the aggregated system.

* `X`: the states
* `Y`: the cells
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `p`: the map from each state to its cell
* `μ`: the weights of each cell
* `k`: the kernel on the states
* `hU`: `k` is unresolvable for `p` and `μ`
* `rank`: the rank of each state
* `hk`: `k` lowers the rank
* `rank'`: the rank of each cell
* `hagg`: the aggregated kernel lowers `rank'`
* `c`: the constant on the states

The result is `(s ↦ E_{μ s}[linSolve rank c k]) = linSolve rank' (aggConst μ c) (aggKernel p μ k)`.
-/
theorem aggregation (p : X → Y) (μ : Y → Meas K X) {k : Kern K X X} (hU : Unresolvable p μ k)
    {rank : X → ℕ} (hk : RankDecreasing rank k) {rank' : Y → ℕ}
    (hagg : RankDecreasing rank' (aggKernel p μ k)) (c : X → V) :
    (fun s => Meas.expect (μ s) (linSolve rank c k))
      = linSolve rank' (aggConst μ c) (aggKernel p μ k) :=
  linSolve_unique hagg _ _ (aggregation_step p μ hU hk c)

/-- **one-sided bound of aggregation**: if a smaller kernel `kl ≤ k` is unresolvable, its
aggregated system bounds the cell averages of the solution of `k` from below (non-negative
constants and weights).

* `X`: the states
* `Y`: the cells
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[PartialOrder K]`: the scalars, ordered
* `[AddCommMonoid V]`, `[PartialOrder V]`, `[IsOrderedAddMonoid V]`: the values, an ordered
  additive monoid
* `[Module K V]`: `V` is a module over `K`
* `[PosSMulMono K V]`: a non-negative weight preserves the order of values
* `[SMulPosMono K V]`: a non-negative value preserves the order of weights
* `p`: the map from each state to its cell
* `μ`: the weights of each cell
* `hμ`: every `μ s` has non-negative weights
* `k`: the kernel on the states
* `kl`: the smaller kernel
* `rank`: the rank of each state
* `hkl`: `kl` lowers the rank
* `hn`: every `kl x` has non-negative weights
* `hle`: `kl x ≤ k x`, weight by weight, at every state
* `hU`: `kl` is unresolvable for `p` and `μ`
* `rank'`: the rank of each cell
* `hagg`: the aggregated kernel of `kl` lowers `rank'`
* `c`: the constant on the states
* `hc`: `0 ≤ c x` at every state
* `s`: the cell

The result is that the aggregated solution of `kl` at `s` is at most `E_{μ s}[linSolve rank c k]`.
-/
theorem aggregation_le {K V : Type} [Semiring K] [PartialOrder K] [AddCommMonoid V]
    [PartialOrder V] [IsOrderedAddMonoid V] [Module K V] [PosSMulMono K V] [SMulPosMono K V]
    (p : X → Y) (μ : Y → Meas K X) (hμ : ∀ s, Meas.NonNeg (μ s)) {k kl : Kern K X X}
    {rank : X → ℕ} (hkl : RankDecreasing rank kl) (hn : ∀ x, Meas.NonNeg (kl x))
    (hle : ∀ x, kl x ≤ k x) (hU : Unresolvable p μ kl) {rank' : Y → ℕ}
    (hagg : RankDecreasing rank' (aggKernel p μ kl)) (c : X → V) (hc : ∀ x, 0 ≤ c x) (s : Y) :
    linSolve rank' (aggConst μ c) (aggKernel p μ kl) s ≤ Meas.expect (μ s) (linSolve rank c k) := by
  rw [← aggregation p μ hU hkl hagg c]
  exact Meas.expect_mono (hμ s) fun x _ => linSolve_mono_kernel rank kl k hn hle c hc x

end Aggregation

/-! ### The event cut (task 1.10)

`cutSolve c k u n` is the model cut after `n` events, with continuation values `u`:
`n + 1` steps of the linear system from `u`.  Its error is exactly `K^(n+1) (V − u)`; for counts
(`u = 0`) this is `V − V_n = K^(n+1) V`.  Bounded metrics: rows of mass at most `q` give the
geometric bound `q^(n+1) · R`.  Counts: a vector `u ≥ c` with `K u ≤ θ u`, `0 ≤ θ < 1`, bounds the
tail by `θ^(N+1) u / (1 − θ)`; no intensities are needed. -/

section Cut

/-- the `n`-th power of a kernel applied to a function: `Kⁿ v`, with `(K v)(x) = ∑_y k x y • v y`.

* `X`: the states
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `k`: the kernel
* `n`: the power, the number of steps
* `v`: the function on the states that is carried back

The result is the function `Kⁿ v` on the states. -/
def kPow {K V : Type} [Semiring K] [AddCommMonoid V] [Module K V] (k : Kern K X X) (n : ℕ)
    (v : X → V) : X → V :=
  rankRec (fun x w => Meas.expect (k x) w) v n

/-- the model cut after `n` events, with continuation values `u`: `n + 1` steps of the linear
system from `u`, that is `∑_{i ≤ n} Kⁱ c + K^(n+1) u`.

* `X`: the states
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `c`: the constant collected at each state
* `k`: the kernel
* `u`: the continuation values, used after the cut
* `n`: the number of events before the cut

The result is the cut value, a function from the states to `V`. -/
def cutSolve {K V : Type} [Semiring K] [AddCommMonoid V] [Module K V] (c : X → V)
    (k : Kern K X X) (u : X → V) (n : ℕ) : X → V :=
  rankRec (linStep c k) u (n + 1)

/-- Fuel adds up: `j` steps from `bot`, then `i` more, are `i + j` steps from `bot`.

* `X`: the states
* `β`: the values
* `F`: the one-step operator
* `bot`: the starting values
* `j`: the first number of steps
* `i`: the second number of steps

The result is `rankRec F (rankRec F bot j) i = rankRec F bot (i + j)` for every `i`. -/
theorem rankRec_add {F : X → (X → β) → β} (bot : X → β) (j : ℕ) :
    ∀ i, rankRec F (rankRec F bot j) i = rankRec F bot (i + j)
  | 0 => by simp [rankRec]
  | i + 1 => by
    funext x
    rw [Nat.add_right_comm]
    simp only [rankRec, rankRec_add bot j i]

/-- a fixed point is kept by every number of steps.

* `X`: the states
* `β`: the values
* `F`: the one-step operator
* `v`: the fixed point
* `hv`: `v x = F x v` at every state
* `n`: the number of steps

The result is `rankRec F v n = v` for every `n`. -/
theorem rankRec_fixed {F : X → (X → β) → β} {v : X → β} (hv : ∀ x, v x = F x v) :
    ∀ n, rankRec F v n = v
  | 0 => rfl
  | n + 1 => by
    funext x
    simp only [rankRec, rankRec_fixed hv n]
    exact (hv x).symm

section Ring

variable {K V : Type} [Ring K] [AddCommGroup V] [Module K V]

/-- Expectation is subtractive in the integrand (over a ring).

* `X`: the outcomes
* `K`: the scalars, a ring
* `V`: the values, an additive group
* `[Ring K]`, `[AddCommGroup V]`, `[Module K V]`: `V` is a module over the ring `K`
* `d`: the finite measure
* `f`, `g`: the two integrands

The result is `E_d[f − g] = E_d[f] − E_d[g]`. -/
theorem expect_sub_fun (d : Meas K X) (f g : X → V) :
    Meas.expect d (fun a => f a - g a) = Meas.expect d f - Meas.expect d g := by
  rw [eq_sub_iff_add_eq, ← Meas.expect_add_fun]
  simp

/-- the difference of two runs of the linear system is the kernel power on the difference of
their starts.

* `X`: the states
* `K`: the scalars, a ring
* `V`: the values, an additive group
* `[Ring K]`, `[AddCommGroup V]`, `[Module K V]`: `V` is a module over the ring `K`
* `c`: the constant
* `k`: the kernel
* `v`, `w`: the two starting values
* `n`: the number of steps
* `x`: the state

The result is: after `n` steps, the difference at `x` is `kPow k n (v − w) x`. -/
theorem rankRec_linStep_sub (c : X → V) (k : Kern K X X) (v w : X → V) :
    ∀ n x, rankRec (linStep c k) v n x - rankRec (linStep c k) w n x
      = kPow k n (fun y => v y - w y) x
  | 0, _ => rfl
  | n + 1, x => by
    simp only [rankRec, linStep, kPow] at *
    rw [add_sub_add_left_eq_sub, ← expect_sub_fun]
    congr 1
    funext y
    exact rankRec_linStep_sub c k v w n y

/-- **the error of the event cut**, exactly: `V − cut = K^(n+1) (V − u)` for every fixed point
`V`; for counts (`u = 0`) this is `V − V_n = K^(n+1) V`.

* `X`: the states
* `K`: the scalars, a ring
* `V`: the values, an additive group
* `[Ring K]`, `[AddCommGroup V]`, `[Module K V]`: `V` is a module over the ring `K`
* `c`: the constant
* `k`: the kernel
* `v`: a solution of the full system
* `hv`: `v x = c x + ∑ y, k x y • v y` at every state
* `u`: the continuation values
* `n`: the number of events before the cut
* `x`: the state

The result is `v x - cutSolve c k u n x = kPow k (n + 1) (v − u) x`. -/
theorem cutSolve_error (c : X → V) (k : Kern K X X) {v : X → V}
    (hv : ∀ x, v x = c x + Meas.expect (k x) v) (u : X → V) (n : ℕ) (x : X) :
    v x - cutSolve c k u n x = kPow k (n + 1) (fun y => v y - u y) x := by
  conv_lhs => rw [← rankRec_fixed (F := linStep c k) hv (n + 1)]
  exact rankRec_linStep_sub c k v u (n + 1) x

end Ring

section Order

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The expectation of a constant is the total mass times the constant.

* `X`: the outcomes
* `K`: the scalars
* `[Field K]`: the scalars form a field (the order of the section is omitted)
* `d`: the finite measure
* `r`: the constant

The result is `E_d[r] = mass d * r`. -/
theorem expect_const (d : Meas K X) (r : K) : Meas.expect d (fun _ => r) = Meas.mass d * r := by
  simp [Meas.expect, Meas.mass, Finsupp.sum, Finset.sum_mul, smul_eq_mul]

/-- A bounded integrand has an expectation bounded by the mass times the bound.

* `X`: the outcomes
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a linearly ordered field
* `d`: the finite measure
* `hd`: `d` has non-negative weights
* `f`: the integrand
* `R`: the bound
* `hf`: `|f a| ≤ R` at every outcome

The result is `|E_d[f]| ≤ mass d * R`. -/
theorem abs_expect_le {d : Meas K X} (hd : Meas.NonNeg d) {f : X → K} {R : K}
    (hf : ∀ a, |f a| ≤ R) : |Meas.expect d f| ≤ Meas.mass d * R := by
  rw [abs_le]
  constructor
  · rw [← mul_neg, ← expect_const]
    exact Meas.expect_mono hd fun a _ => (neg_le_of_abs_le (hf a))
  · rw [← expect_const]
    exact Meas.expect_mono hd fun a _ => (le_abs_self _).trans (hf a)

/-- powers of a kernel whose rows have mass at most `q` shrink bounded functions geometrically.

* `X`: the states
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a linearly ordered field
* `k`: the kernel
* `hk`: every `k x` has non-negative weights
* `q`: the bound on the mass of the rows
* `hq0`: `0 ≤ q`
* `hq`: `mass (k x) ≤ q` at every state
* `f`: the function carried back
* `R`: the bound on `f`
* `hf`: `|f a| ≤ R` at every state
* `n`: the power
* `x`: the state

The result is `|kPow k n f x| ≤ q ^ n * R` for every `n` and `x`. -/
theorem abs_kPow_le {k : Kern K X X} (hk : ∀ x, Meas.NonNeg (k x)) {q : K} (hq0 : 0 ≤ q)
    (hq : ∀ x, Meas.mass (k x) ≤ q) {f : X → K} {R : K} (hf : ∀ a, |f a| ≤ R) :
    ∀ n x, |kPow k n f x| ≤ q ^ n * R
  | 0, x => by simpa [kPow, rankRec] using hf x
  | n + 1, x => by
    have hR : 0 ≤ R := (abs_nonneg _).trans (hf x)
    have ih := abs_kPow_le hk hq0 hq hf n
    calc |kPow k (n + 1) f x| = |Meas.expect (k x) (kPow k n f)| := rfl
      _ ≤ Meas.mass (k x) * (q ^ n * R) := abs_expect_le (hk x) ih
      _ ≤ q * (q ^ n * R) := mul_le_mul_of_nonneg_right (hq x) (mul_nonneg (pow_nonneg hq0 n) hR)
      _ = q ^ (n + 1) * R := by ring

/-- **the geometric bound of the event cut** for bounded metrics: if every row has mass at most
`q` (the largest probability that another event comes before the end) and the continuation
values differ from the values by at most `R` (e.g. both lie in a range of width `R`), the cut
after `n` events is off by at most `q^(n+1) · R`.

* `X`: the states
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a linearly ordered field
* `k`: the kernel
* `hk`: every `k x` has non-negative weights
* `q`: the bound on the mass of the rows
* `hq0`: `0 ≤ q`
* `hq`: `mass (k x) ≤ q` at every state
* `c`: the constant
* `v`: a solution of the full system
* `hv`: `v x = c x + E_{k x}[v]` at every state
* `u`: the continuation values
* `R`: the bound on `v − u`
* `hR`: `|v y - u y| ≤ R` at every state
* `n`: the number of events before the cut
* `x`: the state

The result is `|v x - cutSolve c k u n x| ≤ q ^ (n + 1) * R`. -/
theorem cutSolve_abs_error {k : Kern K X X} (hk : ∀ x, Meas.NonNeg (k x)) {q : K} (hq0 : 0 ≤ q)
    (hq : ∀ x, Meas.mass (k x) ≤ q) (c : X → K) {v : X → K}
    (hv : ∀ x, v x = c x + Meas.expect (k x) v) (u : X → K) {R : K} (hR : ∀ y, |v y - u y| ≤ R)
    (n : ℕ) (x : X) : |v x - cutSolve c k u n x| ≤ q ^ (n + 1) * R := by
  rw [cutSolve_error c k hv u n x]
  exact abs_kPow_le hk hq0 hq hR (n + 1) x

/-- the same for values and continuation values in a range `[lo, hi]`.

* `X`: the states
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a linearly ordered field
* `k`: the kernel
* `hk`: every `k x` has non-negative weights
* `q`: the bound on the mass of the rows
* `hq0`: `0 ≤ q`
* `hq`: `mass (k x) ≤ q` at every state
* `c`: the constant
* `v`: a solution of the full system
* `hv`: `v x = c x + E_{k x}[v]` at every state
* `u`: the continuation values
* `lo`, `hi`: the ends of the range
* `hvr`: `lo ≤ v y ≤ hi` at every state
* `hur`: `lo ≤ u y ≤ hi` at every state
* `n`: the number of events before the cut
* `x`: the state

The result is `|v x - cutSolve c k u n x| ≤ q ^ (n + 1) * (hi - lo)`. -/
theorem cutSolve_abs_error_range {k : Kern K X X} (hk : ∀ x, Meas.NonNeg (k x)) {q : K}
    (hq0 : 0 ≤ q) (hq : ∀ x, Meas.mass (k x) ≤ q) (c : X → K) {v : X → K}
    (hv : ∀ x, v x = c x + Meas.expect (k x) v) (u : X → K) {lo hi : K}
    (hvr : ∀ y, lo ≤ v y ∧ v y ≤ hi) (hur : ∀ y, lo ≤ u y ∧ u y ≤ hi) (n : ℕ) (x : X) :
    |v x - cutSolve c k u n x| ≤ q ^ (n + 1) * (hi - lo) :=
  cutSolve_abs_error hk hq0 hq c hv u (fun y => abs_sub_le_iff.2
    ⟨by linarith [(hvr y).2, (hur y).1], by linarith [(hvr y).1, (hur y).2]⟩) n x

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A constant factor comes out of the expectation.

* `X`: the outcomes
* `K`: the scalars
* `[Field K]`: the scalars form a field (the order of the section is omitted)
* `d`: the finite measure
* `a`: the factor
* `f`: the integrand

The result is `E_d[a * f] = a * E_d[f]`. -/
theorem expect_mul_left (d : Meas K X) (a : K) (f : X → K) :
    Meas.expect d (fun y => a * f y) = a * Meas.expect d f := by
  simp [Meas.expect, Finsupp.sum, Finset.mul_sum, smul_eq_mul, mul_left_comm]

/-- powers of a kernel with `K u ≤ θ u` keep functions below `a · u` below `θ^n · a · u`.

* `X`: the states
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a linearly ordered field
* `k`: the kernel
* `hk`: every `k x` has non-negative weights
* `u`: the drift vector
* `θ`: the drift factor
* `hθ0`: `0 ≤ θ`
* `hu`: `E_{k x}[u] ≤ θ * u x` at every state
* `w`: the function carried back
* `a`: the factor of the bound on `w`
* `ha`: `0 ≤ a`
* `hw`: `w y ≤ a * u y` at every state
* `n`: the power
* `x`: the state

The result is `kPow k n w x ≤ θ ^ n * a * u x` for every `n` and `x`. -/
theorem kPow_le_of_drift {k : Kern K X X} (hk : ∀ x, Meas.NonNeg (k x)) {u : X → K} {θ : K}
    (hθ0 : 0 ≤ θ) (hu : ∀ x, Meas.expect (k x) u ≤ θ * u x) {w : X → K} {a : K} (ha : 0 ≤ a)
    (hw : ∀ y, w y ≤ a * u y) : ∀ n x, kPow k n w x ≤ θ ^ n * a * u x
  | 0, x => by simpa [kPow, rankRec] using hw x
  | n + 1, x => by
    have ih := kPow_le_of_drift hk hθ0 hu ha hw n
    calc kPow k (n + 1) w x = Meas.expect (k x) (kPow k n w) := rfl
      _ ≤ Meas.expect (k x) fun y => θ ^ n * a * u y := Meas.expect_mono (hk x) fun y _ => ih y
      _ = θ ^ n * a * Meas.expect (k x) u := expect_mul_left _ _ _
      _ ≤ θ ^ n * a * (θ * u x) :=
        mul_le_mul_of_nonneg_left (hu x) (mul_nonneg (pow_nonneg hθ0 n) ha)
      _ = θ ^ (n + 1) * a * u x := by ring

/-- every cut of a count with a drift vector `u ≥ c`, `K u ≤ θ u`, stays below `u / (1 − θ)`.

* `X`: the states
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a linearly ordered field
* `k`: the kernel
* `hk`: every `k x` has non-negative weights
* `c`: the constant (the count per event)
* `u`: the drift vector
* `hcu`: `c x ≤ u x` at every state
* `hu0`: `0 ≤ u x` at every state
* `θ`: the drift factor
* `hθ0`, `hθ1`: `0 ≤ θ < 1`
* `hu`: `E_{k x}[u] ≤ θ * u x` at every state
* `j`: the number of steps, from the values 0
* `x`: the state

The result is `rankRec (linStep c k) 0 j x ≤ (1 - θ)⁻¹ * u x` for every `j` and `x`. -/
theorem cutSolve_le_of_drift {k : Kern K X X} (hk : ∀ x, Meas.NonNeg (k x)) {c u : X → K}
    (hcu : ∀ x, c x ≤ u x) (hu0 : ∀ x, 0 ≤ u x) {θ : K} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hu : ∀ x, Meas.expect (k x) u ≤ θ * u x) :
    ∀ j x, rankRec (linStep c k) 0 j x ≤ (1 - θ)⁻¹ * u x
  | 0, x => mul_nonneg (inv_nonneg.2 (by linarith)) (hu0 x)
  | j + 1, x => by
    have ih := cutSolve_le_of_drift hk hcu hu0 hθ0 hθ1 hu j
    have h1 : 0 < 1 - θ := by linarith
    calc rankRec (linStep c k) 0 (j + 1) x
          = c x + Meas.expect (k x) (rankRec (linStep c k) 0 j) := rfl
      _ ≤ u x + Meas.expect (k x) fun y => (1 - θ)⁻¹ * u y :=
          add_le_add (hcu x) (Meas.expect_mono (hk x) fun y _ => ih y)
      _ = u x + (1 - θ)⁻¹ * Meas.expect (k x) u := by rw [expect_mul_left]
      _ ≤ u x + (1 - θ)⁻¹ * (θ * u x) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (hu x) (inv_nonneg.2 h1.le))
      _ = (1 - θ)⁻¹ * u x := by field_simp; ring

/-- **the tail bound of the event cut for counts**: with a drift vector `u ≥ c`, `u ≥ 0`,
`K u ≤ θ u` and `0 ≤ θ < 1`, the counts cut after `N` and after `M ≥ N` events differ by at most
`θ^(N+1) · u / (1 − θ)`.

* `X`: the states
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a linearly ordered field
* `k`: the kernel
* `hk`: every `k x` has non-negative weights
* `c`: the constant (the count per event)
* `u`: the drift vector
* `hcu`: `c x ≤ u x` at every state
* `hu0`: `0 ≤ u x` at every state
* `θ`: the drift factor
* `hθ0`, `hθ1`: `0 ≤ θ < 1`
* `hu`: `E_{k x}[u] ≤ θ * u x` at every state
* `N`, `M`: the two numbers of events
* `hNM`: `N ≤ M`
* `x`: the state

The result is `cutSolve c k 0 M x - cutSolve c k 0 N x ≤ θ ^ (N + 1) * u x / (1 - θ)`. -/
theorem cutSolve_tail_le {k : Kern K X X} (hk : ∀ x, Meas.NonNeg (k x)) {c u : X → K}
    (hcu : ∀ x, c x ≤ u x) (hu0 : ∀ x, 0 ≤ u x) {θ : K} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hu : ∀ x, Meas.expect (k x) u ≤ θ * u x) {N M : ℕ} (hNM : N ≤ M) (x : X) :
    cutSolve c k 0 M x - cutSolve c k 0 N x ≤ θ ^ (N + 1) * u x / (1 - θ) := by
  have hM : cutSolve c k 0 M = rankRec (linStep c k) (rankRec (linStep c k) 0 (M - N)) (N + 1) := by
    rw [cutSolve, rankRec_add]
    congr 1
    omega
  rw [hM, cutSolve, rankRec_linStep_sub]
  have h1 : 0 < 1 - θ := by linarith
  calc kPow k (N + 1) (fun y => rankRec (linStep c k) 0 (M - N) y - (0 : X → K) y) x
      ≤ θ ^ (N + 1) * (1 - θ)⁻¹ * u x :=
        kPow_le_of_drift hk hθ0 hu (inv_nonneg.2 h1.le)
          (fun y => by simpa using cutSolve_le_of_drift hk hcu hu0 hθ0 hθ1 hu (M - N) y) _ x
    _ = θ ^ (N + 1) * u x / (1 - θ) := by field_simp

end Order

/-- the kernel powers commute with a change of scalars.

* `X`: the states
* `K`, `L`: the old and the new scalars
* `[Semiring K]`, `[Semiring L]`: both scalar types are semirings
* `φ`: the ring homomorphism from `K` to `L`
* `k`: the kernel with weights in `K`
* `v`: the function carried back, with values in `K`
* `n`: the power
* `x`: the state

The result is `kPow (φ_* k) n (φ ∘ v) x = φ (kPow k n v x)`
(`φ_* k` is `fun x => Meas.mapK φ (k x)`). -/
theorem kPow_mapK {K L : Type} [Semiring K] [Semiring L] (φ : K →+* L) (k : Kern K X X)
    (v : X → K) (n : ℕ) (x : X) :
    kPow (fun x => Meas.mapK φ (k x)) n (fun y => φ (v y)) x = φ (kPow k n v x) :=
  (rankRec_rel (fun a b => φ a = b) (fun _ => rfl) (fun x v v' hv => by
    rw [← funext hv]; exact (Meas.expect_mapK_scalar φ (k x) v).symm) n x).symm

/-- the event cut commutes with a change of scalars.

* `X`: the states
* `K`, `L`: the old and the new scalars
* `[Semiring K]`, `[Semiring L]`: both scalar types are semirings
* `φ`: the ring homomorphism from `K` to `L`
* `c`: the constant, in `K`
* `k`: the kernel with weights in `K`
* `u`: the continuation values, in `K`
* `n`: the number of events before the cut
* `x`: the state

The result is `cutSolve (φ ∘ c) (φ_* k) (φ ∘ u) n x = φ (cutSolve c k u n x)`
(`φ_* k` is `fun x => Meas.mapK φ (k x)`). -/
theorem cutSolve_mapK {K L : Type} [Semiring K] [Semiring L] (φ : K →+* L) (c : X → K)
    (k : Kern K X X) (u : X → K) (n : ℕ) (x : X) :
    cutSolve (fun y => φ (c y)) (fun x => Meas.mapK φ (k x)) (fun y => φ (u y)) n x
      = φ (cutSolve c k u n x) :=
  (rankRec_rel (fun a b => φ a = b) (fun _ => rfl) (fun x v v' hv => by
    rw [← funext hv, linStep, linStep, map_add, Meas.expect_mapK_scalar]) (n + 1) x).symm

end Cut

/-! ### Transfer along a homomorphism of scalars -/

section Transfer

variable {K L V W : Type} [Semiring K] [Semiring L] [AddCommMonoid V] [Module K V]
  [AddCommMonoid W] [Module L W]

/-- **Transfer lemma for the linear solver.**  The solution commutes with a ring homomorphism
`φ : K →+* L` of the scalars and a `φ`-semilinear map `ψ` of the values (no rank law needed).
With `φ` strictly monotone (for example `Rat.castHom`), the laws transfer as well
(`Meas.isProb_mapK_iff`), so a value computed over `ℚ` holds over every ordered field.

* `X`: the states
* `K`, `L`: the old and the new scalars
* `V`, `W`: the old and the new values
* `[Semiring K]`, `[Semiring L]`: both scalar types are semirings
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `[AddCommMonoid W]`, `[Module L W]`: `W` is a module over `L`
* `φ`: the ring homomorphism from `K` to `L` applied to the weights
* `ψ`: the map from `V` to `W`, semilinear along `φ`
* `rank`: the rank of each state
* `c`: the constant, in `V`
* `k`: the kernel with weights in `K`
* `x`: the state

The result is `linSolve rank (ψ ∘ c) (φ_* k) x = ψ (linSolve rank c k x)`
(`φ_* k` is `fun x => Meas.mapK φ (k x)`). -/
theorem linSolve_mapK (φ : K →+* L) (ψ : V →ₛₗ[φ] W) (rank : X → ℕ) (c : X → V)
    (k : Kern K X X) (x : X) :
    linSolve rank (fun x => ψ (c x)) (fun x => Meas.mapK φ (k x)) x = ψ (linSolve rank c k x) :=
  rankFix_rel (fun w v => w = ψ v) rank (fun _ => (map_zero ψ).symm)
    (fun x v v' hv => by
      rw [linStep, linStep, funext hv, Meas.expect_mapK, map_add]) x

/-- the scalar case.

* `X`: the states
* `K`, `L`: the old and the new scalars
* `[Semiring K]`, `[Semiring L]`: both scalar types are semirings
* `φ`: the ring homomorphism from `K` to `L`
* `rank`: the rank of each state
* `c`: the constant, in `K`
* `k`: the kernel with weights in `K`
* `x`: the state

The result is `linSolve rank (φ ∘ c) (φ_* k) x = φ (linSolve rank c k x)`
(`φ_* k` is `fun x => Meas.mapK φ (k x)`). -/
theorem linSolve_mapK_scalar {K L : Type} [Semiring K] [Semiring L] (φ : K →+* L)
    (rank : X → ℕ) (c : X → K) (k : Kern K X X) (x : X) :
    linSolve rank (fun x => φ (c x)) (fun x => Meas.mapK φ (k x)) x = φ (linSolve rank c k x) :=
  linSolve_mapK φ φ.toSemilinearMap rank c k x

/-- the rank law is preserved and reflected by an injective change of scalars.

* `X`: the states
* `K`, `L`: the old and the new scalars
* `[Semiring K]`, `[Semiring L]`: both scalar types are semirings
* `φ`: the ring homomorphism from `K` to `L`
* `hφ`: `φ` is injective
* `rank`: the rank of each state
* `k`: the kernel with weights in `K`

The result is `RankDecreasing rank (φ_* k) ↔ RankDecreasing rank k`
(`φ_* k` is `fun x => Meas.mapK φ (k x)`). -/
theorem rankDecreasing_mapK_iff {K L : Type} [Semiring K] [Semiring L] (φ : K →+* L)
    (hφ : Function.Injective φ) (rank : X → ℕ) (k : Kern K X X) :
    RankDecreasing rank (fun x => Meas.mapK φ (k x)) ↔ RankDecreasing rank k := by
  have h0 : ∀ x y, y ∈ (Meas.mapK φ (k x)).support ↔ y ∈ (k x).support := fun x y => by
    simp only [Finsupp.mem_support_iff, Meas.mapK_apply, ne_eq, ← map_zero φ, hφ.eq_iff]
  exact forall_congr' fun x => forall_congr' fun y => by rw [h0]

end Transfer

/-! ### Elimination (Schur complement without subtraction)

`Z` is the set of eliminated states.  `elimConst` and `elimKernel` are the first-arrival constant
and kernel.  Because measures are extensional, the one-step equation of `elimKernel` is an
instance of `rankFix_eq`, exactness is an equation between solutions, and transitivity is an
equation between kernels. -/

section Elimination

variable {K V : Type} [Semiring K] [AddCommMonoid V] [Module K V]

/-- the kernel restricted to transitions into `Z`: the block `K_{·Z}`, with `k x y` kept for
`y ∈ Z` and set to 0 otherwise.

* `X`: the states
* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring
* `k`: the kernel
* `Z`: the set of target states that is kept
* `[DecidablePred (· ∈ Z)]`: membership in `Z` is decidable

The result is a kernel on `X`. -/
noncomputable def restrictTo (k : Kern K X X) (Z : Set X) [DecidablePred (· ∈ Z)] : Kern K X X :=
  fun x => (k x).filter (· ∈ Z)

/-- `c̃ = c + K_{·Z} (I − K_ZZ)⁻¹ c_Z`: the constant accumulated before the first retained state.
It is the solution of `V = c + K_{·Z} V`: the constants collected at `x` and along the paths
through the eliminated states `Z`.

* `X`: the states
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `rank`: the rank of each state
* `c`: the constant
* `k`: the kernel
* `Z`: the set of eliminated states (the others are retained)
* `[DecidablePred (· ∈ Z)]`: membership in `Z` is decidable

The result is the eliminated constant, a function from the states to `V`. -/
noncomputable def elimConst (rank : X → ℕ) (c : X → V) (k : Kern K X X) (Z : Set X)
    [DecidablePred (· ∈ Z)] : X → V :=
  linSolve rank c (restrictTo k Z)

/-- one step of the first-arrival kernel: go to `y`; continue if it is eliminated, else stop:
`k x >>= (y ↦ if y ∈ Z then kt y else δ_y)`.

* `X`: the states
* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring
* `k`: the kernel
* `Z`: the set of eliminated states
* `[DecidablePred (· ∈ Z)]`: membership in `Z` is decidable
* `x`: the state
* `kt`: the first-arrival kernel used from the eliminated next states

The result is a finite measure on the states. -/
noncomputable def elimStep (k : Kern K X X) (Z : Set X) [DecidablePred (· ∈ Z)] (x : X)
    (kt : Kern K X X) : Meas K X :=
  Meas.bind (k x) fun y => if y ∈ Z then kt y else Meas.pure y

/-- `K̃ = K_{·Y} + K_{·Z} (I − K_ZZ)⁻¹ K_ZY`: the kernel of first arrival at a retained state.
Here `Y` is the set of retained states `Zᶜ`, not the type `Y`; it is the fixed point of `elimStep`
by the recursion on the rank.

* `X`: the states
* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring
* `rank`: the rank of each state
* `k`: the kernel
* `Z`: the set of eliminated states
* `[DecidablePred (· ∈ Z)]`: membership in `Z` is decidable

The result is a kernel on `X` whose weights sit on the retained states. -/
noncomputable def elimKernel (rank : X → ℕ) (k : Kern K X X) (Z : Set X)
    [DecidablePred (· ∈ Z)] : Kern K X X :=
  rankFix rank (elimStep k Z) fun _ => 0

variable {rank : X → ℕ} {k : Kern K X X} (Z : Set X) [DecidablePred (· ∈ Z)]

/-- The restricted kernel keeps the rank law.

* `X`: the states
* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring
* `rank`: the rank of each state
* `k`: the kernel
* `Z`: the set of target states kept
* `[DecidablePred (· ∈ Z)]`: membership in `Z` is decidable
* `h`: `k` lowers the rank

The result is `RankDecreasing rank (restrictTo k Z)`. -/
theorem restrictTo_rankDecreasing (h : RankDecreasing rank k) :
    RankDecreasing rank (restrictTo k Z) := fun x y hy => by
  rw [restrictTo, Finsupp.support_filter, Finset.mem_filter] at hy
  exact h x y hy.1

/-- The expectation under the restricted kernel is the expectation of the integrand cut to `Z`.

* `X`: the states
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `k`: the kernel
* `Z`: the set of target states kept
* `[DecidablePred (· ∈ Z)]`: membership in `Z` is decidable
* `x`: the state
* `f`: the integrand

The result is `E_{restrictTo k Z x}[f] = E_{k x}[y ↦ if y ∈ Z then f y else 0]`. -/
theorem expect_restrictTo (x : X) (f : X → V) :
    Meas.expect (restrictTo k Z x) f = Meas.expect (k x) fun y => if y ∈ Z then f y else 0 := by
  unfold restrictTo Meas.expect
  rw [Finsupp.sum_filter_index, Finsupp.support_filter, Finset.sum_filter, Finsupp.sum]
  exact Finset.sum_congr rfl fun y _ => by by_cases hz : y ∈ Z <;> simp [hz]

/-- the one-step equation of the first-arrival kernel, **as an equation between measures**

* `X`: the states
* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring
* `rank`: the rank of each state
* `k`: the kernel
* `Z`: the set of eliminated states
* `[DecidablePred (· ∈ Z)]`: membership in `Z` is decidable
* `h`: `k` lowers the rank
* `x`: the state

The result is `elimKernel rank k Z x = k x >>= (y ↦ if y ∈ Z then elimKernel rank k Z y else δ_y)`.
-/
theorem elimKernel_eq (h : RankDecreasing rank k) (x : X) :
    elimKernel rank k Z x
      = Meas.bind (k x) fun y => if y ∈ Z then elimKernel rank k Z y else Meas.pure y := by
  refine rankFix_eq (F := elimStep k Z) (fun x v v' hvv => ?_) _ x
  exact Meas.expect_congr fun y hy => by rw [hvv y (h x y hy)]

/-- exactness, one-step form: the full solution satisfies the eliminated system

* `X`: the states
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `rank`: the rank of each state
* `k`: the kernel
* `Z`: the set of eliminated states
* `[DecidablePred (· ∈ Z)]`: membership in `Z` is decidable
* `h`: `k` lowers the rank
* `c`: the constant
* `x`: the state

The result is `linSolve rank c k x = elimConst rank c k Z x + E_{elimKernel rank k Z x}[linSolve
rank c k]`. -/
theorem elimination_step (h : RankDecreasing rank k) (c : X → V) (x : X) :
    linSolve rank c k x
      = elimConst rank c k Z x + Meas.expect (elimKernel rank k Z x) (linSolve rank c k) := by
  induction hn : rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    conv_lhs => rw [linSolve_eq h c x]
    rw [elimKernel_eq Z h, Meas.expect_bind, elimConst,
      linSolve_eq (restrictTo_rankDecreasing Z h) c x, expect_restrictTo, add_assoc,
      ← Meas.expect_add_fun]
    congr 1
    refine Meas.expect_congr fun y hy => ?_
    have hlt : rank y < n := hn ▸ h x y hy
    by_cases hz : y ∈ Z
    · simp only [hz, ↓reduceIte]
      exact ih (rank y) hlt y rfl
    · simp [hz]

/-- the eliminated kernel reaches retained states only, and obeys the rank law

* `X`: the states
* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring
* `rank`: the rank of each state
* `k`: the kernel
* `Z`: the set of eliminated states
* `[DecidablePred (· ∈ Z)]`: membership in `Z` is decidable
* `h`: `k` lowers the rank
* `x`, `y`: the source and the target state
* `hy`: `y` has non-zero weight under `elimKernel rank k Z x`

The result is `y ∉ Z ∧ rank y < rank x`. -/
theorem elimKernel_support (h : RankDecreasing rank k) (x y : X)
    (hy : y ∈ (elimKernel rank k Z x).support) : y ∉ Z ∧ rank y < rank x := by
  induction hn : rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [elimKernel_eq Z h, Finsupp.mem_support_iff, Meas.bind_apply, Meas.expect, Finsupp.sum] at hy
    obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    have hlt : rank a < n := hn ▸ h x a ha
    have hne' : (if a ∈ Z then elimKernel rank k Z a else Meas.pure a) y ≠ 0 :=
      fun h0 => hne (by rw [h0, smul_zero])
    by_cases hz : a ∈ Z
    · simp only [hz, ↓reduceIte] at hne'
      obtain ⟨h1, h2⟩ := ih (rank a) hlt a (Finsupp.mem_support_iff.2 hne') rfl
      exact ⟨h1, lt_trans h2 hlt⟩
    · simp only [hz, ↓reduceIte, Meas.pure] at hne'
      classical
      have hay : a = y := by
        by_contra hay
        exact hne' (by simp [hay])
      exact hay ▸ ⟨hz, hlt⟩

/-- The eliminated kernel obeys the rank law.

* `X`: the states
* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring
* `rank`: the rank of each state
* `k`: the kernel
* `Z`: the set of eliminated states
* `[DecidablePred (· ∈ Z)]`: membership in `Z` is decidable
* `h`: `k` lowers the rank

The result is `RankDecreasing rank (elimKernel rank k Z)`. -/
theorem elimKernel_rankDecreasing (h : RankDecreasing rank k) :
    RankDecreasing rank (elimKernel rank k Z) := fun x y hy => (elimKernel_support Z h x y hy).2

/-- **Elimination is exact**, as an equation: the solution of the eliminated system `(c̃, K̃)` is
the solution of the full system (on all states, hence on the retained ones).

* `X`: the states
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `rank`: the rank of each state
* `k`: the kernel
* `Z`: the set of eliminated states
* `[DecidablePred (· ∈ Z)]`: membership in `Z` is decidable
* `h`: `k` lowers the rank
* `c`: the constant

The result is `linSolve rank (elimConst rank c k Z) (elimKernel rank k Z) = linSolve rank c k`. -/
theorem elimination (h : RankDecreasing rank k) (c : X → V) :
    linSolve rank (elimConst rank c k Z) (elimKernel rank k Z) = linSolve rank c k :=
  (linSolve_unique (elimKernel_rankDecreasing Z h) _ _ (elimination_step Z h c)).symm

/-- exactness on the subtype of retained states: the eliminated system, restricted to the
retained states, has the restriction of the full solution as its solution

* `X`: the states
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `rank`: the rank of each state
* `k`: the kernel
* `Z`: the set of eliminated states
* `[DecidablePred (· ∈ Z)]`: membership in `Z` is decidable
* `h`: `k` lowers the rank
* `c`: the constant

The result is: on `{x // x ∉ Z}`, the solution with the eliminated constant and the eliminated
kernel (restricted by `subtypeDomain`) is `x ↦ linSolve rank c k x.1`. -/
theorem elimination_subtype (h : RankDecreasing rank k) (c : X → V) :
    linSolve (fun x : {x // x ∉ Z} => rank x.1) (fun x => elimConst rank c k Z x.1)
        (fun x => (elimKernel rank k Z x.1).subtypeDomain (· ∉ Z))
      = fun x => linSolve rank c k x.1 := by
  have hr : RankDecreasing (fun x : {x // x ∉ Z} => rank x.1)
      (fun x => (elimKernel rank k Z x.1).subtypeDomain (· ∉ Z)) := fun x y hy =>
    elimKernel_rankDecreasing Z h x.1 y.1 (by simpa using hy)
  refine (linSolve_unique hr _ _ fun x => ?_).symm
  rw [elimination_step Z h c x.1]
  congr 1
  exact (Finsupp.sum_subtypeDomain_index (h := fun a w => w • linSolve rank c k a)
    fun y hy => (elimKernel_support Z h x.1 y hy).1).symm

/-- **Elimination is transitive**, as an equation between kernels: eliminating `Z₁` and then
`Z₂ ⊇ Z₁` gives the kernel of eliminating `Z₂` at once.

* `X`: the states
* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring
* `rank`: the rank of each state
* `k`: the kernel
* `h`: `k` lowers the rank
* `Z₁`, `Z₂`: the first and the larger eliminated set
* `[DecidablePred fun x ↦ x ∈ Z₁]`, `[DecidablePred fun x ↦ x ∈ Z₂]`: membership in `Z₁`,
  `Z₂` is decidable (written `(· ∈ Z₁)`, `(· ∈ Z₂)` in the source)
* `h₁₂`: `Z₁ ⊆ Z₂`

The result is `elimKernel rank (elimKernel rank k Z₁) Z₂ = elimKernel rank k Z₂`. -/
theorem elimKernel_trans (h : RankDecreasing rank k) (Z₁ Z₂ : Set X) [DecidablePred (· ∈ Z₁)]
    [DecidablePred (· ∈ Z₂)] (h₁₂ : Z₁ ⊆ Z₂) :
    elimKernel rank (elimKernel rank k Z₁) Z₂ = elimKernel rank k Z₂ := by
  have h1 := elimKernel_rankDecreasing Z₁ h
  funext x
  induction hn : rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [elimKernel_eq Z₂ h1 x, elimKernel_eq Z₁ h x, Meas.bind_assoc, elimKernel_eq Z₂ h x]
    refine Meas.expect_congr fun y hy => ?_
    have hlt : rank y < n := hn ▸ h x y hy
    by_cases hz1 : y ∈ Z₁
    · simp only [hz1, h₁₂ hz1, ↓reduceIte]
      rw [← elimKernel_eq Z₂ h1 y]
      exact ih (rank y) hlt y rfl
    · simp only [hz1, ↓reduceIte, Meas.pure_bind]
      by_cases hz2 : y ∈ Z₂
      · simp only [hz2, ↓reduceIte]
        exact ih (rank y) hlt y rfl
      · simp only [hz2, ↓reduceIte]

/-- Restricting to `Z₂` and then to `Z₁ ⊆ Z₂` is restricting to `Z₁`.

* `X`: the states
* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring
* `k`: the kernel
* `Z₁`, `Z₂`: the smaller and the larger set of targets
* `[DecidablePred fun x ↦ x ∈ Z₁]`, `[DecidablePred fun x ↦ x ∈ Z₂]`: membership in `Z₁`,
  `Z₂` is decidable (written `(· ∈ Z₁)`, `(· ∈ Z₂)` in the source)
* `h₁₂`: `Z₁ ⊆ Z₂`

The result is `restrictTo (restrictTo k Z₂) Z₁ = restrictTo k Z₁`. -/
theorem restrictTo_restrictTo (Z₁ Z₂ : Set X) [DecidablePred (· ∈ Z₁)] [DecidablePred (· ∈ Z₂)]
    (h₁₂ : Z₁ ⊆ Z₂) : restrictTo (restrictTo k Z₂) Z₁ = restrictTo k Z₁ := by
  funext x
  ext b
  simp only [restrictTo, Finsupp.filter_apply]
  by_cases hb : b ∈ Z₁
  · simp [hb, h₁₂ hb]
  · simp [hb]

/-- restricting to `Z₂` commutes with eliminating `Z₁ ⊆ Z₂`: first arrival outside `Z₁` along
paths inside `Z₂` is first arrival outside `Z₁`, cut to `Z₂`

* `X`: the states
* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring
* `rank`: the rank of each state
* `k`: the kernel
* `h`: `k` lowers the rank
* `Z₁`, `Z₂`: the eliminated set and the larger set of targets
* `[DecidablePred fun x ↦ x ∈ Z₁]`, `[DecidablePred fun x ↦ x ∈ Z₂]`: membership in `Z₁`,
  `Z₂` is decidable (written `(· ∈ Z₁)`, `(· ∈ Z₂)` in the source)
* `h₁₂`: `Z₁ ⊆ Z₂`

The result is `elimKernel rank (restrictTo k Z₂) Z₁ = restrictTo (elimKernel rank k Z₁) Z₂`. -/
theorem elimKernel_restrictTo (h : RankDecreasing rank k) (Z₁ Z₂ : Set X)
    [DecidablePred (· ∈ Z₁)] [DecidablePred (· ∈ Z₂)] (h₁₂ : Z₁ ⊆ Z₂) :
    elimKernel rank (restrictTo k Z₂) Z₁ = restrictTo (elimKernel rank k Z₁) Z₂ := by
  funext x
  induction hn : rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    ext b
    rw [elimKernel_eq Z₁ (restrictTo_rankDecreasing Z₂ h) x, Meas.bind_apply, expect_restrictTo,
      restrictTo, Finsupp.filter_apply, elimKernel_eq Z₁ h x, Meas.bind_apply]
    by_cases hb : b ∈ Z₂
    · simp only [hb, ↓reduceIte]
      refine Meas.expect_congr fun y hy => ?_
      have hlt : rank y < n := hn ▸ h x y hy
      by_cases hz1 : y ∈ Z₁
      · simp only [h₁₂ hz1, hz1, ↓reduceIte, ih (rank y) hlt y rfl, restrictTo,
          Finsupp.filter_apply, hb]
      · by_cases hz2 : y ∈ Z₂
        · simp [hz1, hz2]
        · have hyb : y ≠ b := fun e => hz2 (e ▸ hb)
          simp [hz1, hz2, Meas.pure, hyb]
    · simp only [hb, ↓reduceIte]
      refine (Meas.expect_congr (g := fun _ => (0 : K)) fun y hy => ?_).trans
        (by simp [Meas.expect])
      have hlt : rank y < n := hn ▸ h x y hy
      by_cases hz2 : y ∈ Z₂
      · by_cases hz1 : y ∈ Z₁
        · simp [hz1, hz2, ih (rank y) hlt y rfl, restrictTo, hb]
        · have hyb : y ≠ b := fun e => hb (e ▸ hz2)
          simp [hz1, hz2, Meas.pure, hyb]
      · simp [hz2]

/-- **Elimination is transitive** for the constant: eliminating `Z₁` and then `Z₂ ⊇ Z₁` gives the
constant of eliminating `Z₂` at once (with `elimKernel_trans`, the whole system agrees)

* `X`: the states
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `rank`: the rank of each state
* `k`: the kernel
* `h`: `k` lowers the rank
* `Z₁`, `Z₂`: the first and the larger eliminated set
* `[DecidablePred fun x ↦ x ∈ Z₁]`, `[DecidablePred fun x ↦ x ∈ Z₂]`: membership in `Z₁`,
  `Z₂` is decidable (written `(· ∈ Z₁)`, `(· ∈ Z₂)` in the source)
* `h₁₂`: `Z₁ ⊆ Z₂`
* `c`: the constant

The result is `elimConst rank (elimConst rank c k Z₁) (elimKernel rank k Z₁) Z₂ =
elimConst rank c k Z₂`. -/
theorem elimConst_trans (h : RankDecreasing rank k) (Z₁ Z₂ : Set X) [DecidablePred (· ∈ Z₁)]
    [DecidablePred (· ∈ Z₂)] (h₁₂ : Z₁ ⊆ Z₂) (c : X → V) :
    elimConst rank (elimConst rank c k Z₁) (elimKernel rank k Z₁) Z₂ = elimConst rank c k Z₂ := by
  have e := elimination Z₁ (restrictTo_rankDecreasing Z₂ h) c
  rw [elimKernel_restrictTo h Z₁ Z₂ h₁₂, elimConst, restrictTo_restrictTo Z₁ Z₂ h₁₂] at e
  exact e

/-! #### Truncation as elimination

A cut eliminates a set `Z` of states that the kernel never leaves (the future beyond the cut).
The first-arrival kernel is then the kernel cut to the retained states, and the first-arrival
constant adds the continuation values: the solution at the states where the future is entered. -/

section Truncation

variable {Z} (hZ : ∀ x ∈ Z, ∀ y ∈ (k x).support, y ∈ Z)
include hZ

/-- From a state of a closed set, restricting to it changes no expectation.

* `X`: the states
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `k`: the kernel
* `Z`: the closed set (the future beyond the cut)
* `[DecidablePred (· ∈ Z)]`: membership in `Z` is decidable
* `hZ`: `Z` is closed: from a state of `Z`, every transition of non-zero weight stays in `Z`
* `x`: the state
* `hx`: `x ∈ Z`
* `f`: the integrand

The result is `E_{restrictTo k Z x}[f] = E_{k x}[f]`. -/
theorem expect_restrictTo_of_closed {x : X} (hx : x ∈ Z) (f : X → V) :
    Meas.expect (restrictTo k Z x) f = Meas.expect (k x) f := by
  rw [expect_restrictTo]
  exact Meas.expect_congr fun y hy => by simp [hZ x hx y hy]

/-- From a state of an eliminated closed set, the first-arrival kernel is 0 (no retained state
is ever reached).

* `X`: the states
* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring
* `rank`: the rank of each state
* `k`: the kernel
* `Z`: the closed eliminated set
* `[DecidablePred (· ∈ Z)]`: membership in `Z` is decidable
* `hZ`: `Z` is closed: from a state of `Z`, every transition of non-zero weight stays in `Z`
* `h`: `k` lowers the rank
* `x`: the state
* `hx`: `x ∈ Z`

The result is `elimKernel rank k Z x = 0`. -/
theorem elimKernel_closed_zero (h : RankDecreasing rank k) {x : X} (hx : x ∈ Z) :
    elimKernel rank k Z x = 0 := by
  induction hn : rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [elimKernel_eq Z h, Meas.bind_eq_expect, Meas.expect_congr (g := fun _ => 0) fun y hy => ?_]
    · simp [Meas.expect]
    · have hy' := hZ x hx y hy
      simp only [hy', ↓reduceIte]
      exact ih (rank y) (hn ▸ h x y hy) hy' rfl

/-- truncation, kernel: eliminating a closed future cuts the kernel to the retained states

* `X`: the states
* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring
* `rank`: the rank of each state
* `k`: the kernel
* `Z`: the closed eliminated set
* `[DecidablePred (· ∈ Z)]`: membership in `Z` is decidable
* `hZ`: `Z` is closed: from a state of `Z`, every transition of non-zero weight stays in `Z`
* `h`: `k` lowers the rank

The result is `elimKernel rank k Z = restrictTo k Zᶜ`. -/
theorem elimKernel_of_closed (h : RankDecreasing rank k) :
    elimKernel rank k Z = restrictTo k Zᶜ := by
  funext x
  rw [elimKernel_eq Z h, ← Meas.bind_pure (restrictTo k Zᶜ x), Meas.bind_eq_expect,
    Meas.bind_eq_expect, expect_restrictTo]
  refine Meas.expect_congr fun y _ => ?_
  by_cases hy : y ∈ Z
  · simp [hy, elimKernel_closed_zero hZ h hy]
  · simp [hy]

/-- On a closed set, the solution with the kernel restricted to the set is the full solution.

* `X`: the states
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `rank`: the rank of each state
* `k`: the kernel
* `Z`: the closed set
* `[DecidablePred (· ∈ Z)]`: membership in `Z` is decidable
* `hZ`: `Z` is closed: from a state of `Z`, every transition of non-zero weight stays in `Z`
* `h`: `k` lowers the rank
* `c`: the constant
* `x`: the state
* `hx`: `x ∈ Z`

The result is `linSolve rank c (restrictTo k Z) x = linSolve rank c k x`. -/
theorem linSolve_restrictTo_closed (h : RankDecreasing rank k) (c : X → V) {x : X} (hx : x ∈ Z) :
    linSolve rank c (restrictTo k Z) x = linSolve rank c k x := by
  induction hn : rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [linSolve_eq (restrictTo_rankDecreasing Z h), linSolve_eq h,
      expect_restrictTo_of_closed hZ hx]
    congr 1
    exact Meas.expect_congr fun y hy => ih (rank y) (hn ▸ h x y hy) (hZ x hx y hy) rfl

/-- truncation, constant: on the future it is the solution itself; before the cut it is the
constant plus the continuation values at the states where the future is entered

* `X`: the states
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `rank`: the rank of each state
* `k`: the kernel
* `Z`: the closed eliminated set
* `[DecidablePred (· ∈ Z)]`: membership in `Z` is decidable
* `hZ`: `Z` is closed: from a state of `Z`, every transition of non-zero weight stays in `Z`
* `h`: `k` lowers the rank
* `c`: the constant
* `x`: the state

The result is `elimConst rank c k Z x = if x ∈ Z then linSolve rank c k x else c x +
E_{restrictTo k Z x}[linSolve rank c k]`. -/
theorem elimConst_of_closed (h : RankDecreasing rank k) (c : X → V) (x : X) :
    elimConst rank c k Z x = if x ∈ Z then linSolve rank c k x
      else c x + Meas.expect (restrictTo k Z x) (linSolve rank c k) := by
  unfold elimConst
  split_ifs with hx
  · exact linSolve_restrictTo_closed hZ h c hx
  · rw [linSolve_eq (restrictTo_rankDecreasing Z h)]
    congr 1
    refine Meas.expect_congr fun y hy => ?_
    rw [restrictTo, Finsupp.support_filter, Finset.mem_filter] at hy
    exact linSolve_restrictTo_closed hZ h c hy.2

/-- **Truncation is elimination**: the model cut at a closed future, with the continuation values
added to the constant, has the same solution as the full model

* `X`: the states
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `rank`: the rank of each state
* `k`: the kernel
* `Z`: the closed future
* `[DecidablePred (· ∈ Z)]`: membership in `Z` is decidable
* `hZ`: `Z` is closed: from a state of `Z`, every transition of non-zero weight stays in `Z`
* `h`: `k` lowers the rank
* `c`: the constant

The result is: the solution with the constant of `elimConst_of_closed` and the kernel
`restrictTo k Zᶜ` is `linSolve rank c k`. -/
theorem truncation (h : RankDecreasing rank k) (c : X → V) :
    linSolve rank (fun x => if x ∈ Z then linSolve rank c k x
        else c x + Meas.expect (restrictTo k Z x) (linSolve rank c k)) (restrictTo k Zᶜ)
      = linSolve rank c k := by
  rw [← elimKernel_of_closed hZ h, ← funext (elimConst_of_closed hZ h c)]
  exact elimination Z h c

end Truncation

/-! #### Transfer -/

/-- Restriction commutes with a change of scalars.

* `X`: the states
* `K`: the old scalars
* `[Semiring K]`: `K` is a semiring
* `Z`: the set of target states kept
* `[DecidablePred (· ∈ Z)]`: membership in `Z` is decidable
* `L`: the new scalars
* `[Semiring L]`: `L` is a semiring
* `φ`: the ring homomorphism from `K` to `L`
* `k`: the kernel with weights in `K`
* `x`: the state

The result is `restrictTo (φ_* k) Z x = Meas.mapK φ (restrictTo k Z x)`, where `φ_* k` is
`fun x => Meas.mapK φ (k x)`. -/
theorem restrictTo_mapK {L : Type} [Semiring L] (φ : K →+* L) (k : Kern K X X) (x : X) :
    restrictTo (fun x => Meas.mapK φ (k x)) Z x = Meas.mapK φ (restrictTo k Z x) := by
  ext y
  simp only [restrictTo, Finsupp.filter_apply, Meas.mapK_apply]
  split_ifs <;> simp

/-- the eliminated constant commutes with a change of scalars

* `X`: the states
* `K`: the old scalars
* `[Semiring K]`: `K` is a semiring
* `Z`: the set of eliminated states
* `[DecidablePred (· ∈ Z)]`: membership in `Z` is decidable
* `L`: the new scalars
* `[Semiring L]`: `L` is a semiring
* `φ`: the ring homomorphism from `K` to `L`
* `rank`: the rank of each state
* `c`: the constant, in `K`
* `k`: the kernel with weights in `K`
* `x`: the state

The result is `elimConst rank (φ ∘ c) (φ_* k) Z x = φ (elimConst rank c k Z x)`, where `φ_* k`
is `fun x => Meas.mapK φ (k x)`. -/
theorem elimConst_mapK {L : Type} [Semiring L] (φ : K →+* L) (rank : X → ℕ) (c : X → K)
    (k : Kern K X X) (x : X) :
    elimConst rank (fun y => φ (c y)) (fun x => Meas.mapK φ (k x)) Z x
      = φ (elimConst rank c k Z x) := by
  unfold elimConst
  rw [show restrictTo (fun x => Meas.mapK φ (k x)) Z = fun x => Meas.mapK φ (restrictTo k Z x)
    from funext (restrictTo_mapK Z φ k)]
  exact linSolve_mapK_scalar φ rank c _ x

/-- the eliminated kernel commutes with a change of scalars

* `X`: the states
* `K`: the old scalars
* `[Semiring K]`: `K` is a semiring
* `Z`: the set of eliminated states
* `[DecidablePred (· ∈ Z)]`: membership in `Z` is decidable
* `L`: the new scalars
* `[Semiring L]`: `L` is a semiring
* `φ`: the ring homomorphism from `K` to `L`
* `rank`: the rank of each state
* `k`: the kernel with weights in `K`
* `x`: the state

The result is `elimKernel rank (φ_* k) Z x = Meas.mapK φ (elimKernel rank k Z x)`, where
`φ_* k` is `fun x => Meas.mapK φ (k x)`. -/
theorem elimKernel_mapK {L : Type} [Semiring L] (φ : K →+* L) (rank : X → ℕ) (k : Kern K X X)
    (x : X) :
    elimKernel rank (fun x => Meas.mapK φ (k x)) Z x = Meas.mapK φ (elimKernel rank k Z x) :=
  (rankFix_rel (fun a b => Meas.mapK φ a = b) rank
    (fun _ => by ext; simp)
    (fun x v v' hv => by
      rw [elimStep, elimStep, Meas.mapK_bind]
      congr 1
      funext y
      split_ifs
      · exact hv y
      · ext b
        by_cases hb : y = b <;> simp [Meas.pure, hb]) x).symm

end Elimination

end SafeAgents
