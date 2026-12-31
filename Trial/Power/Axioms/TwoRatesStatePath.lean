import Trial.Power.Axioms.TwoRatesAccountFinite
import Trial.Power.Axioms.TwoRatesAccountAcyclic

/-!
# Two rates: the account along a path versus a state-only account

`notes/two-rates.md`, Section 9: the robot carries an account `m` along a play, with

    m(s') = u(s') + m(s) * ρ(s, s'),

where `u(s')` is the value of one more option at `s'` and `ρ(s, s')` is the factor of the edge
`w / (e^(−ω_r D) p)`.  The pre-existing file `TwoRatesAccountFinite` defines this recursion on a
finite play as `FinitePlay.account`.  This file separates the two notions that Section 9 leaves
implicit:

* `IsStateAccount step u ρ r M`: a **state-only** account `M : σ → ℝ` with `M r = u r` and
  `M t = u t + ρ s t * M s` on every edge `s → t`.
* `PathIndependent step u ρ r`: all finite paths from `r` to the same state have the same
  accumulated account.

The results are:

* **`account_eq_of_isStateAccount`**: if a state account exists, the account along every path
  from the root equals the state value at its endpoint.
* **`pathIndependent_of_isStateAccount`**: hence a state account forces path independence.
* **`stateAccountOfPathIndependent`**, **`isStateAccount_stateAccountOfPathIndependent`**:
  conversely, on a rooted model (every state reachable from `r`) path independence defines a
  state account by choosing any path to each state.
* **`exists_isStateAccount_iff_pathIndependent`**: the path-agreement criterion on a rooted model.
* **`isStateAccount_unique`**: a state account is unique when every state is reachable from the
  root.
* **`IsRootedTree`**, **`account_eq_of_rootedTree`**,
  **`existsUnique_isStateAccount_of_rootedTree`**: on a rooted tree (no edge enters the root and
  every other state has a unique incoming edge) a state function is well defined and unique, and
  its value at every state is the account along any path from the root.
* **`Diamond.not_exists_edgeRule`**, **`Diamond.not_exists_isStateAccount`**: on a concrete
  finite acyclic diamond, the two paths to its leaf have accumulated accounts `0` and `1`; the
  four edge equations are inconsistent even before imposing any root value, so no state-only
  account satisfies the step rule on all edges.
* **`exists_isStateAccount_iff_pathIndependent_of_finite_acyclic`**: the path-agreement criterion
  stated for a rooted finite acyclic model, and **`Diamond.not_exists_isStateAccount_of_criterion`**
  applies it to the diamond.
-/

namespace SafeAgents.TwoRates.StatePathAccount

open SafeAgents.TwoRates.FiniteHeightAccount

universe u

variable {σ : Type u}

/-- A **state-only account** on a model with transition relation `step`, increment `u` and edge
factor `ρ`: it starts at `u r` at the root `r`, and satisfies the step rule
`M t = u t + ρ s t * M s` on every edge `s → t`. -/
def IsStateAccount (step : σ → σ → Prop) (u : σ → ℝ) (ρ : σ → σ → ℝ) (r : σ)
    (M : σ → ℝ) : Prop :=
  M r = u r ∧ ∀ s t : σ, step s t → M t = u t + ρ s t * M s

/-- **A state account evaluates paths correctly**: if `M` satisfies the step rule on every edge and
`M r = u r`, then the account `p.account u ρ` carried along any finite path `p` from `r` to `t`
equals `M t`. -/
theorem account_eq_of_isStateAccount {step : σ → σ → Prop} {u : σ → ℝ} {ρ : σ → σ → ℝ}
    {r : σ} {M : σ → ℝ} (hM : IsStateAccount step u ρ r M) :
    ∀ {t : σ} (p : FinitePlay step r t), p.account u ρ = M t := by
  intro t p
  induction p with
  | start => exact hM.1.symm
  | @extend mid v p h ih =>
      rw [FinitePlay.account_extend, ih]
      exact (hM.2 mid v h).symm

/-- **Path independence**: every finite path from the root `r` to the same state has the same
accumulated account. -/
def PathIndependent (step : σ → σ → Prop) (u : σ → ℝ) (ρ : σ → σ → ℝ) (r : σ) : Prop :=
  ∀ (t : σ) (p q : FinitePlay step r t), p.account u ρ = q.account u ρ

/-- A state account forces path independence. -/
theorem pathIndependent_of_isStateAccount {step : σ → σ → Prop} {u : σ → ℝ}
    {ρ : σ → σ → ℝ} {r : σ} {M : σ → ℝ}
    (hM : IsStateAccount step u ρ r M) :
    PathIndependent step u ρ r := by
  intro t p q
  rw [account_eq_of_isStateAccount hM p, account_eq_of_isStateAccount hM q]

/-- A model is rooted at `r` when every state is reachable from `r` by a finite path. -/
def Rooted (step : σ → σ → Prop) (r : σ) : Prop :=
  ∀ t : σ, Nonempty (FinitePlay step r t)

/-- **A state account from path independence**: choose any path from the root to each state and
take its accumulated account. -/
noncomputable def stateAccountOfPathIndependent (step : σ → σ → Prop) (u : σ → ℝ)
    (ρ : σ → σ → ℝ) (r : σ) (hroot : Rooted step r) (_hpi : PathIndependent step u ρ r) :
    σ → ℝ :=
  fun t => (Classical.choice (hroot t)).account u ρ

theorem stateAccountOfPathIndependent_root {step : σ → σ → Prop} {u : σ → ℝ}
    {ρ : σ → σ → ℝ} {r : σ} (hroot : Rooted step r) (hpi : PathIndependent step u ρ r) :
    stateAccountOfPathIndependent step u ρ r hroot hpi r = u r := by
  simp only [stateAccountOfPathIndependent]
  have hpath := hpi r (Classical.choice (hroot r)) (FinitePlay.start r)
  simpa [FinitePlay.account_start] using hpath

theorem stateAccountOfPathIndependent_step {step : σ → σ → Prop} {u : σ → ℝ}
    {ρ : σ → σ → ℝ} {r : σ} (hroot : Rooted step r) (hpi : PathIndependent step u ρ r)
    {s t : σ} (h : step s t) :
    stateAccountOfPathIndependent step u ρ r hroot hpi t =
      u t + ρ s t * stateAccountOfPathIndependent step u ρ r hroot hpi s := by
  simp only [stateAccountOfPathIndependent]
  have hpath := hpi t (Classical.choice (hroot t))
    ((Classical.choice (hroot s)).extend h)
  rw [hpath, FinitePlay.account_extend]

/-- **Path independence gives a state account** on a rooted model. -/
theorem isStateAccount_stateAccountOfPathIndependent {step : σ → σ → Prop} {u : σ → ℝ}
    {ρ : σ → σ → ℝ} {r : σ} (hroot : Rooted step r) (hpi : PathIndependent step u ρ r) :
    IsStateAccount step u ρ r (stateAccountOfPathIndependent step u ρ r hroot hpi) :=
  ⟨stateAccountOfPathIndependent_root hroot hpi,
    fun _ _ h => stateAccountOfPathIndependent_step hroot hpi h⟩

/-- **Path-agreement criterion on a rooted model**: a state account exists exactly when all
finite paths from the root to a state have the same accumulated account. -/
theorem exists_isStateAccount_iff_pathIndependent {step : σ → σ → Prop} {u : σ → ℝ}
    {ρ : σ → σ → ℝ} {r : σ} (hroot : Rooted step r) :
    (∃ M : σ → ℝ, IsStateAccount step u ρ r M) ↔ PathIndependent step u ρ r := by
  constructor
  · rintro ⟨M, hM⟩
    exact pathIndependent_of_isStateAccount hM
  · intro hpi
    exact ⟨stateAccountOfPathIndependent step u ρ r hroot hpi,
      isStateAccount_stateAccountOfPathIndependent hroot hpi⟩

/-- **Uniqueness of a state account** on a rooted model: two state-only accounts satisfying the
step rule and the root condition are equal. -/
theorem isStateAccount_unique {step : σ → σ → Prop} {u : σ → ℝ} {ρ : σ → σ → ℝ}
    {r : σ} (hroot : Rooted step r) {M N : σ → ℝ}
    (hM : IsStateAccount step u ρ r M) (hN : IsStateAccount step u ρ r N) :
    M = N := by
  funext t
  let p : FinitePlay step r t := Classical.choice (hroot t)
  have hMp := account_eq_of_isStateAccount hM p
  have hNp := account_eq_of_isStateAccount hN p
  exact hMp.symm.trans hNp

/-! ### Rooted trees -/

/-- A rooted directed tree: every state is reachable from the root `r`, no edge enters `r`, and
every state other than `r` has a unique incoming edge. -/
def IsRootedTree (step : σ → σ → Prop) (r : σ) : Prop :=
  Rooted step r ∧ (∀ s : σ, ¬ step s r) ∧
    (∀ t : σ, t ≠ r → ∃! s : σ, step s t)

/-- **On a rooted tree all paths from the root to a state have the same account.**  Two paths
cannot first diverge and reconverge at a state, because every non-root state has a unique
incoming edge and no edge enters the root. -/
theorem account_eq_of_rootedTree {step : σ → σ → Prop} {u : σ → ℝ} {ρ : σ → σ → ℝ}
    {r : σ} (htree : IsRootedTree step r) :
    ∀ {t : σ} (p q : FinitePlay step r t), p.account u ρ = q.account u ρ := by
  intro t p
  induction p with
  | start =>
      intro q
      cases q with
      | start => rfl
      | @extend mid _ _ h => exact absurd h (htree.2.1 mid)
  | @extend mid v p h ih =>
      intro q
      cases q with
      | start => exact absurd h (htree.2.1 mid)
      | @extend mid' _ q' h' =>
          have hv : v ≠ r := by
            intro hvr
            subst hvr
            exact htree.2.1 mid h
          rcases htree.2.2 v hv with ⟨pred, _hpred, huniq⟩
          have hmid : mid = pred := huniq mid h
          have hmid' : mid' = pred := huniq mid' h'
          subst hmid
          subst hmid'
          rw [FinitePlay.account_extend, FinitePlay.account_extend, ih q']

/-- **On a rooted tree a state function is well defined and unique**: there is exactly one
state-only account satisfying the step rule on every edge and the root condition. -/
theorem existsUnique_isStateAccount_of_rootedTree {step : σ → σ → Prop} {u : σ → ℝ}
    {ρ : σ → σ → ℝ} {r : σ} (htree : IsRootedTree step r) :
    ∃! M : σ → ℝ, IsStateAccount step u ρ r M := by
  have hroot : Rooted step r := htree.1
  have hpi : PathIndependent step u ρ r := by
    intro t p q
    exact account_eq_of_rootedTree htree p q
  refine ⟨stateAccountOfPathIndependent step u ρ r hroot hpi,
    isStateAccount_stateAccountOfPathIndependent hroot hpi, ?_⟩
  intro M hM
  exact isStateAccount_unique hroot hM
    (isStateAccount_stateAccountOfPathIndependent hroot hpi)

/-! ### A diamond where no state-only account exists -/

namespace Diamond

inductive State : Type
  | root | left | right | leaf
  deriving DecidableEq

open State

instance : Fintype State where
  elems := {State.root, State.left, State.right, State.leaf}
  complete := by intro x; cases x <;> simp

/-- The diamond: `root` branches to `left` and `right`, and both join at `leaf`. -/
inductive Step : State → State → Prop
  | rootLeft : Step .root .left
  | rootRight : Step .root .right
  | leftLeaf : Step .left .leaf
  | rightLeaf : Step .right .leaf

/-- The height of the diamond, decreasing strictly along every edge. -/
def height : State → ℕ
  | .root => 2
  | .left => 1
  | .right => 1
  | .leaf => 0

theorem acyclic : SafeAgents.TwoRatesFinite.Acyclic Step :=
  SafeAgents.TwoRatesFinite.acyclic_of_rank (rank := height) (by
    intro s t h
    cases h <;> norm_num [height])

theorem rooted : Rooted Step State.root := by
  intro t
  cases t with
  | root => exact ⟨FinitePlay.start (step := Step) State.root⟩
  | left => exact ⟨(FinitePlay.start (step := Step) State.root).extend Step.rootLeft⟩
  | right => exact ⟨(FinitePlay.start (step := Step) State.root).extend Step.rootRight⟩
  | leaf => exact ⟨((FinitePlay.start (step := Step) State.root).extend
      Step.rootLeft).extend Step.leftLeaf⟩

/-- Every state receives increment `0` except `right`, which receives increment `1`. -/
def u : State → ℝ
  | .right => 1
  | _ => 0

/-- Every edge of the diamond has factor `1`. -/
def rho : State → State → ℝ := fun _ _ => 1

/-- The left path `root → left → leaf`. -/
def leftPath : FinitePlay Step .root .leaf :=
  ((FinitePlay.start (step := Step) .root).extend .rootLeft).extend .leftLeaf

/-- The right path `root → right → leaf`. -/
def rightPath : FinitePlay Step .root .leaf :=
  ((FinitePlay.start (step := Step) .root).extend .rootRight).extend .rightLeaf

theorem leftPath_account : leftPath.account u rho = 0 := by
  norm_num [leftPath, u, rho]

theorem rightPath_account : rightPath.account u rho = 1 := by
  norm_num [rightPath, u, rho]

/-- The two paths to `leaf` accumulate different accounts: `0` on the left and `1` on the
right. -/
theorem leftPath_account_ne_rightPath_account :
    leftPath.account u rho ≠ rightPath.account u rho := by
  rw [leftPath_account, rightPath_account]
  norm_num

/-- **The four edge equations of the diamond are already inconsistent**, without any root
initial condition: the left edge gives `m leaf = m root` and the right edge gives
`m leaf = 1 + m root`. -/
theorem not_exists_edgeRule :
    ¬ ∃ M : State → ℝ, ∀ s t : State, Step s t → M t = u t + rho s t * M s := by
  rintro ⟨M, hM⟩
  have hRL := hM .root .left .rootLeft
  have hRR := hM .root .right .rootRight
  have hLL := hM .left .leaf .leftLeaf
  have hLR := hM .right .leaf .rightLeaf
  norm_num [u, rho] at hRL hRR hLL hLR
  linarith

/-- **On a diamond with two paths of different accumulated account, no state-only account
satisfies the step rule on all edges** (even before imposing the root value `M root = u root`). -/
theorem not_exists_isStateAccount :
    ¬ ∃ M : State → ℝ, IsStateAccount Step u rho .root M := by
  rintro ⟨M, hM⟩
  exact not_exists_edgeRule ⟨M, hM.2⟩

end Diamond

/-! ### The criterion on a rooted finite acyclic model -/

/-- **Path-agreement criterion on a rooted finite acyclic model**: in a finite acyclic model
`step` rooted at `r`, a state-only account satisfying the step rule on every edge exists exactly
when every two finite paths from `r` to the same state carry the same accumulated account.

Finiteness and acyclicity are part of the intended finite one-player model; the equivalence itself
only uses rootedness (`exists_isStateAccount_iff_pathIndependent`). -/
theorem exists_isStateAccount_iff_pathIndependent_of_finite_acyclic {step : σ → σ → Prop}
    [Fintype σ] (_hacyc : SafeAgents.TwoRatesFinite.Acyclic step)
    {u : σ → ℝ} {ρ : σ → σ → ℝ} {r : σ} (hroot : Rooted step r) :
    (∃ M : σ → ℝ, IsStateAccount step u ρ r M) ↔ PathIndependent step u ρ r :=
  exists_isStateAccount_iff_pathIndependent hroot

/-- The finite-DAG criterion detects the inconsistent diamond: the two paths to `leaf` have
accounts `0` and `1`, so by `exists_isStateAccount_iff_pathIndependent_of_finite_acyclic` no
state account exists. -/
theorem Diamond.not_exists_isStateAccount_of_criterion :
    ¬ ∃ M : Diamond.State → ℝ,
      IsStateAccount Diamond.Step Diamond.u Diamond.rho Diamond.State.root M := by
  intro h
  have hpi : PathIndependent Diamond.Step Diamond.u Diamond.rho Diamond.State.root :=
    (exists_isStateAccount_iff_pathIndependent_of_finite_acyclic
      (step := Diamond.Step) Diamond.acyclic
      (u := Diamond.u) (ρ := Diamond.rho) (r := Diamond.State.root) Diamond.rooted).1 h
  exact Diamond.leftPath_account_ne_rightPath_account
    (hpi Diamond.State.leaf Diamond.leftPath Diamond.rightPath)

end SafeAgents.TwoRates.StatePathAccount
