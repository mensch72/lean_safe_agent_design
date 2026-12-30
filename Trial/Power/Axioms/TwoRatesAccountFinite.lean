import Trial.Power.Axioms.TwoRatesAccount

/-!
# Accounts on finite plays and height-bounded hierarchies

`FinitePlay step s t` is a finite play from `s` to `t`, built by appending one edge at a
time. For state increments `u` and edge factors `ρ`, `FinitePlay.account` starts at `u s`
and obeys `m' = u v + ρ t v * m` when an edge `t → v` is appended. In the model of
`notes/two-rates.md`, Section 9, an edge with weight `w`, forecast probability `p` and
duration `D` uses `ρ t v = w / (exp (-ωr * D) * p)`.

The main bound is explicit: if `0 ≤ u ≤ M` and `0 ≤ ρ ≤ R`, a play of length `n` has
account at most `M * ∑ i ∈ Finset.range (n + 1), R ^ i`. If every edge strictly decreases
a natural-number height and the initial height is at most `N`, the same bound with `n = N`
applies uniformly to every play. A strict height also rules out positive-length cycles.
-/

namespace SafeAgents.TwoRates.FiniteHeightAccount

universe u

variable {σ : Type u} 

/-- A finite directed play, with append (`extend`) rather than prepend as the recursive
constructor. The endpoints are indices, so every play carries its source and target. -/
inductive FinitePlay (step : σ → σ → Prop) : σ → σ → Type u where
  | start (s : σ) : FinitePlay step s s
  | extend {s t v : σ} (p : FinitePlay step s t) (h : step t v) : FinitePlay step s v

/-- The explicit finite-horizon bound `M * (1 + R + ... + R^N)`. -/
noncomputable def horizonBound (M R : ℝ) (N : ℕ) : ℝ :=
  M * SafeAgents.TwoRates.geomSum R (N + 1)

namespace FinitePlay

variable {step : σ → σ → Prop}

/-- Number of edges in a finite play. -/
def length {s t : σ} : FinitePlay step s t → ℕ
  | .start _ => 0
  | .extend p _ => p.length + 1

/-- The account carried along a finite play. The factor `ρ t v` belongs to the appended
edge `t → v`; the increment `u v` is received at its target. -/
noncomputable def account (u : σ → ℝ) (ρ : σ → σ → ℝ) {s t : σ}
    (p : FinitePlay step s t) : ℝ :=
  FinitePlay.recOn p (motive := fun _ _ => ℝ) (u s)
    (fun {t v} _ _ ih => u v + ρ t v * ih)

@[simp] theorem account_start (u : σ → ℝ) (ρ : σ → σ → ℝ) (s : σ) :
    (FinitePlay.start (step := step) s).account u ρ = u s := rfl

@[simp] theorem account_extend (u : σ → ℝ) (ρ : σ → σ → ℝ) {s t v : σ}
    (p : FinitePlay step s t) (h : step t v) :
    (p.extend h).account u ρ = u v + ρ t v * p.account u ρ := rfl

@[simp] theorem length_start (s : σ) :
    (FinitePlay.start (step := step) s).length = 0 := rfl

@[simp] theorem length_extend {s t v : σ} (p : FinitePlay step s t) (h : step t v) :
    (p.extend h).length = p.length + 1 := rfl

/-- Nonnegative increments and edge factors give a nonnegative account. -/
theorem account_nonneg (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (hu : ∀ s, 0 ≤ u s) (hρ : ∀ s t, 0 ≤ ρ s t) {s t : σ}
    (p : FinitePlay step s t) : 0 ≤ p.account u ρ := by
  induction p with
  | start => exact hu _
  | extend p h ih =>
    rw [account_extend]
    exact add_nonneg (hu _) (mul_nonneg (hρ _ _) ih)

/-- **Finite-horizon account bound.** For `0 ≤ u ≤ M` and `0 ≤ ρ ≤ R`, induction on
the play gives `account ≤ horizonBound M R n`, where `n` is the number of edges. -/
theorem account_le_horizonBound (u : σ → ℝ) (ρ : σ → σ → ℝ) {M R : ℝ}
    (hu : ∀ s, 0 ≤ u s) (huM : ∀ s, u s ≤ M) (hR : 0 ≤ R)
    (hρ : ∀ s t, 0 ≤ ρ s t) (hρR : ∀ s t, ρ s t ≤ R) {s t : σ}
    (p : FinitePlay step s t) : p.account u ρ ≤ horizonBound M R p.length := by
  induction p with
  | start =>
    simpa [horizonBound, SafeAgents.TwoRates.geomSum] using huM _
  | @extend t v p h ih =>
    rw [account_extend, length_extend]
    calc
      u v + ρ t v * p.account u ρ ≤ M + R * horizonBound M R p.length :=
        add_le_add (huM v)
          (mul_le_mul (hρR t v) ih (account_nonneg u ρ hu hρ p) hR)
      _ = horizonBound M R (p.length + 1) := by
        simp only [horizonBound]
        conv_rhs => rw [SafeAgents.TwoRates.geomSum_succ_eq]
        ring

end FinitePlay

theorem horizonBound_eq_sum (M R : ℝ) (N : ℕ) :
    horizonBound M R N = M * ∑ i ∈ Finset.range (N + 1), R ^ i := by
  rfl

theorem horizonBound_mono {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) {m n : ℕ}
    (hmn : m ≤ n) : horizonBound M R m ≤ horizonBound M R n := by
  unfold horizonBound
  apply mul_le_mul_of_nonneg_left _ hM
  exact SafeAgents.TwoRates.geomSum_mono hR (by omega)

/-- A strict height function rules out directed cycles and bounds every play's length. -/
def HeightStrict (step : σ → σ → Prop) (height : σ → ℕ) : Prop :=
  ∀ {s t : σ}, step s t → height t < height s

namespace FinitePlay

variable {step : σ → σ → Prop}

/-- The strongest length invariant used for the height argument: appending an edge adds
one to the length and strictly decreases the terminal height. -/
theorem length_add_height_le {height : σ → ℕ} (hheight : HeightStrict step height)
    {s t : σ} (p : FinitePlay step s t) : p.length + height t ≤ height s := by
  induction p with
  | start => simp
  | @extend t v p h ih =>
    have hlt : height v < height t := hheight h
    simp only [length_extend]
    omega

theorem length_le_height_sub {height : σ → ℕ} (hheight : HeightStrict step height)
    {s t : σ} (p : FinitePlay step s t) : p.length ≤ height s - height t := by
  have h := length_add_height_le (step := step) (height := height) hheight p
  omega

theorem length_le_height {height : σ → ℕ} (hheight : HeightStrict step height)
    {s t : σ} (p : FinitePlay step s t) : p.length ≤ height s := by
  have h := length_add_height_le (step := step) (height := height) hheight p
  omega

/-- A closed play under a strict height has no edges; hence positive-length directed cycles
are impossible. -/
theorem length_eq_zero_of_cycle {height : σ → ℕ} (hheight : HeightStrict step height)
    {s : σ} (p : FinitePlay step s s) : p.length = 0 := by
  have h := length_add_height_le (step := step) (height := height) hheight p
  omega

/-- **Uniform bound on a height-bounded hierarchy.** If the initial height is at most `N`,
every play from that state has account at most `horizonBound M R N`. By
`horizonBound_eq_sum`, this is the explicit expression
`M * ∑ i ∈ Finset.range (N + 1), R ^ i`. -/
theorem account_le_horizonBound_of_height_le (u : σ → ℝ) (ρ : σ → σ → ℝ)
    {M R : ℝ} {height : σ → ℕ} {N : ℕ} {s t : σ} (hu : ∀ s, 0 ≤ u s)
    (huM : ∀ s, u s ≤ M) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hρ : ∀ s t, 0 ≤ ρ s t) (hρR : ∀ s t, ρ s t ≤ R)
    (hheight : HeightStrict step height) (hsN : height s ≤ N)
    (p : FinitePlay step s t) : p.account u ρ ≤ horizonBound M R N := by
  calc
    p.account u ρ ≤ horizonBound M R p.length :=
      account_le_horizonBound u ρ hu huM hR hρ hρR p
    _ ≤ horizonBound M R (height s) :=
      horizonBound_mono hM hR
        (length_le_height (step := step) (height := height) hheight p)
    _ ≤ horizonBound M R N := horizonBound_mono hM hR hsN

/-- **Contracting factors.** If `0 ≤ R < 1`, the account on every finite play is bounded
by `M / (1 - R)`, independently of the play length or hierarchy height. -/
theorem account_le_inv (u : σ → ℝ) (ρ : σ → σ → ℝ) {M R : ℝ}
    (hu : ∀ s, 0 ≤ u s) (huM : ∀ s, u s ≤ M) (hM : 0 ≤ M)
    (hR : 0 ≤ R) (hR1 : R < 1) (hρ : ∀ s t, 0 ≤ ρ s t)
    (hρR : ∀ s t, ρ s t ≤ R) {s t : σ} (p : FinitePlay step s t) :
    p.account u ρ ≤ M * (1 / (1 - R)) := by
  calc
    p.account u ρ ≤ horizonBound M R p.length :=
      account_le_horizonBound u ρ hu huM hR hρ hρR p
    _ ≤ M * (1 / (1 - R)) := by
      unfold horizonBound
      exact mul_le_mul_of_nonneg_left
        (SafeAgents.TwoRates.geomSum_le_inv hR hR1 (p.length + 1)) hM

end FinitePlay

/- A diamond DAG. Both branches have two edges; with `u = 1` and `ρ = 2`, both accounts
and the general height bound equal `7`. Thus the bound is non-vacuous and sharp here,
even though every edge factor is greater than one. -/
namespace BranchingExample

inductive State where
  | root | left | right | leaf

inductive Step : State → State → Prop where
  | rootLeft : Step .root .left
  | rootRight : Step .root .right
  | leftLeaf : Step .left .leaf
  | rightLeaf : Step .right .leaf

def height : State → ℕ
  | .root => 2
  | .left => 1
  | .right => 1
  | .leaf => 0

theorem heightStrict : HeightStrict Step height := by
  intro s t h
  cases h <;> norm_num [height]

def u : State → ℝ := fun _ => 1

def ρ : State → State → ℝ := fun _ _ => 2

def leftPlay : FinitePlay Step .root .leaf :=
  ((FinitePlay.start (step := Step) .root).extend .rootLeft).extend .leftLeaf

def rightPlay : FinitePlay Step .root .leaf :=
  ((FinitePlay.start (step := Step) .root).extend .rootRight).extend .rightLeaf

theorem leftPlay_length : leftPlay.length = 2 := by rfl

theorem rightPlay_length : rightPlay.length = 2 := by rfl

theorem leftPlay_account : leftPlay.account u ρ = 7 := by
  norm_num [leftPlay, u, ρ]

theorem rightPlay_account : rightPlay.account u ρ = 7 := by
  norm_num [rightPlay, u, ρ]

theorem horizonBound_eq_seven : horizonBound 1 2 2 = 7 := by
  norm_num [horizonBound, SafeAgents.TwoRates.geomSum, Finset.sum_range_succ]

theorem leftPlay_account_le : leftPlay.account u ρ ≤ horizonBound 1 2 2 := by
  exact FinitePlay.account_le_horizonBound_of_height_le u ρ
    (M := 1) (R := 2) (height := height) (N := 2) (s := .root) (t := .leaf)
    (fun _ => by norm_num [u]) (fun _ => by norm_num [u])
    (by norm_num) (by norm_num)
    (fun _ _ => by norm_num [ρ]) (fun _ _ => by norm_num [ρ])
    heightStrict (by norm_num [height]) leftPlay

theorem leftPlay_account_eq_bound : leftPlay.account u ρ = horizonBound 1 2 2 := by
  rw [leftPlay_account, horizonBound_eq_seven]

end BranchingExample

end SafeAgents.TwoRates.FiniteHeightAccount
