import Trial.Power.Axioms.TwoRatesInitialAccount

/-!
# Section 9: the step-by-step account rule as a finite telescope

The account rule in `notes/two-rates.md`, Section 9, carries a value `m` along a
play and updates it at each step by adding the step's credit.  This file
formalises the abstract rule behind that reading, in additive form:

* `PathRule Φ c a rest` says that along the finite path starting at `a` with
  subsequent vertices `rest`, every step `s → t` obeys
  `Φ t ≤ Φ s + c s t`.
* `telescoping_le_of_pathRule` proves the local-to-global rule: at the endpoint
  of any such path, `Φ endpoint ≤ Φ a + pathCost c a rest`.
* `telescoping_identity` is the exact defect identity
  `Φ endpoint = Φ a + pathCost + pathDefect`; it shows the local rule is
  sharp: the inequality is an equality exactly when every step is exact
  (`telescoping_eq_iff_pathRuleEq`).
* `pathCost_append` and `pathRule_append_iff` show the account is compositional
  when a path is split, so a collection of local step accounts produces an
  account for every concatenated play.
* The `Sequence` section specialises to `m (k+1) ≤ m k + u k`, giving
  `seq_step_account_le`, the equality criterion `seq_step_account_eq_iff`,
  and the link to the existing `accountFrom` recursion with factor one
  (`accountFrom_one_eq`, `accountFrom_one_bounds_of_step`).

Everything is stated for arbitrary real potentials and real step costs; no
positivity of the costs is needed for the telescope.
-/

namespace SafeAgents.TwoRates.SectionNineStepRule

open scoped BigOperators

universe u

variable {α : Type u}

/-- Total cost of a finite path starting at `a`, with subsequent vertices `rest`. -/
def pathCost (c : α → α → ℝ) : α → List α → ℝ
  | _, [] => 0
  | s, t :: rest => c s t + pathCost c t rest

/-- Endpoint of the finite path starting at `a` with subsequent vertices `rest`. -/
def pathEnd (a : α) : List α → α
  | [] => a
  | t :: rest => pathEnd t rest

/-- The step-by-step account rule along a finite path: at every adjacent pair
`s, t`, the potential increases by at most the step cost `c s t`. -/
def PathRule (Φ : α → ℝ) (c : α → α → ℝ) : α → List α → Prop
  | _, [] => True
  | s, t :: rest => Φ t ≤ Φ s + c s t ∧ PathRule Φ c t rest

/-- The equality version of the step-by-step account rule. -/
def PathRuleEq (Φ : α → ℝ) (c : α → α → ℝ) : α → List α → Prop
  | _, [] => True
  | s, t :: rest => Φ t = Φ s + c s t ∧ PathRuleEq Φ c t rest

/-- The defect of one step `s → t`: positive when the local upper bound fails,
zero when the step is exact, negative when the potential increases by less
than its credit. -/
def stepDefect (Φ : α → ℝ) (c : α → α → ℝ) (s t : α) : ℝ :=
  Φ t - Φ s - c s t

/-- Total defect along a finite path. -/
def pathDefect (Φ : α → ℝ) (c : α → α → ℝ) : α → List α → ℝ
  | _, [] => 0
  | s, t :: rest => stepDefect Φ c s t + pathDefect Φ c t rest

@[simp] theorem pathCost_nil (c : α → α → ℝ) (a : α) :
    pathCost c a [] = 0 := rfl

@[simp] theorem pathCost_cons (c : α → α → ℝ) (a t : α) (rest : List α) :
    pathCost c a (t :: rest) = c a t + pathCost c t rest := rfl

@[simp] theorem pathEnd_nil (a : α) : pathEnd a [] = a := rfl

@[simp] theorem pathEnd_cons (a t : α) (rest : List α) :
    pathEnd a (t :: rest) = pathEnd t rest := rfl

@[simp] theorem pathDefect_nil (Φ : α → ℝ) (c : α → α → ℝ) (a : α) :
    pathDefect Φ c a [] = 0 := rfl

@[simp] theorem pathDefect_cons (Φ : α → ℝ) (c : α → α → ℝ) (a t : α)
    (rest : List α) :
    pathDefect Φ c a (t :: rest) =
      stepDefect Φ c a t + pathDefect Φ c t rest := rfl

@[simp] theorem pathRule_nil (Φ : α → ℝ) (c : α → α → ℝ) (a : α) :
    PathRule Φ c a [] := trivial

@[simp] theorem pathRule_cons (Φ : α → ℝ) (c : α → α → ℝ) (a t : α)
    (rest : List α) :
    PathRule Φ c a (t :: rest) ↔
      Φ t ≤ Φ a + c a t ∧ PathRule Φ c t rest := Iff.rfl

@[simp] theorem pathRuleEq_nil (Φ : α → ℝ) (c : α → α → ℝ) (a : α) :
    PathRuleEq Φ c a [] := trivial

@[simp] theorem pathRuleEq_cons (Φ : α → ℝ) (c : α → α → ℝ) (a t : α)
    (rest : List α) :
    PathRuleEq Φ c a (t :: rest) ↔
      Φ t = Φ a + c a t ∧ PathRuleEq Φ c t rest := Iff.rfl

/-- The total defect is the endpoint difference minus the total cost. -/
theorem pathDefect_eq (Φ : α → ℝ) (c : α → α → ℝ) (a : α)
    (rest : List α) :
    pathDefect Φ c a rest =
      Φ (pathEnd a rest) - Φ a - pathCost c a rest := by
  induction rest generalizing a with
  | nil => simp [pathDefect, pathEnd, pathCost]
  | cons t rest ih =>
      simp only [pathDefect_cons, stepDefect, pathCost_cons, pathEnd_cons]
      rw [ih t]
      ring

/-- **Exact defect identity**: the endpoint potential equals the initial
potential, plus the total step cost, plus the total defect. -/
theorem telescoping_identity (Φ : α → ℝ) (c : α → α → ℝ) (a : α)
    (rest : List α) :
    Φ (pathEnd a rest) =
      Φ a + pathCost c a rest + pathDefect Φ c a rest := by
  have h := pathDefect_eq Φ c a rest
  linarith

/-- Every step satisfying the local account rule makes the total defect
nonpositive. -/
theorem pathDefect_nonpos_of_pathRule (Φ : α → ℝ) (c : α → α → ℝ)
    {a : α} {rest : List α} (h : PathRule Φ c a rest) :
    pathDefect Φ c a rest ≤ 0 := by
  induction rest generalizing a with
  | nil => simp
  | cons t rest ih =>
      rw [pathRule_cons] at h
      rcases h with ⟨hstep, hrest⟩
      have hd : stepDefect Φ c a t ≤ 0 := by
        unfold stepDefect
        linarith
      have ht : pathDefect Φ c t rest ≤ 0 := ih hrest
      simp only [pathDefect_cons]
      linarith

/-- **Local-to-global account rule**: if every step along the path obeys
`Φ t ≤ Φ s + c s t`, then the endpoint obeys the accumulated account bound. -/
theorem telescoping_le_of_pathRule (Φ : α → ℝ) (c : α → α → ℝ)
    {a : α} {rest : List α} (h : PathRule Φ c a rest) :
    Φ (pathEnd a rest) ≤ Φ a + pathCost c a rest := by
  have hd := pathDefect_nonpos_of_pathRule Φ c h
  have hid := telescoping_identity Φ c a rest
  linarith

/-- Exact local steps imply the telescoping equality. -/
theorem pathRule_of_pathRuleEq (Φ : α → ℝ) (c : α → α → ℝ)
    {a : α} {rest : List α} (h : PathRuleEq Φ c a rest) :
    PathRule Φ c a rest := by
  induction rest generalizing a with
  | nil => trivial
  | cons t rest ih =>
      rw [pathRuleEq_cons] at h
      rcases h with ⟨hstep, hrest⟩
      rw [pathRule_cons]
      exact ⟨le_of_eq hstep, ih hrest⟩

/-- Under the local rule, the total defect vanishes exactly when every step is
exact. -/
theorem pathDefect_eq_zero_iff_pathRuleEq (Φ : α → ℝ) (c : α → α → ℝ)
    {a : α} {rest : List α} (h : PathRule Φ c a rest) :
    pathDefect Φ c a rest = 0 ↔ PathRuleEq Φ c a rest := by
  induction rest generalizing a with
  | nil => simp
  | cons t rest ih =>
      rw [pathRule_cons] at h
      rcases h with ⟨hstep, hrest⟩
      have hd : stepDefect Φ c a t ≤ 0 := by
        unfold stepDefect
        linarith
      have ht : pathDefect Φ c t rest ≤ 0 :=
        pathDefect_nonpos_of_pathRule Φ c hrest
      constructor
      · intro hzero
        simp only [pathDefect_cons] at hzero
        have hd0 : stepDefect Φ c a t = 0 := by linarith
        have ht0 : pathDefect Φ c t rest = 0 := by linarith
        have hstepEq : Φ t = Φ a + c a t := by
          unfold stepDefect at hd0
          linarith
        exact ⟨hstepEq, (ih hrest).mp ht0⟩
      · intro heq
        rw [pathRuleEq_cons] at heq
        rcases heq with ⟨hstepEq, htaileq⟩
        have hd0 : stepDefect Φ c a t = 0 := by
          unfold stepDefect
          linarith
        have ht0 : pathDefect Φ c t rest = 0 := (ih hrest).mpr htaileq
        simp only [pathDefect_cons, hd0, ht0, add_zero]

/-- **Sharpness / equality criterion**: under the local rule, the accumulated
bound is attained exactly when every step is exact. -/
theorem telescoping_eq_iff_pathRuleEq (Φ : α → ℝ) (c : α → α → ℝ)
    {a : α} {rest : List α} (h : PathRule Φ c a rest) :
    Φ (pathEnd a rest) = Φ a + pathCost c a rest ↔ PathRuleEq Φ c a rest := by
  rw [telescoping_identity Φ c a rest]
  have hiff : Φ a + pathCost c a rest + pathDefect Φ c a rest =
      Φ a + pathCost c a rest ↔ pathDefect Φ c a rest = 0 := by
    constructor <;> intro h' <;> linarith
  exact hiff.trans (pathDefect_eq_zero_iff_pathRuleEq Φ c h)

/-- Exact steps give the telescoping equality. -/
theorem telescoping_eq_of_pathRuleEq (Φ : α → ℝ) (c : α → α → ℝ)
    {a : α} {rest : List α} (h : PathRuleEq Φ c a rest) :
    Φ (pathEnd a rest) = Φ a + pathCost c a rest :=
  (telescoping_eq_iff_pathRuleEq Φ c (pathRule_of_pathRuleEq Φ c h)).mpr h

/-- The rule is sharp at one step: if the local inequality fails for an edge
`s → t`, the telescoping upper bound already fails for the one-edge path. -/
theorem oneStep_bound_fails_of_not_pathRule (Φ : α → ℝ) (c : α → α → ℝ)
    {s t : α} (h : ¬ Φ t ≤ Φ s + c s t) :
    ¬ Φ (pathEnd s [t]) ≤ Φ s + pathCost c s [t] := by
  simpa [pathEnd, pathCost] using h

/-- Endpoint of a concatenated path. -/
theorem pathEnd_append (a : α) (l₁ l₂ : List α) :
    pathEnd a (l₁ ++ l₂) = pathEnd (pathEnd a l₁) l₂ := by
  induction l₁ generalizing a with
  | nil => simp
  | cons t l₁ ih =>
      simp only [List.cons_append, pathEnd_cons]
      exact ih t

/-- Costs add under path concatenation. -/
theorem pathCost_append (c : α → α → ℝ) (a : α) (l₁ l₂ : List α) :
    pathCost c a (l₁ ++ l₂) =
      pathCost c a l₁ + pathCost c (pathEnd a l₁) l₂ := by
  induction l₁ generalizing a with
  | nil => simp
  | cons t l₁ ih =>
      simp only [List.cons_append, pathCost_cons, pathEnd_cons]
      rw [ih t]
      ring

/-- Defects add under path concatenation. -/
theorem pathDefect_append (Φ : α → ℝ) (c : α → α → ℝ) (a : α)
    (l₁ l₂ : List α) :
    pathDefect Φ c a (l₁ ++ l₂) =
      pathDefect Φ c a l₁ + pathDefect Φ c (pathEnd a l₁) l₂ := by
  induction l₁ generalizing a with
  | nil => simp
  | cons t l₁ ih =>
      simp only [List.cons_append, pathDefect_cons, pathEnd_cons]
      rw [ih t]
      ring

/-- Compositionality of the step-by-step account rule under concatenation. -/
theorem pathRule_append_iff (Φ : α → ℝ) (c : α → α → ℝ) (a : α)
    (l₁ l₂ : List α) :
    PathRule Φ c a (l₁ ++ l₂) ↔
      PathRule Φ c a l₁ ∧ PathRule Φ c (pathEnd a l₁) l₂ := by
  induction l₁ generalizing a with
  | nil => simp
  | cons t l₁ ih =>
      simp only [List.cons_append, pathEnd_cons, pathRule_cons]
      constructor
      · intro h
        rcases h with ⟨hstep, hrest⟩
        rcases (ih t).mp hrest with ⟨h1, h2⟩
        exact ⟨⟨hstep, h1⟩, h2⟩
      · intro h
        rcases h with ⟨⟨hstep, h1⟩, h2⟩
        exact ⟨hstep, (ih t).mpr ⟨h1, h2⟩⟩

/-- If every edge of a finite path satisfies the local rule, the whole path
does. -/
theorem pathRule_append (Φ : α → ℝ) (c : α → α → ℝ) {a : α}
    {l₁ l₂ : List α} (h₁ : PathRule Φ c a l₁)
    (h₂ : PathRule Φ c (pathEnd a l₁) l₂) :
    PathRule Φ c a (l₁ ++ l₂) :=
  (pathRule_append_iff Φ c a l₁ l₂).mpr ⟨h₁, h₂⟩

/-- A uniform per-step bound `c s t ≤ C` bounds the total cost of a path by
its length times `C`. -/
theorem pathCost_le_length_mul {c : α → α → ℝ} {C : ℝ}
    (hC : ∀ s t : α, c s t ≤ C) (a : α) (rest : List α) :
    pathCost c a rest ≤ (rest.length : ℝ) * C := by
  induction rest generalizing a with
  | nil => simp
  | cons t rest ih =>
      simp only [List.length_cons, pathCost_cons]
      have hstep : c a t ≤ C := hC a t
      have htail : pathCost c t rest ≤ (rest.length : ℝ) * C := ih t
      have hlen : ((rest.length + 1 : ℕ) : ℝ) * C =
          (rest.length : ℝ) * C + C := by
        push_cast
        ring
      linarith

/-- A uniform per-step credit gives a length-times-credit account bound. -/
theorem telescoping_le_uniform_of_pathRule (Φ : α → ℝ) (c : α → α → ℝ)
    {a : α} {rest : List α} {C : ℝ} (h : PathRule Φ c a rest)
    (hC : ∀ s t : α, c s t ≤ C) :
    Φ (pathEnd a rest) ≤ Φ a + (rest.length : ℝ) * C := by
  have h1 := telescoping_le_of_pathRule Φ c h
  have h2 := pathCost_le_length_mul hC a rest
  linarith

/-- The exact one-step potential difference, used as a step account. -/
def exactCost (Φ : α → ℝ) (s t : α) : ℝ :=
  Φ t - Φ s

/-- The exact difference account satisfies the step rule with equality at
every step. -/
theorem pathRuleEq_exactCost (Φ : α → ℝ) (a : α) (rest : List α) :
    PathRuleEq Φ (exactCost Φ) a rest := by
  induction rest generalizing a with
  | nil => trivial
  | cons t rest ih =>
      rw [pathRuleEq_cons]
      exact ⟨by unfold exactCost; ring, ih t⟩

/-- The path cost of the exact difference account is the potential
difference between the endpoint and the start. -/
theorem pathCost_exactCost (Φ : α → ℝ) (a : α) (rest : List α) :
    pathCost (exactCost Φ) a rest = Φ (pathEnd a rest) - Φ a := by
  have h := telescoping_eq_of_pathRuleEq Φ (exactCost Φ)
    (pathRuleEq_exactCost Φ a rest)
  linarith

/-- **Sharpness of the account rule**: the potential rise along the path is a
lower bound for every admissible step account.  The exact difference account
attains this bound. -/
theorem potentialDifference_le_pathCost_of_pathRule (Φ : α → ℝ)
    (c : α → α → ℝ) {a : α} {rest : List α} (h : PathRule Φ c a rest) :
    Φ (pathEnd a rest) - Φ a ≤ pathCost c a rest := by
  have h1 := telescoping_le_of_pathRule Φ c h
  linarith

section Sequence

open SafeAgents.TwoRates.Section9InitialAccount

/-- The defect of a sequence step `k → k+1`. -/
def seqDefect (m u : ℕ → ℝ) (k : ℕ) : ℝ :=
  m (k + 1) - m k - u k

/-- For an arbitrary sequence `m`, the endpoint is the initial value plus the
summed credits plus the summed step defects. -/
theorem seq_telescoping_identity (m u : ℕ → ℝ) (N : ℕ) :
    m N = m 0 + (∑ k ∈ Finset.range N, u k) +
      (∑ k ∈ Finset.range N, seqDefect m u k) := by
  induction N with
  | zero => simp [seqDefect]
  | succ N ih =>
      have hstep : m (N + 1) = m N + u N + seqDefect m u N := by
        unfold seqDefect
        ring
      rw [hstep, ih, Finset.sum_range_succ, Finset.sum_range_succ]
      ring

/-- **Step-by-step account rule in sequence form**: if every step increases
the account by at most its credit `u k`, then the endpoint is at most the
initial account plus the sum of credits. -/
theorem seq_step_account_le {m u : ℕ → ℝ} {N : ℕ}
    (h : ∀ k < N, m (k + 1) ≤ m k + u k) :
    m N ≤ m 0 + ∑ k ∈ Finset.range N, u k := by
  have hdef_nonpos : ∀ k < N, seqDefect m u k ≤ 0 := by
    intro k hk
    unfold seqDefect
    have := h k hk
    linarith
  have hsum_nonpos : (∑ k ∈ Finset.range N, seqDefect m u k) ≤ 0 :=
    Finset.sum_nonpos fun k hk => hdef_nonpos k (Finset.mem_range.mp hk)
  have hid := seq_telescoping_identity m u N
  linarith

/-- A uniform per-step credit `C` gives a length-times-`C` account bound for
sequences. -/
theorem seq_step_account_uniform_le {m : ℕ → ℝ} {C : ℝ} {N : ℕ}
    (h : ∀ k < N, m (k + 1) ≤ m k + C) :
    m N ≤ m 0 + (N : ℝ) * C := by
  have h' := seq_step_account_le (m := m) (u := fun _ => C) (N := N) h
  have hsum : (∑ _k ∈ Finset.range N, C) = (N : ℝ) * C := by
    simp
  simpa [hsum] using h'

/-- Under the local rule, the endpoint bound is attained exactly when every
step is exact. -/
theorem seq_step_account_eq_iff {m u : ℕ → ℝ} {N : ℕ}
    (h : ∀ k < N, m (k + 1) ≤ m k + u k) :
    m N = m 0 + ∑ k ∈ Finset.range N, u k ↔
      ∀ k < N, m (k + 1) = m k + u k := by
  constructor
  · intro heq
    have hid := seq_telescoping_identity m u N
    have hsumzero : (∑ k ∈ Finset.range N, seqDefect m u k) = 0 := by
      linarith
    have hdef_nonpos : ∀ k ∈ Finset.range N, seqDefect m u k ≤ 0 := by
      intro k hk
      unfold seqDefect
      have := h k (Finset.mem_range.mp hk)
      linarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonpos hdef_nonpos).mp hsumzero
    intro k hk
    have hk0 : seqDefect m u k = 0 := hzero k (Finset.mem_range.mpr hk)
    unfold seqDefect at hk0
    linarith
  · intro hk
    have hdef_zero : ∀ k < N, seqDefect m u k = 0 := by
      intro k hk'
      unfold seqDefect
      have := hk k hk'
      linarith
    have hsum_zero : (∑ k ∈ Finset.range N, seqDefect m u k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      exact hdef_zero k (Finset.mem_range.mp hk)
    rw [seq_telescoping_identity m u N, hsum_zero, add_zero]

/-- The existing `accountFrom` recursion with factor one is the additive
account `m₀ + ∑ u (k+1)`. -/
theorem accountFrom_one_eq (u : ℕ → ℝ) (m₀ : ℝ) (N : ℕ) :
    accountFrom (fun _ => (1 : ℝ)) u m₀ N =
      m₀ + ∑ k ∈ Finset.range N, u (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [accountFrom_succ, ih, Finset.sum_range_succ]
      ring

/-- The factor-one `accountFrom` account bounds any sequence that obeys the
step-by-step rule with credits `u (k+1)`. -/
theorem accountFrom_one_bounds_of_step {m u : ℕ → ℝ} {m₀ : ℝ} {N : ℕ}
    (h0 : m 0 = m₀)
    (hstep : ∀ k < N, m (k + 1) ≤ m k + u (k + 1)) :
    m N ≤ accountFrom (fun _ => (1 : ℝ)) u m₀ N := by
  rw [accountFrom_one_eq]
  have h := seq_step_account_le (m := m) (u := fun k => u (k + 1)) (N := N)
    (fun k hk => hstep k hk)
  simpa [h0] using h

/-- `accountFrom` is nonnegative when its factors, credits and initial account
are nonnegative. -/
theorem accountFrom_nonneg (ρ u : ℕ → ℝ) {m₀ : ℝ}
    (hρ : ∀ n, 0 ≤ ρ n) (hu : ∀ n, 0 ≤ u n) (hm₀ : 0 ≤ m₀) :
    ∀ N : ℕ, 0 ≤ accountFrom ρ u m₀ N := by
  intro N
  induction N with
  | zero => simpa using hm₀
  | succ N ih =>
      rw [accountFrom_succ]
      exact add_nonneg (hu (N + 1)) (mul_nonneg (hρ N) ih)

/-- If every Section 9 step factor is at most one and the account stays
nonnegative, the multiplicative `accountFrom` account is bounded by the
additive step-by-step account `m₀ + ∑ u (k+1)`. -/
theorem accountFrom_le_additive_of_factor_le_one (ρ u : ℕ → ℝ) {m₀ : ℝ}
    (hρ0 : ∀ n, 0 ≤ ρ n) (hρ1 : ∀ n, ρ n ≤ 1)
    (hu : ∀ n, 0 ≤ u n) (hm₀ : 0 ≤ m₀) (N : ℕ) :
    accountFrom ρ u m₀ N ≤ m₀ + ∑ k ∈ Finset.range N, u (k + 1) := by
  have hnonneg : ∀ k, 0 ≤ accountFrom ρ u m₀ k :=
    accountFrom_nonneg ρ u hρ0 hu hm₀
  have hstep : ∀ k < N, accountFrom ρ u m₀ (k + 1) ≤
      accountFrom ρ u m₀ k + u (k + 1) := by
    intro k _hk
    rw [accountFrom_succ]
    have hmul : ρ k * accountFrom ρ u m₀ k ≤
        1 * accountFrom ρ u m₀ k :=
      mul_le_mul_of_nonneg_right (hρ1 k) (hnonneg k)
    linarith
  have h := seq_step_account_le (m := accountFrom ρ u m₀)
    (u := fun k => u (k + 1)) (N := N) hstep
  simpa using h

/-- Linear potential and unit credits attain the step-by-step bound. -/
theorem linear_seq_example :
    ((3 : ℕ) : ℝ) =
      ((0 : ℕ) : ℝ) + ∑ _k ∈ Finset.range 3, (1 : ℝ) := by
  simp

/-- Without the local rule the telescoping bound can fail: the quadratic
potential with unit credits jumps from `0` to `4` over two steps while the
credit sums to `2`. -/
theorem quadratic_seq_bound_fails :
    ¬ ((fun k : ℕ => (k : ℝ) ^ 2) 2 ≤
        (fun k : ℕ => (k : ℝ) ^ 2) 0 + ∑ _k ∈ Finset.range 2, (1 : ℝ)) := by
  simp
  norm_num

end Sequence

end SafeAgents.TwoRates.SectionNineStepRule
