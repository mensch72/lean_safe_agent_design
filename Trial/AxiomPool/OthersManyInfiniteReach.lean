import Trial.AxiomPool.OthersInfiniteReach

/-!
# Many independent sides in an infinite reachability play

`ManyArena` has one distinguished side and `k` other sides.  At every round the
distinguished side chooses `a : A` and the other sides choose a dependent profile
`b : ∀ i, B i`; the play continues at `step s a b` and need never end.  Strategies
may use the current state and the whole public history of previous joint actions.
An opponent strategy profile is a family `τ i`, one function for each side, so the
avoidance strategies constructed below are independent coordinatewise rather than
one correlated coalition plan.

`WinWithin` is an explicitly ranked attractor derivation.  The main results identify
its unbounded version with the least pre-fixed point of the one-step controllable
predecessor and with the existence of a strategy that reaches the target against
every independent public-history opponent strategy profile.  Outside the attractor,
every distinguished-side strategy has an independent opponent profile that avoids
the target at every finite time.

The final example has four sides in total (`k = 3` opponents).  It has a non-target
state from which the distinguished side forces a win in one round, and another from
which three constant independent opponent strategies keep every play away from the
target forever.
-/

namespace SafeAgents.Others.ManyInfiniteReach

open scoped BigOperators
open Classical

variable {S A : Type*} {k : ℕ} {B : Fin k → Type*}

/-- A deterministic infinite-duration arena with one distinguished side and `k`
other sides.  The other sides' action types may differ. -/
structure ManyArena (S A : Type*) (k : ℕ) (B : Fin k → Type*) where
  step : S → A → (∀ i, B i) → S
  target : S → Prop

/-- The public history is the list of previous joint actions, most recent first. -/
abbrev History (A : Type*) {k : ℕ} (B : Fin k → Type*) :=
  List (A × (∀ i, B i))

namespace ManyArena

variable (G : ManyArena S A k B)

/-- The one-step controllable predecessor of a proposed winning region. -/
def Pre (W : S → Prop) (s : S) : Prop :=
  G.target s ∨ ∃ a : A, ∀ b : (∀ i, B i), W (G.step s a b)

/-- An attractor derivation with an explicit rank.  At a non-target state one
action works against every independent opponent action profile.  Summing the
response ranks makes every response strictly decrease the rank. -/
inductive WinWithin (G : ManyArena S A k B) [∀ i, Fintype (B i)] : ℕ → S → Prop
  | target {s : S} (h : G.target s) : WinWithin G 0 s
  | move {s : S} (hs : ¬ G.target s) {a : A} {r : (∀ i, B i) → ℕ}
      (h : ∀ b, WinWithin G (r b) (G.step s a b)) :
      WinWithin G (1 + ∑ b, r b) s

/-- The unbounded attractor: some finite rank suffices. -/
def Winning (G : ManyArena S A k B) [∀ i, Fintype (B i)] (s : S) : Prop :=
  ∃ n, G.WinWithin n s

/-- The least rank of an attractor derivation, or zero outside the attractor. -/
noncomputable def rank (G : ManyArena S A k B) [∀ i, Fintype (B i)] (s : S) : ℕ :=
  if h : G.Winning s then Nat.find h else 0

theorem winWithin_rank (G : ManyArena S A k B) [∀ i, Fintype (B i)] {s : S}
    (h : G.Winning s) : G.WinWithin (G.rank s) s := by
  rw [rank, dite_eq_left h]
  exact Nat.find_spec h

theorem rank_le (G : ManyArena S A k B) [∀ i, Fintype (B i)] {n : ℕ} {s : S}
    (h : G.WinWithin n s) : G.rank s ≤ n := by
  have hw : G.Winning s := ⟨n, h⟩
  rw [rank, dite_eq_left hw]
  exact Nat.find_min' hw h

/-- A good action leads back into the attractor and strictly lowers its rank
against every opponent action profile. -/
def Good (G : ManyArena S A k B) [∀ i, Fintype (B i)] (s : S) (a : A) : Prop :=
  ∀ b, G.Winning (G.step s a b) ∧ G.rank (G.step s a b) < G.rank s

/-- At a non-target attractor state, a least-rank derivation supplies a good action. -/
theorem exists_good (G : ManyArena S A k B) [∀ i, Fintype (B i)] {s : S}
    (hs : ¬ G.target s) (hw : G.Winning s) : ∃ a, G.Good s a := by
  have h := G.winWithin_rank hw
  generalize hn : G.rank s = n at h
  cases h with
  | target ht => exact (hs ht).elim
  | @move s _ a r h =>
      refine ⟨a, fun b => ⟨⟨r b, h b⟩, ?_⟩⟩
      rw [hn]
      calc
        G.rank (G.step s a b) ≤ r b := G.rank_le (h b)
        _ ≤ ∑ b, r b :=
          Finset.single_le_sum (fun i _ => Nat.zero_le (r i)) (Finset.mem_univ b)
        _ < 1 + ∑ b, r b := by omega

/-- The memoryless attractor strategy, choosing a good action at every non-target
attractor state.  Its values elsewhere are irrelevant. -/
noncomputable def strategy (G : ManyArena S A k B) [∀ i, Fintype (B i)] [Nonempty A]
    (s : S) : A :=
  if h : ¬ G.target s ∧ G.Winning s then
    Classical.choose (G.exists_good h.1 h.2)
  else
    Classical.choice inferInstance

theorem strategy_good (G : ManyArena S A k B) [∀ i, Fintype (B i)] [Nonempty A]
    {s : S} (hs : ¬ G.target s) (hw : G.Winning s) : G.Good s (G.strategy s) := by
  rw [strategy, dite_eq_left ⟨hs, hw⟩]
  exact Classical.choose_spec (G.exists_good hs hw)

/-- The joint action selected by public-history strategies at one round. -/
def actions (σ : S → History A B → A)
    (τ : ∀ i, S → History A B → B i) (s : S) (h : History A B) :
    A × (∀ i, B i) :=
  (σ s h, fun i => τ i s h)

/-- One simultaneous round.  Each opponent strategy has its own coordinate; no
joint lottery or correlated coalition plan is used. -/
def next (G : ManyArena S A k B) (σ : S → History A B → A)
    (τ : ∀ i, S → History A B → B i) (s : S) (h : History A B) : S :=
  G.step s (actions σ τ s h).1 (actions σ τ s h).2

/-- The state after `n` rounds, defined whether or not the target has been reached.
The history argument contains the public joint actions before the current state. -/
def play (G : ManyArena S A k B) (σ : S → History A B → A)
    (τ : ∀ i, S → History A B → B i) : ℕ → S → History A B → S
  | 0, s, _ => s
  | n + 1, s, h =>
      G.play σ τ n (G.next σ τ s h) (actions σ τ s h :: h)

/-- From the attractor, the memoryless rank strategy reaches the target against
every independent public-history opponent strategy profile.  Recursion is on the
strictly decreasing rank; the history grows but is irrelevant to the rank. -/
theorem exists_play_target_of_winning (G : ManyArena S A k B) [∀ i, Fintype (B i)]
    [Nonempty A] {s : S} (hw : G.Winning s)
    (τ : ∀ i, S → History A B → B i) (h : History A B) :
    ∃ n, G.target (G.play (fun s _ => G.strategy s) τ n s h) := by
  by_cases hs : G.target s
  · exact ⟨0, hs⟩
  · have hgood := G.strategy_good hs hw
    let a := G.strategy s
    let b : (∀ i, B i) := fun i => τ i s h
    let t := G.step s a b
    have ht : G.Winning t := (hgood b).1
    have hlt : G.rank t < G.rank s := (hgood b).2
    obtain ⟨n, hn⟩ := G.exists_play_target_of_winning (s := t) ht τ ((a, b) :: h)
    refine ⟨n + 1, ?_⟩
    simpa [play, next, actions, a, b, t] using hn
termination_by G.rank s
decreasing_by exact hlt

/-- Outside the attractor, every own action has an opponent action profile that
stays outside. -/
theorem exists_avoid_profile (G : ManyArena S A k B) [∀ i, Fintype (B i)]
    {s : S} (hs : ¬ G.Winning s) (a : A) :
    ∃ b : (∀ i, B i), ¬ G.Winning (G.step s a b) := by
  by_contra! h
  choose r hr using h
  apply hs
  have hst : ¬ G.target s := by
    intro ht
    exact hs ⟨0, .target ht⟩
  exact ⟨1 + ∑ b, r b, .move hst hr⟩

/-- For one fixed own public-history strategy, choose an avoiding joint profile at
each current state and history.  The profile may depend on the own action prescribed
by that fixed strategy; the resulting opponent strategies still act simultaneously
in the play and are selected only after the own strategy in the quantifier order. -/
noncomputable def avoidProfile (G : ManyArena S A k B) [∀ i, Fintype (B i)]
    [∀ i, Nonempty (B i)] (σ : S → History A B → A) (s : S) (h : History A B) :
    (∀ i, B i) :=
  if hs : ¬ G.Winning s then
    Classical.choose (G.exists_avoid_profile hs (σ s h))
  else
    fun i => Classical.choice (inferInstance : Nonempty (B i))

/-- The coordinatewise independent opponent strategies obtained from `avoidProfile`. -/
noncomputable def avoid (G : ManyArena S A k B) [∀ i, Fintype (B i)]
    [∀ i, Nonempty (B i)] (σ : S → History A B → A)
    (i : Fin k) (s : S) (h : History A B) : B i :=
  G.avoidProfile σ s h i

theorem avoidProfile_spec (G : ManyArena S A k B) [∀ i, Fintype (B i)]
    [∀ i, Nonempty (B i)] (σ : S → History A B → A) {s : S}
    (hs : ¬ G.Winning s) (h : History A B) :
    ¬ G.Winning (G.step s (σ s h) (G.avoidProfile σ s h)) := by
  rw [avoidProfile, dite_eq_left hs]
  exact Classical.choose_spec (G.exists_avoid_profile hs (σ s h))

theorem avoid_spec (G : ManyArena S A k B) [∀ i, Fintype (B i)]
    [∀ i, Nonempty (B i)] (σ : S → History A B → A) {s : S}
    (hs : ¬ G.Winning s) (h : History A B) :
    ¬ G.Winning (G.step s (σ s h) (fun i => G.avoid σ i s h)) :=
  G.avoidProfile_spec σ hs h

/-- The coordinatewise avoiding strategies keep the whole iteration outside the
attractor, for every fixed own public-history strategy. -/
theorem not_winning_play_avoid (G : ManyArena S A k B) [∀ i, Fintype (B i)]
    [∀ i, Nonempty (B i)] {s : S} (hs : ¬ G.Winning s)
    (σ : S → History A B → A) (n : ℕ) (h : History A B) :
    ¬ G.Winning (G.play σ (G.avoid σ) n s h) := by
  induction n generalizing s h with
  | zero => exact hs
  | succ n ih =>
      rw [play]
      apply ih
      simpa [next, actions] using G.avoid_spec σ hs h

theorem not_target_play_avoid (G : ManyArena S A k B) [∀ i, Fintype (B i)]
    [∀ i, Nonempty (B i)] {s : S} (hs : ¬ G.Winning s)
    (σ : S → History A B → A) (n : ℕ) (h : History A B) :
    ¬ G.target (G.play σ (G.avoid σ) n s h) := by
  intro ht
  exact (G.not_winning_play_avoid hs σ n h) ⟨0, .target ht⟩

/-- **The attractor is exactly the fixed point of the controllable predecessor.** -/
theorem winning_iff_pre (G : ManyArena S A k B) [∀ i, Fintype (B i)] (s : S) :
    G.Winning s ↔ G.Pre G.Winning s := by
  constructor
  · intro hw
    have h := G.winWithin_rank hw
    generalize hn : G.rank s = n at h
    cases h with
    | target ht => exact Or.inl ht
    | @move s _ a r h => exact Or.inr ⟨a, fun b => ⟨r b, h b⟩⟩
  · rintro (ht | ⟨a, ha⟩)
    · exact ⟨0, .target ht⟩
    · by_cases hs : G.target s
      · exact ⟨0, .target hs⟩
      · choose r hr using ha
        exact ⟨1 + ∑ b, r b, .move hs hr⟩

/-- **Leastness:** every pre-fixed point of the controllable predecessor contains
the attractor.  Together with `winning_iff_pre`, this characterises `Winning` as the
least fixed point, without assuming that the state or action types are finite. -/
theorem winning_least (G : ManyArena S A k B) [∀ i, Fintype (B i)]
    {W : S → Prop} (hW : ∀ s, G.Pre W s → W s) {n : ℕ} {s : S}
    (h : G.WinWithin n s) : W s := by
  induction h with
  | target ht => exact hW _ (Or.inl ht)
  | @move s _ a r h ih => exact hW s (Or.inr ⟨a, fun b => ih b⟩)

/-- **Exact winning-region characterisation for an infinite many-sided play.**
The distinguished side has a public-history strategy that reaches the target against
every family of independent opponent public-history strategies precisely from the
attractor.  Only the opponent action types need to be finite; states, histories and
the distinguished action type may be infinite. -/
theorem winning_iff_forcing_strategy (G : ManyArena S A k B) [∀ i, Fintype (B i)]
    [∀ i, Nonempty (B i)] [Nonempty A] (s : S) :
    G.Winning s ↔ ∃ σ : S → History A B → A,
      ∀ τ : (∀ i, S → History A B → B i),
        ∃ n, G.target (G.play σ τ n s []) := by
  constructor
  · intro hs
    refine ⟨fun s _ => G.strategy s, fun τ => ?_⟩
    exact G.exists_play_target_of_winning hs τ []
  · rintro ⟨σ, hσ⟩
    by_contra hs
    obtain ⟨n, hn⟩ := hσ (G.avoid σ)
    exact G.not_target_play_avoid hs σ n [] hn

/-- **Independent prevention outside the attractor.**  For every own public-history
strategy there is a family of independent opponent strategies that avoids the target
at every finite time.  This is the dual half of `winning_iff_forcing_strategy`. -/
theorem not_winning_iff_independent_avoidance (G : ManyArena S A k B)
    [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] [Nonempty A] (s : S) :
    ¬ G.Winning s ↔ ∀ σ : S → History A B → A,
      ∃ τ : (∀ i, S → History A B → B i),
        ∀ n, ¬ G.target (G.play σ τ n s []) := by
  constructor
  · intro hs σ
    exact ⟨G.avoid σ, fun n => G.not_target_play_avoid hs σ n []⟩
  · intro h hw
    obtain ⟨σ, hσ⟩ := (G.winning_iff_forcing_strategy s).mp hw
    obtain ⟨τ, hτ⟩ := h σ
    obtain ⟨n, hn⟩ := hσ τ
    exact hτ n hn

end ManyArena

/-! ## A four-side example: one forced win and one infinite avoidance play -/

namespace FourSideExample

/-- Three states: the target, a state with a one-round forced win, and a state
where the three opponents can block forever. -/
inductive GateState where
  | won
  | oneStep
  | locked
  deriving DecidableEq

/-- Three opponent sides, each with two actions.  Together with the distinguished
side this is a four-side arena. -/
abbrev OpponentActions : Fin 3 → Type := fun _ => Bool

abbrev PublicHistory := History Bool OpponentActions

/-- At `oneStep`, the distinguished side's `true` action wins regardless of all
three opponents.  At `locked`, it wins only if it plays `true` and all three
opponents play `false`; constant `true` opponent strategies therefore block it. -/
def gate : ManyArena GateState Bool 3 OpponentActions where
  step s a b :=
    match s with
    | .won => .won
    | .oneStep => if a then .won else .oneStep
    | .locked => if a && !(b 0 || b 1 || b 2) then .won else .locked
  target s := s = .won

/-- The distinguished strategy that always plays `true`. -/
def press : GateState → PublicHistory → Bool := fun _ _ => true

/-- Three independent constant opponent strategies, all playing `true`. -/
def blockAll : ∀ _ : Fin 3, GateState → PublicHistory → Bool := fun _ _ _ => true

/-- From `oneStep`, `press` reaches the target in one round against every family of
independent opponent public-history strategies. -/
theorem one_forced_in_one (τ : ∀ _i, GateState → PublicHistory → Bool) :
    gate.target (gate.play press τ 1 .oneStep []) := by
  rfl

/-- The one-step state belongs to the four-side attractor. -/
theorem oneStep_winning : gate.Winning .oneStep := by
  apply (gate.winning_iff_forcing_strategy .oneStep).mpr
  exact ⟨press, fun τ => ⟨1, one_forced_in_one τ⟩⟩

/-- Against `blockAll`, every own action leaves `locked` unchanged. -/
theorem next_locked_blockAll (σ : GateState → PublicHistory → Bool)
    (h : PublicHistory) : gate.next σ blockAll .locked h = .locked := by
  simp [ManyArena.next, ManyArena.actions, gate, blockAll]

/-- Every finite iteration from `locked` against `blockAll` remains at `locked`.
The history is generalised because it grows at every round. -/
theorem play_locked_blockAll (σ : GateState → PublicHistory → Bool)
    (n : ℕ) (h : PublicHistory) : gate.play σ blockAll n .locked h = .locked := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
      rw [ManyArena.play]
      rw [next_locked_blockAll]
      exact ih _

/-- An explicit infinite-duration avoidance statement: no finite prefix reaches the
target when the three independent opponents all play `true`. -/
theorem locked_never_target (σ : GateState → PublicHistory → Bool)
    (n : ℕ) (h : PublicHistory) :
    ¬ gate.target (gate.play σ blockAll n .locked h) := by
  rw [play_locked_blockAll]
  simp [gate]

/-- Consequently `locked` is outside the attractor, even though each individual
opponent has only a constant strategy and no correlated coalition plan is used. -/
theorem locked_not_winning : ¬ gate.Winning .locked := by
  intro hw
  obtain ⟨σ, hσ⟩ := (gate.winning_iff_forcing_strategy .locked).mp hw
  obtain ⟨n, hn⟩ := hσ blockAll
  exact locked_never_target σ n [] hn

end FourSideExample

end SafeAgents.Others.ManyInfiniteReach
