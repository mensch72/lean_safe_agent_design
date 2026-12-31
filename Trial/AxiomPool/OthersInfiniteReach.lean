import Mathlib

/-!
# An infinite reachability contest

`Arena` is a deterministic infinite-duration game.  At a state `s` the person
chooses `a : A`, the others may respond with `b : B` after seeing `a`, and the
play continues at `step s a b`.  A play is followed for an arbitrary natural
number of steps; it need not end.

`WinWithin n s` is an attractor derivation of rank `n`.  The rank of a move is
one plus the sum of the ranks of all possible responses.  Consequently every
response strictly decreases the rank, even when different responses have
different ranks.  The main theorem identifies the attractor with exactly the
states from which the person has a strategy that reaches the target against
every strategy of the others.
-/

namespace SafeAgents.Others.InfiniteReach

open scoped BigOperators
open Classical

variable {S A B : Type*}

/-- A deterministic reachability arena.  The response of the others may depend
on the person's current action. -/
structure Arena (S A B : Type*) where
  step : S → A → B → S
  target : S → Prop

namespace Arena

variable (G : Arena S A B)

/-- An attractor derivation with an explicit rank.  At a non-target state, one
action works against every response.  Responses may have different ranks. -/
inductive WinWithin (G : Arena S A B) [Fintype B] : ℕ → S → Prop
  | target {s : S} (h : G.target s) : WinWithin G 0 s
  | move {s : S} (hs : ¬ G.target s) {a : A} {r : B → ℕ}
      (h : ∀ b, WinWithin G (r b) (G.step s a b)) :
      WinWithin G (1 + ∑ b, r b) s

/-- The unbounded attractor: some finite rank suffices. -/
def Winning (G : Arena S A B) [Fintype B] (s : S) : Prop :=
  ∃ n, G.WinWithin n s

/-- The least rank of an attractor derivation, or zero outside the attractor. -/
noncomputable def rank (G : Arena S A B) [Fintype B] (s : S) : ℕ :=
  if h : G.Winning s then Nat.find h else 0

theorem winWithin_rank (G : Arena S A B) [Fintype B] {s : S}
    (h : G.Winning s) : G.WinWithin (G.rank s) s := by
  rw [rank, dite_eq_left h]
  exact Nat.find_spec h

theorem rank_le (G : Arena S A B) [Fintype B] {n : ℕ} {s : S}
    (h : G.WinWithin n s) : G.rank s ≤ n := by
  have hw : G.Winning s := ⟨n, h⟩
  rw [rank, dite_eq_left hw]
  exact Nat.find_min' hw h

/-- A good action leads back into the attractor and strictly lowers its rank
against every response. -/
def Good (G : Arena S A B) [Fintype B] (s : S) (a : A) : Prop :=
  ∀ b, G.Winning (G.step s a b) ∧ G.rank (G.step s a b) < G.rank s

/-- At a non-target attractor state, a least-rank derivation supplies a good
action. -/
theorem exists_good (G : Arena S A B) [Fintype B] {s : S}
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

/-- The memoryless strategy obtained by choosing a good action at every
non-target attractor state.  Its values elsewhere are irrelevant. -/
noncomputable def strategy (G : Arena S A B) [Fintype B] [Nonempty A] (s : S) : A :=
  if h : ¬ G.target s ∧ G.Winning s then
    Classical.choose (G.exists_good h.1 h.2)
  else
    Classical.choice inferInstance

theorem strategy_good (G : Arena S A B) [Fintype B] [Nonempty A] {s : S}
    (hs : ¬ G.target s) (hw : G.Winning s) : G.Good s (G.strategy s) := by
  rw [strategy, dite_eq_left ⟨hs, hw⟩]
  exact Classical.choose_spec (G.exists_good hs hw)

/-- One simultaneous use of the two memoryless strategies.  Although `τ` is a
function of the current own action, it is fixed before the play starts. -/
def next (G : Arena S A B) (σ : S → A) (τ : S → A → B) (s : S) : S :=
  G.step s (σ s) (τ s (σ s))

/-- The state after `n` moves.  This is defined for every `n`, whether or not
the target has already been reached. -/
def play (G : Arena S A B) (σ : S → A) (τ : S → A → B) : ℕ → S → S
  | 0, s => s
  | n + 1, s => G.play σ τ n (G.next σ τ s)

/-- From the attractor, the chosen strategy reaches the target against every
strategy of the others.  Recursion is on the strictly decreasing rank. -/
theorem exists_play_target_of_winning (G : Arena S A B) [Fintype B] [Nonempty A]
    {s : S} (hw : G.Winning s) (τ : S → A → B) :
    ∃ n, G.target (G.play G.strategy τ n s) := by
  by_cases hs : G.target s
  · exact ⟨0, hs⟩
  · have hgood := G.strategy_good hs hw
    let a := G.strategy s
    let b := τ s a
    let t := G.step s a b
    have ht : G.Winning t := (hgood b).1
    have hlt : G.rank t < G.rank s := (hgood b).2
    obtain ⟨n, hn⟩ := G.exists_play_target_of_winning (s := t) ht τ
    refine ⟨n + 1, ?_⟩
    simpa [play, next, a, b, t] using hn
termination_by G.rank s
decreasing_by exact hlt

/-- Outside the attractor, every own action has a response that stays outside. -/
theorem exists_avoid_response (G : Arena S A B) [Fintype B] {s : S}
    (hs : ¬ G.Winning s) (a : A) : ∃ b, ¬ G.Winning (G.step s a b) := by
  by_contra! h
  choose r hr using h
  apply hs
  have hst : ¬ G.target s := by
    intro ht
    exact hs ⟨0, .target ht⟩
  exact ⟨1 + ∑ b, r b, .move hst hr⟩

/-- A memoryless avoiding response, defined at every state and own action. -/
noncomputable def avoid (G : Arena S A B) [Fintype B] [Nonempty B] (s : S) (a : A) : B :=
  if h : ¬ G.Winning s then Classical.choose (G.exists_avoid_response h a)
  else Classical.choice inferInstance

theorem avoid_spec (G : Arena S A B) [Fintype B] [Nonempty B] {s : S}
    (hs : ¬ G.Winning s) (a : A) : ¬ G.Winning (G.step s a (G.avoid s a)) := by
  rw [avoid, dite_eq_left hs]
  exact Classical.choose_spec (G.exists_avoid_response hs a)

/-- The avoiding response keeps the whole infinite iteration outside the
attractor, for every strategy of the person. -/
theorem not_winning_play_avoid (G : Arena S A B) [Fintype B] [Nonempty B]
    {s : S} (hs : ¬ G.Winning s) (σ : S → A) (n : ℕ) :
    ¬ G.Winning (G.play σ G.avoid n s) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
      rw [play]
      apply ih
      exact G.avoid_spec hs (σ s)

theorem not_target_play_avoid (G : Arena S A B) [Fintype B] [Nonempty B]
    {s : S} (hs : ¬ G.Winning s) (σ : S → A) (n : ℕ) :
    ¬ G.target (G.play σ G.avoid n s) := by
  intro ht
  exact (G.not_winning_play_avoid hs σ n) ⟨0, .target ht⟩

/-- **Exact winning-region characterisation for an infinite play.**  The person
can force the target against every response strategy precisely from the
attractor.  Only the response type needs to be finite; the state and own-action
types may be infinite. -/
theorem winning_iff_forcing_strategy (G : Arena S A B) [Fintype B]
    [Nonempty A] [Nonempty B] (s : S) :
    G.Winning s ↔ ∃ σ : S → A, ∀ τ : S → A → B,
      ∃ n, G.target (G.play σ τ n s) := by
  constructor
  · intro hs
    exact ⟨G.strategy, fun τ => G.exists_play_target_of_winning hs τ⟩
  · rintro ⟨σ, hσ⟩
    by_contra hs
    obtain ⟨n, hn⟩ := hσ G.avoid
    exact G.not_target_play_avoid hs σ n hn

end Arena

/-- A two-state self-loop arena.  `false` is outside the attractor and every
play from it remains at `false` forever. -/
def loopArena : Arena Bool Unit Unit where
  step s _ _ := s
  target s := s = true

namespace loopArena

theorem false_not_winning : ¬ loopArena.Winning false := by
  intro hw
  have hs : ¬ loopArena.target false := by simp [loopArena]
  obtain ⟨a, ha⟩ := loopArena.exists_good hs hw
  have hlt := (ha ()).2
  change loopArena.rank false < loopArena.rank false at hlt
  exact lt_irrefl _ hlt

theorem play_false (σ : Bool → Unit) (τ : Bool → Unit → Unit) (n : ℕ) :
    loopArena.play σ τ n false = false := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [Arena.play, Arena.next, loopArena] using ih

/-- An explicit play that need not end and never reaches its target. -/
theorem false_never_target (σ : Bool → Unit) (τ : Bool → Unit → Unit) (n : ℕ) :
    ¬ loopArena.target (loopArena.play σ τ n false) := by
  rw [play_false]
  simp [loopArena]

end loopArena

end SafeAgents.Others.InfiniteReach
