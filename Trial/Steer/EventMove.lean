import Trial.Steer.SequentialAttain
import Trial.Steer.SequentialImage

/-!
# Trial: one move with an optimising mover (task 4.5, ruling 52), technical lemmas

The optimum `autoOpt` of `Trial/Steer/Sequential.lean`, for any automaton that reads the moves of an
event game form, satisfies a one-move equation: the expectation over the draw, then the maximum over
the menu at the optimising movers and the expectation under the policy at the others, then the
expectation over the landing.  `moveOpt` is this operation on functions of moves, and
`autoOpt_value_eq` is the equation.  The other lemmas are its congruence, monotonicity, value at
constants, and the comparison with the law of one move under a policy.  `autoOpt_bounds` puts the
values into [0, 1], and `autoOpt_attained_state` gives a family of state policies that attains the
optimum; `autoOpt_attained` (`SequentialAttain.lean`) gives one that reads the information of the
optimising mover, under a hypothesis on this information.
-/

namespace SafeAgents

namespace Steerability

open EventGameForm

variable {S : GameSig} {X K D Q : Type}

/-- one move from `x` with optimising movers: the expectation of a function of the move, with the
maximum over the menu at the movers in `who` and the policy `σ` at the others.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `[Semiring K]`, `[LinearOrder K]`: the arithmetic and the order of the scalars
* `G`: the game form
* `who`: the optimising movers
* `σ`: the state policy of the other movers
* `x`: the state from which the move starts
* `f`: the function of the move

The result is `E_{(e, y) ∼ pre x} opt_a E_{x′ ∼ land e y a} f(x, e, y, a, x′)`, where `opt_a` is the
maximum over the menu or the expectation under `σ e y`. -/
def moveOpt [Semiring K] [LinearOrder K] (G : EventGameForm S X K D) (who : S.M → Bool)
    (σ : StatePolicy S X K) (x : X) (f : Move S X → K) : K :=
  (G.pre x).expect fun p => if who (S.owner p.1)
    then maxD 0 ((G.menuAt p.1 p.2).map fun a =>
      (G.land p.1 p.2 a).expect fun x' => f ⟨x, p.1, p.2, a, x'⟩)
    else (σ p.1 p.2).expect fun a => (G.land p.1 p.2 a).expect fun x' => f ⟨x, p.1, p.2, a, x'⟩

/-- without optimising movers `moveOpt` is the expectation under the law of one move.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `[Semiring K]`, `[LinearOrder K]`: the arithmetic and the order of the scalars
* `G`: the game form
* `σ`: the state policy
* `x`: the state from which the move starts
* `f`: the function of the move

The result is the equation with `(G.moveLaw σ x).expect f`. -/
theorem moveOpt_false [Semiring K] [LinearOrder K] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (x : X) (f : Move S X → K) :
    moveOpt G (fun _ => false) σ x f = (G.moveLaw σ x).expect f := by
  rw [expect_moveLaw]
  simp only [moveOpt, Bool.false_eq_true, ite_false]

/-- one step of the optimum is one move with optimising movers.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `Q`: the automaton states
* `[Semiring K]`, `[LinearOrder K]`, `[WaitWF D]`: the arithmetic and the order of the scalars, and
  the well-formedness of laws of waiting times
* `G`: the game form
* `hG`: the well-formedness of `G`
* `τ`: the family of state policies of the movers that do not optimise
* `next`: the transition of the automaton
* `acc`: the accepting automaton states
* `who`: the optimising movers
* `x`: the state
* `v`: the values of the landing states
* `q`: the automaton state

The result is the equation of `(autoOpt G τ next acc who).step x v q` with `moveOpt`. -/
theorem autoOpt_step_moveOpt [Semiring K] [LinearOrder K] [WaitWF D] (G : EventGameForm S X K D)
    (hG : G.WF) (τ : Q → StatePolicy S X K) (next : Q → Move S X → Option Q) (acc : Q → Bool)
    (who : S.M → Bool) (x : X) (v : X → Q → K) (q : Q) :
    (autoOpt G τ next acc who).step x v q = if acc q then 1 else
      moveOpt G who (τ q) x fun m => (next q m).elim 0 (v m.dst) := by
  rw [autoOpt_step G τ next acc who x _ q fun p hp => (hG.menu_ok x p hp).1]
  rfl

/-- **the one-move equation of the optimum**, for any automaton.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `Q`: the automaton states
* `[Semiring K]`, `[LinearOrder K]`, `[WaitWF D]`: the arithmetic and the order of the scalars, and
  the well-formedness of laws of waiting times
* `G`: the game form
* `hG`: the well-formedness of `G`
* `τ`: the family of state policies of the movers that do not optimise
* `hτ`: the hypothesis that every `τ q` charges menu actions only
* `next`: the transition of the automaton
* `acc`: the accepting automaton states
* `who`: the optimising movers
* `x`: the state
* `q`: the automaton state

The result: the value at `(x, q)` is 1 if `q` accepts, otherwise one move with optimising movers of
the value at the landing state and the next automaton state, 0 if the goal is lost. -/
theorem autoOpt_value_eq [Semiring K] [LinearOrder K] [WaitWF D] (G : EventGameForm S X K D)
    (hG : G.WF) (τ : Q → StatePolicy S X K) (hτ : ∀ q, (τ q).OnMenu G)
    (next : Q → Move S X → Option Q) (acc : Q → Bool) (who : S.M → Bool) (x : X) (q : Q) :
    (autoOpt G τ next acc who).value 0 x q = if acc q then 1 else
      moveOpt G who (τ q) x fun m =>
        (next q m).elim 0 ((autoOpt G τ next acc who).value 0 m.dst) := by
  rw [autoOpt_eq G hG.rank_lt τ hτ next acc who 0 x, autoOpt_step_moveOpt G hG]

/-- `moveOpt` depends on the function only through its values at the moves from `x`, and on the
policy only through its values at the draws of the movers that do not optimise.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `[Semiring K]`, `[LinearOrder K]`: the arithmetic and the order of the scalars
* `G`: the game form
* `who`: the optimising movers
* `σ`, `σ'`: the two state policies
* `hσ`: the hypothesis that `σ` charges menu actions only
* `x`: the state from which the move starts
* `f`, `f'`: the two functions of the move
* `hs`: the hypothesis that the policies agree at the draws of the movers that do not optimise
* `hf`: the hypothesis that the functions agree at the moves from `x`

The result is the equation of the two values of `moveOpt`. -/
theorem moveOpt_congr [Semiring K] [LinearOrder K] (G : EventGameForm S X K D) (who : S.M → Bool)
    {σ σ' : StatePolicy S X K} (hσ : σ.OnMenu G) {x : X} {f f' : Move S X → K}
    (hs : ∀ p, (G.pre x).Charges p → who (S.owner p.1) = false → σ p.1 p.2 = σ' p.1 p.2)
    (hf : ∀ m, G.IsMove m → m.src = x → f m = f' m) :
    moveOpt G who σ x f = moveOpt G who σ' x f' := by
  refine expect_congr_of_charges _ _ _ fun p hp => ?_
  have hland : ∀ a ∈ G.menuAt p.1 p.2,
      ((G.land p.1 p.2 a).expect fun x' => f ⟨x, p.1, p.2, a, x'⟩)
        = (G.land p.1 p.2 a).expect fun x' => f' ⟨x, p.1, p.2, a, x'⟩ := fun a ha =>
    expect_congr_of_charges _ _ _ fun z hz => hf _ ⟨hp, ha, hz⟩ rfl
  cases hwho : who (S.owner p.1) with
  | true =>
    simp only [ite_true]
    rw [List.map_congr_left hland]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [← hs p hp hwho]
    exact expect_congr_of_charges _ _ _ fun a ha => hland a (hσ _ _ _ ha)

/-- the optimum does not depend on the policies at the optimising movers.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `Q`: the automaton states
* `[Semiring K]`, `[LinearOrder K]`, `[WaitWF D]`: the arithmetic and the order of the scalars, and
  the well-formedness of laws of waiting times
* `G`: the game form
* `hG`: the well-formedness of `G`
* `τ`, `τ'`: the two families of state policies
* `hτ`, `hτ'`: the hypotheses that they charge menu actions only
* `next`: the transition of the automaton
* `acc`: the accepting automaton states
* `who`: the optimising movers
* `hoff`: the hypothesis that the families agree at the draws of the movers that do not optimise

The result is the equation of the two value functions of the optimum. -/
theorem autoOpt_congr_off [Semiring K] [LinearOrder K] [WaitWF D] (G : EventGameForm S X K D)
    (hG : G.WF) (τ τ' : Q → StatePolicy S X K) (hτ : ∀ q, (τ q).OnMenu G)
    (hτ' : ∀ q, (τ' q).OnMenu G) (next : Q → Move S X → Option Q) (acc : Q → Bool)
    (who : S.M → Bool) (hoff : ∀ q x p, (G.pre x).Charges p → who (S.owner p.1) = false →
      τ q p.1 p.2 = τ' q p.1 p.2) :
    (autoOpt G τ next acc who).value 0 = (autoOpt G τ' next acc who).value 0 := by
  refine (autoOpt_unique G hG.rank_lt τ hτ next acc who 0
    ((autoOpt G τ' next acc who).value 0) fun x => ?_).symm
  funext q
  rw [autoOpt_step_moveOpt G hG, autoOpt_value_eq G hG τ' hτ' next acc who x q]
  split_ifs with hq
  · rfl
  · exact moveOpt_congr G who (hτ' q) (fun p hp hw => (hoff q x p hp hw).symm) fun _ _ _ => rfl

/-- `moveOpt` of the constant 0 is 0.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `[Semiring K]`, `[LinearOrder K]`: the arithmetic and the order of the scalars
* `G`: the game form
* `who`: the optimising movers
* `σ`: the state policy
* `x`: the state from which the move starts

The result is the equation with 0, at terminal states as well. -/
theorem moveOpt_zero [Semiring K] [LinearOrder K] (G : EventGameForm S X K D) (who : S.M → Bool)
    (σ : StatePolicy S X K) (x : X) : moveOpt G who σ x (fun _ => 0) = 0 := by
  have h : ∀ {α : Type} (d : FinDist K α), (d.expect fun _ => (0 : K)) = 0 := fun d => by
    rw [expect_const', mul_zero]
  have hm : ∀ l : List S.A, maxD (0 : K) (l.map fun _ => 0) = 0 := fun l => by
    by_cases hl : l = []
    · subst hl; rfl
    · obtain ⟨a, -, ha⟩ := List.mem_map.1 (maxD_mem 0 (l.map fun _ => (0 : K)) (by simpa using hl))
      exact ha.symm
  simp only [moveOpt, h, hm, ite_self]

section Ordered

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]

omit [IsStrictOrderedRing K] in
/-- `moveOpt` of a constant at a state that is not terminal.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `[Field K]`, `[LinearOrder K]`, `[WaitWF D]`: the scalars form a field with a linear order, and
  laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `who`: the optimising movers
* `σ`: the state policy
* `hσ`: the hypothesis that `σ` is a policy at the draws of `G`
* `x`: the state from which the move starts
* `hx`: the hypothesis that `x` is not terminal
* `c`: the constant

The result is the equation with `c`. -/
theorem moveOpt_const (G : EventGameForm S X K D) (hG : G.WF) (who : S.M → Bool)
    {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G) {x : X} (hx : G.isTerminal x = false)
    (c : K) : moveOpt G who σ x (fun _ => c) = c := by
  have hmass : (G.pre x).mass = 1 := (hG.pre_mass x).resolve_left (by simp [hx])
  refine (expect_congr_of_charges _ _ (fun _ => c) fun p hp => ?_).trans
    (expect_const_of_mass _ hmass c)
  obtain ⟨hne, -⟩ := hG.menu_ok x p hp
  have hland : ∀ a ∈ G.menuAt p.1 p.2, ((G.land p.1 p.2 a).expect fun _ => c) = c := fun a ha =>
    expect_const_of_mass _ (hG.land_prob x p hp a ha).2 c
  split_ifs with hwho
  · rw [List.map_congr_left hland]
    obtain ⟨a, -, ha⟩ := List.mem_map.1
      (maxD_mem 0 ((G.menuAt p.1 p.2).map fun _ => c) (by simpa using hne))
    exact ha.symm
  · exact (expect_congr_of_charges _ _ (fun _ => c) fun a ha =>
      hland a (hσ.onMenu _ _ _ ha)).trans (expect_const_of_mass _ (hσ.prob x p hp hne).2 c)

/-- `moveOpt` is monotone in the function.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the scalars form an
  ordered field, and laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `who`: the optimising movers
* `σ`: the state policy
* `hσ`: the hypothesis that `σ` is a policy at the draws of `G`
* `x`: the state from which the move starts
* `f`, `f'`: the smaller and the larger function of the move
* `hf`: the hypothesis `f m ≤ f' m` at the moves `m` from `x`

The result is the inequality of the two values of `moveOpt`. -/
theorem moveOpt_mono (G : EventGameForm S X K D) (hG : G.WF) (who : S.M → Bool)
    {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G) {x : X} {f f' : Move S X → K}
    (hf : ∀ m, G.IsMove m → m.src = x → f m ≤ f' m) :
    moveOpt G who σ x f ≤ moveOpt G who σ x f' := by
  refine expect_mono_of_charges _ (hG.pre_nonneg x) _ _ fun p hp => ?_
  obtain ⟨hne, -⟩ := hG.menu_ok x p hp
  have hland : ∀ a ∈ G.menuAt p.1 p.2,
      ((G.land p.1 p.2 a).expect fun x' => f ⟨x, p.1, p.2, a, x'⟩)
        ≤ (G.land p.1 p.2 a).expect fun x' => f' ⟨x, p.1, p.2, a, x'⟩ := fun a ha =>
    expect_mono_of_charges _ (hG.land_prob x p hp a ha).1 _ _ fun z hz => hf _ ⟨hp, ha, hz⟩ rfl
  split_ifs with hwho
  · refine maxD_le_of_forall 0 _ _ (fun h => absurd (List.map_eq_nil_iff.1 h) hne) fun v hv => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
    exact (hland a ha).trans (le_maxD_of_mem 0 _ (List.mem_map_of_mem
      (f := fun a => (G.land p.1 p.2 a).expect fun x' => f' ⟨x, p.1, p.2, a, x'⟩) ha))
  · exact expect_mono_of_charges _ (hσ.prob x p hp hne).1 _ _ fun a ha =>
      hland a (hσ.onMenu _ _ _ ha)

/-- the law of one move under a policy is dominated by `moveOpt`, if the policy agrees with that of
`moveOpt` at the movers that do not optimise.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the scalars form an
  ordered field, and laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `who`: the optimising movers
* `σ`, `σ'`: the state policy of `moveOpt` and the policy compared with it
* `hσ'`: the hypothesis that `σ'` is a policy at the draws of `G`
* `x`: the state from which the move starts
* `hs`: the hypothesis that the policies agree at the draws of the movers that do not optimise
* `f`: the function of the move

The result is the inequality `(G.moveLaw σ' x).expect f ≤ moveOpt G who σ x f`. -/
theorem moveLaw_le_moveOpt (G : EventGameForm S X K D) (hG : G.WF) (who : S.M → Bool)
    {σ σ' : StatePolicy S X K} (hσ' : σ'.IsPolicyAtDraws G) {x : X}
    (hs : ∀ p, (G.pre x).Charges p → who (S.owner p.1) = false → σ p.1 p.2 = σ' p.1 p.2)
    (f : Move S X → K) : (G.moveLaw σ' x).expect f ≤ moveOpt G who σ x f := by
  rw [expect_moveLaw]
  refine expect_mono_of_charges _ (hG.pre_nonneg x) _ _ fun p hp => ?_
  obtain ⟨hne, -⟩ := hG.menu_ok x p hp
  cases hwho : who (S.owner p.1) with
  | true =>
    simp only [ite_true]
    exact expect_le_of_isProb _ (hσ'.prob x p hp hne) _ _ fun a ha =>
      le_maxD_of_mem 0 _ (List.mem_map_of_mem
        (f := fun a => (G.land p.1 p.2 a).expect fun x' => f ⟨x, p.1, p.2, a, x'⟩)
        (hσ'.onMenu _ _ _ ha))
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [hs p hp hwho]

/-- the values of the optimum lie in [0, 1], for any automaton and any set of optimising movers.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `Q`: the automaton states
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the scalars form an
  ordered field, and laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `τ`: the family of state policies
* `hτ`: the hypothesis that every `τ q` is a policy at the draws of `G`
* `next`: the transition of the automaton
* `acc`: the accepting automaton states
* `who`: the optimising movers
* `x`: the state
* `q`: the automaton state

The result: the value at `(x, q)` is at least 0 and at most 1. -/
theorem autoOpt_bounds (G : EventGameForm S X K D) (hG : G.WF) (τ : Q → StatePolicy S X K)
    (hτ : ∀ q, (τ q).IsPolicyAtDraws G) (next : Q → Move S X → Option Q) (acc : Q → Bool)
    (who : S.M → Bool) (x : X) (q : Q) :
    0 ≤ (autoOpt G τ next acc who).value 0 x q ∧ (autoOpt G τ next acc who).value 0 x q ≤ 1 := by
  have key : ∀ n x q, G.rank x ≤ n → 0 ≤ (autoOpt G τ next acc who).value 0 x q ∧
      (autoOpt G τ next acc who).value 0 x q ≤ 1 := by
    intro n
    induction n with
    | zero =>
      intro x q hx
      rw [autoOpt_value_eq G hG τ (fun q => (hτ q).onMenu) next acc who x q]
      split_ifs with hq
      · exact ⟨zero_le_one, le_rfl⟩
      · rw [moveOpt_congr G who (hτ q).onMenu (f' := fun _ => 0) (fun _ _ _ => rfl)
          (fun m hm hs => by have := hG.rank_lt m hm; rw [hs] at this; omega), moveOpt_zero]
        exact ⟨le_rfl, zero_le_one⟩
    | succ n ih =>
      intro x q hx
      rw [autoOpt_value_eq G hG τ (fun q => (hτ q).onMenu) next acc who x q]
      split_ifs with hq
      · exact ⟨zero_le_one, le_rfl⟩
      · have hb : ∀ m, G.IsMove m → m.src = x →
            0 ≤ (next q m).elim 0 ((autoOpt G τ next acc who).value 0 m.dst) ∧
              (next q m).elim 0 ((autoOpt G τ next acc who).value 0 m.dst) ≤ 1 := by
          intro m hm hs
          have hr := hG.rank_lt m hm
          rw [hs] at hr
          cases next q m with
          | none => exact ⟨le_rfl, zero_le_one⟩
          | some q' => exact ih m.dst q' (by omega)
        constructor
        · exact (moveOpt_zero G who (τ q) x).symm.trans_le
            (moveOpt_mono G hG who (hτ q) fun m hm hs => (hb m hm hs).1)
        · cases ht : G.isTerminal x with
          | true =>
            have hpre : (G.pre x).entries = [] := List.isEmpty_iff.1 ht
            simp [moveOpt, FinDist.expect, hpre]
          | false =>
            exact (moveOpt_mono G hG who (hτ q) fun m hm hs => (hb m hm hs).2).trans_eq
              (moveOpt_const G hG who (hτ q) ht 1)
  exact key (G.rank x) x q le_rfl

/-- **the optimum is attained by a family of state policies**, for any automaton whose transition
does not read the state before the draw.  Nothing is asked of the information of `h`; so the family
may read more than `h` observes (`autoOpt_attained` has the hypothesis under which it does not).

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times of the form
* `Q`: the automaton states
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: the scalars form an
  ordered field, and laws of waiting times have a well-formedness
* `G`: the game form
* `hG`: the well-formedness of `G`
* `h`: the optimising mover
* `τ`: the family of state policies
* `hτ`: the hypothesis that every `τ q` is a policy at the draws of `G`
* `next`: the transition of the automaton
* `hnext`: the hypothesis that `next` does not read the state before the draw
* `acc`: the accepting automaton states

The result is a family `τ'` of policies at the draws that agrees with `τ` off `h` and has the value
function of the optimum. -/
theorem autoOpt_attained_state (G : EventGameForm S X K D) (hG : G.WF)
    (h : S.M) (τ : Q → StatePolicy S X K) (hτ : ∀ q, (τ q).IsPolicyAtDraws G)
    (next : Q → Move S X → Option Q)
    (hnext : ∀ q x x' e y a z, next q ⟨x, e, y, a, z⟩ = next q ⟨x', e, y, a, z⟩)
    (acc : Q → Bool) :
    ∃ τ' : Q → StatePolicy S X K, (∀ q, (τ' q).IsPolicyAtDraws G) ∧
      (∀ q e, S.owner e ≠ h → τ' q e = τ q e) ∧
      (autoStaged G τ' next acc).value 0
        = (autoOpt G τ next acc fun i => decide (i = h)).value 0 := by
  obtain ⟨V, hV⟩ : ∃ V, V = (autoOpt G τ next acc fun i => decide (i = h)).value 0 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Q → S.E → X → S.A → K, ∀ q e y a,
      F q e y a = (G.land e y a).expect fun z => (next q ⟨y, e, y, a, z⟩).elim 0 (V z) :=
    ⟨_, fun _ _ _ _ => rfl⟩
  have hbest : ∀ q e y, ∃ d : FinDist K S.A, (∀ a, d.Charges a → a ∈ G.menuAt e y) ∧
      (G.menuAt e y ≠ [] → ∃ a ∈ G.menuAt e y, d = FinDist.pure a ∧
        F q e y a = maxD 0 ((G.menuAt e y).map (F q e y))) := by
    intro q e y
    by_cases hne : G.menuAt e y = []
    · refine ⟨FinDist.zero, fun a h' => ?_, fun hn => absurd hne hn⟩
      obtain ⟨w, hw, -⟩ := h'
      simp [FinDist.zero] at hw
    · obtain ⟨a, ha, hmax⟩ := List.mem_map.1
        (maxD_mem 0 ((G.menuAt e y).map (F q e y)) (by simpa using hne))
      exact ⟨FinDist.pure a, fun b hb => by rw [FinDist.Charges.of_pure hb]; exact ha,
        fun _ => ⟨a, ha, rfl, hmax⟩⟩
  choose d hd1 hd2 using hbest
  obtain ⟨τ', hh, ho⟩ : ∃ τ' : Q → StatePolicy S X K,
      (∀ q e y, S.owner e = h → τ' q e y = d q e y) ∧
      ∀ q e y, S.owner e ≠ h → τ' q e y = τ q e y :=
    ⟨fun q e y => if S.owner e = h then d q e y else τ q e y,
      fun _ _ _ he => ite_eq_left he, fun _ _ _ he => ite_eq_right he⟩
  have hpol : ∀ q, (τ' q).IsPolicyAtDraws G := by
    refine fun q => ⟨fun e y a ha => ?_, fun x p hp hne => ?_⟩
    · by_cases he : S.owner e = h
      · rw [hh q e y he] at ha
        exact hd1 q e y a ha
      · rw [ho q e y he] at ha
        exact (hτ q).onMenu e y a ha
    · by_cases he : S.owner p.1 = h
      · obtain ⟨a, -, ha, -⟩ := hd2 q p.1 p.2 hne
        rw [hh q p.1 p.2 he, ha]
        exact FinDist.isProb_pure a
      · rw [ho q p.1 p.2 he]
        exact (hτ q).prob x p hp hne
  refine ⟨τ', hpol, fun q e he => funext fun y => ho q e y he, ?_⟩
  rw [← hV]
  refine (autoStaged_unique G hG.rank_lt τ' (fun q => (hpol q).onMenu) next acc 0 V
    fun x q => ?_).symm
  have h1 := autoOpt_value_eq G hG τ (fun q => (hτ q).onMenu) next acc (fun i => decide (i = h)) x q
  rw [← hV] at h1
  rw [h1, expect_moveLaw]
  split_ifs with hq
  · rfl
  refine expect_congr_of_charges _ _ _ fun p hp => ?_
  obtain ⟨hne, -⟩ := hG.menu_ok x p hp
  by_cases he : S.owner p.1 = h
  · obtain ⟨a, ha, hpure, hmax⟩ := hd2 q p.1 p.2 hne
    have hFx : ∀ b, ((G.land p.1 p.2 b).expect fun x' =>
        (next q ⟨x, p.1, p.2, b, x'⟩).elim 0 (V x')) = F q p.1 p.2 b := fun b => by
      rw [hF]
      simp only [hnext q x p.2]
    rw [hh q p.1 p.2 he, hpure, FinDist.expect_pure]
    simp only [he, decide_true, ite_true, hFx]
    exact hmax.symm
  · simp only [he, decide_false, Bool.false_eq_true, ite_false]
    rw [ho q p.1 p.2 he]

end Ordered

end Steerability

end SafeAgents
