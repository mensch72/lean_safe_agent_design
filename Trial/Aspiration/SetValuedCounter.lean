import Trial.Aspiration.RuleCounter
import Trial.Aspiration.SetValuedLemma1

/-!
# Trial: The two hypotheses of Lemma 1 of the aspiration paper are needed

Lemma 1 (`SetSpec.feas_eq_convexHull_pure`) assumes that the pre-event state of a move determines
its source (`SourceDetermined`) and that the factors are non-negative.  Each hypothesis is dropped
in one small form over ℚ in which all the others hold, and the equality fails:

* **the source** (`HiddenCoin`, `Trial/Aspiration/RuleCounter.lean`): the AI player guesses a coin
  that its pre-event state does not show.  The value 1 is feasible at the start, but every state
  policy has the value 0 there: `HiddenCoin.freeValue_start`, `HiddenCoin.feas_ne_convexHull_pure`.
* **the sign of the factors** (`SignedFactor`): one state is reached twice, with the factors `1` and
  `-1`.  The recursion chooses separately at the two occurrences and reaches 1/2; a state policy
  chooses once, and its value is 0: `SignedFactor.freeValue_s0`,
  `SignedFactor.feas_ne_convexHull_pure`.
-/

namespace SafeAgents

namespace Aspiration

open Pointwise EventGameForm

/-- if a feasible value at `x` is not 0 while all state policies on the menu have the value 0
there, the feasibility set is not the convex hull of the values of the pure ones.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion
* `contV`: the continuation value at terminal states
* `x`: the state
* `u`: the feasible value
* `hu`, `hu0`: the hypotheses `u ∈ P.feas x` and `u ≠ 0`
* `h`: the hypothesis that the value at `x` of every state policy on the menus is 0

The result is that `P.feas x` differs from the convex hull of the linear values at `x` of the pure
state policies. -/
theorem feas_ne_convexHull_of_zero {S : GameSig} {X K D V : Type} [Field K] [LinearOrder K]
    [AddCommGroup V] [Module K V] [IsStrictOrderedRing K] {G : EventGameForm S X K D}
    (P : SetSpec G V) (contV : X → V) (x : X) {u : V} (hu : u ∈ P.feas x) (hu0 : u ≠ 0)
    (h : ∀ τ : StatePolicy S X K, τ.OnMenu G → P.freeValue contV τ x = 0) :
    P.feas x ≠ convexHull K {u | ∃ τ, PureOn G τ ∧
      u = (P.lin (P.σ.updateGroup P.free τ) contV).value 0 x} := by
  intro he
  rw [he] at hu
  have hsub : {u | ∃ τ, PureOn G τ ∧
      u = (P.lin (P.σ.updateGroup P.free τ) contV).value 0 x} ⊆ ({0} : Set V) := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact h τ hτ.1.onMenu
  exact hu0 (convexHull_min hsub (convex_singleton 0) hu)

/-! ### Without `SourceDetermined` -/

namespace HiddenCoin

/-- every state policy has the value 0 at the start: its law at the guess is the same after both
results of the coin, where the contributions are opposite.

* `τ`: the state policy of the AI player
* `hτ`: the hypothesis that it is on the menus

The result is that the value of `τ` at `start` is 0. -/
theorem freeValue_start (τ : StatePolicy sig Coin ℚ) (hτ : τ.OnMenu game) :
    spec.freeValue (fun _ => 0) τ .start = 0 := by
  have heq := spec.freeValue_eq (fun _ => 0) game_wf.rank_lt pol_policy.onMenu τ hτ
  generalize spec.freeValue (fun _ => 0) τ = v at heq ⊢
  have hover : v .over = 0 := by
    rw [heq]
    simp [game, isTerminal, FinDist.expect]
  have hres : ∀ x : Coin, x = .heads ∨ x = .tails → v x
      = (τ .eA .guess).expect fun a => cm ⟨x, .eA, .guess, a, .over⟩ := by
    rintro x (rfl | rfl) <;> rw [heq] <;>
      simp [game, isTerminal, spec, hover, FinDist.expect]
  have hsum : v .heads + v .tails = 0 := by
    rw [hres _ (Or.inl rfl), hres _ (Or.inr rfl), ← FinDist.expect_add_fun]
    have hzero : (fun a => cm ⟨.heads, .eA, .guess, a, .over⟩
        + cm ⟨.tails, .eA, .guess, a, .over⟩) = fun _ => (0 : ℚ) := by
      funext a
      cases a <;> simp [cm]
    rw [hzero]
    simp [FinDist.expect]
  have hstart : v .start = 1 / 2 * v .heads + 1 / 2 * v .tails := by
    rw [heq]
    simp [game, isTerminal, spec, pol, cm, FinDist.expect, FinDist.pure]
  rw [hstart, ← mul_add, hsum, mul_zero]

/-- **Lemma 1 fails without `SourceDetermined`**: the form is well formed, `σ` is a policy, the
factors are 1 and the continuation sets are `{0}`, but the pre-event state of the guess does not
determine its source (`not_sourceDetermined`); 1 is feasible at the start and no mixture of state
policies reaches it.  It has no parameters. -/
theorem feas_ne_convexHull_pure :
    spec.feas .start ≠ convexHull ℚ {u | ∃ τ, PureOn game τ ∧
      u = (spec.lin (spec.σ.updateGroup spec.free τ) fun _ => 0).value 0 .start} :=
  feas_ne_convexHull_of_zero spec _ _ one_mem_feas_start one_ne_zero freeValue_start

end HiddenCoin

/-! ### With a negative factor -/

namespace SignedFactor

open Ex (St Mv Ev Ac sig)

/-- the form, over the signature and the states of `Aspiration.Ex`: at `s0` chance's move is drawn
in the pre-event state `s0` or `s2`, with probability 1/2 each, and lands at `s1` from both; at
`s1` the AI player chooses `l` or `r`, and the play ends at `t`.
It has no parameters; the result is an event game form over `sig` with states `St` and scalars ℚ. -/
def game : EventGameForm sig St ℚ where
  info := fun _ x => x
  pre := fun
    | .s0 => ⟨[((.eC, .s0), 1 / 2), ((.eC, .s2), 1 / 2)]⟩
    | .s1 => ⟨[((.eA, .s1), 1)]⟩
    | _ => ⟨[]⟩
  land := fun
    | .eC, .s0, _ => ⟨[(.s1, 1)]⟩
    | .eC, .s2, _ => ⟨[(.s1, 1)]⟩
    | .eA, .s1, _ => ⟨[(.t, 1)]⟩
    | _, _, _ => ⟨[]⟩
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun
    | .s0 => 2
    | .s1 => 1
    | _ => 0

/-- the contribution of a move: `1` for the action `l` at `s1`, `0` otherwise.
The move (the unnamed argument) is read by its pre-event state and its action; the result is a
number. -/
def cm : Move sig St → ℚ := fun m =>
  match m.y, m.a with
  | .s1, .l => 1
  | _, _ => 0

/-- the factor of a move: `-1` for chance's move in the pre-event state `s2`, `1` otherwise.
The move (the unnamed argument) is read by its pre-event state; the result is a number. -/
def κ : Move sig St → ℚ := fun m =>
  match m.y with
  | .s2 => -1
  | _ => 1

/-- the data of the recursion: the AI player is free, chance plays `go` (`Ex.pol`), continuation
`{0}`.
It has no parameters; the result is the data of the recursion on `game` with values in ℚ. -/
def spec : SetSpec game ℚ where
  free := fun i => decide (i = Mv.ai)
  σ := Ex.pol
  cm := cm
  κ := κ
  cont := fun _ => {0}

/-- the form is well formed, by the kernel (`wfB_iff`).  It has no parameters. -/
theorem game_wf : game.WF := game.wfB_iff.1 (by decide +kernel)

/-- the policy `σ` of `spec` is a policy at the draws of `game`.  It has no parameters. -/
theorem pol_policy : spec.σ.IsPolicyAtDraws game := by
  constructor
  · intro e y a ha
    obtain ⟨w, hw, -⟩ := ha
    cases e <;> simp [spec, Ex.pol, FinDist.pure] at hw <;> obtain ⟨rfl, -⟩ := hw <;>
      simp [EventGameForm.menuAt]
  · intro x p hp hne
    cases p with
    | mk e y => cases e <;> exact FinDist.isProb_pure _

/-- the pre-event states determine the source: `s1` is drawn at `s1` only, `s0` and `s2` at `s0`
only.  It has no parameters. -/
theorem sourceDetermined : SourceDetermined game := by
  have key : ∀ m, game.IsMove m → m.src = if m.y = .s1 then .s1 else .s0 := by
    rintro ⟨x, e, y, a, x'⟩ ⟨⟨w, hw, -⟩, -⟩
    cases x <;> simp [game] at hw <;> aesop
  intro m m' hm hm' hy
  rw [key m hm, key m' hm', hy]

/-- the value 1/2 is feasible at `s0`: the choice `l` where the factor is `1` and `r` where it is
`-1`.  It has no parameters. -/
theorem half_mem_feas : (1 / 2 : ℚ) ∈ spec.feas .s0 := by
  rw [← spec.gens_meaning game_wf.rank_lt pol_policy.onMenu (fun _ => [0]) fun _ => ?_]
  · refine subset_convexHull ℚ _ ?_
    rw [show spec.gens (fun _ => [0]) .s0 = [0, 1 / 2, -1 / 2, 0] by decide +kernel]
    simp [gset]
  · have : gset [(0 : ℚ)] = {0} := by ext u; simp [gset]
    rw [this, convexHull_singleton]
    rfl

/-- every state policy has the value 0 at `s0`: the two occurrences of `s1` cancel.

* `τ`: the state policy of the AI player
* `hτ`: the hypothesis that it is on the menus

The result is that the value of `τ` at `s0` is 0. -/
theorem freeValue_s0 (τ : StatePolicy sig St ℚ) (hτ : τ.OnMenu game) :
    spec.freeValue (fun _ => 0) τ .s0 = 0 := by
  rw [spec.freeValue_eq (fun _ => 0) game_wf.rank_lt pol_policy.onMenu τ hτ]
  simp [game, isTerminal, spec, Ex.pol, cm, κ, FinDist.expect, FinDist.pure]

/-- **Lemma 1 fails with a negative factor**: the form is well formed, `σ` is a policy, the
continuation sets are `{0}` and the pre-event states determine the source (`sourceDetermined`), but
one factor is `-1`; 1/2 is feasible at `s0` and no mixture of state policies reaches it.
It has no parameters. -/
theorem feas_ne_convexHull_pure :
    spec.feas .s0 ≠ convexHull ℚ {u | ∃ τ, PureOn game τ ∧
      u = (spec.lin (spec.σ.updateGroup spec.free τ) fun _ => 0).value 0 .s0} :=
  feas_ne_convexHull_of_zero spec _ _ half_mem_feas (by norm_num) freeValue_s0

end SignedFactor

end Aspiration

end SafeAgents
