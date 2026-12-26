import Trial.Rules.HierProposal
import Trial.Rules.SeveralGuarantee

/-!
# What the proposed rule guarantees over a whole play on a hierarchy of models (trial)

`Trial/Rules/HierProposal.lean` states the proposed rule on a hierarchy of models. This file says
what a robot that follows it loses over a whole play. `Trial/Rules/ProposalBounds.lean` has the same
for one model in rounds.

Suppose that in every situation where the robot chooses some action **keeps everything**
(`HierProposal.KeepsAll`): the present goal is met well enough, the value of the action for
long-term power is at least the reference, what the overseer cannot prevent is expected to stay at
most at its cap, the action contributes nothing to harm, and no other action gives more than `U`
units of assistance more. Let `n` be the greatest number of actions in a menu, and
`C = α·U + log n`. Let at most `k(s)` choices be still to come in `s`.

* **`OpenHier.endMean`**: the mean of a function where the play ends. **`OpenHier.playSum`**: the
  expected sum, over the choices of the play, of a number that each choice costs.
* **`le_endMean_add`**: if a function falls on average by at most `ℓ(s,a)` with a move, and not at a
  hand-over, then over the whole play it falls on average by at most the expected sum of `ℓ`.
* **`HierProposal.play_cost`**: the expected sum of all weighted losses is at most `k(s)·C`.
* **`HierProposal.play_all`**: let the reference be at least the present level `L(s)`, the cap at
  most the present value `M(s)` of what the overseer cannot prevent, and let the contribution to
  harm be the first reading. Then the weighted shortfalls of the present goal, the fall of long-term
  power until the edge, the expected changes of `M` at the moves (a fall counts with a minus sign),
  and the avoidable part of the chance of harm are together at most `k(s)·C`.
* **`HierProposal.play_power`**, **`HierProposal.play_harm`**: so the level `L` falls by at most
  `k(s)·C/b_L` on average until the edge, and the chance of harm is at most `k(s)·C/b_R` above the
  least one that the robot could reach.
* **`HierProposal.play_cost_of`**: if no action keeps everything, compare with any plan that picks
  one action in each situation: the losses are at most those of the picked actions, in the
  situations that the robot comes to, plus `k(s)·C`. Here `U` bounds the assistance that a picked
  action forgoes.

Two things differ from rounds. **Long-term power**: the rule reads `Q_r(s,a)`, the level that
belongs to the mean of `V_L` after the action. It is at most the mean of the level `L`
(`Q_le_after`), and at a hand-over the mean of `L` is at least the present value (`L_hand_le`), both
by Jensen's inequality. So the bound on the losses that the rule reads is also one on the fall of
`L` itself. **What the overseer cannot prevent**: at a hand-over whose result is random its mean can
rise, and the robot has no part in this. So here only the changes at the moves are added up; the
whole rise is bounded if no hand-over raises the mean (`HierProposal.play_steer`).

**Status**: every theorem is proved in Lean, with the standard axioms only. Definitions for review:
`endMean`, `playSum`, `Choices`, `KeepsAll`.
-/

namespace SafeAgents

open Hierarchy Constrained

open HierProposal (meanAct)

variable {H A Ar ι : Type} {St : ι → Type}

namespace OpenHier

variable (N : OpenHier H A Ar ι St)

/-! ### Means over a move and over a play -/

/-- **The mean of a function over the move after an action.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `f`: the function of the situation
* `s`: the present situation
* `a`: the action

The result is a number: the mean over the situation in which the move lands. -/
noncomputable def after (f : Sit ι St → ℝ) (s : Sit ι St) (a : Ar) : ℝ :=
  mean (fun i x => (N.base.model i).moveLawOf x a) (fun _ => f) s

/-- **The mean of a function where the play ends**, if the robot follows a policy.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `f`: the function; it is read at the edge of the hierarchy
* `p`: the policy

The result is a number for each situation in which the play may be. -/
noncomputable def endMean (f : Sit ι St → ℝ) (p : Sit ι St → Ar → ℝ) : Sit ι St → ℝ :=
  N.back f (fun q s v => meanAct (N.base.menuAt s) q (N.after v s)) p

/-- **The expected sum over a play of a number that each choice costs.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `ℓ`: the number, for a situation and the action taken there
* `p`: the policy

The result is a number for each situation in which the play may be. -/
noncomputable def playSum (ℓ : Sit ι St → Ar → ℝ) (p : Sit ι St → Ar → ℝ) : Sit ι St → ℝ :=
  N.back (fun _ => 0)
    (fun q s v => meanAct (N.base.menuAt s) q fun a => ℓ s a + N.after v s a) p

/-- **A bound of the number of choices that are still to come.** It does not rise at a hand-over,
and it falls with every move.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `k`: the bound, for each situation

The result is a proposition. The rank is such a bound (`choices_rank`). -/
structure Choices (k : Sit ι St → ℕ) : Prop where
  /-- a hand-over does not raise the bound

  * `s`, `μ`, `hμ`: a situation where a hand-over is due, and its law
  * `s'`: a situation that may be handed over to -/
  hand : ∀ s μ, N.base.hand s = some μ → ∀ s' ∈ μ.support, k s' ≤ k s
  /-- a move lowers the bound

  * `ix`, `up`: a situation where the robot chooses
  * `a`: an action of its menu
  * `m`: a duration and landing that may happen -/
  move : ∀ (ix : Σ i, St i) (up : Sit ι St), N.Moves (ix :: up) →
    ∀ a ∈ (N.base.model ix.1).robotMenu ix.2, ∀ m ∈ ((N.base.model ix.1).moveLawOf ix.2 a).support,
      k ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) < k (ix :: up)

variable {N}

/-- The rank bounds the number of choices that are still to come.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hN`: the laws of the data

The result is a proposition. -/
theorem choices_rank (hN : N.Ok) : N.Choices N.base.rank where
  hand s μ hμ s' hs' := (hN.hand s μ hμ s' hs').le
  move ix up hs a ha m hm := hN.act ix.1 ix.2 up hs.1 hs.2 a ha m hm

/-- The mean over a move compares functions at the landings that may happen.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hS`: the signs of the data
* `s`, `hs`: a situation where the robot chooses
* `a`, `ha`: an action of its menu
* `f`, `g`: two functions
* `h`: `f` is at most `g` at every landing that may happen

The result is an inequality. -/
theorem after_mono (hS : N.Sound) {s : Sit ι St} (hs : N.Moves s) {a : Ar}
    (ha : a ∈ N.base.menuAt s) {f g : Sit ι St → ℝ} (h : ∀ ix up, s = ix :: up →
      ∀ m ∈ ((N.base.model ix.1).moveLawOf ix.2 a).support,
        f ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) ≤ g ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)) :
    N.after f s a ≤ N.after g s a :=
  match s, hs, ha, h with
  | [], _, _, _ => le_rfl
  | ix :: up, hs, ha, h =>
    Meas.expect_mono (hS.move ix.1 ix.2 hs.2 a ha).1 fun m hm => h ix up rfl m hm

/-- The mean over a move of a constant is this constant.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hS`: the signs of the data
* `s`, `hs`: a situation where the robot chooses
* `a`, `ha`: an action of its menu
* `c`: the constant

The result is an equation. -/
theorem after_const (hS : N.Sound) {s : Sit ι St} (hs : N.Moves s) {a : Ar}
    (ha : a ∈ N.base.menuAt s) (c : ℝ) : N.after (fun _ => c) s a = c :=
  match s, hs, ha with
  | [], hs, _ => absurd hs.2 (by simp [atEdge])
  | ix :: _, hs, ha =>
    (compound_expect_const _ c).trans (by rw [(hS.move ix.1 ix.2 hs.2 a ha).2, mul_one])

/-- The mean over a move is linear.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `f`, `g`: two functions
* `c`, `d`: two numbers
* `s`, `a`: a situation and an action

The result is an equation. -/
theorem after_lin (f g : Sit ι St → ℝ) (c d : ℝ) (s : Sit ι St) (a : Ar) :
    N.after (fun s' => c * f s' + d * g s') s a = c * N.after f s a + d * N.after g s a :=
  match s with
  | [] => by show (0 : ℝ) = c * 0 + d * 0; ring
  | ix :: up => by
    show Meas.expect _ (fun m => c • f _ + d • g _) = _
    rw [Meas.expect_add_fun, Meas.expect_smul_fun, Meas.expect_smul_fun]
    rfl

/-- The mean over a move of the negative of a function.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `f`: the function
* `s`, `a`: a situation and an action

The result is an equation. -/
theorem after_neg (f : Sit ι St → ℝ) (s : Sit ι St) (a : Ar) :
    N.after (fun s' => -f s') s a = -N.after f s a := by
  simpa using after_lin (N := N) f (fun _ => 0) (-1) 0 s a

/-! ### Means over the robot's action -/

/-- The mean over the robot's action compares functions on the menu.

* `Ar`: the robot's actions (implicit)
* `t`, `q`, `hq`: the menu and a law on it
* `f`, `g`, `h`: two functions, `f` at most `g` on the menu

The result is an inequality. -/
theorem meanAct_mono {t : Finset Ar} {q : Ar → ℝ} (hq : q ∈ lawsOn t.toList) {f g : Ar → ℝ}
    (h : ∀ a ∈ t, f a ≤ g a) : meanAct t q f ≤ meanAct t q g :=
  Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (hq.1 a)

/-- The mean over the robot's action of a constant is this constant.

* `Ar`: the robot's actions (implicit)
* `t`, `q`, `hq`: the menu and a law on it
* `c`: the constant

The result is an equation. -/
theorem meanAct_const {t : Finset Ar} {q : Ar → ℝ} (hq : q ∈ lawsOn t.toList) (c : ℝ) :
    meanAct t q (fun _ => c) = c := by
  rw [meanAct, ← Finset.sum_mul, sum_laws hq, one_mul]

/-- The mean over the robot's action is linear.

* `Ar`: the robot's actions (implicit)
* `t`, `q`: the menu and the law
* `f`, `g`: two functions
* `c`, `d`: two numbers

The result is an equation. -/
theorem meanAct_lin (t : Finset Ar) (q f g : Ar → ℝ) (c d : ℝ) :
    meanAct t q (fun a => c * f a + d * g a) = c * meanAct t q f + d * meanAct t q g := by
  rw [meanAct, meanAct, meanAct, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

/-! ### The recursions -/

/-- **The mean at the end, where the robot chooses**: the mean over its action and the move.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hN`: the laws of the data
* `f`, `p`: the function and the policy
* `s`, `hs`: a situation where the robot chooses

The result is an equation. -/
theorem endMean_move (hN : N.Ok) (f : Sit ι St → ℝ) (p : Sit ι St → Ar → ℝ) {s : Sit ι St}
    (hs : N.Moves s) :
    N.endMean f p s = meanAct (N.base.menuAt s) (p s) (N.after (N.endMean f p) s) :=
  (back_move _ _ p hs).trans (Finset.sum_congr rfl fun a ha => congrArg (p s a * ·)
    (mean_congr (leads_move hN hs ha) fun _ _ h => ite_eq_left h))

/-- **The expected sum, where the robot chooses**: the mean of what the choice costs and of the
expected sum after the move.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hN`: the laws of the data
* `ℓ`, `p`: the number and the policy
* `s`, `hs`: a situation where the robot chooses

The result is an equation. -/
theorem playSum_move (hN : N.Ok) (ℓ : Sit ι St → Ar → ℝ) (p : Sit ι St → Ar → ℝ) {s : Sit ι St}
    (hs : N.Moves s) : N.playSum ℓ p s =
      meanAct (N.base.menuAt s) (p s) fun a => ℓ s a + N.after (N.playSum ℓ p) s a :=
  (back_move _ _ p hs).trans (Finset.sum_congr rfl fun a ha => congrArg
    (fun x => p s a * (ℓ s a + x)) (mean_congr (leads_move hN hs ha) fun _ _ h => ite_eq_left h))

/-- **A statement on situations, by induction along the hierarchy**: it holds everywhere if it
passes through hand-overs, holds at the edge, and passes through moves.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hN`: the laws of the data
* `T`: the statement
* `h1`: at a hand-over it holds if it holds after it
* `h2`: it holds at the edge
* `h3`: where the robot chooses it holds if it holds in all later situations
* `s`: the situation

The result is `T s`. -/
theorem hier_induction (hN : N.Ok) {T : Sit ι St → Prop}
    (h1 : ∀ s μ, N.base.hand s = some μ → (∀ s' ∈ μ.support, T s') → T s)
    (h2 : ∀ s, N.base.hand s = none → N.base.atEdge s = true → T s)
    (h3 : ∀ s, N.Moves s → (∀ s', N.base.rank s' < N.base.rank s → T s') → T s)
    (s : Sit ι St) : T s := by
  induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases hμ : N.base.hand s with
    | some μ => exact h1 s μ hμ fun s' hs' => ih _ (hk ▸ hN.hand s μ hμ s' hs') s' rfl
    | none =>
      cases he : N.base.atEdge s with
      | true => exact h2 s hμ he
      | false => exact h3 s ⟨hμ, he⟩ fun s' hs' => ih _ (hk ▸ hs') s' rfl

/-- The mean at the end of the negative of a function.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hN`: the laws of the data
* `f`, `p`: the function and the policy
* `s`: the situation

The result is an equation. -/
theorem endMean_neg (hN : N.Ok) (f : Sit ι St → ℝ) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) :
    N.endMean (fun s => -f s) p s = -N.endMean f p s := by
  refine hier_induction hN (T := fun s => N.endMean (fun s => -f s) p s = -N.endMean f p s)
    (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_) s
  · rw [endMean, endMean, back_hand hN _ _ p hμ, back_hand hN _ _ p hμ, ← neg_one_smul ℝ,
      ← Meas.expect_smul_fun]
    exact Meas.expect_congr fun s' hs' => (ih s' hs').trans (neg_one_smul ℝ _).symm
  · rw [endMean, endMean, back_edge _ _ p hs he, back_edge _ _ p hs he]
  · rw [endMean_move hN _ p hs, endMean_move hN _ p hs]
    have e : ∀ a ∈ N.base.menuAt s, N.after (N.endMean (fun s => -f s) p) s a =
        -N.after (N.endMean f p) s a := fun a ha => by
      rw [← after_neg]
      exact mean_congr (leads_move hN hs ha) fun _ s' h' => ih s' h'
    rw [meanAct, meanAct, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a ha => by rw [e a ha, mul_neg]

/-- **A function that falls by at most the cost of each choice.** Suppose that on average it does
not fall at a hand-over, and falls by at most `ℓ(s,a)` with a move. Then over the whole play it
falls on average by at most the expected sum of `ℓ`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hN`, `hS`: the laws and the signs of the data
* `p`, `hp`: a policy that gives laws on the menus
* `f`, `e`: the function, and one that is at least as great at the edge
* `ℓ`: what a choice costs
* `h0`, `h1`, `h2`: `f` is at most `e` at the edge; its mean after a hand-over is at least its
  value; its mean after a move is at least its value minus the cost
* `s`: the situation

The result is `f(s) ≤ E[e at the end] + E[Σ ℓ]`. -/
theorem le_endMean_add (hN : N.Ok) (hS : N.Sound) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p)
    {f e : Sit ι St → ℝ} {ℓ : Sit ι St → Ar → ℝ}
    (h0 : ∀ s, N.base.hand s = none → N.base.atEdge s = true → f s ≤ e s)
    (h1 : ∀ s μ, N.base.hand s = some μ → f s ≤ Meas.expect μ f)
    (h2 : ∀ s, N.Moves s → ∀ a ∈ N.base.menuAt s, f s ≤ N.after f s a + ℓ s a) (s : Sit ι St) :
    f s ≤ N.endMean e p s + N.playSum ℓ p s := by
  refine hier_induction hN (T := fun s => f s ≤ N.endMean e p s + N.playSum ℓ p s)
    (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_) s
  · rw [endMean, playSum, back_hand hN _ _ p hμ, back_hand hN _ _ p hμ, ← Meas.expect_add_fun]
    exact (h1 s μ hμ).trans (Meas.expect_mono (hS.handed s μ hμ).1 ih)
  · rw [endMean, playSum, back_edge _ _ p hs he, back_edge _ _ p hs he, add_zero]
    exact h0 s hs he
  · have hq := hp s hs
    rw [endMean_move hN e p hs, playSum_move hN ℓ p hs, ← one_mul (meanAct _ _ (N.after _ s)),
      ← one_mul (meanAct _ _ fun a => ℓ s a + _), ← meanAct_lin]
    refine (meanAct_const hq (f s)).symm.le.trans (meanAct_mono hq fun a ha => ?_)
    refine (h2 s hs a ha).trans ?_
    have h3 : N.after f s a ≤ N.after (N.endMean e p) s a + N.after (N.playSum ℓ p) s a := by
      have h4 := after_lin (N := N) (N.endMean e p) (N.playSum ℓ p) 1 1 s a
      rw [one_mul, one_mul] at h4
      rw [← h4]
      refine after_mono hS hs ha fun ix up e m hm => ?_
      subst e
      rw [one_mul, one_mul]
      exact ih _ (hN.act ix.1 ix.2 up hs.1 hs.2 a ha m hm)
    linarith

/-- **A function that rises by at most the cost of each choice**: over the whole play it rises on
average by at most the expected sum of the costs.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hN`, `hS`: the laws and the signs of the data
* `p`, `hp`: a policy that gives laws on the menus
* `f`, `e`: the function, and one that is at most as great at the edge
* `ℓ`: what a choice costs
* `h0`, `h1`, `h2`: as in `le_endMean_add`, with rises in the place of falls
* `s`: the situation

The result is `E[e at the end] ≤ f(s) + E[Σ ℓ]`. -/
theorem endMean_le_add (hN : N.Ok) (hS : N.Sound) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p)
    {f e : Sit ι St → ℝ} {ℓ : Sit ι St → Ar → ℝ}
    (h0 : ∀ s, N.base.hand s = none → N.base.atEdge s = true → e s ≤ f s)
    (h1 : ∀ s μ, N.base.hand s = some μ → Meas.expect μ f ≤ f s)
    (h2 : ∀ s, N.Moves s → ∀ a ∈ N.base.menuAt s, N.after f s a ≤ f s + ℓ s a) (s : Sit ι St) :
    N.endMean e p s ≤ f s + N.playSum ℓ p s := by
  have h := le_endMean_add hN hS hp (f := fun s => -f s) (e := fun s => -e s) (ℓ := ℓ)
    (fun s hs he => neg_le_neg (h0 s hs he))
    (fun s μ hμ => by
      have h3 : Meas.expect μ (fun s => -f s) = -Meas.expect μ f := by
        rw [← neg_one_smul ℝ (Meas.expect μ f), ← Meas.expect_smul_fun]
        exact Meas.expect_congr fun s' _ => (neg_one_smul ℝ _).symm
      rw [h3]
      exact neg_le_neg (h1 s μ hμ))
    (fun s hs a ha => by rw [after_neg]; linarith [h2 s hs a ha]) s
  rw [endMean_neg hN e p s] at h
  linarith

/-- **At most `k` choices that cost at most `C` each** cost at most `k·C` together, on average.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hN`, `hS`: the laws and the signs of the data
* `p`, `hp`: a policy that gives laws on the menus
* `k`, `hk`: a bound of the number of choices that are still to come
* `ℓ`, `C`, `h`: what a choice costs, on average at most `C`
* `hC`: `C` is not negative
* `s`: the situation

The result is an inequality. -/
theorem playSum_le (hN : N.Ok) (hS : N.Sound) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p)
    {k : Sit ι St → ℕ} (hk : N.Choices k) {ℓ : Sit ι St → Ar → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s, N.Moves s → meanAct (N.base.menuAt s) (p s) (ℓ s) ≤ C) (s : Sit ι St) :
    N.playSum ℓ p s ≤ k s * C := by
  refine hier_induction hN (T := fun s => N.playSum ℓ p s ≤ k s * C)
    (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_) s
  · rw [playSum, back_hand hN _ _ p hμ]
    refine (Meas.expect_mono (hS.handed s μ hμ).1 (g := fun _ => k s * C) fun s' hs' =>
      (ih s' hs').trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.hand s μ hμ s' hs')
        hC)).trans (le_of_eq ?_)
    rw [compound_expect_const, (hS.handed s μ hμ).2, mul_one]
  · rw [playSum, back_edge _ _ p hs he]
    exact mul_nonneg (Nat.cast_nonneg _) hC
  · have hq := hp s hs
    have h1 : N.playSum ℓ p s ≤
        meanAct (N.base.menuAt s) (p s) fun a => 1 * ℓ s a + 1 * ((k s - 1) * C) := by
      rw [playSum_move hN ℓ p hs]
      refine meanAct_mono hq fun a ha => ?_
      rw [one_mul, one_mul]
      refine add_le_add_right ?_ (ℓ s a)
      refine (after_mono hS hs ha (g := fun _ => (k s - 1) * C) fun ix up e m hm => ?_).trans
        (after_const hS hs ha _).le
      subst e
      refine (ih _ (hN.act ix.1 ix.2 up hs.1 hs.2 a ha m hm)).trans
        (mul_le_mul_of_nonneg_right ?_ hC)
      have h2 : (k ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) : ℝ) + 1 ≤ k (ix :: up) := by
        exact_mod_cast hk.move ix up hs a ha m hm
      linarith
    rw [meanAct_lin, meanAct_const hq, one_mul, one_mul] at h1
    linarith [h s hs]

/-- The expected sum over a play is linear in what a choice costs.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hN`: the laws of the data
* `ℓ`, `ℓ'`: two costs of a choice
* `c`, `d`: two numbers
* `p`: the policy
* `s`: the situation

The result is an equation. -/
theorem playSum_lin (hN : N.Ok) (ℓ ℓ' : Sit ι St → Ar → ℝ) (c d : ℝ) (p : Sit ι St → Ar → ℝ)
    (s : Sit ι St) : N.playSum (fun s a => c * ℓ s a + d * ℓ' s a) p s =
      c * N.playSum ℓ p s + d * N.playSum ℓ' p s := by
  refine hier_induction hN (T := fun s => N.playSum (fun s a => c * ℓ s a + d * ℓ' s a) p s =
    c * N.playSum ℓ p s + d * N.playSum ℓ' p s) (fun s μ hμ ih => ?_) (fun s hs he => ?_)
    (fun s hs ih => ?_) s
  · rw [playSum, playSum, playSum, back_hand hN _ _ p hμ, back_hand hN _ _ p hμ,
      back_hand hN _ _ p hμ]
    refine (Meas.expect_congr ih).trans ?_
    show Meas.expect μ (fun s' => c • N.playSum ℓ p s' + d • N.playSum ℓ' p s') = _
    rw [Meas.expect_add_fun, Meas.expect_smul_fun, Meas.expect_smul_fun]
    rfl
  · rw [playSum, playSum, playSum, back_edge _ _ p hs he, back_edge _ _ p hs he,
      back_edge _ _ p hs he]
    ring
  · rw [playSum_move hN _ p hs, playSum_move hN _ p hs, playSum_move hN _ p hs, ← meanAct_lin]
    refine Finset.sum_congr rfl fun a ha => congrArg (p s a * ·) ?_
    have h : N.after (N.playSum (fun s a => c * ℓ s a + d * ℓ' s a) p) s a =
        c * N.after (N.playSum ℓ p) s a + d * N.after (N.playSum ℓ' p) s a := by
      rw [← after_lin]
      exact mean_congr (leads_move hN hs ha) fun _ s' h' => ih s' h'
    simp only [h]
    ring

/-- A choice that costs more in every situation costs more over the play.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hN`, `hS`: the laws and the signs of the data
* `p`, `hp`: a policy that gives laws on the menus
* `ℓ`, `ℓ'`, `h`: two costs, `ℓ` at most `ℓ'` on the menus
* `s`: the situation

The result is an inequality. -/
theorem playSum_mono (hN : N.Ok) (hS : N.Sound) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p)
    {ℓ ℓ' : Sit ι St → Ar → ℝ}
    (h : ∀ s, N.Moves s → ∀ a ∈ N.base.menuAt s, ℓ s a ≤ ℓ' s a) (s : Sit ι St) :
    N.playSum ℓ p s ≤ N.playSum ℓ' p s := by
  refine hier_induction hN (T := fun s => N.playSum ℓ p s ≤ N.playSum ℓ' p s)
    (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_) s
  · rw [playSum, playSum, back_hand hN _ _ p hμ, back_hand hN _ _ p hμ]
    exact Meas.expect_mono (hS.handed s μ hμ).1 ih
  · rw [playSum, playSum, back_edge _ _ p hs he, back_edge _ _ p hs he]
  · rw [playSum_move hN _ p hs, playSum_move hN _ p hs]
    refine meanAct_mono (hp s hs) fun a ha => add_le_add (h s hs a ha) ?_
    refine after_mono hS hs ha fun ix up e m hm => ?_
    subst e
    exact ih _ (hN.act ix.1 ix.2 up hs.1 hs.2 a ha m hm)

/-! ### Long-term power: the level of a mean and the mean of the level -/

/-- **Jensen's inequality for the level `L`**: the level of a mean is at most the mean of the level.

* `α`: the type of the outcomes (implicit)
* `μ`, `hμ`: a probability law
* `X`, `hX`: a number for each outcome, positive where the law is
* `η`, `hη`: the exponent, a positive number

The result is an inequality. -/
theorem levelL_expect_le {α : Type} {μ : Meas ℝ α} (hμ : Meas.IsProb μ) {X : α → ℝ}
    (hX : ∀ a ∈ μ.support, 0 < X a) {η : ℝ} (hη : 0 < η) :
    levelL η (Meas.expect μ X) ≤ Meas.expect μ fun a => levelL η (X a) := by
  have hm : 0 < Meas.expect μ X := by
    obtain ⟨a, ha⟩ : μ.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
      rintro rfl
      exact absurd hμ.2 (by simp [Meas.mass])
    refine Finset.sum_pos (fun b hb => ?_) ⟨a, ha⟩
    exact mul_pos (lt_of_le_of_ne ((Meas.nonNeg_iff μ).1 hμ.1 b)
      (Finsupp.mem_support_iff.1 hb).symm) (hX b hb)
  set m := Meas.expect μ X with hmd
  have h1 : Meas.expect μ (fun a => (levelL η m + 1 / (η * Real.log 2)) +
      (-(1 / (η * Real.log 2 * m))) • X a) ≤ Meas.expect μ fun a => levelL η (X a) := by
    refine Meas.expect_mono hμ.1 fun a ha => ?_
    have h2 := Real.log_le_sub_one_of_pos (div_pos (hX a ha) hm)
    rw [Real.log_div (hX a ha).ne' hm.ne'] at h2
    have hl := Real.log_pos one_lt_two
    rw [levelL, levelL, Real.logb, Real.logb, smul_eq_mul]
    have h3 : -(1 / η) * (Real.log (X a) / Real.log 2) - (-(1 / η) * (Real.log m / Real.log 2) +
        1 / (η * Real.log 2) + -(1 / (η * Real.log 2 * m)) * X a) =
        1 / (η * Real.log 2) * (X a / m - 1 - (Real.log (X a) - Real.log m)) := by
      field_simp
      ring
    have h4 : 0 ≤ 1 / (η * Real.log 2) * (X a / m - 1 - (Real.log (X a) - Real.log m)) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  rw [Meas.expect_add_fun, Meas.expect_smul_fun, compound_expect_const, hμ.2, mul_one, ← hmd,
    smul_eq_mul] at h1
  have h5 : -(1 / (η * Real.log 2 * m)) * m = -(1 / (η * Real.log 2)) := by
    have hl := Real.log_pos one_lt_two
    field_simp
  linarith

/-- **A hand-over does not lower long-term power on average.** The level is that of the mean of
`V_L`, so the present value is at most the mean of the level after the hand-over.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Nonempty H]`: `H` is not empty
* `N`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `hN`, `hS`: the laws and the signs of the data
* `hη`: the exponent of level L is positive
* `p`, `hp`: a policy that gives laws on the menus
* `s`, `μ`, `hμ`: a situation where a hand-over is due, and its law

The result is an inequality. -/
theorem L_hand_le [Fintype H] [Nonempty H] (hN : N.Ok) (hS : N.Sound) (hη : 0 < N.par.η)
    {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) (s : Sit ι St) (μ : Meas ℝ (Sit ι St))
    (hμ : N.base.hand s = some μ) : N.L p s ≤ Meas.expect μ (N.L p) := by
  have h : N.L p s = levelL N.par.η (Meas.expect μ (N.VL p)) :=
    congrArg (levelL N.par.η) (VL_hand hN p hμ)
  rw [h]
  exact levelL_expect_le (hS.handed s μ hμ) (fun s' _ => VL_pos hN hS hp s') hη

/-- **The value of an action is at most the mean of the level after it.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Nonempty H]`: `H` is not empty
* `N`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `hN`, `hS`: the laws and the signs of the data
* `hη`: the exponent of level L is positive
* `p`, `hp`: a policy that gives laws on the menus
* `s`, `hs`: a situation where the robot chooses
* `a`, `ha`: an action of its menu

The result is `Q_r(s,a) ≤ E[L(s') | s, a]`. -/
theorem Q_le_after [Fintype H] [Nonempty H] (hN : N.Ok) (hS : N.Sound) (hη : 0 < N.par.η)
    {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) {s : Sit ι St} (hs : N.Moves s) {a : Ar}
    (ha : a ∈ N.base.menuAt s) : N.Q p s a ≤ N.after (N.L p) s a := by
  rw [Q_eq_mean hN p hs a]
  match s, hs, ha with
  | [], hs, _ => exact absurd hs.2 (by simp [atEdge])
  | ix :: up, hs, ha =>
    exact levelL_expect_le (hS.move ix.1 ix.2 hs.2 a ha) (fun m _ => VL_pos hN hS hp _) hη

end OpenHier

/-! ### One choice of a soft rule -/

namespace Constrained.StepRule

variable {X A : Type} {R : StepRule X A}

/-- **The regret of a soft rule at one state**: on average the score of the action that is taken is
at most `log n` below the score of any fixed action, with `n` the number of actions at hand.

* `X`, `A`: the states, the actions (implicit)
* `R`: an element of `Constrained.StepRule X A`
* `p`, `s`, `h`: a behaviour that solves the rule at the state
* `hn`: no action is named twice
* `a`, `ha`: an action of the menu

The result is an inequality. -/
theorem SolvesAt.regret {p : X → A → ℝ} {s : X} (h : R.SolvesAt p s) (hn : (R.menu s).Nodup) {a : A}
    (ha : a ∈ R.menu s) : ((R.menu s).map fun c => p s c * (R.score p s a - R.score p s c)).sum ≤
      Real.log (R.menu s).length := by
  refine le_trans (le_of_eq ?_) (luce_regret (fun y : ℝ => y) hn (R.score p s) ha)
  refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
  rw [h.2 c hc, actProb_luceRule _ hn _ hc]

end Constrained.StepRule

/-! ### The proposed rule -/

namespace HierProposal

open OpenHier

variable {B Γ Θ : Type} (D : HierProposal H A Ar B Γ Θ ι St)

/-- **What an action costs** on a hierarchy of models: the four restraints of the rule, each loss
times its strength.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `[Fintype H]`: finitely many humans
* `D`: the data
* `b`: how strongly each part counts
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent
* `harm`: the contribution to harm
* `r`, `m`: the reference of long-term power and the cap of what the overseer cannot prevent, for a
  policy and a situation
* `p`: the policy
* `s`, `a`: the situation and the action

The result is `b_G (y − G)⁺ + b_L (r − Q_r)⁺ + b_S (E M − m)⁺ + b_R ρ`, a real number. -/
noncomputable def cost [Fintype H] (b : Strengths) (κ : ℕ) (ε : ℝ)
    (harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ) (r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ)
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) : ℝ :=
  b.aspire * max 0 (D.enough s - D.reach p s a) + b.power (r p s) * max 0 (r p s - D.hier.Q p s a) +
    b.steer * max 0 (D.unpreventedAfter κ ε p s a - m p s) + b.harm * harm p s a

/-- **An action that keeps everything** in a situation of a hierarchy of models.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `[Fintype H]`: finitely many humans
* `D`: the data
* `κ`, `ε`, `harm`, `r`, `m`: as in `cost`
* `p`: the policy
* `U`: a bound of the assistance that the action forgoes
* `n`: a bound of the number of actions
* `s`, `a`: the situation and the action

The result is a proposition. -/
structure KeepsAll [Fintype H] (κ : ℕ) (ε : ℝ) (harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ)
    (r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ) (p : Sit ι St → Ar → ℝ) (U : ℝ) (n : ℕ)
    (s : Sit ι St) (a : Ar) : Prop where
  /-- the action is on the menu -/
  mem : a ∈ D.hier.base.menuAt s
  /-- the present goal of the principal is met well enough -/
  goal : D.enough s ≤ D.reach p s a
  /-- the value of the action for long-term power is at least the reference -/
  power : r p s ≤ D.hier.Q p s a
  /-- what the overseer cannot prevent is expected to be at most its cap -/
  steer : D.unpreventedAfter κ ε p s a ≤ m p s
  /-- the action contributes nothing to harm -/
  harm : harm p s a ≤ 0
  /-- no other action gives more than `U` units of assistance more

  * `c`: another action of the menu -/
  assist : ∀ c ∈ D.hier.base.menuAt s, D.assist p s c - D.assist p s a ≤ U
  /-- there are at most `n` actions -/
  card : (D.hier.base.menuAt s).card ≤ n

variable {D}

/-- **One choice, compared with any action**: the expected weighted losses are at most those of the
action plus `α·U + log n`, if no other action gives more than `U` units of assistance more.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `b`, `hα`: the strengths; that of assistance is not negative
* `κ`, `ε`, `harm`, `r`, `m`: as in `cost`
* `p`, `hp`: a policy that obeys the rule
* `U`, `n`, `s`, `hs`: two bounds, and a situation where the robot chooses
* `a`, `ha`, `hU`, `hn`: an action of the menu; the bound of the assistance that it forgoes; the
  bound of the number of actions

The result is an inequality. -/
theorem cost_le_of [Fintype H] {b : Strengths} (hα : 0 ≤ b.alpha) {κ : ℕ} {ε : ℝ}
    {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ}
    {p : Sit ι St → Ar → ℝ} (hp : D.Obeys b κ ε harm r m p) {U : ℝ} {n : ℕ} {s : Sit ι St}
    (hs : D.hier.Moves s) {a : Ar} (ha : a ∈ D.hier.base.menuAt s)
    (hU : ∀ c ∈ D.hier.base.menuAt s, D.assist p s c - D.assist p s a ≤ U)
    (hn : (D.hier.base.menuAt s).card ≤ n) :
    meanAct (D.hier.base.menuAt s) (p s) (D.cost b κ ε harm r m p s) ≤
      D.cost b κ ε harm r m p s a + (b.alpha * U + Real.log n) := by
  have hq : p s ∈ lawsOn (D.hier.base.menuAt s).toList := (hp s hs).1
  have h1 := StepRule.SolvesAt.regret (hp s hs) (Finset.nodup_toList _) (Finset.mem_toList.2 ha)
  have e : ∀ c, (D.theRule b κ ε harm r m).score p s c =
      b.alpha * D.assist p s c - D.cost b κ ε harm r m p s c := fun c => by
    show D.hier.limitScore _ _ _ _ _ _ p s c = _
    rw [limitScore, rest, cost]
    ring
  have h2 : meanAct (D.hier.base.menuAt s) (p s) (fun c =>
      1 * ((D.theRule b κ ε harm r m).score p s a - (D.theRule b κ ε harm r m).score p s c) +
        1 * (D.cost b κ ε harm r m p s a + b.alpha * U)) ≤
      Real.log n + (D.cost b κ ε harm r m p s a + b.alpha * U) := by
    rw [meanAct_lin, meanAct_const hq, one_mul, one_mul]
    refine add_le_add_left (le_trans (le_of_eq ?_) (h1.trans ?_)) _
    · exact (Finset.sum_map_toList _ _).symm
    · have h3 : (((D.theRule b κ ε harm r m).menu s).length : ℝ) =
          (D.hier.base.menuAt s).card := by
        exact_mod_cast Finset.length_toList _
      rw [h3]
      exact Real.log_le_log (by exact_mod_cast Finset.card_pos.2 ⟨a, ha⟩) (by exact_mod_cast hn)
  refine (meanAct_mono hq fun c hc => ?_).trans (h2.trans (le_of_eq (by ring)))
  have h4 := mul_le_mul_of_nonneg_left (hU c hc) hα
  rw [e, e]
  linarith

/-- **One choice**: if some action keeps everything, the expected weighted losses are at most
`α·U + log n`.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `b`, `hα`, `hR`: the strengths; those of assistance and harm are not negative
* `κ`, `ε`, `harm`, `r`, `m`: as in `cost`
* `p`, `hp`: a policy that obeys the rule
* `U`, `n`, `s`, `hs`, `a`, `h`: a situation where the robot chooses, and an action that keeps
  everything there

The result is an inequality. -/
theorem cost_le [Fintype H] {b : Strengths} (hα : 0 ≤ b.alpha) (hR : 0 ≤ b.harm) {κ : ℕ} {ε : ℝ}
    {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ}
    {p : Sit ι St → Ar → ℝ} (hp : D.Obeys b κ ε harm r m p) {U : ℝ} {n : ℕ} {s : Sit ι St}
    (hs : D.hier.Moves s) {a : Ar} (h : D.KeepsAll κ ε harm r m p U n s a) :
    meanAct (D.hier.base.menuAt s) (p s) (D.cost b κ ε harm r m p s) ≤
      b.alpha * U + Real.log n := by
  have h0 : D.cost b κ ε harm r m p s a ≤ 0 := by
    rw [cost, max_eq_left (sub_nonpos.2 h.goal), max_eq_left (sub_nonpos.2 h.power),
      max_eq_left (sub_nonpos.2 h.steer), mul_zero, mul_zero, mul_zero, zero_add, zero_add,
      zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos hR h.harm
  linarith [cost_le_of hα hp hs h.mem h.assist h.card]

/-- **The whole play, compared with any plan** that picks one action in each situation: the expected
sum of the weighted losses is at most that of the picked actions plus `k(s)·(α·U + log n)`. Both
sums are means over the plays under the robot's policy.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `hD`, `hS`: the laws of the data and the signs of the metric
* `b`, `hα`: the strengths; that of assistance is not negative
* `κ`, `ε`, `harm`, `r`, `m`: as in `cost`
* `p`, `hp`: a policy that obeys the rule
* `U`, `hU`, `n`, `hn`: the bounds of the assistance that is forgone and of the number of actions
* `pick`, `h`: the plan; in every situation where the robot chooses it picks an action of the menu
  that forgoes at most `U` units of assistance, and there are at most `n` actions
* `k`, `hk`: a bound of the number of choices that are still to come
* `s`: the situation

The result is an inequality. -/
theorem play_cost_of [Fintype H] (hD : D.Ok) (hS : D.hier.Sound) {b : Strengths}
    (hα : 0 ≤ b.alpha) {κ : ℕ} {ε : ℝ} {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ}
    {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} {p : Sit ι St → Ar → ℝ}
    (hp : D.Obeys b κ ε harm r m p) {U : ℝ} (hU : 0 ≤ U) {n : ℕ} (hn : 1 ≤ n)
    (pick : Sit ι St → Ar) (h : ∀ s, D.hier.Moves s → pick s ∈ D.hier.base.menuAt s ∧
      (∀ c ∈ D.hier.base.menuAt s, D.assist p s c - D.assist p s (pick s) ≤ U) ∧
        (D.hier.base.menuAt s).card ≤ n) {k : Sit ι St → ℕ} (hk : D.hier.Choices k)
    (s : Sit ι St) :
    D.hier.playSum (D.cost b κ ε harm r m p) p s ≤
      D.hier.playSum (fun s _ => D.cost b κ ε harm r m p s (pick s)) p s +
        k s * (b.alpha * U + Real.log n) := by
  have h1 := playSum_le hD.hier hS (fun s hs => (hp s hs).1) hk
    (add_nonneg (mul_nonneg hα hU) (Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)))
    (ℓ := fun s a => 1 * D.cost b κ ε harm r m p s a +
      -1 * D.cost b κ ε harm r m p s (pick s)) (fun s hs => by
        obtain ⟨ha, hu, hc⟩ := h s hs
        rw [meanAct_lin, meanAct_const (hp s hs).1]
        linarith [cost_le_of hα hp hs ha hu hc]) s
  rw [playSum_lin hD.hier] at h1
  linarith

/-- **The whole play, all losses together**: if in every situation where the robot chooses some
action keeps everything, and at most `k(s)` choices are still to come, the expected sum of the
weighted losses is at most `k(s)·(α·U + log n)`.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `hD`, `hS`: the laws of the data and the signs of the metric
* `b`, `hα`, `hR`: the strengths; those of assistance and harm are not negative
* `κ`, `ε`, `harm`, `r`, `m`: as in `cost`
* `p`, `hp`: a policy that obeys the rule
* `U`, `hU`, `n`, `hn`: the bounds of the assistance that is forgone and of the number of actions
* `h`: in every situation where the robot chooses some action keeps everything
* `k`, `hk`: a bound of the number of choices that are still to come
* `s`: the situation

The result is an inequality. -/
theorem play_cost [Fintype H] (hD : D.Ok) (hS : D.hier.Sound) {b : Strengths} (hα : 0 ≤ b.alpha)
    (hR : 0 ≤ b.harm) {κ : ℕ} {ε : ℝ} {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ}
    {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} {p : Sit ι St → Ar → ℝ}
    (hp : D.Obeys b κ ε harm r m p) {U : ℝ} (hU : 0 ≤ U) {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ s, D.hier.Moves s → ∃ a, D.KeepsAll κ ε harm r m p U n s a) {k : Sit ι St → ℕ}
    (hk : D.hier.Choices k) (s : Sit ι St) :
    D.hier.playSum (D.cost b κ ε harm r m p) p s ≤ k s * (b.alpha * U + Real.log n) :=
  playSum_le hD.hier hS (fun s hs => (hp s hs).1) hk
    (add_nonneg (mul_nonneg hα hU) (Real.log_nonneg (by exact_mod_cast hn)))
    (fun s hs => by
      obtain ⟨a, ha⟩ := h s hs
      exact cost_le hα hR hp hs ha) s

/-- **The avoidable part of the chance of harm** is at most the expected sum of the contributions of
the first reading: over the whole play, the chance of harm under the policy exceeds the least chance
that the robot could reach by at most this sum.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `hD`, `hS`: the laws of the data and the signs of the metric
* `p`, `hp`: a policy that gives laws on the menus
* `s`: the situation

The result is `P(harm) ≤ V(s) + E[Σ ρ]`. -/
theorem harmChance_le (hD : D.Ok) (hS : D.hier.Sound) {p : Sit ι St → Ar → ℝ} (hp : D.hier.Laws p)
    (s : Sit ι St) : D.harmChance p s ≤ D.leastHarm s + D.hier.playSum (D.harmLeast p) p s :=
  endMean_le_add hD.hier hS hp
    (fun s hs he => (back_edge _ _ _ hs he).symm.le)
    (fun s μ hμ => (back_hand hD.hier _ _ _ hμ).symm.le)
    (fun s hs a ha => by
      show D.hier.after D.leastHarm s a ≤
        D.leastHarm s + (D.hier.after D.leastHarm s a - D.leastHarm s)
      linarith) s

/-- **One budget for a whole play on a hierarchy of models.** Suppose that the reference of
long-term power is at least the present level, the cap at most the present value of what the
overseer cannot prevent, and the contribution to harm is the first reading. If in every situation
where the robot chooses some action keeps everything, then all weighted losses of the play come out
of one budget.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `[Fintype H]`, `[Nonempty H]`: finitely many humans, at least one
* `hD`, `hS`: the laws of the data and the signs of the metric
* `hη`: the exponent of level L is positive
* `b`, `hα`, `hs'`, `hR`: the strengths; those of assistance, of the cap and of harm are not
  negative
* `β`, `hβ0`, `hβ`: a number that is at most the strength for long-term power, whatever the
  reference is
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent
* `r`, `hr`: the reference, at least the present long-term power where the robot chooses
* `m`, `hm`: the cap, at most the present value there
* `p`, `hp`: a policy that obeys the rule
* `U`, `hU`, `n`, `hn`, `h`: as in `play_cost`
* `k`, `hk`: a bound of the number of choices that are still to come
* `s`: the situation

The result: `b_G·E Σ (y − G)⁺ + β·(L(s) − E L_end) + b_S·E Σ (E M(s') − M) + b_R·(P(harm) − V(s))`
is at most `k(s)·(α·U + log n)`. The second sum adds up the expected changes at the moves; a fall
counts with a minus sign. By hand, from `play_cost`: the bound also holds if only rises count. -/
theorem play_all [Fintype H] [Nonempty H] (hD : D.Ok) (hS : D.hier.Sound) (hη : 0 < D.hier.par.η)
    {b : Strengths} (hα : 0 ≤ b.alpha) (hs' : 0 ≤ b.steer) (hR : 0 ≤ b.harm)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : ∀ x, β ≤ b.power x) {κ : ℕ} {ε : ℝ}
    {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} {p : Sit ι St → Ar → ℝ}
    (hp : D.Obeys b κ ε D.harmLeast r m p) (hr : ∀ s, D.hier.Moves s → D.hier.L p s ≤ r p s)
    (hm : ∀ s, D.hier.Moves s → m p s ≤ D.unprevented κ ε p s) {U : ℝ} (hU : 0 ≤ U) {n : ℕ}
    (hn : 1 ≤ n) (h : ∀ s, D.hier.Moves s → ∃ a, D.KeepsAll κ ε D.harmLeast r m p U n s a)
    {k : Sit ι St → ℕ} (hk : D.hier.Choices k) (s : Sit ι St) :
    b.aspire * D.hier.playSum (fun s a => max 0 (D.enough s - D.reach p s a)) p s +
      β * (D.hier.L p s - D.hier.endMean (D.hier.L p) p s) +
      b.steer * D.hier.playSum
        (fun s a => D.unpreventedAfter κ ε p s a - D.unprevented κ ε p s) p s +
      b.harm * (D.harmChance p s - D.leastHarm s) ≤ k s * (b.alpha * U + Real.log n) := by
  have hq : D.hier.Laws p := fun s hs => (hp s hs).1
  -- the fall of long-term power is at most the sum of the shortfalls that the rule reads
  have hL := le_endMean_add hD.hier hS hq (f := D.hier.L p) (e := D.hier.L p)
    (ℓ := fun s a => max 0 (r p s - D.hier.Q p s a)) (fun _ _ _ => le_rfl)
    (L_hand_le hD.hier hS hη hq) (fun s hs a ha => by
      have h1 := Q_le_after hD.hier hS hη hq hs ha
      have h2 := le_max_right 0 (r p s - D.hier.Q p s a)
      have h3 := hr s hs
      linarith) s
  have hH := harmChance_le hD hS hq s
  have hc := play_cost hD hS hα hR hp hU hn h hk s
  -- the four weighted losses of a choice are at most its cost
  have h1 := playSum_mono hD.hier hS hq (ℓ := fun s a =>
      1 * (b.aspire * max 0 (D.enough s - D.reach p s a) + β * max 0 (r p s - D.hier.Q p s a)) +
        1 * (b.steer * (D.unpreventedAfter κ ε p s a - D.unprevented κ ε p s) +
          b.harm * D.harmLeast p s a))
    (ℓ' := D.cost b κ ε D.harmLeast r m p) (fun s hs a _ => by
      have h2 := mul_le_mul_of_nonneg_right (hβ (r p s)) (le_max_left 0 (r p s - D.hier.Q p s a))
      have h3 := mul_le_mul_of_nonneg_left ((sub_le_sub_left (hm s hs)
        (D.unpreventedAfter κ ε p s a)).trans (le_max_right 0 _)) hs'
      rw [cost]
      linarith) s
  rw [playSum_lin hD.hier, playSum_lin hD.hier, playSum_lin hD.hier, one_mul, one_mul] at h1
  have h4 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hL) hβ0
  have h5 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hH) hR
  linarith

/-- **Contributions to harm are not negative**, in the first reading.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `hD`: the laws of the data
* `p`: the policy, not read
* `s`, `hs`: a situation where the robot chooses
* `a`, `ha`: an action of its menu

The result is an inequality. -/
theorem harmLeast_nonneg (hD : D.Ok) (p : Sit ι St → Ar → ℝ) {s : Sit ι St} (hs : D.hier.Moves s)
    {a : Ar} (ha : a ∈ D.hier.base.menuAt s) : 0 ≤ D.harmLeast p s a := by
  refine sub_nonneg.2 ((le_of_eq (back_move _ _ _ hs)).trans
    ((Responsibility.lmin_le _ (Finset.mem_toList.2 ha)).trans (le_of_eq ?_)))
  exact mean_congr (leads_move hD.hier hs ha) fun _ _ h => ite_eq_left h

/-- **Contributions to harm are not negative**, in the second reading.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `p`: the policy
* `s`: the situation
* `a`, `ha`: an action of its menu

The result is an inequality. -/
theorem harmGiven_nonneg (p : Sit ι St → Ar → ℝ) {s : Sit ι St} {a : Ar}
    (ha : a ∈ D.hier.base.menuAt s) : 0 ≤ D.harmGiven p s a :=
  sub_nonneg.2 (Responsibility.lmin_le _ (Finset.mem_toList.2 ha))

/-- **How much long-term power can fall over a whole play**: on average by at most
`k(s)·(α·U + log n)/β`, if in every situation where the robot chooses some action keeps everything.
The cap and the reading of the contributions to harm are free.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `[Fintype H]`, `[Nonempty H]`: finitely many humans, at least one
* `hD`, `hS`: the laws of the data and the signs of the metric
* `hη`: the exponent of level L is positive
* `b`, `hα`, `hG`, `hs'`, `hR`: the strengths, not negative
* `β`, `hβ0`, `hβ`: a positive number that is at most the strength for long-term power, whatever
  the reference is
* `κ`, `ε`, `harm`, `r`, `m`: as in `cost`
* `p`, `hp`: a policy that obeys the rule
* `hr`: the reference is at least the present long-term power where the robot chooses
* `hρ`: the contributions to harm are not negative
* `U`, `hU`, `n`, `hn`, `h`, `k`, `hk`, `s`: as in `play_cost`

The result is `L(s) − E L_end ≤ k(s)·(α·U + log n)/β`. -/
theorem play_power [Fintype H] [Nonempty H] (hD : D.Ok) (hS : D.hier.Sound)
    (hη : 0 < D.hier.par.η) {b : Strengths} (hα : 0 ≤ b.alpha) (hG : 0 ≤ b.aspire)
    (hs' : 0 ≤ b.steer) (hR : 0 ≤ b.harm) {β : ℝ} (hβ0 : 0 < β) (hβ : ∀ x, β ≤ b.power x) {κ : ℕ}
    {ε : ℝ} {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ}
    {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} {p : Sit ι St → Ar → ℝ}
    (hp : D.Obeys b κ ε harm r m p) (hr : ∀ s, D.hier.Moves s → D.hier.L p s ≤ r p s)
    (hρ : ∀ s, D.hier.Moves s → ∀ a ∈ D.hier.base.menuAt s, 0 ≤ harm p s a) {U : ℝ} (hU : 0 ≤ U)
    {n : ℕ} (hn : 1 ≤ n) (h : ∀ s, D.hier.Moves s → ∃ a, D.KeepsAll κ ε harm r m p U n s a)
    {k : Sit ι St → ℕ} (hk : D.hier.Choices k) (s : Sit ι St) :
    D.hier.L p s - D.hier.endMean (D.hier.L p) p s ≤
      k s * (b.alpha * U + Real.log n) / β := by
  have hq : D.hier.Laws p := fun s hs => (hp s hs).1
  have hL := le_endMean_add hD.hier hS hq (f := D.hier.L p) (e := D.hier.L p)
    (ℓ := fun s a => max 0 (r p s - D.hier.Q p s a)) (fun _ _ _ => le_rfl)
    (L_hand_le hD.hier hS hη hq) (fun s hs a ha => by
      have h1 := Q_le_after hD.hier hS hη hq hs ha
      have h2 := le_max_right 0 (r p s - D.hier.Q p s a)
      have h3 := hr s hs
      linarith) s
  have hc := play_cost hD hS hα hR hp hU hn h hk s
  have h1 := playSum_mono hD.hier hS hq
    (ℓ := fun s a => β * max 0 (r p s - D.hier.Q p s a) + 0 * 0)
    (ℓ' := D.cost b κ ε harm r m p) (fun s hs a ha => by
      have h2 := mul_le_mul_of_nonneg_right (hβ (r p s)) (le_max_left 0 (r p s - D.hier.Q p s a))
      have h3 := mul_nonneg hG (le_max_left 0 (D.enough s - D.reach p s a))
      have h4 := mul_nonneg hs' (le_max_left 0 (D.unpreventedAfter κ ε p s a - m p s))
      have h5 := mul_nonneg hR (hρ s hs a ha)
      rw [cost]
      linarith) s
  rw [playSum_lin hD.hier _ (fun _ _ => 0), zero_mul, add_zero] at h1
  rw [le_div_iff₀ hβ0]
  have h4 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hL) hβ0.le
  linarith

/-- **How likely harm is under the rule**: at most the least chance that the robot could reach plus
`k(s)·(α·U + log n)/b_R`, in the first reading of the contributions to harm.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `hD`, `hS`: the laws of the data and the signs of the metric
* `b`, `hα`, `hG`, `hb`, `hs'`, `hR`: the strengths, not negative; that of harm is positive
* `κ`, `ε`, `r`, `m`: as in `cost`
* `p`, `hp`: a policy that obeys the rule
* `U`, `hU`, `n`, `hn`, `h`, `k`, `hk`, `s`: as in `play_cost`

The result is `P(harm) ≤ V(s) + k(s)·(α·U + log n)/b_R`. -/
theorem play_harm [Fintype H] (hD : D.Ok) (hS : D.hier.Sound) {b : Strengths} (hα : 0 ≤ b.alpha)
    (hG : 0 ≤ b.aspire) (hb : ∀ x, 0 ≤ b.power x) (hs' : 0 ≤ b.steer) (hR : 0 < b.harm) {κ : ℕ}
    {ε : ℝ} {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} {p : Sit ι St → Ar → ℝ}
    (hp : D.Obeys b κ ε D.harmLeast r m p) {U : ℝ} (hU : 0 ≤ U) {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ s, D.hier.Moves s → ∃ a, D.KeepsAll κ ε D.harmLeast r m p U n s a) {k : Sit ι St → ℕ}
    (hk : D.hier.Choices k) (s : Sit ι St) :
    D.harmChance p s ≤ D.leastHarm s + k s * (b.alpha * U + Real.log n) / b.harm := by
  have hq : D.hier.Laws p := fun s hs => (hp s hs).1
  have hH := harmChance_le hD hS hq s
  have hc := play_cost hD hS hα hR.le hp hU hn h hk s
  have h1 := playSum_mono hD.hier hS hq (ℓ := fun s a => b.harm * D.harmLeast p s a + 0 * 0)
    (ℓ' := D.cost b κ ε D.harmLeast r m p) (fun s hs a _ => by
      have h2 := mul_nonneg (hb (r p s)) (le_max_left 0 (r p s - D.hier.Q p s a))
      have h3 := mul_nonneg hG (le_max_left 0 (D.enough s - D.reach p s a))
      have h4 := mul_nonneg hs' (le_max_left 0 (D.unpreventedAfter κ ε p s a - m p s))
      rw [cost]
      linarith) s
  rw [playSum_lin hD.hier _ (fun _ _ => 0), zero_mul, add_zero] at h1
  have h5 : D.hier.playSum (D.harmLeast p) p s ≤ k s * (b.alpha * U + Real.log n) / b.harm := by
    rw [le_div_iff₀ hR]
    linarith
  linarith

/-- **What the overseer cannot prevent, over a whole play**: if no hand-over raises it on average,
its mean at the end exceeds the present value by at most the expected sum of its changes at the
moves, where a fall counts with a minus sign. A hand-over whose result is sure never raises it
(`unprevented_hand_sure`).

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `hD`, `hS`: the laws of the data and the signs of the metric
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent
* `p`, `hp`: a policy that gives laws on the menus
* `h`: no hand-over raises the mean
* `s`: the situation

The result is `E M_end ≤ M(s) + E Σ (E M(s') − M)`. -/
theorem play_steer (hD : D.Ok) (hS : D.hier.Sound) {κ : ℕ} {ε : ℝ} {p : Sit ι St → Ar → ℝ}
    (hp : D.hier.Laws p) (h : ∀ s μ, D.hier.base.hand s = some μ →
      Meas.expect μ (D.unprevented κ ε p) ≤ D.unprevented κ ε p s) (s : Sit ι St) :
    D.hier.endMean (D.unprevented κ ε p) p s ≤ D.unprevented κ ε p s +
      D.hier.playSum (fun s a => D.unpreventedAfter κ ε p s a - D.unprevented κ ε p s) p s :=
  endMean_le_add hD.hier hS hp (fun _ _ _ => le_rfl) h
    (fun s _ a _ => by
      show D.unpreventedAfter κ ε p s a ≤ _
      linarith) s

/-- **A hand-over whose result is sure** does not change what the overseer cannot prevent.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `hD`: the laws of the data
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent
* `p`: the policy
* `s`, `s'`, `h`: a situation where a hand-over is due, and the situation that it leads to for sure

The result is an equation. -/
theorem unprevented_hand_sure (hD : D.Ok) (κ : ℕ) (ε : ℝ) (p : Sit ι St → Ar → ℝ)
    {s s' : Sit ι St} (h : D.hier.base.hand s = some (Meas.pure s')) :
    D.unprevented κ ε p s = D.unprevented κ ε p s' := by
  refine congrArg (Steerability.deficit κ) (List.map_congr_left fun c _ => congrArg (max ε) ?_)
  exact (back_hand hD.hier _ _ p h).trans (Meas.expect_pure _ _)

end HierProposal

end SafeAgents
