import SafeAgents.Rules.HierPlay

/-!
# What happens in the world if the robot's model is only roughly right

The theorems on a robot that keeps its limits (`SafeAgents/Rules/HierPlay.lean`,
`SafeAgents/Rules/HierWorstRule.lean`) speak of means in the robot's own model. Here the play goes
on in a *world* that the model describes only roughly, and the means are those of the world. What
the world does next may depend on the whole past.

* `Events`, `OpenHier.endIn`: what may happen after each past, and the mean of a number at the end
  of the play if this is what happens. A number `n` bounds the steps that are left
  (`OpenHier.Runs`).
* Two ways to say that the model is roughly right. `OpenHier.Close`: in each step it misplaces at
  most the chance `δ`. `OpenHier.CloseUpto`: in each step no chance in the world is more than `2^ε`
  times the one in the model. The second one implies the first one with `δ = 1 − 2^(−ε)`
  (`OpenHier.CloseUpto.close`).
* The bounds on which all others rest. Let a number `f` rise in the mean of the model by at most
  `c s` in the situation `s`, and let these rises add up to at most `B s`. Then its mean at the end
  of the play in the world is at most `f s + B s + D (1 − (1 − δ)^(n s))`, if the values of `f` lie
  between 0 and `D` (`OpenHier.endIn_le`; from below: `OpenHier.le_endIn`), and at most
  `2^(n s ε) (f s + B s)`, if no value is negative (`OpenHier.endIn_upto`). The theorems with
  `_choices` in their names are those for a rise of at most `C` at each of at most `k s` choices.
* `World`: what the world does after each action, and how far it is from a model (`World.Near`,
  `World.Upto`). The events are then those under what the robot does, which may depend on the past
  too. If the model also reckons with something else than what the robot does, the two errors add up
  (`World.Near.close`).
* A second hierarchy with the same menus and the same ends can take the place of the world
  (`SameFrame`, `OpenHier.asWorld`, `OpenHier.endIn_asWorld`).
-/

namespace SafeAgents

open Hierarchy Constrained
open HierProposal (meanAct)

variable {H A Ar ι : Type} {St : ι → Type}

/-- **What really happens**: the law of the next situation, given the situations before, the latest
first, and the present one. So it may depend on things that no model of the hierarchy contains.

* `ι`: the names of the models
* `St`: the states of each model

The result is a type. -/
abbrev Events (ι : Type) (St : ι → Type) : Type :=
  List (Sit ι St) → Sit ι St → Meas ℝ (Sit ι St)

/-- How somebody acts: the chances of the actions, given the situations before, the latest first,
and the present one.

* `ι`: the names of the models
* `St`: the states of each model
* `Ar`: the robot's actions

The result is a type. -/
abbrev Conduct (ι : Type) (St : ι → Type) (Ar : Type) : Type :=
  List (Sit ι St) → Sit ι St → Ar → ℝ

namespace OpenHier

variable (N : OpenHier H A Ar ι St)

/-- Whether the play is over: no model is entered or left, and the situation is at the edge of the
hierarchy.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy, which is the robot's model
* `s`: the situation

The result is a truth value. -/
noncomputable def ended (s : Sit ι St) : Bool := (N.base.hand s).isNone && N.base.atEdge s

/-- The mean of `f` one step after the situation `s`, by the model, if the actions are drawn with
the chances `w`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy, which is the robot's model
* `w`: the chance of each action; probabilities on the menu where this is needed
* `f`: the number that is followed through the play, and the one at its end; there the bound holds
  between them
* `s`: the situation

The result is a real. -/
noncomputable def next (w : Ar → ℝ) (f : Sit ι St → ℝ) (s : Sit ι St) : ℝ :=
  match N.base.hand s with
  | some μ => Meas.expect μ f
  | none => meanAct (N.base.menuAt s) w (N.after f s)

/-- In the world every play ends: `n s` steps at most follow the situation `s`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy, which is the robot's model
* `E`: what happens in the world after each past
* `n`: how many steps are left at most

The result is a proposition. -/
structure Runs (E : Events ι St) (n : Sit ι St → ℕ) : Prop where
  /-- the chances of the next situations are chances -/
  prob : ∀ past s, N.ended s = false → Meas.IsProb (E past s)
  /-- each step leaves fewer steps -/
  shorter : ∀ past s, N.ended s = false → ∀ s' ∈ (E past s).support, n s' < n s

/-- In the world at most `k s` choices follow from the situation `s` on.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy, which is the robot's model
* `E`: what happens in the world after each past; laws of chances, each step leaving fewer steps,
  where this is needed
* `k`: how many choices are left at most

The result is a proposition. -/
structure Counts (E : Events ι St) (k : Sit ι St → ℕ) : Prop where
  /-- entering or leaving a model adds no choice -/
  hand : ∀ past s μ, N.base.hand s = some μ → ∀ s' ∈ (E past s).support, k s' ≤ k s
  /-- after a choice fewer are left -/
  move : ∀ past s, N.Moves s → ∀ s' ∈ (E past s).support, k s' < k s

/-- The mean of `e` at the end of the play in the world.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy, which is the robot's model
* `E`: what happens in the world after each past; laws of chances, each step leaving fewer steps,
  where this is needed
* `n`: how many steps are left at most
* `e`: the number at the end of the play

The result is a real. -/
noncomputable def endIn (E : Events ι St) (n : Sit ι St → ℕ) (e : Sit ι St → ℝ) :
    Sit ι St → List (Sit ι St) → ℝ :=
  rankFix n (fun s v past => if N.ended s then e s else
    Meas.expect (E past s) fun s' => if n s' < n s then v s' (s :: past) else 0) fun _ _ => 0

/-- **The model misplaces at most the chance `δ` in each step.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy, which is the robot's model
* `E`: what happens in the world after each past; laws of chances, each step leaving fewer steps,
  where this is needed
* `q`: what the robot does after each past; it consists of probabilities on the menus where this is
  needed
* `δ`: the chance that the model misplaces at most in each step; it lies between 0 and 1 where this
  is needed

The result is a proposition. -/
def Close (E : Events ι St) (q : Conduct ι St Ar) (δ : ℝ) : Prop :=
  ∀ past s, N.ended s = false → ∀ f : Sit ι St → ℝ, (∀ s', 0 ≤ f s' ∧ f s' ≤ 1) →
    |Meas.expect (E past s) f - N.next (q past s) f s| ≤ δ

/-- **No chance in the world is more than `2^ε` times the one in the model.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy, which is the robot's model
* `E`: what happens in the world after each past; laws of chances, each step leaving fewer steps,
  where this is needed
* `q`: what the robot does after each past; it consists of probabilities on the menus where this is
  needed
* `ε`: the exponent of the factor by which a chance in the world may be greater than in the model;
  not negative where this is needed

The result is a proposition. -/
def CloseUpto (E : Events ι St) (q : Conduct ι St Ar) (ε : ℝ) : Prop :=
  ∀ past s, N.ended s = false → ∀ f : Sit ι St → ℝ, (∀ s', 0 ≤ f s') →
    Meas.expect (E past s) f ≤ 2 ^ ε * N.next (q past s) f s

/-- The chances of the actions are chances, on the menu.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy, which is the robot's model
* `q`: what the robot does after each past; it consists of probabilities on the menus where this is
  needed

The result is a proposition. -/
def Allowed (q : Conduct ι St Ar) : Prop :=
  ∀ past s, N.Moves s → q past s ∈ lawsOn (N.base.menuAt s).toList

variable {N}

/-! ### One step -/

/-- Where a model is entered or left, the play is not over.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy, which is the robot's model (implicit)
* `s`: the situation (implicit)
* `μ`, `hμ`: the law of the next situation, as a model is entered or left here

The result is an equation. -/
theorem ended_hand {s : Sit ι St} {μ : Meas ℝ (Sit ι St)} (hμ : N.base.hand s = some μ) :
    N.ended s = false := by
  rw [ended, hμ]
  rfl

/-- Where the robot chooses, the play is not over.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy, which is the robot's model (implicit)
* `s`: the situation (implicit)
* `hs`: a choice is due in it

The result is an equation. -/
theorem ended_move {s : Sit ι St} (hs : N.Moves s) : N.ended s = false := by
  rw [ended, hs.2, Bool.and_false]

/-- Where the play is over, no model is entered or left, and the situation is at the edge.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy, which is the robot's model (implicit)
* `s`: the situation (implicit)

The result is an equivalence. -/
theorem ended_iff {s : Sit ι St} :
    N.ended s = true ↔ N.base.hand s = none ∧ N.base.atEdge s = true := by
  rw [ended, Bool.and_eq_true, Option.isNone_iff_eq_none]

/-- Before the end either a model is entered or left, or the robot chooses.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy, which is the robot's model (implicit)
* `s`: the situation (implicit)
* `h`: the play is not over (in `endIn_ended`: it is over)

The result is one of two cases. -/
theorem hand_or_moves {s : Sit ι St} (h : N.ended s = false) :
    (∃ μ, N.base.hand s = some μ) ∨ N.Moves s := by
  cases hμ : N.base.hand s with
  | some μ => exact Or.inl ⟨μ, rfl⟩
  | none =>
    refine Or.inr ⟨hμ, ?_⟩
    rw [ended, hμ] at h
    simpa using h

/-- One step where a model is entered or left.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `w`, `f`, `s`: as in `next`
* `μ`, `hμ`: the law of the next situation, as a model is entered or left here

The result is an equation. -/
theorem next_hand (w : Ar → ℝ) (f : Sit ι St → ℝ) {s : Sit ι St} {μ : Meas ℝ (Sit ι St)}
    (hμ : N.base.hand s = some μ) : N.next w f s = Meas.expect μ f := by
  rw [next, hμ]

/-- One step where the robot chooses.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `w`, `f`, `s`: as in `next`
* `hs`: a choice is due in it

The result is an equation. -/
theorem next_move (w : Ar → ℝ) (f : Sit ι St → ℝ) {s : Sit ι St} (hs : N.Moves s) :
    N.next w f s = meanAct (N.base.menuAt s) w (N.after f s) := by
  rw [next, hs.1]

/-- The mean after one step grows with the function.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `w`, `s`, `f`: as in `next`
* `hS`: its laws are laws of chances
* `h`: the play is not over (in `endIn_ended`: it is over)
* `hw`: the chance of each action; probabilities on the menu where this is needed
* `g`, `hfg`: two numbers for each situation, the first one not greater

The result is an inequality. -/
theorem next_mono (hS : N.Sound) {w : Ar → ℝ} {s : Sit ι St} (h : N.ended s = false)
    (hw : N.Moves s → w ∈ lawsOn (N.base.menuAt s).toList) {f g : Sit ι St → ℝ}
    (hfg : ∀ s', f s' ≤ g s') : N.next w f s ≤ N.next w g s := by
  obtain ⟨μ, hμ⟩ | hs := hand_or_moves h
  · rw [next_hand w f hμ, next_hand w g hμ]
    exact Meas.expect_mono (hS.handed s μ hμ).1 fun s' _ => hfg s'
  · rw [next_move w f hs, next_move w g hs]
    exact meanAct_mono (hw hs) fun a ha => after_mono hS hs ha fun _ _ _ _ _ => hfg _

/-- The mean of a constant after one step is this constant.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy, which is the robot's model (implicit)
* `hS`: its laws are laws of chances
* `w`, `hw`: the chance of each action; probabilities on the menu where this is needed
* `s`: the situation (implicit)
* `h`: the play is not over (in `endIn_ended`: it is over)
* `c`: the constant

The result is an equation. -/
theorem next_const (hS : N.Sound) {w : Ar → ℝ} {s : Sit ι St} (h : N.ended s = false)
    (hw : N.Moves s → w ∈ lawsOn (N.base.menuAt s).toList) (c : ℝ) :
    N.next w (fun _ => c) s = c := by
  obtain ⟨μ, hμ⟩ | hs := hand_or_moves h
  · rw [next_hand w _ hμ, compound_expect_const, (hS.handed s μ hμ).2, mul_one]
  · rw [next_move w _ hs]
    exact (Finset.sum_congr rfl fun a ha => by rw [after_const hS hs ha]).trans
      (meanAct_const (hw hs) c)

/-- The mean after one step is linear.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `w`, `f`, `s`: as in `next`
* `g`, `c`, `d`: two numbers for each situation and their factors

The result is an equation. -/
theorem next_lin (w : Ar → ℝ) (f g : Sit ι St → ℝ) (c d : ℝ) (s : Sit ι St) :
    N.next w (fun s' => c * f s' + d * g s') s = c * N.next w f s + d * N.next w g s := by
  cases hμ : N.base.hand s with
  | some μ =>
    rw [next_hand w _ hμ, next_hand w f hμ, next_hand w g hμ, Meas.expect_add_fun]
    have h1 := Meas.expect_smul_fun μ c f
    have h2 := Meas.expect_smul_fun μ d g
    simp only [smul_eq_mul] at h1 h2
    rw [h1, h2]
  | none =>
    unfold next
    rw [hμ]
    show meanAct (N.base.menuAt s) w (N.after (fun s' => c * f s' + d * g s') s) = _
    rw [show N.after (fun s' => c * f s' + d * g s') s = fun a => c * N.after f s a +
      d * N.after g s a from funext fun a => after_lin f g c d s a]
    exact meanAct_lin _ _ _ _ _ _

/-! ### The play in the world -/

variable {E : Events ι St} {n : Sit ι St → ℕ}

/-- The value at the end of the play in the world solves its equation.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `E`, `n`, `e`: as in `endIn`
* `s`: the situation
* `past`: the situations before, the latest first

The result is an equation. -/
theorem endIn_eq (e : Sit ι St → ℝ) (s : Sit ι St) (past : List (Sit ι St)) :
    N.endIn E n e s past = if N.ended s then e s else
      Meas.expect (E past s) fun s' => if n s' < n s then N.endIn E n e s' (s :: past) else 0 := by
  refine congrFun (rankFix_eq (fun s v v' h => funext fun past => ?_) _ s) past
  have h1 : (fun s' => if n s' < n s then v s' (s :: past) else 0) =
      fun s' => if n s' < n s then v' s' (s :: past) else 0 := funext fun s' => by
    split_ifs with hs'
    · rw [h s' hs']
    · rfl
  rw [h1]

/-- Where the play is over, the value is the one of the last situation.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `E`, `n`, `e`: as in `endIn`
* `s`: the situation (implicit)
* `h`: the play is not over (in `endIn_ended`: it is over)
* `past`: the situations before, the latest first

The result is an equation. -/
theorem endIn_ended (e : Sit ι St → ℝ) {s : Sit ι St} (h : N.ended s = true)
    (past : List (Sit ι St)) : N.endIn E n e s past = e s := by
  rw [endIn_eq, h]
  rfl

/-- One step of the play in the world.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `E`, `n`, `e`: as in `endIn`
* `hE`: what happens in the world after each past; laws of chances, each step leaving fewer steps,
  where this is needed
* `s`: the situation (implicit)
* `h`: the play is not over (in `endIn_ended`: it is over)
* `past`: the situations before, the latest first

The result is an equation. -/
theorem endIn_step (hE : N.Runs E n) (e : Sit ι St → ℝ) {s : Sit ι St} (h : N.ended s = false)
    (past : List (Sit ι St)) : N.endIn E n e s past =
      Meas.expect (E past s) fun s' => N.endIn E n e s' (s :: past) := by
  rw [endIn_eq, h]
  exact Meas.expect_congr fun s' hs' => ite_eq_left (hE.shorter past s h s' hs')

/-- Induction over the play in the world.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy, which is the robot's model (implicit)
* `E`, `hE`: what happens in the world after each past; laws of chances, each step leaving fewer
  steps, where this is needed
* `n`: how many steps are left at most (implicit)
* `T`: the statement (implicit)
* `h1`: it holds if the play is over
* `h2`: it holds if it holds after each next step
* `s`: the situation
* `past`: the situations before, the latest first

The result is the statement for each past. -/
theorem runs_induction (hE : N.Runs E n) {T : Sit ι St → List (Sit ι St) → Prop}
    (h1 : ∀ s past, N.ended s = true → T s past)
    (h2 : ∀ s past, N.ended s = false → (∀ s' ∈ (E past s).support, T s' (s :: past)) → T s past)
    (s : Sit ι St) : ∀ past, T s past := by
  induction hk : n s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    intro past
    cases h : N.ended s with
    | true => exact h1 s past h
    | false =>
      exact h2 s past h fun s' hs' => ih _ (hk ▸ hE.shorter past s h s' hs') s' rfl _

/-- The value at the end changes its sign with the function.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `E`, `n`, `hE`, `s`, `past`: as in `runs_induction`
* `e`: the number at the end of the play

The result is an equation. -/
theorem endIn_neg (hE : N.Runs E n) (e : Sit ι St → ℝ) (s : Sit ι St) : ∀ past,
    N.endIn E n (fun s => -e s) s past = -N.endIn E n e s past := by
  refine runs_induction hE (T := fun s past => N.endIn E n (fun s => -e s) s past =
    -N.endIn E n e s past) (fun s past h => ?_) (fun s past h ih => ?_) s
  · rw [endIn_ended _ h, endIn_ended _ h]
  · rw [endIn_step hE _ h, endIn_step hE _ h, Meas.expect_congr ih]
    simpa using Meas.expect_smul_fun (E past s) (-1 : ℝ) fun s' => N.endIn E n e s' (s :: past)

/-- The value at the end moves with a constant.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `E`, `n`, `hE`, `s`, `past`: as in `runs_induction`
* `e`: the number at the end of the play
* `c`: the constant

The result is an equation. -/
theorem endIn_add_const (hE : N.Runs E n) (e : Sit ι St → ℝ) (c : ℝ) (s : Sit ι St) : ∀ past,
    N.endIn E n (fun s => e s + c) s past = N.endIn E n e s past + c := by
  refine runs_induction hE (T := fun s past => N.endIn E n (fun s => e s + c) s past =
    N.endIn E n e s past + c) (fun s past h => ?_) (fun s past h ih => ?_) s
  · rw [endIn_ended _ h, endIn_ended _ h]
  · rw [endIn_step hE _ h, endIn_step hE _ h, Meas.expect_congr ih, Meas.expect_add_fun,
      compound_expect_const, (hE.prob past s h).2, mul_one]

/-- The value at the end grows with the function on the situations where a play can end.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `E`, `n`, `hE`, `s`, `past`: as in `runs_induction`
* `e`, `e'`, `he`: two numbers at the end, the first one not greater

The result is an inequality. -/
theorem endIn_mono (hE : N.Runs E n) {e e' : Sit ι St → ℝ}
    (he : ∀ s, N.ended s = true → e s ≤ e' s) (s : Sit ι St) : ∀ past,
    N.endIn E n e s past ≤ N.endIn E n e' s past := by
  refine runs_induction hE (T := fun s past => N.endIn E n e s past ≤ N.endIn E n e' s past)
    (fun s past h => ?_) (fun s past h ih => ?_) s
  · rw [endIn_ended _ h, endIn_ended _ h]
    exact he s h
  · rw [endIn_step hE _ h, endIn_step hE _ h]
    exact Meas.expect_mono (hE.prob past s h).1 ih

/-- **A quantity that rises by at most `c` in each step** ends at most at `f s` plus the budget
`B s`, if each step takes its `c` from the budget.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `E`, `n`, `hE`, `s`, `past`: as in `runs_induction`
* `f`, `e`, `h0`: the number that is followed through the play, and the one at its end; there the
  bound holds between them
* `c`, `B`, `hB`, `hc`: how much the number may change at most in each situation, and what these
  changes add up to at most; not negative
* `h1`: in each step it rises by at most `c` on average

The result is an inequality. -/
theorem endIn_le_of (hE : N.Runs E n) {f e c B : Sit ι St → ℝ}
    (h0 : ∀ s, N.ended s = true → e s ≤ f s) (hB : ∀ s, 0 ≤ B s)
    (hc : ∀ past s, N.ended s = false → ∀ s' ∈ (E past s).support, c s + B s' ≤ B s)
    (h1 : ∀ past s, N.ended s = false → Meas.expect (E past s) f ≤ f s + c s) (s : Sit ι St) :
    ∀ past, N.endIn E n e s past ≤ f s + B s := by
  refine runs_induction hE (T := fun s past => N.endIn E n e s past ≤ f s + B s)
    (fun s past h => ?_) (fun s past h ih => ?_) s
  · rw [endIn_ended _ h]
    linarith [h0 s h, hB s]
  · rw [endIn_step hE _ h]
    have h2 : Meas.expect (E past s) (fun s' => N.endIn E n e s' (s :: past)) ≤
        Meas.expect (E past s) fun s' => f s' + (B s - c s) :=
      Meas.expect_mono (hE.prob past s h).1 fun s' hs' => by
        linarith [ih s' hs', hc past s h s' hs']
    rw [Meas.expect_add_fun, compound_expect_const, (hE.prob past s h).2, mul_one] at h2
    linarith [h1 past s h]

/-! ### A model that misplaces a little chance in each step -/

variable {q : Conduct ι St Ar} {δ ε : ℝ}

/-- The mean of a function with values between 0 and `D` is off by at most `δ D`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `E`, `q`, `δ`: as in `Close`
* `h`: a next situation
* `past`: the situations before, the latest first (implicit)
* `s`: the situation (implicit)
* `hs`: the play is not over
* `f`: the number that is followed through the play, and the one at its end; there the bound holds
  between them (implicit)
* `D`, `hf`: the range of its values (in `endIn_upto` and `endIn_upto_choices` they are only not
  negative)

The result is an inequality. -/
theorem Close.range (h : N.Close E q δ) {past : List (Sit ι St)} {s : Sit ι St}
    (hs : N.ended s = false) {f : Sit ι St → ℝ} {D : ℝ} (hf : ∀ s', 0 ≤ f s' ∧ f s' ≤ D) :
    |Meas.expect (E past s) f - N.next (q past s) f s| ≤ δ * D := by
  have hD : 0 ≤ D := (hf s).1.trans (hf s).2
  obtain rfl | hD := hD.eq_or_lt
  · have h0 : f = fun _ => 0 := funext fun s' => le_antisymm (hf s').2 (hf s').1
    have h1 := next_lin (N := N) (q past s) f f 0 0 s
    simp only [zero_mul, add_zero] at h1
    rw [h0, h1, compound_expect_const, zero_mul, mul_zero, sub_zero, abs_zero]
  · have h1 := h past s hs (fun s' => D⁻¹ * f s') fun s' =>
      ⟨mul_nonneg (inv_nonneg.2 hD.le) (hf s').1, by
        rw [inv_mul_le_iff₀ hD, mul_one]
        exact (hf s').2⟩
    have h2 := next_lin (N := N) (q past s) f f D⁻¹ 0 s
    simp only [zero_mul, add_zero] at h2
    have h3 := Meas.expect_smul_fun (E past s) D⁻¹ f
    simp only [smul_eq_mul] at h3
    rw [h2, h3, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hD), inv_mul_le_iff₀ hD] at h1
    linarith

/-- **The errors of the steps add up**, however the limit for one step is known: `f` rises by at
most `c s`, plus `δ` times the greatest value, for every function below `f`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `E`, `n`, `hE`, `s`, `past`: as in `runs_induction`
* `δ`, `hδ0`, `hδ1`: the chance that the model misplaces at most in each step; it lies between 0 and
  1 where this is needed
* `f`, `e`, `h0`: the number that is followed through the play, and the one at its end; there the
  bound holds between them
* `c`, `B`, `hc0`, `hB`, `hcB`: how much the number may change at most in each situation, and what
  these changes add up to at most; not negative
* `D`, `hf`: the range of its values (in `endIn_upto` and `endIn_upto_choices` they are only not
  negative)
* `h1`: in each step a number between 0 and `R` that is nowhere greater than `f` is on average at
  most `f s + c s + δ R`

The result is an inequality. -/
theorem endIn_le_of_step (hE : N.Runs E n) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {f e c B : Sit ι St → ℝ}
    {D : ℝ} (hf : ∀ s, 0 ≤ f s ∧ f s ≤ D) (h0 : ∀ s, N.ended s = true → e s ≤ f s)
    (hc0 : ∀ s, 0 ≤ c s) (hB : ∀ s, 0 ≤ B s)
    (hcB : ∀ past s, N.ended s = false → ∀ s' ∈ (E past s).support, c s + B s' ≤ B s)
    (h1 : ∀ past s, N.ended s = false → ∀ (R : ℝ) (g : Sit ι St → ℝ),
      (∀ s', 0 ≤ g s' ∧ g s' ≤ R) → (∀ s', g s' ≤ f s') →
        Meas.expect (E past s) g ≤ f s + c s + δ * R) (s : Sit ι St) :
    ∀ past, N.endIn E n e s past ≤ f s + B s + D * (1 - (1 - δ) ^ n s) := by
  have hD : ∀ s : Sit ι St, 0 ≤ D := fun s => (hf s).1.trans (hf s).2
  have hg0 : ∀ m : ℕ, 0 ≤ 1 - (1 - δ) ^ m := fun m =>
    sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 hδ1) (sub_le_self 1 hδ0))
  have key : ∀ past, N.endIn E n e s past ≤ D ∧
      N.endIn E n e s past ≤ f s + B s + D * (1 - (1 - δ) ^ n s) := by
    refine runs_induction hE (T := fun s past => N.endIn E n e s past ≤ D ∧
      N.endIn E n e s past ≤ f s + B s + D * (1 - (1 - δ) ^ n s)) (fun s past h => ?_)
        (fun s past h ih => ?_) s
    · rw [endIn_ended _ h]
      have h2 := mul_nonneg (hD s) (hg0 (n s))
      exact ⟨(h0 s h).trans (hf s).2, by linarith [h0 s h, hB s]⟩
    · have hp := hE.prob past s h
      have h2 : N.endIn E n e s past ≤ D := by
        rw [endIn_step hE _ h]
        have h3 := Meas.expect_mono hp.1 fun s' hs' => (ih s' hs').1
        rwa [compound_expect_const, hp.2, mul_one] at h3
      refine ⟨h2, ?_⟩
      obtain ⟨m, hm⟩ : ∃ m, n s = m + 1 := by
        obtain ⟨s', hs'⟩ : ∃ s', s' ∈ (E past s).support := by
          by_contra h3
          push Not at h3
          have h4 : E past s = 0 := Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem h3)
          have h5 := hp.2
          rw [h4] at h5
          simp [Meas.mass] at h5
        exact ⟨n s - 1, by have := hE.shorter past s h s' hs'; omega⟩
      have hg : 1 - (1 - δ) ^ n s = (1 - δ) * (1 - (1 - δ) ^ m) + δ := by
        rw [hm, pow_succ]
        ring
      obtain ⟨K, hK⟩ : ∃ K, K = B s - c s + D * (1 - (1 - δ) ^ m) := ⟨_, rfl⟩
      have hb : ∀ s' ∈ (E past s).support, B s' ≤ B s - c s := fun s' hs' => by
        linarith [hcB past s h s' hs']
      have hcs : 0 ≤ B s - c s := by
        by_contra h3
        push Not at h3
        have h4 : ∀ s' ∈ (E past s).support, False := fun s' hs' => by
          linarith [hb s' hs', hB s']
        have h5 : E past s = 0 :=
          Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem h4)
        have h6 := hp.2
        rw [h5] at h6
        simp [Meas.mass] at h6
      have hgm := mul_nonneg (hD s) (hg0 m)
      have hK0 : 0 ≤ K := by rw [hK]; linarith
      have h3 : ∀ s' ∈ (E past s).support, N.endIn E n e s' (s :: past) ≤ min D (f s' + K) :=
        fun s' hs' => by
          refine le_min (ih s' hs').1 ((ih s' hs').2.trans ?_)
          have h4 : (1 - δ) ^ m ≤ (1 - δ) ^ n s' := pow_le_pow_of_le_one (sub_nonneg.2 hδ1)
            (sub_le_self 1 hδ0) (by have := hE.shorter past s h s' hs'; omega)
          have h5 := mul_le_mul_of_nonneg_left (sub_le_sub_left h4 1) (hD s)
          rw [hK]
          linarith [hb s' hs']
      rw [hg]
      obtain hKD | hKD := le_total D K
      · have h4 : 0 ≤ D * (δ * (1 - δ) ^ m) :=
          mul_nonneg (hD s) (mul_nonneg hδ0 (pow_nonneg (sub_nonneg.2 hδ1) m))
        have h5 : D * ((1 - δ) * (1 - (1 - δ) ^ m) + δ) =
            D * (1 - (1 - δ) ^ m) + D * (δ * (1 - δ) ^ m) := by ring
        rw [h5]
        rw [hK] at hKD
        linarith [(hf s).1, hc0 s]
      · have h4 : ∀ s', 0 ≤ min (D - K) (f s') ∧ min (D - K) (f s') ≤ D - K := fun s' =>
          ⟨le_min (sub_nonneg.2 hKD) (hf s').1, min_le_left _ _⟩
        have h5 := h1 past s h (D - K) _ h4 fun s' => min_le_right _ _
        have h7 : Meas.expect (E past s) (fun s' => N.endIn E n e s' (s :: past)) ≤
            Meas.expect (E past s) fun s' => min (D - K) (f s') + K :=
          Meas.expect_mono hp.1 fun s' hs' => (h3 s' hs').trans_eq (by
            rw [← min_add_add_right, sub_add_cancel])
        rw [Meas.expect_add_fun, compound_expect_const, hp.2, mul_one] at h7
        rw [endIn_step hE _ h]
        have h8 : D * ((1 - δ) * (1 - (1 - δ) ^ m) + δ) =
            (1 - δ) * (D * (1 - (1 - δ) ^ m)) + δ * D := by ring
        have h9 : δ * K = δ * (B s - c s) + δ * (D * (1 - (1 - δ) ^ m)) := by
          rw [hK]
          ring
        have h10 := mul_nonneg hδ0 hcs
        rw [h8]
        rw [mul_sub] at h5
        have h11 : K = B s - c s + D * (1 - (1 - δ) ^ m) := hK
        linarith
  exact fun past => (key past).2

/-- **The errors of the steps add up**: if a quantity with values between 0 and `D` rises by at most
`c s` in the step from `s` by a model that misplaces at most the chance `δ` in each step, it ends in
the world at most at `f s + B s + D (1 − (1 − δ)^(n s))`, with the budget `B` for the rises.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy, which is the robot's model (implicit)
* `E`, `hE`: what happens in the world after each past; laws of chances, each step leaving fewer
  steps, where this is needed
* `n`: how many steps are left at most (implicit)
* `q`, `hq`: what the robot does after each past; it consists of probabilities on the menus where
  this is needed
* `δ`, `hδ0`, `hδ1`, `hc`: the chance that the model misplaces at most in each step; it lies between
  0 and 1 where this is needed
* `hS`: its laws are laws of chances
* `f`, `e`, `h0`: the number that is followed through the play, and the one at its end; there the
  bound holds between them
* `c`, `B`, `hc0`, `hB`, `hcB`: how much the number may change at most in each situation, and what
  these changes add up to at most; not negative
* `D`, `hf`: the range of its values (in `endIn_upto` and `endIn_upto_choices` they are only not
  negative)
* `h1`: in each step it changes by at most this in the mean of the model
* `s`: the situation
* `past`: the situations before, the latest first

The result is an inequality. -/
theorem endIn_le (hS : N.Sound) (hq : N.Allowed q) (hE : N.Runs E n) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hc : N.Close E q δ) {f e c B : Sit ι St → ℝ} {D : ℝ} (hf : ∀ s, 0 ≤ f s ∧ f s ≤ D)
    (h0 : ∀ s, N.ended s = true → e s ≤ f s) (hc0 : ∀ s, 0 ≤ c s) (hB : ∀ s, 0 ≤ B s)
    (hcB : ∀ past s, N.ended s = false → ∀ s' ∈ (E past s).support, c s + B s' ≤ B s)
    (h1 : ∀ past s, N.ended s = false → N.next (q past s) f s ≤ f s + c s) (s : Sit ι St) :
    ∀ past, N.endIn E n e s past ≤ f s + B s + D * (1 - (1 - δ) ^ n s) :=
  endIn_le_of_step hE hδ0 hδ1 hf h0 hc0 hB hcB (fun past s h R g hg hgf => by
    linarith [(abs_le.1 (hc.range (past := past) h hg)).2, h1 past s h,
      next_mono hS h (hq past s) hgf]) s

/-- **The same from below**, for a quantity with values between `lo` and `lo + D` that falls by at
most `c s` in the step from `s`, by the model.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy, which is the robot's model (implicit)
* `E`, `hE`: what happens in the world after each past; laws of chances, each step leaving fewer
  steps, where this is needed
* `n`: how many steps are left at most (implicit)
* `q`, `hq`: what the robot does after each past; it consists of probabilities on the menus where
  this is needed
* `δ`, `hδ0`, `hδ1`, `hc`: the chance that the model misplaces at most in each step; it lies between
  0 and 1 where this is needed
* `hS`: its laws are laws of chances
* `f`, `e`, `h0`: the number that is followed through the play, and the one at its end; there the
  bound holds between them
* `c`, `B`, `hc0`, `hB`, `hcB`: how much the number may change at most in each situation, and what
  these changes add up to at most; not negative
* `lo`, `D`, `hf`: the range of its values (in `endIn_upto` and `endIn_upto_choices` they are only
  not negative)
* `h1`: in each step it changes by at most this in the mean of the model
* `s`: the situation
* `past`: the situations before, the latest first

The result is an inequality. -/
theorem le_endIn (hS : N.Sound) (hq : N.Allowed q) (hE : N.Runs E n) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hc : N.Close E q δ) {f e c B : Sit ι St → ℝ} {lo D : ℝ} (hf : ∀ s, lo ≤ f s ∧ f s ≤ lo + D)
    (h0 : ∀ s, N.ended s = true → f s ≤ e s) (hc0 : ∀ s, 0 ≤ c s) (hB : ∀ s, 0 ≤ B s)
    (hcB : ∀ past s, N.ended s = false → ∀ s' ∈ (E past s).support, c s + B s' ≤ B s)
    (h1 : ∀ past s, N.ended s = false → f s ≤ N.next (q past s) f s + c s) (s : Sit ι St)
    (past : List (Sit ι St)) :
    f s ≤ N.endIn E n e s past + B s + D * (1 - (1 - δ) ^ n s) := by
  have h2 := endIn_le hS hq hE hδ0 hδ1 hc (f := fun s => lo + D - f s)
    (e := fun s => -e s + (lo + D)) (c := c) (B := B) (D := D)
    (fun s => ⟨sub_nonneg.2 (hf s).2, by linarith [(hf s).1]⟩)
    (fun s h => by linarith [h0 s h]) hc0 hB hcB (fun past s h => by
      have h3 := next_lin (N := N) (q past s) (fun _ => lo + D) f 1 (-1) s
      rw [next_const hS h (hq past s)] at h3
      have h4 : (fun s' => 1 * (lo + D) + -1 * f s') = fun s' => lo + D - f s' :=
        funext fun s' => by ring
      rw [h4] at h3
      linarith [h1 past s h]) s past
  rw [endIn_add_const hE, endIn_neg hE] at h2
  linarith

/-! ### A model whose chances are right up to a factor -/

/-- The support of a law of the next situation is not empty.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `E`, `n`, `hE`, `past`, `s`: as in `runs_induction`
* `h`: the play is not over (in `endIn_ended`: it is over)

The result is a next situation. -/
theorem Runs.exists_next (hE : N.Runs E n) (past : List (Sit ι St)) {s : Sit ι St}
    (h : N.ended s = false) : ∃ s', s' ∈ (E past s).support := by
  by_contra h3
  push Not at h3
  have h4 : E past s = 0 := Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem h3)
  have h5 := (hE.prob past s h).2
  rw [h4] at h5
  simp [Meas.mass] at h5

/-- **The factors of the steps multiply.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy, which is the robot's model (implicit)
* `E`, `hE`: what happens in the world after each past; laws of chances, each step leaving fewer
  steps, where this is needed
* `n`: how many steps are left at most (implicit)
* `q`, `hq`: what the robot does after each past; it consists of probabilities on the menus where
  this is needed
* `ε`, `hε`, `hu`: the exponent of the factor by which a chance in the world may be greater than in
  the model; not negative where this is needed
* `hS`: its laws are laws of chances
* `f`, `e`, `h0`: the number that is followed through the play, and the one at its end; there the
  bound holds between them
* `c`, `B`, `hB`, `hcB`: how much the number may change at most in each situation, and what these
  changes add up to at most; not negative
* `hf`: the range of its values (in `endIn_upto` and `endIn_upto_choices` they are only not
  negative)
* `h1`: in each step it changes by at most this in the mean of the model
* `s`: the situation
* `past`: the situations before, the latest first

The result is an inequality. -/
theorem endIn_upto (hS : N.Sound) (hq : N.Allowed q) (hE : N.Runs E n) (hε : 0 ≤ ε)
    (hu : N.CloseUpto E q ε) {f e c B : Sit ι St → ℝ} (hf : ∀ s, 0 ≤ f s)
    (h0 : ∀ s, N.ended s = true → e s ≤ f s) (hB : ∀ s, 0 ≤ B s)
    (hcB : ∀ past s, N.ended s = false → ∀ s' ∈ (E past s).support, c s + B s' ≤ B s)
    (h1 : ∀ past s, N.ended s = false → N.next (q past s) f s ≤ f s + c s) (s : Sit ι St) :
    ∀ past, N.endIn E n e s past ≤ 2 ^ (n s * ε) * (f s + B s) := by
  refine runs_induction hE (T := fun s past => N.endIn E n e s past ≤ 2 ^ (n s * ε) * (f s + B s))
    (fun s past h => ?_) (fun s past h ih => ?_) s
  · rw [endIn_ended _ h]
    have h2 : (1 : ℝ) ≤ 2 ^ (n s * ε) :=
      Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg _) hε)
    have h3 := mul_le_mul_of_nonneg_right h2 (add_nonneg (hf s) (hB s))
    linarith [h0 s h, hB s]
  · have hp := hE.prob past s h
    obtain ⟨s₁, hs₁⟩ := hE.exists_next past h
    obtain ⟨m, hm⟩ : ∃ m, n s = m + 1 := ⟨n s - 1, by have := hE.shorter past s h s₁ hs₁; omega⟩
    have hK : 0 ≤ B s - c s := by linarith [hcB past s h s₁ hs₁, hB s₁]
    have h2 : ∀ s' ∈ (E past s).support,
        N.endIn E n e s' (s :: past) ≤ 2 ^ (m * ε) * (f s' + (B s - c s)) := fun s' hs' => by
      have h3 : ((n s' : ℕ) : ℝ) ≤ m := by
        have := hE.shorter past s h s' hs'
        exact_mod_cast (by omega : n s' ≤ m)
      have h4 : (2 : ℝ) ^ (n s' * ε) ≤ 2 ^ (m * ε) :=
        (Real.rpow_le_rpow_left_iff one_lt_two).2 (mul_le_mul_of_nonneg_right h3 hε)
      refine (ih s' hs').trans (mul_le_mul h4 (by linarith [hcB past s h s' hs'])
        (add_nonneg (hf s') (hB s')) (Real.rpow_nonneg zero_le_two _))
    have h5 := hu past s h (fun s' => f s' + (B s - c s)) fun s' => add_nonneg (hf s') hK
    have h6 := next_lin (N := N) (q past s) f (fun _ => B s - c s) 1 1 s
    simp only [one_mul] at h6
    rw [next_const hS h (hq past s)] at h6
    rw [h6] at h5
    have h7 : (0 : ℝ) ≤ 2 ^ (m * ε) := Real.rpow_nonneg zero_le_two _
    have h8 : (0 : ℝ) ≤ 2 ^ ε := Real.rpow_nonneg zero_le_two _
    have h9 : Meas.expect (E past s) (fun s' => 2 ^ (m * ε) * (f s' + (B s - c s))) =
        2 ^ (m * ε) * Meas.expect (E past s) fun s' => f s' + (B s - c s) :=
      Meas.expect_smul_fun (E past s) ((2 : ℝ) ^ (m * ε)) fun s' => f s' + (B s - c s)
    rw [endIn_step hE _ h]
    refine ((Meas.expect_mono hp.1 h2).trans_eq h9).trans ?_
    have h10 : (2 : ℝ) ^ (n s * ε) = 2 ^ (m * ε) * 2 ^ ε := by
      rw [← Real.rpow_add two_pos, hm]
      push_cast
      ring_nf
    rw [h10, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left ?_ h8)) h7
    linarith [h1 past s h]

/-- **Right up to a factor implies that little is misplaced**: at most the chance `1 − 2^(−ε)`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `E`, `n`, `q`, `ε`, `hS`, `hq`, `hE`, `hu`: as in `endIn_upto`

The result says that the model misplaces at most this chance. -/
theorem CloseUpto.close (hS : N.Sound) (hq : N.Allowed q) (hE : N.Runs E n)
    (hu : N.CloseUpto E q ε) : N.Close E q (1 - 2 ^ (-ε)) := by
  intro past s h f hf
  have hp := hE.prob past s h
  have ht : (0 : ℝ) < 2 ^ (-ε) := Real.rpow_pos_of_pos two_pos _
  have e : (2 : ℝ) ^ (-ε) * 2 ^ ε = 1 := by
    rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
  have h1 := mul_le_mul_of_nonneg_left (hu past s h f fun s' => (hf s').1) ht.le
  have h2 := mul_le_mul_of_nonneg_left
    (hu past s h (fun s' => 1 + -1 * f s') fun s' => by linarith [(hf s').2]) ht.le
  have h3 := next_lin (N := N) (q past s) (fun _ => 1) f 1 (-1) s
  rw [next_const hS h (hq past s), mul_one] at h3
  have h4 : Meas.expect (E past s) (fun s' => 1 + -1 * f s') = 1 - Meas.expect (E past s) f := by
    rw [Meas.expect_add_fun, compound_expect_const, hp.2, mul_one]
    have h5 := Meas.expect_smul_fun (E past s) (-1 : ℝ) f
    simp only [smul_eq_mul] at h5
    rw [h5]
    ring
  rw [← mul_assoc, e, one_mul] at h1 h2
  rw [h3, h4] at h2
  have h5 := Meas.expect_mono hp.1 (f := f) (g := fun _ => 1) fun s' _ => (hf s').2
  have h6 := Meas.expect_mono hp.1 (f := fun _ => 0) (g := f) fun s' _ => (hf s').1
  rw [compound_expect_const, hp.2, mul_one] at h5 h6
  obtain ⟨y, hy⟩ : ∃ y, y = Meas.expect (E past s) f := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = N.next (q past s) f s := ⟨_, rfl⟩
  obtain ⟨t, ht'⟩ : ∃ t : ℝ, t = 2 ^ (-ε) := ⟨_, rfl⟩
  rw [← hy] at h1 h2 h5 h6 ⊢
  rw [← hx] at h1 h2 ⊢
  rw [← ht'] at h1 h2 ht ⊢
  have h7 : 0 ≤ (1 - t) ∨ 1 < t := by
    obtain h | h := le_or_gt t 1
    · exact Or.inl (sub_nonneg.2 h)
    · exact Or.inr h
  obtain h7 | h7 := h7
  · refine abs_le.2 ⟨?_, ?_⟩
    · nlinarith [mul_nonneg h7 h6]
    · nlinarith [mul_nonneg h7 (sub_nonneg.2 h5)]
  · exfalso
    nlinarith [mul_nonneg h6 (sub_pos.2 h7).le, mul_nonneg (sub_nonneg.2 h5) (sub_pos.2 h7).le]

/-! ### The same with a number of choices -/

variable {k : Sit ι St → ℕ}

/-- What one step may cost if only choices cost something.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy, which is the robot's model
* `C`: the cost of a choice; not negative where this is needed
* `s`: the situation

The result is a real. -/
noncomputable def choiceCost (N : OpenHier H A Ar ι St) (C : ℝ) (s : Sit ι St) : ℝ :=
  if (N.base.hand s).isNone then C else 0

/-- If each choice costs at most `C`, the budget `k s · C` is enough for the rest of the play.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `E`, `past`, `s`: as in `runs_induction`
* `k`, `hk`: how many choices are left at most
* `C`, `hC`: the cost of a choice; not negative where this is needed
* `h`: the play is not over (in `endIn_ended`: it is over)
* `s'`: a next situation

The result is an inequality for each next situation. -/
theorem Counts.enough (hk : N.Counts E k) {C : ℝ} (hC : 0 ≤ C) (past : List (Sit ι St))
    {s : Sit ι St} (h : N.ended s = false) :
    ∀ s' ∈ (E past s).support, N.choiceCost C s + k s' * C ≤ k s * C := by
  intro s' hs'
  obtain ⟨μ, hμ⟩ | hs := hand_or_moves h
  · have h1 : N.choiceCost C s = 0 := by rw [choiceCost, hμ]; rfl
    have h2 : ((k s' : ℕ) : ℝ) ≤ k s := by exact_mod_cast hk.hand past s μ hμ s' hs'
    rw [h1, zero_add]
    exact mul_le_mul_of_nonneg_right h2 hC
  · have h1 : N.choiceCost C s = C := by rw [choiceCost, hs.1]; rfl
    have h2 : ((k s' : ℕ) : ℝ) + 1 ≤ k s := by exact_mod_cast hk.move past s hs s' hs'
    have h3 := mul_le_mul_of_nonneg_right h2 hC
    rw [h1]
    linarith

/-- The cost of a step is not negative.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy, which is the robot's model (implicit)
* `C`, `hC`: the cost of a choice; not negative where this is needed
* `s`: the situation

The result is an inequality. -/
theorem choiceCost_nonneg {C : ℝ} (hC : 0 ≤ C) (s : Sit ι St) : 0 ≤ N.choiceCost C s := by
  unfold choiceCost
  split_ifs
  exacts [hC, le_rfl]

/-- A step costs nothing where a model is entered or left, and `C` where the robot chooses.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `w`, `f`, `s`: as in `next`
* `C`: how much it rises at most in the mean at a choice (implicit)
* `h`: the play is not over (in `endIn_ended`: it is over)
* `hh`: where a model is entered or left it does not change in the wrong direction in the mean
* `hm`: at a choice it changes by at most `C` in the mean of the model

The result is an inequality. -/
theorem next_le_cost {w : Ar → ℝ} {f : Sit ι St → ℝ} {C : ℝ} {s : Sit ι St} (h : N.ended s = false)
    (hh : ∀ s μ, N.base.hand s = some μ → Meas.expect μ f ≤ f s)
    (hm : N.Moves s → meanAct (N.base.menuAt s) w (N.after f s) ≤ f s + C) :
    N.next w f s ≤ f s + N.choiceCost C s := by
  obtain ⟨μ, hμ⟩ | hs := hand_or_moves h
  · rw [next_hand w f hμ, choiceCost, hμ]
    simpa using hh s μ hμ
  · rw [next_move w f hs, choiceCost, hs.1]
    exact hm hs

/-- **At most `C` for each choice, and `δ` for each step**: the quantity `f`, with values between 0
and `D`, ends at most at `f s + k s · C + D (1 − (1 − δ)^(n s))`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy, which is the robot's model (implicit)
* `E`, `hE`: what happens in the world after each past; laws of chances, each step leaving fewer
  steps, where this is needed
* `n`: how many steps are left at most (implicit)
* `q`, `hq`: what the robot does after each past; it consists of probabilities on the menus where
  this is needed
* `δ`, `hδ0`, `hδ1`, `hc`: the chance that the model misplaces at most in each step; it lies between
  0 and 1 where this is needed
* `k`, `hk`: how many choices are left at most
* `hS`: its laws are laws of chances
* `f`, `e`, `h0`: the number that is followed through the play, and the one at its end; there the
  bound holds between them
* `D`, `hf`: the range of its values (in `endIn_upto` and `endIn_upto_choices` they are only not
  negative)
* `C`, `hC`: how much it may change at most at a choice; not negative
* `hh`: where a model is entered or left it does not change in the wrong direction in the mean
* `hm`: at a choice it changes by at most `C` in the mean of the model
* `s`: the situation
* `past`: the situations before, the latest first

The result is an inequality. -/
theorem endIn_le_choices (hS : N.Sound) (hq : N.Allowed q) (hE : N.Runs E n) (hk : N.Counts E k)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hc : N.Close E q δ) {f e : Sit ι St → ℝ} {D C : ℝ}
    (hf : ∀ s, 0 ≤ f s ∧ f s ≤ D) (h0 : ∀ s, N.ended s = true → e s ≤ f s) (hC : 0 ≤ C)
    (hh : ∀ s μ, N.base.hand s = some μ → Meas.expect μ f ≤ f s)
    (hm : ∀ past s, N.Moves s → meanAct (N.base.menuAt s) (q past s) (N.after f s) ≤ f s + C)
    (s : Sit ι St) (past : List (Sit ι St)) :
    N.endIn E n e s past ≤ f s + k s * C + D * (1 - (1 - δ) ^ n s) :=
  endIn_le hS hq hE hδ0 hδ1 hc (c := N.choiceCost C) (B := fun s => k s * C) hf h0
    (choiceCost_nonneg hC) (fun _ => mul_nonneg (Nat.cast_nonneg _) hC)
    (fun past _ h => hk.enough hC past h) (fun past s h => next_le_cost h hh (hm past s)) s past

/-- **The same from below**: the quantity `f`, with values between `lo` and `lo + D`, falls by at
most `C` for each choice and by `D (1 − (1 − δ)^(n s))` for what the model misplaces.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `E`, `n`, `q`, `δ`, `k`, `hS`, `hq`, `hE`, `hk`, `hδ0`, `hδ1`, `hc`, `f`, `e`, `D`, `C`,
  `hC`, `s`, `past`: as in `endIn_le_choices`
* `lo`, `hf`: the range of its values (in `endIn_upto` and `endIn_upto_choices` they are only not
  negative)
* `h0`: the number that is followed through the play, and the one at its end; there the bound holds
  between them
* `hh`: where a model is entered or left it does not change in the wrong direction in the mean
* `hm`: at a choice it changes by at most `C` in the mean of the model

The result is an inequality. -/
theorem le_endIn_choices (hS : N.Sound) (hq : N.Allowed q) (hE : N.Runs E n) (hk : N.Counts E k)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hc : N.Close E q δ) {f e : Sit ι St → ℝ} {lo D C : ℝ}
    (hf : ∀ s, lo ≤ f s ∧ f s ≤ lo + D) (h0 : ∀ s, N.ended s = true → f s ≤ e s) (hC : 0 ≤ C)
    (hh : ∀ s μ, N.base.hand s = some μ → f s ≤ Meas.expect μ f)
    (hm : ∀ past s, N.Moves s → f s ≤ meanAct (N.base.menuAt s) (q past s) (N.after f s) + C)
    (s : Sit ι St) (past : List (Sit ι St)) :
    f s ≤ N.endIn E n e s past + k s * C + D * (1 - (1 - δ) ^ n s) := by
  refine le_endIn hS hq hE hδ0 hδ1 hc (c := N.choiceCost C) (B := fun s => k s * C) hf h0
    (choiceCost_nonneg hC) (fun _ => mul_nonneg (Nat.cast_nonneg _) hC)
    (fun past _ h => hk.enough hC past h) (fun past s h => ?_) s past
  obtain ⟨μ, hμ⟩ | hs := hand_or_moves h
  · rw [next_hand _ f hμ, choiceCost, hμ]
    simpa using hh s μ hμ
  · rw [next_move _ f hs, choiceCost, hs.1]
    exact hm past s hs

/-- **At most `C` for each choice, and the factor `2^ε` for each step**: a quantity `f` that is not
negative ends at most at `2^(n s · ε) (f s + k s · C)`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `E`, `n`, `q`, `k`, `hS`, `hq`, `hE`, `hk`, `f`, `e`, `C`, `h0`, `hC`, `hh`, `hm`, `s`,
  `past`: as in `endIn_le_choices`
* `ε`, `hε`, `hu`: the exponent of the factor by which a chance in the world may be greater than in
  the model; not negative where this is needed
* `hf`: the range of its values (in `endIn_upto` and `endIn_upto_choices` they are only not
  negative)

The result is an inequality. -/
theorem endIn_upto_choices (hS : N.Sound) (hq : N.Allowed q) (hE : N.Runs E n) (hk : N.Counts E k)
    (hε : 0 ≤ ε) (hu : N.CloseUpto E q ε) {f e : Sit ι St → ℝ} {C : ℝ} (hf : ∀ s, 0 ≤ f s)
    (h0 : ∀ s, N.ended s = true → e s ≤ f s) (hC : 0 ≤ C)
    (hh : ∀ s μ, N.base.hand s = some μ → Meas.expect μ f ≤ f s)
    (hm : ∀ past s, N.Moves s → meanAct (N.base.menuAt s) (q past s) (N.after f s) ≤ f s + C)
    (s : Sit ι St) (past : List (Sit ι St)) :
    N.endIn E n e s past ≤ 2 ^ (n s * ε) * (f s + k s * C) :=
  endIn_upto hS hq hE hε hu (c := N.choiceCost C) (B := fun s => k s * C) hf h0
    (fun _ => mul_nonneg (Nat.cast_nonneg _) hC) (fun past _ h => hk.enough hC past h)
    (fun past s h => next_le_cost h hh (hm past s)) s past

end OpenHier

/-! ### A world in which the robots act -/

/-- **A world for the robots' actions**: what follows each action, and what follows where a model is
entered or left. Both may depend on everything that has happened.

* `ι`: the names of the models
* `St`: the states of each model
* `Ar`: the robot's actions

The result is a type. -/
structure World (ι : Type) (St : ι → Type) (Ar : Type) where
  /-- the law of the next situation where a model is entered or left -/
  hand : List (Sit ι St) → Sit ι St → Meas ℝ (Sit ι St)
  /-- the law of the next situation after an action -/
  move : List (Sit ι St) → Sit ι St → Ar → Meas ℝ (Sit ι St)

namespace World

/-- What happens in the world if somebody acts by `q`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `W`: the world
* `N`: the hierarchy, which is the robot's model
* `q`: what the robot does after each past; it consists of probabilities on the menus where this is
  needed

The result is what happens after each past. -/
noncomputable def events (W : World ι St Ar) (N : OpenHier H A Ar ι St) (q : Conduct ι St Ar) :
    Events ι St := fun past s =>
  match N.base.hand s with
  | some _ => W.hand past s
  | none => ∑ a ∈ N.base.menuAt s, q past s a • W.move past s a

/-- All plays in the world end, whatever is done, after at most `n s` more steps.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `W`: the world
* `N`: the hierarchy, which is the robot's model
* `n`: how many steps are left at most

The result is a proposition. -/
structure Runs (W : World ι St Ar) (N : OpenHier H A Ar ι St) (n : Sit ι St → ℕ) : Prop where
  /-- where a model is entered or left -/
  hand : ∀ past s μ, N.base.hand s = some μ →
    Meas.IsProb (W.hand past s) ∧ ∀ s' ∈ (W.hand past s).support, n s' < n s
  /-- after an action -/
  move : ∀ past s, N.Moves s → ∀ a ∈ N.base.menuAt s,
    Meas.IsProb (W.move past s a) ∧ ∀ s' ∈ (W.move past s a).support, n s' < n s

/-- **The model misplaces at most the chance `δ` in each step, whatever is done.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `W`: the world
* `N`: the hierarchy, which is the robot's model
* `δ`: the chance that the model misplaces at most in each step; it lies between 0 and 1 where this
  is needed

The result is a proposition. -/
structure Near (W : World ι St Ar) (N : OpenHier H A Ar ι St) (δ : ℝ) : Prop where
  /-- where a model is entered or left -/
  hand : ∀ past s μ, N.base.hand s = some μ → ∀ f : Sit ι St → ℝ, (∀ s', 0 ≤ f s' ∧ f s' ≤ 1) →
    |Meas.expect (W.hand past s) f - Meas.expect μ f| ≤ δ
  /-- after an action -/
  move : ∀ past s, N.Moves s → ∀ a ∈ N.base.menuAt s, ∀ f : Sit ι St → ℝ,
    (∀ s', 0 ≤ f s' ∧ f s' ≤ 1) → |Meas.expect (W.move past s a) f - N.after f s a| ≤ δ

/-- No chance in the world is more than `2^ε` times the one in the model, whatever is done.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `W`: the world
* `N`: the hierarchy, which is the robot's model
* `ε`: the exponent of the factor by which a chance in the world may be greater than in the model;
  not negative where this is needed

The result is a proposition. -/
structure Upto (W : World ι St Ar) (N : OpenHier H A Ar ι St) (ε : ℝ) : Prop where
  /-- where a model is entered or left -/
  hand : ∀ past s μ, N.base.hand s = some μ → ∀ f : Sit ι St → ℝ, (∀ s', 0 ≤ f s') →
    Meas.expect (W.hand past s) f ≤ 2 ^ ε * Meas.expect μ f
  /-- after an action -/
  move : ∀ past s, N.Moves s → ∀ a ∈ N.base.menuAt s, ∀ f : Sit ι St → ℝ, (∀ s', 0 ≤ f s') →
    Meas.expect (W.move past s a) f ≤ 2 ^ ε * N.after f s a

variable {W : World ι St Ar} {N : OpenHier H A Ar ι St} {n : Sit ι St → ℕ} {q q' : Conduct ι St Ar}
  {δ δ' ε : ℝ}

/-- What happens where a model is entered or left.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `s`, `μ`, `hμ`: as in `ended_hand`
* `W`: the world; its laws are laws of chances, or it is near the model, where this is needed
* `q`: what the robot does after each past; it consists of probabilities on the menus where this is
  needed
* `past`: the situations before, the latest first

The result is an equation. -/
theorem events_hand (W : World ι St Ar) (q : Conduct ι St Ar) (past : List (Sit ι St))
    {s : Sit ι St} {μ : Meas ℝ (Sit ι St)} (hμ : N.base.hand s = some μ) :
    W.events N q past s = W.hand past s := by
  rw [events, hμ]

/-- The mean after one step in which somebody acts.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `q`, `past`, `s`, `f`: as in `endIn_le`
* `W`: the world; its laws are laws of chances, or it is near the model, where this is needed
* `hs`: a choice is due in it

The result is an equation. -/
theorem expect_move (W : World ι St Ar) (q : Conduct ι St Ar) (past : List (Sit ι St))
    {s : Sit ι St} (hs : N.Moves s) (f : Sit ι St → ℝ) :
    Meas.expect (W.events N q past s) f =
      meanAct (N.base.menuAt s) (q past s) fun a => Meas.expect (W.move past s a) f := by
  rw [events, hs.1]
  show Meas.expect (∑ a ∈ N.base.menuAt s, q past s a • W.move past s a) f = _
  rw [compound_expect_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [Meas.expect_smul, smul_eq_mul]

/-- A situation that can come after an action comes after one that is on the menu.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `q`, `past`, `s`: as in `endIn_le`
* `W`: the world; its laws are laws of chances, or it is near the model, where this is needed
* `hs`: a choice is due in it
* `s'`, `h`: a next situation

The result is an action after which this situation is possible. -/
theorem mem_move (W : World ι St Ar) (q : Conduct ι St Ar) (past : List (Sit ι St))
    {s : Sit ι St} (hs : N.Moves s) {s' : Sit ι St} (h : s' ∈ (W.events N q past s).support) :
    ∃ a ∈ N.base.menuAt s, s' ∈ (W.move past s a).support := by
  by_contra h1
  push Not at h1
  have h2 : W.events N q past s s' = 0 := by
    rw [events, hs.1]
    show (∑ a ∈ N.base.menuAt s, q past s a • W.move past s a) s' = 0
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun a ha => by
      rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.1 (h1 a ha), smul_zero]
  exact Finsupp.mem_support_iff.1 h h2

/-- In a world in which all plays end they end also for this conduct.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `n`, `q`, `hq`: as in `endIn_le`
* `W`, `hW`: the world; its laws are laws of chances, or it is near the model, where this is needed

The result says that these are laws of chances and that each step leaves fewer steps. -/
theorem Runs.events (hW : W.Runs N n) (hq : N.Allowed q) : N.Runs (W.events N q) n where
  prob past s h := by
    obtain ⟨μ, hμ⟩ | hs := OpenHier.hand_or_moves h
    · rw [events_hand W q past hμ]
      exact (hW.hand past s μ hμ).1
    · have hl := hq past s hs
      refine ⟨fun s' => ?_, ?_⟩
      · rw [World.events, hs.1]
        show 0 ≤ (∑ a ∈ N.base.menuAt s, q past s a • W.move past s a) s'
        rw [Finsupp.finsetSum_apply]
        exact Finset.sum_nonneg fun a ha =>
          mul_nonneg (hl.1 a) ((hW.move past s hs a ha).1.1 s')
      · rw [Meas.mass_eq_expect, expect_move W q past hs]
        refine (Finset.sum_congr rfl fun a ha => ?_).trans (OpenHier.meanAct_const hl 1)
        exact congrArg (q past s a * ·)
          ((Meas.mass_eq_expect _).symm.trans (hW.move past s hs a ha).1.2)
  shorter past s h s' hs' := by
    obtain ⟨μ, hμ⟩ | hs := OpenHier.hand_or_moves h
    · rw [events_hand W q past hμ] at hs'
      exact (hW.hand past s μ hμ).2 s' hs'
    · obtain ⟨a, ha, h1⟩ := mem_move W q past hs hs'
      exact (hW.move past s hs a ha).2 s' h1

/-- **Two sources of errors add up**: what the model gets wrong about each action, and what it gets
wrong about how the actions are chosen.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `q`, `δ`, `hq`, `hS`: as in `endIn_le`
* `W`, `hW`: the world; its laws are laws of chances, or it is near the model, where this is needed
* `q'`, `δ'`, `hδ'`, `h`: the conduct with which the model reckons, and how much chance it misplaces
  at most; not negative

The result says that the model misplaces at most this chance. -/
theorem Near.close (hW : W.Near N δ) (hq : N.Allowed q) (hS : N.Sound) (hδ' : 0 ≤ δ')
    (h : ∀ past s, N.Moves s → ∀ g : Ar → ℝ, (∀ a ∈ N.base.menuAt s, 0 ≤ g a ∧ g a ≤ 1) →
      |meanAct (N.base.menuAt s) (q past s) g - meanAct (N.base.menuAt s) (q' past s) g| ≤ δ') :
    N.Close (W.events N q) q' (δ + δ') := by
  intro past s hs f hf
  obtain ⟨μ, hμ⟩ | hm := OpenHier.hand_or_moves hs
  · rw [events_hand W q past hμ, OpenHier.next_hand _ f hμ]
    exact (hW.hand past s μ hμ f hf).trans (le_add_of_nonneg_right hδ')
  · rw [expect_move W q past hm, OpenHier.next_move _ f hm]
    have h1 := h past s hm (N.after f s) fun a ha => by
      have h2 := OpenHier.after_mono hS hm ha (f := fun _ => 0) (g := f) fun _ _ _ _ _ => (hf _).1
      have h3 := OpenHier.after_mono hS hm ha (f := f) (g := fun _ => 1) fun _ _ _ _ _ => (hf _).2
      rw [OpenHier.after_const hS hm ha] at h2 h3
      exact ⟨h2, h3⟩
    have hl := hq past s hm
    have h2 : |meanAct (N.base.menuAt s) (q past s) (fun a => Meas.expect (W.move past s a) f) -
        meanAct (N.base.menuAt s) (q past s) (N.after f s)| ≤ δ := by
      refine abs_le.2 ⟨?_, ?_⟩
      · have h3 := OpenHier.meanAct_mono hl (f := fun a => 1 * N.after f s a + (-δ) * 1)
          (g := fun a => Meas.expect (W.move past s a) f) fun a ha => by
            linarith [(abs_le.1 (hW.move past s hm a ha f hf)).1]
        rw [OpenHier.meanAct_lin _ _ (N.after f s) (fun _ => 1), OpenHier.meanAct_const hl] at h3
        linarith
      · have h3 := OpenHier.meanAct_mono hl (g := fun a => 1 * N.after f s a + δ * 1)
          (f := fun a => Meas.expect (W.move past s a) f) fun a ha => by
            linarith [(abs_le.1 (hW.move past s hm a ha f hf)).2]
        rw [OpenHier.meanAct_lin _ _ (N.after f s) (fun _ => 1), OpenHier.meanAct_const hl] at h3
        linarith
    refine (abs_sub_le _ (meanAct (N.base.menuAt s) (q past s) (N.after f s)) _).trans ?_
    linarith

/-- A model that misplaces at most the chance `δ` misplaces at most each greater one.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `W`, `hW`: the world; its laws are laws of chances, or it is near the model, where this is needed
* `N`: the hierarchy, which is the robot's model (implicit)
* `δ`: the chance that the model misplaces at most in each step; it lies between 0 and 1 where this
  is needed (implicit)
* `δ'`, `h`: a number that is at least `δ`

The result says that the world is this near. -/
theorem Near.mono (hW : W.Near N δ) (h : δ ≤ δ') : W.Near N δ' where
  hand past s μ hμ f hf := (hW.hand past s μ hμ f hf).trans h
  move past s hs a ha f hf := (hW.move past s hs a ha f hf).trans h

/-- After an action the mean of a function with values between 0 and `D` is off by at most `δ D`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `δ`, `past`, `s`, `f`, `D`: as in `endIn_le`
* `W`, `hW`: the world; its laws are laws of chances, or it is near the model, where this is needed
* `hs`: a choice is due in it
* `a`, `ha`: an action of the menu
* `hf`: the range of its values (in `endIn_upto` and `endIn_upto_choices` they are only not
  negative)

The result is an inequality. -/
theorem Near.range (hW : W.Near N δ) (past : List (Sit ι St)) {s : Sit ι St} (hs : N.Moves s)
    {a : Ar} (ha : a ∈ N.base.menuAt s) {f : Sit ι St → ℝ} {D : ℝ}
    (hf : ∀ s', 0 ≤ f s' ∧ f s' ≤ D) :
    |Meas.expect (W.move past s a) f - N.after f s a| ≤ δ * D := by
  have hD : 0 ≤ D := (hf s).1.trans (hf s).2
  obtain rfl | hD := hD.eq_or_lt
  · have h0 : f = fun _ => 0 := funext fun s' => le_antisymm (hf s').2 (hf s').1
    have h1 := OpenHier.after_lin (N := N) f f 0 0 s a
    simp only [zero_mul, add_zero] at h1
    rw [h0, h1, compound_expect_const, zero_mul, mul_zero, sub_zero, abs_zero]
  · have h1 := hW.move past s hs a ha (fun s' => D⁻¹ * f s') fun s' =>
      ⟨mul_nonneg (inv_nonneg.2 hD.le) (hf s').1, by
        rw [inv_mul_le_iff₀ hD, mul_one]
        exact (hf s').2⟩
    have h2 := OpenHier.after_lin (N := N) f f D⁻¹ 0 s a
    simp only [zero_mul, add_zero] at h2
    have h3 := Meas.expect_smul_fun (W.move past s a) D⁻¹ f
    simp only [smul_eq_mul] at h3
    rw [h2, h3, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hD), inv_mul_le_iff₀ hD] at h1
    linarith

/-- If the model is right about how the actions are chosen, only its errors about the actions count.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `q`, `δ`, `hq`, `hS`: as in `endIn_le`
* `W`, `hW`: the world; its laws are laws of chances, or it is near the model, where this is needed

The result says that the model misplaces at most this chance. -/
theorem Near.close_same (hW : W.Near N δ) (hq : N.Allowed q) (hS : N.Sound) :
    N.Close (W.events N q) q δ := by
  have h := hW.close hq hS (q' := q) le_rfl fun past s _ g _ => by rw [sub_self, abs_zero]
  rwa [add_zero] at h

/-- Chances that are right up to a factor for each action are so for each way to choose the actions.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `q`, `ε`, `hq`: as in `endIn_upto`
* `W`, `hW`: the world; its laws are laws of chances, or it is near the model, where this is needed

The result says how much greater chances in the world can be. -/
theorem Upto.close (hW : W.Upto N ε) (hq : N.Allowed q) : N.CloseUpto (W.events N q) q ε := by
  intro past s hs f hf
  obtain ⟨μ, hμ⟩ | hm := OpenHier.hand_or_moves hs
  · rw [events_hand W q past hμ, OpenHier.next_hand _ f hμ]
    exact hW.hand past s μ hμ f hf
  · rw [expect_move W q past hm, OpenHier.next_move _ f hm]
    have h1 := OpenHier.meanAct_mono (hq past s hm) (f := fun a => Meas.expect (W.move past s a) f)
      (g := fun a => 2 ^ ε * N.after f s a + 0 * 0) fun a ha => by
        linarith [hW.move past s hm a ha f hf]
    rwa [OpenHier.meanAct_lin _ _ (N.after f s) (fun _ => 0), zero_mul, add_zero] at h1

end World

/-! ### A second hierarchy as the world -/

/-- Two hierarchies in which models are entered and left in the same situations, the plays end in
the same ones, and the robot has the same actions.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the first hierarchy
* `N'`: the hierarchy that is the world; it is lawful, with laws of chances, where this is needed

The result is a proposition. -/
structure SameFrame (N N' : OpenHier H A Ar ι St) : Prop where
  /-- a model is entered or left in the same situations -/
  hand_none : ∀ s, N.base.hand s = none ↔ N'.base.hand s = none
  /-- the edge is the same -/
  atEdge : ∀ s, N'.base.atEdge s = N.base.atEdge s
  /-- the menus are the same -/
  menuAt : ∀ s, N'.base.menuAt s = N.base.menuAt s

namespace OpenHier

/-- **A hierarchy as the world**: what happens is what this hierarchy says.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N'`: the hierarchy that is the world; it is lawful, with laws of chances, where this is needed

The result is the world. -/
noncomputable def asWorld (N' : OpenHier H A Ar ι St) : World ι St Ar where
  hand _ s := (N'.base.hand s).getD 0
  move _ s a := match s with
    | [] => 0
    | ix :: up =>
      ((N'.base.model ix.1).moveLawOf ix.2 a).map fun m => (⟨ix.1, m.2⟩ : Σ i, St i) :: up

variable {N N' : OpenHier H A Ar ι St}

/-- The mean after an action in a hierarchy that is taken as the world.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N'`: the hierarchy that is the world; it is lawful, with laws of chances, where this is needed
  (implicit)
* `past`: the situations before, the latest first
* `s`: the situation
* `a`: an action of the menu
* `f`: the number that is followed through the play, and the one at its end; there the bound holds
  between them

The result is an equation. -/
theorem expect_asWorld (past : List (Sit ι St)) (s : Sit ι St) (a : Ar) (f : Sit ι St → ℝ) :
    Meas.expect (N'.asWorld.move past s a) f = N'.after f s a := by
  cases s with
  | nil => exact Finsupp.sum_zero_index
  | cons ix up => exact Meas.expect_map _ _ _

/-- What follows where a model is entered or left in a hierarchy that is taken as the world.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N'`: the hierarchy that is the world; it is lawful, with laws of chances, where this is needed
  (implicit)
* `past`: the situations before, the latest first
* `s`: the situation (implicit)
* `μ`, `hμ`: the law of the next situation, as a model is entered or left here

The result is an equation. -/
theorem asWorld_hand (past : List (Sit ι St)) {s : Sit ι St} {μ : Meas ℝ (Sit ι St)}
    (hμ : N'.base.hand s = some μ) : N'.asWorld.hand past s = μ := by
  show (N'.base.hand s).getD 0 = μ
  rw [hμ]
  rfl

/-- All plays in this world end, with the rank of the hierarchy as the number of steps.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy, which is the robot's model (implicit)
* `N'`, `hN'`, `hS'`: the hierarchy that is the world; it is lawful, with laws of chances, where
  this is needed
* `h`: it has the frame of the robot's model

The result says that its laws are laws of chances and that each step leaves fewer steps. -/
theorem asWorld_runs (hN' : N'.Ok) (hS' : N'.Sound) (h : SameFrame N N') :
    N'.asWorld.Runs N N'.base.rank where
  hand past s μ hμ := by
    obtain ⟨μ', hμ'⟩ : ∃ μ', N'.base.hand s = some μ' := by
      cases h1 : N'.base.hand s with
      | some μ' => exact ⟨μ', rfl⟩
      | none => rw [(h.hand_none s).2 h1] at hμ; exact absurd hμ (by simp)
    rw [asWorld_hand past hμ']
    exact ⟨hS'.handed s μ' hμ', hN'.hand s μ' hμ'⟩
  move past s hs a ha := by
    have hs' : N'.Moves s := ⟨(h.hand_none s).1 hs.1, (h.atEdge s).trans hs.2⟩
    rw [← h.menuAt s] at ha
    cases s with
    | nil => exact absurd hs'.2 (by simp [Hierarchy.atEdge])
    | cons ix up =>
      refine ⟨(hS'.move ix.1 ix.2 hs'.2 a ha).map _, fun s' h1 => ?_⟩
      classical
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h1)
      exact hN'.act ix.1 ix.2 up hs'.1 hs'.2 a ha m hm

/-- **The play in this world is the play of the hierarchy.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `n`, `e`, `s`, `past`: as in `endIn_le`
* `N'`, `hN'`: the hierarchy that is the world; it is lawful, with laws of chances, where this is
  needed
* `h`: it has the frame of the robot's model
* `p`: the behaviour of the robot (implicit)
* `hE`: what happens in the world after each past; laws of chances, each step leaving fewer steps,
  where this is needed

The result is an equation. -/
theorem endIn_asWorld (hN' : N'.Ok) (h : SameFrame N N') {p : Sit ι St → Ar → ℝ} {n : Sit ι St → ℕ}
    (hE : N.Runs (N'.asWorld.events N fun _ => p) n) (e : Sit ι St → ℝ) (s : Sit ι St) : ∀ past,
    N.endIn (N'.asWorld.events N fun _ => p) n e s past = N'.endMean e p s := by
  refine runs_induction hE (T := fun s past =>
    N.endIn (N'.asWorld.events N fun _ => p) n e s past = N'.endMean e p s)
      (fun s past hs => ?_) (fun s past hs ih => ?_) s
  · rw [endIn_ended _ hs]
    obtain ⟨h1, h2⟩ := ended_iff.1 hs
    exact (back_edge _ _ _ ((h.hand_none s).1 h1) ((h.atEdge s).trans h2)).symm
  · rw [endIn_step hE _ hs, Meas.expect_congr ih]
    obtain ⟨μ, hμ⟩ | hm := hand_or_moves hs
    · obtain ⟨μ', hμ'⟩ : ∃ μ', N'.base.hand s = some μ' := by
        cases h1 : N'.base.hand s with
        | some μ' => exact ⟨μ', rfl⟩
        | none => rw [(h.hand_none s).2 h1] at hμ; exact absurd hμ (by simp)
      rw [World.events_hand _ _ past hμ, asWorld_hand past hμ']
      exact (back_hand hN' _ _ _ hμ').symm
    · have hm' : N'.Moves s := ⟨(h.hand_none s).1 hm.1, (h.atEdge s).trans hm.2⟩
      rw [World.expect_move _ _ past hm, endMean_move hN' e p hm', h.menuAt s]
      exact Finset.sum_congr rfl fun a _ => congrArg (p s a * ·) (expect_asWorld past s a _)

end OpenHier

end SafeAgents
