import Trial.Rules.HierPeople

/-!
# What a robot can guarantee on a hierarchy of models, whatever the humans do (trial)

A number `e` is read where the play ends, for example 1 if a harm has occurred and 0 if not. A list
says what the humans may do in each situation (`Trial/Rules/HierPeople.lean`). Three values follow:

* **`W`** (`OpenHier.worst`): the least mean of `e` that the robot can guarantee, whatever the
  humans do;
* **`Γ`** (`OpenHier.helped`): the least mean of `e` that the robot and the humans can reach
  together;
* **`V_x`** (`OpenHier.worst` for `Reactions.only x`): the least mean of `e` that the robot can
  reach if the humans do in each situation what `x` says.

An action raises each of them by some amount: `OpenHier.worstRise`, `.helpRise`, and for the last
one, with the greatest rise over all `x`, `.riskRise`. These are the readings of the robot's
contribution to a harm in rounds (`Trial/Rules/ProposalWorst.lean`, `ProposalKnown.lean`), for any
number `e` and on a hierarchy of models. Main theorems:

* **`play_le_worst`**: whatever the humans do, and also if this is random and depends on the past,
  the mean of `e` is at most `W(s)` plus the expected sum of the rises of `W`.
* **`helped_le_play`**: it is at least `Γ(s)` plus the expected sum of the rises of `Γ`.
* **`play_le_risk`**: for humans who follow `x` it is at most `V_x(s)` plus the expected sum of the
  `riskRise`.
* **`worst_guaranteed`**, **`worst_reached`**: some policy of the robot keeps the mean at `W(s)` or
  below; and the humans can bring about at least `W(s)`, if what they do may depend on the robot's
  present action.
* **`helped_le_only`**, **`only_le_worst`**: `Γ ≤ V_x ≤ W`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. The definitions are
for review; nothing is adopted.
-/

namespace SafeAgents

open Hierarchy Constrained Responsibility

open HierProposal (meanAct)

variable {H A Ar C ι : Type} {St : ι → Type}

namespace Reactions

variable (R : Reactions ι St Ar C)

/-- **The greatest mean after an action**, over what the humans may do.

* `Ar`, `C`, `ι`, `St`: the robot's actions, what the humans can do in one move, the names of the
  models, the states of each model (implicit)
* `R`: what the humans may do
* `f`: a function of the situation
* `s`: the present situation
* `a`: the robot's action

The result is a number. -/
noncomputable def afterWorst (f : Sit ι St → ℝ) (s : Sit ι St) (a : Ar) : ℝ :=
  lmax (R.after f s a) (R.may s)

/-- **The least mean after an action**, over what the humans may do.

* `Ar`, `C`, `ι`, `St`: the robot's actions, what the humans can do in one move, the names of the
  models, the states of each model (implicit)
* `R`: what the humans may do
* `f`: a function of the situation
* `s`: the present situation
* `a`: the robot's action

The result is a number. -/
noncomputable def afterHelp (f : Sit ι St → ℝ) (s : Sit ι St) (a : Ar) : ℝ :=
  lmin (R.after f s a) (R.may s)

/-- **The humans do one given thing in each situation.** The laws of the moves stay the same.

* `Ar`, `C`, `ι`, `St`: the robot's actions, what the humans can do in one move, the names of the
  models, the states of each model (implicit)
* `R`: the laws of the moves
* `x`: what the humans do in each situation

The result is a list with one entry for each situation. -/
def only (x : Sit ι St → C) : Reactions ι St Ar C := { R with may := fun s => [x s] }

/-- **The ways to do one thing in each situation** that the humans may do.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `R`: what the humans may do
* `N`: the hierarchy of models and its metric

The result is a set of functions of the situation. -/
def Ways (N : OpenHier H A Ar ι St) : Set (Sit ι St → C) := {x | ∀ s, N.Moves s → x s ∈ R.may s}

variable {R} {N : OpenHier H A Ar ι St}

/-- One given thing in each situation obeys the laws, if the humans may do it.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `R`: what the humans may do (implicit)
* `N`: the hierarchy of models (implicit)
* `hR`: the laws of what the humans may do
* `x`, `hx`: what the humans do in each situation; they may do it

The result is a proposition. -/
theorem Ok.only (hR : R.Ok N) {x : Sit ι St → C} (hx : x ∈ R.Ways N) : (R.only x).Ok N where
  ne_nil _ _ := List.cons_ne_nil _ _
  prob ix up hs a ha c hc := by
    obtain rfl := List.mem_singleton.1 hc
    exact hR.prob ix up hs a ha _ (hx _ hs)
  leads s hs a ha c hc := by
    obtain rfl := List.mem_singleton.1 hc
    exact hR.leads s hs a ha _ (hx s hs)

/-- There is a way.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `R`: what the humans may do (implicit)
* `N`: the hierarchy of models (implicit)
* `hR`: the laws of what the humans may do
* `c₀`: something that the humans can do somewhere

The result is a proposition. -/
theorem ways_nonempty (hR : R.Ok N) (c₀ : C) : (R.Ways N).Nonempty := by
  classical
  refine ⟨fun s => (R.may s).headD c₀, fun s hs => ?_⟩
  obtain ⟨c, l, h⟩ := List.exists_cons_of_ne_nil (hR.ne_nil s hs)
  show (R.may s).headD c₀ ∈ R.may s
  rw [h]
  exact List.mem_cons_self

/-- The mean after a move reads the function at later situations only.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `R`: what the humans may do (implicit)
* `N`: the hierarchy of models (implicit)
* `hR`: the laws of what the humans may do
* `s`, `hs`, `a`, `ha`, `c`, `hc`: a situation where the robot chooses, an action, and something
  that the humans may do
* `f`, `g`, `h`: two functions that agree at every later situation

The result is an equation. -/
theorem after_congr (hR : R.Ok N) {s : Sit ι St} (hs : N.Moves s) {a : Ar}
    (ha : a ∈ N.base.menuAt s) {c : C} (hc : c ∈ R.may s) {f g : Sit ι St → ℝ}
    (h : ∀ s', N.base.rank s' < N.base.rank s → f s' = g s') : R.after f s a c = R.after g s a c :=
  OpenHier.mean_congr (hR.leads s hs a ha c hc) fun _ s' h' => h s' h'

/-- The mean after a move compares functions at later situations.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `R`: what the humans may do (implicit)
* `N`: the hierarchy of models (implicit)
* `hR`: the laws of what the humans may do
* `s`, `hs`, `a`, `ha`, `c`, `hc`: a situation where the robot chooses, an action, and something
  that the humans may do
* `f`, `g`, `h`: two functions, `f` at most `g` at every later situation

The result is an inequality. -/
theorem after_mono (hR : R.Ok N) {s : Sit ι St} (hs : N.Moves s) {a : Ar}
    (ha : a ∈ N.base.menuAt s) {c : C} (hc : c ∈ R.may s) {f g : Sit ι St → ℝ}
    (h : ∀ s', N.base.rank s' < N.base.rank s → f s' ≤ g s') : R.after f s a c ≤ R.after g s a c :=
  mean_mono hR hs ha hc fun _ s' h' => h s' h'

end Reactions

namespace OpenHier

variable (N : OpenHier H A Ar ι St) (R : Reactions ι St Ar C) (e : Sit ι St → ℝ)

/-- **`W`, the least mean at the end that the robot can guarantee**, whatever the humans do.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models
* `R`: what the humans may do
* `e`: the number that is read at the end
* the last argument: the situation

The result is a number: `e` at the edge, the mean at a hand-over, and where the robot chooses the
least value over its actions of the greatest mean over what the humans may do. -/
noncomputable def worst : Sit ι St → ℝ :=
  N.back e (fun _ s v => lmin (R.afterWorst v s) (N.base.menuAt s).toList) fun _ _ => 0

/-- **`Γ`, the least mean at the end that the robot and the humans can reach together.**

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models
* `R`: what the humans may do
* `e`: the number that is read at the end
* the last argument: the situation

The result is a number: `e` at the edge, the mean at a hand-over, and where the robot chooses the
least mean over its actions and what the humans may do. -/
noncomputable def helped : Sit ι St → ℝ :=
  N.back e (fun _ s v => lmin (R.afterHelp v s) (N.base.menuAt s).toList) fun _ _ => 0

/-- **By how much an action raises `W`.**

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`, `R`, `e`: the hierarchy, what the humans may do, the number at the end
* `s`, `a`: a situation where the robot chooses, and an action

The result is a number. -/
noncomputable def worstRise (s : Sit ι St) (a : Ar) : ℝ :=
  R.afterWorst (N.worst R e) s a - N.worst R e s

/-- **By how much an action raises `Γ`.**

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`, `R`, `e`: the hierarchy, what the humans may do, the number at the end
* `s`, `a`: a situation where the robot chooses, and an action

The result is a number. -/
noncomputable def helpRise (s : Sit ι St) (a : Ar) : ℝ :=
  R.afterHelp (N.helped R e) s a - N.helped R e s

/-- **By how much an action raises what a robot could reach that knows what the humans will do**:
the greatest rise, over the ways to do one thing in each situation.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`, `R`, `e`: the hierarchy, what the humans may do, the number at the end
* `s`, `a`: a situation where the robot chooses, and an action

The result is a number. -/
noncomputable def riskRise (s : Sit ι St) (a : Ar) : ℝ :=
  sSup ((fun x => N.worstRise (R.only x) e s a) '' R.Ways N)

/-- **By how much the rise of the last kind exceeds the least one at this situation.**

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`, `R`, `e`: the hierarchy, what the humans may do, the number at the end
* `s`, `a`: a situation where the robot chooses, and an action

The result is a number. -/
noncomputable def excessRise (s : Sit ι St) (a : Ar) : ℝ :=
  N.riskRise R e s a - lmin (N.riskRise R e s) (N.base.menuAt s).toList

variable {N R e}

/-! ### The recursions -/

/-- `W` where a hand-over is due: the mean.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `e`: the number that is read at the end (implicit)
* `hN`: the laws of the data
* `s`, `μ`, `hμ`: the situation, and the law of the hand-over

The result is an equation. -/
theorem worst_hand (hN : N.Ok) {s : Sit ι St} {μ : Meas ℝ (Sit ι St)}
    (hμ : N.base.hand s = some μ) : N.worst R e s = Meas.expect μ (N.worst R e) :=
  back_hand hN _ _ _ hμ

/-- `W` at the edge: the number there.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `e`: the number that is read at the end (implicit)
* `s`, `hs`, `he`: a situation at the edge

The result is an equation. -/
theorem worst_edge {s : Sit ι St} (hs : N.base.hand s = none) (he : N.base.atEdge s = true) :
    N.worst R e s = e s := back_edge _ _ _ hs he

/-- `W` where the robot chooses: the least value over its actions.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `e`: the number that is read at the end (implicit)
* `hR`: the laws of what the humans may do
* `s`, `hs`: a situation where the robot chooses

The result is an equation. -/
theorem worst_move (hR : R.Ok N) {s : Sit ι St} (hs : N.Moves s) :
    N.worst R e s = lmin (R.afterWorst (N.worst R e) s) (N.base.menuAt s).toList :=
  (back_move _ _ _ hs).trans (lmin_congr _ fun _ ha => lmax_congr _ fun _ hc =>
    Reactions.after_congr hR hs (Finset.mem_toList.1 ha) hc fun _ h => ite_eq_left h)

/-- `Γ` where a hand-over is due: the mean.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `e`: the number that is read at the end (implicit)
* `hN`: the laws of the data
* `s`, `μ`, `hμ`: the situation, and the law of the hand-over

The result is an equation. -/
theorem helped_hand (hN : N.Ok) {s : Sit ι St} {μ : Meas ℝ (Sit ι St)}
    (hμ : N.base.hand s = some μ) : N.helped R e s = Meas.expect μ (N.helped R e) :=
  back_hand hN _ _ _ hμ

/-- `Γ` at the edge: the number there.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `e`: the number that is read at the end (implicit)
* `s`, `hs`, `he`: a situation at the edge

The result is an equation. -/
theorem helped_edge {s : Sit ι St} (hs : N.base.hand s = none) (he : N.base.atEdge s = true) :
    N.helped R e s = e s := back_edge _ _ _ hs he

/-- `Γ` where the robot chooses: the least value over its actions.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `e`: the number that is read at the end (implicit)
* `hR`: the laws of what the humans may do
* `s`, `hs`: a situation where the robot chooses

The result is an equation. -/
theorem helped_move (hR : R.Ok N) {s : Sit ι St} (hs : N.Moves s) :
    N.helped R e s = lmin (R.afterHelp (N.helped R e) s) (N.base.menuAt s).toList :=
  (back_move _ _ _ hs).trans (lmin_congr _ fun _ ha => lmin_congr _ fun _ hc =>
    Reactions.after_congr hR hs (Finset.mem_toList.1 ha) hc fun _ h => ite_eq_left h)

/-- The menu of the robot is not empty where it chooses.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `hN`: the laws of the data
* `s`, `hs`: a situation where the robot chooses

The result is a proposition. -/
theorem menu_ne_nil (hN : N.Ok) {s : Sit ι St} (hs : N.Moves s) : (N.base.menuAt s).toList ≠ [] :=
  Finset.Nonempty.toList_ne_nil (hN.menu s hs.1 hs.2)

/-- **No action lowers `W`, and some action does not raise it.**

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `e`: the number that is read at the end (implicit)
* `hN`, `hR`: the laws of the data and of what the humans may do
* `s`, `hs`: a situation where the robot chooses

The result is a pair: the rise of each action is not negative; that of some action is 0. -/
theorem worstRise_nonneg (hN : N.Ok) (hR : R.Ok N) {s : Sit ι St} (hs : N.Moves s) :
    (∀ a ∈ N.base.menuAt s, 0 ≤ N.worstRise R e s a) ∧
      ∃ a ∈ N.base.menuAt s, N.worstRise R e s a = 0 := by
  constructor
  · intro a ha
    exact sub_nonneg.2 ((worst_move hR hs).le.trans (lmin_le _ (Finset.mem_toList.2 ha)))
  · obtain ⟨a, ha, h⟩ := exists_lmin_eq (R.afterWorst (N.worst R e) s) (menu_ne_nil hN hs)
    exact ⟨a, Finset.mem_toList.1 ha, sub_eq_zero.2 (h.symm.trans (worst_move hR hs).symm)⟩

/-- **No action lowers `Γ`, and some action does not raise it.**

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `e`: the number that is read at the end (implicit)
* `hN`, `hR`: the laws of the data and of what the humans may do
* `s`, `hs`: a situation where the robot chooses

The result is a pair: the rise of each action is not negative; that of some action is 0. -/
theorem helpRise_nonneg (hN : N.Ok) (hR : R.Ok N) {s : Sit ι St} (hs : N.Moves s) :
    (∀ a ∈ N.base.menuAt s, 0 ≤ N.helpRise R e s a) ∧
      ∃ a ∈ N.base.menuAt s, N.helpRise R e s a = 0 := by
  constructor
  · intro a ha
    exact sub_nonneg.2 ((helped_move hR hs).le.trans (lmin_le _ (Finset.mem_toList.2 ha)))
  · obtain ⟨a, ha, h⟩ := exists_lmin_eq (R.afterHelp (N.helped R e) s) (menu_ne_nil hN hs)
    exact ⟨a, Finset.mem_toList.1 ha, sub_eq_zero.2 (h.symm.trans (helped_move hR hs).symm)⟩

/-! ### Bounds of a whole play -/

variable {ν : HierPeople ι St Ar C} {p : Sit ι St → Ar → ℝ}

/-- a play with the negative of a cost: the two parts apart.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `e`: the number that is read at the end (implicit)
* `ν`: the behaviour of the humans (implicit)
* `p`: a number for every situation and action of the robot (implicit)
* `hN`, `hR`, `hν`: the laws of the data and of what the humans may do, and they do it
* `ℓ`: a cost
* `s`, `past`: the situation, and what has happened before

The result is an equation. -/
theorem play_sub (hN : N.Ok) (hR : R.Ok N) (hν : R.Within N ν) (ℓ : Sit ι St → Ar → ℝ)
    (s : Sit ι St) (past : List (Sit ι St × Option (Ar × C × ℝ))) :
    N.play R ν p e (fun s a => -ℓ s a) s past =
      N.play R ν p e (fun _ _ => 0) s past - N.play R ν p (fun _ => 0) ℓ s past := by
  have h := play_lin hN hR hν (p := p) e (fun _ => 0) (fun _ _ => 0) ℓ 1 (-1) s past
  have e1 : (fun s => 1 * e s + -1 * (0 : ℝ)) = e := funext fun s => by ring
  have e2 : (fun s a => 1 * (0 : ℝ) + -1 * ℓ s a) = fun s a => -ℓ s a :=
    funext fun s => funext fun a => by ring
  rw [e1, e2] at h
  linarith

/-- **Whatever the humans do**, the mean at the end is at most `W(s)` plus the expected sum of the
rises of `W`. What they do may be random, and it may depend on everything that has happened and on
the robot's present action.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `e`: the number that is read at the end (implicit)
* `ν`: the behaviour of the humans (implicit)
* `p`: a number for every situation and action of the robot (implicit)
* `hN`, `hS`: the laws and the signs of the data
* `hR`, `hν`: the laws of what the humans may do, and they do it
* `hp`: the policy gives laws on the menus
* `s`, `past`: the situation, and what has happened before

The result is an inequality. -/
theorem play_le_worst (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) (hν : R.Within N ν) (hp : N.Laws p)
    (s : Sit ι St) (past : List (Sit ι St × Option (Ar × C × ℝ))) :
    N.play R ν p e (fun _ _ => 0) s past ≤
      N.worst R e s + N.play R ν p (fun _ => 0) (N.worstRise R e) s past := by
  have h := play_le hN hS hR hν hp (f := N.worst R e) (e := e)
    (ℓ := fun s a => -N.worstRise R e s a) (fun s hs he => (worst_edge hs he).symm.le)
    (fun s μ hμ => (worst_hand hN hμ).symm.le) (fun s hs a _ c hc => by
      have h1 : R.after (N.worst R e) s a c ≤ R.afterWorst (N.worst R e) s a := le_lmax _ hc
      show -(R.afterWorst (N.worst R e) s a - N.worst R e s) + _ ≤ _
      linarith) s past
  rw [play_sub hN hR hν] at h
  linarith

/-- **Whatever the humans do**, the mean at the end is at least `Γ(s)` plus the expected sum of the
rises of `Γ`.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `e`: the number that is read at the end (implicit)
* `ν`: the behaviour of the humans (implicit)
* `p`: a number for every situation and action of the robot (implicit)
* `hN`, `hS`: the laws and the signs of the data
* `hR`, `hν`: the laws of what the humans may do, and they do it
* `hp`: the policy gives laws on the menus
* `s`, `past`: the situation, and what has happened before

The result is an inequality. -/
theorem helped_le_play (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) (hν : R.Within N ν)
    (hp : N.Laws p) (s : Sit ι St) (past : List (Sit ι St × Option (Ar × C × ℝ))) :
    N.helped R e s + N.play R ν p (fun _ => 0) (N.helpRise R e) s past ≤
      N.play R ν p e (fun _ _ => 0) s past := by
  have h := le_play hN hS hR hν hp (f := N.helped R e) (e := e)
    (ℓ := fun s a => -N.helpRise R e s a) (fun s hs he => (helped_edge hs he).le)
    (fun s μ hμ => (helped_hand hN hμ).le) (fun s hs a _ c hc => by
      have h1 : R.afterHelp (N.helped R e) s a ≤ R.after (N.helped R e) s a c := lmin_le _ hc
      show _ ≤ -(R.afterHelp (N.helped R e) s a - N.helped R e s) + _
      linarith) s past
  rw [play_sub hN hR hν] at h
  linarith

/-! ### One given thing in each situation -/

/-- after an action, with one given thing.

* `Ar`, `C`, `ι`, `St`: the robot's actions, what the humans can do in one move, the names of the
  models, the states of each model (implicit)
* `R`: what the humans may do (implicit)
* `x`: what the humans do in each situation
* `f`, `s`, `a`: a function, a situation, an action

The result is an equation: the mean for this thing. -/
theorem afterWorst_only (x : Sit ι St → C) (f : Sit ι St → ℝ) (s : Sit ι St) (a : Ar) :
    (R.only x).afterWorst f s a = R.after f s a (x s) :=
  le_antisymm (lmax_le _ (List.cons_ne_nil _ _) fun c hc => by
    obtain rfl := List.mem_singleton.1 hc
    exact le_rfl) (le_lmax _ (List.mem_singleton.2 rfl))

/-- **`Γ ≤ V_x`**: with the help of the humans the robot reaches at most what it reaches if they do
a given thing in each situation.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `e`: the number that is read at the end (implicit)
* `hN`, `hS`: the laws and the signs of the data
* `hR`: the laws of what the humans may do
* `x`, `hx`: what the humans do in each situation; they may do it
* `s`: the situation

The result is an inequality. -/
theorem helped_le_only (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) {x : Sit ι St → C}
    (hx : x ∈ R.Ways N) (s : Sit ι St) : N.helped R e s ≤ N.worst (R.only x) e s := by
  refine hier_induction hN (T := fun s => N.helped R e s ≤ N.worst (R.only x) e s)
    (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_) s
  · rw [helped_hand hN hμ, worst_hand hN hμ]
    exact Meas.expect_mono (hS.handed s μ hμ).1 ih
  · rw [helped_edge hs he, worst_edge hs he]
  · rw [helped_move hR hs, worst_move (hR.only hx) hs]
    refine lmin_mono _ (menu_ne_nil hN hs) fun a ha => ?_
    rw [afterWorst_only]
    exact (lmin_le _ (hx s hs)).trans
      (Reactions.after_mono hR hs (Finset.mem_toList.1 ha) (hx s hs) ih)

/-- **`V_x ≤ W`**: what the robot can guarantee whatever the humans do is no better than what it can
reach if they do a given thing in each situation.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `e`: the number that is read at the end (implicit)
* `hN`, `hS`: the laws and the signs of the data
* `hR`: the laws of what the humans may do
* `x`, `hx`: what the humans do in each situation; they may do it
* `s`: the situation

The result is an inequality. -/
theorem only_le_worst (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) {x : Sit ι St → C}
    (hx : x ∈ R.Ways N) (s : Sit ι St) : N.worst (R.only x) e s ≤ N.worst R e s := by
  refine hier_induction hN (T := fun s => N.worst (R.only x) e s ≤ N.worst R e s)
    (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_) s
  · rw [worst_hand hN hμ, worst_hand hN hμ]
    exact Meas.expect_mono (hS.handed s μ hμ).1 ih
  · rw [worst_edge hs he, worst_edge hs he]
  · rw [worst_move (hR.only hx) hs, worst_move hR hs]
    refine lmin_mono _ (menu_ne_nil hN hs) fun a ha => ?_
    rw [afterWorst_only]
    exact (Reactions.after_mono hR hs (Finset.mem_toList.1 ha) (hx s hs) ih).trans
      (le_lmax _ (hx s hs))

/-- the rises over the ways are bounded.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `e`: the number that is read at the end (implicit)
* `hN`, `hS`: the laws and the signs of the data
* `hR`: the laws of what the humans may do
* `s`, `hs`, `a`, `ha`: a situation where the robot chooses, and an action of its menu

The result is a proposition. -/
theorem bddAbove_rise (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) {s : Sit ι St} (hs : N.Moves s)
    {a : Ar} (ha : a ∈ N.base.menuAt s) :
    BddAbove ((fun x => N.worstRise (R.only x) e s a) '' R.Ways N) := by
  refine ⟨R.afterWorst (N.worst R e) s a - N.helped R e s, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine sub_le_sub ?_ (helped_le_only hN hS hR hx s)
  rw [afterWorst_only]
  exact (Reactions.after_mono hR hs ha (hx s hs) fun s' _ => only_le_worst hN hS hR hx s').trans
    (le_lmax _ (hx s hs))

/-- **The rise for one way is at most the greatest one.**

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `e`: the number that is read at the end (implicit)
* `hN`, `hS`: the laws and the signs of the data
* `hR`: the laws of what the humans may do
* `x`, `hx`: what the humans do in each situation; they may do it
* `s`, `hs`, `a`, `ha`: a situation where the robot chooses, and an action of its menu

The result is an inequality. -/
theorem le_riskRise (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) {x : Sit ι St → C} (hx : x ∈ R.Ways N)
    {s : Sit ι St} (hs : N.Moves s) {a : Ar} (ha : a ∈ N.base.menuAt s) :
    N.worstRise (R.only x) e s a ≤ N.riskRise R e s a :=
  le_csSup (bddAbove_rise hN hS hR hs ha) ⟨x, hx, rfl⟩

/-- **The greatest rise over the ways is not negative**, and what exceeds the least one is 0 for
some action.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `e`: the number that is read at the end (implicit)
* `hN`, `hS`: the laws and the signs of the data
* `hR`: the laws of what the humans may do
* `s`, `hs`: a situation where the robot chooses

The result is a triple of statements. -/
theorem riskRise_nonneg (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) {s : Sit ι St} (hs : N.Moves s) :
    (∀ a ∈ N.base.menuAt s, 0 ≤ N.riskRise R e s a) ∧
      (∀ a ∈ N.base.menuAt s, 0 ≤ N.excessRise R e s a) ∧
        ∃ a ∈ N.base.menuAt s, N.excessRise R e s a = 0 := by
  refine ⟨fun a ha => ?_, fun a ha => sub_nonneg.2 (lmin_le _ (Finset.mem_toList.2 ha)), ?_⟩
  · obtain ⟨c₀, -⟩ := List.exists_mem_of_ne_nil _ (hR.ne_nil s hs)
    obtain ⟨x, hx⟩ := Reactions.ways_nonempty hR c₀
    exact ((worstRise_nonneg hN (hR.only hx) hs).1 a ha).trans (le_riskRise hN hS hR hx hs ha)
  · obtain ⟨a, ha, h⟩ := exists_lmin_eq (N.riskRise R e s) (menu_ne_nil hN hs)
    exact ⟨a, Finset.mem_toList.1 ha, sub_eq_zero.2 h.symm⟩

/-- **The humans do one given thing in each situation**, whatever has happened before and whatever
the robot does.

* `Ar`, `C`, `ι`, `St`: the names of the models, the states of each model, the names of the models,
  the states of each model (implicit)
* `x`: what they do

The result is a behaviour of the humans. -/
noncomputable def follow (x : Sit ι St → C) : HierPeople ι St Ar C := fun _ s _ => Meas.pure (x s)

/-- Humans who do one given thing do it.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `x`: what they do

The result is a proposition. -/
theorem follow_within (x : Sit ι St → C) : (R.only x).Within N (follow x) := fun _ s _ _ _ =>
  ⟨Meas.isProb_pure _, fun c hc => by
    have h : c = x s := by
      by_contra hne
      exact (Finsupp.mem_support_iff.1 hc) (Finsupp.single_eq_of_ne hne)
    rw [h]
    exact List.mem_singleton.2 rfl⟩

/-- **The regret against a robot that knows what the humans do.** If the humans do one given thing
in each situation, the mean at the end is at most `V_x(s)`, the best that a robot could reach that
knows `x`, plus the expected sum of the greatest rises.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `e`: the number that is read at the end (implicit)
* `p`: a number for every situation and action of the robot (implicit)
* `hN`, `hS`: the laws and the signs of the data
* `hR`: the laws of what the humans may do
* `x`, `hx`: what the humans do in each situation; they may do it
* `hp`: the policy gives laws on the menus
* `s`, `past`: the situation, and what has happened before

The result is an inequality. -/
theorem play_le_risk (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) {x : Sit ι St → C}
    (hx : x ∈ R.Ways N) (hp : N.Laws p) (s : Sit ι St)
    (past : List (Sit ι St × Option (Ar × C × ℝ))) :
    N.play R (follow x) p e (fun _ _ => 0) s past ≤
      N.worst (R.only x) e s + N.play R (follow x) p (fun _ => 0) (N.riskRise R e) s past := by
  have hR' := hR.only hx
  have h := play_le hN hS hR' (follow_within x) hp (f := N.worst (R.only x) e) (e := e)
    (ℓ := fun s a => -N.riskRise R e s a) (fun s hs he => (worst_edge hs he).symm.le)
    (fun s μ hμ => (worst_hand hN hμ).symm.le) (fun s hs a ha c hc => by
      have h1 : (R.only x).after (N.worst (R.only x) e) s a c ≤
        (R.only x).afterWorst (N.worst (R.only x) e) s a := le_lmax _ hc
      have h2 : (R.only x).afterWorst (N.worst (R.only x) e) s a - N.worst (R.only x) e s ≤
        N.riskRise R e s a := le_riskRise hN hS hR hx hs ha
      linarith) s past
  rw [play_sub hN hR' (follow_within x)] at h
  have h3 : N.play R (follow x) p e (fun _ _ => 0) s past -
      N.play R (follow x) p (fun _ => 0) (N.riskRise R e) s past ≤ N.worst (R.only x) e s := h
  linarith

/-! ### `W` can be guaranteed, and it can be brought about -/

/-- **Some policy keeps the mean at the end at `W` or below**, whatever the humans do.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `e`: the number that is read at the end (implicit)
* `hN`, `hS`: the laws and the signs of the data
* `hR`: the laws of what the humans may do

The result is such a policy. -/
theorem worst_guaranteed (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) :
    ∃ p, N.Laws p ∧ ∀ ν : HierPeople ι St Ar C, R.Within N ν → ∀ s past,
      N.play R ν p e (fun _ _ => 0) s past ≤ N.worst R e s := by
  classical
  have h1 : ∀ s, ∃ q : Ar → ℝ, N.Moves s → q ∈ lawsOn (N.base.menuAt s).toList ∧
      meanAct (N.base.menuAt s) q (N.worstRise R e s) ≤ 0 := fun s => by
    by_cases hs : N.Moves s
    · obtain ⟨a, ha, h0⟩ := (worstRise_nonneg (e := e) hN hR hs).2
      have e1 : ∀ f : Ar → ℝ, (∑ c ∈ N.base.menuAt s, (if c = a then 1 else 0) * f c) = f a :=
        fun f => by simp [ha]
      refine ⟨fun c => if c = a then 1 else 0, fun _ => ⟨⟨fun c => ?_, fun c hc => ?_, ?_⟩, ?_⟩⟩
      · dsimp only
        split_ifs <;> norm_num
      · have hne : c ≠ a := fun h => hc (h ▸ Finset.mem_toList.2 ha)
        exact ite_eq_right hne
      · rw [Finset.sum_map_toList]
        simpa using e1 fun _ => 1
      · exact ((e1 _).trans h0).le
    · exact ⟨fun _ => 0, fun h => absurd h hs⟩
  choose p hp using h1
  refine ⟨p, fun s hs => (hp s hs).1, fun ν hν s past => ?_⟩
  have h2 := play_le_worst (e := e) hN hS hR hν (fun s hs => (hp s hs).1) s past
  have h3 := play_sum_le hN hS hR hν (fun s hs => (hp s hs).1) (Reactions.choices_rank hN hR)
    le_rfl (fun s hs => (hp s hs).2) s past
  rw [mul_zero] at h3
  linarith

/-- **The humans can bring about at least `W`**, whatever policy the robot follows, if what they do
may depend on the robot's present action. They need not remember anything.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `e`: the number that is read at the end (implicit)
* `hN`, `hS`: the laws and the signs of the data
* `hR`: the laws of what the humans may do
* `c₀`: something that the humans can do somewhere

The result is such a behaviour of the humans. -/
theorem worst_reached (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) (c₀ : C) :
    ∃ ν : HierPeople ι St Ar C, R.Within N ν ∧ (∀ past past' s a, ν past s a = ν past' s a) ∧
      ∀ p, N.Laws p → ∀ s past, N.worst R e s ≤ N.play R ν p e (fun _ _ => 0) s past := by
  classical
  have h1 : ∀ s a, ∃ c : C, N.Moves s → c ∈ R.may s ∧
      R.afterWorst (N.worst R e) s a = R.after (N.worst R e) s a c := fun s a => by
    by_cases hs : N.Moves s
    · obtain ⟨c, hc, h⟩ := exists_lmax_eq (R.after (N.worst R e) s a) (hR.ne_nil s hs)
      exact ⟨c, fun _ => ⟨hc, h⟩⟩
    · exact ⟨c₀, fun h => absurd h hs⟩
  choose x hx using h1
  -- the list with the one entry that is worst for the robot, for each action
  have hp0 : ∀ s a, ∀ c ∈ (Meas.pure (x s a) : Meas ℝ C).support, c = x s a := fun s a c hc => by
    by_contra hne
    exact (Finsupp.mem_support_iff.1 hc) (Finsupp.single_eq_of_ne hne)
  have hν : R.Within N (fun _ s a => Meas.pure (x s a)) := fun _ s hs a _ =>
    ⟨Meas.isProb_pure _, fun c hc => by rw [hp0 s a c hc]; exact (hx s a hs).1⟩
  refine ⟨fun _ s a => Meas.pure (x s a), hν, fun _ _ _ _ => rfl, fun p hp s => ?_⟩
  refine hier_induction hN (T := fun s => ∀ past, N.worst R e s ≤
    N.play R (fun _ s a => Meas.pure (x s a)) p e (fun _ _ => 0) s past)
    (fun s μ hμ ih past => ?_) (fun s hs he past => ?_) (fun s hs ih past => ?_) s
  · rw [worst_hand hN hμ, play_hand hN _ _ hμ]
    exact Meas.expect_mono (hS.handed s μ hμ).1 fun s' hs' => ih s' hs' _
  · rw [worst_edge hs he, play_edge _ _ hs he]
  · rw [play_move hR hν _ _ hs]
    refine (meanAct_const (hp s hs) (N.worst R e s)).symm.le.trans
      (meanAct_mono (hp s hs) fun a ha => ?_)
    rw [Meas.expect_pure, zero_add]
    refine ((worst_move hR hs).le.trans (lmin_le _ (Finset.mem_toList.2 ha))).trans ?_
    rw [(hx s a hs).2]
    exact Reactions.mean_mono hR hs ha (hx s a hs).1 fun d s' h' => ih s' h' _

end OpenHier

end SafeAgents
