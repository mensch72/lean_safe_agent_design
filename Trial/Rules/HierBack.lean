import Trial.Rules.HierOwn
import Trial.Rules.ProposalCont

/-!
# Values that are computed backwards on a hierarchy of models (trial)

Besides the metric, a rule of the robot may read other quantities that are computed from the end:
the utility that is still to come, the chance that a goal is attained, the chance that somebody can
still prevent something, the chance of harm. This file has one operator for all of them.

* **`OpenHier.back`**: at the edge of the hierarchy the value is given; where a hand-over is due it
  is the mean over the situation that is handed over to; where the robot chooses, a step gives it
  from the law of the robot's action and the values at later situations.
* **`back_hand`**, **`back_edge`**, **`back_move`**: these three equations.
* **`back_congr`**: the value reads the policy from now on only. **`isLevel_back`**: it is a level
  (`OpenHier.IsLevel`), if the step is continuous in the law of the action.
* **`OpenHier.mean`**: the mean of a function of the duration and the landing over a move of the
  finest model.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Hierarchy Constrained

variable {H A Ar ι : Type} {St : ι → Type}

namespace OpenHier

variable (N : OpenHier H A Ar ι St)

/-- **A value that is computed backwards on a hierarchy of models, under a policy.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data; its hand-overs, its edge and its ranks are read
* `edge`: the value at the edge
* `step`: the value where the robot chooses: from the law of the robot's action there, the
  situation, and the values at later situations; it gets 0 for situations that are not later
* `p`: the policy

The result is a number for each situation. -/
noncomputable def back (edge : Sit ι St → ℝ)
    (step : (Ar → ℝ) → Sit ι St → (Sit ι St → ℝ) → ℝ) (p : Sit ι St → Ar → ℝ) : Sit ι St → ℝ :=
  below N.base.rank fun s v => match N.base.hand s with
    | some μ => Meas.expect μ v
    | none => if N.base.atEdge s then edge s else step (p s) s v

variable {N}

/-- **The value where a hand-over is due** is its mean over the situation that is handed over to.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the open hierarchy of models (implicit)
* `hN`: the laws of the data
* `edge`, `step`, `p`: as in `back`
* `s`, `μ`, `hμ`: a situation where a hand-over is due, and its law

The result is an equation. -/
theorem back_hand (hN : N.Ok) (edge : Sit ι St → ℝ)
    (step : (Ar → ℝ) → Sit ι St → (Sit ι St → ℝ) → ℝ) (p : Sit ι St → Ar → ℝ) {s : Sit ι St}
    {μ : Meas ℝ (Sit ι St)} (hμ : N.base.hand s = some μ) :
    N.back edge step p s = Meas.expect μ (N.back edge step p) := by
  unfold back
  rw [below_eq]
  simp only [hμ]
  exact Meas.expect_congr fun s' hs' => ite_eq_left (hN.hand s μ hμ s' hs')

/-- **The value at the edge** is the given one.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the open hierarchy of models (implicit)
* `edge`, `step`, `p`: as in `back`
* `s`, `hs`, `he`: a settled situation at the edge

The result is an equation. -/
theorem back_edge (edge : Sit ι St → ℝ) (step : (Ar → ℝ) → Sit ι St → (Sit ι St → ℝ) → ℝ)
    (p : Sit ι St → Ar → ℝ) {s : Sit ι St} (hs : N.base.hand s = none)
    (he : N.base.atEdge s = true) : N.back edge step p s = edge s := by
  unfold back
  rw [below_eq]
  simp only [hs, he, ite_true]

/-- **The value where the robot chooses** is that of the step.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the open hierarchy of models (implicit)
* `edge`, `step`, `p`: as in `back`
* `s`, `hs`: a situation where the robot chooses

The result is an equation; the step gets the values at the situations of lower rank. -/
theorem back_move (edge : Sit ι St → ℝ) (step : (Ar → ℝ) → Sit ι St → (Sit ι St → ℝ) → ℝ)
    (p : Sit ι St → Ar → ℝ) {s : Sit ι St} (hs : N.Moves s) :
    N.back edge step p s = step (p s) s fun s' =>
      if N.base.rank s' < N.base.rank s then N.back edge step p s' else 0 := by
  unfold back
  rw [below_eq]
  simp only [hs.1, hs.2, Bool.false_eq_true, ite_false]

/-- **The value reads the policy from now on only.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the open hierarchy of models (implicit)
* `hN`: the laws of the data
* `edge`, `step`: as in `back`
* `p`, `p'`: two policies
* `n`, `hp`: a rank below which the policies agree, wherever the robot chooses
* `s`, `hs`: a situation of lower rank

The result is that the two values are equal. -/
theorem back_congr (hN : N.Ok) (edge : Sit ι St → ℝ)
    (step : (Ar → ℝ) → Sit ι St → (Sit ι St → ℝ) → ℝ) {p p' : Sit ι St → Ar → ℝ} {n : ℕ}
    (hp : ∀ s, N.Moves s → N.base.rank s < n → p s = p' s) (s : Sit ι St)
    (hs : N.base.rank s < n) : N.back edge step p s = N.back edge step p' s := by
  induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases hμ : N.base.hand s with
    | some μ =>
      rw [back_hand hN edge step p hμ, back_hand hN edge step p' hμ]
      exact Meas.expect_congr fun s' hs' =>
        ih _ (hk ▸ hN.hand s μ hμ s' hs') s' ((hN.hand s μ hμ s' hs').trans hs) rfl
    | none =>
      cases he : N.base.atEdge s with
      | true => rw [back_edge edge step p hμ he, back_edge edge step p' hμ he]
      | false =>
        rw [back_move edge step p ⟨hμ, he⟩, back_move edge step p' ⟨hμ, he⟩, hp s ⟨hμ, he⟩ hs]
        refine congrArg (step (p' s) s) (funext fun s' => ?_)
        by_cases h : N.base.rank s' < N.base.rank s
        · simp only [h, ite_true]
          exact ih _ (hk ▸ h) s' (h.trans hs) rfl
        · simp only [h, ite_false]

/-- The values at later situations are the same for policies that agree there.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the open hierarchy of models (implicit)
* `hN`: the laws of the data
* `edge`, `step`: as in `back`
* `p`, `p'`: two policies
* `s`: the situation
* `h`: the policies agree in all later situations where the robot chooses

The result is an equation of the two functions that a step gets. -/
theorem back_later (hN : N.Ok) (edge : Sit ι St → ℝ)
    (step : (Ar → ℝ) → Sit ι St → (Sit ι St → ℝ) → ℝ) {p p' : Sit ι St → Ar → ℝ} {s : Sit ι St}
    (h : ∀ s', N.Moves s' → N.base.rank s' < N.base.rank s → p s' = p' s') :
    (fun s' => if N.base.rank s' < N.base.rank s then N.back edge step p s' else 0) =
      fun s' => if N.base.rank s' < N.base.rank s then N.back edge step p' s' else 0 :=
  funext fun s' => by
    by_cases h' : N.base.rank s' < N.base.rank s
    · simp only [h', ite_true]
      exact back_congr hN edge step h s' h'
    · simp only [h', ite_false]

/-- **A value that is computed backwards is a level**, if its step is continuous in the law of the
robot's action.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the open hierarchy of models (implicit)
* `[DecidableEq (Sit ι St)]`: situations can be compared
* `hN`: the laws of the data
* `edge`, `step`: as in `back`
* `hc`: the step is continuous in the law of the action, on the laws on the menu

The result is `IsLevel`: the value reads the present choice and later ones only, and it is
continuous in the present one. -/
theorem isLevel_back [DecidableEq (Sit ι St)] (hN : N.Ok) (edge : Sit ι St → ℝ)
    {step : (Ar → ℝ) → Sit ι St → (Sit ι St → ℝ) → ℝ}
    (hc : ∀ s, N.Moves s → ∀ v, ContinuousOn (fun q => step q s v)
      (lawsOn (N.base.menuAt s).toList)) : N.IsLevel (N.back edge step) where
  now p p' _ _ s hs h h' := by
    rw [back_move edge step p hs, back_move edge step p' hs, h', back_later hN edge step h]
  cont p _ s hs := by
    have e : (fun q => N.back edge step (Function.update p s q) s) = fun q => step q s fun s' =>
        if N.base.rank s' < N.base.rank s then N.back edge step p s' else 0 := funext fun q => by
      rw [back_move edge step _ hs, Function.update_self]
      refine congrArg _ (back_later hN edge step fun s' h1 h2 => ?_)
      rw [update_below p s q (p s) s' h1 h2, Function.update_eq_self]
    rw [e]
    exact hc s hs _

/-! ### Means over a move -/

/-- **The mean over a move of the finest model** of a function of the duration and the landing.

* `ι`, `St`: the names of the models, the states of each model (implicit)
* `law`: for each model and state, the law of the duration and the landing
* `f`: the function of the duration and the situation in which the move lands
* the last argument: the situation; the empty chain gives 0

The result is a number. -/
noncomputable def mean (law : (i : ι) → St i → Meas ℝ (ℝ × St i)) (f : ℝ → Sit ι St → ℝ) :
    Sit ι St → ℝ
  | [] => 0
  | ix :: up => Meas.expect (law ix.1 ix.2) fun m => f m.1 ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)

/-- **A law of moves that lead to later situations.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `law`: for each model and state, the law of the duration and the landing
* `s`: the situation

The result is a proposition: every landing that may happen has a lower rank. -/
def Leads (N : OpenHier H A Ar ι St) (law : (i : ι) → St i → Meas ℝ (ℝ × St i)) :
    Sit ι St → Prop
  | [] => True
  | ix :: up => ∀ m ∈ (law ix.1 ix.2).support,
      N.base.rank ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) < N.base.rank (ix :: up)

/-- **The mean over a move reads its function at later situations only.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the open hierarchy of models (implicit)
* `law`: the law of the move
* `f`, `g`: two functions of the duration and the landing
* `s`, `hs`: a situation from which the move leads to later ones
* `h`: the functions agree at later situations

The result is that the means are equal. -/
theorem mean_congr {law : (i : ι) → St i → Meas ℝ (ℝ × St i)} {f g : ℝ → Sit ι St → ℝ}
    {s : Sit ι St} (hs : N.Leads law s)
    (h : ∀ d s', N.base.rank s' < N.base.rank s → f d s' = g d s') : mean law f s = mean law g s :=
  match s, hs, h with
  | [], _, _ => rfl
  | _ :: _, hs, h => Meas.expect_congr fun m hm => h m.1 _ (hs m hm)

/-- **The moves of the robot's actions lead to later situations.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the open hierarchy of models (implicit)
* `hN`: the laws of the data
* `s`, `hs`: a situation where the robot chooses
* `a`, `ha`: an action of its menu

The result is `N.Leads` for the law of the move for the action. -/
theorem leads_move (hN : N.Ok) {s : Sit ι St} (hs : N.Moves s) {a : Ar}
    (ha : a ∈ N.base.menuAt s) : N.Leads (fun i x => (N.base.model i).moveLawOf x a) s :=
  match s, hs, ha with
  | [], _, _ => trivial
  | ix :: up, hs, ha => fun m hm => hN.act ix.1 ix.2 up hs.1 hs.2 a ha m hm

/-- **The value of an action of the note** is the level of the mean of `V_L` over its move.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the open hierarchy of models (implicit)
* `[Fintype H]`: finitely many humans
* `hN`: the laws of the data
* `p`: the policy
* `s`, `hs`: a situation where the robot chooses
* `a`: the action

The result is an equation. -/
theorem Q_eq_mean [Fintype H] (hN : N.Ok) (p : Sit ι St → Ar → ℝ) {s : Sit ι St} (hs : N.Moves s)
    (a : Ar) : N.Q p s a = levelL N.par.η
      (mean (fun i x => (N.base.model i).moveLawOf x a) (fun _ => N.VL p) s) :=
  match s, hs with
  | [], hs => absurd hs.2 (by simp [atEdge])
  | ix :: up, _ => Q_eq hN p ix up a

end OpenHier

end SafeAgents
