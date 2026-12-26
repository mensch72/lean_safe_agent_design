import Trial.Power.HierUnder
import Trial.Rules.StepRule

/-!
# The robot's rule on a hierarchy of models: exactly one policy fits its own consequences (trial)

The published note computes the capabilities of the humans from laws *under the robot's policy*
`π_r`, and then the policy from the capabilities:

`π_r(a | s) ∝ 2^{β_r Q_r(s, a)}`, `Q_r(s, a) = -(1/η) log₂ E[∑_{s'} R(s' | s, x') V_L(s') | a]`.

So the policy is asked to be the one that it is computed from. In rounds this is well posed, since
`Q_r` reads later choices only. This file proves the same on hierarchies of models, for which the
note states the rule.

* **`OpenHier`**: a hierarchy of models that leaves the robot's policy open, with the numbers of the
  metric and the values at the edge. `OpenHier.under`: the hierarchy for a policy, which may read
  the whole situation (`Hierarchy.under`). `OpenHier.V`, `.P`, `.VL`, `.L`, `.Q`: the quantities of
  the note for a policy.
* **`V_hand`**, **`V_edge`**, **`V_move`**, **`VL_hand`**, **`VL_edge`**, **`VL_move`**,
  **`Q_eq`**: their recursions, in the situations of the given hierarchy.
* **`V_congr`**, **`VL_congr`**: the quantities at a situation read the policy at this situation and
  later ones only. **`Q_congr`**: the value of an action reads later choices only.
* **`OpenHier.Consistent`**: the policy is the one that the note's rule gives for the hierarchy
  under this policy. **`consistent_exactly_one`**: exactly one policy is consistent, up to
  situations where the robot has no choice. There may be infinitely many states, models and chains
  of models; the menus and the lists of waypoints are finite.
* **`V_given`**, **`VL_given`**, **`consistent_given`**: if the policy reads the state of the finest
  model only and is already inside the laws of the given hierarchy, the quantities are those of the
  given hierarchy. So nothing new is defined in that case.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Hierarchy Constrained

variable {H A Ar ι : Type} {St : ι → Type}

/-! ### The data -/

/-- **A hierarchy of models that leaves the robot's policy open.**

* `H`: the humans
* `A`: the actions of the humans
* `Ar`: the actions of the robot
* `ι`: the names of the models
* `St`: the states of each model

The result is the type of such data. -/
structure OpenHier (H A Ar ι : Type) (St : ι → Type) where
  /-- the hierarchy; its laws for each action of the robot are read, but not its laws under a
  policy -/
  base : Hierarchy ℝ ℝ H A Ar ι St
  /-- the law of the duration of the move on the event that it ends at a waypoint, while a human
  aims at it: for each model, human, state, waypoint and action of the robot -/
  aimOf : (i : ι) → H → St i → Option A × St i → Ar → Meas ℝ ℝ
  /-- the numbers of the metric -/
  par : MetricPar
  /-- the weighted number of goals of a human at the edge of the hierarchy -/
  edgeV : H → Sit ι St → ℝ
  /-- the value of `V_L` at the edge of the hierarchy -/
  edgeVL : Sit ι St → ℝ

namespace OpenHier

variable (N : OpenHier H A Ar ι St)

/-- **The laws of the data**: hand-overs, waypoints and moves lower the rank, and the robot has some
action wherever it chooses.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data

The result is a proposition. -/
structure Ok : Prop where
  /-- hand-overs between models lower the rank -/
  hand : N.base.HandLaw
  /-- the waypoints of the humans have a lower rank -/
  way : N.base.WayLaw
  /-- every move for every action of the robot lowers the rank -/
  act : N.base.ActLaw
  /-- the robot has some action in every settled situation off the edge

  * `s`: the situation -/
  menu : ∀ s, N.base.hand s = none → N.base.atEdge s = false → (N.base.menuAt s).Nonempty

/-- **The robot chooses here**: no hand-over is due, and the situation is not at the edge.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `s`: the situation

The result is a proposition. -/
def Moves (s : Sit ι St) : Prop := N.base.hand s = none ∧ N.base.atEdge s = false

/-- **The hierarchy for a policy of the robot.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `p`: the policy: a weight for each situation and action

The result is a hierarchy whose laws are those under the policy. -/
noncomputable def under (p : Sit ι St → Ar → ℝ) :
    Hierarchy ℝ ℝ H A Ar (ι × Sit ι St) (fun n => St n.1) := N.base.under N.aimOf p

/-- **The weighted number of goals of a human, `V_h(s)`, for a policy of the robot.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `p`: the policy
* `h`: the human
* `s`: the situation

The result is a number: the note's `V_h` in the hierarchy for the policy. -/
noncomputable def V (p : Sit ι St → Ar → ℝ) (h : H) (s : Sit ι St) : ℝ :=
  (N.under p).metricV N.par (fun h s => N.edgeV h (flat s)) h (lift s)

/-- **The power of all, `P(s)`, for a policy of the robot.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the data
* `p`: the policy
* `s`: the situation

The result is a number: the note's `P` in the hierarchy for the policy. -/
noncomputable def P [Fintype H] (p : Sit ι St → Ar → ℝ) (s : Sit ι St) : ℝ :=
  (N.under p).metricP N.par (fun h s => N.edgeV h (flat s)) (lift s)

/-- **The value `V_L(s)`, for a policy of the robot.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the data
* `p`: the policy
* `s`: the situation

The result is a number: the note's `V_L` in the hierarchy for the policy. -/
noncomputable def VL [Fintype H] (p : Sit ι St → Ar → ℝ) (s : Sit ι St) : ℝ :=
  (N.under p).metricVL N.par (fun h s => N.edgeV h (flat s)) (fun s => N.edgeVL (flat s)) (lift s)

/-- **Long-term power, `L(s)`, for a policy of the robot.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the data
* `p`: the policy
* `s`: the situation

The result is a number: the note's `L` in the hierarchy for the policy. -/
noncomputable def L [Fintype H] (p : Sit ι St → Ar → ℝ) (s : Sit ι St) : ℝ :=
  (N.under p).metricL N.par (fun h s => N.edgeV h (flat s)) (fun s => N.edgeVL (flat s)) (lift s)

/-- **The value of an action of the robot, `Q_r(s, a)`, for a policy.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the data
* `p`: the policy
* `s`: the situation
* `a`: the action

The result is a number: the note's `Q_r` in the hierarchy for the policy. -/
noncomputable def Q [Fintype H] (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) : ℝ :=
  (N.under p).metricQ N.par (fun h s => N.edgeV h (flat s)) (fun s => N.edgeVL (flat s)) (lift s) a

/-- **The policy is the one that the note's rule gives for its own consequences.** The capabilities
are computed in the hierarchy under the policy, and the rule gives the policy back.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the data
* `p`: the policy

The result is a proposition on the situations where the robot chooses. -/
def Consistent [Fintype H] (p : Sit ι St → Ar → ℝ) : Prop := ∀ s, N.Moves s → ∀ a, p s a =
  (N.under p).metricPi N.par (fun h s => N.edgeV h (flat s)) (fun s => N.edgeVL (flat s)) (lift s) a

/-- **The note's rule as a rule that is computed state by state.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the data

The result is a rule on the situations of the hierarchy. -/
noncomputable def noteRule [Fintype H] : StepRule (Sit ι St) Ar where
  rank := N.base.rank
  moves := N.Moves
  menu s := (N.base.menuAt s).toList
  score p s a := Real.log 2 * (N.par.β * N.Q p s a)

variable {N}

/-! ### The recursions -/

/-- **`V_h` at a hand-over** is its mean over the situation that is handed over to.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hN`: the laws of the data
* `p`: the policy
* `h`: the human
* `s`, `μ`, `hμ`: a situation where a hand-over is due, and its law

The result is an equation. -/
theorem V_hand (hN : N.Ok) (p : Sit ι St → Ar → ℝ) (h : H) {s : Sit ι St}
    {μ : Meas ℝ (Sit ι St)} (hμ : N.base.hand s = some μ) :
    N.V p h s = Meas.expect μ (N.V p h) := by
  have e : (N.under p).hand (lift s) = some (Meas.map lift μ) := by
    rw [under, hand_under_lift, hμ]
    rfl
  refine ((N.under p).count_hand (handLaw_under N.aimOf p hN.hand) (wayLaw_under N.aimOf p hN.way)
    (termReal N.par.ζ) N.par.p₀ (expFactor N.par.ωH) (fun h s => N.edgeV h (flat s)) h e).trans ?_
  rw [Meas.expect_map]
  rfl

/-- **`V_h` at the edge** is the given value.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `p`: the policy
* `h`: the human
* `s`, `hs`, `he`: a settled situation at the edge

The result is an equation. -/
theorem V_edge (p : Sit ι St → Ar → ℝ) (h : H) {s : Sit ι St} (hs : N.base.hand s = none)
    (he : N.base.atEdge s = true) : N.V p h s = N.edgeV h s := by
  have e : (N.under p).hand (lift s) = none := by
    rw [under, hand_under_lift, hs]
    rfl
  refine ((N.under p).count_edge (termReal N.par.ζ) N.par.p₀ (expFactor N.par.ωH)
    (fun h s => N.edgeV h (flat s)) h e ((atEdge_lift N.base N.aimOf p s).trans he)).trans ?_
  show N.edgeV h (flat (lift s)) = _
  rw [flat_lift]

/-- **`V_h` in a situation where the robot chooses**: 1 plus the values of the waypoints. The
discounted chance of a waypoint is the mean over the robot's action, with the weights that the
policy gives in this situation.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hN`: the laws of the data
* `p`: the policy
* `h`: the human
* `ix`, `up`: the state of the finest model with its name, and the chain above it
* `hs`, `ht`: no hand-over is due, and the state is not terminal

The result is an equation. -/
theorem V_move (hN : N.Ok) (p : Sit ι St → Ar → ℝ) (h : H) {ix : Σ i, St i} {up : Sit ι St}
    (hs : N.base.hand (ix :: up) = none) (ht : (N.base.model ix.1).terminal ix.2 = false) :
    N.V p h (ix :: up) = 1 + ∑ y ∈ (N.base.model ix.1).ways h ix.2,
      termReal N.par.ζ ((N.base.model ix.1).wayW h y / N.par.p₀)
        (∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p (ix :: up) a *
          Meas.expect (N.aimOf ix.1 h ix.2 y a) (expFactor N.par.ωH)) *
        N.V p h ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) := by
  have e : (N.under p).hand (lift (ix :: up)) = none := by
    rw [under, hand_under_lift, hs]
    rfl
  refine ((N.under p).count_move (handLaw_under N.aimOf p hN.hand) (wayLaw_under N.aimOf p hN.way)
    (termReal N.par.ζ) N.par.p₀ (expFactor N.par.ωH)
      (fun h s => N.edgeV h (flat s)) h e ht).trans ?_
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun y _ => ?_)
  refine congrArg (fun q => termReal N.par.ζ ((N.base.model ix.1).wayW h y / N.par.p₀) q *
    N.V p h ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)) ?_
  show Meas.expect (∑ a ∈ (N.base.model ix.1).robotMenu ix.2,
    p (ix :: up) a • N.aimOf ix.1 h ix.2 y a) (expFactor N.par.ωH) = _
  rw [compound_expect_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [Meas.expect_smul, smul_eq_mul]

/-- **The power of all from the `V_h`.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `p`: the policy
* `s`: the situation

The result is an equation; it holds by definition. -/
theorem P_eq [Fintype H] (p : Sit ι St → Ar → ℝ) (s : Sit ι St) :
    N.P p s = levelP N.par.ξ N.base.humans fun h => levelI N.par.ζ (N.V p h s) := rfl

/-- **`V_L` at a hand-over** is its mean over the situation that is handed over to.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `hN`: the laws of the data
* `p`: the policy
* `s`, `μ`, `hμ`: a situation where a hand-over is due, and its law

The result is an equation. -/
theorem VL_hand [Fintype H] (hN : N.Ok) (p : Sit ι St → Ar → ℝ) {s : Sit ι St}
    {μ : Meas ℝ (Sit ι St)} (hμ : N.base.hand s = some μ) :
    N.VL p s = Meas.expect μ (N.VL p) := by
  have e : (N.under p).hand (lift s) = some (Meas.map lift μ) := by
    rw [under, hand_under_lift, hμ]
    rfl
  refine ((N.under p).lowCount_hand (handLaw_under N.aimOf p hN.hand)
    (flowLaw_under N.aimOf p hN.act) _ _ _ _ e).trans ?_
  rw [Meas.expect_map]
  rfl

/-- **`V_L` at the edge** is the given value.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `p`: the policy
* `s`, `hs`, `he`: a settled situation at the edge

The result is an equation. -/
theorem VL_edge [Fintype H] (p : Sit ι St → Ar → ℝ) {s : Sit ι St} (hs : N.base.hand s = none)
    (he : N.base.atEdge s = true) : N.VL p s = N.edgeVL s := by
  have e : (N.under p).hand (lift s) = none := by
    rw [under, hand_under_lift, hs]
    rfl
  refine ((N.under p).lowCount_edge _ _ _ _ e ((atEdge_lift N.base N.aimOf p s).trans he)).trans ?_
  show N.edgeVL (flat (lift s)) = _
  rw [flat_lift]

/-- **`V_L` in a situation where the robot chooses**: the mean, over the robot's action and the
move, of the weight of the power now while the move lasts and the discounted value afterwards.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `hN`: the laws of the data
* `p`: the policy
* `ix`, `up`: the state of the finest model with its name, and the chain above it
* `hs`, `ht`: no hand-over is due, and the state is not terminal

The result is an equation. -/
theorem VL_move [Fintype H] (hN : N.Ok) (p : Sit ι St → Ar → ℝ) {ix : Σ i, St i} {up : Sit ι St}
    (hs : N.base.hand (ix :: up) = none) (ht : (N.base.model ix.1).terminal ix.2 = false) :
    N.VL p (ix :: up) = ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p (ix :: up) a *
      Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
        (2 : ℝ) ^ (-(N.par.η * N.P p (ix :: up))) * stayExp N.par.ωr m.1 +
          expFactor N.par.ωr m.1 * N.VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) := by
  have e : (N.under p).hand (lift (ix :: up)) = none := by
    rw [under, hand_under_lift, hs]
    rfl
  refine ((N.under p).lowCount_move (handLaw_under N.aimOf p hN.hand)
    (flowLaw_under N.aimOf p hN.act) _ _ _ _ e ht).trans ?_
  show Meas.expect (∑ a ∈ (N.base.model ix.1).robotMenu ix.2,
    p (ix :: up) a • (N.base.model ix.1).moveLawOf ix.2 a) _ = _
  rw [compound_expect_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Meas.expect_smul, smul_eq_mul]
  rfl

/-- **The value of an action** is the level of the mean of `V_L` over the situations in which it
ends; a hand-over that is due then is already in `V_L`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `hN`: the laws of the data
* `p`: the policy
* `ix`, `up`: the state of the finest model with its name, and the chain above it
* `a`: the action

The result is an equation. -/
theorem Q_eq [Fintype H] (hN : N.Ok) (p : Sit ι St → Ar → ℝ) (ix : Σ i, St i) (up : Sit ι St)
    (a : Ar) : N.Q p (ix :: up) a = levelL N.par.η
      (Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
        N.VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)) := by
  refine congrArg (levelL N.par.η) (Meas.expect_congr fun m _ => ?_)
  exact ((N.under p).lowCount_settle (handLaw_under N.aimOf p hN.hand)
    (flowLaw_under N.aimOf p hN.act) _ _ _ _ _).symm

/-! ### What the quantities read -/

/-- **`V_h` reads the policy from now on only.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hN`: the laws of the data
* `p`, `p'`: two policies
* `h`: the human
* `n`, `hp`: a rank below which the policies agree, wherever the robot chooses
* `s`, `hs`: a situation of lower rank

The result is that the two values are equal. -/
theorem V_congr (hN : N.Ok) {p p' : Sit ι St → Ar → ℝ} (h : H) {n : ℕ}
    (hp : ∀ s, N.Moves s → N.base.rank s < n → p s = p' s) (s : Sit ι St)
    (hs : N.base.rank s < n) : N.V p h s = N.V p' h s := by
  induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases hμ : N.base.hand s with
    | some μ =>
      rw [V_hand hN p h hμ, V_hand hN p' h hμ]
      exact Meas.expect_congr fun s' hs' =>
        ih _ (hk ▸ hN.hand s μ hμ s' hs') s' ((hN.hand s μ hμ s' hs').trans hs) rfl
    | none =>
      cases he : N.base.atEdge s with
      | true => rw [V_edge p h hμ he, V_edge p' h hμ he]
      | false =>
        cases s with
        | nil => exact absurd he (by simp [atEdge])
        | cons ix up =>
          have ht : (N.base.model ix.1).terminal ix.2 = false := he
          rw [V_move hN p h hμ ht, V_move hN p' h hμ ht, hp _ ⟨hμ, he⟩ hs]
          refine congrArg (1 + ·) (Finset.sum_congr rfl fun y hy => ?_)
          have hw := hN.way ix.1 ix.2 up hμ ht h y hy
          rw [ih _ (hk ▸ hw) _ (hw.trans hs) rfl]

/-- **The power of all reads the policy from now on only.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `hN`: the laws of the data
* `p`, `p'`: two policies
* `n`, `hp`: a rank below which the policies agree, wherever the robot chooses
* `s`, `hs`: a situation of lower rank

The result is that the two values are equal. -/
theorem P_congr [Fintype H] (hN : N.Ok) {p p' : Sit ι St → Ar → ℝ} {n : ℕ}
    (hp : ∀ s, N.Moves s → N.base.rank s < n → p s = p' s) (s : Sit ι St)
    (hs : N.base.rank s < n) : N.P p s = N.P p' s := by
  rw [P_eq, P_eq]
  exact congrArg _ (funext fun h => by rw [V_congr hN h hp s hs])

/-- **`V_L` reads the policy from now on only.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `hN`: the laws of the data
* `p`, `p'`: two policies
* `n`, `hp`: a rank below which the policies agree, wherever the robot chooses
* `s`, `hs`: a situation of lower rank

The result is that the two values are equal. -/
theorem VL_congr [Fintype H] (hN : N.Ok) {p p' : Sit ι St → Ar → ℝ} {n : ℕ}
    (hp : ∀ s, N.Moves s → N.base.rank s < n → p s = p' s) (s : Sit ι St)
    (hs : N.base.rank s < n) : N.VL p s = N.VL p' s := by
  induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases hμ : N.base.hand s with
    | some μ =>
      rw [VL_hand hN p hμ, VL_hand hN p' hμ]
      exact Meas.expect_congr fun s' hs' =>
        ih _ (hk ▸ hN.hand s μ hμ s' hs') s' ((hN.hand s μ hμ s' hs').trans hs) rfl
    | none =>
      cases he : N.base.atEdge s with
      | true => rw [VL_edge p hμ he, VL_edge p' hμ he]
      | false =>
        cases s with
        | nil => exact absurd he (by simp [atEdge])
        | cons ix up =>
          have ht : (N.base.model ix.1).terminal ix.2 = false := he
          rw [VL_move hN p hμ ht, VL_move hN p' hμ ht, hp _ ⟨hμ, he⟩ hs, P_congr hN hp _ hs]
          refine Finset.sum_congr rfl fun a ha => congrArg _ (Meas.expect_congr fun m hm => ?_)
          have hw := hN.act ix.1 ix.2 up hμ ht a ha m hm
          rw [ih _ (hk ▸ hw) _ (hw.trans hs) rfl]

/-- **The value of an action reads later choices only.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `hN`: the laws of the data
* `p`, `p'`: two policies
* `s`, `hs`: a situation where the robot chooses
* `hp`: the policies agree in all later situations where the robot chooses
* `a`, `ha`: an action of the menu

The result is that the two values are equal. -/
theorem Q_congr [Fintype H] (hN : N.Ok) {p p' : Sit ι St → Ar → ℝ} {s : Sit ι St}
    (hs : N.Moves s) (hp : ∀ s', N.Moves s' → N.base.rank s' < N.base.rank s → p s' = p' s')
    {a : Ar} (ha : a ∈ N.base.menuAt s) : N.Q p s a = N.Q p' s a := by
  cases s with
  | nil => exact absurd ha (Finset.notMem_empty a)
  | cons ix up =>
    rw [Q_eq hN, Q_eq hN]
    exact congrArg _ (Meas.expect_congr fun m hm =>
      VL_congr hN hp _ (hN.act ix.1 ix.2 up hs.1 hs.2 a ha m hm))

/-! ### Exactly one policy -/

/-- **The note's rule is the soft rule of `noteRule`.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `hN`: the laws of the data
* `p`: the policy

The result is that the policy is consistent if and only if it follows the rule. -/
theorem consistent_iff [Fintype H] (hN : N.Ok) (p : Sit ι St → Ar → ℝ) :
    N.Consistent p ↔ N.noteRule.Follows p := by
  have key : ∀ s, N.Moves s → ∀ a ∈ N.base.menuAt s,
      (N.under p).metricPi N.par (fun h s => N.edgeV h (flat s)) (fun s => N.edgeVL (flat s))
        (lift s) a = Real.exp (N.noteRule.score p s a) /
          (((N.base.menuAt s).toList).map fun c => Real.exp (N.noteRule.score p s c)).sum := by
    intro s hs a ha
    have e : (N.under p).menuAt (lift s) = N.base.menuAt s := by cases s <;> rfl
    have e2 : ∀ c, (2 : ℝ) ^ (N.par.β * N.Q p s c) = Real.exp (N.noteRule.score p s c) :=
      fun c => Real.rpow_def_of_pos two_pos _
    unfold metricPi softRule
    rw [e, ite_eq_left ha, Finset.sum_map_toList]
    exact congrArg₂ (· / ·) (e2 a) (Finset.sum_congr rfl fun c _ => e2 c)
  have out : ∀ s, N.Moves s → ∀ a ∉ N.base.menuAt s,
      (N.under p).metricPi N.par (fun h s => N.edgeV h (flat s)) (fun s => N.edgeVL (flat s))
        (lift s) a = 0 := by
    intro s hs a ha
    have e : (N.under p).menuAt (lift s) = N.base.menuAt s := by cases s <;> rfl
    unfold metricPi softRule
    rw [e, ite_eq_right ha]
  constructor
  · intro h s hs
    have h0 : (N.base.menuAt s).toList ≠ [] :=
      Finset.toList_eq_nil.not.2 (hN.menu s hs.1 hs.2).ne_empty
    have e : p s = (boltz (N.base.menuAt s).toList (N.noteRule.score p s)).toFinsupp := by
      funext a
      by_cases ha : a ∈ N.base.menuAt s
      · rw [h s hs a, key s hs a ha, boltz_apply (Finset.nodup_toList _) _ (Finset.mem_toList.2 ha)]
      · rw [h s hs a, out s hs a ha,
          boltz_apply_out _ fun h' => ha (Finset.mem_toList.1 h')]
    refine ⟨?_, fun a ha => ?_⟩
    · rw [e]
      exact boltz_mem h0 (Finset.nodup_toList _) _
    · rw [h s hs a]
      exact key s hs a (Finset.mem_toList.1 ha)
  · intro h s hs a
    by_cases ha : a ∈ N.base.menuAt s
    · rw [key s hs a ha]
      exact (h s hs).2 a (Finset.mem_toList.2 ha)
    · rw [out s hs a ha]
      exact (h s hs).1.2.1 a fun h' => ha (Finset.mem_toList.1 h')

/-- **Exactly one policy is consistent with the note's rule on a hierarchy of models.** The humans'
capabilities are computed under the robot's policy, and the policy is computed from them; still
there is exactly one solution, since the value of an action reads later choices only.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `[Fintype H]`: finitely many humans; the states, the models and the chains of models may be
  infinitely many
* `hN`: the laws of the data

The result is a policy that is consistent, and every other one agrees with it in every situation
where the robot chooses. -/
theorem consistent_exactly_one [Fintype H] (hN : N.Ok) :
    ∃ p, N.Consistent p ∧ ∀ p', N.Consistent p' → ∀ s, N.Moves s → p' s = p s := by
  obtain ⟨p, hp, h⟩ := StepRule.exactly_one (R := N.noteRule)
    (fun s hs => Finset.toList_eq_nil.not.2 (hN.menu s hs.1 hs.2).ne_empty)
    (fun s _ => Finset.nodup_toList _)
    fun p p' _ _ s hs hl a ha => congrArg (fun q => Real.log 2 * (N.par.β * q))
      (Q_congr hN hs hl (Finset.mem_toList.1 ha))
  exact ⟨p, (consistent_iff hN p).2 hp, fun p' hp' => h p' ((consistent_iff hN p').1 hp')⟩

/-! ### A policy that is already inside the hierarchy -/

/-- **The policy is inside the laws of the given hierarchy**: in every situation where the robot
chooses, the law of the move and the laws of the durations towards the waypoints are the means over
the robot's action, with the weights of the policy.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `p`: the policy

The result is a proposition. -/
def Inside (N : OpenHier H A Ar ι St) (p : Sit ι St → Ar → ℝ) : Prop :=
  ∀ (i : ι) (x : St i) (up : Sit ι St), N.Moves ((⟨i, x⟩ : Σ i, St i) :: up) →
    ((N.base.model i).moveLaw x = ∑ a ∈ (N.base.model i).robotMenu x,
      p ((⟨i, x⟩ : Σ i, St i) :: up) a • (N.base.model i).moveLawOf x a) ∧
    ∀ h, ∀ y ∈ (N.base.model i).ways h x, (N.base.model i).aimLaw h x y =
      ∑ a ∈ (N.base.model i).robotMenu x,
        p ((⟨i, x⟩ : Σ i, St i) :: up) a • N.aimOf i h x y a

/-- **`V_h` is that of the given hierarchy, if the policy is inside it.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hN`: the laws of the data
* `p`, `hp`: a policy that is inside the hierarchy
* `h`: the human
* `s`: the situation

The result is an equation. -/
theorem V_given (hN : N.Ok) {p : Sit ι St → Ar → ℝ} (hp : N.Inside p) (h : H) (s : Sit ι St) :
    N.V p h s = N.base.metricV N.par N.edgeV h s := by
  induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases hμ : N.base.hand s with
    | some μ =>
      rw [V_hand hN p h hμ]
      refine Eq.trans ?_ (N.base.count_hand hN.hand hN.way _ _ _ _ h hμ).symm
      exact Meas.expect_congr fun s' hs' => ih _ (hk ▸ hN.hand s μ hμ s' hs') s' rfl
    | none =>
      cases he : N.base.atEdge s with
      | true => rw [V_edge p h hμ he]; exact (N.base.count_edge _ _ _ _ h hμ he).symm
      | false =>
        cases s with
        | nil => exact absurd he (by simp [atEdge])
        | cons ix up =>
          have ht : (N.base.model ix.1).terminal ix.2 = false := he
          rw [V_move hN p h hμ ht]
          refine Eq.trans ?_ (N.base.count_move hN.hand hN.way _ _ _ _ h hμ ht).symm
          refine congrArg (1 + ·) (Finset.sum_congr rfl fun y hy => ?_)
          have hw := hN.way ix.1 ix.2 up hμ ht h y hy
          refine congrArg₂ (· * ·) (congrArg (termReal N.par.ζ _) ?_) (ih _ (hk ▸ hw) _ rfl)
          unfold WayModel.aimQ
          rw [(hp ix.1 ix.2 up ⟨hμ, he⟩).2 h y hy, compound_expect_sum]
          exact Finset.sum_congr rfl fun a _ => by rw [Meas.expect_smul, smul_eq_mul]

/-- **`V_L` is that of the given hierarchy, if the policy is inside it.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `hN`: the laws of the data
* `hf`: the moves of the given hierarchy lower the rank
* `p`, `hp`: a policy that is inside the hierarchy
* `s`: the situation

The result is an equation. -/
theorem VL_given [Fintype H] (hN : N.Ok) (hf : N.base.FlowLaw) {p : Sit ι St → Ar → ℝ}
    (hp : N.Inside p) (s : Sit ι St) :
    N.VL p s = N.base.metricVL N.par N.edgeV N.edgeVL s := by
  induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases hμ : N.base.hand s with
    | some μ =>
      rw [VL_hand hN p hμ]
      refine Eq.trans ?_ (N.base.lowCount_hand hN.hand hf _ _ _ _ hμ).symm
      exact Meas.expect_congr fun s' hs' => ih _ (hk ▸ hN.hand s μ hμ s' hs') s' rfl
    | none =>
      cases he : N.base.atEdge s with
      | true => rw [VL_edge p hμ he]; exact (N.base.lowCount_edge _ _ _ _ hμ he).symm
      | false =>
        cases s with
        | nil => exact absurd he (by simp [atEdge])
        | cons ix up =>
          have ht : (N.base.model ix.1).terminal ix.2 = false := he
          rw [VL_move hN p hμ ht]
          refine Eq.trans ?_ (N.base.lowCount_move hN.hand hf _ _ _ _ hμ ht).symm
          have hP : N.P p (ix :: up) = N.base.metricP N.par N.edgeV (ix :: up) := by
            rw [P_eq]
            exact congrArg _ (funext fun h => congrArg _ (V_given hN hp h _))
          rw [(hp ix.1 ix.2 up ⟨hμ, he⟩).1, compound_expect_sum, hP]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [Meas.expect_smul, smul_eq_mul]
          refine congrArg _ (Meas.expect_congr fun m hm => ?_)
          have hw := hN.act ix.1 ix.2 up hμ ht a ha m hm
          rw [ih _ (hk ▸ hw) _ rfl]
          rfl

/-- **A policy inside the given hierarchy is consistent if and only if the note's rule, computed in
the given hierarchy, gives it back.** So the unrolled hierarchy is no new object where the note's
formulas can be read as they stand.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `hN`: the laws of the data
* `hf`: the moves of the given hierarchy lower the rank
* `p`, `hp`: a policy that is inside the hierarchy

The result is an equivalence. -/
theorem consistent_given [Fintype H] (hN : N.Ok) (hf : N.base.FlowLaw) {p : Sit ι St → Ar → ℝ}
    (hp : N.Inside p) : N.Consistent p ↔ ∀ s, N.Moves s → ∀ a,
      p s a = N.base.metricPi N.par N.edgeV N.edgeVL s a := by
  refine forall_congr' fun s => forall_congr' fun hs => forall_congr' fun a => ?_
  have e : (N.under p).metricPi N.par (fun h s => N.edgeV h (flat s))
      (fun s => N.edgeVL (flat s)) (lift s) a = N.base.metricPi N.par N.edgeV N.edgeVL s a := by
    have e1 : (N.under p).menuAt (lift s) = N.base.menuAt s := by cases s <;> rfl
    have e2 : ∀ c, N.Q p s c = N.base.metricQ N.par N.edgeV N.edgeVL s c := fun c => by
      cases s with
      | nil => rfl
      | cons ix up =>
        rw [Q_eq hN]
        refine congrArg (levelL N.par.η) (Meas.expect_congr fun m _ => ?_)
        rw [VL_given hN hf hp]
        exact N.base.lowCount_settle hN.hand hf _ _ _ _ _
    unfold metricPi softRule
    rw [e1]
    have e3 : ∀ c, (2 : ℝ) ^ (N.par.β * (N.under p).metricQ N.par (fun h s => N.edgeV h (flat s))
        (fun s => N.edgeVL (flat s)) (lift s) c) =
          (2 : ℝ) ^ (N.par.β * N.base.metricQ N.par N.edgeV N.edgeVL s c) := fun c =>
      congrArg (fun q => (2 : ℝ) ^ (N.par.β * q)) (e2 c)
    simp only [e3]
  rw [e]

end OpenHier

end SafeAgents
