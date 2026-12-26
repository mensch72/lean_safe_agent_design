import SafeAgents.Rules.EndlessRuleExists
import SafeAgents.Rules.HierProposal
import Trial.Rules.VersionsSoft

/-!
# The proposed rule where situations recur: utility and the present goal

On a hierarchy of models the quantities of the proposed rule (`SafeAgents/Rules/HierProposal.lean`)
are computed backwards from the end of a play. Where a situation may come back there is no end to
start from. Then they are solutions of the same recursions, on a finite set `F` of situations that a
play does not leave. This file does this for the two quantities with a discount: the utility that
the principal will still get, and the discounted chance that they attain their present goal.

* **`HierProposal.utilityStep`**, **`HierProposal.attainStep`**: one step of the two recursions.
* **`HierProposal.Remains`**: neither the moves nor the forecasts nor the principal's waypoints lead
  out of the set. **`HierProposal.Fades`**: time goes on in the forecasts, and each next waypoint is
  reached with a discounted chance below 1, or else it has a lower rank.
* **`OpenHier.discStep_linear`**: such a recursion is a linear system with exactly one solution, and
  the solution depends continuously on the policy (`OpenHier.discStep_continuous`). For the two
  quantities this is spelt out in `Trial/Rules/VersionsEndlessSolve.lean`.

What the overseer can prevent has no discount; it is in `Trial/Rules/VersionsEndlessHold.lean`. The
rule and its fitting behaviour are in `Trial/Rules/VersionsEndlessExists.lean`.

Definitions: `OpenHier.discStep`, `OpenHier.Shrinks`, `HierProposal.utilityStep`,
`HierProposal.attainStep`, `HierProposal.Remains`, `HierProposal.Fades`.
-/

namespace SafeAgents

open Hierarchy Constrained

variable {H A Ar B Γ Θ ι : Type} {St : ι → Type}

/-! ### Linear steps with a discount -/

namespace OpenHier

variable (N : OpenHier H A Ar ι St) (F : Finset (Sit ι St))

/-- **The linear part of a recursion on a hierarchy**: the mean at a hand-over, 0 at the edge, and
where the robot chooses the mean over its action of something that is computed for each action.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy
* `K`: what is computed for an action, from a function on the situations, at a situation
* `p`: the policy
* `f`: a function on the situations
* `s`: the situation

The result is a number. -/
noncomputable def discStep (K : Ar → (Sit ι St → ℝ) → Sit ι St → ℝ) (p : Sit ι St → Ar → ℝ)
    (f : Sit ι St → ℝ) (s : Sit ι St) : ℝ :=
  match N.base.hand s with
  | some μ => Meas.expect μ f
  | none => if N.base.atEdge s = true then 0 else
      HierProposal.meanAct (N.base.menuAt s) (p s) fun a => K a f s

/-- **What is computed for an action shrinks a bound**: it is linear, it reads the finite set only,
and it is below a positive number `c` if the values are at most `c`, and below `c` at the situations
of lower rank.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy
* `F`: the set
* `K`: what is computed for an action, from a function on the situations, at a situation

The result is a proposition on the situations of the set where the robot chooses. -/
structure Shrinks (K : Ar → (Sit ι St → ℝ) → Sit ι St → ℝ) : Prop where
  /-- it is linear

  * `s`, `a`: a situation and an action
  * `c`, `f`, `g`: a number and two functions -/
  lin : ∀ s ∈ F, N.Moves s → ∀ a ∈ N.base.menuAt s, ∀ (c : ℝ) (f g : Sit ι St → ℝ),
    K a (fun s => c * f s + g s) s = c * K a f s + K a g s
  /-- it reads the set only

  * `s`, `a`: a situation and an action
  * `f`, `g`: two functions that agree on the set -/
  loc : ∀ s ∈ F, N.Moves s → ∀ a ∈ N.base.menuAt s, ∀ f g : Sit ι St → ℝ,
    (∀ s' ∈ F, f s' = g s') → K a f s = K a g s
  /-- it shrinks a bound

  * `s`, `a`: a situation and an action
  * `c`, `f`: the bound and the function -/
  lt : ∀ s ∈ F, N.Moves s → ∀ a ∈ N.base.menuAt s, ∀ c, 0 < c → ∀ f : Sit ι St → ℝ,
    (∀ s' ∈ F, f s' ≤ c) → (∀ s' ∈ F, N.base.rank s' < N.base.rank s → f s' < c) → K a f s < c

variable {N F}

/-- **Such a recursion is a linear system with exactly one solution.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `F`, `K`: the hierarchy, the set, and what is computed for an action (implicit)
* `hH`, `hS`, `hF`: hand-overs lower the rank; the signs of the data; the set is not left
* `hK`: what is computed for an action shrinks a bound
* `p`, `hp`: a policy that gives laws on the menus (the first implicit)

The result is `LinearOn`. -/
theorem discStep_linear (hH : N.base.HandLaw) (hS : N.Sound) (hF : N.StaysIn F)
    {K : Ar → (Sit ι St → ℝ) → Sit ι St → ℝ} (hK : N.Shrinks F K) {p : Sit ι St → Ar → ℝ}
    (hp : N.LawsIn F p) : LinearOn F (N.discStep K p) := by
  refine linearOn_of_rank N.base.rank (fun c f g s hs => ?_) (fun f g h s hs => ?_)
    fun s hs c hc f h1 h2 => ?_
  · unfold discStep
    cases hh : N.base.hand s with
    | some μ =>
      show (Meas.expect μ fun s => c * f s + g s) = c * Meas.expect μ f + Meas.expect μ g
      rw [expect_add' μ (fun s => c * f s) g, expect_mul']
    | none =>
      cases he : N.base.atEdge s with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ite_false, HierProposal.meanAct, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [hK.lin s hs ⟨hh, he⟩ a ha]
        ring
  · unfold discStep
    cases hh : N.base.hand s with
    | some μ => exact Meas.expect_congr fun s' hs' => h s' (hF.hand s hs μ hh s' hs')
    | none =>
      cases he : N.base.atEdge s with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact Finset.sum_congr rfl fun a ha => congrArg _ (hK.loc s hs ⟨hh, he⟩ a ha f g h)
  · unfold discStep
    cases hh : N.base.hand s with
    | some μ =>
      have hμ := hS.handed s μ hh
      have hlt : ∀ s' ∈ μ.support, f s' < c := fun s' hs' =>
        h2 s' (hF.hand s hs μ hh s' hs') (hH s μ hh s' hs')
      obtain ⟨s', hs'⟩ := support_nonempty hμ
      exact expect_lt_of hμ (fun s' hs' => (hlt s' hs').le) ⟨s', hs', hlt s' hs'⟩
    | none =>
      cases he : N.base.atEdge s with
      | true => simpa using hc
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact sum_lt_of_laws (hp s hs ⟨hh, he⟩) fun a ha => hK.lt s hs ⟨hh, he⟩ a ha c hc f h1 h2

/-- **Two solutions of a linear system agree on the set.**

* `S`: the situations (implicit)
* `F`, `T`, `h`: the set, the linear step, and that it gives back only 0 (the first two implicit)
* `b`, `v`, `w`, `hv`, `hw`: the given part and two solutions (the first three implicit)
* `s`: a situation of the set

The result is an equation at every situation of the set. -/
theorem LinearOn.unique {S : Type} {F : Finset S} {T : (S → ℝ) → S → ℝ} (h : LinearOn F T)
    {b v w : S → ℝ} (hv : ∀ s ∈ F, v s = b s + T v s) (hw : ∀ s ∈ F, w s = b s + T w s) :
    ∀ s ∈ F, v s = w s := fun s hs => by
  have h1 := h.zero (fun s => -1 * w s + v s) (fun s hs => by
    rw [h.lin (-1) w v s hs]
    linarith [hv s hs, hw s hs]) s hs
  linarith

/-- **The solution depends continuously on the policy.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `F`, `K`: the hierarchy, the set, and what is computed for an action (implicit)
* `X`, `[TopologicalSpace X]`: the parameters and their topology (implicit)
* `hH`, `hS`, `hF`, `hK`: as in `discStep_linear`
* `q`, `hq`, `hc`: a policy for each parameter, with laws on the menus, continuous in the parameter
  (the first implicit)
* `b`, `v`, `hb`, `hv`: the given part, continuous in the parameter, and the solutions (the first
  two implicit)
* `s`: a situation of the set

The result is continuity in the parameter at every situation of the set. -/
theorem discStep_continuous {X : Type} [TopologicalSpace X] (hH : N.base.HandLaw) (hS : N.Sound)
    (hF : N.StaysIn F) {K : Ar → (Sit ι St → ℝ) → Sit ι St → ℝ} (hK : N.Shrinks F K)
    {q : X → Sit ι St → Ar → ℝ} (hq : ∀ x, N.LawsIn F (q x))
    (hc : ∀ s ∈ F, ∀ a, Continuous fun x => q x s a) {b v : X → Sit ι St → ℝ}
    (hb : ∀ s ∈ F, Continuous fun x => b x s)
    (hv : ∀ x, ∀ s ∈ F, v x s = b x s + N.discStep K (q x) (v x) s) :
    ∀ s ∈ F, Continuous fun x => v x s := by
  refine solution_continuous (fun x => discStep_linear hH hS hF hK (hq x)) (fun f s hs => ?_) hb hv
  unfold discStep
  cases N.base.hand s with
  | some μ => exact continuous_const
  | none =>
    cases N.base.atEdge s with
    | true => exact continuous_const
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact continuous_finsetSum _ fun a _ => (hc s hs a).mul continuous_const

end OpenHier

/-! ### The two recursions -/

namespace HierProposal

variable (D : HierProposal H A Ar B Γ Θ ι St) (F : Finset (Sit ι St))

/-- **One step of the recursion for the utility that is still to come**, as in
`HierProposal.utility`.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `θ`: the type
* `p`: the policy
* `U`: the utility from the next situations on
* `s`: the situation

The result is a number: at a hand-over the mean, at the edge the given utility, and where the robot
chooses the mean over its action and the move of the discounted gain and utility. -/
noncomputable def utilityStep (θ : Θ) (p : Sit ι St → Ar → ℝ) (U : Sit ι St → ℝ) (s : Sit ι St) :
    ℝ :=
  match D.hier.base.hand s with
  | some μ => Meas.expect μ U
  | none => if D.hier.base.atEdge s = true then D.edgeGain θ s else
      meanAct (D.hier.base.menuAt s) (p s) fun a => OpenHier.mean (fun i x => D.given θ i x a)
        (fun d s' => expFactor D.rate d * (D.gain θ s' + U s')) s

/-- **One step of the recursion for the discounted chance that the principal attains a goal**, as in
`HierProposal.attain`.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `γ`: the goal
* `p`: the policy
* `G`: the chance from the next waypoint on
* `s`: the situation

The result is a number: at a hand-over the mean; else 1 where the goal is attained, 0 at the edge
otherwise, and before that the mean over the action of the next waypoint's chance times `G`. -/
noncomputable def attainStep (γ : Γ) (p : Sit ι St → Ar → ℝ) (G : Sit ι St → ℝ) (s : Sit ι St) :
    ℝ :=
  match D.hier.base.hand s with
  | some μ => Meas.expect μ G
  | none => if D.met γ s = true then 1 else if D.hier.base.atEdge s = true then 0 else
      meanAct (D.hier.base.menuAt s) (p s) fun a => D.step γ a G s

/-- **A play does not leave the finite set of situations**, nor does a forecast, nor do the
waypoints at which the principal aims, nor the moves under an order of the overseer.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `F`: the set

The result is a proposition on the situations of the set. -/
structure Remains : Prop where
  /-- the set is not left by a move, a hand-over or a waypoint of the metric -/
  hier : D.hier.StaysIn F
  /-- the forecast for a type leads into the set

  * `θ`: a type that the robot thinks possible
  * `ix`, `up`: a situation of the set where the robot chooses
  * `a`, `m`: an action of its menu, and a duration and landing that may happen -/
  given : ∀ θ ∈ D.types, ∀ (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F →
    D.hier.Moves (ix :: up) → ∀ a ∈ D.hier.base.menuAt (ix :: up),
      ∀ m ∈ (D.given θ ix.1 ix.2 a).support, (⟨ix.1, m.2⟩ : Σ i, St i) :: up ∈ F
  /-- the principal aims at situations of the set

  * `γ`: the goal
  * `ix`, `up`: a situation of the set where the robot chooses -/
  aim : ∀ γ (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F → D.hier.Moves (ix :: up) →
    (⟨ix.1, (D.aim γ ix.1 ix.2 up).2⟩ : Σ i, St i) :: up ∈ F
  /-- the moves under an order lead into the set

  * `ix`, `up`: a situation of the set where the robot chooses
  * `a`, `b`, `m`: an action of its menu, an order, and a duration and landing that may happen -/
  ordered : ∀ (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F → D.hier.Moves (ix :: up) →
    ∀ a ∈ D.hier.base.menuAt (ix :: up), ∀ b ∈ D.orders ix.1 ix.2,
      ∀ m ∈ (D.ordered ix.1 ix.2 a b).support, (⟨ix.1, m.2⟩ : Σ i, St i) :: up ∈ F

/-- **Time goes on in the forecasts, too.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `F`: the set

The result is a proposition on the situations of the set where the robot chooses. -/
structure Fades : Prop where
  /-- the utility is discounted at a positive rate -/
  rate : 0 < D.rate
  /-- the forecasts are probabilities

  * `θ`: a type that the robot thinks possible
  * `ix`, `up`: a situation of the set where the robot chooses
  * `a`: an action of its menu -/
  prob : ∀ θ ∈ D.types, ∀ (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F →
    D.hier.Moves (ix :: up) → ∀ a ∈ D.hier.base.menuAt (ix :: up),
      Meas.IsProb (D.given θ ix.1 ix.2 a)
  /-- durations are not negative

  * `θ`, `ix`, `up`, `a`: as before
  * `m`: a duration and landing that may happen -/
  dur : ∀ θ ∈ D.types, ∀ (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F →
    D.hier.Moves (ix :: up) → ∀ a ∈ D.hier.base.menuAt (ix :: up),
      ∀ m ∈ (D.given θ ix.1 ix.2 a).support, 0 ≤ m.1
  /-- every action takes time with a positive probability, or else leads only to situations of lower
  rank

  * `θ`, `ix`, `up`, `a`: as before -/
  runs : ∀ θ ∈ D.types, ∀ (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F →
    D.hier.Moves (ix :: up) → ∀ a ∈ D.hier.base.menuAt (ix :: up),
      (∃ m ∈ (D.given θ ix.1 ix.2 a).support, 0 < m.1) ∨
        ∀ m ∈ (D.given θ ix.1 ix.2 a).support,
          D.hier.base.rank ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) < D.hier.base.rank (ix :: up)
  /-- the discounted chance of the next waypoint is below 1, or it is at most 1 and the waypoint has
  a lower rank

  * `γ`: the goal
  * `ix`, `up`, `a`: as before -/
  way : ∀ γ (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F → D.hier.Moves (ix :: up) →
    ∀ a ∈ D.hier.base.menuAt (ix :: up),
      Meas.expect (D.hier.aimOf ix.1 D.principal ix.2 (D.aim γ ix.1 ix.2 up) a)
          (expFactor D.hier.par.ωH) < 1 ∨
        Meas.expect (D.hier.aimOf ix.1 D.principal ix.2 (D.aim γ ix.1 ix.2 up) a)
            (expFactor D.hier.par.ωH) ≤ 1 ∧
          D.hier.base.rank ((⟨ix.1, (D.aim γ ix.1 ix.2 up).2⟩ : Σ i, St i) :: up) <
            D.hier.base.rank (ix :: up)

variable {D F}

/-- The discounted mean after a move that is forecast shrinks a bound.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `F`: the data and the set (implicit)
* `hF`, `hD`: a play does not leave the set, and time goes on in the forecasts
* `θ`, `hθ`: a type that the robot thinks possible (the first implicit)

The result is `Shrinks`. -/
theorem given_shrinks (hF : D.Remains F) (hD : D.Fades F) {θ : Θ} (hθ : θ ∈ D.types) :
    D.hier.Shrinks F fun a f s => OpenHier.mean (fun i x => D.given θ i x a)
      (fun d s' => expFactor D.rate d * f s') s where
  lin := fun s _ _ a _ c f g => by
    have h := OpenHier.mean_lin (fun i x => D.given θ i x a) c
      (fun d s' => expFactor D.rate d * f s') (fun d s' => expFactor D.rate d * g s') s
    rw [← h]
    refine congrArg (fun k => OpenHier.mean (fun i x => D.given θ i x a) k s) ?_
    funext d s'
    ring
  loc := fun s hs hm a ha f g h => by
    match s, hs, hm, ha with
    | [], _, _, _ => rfl
    | ix :: up, hs, hm, ha =>
      exact Meas.expect_congr fun m hm' => congrArg _ (h _ (hF.given θ hθ ix up hs hm a ha m hm'))
  lt := fun s hs hm a ha c hc f h1 h2 => by
    match s, hs, hm, ha, h2 with
    | [], _, hm, _, _ => exact absurd hm.2 (by simp [atEdge])
    | ix :: up, hs, hm, ha, h2 =>
      have pos : ∀ d, 0 < expFactor D.rate d := fun d => Real.exp_pos _
      have le : ∀ m ∈ (D.given θ ix.1 ix.2 a).support, expFactor D.rate m.1 ≤ 1 := fun m hm' =>
        (OpenHier.disc_le hD.rate (hD.dur θ hθ ix up hs hm a ha m hm')).1
      have hin := hF.given θ hθ ix up hs hm a ha
      refine OpenHier.expect_lt_of (hD.prob θ hθ ix up hs hm a ha) (fun m hm' => ?_) ?_
      · calc expFactor D.rate m.1 * f _ ≤ expFactor D.rate m.1 * c :=
              mul_le_mul_of_nonneg_left (h1 _ (hin m hm')) (pos _).le
          _ ≤ 1 * c := mul_le_mul_of_nonneg_right (le m hm') hc.le
          _ = c := one_mul c
      · rcases hD.runs θ hθ ix up hs hm a ha with ⟨m, hm', h0⟩ | hr
        · refine ⟨m, hm', ?_⟩
          calc expFactor D.rate m.1 * f _ ≤ expFactor D.rate m.1 * c :=
                mul_le_mul_of_nonneg_left (h1 _ (hin m hm')) (pos _).le
            _ < 1 * c := mul_lt_mul_of_pos_right ((OpenHier.disc_le hD.rate h0.le).2 h0) hc
            _ = c := one_mul c
        · obtain ⟨m, hm'⟩ := OpenHier.support_nonempty (hD.prob θ hθ ix up hs hm a ha)
          refine ⟨m, hm', ?_⟩
          calc expFactor D.rate m.1 * f _ < expFactor D.rate m.1 * c :=
                mul_lt_mul_of_pos_left (h2 _ (hin m hm') (hr m hm')) (pos _)
            _ ≤ 1 * c := mul_le_mul_of_nonneg_right (le m hm') hc.le
            _ = c := one_mul c

end HierProposal

end SafeAgents
