import Trial.Power.WholeLowSat
import Trial.Rules.HierRule

/-!
# Limits set by the robot's own present level, on a hierarchy of models (trial)

A rule that forbids a loss of long-term power compares the level after an action with a reference.
If the reference is the present level `L(s)` itself, it depends on the present choice, since `L(s)`
is computed under the robot's policy. This file proves what holds for such rules on hierarchies of
models, with the quantities of the published note (`Trial/Rules/HierRule.lean`).

* **`OpenHier.Sound`**: the signs of the data. **`one_le_V`**, **`VL_pos`**: under a policy that
  gives laws on the menus, `V_h ≥ 1` and `V_L > 0`.
* **`V_cont`**, **`P_cont`**, **`VL_cont`**, **`L_cont`**: with the later choices fixed, the
  quantities at a situation are continuous in the present choice.
* **`OpenHier.rule`**: any score, on the situations where the robot chooses.
* **`OpenHier.limitScore`**: any score that reads later choices only, minus a penalty for the loss
  of long-term power below a reference, minus a penalty for the rise of a second level above a cap
  (for example what the overseer cannot prevent). **`limited_exactly_one`**: exactly one policy
  follows this rule, if the reference and the cap read later choices only. **`limited_picked`**: if
  they are the robot's own present levels, some policy follows the rule, and exactly one has in
  every situation the greatest `L(s)` among those with the same later choices, and the least second
  level among those.
* **`moveRule`**: the variant of the note's rule whose value of an action also counts how long the
  action lasts (`metricPiMove`). It reads the power of all at the present situation, and so the
  present choice. **`moveRule_picked`**: some policy follows it, and exactly one has in every
  situation the greatest `P(s)` among those with the same later choices.

**`limited_picked`** and **`moveRule_picked`** ask for finitely many actions of the robot in all,
the other theorems for finite menus only. **`limited_picked`** also asks that the weight of the
first penalty is a continuous function of the reference.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Hierarchy Constrained

variable {H A Ar ι : Type} {St : ι → Type}

namespace OpenHier

variable (N : OpenHier H A Ar ι St)

/-- **The signs of the data**: volumes are not negative, laws are probabilities, durations are not
negative, and the values at the edge are in their ranges.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data

The result is a proposition. -/
structure Sound : Prop where
  /-- the volumes of landings are not negative

  * `i`: the model
  * `x`: the state -/
  stateW : ∀ i x, 0 ≤ (N.base.model i).stateW x
  /-- the volumes of actions are not negative

  * `i`: the model
  * `h`: the human
  * `a`: the action -/
  actW : ∀ i h a, 0 ≤ (N.base.model i).actW h a
  /-- the unit of volume is not negative -/
  unit : 0 ≤ N.par.p₀
  /-- the exponent of the chances is positive -/
  zeta : 0 < N.par.ζ
  /-- every human counts

  * `h`: the human -/
  humans : ∀ h, 0 < N.base.humans h
  /-- the laws of the durations towards a waypoint are not negative

  * `i`, `h`, `x`, `y`, `a`: the model, the human, the state, the waypoint, the robot's action -/
  aim : ∀ i h x y a, Meas.NonNeg (N.aimOf i h x y a)
  /-- the laws of the moves are probabilities

  * `i`, `x`, `a`: the model, a state that is not terminal, an action of the menu -/
  move : ∀ i x, (N.base.model i).terminal x = false → ∀ a ∈ (N.base.model i).robotMenu x,
    Meas.IsProb ((N.base.model i).moveLawOf x a)
  /-- durations are not negative

  * `i`, `x`, `a`: the model, a state that is not terminal, an action of the menu
  * `m`: a duration and landing that may happen -/
  dur : ∀ i x, (N.base.model i).terminal x = false → ∀ a ∈ (N.base.model i).robotMenu x,
    ∀ m ∈ ((N.base.model i).moveLawOf x a).support, 0 ≤ m.1
  /-- the laws of the hand-overs are probabilities

  * `s`, `μ`: a situation where a hand-over is due, and its law -/
  handed : ∀ s μ, N.base.hand s = some μ → Meas.IsProb μ
  /-- the robot's discount rate is positive -/
  rate : 0 < N.par.ωr
  /-- the numbers of goals at the edge are at least 1

  * `h`, `s`: the human and the situation -/
  one_le_edge : ∀ h s, 1 ≤ N.edgeV h s
  /-- the values of `V_L` at the edge are positive

  * `s`: the situation -/
  edge_pos : ∀ s, 0 < N.edgeVL s

/-- **A rule with the given score on the situations where the robot chooses.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `score`: the score, for a policy, a situation and an action

The result is a rule that is computed state by state. -/
noncomputable def rule (score : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ) :
    StepRule (Sit ι St) Ar where
  rank := N.base.rank
  moves := N.Moves
  menu s := (N.base.menuAt s).toList
  score := score

/-- **A policy that gives laws on the menus.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `p`: the policy

The result is a proposition on the situations where the robot chooses. -/
def Laws (p : Sit ι St → Ar → ℝ) : Prop :=
  ∀ s, N.Moves s → p s ∈ lawsOn (N.base.menuAt s).toList

variable {N}

/-! ### The ranges of the quantities -/

/-- The weights of a law on a finite menu add up to 1.

* `Ar`: the robot's actions (implicit)
* `t`: the menu
* `q`, `hq`: a law on it

The result is an equation. -/
theorem sum_laws {t : Finset Ar} {q : Ar → ℝ} (hq : q ∈ lawsOn t.toList) : ∑ a ∈ t, q a = 1 := by
  rw [← Finset.sum_map_toList]
  exact hq.2.2

/-- **`V_h` is at least 1** under a policy that gives laws on the menus.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hN`, `hS`: the laws and the signs of the data
* `p`, `hp`: the policy
* `h`: the human
* `s`: the situation

The result is `1 ≤ V_h(s)`. -/
theorem one_le_V (hN : N.Ok) (hS : N.Sound) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) (h : H)
    (s : Sit ι St) : 1 ≤ N.V p h s := by
  induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases hμ : N.base.hand s with
    | some μ =>
      have hpr := hS.handed s μ hμ
      rw [V_hand hN p h hμ, ← hpr.2, Meas.mass_eq_expect]
      exact Meas.expect_mono hpr.1 fun s' hs' => ih _ (hk ▸ hN.hand s μ hμ s' hs') s' rfl
    | none =>
      cases he : N.base.atEdge s with
      | true => rw [V_edge p h hμ he]; exact hS.one_le_edge h s
      | false =>
        cases s with
        | nil => exact absurd he (by simp [atEdge])
        | cons ix up =>
          have ht : (N.base.model ix.1).terminal ix.2 = false := he
          rw [V_move hN p h hμ ht]
          refine le_add_of_nonneg_right (Finset.sum_nonneg fun y hy => mul_nonneg ?_ ?_)
          · refine mul_nonneg (Real.rpow_nonneg (div_nonneg ?_ hS.unit) _)
              (Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg
                ((hp _ ⟨hμ, he⟩).1 a) (Meas.expect_nonneg (hS.aim ix.1 h ix.2 y a) fun d _ =>
                  (Real.exp_pos _).le)) _)
            refine mul_nonneg ?_ (hS.stateW ix.1 y.2)
            cases ha : y.1 with
            | none => exact zero_le_one
            | some a => exact hS.actW ix.1 h a
          · exact zero_le_one.trans (ih _ (hk ▸ hN.way ix.1 ix.2 up hμ ht h y hy) _ rfl)

/-- The time that a move lasts counts with a weight that is not negative.

* `ω`, `hω`: a positive rate
* `d`, `hd`: a duration that is not negative

The result is `0 ≤ stayExp ω d`. -/
theorem stayExp_nonneg {ω d : ℝ} (hω : 0 < ω) (hd : 0 ≤ d) : 0 ≤ stayExp ω d := by
  refine div_nonneg (sub_nonneg.2 ?_) hω.le
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hω.le hd))

/-- **`V_L` is positive** under a policy that gives laws on the menus.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `hN`, `hS`: the laws and the signs of the data
* `p`, `hp`: the policy
* `s`: the situation

The result is `0 < V_L(s)`. -/
theorem VL_pos [Fintype H] (hN : N.Ok) (hS : N.Sound) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p)
    (s : Sit ι St) : 0 < N.VL p s := by
  induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases hμ : N.base.hand s with
    | some μ =>
      rw [VL_hand hN p hμ]
      exact WholeLow.expect_pos_on (hS.handed s μ hμ) fun s' hs' =>
        ih _ (hk ▸ hN.hand s μ hμ s' hs') s' rfl
    | none =>
      cases he : N.base.atEdge s with
      | true => rw [VL_edge p hμ he]; exact hS.edge_pos s
      | false =>
        cases s with
        | nil => exact absurd he (by simp [atEdge])
        | cons ix up =>
          have ht : (N.base.model ix.1).terminal ix.2 = false := he
          rw [VL_move hN p hμ ht]
          have h1 := sum_laws (hp _ ⟨hμ, he⟩)
          have h2 : ∀ a ∈ (N.base.model ix.1).robotMenu ix.2, 0 <
              Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
                (2 : ℝ) ^ (-(N.par.η * N.P p (ix :: up))) * stayExp N.par.ωr m.1 +
                  expFactor N.par.ωr m.1 * N.VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) :=
            fun a ha => WholeLow.expect_pos_on (hS.move ix.1 ix.2 ht a ha) fun m hm =>
              add_pos_of_nonneg_of_pos (mul_nonneg (Real.rpow_nonneg zero_le_two _)
                (stayExp_nonneg hS.rate (hS.dur ix.1 ix.2 ht a ha m hm)))
                (mul_pos (Real.exp_pos _) (ih _ (hk ▸ hN.act ix.1 ix.2 up hμ ht a ha m hm) _ rfl))
          refine (Finset.sum_nonneg fun a ha => mul_nonneg ((hp _ ⟨hμ, he⟩).1 a)
            (h2 a ha).le).lt_of_ne fun h0 => ?_
          have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun a ha =>
            mul_nonneg ((hp _ ⟨hμ, he⟩).1 a) (h2 a ha).le).1 h0.symm
          have h4 : ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p (ix :: up) a = 0 :=
            Finset.sum_eq_zero fun a ha =>
              (mul_eq_zero.1 (h3 a ha)).resolve_right (h2 a ha).ne'
          exact zero_ne_one (h4.symm.trans h1)

/-! ### Continuity in the present choice -/

variable [DecidableEq (Sit ι St)]

/-- A policy with a new law at one situation gives laws on the menus.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[DecidableEq (Sit ι St)]`: equality in `Sit ι St` can be decided
* `N`: the data (implicit)
* `p`, `hp`: the policy
* `s`: the situation
* `q`, `hq`: the new law there

The result is `N.Laws (Function.update p s q)`. -/
theorem Laws.update {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) {s : Sit ι St} {q : Ar → ℝ}
    (hq : q ∈ lawsOn (N.base.menuAt s).toList) : N.Laws (Function.update p s q) := fun s' hs' => by
  by_cases h : s' = s
  · subst h
    rw [Function.update_self]
    exact hq
  · rw [Function.update_of_ne h]
    exact hp s' hs'

omit [DecidableEq (Sit ι St)] in
/-- Two policies that differ at one situation agree below its rank.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `s'`: a situation
* `[DecidableEq (Sit ι St)]`: situations can be compared (implicit in `Function.update`)
* `p`: the policy
* `s`: the situation
* `q`, `q'`: two laws there

The result is the hypothesis of `V_congr` and `VL_congr`. -/
theorem update_below [DecidableEq (Sit ι St)] (p : Sit ι St → Ar → ℝ) (s : Sit ι St)
    (q q' : Ar → ℝ) : ∀ s', N.Moves s' → N.base.rank s' < N.base.rank s →
      Function.update p s q s' = Function.update p s q' s' := fun s' _ h => by
  have hne : s' ≠ s := fun e => absurd h (e ▸ lt_irrefl _)
  rw [Function.update_of_ne hne, Function.update_of_ne hne]

/-- **`V_h` is continuous in the present choice.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[DecidableEq (Sit ι St)]`: equality in `Sit ι St` can be decided
* `N`: the data (implicit)
* `hN`, `hS`: the laws and the signs of the data
* `p`: the policy; only its later choices matter
* `h`: the human
* `s`, `hs`: a situation where the robot chooses

The result is the continuity of `V_h(s)` as a function of the weights of the actions at `s`. -/
theorem V_cont (hN : N.Ok) (hS : N.Sound) (p : Sit ι St → Ar → ℝ) (h : H) {s : Sit ι St}
    (hs : N.Moves s) : Continuous fun q => N.V (Function.update p s q) h s := by
  cases s with
  | nil => exact absurd hs.2 (by simp [atEdge])
  | cons ix up =>
    have e : (fun q => N.V (Function.update p (ix :: up) q) h (ix :: up)) = fun q =>
        1 + ∑ y ∈ (N.base.model ix.1).ways h ix.2,
          termReal N.par.ζ ((N.base.model ix.1).wayW h y / N.par.p₀)
            (∑ a ∈ (N.base.model ix.1).robotMenu ix.2, q a *
              Meas.expect (N.aimOf ix.1 h ix.2 y a) (expFactor N.par.ωH)) *
            N.V p h ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) := funext fun q => by
      rw [V_move hN _ h hs.1 hs.2, Function.update_self]
      refine congrArg (1 + ·) (Finset.sum_congr rfl fun y hy => ?_)
      refine congrArg _ (V_congr hN h (n := N.base.rank (ix :: up)) (fun s' h1 h2 => ?_) _
        (hN.way ix.1 ix.2 up hs.1 hs.2 h y hy))
      rw [update_below p _ q (p (ix :: up)) s' h1 h2, Function.update_eq_self]
    rw [e]
    refine continuous_const.add (continuous_finsetSum _ fun y _ => Continuous.mul
      (continuous_const.mul ((Real.continuous_rpow_const hS.zeta.le).comp ?_)) continuous_const)
    exact continuous_finsetSum _ fun a _ => (continuous_apply a).mul continuous_const

/-- **The power of all is continuous in the present choice.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[DecidableEq (Sit ι St)]`: equality in `Sit ι St` can be decided
* `N`: the data (implicit)
* `[Fintype H]`, `[Nonempty H]`: finitely many humans, at least one
* `hN`, `hS`: the laws and the signs of the data
* `p`, `hp`: the policy, which gives laws on the menus
* `s`, `hs`: a situation where the robot chooses

The result is the continuity of `P(s)` on the laws on the menu. -/
theorem P_cont [Fintype H] [Nonempty H] (hN : N.Ok) (hS : N.Sound) {p : Sit ι St → Ar → ℝ}
    (hp : N.Laws p) {s : Sit ι St} (hs : N.Moves s) :
    ContinuousOn (fun q => N.P (Function.update p s q) s) (lawsOn (N.base.menuAt s).toList) := by
  simp only [P_eq]
  have h1 : ∀ h, ∀ q ∈ lawsOn (N.base.menuAt s).toList, 0 < N.V (Function.update p s q) h s :=
    fun h q hq => zero_lt_one.trans_le (one_le_V hN hS (hp.update hq) h s)
  refine continuousOn_const.mul (ContinuousOn.div_const (ContinuousOn.log
    (continuousOn_finsetSum _ fun h _ => continuousOn_const.mul ?_) fun q hq => ?_) _)
  · refine ContinuousOn.rpow continuousOn_const (continuousOn_const.mul (continuousOn_const.mul
      (ContinuousOn.div_const (ContinuousOn.log (V_cont hN hS p h hs).continuousOn
        fun q hq => (h1 h q hq).ne') _))).neg fun q _ => Or.inl two_ne_zero
  · exact (Finset.sum_pos (fun h _ => mul_pos (hS.humans h) (Real.rpow_pos_of_pos two_pos _))
      Finset.univ_nonempty).ne'

/-- **`V_L` is continuous in the present choice.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[DecidableEq (Sit ι St)]`: equality in `Sit ι St` can be decided
* `N`: the data (implicit)
* `[Fintype H]`, `[Nonempty H]`: finitely many humans, at least one
* `hN`, `hS`: the laws and the signs of the data
* `p`, `hp`: the policy, which gives laws on the menus
* `s`, `hs`: a situation where the robot chooses

The result is the continuity of `V_L(s)` on the laws on the menu. -/
theorem VL_cont [Fintype H] [Nonempty H] (hN : N.Ok) (hS : N.Sound) {p : Sit ι St → Ar → ℝ}
    (hp : N.Laws p) {s : Sit ι St} (hs : N.Moves s) :
    ContinuousOn (fun q => N.VL (Function.update p s q) s) (lawsOn (N.base.menuAt s).toList) := by
  have hP := P_cont hN hS hp hs
  cases s with
  | nil => exact absurd hs.2 (by simp [atEdge])
  | cons ix up =>
    have e : (fun q => N.VL (Function.update p (ix :: up) q) (ix :: up)) = fun q =>
        ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, q a *
          ∑ m ∈ ((N.base.model ix.1).moveLawOf ix.2 a).support,
            (N.base.model ix.1).moveLawOf ix.2 a m *
              ((2 : ℝ) ^ (-(N.par.η * N.P (Function.update p (ix :: up) q) (ix :: up))) *
                stayExp N.par.ωr m.1 +
                  expFactor N.par.ωr m.1 * N.VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)) :=
        funext fun q => by
      rw [VL_move hN _ hs.1 hs.2]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Function.update_self]
      refine congrArg _ (Finset.sum_congr rfl fun m hm => ?_)
      have h0 := VL_congr hN (n := N.base.rank (ix :: up)) (p := Function.update p (ix :: up) q)
        (p' := p) (fun s' h1 h2 => by
          rw [update_below p _ q (p (ix :: up)) s' h1 h2, Function.update_eq_self])
        ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) (hN.act ix.1 ix.2 up hs.1 hs.2 a ha m hm)
      show _ • _ = _
      simp only [smul_eq_mul, h0]
    rw [e]
    refine continuousOn_finsetSum _ fun a _ => (continuous_apply a).continuousOn.mul
      (continuousOn_finsetSum _ fun m _ => continuousOn_const.mul
        (ContinuousOn.add (ContinuousOn.mul ?_ continuousOn_const) continuousOn_const))
    exact ContinuousOn.rpow continuousOn_const (continuousOn_const.mul hP).neg
      fun q _ => Or.inl two_ne_zero

/-- **Long-term power is continuous in the present choice.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[DecidableEq (Sit ι St)]`: equality in `Sit ι St` can be decided
* `N`: the data (implicit)
* `[Fintype H]`, `[Nonempty H]`: finitely many humans, at least one
* `hN`, `hS`: the laws and the signs of the data
* `p`, `hp`: the policy, which gives laws on the menus
* `s`, `hs`: a situation where the robot chooses

The result is the continuity of `L(s)` on the laws on the menu. -/
theorem L_cont [Fintype H] [Nonempty H] (hN : N.Ok) (hS : N.Sound) {p : Sit ι St → Ar → ℝ}
    (hp : N.Laws p) {s : Sit ι St} (hs : N.Moves s) :
    ContinuousOn (fun q => N.L (Function.update p s q) s) (lawsOn (N.base.menuAt s).toList) :=
  continuousOn_const.mul (ContinuousOn.div_const (ContinuousOn.log (VL_cont hN hS hp hs)
    fun _ hq => (VL_pos hN hS (hp.update hq) s).ne') _)

/-! ### The levels as numbers of a rule -/

omit [DecidableEq (Sit ι St)] in
/-- **The power of all and `V_L` read the present choice and later ones only.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `hN`: the laws of the data
* `p`, `p'`: two policies
* `s`, `hs`: a situation where the robot chooses
* `h`, `h'`: the policies agree in all later situations and in this one

The result is that `P(s)` and `V_L(s)` are the same for both. -/
theorem levels_now [Fintype H] (hN : N.Ok) {p p' : Sit ι St → Ar → ℝ} {s : Sit ι St}
    (hs : N.Moves s)
    (h : ∀ s', N.Moves s' → N.base.rank s' < N.base.rank s → p s' = p' s') (h' : p s = p' s) :
    N.P p s = N.P p' s ∧ N.VL p s = N.VL p' s := by
  cases s with
  | nil => exact absurd hs.2 (by simp [atEdge])
  | cons ix up =>
    have hV : ∀ k, N.V p k (ix :: up) = N.V p' k (ix :: up) := fun k => by
      rw [V_move hN p k hs.1 hs.2, V_move hN p' k hs.1 hs.2, h']
      exact congrArg (1 + ·) (Finset.sum_congr rfl fun y hy =>
        congrArg _ (V_congr hN k h _ (hN.way ix.1 ix.2 up hs.1 hs.2 k y hy)))
    have hP : N.P p (ix :: up) = N.P p' (ix :: up) := by
      rw [P_eq, P_eq]
      exact congrArg _ (funext fun k => by rw [hV k])
    refine ⟨hP, ?_⟩
    rw [VL_move hN p hs.1 hs.2, VL_move hN p' hs.1 hs.2, h', hP]
    refine Finset.sum_congr rfl fun a ha => congrArg _ (Meas.expect_congr fun m hm => ?_)
    rw [VL_congr hN h _ (hN.act ix.1 ix.2 up hs.1 hs.2 a ha m hm)]

/-! ### Limits on the loss of a level -/

/-- **The score of a rule with two limits.** From the rest of the score, a penalty is subtracted for
the loss of long-term power below a reference, and one for the rise of a second level above a cap.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the data
* `rest`: the rest of the score, for a policy, a situation and an action
* `b`: the weight of the first penalty, which may depend on the reference
* `b'`: the weight of the second penalty
* `r`: the reference, for a policy and a situation; for example the robot's own present level `N.L`
* `m`: the cap of the second level, for a policy and a situation; for example its present value
* `after`: the second level after an action, for example what the overseer cannot prevent then
* `p`: the policy
* `s`: the situation
* `a`: the action

The result is `rest − b(r)·(r − Q_r(s, a))⁺ − b'·(after(s, a) − m)⁺`. -/
noncomputable def limitScore [Fintype H] (N : OpenHier H A Ar ι St)
    (rest : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ) (b : ℝ → ℝ) (b' : ℝ)
    (r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ) (after : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ)
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) : ℝ :=
  rest p s a - b (r p s) * max 0 (r p s - N.Q p s a) - b' * max 0 (after p s a - m p s)

/-- **A quantity that reads later choices only.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `f`: the quantity, for a policy, a situation and an action

The result is a proposition: policies that agree after a situation give one value there, for every
action of the menu. -/
def LaterOnly (N : OpenHier H A Ar ι St) (f : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ) : Prop :=
  ∀ p p', N.Laws p → N.Laws p' → ∀ s, N.Moves s →
    (∀ s', N.Moves s' → N.base.rank s' < N.base.rank s → p s' = p' s') →
      ∀ a ∈ N.base.menuAt s, f p s a = f p' s a

/-- **A level that reads the present choice and later ones, and is continuous in the present one.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[DecidableEq (Sit ι St)]`: equality in `Sit ι St` can be decided
* `N`: the data
* `M`: the level, for a policy and a situation

The result is a proposition. -/
structure IsLevel (N : OpenHier H A Ar ι St) (M : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ) : Prop where
  /-- it reads the present choice and later ones only

  * `p`, `p'`: two policies that agree at a situation and afterwards
  * `s`: the situation -/
  now : ∀ p p', N.Laws p → N.Laws p' → ∀ s, N.Moves s →
    (∀ s', N.Moves s' → N.base.rank s' < N.base.rank s → p s' = p' s') → p s = p' s → M p s = M p' s
  /-- it is continuous in the present choice

  * `p`: the policy
  * `s`: the situation -/
  cont : ∀ p, N.Laws p → ∀ s, N.Moves s →
    ContinuousOn (fun q => M (Function.update p s q) s) (lawsOn (N.base.menuAt s).toList)

/-- Long-term power is such a level.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[DecidableEq (Sit ι St)]`: equality in `Sit ι St` can be decided
* `N`: the data (implicit)
* `[Fintype H]`, `[Nonempty H]`: finitely many humans, at least one
* `hN`, `hS`: the laws and the signs of the data

The result is `IsLevel` for `L`. -/
theorem isLevel_L [Fintype H] [Nonempty H] (hN : N.Ok) (hS : N.Sound) : N.IsLevel N.L where
  now _ _ _ _ _ hs h h' := congrArg (levelL N.par.η) (levels_now hN hs h h').2
  cont _ hp _ hs := L_cont hN hS hp hs

/-- The power of all is such a level.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[DecidableEq (Sit ι St)]`: equality in `Sit ι St` can be decided
* `N`: the data (implicit)
* `[Fintype H]`, `[Nonempty H]`: finitely many humans, at least one
* `hN`, `hS`: the laws and the signs of the data

The result is `IsLevel` for `P`. -/
theorem isLevel_P [Fintype H] [Nonempty H] (hN : N.Ok) (hS : N.Sound) : N.IsLevel N.P where
  now _ _ _ _ _ hs h h' := (levels_now hN hs h h').1
  cont _ hp _ hs := P_cont hN hS hp hs

omit [DecidableEq (Sit ι St)] in
/-- **Exactly one policy follows the rule with limits, if the reference and the cap read later
choices only.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `hN`: the laws of the data
* `rest`, `hrest`: the rest of the score, which reads later choices only
* `b`, `b'`: the weights of the penalties
* `r`, `m`, `hr`, `hm`: the reference and the cap, which read later choices only
* `after`, `hafter`: the second level after an action, which reads later choices only

The result is such a policy, and every other one agrees with it wherever the robot chooses. -/
theorem limited_exactly_one [Fintype H] (hN : N.Ok)
    {rest : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} (hrest : N.LaterOnly rest) (b : ℝ → ℝ)
    (b' : ℝ) {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} (hr : N.LaterOnly fun p s _ => r p s)
    (hm : N.LaterOnly fun p s _ => m p s)
    {after : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} (hafter : N.LaterOnly after) :
    ∃ p, (N.rule (N.limitScore rest b b' r m after)).Follows p ∧
      ∀ p', (N.rule (N.limitScore rest b b' r m after)).Follows p' →
        ∀ s, N.Moves s → p' s = p s := by
  refine StepRule.exactly_one (R := N.rule (N.limitScore rest b b' r m after))
    (fun s hs => Finset.toList_eq_nil.not.2 (hN.menu s hs.1 hs.2).ne_empty)
    (fun s _ => Finset.nodup_toList _) fun p p' hp hp' s hs hl a ha => ?_
  have ha' : a ∈ N.base.menuAt s := Finset.mem_toList.1 ha
  show N.limitScore rest b b' r m after p s a = N.limitScore rest b b' r m after p' s a
  have h1 : r p s = r p' s := hr p p' hp hp' s hs hl a ha'
  have h2 : m p s = m p' s := hm p p' hp hp' s hs hl a ha'
  unfold limitScore
  rw [hrest p p' hp hp' s hs hl a ha', hafter p p' hp hp' s hs hl a ha', Q_congr hN hs hl ha',
    h1, h2]

/-- The laws of the rule with limits, if the reference and the cap are levels.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[DecidableEq (Sit ι St)]`: equality in `Sit ι St` can be decided
* `N`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `hN`: the laws of the data
* `rest`, `hrest`: the rest of the score, which reads later choices only
* `b`, `b'`, `hb`: the weights of the penalties; the first one is a continuous function
* `r`, `m`, `hr`, `hm`: the reference and the cap; they are levels
* `after`, `hafter`: the second level after an action, which reads later choices only

The result is `StepRule.Ok` for the rule. -/
theorem limited_ok [Fintype H] (hN : N.Ok)
    {rest : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} (hrest : N.LaterOnly rest) {b : ℝ → ℝ}
    (hb : Continuous b) (b' : ℝ) {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} (hr : N.IsLevel r)
    (hm : N.IsLevel m) {after : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ}
    (hafter : N.LaterOnly after) : (N.rule (N.limitScore rest b b' r m after)).Ok where
  ne_nil s hs := Finset.toList_eq_nil.not.2 (hN.menu s hs.1 hs.2).ne_empty
  nodup s _ := Finset.nodup_toList _
  reads p p' hp hp' s hs hl h a ha := by
    have ha' : a ∈ N.base.menuAt s := Finset.mem_toList.1 ha
    show N.limitScore rest b b' r m after p s a = N.limitScore rest b b' r m after p' s a
    unfold limitScore
    rw [hrest p p' hp hp' s hs hl a ha', hafter p p' hp hp' s hs hl a ha', Q_congr hN hs hl ha',
      hr.now p p' hp hp' s hs hl h, hm.now p p' hp hp' s hs hl h]
  cont p hp s hs a ha := by
    have ha' : a ∈ N.base.menuAt s := Finset.mem_toList.1 ha
    have e : ∀ q ∈ lawsOn (N.base.menuAt s).toList,
        N.limitScore rest b b' r m after (Function.update p s q) s a =
          rest p s a - b (r (Function.update p s q) s) *
            max 0 (r (Function.update p s q) s - N.Q p s a) -
              b' * max 0 (after p s a - m (Function.update p s q) s) := fun q hq => by
      have hl : ∀ s', N.Moves s' → N.base.rank s' < N.base.rank s →
          Function.update p s q s' = p s' := fun s' h1 h2 => by
        rw [update_below p s q (p s) s' h1 h2, Function.update_eq_self]
      unfold limitScore
      rw [hrest _ p (hp.update hq) hp s hs hl a ha', hafter _ p (hp.update hq) hp s hs hl a ha',
        Q_congr hN hs hl ha']
    refine ContinuousOn.congr ?_ e
    have hc : Continuous fun x : ℝ => max 0 x := continuous_const.max continuous_id
    exact (continuousOn_const.sub ((hb.comp_continuousOn (hr.cont p hp s hs)).mul
      (hc.comp_continuousOn ((hr.cont p hp s hs).sub continuousOn_const)))).sub
        (continuousOn_const.mul (hc.comp_continuousOn
          (continuousOn_const.sub (hm.cont p hp s hs))))

/-- **Exactly one policy follows the rule with limits and is picked** by the greatest reference, and
then by the least cap: in every situation, among the choices that solve the rule there with the same
later choices. With `r = N.L` the robot compares with its own present level of long-term power, and
the policy that is picked has the greatest such level.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[DecidableEq (Sit ι St)]`: equality in `Sit ι St` can be decided
* `N`: the data (implicit)
* `[Finite Ar]`: finitely many actions of the robot; the states, the models and the chains of models
  may be infinitely many
* `[Fintype H]`: finitely many humans
* `hN`: the laws of the data
* `rest`, `hrest`: the rest of the score, which reads later choices only
* `b`, `b'`, `hb`: the weights of the penalties; the first one is a continuous function
* `r`, `m`, `hr`, `hm`: the reference and the cap; they are levels, for example `N.L` (`isLevel_L`)
* `after`, `hafter`: the second level after an action, which reads later choices only

The result is such a policy, and every other one agrees with it wherever the robot chooses. In
particular some policy follows the rule. -/
theorem limited_picked [Finite Ar] [Fintype H] (hN : N.Ok)
    {rest : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} (hrest : N.LaterOnly rest) {b : ℝ → ℝ}
    (hb : Continuous b) (b' : ℝ) {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} (hr : N.IsLevel r)
    (hm : N.IsLevel m) {after : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ}
    (hafter : N.LaterOnly after) :
    ∃ p, (N.rule (N.limitScore rest b b' r m after)).Picked [r, fun p s => -m p s] p ∧
      ∀ p', (N.rule (N.limitScore rest b b' r m after)).Picked [r, fun p s => -m p s] p' →
        ∀ s, N.Moves s → p' s = p s := by
  refine StepRule.picked_exactly_one (limited_ok hN hrest hb b' hr hm hafter) ?_ ?_ ?_
  · intro c hc p p' hp hp' s hs hl h
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hr.now p p' hp hp' s hs hl h
    · rw [List.mem_singleton.1 hc]
      exact congrArg Neg.neg (hm.now p p' hp hp' s hs hl h)
  · intro c hc p hp s hs
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hr.cont p hp s hs
    · rw [List.mem_singleton.1 hc]
      exact (hm.cont p hp s hs).neg
  · intro p p' hp hp' s hs hl h a ha
    have ha' : a ∈ N.base.menuAt s := Finset.mem_toList.1 ha
    have h1 : r p s = r p' s := h _ List.mem_cons_self
    have h2 : m p s = m p' s := neg_injective (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
    show N.limitScore rest b b' r m after p s a = N.limitScore rest b b' r m after p' s a
    unfold limitScore
    rw [hrest p p' hp hp' s hs hl a ha', hafter p p' hp hp' s hs hl a ha', Q_congr hN hs hl ha',
      h1, h2]

/-! ### The variant of the note's rule that counts how long an action lasts -/

/-- **The value of an action when its duration counts**: the level of the mean of `V_L` from the
start of the action, so that the power of all now counts while the action lasts.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the data
* `p`: the policy
* `s`: the situation
* `a`: the action

The result is a number: `metricQMove` in the hierarchy for the policy. -/
noncomputable def QMove [Fintype H] (N : OpenHier H A Ar ι St) (p : Sit ι St → Ar → ℝ)
    (s : Sit ι St) (a : Ar) : ℝ :=
  (N.under p).metricQMove N.par (fun h s => N.edgeV h (flat s)) (fun s => N.edgeVL (flat s))
    (lift s) a

omit [DecidableEq (Sit ι St)] in
/-- **The value of an action with its duration**, from the power of all now and `V_L` later.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `hN`: the laws of the data
* `p`: the policy
* `ix`, `up`: the state of the finest model with its name, and the chain above it
* `a`: the action

The result is an equation. -/
theorem QMove_eq [Fintype H] (hN : N.Ok) (p : Sit ι St → Ar → ℝ) (ix : Σ i, St i)
    (up : Sit ι St) (a : Ar) : N.QMove p (ix :: up) a = levelL N.par.η
      (Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
        (2 : ℝ) ^ (-(N.par.η * N.P p (ix :: up))) * stayExp N.par.ωr m.1 +
          expFactor N.par.ωr m.1 * N.VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)) := by
  refine congrArg (levelL N.par.η) (Meas.expect_congr fun m _ => ?_)
  refine congrArg (fun v => (2 : ℝ) ^ (-(N.par.η * N.P p (ix :: up))) * stayExp N.par.ωr m.1 +
    expFactor N.par.ωr m.1 * v) ?_
  exact ((N.under p).lowCount_settle (handLaw_under N.aimOf p hN.hand)
    (flowLaw_under N.aimOf p hN.act) _ _ _ _ _).symm

/-- **The variant of the note's rule that counts how long an action lasts**, as a rule that is
computed state by state.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the data

The result is a rule on the situations of the hierarchy. -/
noncomputable def moveRule [Fintype H] (N : OpenHier H A Ar ι St) : StepRule (Sit ι St) Ar :=
  N.rule fun p s a => Real.log 2 * (N.par.β * N.QMove p s a)

omit [DecidableEq (Sit ι St)] in
/-- The value of an action with its duration is determined by the power of all now and the later
choices.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `hN`: the laws of the data
* `p`, `p'`: two policies
* `s`, `hs`: a situation where the robot chooses
* `hl`: the policies agree in all later situations
* `hP`: they give the same power of all now
* `a`, `ha`: an action of the menu

The result is an equation. -/
theorem QMove_congr [Fintype H] (hN : N.Ok) {p p' : Sit ι St → Ar → ℝ} {s : Sit ι St}
    (hs : N.Moves s) (hl : ∀ s', N.Moves s' → N.base.rank s' < N.base.rank s → p s' = p' s')
    (hP : N.P p s = N.P p' s) {a : Ar} (ha : a ∈ N.base.menuAt s) :
    N.QMove p s a = N.QMove p' s a := by
  cases s with
  | nil => exact absurd ha (Finset.notMem_empty a)
  | cons ix up =>
    rw [QMove_eq hN, QMove_eq hN, hP]
    exact congrArg _ (Meas.expect_congr fun m hm => congrArg _ (congrArg _
      (VL_congr hN hl _ (hN.act ix.1 ix.2 up hs.1 hs.2 a ha m hm))))

/-- **The value of an action with its duration is continuous in the present choice.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[DecidableEq (Sit ι St)]`: equality in `Sit ι St` can be decided
* `N`: the data (implicit)
* `[Fintype H]`, `[Nonempty H]`: finitely many humans, at least one
* `hN`, `hS`: the laws and the signs of the data
* `p`, `hp`: the policy, which gives laws on the menus
* `s`, `hs`: a situation where the robot chooses
* `a`, `ha`: an action of the menu

The result is the continuity of the value on the laws on the menu. -/
theorem QMove_cont [Fintype H] [Nonempty H] (hN : N.Ok) (hS : N.Sound) {p : Sit ι St → Ar → ℝ}
    (hp : N.Laws p) {s : Sit ι St} (hs : N.Moves s) {a : Ar} (ha : a ∈ N.base.menuAt s) :
    ContinuousOn (fun q => N.QMove (Function.update p s q) s a)
      (lawsOn (N.base.menuAt s).toList) := by
  have hP := P_cont hN hS hp hs
  cases s with
  | nil => exact absurd hs.2 (by simp [atEdge])
  | cons ix up =>
    have hl : ∀ q, ∀ s', N.Moves s' → N.base.rank s' < N.base.rank (ix :: up) →
        Function.update p (ix :: up) q s' = p s' := fun q s' h1 h2 => by
      rw [update_below p _ q (p (ix :: up)) s' h1 h2, Function.update_eq_self]
    have e : (fun q => N.QMove (Function.update p (ix :: up) q) (ix :: up) a) = fun q =>
        levelL N.par.η (∑ m ∈ ((N.base.model ix.1).moveLawOf ix.2 a).support,
          (N.base.model ix.1).moveLawOf ix.2 a m *
            ((2 : ℝ) ^ (-(N.par.η * N.P (Function.update p (ix :: up) q) (ix :: up))) *
              stayExp N.par.ωr m.1 +
                expFactor N.par.ωr m.1 * N.VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up))) :=
        funext fun q => by
      rw [QMove_eq hN]
      refine congrArg _ (Finset.sum_congr rfl fun m hm => ?_)
      have h0 := VL_congr hN (hl q) ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)
        (hN.act ix.1 ix.2 up hs.1 hs.2 a ha m hm)
      show _ • _ = _
      simp only [smul_eq_mul, h0]
    rw [e]
    refine continuousOn_const.mul (ContinuousOn.div_const (ContinuousOn.log
      (continuousOn_finsetSum _ fun m _ => continuousOn_const.mul (ContinuousOn.add
        (ContinuousOn.mul (ContinuousOn.rpow continuousOn_const
          (continuousOn_const.mul hP).neg fun q _ => Or.inl two_ne_zero)
            continuousOn_const) continuousOn_const)) fun q hq => ?_) _)
    refine (WholeLow.expect_pos_on (hS.move ix.1 ix.2 hs.2 a ha) (f := fun m =>
      (2 : ℝ) ^ (-(N.par.η * N.P (Function.update p (ix :: up) q) (ix :: up))) *
        stayExp N.par.ωr m.1 + expFactor N.par.ωr m.1 *
          N.VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)) fun m hm => ?_).ne'
    exact add_pos_of_nonneg_of_pos (mul_nonneg (Real.rpow_nonneg zero_le_two _)
      (stayExp_nonneg hS.rate (hS.dur ix.1 ix.2 hs.2 a ha m hm)))
      (mul_pos (Real.exp_pos _) (VL_pos hN hS hp _))

/-- **Exactly one policy follows the variant that counts how long an action lasts, and is picked**
by the greatest power of all in every situation, among the choices that solve the rule there with
the same later choices. The variant reads the present choice, since the power of all now counts
while an action lasts, and it depends on what the robot does now.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[DecidableEq (Sit ι St)]`: equality in `Sit ι St` can be decided
* `N`: the data (implicit)
* `[Finite Ar]`: finitely many actions of the robot
* `[Fintype H]`, `[Nonempty H]`: finitely many humans, at least one
* `hN`, `hS`: the laws and the signs of the data

The result is such a policy, and every other one agrees with it wherever the robot chooses. In
particular some policy follows the rule. -/
theorem moveRule_picked [Finite Ar] [Fintype H] [Nonempty H] (hN : N.Ok) (hS : N.Sound) :
    ∃ p, N.moveRule.Picked [N.P] p ∧
      ∀ p', N.moveRule.Picked [N.P] p' → ∀ s, N.Moves s → p' s = p s := by
  have key : ∀ p p' : Sit ι St → Ar → ℝ, ∀ s, N.Moves s →
      (∀ s', N.Moves s' → N.base.rank s' < N.base.rank s → p s' = p' s') → N.P p s = N.P p' s →
        ∀ a ∈ (N.base.menuAt s).toList, N.moveRule.score p s a = N.moveRule.score p' s a :=
    fun p p' s hs hl hP a ha => congrArg (fun q => Real.log 2 * (N.par.β * q))
      (QMove_congr hN hs hl hP (Finset.mem_toList.1 ha))
  refine StepRule.picked_exactly_one (R := N.moveRule) ⟨fun s hs =>
    Finset.toList_eq_nil.not.2 (hN.menu s hs.1 hs.2).ne_empty, fun s _ => Finset.nodup_toList _,
    fun p p' hp hp' s hs hl h => key p p' s hs hl ((isLevel_P hN hS).now p p' hp hp' s hs hl h),
    fun p hp s hs a ha => ?_⟩ ?_ ?_ fun p p' _ _ s hs hl h => key p p' s hs hl
      (h _ List.mem_cons_self)
  · exact continuousOn_const.mul (continuousOn_const.mul
      (QMove_cont hN hS hp hs (Finset.mem_toList.1 ha)))
  · intro c hc p p' hp hp' s hs hl h
    rw [List.mem_singleton.1 hc]
    exact (isLevel_P hN hS).now p p' hp hp' s hs hl h
  · intro c hc p hp s hs
    rw [List.mem_singleton.1 hc]
    exact (isLevel_P hN hS).cont p hp s hs

end OpenHier

end SafeAgents
