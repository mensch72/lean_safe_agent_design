import Trial.Power.EndlessLimit
import Trial.Power.CompoundLow
import Trial.Power.WholeLowSat

/-!
# Trial: the steps of the two recursions on a hierarchy

* `Sound.cutCount_mono`: the count of a play that is cut later is not smaller, so there is a limit
  as the number of steps grows, possibly `∞`.
* `Sound.countKern_nonNeg`, `Sound.lowKern_subProb`: the kernels of the two recursions.
* `cutCount_eq_count`, `cutLow_eq_lowCount`: where every play ends, the values after more steps than
  the rank of the situation are the values of the metric for plays that end.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Filter Topology WholeLow Endless
open scoped ENNReal

variable {D H A Ar ι : Type} {St : ι → Type}

namespace Hierarchy

variable {Hy : Hierarchy ℝ D H A Ar ι St}

/-! ### Signs -/

/-- What a waypoint contributes to the count is not negative.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `hs`, `ht`, `hp`, `hd`: `Hy.Sound`; `∀ (w q : ℝ), 0 ≤ w → 0 ≤ q → 0 ≤ term w q`; `0 ≤ p₀`; `∀ (d :
  D), 0 ≤ disc d`
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound
* `term`: the term of a waypoint (implicit), with `ht`: it is not negative
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is not negative
* `disc`: the discount factor of a time (implicit), with `hd`: it is not negative
* `h`: the player
* `i`, `x`: the model and its state
* `y`: the waypoint

The result is the inequality. -/
theorem Sound.wayTerm_nonneg (hs : Hy.Sound) {term : ℝ → ℝ → ℝ}
    (ht : ∀ w q, 0 ≤ w → 0 ≤ q → 0 ≤ term w q) {p₀ : ℝ} (hp : 0 ≤ p₀) {disc : D → ℝ}
    (hd : ∀ d, 0 ≤ disc d) (h : H) (i : ι) (x : St i) (y : Option A × St i) :
    0 ≤ (Hy.model i).wayTerm term p₀ disc h x y := by
  refine ht _ _ (div_nonneg ?_ hp) (Meas.expect_nonneg ((hs.model i).aim_sub h x y).1
    fun d _ => hd d)
  refine mul_nonneg ?_ ((hs.model i).stateW_pos y.2).le
  cases y.1 with
  | none => exact zero_le_one
  | some a => exact ((hs.model i).actW_pos h a).le

/-- The weights of the recursion for the count are not negative.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `hs`, `ht`, `hp`, `hd`: `Hy.Sound`; `∀ (w q : ℝ), 0 ≤ w → 0 ≤ q → 0 ≤ term w q`; `0 ≤ p₀`; `∀ (d :
  D), 0 ≤ disc d`
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound
* `term`: the term of a waypoint (implicit), with `ht`: it is not negative
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is not negative
* `disc`: the discount factor of a time (implicit), with `hd`: it is not negative
* `h`, `s`: the player and the situation

The result is the statement. -/
theorem Sound.countKern_nonNeg (hs : Hy.Sound) {term : ℝ → ℝ → ℝ}
    (ht : ∀ w q, 0 ≤ w → 0 ≤ q → 0 ≤ term w q) {p₀ : ℝ} (hp : 0 ≤ p₀) {disc : D → ℝ}
    (hd : ∀ d, 0 ≤ disc d) (h : H) (s : Sit ι St) :
    Meas.NonNeg (Hy.countKern term p₀ disc h s) := by
  cases hμ : Hy.hand s with
  | some μ =>
    have hk : Hy.countKern term p₀ disc h s = μ := by simp [countKern, hμ]
    rw [hk]
    exact (hs.hand_prob hμ).1
  | none =>
    have hk : Hy.countKern term p₀ disc h s = Hy.moveKern term p₀ disc h s := by
      simp [countKern, hμ]
    rw [hk]
    rcases s with _ | ⟨⟨i, x⟩, up⟩
    · exact le_rfl
    · rw [moveKern_cons]
      split_ifs
      · exact le_rfl
      · exact Finset.sum_nonneg fun y _ =>
          smul_nonneg (hs.wayTerm_nonneg ht hp hd h i x y) (Meas.isProb_pure _).1

/-- The weights of the recursion for long-term power are not negative and add up to at most 1.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `hs`, `hd`, `hd1`: `Hy.Sound`; `∀ (d : D), 0 ≤ disc d`; `∀ (d : D), disc d ≤ 1`
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound
* `disc`: the discount factor of a time (implicit), with `hd`, `hd1`: it lies between 0 and 1
* `s`: the situation

The result is the statement. -/
theorem Sound.lowKern_subProb (hs : Hy.Sound) {disc : D → ℝ} (hd : ∀ d, 0 ≤ disc d)
    (hd1 : ∀ d, disc d ≤ 1) (s : Sit ι St) : Meas.IsSubProb (Hy.lowKern disc s) := by
  cases hμ : Hy.hand s with
  | some μ =>
    have hk : Hy.lowKern disc s = μ := by simp [lowKern, hμ]
    rw [hk]
    exact ⟨(hs.hand_prob hμ).1, (hs.hand_prob hμ).2.le⟩
  | none =>
    have hk : Hy.lowKern disc s = Hy.flowKern disc s := by simp [lowKern, hμ]
    have h0 : Meas.IsSubProb (0 : Meas ℝ (Sit ι St)) := ⟨le_rfl, by simp [Meas.mass]⟩
    rw [hk]
    rcases s with _ | ⟨⟨i, x⟩, up⟩
    · exact h0
    · rw [flowKern_cons]
      split_ifs with h
      · exact h0
      · have hp := (hs.model i).move_prob x (Bool.eq_false_iff.2 h)
        refine Meas.IsSubProb.bind ⟨hp.1, hp.2.le⟩ fun m _ =>
          ⟨smul_nonneg (hd m.1) (Meas.isProb_pure _).1, ?_⟩
        rw [Meas.mass_eq_expect, Meas.expect_smul, Meas.expect_pure, smul_eq_mul, mul_one]
        exact hd1 m.1

/-- What a step adds to the count is not negative.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `hV`: `∀ (s : Sit ι St), 1 ≤ Vbar s`
* `Hy`: the hierarchy (implicit)
* `Vbar`: the counts of the player at the edge (implicit), with `hV`: they are at least 1
* `s`: the situation

The result is the inequality. -/
theorem countConst_nonneg {Vbar : Sit ι St → ℝ} (hV : ∀ s, 1 ≤ Vbar s) (s : Sit ι St) :
    0 ≤ Hy.countConst Vbar s := by
  unfold countConst
  split_ifs
  exacts [le_rfl, zero_le_one.trans (hV s), zero_le_one]

/-- From the count 1 on, a step does not go below 1.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `hs`, `ht`, `hp`, `hd`: `Hy.Sound`; `∀ (w q : ℝ), 0 ≤ w → 0 ≤ q → 0 ≤ term w q`; `0 ≤ p₀`; `∀ (d :
  D), 0 ≤ disc d`
* `hV`: `∀ (s : Sit ι St), 1 ≤ Vbar s`
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound
* `term`: the term of a waypoint (implicit), with `ht`: it is not negative
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is not negative
* `disc`: the discount factor of a time (implicit), with `hd`: it is not negative
* `Vbar`: the counts of the player at the edge (implicit), with `hV`: they are at least 1
* `h`, `s`: the player and the situation

The result is the inequality. -/
theorem Sound.one_le_countStep (hs : Hy.Sound) {term : ℝ → ℝ → ℝ}
    (ht : ∀ w q, 0 ≤ w → 0 ≤ q → 0 ≤ term w q) {p₀ : ℝ} (hp : 0 ≤ p₀) {disc : D → ℝ}
    (hd : ∀ d, 0 ≤ disc d) {Vbar : Sit ι St → ℝ} (hV : ∀ s, 1 ≤ Vbar s) (h : H) (s : Sit ι St) :
    1 ≤ Hy.countStep term p₀ disc Vbar h (fun _ => 1) s := by
  cases hμ : Hy.hand s with
  | some μ =>
    rw [countStep_hand _ _ _ _ _ _ _ hμ, ← Meas.mass_eq_expect, (hs.hand_prob hμ).2]
  | none =>
    have hk := Meas.expect_nonneg (hs.countKern_nonNeg ht hp hd h s) (f := fun _ => (1 : ℝ))
      fun _ _ => zero_le_one
    have hc : 1 ≤ Hy.countConst Vbar s := by
      unfold countConst
      simp only [hμ, Option.isSome_none, Bool.false_eq_true, ite_false]
      split_ifs
      exacts [hV s, le_rfl]
    exact le_add_of_le_of_nonneg hc hk

/-- **A play that is cut later has no smaller count.**

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `hs`, `ht`, `hp`, `hd`: `Hy.Sound`; `∀ (w q : ℝ), 0 ≤ w → 0 ≤ q → 0 ≤ term w q`; `0 ≤ p₀`; `∀ (d :
  D), 0 ≤ disc d`
* `hV`: `∀ (s : Sit ι St), 1 ≤ Vbar s`
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound
* `term`: the term of a waypoint (implicit), with `ht`: it is not negative
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is not negative
* `disc`: the discount factor of a time (implicit), with `hd`: it is not negative
* `Vbar`: the counts of the player at the edge (implicit), with `hV`: they are at least 1
* `h`, `s`: the player and the situation

The result is that the count grows with the number of steps. -/
theorem Sound.cutCount_mono (hs : Hy.Sound) {term : ℝ → ℝ → ℝ}
    (ht : ∀ w q, 0 ≤ w → 0 ≤ q → 0 ≤ term w q) {p₀ : ℝ} (hp : 0 ≤ p₀) {disc : D → ℝ}
    (hd : ∀ d, 0 ≤ disc d) {Vbar : Sit ι St → ℝ} (hV : ∀ s, 1 ≤ Vbar s) (h : H) (s : Sit ι St) :
    Monotone fun n => Hy.cutCount term p₀ disc Vbar h n s :=
  iter_mono (hs.countKern_nonNeg ht hp hd h) (fun _ _ => rfl)
    (fun s => hs.one_le_countStep ht hp hd hV h s) s

/-- The count of a cut play is at least 1.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `hs`, `ht`, `hp`, `hd`: `Hy.Sound`; `∀ (w q : ℝ), 0 ≤ w → 0 ≤ q → 0 ≤ term w q`; `0 ≤ p₀`; `∀ (d :
  D), 0 ≤ disc d`
* `hV`: `∀ (s : Sit ι St), 1 ≤ Vbar s`
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound
* `term`: the term of a waypoint (implicit), with `ht`: it is not negative
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is not negative
* `disc`: the discount factor of a time (implicit), with `hd`: it is not negative
* `Vbar`: the counts of the player at the edge (implicit), with `hV`: they are at least 1
* `h`: the player
* `n`, `s`: the number of steps and the situation

The result is the inequality. -/
theorem Sound.one_le_cutCount (hs : Hy.Sound) {term : ℝ → ℝ → ℝ}
    (ht : ∀ w q, 0 ≤ w → 0 ≤ q → 0 ≤ term w q) {p₀ : ℝ} (hp : 0 ≤ p₀) {disc : D → ℝ}
    (hd : ∀ d, 0 ≤ disc d) {Vbar : Sit ι St → ℝ} (hV : ∀ s, 1 ≤ Vbar s) (h : H) (n : ℕ)
    (s : Sit ι St) : 1 ≤ Hy.cutCount term p₀ disc Vbar h n s :=
  hs.cutCount_mono ht hp hd hV h s (Nat.zero_le n)

/-! ### Where every play ends -/

/-- **Where every play ends, the cut does not matter in the end**: after more steps than the rank of
the situation the count is that of the hierarchy.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `n`: the durations of moves, the players, the players' actions,
  the robot's actions, the names of the models, the states of each model, the number of steps after
  which the play is cut
* `s`: the situation
* `Hy`: the hierarchy (implicit)
* `hh`, `hw`: hand-overs and moves aimed at a waypoint lower the rank
* `term`: the term of a waypoint, a function of its volume and its capability
* `p₀`: the yardstick of volumes
* `disc`: the discount factor of a time
* `Vbar`: the counts at the edge
* `h`: the player

The result is the equation for every number of steps above the rank. -/
theorem cutCount_eq_count (hh : Hy.HandLaw) (hw : Hy.WayLaw) (term : ℝ → ℝ → ℝ) (p₀ : ℝ)
    (disc : D → ℝ) (Vbar : H → Sit ι St → ℝ) (h : H) : ∀ (n : ℕ) (s : Sit ι St), Hy.rank s < n →
      Hy.cutCount term p₀ disc (Vbar h) h n s = Hy.count term p₀ disc Vbar h s := by
  intro n
  induction n with
  | zero => exact fun s hs => absurd hs (Nat.not_lt_zero _)
  | succ n ih =>
    intro s hs
    rw [Hy.count_eq hh hw term p₀ disc Vbar h s]
    refine congrArg (_ + ·) (Meas.expect_congr fun s' hs' => ih s' ?_)
    exact lt_of_lt_of_le (Hy.countKern_rankDecreasing hh hw term p₀ disc h s s' hs')
      (Nat.lt_succ_iff.1 hs)

/-- **The same for the count of powerlessness.**

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `n`: the durations of moves, the players, the players' actions,
  the robot's actions, the names of the models, the states of each model, the number of steps after
  which the play is cut
* `s`: the situation
* `Hy`: the hierarchy (implicit)
* `hh`, `hf`: hand-overs and moves at which nobody aims lower the rank
* `low`: the lack of power now
* `tw`, `disc`: the weight of the present and the discount factor
* `VLbar`, `b`: the values at the edge and at the cut

The result is the equation for every number of steps above the rank. -/
theorem cutLow_eq_lowCount (hh : Hy.HandLaw) (hf : Hy.FlowLaw) (low : Sit ι St → ℝ)
    (tw disc : D → ℝ) (VLbar : Sit ι St → ℝ) (b : ℝ) : ∀ (n : ℕ) (s : Sit ι St), Hy.rank s < n →
      Hy.cutLow (fun _ => low) tw disc VLbar b n s = Hy.lowCount low tw disc VLbar s := by
  intro n
  induction n with
  | zero => exact fun s hs => absurd hs (Nat.not_lt_zero _)
  | succ n ih =>
    intro s hs
    have e : Hy.lowCount low tw disc VLbar s = Hy.lowConst low tw VLbar s +
        Meas.expect (Hy.lowKern disc s) (Hy.lowCount low tw disc VLbar) :=
      linSolve_eq (Hy.lowKern_rankDecreasing hh hf disc) _ s
    rw [e]
    refine congrArg (_ + ·) (Meas.expect_congr fun s' hs' => ih s' ?_)
    exact lt_of_lt_of_le (Hy.lowKern_rankDecreasing hh hf disc s s' hs') (Nat.lt_succ_iff.1 hs)

end Hierarchy

end SafeAgents
