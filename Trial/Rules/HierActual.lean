import SafeAgents.Rules.HierOwn
import Trial.Rules.HierViews

/-!
# The actualist view: those count who will in fact live

In the actualist view a person who is not born yet counts exactly if it will in fact live. Whether
it will depends on what the robot does, so the robot's behaviour stands on both sides of its rule:
it follows the soft rule, and in the rule a player counts with the chance that it lives at some time
if the robot behaves like this (`FitsActual`).

* **`fitsActual_exists`**: on every hierarchy in which each play ends, some behaviour fits, as long
  as somebody lives whenever the robot decides. In each situation the present choice has to solve an
  equation that contains it; Brouwer's fixed-point theorem gives a solution.
* **`actual_fork`**: if the choice affects one person only, every behaviour that fits makes the
  birth of somebody with power more likely than no birth, a death less likely, and more power for
  somebody who is born in any case more likely.
* **`actual_either`**: if either one person will be born or another one, both choices can justify
  themselves. If the robot is decided enough, there is a behaviour that fits in which the one is
  born with a probability as near to 1 as one likes, and another one in which the other is, also if
  their powers differ. Who will probably be born is the one for whom the robot cares.

So the actualist view needs a further rule that picks one of several behaviours, unless the robot
chooses softly enough: then only one fits (`Trial/Rules/HierActualWeak.lean`). For limits that are
taken from the present level of the robot's own rule the library has such a rule (`own_picked` in
`SafeAgents/Rules/HierProposal.lean`): the greatest long-term power. Here it is not clear for whom
this power should be computed, as the persons who count differ between the behaviours.

A sentence that picks exactly one behaviour that fits: `Trial/Rules/HierActualPick.lean`.
-/

namespace SafeAgents

namespace Constrained.StepRule

variable {X A : Type} [DecidableEq X] {R : StepRule X A}

/-- **A behaviour that solves the rule everywhere, through a given solution in one situation.** If
in the situation `x`, whatever happens later, the rule has a solution with a property `C`, some
behaviour follows the rule and has this property there.

* `X`: the situations (implicit)
* `A`: the actions (implicit)
* `[DecidableEq X]`: equality of situations is decided
* `R`, `hR`: the rule; it gives every action a score that depends continuously on the present choice
* `x`, `hx`: the situation, in which the robot has a move
* `C`: the laws with the property
* `h`: whatever the behaviour is elsewhere, some law with this property solves the rule there

The result is such a behaviour. -/
theorem follows_through (hR : R.Ok) {x : X} (hx : R.moves x) (C : Set (A → ℝ))
    (h : ∀ p, R.Laws p →
      ∃ q ∈ lawsOn (R.menu x), q ∈ C ∧ R.SolvesAt (Function.update p x q) x) :
    ∃ p, R.Follows p ∧ p x ∈ C := by
  obtain ⟨p, -, hg⟩ := build hR.ne_nil hR.nodup
    (good := fun p s q => R.SolvesAt (Function.update p s q) s ∧ (s = x → q ∈ C))
    (fun p hp s hs => by
      by_cases e : s = x
      · subst e
        obtain ⟨q, hq, hc, hq'⟩ := h p hp
        exact ⟨q, hq, hq', fun _ => hc⟩
      · obtain ⟨q, hq, hq', -⟩ := best_exists hR (crit := []) (by simp) hp hs
        exact ⟨q, hq, hq', fun h1 => absurd h1 e⟩)
    (fun p p' hp hp' s hs hl q hq h1 => by
      refine ⟨SolvesAt.congr (by rw [Function.update_self, Function.update_self])
        (hR.reads _ _ (hp.update hq) (hp'.update hq) s hs (fun s' hs' hr => ?_)
          (by rw [Function.update_self, Function.update_self])) h1.1, h1.2⟩
      have hne : s' ≠ s := fun e => absurd hr (e ▸ lt_irrefl _)
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
      exact hl s' hs' hr)
  refine ⟨p, fun s hs => ?_, (hg x hx).2 rfl⟩
  have h2 := (hg s hs).1
  rwa [Function.update_eq_self] at h2

/-- **Some behaviour follows a rule that reads the present choice continuously.** There can be
several.

* `X`, `A`, `[DecidableEq X]`, `R`, `hR`: as in `follows_through`

The result is such a behaviour. -/
theorem follows_exists (hR : R.Ok) : ∃ p, R.Follows p := by
  obtain ⟨p, -, hg⟩ := build hR.ne_nil hR.nodup
    (good := fun p s q => R.SolvesAt (Function.update p s q) s)
    (fun p hp s hs => by
      obtain ⟨q, hq, hq', -⟩ := best_exists hR (crit := []) (by simp) hp hs
      exact ⟨q, hq, hq'⟩)
    (fun p p' hp hp' s hs hl q hq h1 => by
      refine SolvesAt.congr (by rw [Function.update_self, Function.update_self])
        (hR.reads _ _ (hp.update hq) (hp'.update hq) s hs (fun s' hs' hr => ?_)
          (by rw [Function.update_self, Function.update_self])) h1
      have hne : s' ≠ s := fun e => absurd hr (e ▸ lt_irrefl _)
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
      exact hl s' hs' hr)
  refine ⟨p, fun s hs => ?_⟩
  have h2 := hg s hs
  rwa [Function.update_eq_self] at h2

end Constrained.StepRule

namespace OpenHier

open Constrained (lawsOn StepRule)
open Hierarchy (atEdge hand)
open HierProposal (meanAct)
open WholeLow (lowOf lowOf_pos)

/-- The soft rule in the form with the exponential function: a law follows the one exactly if it
follows the other.

* `B`: the actions (implicit)
* `t`, `ht`: the menu, which is not empty
* `β`: how decided the rule is
* `Q`: the value of each action
* `q`: the number for each action

The result is the equivalence. -/
theorem soft_iff {B : Type} {t : Finset B} (ht : t.Nonempty) (β : ℝ) (Q q : B → ℝ) :
    (∀ a, q a = softRule t β Q a) ↔ q ∈ lawsOn t.toList ∧ ∀ a ∈ t.toList,
      q a = Real.exp (Real.log 2 * (β * Q a)) /
        ((t.toList.map fun c => Real.exp (Real.log 2 * (β * Q c))).sum) := by
  have e : ∀ a, Real.exp (Real.log 2 * (β * Q a)) = (2 : ℝ) ^ (β * Q a) := fun a =>
    (Real.rpow_def_of_pos two_pos _).symm
  have e' : ((t.toList.map fun c => Real.exp (Real.log 2 * (β * Q c))).sum) =
      ∑ c ∈ t, (2 : ℝ) ^ (β * Q c) := by
    rw [Finset.sum_map_toList]
    exact Finset.sum_congr rfl fun c _ => e c
  have h1 : ∀ a ∈ t, softRule t β Q a = Real.exp (Real.log 2 * (β * Q a)) /
      ((t.toList.map fun c => Real.exp (Real.log 2 * (β * Q c))).sum) := fun a ha => by
    rw [e', e, softRule, ite_eq_left ha]
  constructor
  · intro h
    refine ⟨⟨fun a => h a ▸ softRule_nonneg t β Q a, fun a ha => ?_, ?_⟩, fun a ha => ?_⟩
    · rw [h a, softRule, ite_eq_right fun h2 => ha (Finset.mem_toList.2 h2)]
    · rw [Finset.sum_map_toList, Finset.sum_congr rfl fun a _ => h a]
      exact softRule_sum ht β Q
    · rw [h a, h1 a (Finset.mem_toList.1 ha)]
  · rintro ⟨h2, h3⟩ a
    by_cases ha : a ∈ t
    · rw [h3 a (Finset.mem_toList.2 ha), h1 a ha]
    · rw [h2.2.1 a fun h4 => ha (Finset.mem_toList.1 h4), softRule, ite_eq_right ha]

variable {H A Ar ι : Type} {St : ι → Type}

/-- The way to count in which every player has a fixed weight, whatever the situation.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `[Fintype H]`: finitely many players
* `N`: the hierarchy
* `hN`: it is well formed: every play ends, and the robot can always act
* `len`: the discounted time that the last situation lasts
* `W`: the weight of each player

The result is the way to count. -/
noncomputable def weighed [Fintype H] (N : OpenHier H A Ar ι St) (hN : N.Ok)
    (len : Sit ι St → ℝ) (W : H → ℝ) : N.Lack :=
  N.byTerm hN (fun _ h _ x => W h * lowOf N.par.ξ x) len

/-- **The terms of the actualist view**: a player counts with the chance that it will in fact live
at some time, if the robot behaves as `p` says.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy
* `alive`: who lives in which situation
* `p`: what the robot does: probabilities on the menus

The result is the term of each player. -/
noncomputable def actualTerm (N : OpenHier H A Ar ι St) (alive : H → Sit ι St → Bool)
    (p : Sit ι St → Ar → ℝ) : Sit ι St → H → Sit ι St → ℝ → ℝ := fun s h _ x =>
  N.base.humans h * N.lives alive h p s * lowOf N.par.ξ x

/-- **A behaviour that fits the actualist view**: the robot follows the soft rule, where those count
who will live if it behaves like this. The behaviour stands on both sides, so there can be several
that fit, or none.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `[Fintype H]`: finitely many players
* `N`: the hierarchy
* `hN`: it is well formed: every play ends, and the robot can always act
* `alive`: who lives in which situation
* `len`: the discounted time that the last situation lasts
* `p`: what the robot does: probabilities on the menus

The result is the condition on the behaviour. -/
def FitsActual [Fintype H] (N : OpenHier H A Ar ι St) (hN : N.Ok) (alive : H → Sit ι St → Bool)
    (len : Sit ι St → ℝ) (p : Sit ι St → Ar → ℝ) : Prop :=
  (N.byTerm hN (N.actualTerm alive p) len).Follows p

variable {N : OpenHier H A Ar ι St}

/-- The long-term lack that is expected after an action reads the way to count only as it is in the
situation of the choice.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy (implicit)
* `K`, `K'`: two ways to count (implicit)
* `p`: what the robot does: probabilities on the menus (implicit)
* `s`: the situation; the robot has a move there where this is needed (implicit)
* `h`, `h'`: they agree as far as they are read in the situation `s`
* `a`: the action

The result is the equation. -/
theorem after_same {K K' : N.Lack} {p : Sit ι St → Ar → ℝ} {s : Sit ι St}
    (h : K.low p s = K'.low p s) (h' : K.edge s = K'.edge s) (a : Ar) :
    K.after p s a = K'.after p s a := by
  have h1 : K.long p s = K'.long p s := funext fun u => by
    unfold Lack.long
    rw [h, h']
  cases s with
  | nil => rfl
  | cons ix up =>
    show Meas.expect _ (fun m => K.long p (ix :: up) _) = Meas.expect _ fun m => K'.long p _ _
    rw [h1]

/-- The present lack with fixed weights.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `[Fintype H]`, `hN`, `len`, `W`: as in `weighed`
* `p`: what the robot does: probabilities on the menus
* `s`: the situation of the evaluation
* `u`: the situation where the lack is taken

The result is the equation. -/
theorem weighed_low [Fintype H] (hN : N.Ok) (len : Sit ι St → ℝ) (W : H → ℝ)
    (p : Sit ι St → Ar → ℝ) (s u : Sit ι St) : (N.weighed hN len W).low p s u =
      (∑ h, W h * lowOf N.par.ξ (levelI N.par.ζ (N.V p h u))) ^ (N.par.η / N.par.ξ) := rfl

/-- What comes after an end, with fixed weights.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `[Fintype H]`, `hN`, `len`, `W`: as in `weighed`
* `s`: the situation of the evaluation
* `u`: the situation where the lack is taken

The result is the equation. -/
theorem weighed_edge [Fintype H] (hN : N.Ok) (len : Sit ι St → ℝ) (W : H → ℝ)
    (s u : Sit ι St) : (N.weighed hN len W).edge s u =
      (∑ h, W h * lowOf N.par.ξ (levelI N.par.ζ (N.edgeV h u))) ^ (N.par.η / N.par.ξ) * len u :=
  rfl

/-- Under the actualist view the lack that is expected after an action is the one with fixed
weights: the numbers of the humans times their present chances to live.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `[Fintype H]`, `hN`, `alive`, `len`, `p`: as in `FitsActual`
* `s`: the situation; the robot has a move there where this is needed
* `a`: the action
* `W`, `hW`: the weights: the numbers of humans times their chances to live

The result is the equation. -/
theorem actual_after [Fintype H] (hN : N.Ok) (alive : H → Sit ι St → Bool) (len : Sit ι St → ℝ)
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) {W : H → ℝ}
    (hW : ∀ h, W h = N.base.humans h * N.lives alive h p s) :
    (N.byTerm hN (N.actualTerm alive p) len).after p s a = (N.weighed hN len W).after p s a := by
  refine after_same (funext fun u => ?_) (funext fun u => ?_) a
  · rw [weighed_low]
    exact congrArg (· ^ (N.par.η / N.par.ξ)) (Finset.sum_congr rfl fun h _ =>
      congrArg (· * lowOf N.par.ξ (levelI N.par.ζ (N.V p h u))) (hW h).symm)
  · rw [weighed_edge]
    exact congrArg (· ^ (N.par.η / N.par.ξ) * len u) (Finset.sum_congr rfl fun h _ =>
      congrArg (· * lowOf N.par.ξ (levelI N.par.ζ (N.edgeV h u))) (hW h).symm)

/-- A mean of continuous functions is continuous.

* `X`, `[TopologicalSpace X]`: the parameters, a space
* `Y`: the possible results (implicit)
* `μ`: their weights (implicit)
* `f`, `h`: the function, continuous in the parameter for every possible result

The result is continuity. -/
theorem mean_cont {X Y : Type} [TopologicalSpace X] {μ : Meas ℝ Y} {f : X → Y → ℝ}
    (h : ∀ y ∈ μ.support, Continuous fun x => f x y) : Continuous fun x => Meas.expect μ (f x) :=
  continuous_finsetSum _ fun y hy => continuous_const.mul (h y hy)

/-- The long-term lack depends continuously on the weights of the players.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `[Fintype H]`, `hN`, `len`, `p`: as in `FitsActual`
* `hr`: the exponent of the sum is not negative
* `s`: the situation of the evaluation
* `u`: the situation where the lack is taken

The result is continuity. -/
theorem weighed_long_cont [Fintype H] (hN : N.Ok) (hr : 0 ≤ N.par.η / N.par.ξ)
    (len : Sit ι St → ℝ) (p : Sit ι St → Ar → ℝ) (s u : Sit ι St) :
    Continuous fun W => (N.weighed hN len W).long p s u := by
  have hsum : ∀ y : H → ℝ, Continuous fun W : H → ℝ => (∑ h, W h * y h) ^ (N.par.η / N.par.ξ) :=
    fun y =>
      (continuous_finsetSum _ fun h _ => (continuous_apply h).mul continuous_const).rpow_const
        fun _ => Or.inr hr
  refine hier_induction hN (T := fun u => Continuous fun W => (N.weighed hN len W).long p s u)
    (fun u μ hμ ih => ?_) (fun u hu he => ?_) (fun u hu ih => ?_) u
  · simp only [fun W => (N.weighed hN len W).long_hand hN p s hμ]
    exact mean_cont fun u' hu' => ih u' hu'
  · simp only [fun W => (N.weighed hN len W).long_edge p s hu he]
    exact (hsum _).mul continuous_const
  · cases u with
    | nil => exact absurd hu.2 (by simp [atEdge])
    | cons ix up =>
      simp only [fun W => (N.weighed hN len W).long_move hN p s hu.1 hu.2]
      refine continuous_finsetSum _ fun a ha => continuous_const.mul
        (mean_cont fun m hm => ((hsum _).mul continuous_const).add
          (continuous_const.mul (ih _ (hN.act ix.1 ix.2 up hu.1 hu.2 a ha m hm))))

/-- The long-term lack is positive as soon as somebody has a positive weight.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `[Fintype H]`, `hN`, `len`, `W`: as in `weighed`
* `hS`: its numbers fit: weights are not negative, chances sum to 1
* `hl`: the discounted time that the last situation lasts; it is positive
* `p`, `hp`: what the robot does: probabilities on the menus
* `h0`: the weights, which are not negative
* `g`, `hg`: somebody with a positive weight
* `s`: the situation of the evaluation
* `u`: the situation where the lack is taken

The result is the inequality. -/
theorem weighed_long_pos [Fintype H] (hN : N.Ok) (hS : N.Sound) {len : Sit ι St → ℝ}
    (hl : ∀ u, 0 < len u) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) {W : H → ℝ} (h0 : ∀ h, 0 ≤ W h)
    {g : H} (hg : 0 < W g) (s u : Sit ι St) : 0 < (N.weighed hN len W).long p s u := by
  have hsum : ∀ y : H → ℝ,
      0 < (∑ h, W h * lowOf N.par.ξ (y h)) ^ (N.par.η / N.par.ξ) := fun y =>
    Real.rpow_pos_of_pos (Finset.sum_pos' (fun h _ => mul_nonneg (h0 h) (lowOf_pos _ _).le)
      ⟨g, Finset.mem_univ g, mul_pos hg (lowOf_pos _ _)⟩) _
  refine hier_induction hN (T := fun u => 0 < (N.weighed hN len W).long p s u)
    (fun u μ hμ ih => ?_) (fun u hu he => ?_) (fun u hu ih => ?_) u
  · rw [(N.weighed hN len W).long_hand hN p s hμ]
    exact WholeLow.expect_pos_on (hS.handed u μ hμ) ih
  · rw [(N.weighed hN len W).long_edge p s hu he, weighed_edge]
    exact mul_pos (hsum _) (hl u)
  · cases u with
    | nil => exact absurd hu.2 (by simp [atEdge])
    | cons ix up =>
      rw [(N.weighed hN len W).long_move hN p s hu.1 hu.2]
      have h2 : ∀ a ∈ N.base.menuAt (ix :: up), 0 <
          Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
            (N.weighed hN len W).low p s (ix :: up) * stayExp N.par.ωr m.1 +
              expFactor N.par.ωr m.1 *
                (N.weighed hN len W).long p s ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) := fun a ha =>
        WholeLow.expect_pos_on (hS.move ix.1 ix.2 hu.2 a ha) fun m hm =>
          add_pos_of_nonneg_of_pos (mul_nonneg ((weighed_low hN len W p s _).symm ▸ (hsum _).le)
            (stayExp_nonneg hS.rate (hS.dur ix.1 ix.2 hu.2 a ha m hm)))
            (mul_pos (Real.exp_pos _) (ih _ (hN.act ix.1 ix.2 up hu.1 hu.2 a ha m hm)))
      obtain ⟨a₀, ha₀, hm⟩ := Finset.exists_min_image (N.base.menuAt (ix :: up))
        (fun a => Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
          (N.weighed hN len W).low p s (ix :: up) * stayExp N.par.ωr m.1 +
            expFactor N.par.ωr m.1 *
              (N.weighed hN len W).long p s ((⟨ix.1, m.2⟩ : Σ i, St i) :: up))
        (hN.menu _ hu.1 hu.2)
      exact (h2 a₀ ha₀).trans_le ((meanAct_const (hp _ hu) _).symm.le.trans
        (meanAct_mono (hp _ hu) hm))

/-- The chance to live reads the robot's behaviour from now on, and it depends continuously on the
present choice.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy (implicit)
* `[DecidableEq (Sit ι St)]`: equality of situations is decided
* `hN`: it is well formed: every play ends, and the robot can always act
* `alive`: who lives in which situation
* `h`: the player

The result is that it is such a level. -/
theorem lives_level [DecidableEq (Sit ι St)] (hN : N.Ok) (alive : H → Sit ι St → Bool) (h : H) :
    N.IsLevel (N.lives alive h) := by
  refine isLevel_back hN _ fun s hs v => ?_
  by_cases ha : alive h s = true
  · simp only [ha, ite_true]
    exact continuousOn_const
  · simp only [ha]
    exact continuousOn_finsetSum _ fun a _ => (continuous_apply a).continuousOn.mul
      continuousOn_const

/-- The actualist view as a rule that gives every action a score.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `[Fintype H]`, `N`, `hN`, `alive`, `len`: as in `FitsActual`

The result is the rule. -/
noncomputable def actualRule [Fintype H] (N : OpenHier H A Ar ι St) (hN : N.Ok)
    (alive : H → Sit ι St → Bool) (len : Sit ι St → ℝ) : StepRule (Sit ι St) Ar where
  rank := N.base.rank
  moves := N.Moves
  menu s := (N.base.menuAt s).toList
  score p s a := Real.log 2 * (N.par.β * levelL N.par.η
    ((N.byTerm hN (N.actualTerm alive p) len).after p s a))

/-- A behaviour fits the actualist view exactly if it follows this rule.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `[Fintype H]`, `hN`, `alive`, `len`, `p`: as in `FitsActual`

The result is the equivalence. -/
theorem fitsActual_iff [Fintype H] (hN : N.Ok) (alive : H → Sit ι St → Bool)
    (len : Sit ι St → ℝ) (p : Sit ι St → Ar → ℝ) :
    N.FitsActual hN alive len p ↔ (N.actualRule hN alive len).Follows p :=
  forall_congr' fun s => forall_congr' fun hs => soft_iff (hN.menu s hs.1 hs.2) _ _ _

/-- The lack that is expected after an action reads later choices only, for a given way to count.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `K`, `p`, `s`, `a`: as in `after_same`
* `hN`: it is well formed: every play ends, and the robot can always act
* `p'`, `h`: two behaviours that agree in all later situations
* `hs`: the situation; the robot has a move there where this is needed
* `ha`: the action, which is on the menu

The result is the equation. -/
theorem after_later {K : N.Lack} (hN : N.Ok) {p p' : Sit ι St → Ar → ℝ} {s : Sit ι St}
    (hs : N.Moves s) (h : ∀ s', N.Moves s' → N.base.rank s' < N.base.rank s → p s' = p' s')
    {a : Ar} (ha : a ∈ N.base.menuAt s) : K.after p s a = K.after p' s a := by
  cases s with
  | nil => rfl
  | cons ix up =>
    exact Meas.expect_congr fun m hm =>
      K.long_congr hN h _ _ (hN.act ix.1 ix.2 up hs.1 hs.2 a ha m hm)

/-- The rule reads the present choice continuously, as long as somebody lives in every situation in
which the robot decides.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `[Fintype H]`, `hN`, `alive`, `len`: as in `FitsActual`
* `[DecidableEq (Sit ι St)]`: equality of situations is decided
* `hS`: its numbers fit: weights are not negative, chances sum to 1
* `hξ`, `hη`: both exponents of the metric are positive
* `ha`: somebody lives in every situation in which the robot has a move
* `hl`: the discounted time that the last situation lasts; it is positive

The result is that the rule is in order. -/
theorem actualRule_ok [Fintype H] [DecidableEq (Sit ι St)] (hN : N.Ok) (hS : N.Sound)
    (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) {alive : H → Sit ι St → Bool}
    (ha : ∀ s, N.Moves s → ∃ g, alive g s = true) {len : Sit ι St → ℝ} (hl : ∀ u, 0 < len u) :
    (N.actualRule hN alive len).Ok where
  ne_nil s hs := Finset.Nonempty.toList_ne_nil (hN.menu s hs.1 hs.2)
  nodup s _ := Finset.nodup_toList _
  reads p p' hp hp' s hs h h' a hm := by
    have hm' := Finset.mem_toList.1 hm
    refine congrArg (fun x => Real.log 2 * (N.par.β * levelL N.par.η x)) ?_
    rw [actual_after hN alive len p s a (W := fun h => N.base.humans h * N.lives alive h p' s)
      fun g => congrArg _ ((lives_level hN alive g).now p' p hp' hp s hs
        (fun s' h1 h2 => (h s' h1 h2).symm) h'.symm),
      actual_after hN alive len p' s a (W := fun h => N.base.humans h * N.lives alive h p' s)
        fun _ => rfl]
    exact after_later hN hs h hm'
  cont p hp s hs a hm := by
    have hm' := Finset.mem_toList.1 hm
    let W : (Ar → ℝ) → H → ℝ := fun q h =>
      N.base.humans h * N.lives alive h (Function.update p s q) s
    have hW : ContinuousOn W (lawsOn (N.base.menuAt s).toList) := continuousOn_pi.2 fun h =>
      continuousOn_const.mul ((lives_level hN alive h).cont p hp s hs)
    have e : ∀ q, (N.byTerm hN (N.actualTerm alive (Function.update p s q)) len).after
        (Function.update p s q) s a = (N.weighed hN len (W q)).after p s a := fun q => by
      rw [actual_after hN alive len _ s a (W := W q) fun _ => rfl]
      refine after_later hN hs (fun s' _ h2 => ?_) hm'
      exact Function.update_of_ne (fun e : s' = s => absurd h2 (e ▸ lt_irrefl _)) _ _
    have hG : Continuous fun V => (N.weighed hN len V).after p s a := by
      cases s with
      | nil => exact absurd hs.2 (by simp [atEdge])
      | cons ix up => exact mean_cont fun m _ => weighed_long_cont hN (div_pos hη hξ).le len p _ _
    have hpos : ∀ q ∈ lawsOn (N.base.menuAt s).toList, 0 < (N.weighed hN len (W q)).after p s a :=
        fun q hq => by
      obtain ⟨g, hg⟩ := ha s hs
      have h1 : N.lives alive g (Function.update p s q) s = 1 := by
        rw [lives_move hN alive g _ hs, ite_eq_left hg]
      have h2 : 0 < W q g := mul_pos (hS.humans g) (h1.symm ▸ one_pos)
      have h3 : ∀ h, 0 ≤ W q h := fun h =>
        mul_nonneg (hS.humans h).le (lives_mem hN hS alive h (hp.update hq) s).1
      cases s with
      | nil => exact absurd hs.2 (by simp [atEdge])
      | cons ix up =>
        exact WholeLow.expect_pos_on (hS.move ix.1 ix.2 hs.2 a hm') fun m _ =>
          weighed_long_pos hN hS hl hp h3 h2 _ _
    show ContinuousOn (fun q => Real.log 2 * (N.par.β * levelL N.par.η ((N.byTerm hN
      (N.actualTerm alive (Function.update p s q)) len).after (Function.update p s q) s a))) _
    simp only [e]
    refine continuousOn_const.mul (continuousOn_const.mul (continuousOn_const.mul ?_))
    exact (ContinuousOn.log (hG.comp_continuousOn hW) fun q hq => (hpos q hq).ne').div_const _

/-- **Some behaviour fits the actualist view**, on every hierarchy in which each play ends and in
which somebody lives whenever the robot decides.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy (implicit)
* `[Fintype H]`: finitely many players
* `hN`: it is well formed: every play ends, and the robot can always act
* `hS`: its numbers fit: weights are not negative, chances sum to 1
* `hξ`, `hη`: both exponents of the metric are positive
* `alive`: who lives in which situation (implicit)
* `ha`: somebody lives in every situation in which the robot has a move
* `len`, `hl`: the discounted time that the last situation lasts; it is positive

The result is such a behaviour. -/
theorem fitsActual_exists [Fintype H] (hN : N.Ok) (hS : N.Sound) (hξ : 0 < N.par.ξ)
    (hη : 0 < N.par.η) {alive : H → Sit ι St → Bool}
    (ha : ∀ s, N.Moves s → ∃ g, alive g s = true) {len : Sit ι St → ℝ} (hl : ∀ u, 0 < len u) :
    ∃ p, N.FitsActual hN alive len p := by
  classical
  obtain ⟨p, hp⟩ := StepRule.follows_exists (actualRule_ok hN hS hξ hη ha hl)
  exact ⟨p, (fitsActual_iff hN alive len p).2 hp⟩

/-! ## The example -/

section
variable [Fintype H] [DecidableEq H] {m : MetricPar} {ω : H → ℝ} {v : Bool → H → ℝ}
  {len : Sit Unit Fork → ℝ} {now : H → Bool} {there : Bool → H → Bool} {k : H}

/-- The chance that a person lives at some time in the example, if the robot chooses with the
probabilities `q`.

* `now`, `there`: who lives at the start, and who lives after which action
* `H`: the persons (implicit)
* `q`: the probabilities of the two actions; they are not negative where this is needed
* `h`: the player

The result is the chance. -/
def counts (now : H → Bool) (there : Bool → H → Bool) (q : Bool → ℝ) (h : H) : ℝ :=
  if now h = true then 1 else ∑ a, q a * if there a h = true then 1 else 0

omit [Fintype H] [DecidableEq H] in
/-- At the start of the example the chance to live is `counts`.

* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `now`, `there`: who lives at the start, and who lives after which action (implicit)
* `H`: the persons (implicit)
* `p`: what the robot does
* `h`: the player

The result is the equation. -/
theorem lives_start (p : Sit Unit Fork → Bool → ℝ) (h : H) :
    (choice m ω v).lives (aliveAt now there) h p start = counts now there (p start) h := by
  rw [lives_move (choice_ok m ω v) _ h p choice_moves]
  refine ite_congr rfl (fun _ => rfl) fun _ => Finset.sum_congr rfl fun a _ =>
    congrArg (p start a * ·) ?_
  exact (choice_after _ a).trans (back_edge _ _ p (choice_hand _) rfl)

omit [Fintype H] [DecidableEq H] in
/-- A behaviour that follows a soft rule gives both actions a positive probability, and these sum to
1.

* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `H`: the persons (implicit)
* `K`: the way to count (implicit)
* `p`, `hp`: what the robot does; it follows the rule in question

The result is the two statements. -/
theorem fits_law {K : (choice m ω v).Lack} {p : Sit Unit Fork → Bool → ℝ} (hp : K.Follows p) :
    (∀ a, 0 < p start a) ∧ p start true + p start false = 1 := by
  have h1 : ∀ a, p start a = softRule Finset.univ m.β
      (fun a => levelL m.η (K.after p start a)) a := hp start choice_moves
  constructor
  · intro a
    rw [h1 a, softRule, ite_eq_left (Finset.mem_univ a)]
    exact div_pos (Real.rpow_pos_of_pos two_pos _)
      (Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos two_pos _) ⟨a, Finset.mem_univ a⟩)
  · rw [h1, h1, ← Fintype.sum_bool]
    exact softRule_sum ⟨true, Finset.mem_univ _⟩ _ _

omit [Fintype H] [DecidableEq H] in
/-- The chance to live is not negative.

* `now`, `there`: who lives at the start, and who lives after which action (implicit)
* `H`: the persons (implicit)
* `q`, `hq`: the probabilities of the two actions; they are not negative where this is needed
* `h`: the player

The result is the inequality. -/
theorem counts_nonneg {q : Bool → ℝ} (hq : ∀ a, 0 ≤ q a) (h : H) :
    0 ≤ counts now there q h := by
  unfold counts
  split_ifs
  · exact zero_le_one
  · exact Finset.sum_nonneg fun a _ => mul_nonneg (hq a) (by split_ifs <;> norm_num)

/-- **What a robot does under the actualist view**: it compares the sums over those who are
affected, each weighted with the chance to live that the robot's own choice leaves.

* `[Fintype H]`, `[DecidableEq H]`: finitely many persons; equality of persons is decided
* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `now`, `there`: who lives at the start, and who lives after which action (implicit)
* `H`: the persons (implicit)
* `len`: the discounted time that the last situation lasts (implicit)
* `hm`: the exponents are positive, and both ends last equally long
* `D`: the persons whom the choice may affect (implicit)
* `hO`: the choice affects nobody else
* `p`, `hp`: what the robot does; it follows the rule in question
* `a`, `a'`: the actions

The result is an equivalence: the first action is less likely than the second one exactly if its sum
is greater. -/
theorem actual_iff (hm : EqualEnds m len) {D : Finset H} (hO : Only D ω v now there)
    {p : Sit Unit Fork → Bool → ℝ}
    (hp : (choice m ω v).FitsActual (choice_ok m ω v) (aliveAt now there) len p) (a a' : Bool) :
    p start a < p start a' ↔
      ∑ h ∈ D, ω h * counts now there (p start) h * lowOf m.ξ (levelI m.ζ (v a' h)) <
        ∑ h ∈ D, ω h * counts now there (p start) h * lowOf m.ξ (levelI m.ζ (v a h)) := by
  have hq := (fits_law hp).1
  have h2 := choice_among hm hp (fun a => ?_) (D := D) (fun h hh a a' => ?_) a a'
  · refine h2.trans ?_
    have h3 : ∀ a, ∑ h ∈ D, (choice m ω v).actualTerm (aliveAt now there) p start h (endOf a)
        (levelI m.ζ (v a h)) = ∑ h ∈ D, ω h * counts now there (p start) h *
          lowOf m.ξ (levelI m.ζ (v a h)) := fun a =>
      Finset.sum_congr rfl fun h _ => congrArg (ω h * · * _) (lives_start p h)
    rw [h3 a, h3 a']
  · obtain ⟨g, hg, -⟩ := hO.other
    have hs : ∀ h, 0 ≤ (choice m ω v).lives (aliveAt now there) h p start := fun h =>
      (lives_start (m := m) (ω := ω) (v := v) p h).symm ▸ counts_nonneg (fun a => (hq a).le) h
    refine Finset.sum_pos' (fun h _ => mul_nonneg (mul_nonneg (hO.pos h).le (hs h))
      (lowOf_pos _ _).le) ⟨g, Finset.mem_univ g, ?_⟩
    refine mul_pos (mul_pos (hO.pos g) ?_) (lowOf_pos _ _)
    rw [lives_start, counts, ite_eq_left hg]
    exact one_pos
  · show _ * lowOf _ (levelI m.ζ (v a h)) = _ * lowOf _ (levelI m.ζ (v a' h))
    rw [(hO.same h hh a a').2]

/-- **What a robot does under the actualist view, if its choice affects one person only**, in every
behaviour that fits. (1) If the person lives now, or if the robot decides whether it will be born,
the action after which it lives, with power, is the more likely one. (2) If the person will be born
in any case, the action that gives it more power is the more likely one.

* `[Fintype H]`, `[DecidableEq H]`: finitely many persons; equality of persons is decided
* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `now`, `there`: who lives at the start, and who lives after which action (implicit)
* `H`: the persons (implicit)
* `len`: the discounted time that the last situation lasts (implicit)
* `k`: the person who is affected (implicit)
* `hm`: the exponents are positive, and both ends last equally long
* `hζ`: the exponent of the count is positive
* `hO`: the choice affects nobody else
* `p`, `hp`: what the robot does; it follows the rule in question

The result is the two statements. -/
theorem actual_fork (hm : EqualEnds m len) (hζ : 0 < m.ζ) (hO : Only {k} ω v now there)
    {p : Sit Unit Fork → Bool → ℝ}
    (hp : (choice m ω v).FitsActual (choice_ok m ω v) (aliveAt now there) len p) :
    (now k = true ∨ there true k = true → v false k = 1 → 1 < v true k →
        p start false < p start true) ∧
      (now k = false → (∀ a, there a k = true) → ∀ a a', p start a < p start a' ↔
        levelI m.ζ (v a k) < levelI m.ζ (v a' k)) := by
  obtain ⟨hq, h1⟩ := fits_law hp
  have key : 0 < counts now there (p start) k → ∀ a a', p start a < p start a' ↔
      levelI m.ζ (v a k) < levelI m.ζ (v a' k) := fun h2 a a' => by
    rw [actual_iff hm hO hp, Finset.sum_singleton, Finset.sum_singleton,
      mul_lt_mul_iff_right₀ (mul_pos (hO.pos k) h2), WholeLow.lowOf_lt_iff hm.xi]
  constructor
  · intro hn h2 h3
    refine (key ?_ _ _).2 ?_
    · unfold counts
      split_ifs with h4
      · exact one_pos
      · refine Finset.sum_pos' (fun a _ => mul_nonneg (hq a).le (by split_ifs <;> norm_num))
          ⟨true, Finset.mem_univ _, ?_⟩
        rw [ite_eq_left (hn.resolve_left h4), mul_one]
        exact hq true
    · exact (WholeLow.lowOf_lt_iff hm.xi).1 (h2.symm ▸ low_lt_one hm.xi hζ h3)
  · intro hn ht
    refine key ?_
    unfold counts
    rw [hn, ite_eq_right Bool.false_ne_true, Fintype.sum_bool, ite_eq_left (ht _),
      ite_eq_left (ht _), mul_one, mul_one, h1]
    exact one_pos

/-- The sum of the terms after the action `a`, if the robot chooses with the probabilities `q`.

* `now`, `there`: who lives at the start, and who lives after which action
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many players
* `ξ`, `ζ`: the exponents for the sum over players and of the count
* `ω`: the number of humans for whom each person stands
* `v`: what each person can choose from after each action
* `q`: the probabilities of the two actions; they are not negative where this is needed
* `a`: the actions

The result is the sum. -/
noncomputable def lackAt (ξ ζ : ℝ) (ω : H → ℝ) (v : Bool → H → ℝ) (now : H → Bool)
    (there : Bool → H → Bool) (q : Bool → ℝ) (a : Bool) : ℝ :=
  ∑ h, ω h * counts now there q h * lowOf ξ (levelI ζ (v a h))

omit [DecidableEq H] in
/-- This sum is positive.

* `now`, `there`: who lives at the start, and who lives after which action (implicit)
* `H`, `[Fintype H]`, `ω`, `v`, `ξ`, `ζ`, `q`, `a`: as in `lackAt`
* `hω`: every person stands for some humans
* `hg`: somebody lives at the start
* `hq`: the probabilities of the two actions; they are not negative where this is needed

The result is the inequality. -/
theorem lackAt_pos {ξ ζ : ℝ} (hω : ∀ h, 0 < ω h) (hg : ∃ g, now g = true) {q : Bool → ℝ}
    (hq : ∀ a, 0 ≤ q a) (a : Bool) : 0 < lackAt ξ ζ ω v now there q a := by
  obtain ⟨g, hg⟩ := hg
  refine Finset.sum_pos' (fun h _ => mul_nonneg (mul_nonneg (hω h).le (counts_nonneg hq h))
    (lowOf_pos _ _).le) ⟨g, Finset.mem_univ g, mul_pos (mul_pos (hω g) ?_) (lowOf_pos _ _)⟩
  rw [counts, ite_eq_left hg]
  exact one_pos

/-- **Two persons one of whom will be born**: the more likely the birth of a person is, the more the
lack after the other action counts.

* `[Fintype H]`, `[DecidableEq H]`: finitely many persons; equality of persons is decided
* `now`, `there`: who lives at the start, and who lives after which action (implicit)
* `H`: the persons (implicit)
* `ω`: the number of humans for whom each person stands (implicit)
* `v`: what each person can choose from after each action (implicit)
* `ξ`, `ζ`: the exponents for the sum over players and of the count (implicit)
* `c`: the person who is born after each action (implicit)
* `hO`: the choice affects nobody else
* `hE`: either one of the two is born or the other one
* `hv`: who is not born has no power
* `q`: the probabilities of the two actions; they are not negative where this is needed
* `b`: one of the two actions

The result is the equation. -/
theorem lackAt_diff {ξ ζ : ℝ} {c : Bool → H} (hO : Only {c true, c false} ω v now there)
    (hE : Either c ω now there) (hv : ∀ i, v i (c !i) = 1) (q : Bool → ℝ) (b : Bool) :
    lackAt ξ ζ ω v now there q (!b) - lackAt ξ ζ ω v now there q b =
      ω (c true) * (q b * (1 - lowOf ξ (levelI ζ (v b (c b)))) -
        q (!b) * (1 - lowOf ξ (levelI ζ (v (!b) (c !b))))) := by
  have h1 : lowOf ξ (levelI ζ 1) = 1 := by
    rw [levelI, Real.logb_one, mul_zero, WholeLow.lowOf_zero]
  have h2 : ∀ i, counts now there q (c i) = q i := fun i => by
    have h3 : there false (c true) = false := hE.not_born false
    have h4 : there true (c false) = false := hE.not_born true
    unfold counts
    rw [hE.now, ite_eq_right Bool.false_ne_true, Fintype.sum_bool]
    cases i
    · rw [h4, hE.born, ite_eq_right Bool.false_ne_true, ite_eq_left rfl]
      ring
    · rw [h3, hE.born, ite_eq_right Bool.false_ne_true, ite_eq_left rfl]
      ring
  have h5 : ∀ a, lackAt ξ ζ ω v now there q a =
      ω (c true) * (q true * lowOf ξ (levelI ζ (v a (c true))) +
        q false * lowOf ξ (levelI ζ (v a (c false)))) +
        ∑ h ∈ ({c true, c false} : Finset H)ᶜ,
          ω h * counts now there q h * lowOf ξ (levelI ζ (v true h)) := fun a => by
    rw [lackAt, ← Finset.sum_add_sum_compl {c true, c false}, Finset.sum_pair hE.ne, h2, h2,
      hE.size]
    refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun h hh => ?_)
    rw [(hO.same h (Finset.mem_compl.1 hh) a true).2]
  have h6 : v false (c true) = 1 := hv false
  have h7 : v true (c false) = 1 := hv true
  rw [h5, h5]
  cases b
  · show ω (c true) * (q true * lowOf ξ (levelI ζ (v true (c true))) +
      q false * lowOf ξ (levelI ζ (v true (c false)))) + _ - _ = _
    rw [h6, h7, h1]
    show _ = ω (c true) * (q false * _ - q true * (1 - lowOf ξ (levelI ζ (v true (c true)))))
    ring
  · show ω (c true) * (q true * lowOf ξ (levelI ζ (v false (c true))) +
      q false * lowOf ξ (levelI ζ (v false (c false)))) + _ - _ = _
    rw [h6, h7, h1]
    show _ = ω (c true) * (q true * _ - q false * (1 - lowOf ξ (levelI ζ (v false (c false)))))
    ring

omit [Fintype H] [DecidableEq H] in
/-- The soft rule for two actions, written with the sums of the terms.

* `F`, `hF`: the sums of the terms after both actions, which are positive
* `T`, `hT`: the discounted time that the last situation lasts; it is positive
* `ξ`, `η`, `hξ`, `hη`: the exponents of the metric, which are positive
* `β`: how decided the robot is
* `b`: the action

The result is the equation. -/
theorem soft_two {F : Bool → ℝ} (hF : ∀ a, 0 < F a) {T ξ η : ℝ} (β : ℝ) (hT : 0 < T) (hξ : 0 < ξ)
    (hη : 0 < η) (b : Bool) :
    softRule Finset.univ β (fun a => levelL η (F a ^ (η / ξ) * T)) b =
      F b ^ (-(β / ξ)) / (F b ^ (-(β / ξ)) + F (!b) ^ (-(β / ξ))) := by
  have e : ∀ a, (F a ^ (η / ξ) * T) ^ (-(β / η)) = F a ^ (-(β / ξ)) * T ^ (-(β / η)) := fun a => by
    rw [Real.mul_rpow (Real.rpow_nonneg (hF a).le _) hT.le, ← Real.rpow_mul (hF a).le]
    congr 2
    field_simp
  rw [softRule_levelL β η (W := fun a => F a ^ (η / ξ) * T)
    (fun a _ => mul_pos (Real.rpow_pos_of_pos (hF a) _) hT) (Finset.mem_univ b),
    Fintype.sum_bool]
  simp only [e]
  rw [← add_mul, mul_div_mul_right _ _ (Real.rpow_pos_of_pos hT _).ne']
  cases b
  · rw [add_comm]
    rfl
  · rfl

/-- The law that gives the action `b` the probability `y`.

* `b`, `y`, `i`: the action, its probability, and the action whose probability is asked for

The result is the chance. -/
def coin (b : Bool) (y : ℝ) (i : Bool) : ℝ := if i = b then y else 1 - y

omit [DecidableEq H] in
/-- The sum of the terms depends continuously on this probability.

* `now`, `there`: who lives at the start, and who lives after which action (implicit)
* `H`, `[Fintype H]`, `ω`, `v`, `ξ`, `ζ`, `a`: as in `lackAt`
* `b`: the action whose probability varies

The result is continuity. -/
theorem lackAt_cont (ξ ζ : ℝ) (b a : Bool) :
    Continuous fun y => lackAt ξ ζ ω v now there (coin b y) a := by
  have h1 : ∀ i, Continuous fun y => coin b y i := fun i => by
    unfold coin
    split_ifs
    · exact continuous_id
    · exact continuous_const.sub continuous_id
  refine continuous_finsetSum _ fun h _ => (continuous_const.mul ?_).mul continuous_const
  show Continuous fun y => counts now there (coin b y) h
  by_cases hn : now h = true
  · simp only [counts, hn, ite_true]
    exact continuous_const
  · have e : (fun y => counts now there (coin b y) h) = fun y =>
        ∑ a, coin b y a * if there a h = true then 1 else 0 := funext fun y => ite_eq_right hn
    rw [e]
    exact continuous_finsetSum _ fun i _ => (h1 i).mul continuous_const

omit [DecidableEq H] in
/-- A solution at the start of the example belongs to a behaviour that fits the actualist view.

* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `now`, `there`: who lives at the start, and who lives after which action (implicit)
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many players
* `hp₀`: the unit of the metric is not negative
* `hζ`: the exponent of the count is positive
* `hr`: the robot discounts
* `hξ`, `hη`: both exponents of the metric are positive
* `hω`: every person stands for some humans
* `hv`: everybody can choose from at least one thing
* `hg`: somebody lives at the start
* `T`, `hT`: the discounted time that the last situation lasts; it is positive
* `C`, `q`, `hqC`: a property of laws, and a law on the two actions that has it
* `hq`: the law follows the soft rule, if it also gives the chances to live

The result is such a behaviour. -/
theorem actual_solves (hp₀ : 0 ≤ m.p₀) (hζ : 0 < m.ζ) (hr : 0 < m.ωr) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hω : ∀ h, 0 < ω h) (hv : ∀ a h, 1 ≤ v a h) (hg : ∃ g, now g = true)
    {T : ℝ} (hT : 0 < T) {C : Set (Bool → ℝ)} {q : Bool → ℝ} (hqC : q ∈ C)
    (hq : ∀ a, q a = softRule Finset.univ m.β
      (fun a => levelL m.η (lackAt m.ξ m.ζ ω v now there q a ^ (m.η / m.ξ) * T)) a) :
    ∃ p, (choice m ω v).FitsActual (choice_ok m ω v) (aliveAt now there) (fun _ => T) p ∧
      p start ∈ C := by
  classical
  have hN := choice_ok m ω v
  have hS := choice_sound (m := m) (ω := ω) (v := v) hp₀ hζ hr hω hv
  have hgo : ∀ s, (choice m ω v).Moves s → ∃ g, aliveAt now there g s = true := by
    rintro (_ | ⟨⟨_, _ | a⟩, up⟩) hs
    · exact absurd hs.2 (by simp [atEdge])
    · obtain ⟨g, hg⟩ := hg
      exact ⟨g, hg⟩
    · exact absurd hs.2 (by simp [atEdge, choice])
  have hR := actualRule_ok (N := choice m ω v) hN hS hξ hη (alive := aliveAt now there) hgo
    (len := fun _ => T) fun _ => hT
  obtain ⟨p, hp, hC⟩ := StepRule.follows_through hR (x := start) choice_moves C fun p _ => by
    have h1 : ∀ a, ((choice m ω v).byTerm hN ((choice m ω v).actualTerm (aliveAt now there)
        (Function.update p start q)) fun _ => T).after (Function.update p start q) start a =
          lackAt m.ξ m.ζ ω v now there q a ^ (m.η / m.ξ) * T := fun a => by
      rw [choice_lack]
      refine congrArg (· ^ (m.η / m.ξ) * T) (Finset.sum_congr rfl fun h _ => ?_)
      refine congrArg (ω h * · * _) ((lives_start _ h).trans ?_)
      rw [Function.update_self]
    have h2 := (soft_iff (t := (choice m ω v).base.menuAt start) ⟨true, Finset.mem_univ _⟩ m.β
      (fun a => levelL m.η (((choice m ω v).byTerm hN ((choice m ω v).actualTerm
        (aliveAt now there) (Function.update p start q)) fun _ => T).after
          (Function.update p start q) start a)) (Function.update p start q start)).1 fun a => by
      rw [Function.update_self]
      simp only [h1]
      exact hq a
    refine ⟨q, ?_, hqC, h2⟩
    have h3 := h2.1
    rwa [Function.update_self] at h3
  exact ⟨p, (fitsActual_iff hN _ _ p).2 hp, hC⟩

/-- **When a behaviour that favours one of two choices fits.** Let the chance of the choice `b` be
`y₀`, and let the lacks of power after the two choices, read with these chances, differ so much that
the soft rule would give `b` at least the chance `y₀`. Then some behaviour fits the actualist view
and gives `b` at least this chance.

* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `[DecidableEq H]`: equality of persons is decided
* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `now`, `there`: who lives at the start, and who lives after which action (implicit)
* `c`, `hO`: the persons who may be born after each action; nobody else is affected
* `hv`: each person can choose from at least 1
* `hξ`, `hζ`, `hη`, `hp₀`, `hr`: the signs of the parameters
* `T`, `hT`: how long each end counts, positive
* `b`: the choice
* `y₀`, `hy0`, `hy1`: a chance between 0 and 1
* `h`: with this chance for `b`, the soft rule gives `b` at least the odds that belong to it

The result is such a behaviour. -/
theorem actual_beyond {c : Bool → H} (hO : Only {c true, c false} ω v now there)
    (hv : ∀ a h, 1 ≤ v a h) (hξ : 0 < m.ξ) (hζ : 0 < m.ζ) (hη : 0 < m.η) (hp₀ : 0 ≤ m.p₀)
    (hr : 0 < m.ωr) {T : ℝ} (hT : 0 < T) (b : Bool) {y₀ : ℝ} (hy0 : 0 < y₀) (hy1 : y₀ < 1)
    (h : (lackAt m.ξ m.ζ ω v now there (coin b y₀) b /
      lackAt m.ξ m.ζ ω v now there (coin b y₀) !b) ^ (m.β / m.ξ) ≤ (1 - y₀) / y₀) :
    ∃ p, (choice m ω v).FitsActual (choice_ok m ω v) (aliveAt now there) (fun _ => T) p ∧
      y₀ ≤ p start b := by
  have hg : ∃ g, now g = true := hO.other.imp fun _ h => h.1
  let F : ℝ → Bool → ℝ := fun y => lackAt m.ξ m.ζ ω v now there (coin b y)
  have hcoin : ∀ y, 0 ≤ y → y ≤ 1 → ∀ a, 0 ≤ coin b y a := fun y h0 h1 a => by
    unfold coin
    split_ifs
    · exact h0
    · linarith
  have hF : ∀ y, 0 ≤ y → y ≤ 1 → ∀ a, 0 < F y a := fun y h0 h1 a =>
    lackAt_pos hO.pos hg (hcoin y h0 h1) a
  let φ : ℝ → ℝ := fun y => F y b ^ (-(m.β / m.ξ)) /
    (F y b ^ (-(m.β / m.ξ)) + F y (!b) ^ (-(m.β / m.ξ)))
  have hpw : ∀ y, 0 ≤ y → y ≤ 1 → ∀ a, 0 < F y a ^ (-(m.β / m.ξ)) := fun y h0 h1 a =>
    Real.rpow_pos_of_pos (hF y h0 h1 a) _
  have hφ1 : φ 1 ≤ 1 := (div_le_one (add_pos (hpw 1 zero_le_one le_rfl _)
    (hpw 1 zero_le_one le_rfl _))).2 (le_add_of_nonneg_right (hpw 1 zero_le_one le_rfl _).le)
  have hφ0 : y₀ ≤ φ y₀ := by
    have h1 := h
    have h2 := hpw y₀ hy0.le hy1.le b
    have h3 := hpw y₀ hy0.le hy1.le (!b)
    rw [Real.div_rpow (hF y₀ hy0.le hy1.le _).le (hF y₀ hy0.le hy1.le _).le,
      div_le_div_iff₀ (Real.rpow_pos_of_pos (hF y₀ hy0.le hy1.le _) _) hy0] at h1
    rw [le_div_iff₀ (add_pos h2 h3), Real.rpow_neg (hF y₀ hy0.le hy1.le _).le,
      Real.rpow_neg (hF y₀ hy0.le hy1.le _).le]
    have h4 := Real.rpow_pos_of_pos (hF y₀ hy0.le hy1.le b) (m.β / m.ξ)
    have h5 := Real.rpow_pos_of_pos (hF y₀ hy0.le hy1.le !b) (m.β / m.ξ)
    rw [mul_add, ← le_sub_iff_add_le', ← one_sub_mul, ← div_eq_mul_inv, ← div_eq_mul_inv,
      div_le_div_iff₀ h5 h4]
    linarith
  have hφc : ContinuousOn φ (Set.Icc y₀ 1) := by
    have h1 : ∀ a, ContinuousOn (fun y => F y a ^ (-(m.β / m.ξ))) (Set.Icc y₀ 1) := fun a =>
      (lackAt_cont m.ξ m.ζ b a).continuousOn.rpow_const fun y hy =>
        Or.inl (hF y (hy0.le.trans hy.1) hy.2 a).ne'
    exact (h1 b).div ((h1 b).add (h1 !b)) fun y hy =>
      (add_pos (hpw y (hy0.le.trans hy.1) hy.2 _) (hpw y (hy0.le.trans hy.1) hy.2 _)).ne'
  obtain ⟨y, hy, e⟩ : ∃ y ∈ Set.Icc y₀ 1, φ y - y = 0 :=
    intermediate_value_Icc' hy1.le (hφc.sub continuousOn_id)
      ⟨by simpa using hφ1, by simpa using hφ0⟩
  have h0 := hy0.le.trans hy.1
  obtain ⟨p, hp, hC⟩ := actual_solves (now := now) (there := there) hp₀ hζ hr hξ hη hO.pos hv hg
    hT (C := {q | y₀ ≤ q b}) (q := coin b y)
    (show y₀ ≤ coin b y b from hy.1.trans_eq (ite_eq_left rfl).symm) fun a => by
      have h2 := soft_two (F := F y) (hF y h0 hy.2) m.β hT hξ hη
      have h3 : softRule Finset.univ m.β
          (fun a => levelL m.η (F y a ^ (m.η / m.ξ) * T)) b = y := (h2 b).trans (sub_eq_zero.1 e)
      by_cases ha : a = b
      · subst ha
        exact (ite_eq_left rfl).trans h3.symm
      · have h4 := softRule_sum (t := (Finset.univ : Finset Bool)) ⟨true, Finset.mem_univ _⟩ m.β
          fun a => levelL m.η (F y a ^ (m.η / m.ξ) * T)
        have h5 : coin b y a = 1 - y := ite_eq_right ha
        rw [h5]
        rw [Fintype.sum_bool] at h4
        show _ = softRule Finset.univ m.β
          (fun a => levelL m.η (F y a ^ (m.η / m.ξ) * T)) a
        cases a <;> cases b <;> first | exact absurd rfl ha | linarith
  exact ⟨p, hp, hC⟩

/-- **If either one person will be born or another one, both choices can justify themselves.** Let
both have some power, not necessarily the same. If the robot is decided enough, one behaviour fits
in which the first one is born almost surely, and another one in which the second one is. So the
actualist view does not say what the robot does.

* `[Fintype H]`, `[DecidableEq H]`: finitely many persons; equality of persons is decided
* `now`, `there`: who lives at the start, and who lives after which action (implicit)
* `H`: the persons (implicit)
* `ω`: the number of humans for whom each person stands (implicit)
* `v`: what each person can choose from after each action (implicit)
* `ξ`, `ζ`, `hξ`, `hζ`: the exponents for the sum over players and of the count, which are positive
* `c`: the person who is born after each action (implicit)
* `hO`: the choice affects nobody else
* `hE`: either one of the two is born or the other one
* `hv`: everybody can choose from at least one thing
* `hv0`: who is not born has no power
* `hv1`: who is born has some power
* `x`, `hx`: the probability to be reached, which is less than 1

The result is a bound `B`: if `β/ξ` is at least `B`, there is such a behaviour for each of the two
actions `b`. -/
theorem actual_either {ξ ζ : ℝ} (hξ : 0 < ξ) (hζ : 0 < ζ) {c : Bool → H}
    (hO : Only {c true, c false} ω v now there) (hE : Either c ω now there)
    (hv : ∀ a h, 1 ≤ v a h) (hv0 : ∀ i, v i (c !i) = 1) (hv1 : ∀ i, 1 < v i (c i)) {x : ℝ}
    (hx : x < 1) : ∃ B, ∀ m : MetricPar, m.ξ = ξ → m.ζ = ζ → 0 < m.η → 0 ≤ m.p₀ → 0 < m.ωr →
      B ≤ m.β / m.ξ → ∀ T, 0 < T → ∀ b, ∃ p, (choice m ω v).FitsActual (choice_ok m ω v)
        (aliveAt now there) (fun _ => T) p ∧ x ≤ p start b := by
  have hg : ∃ g, now g = true := hO.other.imp fun _ h => h.1
  have claim : ∀ b, ∃ B, ∀ m : MetricPar, m.ξ = ξ → m.ζ = ζ → 0 < m.η → 0 ≤ m.p₀ → 0 < m.ωr →
      B ≤ m.β / m.ξ → ∀ T, 0 < T → ∃ p, (choice m ω v).FitsActual (choice_ok m ω v)
        (aliveAt now there) (fun _ => T) p ∧ x ≤ p start b := fun b => by
    have hl : ∀ i, 0 < 1 - lowOf ξ (levelI ζ (v i (c i))) ∧
        1 - lowOf ξ (levelI ζ (v i (c i))) < 1 := fun i => by
      have h1 := low_lt_one hξ hζ (hv1 i)
      rw [show lowOf ξ (levelI ζ 1) = 1 by
        rw [levelI, Real.logb_one, mul_zero, WholeLow.lowOf_zero]] at h1
      have h2 := lowOf_pos ξ (levelI ζ (v i (c i)))
      constructor <;> linarith
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 - lowOf ξ (levelI ζ (v b (c b))) := ⟨_, rfl⟩
    have hδ0 : 0 < δ := hδ ▸ (hl b).1
    have hδ1 : δ < 1 := hδ ▸ (hl b).2
    obtain ⟨y₀, hy⟩ : ∃ y₀, y₀ = max x (1 - δ / 3) := ⟨_, rfl⟩
    have hy1 : y₀ < 1 := hy ▸ max_lt hx (by linarith)
    have hy2 : 1 - δ / 3 ≤ y₀ := hy ▸ le_max_right _ _
    have hxy : x ≤ y₀ := hy ▸ le_max_left _ _
    have hy0 : 0 < y₀ := by linarith
    let F : ℝ → Bool → ℝ := fun y => lackAt ξ ζ ω v now there (coin b y)
    have hcoin : ∀ y, 0 ≤ y → y ≤ 1 → ∀ a, 0 ≤ coin b y a := fun y h0 h1 a => by
      unfold coin
      split_ifs
      · exact h0
      · linarith
    have hF : ∀ y, 0 ≤ y → y ≤ 1 → ∀ a, 0 < F y a := fun y h0 h1 a =>
      lackAt_pos hO.pos hg (hcoin y h0 h1) a
    have hlt : F y₀ b < F y₀ !b := by
      have h1 := lackAt_diff (ξ := ξ) (ζ := ζ) hO hE hv0 (coin b y₀) b
      have h2 : coin b y₀ b = y₀ := ite_eq_left rfl
      have h3 : coin b y₀ (!b) = 1 - y₀ := ite_eq_right (by cases b <;> decide)
      rw [h2, h3, ← hδ] at h1
      have h4 := (hl !b).2
      have h5 : 0 < y₀ * δ - (1 - y₀) * (1 - lowOf ξ (levelI ζ (v (!b) (c !b)))) := by
        have h6 : (1 - y₀) * (1 - lowOf ξ (levelI ζ (v (!b) (c !b)))) ≤ 1 - y₀ :=
          mul_le_of_le_one_right (by linarith) h4.le
        nlinarith
      exact sub_pos.1 (h1.symm ▸ mul_pos (hO.pos _) h5)
    have hr0 : 0 < F y₀ b / F y₀ !b := div_pos (hF y₀ hy0.le hy1.le _) (hF y₀ hy0.le hy1.le _)
    have hr1 : F y₀ b / F y₀ (!b) < 1 := (div_lt_one (hF y₀ hy0.le hy1.le _)).2 hlt
    obtain ⟨B, hB⟩ := Filter.eventually_atTop.1
      ((tendsto_rpow_atTop_of_base_lt_one _ (by linarith) hr1).eventually_le_const
        (show 0 < (1 - y₀) / y₀ from div_pos (by linarith) hy0))
    refine ⟨B, fun m eξ eζ hη hp₀ hr hBm T hT => ?_⟩
    subst eξ eζ
    obtain ⟨p, hp, h1⟩ := actual_beyond hO hv hξ hζ hη hp₀ hr hT b hy0 hy1 (hB _ hBm)
    exact ⟨p, hp, hxy.trans h1⟩
  obtain ⟨B, hB⟩ := claim true
  obtain ⟨B', hB'⟩ := claim false
  refine ⟨max B B', fun m h1 h2 h3 h4 h5 h6 T hT b => ?_⟩
  cases b
  · exact hB' m h1 h2 h3 h4 h5 ((le_max_right _ _).trans h6) T hT
  · exact hB m h1 h2 h3 h4 h5 ((le_max_left _ _).trans h6) T hT

end

end OpenHier

end SafeAgents
