import Trial.Rules.EndlessRuleCont
import Trial.Rules.ProposalBrouwer

/-!
# Where situations recur, some policy is consistent with the note's rule (trial)

The note's rule is `π(a|s) ∝ 2^(β Q(s,a))`, where `Q` is computed for what the robot will really do.
Where every play ends, the policy can be computed from the end, and there is exactly one. Where
situations recur there is no end to begin with: the robot's choice in a situation is on both sides
of the equation.

**`steady_exists`**: some policy is consistent, with the numbers of the metric that belong to it, if

* the play stays in a finite set of situations (`OpenHier.StaysIn`), and the robot has finitely many
  actions, and some action wherever it chooses,
* time goes on (`OpenHier.TimeRuns`),
* the weighted number of goals of each human is finite whatever the robot does.

The proof is Brouwer's fixed-point theorem: the policies on the set form a compact convex set, and
the policy that the rule computes from the numbers of the metric depends continuously on the policy
that the numbers are computed for (`Trial/Rules/EndlessRuleCont.lean`).

The theorem says nothing on uniqueness; `Trial/Rules/EndlessRuleExample.lean` has an example with
exactly three consistent policies.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Hierarchy Constrained

variable {H A Ar ι : Type} {St : ι → Type}

namespace OpenHier

variable {N : OpenHier H A Ar ι St} {F : Finset (Sit ι St)}

/-- the mean of positive values after a move is positive.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the open hierarchy of models (implicit)
* `F`: the set (implicit)
* `hS`, `hF`: the signs of the data; the set is not left
* `W`, `hW`: values that are positive on the set
* `s`, `hs`, `hm`: a situation of the set where the robot chooses
* `a`, `ha`: an action of its menu

The result is an inequality. -/
theorem after_pos (hS : N.Sound) (hF : N.StaysIn F) {W : Sit ι St → ℝ} (hW : ∀ s ∈ F, 0 < W s)
    {s : Sit ι St} (hs : s ∈ F) (hm : N.Moves s) {a : Ar} (ha : a ∈ N.base.menuAt s) :
    0 < N.after W s a := by
  match s, hs, hm, ha with
  | [], _, hm, _ => exact absurd hm.2 (by simp [atEdge])
  | ix :: up, hs, hm, ha =>
    exact WholeLow.expect_pos_on (hS.move ix.1 ix.2 hm.2 a ha) fun m hm' =>
      hW _ (hF.move ix up hs hm a ha m hm')

/-- **The rule depends continuously on the values of `V_L`.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[TopologicalSpace X]`: the topology of `X`
* `N`: the open hierarchy of models (implicit)
* `F`: the set (implicit)
* `X`: the parameters
* `hS`, `hF`: the signs of the data; the set is not left
* `W`, `hW`, `hc`: positive values for each parameter, continuous in the parameter
* `s`, `hs`, `hm`, `a`: a situation of the set where the robot chooses, and an action

The result is continuity in the parameter. -/
theorem ruleOf_continuous {X : Type} [TopologicalSpace X] (hS : N.Sound) (hF : N.StaysIn F)
    {W : X → Sit ι St → ℝ} (hW : ∀ x, ∀ s ∈ F, 0 < W x s)
    (hc : ∀ s ∈ F, Continuous fun x => W x s) {s : Sit ι St} (hs : s ∈ F) (hm : N.Moves s)
    (a : Ar) : Continuous fun x => N.ruleOf (W x) s a := by
  classical
  by_cases ha : a ∈ N.base.menuAt s
  · have hQ : ∀ c ∈ N.base.menuAt s, Continuous fun x =>
        (2 : ℝ) ^ (N.par.β * levelL N.par.η (N.after (W x) s c)) := fun c hc' => by
      have h1 : Continuous fun x => N.after (W x) s c := by
        match s, hs, hm, hc' with
        | [], _, _, _ => exact continuous_const
        | ix :: up, hs, hm, hc' =>
          exact expect_continuous fun m hm' => hc _ (hF.move ix up hs hm c hc' m hm')
      refine Continuous.rpow continuous_const (continuous_const.mul (continuous_const.mul
        ((h1.log fun x => (after_pos hS hF (hW x) hs hm hc').ne').div_const _)))
        fun _ => Or.inl two_ne_zero
    refine ((hQ a ha).div (continuous_finsetSum _ hQ) fun x => ?_).congr fun x =>
      (ite_eq_left ha).symm
    exact (Finset.sum_pos (fun c _ => Real.rpow_pos_of_pos two_pos _) ⟨a, ha⟩).ne'
  · exact continuous_const.congr fun x => (ite_eq_right ha).symm

/-- A policy on the finite set as a policy on all situations, with the value 0 elsewhere.

* `Ar`, `ι`, `St`: the robot's actions, the names of the models, the states of each model (implicit)
* `F`: the set
* `x`: the policy on the set
* `s`, `a`: the situation and the action

The result is a number. -/
noncomputable def everywhere (F : Finset (Sit ι St)) (x : {s // s ∈ F} → Ar → ℝ) (s : Sit ι St)
    (a : Ar) : ℝ := by
  classical exact if h : s ∈ F then x ⟨s, h⟩ a else 0

/-- on the set the policy is the given one.

* `Ar`, `ι`, `St`: the robot's actions, the names of the models, the states of each model (implicit)
* `F`: the set (implicit)
* `x`, `s`, `h`: the policy on the set, and a situation of the set

The result is an equation. -/
theorem everywhere_of (x : {s // s ∈ F} → Ar → ℝ) {s : Sit ι St} (h : s ∈ F) :
    everywhere F x s = x ⟨s, h⟩ :=
  funext fun _ => dite_eq_left h

/-- **Where situations recur, some policy is consistent with the note's rule.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the open hierarchy of models (implicit)
* `F`: the set (implicit)
* `[Fintype H]`, `[Finite Ar]`: finitely many humans and actions of the robot
* `hH`: hand-overs lower the rank
* `hS`: the signs of the data
* `hF`: the play stays in the finite set of situations
* `hT`: time goes on
* `hm`: the robot has some action wherever it chooses
* `hV`: for every policy of the robot the weighted numbers of goals are finite

The result is a policy with the numbers of the metric that belong to it, such that the rule computed
from these numbers is the policy. -/
theorem steady_exists [Fintype H] [Finite Ar] (hH : N.base.HandLaw) (hS : N.Sound)
    (hF : N.StaysIn F) (hT : N.TimeRuns F)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    (hV : ∀ p, N.LawsIn F p → ∃ V, N.CountsOn F p V) :
    ∃ p V W, N.LawsIn F p ∧ N.Steady F p V W := by
  classical
  cases nonempty_fintype Ar
  -- the policies on the set, with the value 0 where the robot does not choose
  let K : {s // s ∈ F} → Set (Ar → ℝ) := fun i =>
    if N.Moves i.1 then lawsOn (N.base.menuAt i.1).toList else {fun _ => 0}
  let S : Set ({s // s ∈ F} → Ar → ℝ) := Set.pi Set.univ K
  have hconv : Convex ℝ S := convex_pi fun i _ => by
    by_cases h : N.Moves i.1
    · simp only [K, h, ite_true]
      exact convex_lawsOn _
    · simp only [K, h, ite_false]
      exact convex_singleton _
  have hcomp : IsCompact S := isCompact_univ_pi fun i => by
    by_cases h : N.Moves i.1
    · simp only [K, h, ite_true]
      exact isCompact_lawsOn _
    · simp only [K, h, ite_false]
      exact isCompact_singleton
  have hlaws : ∀ x : ↥S, N.LawsIn F (everywhere F x.1) := fun x s hs hs' => by
    have h := x.2 ⟨s, hs⟩ (Set.mem_univ _)
    simp only [K, hs', ite_true] at h
    rwa [everywhere_of x.1 hs]
  -- the numbers of the metric for each policy
  choose V hVx using fun x : ↥S => hV _ (hlaws x)
  choose W hWx using fun x : ↥S => lowsOn_exists hH hS hF hT (hlaws x) (V x)
  have hcont : ∀ s ∈ F, ∀ a, Continuous fun x : ↥S => everywhere F x.1 s a := fun s hs a => by
    have h : Continuous fun x : ↥S => x.1 ⟨s, hs⟩ a :=
      (continuous_apply a).comp ((continuous_apply _).comp continuous_subtype_val)
    exact h.congr fun x => (congrFun (everywhere_of x.1 hs) a).symm
  have hWc := lows_continuous hH hS hF hT hlaws hcont hVx hWx
  -- the rule as a map on the policies
  let G : ↥S → {s // s ∈ F} → Ar → ℝ := fun x i a =>
    if N.Moves i.1 then N.ruleOf (W x) i.1 a else 0
  have hG : ∀ x, G x ∈ S := fun x i _ => by
    by_cases h : N.Moves i.1
    · simp only [K, G, h, ite_true]
      exact ruleOf_mem N (W x) (hm i.1 i.2 h)
    · simp only [K, G, h, ite_false]
      exact Set.mem_singleton _
  have hGc : Continuous G := continuous_pi fun i => continuous_pi fun a => by
    by_cases h : N.Moves i.1
    · simp only [G, h, ite_true]
      exact ruleOf_continuous hS hF (fun x => (hWx x).pos) hWc i.2 h a
    · simp only [G, h, ite_false]
      exact continuous_const
  have hne : S.Nonempty := ⟨fun i a => if N.Moves i.1 then N.ruleOf (fun _ => 1) i.1 a else 0,
    fun i _ => by
      by_cases h : N.Moves i.1
      · simp only [K, h, ite_true]
        exact ruleOf_mem N _ (hm i.1 i.2 h)
      · simp only [K, h, ite_false]
        exact Set.mem_singleton _⟩
  obtain ⟨x, hx⟩ := brouwer_fixed_point S hconv hcomp hne
    ⟨fun x => ⟨G x, hG x⟩, hGc.subtype_mk _⟩
  have hx' : G x = x.1 := congrArg Subtype.val hx
  refine ⟨everywhere F x.1, V x, W x, hlaws x, hVx x, hWx x, fun s hs hs' a => ?_⟩
  rw [everywhere_of x.1 hs, ← hx']
  exact ite_eq_left hs'

end OpenHier

end SafeAgents
