import Trial.Rules.EndlessRuleExists
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The note's rule for plays that are cut off later and later (trial)

Where situations recur, several policies may be consistent with the note's rule
(`Trial/Rules/EndlessRuleExample.lean`). One way to single one out is to cut the plays off after `n`
moves, with assumed numbers at the cut. Then the rule can be computed from the end: with `n + 1`
moves left the robot follows the rule for the numbers that belong to `n` moves (`OpenHier.CutRun`).

**`CutRun.limit`**: if the numbers have limits as `n` grows, and the limits of `V_L` are positive,
then the limit is a consistent policy with the numbers that belong to it.

Which consistent policy this is may depend on the numbers that are assumed at the cut, see
`Trial/Rules/EndlessRuleExampleCut.lean`. The theorem does not say that limits exist.

**Status**: definition for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Hierarchy Constrained Filter Topology

variable {H A Ar ι : Type} {St : ι → Type}

namespace OpenHier

variable (N : OpenHier H A Ar ι St) (F : Finset (Sit ι St))

/-- **The numbers of plays that are cut off after `n` moves, if the robot follows the note's rule**
at each move for what comes later. Where the robot chooses, the numbers for `n = 0` are the ones
that are assumed at the cut; they are free, but for their signs.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the data
* `F`: a finite set of situations that a play does not leave
* `V`: the weighted numbers of goals for each number of moves
* `W`: the values of `V_L` for each number of moves

The result is a proposition. -/
structure CutRun [Fintype H] (V : ℕ → H → Sit ι St → ℝ) (W : ℕ → Sit ι St → ℝ) : Prop where
  /-- the numbers of goals are at least 1

  * `n`, `h`, `s`: the number of moves, the human and the situation -/
  one_le : ∀ n h, ∀ s ∈ F, 1 ≤ V n h s
  /-- the values of `V_L` are positive

  * `n`, `s`: the number of moves and the situation -/
  pos : ∀ n, ∀ s ∈ F, 0 < W n s
  /-- at a hand-over they are means; a hand-over is no move

  * `n`, `s`, `μ`: the number of moves, the situation and the law of the hand-over -/
  hand : ∀ n, ∀ s ∈ F, ∀ μ, N.base.hand s = some μ →
    (∀ h, V n h s = Meas.expect μ (V n h)) ∧ W n s = Meas.expect μ (W n)
  /-- at the edge they are the given numbers

  * `n`, `s`: the number of moves and the situation -/
  edge : ∀ n, ∀ s ∈ F, N.base.hand s = none → N.base.atEdge s = true →
    (∀ h, V n h s = N.edgeV h s) ∧ W n s = N.edgeVL s
  /-- where the robot chooses, one more move is made by the rule for the numbers of the rest

  * `n`: the number of moves that are left afterwards
  * `ix`, `up`: the state of the finest model with its name, and the chain above it -/
  move : ∀ n (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F → N.Moves (ix :: up) →
    (∀ h, V (n + 1) h (ix :: up) = 1 + ∑ y ∈ (N.base.model ix.1).ways h ix.2,
      N.wayTerm (N.ruleOf (W n)) h ix up y * V n h ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)) ∧
    W (n + 1) (ix :: up) = ∑ a ∈ (N.base.model ix.1).robotMenu ix.2,
      N.ruleOf (W n) (ix :: up) a * N.lowAfter (V (n + 1)) (W n) ix up a

variable {N F}

/-- A sequence with its limit, as a function on the natural numbers with one more point.

* `x`: an element of `OnePoint ℕ`
* `f`: the sequence
* `l`: the limit

The result is a function that is the sequence on the numbers and the limit at the added point. -/
def withLimit (f : ℕ → ℝ) (l : ℝ) (x : OnePoint ℕ) : ℝ := x.elim l f

/-- the function is continuous if the sequence has this limit.

* `f`, `l`, `h`: a sequence and its limit

The result is continuity. -/
theorem withLimit_continuous {f : ℕ → ℝ} {l : ℝ} (h : Tendsto f atTop (𝓝 l)) :
    Continuous (withLimit f l) :=
  (OnePoint.continuous_iff_from_nat _).2 h

/-- **If the plays that are cut off later and later have limits, the limit is consistent.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `F`: a finite set of situations that a play does not leave (implicit)
* `[Fintype H]`: finitely many humans
* `hS`, `hF`: the signs of the data; the set is not left
* `V`, `W`, `h`: the numbers of the plays that are cut off
* `V'`, `W'`, `hV`, `hW`: their limits
* `hpos`: the limits of `V_L` are positive

The result is that the rule for the limits is a consistent policy, with these numbers. -/
theorem CutRun.limit [Fintype H] (hS : N.Sound) (hF : N.StaysIn F) {V : ℕ → H → Sit ι St → ℝ}
    {W : ℕ → Sit ι St → ℝ} (h : N.CutRun F V W) {V' : H → Sit ι St → ℝ} {W' : Sit ι St → ℝ}
    (hV : ∀ k, ∀ s ∈ F, Tendsto (fun n => V n k s) atTop (𝓝 (V' k s)))
    (hW : ∀ s ∈ F, Tendsto (fun n => W n s) atTop (𝓝 (W' s))) (hpos : ∀ s ∈ F, 0 < W' s) :
    N.Steady F (N.ruleOf W') V' W' := by
  -- the numbers as functions on the natural numbers with one more point
  let Vx : OnePoint ℕ → H → Sit ι St → ℝ := fun x k s => withLimit (fun n => V n k s) (V' k s) x
  let Vs : OnePoint ℕ → H → Sit ι St → ℝ := fun x k s =>
    withLimit (fun n => V (n + 1) k s) (V' k s) x
  let Wx : OnePoint ℕ → Sit ι St → ℝ := fun x s => withLimit (fun n => W n s) (W' s) x
  have hVx : ∀ k, ∀ s ∈ F, Continuous fun x => Vx x k s := fun k s hs =>
    withLimit_continuous (hV k s hs)
  have hVs : ∀ k, ∀ s ∈ F, Continuous fun x => Vs x k s := fun k s hs =>
    withLimit_continuous ((hV k s hs).comp (tendsto_add_atTop_nat 1))
  have hWx : ∀ s ∈ F, Continuous fun x => Wx x s := fun s hs => withLimit_continuous (hW s hs)
  have hWp : ∀ x, ∀ s ∈ F, 0 < Wx x s := fun x s hs => by
    induction x using OnePoint.rec with
    | infty => exact hpos s hs
    | coe n => exact h.pos n s hs
  have h1 : ∀ k, ∀ s ∈ F, 1 ≤ V' k s := fun k s hs =>
    ge_of_tendsto' (hV k s hs) fun n => h.one_le n k s hs
  have hVp : ∀ x, ∀ s ∈ F, ∀ k, 1 ≤ Vs x k s := fun x s hs k => by
    induction x using OnePoint.rec with
    | infty => exact h1 k s hs
    | coe n => exact h.one_le (n + 1) k s hs
  -- an equation that holds for all numbers of moves holds in the limit
  have lim : ∀ {f : ℕ → ℝ} {l : ℝ} {R : OnePoint ℕ → ℝ}, Tendsto f atTop (𝓝 l) → Continuous R →
      (∀ n : ℕ, f n = R n) → l = R OnePoint.infty := fun {f l R} hf hR e =>
    tendsto_nhds_unique hf (((OnePoint.continuous_iff_from_nat R).1 hR).congr fun n => (e n).symm)
  have hr : ∀ {s}, s ∈ F → N.Moves s → ∀ a, Continuous fun x => N.ruleOf (Wx x) s a :=
    fun {s} hs hm a => ruleOf_continuous hS hF hWp hWx hs hm a
  refine ⟨⟨h1, fun k s hs μ hμ => ?_, fun k s hs hn he => ?_, fun k ix up hs hm => ?_⟩,
    ⟨hpos, fun s hs μ hμ => ?_, fun s hs hn he => ?_, fun ix up hs hm => ?_⟩, fun _ _ _ _ => rfl⟩
  · exact lim (R := fun x => Meas.expect μ (Vx x k)) (hV k s hs)
      (expect_continuous fun s' hs' => hVx k s' (hF.hand s hs μ hμ s' hs'))
      fun n => (h.hand n s hs μ hμ).1 k
  · exact tendsto_nhds_unique (hV k s hs)
      (tendsto_const_nhds.congr fun n => ((h.edge n s hs hn he).1 k).symm)
  · refine lim (R := fun x => 1 + ∑ y ∈ (N.base.model ix.1).ways k ix.2,
      N.wayTerm (N.ruleOf (Wx x)) k ix up y * Vx x k ((⟨ix.1, y.2⟩ : Σ i, St i) :: up))
      ((hV k _ hs).comp (tendsto_add_atTop_nat 1)) ?_ fun n => (h.move n ix up hs hm).1 k
    exact continuous_const.add (continuous_finsetSum _ fun y hy =>
      (wayTerm_continuous hS k y (hr hs hm)).mul (hVx k _ (hF.way ix up hs hm k y hy)))
  · exact lim (R := fun x => Meas.expect μ (Wx x)) (hW s hs)
      (expect_continuous fun s' hs' => hWx s' (hF.hand s hs μ hμ s' hs'))
      fun n => (h.hand n s hs μ hμ).2
  · exact tendsto_nhds_unique (hW s hs)
      (tendsto_const_nhds.congr fun n => (h.edge n s hs hn he).2.symm)
  · refine lim (R := fun x => ∑ a ∈ (N.base.model ix.1).robotMenu ix.2,
      N.ruleOf (Wx x) (ix :: up) a * N.lowAfter (Vs x) (Wx x) ix up a)
      ((hW _ hs).comp (tendsto_add_atTop_nat 1)) ?_ fun n => (h.move n ix up hs hm).2
    refine continuous_finsetSum _ fun a ha => (hr hs hm a).mul (expect_continuous fun m hm' => ?_)
    refine Continuous.add (Continuous.mul ?_ continuous_const)
      (continuous_const.mul (hWx _ (hF.move ix up hs hm a ha m hm')))
    exact Continuous.rpow continuous_const (continuous_const.mul
      (powerOf_continuous hS (fun x k => hVp x _ hs k) fun k => hVs k _ hs)).neg
      fun _ => Or.inl two_ne_zero

end OpenHier

end SafeAgents
