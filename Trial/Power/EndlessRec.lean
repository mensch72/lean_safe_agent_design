import Trial.Power.EndlessIff

/-!
# Trial: one choice of the six numbers, and the note's recursion for the count

* `endless_iff_unique`: a metric meets the axioms for plays that may never end if and only if there
  is exactly one choice of the six numbers for which it has the values of the note's metric.
* `Hierarchy.CountSolves`: the note's recursion for the count, for functions that may be `∞`: the
  mean at a hand-over, the value at the edge, and at a move `1 + ∑_y term(y) V(s after y)`.
* `Hierarchy.Sound.endCount_solves`, `Hierarchy.Sound.endCount_le`: **the count solves the
  recursion, and it is the least solution that is at least 1**. It is also below every function `V ≥
  1` that one step of the recursion does not raise; so a finite function of this kind shows that the
  count is finite.

The recursion alone does not determine the count: where a situation recurs, the constant `∞` can be
a solution as well, and where the terms are large a real solution may exist that is no count, since
it is negative.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Filter Topology WholeLow WholeMetric Endless
open scoped ENNReal

variable {H A Ar ι : Type} {St : ι → Type}

/-! ### Exactly one choice of the six numbers -/

/-- If two choices of the numbers fit the same metric, the metrics for plays that end agree.

* `hp`, `hn`, `hn'`: `0 < p₀`; `n.Ok`; `n'.Ok`
* `A`, `Ar`: the actions of the players and of the robot (implicit)
* `M`: the metric (implicit)
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is positive
* `n`, `n'`: the two choices (implicit), with `hn`, `hn'`: their signs
* `h`, `h'`: the metric has the values of the note's metric for each of them

The result is `TimeMetric.Same`. -/
theorem timeMetric_same_of_endless {M : EndlessMetric A Ar} {p₀ : ℝ} (hp : 0 < p₀)
    {n n' : Numbers} (hn : n.Ok) (hn' : n'.Ok) (h : M.Same (endlessMetric n p₀))
    (h' : M.Same (endlessMetric n' p₀)) :
    (timeMetric n p₀ : TimeMetric A Ar).Same (timeMetric n' p₀) := by
  intro H _ _ ι St Hy Vbar hC
  have he : Hy.Ends := ⟨hC.lawful, hC.flow⟩
  have h1 := fun s => h H ι St Hy Vbar hC.sound hC.one_le (Or.inr he) s
  have h2 := fun s => h' H ι St Hy Vbar hC.sound hC.one_le (Or.inr he) s
  have g1 := endlessMetric_extends (A := A) (Ar := Ar) hn hp H ι St Hy Vbar hC
  have g2 := endlessMetric_extends (A := A) (Ar := Ar) hn' hp H ι St Hy Vbar hC
  refine ⟨funext fun h => funext fun s => ?_, funext fun h => funext fun s => ?_,
    funext fun s => ?_, fun Lbar => funext fun s => ?_⟩
  · have e := (((g1 s).1 h).symm.trans ((h1 s).1 h).symm).trans (((h2 s).1 h).trans ((g2 s).1 h))
    exact (ENNReal.ofReal_eq_ofReal_iff
      (zero_le_one.trans (hC.one_le_count n.ζ hn.ωH_nonneg hp.le h s))
      (zero_le_one.trans (hC.one_le_count n'.ζ hn'.ωH_nonneg hp.le h s))).1 e
  · exact EReal.coe_injective ((((g1 s).2.1 h).symm.trans ((h1 s).2.1 h).symm).trans
      (((h2 s).2.1 h).trans ((g2 s).2.1 h)))
  · exact EReal.coe_injective (((g1 s).2.2.1.symm.trans (h1 s).2.2.1.symm).trans
      ((h2 s).2.2.1.trans (g2 s).2.2.1))
  · exact EReal.coe_injective ((((g1 s).2.2.2 Lbar).symm.trans
      ((h1 s).2.2.2 Lbar (Or.inl he)).symm).trans
      (((h2 s).2.2.2 Lbar (Or.inl he)).trans ((g2 s).2.2.2 Lbar)))

/-- **The characterisation with exactly one choice of the six numbers.**

* `[Nonempty Ar]`: `Ar` is not empty
* `hp`: `0 < p₀`
* `A`, `Ar`: the actions of the players and of the robot (implicit); the robot has at least one
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is positive
* `M`: the metric

The result is the equivalence: `M` meets the axioms if and only if there is exactly one choice of
the six numbers, with their signs, for which it has the values of the note's metric. -/
theorem endless_iff_unique [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) (M : EndlessMetric A Ar) :
    EndlessAxioms M p₀ ↔ ∃! n : Numbers, n.Ok ∧ M.Same (endlessMetric n p₀) := by
  rw [endless_iff hp M]
  constructor
  · rintro ⟨n, hn, h⟩
    refine ⟨n, ⟨hn, h⟩, fun n' hn' => ?_⟩
    obtain ⟨m, -, hm⟩ := (timeMetricAxioms_iff_unique hp (timeMetric n p₀ : TimeMetric A Ar)).1
      (timeMetric_axioms hn hp)
    exact (hm n' ⟨hn'.1, timeMetric_same_of_endless hp hn hn'.1 h hn'.2⟩).trans
      (hm n ⟨hn, timeMetric_same_of_endless hp hn hn h h⟩).symm
  · rintro ⟨n, hn, -⟩
    exact ⟨n, hn⟩

/-! ### The recursion of the count -/

/-- **The note's recursion for the count**, for functions that may be `∞`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `Hy`: the hierarchy
* `ζ`, `p₀`, `ω`: the exponent, the yardstick and the discount rate
* `Vbar`: the counts at the edge
* `h`: the player
* `V`: the function

The result is a proposition, the conjunction of the fields. -/
structure Hierarchy.CountSolves (Hy : Hierarchy ℝ RandTime H A Ar ι St) (ζ p₀ ω : ℝ)
    (Vbar : Sit ι St → ℝ) (h : H) (V : Sit ι St → ℝ≥0∞) : Prop where
  /-- at a hand-over the count is its mean -/
  hand : ∀ s μ, Hy.hand s = some μ → V s = expectTop μ V
  /-- at the edge it is given -/
  edge : ∀ s, Hy.hand s = none → Hy.atEdge s = true → V s = ENNReal.ofReal (Vbar s)
  /-- elsewhere it is 1 and the sum over the waypoints -/
  move : ∀ (ix : Σ i, St i) (up : Sit ι St), Hy.hand (ix :: up) = none →
    (Hy.model ix.1).terminal ix.2 = false →
      V (ix :: up) = 1 + ∑ y ∈ (Hy.model ix.1).ways h ix.2,
        ENNReal.ofReal ((Hy.model ix.1).wayTerm (termReal ζ) p₀ (RandTime.disc ω) h ix.2 y) *
          V ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)

variable {Hy : Hierarchy ℝ RandTime H A Ar ι St}

/-- A step of the recursion at a move, read in `[0, ∞]`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `hs`, `hp`, `hω`, `hV`: `Hy.Sound`; `0 ≤ p₀`; `0 ≤ ω`; `∀ (s : Sit ι St), 0 ≤ V s`
* `hh`, `ht`: `Hy.hand (ix :: up) = none`; `(Hy.model ix.fst).terminal ix.snd = false`
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound
* `ζ`: the exponent
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is not negative
* `ω`: the discount rate (implicit), with `hω`: it is not negative
* `Vbar`: the counts at the edge
* `h`: the player
* `V`: the counts after the step (implicit), with `hV`: they are not negative
* `ix`, `up`: the finest model with its state, and the rest of the situation (implicit), with `hh`:
  no hand-over, and `ht`: the model goes on

The result is the equation. -/
theorem Hierarchy.Sound.countStep_ofReal (hs : Hy.Sound) (ζ : ℝ) {p₀ ω : ℝ} (hp : 0 ≤ p₀)
    (hω : 0 ≤ ω) (Vbar : Sit ι St → ℝ) (h : H) {V : Sit ι St → ℝ} (hV : ∀ s, 0 ≤ V s)
    {ix : Σ i, St i} {up : Sit ι St} (hh : Hy.hand (ix :: up) = none)
    (ht : (Hy.model ix.1).terminal ix.2 = false) :
    ENNReal.ofReal (Hy.countStep (termReal ζ) p₀ (RandTime.disc ω) Vbar h V (ix :: up)) =
      1 + ∑ y ∈ (Hy.model ix.1).ways h ix.2,
        ENNReal.ofReal ((Hy.model ix.1).wayTerm (termReal ζ) p₀ (RandTime.disc ω) h ix.2 y) *
          ENNReal.ofReal (V ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)) := by
  have hw := fun y => hs.wayTerm_nonneg (termReal_nonneg' ζ) hp
    (fun d => (RandTime.disc_mem hω d).1.le) h ix.1 ix.2 y
  rw [Hierarchy.countStep_move _ _ _ _ _ _ _ hh ht, ENNReal.ofReal_add zero_le_one
    (Finset.sum_nonneg fun y _ => mul_nonneg (hw y) (hV _)), ENNReal.ofReal_one,
    ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (hw y) (hV _)]
  exact congrArg _ (Finset.sum_congr rfl fun y _ => ENNReal.ofReal_mul (hw y))

section Count

variable (hs : Hy.Sound) {ζ p₀ ω : ℝ} (hp : 0 ≤ p₀) (hω : 0 ≤ ω) {Vbar : Sit ι St → ℝ}
  (hV : ∀ s, 1 ≤ Vbar s) (h : H)
include hs hp hω hV

/-- **The count solves the note's recursion.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `hs`, `hp`, `hω`, `hV`: `Hy.Sound`; `0 ≤ p₀`; `0 ≤ ω`; `∀ (s : Sit ι St), 1 ≤ Vbar s`
* `ζ`: the exponent (implicit)
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is not negative
* `ω`: the discount rate (implicit), with `hω`: it is not negative
* `Vbar`: the counts of the player at the edge (implicit), with `hV`: they are at least 1
* `h`: the player

The result is `Hierarchy.CountSolves`. -/
theorem Hierarchy.Sound.endCount_solves :
    Hy.CountSolves ζ p₀ ω Vbar h (Hy.endCount ζ p₀ ω Vbar h) := by
  have ht := termReal_nonneg' ζ
  have hd := fun d => (RandTime.disc_mem hω d).1.le
  have h1 := hs.one_le_cutCount ht hp hd hV h
  have h0 := fun n s => zero_le_one.trans (h1 n s)
  have hl : ∀ s, Tendsto (fun n => ENNReal.ofReal
      (Hy.cutCount (termReal ζ) p₀ (RandTime.disc ω) Vbar h n s)) atTop
      (𝓝 (Hy.endCount ζ p₀ ω Vbar h s)) := fun s =>
    tendsto_atTop_iSup fun i j hij => ENNReal.ofReal_le_ofReal
      (hs.cutCount_mono ht hp hd hV h s hij)
  have hl' := fun s => (tendsto_add_atTop_iff_nat 1).2 (hl s)
  have hc : ∀ (c : ℝ) (s : Sit ι St), Tendsto (fun n => ENNReal.ofReal c * ENNReal.ofReal
      (Hy.cutCount (termReal ζ) p₀ (RandTime.disc ω) Vbar h n s)) atTop
      (𝓝 (ENNReal.ofReal c * Hy.endCount ζ p₀ ω Vbar h s)) := fun c s =>
    ENNReal.Tendsto.const_mul (hl s) (Or.inr ENNReal.ofReal_ne_top)
  constructor
  · intro s μ hμ
    refine tendsto_nhds_unique (hl' s) ?_
    refine Tendsto.congr (fun n => ?_) (tendsto_finsetSum μ.support fun t _ => hc (μ t) t)
    exact ((congrArg ENNReal.ofReal (Hy.countStep_hand _ _ _ _ _ _ hμ)).trans
      (ofReal_expect (hs.hand_prob hμ).1 (h0 n))).symm
  · intro s hh he
    refine tendsto_nhds_unique (hl' s) (Tendsto.congr (fun n => ?_) tendsto_const_nhds)
    exact (congrArg ENNReal.ofReal (Hy.countStep_edge _ _ _ _ _ _ hh he)).symm
  · intro ix up hh ht'
    refine tendsto_nhds_unique (hl' _) (Tendsto.congr (fun n => ?_)
      (tendsto_const_nhds.add (tendsto_finsetSum _ fun y _ => hc _ _)))
    exact (hs.countStep_ofReal ζ hp hω Vbar h (h0 n) hh ht').symm

/-- **The count is the least solution**: it is below every function that is at least 1 and that one
step of the recursion does not raise.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `hs`, `hp`, `hω`, `hV`: `Hy.Sound`; `0 ≤ p₀`; `0 ≤ ω`; `∀ (s : Sit ι St), 1 ≤ Vbar s`
* `h1`: `∀ (s : Sit ι St), 1 ≤ V s`
* `ζ`: the exponent (implicit)
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is not negative
* `ω`: the discount rate (implicit), with `hω`: it is not negative
* `Vbar`: the counts of the player at the edge (implicit), with `hV`: they are at least 1
* `h`: the player
* `V`: the function (implicit), with `h1`: it is at least 1
* `hh`, `he`, `hm`: a step does not raise it at a hand-over, at the edge and at a move
* `s`: the situation

The result is the inequality. -/
theorem Hierarchy.Sound.endCount_le {V : Sit ι St → ℝ≥0∞} (h1 : ∀ s, 1 ≤ V s)
    (hh : ∀ s μ, Hy.hand s = some μ → expectTop μ V ≤ V s)
    (he : ∀ s, Hy.hand s = none → Hy.atEdge s = true → ENNReal.ofReal (Vbar s) ≤ V s)
    (hm : ∀ (ix : Σ i, St i) (up : Sit ι St), Hy.hand (ix :: up) = none →
      (Hy.model ix.1).terminal ix.2 = false →
        1 + ∑ y ∈ (Hy.model ix.1).ways h ix.2,
          ENNReal.ofReal ((Hy.model ix.1).wayTerm (termReal ζ) p₀ (RandTime.disc ω) h ix.2 y) *
            V ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) ≤ V (ix :: up)) (s : Sit ι St) :
    Hy.endCount ζ p₀ ω Vbar h s ≤ V s := by
  have ht := termReal_nonneg' ζ
  have hd := fun d => (RandTime.disc_mem hω d).1.le
  have h0 := fun n s => zero_le_one.trans (hs.one_le_cutCount ht hp hd hV h n s)
  refine iSup_le fun n => ?_
  induction n generalizing s with
  | zero => exact ENNReal.ofReal_one.trans_le (h1 s)
  | succ n ih =>
    cases hμ : Hy.hand s with
    | some μ =>
      refine ((congrArg ENNReal.ofReal (Hy.countStep_hand _ _ _ _ _ _ hμ)).trans
        (ofReal_expect (hs.hand_prob hμ).1 (h0 n))).trans_le ?_
      exact (expectTop_mono μ ih).trans (hh s μ hμ)
    | none =>
      cases hE : Hy.atEdge s with
      | true =>
        exact (congrArg ENNReal.ofReal (Hy.countStep_edge _ _ _ _ _ _ hμ hE)).trans_le (he s hμ hE)
      | false =>
        rcases s with _ | ⟨ix, up⟩
        · exact absurd hE (by simp [Hierarchy.atEdge])
        · refine (hs.countStep_ofReal ζ hp hω Vbar h (h0 n) hμ hE).trans_le (le_trans ?_
            (hm ix up hμ hE))
          exact add_le_add_right (Finset.sum_le_sum fun y _ => mul_le_mul_right (ih _) _) _

end Count

end SafeAgents
