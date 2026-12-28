import Trial.Power.WideOwnRule

/-!
# The grids fix the metric on a continuum

The published note defines the metric with sums over finitely many ways. On a continuum of landings
`WideModel.lean` defines it with integrals. Here is why there is no choice in this: if the metric on
a continuum is to be a limit of the metrics on ever finer grids, it is the one with the integrals,
whatever grids one takes.

* `WideModel.grids_fix_metric`: numbers for each person's power, the power of all and long-term
  power are the limits of those on some sequence of ever finer grids if and only if they are the
  metric with the integrals.
* `WideOpen.grids_fix_rule`: a behaviour of the robot is, where the model goes on, the limit of
  behaviours that follow their own rule on some sequence of ever finer grids if and only if it
  follows its own rule on the continuum.

Two conditions are part of this: the data are continuous (`Ok`), and the number of moves that are
left at most does not jump within a cell of a fine grid.
-/

namespace SafeAgents

open MeasureTheory Filter Set WideGrid
open scoped Topology

variable {H A Ar J S Y : Type} [MeasurableSpace Y] [Fintype Ar] [Fintype A] [Fintype H]
  [Nonempty H] [Nonempty Ar] {m : MetricPar} [TopologicalSpace J] [CompactSpace J] [Nonempty J]
  [TopologicalSpace S] [CompactSpace S] [FirstCountableTopology S] [MeasurableSpace S]
  [OpensMeasurableSpace S] [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y]
  [MeasurableSingletonClass Y] {Vbar : H → S → ℝ} {VLbar : S → ℝ}

/-- **The metric on a continuum is fixed by those on ever finer grids.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype A]`: finitely many own actions
* `m`: the parameters of the metric (implicit)
* `Vbar`: the counts where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `W`: the model (implicit)
* `hW`: the conditions on the data
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hc`: the rank of the next state is continuous, so it does not jump within small cells
* `hV`: the counts where the model ends are continuous
* `h1`: the counts where the model ends are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: the numbers of long-term power where the model ends are positive
* `I`, `P`, `L`: numbers for each person's power, the power of all and long-term power (implicit)

The result is an equivalence. -/
theorem WideModel.grids_fix_metric {W : WideModel H A Ar J S Y} (hW : W.Ok) (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) (hωr : 0 < m.ωr) (hc : Continuous fun q : S × Y => W.rank (W.next q.1 q.2))
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) {I : H → S → ℝ} {P L : S → ℝ} :
    (∃ r : ℕ → SimpleFunc Y Y, TendstoUniformly (fun n z => r n z) id atTop ∧
      ∀ x, (∀ h, Tendsto (fun n => (W.gridHier (r n)).metricI m (gridBar Vbar) h (gridAt x)) atTop
          (𝓝 (I h x))) ∧
        Tendsto (fun n => (W.gridHier (r n)).metricP m (gridBar Vbar) (gridAt x)) atTop
          (𝓝 (P x)) ∧
        Tendsto (fun n => (W.gridHier (r n)).metricL m (gridBar Vbar) (gridBarL VLbar) (gridAt x))
          atTop (𝓝 (L x))) ↔
      I = W.wideI m Vbar ∧ P = W.wideP m Vbar ∧ L = W.wideL m Vbar VLbar := by
  have key : ∀ r : ℕ → SimpleFunc Y Y, TendstoUniformly (fun n z => r n z) id atTop →
      ∀ x, (∀ h, Tendsto (fun n => (W.gridHier (r n)).metricI m (gridBar Vbar) h (gridAt x)) atTop
          (𝓝 (W.wideI m Vbar h x))) ∧
        Tendsto (fun n => (W.gridHier (r n)).metricP m (gridBar Vbar) (gridAt x)) atTop
          (𝓝 (W.wideP m Vbar x)) ∧
        Tendsto (fun n => (W.gridHier (r n)).metricL m (gridBar Vbar) (gridBarL VLbar) (gridAt x))
          atTop (𝓝 (W.wideL m Vbar VLbar x)) := fun r hr x => by
    have hk := eventually_keeps hc hr
    exact ⟨fun h => (tendsto_gridI hW hζ hp hr hk hV h1 h).tendsto_at x,
      (tendsto_gridP hW hζ hp hr hk hV h1).tendsto_at x,
      (tendsto_gridL hW hζ hp hωr hr hk hV h1 hVL h0).tendsto_at x⟩
  constructor
  · rintro ⟨r, hr, h⟩
    exact ⟨funext fun i => funext fun x => tendsto_nhds_unique ((h x).1 i) ((key r hr x).1 i),
      funext fun x => tendsto_nhds_unique (h x).2.1 (key r hr x).2.1,
      funext fun x => tendsto_nhds_unique (h x).2.2 (key r hr x).2.2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    obtain ⟨r, hr⟩ := exists_grids (S := Y)
    exact ⟨r, hr, key r hr⟩

namespace WideOpen

variable {O : WideOpen H A Ar J S Y} {φ φ' : S → Ar → ℝ}

omit [Nonempty H] [Nonempty Ar] [CompactSpace J] [Nonempty J] [CompactSpace S]
  [FirstCountableTopology S] [OpensMeasurableSpace S] [MeasurableSingletonClass Y] in
/-- What the robot would do where the model has ended has no influence on whether it follows its own
rule.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype A]`: finitely many own actions
* `[Fintype H]`: finitely many players
* `m`: the parameters of the metric (implicit)
* `[TopologicalSpace J]`: nearness of ways to aim
* `[TopologicalSpace S]`: nearness of states
* `[MeasurableSpace S]`: the sets that have a measure
* `[BorelSpace Y]`: the measurable sets of landings are the Borel sets
* `Vbar`: the counts where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `O`: the model without a behaviour of the robot (implicit)
* `φ`, `hφ`: a behaviour that follows the soft rule of its own metric
* `φ'`, `hφ'`, `h`: another behaviour that does the same where the model goes on
* `hO`: the conditions on the data
* `hζ`: `ζ` is positive

The result is that the other behaviour follows the rule, too. -/
theorem Follows.congr (hO : O.Ok) (hζ : 0 < m.ζ) (hφ : O.Follows m Vbar VLbar φ)
    (hφ' : IsBehaviour φ') (h : ∀ x ∉ O.terminal, φ' x = φ x) : O.Follows m Vbar VLbar φ' := by
  have hm := isMetric_numbers hO.fits hζ Vbar VLbar hφ.1
  have hm' : O.IsMetric m (O.densAt m) id Vbar VLbar φ' (O.numbers m Vbar VLbar φ) := fun x => by
    by_cases hx : x ∈ O.terminal
    · refine ⟨fun i => ?_, ?_⟩
      · rw [(hm x).1 i, countAt, countAt, ite_eq_left hx, ite_eq_left hx]
      · rw [(hm x).2, lowAt, lowAt, ite_eq_left hx, ite_eq_left hx]
    · rw [h x hx]
      exact hm x
  have hn := IsMetric.unique (lowers hO.fits hζ) hφ' hm'
    (isMetric_numbers hO.fits hζ Vbar VLbar hφ')
  refine follows_iff.2 ⟨hφ', fun x hx => ?_⟩
  rw [h x hx, ← hn]
  exact (follows_iff.1 hφ).2 x hx

/-- **The behaviour that follows its own rule on a continuum is fixed by those on ever finer
grids.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype A]`: finitely many own actions
* `m`: the parameters of the metric (implicit)
* `Vbar`: the counts where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `O`: the model without a behaviour of the robot (implicit)
* `φ`, `hφ`: the robot's behaviour: probabilities of its actions at each state
* `hO`: the conditions on the data
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hc`: the rank of the next state is continuous, so it does not jump within small cells
* `hV`: the counts where the model ends are continuous
* `h1`: the counts where the model ends are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: the numbers of long-term power where the model ends are positive

The result is an equivalence. -/
theorem grids_fix_rule (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hc : Continuous fun q : S × Y => O.rank (O.next q.1 q.2)) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hφ : IsBehaviour φ) :
    (∃ (r : ℕ → SimpleFunc Y Y) (φn : ℕ → S → Ar → ℝ),
      TendstoUniformly (fun n z => r n z) id atTop ∧
        (∀ᶠ n in atTop, O.FollowsOn m (r n) Vbar VLbar (φn n)) ∧
          ∀ x ∉ O.terminal, ∀ b, Tendsto (fun n => φn n x b) atTop (𝓝 (φ x b))) ↔
      O.Follows m Vbar VLbar φ := by
  constructor
  · rintro ⟨r, φn, hr, hφn, h⟩
    obtain ⟨ψ, hψ⟩ := exists_follows hO.fits hζ Vbar VLbar
    refine hψ.congr hO hζ hφ fun x hx => funext fun b => tendsto_nhds_unique (h x hx b) ?_
    exact (tendsto_follows hO hζ hp hωr hr (eventually_keeps hc hr) hV h1 hVL h0 hψ hφn
      b).tendsto_at hx
  · intro hφ
    obtain ⟨r, hr⟩ := exists_grids (S := Y)
    obtain ⟨ψ, φn, hψ, hφn, h⟩ := exists_tendsto_follows hO hζ hp hωr hr (eventually_keeps hc hr)
      hV h1 hVL h0
    refine ⟨r, φn, hr, hφn, fun x hx b => ?_⟩
    rw [follows_unique hO.fits hζ hφ hψ hx]
    exact (h b).tendsto_at hx

end WideOpen

end SafeAgents
