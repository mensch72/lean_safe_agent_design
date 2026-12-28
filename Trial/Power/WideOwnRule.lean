import Trial.Power.WideLoopLimit

/-!
# The robot's own rule on a continuum is the limit of its own rules on grids

`Trial/Power/WideLoop.lean` shows that on a continuum of states exactly one behaviour of the robot
follows the soft rule of its own metric, and that the same holds on every grid that keeps the rank.
Here the two are compared. **On ever finer grids the behaviours that follow their own rule tend to
the one on the continuum**, uniformly in the states where the model goes on (`tendsto_follows`), and
so do the metrics that belong to them: the count and the power of each person, the power of all, the
count of powerlessness and long-term power (`tendsto_follows_V`, `tendsto_follows_I`,
`tendsto_follows_P`, `tendsto_follows_VL`, `tendsto_follows_L`). The behaviour on the continuum is
continuous at each state that is neither in the closure of the states where the model ends nor on
the border (`continuousAt_follows`). `exists_tendsto_follows` says all of it in one sentence.

So a computation with finitely many states finds the behaviour and the metric of the continuum as
nearly as one likes, although both are found together and not one after the other. How far off a
given grid is: `WideOwnError.lean`. No other behaviour is such a limit: `WideFix.lean`.
-/

namespace SafeAgents

open MeasureTheory Filter Set WideGrid
open scoped Topology

namespace WideOpen

variable {H A Ar J S Y : Type} [MeasurableSpace Y] {O : WideOpen H A Ar J S Y} [Fintype Ar]
  [Fintype A] {m : MetricPar} [TopologicalSpace J] [CompactSpace J] [Nonempty J]
  [TopologicalSpace S] [CompactSpace S] [FirstCountableTopology S] [MeasurableSpace S]
  [OpensMeasurableSpace S] [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y]
  [MeasurableSingletonClass Y] {ι : Type} {l : Filter ι} {r : ι → SimpleFunc Y Y}
  [l.IsCountablyGenerated] {Vbar : H → S → ℝ} {VLbar : S → ℝ} [Fintype H] [Nonempty H]
  [Nonempty Ar]

/-- **The solutions of the loop on ever finer grids tend to that on the continuum.**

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
* `O`: the model without a behaviour of the robot (implicit)
* `[Fintype A]`: finitely many own actions
* `m`: the parameters of the metric (implicit)
* `ι`, `l`: the index and how it runs (implicit)
* `r`: the grids (implicit)
* `[l.IsCountablyGenerated]`: it runs as in a sequence
* `Vbar`: the counts where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `u`, `hu`: a solution of the loop on the continuum
* `un`, `hun`: solutions of the loop on the grids, from some index on
* `hO`: the conditions on the data
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hr`: the grids become ever finer
* `hk`: from some index on the grids keep the rank
* `hV`: the counts where the model ends are continuous
* `h1`: the counts where the model ends are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: the numbers of long-term power where the model ends are positive

The result says that the numbers on the continuum are of this kind, and gives a uniform limit. -/
theorem tendsto_loop {u : Option H × S → ℝ} {un : ι → Option H × S → ℝ} (hO : O.Ok)
    (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr) (hr : TendstoUniformly (fun n z => r n z) id l)
    (hk : ∀ᶠ n in l, O.Keeps (r n)) (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) (hu : ∀ y, u y = O.loopStep m (O.densAt m) id Vbar VLbar y u)
    (hun : ∀ᶠ n in l, ∀ y,
      un n y = O.loopStep m (O.densOn m (r n)) (r n) Vbar VLbar y (un n)) :
    O.Good u ∧ TendstoUniformly un u l := by
  classical
  obtain ⟨K, hK⟩ := hO.rank_lt
  have hconst : ∀ v : Option H × S → ℝ, TendstoUniformly (fun _ : ι => v) v l := fun v =>
    Metric.tendstoUniformly_iff.2 fun ε hε => Eventually.of_forall fun n x => by simpa using hε
  exact tendstoUniformly_solution (rank := fun y : Option H × S => O.rank y.2) (fun y => hK y.2)
    (F := O.loopStep m (O.densAt m) id Vbar VLbar)
    (Fn := fun n => O.loopStep m (O.densOn m (r n)) (r n) Vbar VLbar)
    (loopStep_local (lowers hO.fits hζ))
    (hk.mono fun n hn => loopStep_local (lowersOn hO.fits hζ hn)) hu hun (C := O.Good)
    (fun v hv => (tendsto_loopStep hO hζ hp hωr hr hV h1 hVL h0 hv (hconst v)).1)
    (fun v vn hv hvn => (tendsto_loopStep hO hζ hp hωr hr hV h1 hVL h0 hv hvn).2)
    (u := fun _ => 1) ⟨fun _ => Tame.of_continuous continuous_const _, fun _ _ => le_rfl,
      1, one_pos, fun _ => le_rfl⟩

variable {φ : S → Ar → ℝ} {φn : ι → S → Ar → ℝ}

/-- The metric of the behaviour that follows its own rule on the continuum is tame and stays away
from 0.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype A]`, `m`, `Vbar`, `VLbar`,
  `hO`, `hζ`, `hp`, `hωr`, `hV`, `h1`, `hVL`, `h0`: as in `tendsto_loop`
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
* `φ`, `hφ`: the robot's behaviour; it follows the soft rule of its own metric on the continuum

The result says that they are numbers of this kind. -/
theorem good_numbers (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) (hφ : O.Follows m Vbar VLbar φ) :
    O.Good (O.numbers m Vbar VLbar φ) := by
  obtain ⟨s⟩ := nonempty_simpleFunc Y
  exact (tendsto_loop (l := (⊥ : Filter Unit)) (r := fun _ => s) (un := fun _ _ => 0) hO hζ hp hωr
    (fun _ _ => eventually_bot) eventually_bot hV h1 hVL h0 (hφ.loop hO.fits hζ) eventually_bot).1

/-- **The metrics of the behaviours that follow their own rule** on ever finer grids tend to that on
the continuum, uniformly in the state.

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
* `O`: the model without a behaviour of the robot (implicit)
* `[Fintype A]`: finitely many own actions
* `m`: the parameters of the metric (implicit)
* `ι`, `l`: the index and how it runs (implicit)
* `r`: the grids (implicit)
* `[l.IsCountablyGenerated]`: it runs as in a sequence
* `Vbar`: the counts where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `φ`, `hφ`: the robot's behaviour; it follows the soft rule of its own metric on the continuum
* `φn`, `hφn`: behaviours that follow the soft rule of their own metric on the grids, from some
  index on
* `hO`: the conditions on the data
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hr`: the grids become ever finer
* `hk`: from some index on the grids keep the rank
* `hV`: the counts where the model ends are continuous
* `h1`: the counts where the model ends are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: the numbers of long-term power where the model ends are positive

The result is a uniform limit. -/
theorem tendsto_numbers (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id l) (hk : ∀ᶠ n in l, O.Keeps (r n))
    (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hφ : O.Follows m Vbar VLbar φ) (hφn : ∀ᶠ n in l, O.FollowsOn m (r n) Vbar VLbar (φn n)) :
    O.Good (O.numbers m Vbar VLbar φ) ∧
      TendstoUniformly (fun n => O.numbersOn m (r n) Vbar VLbar (φn n))
        (O.numbers m Vbar VLbar φ) l := by
  classical
  refine tendsto_loop hO hζ hp hωr hr hk hV h1 hVL h0 (hφ.loop hO.fits hζ) ?_
  filter_upwards [hφn, hk] with n hn hrn
  exact hn.loop hO.fits hζ hp hrn

/-- **On ever finer grids the behaviours that follow their own rule tend to the one on the
continuum**, uniformly in the states where the model goes on.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype A]`, `m`, `ι`, `l`, `r`,
  `[l.IsCountablyGenerated]`, `Vbar`, `VLbar`, `φ`, `φn`, `hO`, `hζ`, `hp`, `hωr`, `hr`, `hk`, `hV`,
  `h1`, `hVL`, `h0`, `hφ`, `hφn`: as in `tendsto_numbers`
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
* `b`: the robot's action

The result is a uniform limit on the states where the model goes on. -/
theorem tendsto_follows (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id l) (hk : ∀ᶠ n in l, O.Keeps (r n))
    (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hφ : O.Follows m Vbar VLbar φ) (hφn : ∀ᶠ n in l, O.FollowsOn m (r n) Vbar VLbar (φn n))
    (b : Ar) : TendstoUniformlyOn (fun n x => φn n x b) (fun x => φ x b) l O.terminalᶜ := by
  obtain ⟨h2, h3⟩ := tendsto_numbers hO hζ hp hωr hr hk hV h1 hVL h0 hφ hφn
  obtain ⟨c, hc, hcu⟩ := h2.away
  have h4 := (tendsto_ruleFor (m := m) hO hr (h2.tame none) hc hcu
    (tendstoUniformly_copies.1 h3 none) b).2
  rw [Metric.tendstoUniformly_iff] at h4
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [h4 ε hε, hφn, hk] with n hn hn' hkn x hx
  rw [(follows_iff.1 hφ).2 x hx, ((followsOn_iff hO.fits hkn).1 hn').2 x hx]
  exact hn x

/-- **All in one**: there is a behaviour that follows its own rule on the continuum, on all grids
that are fine enough there is one that does so there, and these tend to it.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype A]`, `m`, `ι`, `l`, `r`,
  `[l.IsCountablyGenerated]`, `Vbar`, `VLbar`, `hO`, `hζ`, `hp`, `hωr`, `hr`, `hk`, `hV`, `h1`,
  `hVL`, `h0`: as in `tendsto_loop`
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

The result is the existence of these behaviours. -/
theorem exists_tendsto_follows (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id l) (hk : ∀ᶠ n in l, O.Keeps (r n))
    (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x) :
    ∃ (φ : S → Ar → ℝ) (φn : ι → S → Ar → ℝ), O.Follows m Vbar VLbar φ ∧
      (∀ᶠ n in l, O.FollowsOn m (r n) Vbar VLbar (φn n)) ∧
        ∀ b, TendstoUniformlyOn (fun n x => φn n x b) (fun x => φ x b) l O.terminalᶜ := by
  classical
  obtain ⟨φ, hφ⟩ := exists_follows hO.fits hζ Vbar VLbar
  have h2 : ∀ n, ∃ ψ : S → Ar → ℝ, O.Keeps (r n) → O.FollowsOn m (r n) Vbar VLbar ψ := fun n => by
    by_cases h : O.Keeps (r n)
    · obtain ⟨ψ, hψ⟩ := exists_followsOn hO.fits hζ hp h Vbar VLbar
      exact ⟨ψ, fun _ => hψ⟩
    · exact ⟨fun _ _ => 0, fun h' => absurd h' h⟩
  choose φn hφn using h2
  have h3 := hk.mono hφn
  exact ⟨φ, φn, hφ, h3, tendsto_follows hO hζ hp hωr hr hk hV h1 hVL h0 hφ h3⟩

/-- **The behaviour that follows its own rule on the continuum is continuous** at each state that is
neither in the closure of the states where the model ends nor on the border.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype A]`, `m`, `Vbar`, `VLbar`,
  `φ`, `hO`, `hζ`, `hp`, `hωr`, `hV`, `h1`, `hVL`, `h0`, `hφ`: as in `tendsto_numbers`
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
* `x`: the state (implicit)
* `hx`: it is not in the closure of the states where the model ends
* `hb`: it is not on the border
* `b`: the robot's action

The result is a continuity. -/
theorem continuousAt_follows (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) (hφ : O.Follows m Vbar VLbar φ) {x : S} (hx : x ∉ closure O.terminal)
    (hb : x ∉ O.border) (b : Ar) : ContinuousAt (fun x => φ x b) x := by
  obtain ⟨s⟩ := nonempty_simpleFunc Y
  have h2 := good_numbers hO hζ hp hωr hV h1 hVL h0 hφ
  obtain ⟨c, hc, hcu⟩ := h2.away
  have h3 := (tendsto_ruleFor (m := m) (l := (⊥ : Filter Unit))
    (r := fun _ => s) (un := fun _ _ => 0) hO (fun _ _ => eventually_bot)
    (h2.tame none) hc hcu (fun _ _ => eventually_bot) b).1.cont x hb
  refine h3.congr ?_
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
  exact (congrFun ((follows_iff.1 hφ).2 y fun h => hy (subset_closure h)) b).symm

/-- **What depends continuously on the metric** of the behaviour that follows its own rule tends to
its value on the continuum, uniformly in the state.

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
* `O`: the model without a behaviour of the robot (implicit)
* `[Fintype A]`: finitely many own actions
* `m`: the parameters of the metric (implicit)
* `ι`, `l`: the index and how it runs (implicit)
* `r`: the grids (implicit)
* `[l.IsCountablyGenerated]`: it runs as in a sequence
* `Vbar`: the counts where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `φ`, `hφ`: the robot's behaviour; it follows the soft rule of its own metric on the continuum
* `φn`, `hφn`: behaviours that follow the soft rule of their own metric on the grids, from some
  index on
* `hO`: the conditions on the data
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hr`: the grids become ever finer
* `hk`: from some index on the grids keep the rank
* `hV`: the counts where the model ends are continuous
* `h1`: the counts where the model ends are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: the numbers of long-term power where the model ends are positive
* `g`, `hg`: the function of the numbers at a state; it is continuous where they stay away from 0

The result is a uniform limit. -/
theorem tendsto_of_numbers (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id l) (hk : ∀ᶠ n in l, O.Keeps (r n))
    (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hφ : O.Follows m Vbar VLbar φ) (hφn : ∀ᶠ n in l, O.FollowsOn m (r n) Vbar VLbar (φn n))
    {g : (Option H → ℝ) → ℝ} (hg : ∀ c > 0, ContinuousOn g {v | ∀ o, c ≤ v o}) :
    TendstoUniformly (fun n x => g fun o => O.numbersOn m (r n) Vbar VLbar (φn n) (o, x))
      (fun x => g fun o => O.numbers m Vbar VLbar φ (o, x)) l := by
  obtain ⟨h2, h3⟩ := tendsto_numbers hO hζ hp hωr hr hk hV h1 hVL h0 hφ hφn
  obtain ⟨c, hc, hcu⟩ := h2.away
  have h4 : ∀ (o : Option H) (x : S), min c 1 ≤ O.numbers m Vbar VLbar φ (o, x)
    | some h, x => (min_le_right _ _).trans
        (WideModel.one_le_wideV (hO.fits φ hφ.1) hζ hp h1 h x)
    | none, x => (min_le_left _ _).trans (hcu x)
  have h5 : 0 < min c 1 / 2 := half_pos (lt_min hc one_pos)
  refine (tendsto_comp_ge (hg _ h5) h2.tame (tendstoUniformly_copies.1 h3)
    (fun o x => (half_le_self (lt_min hc one_pos).le).trans (h4 o x)) ?_).2
  filter_upwards [Metric.tendstoUniformly_iff.1 h3 _ h5] with n hn o x
  have h6 := hn (o, x)
  rw [Real.dist_eq] at h6
  linarith [(abs_lt.1 h6).2, h4 o x]

/-- **The counts of each person** tend to the count on the continuum.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype A]`, `m`, `ι`, `l`, `r`,
  `[l.IsCountablyGenerated]`, `Vbar`, `VLbar`, `φ`, `φn`, `hO`, `hζ`, `hp`, `hωr`, `hr`, `hk`, `hV`,
  `h1`, `hVL`, `h0`, `hφ`, `hφn`: as in `tendsto_numbers`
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
* `h`: the player

The result is a uniform limit. -/
theorem tendsto_follows_V (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id l) (hk : ∀ᶠ n in l, O.Keeps (r n))
    (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hφ : O.Follows m Vbar VLbar φ) (hφn : ∀ᶠ n in l, O.FollowsOn m (r n) Vbar VLbar (φn n))
    (h : H) : TendstoUniformly (fun n => (O.under (φn n)).gridV m (r n) Vbar h)
      ((O.under φ).wideV m Vbar h) l :=
  tendstoUniformly_copies.1 (tendsto_numbers hO hζ hp hωr hr hk hV h1 hVL h0 hφ hφn).2 (some h)

/-- **The power of each person** tends to that on the continuum.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype A]`, `m`, `ι`, `l`, `r`,
  `[l.IsCountablyGenerated]`, `Vbar`, `VLbar`, `φ`, `φn`, `hO`, `hζ`, `hp`, `hωr`, `hr`, `hk`, `hV`,
  `h1`, `hVL`, `h0`, `hφ`, `hφn`: as in `tendsto_numbers`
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
* `h`: the player

The result is a uniform limit. -/
theorem tendsto_follows_I (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id l) (hk : ∀ᶠ n in l, O.Keeps (r n))
    (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hφ : O.Follows m Vbar VLbar φ) (hφn : ∀ᶠ n in l, O.FollowsOn m (r n) Vbar VLbar (φn n))
    (h : H) : TendstoUniformly (fun n x => ((O.under (φn n)).gridHier (r n)).metricI m
      (WideModel.gridBar Vbar) h (WideModel.gridAt x)) ((O.under φ).wideI m Vbar h) l :=
  tendsto_of_numbers hO hζ hp hωr hr hk hV h1 hVL h0 hφ hφn (g := fun v => levelI m.ζ (v (some h)))
    fun _ hc => WideModel.continuousOn_levelI m.ζ hc (some h)

/-- **The power of all** tends to that on the continuum.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype A]`, `m`, `ι`, `l`, `r`,
  `[l.IsCountablyGenerated]`, `Vbar`, `VLbar`, `φ`, `φn`, `hO`, `hζ`, `hp`, `hωr`, `hr`, `hk`, `hV`,
  `h1`, `hVL`, `h0`, `hφ`, `hφn`: as in `tendsto_numbers`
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

The result is a uniform limit. -/
theorem tendsto_follows_P (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id l) (hk : ∀ᶠ n in l, O.Keeps (r n))
    (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hφ : O.Follows m Vbar VLbar φ) (hφn : ∀ᶠ n in l, O.FollowsOn m (r n) Vbar VLbar (φn n)) :
    TendstoUniformly (fun n x => ((O.under (φn n)).gridHier (r n)).metricP m
      (WideModel.gridBar Vbar) (WideModel.gridAt x)) ((O.under φ).wideP m Vbar) l :=
  tendsto_of_numbers hO hζ hp hωr hr hk hV h1 hVL h0 hφ hφn
    (g := fun v => levelP m.ξ O.humans fun h => levelI m.ζ (v (some h)))
    fun _ hc => (WideModel.continuousOn_levelP m.ζ m.ξ hc hO.humans_pos).comp
      (continuous_pi fun h => continuous_apply (some h)).continuousOn fun _ hv h => hv (some h)

/-- **The counts of powerlessness** tend to that on the continuum.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype A]`, `m`, `ι`, `l`, `r`,
  `[l.IsCountablyGenerated]`, `Vbar`, `VLbar`, `φ`, `φn`, `hO`, `hζ`, `hp`, `hωr`, `hr`, `hk`, `hV`,
  `h1`, `hVL`, `h0`, `hφ`, `hφn`: as in `tendsto_numbers`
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

The result is a uniform limit. -/
theorem tendsto_follows_VL (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id l) (hk : ∀ᶠ n in l, O.Keeps (r n))
    (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hφ : O.Follows m Vbar VLbar φ) (hφn : ∀ᶠ n in l, O.FollowsOn m (r n) Vbar VLbar (φn n)) :
    TendstoUniformly (fun n => (O.under (φn n)).gridVL m (r n) Vbar VLbar)
      ((O.under φ).wideVL m Vbar VLbar) l :=
  tendstoUniformly_copies.1 (tendsto_numbers hO hζ hp hωr hr hk hV h1 hVL h0 hφ hφn).2 none

/-- **Long-term power** tends to that on the continuum.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype A]`, `m`, `ι`, `l`, `r`,
  `[l.IsCountablyGenerated]`, `Vbar`, `VLbar`, `φ`, `φn`, `hO`, `hζ`, `hp`, `hωr`, `hr`, `hk`, `hV`,
  `h1`, `hVL`, `h0`, `hφ`, `hφn`: as in `tendsto_numbers`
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

The result is a uniform limit. -/
theorem tendsto_follows_L (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id l) (hk : ∀ᶠ n in l, O.Keeps (r n))
    (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hφ : O.Follows m Vbar VLbar φ) (hφn : ∀ᶠ n in l, O.FollowsOn m (r n) Vbar VLbar (φn n)) :
    TendstoUniformly (fun n x => ((O.under (φn n)).gridHier (r n)).metricL m
      (WideModel.gridBar Vbar) (WideModel.gridBarL VLbar) (WideModel.gridAt x))
      ((O.under φ).wideL m Vbar VLbar) l :=
  tendsto_of_numbers hO hζ hp hωr hr hk hV h1 hVL h0 hφ hφn (g := fun v => levelL m.η (v none))
    fun _ hc => WideModel.continuousOn_levelL m.η hc none

end WideOpen

end SafeAgents
