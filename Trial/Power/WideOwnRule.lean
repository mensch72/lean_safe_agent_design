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
continuous at each state that is not in the closure of the states where the model ends
(`continuousAt_follows`). `exists_tendsto_follows` says all of it in one sentence.

So a computation with finitely many states finds the behaviour and the metric of the continuum as
nearly as one likes, although both are found together and not one after the other. How far off a
given grid is: `WideOwnError.lean`.
-/

namespace SafeAgents

open MeasureTheory Filter Set WideGrid
open scoped Topology

namespace WideOpen

variable {H A Ar J S : Type} [MeasurableSpace S] {O : WideOpen H A Ar J S} [Fintype Ar]
  [Fintype A] {m : MetricPar} [TopologicalSpace J] [CompactSpace J] [PseudoMetricSpace S]
  [CompactSpace S] [BorelSpace S] [MeasurableSingletonClass S] [Nonempty J] {ι : Type}
  {l : Filter ι} {r : ι → SimpleFunc S S} [l.IsCountablyGenerated] {Vbar : H → S → ℝ}
  {VLbar : S → ℝ} [Fintype H] [Nonempty H] [Nonempty Ar]

/-- **The solutions of the loop on ever finer grids tend to that on the continuum.**

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideOpen` (all but the instance implicit)
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `O`: the model without a behaviour of the robot (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype A]`: finitely many own actions
* `m`: the parameters of the metric (implicit)
* `[TopologicalSpace J]`: nearness of ways to aim
* `[CompactSpace J]`: the ways to aim form a compact space
* `[BorelSpace S]`: the measurable sets are the Borel sets
* `[MeasurableSingletonClass S]`: single states are measurable
* `[Nonempty J]`: there is a way to aim
* `ι`, `l`: the index and how it runs (implicit)
* `r`: the grids (implicit)
* `[l.IsCountablyGenerated]`: it runs as in a sequence
* `Vbar`: the counts where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is a player
* `[Nonempty Ar]`: the robot has an action
* `u`, `hu`: a solution of the loop on the continuum
* `un`, `hun`: solutions of the loop on the grids, from some index on
* `hO`: the conditions on the data
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hr`: the grids become ever finer
* `hV`: the counts where the model ends are continuous
* `h1`: the counts where the model ends are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: the numbers of long-term power where the model ends are positive

The result says that the numbers on the continuum are of this kind, and gives a uniform limit. -/
theorem tendsto_loop {u : Option H × S → ℝ} {un : ι → Option H × S → ℝ} (hO : O.Ok)
    (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr) (hr : TendstoUniformly (fun n z => r n z) id l)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) (hu : ∀ y, u y = O.loopStep m (O.densAt m) id Vbar VLbar y u)
    (hun : ∀ᶠ n in l, ∀ y,
      un n y = O.loopStep m (O.densOn m (r n)) (r n) Vbar VLbar y (un n)) :
    O.Good u ∧ TendstoUniformly un u l := by
  classical
  have hW := hO.under_one (Classical.arbitrary Ar)
  obtain ⟨K, hK⟩ := WideModel.exists_rank_lt hW
  have hconst : ∀ v : Option H × S → ℝ, TendstoUniformly (fun _ : ι => v) v l := fun v =>
    Metric.tendstoUniformly_iff.2 fun ε hε => Eventually.of_forall fun n x => by simpa using hε
  exact tendstoUniformly_solution (rank := fun y : Option H × S => O.rank y.2) (fun y => hK y.2)
    (F := O.loopStep m (O.densAt m) id Vbar VLbar)
    (Fn := fun n => O.loopStep m (O.densOn m (r n)) (r n) Vbar VLbar)
    (loopStep_local (lowers hO.fits hζ))
    ((WideModel.eventually_rank_eq hW hr).mono fun n hn =>
      loopStep_local (lowersOn hO.fits hζ hn)) hu hun (C := O.Good)
    (fun v hv => (tendsto_loopStep hO hζ hp hωr hr hV h1 hVL h0 hv (hconst v)).1)
    (fun v vn hv hvn => (tendsto_loopStep hO hζ hp hωr hr hV h1 hVL h0 hv hvn).2)
    (u := fun _ => 1) ⟨fun _ => Tame.of_continuous continuous_const _, fun _ _ => zero_le_one,
      1, one_pos, fun _ => le_rfl⟩

variable {φ : S → Ar → ℝ} {φn : ι → S → Ar → ℝ}

/-- The metric of the behaviour that follows its own rule on the continuum is tame and stays away
from 0.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `O`, `[Fintype Ar]`, `[Fintype A]`, `m`,
  `[TopologicalSpace J]`, `[CompactSpace J]`, `[BorelSpace S]`, `[MeasurableSingletonClass S]`,
  `[Nonempty J]`, `Vbar`, `VLbar`, `[Fintype H]`, `[Nonempty H]`, `[Nonempty Ar]`, `hO`, `hζ`, `hp`,
  `hωr`, `hV`, `h1`, `hVL`, `h0`: as in `tendsto_loop`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `φ`, `hφ`: the robot's behaviour; it follows the soft rule of its own metric on the continuum
* `[Nonempty S]`: there is a state

The result says that they are numbers of this kind. -/
theorem good_numbers [Nonempty S] (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) (hφ : O.Follows m Vbar VLbar φ) : O.Good (O.numbers m Vbar VLbar φ) :=
  (tendsto_loop (l := (⊥ : Filter Unit))
    (r := fun _ => SimpleFunc.const S (Classical.arbitrary S)) (un := fun _ _ => 0) hO hζ hp hωr
    (fun _ _ => eventually_bot) hV h1 hVL h0 (hφ.loop hO.fits hζ) eventually_bot).1

/-- **The metrics of the behaviours that follow their own rule** on ever finer grids tend to that on
the continuum, uniformly in the state.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideOpen` (all but the instance implicit)
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `O`: the model without a behaviour of the robot (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype A]`: finitely many own actions
* `m`: the parameters of the metric (implicit)
* `[TopologicalSpace J]`: nearness of ways to aim
* `[CompactSpace J]`: the ways to aim form a compact space
* `[BorelSpace S]`: the measurable sets are the Borel sets
* `[MeasurableSingletonClass S]`: single states are measurable
* `[Nonempty J]`: there is a way to aim
* `ι`, `l`: the index and how it runs (implicit)
* `r`: the grids (implicit)
* `[l.IsCountablyGenerated]`: it runs as in a sequence
* `Vbar`: the counts where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is a player
* `[Nonempty Ar]`: the robot has an action
* `φ`, `hφ`: the robot's behaviour; it follows the soft rule of its own metric on the continuum
* `φn`, `hφn`: behaviours that follow the soft rule of their own metric on the grids, from some
  index on
* `hO`: the conditions on the data
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hr`: the grids become ever finer
* `hV`: the counts where the model ends are continuous
* `h1`: the counts where the model ends are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: the numbers of long-term power where the model ends are positive

The result is a uniform limit. -/
theorem tendsto_numbers (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id l) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hφ : O.Follows m Vbar VLbar φ) (hφn : ∀ᶠ n in l, O.FollowsOn m (r n) Vbar VLbar (φn n)) :
    O.Good (O.numbers m Vbar VLbar φ) ∧
      TendstoUniformly (fun n => O.numbersOn m (r n) Vbar VLbar (φn n))
        (O.numbers m Vbar VLbar φ) l := by
  classical
  refine tendsto_loop hO hζ hp hωr hr hV h1 hVL h0 (hφ.loop hO.fits hζ) ?_
  filter_upwards [hφn, WideModel.eventually_rank_eq (hO.under_one (Classical.arbitrary Ar)) hr]
    with n hn hrn
  exact hn.loop hO.fits hζ hp hrn

/-- **On ever finer grids the behaviours that follow their own rule tend to the one on the
continuum**, uniformly in the states where the model goes on.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `O`, `[Fintype Ar]`, `[Fintype A]`, `m`,
  `[TopologicalSpace J]`, `[CompactSpace J]`, `[BorelSpace S]`, `[MeasurableSingletonClass S]`,
  `[Nonempty J]`, `ι`, `l`, `r`, `[l.IsCountablyGenerated]`, `Vbar`, `VLbar`, `[Fintype H]`,
  `[Nonempty H]`, `[Nonempty Ar]`, `φ`, `φn`, `hO`, `hζ`, `hp`, `hωr`, `hr`, `hV`, `h1`, `hVL`,
  `h0`, `hφ`, `hφn`: as in `tendsto_numbers`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `b`: the robot's action

The result is a uniform limit on the states where the model goes on. -/
theorem tendsto_follows (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id l) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hφ : O.Follows m Vbar VLbar φ) (hφn : ∀ᶠ n in l, O.FollowsOn m (r n) Vbar VLbar (φn n))
    (b : Ar) : TendstoUniformlyOn (fun n x => φn n x b) (fun x => φ x b) l O.terminalᶜ := by
  obtain ⟨h2, h3⟩ := tendsto_numbers hO hζ hp hωr hr hV h1 hVL h0 hφ hφn
  obtain ⟨c, hc, hcu⟩ := h2.away
  have h4 := (tendsto_ruleFor (m := m) hO hr (h2.tame none) hc hcu
    (tendstoUniformly_copies.1 h3 none) b).2
  rw [Metric.tendstoUniformly_iff] at h4
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [h4 ε hε, hφn] with n hn hn' x hx
  rw [(follows_iff.1 hφ).2 x hx, ((followsOn_iff hO.fits).1 hn').2 x hx]
  exact hn x

/-- **All in one**: there is a behaviour that follows its own rule on the continuum, on all grids
that are fine enough there is one that does so there, and these tend to it.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `O`, `[Fintype Ar]`, `[Fintype A]`, `m`,
  `[TopologicalSpace J]`, `[CompactSpace J]`, `[PseudoMetricSpace S]`, `[CompactSpace S]`,
  `[BorelSpace S]`, `[MeasurableSingletonClass S]`, `[Nonempty J]`, `ι`, `l`, `r`,
  `[l.IsCountablyGenerated]`, `Vbar`, `VLbar`, `[Fintype H]`, `[Nonempty H]`, `[Nonempty Ar]`, `hO`,
  `hζ`, `hp`, `hωr`, `hr`, `hV`, `h1`, `hVL`, `h0`: as in `tendsto_numbers`

The result is the existence of these behaviours. -/
theorem exists_tendsto_follows (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id l) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x) :
    ∃ (φ : S → Ar → ℝ) (φn : ι → S → Ar → ℝ), O.Follows m Vbar VLbar φ ∧
      (∀ᶠ n in l, O.FollowsOn m (r n) Vbar VLbar (φn n)) ∧
        ∀ b, TendstoUniformlyOn (fun n x => φn n x b) (fun x => φ x b) l O.terminalᶜ := by
  classical
  obtain ⟨φ, hφ⟩ := exists_follows hO.fits hζ Vbar VLbar
  have h2 : ∀ n, ∃ ψ : S → Ar → ℝ, (∀ z, O.rank (r n z) = O.rank z) →
      O.FollowsOn m (r n) Vbar VLbar ψ := fun n => by
    by_cases h : ∀ z, O.rank (r n z) = O.rank z
    · obtain ⟨ψ, hψ⟩ := exists_followsOn hO.fits hζ hp h Vbar VLbar
      exact ⟨ψ, fun _ => hψ⟩
    · exact ⟨fun _ _ => 0, fun h' => absurd h' h⟩
  choose φn hφn using h2
  have h3 := (WideModel.eventually_rank_eq (hO.under_one (Classical.arbitrary Ar)) hr).mono hφn
  exact ⟨φ, φn, hφ, h3, tendsto_follows hO hζ hp hωr hr hV h1 hVL h0 hφ h3⟩

/-- **The behaviour that follows its own rule on the continuum is continuous** at each state that is
not in the closure of the states where the model ends.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `O`, `[Fintype Ar]`, `[Fintype A]`, `m`,
  `[TopologicalSpace J]`, `[CompactSpace J]`, `[BorelSpace S]`, `[MeasurableSingletonClass S]`,
  `[Nonempty J]`, `Vbar`, `VLbar`, `[Fintype H]`, `[Nonempty H]`, `[Nonempty Ar]`, `φ`, `hO`, `hζ`,
  `hp`, `hωr`, `hV`, `h1`, `hVL`, `h0`, `hφ`: as in `tendsto_numbers`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `x`: the state (implicit)
* `hx`: it is not in the closure of the states where the model ends
* `b`: the robot's action

The result is a continuity. -/
theorem continuousAt_follows (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) (hφ : O.Follows m Vbar VLbar φ) {x : S} (hx : x ∉ closure O.terminal)
    (b : Ar) : ContinuousAt (fun x => φ x b) x := by
  have : Nonempty S := ⟨x⟩
  have h2 := good_numbers hO hζ hp hωr hV h1 hVL h0 hφ
  obtain ⟨c, hc, hcu⟩ := h2.away
  have h3 := (tendsto_ruleFor (m := m) (l := (⊥ : Filter Unit))
    (r := fun _ => SimpleFunc.const S x) (un := fun _ _ => 0) hO (fun _ _ => eventually_bot)
    (h2.tame none) hc hcu (fun _ _ => eventually_bot) b).1.cont x fun h => hx h.1
  refine h3.congr ?_
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
  exact (congrFun ((follows_iff.1 hφ).2 y fun h => hy (subset_closure h)) b).symm

/-- **What depends continuously on the metric** of the behaviour that follows its own rule tends to
its value on the continuum, uniformly in the state.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideOpen` (all but the instance implicit)
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `O`: the model without a behaviour of the robot (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype A]`: finitely many own actions
* `m`: the parameters of the metric (implicit)
* `[TopologicalSpace J]`: nearness of ways to aim
* `[CompactSpace J]`: the ways to aim form a compact space
* `[BorelSpace S]`: the measurable sets are the Borel sets
* `[MeasurableSingletonClass S]`: single states are measurable
* `[Nonempty J]`: there is a way to aim
* `ι`, `l`: the index and how it runs (implicit)
* `r`: the grids (implicit)
* `[l.IsCountablyGenerated]`: it runs as in a sequence
* `Vbar`: the counts where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is a player
* `[Nonempty Ar]`: the robot has an action
* `φ`, `hφ`: the robot's behaviour; it follows the soft rule of its own metric on the continuum
* `φn`, `hφn`: behaviours that follow the soft rule of their own metric on the grids, from some
  index on
* `hO`: the conditions on the data
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hr`: the grids become ever finer
* `hV`: the counts where the model ends are continuous
* `h1`: the counts where the model ends are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: the numbers of long-term power where the model ends are positive
* `g`, `hg`: the function of the numbers at a state; it is continuous where they stay away from 0

The result is a uniform limit. -/
theorem tendsto_of_numbers (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id l) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hφ : O.Follows m Vbar VLbar φ) (hφn : ∀ᶠ n in l, O.FollowsOn m (r n) Vbar VLbar (φn n))
    {g : (Option H → ℝ) → ℝ} (hg : ∀ c > 0, ContinuousOn g {v | ∀ o, c ≤ v o}) :
    TendstoUniformly (fun n x => g fun o => O.numbersOn m (r n) Vbar VLbar (φn n) (o, x))
      (fun x => g fun o => O.numbers m Vbar VLbar φ (o, x)) l := by
  obtain ⟨h2, h3⟩ := tendsto_numbers hO hζ hp hωr hr hV h1 hVL h0 hφ hφn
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

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `O`, `[Fintype Ar]`, `[Fintype A]`, `m`,
  `[TopologicalSpace J]`, `[CompactSpace J]`, `[BorelSpace S]`, `[MeasurableSingletonClass S]`,
  `[Nonempty J]`, `ι`, `l`, `r`, `[l.IsCountablyGenerated]`, `Vbar`, `VLbar`, `[Fintype H]`,
  `[Nonempty H]`, `[Nonempty Ar]`, `φ`, `φn`, `hO`, `hζ`, `hp`, `hωr`, `hr`, `hV`, `h1`, `hVL`,
  `h0`, `hφ`, `hφn`: as in `tendsto_numbers`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `h`: the player

The result is a uniform limit. -/
theorem tendsto_follows_V (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id l) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hφ : O.Follows m Vbar VLbar φ) (hφn : ∀ᶠ n in l, O.FollowsOn m (r n) Vbar VLbar (φn n))
    (h : H) : TendstoUniformly (fun n => (O.under (φn n)).gridV m (r n) Vbar h)
      ((O.under φ).wideV m Vbar h) l :=
  tendstoUniformly_copies.1 (tendsto_numbers hO hζ hp hωr hr hV h1 hVL h0 hφ hφn).2 (some h)

/-- **The power of each person** tends to that on the continuum.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `O`, `[Fintype Ar]`, `[Fintype A]`, `m`,
  `[TopologicalSpace J]`, `[CompactSpace J]`, `[BorelSpace S]`, `[MeasurableSingletonClass S]`,
  `[Nonempty J]`, `ι`, `l`, `r`, `[l.IsCountablyGenerated]`, `Vbar`, `VLbar`, `[Fintype H]`,
  `[Nonempty H]`, `[Nonempty Ar]`, `φ`, `φn`, `hO`, `hζ`, `hp`, `hωr`, `hr`, `hV`, `h1`, `hVL`,
  `h0`, `hφ`, `hφn`: as in `tendsto_numbers`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `h`: the player

The result is a uniform limit. -/
theorem tendsto_follows_I (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id l) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hφ : O.Follows m Vbar VLbar φ) (hφn : ∀ᶠ n in l, O.FollowsOn m (r n) Vbar VLbar (φn n))
    (h : H) : TendstoUniformly (fun n x => ((O.under (φn n)).gridHier (r n)).metricI m
      (Hierarchy.singleBar Vbar) h [⟨(), x⟩]) ((O.under φ).wideI m Vbar h) l :=
  tendsto_of_numbers hO hζ hp hωr hr hV h1 hVL h0 hφ hφn (g := fun v => levelI m.ζ (v (some h)))
    fun _ hc => WideModel.continuousOn_levelI m.ζ hc (some h)

/-- **The power of all** tends to that on the continuum.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `O`, `[Fintype Ar]`, `[Fintype A]`, `m`,
  `[TopologicalSpace J]`, `[CompactSpace J]`, `[BorelSpace S]`, `[MeasurableSingletonClass S]`,
  `[Nonempty J]`, `ι`, `l`, `r`, `[l.IsCountablyGenerated]`, `Vbar`, `VLbar`, `[Fintype H]`,
  `[Nonempty H]`, `[Nonempty Ar]`, `φ`, `φn`, `hO`, `hζ`, `hp`, `hωr`, `hr`, `hV`, `h1`, `hVL`,
  `h0`, `hφ`, `hφn`: as in `tendsto_numbers`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space

The result is a uniform limit. -/
theorem tendsto_follows_P (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id l) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hφ : O.Follows m Vbar VLbar φ) (hφn : ∀ᶠ n in l, O.FollowsOn m (r n) Vbar VLbar (φn n)) :
    TendstoUniformly (fun n x => ((O.under (φn n)).gridHier (r n)).metricP m
      (Hierarchy.singleBar Vbar) [⟨(), x⟩]) ((O.under φ).wideP m Vbar) l :=
  tendsto_of_numbers hO hζ hp hωr hr hV h1 hVL h0 hφ hφn
    (g := fun v => levelP m.ξ O.humans fun h => levelI m.ζ (v (some h)))
    fun _ hc => (WideModel.continuousOn_levelP m.ζ m.ξ hc hO.humans_pos).comp
      (continuous_pi fun h => continuous_apply (some h)).continuousOn fun _ hv h => hv (some h)

/-- **The counts of powerlessness** tend to that on the continuum.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `O`, `[Fintype Ar]`, `[Fintype A]`, `m`,
  `[TopologicalSpace J]`, `[CompactSpace J]`, `[BorelSpace S]`, `[MeasurableSingletonClass S]`,
  `[Nonempty J]`, `ι`, `l`, `r`, `[l.IsCountablyGenerated]`, `Vbar`, `VLbar`, `[Fintype H]`,
  `[Nonempty H]`, `[Nonempty Ar]`, `φ`, `φn`, `hO`, `hζ`, `hp`, `hωr`, `hr`, `hV`, `h1`, `hVL`,
  `h0`, `hφ`, `hφn`: as in `tendsto_numbers`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space

The result is a uniform limit. -/
theorem tendsto_follows_VL (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id l) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hφ : O.Follows m Vbar VLbar φ) (hφn : ∀ᶠ n in l, O.FollowsOn m (r n) Vbar VLbar (φn n)) :
    TendstoUniformly (fun n => (O.under (φn n)).gridVL m (r n) Vbar VLbar)
      ((O.under φ).wideVL m Vbar VLbar) l :=
  tendstoUniformly_copies.1 (tendsto_numbers hO hζ hp hωr hr hV h1 hVL h0 hφ hφn).2 none

/-- **Long-term power** tends to that on the continuum.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `O`, `[Fintype Ar]`, `[Fintype A]`, `m`,
  `[TopologicalSpace J]`, `[CompactSpace J]`, `[BorelSpace S]`, `[MeasurableSingletonClass S]`,
  `[Nonempty J]`, `ι`, `l`, `r`, `[l.IsCountablyGenerated]`, `Vbar`, `VLbar`, `[Fintype H]`,
  `[Nonempty H]`, `[Nonempty Ar]`, `φ`, `φn`, `hO`, `hζ`, `hp`, `hωr`, `hr`, `hV`, `h1`, `hVL`,
  `h0`, `hφ`, `hφn`: as in `tendsto_numbers`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space

The result is a uniform limit. -/
theorem tendsto_follows_L (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hr : TendstoUniformly (fun n z => r n z) id l) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hφ : O.Follows m Vbar VLbar φ) (hφn : ∀ᶠ n in l, O.FollowsOn m (r n) Vbar VLbar (φn n)) :
    TendstoUniformly (fun n x => ((O.under (φn n)).gridHier (r n)).metricL m
      (Hierarchy.singleBar Vbar) (Hierarchy.singleBar (fun _ : Unit => VLbar) ()) [⟨(), x⟩])
      ((O.under φ).wideL m Vbar VLbar) l :=
  tendsto_of_numbers hO hζ hp hωr hr hV h1 hVL h0 hφ hφn (g := fun v => levelL m.η (v none))
    fun _ hc => WideModel.continuousOn_levelL m.η hc none

end WideOpen

end SafeAgents
