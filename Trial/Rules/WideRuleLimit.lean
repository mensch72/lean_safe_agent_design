import Trial.Rules.WideRule

/-!
# Soft rules that read finitely many numbers: the limit of ever finer grids

`Trial/Rules/WideRule.lean` has a general form of soft rules for models whose states may fill a
continuum. On a grid the model is finite, and exactly one behaviour follows the rule there. This
file shows what happens if the grids become ever finer.

* **`exists_tendsto_follows`**: the behaviours that follow the rule on the grids tend to the one
  that follows it on the continuum, uniformly over all states where the model goes on.
* `tendsto_follows`: so it is for every choice of such behaviours; `tendsto_numbers`: the numbers
  behind them converge as well, the metric included.
* `continuousAt_follows`: the behaviour on the continuum is continuous outside of a *border*, a set
  of states that almost no landing hits.

The conditions (`Ok`) ask for continuous densities, weights, scores and steps. The numbers that a
state holds, and those that are given, may jump on the border. So the edge of a harmful region or of
a goal belongs to the border.

Definitions: `Ok`, `Good`.
-/

namespace SafeAgents

open MeasureTheory WideGrid Constrained Filter Set
open scoped Topology

namespace WideRule

variable {H A Ar J S Y E D I : Type} [MeasurableSpace Y] {R : WideRule H A Ar J S Y E D I}

variable (R) in
/-- **The conditions** for the limit of ever finer grids. A function is tame if it is bounded and
measurable, and continuous outside of the border.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `R`: the rule
* `[TopologicalSpace J]`: nearness of ways to aim
* `[TopologicalSpace S]`: nearness of states
* `[MeasurableSpace S]`: the sets of states that have a measure
* `[TopologicalSpace Y]`: nearness of landings

The result is a proposition, the conjunction of the fields. -/
structure Ok [TopologicalSpace J] [TopologicalSpace S] [MeasurableSpace S] [TopologicalSpace Y] :
    Prop where
  /-- the conditions on the model -/
  model : R.model.Ok
  /-- the numbers at a state read those at states of a lower rank only -/
  lowers : R.Lowers id
  /-- the sets where further numbers are given are measurable -/
  stop_meas : ∀ e, MeasurableSet (R.stop e)
  /-- their frontiers belong to the border -/
  stop_border : ∀ e, frontier (R.stop e) ⊆ R.model.border
  /-- the given numbers are tame -/
  last_tame : ∀ e, Tame R.model.border (R.last e)
  /-- the numbers that a state holds are tame -/
  held_tame : ∀ d, Tame R.model.border (R.held d)
  /-- the chances per volume are continuous in the state and the landing -/
  dens_cont : ∀ i, Continuous fun q : S × Y => R.dens i q.1 q.2
  /-- so are the weights of the landings -/
  weigh_cont : ∀ i, Continuous fun q : S × Y => R.weigh i q.1 q.2
  /-- what a mean reads is a continuous function of the levels at the next state -/
  read_cont : ∀ i, Continuous (R.read i)
  /-- a further number is a continuous function of what it reads -/
  step_cont : ∀ e, Continuous fun v : (D → ℝ) × (I → ℝ) × (Ar → ℝ) × (Ar → ℝ) =>
    R.step e v.1 v.2.1 v.2.2.1 v.2.2.2
  /-- so is the score -/
  score_cont : ∀ b, Continuous fun v : (D → ℝ) × (I → ℝ) × (Ar → ℝ) =>
    R.score v.1 v.2.1 v.2.2 b

variable [Fintype Ar] {m : MetricPar} [TopologicalSpace J] [TopologicalSpace S] [CompactSpace S]
  [MeasurableSpace S] [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y]
  {ι : Type} {l : Filter ι} {r : ι → SimpleFunc Y Y}
  {u : (Option H ⊕ E) × S → ℝ} {un : ι → (Option H ⊕ E) × S → ℝ}

variable (R) in
/-- **The numbers with which the loop works**: all are tame, and the counts stay away from 0.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `R`: the rule
* `[TopologicalSpace S]`: nearness of states
* `[MeasurableSpace S]`: the sets of states that have a measure
* `u`: the counts of the metric and the further numbers, at each state

The result is a proposition, the conjunction of the fields. -/
structure Good (u : (Option H ⊕ E) × S → ℝ) : Prop where
  /-- the counts of the metric are tame and stay away from 0 -/
  base : R.model.Good (ofMetric u)
  /-- the further numbers are tame -/
  tame : ∀ e, Tame R.model.border fun x => u (.inr e, x)

omit [Fintype Ar] [TopologicalSpace J] [CompactSpace S] [PseudoMetricSpace Y] [CompactSpace Y]
  [BorelSpace Y] in
/-- What a mean can read at a state tends to that on the continuum, if the numbers do.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `[TopologicalSpace S]`,
  `[MeasurableSpace S]`, `u`: as in `Good`
* `m`: the parameters of the metric (implicit)
* `ι`, `l`: the index and how it runs (implicit)
* `un`, `hun`: the numbers on the grids; they tend to `u` uniformly
* `hu`: they are tame, and the counts stay away from 0
* `k`: the name of what is read

The result is a tame function and a uniform limit. -/
theorem tendsto_levels (hu : R.Good u) (hun : TendstoUniformly un u l) (k : Option H ⊕ E) :
    Tame R.model.border (fun x => levels m u x k) ∧
      TendstoUniformly (fun n x => levels m (un n) x k) (fun x => levels m u x k) l := by
  have hk : ∀ k, TendstoUniformly (fun n x => un n (k, x)) (fun x => u (k, x)) l := fun k =>
    hun.comp fun x => (k, x)
  have key : ∀ {c : ℝ} {g : ℝ → ℝ} (k : Option H ⊕ E), 0 < c → (∀ x, c ≤ u (k, x)) →
      Tame R.model.border (fun x => u (k, x)) →
      ContinuousOn (fun v : Unit → ℝ => g (v ())) {v | ∀ i, c / 2 ≤ v i} →
        Tame R.model.border (fun x => g (u (k, x))) ∧
          TendstoUniformly (fun n x => g (un n (k, x))) (fun x => g (u (k, x))) l := by
    intro c g k hc h1 h2 h3
    refine tendsto_comp_ge (κ := Unit) h3 (f := fun _ x => u (k, x))
      (fn := fun n _ x => un n (k, x)) (fun _ => h2) (fun _ => hk k)
      (fun _ x => (half_le_self hc.le).trans (h1 x)) ?_
    filter_upwards [Metric.tendstoUniformly_iff.1 (hk k) (c / 2) (half_pos hc)] with n hn _ x
    have h4 := hn x
    rw [Real.dist_eq] at h4
    linarith [(abs_lt.1 h4).2, h1 x]
  rcases k with (_ | h) | e
  · obtain ⟨c, hc, hcu⟩ := hu.base.away
    exact key (g := levelL m.η) _ hc hcu (hu.base.tame none)
      (WideModel.continuousOn_levelL m.η (half_pos hc) ())
  · exact key (g := levelI m.ζ) _ one_pos (hu.base.one_le h) (hu.base.tame (some h))
      (WideModel.continuousOn_levelI m.ζ (half_pos one_pos) ())
  · exact ⟨hu.tame e, hk _⟩

variable [FirstCountableTopology S] [OpensMeasurableSpace S] [l.IsCountablyGenerated]

omit [Fintype Ar] in
/-- **The means on ever finer grids tend to those on the continuum**, if the numbers do.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `R`: the rule (implicit)
* `m`: the parameters of the metric (implicit)
* `[TopologicalSpace J]`: nearness of ways to aim
* `[BorelSpace Y]`: the measurable sets of landings are the Borel sets
* `ι`, `l`: the index and how it runs (implicit)
* `r`: the grids (implicit)
* `u`: the counts of the metric and the further numbers, at each state (implicit)
* `un`, `hun`: the numbers on the grids; they tend to `u` uniformly
* `[l.IsCountablyGenerated]`: it runs as in a sequence
* `[Fintype H]`: finitely many players
* `[Fintype E]`: finitely many further numbers
* `hR`: the conditions on the rule
* `hr`: the grids become ever finer
* `hu`: they are tame, and the counts stay away from 0
* `i`: the name of the mean

The result is a tame function and a uniform limit. -/
theorem tendsto_mean [Fintype H] [Fintype E] (hR : R.Ok)
    (hr : TendstoUniformly (fun n z => r n z) id l) (hu : R.Good u) (hun : TendstoUniformly un u l)
    (i : I) : Tame R.model.border (fun x => R.mean m id u x i) ∧
      TendstoUniformly (fun n x => R.mean m (r n) (un n) x i) (fun x => R.mean m id u x i) l := by
  have h1 := fun k => tendsto_levels (m := m) hu hun k
  obtain ⟨h2, h3⟩ := tendsto_comp_continuous (hR.read_cont i) (fun k => (h1 k).1)
    fun k => (h1 k).2
  have hK : Continuous fun q : S × Y => R.dens i q.1 q.2 * R.weigh i q.1 q.2 :=
    (hR.dens_cont i).mul (hR.weigh_cont i)
  have e : ∀ (p : Y → Y) (v : (Option H ⊕ E) × S → ℝ) x, R.mean m p v x i =
      ∫ z, R.dens i x z * R.weigh i x (p z) * R.read i (fun k => levels m v
        (R.model.next x (p z)) k) ∂R.model.vol x := fun p v x =>
    integral_congr_ae (Eventually.of_forall fun z => (mul_assoc _ _ _).symm)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hR.dens_cont i).continuousOn
  have hd : ∀ x, Measurable (R.dens i x) := fun x =>
    ((hR.dens_cont i).comp (Continuous.prodMk_right x)).measurable
  refine ⟨?_, ?_⟩
  · simp only [e]
    exact Tame.of_continuous (hR.model.lands.continuous_integral
      (K := fun x z => R.dens i x z * R.weigh i x z) hK h2) _
  · simp only [e]
    refine hR.model.lands.tendsto_integral (fun z => hr.tendsto_at z)
      (k := fun n x z => R.dens i x z * R.weigh i x (r n z))
      (K := fun x z => R.dens i x z * R.weigh i x z)
      (fun n x => ((hd x).mul ((r n).map (R.weigh i x)).measurable).aestronglyMeasurable) hK
      (fun ε hε => ?_) h2 h3
    have hε1 : 0 < ε / (|B| + 1) := div_pos hε (by positivity)
    obtain ⟨δ, hδ, h4⟩ := uniform_landing (Q := S) (f := R.weigh i) (hR.weigh_cont i) hε1
    filter_upwards [Metric.tendstoUniformly_iff.1 hr δ hδ] with n hn x
    refine Eventually.of_forall fun z => ?_
    have h5 := (h4 x (r n z) z (by simpa only [id, dist_comm] using hn z)).le
    rw [← mul_sub, abs_mul]
    calc |R.dens i x z| * |R.weigh i x (r n z) - R.weigh i x z|
        ≤ |B| * (ε / (|B| + 1)) :=
          mul_le_mul ((hB (x, z) (mem_univ _)).trans (le_abs_self B)) h5 (abs_nonneg _)
            (abs_nonneg _)
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [abs_nonneg B]

/-- The values of the robot's actions on ever finer grids tend to those on the continuum, if the
numbers do.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `m`,
  `[TopologicalSpace J]`, `[BorelSpace Y]`, `ι`, `l`, `r`, `u`, `un`, `[l.IsCountablyGenerated]`,
  `hR`, `hr`, `hu`, `hun`: as in `tendsto_mean`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `b`: the robot's action

The result is a tame function and a uniform limit. -/
theorem tendsto_value [Nonempty Ar] (hR : R.Ok) (hr : TendstoUniformly (fun n z => r n z) id l)
    (hu : R.Good u) (hun : TendstoUniformly un u l) (b : Ar) :
    Tame R.model.border (fun x => R.value m id u x b) ∧
      TendstoUniformly (fun n x => R.value m (r n) (un n) x b) (fun x => R.value m id u x b) l := by
  obtain ⟨c, hc, hcu⟩ := hu.base.away
  exact WideOpen.tendsto_ofMeans hR.model hr (hu.base.tame none) hc hcu
    (un := fun n => ofMetric (un n)) (hun.comp fun x => (.inl none, x))
    (g := fun v => levelL m.η (v b)) fun c' hc' => WideModel.continuousOn_levelL m.η hc' b

/-- A probability in proportion to `exp` of a score is a continuous function of the scores.

* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `Ar`: the robot's actions (implicit)
* `b`: the robot's action

The result is a continuity. -/
theorem continuous_expLaw [Nonempty Ar] (b : Ar) :
    Continuous fun s : Ar → ℝ => expLaw Finset.univ s b := by
  have h0 : ∀ s : Ar → ℝ, 0 < ∑ c, Real.exp (s c) := fun s =>
    Finset.sum_pos (fun c _ => Real.exp_pos _) Finset.univ_nonempty
  have e : (fun s : Ar → ℝ => expLaw Finset.univ s b) =
      fun s => Real.exp (s b) / ∑ c, Real.exp (s c) :=
    funext fun s => expLaw_of (Finset.mem_univ b)
  rw [e]
  exact (Real.continuous_exp.comp (continuous_apply b)).div
    (continuous_finsetSum _ fun c _ => Real.continuous_exp.comp (continuous_apply c))
    fun s => (h0 s).ne'

variable [Fintype H] [Fintype E] [Fintype D] [Fintype I]

/-- **The rule for given numbers** on ever finer grids tends to that on the continuum, if the
numbers do.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `m`,
  `[TopologicalSpace J]`, `[BorelSpace Y]`, `ι`, `l`, `r`, `u`, `un`, `[l.IsCountablyGenerated]`,
  `[Fintype H]`, `hR`, `hr`, `hu`, `hun`: as in `tendsto_mean`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype E]`, `[Fintype D]`, `[Fintype I]`: the rule reads finitely many numbers of the state,
  means, and further numbers
* `b`: the robot's action

The result is a tame function and a uniform limit. -/
theorem tendsto_law [Nonempty Ar] (hR : R.Ok) (hr : TendstoUniformly (fun n z => r n z) id l)
    (hu : R.Good u) (hun : TendstoUniformly un u l) (b : Ar) :
    Tame R.model.border (fun x => R.law m id u x b) ∧
      TendstoUniformly (fun n x => R.law m (r n) (un n) x b) (fun x => R.law m id u x b) l := by
  have h1 := fun i => tendsto_mean (m := m) hR hr hu hun i
  have h2 := fun b => tendsto_value (m := m) hR hr hu hun b
  have hc : ∀ d : D, TendstoUniformly (fun (_ : ι) x => R.held d x) (R.held d) l := fun d =>
    Metric.tendstoUniformly_iff.2 fun ε hε => Eventually.of_forall fun n x => by simpa using hε
  refine tendsto_comp_continuous (κ := D ⊕ I ⊕ Ar) (l := l) (N := R.model.border)
    (g := fun v => expLaw Finset.univ (R.score (fun d => v (.inl d)) (fun i => v (.inr (.inl i)))
      fun b => v (.inr (.inr b))) b)
    (f := Sum.elim (fun d x => R.held d x) (Sum.elim (fun i x => R.mean m id u x i)
      fun b x => R.value m id u x b))
    (fn := fun n => Sum.elim (fun d x => R.held d x) (Sum.elim
      (fun i x => R.mean m (r n) (un n) x i) fun b x => R.value m (r n) (un n) x b)) ?_ ?_ ?_
  · refine (continuous_expLaw b).comp (continuous_pi fun c => ?_)
    exact (hR.score_cont c).comp (f := fun v : D ⊕ I ⊕ Ar → ℝ => ((fun d => v (.inl d)),
      (fun i => v (.inr (.inl i))), fun b => v (.inr (.inr b)))) (by fun_prop)
  · rintro (d | i | b)
    exacts [hR.held_tame d, (h1 i).1, (h2 b).1]
  · rintro (d | i | b)
    exacts [hc d, (h1 i).2, (h2 b).2]

/-- **A further number** on ever finer grids tends to that on the continuum, if the numbers at the
next states and the robot's probabilities do.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `m`,
  `[TopologicalSpace J]`, `[BorelSpace Y]`, `ι`, `l`, `r`, `u`, `un`, `[l.IsCountablyGenerated]`,
  `[Fintype H]`, `hR`, `hr`, `hu`, `hun`: as in `tendsto_mean`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype E]`, `[Fintype D]`, `[Fintype I]`: the rule reads finitely many numbers of the state,
  means, and further numbers
* `φ`: the robot's behaviour (implicit)
* `hφt`: it is tame
* `φn`, `hlim`: the behaviours on the grids; they tend to `φ` uniformly
* `e`: the name of the further number

The result is a tame function and a uniform limit. -/
theorem tendsto_moreAt [Nonempty Ar] (hR : R.Ok) (hr : TendstoUniformly (fun n z => r n z) id l)
    (hu : R.Good u) (hun : TendstoUniformly un u l) {φ : S → Ar → ℝ}
    (hφt : ∀ b, Tame R.model.border fun x => φ x b) {φn : ι → S → Ar → ℝ}
    (hlim : ∀ b, TendstoUniformly (fun n x => φn n x b) (fun x => φ x b) l) (e : E) :
    Tame R.model.border (fun x => R.moreAt m id (φ x) e x u) ∧
      TendstoUniformly (fun n x => R.moreAt m (r n) (φn n x) e x (un n))
        (fun x => R.moreAt m id (φ x) e x u) l := by
  classical
  have h1 := fun i => tendsto_mean (m := m) hR hr hu hun i
  have h2 := fun b => tendsto_value (m := m) hR hr hu hun b
  have hc : ∀ d : D, TendstoUniformly (fun (_ : ι) x => R.held d x) (R.held d) l := fun d =>
    Metric.tendstoUniformly_iff.2 fun ε hε => Eventually.of_forall fun n x => by simpa using hε
  obtain ⟨h3, h4⟩ := tendsto_comp_continuous (κ := D ⊕ I ⊕ Ar ⊕ Ar) (l := l) (N := R.model.border)
    (g := fun v => R.step e (fun d => v (.inl d)) (fun i => v (.inr (.inl i)))
      (fun b => v (.inr (.inr (.inl b)))) fun b => v (.inr (.inr (.inr b))))
    (f := Sum.elim (fun d x => R.held d x) (Sum.elim (fun i x => R.mean m id u x i)
      (Sum.elim (fun b x => R.value m id u x b) fun b x => φ x b)))
    (fn := fun n => Sum.elim (fun d x => R.held d x) (Sum.elim
      (fun i x => R.mean m (r n) (un n) x i) (Sum.elim (fun b x => R.value m (r n) (un n) x b)
        fun b x => φn n x b)))
    ((hR.step_cont e).comp (f := fun v : D ⊕ I ⊕ Ar ⊕ Ar → ℝ => ((fun d => v (.inl d)),
      (fun i => v (.inr (.inl i))), (fun b => v (.inr (.inr (.inl b)))),
      fun b => v (.inr (.inr (.inr b))))) (by fun_prop))
    (by
      rintro (d | i | b | b)
      exacts [hR.held_tame d, (h1 i).1, (h2 b).1, hφt b])
    (by
      rintro (d | i | b | b)
      exacts [hc d, (h1 i).2, (h2 b).2, hlim b])
  exact ⟨Tame.ite (hR.stop_meas e) (hR.stop_border e) (hR.last_tame e) h3,
    tendstoUniformly_ite _ h4⟩

variable [Fintype A] [CompactSpace J] [Nonempty J] [MeasurableSingletonClass Y]
  {Vbar : H → S → ℝ} {VLbar : S → ℝ}

/-- **One step of the loop** gives tame numbers again, and on ever finer grids it tends to that on
the continuum.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `m`, `ι`, `l`, `r`, `u`,
  `un`, `[l.IsCountablyGenerated]`, `hR`, `hr`, `hu`, `hun`: as in `tendsto_mean`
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
* `[Fintype E]`, `[Fintype D]`, `[Fintype I]`: the rule reads finitely many numbers of the state,
  means, and further numbers
* `[Fintype A]`: finitely many actions of the players
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `hζ`: `ζ` is positive
* `hp`: `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hV`: the counts of the players where the model ends are continuous
* `h1`: these counts are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: these numbers are positive

The result says that the numbers on the continuum are tame with counts away from 0, and gives a
uniform limit. -/
theorem tendsto_loopStep [Nonempty H] [Nonempty Ar] (hR : R.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hωr : 0 < m.ωr) (hr : TendstoUniformly (fun n z => r n z) id l)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) (hu : R.Good u) (hun : TendstoUniformly un u l) :
    R.Good (fun y => R.loopStep m (R.model.densAt m) id Vbar VLbar y u) ∧
      TendstoUniformly
        (fun n y => R.loopStep m (R.model.densOn m (r n)) (r n) Vbar VLbar y (un n))
        (fun y => R.loopStep m (R.model.densAt m) id Vbar VLbar y u) l := by
  have h2 := fun b => tendsto_law (m := m) hR hr hu hun b
  have h3 : TendstoUniformly (fun n => ofMetric (un n)) (ofMetric u) l :=
    hun.comp fun y : Option H × S => ((.inl y.1 : Option H ⊕ E), y.2)
  obtain ⟨h4, h5⟩ := WideOpen.tendsto_metricStep hR.model hζ hp hωr hr hV h1 hVL h0
    (isBehaviour_law (R := R) m id u) (fun b => (h2 b).1)
    (fun n => isBehaviour_law (R := R) m (r n) (un n)) (fun b => (h2 b).2) hu.base h3
  have h6 := fun e => tendsto_moreAt (m := m) hR hr hu hun (fun b => (h2 b).1)
    (φn := fun n => R.law m (r n) (un n)) (fun b => (h2 b).2) e
  refine ⟨⟨h4, fun e => (h6 e).1⟩, tendstoUniformly_copies.2 fun k => ?_⟩
  obtain o | e := k
  · exact tendstoUniformly_copies.1 h5 o
  · exact (h6 e).2

/-- **The solutions of the loop** on ever finer grids tend to the one on the continuum.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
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
* `[Fintype E]`, `[Fintype D]`, `[Fintype I]`: the rule reads finitely many numbers of the state,
  means, and further numbers
* `R`: the rule (implicit)
* `m`: the parameters of the metric (implicit)
* `ι`, `l`: the index and how it runs (implicit)
* `r`: the grids (implicit)
* `u`: the counts of the metric and the further numbers, at each state (implicit)
* `un`, `hun`: the numbers on the grids; from some index on they solve the loop there
* `[l.IsCountablyGenerated]`: it runs as in a sequence
* `[Fintype A]`: finitely many actions of the players
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `hR`: the conditions on the rule
* `hζ`: `ζ` is positive
* `hp`: `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hr`: the grids become ever finer
* `hk`: from some index on the grids keep the rank
* `hV`: the counts of the players where the model ends are continuous
* `h1`: these counts are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: these numbers are positive
* `hu`: the numbers on the continuum solve the loop

The result says that the numbers on the continuum are tame with counts away from 0, and gives a
uniform limit. -/
theorem tendsto_loop [Nonempty H] [Nonempty Ar] (hR : R.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hωr : 0 < m.ωr) (hr : TendstoUniformly (fun n z => r n z) id l)
    (hk : ∀ᶠ n in l, R.model.Keeps (r n)) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hu : ∀ y, u y = R.loopStep m (R.model.densAt m) id Vbar VLbar y u)
    (hun : ∀ᶠ n in l, ∀ y, un n y =
      R.loopStep m (R.model.densOn m (r n)) (r n) Vbar VLbar y (un n)) :
    R.Good u ∧ TendstoUniformly un u l := by
  classical
  obtain ⟨K, hK⟩ := hR.model.rank_lt
  have hconst : ∀ v : (Option H ⊕ E) × S → ℝ, TendstoUniformly (fun _ : ι => v) v l := fun v =>
    Metric.tendstoUniformly_iff.2 fun ε hε => Eventually.of_forall fun n x => by simpa using hε
  exact tendstoUniformly_solution (rank := fun y : (Option H ⊕ E) × S => R.model.rank y.2)
    (fun y => hK y.2) (F := R.loopStep m (R.model.densAt m) id Vbar VLbar)
    (Fn := fun n => R.loopStep m (R.model.densOn m (r n)) (r n) Vbar VLbar)
    (loopStep_local (WideOpen.lowers hR.model.fits hζ) hR.lowers)
    (hk.mono fun n hn => loopStep_local (WideOpen.lowersOn hR.model.fits hζ hn) (hR.lowers.on hn))
    hu hun (C := R.Good)
    (fun v hv => (tendsto_loopStep hR hζ hp hωr hr hV h1 hVL h0 hv (hconst v)).1)
    (fun v vn hv hvn => (tendsto_loopStep hR hζ hp hωr hr hV h1 hVL h0 hv hvn).2)
    (u := fun _ => 1) ⟨⟨fun _ => Tame.of_continuous continuous_const _, fun _ _ => le_rfl,
      1, one_pos, fun _ => le_rfl⟩, fun _ => Tame.of_continuous continuous_const _⟩

variable {φ : S → Ar → ℝ} {φn : ι → S → Ar → ℝ}

/-- **The numbers of the behaviours that follow the rule** on ever finer grids tend to those on the
continuum, uniformly in the state.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `m`, `ι`, `l`, `r`,
  `[l.IsCountablyGenerated]`, `[Fintype A]`, `Vbar`, `VLbar`, `hR`, `hζ`, `hp`, `hωr`, `hr`, `hk`,
  `hV`, `h1`, `hVL`, `h0`: as in `tendsto_loop`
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
* `[Fintype E]`, `[Fintype D]`, `[Fintype I]`: the rule reads finitely many numbers of the state,
  means, and further numbers
* `φ`, `hφ`: the robot's behaviour on the continuum; it follows the rule
* `φn`, `hφn`: its behaviours on the grids; from some index on they follow the rule there

The result says that the numbers on the continuum are tame with counts away from 0, and gives a
uniform limit. -/
theorem tendsto_numbers [Nonempty H] [Nonempty Ar] (hR : R.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hωr : 0 < m.ωr) (hr : TendstoUniformly (fun n z => r n z) id l)
    (hk : ∀ᶠ n in l, R.model.Keeps (r n)) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hφ : R.Follows m Vbar VLbar φ) (hφn : ∀ᶠ n in l, R.FollowsOn m (r n) Vbar VLbar (φn n)) :
    R.Good (R.numbers m Vbar VLbar φ) ∧
      TendstoUniformly (fun n => R.numbersOn m (r n) Vbar VLbar (φn n)) (R.numbers m Vbar VLbar φ)
        l := by
  refine tendsto_loop hR hζ hp hωr hr hk hV h1 hVL h0 (hφ.loop hR.model.fits hR.lowers hζ) ?_
  filter_upwards [hφn, hk] with n hn hrn
  exact hn.loop hR.model.fits hR.lowers hζ hp hrn

/-- **The behaviours that follow the rule on ever finer grids tend to the one that follows it on the
continuum**, uniformly over the states where the model goes on.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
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
* `[Fintype E]`, `[Fintype D]`, `[Fintype I]`: the rule reads finitely many numbers of the state,
  means, and further numbers
* `R`: the rule (implicit)
* `m`: the parameters of the metric (implicit)
* `ι`, `l`: the index and how it runs (implicit)
* `r`: the grids (implicit)
* `[l.IsCountablyGenerated]`: it runs as in a sequence
* `[Fintype A]`: finitely many actions of the players
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `φ`, `hφ`: the robot's behaviour on the continuum; it follows the rule
* `φn`, `hφn`: its behaviours on the grids; from some index on they follow the rule there
* `hR`: the conditions on the rule
* `hζ`: `ζ` is positive
* `hp`: `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hr`: the grids become ever finer
* `hk`: from some index on the grids keep the rank
* `hV`: the counts of the players where the model ends are continuous
* `h1`: these counts are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: these numbers are positive
* `b`: the robot's action

The result is a uniform limit. -/
theorem tendsto_follows [Nonempty H] [Nonempty Ar] (hR : R.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hωr : 0 < m.ωr) (hr : TendstoUniformly (fun n z => r n z) id l)
    (hk : ∀ᶠ n in l, R.model.Keeps (r n)) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hφ : R.Follows m Vbar VLbar φ) (hφn : ∀ᶠ n in l, R.FollowsOn m (r n) Vbar VLbar (φn n))
    (b : Ar) : TendstoUniformlyOn (fun n x => φn n x b) (fun x => φ x b) l R.model.terminalᶜ := by
  obtain ⟨h2, h3⟩ := tendsto_numbers hR hζ hp hωr hr hk hV h1 hVL h0 hφ hφn
  have h4 := (tendsto_law (m := m) hR hr h2 h3 b).2
  rw [Metric.tendstoUniformly_iff] at h4
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [h4 ε hε, hφn] with n hn hn' x hx
  rw [hφ.2 x hx, hn'.2 x hx]
  exact hn x

/-- **There are such behaviours**: one on the continuum and one on each grid that is fine enough,
and those on the grids tend to the one on the continuum.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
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
* `[Fintype E]`, `[Fintype D]`, `[Fintype I]`: the rule reads finitely many numbers of the state,
  means, and further numbers
* `R`: the rule (implicit)
* `m`: the parameters of the metric (implicit)
* `ι`, `l`: the index and how it runs (implicit)
* `r`: the grids (implicit)
* `[l.IsCountablyGenerated]`: it runs as in a sequence
* `[Fintype A]`: finitely many actions of the players
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `hR`: the conditions on the rule
* `hζ`: `ζ` is positive
* `hp`: `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hr`: the grids become ever finer
* `hk`: from some index on the grids keep the rank
* `hV`: the counts of the players where the model ends are continuous
* `h1`: these counts are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: these numbers are positive

The result is the existence of such behaviours, with the uniform limit. -/
theorem exists_tendsto_follows [Nonempty H] [Nonempty Ar] (hR : R.Ok) (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) (hωr : 0 < m.ωr) (hr : TendstoUniformly (fun n z => r n z) id l)
    (hk : ∀ᶠ n in l, R.model.Keeps (r n)) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x) :
    ∃ (φ : S → Ar → ℝ) (φn : ι → S → Ar → ℝ), R.Follows m Vbar VLbar φ ∧
      (∀ᶠ n in l, R.FollowsOn m (r n) Vbar VLbar (φn n)) ∧
        ∀ b, TendstoUniformlyOn (fun n x => φn n x b) (fun x => φ x b) l R.model.terminalᶜ := by
  classical
  obtain ⟨φ, hφ⟩ := exists_follows hR.model.fits hR.lowers hζ Vbar VLbar
  have h2 : ∀ n, ∃ ψ : S → Ar → ℝ, R.model.Keeps (r n) → R.FollowsOn m (r n) Vbar VLbar ψ :=
    fun n => by
      by_cases h : R.model.Keeps (r n)
      · obtain ⟨ψ, hψ⟩ := exists_followsOn hR.model.fits hR.lowers hζ hp h Vbar VLbar
        exact ⟨ψ, fun _ => hψ⟩
      · exact ⟨fun _ _ => 0, fun h' => absurd h' h⟩
  choose φn hφn using h2
  have h3 := hk.mono hφn
  exact ⟨φ, φn, hφ, h3, tendsto_follows hR hζ hp hωr hr hk hV h1 hVL h0 hφ h3⟩

/-- The numbers of the behaviour that follows the rule on the continuum are tame, and the counts
stay away from 0.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `m`, `[Fintype A]`,
  `Vbar`, `VLbar`, `φ`, `hR`, `hζ`, `hp`, `hωr`, `hV`, `h1`, `hVL`, `h0`, `hφ`: as in
  `tendsto_follows`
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
* `[Fintype E]`, `[Fintype D]`, `[Fintype I]`: the rule reads finitely many numbers of the state,
  means, and further numbers

The result says that they are numbers of this kind. -/
theorem good_numbers [Nonempty H] [Nonempty Ar] (hR : R.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x) (hφ : R.Follows m Vbar VLbar φ) :
    R.Good (R.numbers m Vbar VLbar φ) := by
  obtain ⟨s⟩ := nonempty_simpleFunc Y
  exact (tendsto_loop (l := (⊥ : Filter Unit)) (r := fun _ => s) (un := fun _ _ => 0) hR hζ hp
    hωr (fun _ _ => eventually_bot) eventually_bot hV h1 hVL h0
    (hφ.loop hR.model.fits hR.lowers hζ) eventually_bot).1

/-- **The behaviour that follows the rule on the continuum is continuous** at each state that is
neither in the closure of the states where the model ends nor on the border.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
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
* `[Fintype E]`, `[Fintype D]`, `[Fintype I]`: the rule reads finitely many numbers of the state,
  means, and further numbers
* `R`: the rule (implicit)
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many actions of the players
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `φ`, `hφ`: the robot's behaviour on the continuum; it follows the rule
* `hR`: the conditions on the rule
* `hζ`: `ζ` is positive
* `hp`: `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hV`: the counts of the players where the model ends are continuous
* `h1`: these counts are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: these numbers are positive
* `x`: a state (implicit)
* `hx`: it is not in the closure of the states where the model ends
* `hb`: it is not on the border
* `b`: the robot's action

The result is a continuity at a point. -/
theorem continuousAt_follows [Nonempty H] [Nonempty Ar] (hR : R.Ok) (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x) (hφ : R.Follows m Vbar VLbar φ) {x : S}
    (hx : x ∉ closure R.model.terminal) (hb : x ∉ R.model.border) (b : Ar) :
    ContinuousAt (fun x => φ x b) x := by
  obtain ⟨s⟩ := nonempty_simpleFunc Y
  have h2 := good_numbers hR hζ hp hωr hV h1 hVL h0 hφ
  have h3 := (tendsto_law (m := m) (l := (⊥ : Filter Unit)) (r := fun _ => s)
    (un := fun _ _ => 0) hR (fun _ _ => eventually_bot) h2 (fun _ _ => eventually_bot) b).1.cont
      x hb
  refine h3.congr ?_
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
  exact (congrFun (hφ.2 y fun h => hy (subset_closure h)) b).symm

end WideRule

end SafeAgents
