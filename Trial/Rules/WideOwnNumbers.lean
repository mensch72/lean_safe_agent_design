import Trial.Rules.WideOwn
import Trial.Power.WideMeasurable

/-!
# The numbers of a behaviour that is only measurable

If a robot picks one of several solutions at each state, its behaviour can jump anywhere. This file
shows what remains true of the numbers that belong to it.

* `Sound`: numbers that are bounded and measurable, with counts of at least 1 and a lack of power
  that stays away from 0. So the levels are bounded and measurable, too (`Sound.levels`).
* **`sound_numbers`**: the numbers of every measurable behaviour are sound.
* `tame_present`, `present_away`: from sound numbers at the next state one gets, for all
  probabilities at the present state together, bounded and measurable numbers there, and the lack of
  power stays away from 0.
* `continuous_present`, `continuous_levels`: at one state they depend continuously on the
  probabilities that the robot takes there. `measurable_levels`: for given probabilities the levels
  are measurable in the state.
* `lowAt_split`: the lack of power at a state is a mean over the robot's actions of two parts: the
  present lack times the discounted stay (`stayPart`), and the later lack (`laterPart`).

`WideOwn.Ok` has the conditions on how the rule reads the present levels. The behaviour that is
picked is built from these facts in `Trial/Rules/WideOwnPick.lean`.
-/

namespace SafeAgents

open MeasureTheory WideGrid Constrained Set Filter
open WideOpen (probs)

/-- **The conditions on how a rule reads the present levels.**

* `H`: the players (implicit)
* `S`: the states (implicit)
* `E`: the names of the further numbers (implicit)
* `D`: the names of the numbers that a state holds (implicit)
* `[MeasurableSpace S]`: the sets of states that have a measure
* `o`: how the rule reads the present levels

Its fields are the conditions. -/
structure WideOwn.Ok {H S E D : Type} [MeasurableSpace S] (o : WideOwn H S E D) : Prop where
  /-- what the rule reads is measurable in the state and the levels -/
  own_meas : ∀ d, Measurable fun p : S × (Option H ⊕ E → ℝ) => o.own p.1 p.2 d
  /-- and continuous in the levels -/
  own_cont : ∀ x d, Continuous fun w => o.own x w d
  /-- the picking numbers are continuous -/
  crit_cont : ∀ c ∈ o.crit, Continuous c
  /-- and determine what the rule reads -/
  separates : o.Separates

namespace WideRule

variable {H A Ar J S Y E D I : Type} [MeasurableSpace Y] {R : WideRule H A Ar J S Y E D I}
  {o : WideOwn H S E D} {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
  {u : (Option H ⊕ E) × S → ℝ}

/-- **Sound numbers**: bounded and measurable, with the bounds from below that the levels need.

* `H`, `S`, `E`, `[MeasurableSpace S]`: as in `Ok`
* `[TopologicalSpace S]`: nearness of states
* `u`: the numbers at each state

Its fields are the conditions. -/
structure Sound [TopologicalSpace S] [MeasurableSpace S] (u : (Option H ⊕ E) × S → ℝ) : Prop where
  /-- each of them is bounded and measurable -/
  tame : ∀ k, Tame univ fun x => u (k, x)
  /-- counts are at least 1 -/
  one_le : ∀ h x, 1 ≤ u (.inl (some h), x)
  /-- the lack of power stays away from 0 -/
  away : ∃ c, 0 < c ∧ ∀ x, c ≤ u (.inl none, x)

/-- The level of a bounded measurable lack of power is bounded and measurable, if the lack stays
away from 0.

* `X`, `[TopologicalSpace X]`, `[MeasurableSpace X]`: what everything depends on, with its nearness
  and its measurable sets
* `η`: the parameter of the level
* `f`, `hf`: the lack of power; it is bounded and measurable
* `c`, `hc`, `h`: a positive number that the lack does not fall below

The result says that a function is bounded and measurable. -/
theorem levelL_tame {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (η : ℝ) {f : X → ℝ}
    (hf : Tame univ f) {c : ℝ} (hc : 0 < c) (h : ∀ x, c ≤ f x) :
    Tame univ fun x => levelL η (f x) :=
  tame_comp_ge (κ := Unit) (g := fun v => levelL η (v ())) (f := fun _ => f)
    (WideModel.continuousOn_levelL η hc ()) (fun _ => hf) fun _ => h

/-- The power that belongs to a bounded measurable count is bounded and measurable, if the count is
at least 1.

* `X`, `[TopologicalSpace X]`, `[MeasurableSpace X]`, `f`, `hf`: as in `levelL_tame`
* `ζ`: the parameter of the power
* `h`: the count; it is bounded and measurable, and at least 1

The result says that a function is bounded and measurable. -/
theorem levelI_tame {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (ζ : ℝ) {f : X → ℝ}
    (hf : Tame univ f) (h : ∀ x, 1 ≤ f x) : Tame univ fun x => levelI ζ (f x) :=
  tame_comp_ge (κ := Unit) (g := fun v => levelI ζ (v ())) (f := fun _ => f)
    (WideModel.continuousOn_levelI ζ one_pos ()) (fun _ => hf) fun _ => h

variable [TopologicalSpace S] [MeasurableSpace S]

/-- The levels that belong to sound numbers are bounded and measurable.

* `H`: the players (implicit)
* `S`: the states (implicit)
* `E`: the names of the further numbers (implicit)
* `m`: the parameters of the metric (implicit)
* `u`, `hu`: the numbers at each state; they are sound
* `[TopologicalSpace S]`: nearness of states
* `[MeasurableSpace S]`: the sets of states that have a measure
* `k`: which level

The result says that a function is bounded and measurable. -/
theorem Sound.levels (hu : Sound u) (k : Option H ⊕ E) : Tame univ fun x => levels m u x k := by
  rcases k with (_ | h) | e
  · obtain ⟨c, hc, h1⟩ := hu.away
    exact levelL_tame m.η (hu.tame _) hc h1
  · exact levelI_tame m.ζ (hu.tame _) (hu.one_le h)
  · exact hu.tame _

variable [Fintype Ar] [TopologicalSpace J] [CompactSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S] [PseudoMetricSpace Y] [CompactSpace Y]
  [BorelSpace Y]

omit [Fintype Ar] in
/-- The means that the rule reads are bounded and measurable in the state, for sound numbers.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `R`: the rule (implicit)
* `m`: the parameters of the metric (implicit)
* `u`, `hu`: the numbers at each state, read at the next one; they are sound
* `[TopologicalSpace J]`: nearness of ways to aim
* `[BorelSpace Y]`: the measurable sets of landings are the Borel sets
* `[Fintype H]`: finitely many players
* `[Fintype E]`: finitely many further numbers
* `[Fintype Ar]`: finitely many actions of the robot
* `hR`: the conditions on the rule
* `i`: the name of the mean

The result says that a function is bounded and measurable. -/
theorem tame_mean [Fintype H] [Fintype E] [Fintype Ar] (hR : R.Ok) (hu : Sound u) (i : I) :
    Tame univ fun x => R.mean m id u x i := by
  have h1 : Tame univ fun x => R.read i (levels m u x) :=
    tame_comp (hR.read_cont i) fun k => hu.levels k
  have h2 := hR.model.lands.tame_integral
    (K := fun x z => R.dens i x z * R.weigh i x z) ((hR.dens_cont i).mul (hR.weigh_cont i)) h1
  have e : (fun x => R.mean m id u x i) = fun x => ∫ z, R.dens i x z * R.weigh i x z *
      R.read i (levels m u (R.model.next x z)) ∂R.model.vol x := funext fun x =>
    integral_congr_ae (Eventually.of_forall fun z => (mul_assoc _ _ _).symm)
  rw [e]
  exact h2

omit [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S] in
/-- The mean of the lack of power after an action stays away from 0.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `u`,
  `[MeasurableSpace S]`, `[Fintype Ar]`, `[TopologicalSpace J]`, `[BorelSpace Y]`, `hR`, `hu`: as in
  `tame_mean`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`: the states form a compact space

The result is a positive number and an inequality for all states and actions. -/
theorem mean_away (hR : R.Ok) (hu : Sound u) : ∃ c, 0 < c ∧ ∀ x b,
    c ≤ R.model.meanAt id (ofMetric u) x b := by
  classical
  obtain ⟨c, hc, h1⟩ := hu.away
  obtain ⟨M, hM⟩ := (hu.tame (.inl none)).bdd
  refine ⟨min c 1, lt_min hc one_pos, fun x b => ?_⟩
  unfold WideOpen.meanAt
  split_ifs with hx
  · exact min_le_right _ _
  · exact (min_le_left _ _).trans (WideModel.le_mean_move (hR.model.under_one b) b hx
      ((hu.tame (.inl none)).meas.comp (hR.model.lands.next_meas x)) (fun z => hM _)
        fun z _ => h1 _)

/-- The values of the actions are bounded and measurable in the state, for sound numbers.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `m`, `u`,
  `[Fintype Ar]`, `[TopologicalSpace J]`, `[BorelSpace Y]`, `hR`, `hu`: as in `tame_mean`
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `b`: the robot's action

The result says that a function is bounded and measurable. -/
theorem tame_value (hR : R.Ok) (hu : Sound u) (b : Ar) :
    Tame univ fun x => R.value m id u x b := by
  classical
  obtain ⟨c, hc, h1⟩ := mean_away hR hu
  refine levelL_tame m.η ?_ hc fun x => h1 x b
  exact Tame.ite hR.model.end_meas (subset_univ _) (Tame.of_continuous continuous_const _)
    (hR.model.lands.tame_integral (hR.model.move_cont b) (hu.tame (.inl none)))

omit [Fintype Ar] [TopologicalSpace J] [CompactSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S] in
/-- A bounded measurable function of the state is one of the pair of probabilities and state.

* `S`: the states (implicit)
* `[TopologicalSpace S]`: nearness of states
* `[MeasurableSpace S]`: the sets of states that have a measure
* `P`, `[TopologicalSpace P]`, `[MeasurableSpace P]`: the first entries of the pairs, with their
  nearness and their measurable sets
* `f`, `hf`: a function of the state; it is bounded and measurable

The result says that a function is bounded and measurable. -/
theorem tame_snd {P : Type*} [TopologicalSpace P] [MeasurableSpace P] {f : S → ℝ}
    (hf : Tame univ f) : Tame univ fun p : P × S => f p.2 :=
  ⟨hf.bdd.imp fun _ h p => h p.2, hf.meas.comp measurable_snd, fun p hp => absurd (mem_univ p) hp⟩

variable [Fintype A] [Fintype H] [CompactSpace J]

omit [Fintype H] in
/-- The counts at a state are bounded and measurable in the pair of the present probabilities and
the state.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `R`: the rule (implicit)
* `m`: the parameters of the metric (implicit)
* `Vbar`: the counts of the players where the model ends (implicit)
* `u`, `hu`: the numbers at each state, read at the next one; they are sound
* `[Fintype Ar]`: finitely many actions of the robot
* `[BorelSpace Y]`: the measurable sets of landings are the Borel sets
* `[Fintype A]`: finitely many actions of the players
* `hR`: the conditions on the rule
* `hζ`: `ζ` is positive
* `hV`: the counts of the players where the model ends are continuous
* `h`: a player

The result says that a function is bounded and measurable. -/
theorem tame_countAt (hR : R.Ok) (hζ : 0 < m.ζ) (hV : ∀ h, Continuous (Vbar h)) (hu : Sound u)
    (h : H) : Tame univ fun p : probs Ar × S =>
      R.model.countAt (R.model.densAt m) id Vbar p.1 h p.2 (ofMetric u) := by
  classical
  refine Tame.ite (T := Prod.snd ⁻¹' R.model.terminal) (measurable_snd hR.model.end_meas)
    (subset_univ _) (Tame.of_continuous ((hV h).comp continuous_snd) _) ?_
  exact tame_comp (κ := Unit) (g := fun v => 1 + v ()) (by fun_prop) fun _ =>
    (hR.model.lands.comp (π := (Prod.snd : probs Ar × S → S)) continuous_snd).tame_integral
      (K := fun p z => R.model.densAt m p.1 h p.2 z) (WideOpen.continuous_densAt hR.model hζ h)
      (hu.tame (.inl (some h)))

omit [CompactSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S] [Fintype H]
  [CompactSpace J] in
/-- The counts at a state are at least 1.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `m`, `Vbar`, `u`,
  `[TopologicalSpace S]`, `[MeasurableSpace S]`, `[Fintype Ar]`, `[TopologicalSpace J]`,
  `[BorelSpace Y]`, `[Fintype A]`, `hR`, `hu`, `h`: as in `tame_countAt`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `hp`: `p₀` is positive
* `h1`: the counts of the players where the model ends are at least 1
* `q`: the probabilities of the robot's actions at the state
* `x`: the state

The result is an inequality. -/
theorem one_le_count (hR : R.Ok) (hp : 0 < m.p₀) (h1 : ∀ h x, 1 ≤ Vbar h x) (hu : Sound u)
    (q : probs Ar) (h : H) (x : S) :
    1 ≤ R.model.countAt (R.model.densAt m) id Vbar q h x (ofMetric u) :=
  WideOpen.one_le_countAt hR.model hp h1 (fun h x => zero_le_one.trans (hu.one_le h x)) q h x

omit [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S] [Fintype H] in
/-- At one state the counts are continuous in the present probabilities.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `m`, `Vbar`, `u`,
  `[MeasurableSpace S]`, `[Fintype Ar]`, `[BorelSpace Y]`, `[Fintype A]`, `hR`, `hζ`, `hu`, `h`: as
  in `tame_countAt`
* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`: the states form a compact space
* `x`: the state

The result is a continuous function. -/
theorem continuous_countAt (hR : R.Ok) (hζ : 0 < m.ζ) (hu : Sound u) (h : H) (x : S) :
    Continuous fun q : probs Ar =>
      R.model.countAt (R.model.densAt m) id Vbar q h x (ofMetric u) := by
  unfold WideOpen.countAt
  split_ifs with hx
  · exact continuous_const
  · have := hR.model.lands.steady.finite x
    obtain ⟨B, hB⟩ := WideOpen.exists_densAt_le (m := m) hR.model hζ h
    obtain ⟨M, hM⟩ := (hu.tame (.inl (some h))).bdd
    refine continuous_const.add (continuous_of_dominated (bound := fun _ => |B| * |M|)
      (fun q => ?_) (fun q => Eventually.of_forall fun z => ?_) (integrable_const _)
      (Eventually.of_forall fun z => ?_))
    · exact ((WideOpen.measurable_densAt hR.model hζ h q x).mul
        ((hu.tame (.inl (some h))).meas.comp (hR.model.lands.next_meas x))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((hB q x z).trans (le_abs_self B)) ((hM _).trans (le_abs_self M))
        (abs_nonneg _) (abs_nonneg _)
    · exact ((WideOpen.continuous_densAt (m := m) hR.model hζ h).comp
        (f := fun q : probs Ar => ((q, x), z)) (by fun_prop)).mul continuous_const

omit [TopologicalSpace S] [MeasurableSpace S] [Fintype Ar] [TopologicalSpace J] [CompactSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S] [PseudoMetricSpace Y] [CompactSpace Y]
  [BorelSpace Y] [Fintype A] [CompactSpace J] in
/-- The lack of power that belongs to bounded counts stays away from 0.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `R`: the rule (implicit)
* `m`: the parameters of the metric (implicit)
* `hw`: the weights of the players are positive
* `M`: a bound of the count of each player

The result is a positive number that the lack does not fall below. -/
theorem exists_lowFor_ge [Nonempty H] (hw : ∀ h, 0 < R.model.humans h) (M : H → ℝ) :
    ∃ c, 0 < c ∧ ∀ v : H → ℝ, (∀ h, 1 ≤ v h) → (∀ h, v h ≤ M h) → c ≤ R.model.lowFor m v := by
  have hK : IsCompact (Set.pi univ fun h => Icc 1 (M h)) := isCompact_univ_pi fun h => isCompact_Icc
  rcases (Set.pi univ fun h => Icc 1 (M h)).eq_empty_or_nonempty with h0 | h0
  · exact ⟨1, one_pos, fun v h1 h2 => absurd (h0 ▸ fun h _ => ⟨h1 h, h2 h⟩ :
      v ∈ (∅ : Set (H → ℝ))) (Set.notMem_empty v)⟩
  · obtain ⟨v₀, -, h1⟩ := hK.exists_isMinOn h0
      ((WideOpen.continuousOn_low m hw one_pos).mono fun v hv h => (hv h (mem_univ h)).1)
    exact ⟨_, Real.rpow_pos_of_pos two_pos _, fun v h2 h3 => h1 fun h _ => ⟨h2 h, h3 h⟩⟩

/-- The mean of the discounted length of the present stay, for an action.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `R`: the rule
* `m`: the parameters of the metric
* `x`: the state
* `b`: the robot's action

The result is a number. -/
noncomputable def stayPart (R : WideRule H A Ar J S Y E D I) (m : MetricPar) (x : S) (b : Ar) : ℝ :=
  ∫ z, R.model.move b x z * stayExp m.ωr (R.model.dur b x z) ∂R.model.vol x

/-- The mean of the discounted later lack of power, for an action.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `m`, `x`, `b`: as in
  `stayPart`
* `u`: the numbers at each state, read at the next one

The result is a number. -/
noncomputable def laterPart (R : WideRule H A Ar J S Y E D I) (m : MetricPar)
    (u : (Option H ⊕ E) × S → ℝ) (x : S) (b : Ar) : ℝ :=
  ∫ z, R.model.move b x z * expFactor m.ωr (R.model.dur b x z) *
    u (.inl none, R.model.next x z) ∂R.model.vol x

omit [Fintype Ar] [CompactSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
  [Fintype A] [Fintype H] [CompactSpace J] in
/-- The mean over the landings that belongs to an action is the present lack of power times
`stayPart`, plus `laterPart`.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `m`, `u`,
  `[TopologicalSpace S]`, `[MeasurableSpace S]`, `[TopologicalSpace J]`, `[BorelSpace Y]`, `hR`,
  `hu`: as in `tame_mean`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `x`: the state
* `b`: the robot's action
* `low`: the present lack of power

The result is an equality. -/
theorem stay_split (hR : R.Ok) (hu : Sound u) (x : S) (b : Ar) (low : ℝ) :
    ∫ z, R.model.move b x z * (stayExp m.ωr (R.model.dur b x z) * low +
      expFactor m.ωr (R.model.dur b x z) * u (.inl none, R.model.next x z)) ∂R.model.vol x =
        low * R.stayPart m x b + R.laterPart m u x b := by
  have := hR.model.lands.steady.finite x
  have hx : Continuous fun z : Y => (x, z) := by fun_prop
  have h1 := (hR.model.move_cont b).comp hx
  have h2 := (hR.model.dur_cont b).comp hx
  obtain ⟨M, hM⟩ := (hu.tame (.inl none)).bdd
  have h3 : Integrable (fun z => R.model.move b x z * stayExp m.ωr (R.model.dur b x z))
      (R.model.vol x) := (h1.mul ((continuous_stayExp m.ωr).comp
    h2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h4 : Integrable (fun z => R.model.move b x z * expFactor m.ωr (R.model.dur b x z) *
      u (.inl none, R.model.next x z)) (R.model.vol x) :=
    ((h1.mul ((continuous_expFactor m.ωr).comp h2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).mul_bdd (c := M)
        ((hu.tame (.inl none)).meas.comp (hR.model.lands.next_meas x)).aestronglyMeasurable
          (Eventually.of_forall fun z => hM _)
  unfold stayPart laterPart
  rw [← integral_const_mul, ← integral_add (h3.const_mul low) h4]
  exact integral_congr_ae (Eventually.of_forall fun z => by ring)

omit [Fintype Ar] [Fintype A] [Fintype H] [CompactSpace J] in
/-- The mean of the discounted length of the stay is bounded and measurable in the state.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `m`,
  `[TopologicalSpace J]`, `[BorelSpace Y]`, `hR`: as in `tame_mean`
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `b`: the robot's action

The result says that a function is bounded and measurable. -/
theorem tame_stayPart (hR : R.Ok) (b : Ar) : Tame univ fun x => R.stayPart m x b := by
  have h := hR.model.lands.tame_integral
    (K := fun x z => R.model.move b x z * stayExp m.ωr (R.model.dur b x z))
    ((hR.model.move_cont b).mul ((continuous_stayExp m.ωr).comp (hR.model.dur_cont b)))
    (u := fun _ => 1) (Tame.of_continuous continuous_const _)
  simp only [mul_one] at h
  exact h

omit [Fintype Ar] [Fintype A] [Fintype H] [CompactSpace J] in
/-- The mean of the discounted later lack of power is bounded and measurable in the state, for sound
numbers.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `m`, `u`,
  `[TopologicalSpace J]`, `[BorelSpace Y]`, `hR`, `hu`: as in `tame_mean`
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `b`: the robot's action

The result says that a function is bounded and measurable. -/
theorem tame_laterPart (hR : R.Ok) (hu : Sound u) (b : Ar) :
    Tame univ fun x => R.laterPart m u x b :=
  hR.model.lands.tame_integral
    (K := fun x z => R.model.move b x z * expFactor m.ωr (R.model.dur b x z))
    ((hR.model.move_cont b).mul ((continuous_expFactor m.ωr).comp (hR.model.dur_cont b)))
    (hu.tame (.inl none))

omit [CompactSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S] [Fintype A]
  [CompactSpace J] in
open Classical in
/-- **The lack of power at a state** is a mean over the actions: the present lack times `stayPart`,
plus `laterPart`.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `m`, `u`,
  `[TopologicalSpace S]`, `[MeasurableSpace S]`, `[Fintype Ar]`, `[TopologicalSpace J]`,
  `[BorelSpace Y]`, `[Fintype H]`, `hR`, `hu`: as in `tame_mean`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `x`: the state
* `q`: the probabilities of the robot's actions at the state
* `v`: the present counts of the players

The result is an equality. -/
theorem lowAt_split (hR : R.Ok) (hu : Sound u) (x : S) (q : Ar → ℝ) (v : H → ℝ) :
    R.model.lowAt m id VLbar q x v (ofMetric u) = if x ∈ R.model.terminal then VLbar x else
      ∑ b, q b * (R.model.lowFor m v * R.stayPart m x b + R.laterPart m u x b) := by
  unfold WideOpen.lowAt
  split_ifs with hx
  · rfl
  · exact Finset.sum_congr rfl fun b _ => congrArg (q b * ·) (stay_split hR hu x b _)

/-- The present lack of power is bounded and measurable in the pair of the present probabilities and
the state.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `m`, `Vbar`, `u`,
  `[Fintype Ar]`, `[BorelSpace Y]`, `[Fintype A]`, `hR`, `hζ`, `hV`, `hu`: as in `tame_countAt`
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `hp`: `p₀` is positive
* `h1`: the counts of the players where the model ends are at least 1

The result says that a function is bounded and measurable. -/
theorem tame_lowFor [Nonempty H] (hR : R.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hu : Sound u) :
    Tame univ fun p : probs Ar × S => R.model.lowFor m fun h =>
      R.model.countAt (R.model.densAt m) id Vbar p.1 h p.2 (ofMetric u) :=
  tame_comp_ge (WideOpen.continuousOn_low m hR.model.humans_pos one_pos)
    (fun h => tame_countAt hR hζ hV hu h) fun h p => one_le_count hR hp h1 hu p.1 h p.2

omit [TopologicalSpace S] [MeasurableSpace S] [TopologicalSpace J] [CompactSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S] [PseudoMetricSpace Y] [CompactSpace Y]
  [BorelSpace Y] [Fintype A] [Fintype H] [CompactSpace J] in
/-- Finite sums of products of bounded measurable functions, in the form of `lowAt_split`, are
bounded and measurable.

* `X`, `[TopologicalSpace X]`, `[MeasurableSpace X]`, `f`, `hf`: as in `levelL_tame`
* `Ar`: the robot's actions (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `q`, `s`, `t`, `hq`, `hs`, `ht`: the functions; they are bounded and measurable

The result says that a function is bounded and measurable. -/
theorem tame_mix {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {q s t : Ar → X → ℝ}
    {f : X → ℝ} (hq : ∀ b, Tame univ (q b)) (hf : Tame univ f) (hs : ∀ b, Tame univ (s b))
    (ht : ∀ b, Tame univ (t b)) :
    Tame univ fun x => ∑ b, q b x * (f x * s b x + t b x) :=
  tame_comp (κ := Ar ⊕ Unit ⊕ Ar ⊕ Ar) (g := fun v => ∑ b, v (.inl b) *
    (v (.inr (.inl ())) * v (.inr (.inr (.inl b))) + v (.inr (.inr (.inr b))))) (by fun_prop)
    (f := Sum.elim q (Sum.elim (fun _ => f) (Sum.elim s t))) (by
      rintro (b | _ | b | b)
      exacts [hq b, hf, hs b, ht b])

/-- The lack of power at a state is bounded and measurable in the pair of the present probabilities
and the state.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `m`, `Vbar`, `u`,
  `[Fintype Ar]`, `[BorelSpace Y]`, `[Fintype A]`, `hR`, `hζ`, `hV`, `hu`: as in `tame_countAt`
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `hp`: `p₀` is positive
* `h1`: the counts of the players where the model ends are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous

The result says that a function is bounded and measurable. -/
theorem tame_lowAt [Nonempty H] (hR : R.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (hu : Sound u) : Tame univ fun p : probs Ar × S => R.model.lowAt m id VLbar p.1 p.2 (fun h =>
      R.model.countAt (R.model.densAt m) id Vbar p.1 h p.2 (ofMetric u)) (ofMetric u) := by
  classical
  simp only [lowAt_split hR hu]
  refine Tame.ite (T := Prod.snd ⁻¹' R.model.terminal) (measurable_snd hR.model.end_meas)
    (subset_univ _) (Tame.of_continuous (hVL.comp continuous_snd) _) ?_
  exact tame_mix (q := fun b p => p.1.1 b) (fun b => Tame.of_continuous
      (((continuous_apply b).comp continuous_subtype_val).comp continuous_fst) _)
    (tame_lowFor hR hζ hp hV h1 hu) (fun b => tame_snd (tame_stayPart hR b))
    fun b => tame_snd (tame_laterPart hR hu b)

omit [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S] in
/-- At one state the lack of power is continuous in the present probabilities.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `m`, `Vbar`, `u`,
  `[MeasurableSpace S]`, `[Fintype Ar]`, `[BorelSpace Y]`, `[Fintype A]`, `hR`, `hζ`, `hu`: as in
  `tame_countAt`
* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`: the states form a compact space
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `hp`: `p₀` is positive
* `h1`: the counts of the players where the model ends are at least 1
* `x`: the state

The result is a continuous function. -/
theorem continuous_lowAt [Nonempty H] (hR : R.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hu : Sound u) (x : S) : Continuous fun q : probs Ar =>
      R.model.lowAt m id VLbar q x (fun h =>
        R.model.countAt (R.model.densAt m) id Vbar q h x (ofMetric u)) (ofMetric u) := by
  classical
  simp only [lowAt_split hR hu]
  split_ifs with hx
  · exact continuous_const
  · have h2 : Continuous fun q : probs Ar => R.model.lowFor m fun h =>
        R.model.countAt (R.model.densAt m) id Vbar q h x (ofMetric u) :=
      (WideOpen.continuousOn_low m hR.model.humans_pos one_pos).comp_continuous
        (continuous_pi fun h => continuous_countAt hR hζ hu h x)
          fun q h => one_le_count hR hp h1 hu q h x
    exact continuous_finsetSum _ fun b _ => ((continuous_apply b).comp continuous_subtype_val).mul
      ((h2.mul continuous_const).add continuous_const)

variable [Fintype E] [Fintype D] [Fintype I]

/-- A continuous function of the four lists of numbers that a step reads is bounded and measurable,
if these are.

* `Ar`, `D`, `I`, `[Fintype Ar]`: as in `tame_mean`
* `[Fintype D]`, `[Fintype I]`: the lists are finite
* `X`, `[TopologicalSpace X]`, `[MeasurableSpace X]`: what everything depends on, with its nearness
  and its measurable sets
* `g`, `hg`: what is made of the numbers; it is continuous
* `d`, `i`, `v`, `q`, `hd`, `hi`, `hv`, `hq`: the four lists of numbers; they are bounded and
  measurable

The result says that a function is bounded and measurable. -/
theorem tame_step {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {g : (D → ℝ) × (I → ℝ) × (Ar → ℝ) × (Ar → ℝ) → ℝ} (hg : Continuous g) {d : D → X → ℝ}
    {i : I → X → ℝ} {v q : Ar → X → ℝ} (hd : ∀ j, Tame univ (d j)) (hi : ∀ j, Tame univ (i j))
    (hv : ∀ b, Tame univ (v b)) (hq : ∀ b, Tame univ (q b)) :
    Tame univ fun x => g (fun j => d j x, fun j => i j x, fun b => v b x, fun b => q b x) :=
  tame_comp (κ := D ⊕ I ⊕ Ar ⊕ Ar) (g := fun w => g (fun j => w (.inl j), fun j =>
    w (.inr (.inl j)), fun b => w (.inr (.inr (.inl b))), fun b => w (.inr (.inr (.inr b)))))
    (hg.comp (by fun_prop)) (f := Sum.elim d (Sum.elim i (Sum.elim v q))) (by
      rintro (j | j | b | b)
      exacts [hd j, hi j, hv b, hq b])

omit [Fintype A] [CompactSpace J] in
/-- A further number at a state is bounded and measurable in the pair of the present probabilities
and the state.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `m`, `u`,
  `[Fintype Ar]`, `[TopologicalSpace J]`, `[BorelSpace Y]`, `[Fintype H]`, `hR`, `hu`: as in
  `tame_mean`
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[Fintype E]`, `[Fintype D]`, `[Fintype I]`: the rule reads finitely many numbers of the state,
  means, and further numbers
* `e`: the name of the further number

The result says that a function is bounded and measurable. -/
theorem tame_moreAt (hR : R.Ok) (hu : Sound u) (e : E) :
    Tame univ fun p : probs Ar × S => R.moreAt m id p.1 e p.2 u := by
  classical
  refine Tame.ite (T := Prod.snd ⁻¹' R.stop e) (measurable_snd (hR.stop_meas e))
    (subset_univ _) (tame_snd ⟨(hR.last_tame e).bdd, (hR.last_tame e).meas, fun x hx =>
      absurd (mem_univ x) hx⟩) ?_
  exact tame_step (hR.step_cont e) (d := fun d (p : probs Ar × S) => R.held d p.2)
    (i := fun i p => R.mean m id u p.2 i) (v := fun b p => R.value m id u p.2 b)
    (q := fun b p => p.1.1 b)
    (fun d => tame_snd ⟨(hR.held_tame d).bdd, (hR.held_tame d).meas, fun x hx =>
      absurd (mem_univ x) hx⟩)
    (fun i => tame_snd (tame_mean hR hu i)) (fun b => tame_snd (tame_value hR hu b))
    fun b => Tame.of_continuous (((continuous_apply b).comp continuous_subtype_val).comp
      continuous_fst) _

omit [CompactSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S] [CompactSpace Y]
  [BorelSpace Y] [Fintype A] [Fintype H] [CompactSpace J] [Fintype E] [Fintype D] [Fintype I] in
/-- At one state a further number is continuous in the present probabilities.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `m`,
  `[TopologicalSpace S]`, `[MeasurableSpace S]`, `[Fintype Ar]`, `[TopologicalSpace J]`,
  `[PseudoMetricSpace Y]`, `hR`, `u`: as in `tame_mean`
* `e`: the name of the further number
* `x`: the state

The result is a continuous function. -/
theorem continuous_moreAt (hR : R.Ok) (u : (Option H ⊕ E) × S → ℝ) (e : E) (x : S) :
    Continuous fun q : probs Ar => R.moreAt m id q e x u := by
  unfold moreAt
  split_ifs with hx
  · exact continuous_const
  · exact (hR.step_cont e).comp (f := fun q : probs Ar => ((fun d => R.held d x),
      R.mean m id u x, R.value m id u x, q.1)) (by fun_prop)

variable [Nonempty H]

/-- **The numbers at a state are bounded and measurable** in the pair of the present probabilities
and the state.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype E]`, `[Fintype D]`, `[Fintype I]`: the rule reads finitely many numbers of the state,
  means, and further numbers
* `R`: the rule (implicit)
* `m`: the parameters of the metric (implicit)
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `u`, `hu`: the numbers at each state, read at the next one; they are sound
* `[Fintype Ar]`: finitely many actions of the robot
* `[BorelSpace Y]`: the measurable sets of landings are the Borel sets
* `[Fintype A]`: finitely many actions of the players
* `hR`: the conditions on the rule
* `hζ`: `ζ` is positive
* `hp`: `p₀` is positive
* `hV`: the counts of the players where the model ends are continuous
* `h1`: the counts of the players where the model ends are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `k`: the name of what is read

The result says that a function is bounded and measurable. -/
theorem tame_present (hR : R.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (hu : Sound u) (k : Option H ⊕ E) :
    Tame univ fun p : probs Ar × S => R.present m Vbar VLbar p.1 u (k, p.2) := by
  rcases k with (_ | h) | e
  exacts [tame_lowAt hR hζ hp hV h1 hVL hu, tame_countAt hR hζ hV hu h, tame_moreAt hR hu e]

omit [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S] [Fintype E] [Fintype D]
  [Fintype I] in
/-- **At one state the numbers are continuous in the present probabilities.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `m`, `Vbar`, `VLbar`,
  `u`, `[MeasurableSpace S]`, `[Fintype Ar]`, `[BorelSpace Y]`, `[Fintype A]`, `hR`, `hζ`, `hp`,
  `h1`, `hu`, `k`: as in `tame_present`
* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`: the states form a compact space
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `x`: the state

The result is a continuous function. -/
theorem continuous_present (hR : R.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hu : Sound u) (k : Option H ⊕ E) (x : S) :
    Continuous fun q : probs Ar => R.present m Vbar VLbar q u (k, x) := by
  rcases k with (_ | h) | e
  exacts [continuous_lowAt hR hζ hp h1 hu x, continuous_countAt hR hζ hu h x,
    continuous_moreAt hR u e x]

omit [Fintype E] [Fintype D] [Fintype I] in
/-- The lack of power at a state stays away from 0, for all states and all present probabilities.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `m`, `Vbar`, `VLbar`,
  `u`, `[Fintype Ar]`, `[BorelSpace Y]`, `[Fintype A]`, `hR`, `hζ`, `hp`, `hV`, `h1`, `hVL`, `hu`:
  as in `tame_present`
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `hωr`: the robot's discount rate is positive
* `h0`: these numbers are positive

The result is a positive number and an inequality. -/
theorem present_away (hR : R.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) (hu : Sound u) : ∃ c, 0 < c ∧ ∀ (q : probs Ar) x,
      c ≤ R.present m Vbar VLbar q u (.inl none, x) := by
  classical
  choose M hM using fun h => (tame_countAt (Vbar := Vbar) hR hζ hV hu h).bdd
  obtain ⟨c₁, hc₁, h2⟩ := exists_lowFor_ge (m := m) hR.model.humans_pos M
  obtain ⟨c₂, hc₂, h3⟩ := exists_pos_le hVL h0
  obtain ⟨c, hc, h4⟩ := hu.away
  obtain ⟨B, hB⟩ := (hu.tame (.inl none)).bdd
  refine ⟨min (c₁ / m.ωr) (min c₂ c), lt_min (div_pos hc₁ hωr) (lt_min hc₂ hc), fun q x => ?_⟩
  show _ ≤ R.model.lowAt m id VLbar q x _ (ofMetric u)
  unfold WideOpen.lowAt
  split_ifs with hx
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (h3 x))
  · have h5 : m.ωr * min (c₁ / m.ωr) (min c₂ c) ≤ R.model.lowFor m fun h =>
        R.model.countAt (R.model.densAt m) id Vbar q h x (ofMetric u) :=
      ((mul_le_mul_of_nonneg_left (min_le_left _ _) hωr.le).trans
        (mul_div_cancel₀ _ hωr.ne').le).trans (h2 _ (fun h => one_le_count hR hp h1 hu q h x)
          fun h => (le_abs_self _).trans (hM h (q, x)))
    calc min (c₁ / m.ωr) (min c₂ c)
        = ∑ b, q.1 b * min (c₁ / m.ωr) (min c₂ c) := by
          rw [← Finset.sum_mul, q.2.2, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
        (WideModel.le_mean_stay (hR.model.under_one b) hωr b hx h5 (p := id) measurable_id
          ((hu.tame (.inl none)).meas.comp (hR.model.lands.next_meas x)) (fun z => hB _)
          fun z _ => (min_le_right _ _).trans ((min_le_right _ _).trans (h4 _)))
        (q.2.1 b)

omit [Fintype E] [Fintype D] [Fintype I] in
/-- At one state the levels are continuous in the present probabilities.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `m`, `Vbar`, `VLbar`,
  `u`, `[Fintype Ar]`, `[BorelSpace Y]`, `[Fintype A]`, `hR`, `hζ`, `hp`, `hV`, `h1`, `hVL`, `hu`:
  as in `tame_present`
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `hωr`: the robot's discount rate is positive
* `h0`: these numbers are positive
* `x`: the state

The result is a continuous function. -/
theorem continuous_levels (hR : R.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) (hu : Sound u) (x : S) :
    Continuous fun q : probs Ar => levels m (R.present m Vbar VLbar q u) x := by
  refine continuous_pi fun k => ?_
  have h2 := continuous_present (VLbar := VLbar) hR hζ hp h1 hu k x
  rcases k with (_ | h) | e
  · obtain ⟨c, hc, h3⟩ := present_away hR hζ hp hωr hV h1 hVL h0 hu
    exact (WideModel.continuousOn_levelL m.η hc ()).comp_continuous
      (f := fun (q : probs Ar) (_ : Unit) => R.present m Vbar VLbar q u (.inl none, x))
      (continuous_pi fun _ => h2) fun q _ => h3 q x
  · exact (WideModel.continuousOn_levelI m.ζ one_pos ()).comp_continuous
      (f := fun (q : probs Ar) (_ : Unit) => R.present m Vbar VLbar q u (.inl (some h), x))
      (continuous_pi fun _ => h2) fun q _ => one_le_count hR hp h1 hu q h x
  · exact h2

/-- For given present probabilities the levels are measurable in the state.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `m`, `Vbar`, `VLbar`,
  `u`, `[Fintype Ar]`, `[BorelSpace Y]`, `[Fintype A]`, `hR`, `hζ`, `hp`, `hV`, `h1`, `hVL`, `hu`:
  as in `tame_present`
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype E]`, `[Fintype D]`, `[Fintype I]`: the rule reads finitely many numbers of the state,
  means, and further numbers
* `q`: the probabilities of the robot's actions at the state

The result is a measurable function. -/
theorem measurable_levels (hR : R.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (hu : Sound u) (q : probs Ar) :
    Measurable fun x => levels m (R.present m Vbar VLbar q u) x := by
  refine measurable_pi_iff.2 fun k => ?_
  have h2 : Measurable fun x => R.present m Vbar VLbar q u (k, x) :=
    (tame_present hR hζ hp hV h1 hVL hu k).meas.comp (measurable_const.prodMk measurable_id)
  rcases k with (_ | h) | e
  · exact (measurable_const.mul ((Real.measurable_log.comp h2).div_const _))
  · exact (measurable_const.mul ((Real.measurable_log.comp h2).div_const _))
  · exact h2

/-- **The numbers of a measurable behaviour are sound.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype E]`, `[Fintype D]`, `[Fintype I]`: the rule reads finitely many numbers of the state,
  means, and further numbers
* `R`: the rule (implicit)
* `m`: the parameters of the metric (implicit)
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `[BorelSpace Y]`: the measurable sets of landings are the Borel sets
* `[Fintype A]`: finitely many actions of the players
* `hR`: the conditions on the rule
* `hζ`: `ζ` is positive
* `hp`: `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hV`: the counts of the players where the model ends are continuous
* `h1`: the counts of the players where the model ends are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: these numbers are positive
* `φ`, `hφ`: the robot's behaviour: probabilities of its actions at each state
* `hφm`: it is a measurable function of the state

The result says that the numbers are sound. -/
theorem sound_numbers [Nonempty Ar] (hR : R.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) {φ : S → Ar → ℝ} (hφ : WideOpen.IsBehaviour φ)
    (hφm : ∀ b, Measurable fun x => φ x b) : Sound (R.numbers m Vbar VLbar φ) := by
  obtain ⟨K, hK⟩ := hR.model.rank_lt
  have hO := hR.model.fits
  have hloc : RankLocal (fun y : (Option H ⊕ E) × S => R.model.rank y.2)
      fun y u => R.present m Vbar VLbar (φ y.2) u y := by
    rintro ⟨k, x⟩ v v' h
    exact present_congr hO hR.lowers hζ (hφ.nonneg x) (hφ.sum_one x) h k
  have h2 : Measurable fun x : S => ((⟨φ x, hφ.nonneg x, hφ.sum_one x⟩, x) : probs Ar × S) :=
    (Measurable.subtype_mk (measurable_pi_iff.2 hφm)).prodMk measurable_id
  have h3 : ∀ n, Sound ((fun (u : (Option H ⊕ E) × S → ℝ) y =>
      R.present m Vbar VLbar (φ y.2) u y)^[n] fun _ => 1) := fun n => by
    induction n with
    | zero => exact ⟨fun _ => Tame.of_continuous continuous_const _, fun _ _ => le_rfl,
        1, one_pos, fun _ => le_rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨c, hc, h4⟩ := present_away hR hζ hp hωr hV h1 hVL h0 ih
      refine ⟨fun k => ?_, fun h x => one_le_count hR hp h1 ih
        ⟨φ x, hφ.nonneg x, hφ.sum_one x⟩ h x, c, hc,
          fun x => h4 ⟨φ x, hφ.nonneg x, hφ.sum_one x⟩ x⟩
      have h5 := tame_present hR hζ hp hV h1 hVL ih k
      obtain ⟨M, hM⟩ := h5.bdd
      exact ⟨⟨M, fun x => hM (⟨φ x, hφ.nonneg x, hφ.sum_one x⟩, x)⟩, h5.meas.comp h2,
        fun x hx => absurd (mem_univ x) hx⟩
  have h6 : (fun (u : (Option H ⊕ E) × S → ℝ) y =>
      R.present m Vbar VLbar (φ y.2) u y)^[K] (fun _ => 1) = R.numbers m Vbar VLbar φ :=
    funext fun y => iterate_eq_of_rankLocal hloc
      (fun y => numbers_present (Vbar := Vbar) (VLbar := VLbar) hO hR.lowers hζ hφ y.1 y.2)
        (fun _ => 1) K y (hK y.2)
  rw [← h6]
  exact h3 K

end WideRule

end SafeAgents
