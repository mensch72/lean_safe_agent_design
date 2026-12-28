import Trial.Rules.WideOwnNumbers
import SafeAgents.Rules.FixedPoint

/-!
# One measurable behaviour is picked

For the soft rules of `Trial/Rules/WideOwn.lean`, which read the robot's own present levels, on
models whose states may fill a continuum.

* `exists_fixed_pick`: at one state some solution is picked. *Reason:* Brouwer's theorem gives a
  solution; the solutions form a compact set; and a continuous number has a greatest value on it.
* `measurable_own`: what the picked probabilities determine is a measurable function of the state
  (`Trial/Rules/WidePick.lean`), although there may be other solutions at each state.
* **`exists_picksOwn`**: exactly one behaviour is picked, up to what the robot does where the model
  ends, and it is a measurable function of the state. Its numbers are sound.

The proof goes backwards, from the states where the model ends. At each state the robot takes the
picked probabilities for the numbers that are already found at the states of a lower rank
(`pickStep`). Such a step leads from sound numbers to sound ones (`sound_pickStep`).
-/

namespace SafeAgents

open MeasureTheory WideGrid Constrained Set Filter
open WideOpen (probs)

namespace WideRule

section Probabilities

variable {Ar : Type} [Fintype Ar]

/-- The probabilities on the robot's actions form a convex set.

* `Ar`: the robot's actions (implicit)
* `[Fintype Ar]`: finitely many actions of the robot

The result says that the set is convex. -/
theorem convex_probs : Convex ℝ (probs Ar) := by
  intro p hp q hq s t hs ht hst
  refine ⟨fun b => add_nonneg (mul_nonneg hs (hp.1 b)) (mul_nonneg ht (hq.1 b)), ?_⟩
  show ∑ b, (s * p b + t * q b) = 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2, hq.2, mul_one, mul_one, hst]

/-- There are probabilities on the robot's actions, if there is an action.

* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `Ar`: the robot's actions (implicit)

The result says that the set is not empty. -/
theorem nonempty_probs [Nonempty Ar] : Nonempty (probs Ar) := by
  classical
  obtain ⟨b₀⟩ := ‹Nonempty Ar›
  refine ⟨⟨fun b => if b = b₀ then 1 else 0, fun b => ?_, ?_⟩⟩
  · show (0 : ℝ) ≤ if b = b₀ then 1 else 0
    split_ifs
    exacts [zero_le_one, le_rfl]
  · rw [Finset.sum_ite_eq' Finset.univ b₀ fun _ => (1 : ℝ), ite_eq_left (Finset.mem_univ b₀)]

/-- **A continuous map of the probabilities into themselves has a fixed point that is best by a list
of criteria**, the first one first.

* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `Ar`: the robot's actions (implicit)
* `F`, `h01`, `hF`: the map; it is continuous, and its values are probabilities
* `cs`, `hc`: the criteria; they are continuous

The result is a fixed point that is at least as good as every other one. -/
theorem exists_fixed_pick [Nonempty Ar] {F : probs Ar → Ar → ℝ}
    (h01 : ∀ q, (∀ b, 0 ≤ F q b) ∧ ∑ b, F q b = 1) (hF : ∀ b, Continuous fun q => F q b)
    (cs : List (probs Ar → ℝ)) (hc : ∀ c ∈ cs, Continuous c) :
    ∃ q : probs Ar, q.1 = F q ∧ ∀ q' : probs Ar, q'.1 = F q' → AtLeast cs q q' := by
  have hF' : Continuous fun q : probs Ar => (⟨F q, h01 q⟩ : probs Ar) :=
    continuous_induced_rng.2 (continuous_pi hF)
  obtain ⟨q₁⟩ := nonempty_probs (Ar := Ar)
  obtain ⟨q₀, hq₀⟩ := fixed_law convex_probs (isCompact_iff_compactSpace.2 inferInstance)
    ⟨q₁.1, q₁.2⟩ (l := Finset.univ.toList)
      (fun p _ a ha => absurd (Finset.mem_toList.2 (Finset.mem_univ a)) ha) ⟨_, hF'⟩
  have hK : IsCompact {q : probs Ar | (⟨F q, h01 q⟩ : probs Ar) = q} :=
    (isClosed_eq hF' continuous_id).isCompact
  obtain ⟨q, hq, h⟩ := atLeast_exists cs hK ⟨q₀, hq₀⟩ fun c h => (hc c h).continuousOn
  exact ⟨q, (congrArg Subtype.val hq).symm, fun q' hq' => h q' (Subtype.ext hq'.symm)⟩

open Classical in
/-- Some probabilities with a property, if there are any.

* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `Ar`: the robot's actions (implicit)
* `P`: the property

The result is a list of probabilities. -/
noncomputable def pickOf [Nonempty Ar] (P : (Ar → ℝ) → Prop) : probs Ar :=
  if h : ∃ q : probs Ar, P q then h.choose else nonempty_probs.some

/-- The probabilities `pickOf P` have the property `P`, if some probabilities have it.

* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `Ar`: the robot's actions (implicit)
* `P`, `h`: the property; some probabilities have it

The result says that they have the property. -/
theorem pickOf_spec [Nonempty Ar] {P : (Ar → ℝ) → Prop} (h : ∃ q : probs Ar, P q) :
    P (pickOf P) := by
  unfold pickOf
  rw [dite_eq_left h]
  exact h.choose_spec

end Probabilities

variable {H A Ar J S Y E D I : Type} [MeasurableSpace Y] {R : WideRule H A Ar J S Y E D I}
  {o : WideOwn H S E D} {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
  {u : (Option H ⊕ E) × S → ℝ} [TopologicalSpace S] [MeasurableSpace S] [Fintype Ar]
  [TopologicalSpace J] [CompactSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y] [Fintype A] [Fintype H] [CompactSpace J]
  [Fintype E] [Fintype D] [Fintype I] [Nonempty H] [Nonempty Ar]

omit [Fintype E] [Fintype D] [Fintype I] in
/-- What the rule gives at a state is continuous in the present probabilities.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`: as in `WideRule` (all but the
  instance implicit)
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `R`: the rule (implicit)
* `o`: how the rule reads the present levels, and the numbers that pick (implicit)
* `m`: the parameters of the metric (implicit)
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `u`, `hu`: the numbers at each state, read at the next one; they are sound
* `[BorelSpace Y]`: the measurable sets of landings are the Borel sets
* `[Fintype A]`: finitely many actions of the players
* `hR`: the conditions on the rule
* `ho`: the conditions on how it reads them
* `hζ`: `ζ` is positive
* `hp`: `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hV`: the counts of the players where the model ends are continuous
* `h1`: the counts of the players where the model ends are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: these numbers are positive
* `x`: the state
* `b`: the robot's action

The result is a continuous function. -/
theorem continuous_ownLaw (hR : R.Ok) (ho : o.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) (hu : Sound u) (x : S) (b : Ar) : Continuous fun q : probs Ar =>
      R.ownLaw o m (levels m (R.present m Vbar VLbar q u) x) u x b := by
  have h2 := continuous_levels hR hζ hp hωr hV h1 hVL h0 hu x
  refine (continuous_expLaw b).comp (continuous_pi fun c => ?_)
  exact (hR.score_cont c).comp (f := fun q : probs Ar =>
    (o.own x (levels m (R.present m Vbar VLbar q u) x), R.mean m id u x, R.value m id u x))
    ((continuous_pi fun d => (ho.own_cont x d).comp h2).prodMk continuous_const)

/-- What the rule gives for fixed present probabilities is measurable in the state.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `o`, `m`, `Vbar`,
  `VLbar`, `u`, `[BorelSpace Y]`, `[Fintype A]`, `hR`, `ho`, `hζ`, `hp`, `hV`, `h1`, `hVL`, `hu`,
  `b`: as in `continuous_ownLaw`
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype E]`, `[Fintype D]`, `[Fintype I]`: the rule reads finitely many numbers of the state,
  means, and further numbers
* `q`: the present probabilities of the robot's actions

The result is a measurable function. -/
theorem measurable_ownLaw (hR : R.Ok) (ho : o.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (hu : Sound u) (q : probs Ar) (b : Ar) : Measurable fun x =>
      R.ownLaw o m (levels m (R.present m Vbar VLbar q u) x) u x b := by
  have h2 := measurable_levels hR hζ hp hV h1 hVL hu q
  refine (continuous_expLaw b).measurable.comp (measurable_pi_iff.2 fun c => ?_)
  exact (hR.score_cont c).measurable.comp (g := fun v : (D → ℝ) × (I → ℝ) × (Ar → ℝ) =>
      R.score v.1 v.2.1 v.2.2 c) (f := fun x : S =>
    (o.own x (levels m (R.present m Vbar VLbar q u) x), R.mean m id u x, R.value m id u x))
    ((measurable_pi_iff.2 fun d => (ho.own_meas d).comp (measurable_id.prodMk h2)).prodMk
      ((measurable_pi_iff.2 fun i => (tame_mean hR hu i).meas).prodMk
        (measurable_pi_iff.2 fun b => (tame_value hR hu b).meas)))

omit [Fintype E] [Fintype D] [Fintype I] in
/-- **At each state some probabilities are picked.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `o`, `m`, `Vbar`,
  `VLbar`, `u`, `[BorelSpace Y]`, `[Fintype A]`, `hR`, `ho`, `hζ`, `hp`, `hωr`, `hV`, `h1`, `hVL`,
  `h0`, `hu`, `x`: as in `continuous_ownLaw`
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one

The result gives such probabilities. -/
theorem exists_pickedAt (hR : R.Ok) (ho : o.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) (hu : Sound u) (x : S) :
    ∃ q : probs Ar, R.PickedAt o m Vbar VLbar u x q := by
  have hL := continuous_levels hR hζ hp hωr hV h1 hVL h0 hu x
  have hF := fun b => continuous_ownLaw hR ho hζ hp hωr hV h1 hVL h0 hu x b
  have h01 := fun q : probs Ar =>
    ownLaw_prob (R := R) (o := o) (m := m) (levels m (R.present m Vbar VLbar q u) x) u x
  generalize hf : (fun q : Ar → ℝ => levels m (R.present m Vbar VLbar q u) x) = f
  have hf' : ∀ q, levels m (R.present m Vbar VLbar q u) x = f q := fun q => congrFun hf q
  simp only [hf'] at hL hF h01
  obtain ⟨q, hq, h⟩ := exists_fixed_pick h01 hF (o.crit.map fun c (q : probs Ar) => c (f q))
    fun c hc => by
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
      exact (ho.crit_cont c' hc').comp hL
  refine ⟨q, ?_, fun q' hq' => ?_⟩
  · unfold SolvesAt
    rw [hf']
    exact hq
  · have h3 := hq'.prob
    unfold SolvesAt at hq'
    rw [hf'] at hq'
    simp only [hf']
    exact (atLeast_map f _ _ o.crit).2
      ((atLeast_map (fun q : probs Ar => f q) _ _ o.crit).1 (h ⟨q', h3⟩ hq'))

/-- **Every number that is continuous in the probabilities and measurable in the state is measurable
at the picked probabilities.**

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
* `o`: how the rule reads the present levels, and the numbers that pick (implicit)
* `m`: the parameters of the metric (implicit)
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `u`, `hu`: the numbers at each state, read at the next one; they are sound
* `[BorelSpace Y]`: the measurable sets of landings are the Borel sets
* `[Fintype A]`: finitely many actions of the players
* `hR`: the conditions on the rule
* `ho`: the conditions on how it reads them
* `hζ`: `ζ` is positive
* `hp`: `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hV`: the counts of the players where the model ends are continuous
* `h1`: the counts of the players where the model ends are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: these numbers are positive
* `φ`, `φc`, `φm`: what is read at the pick; it is continuous in the probabilities and measurable in
  the state
* `pick`, `hpick`: the picked probabilities at each state

The result is a measurable function. -/
theorem measurable_own (hR : R.Ok) (ho : o.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) (hu : Sound u) {φ : S → probs Ar → ℝ} (φc : ∀ x, Continuous (φ x))
    (φm : ∀ q, Measurable fun x => φ x q) {pick : S → probs Ar}
    (hpick : ∀ x, R.PickedAt o m Vbar VLbar u x (pick x)) : Measurable fun x => φ x (pick x) := by
  have hL := fun x => continuous_levels hR hζ hp hωr hV h1 hVL h0 hu x
  have key : ∀ (x : S) (q : probs Ar),
      ∑ b, |R.ownLaw o m (levels m (R.present m Vbar VLbar q u) x) u x b - q.1 b| = 0 →
        R.SolvesAt o m Vbar VLbar u x q := fun x q h => funext fun b =>
    (sub_eq_zero.1 (abs_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => abs_nonneg _).1 h b (Finset.mem_univ b)))).symm
  refine measurable_picked φc φm (o.crit.map fun c x (q : probs Ar) =>
      c (levels m (R.present m Vbar VLbar q u) x)) (G := fun x q => ∑ b,
        |R.ownLaw o m (levels m (R.present m Vbar VLbar q u) x) u x b - q.1 b|)
    (fun x q => Finset.sum_nonneg fun b _ => abs_nonneg _)
    (fun x => continuous_finsetSum _ fun b _ =>
      ((continuous_ownLaw hR ho hζ hp hωr hV h1 hVL h0 hu x b).sub
        ((continuous_apply b).comp continuous_subtype_val)).abs)
    (fun q => Finset.measurable_fun_sum _ fun b _ =>
      ((measurable_ownLaw hR ho hζ hp hV h1 hVL hu q b).sub measurable_const).abs)
    (fun c hc => ?_) (fun x => ⟨?_, fun q hq => ?_⟩) fun x q hq h => ?_
  · obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    exact ⟨fun x => (ho.crit_cont c' hc').comp (hL x), fun q =>
      (ho.crit_cont c' hc').measurable.comp (measurable_levels hR hζ hp hV h1 hVL hu q)⟩
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [← congrFun (hpick x).1 b, sub_self, abs_zero]
  · rw [List.map_map]
    exact (atLeast_map (fun q : probs Ar => levels m (R.present m Vbar VLbar q u) x) _ _
      o.crit).2 ((atLeast_map (fun q : Ar → ℝ => levels m (R.present m Vbar VLbar q u) x) _ _
        o.crit).1 ((hpick x).2 q (key x q hq)))
  · have h2 : q = pick x := Subtype.ext (by
      rw [key x q hq, (hpick x).1]
      unfold ownLaw
      rw [ho.separates x _ _ fun c hc => h _ (List.mem_map.2 ⟨c, hc, rfl⟩)])
    rw [h2]

variable (R o m Vbar VLbar) in
/-- **One step backwards**: the numbers at a state where the robot takes the picked probabilities.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `o`, `m`, `Vbar`,
  `VLbar`, `[Fintype A]`, `[Fintype H]`, `u`: as in `continuous_ownLaw`
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `y`: which number, and the state

The result is a number. -/
noncomputable def pickStep (y : (Option H ⊕ E) × S) (u : (Option H ⊕ E) × S → ℝ) : ℝ :=
  R.present m Vbar VLbar (pickOf (R.PickedAt o m Vbar VLbar u y.2)) u y

omit [CompactSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S] [CompactSpace J]
  [Fintype E] [Fintype D] [Fintype I] [Nonempty H] in
/-- A step backwards reads the numbers at states of a lower rank only.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `o`, `m`, `Vbar`,
  `VLbar`, `[TopologicalSpace S]`, `[MeasurableSpace S]`, `[TopologicalSpace J]`, `[BorelSpace Y]`,
  `[Fintype A]`, `[Fintype H]`, `hR`, `hζ`: as in `continuous_ownLaw`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one

The result says that nothing else is read. -/
theorem pickStep_local (hR : R.Ok) (hζ : 0 < m.ζ) :
    RankLocal (fun y : (Option H ⊕ E) × S => R.model.rank y.2) (R.pickStep o m Vbar VLbar) := by
  rintro ⟨k, x⟩ v v' h
  have h : ∀ y : (Option H ⊕ E) × S, R.model.rank y.2 < R.model.rank x → v y = v' y := h
  have hO := hR.model.fits
  show R.present m Vbar VLbar _ v (k, x) = R.present m Vbar VLbar _ v' (k, x)
  by_cases hx : x ∈ R.model.terminal
  · exact present_end hR.lowers hx k
  · have e : R.PickedAt o m Vbar VLbar v x = R.PickedAt o m Vbar VLbar v' x := funext fun q =>
      propext ⟨pickedAt_congr hO hR.lowers hζ hx h,
        pickedAt_congr hO hR.lowers hζ hx fun y hy => (h y hy).symm⟩
    show R.present m Vbar VLbar (pickOf (R.PickedAt o m Vbar VLbar v x)) v (k, x) =
      R.present m Vbar VLbar (pickOf (R.PickedAt o m Vbar VLbar v' x)) v' (k, x)
    rw [e]
    exact present_congr hO hR.lowers hζ (pickOf _).2.1 (pickOf _).2.2 h k

/-- A step backwards leads from sound numbers to sound ones.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `E`, `D`, `I`, `[MeasurableSpace Y]`, `R`, `o`, `m`, `Vbar`,
  `VLbar`, `u`, `[BorelSpace Y]`, `[Fintype A]`, `hR`, `ho`, `hζ`, `hp`, `hωr`, `hV`, `h1`, `hVL`,
  `h0`, `hu`: as in `continuous_ownLaw`
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype E]`, `[Fintype D]`, `[Fintype I]`: the rule reads finitely many numbers of the state,
  means, and further numbers

The result says that the new numbers are sound. -/
theorem sound_pickStep (hR : R.Ok) (ho : o.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) (hu : Sound u) : Sound fun y => R.pickStep o m Vbar VLbar y u := by
  have hpick : ∀ x, R.PickedAt o m Vbar VLbar u x (pickOf (R.PickedAt o m Vbar VLbar u x)) :=
    fun x => pickOf_spec (exists_pickedAt hR ho hζ hp hωr hV h1 hVL h0 hu x)
  obtain ⟨c, hc, h2⟩ := present_away hR hζ hp hωr hV h1 hVL h0 hu
  refine ⟨fun k => ?_, fun h x => one_le_count hR hp h1 hu _ h x, c, hc, fun x => h2 _ x⟩
  have h3 := tame_present hR hζ hp hV h1 hVL hu k
  obtain ⟨M, hM⟩ := h3.bdd
  refine ⟨⟨M, fun x => hM (_, x)⟩, ?_, fun x hx => absurd (mem_univ x) hx⟩
  exact measurable_own hR ho hζ hp hωr hV h1 hVL h0 hu
    (φ := fun x (q : probs Ar) => R.present m Vbar VLbar q u (k, x))
    (fun x => continuous_present hR hζ hp h1 hu k x)
    (fun q => h3.meas.comp (measurable_const.prodMk measurable_id)) hpick

/-- **Exactly one behaviour is picked**, up to what the robot does where the model ends, and it is a
measurable function of the state.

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
* `o`: how the rule reads the present levels, and the numbers that pick (implicit)
* `m`: the parameters of the metric (implicit)
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `[BorelSpace Y]`: the measurable sets of landings are the Borel sets
* `[Fintype A]`: finitely many actions of the players
* `hR`: the conditions on the rule
* `ho`: the conditions on how it reads them
* `hζ`: `ζ` is positive
* `hp`: `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hV`: the counts of the players where the model ends are continuous
* `h1`: the counts of the players where the model ends are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: these numbers are positive

The result is a behaviour that is picked and measurable and whose numbers are sound; every other
picked behaviour agrees with it at each state where the model goes on. -/
theorem exists_picksOwn (hR : R.Ok) (ho : o.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) : ∃ φ : S → Ar → ℝ, R.PicksOwn o m Vbar VLbar φ ∧
      (∀ b, Measurable fun x => φ x b) ∧ Sound (R.numbers m Vbar VLbar φ) ∧
        ∀ φ', R.PicksOwn o m Vbar VLbar φ' → ∀ x ∉ R.model.terminal, φ' x = φ x := by
  obtain ⟨K, hK⟩ := hR.model.rank_lt
  have hO := hR.model.fits
  have hloc := pickStep_local (o := o) (Vbar := Vbar) (VLbar := VLbar) hR hζ
  obtain ⟨u, hu⟩ : ∃ u : (Option H ⊕ E) × S → ℝ, ∀ y, u y = R.pickStep o m Vbar VLbar y u :=
    ⟨_, rankFix_eq hloc fun _ => 0⟩
  have hs : Sound u := by
    have h2 : ∀ n, Sound ((fun (u : (Option H ⊕ E) × S → ℝ) y =>
        R.pickStep o m Vbar VLbar y u)^[n] fun _ => 1) := fun n => by
      induction n with
      | zero => exact ⟨fun _ => Tame.of_continuous continuous_const _, fun _ _ => le_rfl,
          1, one_pos, fun _ => le_rfl⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact sound_pickStep hR ho hζ hp hωr hV h1 hVL h0 ih
    have h3 := funext fun y => iterate_eq_of_rankLocal hloc hu (fun _ => 1) K y (hK y.2)
    rw [← h3]
    exact h2 K
  have hpick : ∀ x, R.PickedAt o m Vbar VLbar u x (pickOf (R.PickedAt o m Vbar VLbar u x)) :=
    fun x => pickOf_spec (exists_pickedAt hR ho hζ hp hωr hV h1 hVL h0 hs x)
  have hφ : WideOpen.IsBehaviour fun x : S => (pickOf (R.PickedAt o m Vbar VLbar u x)).1 :=
    ⟨fun x => (pickOf _).2.1, fun x => (pickOf _).2.2⟩
  have e := eq_numbers (Vbar := Vbar) (VLbar := VLbar) hO hR.lowers hζ hφ fun k x => hu (k, x)
  have h2 : R.PicksOwn o m Vbar VLbar fun x : S => (pickOf (R.PickedAt o m Vbar VLbar u x)).1 :=
    ⟨hφ, fun x _ => by rw [← e]; exact hpick x⟩
  refine ⟨_, h2, fun b => ?_, e ▸ hs, fun φ' h' x hx =>
    picksOwn_unique hO hR.lowers hζ ho.separates h' h2 hx⟩
  exact measurable_own hR ho hζ hp hωr hV h1 hVL h0 hs (φ := fun _ (q : probs Ar) => q.1 b)
    (fun _ => (continuous_apply b).comp continuous_subtype_val) (fun _ => measurable_const) hpick

end WideRule

end SafeAgents
