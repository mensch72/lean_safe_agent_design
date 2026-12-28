import Trial.Rules.WideOwnProposal

/-!
# One behaviour is picked, and what it can lose over a whole play

For the rule that assists within limits, on a continuum of states and with the robot's own present
levels as references (`Trial/Rules/WideOwnProposal.lean`).

* **`exists_pickedOwn`**: exactly one behaviour is picked, up to what the robot does where the model
  ends, and it is a measurable function of the state. The references have to be measurable in the
  state and the level, and continuous in the level (`RefsOk`); the present levels themselves are an
  example (`refsOk_id`).

Now let some action violate no limit in every state where the model goes on, and let no action be
worth more than `U` above it for the principal. Let `C = α·U + ln n` for `n` actions of the robot.
Then for every measurable behaviour that obeys the rule, picked or not:

* **`ObeysOwn.play_power`**: the mean of `L` where the play ends is at least `L(x) − rank(x)·C/b_L`.
* **`ObeysOwn.play_steer`**: the mean of `M` where the play ends is at most `M(x) + rank(x)·C/b_S`.
* `ObeysOwn.play_harm`, `ObeysOwn.play_worst`: the chance that the play ends in harm is at most the
  least one that the robot can reach, or can promise whatever people do, plus `rank(x)·C/b_R`. Which
  of the two it is depends on how the rule reads harm.

`play_power` and `play_steer` are more general: the reference may be any number that is at least the
present long-term power, and the cap any number that is at most the present lack of control.
-/

namespace SafeAgents

open MeasureTheory WideGrid Constrained Set Filter

namespace WideProposal

/-- **The conditions on references that depend on the present level.**

* `S`: the states (implicit)
* `[MeasurableSpace S]`: the measurable sets of states
* `r`, `c`: the reference of long-term power and the cap on the lack of control, from the state and
  the present level

Its fields are the conditions. -/
structure RefsOk {S : Type} [MeasurableSpace S] (r c : S → ℝ → ℝ) : Prop where
  /-- the reference of long-term power is measurable in the state and the level -/
  ref_meas : Measurable fun q : S × ℝ => r q.1 q.2
  /-- and continuous in the level -/
  ref_cont : ∀ x, Continuous (r x)
  /-- the cap on the lack of control is measurable in the state and the lack -/
  cap_meas : Measurable fun q : S × ℝ => c q.1 q.2
  /-- and continuous in the lack -/
  cap_cont : ∀ x, Continuous (c x)

/-- The present levels themselves, taken as references, meet the conditions.

* `S`: the states (implicit)
* `[MeasurableSpace S]`: the measurable sets of states

The result says that the conditions hold. -/
theorem refsOk_id {S : Type} [MeasurableSpace S] :
    RefsOk (fun (_ : S) y => y) fun (_ : S) y => y :=
  ⟨measurable_snd, fun _ => continuous_id, measurable_snd, fun _ => continuous_id⟩

variable {H A Ar J S Y Θ Γ B C K : Type} [MeasurableSpace Y]
  [Fintype Ar] [Fintype Θ] [Fintype Γ] [Fintype B] [Fintype C] [Fintype K] [Fintype A]
  [Fintype H] {D : WideProposal H A Ar J S Y Θ Γ B C K} {l : Limits Ar} {r c : S → ℝ → ℝ}
  {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ} {φ : S → Ar → ℝ}
  [TopologicalSpace J] [CompactSpace J] [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S] [PseudoMetricSpace Y] [CompactSpace Y]
  [BorelSpace Y]

omit [Fintype A] [CompactSpace J] [CompactSpace S] [TopologicalSpace.PseudoMetrizableSpace S]
  [BorelSpace S] [CompactSpace Y] [BorelSpace Y] in
/-- The general rule reads the present levels in a proper way: `ownRefs` meets the conditions.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype H]`: finitely many players
* `D`: the data of the rule (implicit)
* `l`: the parameters of the rule (implicit)
* `r`, `c`: the reference of long-term power and the cap on the lack of control, from the state and
  the present level (implicit)
* `[TopologicalSpace J]`: nearness of ways to aim
* `[TopologicalSpace S]`: nearness of states
* `[MeasurableSpace S]`: the sets of states that have a measure
* `[PseudoMetricSpace Y]`: the distances between landings
* `hD`: the conditions on the data
* `hl`: the conditions on the parameters
* `hrc`: the conditions on them

The result says that the conditions hold. -/
theorem ok_ownRefs (hD : D.Ok) (hl : l.Ok) (hrc : RefsOk r c) : (D.ownRefs l r c).Ok where
  own_meas d := by
    have h1 := fun d => ((ok_rule hD hl).held_tame d).meas
    have h2 : Measurable fun v : Option H ⊕ Column Θ Γ C → ℝ =>
        lostFor l.power l.floor fun k => v (.inr (.canPrevent k)) :=
      ((continuous_lostFor hl.floor_pos).comp
        (continuous_pi fun k => continuous_apply _)).measurable
    cases d with
    | belief θ => exact (h1 (.belief θ)).comp measurable_fst
    | goal γ => exact (h1 (.goal γ)).comp measurable_fst
    | enough => exact (h1 .enough).comp measurable_fst
    | ref => exact hrc.ref_meas.comp (measurable_fst.prodMk
        ((measurable_pi_apply (Sum.inl none)).comp measurable_snd))
    | cap => exact hrc.cap_meas.comp (measurable_fst.prodMk (h2.comp measurable_snd))
  own_cont x d := by
    have h2 : Continuous fun v : Option H ⊕ Column Θ Γ C → ℝ =>
        lostFor l.power l.floor fun k => v (.inr (.canPrevent k)) :=
      (continuous_lostFor hl.floor_pos).comp (continuous_pi fun k => continuous_apply _)
    cases d with
    | belief θ => exact continuous_const
    | goal γ => exact continuous_const
    | enough => exact continuous_const
    | ref => exact (hrc.ref_cont x).comp (continuous_apply (Sum.inl none))
    | cap => exact (hrc.cap_cont x).comp h2
  crit_cont f hf := by
    have h2 : Continuous fun v : Option H ⊕ Column Θ Γ C → ℝ =>
        lostFor l.power l.floor fun k => v (.inr (.canPrevent k)) :=
      (continuous_lostFor hl.floor_pos).comp (continuous_pi fun k => continuous_apply _)
    rcases List.mem_cons.1 hf with rfl | hf
    · exact continuous_apply (Sum.inl none)
    · rw [List.mem_singleton.1 hf]
      exact h2.neg
  separates := ownRefs_separates

/-- **Exactly one behaviour is picked**, up to what the robot does where the model ends, and it is a
measurable function of the state.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `[Fintype A]`: finitely many actions of the players
* `D`: the data of the rule (implicit)
* `l`: the parameters of the rule (implicit)
* `r`, `c`: the reference of long-term power and the cap on the lack of control, from the state and
  the present level (implicit)
* `m`: the parameters of the metric (implicit)
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `[BorelSpace Y]`: the measurable sets of landings are the Borel sets
* `hD`: the conditions on the data
* `hl`: the conditions on the parameters
* `hrc`: the conditions on them
* `hζ`: `ζ` is positive
* `hp`: `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hV`: the counts of the players where the model ends are continuous
* `h1`: the counts of the players where the model ends are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: these numbers are positive

The result is a behaviour that is picked and measurable; every other picked behaviour agrees with it
at each state where the model goes on. -/
theorem exists_pickedOwn [Nonempty H] [Nonempty Ar] (hD : D.Ok) (hl : l.Ok) (hrc : RefsOk r c)
    (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x) :
    ∃ φ : S → Ar → ℝ, D.PickedOwn l r c m Vbar VLbar φ ∧ (∀ b, Measurable fun x => φ x b) ∧
      ∀ φ', D.PickedOwn l r c m Vbar VLbar φ' → ∀ x ∉ D.model.terminal, φ' x = φ x := by
  have hO := hD.model.fits
  have hR := lowers_rule (l := l) hD
  obtain ⟨φ, h2, h3, -, h4⟩ := WideRule.exists_picksOwn (ok_rule hD hl) (ok_ownRefs hD hl hrc) hζ hp
    hωr hV h1 hVL h0
  exact ⟨φ, (pickedOwn_iff hO hR hζ).2 h2, h3, fun φ' h5 => h4 φ' ((pickedOwn_iff hO hR hζ).1 h5)⟩

section Play

variable [Nonempty Ar] {w : Column Θ Γ C × S → ℝ}

omit [Fintype Γ] [Fintype B] [CompactSpace J] in
/-- **Long-term power falls slowly**, for all references that are at least its present level.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype Θ]`: finitely many types of the principal
* `[Fintype C]`: finitely many outcomes that the overseer may want to prevent
* `[Fintype K]`: the people may do finitely many things
* `[Fintype A]`: finitely many actions of the players
* `[Fintype H]`: finitely many players
* `D`: the data of the rule (implicit)
* `l`: the parameters of the rule (implicit)
* `m`: the parameters of the metric (implicit)
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `φ`, `hφ`, `hφm`: the robot's behaviour: probabilities of its actions at each state, measurable in
  the state
* `[TopologicalSpace J]`: nearness of ways to aim
* `[BorelSpace Y]`: the measurable sets of landings are the Borel sets
* `w`: the numbers that are found backwards; they belong to the behaviour (implicit)
* `hO`: the conditions on the model
* `hl'`: no strength of the rule is negative
* `hη`: `η` is positive
* `hV`: the lack of power is bounded and measurable
* `a`, `ha`, `haV`: a positive number that it does not fall below
* `h`: its probabilities are in proportion to `exp` of the score
* `href`: the reference is at least the present level
* `β`, `hβ`, `hpow`: the least strength of the limit on long-term power; it is positive
* `U`, `hU`: how much more another action can be worth for the principal, at most; it is not
  negative
* `hk`: at each state where the model goes on some action keeps everything
* `x`: the state

The result is an inequality. -/
theorem play_power (hO : D.model.Ok) (hl' : l.Nonneg) (hη : 0 < m.η) (hφ : WideOpen.IsBehaviour φ)
    (hφm : ∀ b, Measurable fun x => φ x b)
    (hV : Tame univ fun x => (D.model.under φ).wideVL m Vbar VLbar x) {a : ℝ} (ha : 0 < a)
    (haV : ∀ x, a ≤ (D.model.under φ).wideVL m Vbar VLbar x)
    (h : ∀ x ∉ D.model.terminal,
      φ x = expLaw Finset.univ (D.score l id w x ((D.model.under φ).wideQ m Vbar VLbar x)))
    (href : ∀ x ∉ D.model.terminal, D.levelNow m Vbar VLbar φ x ≤
      l.ref (D.refAt x) ((D.model.under φ).wideQ m Vbar VLbar x)) {β : ℝ} (hβ : 0 < β)
    (hpow : ∀ y, β ≤ l.weights.power y) {U : ℝ} (hU : 0 ≤ U) (hk : D.KeptBy l w m Vbar VLbar φ U)
    (x : S) :
    D.levelNow m Vbar VLbar φ x ≤ D.model.along (fun x b => D.model.move b x) φ
        (D.levelNow m Vbar VLbar φ) (fun _ _ => 0) x +
      D.model.rank x * ((l.weights.alpha * U + Real.log (Fintype.card Ar)) / β) := by
  refine WideOpen.le_along hO hφ hφm (WideRule.levelL_tame m.η hV ha haV)
    (div_nonneg (nonneg_bound hl' hU) hβ.le)
    (add := fun x b => max 0 (l.ref (D.refAt x) ((D.model.under φ).wideQ m Vbar VLbar x) -
      (D.model.under φ).wideQ m Vbar VLbar x b)) (fun x hx b => ?_) (fun x hx => ?_) x
  · have h2 := WideOpen.levelL_mean_le hO hη hV ha haV b hx
    have h3 := href x hx
    have h4 := le_max_right 0 (l.ref (D.refAt x) ((D.model.under φ).wideQ m Vbar VLbar x) -
      (D.model.under φ).wideQ m Vbar VLbar x b)
    have h5 : (D.model.under φ).wideQ m Vbar VLbar x b = levelL m.η (∫ z, D.model.move b x z *
      (D.model.under φ).wideVL m Vbar VLbar (D.model.next x z) ∂D.model.vol x) := rfl
    show D.levelNow m Vbar VLbar φ x ≤ _
    linarith
  · obtain ⟨b, hb, hUb⟩ := hk x hx
    have h1 := mean_loss_le (Q := (D.model.under φ).wideQ m Vbar VLbar x) hl' hb hUb
    rw [← h x hx] at h1
    rw [le_div_iff₀ hβ, Finset.sum_mul]
    refine (Finset.sum_le_sum fun b _ => ?_).trans h1
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (power_le_loss (D := D) (l := l) (p := id)
      (w := w) (x := x) (Q := (D.model.under φ).wideQ m Vbar VLbar x) hl' b)) (hφ.nonneg x b)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hpow _) (le_max_left _ _)

omit [Fintype Γ] [Fintype B] [CompactSpace J] in
/-- **The lack of control grows slowly**, for all caps that are at most the present one.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype Θ]`: finitely many types of the principal
* `[Fintype C]`: finitely many outcomes that the overseer may want to prevent
* `[Fintype K]`: the people may do finitely many things
* `[Fintype A]`: finitely many actions of the players
* `[Fintype H]`: finitely many players
* `D`: the data of the rule (implicit)
* `l`: the parameters of the rule (implicit)
* `m`: the parameters of the metric (implicit)
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `φ`, `hφ`, `hφm`: the robot's behaviour: probabilities of its actions at each state, measurable in
  the state
* `[TopologicalSpace J]`: nearness of ways to aim
* `[BorelSpace Y]`: the measurable sets of landings are the Borel sets
* `w`: the numbers that are found backwards; they belong to the behaviour (implicit)
* `hO`: the conditions on the model
* `hl'`: no strength of the rule is negative
* `hst`: the strength of the limit on control is positive
* `hM`: the lack of control is bounded and measurable
* `h`: its probabilities are in proportion to `exp` of the score
* `hcap`: the cap is at most the present lack of control
* `U`, `hU`: how much more another action can be worth for the principal, at most; it is not
  negative
* `hk`: at each state where the model goes on some action keeps everything
* `x`: the state

The result is an inequality. -/
theorem play_steer (hO : D.model.Ok) (hl' : l.Nonneg) (hst : 0 < l.weights.steer)
    (hφ : WideOpen.IsBehaviour φ) (hφm : ∀ b, Measurable fun x => φ x b)
    (hM : Tame univ fun x => lostFor l.power l.floor fun k => w (.canPrevent k, x))
    (h : ∀ x ∉ D.model.terminal,
      φ x = expLaw Finset.univ (D.score l id w x ((D.model.under φ).wideQ m Vbar VLbar x)))
    (hcap : ∀ x ∉ D.model.terminal, l.cap (D.capAt x) (D.lostAfter l id w x) ≤
      lostFor l.power l.floor fun k => w (.canPrevent k, x)) {U : ℝ} (hU : 0 ≤ U)
    (hk : D.KeptBy l w m Vbar VLbar φ U) (x : S) :
    D.model.along (fun x b => D.model.move b x) φ
        (fun x => lostFor l.power l.floor fun k => w (.canPrevent k, x)) (fun _ _ => 0) x ≤
      (lostFor l.power l.floor fun k => w (.canPrevent k, x)) +
        D.model.rank x *
          ((l.weights.alpha * U + Real.log (Fintype.card Ar)) / l.weights.steer) := by
  have h6 := WideOpen.le_along hO hφ hφm (tame_comp (κ := Unit) (g := fun v => -v ())
    (by fun_prop) (f := fun _ x => lostFor l.power l.floor fun k => w (.canPrevent k, x))
      fun _ => hM)
    (div_nonneg (nonneg_bound hl' hU) hst.le)
    (add := fun x b => max 0 (D.lostAfter l id w x b - l.cap (D.capAt x) (D.lostAfter l id w x)))
    (fun x hx b => ?_) (fun x hx => ?_) x
  · have h7 := WideOpen.along_neg (O := D.model) (law := fun x b => D.model.move b x)
      (fun x hx b z hz => hO.move_rank b x hx z hz) φ
        (fun x => lostFor l.power l.floor fun k => w (.canPrevent k, x)) (fun _ _ => 0) x
    simp only [neg_zero] at h7
    rw [h7] at h6
    linarith
  · have h3 := hcap x hx
    have h4 := le_max_right 0 (D.lostAfter l id w x b -
      l.cap (D.capAt x) (D.lostAfter l id w x))
    have h5 : ∫ z, D.model.move b x z * -(lostFor l.power l.floor fun k =>
        w (.canPrevent k, D.model.next x z)) ∂D.model.vol x = -D.lostAfter l id w x b := by
      simp only [mul_neg]
      exact integral_neg _
    rw [h5]
    linarith
  · obtain ⟨b, hb, hUb⟩ := hk x hx
    have h1 := mean_loss_le (Q := (D.model.under φ).wideQ m Vbar VLbar x) hl' hb hUb
    rw [← h x hx] at h1
    rw [le_div_iff₀ hst, Finset.sum_mul]
    refine (Finset.sum_le_sum fun b _ => ?_).trans h1
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_trans (le_of_eq (mul_comm _ _)) (steer_le_loss (D := D)
      (l := l) (p := id) (w := w) (x := x) (Q := (D.model.under φ).wideQ m Vbar VLbar x) hl' b))
      (hφ.nonneg x b)

omit [CompactSpace J] [CompactSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
  [Nonempty Ar] in
/-- The numbers that are found backwards do not depend on the references.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `[Fintype A]`, `[Fintype H]`, `D`, `l`, `r`, `c`, `m`, `Vbar`, `VLbar`, `[TopologicalSpace J]`,
  `[TopologicalSpace S]`, `[MeasurableSpace S]`, `[BorelSpace Y]`, `hD`, `hζ`: as in
  `exists_pickedOwn`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `φ`: the robot's behaviour (implicit)

The result says that the numbers belong to the behaviour. -/
theorem isNumbers_ownHolding (hD : D.Ok) (hζ : 0 < m.ζ) :
    (D.ownHolding l r c m Vbar VLbar φ).IsNumbers l id φ
      ((D.rule l).more m id (D.model.numbers m Vbar VLbar φ) φ) := by
  have h := isNumbers_more (D := D) (l := l) (m := m) (WideOpen.lowers hD.model.fits hζ)
    (lowers_rule hD) (D.model.numbers m Vbar VLbar φ) φ
  exact ⟨h.gain, h.utility, h.attain, h.canPrevent, h.harm⟩

variable [Nonempty H]

/-- The numbers of a measurable behaviour that obeys the rule are sound.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`, `[Fintype A]`, `D`,
  `l`, `r`, `c`, `m`, `Vbar`, `VLbar`, `[BorelSpace Y]`, `hD`, `hl`, `hζ`, `hp`, `hωr`, `hV`, `h1`,
  `hVL`, `h0`: as in `exists_pickedOwn`
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `φ`, `hφ`, `hφm`: the robot's behaviour; it obeys the rule and is a measurable function of the
  state

The result says that they are sound. -/
theorem ObeysOwn.sound (hD : D.Ok) (hl : l.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) (hφ : D.ObeysOwn l r c m Vbar VLbar φ)
    (hφm : ∀ b, Measurable fun x => φ x b) :
    WideRule.Sound ((D.rule l).numbers m Vbar VLbar φ) :=
  WideRule.sound_numbers (ok_rule hD hl) hζ hp hωr hV h1 hVL h0 hφ.1 hφm

/-- **With the present level as the reference, long-term power falls slowly**: in the mean by at
most the rank times `(α·U + ln n)/b_L` until the play ends.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `[Fintype A]`: finitely many actions of the players
* `D`: the data of the rule (implicit)
* `l`: the parameters of the rule (implicit)
* `r`, `c`: the reference of long-term power and the cap on the lack of control, from the state and
  the present level (implicit)
* `m`: the parameters of the metric (implicit)
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `φ`, `hφ`, `hφm`: the robot's behaviour; it obeys the rule and is a measurable function of the
  state
* `[BorelSpace Y]`: the measurable sets of landings are the Borel sets
* `hD`: the conditions on the data
* `hl`: the conditions on the parameters
* `hl'`: no strength of the rule is negative
* `hη`: `η` is positive
* `hζ`: `ζ` is positive
* `hp`: `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hV`: the counts of the players where the model ends are continuous
* `h1`: the counts of the players where the model ends are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: these numbers are positive
* `href`: the reference is at least the present level
* `β`, `hβ`, `hpow`: the least strength of the limit on long-term power; it is positive
* `U`, `hU`: how much more another action can be worth for the principal, at most; it is not
  negative
* `hk`: at each state where the model goes on some action keeps everything
* `x`: the state

The result is an inequality. -/
theorem ObeysOwn.play_power (hD : D.Ok) (hl : l.Ok) (hl' : l.Nonneg) (hη : 0 < m.η) (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x) (hφ : D.ObeysOwn l r c m Vbar VLbar φ)
    (hφm : ∀ b, Measurable fun x => φ x b) (href : ∀ x y Q, y ≤ l.ref (r x y) Q) {β : ℝ}
    (hβ : 0 < β) (hpow : ∀ y, β ≤ l.weights.power y) {U : ℝ} (hU : 0 ≤ U)
    (hk : (D.ownHolding l r c m Vbar VLbar φ).KeptBy l
      ((D.rule l).more m id (D.model.numbers m Vbar VLbar φ) φ) m Vbar VLbar φ U) (x : S) :
    D.levelNow m Vbar VLbar φ x ≤ D.model.along (fun x b => D.model.move b x) φ
        (D.levelNow m Vbar VLbar φ) (fun _ _ => 0) x +
      D.model.rank x * ((l.weights.alpha * U + Real.log (Fintype.card Ar)) / β) := by
  have hs := hφ.sound hD hl hζ hp hωr hV h1 hVL h0 hφm
  obtain ⟨a, ha, haV⟩ := hs.away
  exact WideProposal.play_power (D := D.ownHolding l r c m Vbar VLbar φ) hD.model hl' hη hφ.1 hφm
    (hs.tame (.inl none)) ha haV hφ.2 (fun x _ => href x _ _) hβ hpow hU hk x

/-- **With the present lack of control as the cap, it grows slowly**: in the mean by at most the
rank times `(α·U + ln n)/b_S` until the play ends.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `[Fintype A]`: finitely many actions of the players
* `D`: the data of the rule (implicit)
* `l`: the parameters of the rule (implicit)
* `r`, `c`: the reference of long-term power and the cap on the lack of control, from the state and
  the present level (implicit)
* `m`: the parameters of the metric (implicit)
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `φ`, `hφ`, `hφm`: the robot's behaviour; it obeys the rule and is a measurable function of the
  state
* `[BorelSpace Y]`: the measurable sets of landings are the Borel sets
* `hD`: the conditions on the data
* `hl`: the conditions on the parameters
* `hl'`: no strength of the rule is negative
* `hζ`: `ζ` is positive
* `hp`: `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hV`: the counts of the players where the model ends are continuous
* `h1`: the counts of the players where the model ends are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: these numbers are positive
* `hcap`: the cap is at most the present lack of control
* `hst`: the strength of the limit on control is positive
* `U`, `hU`: how much more another action can be worth for the principal, at most; it is not
  negative
* `hk`: at each state where the model goes on some action keeps everything
* `x`: the state

The result is an inequality. -/
theorem ObeysOwn.play_steer (hD : D.Ok) (hl : l.Ok) (hl' : l.Nonneg) (hζ : 0 < m.ζ)
    (hp : 0 < m.p₀) (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x) (hφ : D.ObeysOwn l r c m Vbar VLbar φ)
    (hφm : ∀ b, Measurable fun x => φ x b) (hcap : ∀ x y v, l.cap (c x y) v ≤ y)
    (hst : 0 < l.weights.steer) {U : ℝ} (hU : 0 ≤ U)
    (hk : (D.ownHolding l r c m Vbar VLbar φ).KeptBy l
      ((D.rule l).more m id (D.model.numbers m Vbar VLbar φ) φ) m Vbar VLbar φ U) (x : S) :
    D.model.along (fun x b => D.model.move b x) φ (D.lostNow l m Vbar VLbar φ) (fun _ _ => 0) x ≤
      D.lostNow l m Vbar VLbar φ x +
        D.model.rank x *
          ((l.weights.alpha * U + Real.log (Fintype.card Ar)) / l.weights.steer) := by
  have hs := hφ.sound hD hl hζ hp hωr hV h1 hVL h0 hφm
  exact WideProposal.play_steer (D := D.ownHolding l r c m Vbar VLbar φ) hD.model hl' hst hφ.1 hφm
    (tame_comp (continuous_lostFor hl.floor_pos) fun k => hs.tame (.inr (.canPrevent k))) hφ.2
      (fun x _ => hcap x _ _) hU hk x

open Classical in
/-- **The chance that the play ends in harm, if the others do what is predicted**, with the own
present levels as references.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `[Fintype A]`: finitely many actions of the players
* `D`: the data of the rule (implicit)
* `l`: the parameters of the rule (implicit)
* `r`, `c`: the reference of long-term power and the cap on the lack of control, from the state and
  the present level (implicit)
* `m`: the parameters of the metric (implicit)
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `φ`, `hφ`, `hφm`: the robot's behaviour; it obeys the rule and is a measurable function of the
  state
* `[BorelSpace Y]`: the measurable sets of landings are the Borel sets
* `hD`: the conditions on the data
* `hl`: the conditions on the parameters
* `hl'`: no strength of the rule is negative
* `hharm`: the strength of the limit on harm is positive
* `hread`: the rule reads the least chance of harm if the others do what is predicted
* `hζ`: `ζ` is positive
* `hp`: `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hV`: the counts of the players where the model ends are continuous
* `h1`: the counts of the players where the model ends are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: these numbers are positive
* `hmay`: the chances under what the people do are not negative
* `U`, `hU`: how much more another action can be worth for the principal, at most; it is not
  negative
* `hk`: at each state where the model goes on some action keeps everything
* `x`: the state

The result is an inequality. -/
theorem ObeysOwn.play_harm (hD : D.Ok) (hl : l.Ok) (hl' : l.Nonneg) (hharm : 0 < l.weights.harm)
    (hread : l.harm = .least) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) (hmay : ∀ k b x y, 0 ≤ D.may k b x y)
    (hφ : D.ObeysOwn l r c m Vbar VLbar φ) (hφm : ∀ b, Measurable fun x => φ x b) {U : ℝ}
    (hU : 0 ≤ U) (hk : (D.ownHolding l r c m Vbar VLbar φ).KeptBy l
      ((D.rule l).more m id (D.model.numbers m Vbar VLbar φ) φ) m Vbar VLbar φ U) (x : S) :
    D.model.along (fun x b => D.model.move b x) φ (fun x => if x ∈ D.harmful then 1 else 0)
        (fun _ _ => 0) x ≤
      (D.rule l).more m id (D.model.numbers m Vbar VLbar φ) φ (.harm, x) + D.model.rank x *
        ((l.weights.alpha * U + Real.log (Fintype.card Ar)) / l.weights.harm) := by
  have h2 := (hφ.sound hD hl hζ hp hωr hV h1 hVL h0 hφm).tame (.inr .harm)
  exact harm_least_of (D := D.ownHolding l r c m Vbar VLbar φ) hD.model hl' hharm hread hmay
    hD.may_rank hφ.1 (isNumbers_ownHolding hD hζ) hφ.2 h2 hU hk x

open Classical in
/-- **The chance that the play ends in harm, whatever the people do**, with the own present levels
as references.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype Θ]`, `[Fintype Γ]`, `[Fintype B]`, `[Fintype C]`, `[Fintype K]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `[Fintype A]`: finitely many actions of the players
* `D`: the data of the rule (implicit)
* `l`: the parameters of the rule (implicit)
* `r`, `c`: the reference of long-term power and the cap on the lack of control, from the state and
  the present level (implicit)
* `m`: the parameters of the metric (implicit)
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `φ`, `hφ`, `hφm`: the robot's behaviour; it obeys the rule and is a measurable function of the
  state
* `[BorelSpace Y]`: the measurable sets of landings are the Borel sets
* `hD`: the conditions on the data
* `hl`: the conditions on the parameters
* `hl'`: no strength of the rule is negative
* `hharm`: the strength of the limit on harm is positive
* `hread`: the rule reads the least chance of harm that the robot can promise
* `hζ`: `ζ` is positive
* `hp`: `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hV`: the counts of the players where the model ends are continuous
* `h1`: the counts of the players where the model ends are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: these numbers are positive
* `hmay`: the chances under what the people do are not negative
* `hmay1`: they add up to at most 1
* `U`, `hU`: how much more another action can be worth for the principal, at most; it is not
  negative
* `hk`: at each state where the model goes on some action keeps everything
* `ν`, `hν0`, `hν1`: with which probabilities the people do each thing, for each state and action of
  the robot
* `x`: the state

The result is an inequality. -/
theorem ObeysOwn.play_worst (hD : D.Ok) (hl : l.Ok) (hl' : l.Nonneg) (hharm : 0 < l.weights.harm)
    (hread : l.harm = .worst) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) (hmay : ∀ k b x y, 0 ≤ D.may k b x y)
    (hmay1 : ∀ k b, ∀ x ∉ D.model.terminal, ∫ y, D.may k b x y ∂D.model.vol x ≤ 1)
    (hφ : D.ObeysOwn l r c m Vbar VLbar φ) (hφm : ∀ b, Measurable fun x => φ x b) {U : ℝ}
    (hU : 0 ≤ U) (hk : (D.ownHolding l r c m Vbar VLbar φ).KeptBy l
      ((D.rule l).more m id (D.model.numbers m Vbar VLbar φ) φ) m Vbar VLbar φ U)
    {ν : S → Ar → K → ℝ} (hν0 : ∀ x b k, 0 ≤ ν x b k) (hν1 : ∀ x b, ∑ k, ν x b k = 1) (x : S) :
    D.model.along (fun x b z => ∑ k, ν x b k * D.may k b x z) φ
        (fun x => if x ∈ D.harmful then 1 else 0) (fun _ _ => 0) x ≤
      (D.rule l).more m id (D.model.numbers m Vbar VLbar φ) φ (.harm, x) + D.model.rank x *
        ((l.weights.alpha * U + Real.log (Fintype.card Ar)) / l.weights.harm) := by
  have h2 := (hφ.sound hD hl hζ hp hωr hV h1 hVL h0 hφm).tame (.inr .harm)
  exact harm_worst_of (D := D.ownHolding l r c m Vbar VLbar φ) hD.model hl' hharm hread hmay
    hD.may_rank hD.may_cont hmay1 hφ.1 (isNumbers_ownHolding hD hζ) hφ.2 h2 hU hk hν0 hν1 x

end Play

end WideProposal

end SafeAgents
