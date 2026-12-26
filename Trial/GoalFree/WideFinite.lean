import Trial.GoalFree.WideBounded

/-!
# Power without goals: finite prospects among the wide ones (trial, for review)

A metric that meets the five axioms on a class of wide prospects also meets the five axioms of
`Prospects.lean` on the prospects with finitely many outcomes, if all bounded prospects belong to
the class. So its two numbers are settled there.

* `Prospect.Ok.wide_bounded`: a prospect with finitely many outcomes is bounded.
* `FiveOn.same`: two bounded prospects with finitely many outcomes that differ in names only have
  the same power.
* `FiveOn.wide_andThen`, `.wide_choice`, `.wide_coin`, `.wide_lot`, `.wide_noise`: a construction on
  finite prospects, read as a wide one, has the power of the construction on wide prospects.
* `FiveOn.prospectAxioms`: the five axioms on prospects with finitely many outcomes.

**Status**: no definition for review, only means of proof; no `sorry`.
-/

namespace SafeAgents

open MeasureTheory Set ProbabilityTheory Pool

open scoped ENNReal NNReal

namespace GoalFree

variable {D : WideProspect → Prop} {Y : WideProspect → EReal}

/-- Where there are finitely many outcomes, a measure is the sum over them.

* `Ω`: the new outcomes (implicit)
* `[MeasurableSpace Ω]`, `[Fintype Ω]`, `[MeasurableSingletonClass Ω]`: the measurable sets of `Ω`;
  `Ω` is finite; single points of `Ω` are measurable
* `hD`: `MeasurableSet D`
* `μ`: the measure of the outcome and the time
* `E`: the set of outcomes
* `D`: the set of times (implicit), with `hD`: it is measurable

The result is the equation. -/
theorem law_sum {Ω : Type} [MeasurableSpace Ω] [Fintype Ω] [MeasurableSingletonClass Ω]
    (μ : Measure (Ω × ℝ)) (E : Set Ω) {D : Set ℝ} (hD : MeasurableSet D) :
    μ (E ×ˢ D) = ∑ y, E.indicator (fun y => μ ({y} ×ˢ D)) y := by
  classical
  have h1 : E ×ˢ D = ⋃ y ∈ Finset.univ.filter (· ∈ E), ({y} : Set Ω) ×ˢ D := by
    ext ⟨y, t⟩
    simp
  rw [h1, measure_biUnion_finset, Finset.sum_filter]
  · refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ E <;> simp [hy]
  · intro y _ z _ hyz
    exact disjoint_left.2 fun p hp hq => hyz (hp.1.symm.trans hq.1)
  · exact fun y _ => (measurableSet_singleton y).prod hD

/-- **Names do not matter**: two bounded prospects with finitely many outcomes, whose plans do
equally well up to names, have the same power.

* `[Fintype S.Out]`, `[Fintype T.Out]`, `[MeasurableSingletonClass S.Out]`,
  `[MeasurableSingletonClass T.Out]`: `S.Out` is finite; `T.Out` is finite; single points of `S.Out`
  are measurable; single points of `T.Out` are measurable
* `hY`, `hS`, `hT`: `GoalFree.FiveOn D Y`; `S.Bounded`; `T.Bounded`
* `D`, `Y`: the class of wide prospects and the metric (implicit), with `hY`: the five axioms
* `S`, `T`: the wide prospects (implicit), with `hS`, `hT`: they are bounded
* `hD`: every bounded prospect belongs to the class
* `h`: the new name of each outcome
* `hv`: the volumes agree
* `hp`, `hq`: for each plan of one of the prospects there is a plan of the other that does at least
  as well

The result is the equation. -/
theorem FiveOn.same (hY : FiveOn D Y) {S T : WideProspect} (hD : ∀ S, S.Bounded → D S)
    (hS : S.Bounded)
    (hT : T.Bounded) [Fintype S.Out] [Fintype T.Out] [MeasurableSingletonClass S.Out]
    [MeasurableSingletonClass T.Out] (h : S.Out ≃ T.Out) (hv : ∀ y, S.vol {y} = T.vol {h y})
    (hp : ∀ a : S.Opt, ∃ b : T.Opt, ∀ y t, S.law a ({y} ×ˢ Iic t) ≤ T.law b ({h y} ×ˢ Iic t))
    (hq : ∀ b : T.Opt, ∃ a : S.Opt, ∀ y t, T.law b ({h y} ×ˢ Iic t) ≤ S.law a ({y} ×ˢ Iic t)) :
    Y S = Y T := by
  have m1 : Measurable h := Measurable.of_discrete
  have m2 : Measurable h.symm := Measurable.of_discrete
  have p1 : ∀ z, h ⁻¹' {z} = {h.symm z} := fun z => by
    ext y
    simp [Equiv.eq_symm_apply]
  have p2 : ∀ y, h.symm ⁻¹' {y} = {h y} := fun y => by
    ext z
    simp [Equiv.symm_apply_eq]
  refine le_antisymm ?_ ?_
  · refine hY.le_of_map hD hT hS m2 (Measure.ext_of_singleton fun y => ?_) fun a => ?_
    · rw [Measure.map_apply m2 (measurableSet_singleton y), p2, hv]
    · obtain ⟨b, hb⟩ := hp a
      refine ⟨b, fun E hE t => ?_⟩
      rw [law_sum _ E measurableSet_Iic, law_sum _ (h.symm ⁻¹' E) measurableSet_Iic,
        ← h.sum_comp]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : y ∈ E <;> simp [indicator, hy, hb y t]
  · refine hY.le_of_map hD hS hT m1 (Measure.ext_of_singleton fun z => ?_) fun b => ?_
    · rw [Measure.map_apply m1 (measurableSet_singleton z), p1, hv, h.apply_symm_apply]
    · obtain ⟨a, ha⟩ := hq b
      refine ⟨a, fun E hE t => ?_⟩
      rw [law_sum _ E measurableSet_Iic, law_sum _ (h ⁻¹' E) measurableSet_Iic, ← h.sum_comp]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : h y ∈ E <;> simp [indicator, hy, ha y t]

/-! ### Finite prospects are bounded -/

/-- The volume of one outcome.

* `S`: the prospect with finitely many outcomes
* `y`: the outcome

The result is the equation. -/
theorem Prospect.wide_vol_single (S : Prospect) (y : S.wide.Out) :
    S.wide.vol {y} = ENNReal.ofReal (S.vol y) := by
  classical
  rw [wide_vol_apply, Finset.sum_eq_single y] <;> simp +contextual

/-- The law at one outcome.

* `hD`: `MeasurableSet D`
* `S`: the prospect with finitely many outcomes
* `a`: the plan
* `y`: the outcome
* `D`: the set of times (implicit), with `hD`: it is measurable

The result is the equation. -/
theorem Prospect.wide_law_single (S : Prospect) (a : S.Opt) (y : S.wide.Out) {D : Set ℝ}
    (hD : MeasurableSet D) : S.wide.law a ({y} ×ˢ D) = S.law a y D := by
  classical
  rw [wide_law_apply S a _ hD, Finset.sum_eq_single y] <;> simp +contextual

/-- **A prospect with finitely many outcomes is bounded.**

* `hS`: `S.Ok`
* `S`: the prospect with finitely many outcomes (implicit), with `hS`: its laws

The result is the conditions of a bounded prospect. -/
theorem Prospect.Ok.wide_bounded {S : Prospect} (hS : S.Ok) : S.wide.Bounded where
  toOk := hS.wide
  finite := by
    rw [Prospect.wide_vol_apply]
    exact ENNReal.sum_ne_top.2 fun y _ => by simp
  dense := by
    refine ⟨(∑ y, (S.vol y)⁻¹).toNNReal, fun a B hB => ?_⟩
    rw [Prospect.wide_law_apply S a B MeasurableSet.univ, Prospect.wide_vol_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy, indicator_of_mem hy]
      have hv := hS.vol y
      calc S.law a y univ ≤ 1 :=
            (Finset.single_le_sum (f := fun y => S.law a y univ) (fun _ _ => zero_le)
              (Finset.mem_univ y)).trans (hS.mass a)
        _ = ENNReal.ofReal (S.vol y)⁻¹ * ENNReal.ofReal (S.vol y) := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.2 hv.le), inv_mul_cancel₀ hv.ne',
              ENNReal.ofReal_one]
        _ ≤ _ := by
            gcongr
            exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum (f := fun y => (S.vol y)⁻¹)
              (fun y _ => (inv_nonneg.2 (hS.vol y).le)) (Finset.mem_univ y))
    · rw [indicator_of_notMem hy]
      exact zero_le

/-! ### The constructions agree -/

/-- A table of chances, read as a kernel.

* `[Fintype Ω]`, `[MeasurableSpace Ω]`: `Ω` is finite; the measurable sets of `Ω`
* `S`: the prospect with finitely many outcomes (implicit)
* `Ω`: the new outcomes (implicit), finitely many
* `κ`: the table: for each old and each new outcome a chance

The result is a kernel from the old to the new outcomes. -/
noncomputable def channelKernel {S : Prospect} {Ω : Type} [Fintype Ω] [MeasurableSpace Ω]
    (κ : S.Out → Ω → ℝ) : Kernel S.wide.Out Ω :=
  Kernel.ofFunOfCountable fun y => ∑ z, ENNReal.ofReal (κ y z) • Measure.dirac z

/-- The chance of one new outcome.

* `Ω`: the new outcomes (implicit)
* `[Fintype Ω]`, `[MeasurableSpace Ω]`, `[MeasurableSingletonClass Ω]`: `Ω` is finite; the
  measurable sets of `Ω`; single points of `Ω` are measurable
* `S`: a prospect (implicit)
* `κ`: the table
* `y`: the outcome
* `z`: the new outcome

The result is the equation. -/
theorem channelKernel_single {S : Prospect} {Ω : Type} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (κ : S.Out → Ω → ℝ) (y : S.wide.Out) (z : Ω) :
    channelKernel κ y {z} = ENNReal.ofReal (κ y z) := by
  classical
  refine (_root_.sum_apply Finset.univ
    (fun z => ENNReal.ofReal (κ y z) • Measure.dirac z) {z}).trans ?_
  rw [Finset.sum_eq_single z]
  · rw [_root_.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton z)]
    simp
  · intro z' _ hne
    rw [_root_.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton z)]
    simp [hne]
  · exact fun h => (h (Finset.mem_univ z)).elim

/-- The rows of the table add up to 1, so the kernel has the mass 1.

* `Ω`: the new outcomes (implicit)
* `[Fintype Ω]`, `[MeasurableSpace Ω]`, `[MeasurableSingletonClass Ω]`: `Ω` is finite; the
  measurable sets of `Ω`; single points of `Ω` are measurable
* `S`: a prospect (implicit)
* `hκ`: `Pool.IsChannel κ`
* `κ`: the table (implicit), with `hκ`: it is one of chances whose rows add up to 1

The result is this fact. -/
theorem channelKernel_markov {S : Prospect} {Ω : Type} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {κ : S.Out → Ω → ℝ} (hκ : IsChannel κ) :
    IsMarkovKernel (channelKernel (S := S) κ) := by
  refine ⟨fun y => ⟨?_⟩⟩
  refine (_root_.sum_apply Finset.univ
    (fun z => ENNReal.ofReal (κ y z) • Measure.dirac z) univ).trans ?_
  have : ∀ z : Ω, (ENNReal.ofReal (κ y z) • Measure.dirac z : Measure Ω) univ =
      ENNReal.ofReal (κ y z) := fun z => by
    rw [_root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl fun z _ => this z, ← ENNReal.ofReal_sum_of_nonneg fun z _ => hκ.1 y z,
    hκ.2 y, ENNReal.ofReal_one]

/-- The law after a change of the outcome that nobody steers.

* `Ω`: the new outcomes (implicit)
* `[MeasurableSpace Ω]`, `[ProbabilityTheory.IsMarkovKernel K]`: the measurable sets of `Ω`; the
  laws are probabilities
* `hB`, `hE`: `MeasurableSet B`; `MeasurableSet E`
* `S`: the prospect with finitely many outcomes (implicit)
* `K`: for each old outcome the law of the new one
* `a`: the plan
* `B`: the set of outcomes (implicit), with `hB`: it is measurable
* `E`: the set of times (implicit), with `hE`: it is measurable

The result is the equation. -/
theorem law_noise_wide {S : Prospect} {Ω : Type} [MeasurableSpace Ω] (K : Kernel S.wide.Out Ω)
    [IsMarkovKernel K]
    (a : S.Opt) {B : Set Ω} (hB : MeasurableSet B) {E : Set ℝ} (hE : MeasurableSet E) :
    (S.wide.noise K).law a (B ×ˢ E) = ∑ y : S.wide.Out, K y B * S.law a y E := by
  change noiseLaw K (S.wide.law a) (B ×ˢ E) = _
  have hm : Measurable fun p : S.wide.Out × ℝ => K p.1 B :=
    (K.measurable_coe hB).comp measurable_fst
  have hU : MeasurableSet ((univ : Set S.wide.Out) ×ˢ E) := MeasurableSet.univ.prod hE
  rw [noiseLaw_prod hB hE, ← lintegral_indicator hU,
    Prospect.lintegral_wide_law S a _ (hm.indicator hU)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have : ∀ d : ℝ, ((univ : Set S.wide.Out) ×ˢ E).indicator (fun p => K p.1 B) (y, d) =
      E.indicator (fun _ => K y B) d := fun d => by
    by_cases hd : d ∈ E <;> simp [indicator, hd]
  rw [lintegral_congr this, lintegral_indicator_const hE]

/-- **The first axiom, on finite prospects**: a change of the outcome that nobody steers does not
raise power.

* `Ω`: the new outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hY`, `hS`, `hκ`, `h0`: `GoalFree.FiveOn D Y`; `S.Ok`; `Pool.IsChannel κ`; `∀ (z : Ω), ∃ y, κ y z
  ≠ 0`
* `D`, `Y`: the class of wide prospects and the metric (implicit), with `hY`: the five axioms
* `hD`: every bounded prospect belongs to the class
* `S`: the prospect with finitely many outcomes (implicit), with `hS`: its laws
* `κ`: the table of the change (implicit), with `hκ`: its rows add up to 1, and `h0`: each new
  outcome can come about

The result is the inequality. -/
theorem FiveOn.wide_noise (hY : FiveOn D Y) (hD : ∀ S, S.Bounded → D S) {S : Prospect}
    (hS : S.Ok) {Ω : Type} [Fintype Ω] {κ : S.Out → Ω → ℝ} (hκ : IsChannel κ)
    (h0 : ∀ z, ∃ y, κ y z ≠ 0) : Y (S.noise κ).wide ≤ Y S.wide := by
  let _ : MeasurableSpace Ω := ⊤
  have : DiscreteMeasurableSpace Ω := ⟨fun _ => trivial⟩
  have := channelKernel_markov hκ
  have hK := hS.wide_bounded.noise (channelKernel (S := S) κ)
  refine le_trans (le_of_eq ?_) (hY.unsteered S.wide Ω (channelKernel (S := S) κ)
    (hD _ hS.wide_bounded) (hD _ hK))
  let _ : Fintype (S.wide.noise (channelKernel (S := S) κ)).Out := inferInstanceAs (Fintype Ω)
  have : MeasurableSingletonClass (S.wide.noise (channelKernel (S := S) κ)).Out :=
    inferInstanceAs (MeasurableSingletonClass Ω)
  have law : ∀ (a : S.Opt) (z : Ω) t, (S.noise κ).wide.law a ({z} ×ˢ Iic t) =
      (S.wide.noise (channelKernel (S := S) κ)).law a ({z} ×ˢ Iic t) := fun a z t => by
    refine Eq.trans ?_ (law_noise_wide (channelKernel (S := S) κ) a (measurableSet_singleton z)
      measurableSet_Iic).symm
    refine ((S.noise κ).wide_law_single a z measurableSet_Iic).trans ?_
    refine (_root_.sum_apply Finset.univ (fun y => ENNReal.ofReal (κ y z) • S.law a y) _).trans ?_
    exact Finset.sum_congr rfl fun y _ =>
      congrArg (· * S.law a y (Iic t)) (channelKernel_single κ y z).symm
  refine hY.same hD (hS.noise hκ h0).wide_bounded hK (Equiv.refl Ω) (fun z => ?_)
    (fun a => ⟨a, fun z t => (law a z t).le⟩) fun a => ⟨a, fun z t => (law a z t).ge⟩
  refine ((S.noise κ).wide_vol_single z).trans ?_
  refine Eq.trans ?_ (Measure.bind_apply (measurableSet_singleton z)
    (channelKernel (S := S) κ).measurable.aemeasurable).symm
  rw [Prospect.lintegral_wide_vol]
  refine (ENNReal.ofReal_sum_of_nonneg fun y _ =>
    mul_nonneg (hS.vol y).le (hκ.1 y z)).trans ?_
  exact Finset.sum_congr rfl fun y _ => (ENNReal.ofReal_mul (hS.vol y).le).trans
    (congrArg (ENNReal.ofReal (S.vol y) * ·) (channelKernel_single κ y z).symm)

/-- An inequality at one outcome, cut down to a set.

* `Ω`, `B`: the new outcomes, the plans of the second prospect (implicit)
* `h`: `f y ≤ ∑' (b : B), q b * g b y`
* `E`: the set
* `f`: the smaller side
* `q`, `g`: the weights and the summands of the larger side
* `y`: the outcome, with `h`: the inequality holds there

The result is the inequality. -/
theorem indicator_le_tsum {Ω B : Type} (E : Set Ω) (f : Ω → ℝ≥0∞) (q : B → ℝ≥0∞)
    (g : B → Ω → ℝ≥0∞) (y : Ω) (h : f y ≤ ∑' b, q b * g b y) :
    E.indicator f y ≤ ∑' b, q b * E.indicator (g b) y := by
  by_cases hy : y ∈ E
  · simpa only [indicator_of_mem hy] using h
  · simp only [indicator_of_notMem hy]
    exact zero_le

/-- **The second axiom, on finite prospects**: further plans do not lower power.

* `[Fintype Ω]`, `[Nonempty A]`, `[Nonempty B]`: `Ω` is finite; `A` is not empty; `B` is not empty
* `hY`: `GoalFree.FiveOn D Y`
* `hP`: `{ Out := Ω, fin := inst✝², Opt := A, ne := inst✝¹, law := P, vol := v }.Ok`
* `hQ`: `{ Out := Ω, fin := inst✝², Opt := B, ne := inst✝, law := Q, vol := v }.Ok`
* `D`, `Y`: the class of wide prospects and the metric (implicit), with `hY`: the five axioms
* `hD`: every bounded prospect belongs to the class
* `Ω`: the outcomes, finitely many
* `v`: the volume
* `A`, `B`: the names of the plans of the two prospects
* `P`, `Q`: the laws of the two prospects, with `hP`, `hQ`: the laws of a prospect hold
* `h`: each plan of the first prospect is no better than a mixture of plans of the second

The result is the inequality. -/
theorem FiveOn.wide_morePlans (hY : FiveOn D Y) (hD : ∀ S, S.Bounded → D S) (Ω : Type)
    [Fintype Ω] (v : Ω → ℝ) (A B : Type) [Nonempty A] [Nonempty B] (P : A → Ω → Measure ℝ)
    (Q : B → Ω → Measure ℝ) (hP : (⟨Ω, A, P, v⟩ : Prospect).Ok) (hQ : (⟨Ω, B, Q, v⟩ : Prospect).Ok)
    (h : ∀ a, ∃ q : PMF B, ∀ y t, P a y (Iic t) ≤ ∑' b, q b * Q b y (Iic t)) :
    Y (⟨Ω, A, P, v⟩ : Prospect).wide ≤ Y (⟨Ω, B, Q, v⟩ : Prospect).wide := by
  let _ : MeasurableSpace Ω := ⊤
  refine hY.morePlans Ω (⟨Ω, A, P, v⟩ : Prospect).wide.vol A B (⟨Ω, A, P, v⟩ : Prospect).wide.law
    (⟨Ω, B, Q, v⟩ : Prospect).wide.law (hD _ hP.wide_bounded) (hD _ hQ.wide_bounded) fun a => ?_
  obtain ⟨q, hq⟩ := h a
  refine ⟨q, fun E _ t => ?_⟩
  refine ((⟨Ω, A, P, v⟩ : Prospect).wide_law_apply a E measurableSet_Iic).trans_le ?_
  have h1 : ∀ b, (⟨Ω, B, Q, v⟩ : Prospect).wide.law b (E ×ˢ Iic t) =
      ∑ y : Ω, E.indicator (fun y => Q b y (Iic t)) y := fun b =>
    (⟨Ω, B, Q, v⟩ : Prospect).wide_law_apply b E measurableSet_Iic
  refine le_trans ?_ (le_of_eq (tsum_congr fun b => congrArg (q b * ·) (h1 b).symm))
  simp only [Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  exact Finset.sum_le_sum fun y _ => indicator_le_tsum E _ q (fun b y => Q b y (Iic t)) y (hq y t)

/-! ### One after the other -/

/-- The law of two prospects one after the other, at a pair of outcomes: the times add up.

* `hS`, `hT`, `hE`: `S.Ok`; `T.Ok`; `MeasurableSet E`
* `S`, `T`: the prospects with finitely many outcomes (implicit), with `hS`, `hT`: their laws
* `a`: the plan
* `y`, `z`: the two outcomes
* `E`: the set of times (implicit), with `hE`: it is measurable

The result is the equation. -/
theorem wide_andThen_single {S T : Prospect} (hS : S.Ok) (hT : T.Ok)
    (a : (S.wide.andThen T.wide).Opt) (y : S.wide.Out) (z : T.wide.Out) {E : Set ℝ}
    (hE : MeasurableSet E) :
    (S.wide.andThen T.wide).law a (({(y, z)} : Set (S.wide.Out × T.wide.Out)) ×ˢ E) =
      (S.law a.1 y ∗ T.law (a.2.1 y) z) E := by
  classical
  have hyz : MeasurableSet (({(y, z)} : Set (S.wide.Out × T.wide.Out)) ×ˢ E) :=
    (measurableSet_singleton _).prod hE
  have := hS.wide.finite a.1
  have := hT.wide.finite_follow a
  have hG : Measurable fun x : (S.wide.Out × ℝ) × T.wide.Out × ℝ =>
      ((x.1.1, x.2.1), x.1.2 + x.2.2) := by fun_prop
  have hm : Measurable fun p : S.wide.Out × ℝ => T.wide.law (a.2.1 p.1)
      {q | ((p.1, q.1), p.2 + q.2) ∈ ({(y, z)} : Set (S.wide.Out × T.wide.Out)) ×ˢ E} :=
    Kernel.measurable_kernel_prodMk_left (κ := WideProspect.follow S.wide T.wide a) (hG hyz)
  rw [hS.wide.law_andThen hT.wide a hyz, Prospect.lintegral_wide_law S a.1 _ hm,
    Finset.sum_eq_single y]
  · have e : ∀ d : ℝ, {q : T.wide.Out × ℝ | ((y, q.1), d + q.2) ∈
        ({(y, z)} : Set (S.wide.Out × T.wide.Out)) ×ˢ E} = {z} ×ˢ {e | d + e ∈ E} := fun d => by
      ext q
      simp
    have hE' : ∀ d : ℝ, MeasurableSet {e : ℝ | d + e ∈ E} := fun d =>
      (measurable_const_add d) hE
    refine (lintegral_congr fun d => (congrArg (T.wide.law (a.2.1 y)) (e d)).trans
      (T.wide_law_single (a.2.1 y) z (hE' d))).trans ?_
    have : IsFiniteMeasure (T.law (a.2.1 y) z) := hT.finite (a.2.1 y) z
    rw [Measure.conv, Measure.map_apply measurable_add hE, Measure.prod_apply (measurable_add hE)]
    rfl
  · intro y' _ hne
    refine (lintegral_congr fun d => ?_).trans lintegral_zero
    have e : {q : T.wide.Out × ℝ | ((y', q.1), d + q.2) ∈
        ({(y, z)} : Set (S.wide.Out × T.wide.Out)) ×ˢ E} = ∅ := by
      ext q
      simp [hne]
    rw [e, measure_empty]
  · exact fun h => (h (Finset.mem_univ y)).elim

/-- Two finite prospects one after the other, read as a wide prospect.

* `hY`, `hS`, `hT`: `GoalFree.FiveOn D Y`; `S.Ok`; `T.Ok`
* `D`, `Y`: the class of wide prospects and the metric (implicit), with `hY`: the five axioms
* `hD`: every bounded prospect belongs to the class
* `S`, `T`: the prospects with finitely many outcomes (implicit), with `hS`, `hT`: their laws

The result is the equation. -/
theorem FiveOn.wide_andThen (hY : FiveOn D Y) (hD : ∀ S, S.Bounded → D S) {S T : Prospect}
    (hS : S.Ok) (hT : T.Ok) : Y (S.andThen T).wide = Y (S.wide.andThen T.wide) := by
  let _ : Fintype (S.wide.andThen T.wide).Out := inferInstanceAs (Fintype (S.Out × T.Out))
  have : MeasurableSingletonClass (S.wide.andThen T.wide).Out :=
    inferInstanceAs (MeasurableSingletonClass (S.wide.Out × T.wide.Out))
  refine hY.same hD (hS.andThen hT).wide_bounded (hS.wide_bounded.andThen hT.wide_bounded)
    (Equiv.refl (S.Out × T.Out)) (fun z => ?_)
    (fun a => ⟨(a.1, ⟨a.2, Measurable.of_discrete⟩), fun z t => ?_⟩)
    fun a => ⟨(a.1, a.2.1), fun z t => ?_⟩
  · refine ((S.andThen T).wide_vol_single z).trans ?_
    have h1 : S.wide.vol.prod T.wide.vol {z} = S.wide.vol {z.1} * T.wide.vol {z.2} := by
      have := hT.wide.sigma
      exact (congrArg (S.wide.vol.prod T.wide.vol) (singleton_prod_singleton).symm).trans
        (Measure.prod_prod _ _)
    refine Eq.trans ?_ (h1.trans (congrArg₂ (· * ·) (S.wide_vol_single z.1)
      (T.wide_vol_single z.2))).symm
    exact ENNReal.ofReal_mul (hS.vol _).le
  · exact ((S.andThen T).wide_law_single a z measurableSet_Iic).trans_le
      (wide_andThen_single hS hT (a.1, ⟨a.2, Measurable.of_discrete⟩) z.1 z.2 measurableSet_Iic).ge
  · exact (wide_andThen_single hS hT a z.1 z.2 measurableSet_Iic).trans_le
      ((S.andThen T).wide_law_single (a.1, a.2.1) z measurableSet_Iic).ge

/-! ### Choices, fair lots and lots -/

/-- Single outcomes are measurable in a sum if they are in both parts.

* `[MeasurableSpace Ω]`, `[MeasurableSpace Ω']`, `[MeasurableSingletonClass Ω]`,
  `[MeasurableSingletonClass Ω']`: the measurable sets of `Ω`; the measurable sets of `Ω'`; single
  points of `Ω` are measurable; single points of `Ω'` are measurable
* `Ω`, `Ω'`: the two parts (implicit)

The result is this fact. -/
theorem singleton_sum {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass Ω'] :
    MeasurableSingletonClass (Ω ⊕ Ω') := by
  refine ⟨fun z => ?_⟩
  rcases z with y | y
  · rw [← image_singleton]
    exact (embedding_inl (Ω := Ω) (Ω' := Ω')).measurableSet_image.2 (measurableSet_singleton y)
  · rw [← image_singleton]
    exact (embedding_inr (Ω := Ω) (Ω' := Ω')).measurableSet_image.2 (measurableSet_singleton y)

/-- The volume of an outcome of the first prospect in a choice.

* `S`, `T`: the prospects with finitely many outcomes
* `y`: the outcome

The result is the equation. -/
theorem vol_choice_single_inl (S T : Prospect) (y : S.wide.Out) :
    (S.wide.choice T.wide).vol {(Sum.inl y : S.wide.Out ⊕ T.wide.Out)} =
      ENNReal.ofReal (S.vol y) := by
  have : MeasurableSingletonClass (S.wide.Out ⊕ T.wide.Out) := singleton_sum
  refine (WideProspect.vol_choice S.wide T.wide (measurableSet_singleton _)).trans ?_
  rw [show (Sum.inl ⁻¹' {(Sum.inl y : S.wide.Out ⊕ T.wide.Out)}) = {y} by ext; simp,
    show (Sum.inr ⁻¹' {(Sum.inl y : S.wide.Out ⊕ T.wide.Out)}) = ∅ by ext; simp,
    measure_empty, add_zero, Prospect.wide_vol_single]

/-- The volume of an outcome of the second prospect in a choice.

* `S`, `T`: the prospects with finitely many outcomes
* `y`: the outcome

The result is the equation. -/
theorem vol_choice_single_inr (S T : Prospect) (y : T.wide.Out) :
    (S.wide.choice T.wide).vol {(Sum.inr y : S.wide.Out ⊕ T.wide.Out)} =
      ENNReal.ofReal (T.vol y) := by
  have : MeasurableSingletonClass (S.wide.Out ⊕ T.wide.Out) := singleton_sum
  refine (WideProspect.vol_choice S.wide T.wide (measurableSet_singleton _)).trans ?_
  rw [show (Sum.inl ⁻¹' {(Sum.inr y : S.wide.Out ⊕ T.wide.Out)}) = ∅ by ext; simp,
    show (Sum.inr ⁻¹' {(Sum.inr y : S.wide.Out ⊕ T.wide.Out)}) = {y} by ext; simp,
    measure_empty, zero_add, Prospect.wide_vol_single]

/-- A choice between two finite prospects, read as a wide prospect.

* `hY`, `hS`, `hT`: `GoalFree.FiveOn D Y`; `S.Ok`; `T.Ok`
* `D`, `Y`: the class of wide prospects and the metric (implicit), with `hY`: the five axioms
* `hD`: every bounded prospect belongs to the class
* `S`, `T`: the prospects with finitely many outcomes (implicit), with `hS`, `hT`: their laws

The result is the equation. -/
theorem FiveOn.wide_choice (hY : FiveOn D Y) (hD : ∀ S, S.Bounded → D S) {S T : Prospect}
    (hS : S.Ok) (hT : T.Ok) : Y (S.choice T).wide = Y (S.wide.choice T.wide) := by
  let _ : Fintype (S.wide.choice T.wide).Out := inferInstanceAs (Fintype (S.Out ⊕ T.Out))
  have one : MeasurableSingletonClass (S.wide.Out ⊕ T.wide.Out) := singleton_sum
  have : MeasurableSingletonClass (S.wide.choice T.wide).Out := one
  have law : ∀ (a : S.Opt ⊕ T.Opt) (z : S.wide.Out ⊕ T.wide.Out) t,
      (S.choice T).wide.law a (({z} : Set (S.Out ⊕ T.Out)) ×ˢ Iic t) =
        (S.wide.choice T.wide).law a (({z} : Set (S.wide.Out ⊕ T.wide.Out)) ×ˢ Iic t) := by
    intro a z t
    refine ((S.choice T).wide_law_single a z measurableSet_Iic).trans ?_
    rcases a with a | b
    · refine Eq.trans ?_ (WideProspect.law_choice_inl S.wide T.wide a (measurableSet_singleton z)
        measurableSet_Iic).symm
      rcases z with y | y
      · rw [show (Sum.inl ⁻¹' {(Sum.inl y : S.wide.Out ⊕ T.wide.Out)}) = {y} by ext; simp,
          S.wide_law_single a y measurableSet_Iic]
        rfl
      · rw [show (Sum.inl ⁻¹' {(Sum.inr y : S.wide.Out ⊕ T.wide.Out)}) = ∅ by ext; simp,
          empty_prod, measure_empty]
        rfl
    · refine Eq.trans ?_ (WideProspect.law_choice_inr S.wide T.wide b (measurableSet_singleton z)
        measurableSet_Iic).symm
      rcases z with y | y
      · rw [show (Sum.inr ⁻¹' {(Sum.inl y : S.wide.Out ⊕ T.wide.Out)}) = ∅ by ext; simp,
          empty_prod, measure_empty]
        rfl
      · rw [show (Sum.inr ⁻¹' {(Sum.inr y : S.wide.Out ⊕ T.wide.Out)}) = {y} by ext; simp,
          T.wide_law_single b y measurableSet_Iic]
        rfl
  refine hY.same hD (hS.choice hT).wide_bounded (hS.wide_bounded.choice hT.wide_bounded)
    (Equiv.refl (S.Out ⊕ T.Out)) (fun z => ?_) (fun a => ⟨a, fun z t => (law a z t).le⟩)
    fun a => ⟨a, fun z t => (law a z t).ge⟩
  rcases z with y | y
  · exact ((S.choice T).wide_vol_single (Sum.inl y)).trans (vol_choice_single_inl S T y).symm
  · exact ((S.choice T).wide_vol_single (Sum.inr y)).trans (vol_choice_single_inr S T y).symm

/-- A fair lot in the place of this choice, read as a wide prospect.

* `hY`, `hS`, `hT`: `GoalFree.FiveOn D Y`; `S.Ok`; `T.Ok`
* `D`, `Y`: the class of wide prospects and the metric (implicit), with `hY`: the five axioms
* `hD`: every bounded prospect belongs to the class
* `S`, `T`: the prospects with finitely many outcomes (implicit), with `hS`, `hT`: their laws

The result is the equation. -/
theorem FiveOn.wide_coin (hY : FiveOn D Y) (hD : ∀ S, S.Bounded → D S) {S T : Prospect}
    (hS : S.Ok) (hT : T.Ok) : Y (S.coin T).wide = Y (S.wide.coin T.wide) := by
  let _ : Fintype (S.wide.coin T.wide).Out := inferInstanceAs (Fintype (S.Out ⊕ T.Out))
  have one : MeasurableSingletonClass (S.wide.Out ⊕ T.wide.Out) := singleton_sum
  have : MeasurableSingletonClass (S.wide.coin T.wide).Out := one
  have law : ∀ (a : S.Opt × T.Opt) (z : S.wide.Out ⊕ T.wide.Out) t,
      (S.coin T).wide.law a (({z} : Set (S.Out ⊕ T.Out)) ×ˢ Iic t) =
        (S.wide.coin T.wide).law a (({z} : Set (S.wide.Out ⊕ T.wide.Out)) ×ˢ Iic t) := by
    intro a z t
    refine ((S.coin T).wide_law_single a z measurableSet_Iic).trans ?_
    refine Eq.trans ?_ (WideProspect.law_coin S.wide T.wide a (measurableSet_singleton z)
      measurableSet_Iic).symm
    rcases z with y | y
    · rw [show (Sum.inl ⁻¹' {(Sum.inl y : S.wide.Out ⊕ T.wide.Out)}) = {y} by ext; simp,
        show (Sum.inr ⁻¹' {(Sum.inl y : S.wide.Out ⊕ T.wide.Out)}) = ∅ by ext; simp,
        empty_prod, measure_empty, mul_zero, add_zero, S.wide_law_single a.1 y measurableSet_Iic]
      rfl
    · rw [show (Sum.inl ⁻¹' {(Sum.inr y : S.wide.Out ⊕ T.wide.Out)}) = ∅ by ext; simp,
        show (Sum.inr ⁻¹' {(Sum.inr y : S.wide.Out ⊕ T.wide.Out)}) = {y} by ext; simp,
        empty_prod, measure_empty, mul_zero, zero_add, T.wide_law_single a.2 y measurableSet_Iic]
      rfl
  refine hY.same hD (hS.coin hT).wide_bounded (hS.wide_bounded.coin hT.wide_bounded)
    (Equiv.refl (S.Out ⊕ T.Out)) (fun z => ?_) (fun a => ⟨a, fun z t => (law a z t).le⟩)
    fun a => ⟨a, fun z t => (law a z t).ge⟩
  rcases z with y | y
  · exact ((S.coin T).wide_vol_single (Sum.inl y)).trans (vol_choice_single_inl S T y).symm
  · exact ((S.coin T).wide_vol_single (Sum.inr y)).trans (vol_choice_single_inr S T y).symm

/-- Finite prospects, one for each result of a lot, read as wide ones.

* `C`: what the lot can show (implicit)
* `S`: for each result of the lot a prospect with finitely many outcomes

The result is for each result of the lot a wide prospect. -/
noncomputable def wides {C : Type} (S : C → Prospect) : C → WideProspect := fun c => (S c).wide

section Lot

variable {C : Type} [Fintype C] (γ : C → ℝ) (S : C → Prospect)

omit [Fintype C] in
/-- Single outcomes after a lot are measurable.

* `C`: what the lot can show (implicit)
* `S`: for each result of the lot a prospect with finitely many outcomes

The result is this fact. -/
theorem single_lot : MeasurableSingletonClass (Σ c, (wides S c).Out) :=
  ⟨fun _ => measurableSet_sigma.2 fun c =>
    MeasurableSet.of_discrete (α := (S c).wide.Out)⟩

omit [Fintype C] in
/-- An outcome after a lot, seen from its own part.

* `C`: what the lot can show (implicit)
* `S`: for each result of the lot a prospect with finitely many outcomes
* `c`: the result of the lot
* `y`: the outcome

The result is the equation. -/
theorem wides_part_same (c : C) (y : (wides S c).Out) :
    WideProspect.part (wides S) c ⁻¹' {(⟨c, y⟩ : Σ c, (wides S c).Out)} = {y} := by
  ext y'
  exact ⟨fun h => eq_of_heq (Sigma.mk.inj h).2, fun h => congrArg (Sigma.mk c) h⟩

omit [Fintype C] in
/-- An outcome after a lot, seen from another part.

* `C`: what the lot can show (implicit)
* `hne`: `c' ≠ c`
* `S`: for each result of the lot a prospect with finitely many outcomes
* `c`, `c'`: the result of the lot and another one (implicit), with `hne`: they differ
* `y`: the outcome

The result is the equation. -/
theorem wides_part_other {c c' : C} (y : (wides S c).Out) (hne : c' ≠ c) :
    WideProspect.part (wides S) c' ⁻¹' {(⟨c, y⟩ : Σ c, (wides S c).Out)} = ∅ := by
  ext y'
  exact ⟨fun h => hne (Sigma.mk.inj h).1, fun h => h.elim⟩

/-- The law after a lot, at one outcome.

* `C`: what the lot can show (implicit)
* `[Fintype C]`: `C` is finite
* `hE`: `MeasurableSet E`
* `γ`: the chances of the lot
* `S`: for each result of the lot a prospect with finitely many outcomes
* `f`: for each result of the lot a plan
* `c`: the result of the lot
* `y`: the outcome
* `E`: the set of times (implicit), with `hE`: it is measurable

The result is the equation. -/
theorem law_lot_single (f : ∀ c, (S c).Opt) (c : C) (y : (wides S c).Out) {E : Set ℝ}
    (hE : MeasurableSet E) : (WideProspect.lot γ (wides S)).law f
      (({⟨c, y⟩} : Set (Σ c, (wides S c).Out)) ×ˢ E) =
        ENNReal.ofReal (γ c) * (S c).law (f c) y E := by
  classical
  have := single_lot S
  rw [WideProspect.law_lot γ (wides S) f (measurableSet_singleton _) hE, Finset.sum_eq_single c,
    wides_part_same]
  · exact congrArg (ENNReal.ofReal (γ c) * ·) ((S c).wide_law_single (f c) y hE)
  · intro c' _ hne
    rw [wides_part_other S y hne, empty_prod, measure_empty, mul_zero]
  · exact fun h => (h (Finset.mem_univ c)).elim

/-- The volume of one outcome after a lot.

* `C`: what the lot can show (implicit)
* `[Fintype C]`: `C` is finite
* `γ`: the chances of the lot
* `S`: for each result of the lot a prospect with finitely many outcomes
* `c`: the result of the lot
* `y`: the outcome

The result is the equation. -/
theorem vol_lot_single (c : C) (y : (wides S c).Out) :
    (WideProspect.lot γ (wides S)).vol ({⟨c, y⟩} : Set (Σ c, (wides S c).Out)) =
      ENNReal.ofReal (γ c) * ENNReal.ofReal ((S c).vol y) := by
  classical
  have := single_lot S
  rw [WideProspect.vol_lot γ (wides S) (measurableSet_singleton _), Finset.sum_eq_single c,
    wides_part_same]
  · exact congrArg (ENNReal.ofReal (γ c) * ·) ((S c).wide_vol_single y)
  · intro c' _ hne
    rw [wides_part_other S y hne, measure_empty, mul_zero]
  · exact fun h => (h (Finset.mem_univ c)).elim

end Lot

/-- A lot that is seen, followed by finite prospects, read as a wide prospect.

* `C`: what the lot can show (implicit)
* `[Fintype C]`: `C` is finite
* `hY`, `hγ`, `h1`, `hS`: `GoalFree.FiveOn D Y`; `∀ (c : C), 0 < γ c`; `∑ c, γ c = 1`; `∀ (c : C),
  (S c).Ok`
* `D`, `Y`: the class of wide prospects and the metric (implicit), with `hY`: the five axioms
* `hD`: every bounded prospect belongs to the class
* `γ`: the chances of the lot (implicit), with `hγ`: they are positive, and `h1`: they add up to 1
* `S`: for each result of the lot a prospect with finitely many outcomes (implicit), with `hS`: its
  laws

The result is the equation. -/
theorem FiveOn.wide_lot (hY : FiveOn D Y) (hD : ∀ S, S.Bounded → D S) {C : Type} [Fintype C]
    {γ : C → ℝ} (hγ : ∀ c, 0 < γ c) (h1 : ∑ c, γ c = 1) {S : C → Prospect} (hS : ∀ c, (S c).Ok) :
    Y (Prospect.lot γ S).wide = Y (WideProspect.lot γ (wides S)) := by
  let _ : Fintype (WideProspect.lot γ (wides S)).Out := inferInstanceAs (Fintype (Σ c, (S c).Out))
  have : MeasurableSingletonClass (WideProspect.lot γ (wides S)).Out := single_lot S
  have law : ∀ (f : ∀ c, (S c).Opt) (z : Σ c, (S c).Out) t,
      (Prospect.lot γ S).wide.law f (({z} : Set (Σ c, (S c).Out)) ×ˢ Iic t) =
        (WideProspect.lot γ (wides S)).law f (({z} : Set (Σ c, (wides S c).Out)) ×ˢ Iic t) := by
    rintro f ⟨c, y⟩ t
    exact ((Prospect.lot γ S).wide_law_single f ⟨c, y⟩ measurableSet_Iic).trans
      (law_lot_single γ S f c y measurableSet_Iic).symm
  refine hY.same hD (Prospect.ok_lot hγ h1 hS).wide_bounded
    (WideProspect.Bounded.lot hγ h1 fun c => (hS c).wide_bounded)
    (Equiv.refl (Σ c, (S c).Out)) (fun z => ?_) (fun a => ⟨a, fun z t => (law a z t).le⟩)
    fun a => ⟨a, fun z t => (law a z t).ge⟩
  obtain ⟨c, y⟩ := z
  exact ((Prospect.lot γ S).wide_vol_single ⟨c, y⟩).trans
    ((ENNReal.ofReal_mul (hγ c).le).trans (vol_lot_single γ S c y).symm)

/-! ### The axioms on finite prospects -/

/-- **The five axioms on wide prospects give the five axioms on prospects with finitely many
outcomes.**

* `hY`: `GoalFree.FiveOn D Y`
* `D`, `Y`: the class of wide prospects and the metric (implicit), with `hY`: the five axioms
* `hD`: every bounded prospect belongs to the class

The result is the five axioms of `Prospects.lean` for the metric, read there as a real number. -/
theorem FiveOn.prospectAxioms (hY : FiveOn D Y) (hD : ∀ S, S.Bounded → D S) :
    ProspectAxioms fun S => (Y S.wide).toReal where
  unsteered := fun S Ω _ κ hS hκ h0 =>
    EReal.toReal_le_toReal (hY.wide_noise hD hS hκ h0) (hY.real _ (hS.noise hκ h0)).1
      (hY.real _ hS).2
  morePlans := fun Ω _ v A B _ _ P Q hP hQ h =>
    EReal.toReal_le_toReal (hY.wide_morePlans hD Ω v A B P Q hP hQ h) (hY.real _ hP).1
      (hY.real _ hQ).2
  oneAfterOther := fun S T hS hT => by
    have h1 := hY.real _ hS
    have h2 := hY.real _ hT
    change (Y (S.andThen T).wide).toReal = _
    rw [hY.wide_andThen hD hS hT, hY.oneAfterOther _ _ (hD _ hS.wide_bounded)
      (hD _ hT.wide_bounded), EReal.toReal_add h1.2 h1.1 h2.2 h2.1]
  seenLot := by
    obtain ⟨φ, hφ, h⟩ := hY.seenLot
    have fin : ∀ x : ℝ, φ x ≠ ⊥ ∧ φ x ≠ ⊤ := fun x =>
      ⟨((bot_le.trans_lt (hφ (EReal.bot_lt_coe x)))).ne',
        ((hφ (EReal.coe_lt_top x)).trans_le le_top).ne⟩
    refine ⟨fun x => (φ x).toReal, fun x y hxy => ?_, fun C _ γ S hγ h1 hS => ?_⟩
    · have h2 := hφ (EReal.coe_lt_coe hxy)
      rwa [← EReal.coe_toReal (fin x).2 (fin x).1, ← EReal.coe_toReal (fin y).2 (fin y).1,
        EReal.coe_lt_coe_iff] at h2
    · have e : ∀ c, ((Y (S c).wide).toReal : EReal) = Y (S c).wide := fun c =>
        EReal.coe_toReal (hY.real _ (hS c)).2 (hY.real _ (hS c)).1
      have hL := Prospect.ok_lot hγ h1 hS
      have e' : ((Y (Prospect.lot γ S).wide).toReal : EReal) = Y (Prospect.lot γ S).wide :=
        EReal.coe_toReal (hY.real _ hL).2 (hY.real _ hL).1
      have h2 := h C γ (wides S) hγ h1 fun c => hD _ (hS c).wide_bounded
      rw [← hY.wide_lot hD hγ h1 hS, ← e'] at h2
      change (φ ((Y (Prospect.lot γ S).wide).toReal : EReal)).toReal = _
      rw [h2]
      have h3 : ∀ c, ((γ c : ℝ) : EReal) * φ (Y (wides S c)) =
          ((γ c * (φ ((Y (S c).wide).toReal : EReal)).toReal : ℝ) : EReal) := fun c => by
        rw [EReal.coe_mul, EReal.coe_toReal (fin _).2 (fin _).1, e c]
        rfl
      rw [Finset.sum_congr rfl fun c _ => h3 c, ← EReal.coe_finsetSum, EReal.toReal_coe]
  lotForChoice := fun S T hS hT => by
    have h1 := hY.real _ (hS.choice hT)
    change (Y (S.coin T).wide).toReal = (Y (S.choice T).wide).toReal - 1
    rw [hY.wide_coin hD hS hT, hY.lotForChoice _ _ (hD _ hS.wide_bounded) (hD _ hT.wide_bounded),
      ← hY.wide_choice hD hS hT, EReal.toReal_sub (y := 1) h1.2 h1.1 (EReal.coe_ne_top 1)
        (EReal.coe_ne_bot 1), EReal.toReal_one]

end GoalFree

end SafeAgents
