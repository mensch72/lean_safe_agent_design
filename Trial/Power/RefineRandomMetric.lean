import SafeAgents.Power.CompoundMerge
import SafeAgents.Power.CompoundMetric
import SafeAgents.Power.WholeLowSat
import Trial.Models.ReorderChain
import Trial.Power.RefineRandom
import Trial.Power.StayCount

/-!
# The whole metric of a model as the limit of the metrics of almost all fine refinements

`RefineRandom.lean` shows this for the count of one person: nature splits every landing into `n`
micro-landings of equal volume, between which nobody can steer, and draws the shares of the
probability at random; for almost every draw the count of the refined hierarchy tends to that of the
coarse one with another unit of volume. Here the same is shown for everything else in the candidate
metric, level by level, with one and the same change of the unit (`MetricPar.forSplit`):

* the power of all, `P` (`tendsto_metricP_micro`);
* the count of powerlessness `V_L` and the long-term power `L` (`tendsto_metricVL_micro`,
  `tendsto_metricL_micro`);
* the values `Q` of the actions of the robot and the probabilities of its soft rule
  (`tendsto_metricQ_micro`, `tendsto_metricPi_micro`).

So a robot that applies the rule to a coarse model, with a unit of volume fitted to the assumed law
of the details, does nearly what the rule tells it to do on almost every fine refinement of this
kind. The reason is that the levels `P` and `L` see the refinement only through the counts:

* **The micro-landings carry no information for the robot.** The count is the same at all
  micro-landings of a state (`count_micro_label`), and so `V_L` of the refined hierarchy obeys the
  equation of the coarse one, with other powers (`lowCount_micro`, `afterLow_micro`).
* **The powers are continuous in the counts**, and a value of `V_L` depends on finitely many of them
  (`tendsto_linSolve`).

`metricVL_pos` and `afterLow_pos` give the positivity that the logarithms need.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace SafeAgents

/-- **The metric with the unit of volume that fits to a law of random detail**: `p₀` is replaced by
`p₀ · C^(1/(ζ−1))` with the factor `C` of the law (`splitFactor`).

* `m`: the parameters of the metric for the refined hierarchy
* `ν`: the law of the numbers from which the shares are made

The result is the list of parameters for the coarse hierarchy. -/
noncomputable def MetricPar.forSplit (m : MetricPar) (ν : Measure ℝ) : MetricPar :=
  { m with p₀ := m.p₀ * splitFactor m.ζ ν ^ (1 / (m.ζ - 1)) }

/-- The mean of a function that does not see the micro-landing.

* `D`, `X`: the durations and the states (implicit)
* `n`: the number of micro-landings (implicit)
* `d`: the law of the move (implicit)
* `p`, `hp`: the shares of each landing, with the sum 1 (the first one implicit)
* `f`, `g`, `hfg`: a function on the refined moves with the values of `g` (the first two implicit)

The result is an equality. -/
theorem expect_shares {D X : Type} {n : ℕ} {d : Meas ℝ (D × X)} {p : X → Fin n → ℝ}
    (hp : ∀ x, ∑ j, p x j = 1) {f : D × (X × Fin n) → ℝ} {g : D × X → ℝ}
    (hfg : ∀ dx j, f (dx.1, (dx.2, j)) = g dx) :
    Meas.expect (d.bind fun dx => ∑ j, p dx.2 j • Meas.pure (dx.1, (dx.2, j))) f =
      Meas.expect d g := by
  rw [Meas.expect_bind]
  refine Meas.expect_congr fun dx _ => ?_
  rw [compound_expect_sum]
  simp only [Meas.expect_smul, Meas.expect_pure, hfg, smul_eq_mul, ← Finset.sum_mul, hp, one_mul]

namespace Hierarchy

variable {D H A Ar ι : Type} {St : ι → Type}

section Project

variable {Hy : Hierarchy ℝ D H A Ar ι St} {n : ℕ} [NeZero n] {P : (i : ι) → St i → St i → Fin n → ℝ}

/-- The moves of the refined hierarchy under the behaviour that aims at nothing lower the rank if
those of the coarse one do.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `n`, `[NeZero n]`: the hierarchy and the number of
  micro-landings (implicit)
* `hf`: the law for the coarse hierarchy
* `P`: the shares

The result is `(Hy.micro n P).FlowLaw`. -/
theorem micro_flowLaw (hf : Hy.FlowLaw) (P : (i : ι) → St i → St i → Fin n → ℝ) :
    (Hy.micro n P).FlowLaw := by
  classical
  intro i z up hh ht m hm
  have hh' : Hy.hand (⟨i, z.1⟩ :: forget up) = none := by
    have := hand_micro (Hy := Hy) (P := P) (⟨i, z⟩ :: up)
    rw [hh] at this
    exact this.symm
  obtain ⟨dx, hdx, hm'⟩ := Meas.exists_of_mem_support_bind hm
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hm')
  have e : m = (dx.1, (dx.2, j)) :=
    Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul hj))
  rw [e]
  exact hf i z.1 (forget up) hh' ht dx hdx

/-- **The count is the same at all micro-landings of a state.**

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `n`, `[NeZero n]`: the hierarchy and the number of
  micro-landings (implicit)
* `hl`: the hierarchy is lawful
* `P`: the shares
* `ζ`, `p₀`, `disc`: the exponent, the yardstick and the discount function
* `Vbar`, `h`: the counts at the edge and the player
* `s`: a situation with labels

The result is an equality of the counts at `s` and at the same situation with the labels 0. -/
theorem count_micro_label (hl : Hy.Lawful) (P : (i : ι) → St i → St i → Fin n → ℝ) (ζ p₀ : ℝ)
    (disc : D → ℝ) (Vbar : H → Sit ι St → ℝ) (h : H) (s : Sit ι fun i => St i × Fin n) :
    (Hy.micro n P).count (termReal ζ) p₀ disc (fun h s => Vbar h (forget s)) h s =
      (Hy.micro n P).count (termReal ζ) p₀ disc (fun h s => Vbar h (forget s)) h
        (label n (forget s)) := by
  rw [count_micro hl, count_micro hl, forget_label]

/-- **The count of powerlessness of the refined hierarchy obeys the coarse equation**, if the lack
of power does not depend on the micro-landing.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `n`, `[NeZero n]`, `P`: the hierarchy and the shares
  (implicit)
* `hl`, `hf`: the hierarchy is lawful, and its moves lower the rank
* `hP`: the shares of each landing add up to 1
* `low'`, `low`, `hlow`: the lack of power on the refined situations has the values of `low` (the
  first two implicit)
* `tw`, `discR`: the weight of a stay and the discount function
* `VLbar`: the values at the edge
* `s`: a situation with labels

The result is an equality. -/
theorem lowCount_micro (hl : Hy.Lawful) (hf : Hy.FlowLaw) (hP : ∀ i x x', ∑ j, P i x x' j = 1)
    {low' : Sit ι (fun i => St i × Fin n) → ℝ} {low : Sit ι St → ℝ}
    (hlow : ∀ s, low' s = low (forget s)) (tw discR : D → ℝ) (VLbar : Sit ι St → ℝ)
    (s : Sit ι fun i => St i × Fin n) :
    (Hy.micro n P).lowCount low' tw discR (fun s => VLbar (forget s)) s =
      Hy.lowCount low tw discR VLbar (forget s) := by
  refine (congrFun (lowCount_unique _ (micro_lawful hl P).hand (micro_flowLaw hf P) low' tw discR
    (fun s => VLbar (forget s)) (fun s => Hy.lowCount low tw discR VLbar (forget s))
    fun s => ?_) s).symm
  have hhand := hand_micro (Hy := Hy) (P := P) s
  cases hμ : (Hy.micro n P).hand s with
  | some μ =>
    rw [hμ] at hhand
    rw [lowConst, lowKern, hμ, Option.isSome_some, ite_eq_left rfl, Option.getD_some, zero_add,
      lowCount_hand Hy hl.hand hf _ _ _ _ hhand.symm, Meas.expect_map]
  | none =>
    rw [hμ] at hhand
    have hh : Hy.hand (forget s) = none := hhand.symm
    rw [lowConst, lowKern, hμ, Option.isSome_none, ite_eq_right Bool.false_ne_true,
      Option.getD_none]
    cases s with
    | nil =>
      rw [ite_eq_left (show (Hy.micro n P).atEdge [] = true from rfl),
        lowCount_edge Hy _ _ _ _ hh rfl]
      simp [flowKern, Meas.expect]
    | cons iz up =>
      obtain ⟨i, x, j⟩ := iz
      cases ht : (Hy.model i).terminal x with
      | true =>
        rw [ite_eq_left (show (Hy.micro n P).atEdge (⟨i, (x, j)⟩ :: up) = true from ht),
          lowCount_edge Hy _ _ _ _ hh ht, flowKern_cons,
          ite_eq_left (show ((Hy.micro n P).model i).terminal (x, j) = true from ht)]
        simp [Meas.expect]
      | false =>
        rw [ite_eq_right (show ¬(Hy.micro n P).atEdge (⟨i, (x, j)⟩ :: up) = true by
            show ¬(Hy.model i).terminal x = true
            simp [ht]), flowKern_cons,
          ite_eq_right (show ¬((Hy.micro n P).model i).terminal (x, j) = true by
            show ¬(Hy.model i).terminal x = true
            simp [ht])]
        have e := lowCount_move Hy hl.hand hf low tw discR VLbar (ix := ⟨i, x⟩)
          (up := forget up) hh ht
        rw [show forget (⟨i, (x, j)⟩ :: up) = (⟨i, x⟩ :: forget up : Sit ι St) from rfl, e,
          Meas.expect_add_fun, hlow, Meas.expect_bind]
        congr 1
        · rw [← smul_eq_mul, stayOf, ← Meas.expect_smul_fun]
          exact (expect_shares (d := (Hy.model i).moveLaw x) (hP i x) fun dx j => rfl).symm
        · refine (expect_shares (d := (Hy.model i).moveLaw x) (hP i x) fun dx j => ?_).symm
          rw [Meas.expect_smul, Meas.expect_pure, smul_eq_mul]
          rfl

/-- The law of the settled situation of the refined hierarchy is that of the coarse one, after the
labels are forgotten.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `n`, `[NeZero n]`, `P`: the hierarchy and the shares
  (implicit)
* `hl`: the hierarchy is lawful
* `v`: a value of the coarse situations
* `s`: a situation with labels

The result is an equality of means. -/
theorem settle_micro (hl : Hy.Lawful) (v : Sit ι St → ℝ) (s : Sit ι fun i => St i × Fin n) :
    Meas.expect ((Hy.micro n P).settle s) (fun s => v (forget s)) =
      Meas.expect (Hy.settle (forget s)) v := by
  induction hr : (Hy.micro n P).rank s using Nat.strong_induction_on generalizing s with
  | _ r ih =>
    have hhand := hand_micro (Hy := Hy) (P := P) s
    cases hμ : (Hy.micro n P).hand s with
    | some μ =>
      rw [hμ] at hhand
      rw [settle_some _ (micro_lawful hl P).hand hμ, settle_some _ hl.hand hhand.symm,
        Meas.expect_bind, Meas.expect_bind, Meas.expect_map]
      exact Meas.expect_congr fun s' hs' =>
        ih _ (hr ▸ (micro_lawful hl P).hand s μ hμ s' hs') s' rfl
    | none =>
      rw [hμ] at hhand
      rw [settle_none _ hμ, settle_none _ hhand.symm, Meas.expect_pure, Meas.expect_pure]

/-- **The value expected after an action of the robot** is the same in the refined hierarchy.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `n`, `[NeZero n]`, `P`: the hierarchy and the shares
  (implicit)
* `hl`: the hierarchy is lawful
* `hP`: the shares of each landing add up to 1
* `v`: a value of the coarse situations
* `a`: the action
* `s`: a situation with labels

The result is an equality. -/
theorem afterLow_micro (hl : Hy.Lawful) (hP : ∀ i x x', ∑ j, P i x x' j = 1) (v : Sit ι St → ℝ)
    (a : Ar) (s : Sit ι fun i => St i × Fin n) :
    (Hy.micro n P).afterLow (fun s => v (forget s)) a s = Hy.afterLow v a (forget s) := by
  cases s with
  | nil => rfl
  | cons iz up =>
    obtain ⟨i, x, j⟩ := iz
    exact expect_shares (d := (Hy.model i).moveLawOf x a) (hP i x) fun dx j => settle_micro hl v _

end Project

section Limit

variable {Hy : Hierarchy ℝ ℝ H A Ar ι St} [Fintype H] {m : MetricPar}

/-- The long-term count of the refined hierarchy is a count of the coarse hierarchy with the powers
of the refined one.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `[Fintype H]`: the hierarchy and its finitely many players
  (implicit)
* `m`: the parameters of the metric (implicit)
* `n`, `[NeZero n]`, `P`: the number of micro-landings and the shares (implicit)
* `hl`, `hf`: the hierarchy is lawful, and its moves lower the rank
* `hP`: the shares of each landing add up to 1
* `Vbar`, `VLbar`: the values at the edge, which do not see the micro-landing
* `s`: a situation with labels

The result is an equality. -/
theorem metricVL_micro {n : ℕ} [NeZero n] {P : (i : ι) → St i → St i → Fin n → ℝ} (hl : Hy.Lawful)
    (hf : Hy.FlowLaw) (hP : ∀ i x x', ∑ j, P i x x' j = 1) (Vbar : H → Sit ι St → ℝ)
    (VLbar : Sit ι St → ℝ) (s : Sit ι fun i => St i × Fin n) :
    (Hy.micro n P).metricVL m (fun h s => Vbar h (forget s)) (fun s => VLbar (forget s)) s =
      Hy.lowCount
        (fun s => (Hy.micro n P).metricLow m (fun h s => Vbar h (forget s)) (label n s))
        (stayExp m.ωr) (expFactor m.ωr) VLbar (forget s) := by
  refine lowCount_micro hl hf hP (fun s => ?_) _ _ VLbar s
  unfold metricLow metricP metricI metricV
  simp only [count_micro_label hl P m.ζ m.p₀ (expFactor m.ωH) Vbar _ s]

variable [Nonempty H] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure ℝ}
  [IsProbabilityMeasure ν]

/-- **The power of all is the limit of the powers on almost all fine refinements.**

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `[Fintype H]`, `[Nonempty H]`: the hierarchy and its finitely
  many players, at least one (implicit)
* `m`: the parameters of the metric for the refined hierarchies (implicit)
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `ν`, `[IsProbabilityMeasure ν]`: the space of the draws, its law,
  and the law of the numbers from which the shares are made (implicit)
* `hl`, `hs`: the hierarchy is lawful and its data are sound
* `hν`, `h1`, `hζ`: the numbers are positive, and their mean and that of their power `ζ` are finite
* `G`, `hG`: the numbers for each landing, independent for the micro-landings of one landing (the
  first one implicit)
* `hp`: the yardstick is positive
* `Vbar`, `hV`: the counts at the edge, at least 1 (the first one implicit)
* `s`: the situation

The result is a limit for almost every draw. -/
theorem tendsto_metricP_micro (hl : Hy.Lawful) (hs : Hy.Sound) (hν : ∀ᵐ x ∂ν, 0 < x)
    (h1 : Integrable (fun x => x) ν) (hζ : Integrable (fun x => x ^ m.ζ) ν)
    {G : (i : ι) → St i → St i → ℕ → Ω → ℝ} (hG : ∀ i x x', IsSplit μ ν (G i x x'))
    (hp : 0 < m.p₀) {Vbar : H → Sit ι St → ℝ} (hV : ∀ h s, 1 ≤ Vbar h s) (s : Sit ι St) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      (Hy.micro (n + 1) fun i x x' => sharesOf (fun k => G i x x' k ω) (n + 1)).metricP m
        (fun h s => Vbar h (forget s)) (label (n + 1) s)) atTop
      (𝓝 (Hy.metricP (m.forSplit ν) Vbar s)) := by
  have hC : 0 < splitFactor m.ζ ν := div_pos
    (integral_pos_of_pos (hν.mono fun x hx => Real.rpow_pos_of_pos hx m.ζ) hζ)
    (Real.rpow_pos_of_pos (integral_pos_of_pos hν h1) m.ζ)
  have hp' : 0 ≤ (m.forSplit ν).p₀ := (mul_pos hp (Real.rpow_pos_of_pos hC _)).le
  have hpos : ∀ h, 0 < Hy.metricV (m.forSplit ν) Vbar h s := fun h =>
    lt_of_lt_of_le one_pos (one_le_metricV hl hs hp' hV h s)
  filter_upwards [ae_all_iff.2 fun h => tendsto_count_micro hl hs hν h1 hζ hG hp
    (fun d => (expFactor_pos m.ωH d).le) Vbar h s] with ω hω
  refine Tendsto.const_mul _ (Tendsto.logb (tendsto_finsetSum _ fun h _ => ?_) ?_)
  · refine Tendsto.const_mul _ (Tendsto.rpow tendsto_const_nhds ?_ (Or.inl two_ne_zero))
    exact ((((hω h).logb (hpos h).ne').const_mul (1 / m.ζ)).const_mul m.ξ).neg
  · exact (Finset.sum_pos (fun h _ => mul_pos (hs.humans_pos h)
      (Real.rpow_pos_of_pos two_pos _)) Finset.univ_nonempty).ne'

/-- For almost every draw all shares are positive and add up to 1, if there are countably many
states: this gives the hypothesis `h0` of the theorems below.

* `ι`, `St`, `[Countable ι]`, `[∀ i, Countable (St i)]`: countably many models with countably many
  states each (implicit)
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `ν`: the space of the draws, its law, and the law of the numbers
  (implicit)
* `hν`: the numbers are positive
* `G`, `hG`: the numbers for each landing (the first one implicit)

The result holds for almost every draw. -/
theorem ae_pos_of_countable {ι : Type} {St : ι → Type} [Countable ι] [∀ i, Countable (St i)]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ν : Measure ℝ} (hν : ∀ᵐ x ∂ν, 0 < x)
    {G : (i : ι) → St i → St i → ℕ → Ω → ℝ} (hG : ∀ i x x', IsSplit μ ν (G i x x')) :
    ∀ᵐ ω ∂μ, ∀ i x x' k, 0 < G i x x' k ω :=
  ae_all_iff.2 fun i => ae_all_iff.2 fun x => ae_all_iff.2 fun x' => ae_all_iff.2 fun k => by
    have h := hν
    rw [← (hG i x x').law k] at h
    exact ae_of_ae_map ((hG i x x').meas k) h

/-- **The count of powerlessness is the limit of the counts on almost all fine refinements.**

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `[Fintype H]`, `[Nonempty H]`: the hierarchy and its finitely
  many players, at least one (implicit)
* `m`: the parameters of the metric for the refined hierarchies (implicit)
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `ν`, `[IsProbabilityMeasure ν]`: the space of the draws, its law,
  and the law of the numbers from which the shares are made (implicit)
* `hl`, `hs`, `hf`: the hierarchy is lawful, its data are sound, and its moves lower the rank
* `hν`, `h1`, `hζ`: the numbers are positive, and their mean and that of their power `ζ` are finite
* `G`, `hG`: the numbers for each landing, independent for the micro-landings of one landing (the
  first one implicit)
* `h0`: for almost every draw all numbers are positive (`ae_pos_of_countable`)
* `hp`: the yardstick is positive
* `Vbar`, `hV`: the counts at the edge, at least 1 (the first one implicit)
* `VLbar`: the values of `V_L` at the edge
* `s`: the situation

The result is a limit for almost every draw. -/
theorem tendsto_metricVL_micro (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw)
    (hν : ∀ᵐ x ∂ν, 0 < x) (h1 : Integrable (fun x => x) ν)
    (hζ : Integrable (fun x => x ^ m.ζ) ν) {G : (i : ι) → St i → St i → ℕ → Ω → ℝ}
    (hG : ∀ i x x', IsSplit μ ν (G i x x')) (h0 : ∀ᵐ ω ∂μ, ∀ i x x' k, 0 < G i x x' k ω)
    (hp : 0 < m.p₀) {Vbar : H → Sit ι St → ℝ} (hV : ∀ h s, 1 ≤ Vbar h s)
    (VLbar : Sit ι St → ℝ) (s : Sit ι St) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      (Hy.micro (n + 1) fun i x x' => sharesOf (fun k => G i x x' k ω) (n + 1)).metricVL m
        (fun h s => Vbar h (forget s)) (fun s => VLbar (forget s)) (label (n + 1) s)) atTop
      (𝓝 (Hy.metricVL (m.forSplit ν) Vbar VLbar s)) := by
  have key := tendsto_linSolve (Hy.lowKern_rankDecreasing hl.hand hf (expFactor m.ωr)) (μ := μ)
    (c := fun (n : ℕ) ω => Hy.lowConst (fun s =>
      (Hy.micro (n + 1) fun i x x' => sharesOf (fun k => G i x x' k ω) (n + 1)).metricLow m
        (fun h s => Vbar h (forget s)) (label (n + 1) s)) (stayExp m.ωr) VLbar) (l := atTop)
    (c' := Hy.lowConst (Hy.metricLow (m.forSplit ν) Vbar) (stayExp m.ωr) VLbar) (fun t => by
      filter_upwards [tendsto_metricP_micro hl hs hν h1 hζ hG hp hV t] with ω hω
      unfold lowConst
      split_ifs
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact (Tendsto.rpow tendsto_const_nhds (hω.const_mul m.η).neg
          (Or.inl two_ne_zero)).mul_const _) s
  filter_upwards [h0, key] with ω hω hk
  refine hk.congr fun n => ?_
  rw [metricVL_micro hl hf (fun i x x' => (sharesOf_prob (hω i x x') (n + 1)).2), forget_label]
  rfl

omit [Nonempty H] in
/-- **The count of powerlessness is positive** if no wait is negative and the values at the edge are
positive.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `[Fintype H]`: the hierarchy and its finitely many players
  (implicit)
* `m`: the parameters of the metric (implicit)
* `hl`, `hs`, `hf`: the hierarchy is lawful, its data are sound, and its moves lower the rank
* `hω`: the discount rate of the robot is positive
* `hw`: no wait is negative
* `Vbar`: the counts at the edge
* `VLbar`, `hb`: the values of `V_L` at the edge, positive (the first one implicit)
* `s`: the situation

The result is an inequality. -/
theorem metricVL_pos (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw) (hω : 0 < m.ωr)
    (hw : ∀ i x, ∀ y ∈ ((Hy.model i).moveLaw x).support, 0 ≤ y.1) (Vbar : H → Sit ι St → ℝ)
    {VLbar : Sit ι St → ℝ} (hb : ∀ s, 0 < VLbar s) (s : Sit ι St) :
    0 < Hy.metricVL m Vbar VLbar s := by
  unfold metricVL
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    cases hμ : Hy.hand s with
    | some μ' =>
      rw [Hy.lowCount_hand hl.hand hf _ _ _ _ hμ]
      exact WholeLow.expect_pos_on (hs.hand_prob hμ) fun s' hs' =>
        ih _ (hn ▸ hl.hand s μ' hμ s' hs') s' rfl
    | none =>
      cases ha : Hy.atEdge s with
      | true =>
        rw [Hy.lowCount_edge _ _ _ _ hμ ha]
        exact hb s
      | false =>
        rcases s with _ | ⟨⟨i, x⟩, up⟩
        · exact absurd ha (by simp [atEdge])
        · rw [Hy.lowCount_move hl.hand hf _ _ _ _ hμ ha]
          refine WholeLow.expect_pos_on ((hs.model i).move_prob x ha) fun y hy => ?_
          refine add_pos_of_nonneg_of_pos (mul_nonneg (Real.rpow_nonneg two_pos.le _)
            (div_nonneg (sub_nonneg.2 (expFactor_le_one hω.le (hw i x y hy))) hω.le))
            (mul_pos (expFactor_pos _ _) ?_)
          exact ih _ (hn ▸ hf i x up hμ ha y hy) _ rfl

omit [Fintype H] [Nonempty H] in
/-- The value expected after a possible action is positive if all values are.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hl`, `hs`: the hierarchy is lawful, and its data are sound
* `v`, `hv`: the values, all positive (the first one implicit)
* `ix`, `up`: the situation (implicit)
* `ht`: its state is not terminal
* `a`, `ha`: the action, on the menu (the first one implicit)

The result is an inequality. -/
theorem afterLow_pos (hl : Hy.Lawful) (hs : Hy.Sound) {v : Sit ι St → ℝ} (hv : ∀ s, 0 < v s)
    {ix : Σ i, St i} {up : Sit ι St} (ht : (Hy.model ix.1).terminal ix.2 = false) {a : Ar}
    (ha : a ∈ (Hy.model ix.1).robotMenu ix.2) : 0 < Hy.afterLow v a (ix :: up) :=
  WholeLow.expect_pos_on ((hs.model ix.1).moveOf_prob ix.2 ht a ha) fun _ _ =>
    WholeLow.expect_pos_on (settle_isProb hl.hand hs _) fun s _ => hv s

/-- **The long-term power is the limit of the long-term powers on almost all fine refinements.**

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `[Fintype H]`, `[Nonempty H]`: the hierarchy and its finitely
  many players, at least one (implicit)
* `m`: the parameters of the metric for the refined hierarchies (implicit)
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `ν`, `[IsProbabilityMeasure ν]`: the space of the draws, its law,
  and the law of the numbers from which the shares are made (implicit)
* `hl`, `hs`, `hf`: the hierarchy is lawful, its data are sound, and its moves lower the rank
* `hν`, `h1`, `hζ`: the numbers are positive, and their mean and that of their power `ζ` are finite
* `G`, `hG`: the numbers for each landing, independent for the micro-landings of one landing (the
  first one implicit)
* `h0`: for almost every draw all numbers are positive (`ae_pos_of_countable`)
* `hp`, `hω`: the yardstick and the discount rate of the robot are positive
* `hw`: no wait is negative
* `Vbar`, `hV`: the counts at the edge, at least 1 (the first one implicit)
* `VLbar`, `hb`: the values of `V_L` at the edge, positive (the first one implicit)
* `s`: the situation

The result is a limit for almost every draw. -/
theorem tendsto_metricL_micro (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw)
    (hν : ∀ᵐ x ∂ν, 0 < x) (h1 : Integrable (fun x => x) ν)
    (hζ : Integrable (fun x => x ^ m.ζ) ν) {G : (i : ι) → St i → St i → ℕ → Ω → ℝ}
    (hG : ∀ i x x', IsSplit μ ν (G i x x')) (h0 : ∀ᵐ ω ∂μ, ∀ i x x' k, 0 < G i x x' k ω)
    (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hw : ∀ i x, ∀ y ∈ ((Hy.model i).moveLaw x).support, 0 ≤ y.1)
    {Vbar : H → Sit ι St → ℝ} (hV : ∀ h s, 1 ≤ Vbar h s) {VLbar : Sit ι St → ℝ}
    (hb : ∀ s, 0 < VLbar s) (s : Sit ι St) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      (Hy.micro (n + 1) fun i x x' => sharesOf (fun k => G i x x' k ω) (n + 1)).metricL m
        (fun h s => Vbar h (forget s)) (fun s => VLbar (forget s)) (label (n + 1) s)) atTop
      (𝓝 (Hy.metricL (m.forSplit ν) Vbar VLbar s)) := by
  filter_upwards [tendsto_metricVL_micro hl hs hf hν h1 hζ hG h0 hp hV VLbar s] with ω hk
  exact (hk.logb (metricVL_pos (m := m.forSplit ν) hl hs hf hω hw Vbar hb s).ne').const_mul _

/-- **The values of the robot's actions are the limits of the values on almost all fine
refinements.**

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `[Fintype H]`, `[Nonempty H]`: the hierarchy and its finitely
  many players, at least one (implicit)
* `m`: the parameters of the metric for the refined hierarchies (implicit)
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `ν`, `[IsProbabilityMeasure ν]`: the space of the draws, its law,
  and the law of the numbers from which the shares are made (implicit)
* `hl`, `hs`, `hf`: the hierarchy is lawful, its data are sound, and its moves lower the rank
* `hν`, `h1`, `hζ`: the numbers are positive, and their mean and that of their power `ζ` are finite
* `G`, `hG`: the numbers for each landing, independent for the micro-landings of one landing (the
  first one implicit)
* `h0`: for almost every draw all numbers are positive (`ae_pos_of_countable`)
* `hp`, `hω`: the yardstick and the discount rate of the robot are positive
* `hw`: no wait is negative
* `Vbar`, `hV`: the counts at the edge, at least 1 (the first one implicit)
* `VLbar`, `hb`: the values of `V_L` at the edge, positive (the first one implicit)
* `ix`, `up`, `ht`: the situation, whose state is not terminal (the first two implicit)
* `a`, `ha`: the action, on the menu (the first one implicit)

The result is a limit for almost every draw. -/
theorem tendsto_metricQ_micro (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw)
    (hν : ∀ᵐ x ∂ν, 0 < x) (h1 : Integrable (fun x => x) ν)
    (hζ : Integrable (fun x => x ^ m.ζ) ν) {G : (i : ι) → St i → St i → ℕ → Ω → ℝ}
    (hG : ∀ i x x', IsSplit μ ν (G i x x')) (h0 : ∀ᵐ ω ∂μ, ∀ i x x' k, 0 < G i x x' k ω)
    (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hw : ∀ i x, ∀ y ∈ ((Hy.model i).moveLaw x).support, 0 ≤ y.1)
    {Vbar : H → Sit ι St → ℝ} (hV : ∀ h s, 1 ≤ Vbar h s) {VLbar : Sit ι St → ℝ}
    (hb : ∀ s, 0 < VLbar s) {ix : Σ i, St i} {up : Sit ι St}
    (ht : (Hy.model ix.1).terminal ix.2 = false) {a : Ar}
    (ha : a ∈ (Hy.model ix.1).robotMenu ix.2) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      (Hy.micro (n + 1) fun i x x' => sharesOf (fun k => G i x x' k ω) (n + 1)).metricQ m
        (fun h s => Vbar h (forget s)) (fun s => VLbar (forget s)) (label (n + 1) (ix :: up)) a)
      atTop (𝓝 (Hy.metricQ (m.forSplit ν) Vbar VLbar (ix :: up) a)) := by
  have hall : ∀ᵐ ω ∂μ, ∀ y ∈ ((Hy.model ix.1).moveLawOf ix.2 a).support,
      ∀ t ∈ (Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)).support, Tendsto (fun n : ℕ =>
      (Hy.micro (n + 1) fun i x x' => sharesOf (fun k => G i x x' k ω) (n + 1)).metricVL m
        (fun h s => Vbar h (forget s)) (fun s => VLbar (forget s)) (label (n + 1) t)) atTop
      (𝓝 (Hy.metricVL (m.forSplit ν) Vbar VLbar t)) :=
    (eventually_all_finset _).2 fun y _ => (eventually_all_finset _).2 fun t _ =>
      tendsto_metricVL_micro hl hs hf hν h1 hζ hG h0 hp hV VLbar t
  filter_upwards [h0, hall] with ω hω' hk
  have hlim : Tendsto (fun n : ℕ => Hy.afterLow (fun t =>
      (Hy.micro (n + 1) fun i x x' => sharesOf (fun k => G i x x' k ω) (n + 1)).metricVL m
        (fun h s => Vbar h (forget s)) (fun s => VLbar (forget s)) (label (n + 1) t)) a (ix :: up))
      atTop (𝓝 (Hy.afterLow (Hy.metricVL (m.forSplit ν) Vbar VLbar) a (ix :: up))) :=
    tendsto_finsetSum _ fun y hy => (tendsto_finsetSum _ fun t ht =>
      (hk y hy t ht).const_smul _).const_smul _
  refine Tendsto.congr (fun n => ?_) ((hlim.logb (afterLow_pos hl hs
    (metricVL_pos (m := m.forSplit ν) hl hs hf hω hw Vbar hb) ht ha).ne').const_mul (-(1 / m.η)))
  have hP := fun i x x' => (sharesOf_prob (hω' i x x') (n + 1)).2
  rw [metricQ, levelL, funext (metricVL_micro (m := m) hl hf hP Vbar VLbar),
    afterLow_micro hl hP, forget_label]
  simp only [forget_label]

/-- **The robot's rule on the coarse model is the limit of its rules on almost all fine
refinements.** With the unit of volume fitted to the law of the details, the probability of every
action is nearly what the refined metric gives.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `[Fintype H]`, `[Nonempty H]`: the hierarchy and its finitely
  many players, at least one (implicit)
* `m`: the parameters of the metric for the refined hierarchies (implicit)
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `ν`, `[IsProbabilityMeasure ν]`: the space of the draws, its law,
  and the law of the numbers from which the shares are made (implicit)
* `hl`, `hs`, `hf`: the hierarchy is lawful, its data are sound, and its moves lower the rank
* `hν`, `h1`, `hζ`: the numbers are positive, and their mean and that of their power `ζ` are finite
* `G`, `hG`: the numbers for each landing, independent for the micro-landings of one landing (the
  first one implicit)
* `h0`: for almost every draw all numbers are positive (`ae_pos_of_countable`)
* `hp`, `hω`: the yardstick and the discount rate of the robot are positive
* `hw`: no wait is negative
* `Vbar`, `hV`: the counts at the edge, at least 1 (the first one implicit)
* `VLbar`, `hb`: the values of `V_L` at the edge, positive (the first one implicit)
* `ix`, `up`, `ht`: the situation, whose state is not terminal (the first two implicit)
* `a`: the action

The result is a limit for almost every draw. -/
theorem tendsto_metricPi_micro (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw)
    (hν : ∀ᵐ x ∂ν, 0 < x) (h1 : Integrable (fun x => x) ν)
    (hζ : Integrable (fun x => x ^ m.ζ) ν) {G : (i : ι) → St i → St i → ℕ → Ω → ℝ}
    (hG : ∀ i x x', IsSplit μ ν (G i x x')) (h0 : ∀ᵐ ω ∂μ, ∀ i x x' k, 0 < G i x x' k ω)
    (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hw : ∀ i x, ∀ y ∈ ((Hy.model i).moveLaw x).support, 0 ≤ y.1)
    {Vbar : H → Sit ι St → ℝ} (hV : ∀ h s, 1 ≤ Vbar h s) {VLbar : Sit ι St → ℝ}
    (hb : ∀ s, 0 < VLbar s) {ix : Σ i, St i} {up : Sit ι St}
    (ht : (Hy.model ix.1).terminal ix.2 = false) (a : Ar) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      (Hy.micro (n + 1) fun i x x' => sharesOf (fun k => G i x x' k ω) (n + 1)).metricPi m
        (fun h s => Vbar h (forget s)) (fun s => VLbar (forget s)) (label (n + 1) (ix :: up)) a)
      atTop (𝓝 (Hy.metricPi (m.forSplit ν) Vbar VLbar (ix :: up) a)) := by
  have hall : ∀ᵐ ω ∂μ, ∀ b ∈ (Hy.model ix.1).robotMenu ix.2, Tendsto (fun n : ℕ =>
      (Hy.micro (n + 1) fun i x x' => sharesOf (fun k => G i x x' k ω) (n + 1)).metricQ m
        (fun h s => Vbar h (forget s)) (fun s => VLbar (forget s)) (label (n + 1) (ix :: up)) b)
      atTop (𝓝 (Hy.metricQ (m.forSplit ν) Vbar VLbar (ix :: up) b)) :=
    (eventually_all_finset _).2 fun b hb' =>
      tendsto_metricQ_micro hl hs hf hν h1 hζ hG h0 hp hω hw hV hb ht hb'
  filter_upwards [hall] with ω hk
  have hterm : ∀ b ∈ (Hy.model ix.1).robotMenu ix.2, Tendsto (fun n : ℕ => (2 : ℝ) ^ (m.β *
      (Hy.micro (n + 1) fun i x x' => sharesOf (fun k => G i x x' k ω) (n + 1)).metricQ m
        (fun h s => Vbar h (forget s)) (fun s => VLbar (forget s)) (label (n + 1) (ix :: up)) b))
      atTop (𝓝 ((2 : ℝ) ^ (m.β * Hy.metricQ (m.forSplit ν) Vbar VLbar (ix :: up) b))) :=
    fun b hb' => Tendsto.rpow tendsto_const_nhds ((hk b hb').const_mul _) (Or.inl two_ne_zero)
  change Tendsto (fun n : ℕ => softRule ((Hy.model ix.1).robotMenu ix.2) m.β _ a) atTop
    (𝓝 (softRule ((Hy.model ix.1).robotMenu ix.2) m.β _ a))
  unfold softRule
  split_ifs with ha
  · exact (hterm a ha).div (tendsto_finsetSum _ hterm)
      (Finset.sum_pos (fun b _ => Real.rpow_pos_of_pos two_pos _) ⟨a, ha⟩).ne'
  · exact tendsto_const_nhds

end Limit

end Hierarchy

end SafeAgents
