import Trial.Power.RandMetric

/-!
# Trial: the axioms characterise the complete weighted metric for durations with any law

**Theorem** (`timeMetricAxioms_iff`): a power metric on hierarchies with random durations meets the
axioms `TimeMetricAxioms` of `RandMetric.lean` with the yardstick `p₀ > 0` if and only if it has the
values of the note's metric `timeMetric n p₀` for some choice `n` of the six numbers, with the signs
of `Numbers.Ok`.

* The count: `Hierarchy.count_eq_timeCount`, the note's count follows `timeCount`;
  `Hierarchy.CountFollows.eq`, a count that follows a function of the data is unique.
* The power of one player: `PowerAxioms.eq_levelI`, `powerAxioms_levelI`.
* Long-term power: `longUnit_rule`, the note's values follow the rule `lowRuleUnit`.

**Status**: definitions for review in `RandMetric.lean`; every theorem is proved in Lean, with the
standard axioms only.
-/

namespace SafeAgents

open MeasureTheory WholeCount WholeLow WholeAgg WholeMetric
open scoped ENNReal

variable {H A Ar ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ RandTime H A Ar ι St}
  {Vbar : H → Sit ι St → ℝ}

/-! ### The count -/

/-- the term of a waypoint is not negative.

* `hw`, `hq`: `0 ≤ w`; `0 ≤ q`
* `ζ`: the exponent
* `w`, `q`: the volume and the capability, not negative

The result is `0 ≤ termReal ζ w q`. -/
theorem termReal_nonneg' (ζ w q : ℝ) (hw : 0 ≤ w) (hq : 0 ≤ q) : 0 ≤ termReal ζ w q :=
  mul_nonneg (Real.rpow_nonneg hw _) (Real.rpow_nonneg hq _)

/-- the note's count is at least 1.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `Hy`, `Vbar`: the hierarchy and the counts at its edge (implicit)
* `hC`: it is in the class
* `ζ`: the exponent
* `ω`, `p₀`: the discount rate and the yardstick (implicit)
* `hω`, `hp`: they are not negative
* `h`, `s`: the player and the situation

The result is that inequality. -/
theorem TimeClass.one_le_count (hC : TimeClass ι St Hy Vbar) (ζ : ℝ) {ω p₀ : ℝ} (hω : 0 ≤ ω)
    (hp : 0 ≤ p₀) (h : H) (s : Sit ι St) :
    1 ≤ Hy.count (termReal ζ) p₀ (RandTime.disc ω) Vbar h s :=
  Hierarchy.one_le_count hC.lawful hC.sound (termReal_nonneg' ζ) hp
    (fun d => (RandTime.disc_mem hω d).1.le) hC.one_le h s

/-- **The data at a situation are good.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `e`: data about the time
* `Hy`, `Vbar`: the hierarchy and the counts at its edge (implicit)
* `hC`: it is in the class
* `p₀`: the yardstick (implicit)
* `hp`: it is positive
* `V`: the count (implicit)
* `hV`: it is at least 1
* `h`, `s`: the player and the situation

The result is that every waypoint has good data. -/
theorem TimeClass.good_timeData (hC : TimeClass ι St Hy Vbar) {p₀ : ℝ} (hp : 0 < p₀)
    {V : Sit ι St → ℝ} (hV : ∀ s, 1 ≤ V s) (h : H) (s : Sit ι St) :
    ∀ e ∈ Hy.timeData p₀ V h s, e.Good := by
  classical
  cases s with
  | nil => exact fun e he => absurd he (Multiset.notMem_zero e)
  | cons ix up =>
    intro e he
    obtain ⟨y, -, he⟩ := Multiset.mem_bind.1 he
    obtain ⟨s', hs', rfl⟩ := Multiset.mem_map.1 he
    have hpr := Hierarchy.settle_isProb hC.lawful.hand hC.sound ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)
    have hn := (Meas.nonNeg_iff _).1 hpr.1
    have hR : 0 < Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) s' :=
      lt_of_le_of_ne (hn s') (Ne.symm (Finsupp.mem_support_iff.1 hs'))
    have hR1 : Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) s' ≤ 1 :=
      (Finset.single_le_sum (f := fun s => Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) s)
        (fun s _ => hn s) hs').trans_eq hpr.2
    refine ⟨?_, div_pos (mul_pos ((hC.sound.model ix.1).stateW_pos y.2) hR) hp,
      (isTimeLaw_mixLaw ((hC.sound.model ix.1).aim_sub h ix.2 y)).smul (by simpa using hR1), hV s'⟩
    cases hy1 : y.1 with
    | none => exact one_pos
    | some a => exact (hC.sound.model ix.1).actW_pos h a

/-- **The data at a situation read the count only at later situations.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `Hy`: the hierarchy (implicit)
* `hl`: its ranks are lawful
* `p₀`, `h`: the yardstick and the player
* `V`, `V'`: two counts (implicit)
* `s`: the situation (implicit)
* `hs`, `hi`: no hand-over is due at `s`, and `s` is not at the edge
* `hV`: they agree at settled situations of lower rank

The result is that the data are the same. -/
theorem Hierarchy.timeData_congr (hl : Hy.Lawful) (p₀ : ℝ) (h : H) {V V' : Sit ι St → ℝ}
    {s : Sit ι St} (hs : Hy.hand s = none) (hi : Hy.atEdge s = false)
    (hV : ∀ s', Hy.hand s' = none → Hy.rank s' < Hy.rank s → V s' = V' s') :
    Hy.timeData p₀ V h s = Hy.timeData p₀ V' h s := by
  cases s with
  | nil => rfl
  | cons ix up =>
    refine Multiset.bind_congr fun y hy => Multiset.map_congr rfl fun s' hs' => ?_
    rw [hV s' (Hierarchy.settle_settled hl.hand _ hs')
      ((Hy.settle_rank_le hl.hand _ hs').trans_lt (hl.way ix.1 ix.2 up hs hi h y hy))]

/-- **The note's count is a function of the data.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `Hy`, `Vbar`: the hierarchy and the counts at its edge (implicit)
* `hC`: it is in the class
* `ζ`: the exponent
* `ω`, `p₀`: the discount rate and the yardstick (implicit)
* `hω`, `hp`: the rate is not negative, the yardstick is positive
* `h`: the player
* `s`: the situation (implicit)
* `hs`, `hi`: no hand-over is due at `s`, and `s` is not at the edge

The result is `timeCount ζ ω` of the data. -/
theorem Hierarchy.count_eq_timeCount (hC : TimeClass ι St Hy Vbar) (ζ : ℝ) {ω p₀ : ℝ}
    (hω : 0 ≤ ω) (hp : 0 < p₀) (h : H) {s : Sit ι St} (hs : Hy.hand s = none)
    (hi : Hy.atEdge s = false) : Hy.count (termReal ζ) p₀ (RandTime.disc ω) Vbar h s =
      timeCount ζ ω (Hy.timeData p₀ (Hy.count (termReal ζ) p₀ (RandTime.disc ω) Vbar h) h s) := by
  cases s with
  | nil => simp [atEdge] at hi
  | cons ix up =>
    rw [timeCount, sum_timeData]
    refine (count_split hC.lawful hC.sound (termReal_splits ζ) hp.le (disc := RandTime.disc ω)
      (fun d => (RandTime.disc_mem hω d).1.le) Vbar h hs hi).trans
        (congrArg (1 + ·) (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s' _ => ?_))
    have hn := (Meas.nonNeg_iff _).1
      (settle_isProb hC.lawful.hand hC.sound ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)).1 s'
    have e1 : (Hy.model ix.1).wayW h y / p₀ *
        Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) s' =
        y.1.elim 1 ((Hy.model ix.1).actW h) * ((Hy.model ix.1).stateW y.2 *
          Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) s' / p₀) := by
      unfold WayModel.wayW
      ring
    have e2 : (Hy.model ix.1).aimQ (RandTime.disc ω) h ix.2 y *
        Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) s' =
        laplace ω (ENNReal.ofReal (Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) s') •
          mixLaw ((Hy.model ix.1).aimLaw h ix.2 y)) := by
      rw [laplace_smul, ENNReal.toReal_ofReal hn,
        laplace_mixLaw hω ((Meas.nonNeg_iff _).1 ((hC.sound.model ix.1).aim_sub h ix.2 y).1),
        mul_comm]
      rfl
    show termReal ζ _ _ * _ = _
    rw [e1, e2]

/-- **The note's count follows `timeCount`.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `Hy`, `Vbar`: the hierarchy and the counts at its edge (implicit)
* `hC`: it is in the class
* `ζ`: the exponent
* `ω`, `p₀`: the discount rate and the yardstick (implicit)
* `hω`, `hp`: the rate is not negative, the yardstick is positive

The result is `CountFollows` for the note's count. -/
theorem TimeClass.countFollows (hC : TimeClass ι St Hy Vbar) (ζ : ℝ) {ω p₀ : ℝ} (hω : 0 ≤ ω)
    (hp : 0 < p₀) : Hy.CountFollows p₀ (timeCount ζ ω) Vbar
      (Hy.count (termReal ζ) p₀ (RandTime.disc ω) Vbar) where
  edge h _ hs he := Hy.count_edge _ _ _ _ h hs he
  hand h _ _ hμ := Hy.count_hand hC.lawful.hand hC.lawful.way _ _ _ _ h hμ
  data h _ hs hi := Hierarchy.count_eq_timeCount hC ζ hω hp h hs hi

/-- **A count that follows a function of the data is determined.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `Hy`, `Vbar`: the hierarchy and the counts at its edge (implicit)
* `hC`: it is in the class
* `p₀`: the yardstick (implicit)
* `hp`: it is positive
* `Φ`, `Ψ`: two functions of the data (implicit)
* `e`: they agree on good data
* `V`, `W`: two counts (implicit)
* `hV`, `hW`: they follow `Φ` and `Ψ`
* `h1`: `W` is at least 1

The result is `V = W`. -/
theorem Hierarchy.CountFollows.eq (hC : TimeClass ι St Hy Vbar) {p₀ : ℝ} (hp : 0 < p₀)
    {Φ Ψ : Multiset TimeDatum → ℝ}
    (e : ∀ m : Multiset TimeDatum, (∀ a ∈ m, a.Good) → Φ m = Ψ m) {V W : H → Sit ι St → ℝ}
    (hV : Hy.CountFollows p₀ Φ Vbar V) (hW : Hy.CountFollows p₀ Ψ Vbar W)
    (h1 : ∀ h s, 1 ≤ W h s) : V = W := by
  funext h s
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    cases hμ : Hy.hand s with
    | some μ =>
      rw [hV.hand h s μ hμ, hW.hand h s μ hμ]
      exact Meas.expect_congr fun s₁ hs₁ => ih _ (hn ▸ hC.lawful.hand s μ hμ s₁ hs₁) s₁ rfl
    | none =>
      cases he : Hy.atEdge s with
      | true => rw [hV.edge h s hμ he, hW.edge h s hμ he]
      | false =>
        rw [hV.data h s hμ he, hW.data h s hμ he,
          Hierarchy.timeData_congr hC.lawful p₀ h hμ he fun s' _ hr => ih _ (hn ▸ hr) s' rfl]
        exact e _ (hC.good_timeData hp (h1 h) h s)

/-! ### The power of one player -/

/-- the count of one waypoint that is reached at once with the probability `c`.

* `ζ`, `ω`: the exponent and the discount rate
* `c`: the probability (implicit)
* `hc`: it is not negative
* `x`: the count after the waypoint

The result is `c^ζ x + 1`. -/
theorem timeCount_gate (ζ ω : ℝ) {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    timeCount ζ ω {⟨1, 1, ENNReal.ofReal c • Measure.dirac 0, x⟩} = c ^ ζ * x + 1 := by
  rw [← Multiset.cons_zero, timeCount_cons, timeCount_zero]
  show termReal ζ (1 * 1) (laplace ω (ENNReal.ofReal c • Measure.dirac 0)) * x + 1 = _
  rw [laplace_ofReal_dirac ω hc, expFactor_zero, termReal, mul_one, mul_one, Real.one_rpow, one_mul]

/-- **The axioms on the power of one player give the logarithm.**

* `ζ`, `ω`: the exponent and the discount rate of the count (implicit)
* `hζ`: the exponent is positive
* `Φ`, `f`: the count from the data and the power from the count (implicit)
* `e`: `Φ` is `timeCount ζ ω` on good data
* `h`: the axioms
* `x`: a count (implicit)
* `hx`: it is at least 1

The result is `f x = (1/ζ) log₂ x`. -/
theorem PowerAxioms.eq_levelI {ζ ω : ℝ} (hζ : 0 < ζ) {Φ : Multiset TimeDatum → ℝ} {f : ℝ → ℝ}
    (e : ∀ m : Multiset TimeDatum, (∀ a ∈ m, a.Good) → Φ m = timeCount ζ ω m)
    (h : PowerAxioms Φ f) {x : ℝ} (hx : 1 ≤ x) : f x = levelI ζ x := by
  have hx0 : 0 < x := one_pos.trans_le hx
  have hc : 0 < x ^ (-(1 / ζ)) := Real.rpow_pos_of_pos hx0 _
  have hc1 : x ^ (-(1 / ζ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.2 (one_div_pos.2 hζ).le)
  have none : ∀ a ∈ (0 : Multiset TimeDatum), a.Good := fun a ha =>
    absurd ha (Multiset.notMem_zero a)
  have one : ∀ {a : TimeDatum}, a.Good → ∀ b ∈ ({a} : Multiset TimeDatum), b.Good := fun ha b hb =>
    by rw [Multiset.mem_singleton.1 hb]; exact ha
  have g : TimeDatum.Good ⟨1, 1, Measure.dirac 0, 1⟩ :=
    ⟨one_pos, one_pos, isTimeLaw_dirac le_rfl, le_rfl⟩
  have hp : (x ^ (-(1 / ζ))) ^ ζ * x = 1 := by
    rw [← Real.rpow_mul hx0.le, neg_mul, one_div_mul_cancel hζ.ne', Real.rpow_neg_one,
      inv_mul_cancel₀ hx0.ne']
  have h1 := h.bits ⟨1, 1, Measure.dirac 0, 1⟩ 0 _ x 1 hc hc1 hx le_rfl g none (by
    show Φ {⟨1, 1, ENNReal.ofReal (x ^ (-(1 / ζ))) • Measure.dirac 0, x⟩} =
      Φ {⟨1, 1, Measure.dirac 0, 1⟩}
    rw [e _ (one ⟨one_pos, one_pos, (isTimeLaw_dirac le_rfl).smul (by simpa using hc1), hx⟩),
      e _ (one g), timeCount_gate ζ ω hc.le, hp]
    have h2 := timeCount_gate ζ ω zero_le_one 1
    rw [ENNReal.ofReal_one, one_smul, Real.one_rpow] at h2
    rw [h2, mul_one])
  have h0 : f 1 = 0 := by
    have h3 := h.noPower
    rwa [e 0 none, timeCount_zero] at h3
  rw [h0, Real.logb_rpow_eq_mul_logb_of_pos hx0] at h1
  rw [levelI]
  linarith

/-- **The note's power of one player meets its axioms.**

* `ζ`, `ω`: the exponent and the discount rate of the count (implicit)
* `hζ`: the exponent is positive

The result is `PowerAxioms (timeCount ζ ω) (levelI ζ)`. -/
theorem powerAxioms_levelI {ζ ω : ℝ} (hζ : 0 < ζ) :
    PowerAxioms (timeCount ζ ω) (levelI ζ) := by
  refine ⟨by rw [timeCount_zero, levelI, Real.logb_one, mul_zero],
    fun k n c x x' hc _ hx _ hk _ e => ?_⟩
  have hw : 0 < (k.act * k.vol) ^ (1 - ζ) :=
    Real.rpow_pos_of_pos (mul_pos hk.act_pos hk.vol_pos) _
  have e1 : timeCount ζ ω ({ k with law := ENNReal.ofReal c • Measure.dirac 0, later := x } ::ₘ n) =
      termReal ζ (k.act * k.vol) (laplace ω (ENNReal.ofReal c • Measure.dirac 0)) * x +
        timeCount ζ ω n := timeCount_cons _ _ _ _
  have e2 : timeCount ζ ω ({ k with law := Measure.dirac 0, later := x' } ::ₘ n) =
      termReal ζ (k.act * k.vol) (laplace ω (Measure.dirac 0)) * x' + timeCount ζ ω n :=
    timeCount_cons _ _ _ _
  rw [e1, e2, laplace_ofReal_dirac ω hc.le, laplace_dirac, expFactor_zero, mul_one, termReal,
    termReal, Real.one_rpow, mul_one, mul_assoc] at e
  have e3 : c ^ ζ * x = x' := mul_left_cancel₀ hw.ne' (add_right_cancel e)
  rw [levelI, levelI, ← e3, Real.logb_mul (Real.rpow_pos_of_pos hc _).ne'
    (one_pos.trans_le hx).ne', Real.logb_rpow_eq_mul_logb_of_pos hc]
  field_simp
  ring

/-! ### Long-term power -/

/-- **The note's long-term power follows its rule**, for any type of durations with an ordered sum:
at the edge it is the given value, elsewhere it is `lowRuleUnit` of the present power and of the
joint law of the time and of the later value.

* `[AddCommMonoid D]`, `[PartialOrder D]`: the elements of `D` can be added; `D` is ordered
* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy (implicit)
* `hT`: its ranks are lawful, its data are sound, and no duration is negative
* `η`, `κ`, `a`: the exponent, the unit and the discount of a duration (implicit)
* `hη`, `hκ`, `ha`: they are positive, and `a` is a discount
* `pow`, `Lbar`: the present power, and the values at the edge

The result is the conjunction of the two statements. -/
theorem longUnit_rule {D : Type} [AddCommMonoid D] [PartialOrder D] {H A Ar ι : Type}
    {St : ι → Type} {Hy : Hierarchy ℝ D H A Ar ι St} (hT : Hy.Timed) {η κ : ℝ} {a : D → ℝ}
    (hη : 0 < η) (hκ : 0 < κ) (ha : IsDisc a) (pow Lbar : Sit ι St → ℝ) :
    (∀ s, Hy.IsEdge s → levelL η (Hy.lowCount (fun s => lowOf η (pow s))
      (fun d => κ * (1 - a d)) a (fun s => lowOf η (Lbar s)) s) = Lbar s) ∧
    ∀ s, ¬ Hy.IsEdge s → levelL η (Hy.lowCount (fun s => lowOf η (pow s))
      (fun d => κ * (1 - a d)) a (fun s => lowOf η (Lbar s)) s) =
        lowRuleUnit η κ a (pow s) (Hy.nextData (fun s => levelL η (Hy.lowCount
          (fun s => lowOf η (pow s)) (fun d => κ * (1 - a d)) a
          (fun s => lowOf η (Lbar s)) s)) s) :=
    by
  have hr : HasRule (ruleLong (lowRule η a) : HierLong D H A Ar) (lowRule η a) :=
    hasRule_ruleLong le_rfl _
  have ev : (fun s => levelL η (Hy.lowCount (fun s => lowOf η (pow s)) (fun d => κ * (1 - a d)) a
      (fun s => lowOf η (Lbar s)) s)) = (ruleLong (lowRule η a) : HierLong D H A Ar) ι St Hy
        (fun s => pow s + levelL η κ) Lbar := funext fun s => by
    have e : (fun s => lowOf η (pow s + levelL η κ)) = fun s => κ * lowOf η (pow s) :=
      funext fun s => by rw [lowOf_add, lowOf_levelL hη.ne' hκ, mul_comm]
    rw [← levelL_lowOf hη.ne' ((ruleLong (lowRule η a) : HierLong D H A Ar) ι St Hy
      (fun s => pow s + levelL η κ) Lbar s), hr.lowOf_eq hη.ne' ha hT, e,
      lowCount_low_mul hT le_rfl _ (by rw [ha.zero, sub_self]) ha.zero]
  have h1 := hr.edge ι St Hy hT (fun s => pow s + levelL η κ) Lbar
  have h2 := hr.step ι St Hy hT (fun s => pow s + levelL η κ) Lbar
  rw [← ev] at h1 h2
  refine ⟨h1, fun s hs => ?_⟩
  rw [lowRuleUnit_eq hη.ne' hκ]
  exact h2 s hs

/-! ### The characterisation -/

/-- **The note's metric with random durations meets the axioms.**

* `A`, `Ar`: the actions (implicit)
* `n`: the six numbers (implicit)
* `hn`: their signs
* `p₀`: the yardstick (implicit)
* `hp`: it is positive

The result is `TimeMetricAxioms (timeMetric n p₀) p₀`. -/
theorem timeMetric_axioms {n : Numbers} (hn : n.Ok) {p₀ : ℝ} (hp : 0 < p₀) :
    TimeMetricAxioms (timeMetric n p₀ : TimeMetric A Ar) p₀ := by
  have hlow := (lowRand_iff (lowRuleUnit n.η n.κ (RandTime.disc n.ωr))).2
    ⟨n.η, n.κ, n.ωr, hn.η_pos, hn.κ_pos, hn.ωr_pos, fun _ _ _ => rfl⟩
  refine ⟨timeCount n.ζ n.ωH, levelI n.ζ, aggOf n.ξ, lowRuleUnit n.η n.κ (RandTime.disc n.ωr),
    ⟨timeCountAxioms_timeCount hn.ζ_pos hn.ωH_nonneg, powerAxioms_levelI hn.ζ_pos,
      (aggAxioms_iff _).2 ⟨n.ξ, hn.ξ_pos, fun _ _ => rfl⟩, hlow.1, hlow.2⟩,
    fun H _ _ ι St Hy Vbar hC => ⟨hC.countFollows n.ζ hn.ωH_nonneg hp, fun _ _ => rfl,
      fun s => (aggOf_profileAt n.ξ Hy
        ((timeMetric n p₀ : TimeMetric A Ar).I H ι St Hy Vbar) s).symm,
      fun Lbar => ?_⟩⟩
  exact longUnit_rule hC.timed hn.η_pos hn.κ_pos (RandTime.isDisc_disc hn.ωr_pos) _ Lbar

/-- **The axioms characterise the complete weighted metric for durations with any law.**

* `A`, `Ar`: the actions (implicit)
* `p₀`: the yardstick (implicit)
* `hp`: it is positive
* `M`: a power metric on hierarchies with random durations

The result is: `M` meets the axioms exactly if there are six numbers, with the signs of
`Numbers.Ok`, for which `M` has the values of the note's metric. -/
theorem timeMetricAxioms_iff {p₀ : ℝ} (hp : 0 < p₀) (M : TimeMetric A Ar) :
    TimeMetricAxioms M p₀ ↔ ∃ n : Numbers, n.Ok ∧ M.Same (timeMetric n p₀) := by
  constructor
  · rintro ⟨Φ, f, Ψ, R, ⟨hΦ, hf, hΨ, hR, hR'⟩, hM⟩
    obtain ⟨ζ, ωH, hζ, hωH, eΦ⟩ := (timeCount_iff Φ).1 hΦ
    obtain ⟨ξ, hξ, eΨ⟩ := (aggAxioms_iff Ψ).1 hΨ
    obtain ⟨η, κ, ωr, hη, hκ, hωr, eR⟩ := (lowRand_iff R).1 ⟨hR, hR'⟩
    refine ⟨⟨ζ, ωH, ξ, η, ωr, κ⟩, ⟨hζ, hωH, hξ, hη, hωr, hκ⟩, fun H _ _ ι St Hy Vbar hC => ?_⟩
    obtain ⟨hV, hI, hP, hL⟩ := hM H ι St Hy Vbar hC
    have h1 := hC.one_le_count ζ hωH hp.le
    have eV : M.V H ι St Hy Vbar = Hy.count (termReal ζ) p₀ (RandTime.disc ωH) Vbar :=
      Hierarchy.CountFollows.eq hC hp eΦ hV (hC.countFollows ζ hωH hp) h1
    have eI : M.I H ι St Hy Vbar = fun h s =>
        levelI ζ (Hy.count (termReal ζ) p₀ (RandTime.disc ωH) Vbar h s) :=
      funext fun h => funext fun s => by rw [hI h s, eV, hf.eq_levelI hζ eΦ (h1 h s)]
    have hI0 : ∀ h s, 0 ≤ levelI ζ (Hy.count (termReal ζ) p₀ (RandTime.disc ωH) Vbar h s) :=
      fun h s => mul_nonneg (one_div_pos.2 hζ).le (Real.logb_nonneg one_lt_two (h1 h s))
    have eP : M.P H ι St Hy Vbar = fun s => levelP ξ Hy.humans fun h =>
        levelI ζ (Hy.count (termReal ζ) p₀ (RandTime.disc ωH) Vbar h s) := funext fun s => by
      rw [hP s, eI, eΨ _ (isProfile_profileAt hC.sound.humans_pos fun h => hI0 h s),
        aggOf_profileAt]
    refine ⟨eV, eI, eP, fun Lbar => ?_⟩
    obtain ⟨he, hs⟩ := hL Lbar
    obtain ⟨he', hs'⟩ := longUnit_rule (A := A) (Ar := Ar) hC.timed hη hκ
      (RandTime.isDisc_disc hωr) (M.P H ι St Hy Vbar) Lbar
    have hs2 : ∀ s, ¬ Hy.IsEdge s → M.L H ι St Hy Vbar Lbar s =
        lowRuleUnit η κ (RandTime.disc ωr) (M.P H ι St Hy Vbar s)
          (Hy.nextData (M.L H ι St Hy Vbar Lbar) s) := fun s hse =>
      (hs s hse).trans (eR _ _ (hC.timed.isMoveLaw_nextData le_rfl _ hse))
    refine (eq_of_rule le_rfl (lowRuleUnit η κ (RandTime.disc ωr)) hC.timed
      (M.P H ι St Hy Vbar) Lbar he hs2 he' hs').trans ?_
    rw [eP]
    rfl
  · rintro ⟨n, hn, hM⟩
    obtain ⟨Φ, f, Ψ, R, hax, h⟩ := timeMetric_axioms (A := A) (Ar := Ar) hn hp
    refine ⟨Φ, f, Ψ, R, hax, fun H _ _ ι St Hy Vbar hC => ?_⟩
    obtain ⟨eV, eI, eP, eL⟩ := hM H ι St Hy Vbar hC
    obtain ⟨h1, h2, h3, h4⟩ := h H ι St Hy Vbar hC
    rw [eV, eI, eP]
    refine ⟨h1, h2, h3, fun Lbar => ?_⟩
    rw [eL Lbar]
    exact h4 Lbar

end SafeAgents
