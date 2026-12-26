import Trial.GoalFree.ProspectsNet

/-!
# Prospects without the axiom on seen lots: the list, and a general comparison

`ProspectOptionAxioms` has six axioms on metrics of prospects, with random times and plans that may
come to nothing. One of them, `AxiomSeenLot`, says that power before a lot whose result is seen is
a mean of the powers after it, on one scale. The files `NoLots*.lean` show that it follows from the
other five. The theorems are in `NoLotsFamily.lean`; this file has the list and the comparison of
two prospects on which the proof rests.

* `NoLotAxioms`: the five axioms.
* **`NoLotAxioms.le_of_channel`**: a prospect has at most the power of another one if its outcomes
  can be had from those of the other one by a further chance move.
* `Prospect.TimedOk`: chances, volumes and times that make a prospect with fixed times. For such
  prospects `NoLotAxioms.timed_le` is the comparison without measures, and by
  `NoLotAxioms.timed_mul` the powers of two of them, one after the other, add up.
* `NoLotAxioms.seen_eq`: a lot whose result is seen has power 0 if the volumes are in proportion to
  the chances. **`NoLotAxioms.timed_le_lot`**: so two prospects may be compared separately for each
  result of a lot that has nothing to do with them. The proof uses lots in no other way.
-/

namespace SafeAgents

open Pool MeasureTheory Set Filter

open scoped ENNReal Topology

namespace GoalFree

variable {X : Prospect → ℝ}

/-- **The five axioms without the one on seen lots**: the axioms of `ProspectOptionAxioms` except
`AxiomSeenLot`.

* `X`: the metric, in bits

The five fields are the axioms. -/
structure NoLotAxioms (X : Prospect → ℝ) : Prop where
  /-- what nobody steers does not raise power -/
  unsteered : Prospect.AxiomUnsteered X
  /-- further plans do not lower power, and what is no sooner and no surer adds nothing -/
  morePlans : Prospect.AxiomMorePlans X
  /-- the powers of two unrelated prospects, one after the other, add up -/
  oneAfterOther : Prospect.AxiomOneAfterOther X
  /-- an outcome that no plan can bring about does not matter -/
  outOfReach : Prospect.AxiomOutOfReach X
  /-- over a choice the numbers of options `2^X` add up -/
  optionsAdd : Prospect.AxiomOptionsAdd X

/-- a metric that meets all six axioms meets these five.

* `X`: the metric, in bits (implicit)
* `hX`: `X` meets the six axioms (`GoalFree.ProspectOptionAxioms X`)

The result is `NoLotAxioms X`. -/
theorem ProspectOptionAxioms.noLot (hX : ProspectOptionAxioms X) : NoLotAxioms X :=
  ⟨hX.unsteered, hX.morePlans, hX.oneAfterOther, hX.outOfReach, hX.optionsAdd⟩

/-- **A prospect has at most the power of another one if its outcomes can be had from those of the
other one by a further chance move.** The chance move turns the outcome `z` of `T` into the outcome
`y` of `S` with the chance `κ z y`, and into nothing that counts otherwise. It splits the volume of
`z` in the same proportion.

* `X`: the metric, in bits (implicit)
* `hX`: `X` meets the five axioms
* `S`, `T`, `hS`, `hT`: the two prospects (implicit), whose laws are as they should be
  (`Prospect.Ok`)
* `κ`, `κ0`, `κ1`: the chances of the chance move (implicit): not negative, and at most 1 in sum
* `hv`: the volume that arrives at an outcome of `S` is no larger than the volume of this outcome
* `h`: each plan of `S` does no better, for each outcome and up to each time, than some finite
  mixture of plans of `T`, followed by the chance move

The result is the inequality. The idea: `T` gets further outcomes that no plan can bring about
(`AxiomOutOfReach`). They fill up the volumes and make the chance move a complete one. Then nobody
steers it (`AxiomUnsteered`), and the mixtures are no better than the plans (`AxiomMorePlans`). -/
theorem NoLotAxioms.le_of_channel (hX : NoLotAxioms X) {S T : Prospect} (hS : S.Ok) (hT : T.Ok)
    {κ : T.Out → S.Out → ℝ} (κ0 : ∀ z y, 0 ≤ κ z y) (κ1 : ∀ z, ∑ y, κ z y ≤ 1)
    (hv : ∀ y, ∑ z, T.vol z * κ z y ≤ S.vol y)
    (h : ∀ a, ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (g : I → T.Opt), IsLaw w ∧ ∀ y t,
      S.law a y (Iic t) ≤ ∑ i, ENNReal.ofReal (w i) *
        ∑ z, ENNReal.ofReal (κ z y) * T.law (g i) z (Iic t)) : X S ≤ X T := by
  classical
  -- the part of the volume of `y` that the channel leaves open
  obtain ⟨e, he⟩ : ∃ e : S.Out → ℝ, ∀ y, e y = 1 - (∑ z, T.vol z * κ z y) / S.vol y :=
    ⟨_, fun _ => rfl⟩
  have s0 : ∀ y, 0 ≤ ∑ z, T.vol z * κ z y := fun y =>
    Finset.sum_nonneg fun z _ => mul_nonneg (hT.vol z).le (κ0 z y)
  have e1 : ∀ y, e y ≤ 1 := fun y => he y ▸ sub_le_self _ (div_nonneg (s0 y) (hS.vol y).le)
  have e0 : ∀ y, 0 ≤ e y := fun y => he y ▸ sub_nonneg.2 ((div_le_one (hS.vol y)).2 (hv y))
  have ev : ∀ y, S.vol y * e y = S.vol y - ∑ z, T.vol z * κ z y := fun y => by
    rw [he, mul_sub, mul_one, mul_div_cancel₀ _ (hS.vol y).ne']
  -- the second prospect with further outcomes that nobody can reach, and the whole channel
  let w : S.Out ⊕ Unit → ℝ := Sum.elim S.vol fun _ => 1
  have w0 : ∀ y, 0 < w y := by
    rintro (y | _)
    exacts [hS.vol y, one_pos]
  let κ' : T.Out ⊕ (S.Out ⊕ Unit) → S.Out ⊕ Unit → ℝ :=
    Sum.elim (fun z => Sum.elim (κ z) fun _ => 1 - ∑ y, κ z y)
      (Sum.elim (fun y' => Sum.elim (fun y => if y' = y then e y else 0) fun _ => 1 - e y')
        fun _ => Sum.elim (fun _ => 0) fun _ => 1)
  have u1 : ∀ f : Unit → ℝ, ∑ u, f u = f () := fun f => Fintype.sum_unique f
  have hc : IsChannel κ' := by
    refine ⟨?_, ?_⟩
    · rintro (z | y' | _) (y | _)
      · exact κ0 z y
      · exact sub_nonneg.2 (κ1 z)
      · show 0 ≤ ite _ _ _
        split_ifs
        exacts [e0 y, le_rfl]
      · exact sub_nonneg.2 (e1 y')
      · exact le_rfl
      · exact zero_le_one
    · rintro (z | y' | _)
      · rw [Fintype.sum_sum_type, u1]
        exact add_sub_cancel _ _
      · rw [Fintype.sum_sum_type, u1]
        show (∑ y, if y' = y then e y else 0) + (1 - e y') = 1
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), add_sub_cancel]
      · rw [Fintype.sum_sum_type, u1]
        show ∑ _y : S.Out, (0 : ℝ) + 1 = 1
        rw [Finset.sum_const_zero, zero_add]
  have vy : ∀ y, through κ' (Sum.elim T.vol w) (Sum.inl y) = S.vol y := fun y => by
    unfold through
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, u1]
    show ∑ z, T.vol z * κ z y + (∑ y', S.vol y' * (if y' = y then e y else 0) + 1 * 0) = _
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_zero]
    rw [ev, add_sub_cancel]
  have reach : ∀ y, ∃ z, κ' z y ≠ 0 := by
    rintro (y | _)
    · by_contra hn
      push Not at hn
      have := vy y
      unfold through at this
      rw [Finset.sum_eq_zero fun z _ => by rw [hn z, mul_zero]] at this
      exact (hS.vol y).ne this
    · exact ⟨Sum.inr (Sum.inr ()), one_ne_zero⟩
  have hT' : (T.idle w).Ok := hT.idle w0
  have hN : ((T.idle w).noise κ').Ok := hT'.noise hc reach
  have l1 : X ((T.idle w).noise κ') ≤ X T :=
    (hX.unsteered (T.idle w) _ κ' hT' hc reach).trans (hX.outOfReach T _ w hT w0).le
  refine le_trans ?_ l1
  -- the first prospect with one further outcome that nobody can reach
  obtain ⟨u0, hu0⟩ : ∃ u0, u0 = through κ' (Sum.elim T.vol w) (Sum.inr ()) := ⟨_, rfl⟩
  have u0p : 0 < u0 := hu0 ▸ hN.vol (Sum.inr ())
  have hS' : (S.idle fun _ : Unit => u0).Ok := hS.idle fun _ => u0p
  rw [← hX.outOfReach S Unit (fun _ => u0) hS fun _ => u0p]
  have vol_eq : (Sum.elim S.vol fun _ : Unit => u0) = through κ' (Sum.elim T.vol w) := by
    funext y
    rcases y with y | ⟨⟩
    exacts [(vy y).symm, hu0]
  have key : ∀ v : S.Out ⊕ Unit → ℝ, (Sum.elim S.vol fun _ : Unit => u0) = v →
      (⟨S.Out ⊕ Unit, T.Opt, ((T.idle w).noise κ').law, v⟩ : Prospect).Ok →
      X (S.idle fun _ : Unit => u0) ≤ X ⟨S.Out ⊕ Unit, T.Opt, ((T.idle w).noise κ').law, v⟩ := by
    rintro v rfl hO
    refine hX.morePlans.mix hS' hO fun a => ?_
    obtain ⟨I, hI, p, g, hp, hb⟩ := h a
    refine ⟨I, hI, p, g, hp, ?_⟩
    rintro (y | _) t
    · refine (hb y t).trans (Finset.sum_le_sum fun i _ => mul_le_mul_right ?_ _)
      show _ ≤ (∑ z, ENNReal.ofReal (κ' z (Sum.inl y)) • (T.idle w).law (g i) z) (Iic t)
      rw [_root_.sum_apply, Fintype.sum_sum_type]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)) le_self_add
      rw [_root_.smul_apply, smul_eq_mul]
      rfl
    · exact zero_le
  exact key _ vol_eq hN

namespace Prospect

variable {A B Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] {q : A → Ω → ℝ} {v d : Ω → ℝ}
  {q' : B → Ω' → ℝ} {v' d' : Ω' → ℝ}

/-- **Chances, volumes and times that make a prospect with fixed times** (`Prospect.timed`).

* `A`, `Ω`, `[Fintype Ω]`: the plans (implicit); the outcomes (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome

The five fields are the conditions. -/
structure TimedOk (q : A → Ω → ℝ) (v d : Ω → ℝ) : Prop where
  /-- no chance is negative -/
  nonneg : ∀ a y, 0 ≤ q a y
  /-- the chances of one plan add up to at most 1 -/
  total : ∀ a, ∑ y, q a y ≤ 1
  /-- every volume is positive -/
  vol : ∀ y, 0 < v y
  /-- no time is negative -/
  delay : ∀ y, 0 ≤ d y
  /-- some plan brings about some outcome -/
  some : ∃ a y, 0 < q a y

/-- a prospect with such chances, volumes and times has laws as they should be.

* `A`, `Ω`, `[Nonempty A]`, `[Fintype Ω]`: the plans (implicit), at least one; the outcomes
  (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `h`: they make a prospect with fixed times (`Prospect.TimedOk`)

The result is `Prospect.Ok`. -/
theorem TimedOk.ok [Nonempty A] (h : TimedOk q v d) : (timed q v d).Ok :=
  ok_timed h.nonneg h.total h.vol h.delay h.some

/-- a single chance is at most 1.

* `A`, `Ω`, `[Fintype Ω]`: the plans (implicit); the outcomes (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `h`: they make a prospect with fixed times (`Prospect.TimedOk`)
* `a`, `y`: the plan and the outcome

The result is the inequality. -/
theorem TimedOk.le_one (h : TimedOk q v d) (a : A) (y : Ω) : q a y ≤ 1 :=
  (Finset.single_le_sum (fun y _ => h.nonneg a y) (Finset.mem_univ y)).trans (h.total a)

/-- the chance that an outcome with a fixed time has come by the time `t`.

* `A`, `Ω`, `[Nonempty A]`, `[Fintype Ω]`: the plans (implicit), at least one; the outcomes
  (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
* `a`, `y`, `t`: the plan, the outcome and the time

The result is the equation: the whole chance of the outcome from the time `d y` on, and 0 before. -/
theorem timed_Iic [Nonempty A] (q : A → Ω → ℝ) (v d : Ω → ℝ) (a : A) (y : Ω) (t : ℝ) :
    (timed q v d).law a y (Iic t) = if d y ≤ t then ENNReal.ofReal (q a y) else 0 := by
  show (ENNReal.ofReal (q a y) • Measure.dirac (d y) : Measure ℝ) (Iic t) = _
  rw [_root_.smul_apply, Measure.dirac_apply' _ measurableSet_Iic, smul_eq_mul]
  by_cases h : d y ≤ t
  · rw [ite_eq_left h, indicator_of_mem (mem_Iic.2 h), Pi.one_apply, mul_one]
  · rw [ite_eq_right h, indicator_of_notMem (by simpa using h), mul_zero]

/-- the chances, volumes and times of two prospects, one after the other. A plan consists of a plan
for the first one and, for each of its outcomes, a plan for the second one. Chances and volumes
multiply, times add up.

* `A`, `Ω`, `[Fintype Ω]`: the plans (implicit); the outcomes (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `B`, `Ω'`, `[Fintype Ω']`: the further plans (implicit); the further outcomes (implicit), finitely
  many
* `q'`, `v'`, `d'`: the chance of each outcome under each plan; the volume and the time of each
  outcome (implicit)
* `h`: they make a prospect with fixed times (`Prospect.TimedOk`)
* `h'`: the further ones make one, too

The result is `Prospect.TimedOk` for the pairs of outcomes. -/
theorem TimedOk.mul (h : TimedOk q v d) (h' : TimedOk q' v' d') :
    TimedOk (fun (f : A × (Ω → B)) (z : Ω × Ω') => q f.1 z.1 * q' (f.2 z.1) z.2)
      (fun z => v z.1 * v' z.2) fun z => d z.1 + d' z.2 where
  nonneg := fun f z => mul_nonneg (h.nonneg _ _) (h'.nonneg _ _)
  total := fun f => by
    rw [Fintype.sum_prod_type]
    refine le_trans (Finset.sum_le_sum fun y _ => ?_) (h.total f.1)
    show ∑ z, q f.1 y * q' (f.2 y) z ≤ q f.1 y
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (h.nonneg _ _) (h'.total _)
  vol := fun z => mul_pos (h.vol _) (h'.vol _)
  delay := fun z => add_nonneg (h.delay _) (h'.delay _)
  some := by
    obtain ⟨a, y, p⟩ := h.some
    obtain ⟨b, z, p'⟩ := h'.some
    exact ⟨(a, fun _ => b), (y, z), mul_pos p p'⟩

/-- two prospects with fixed times, one after the other, are one prospect with fixed times.

* `A`, `Ω`, `[Nonempty A]`, `[Fintype Ω]`: the plans (implicit), at least one; the outcomes
  (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `B`, `Ω'`, `[Nonempty B]`, `[Fintype Ω']`: the further plans (implicit), at least one; the further
  outcomes (implicit), finitely many
* `q'`, `v'`, `d'`: the chance of each outcome under each plan; the volume and the time of each
  outcome (implicit)
* `h0`: no chance of the first one is negative

The result is the equation. -/
theorem timed_andThen [Nonempty A] [Nonempty B] (h0 : ∀ a y, 0 ≤ q a y) :
    (timed q v d).andThen (timed q' v' d') =
      timed (fun (f : A × (Ω → B)) (z : Ω × Ω') => q f.1 z.1 * q' (f.2 z.1) z.2)
        (fun z => v z.1 * v' z.2) fun z => d z.1 + d' z.2 := by
  have e : ∀ (f : A × (Ω → B)) (z : Ω × Ω'),
      (ENNReal.ofReal (q f.1 z.1) • Measure.dirac (d z.1)) ∗
        (ENNReal.ofReal (q' (f.2 z.1) z.2) • Measure.dirac (d' z.2)) =
      (ENNReal.ofReal (q f.1 z.1 * q' (f.2 z.1) z.2) • Measure.dirac (d z.1 + d' z.2) :
        Measure ℝ) := fun f z => by
    rw [ENNReal.ofReal_mul (h0 _ _), Measure.conv_smul_left, Measure.conv_smul_right,
      Measure.dirac_conv_dirac, smul_smul]
  unfold timed Prospect.andThen
  congr 1
  funext f z
  exact e f z

end Prospect

open Prospect

variable {A B Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] [Nonempty A] [Nonempty B] {q : A → Ω → ℝ}
  {v d : Ω → ℝ} {q' : B → Ω' → ℝ} {v' d' : Ω' → ℝ}

/-- **The comparison for fixed times** (`NoLotAxioms.le_of_channel`): a further chance move `κ`
turns the outcomes of the second prospect into those of the first one.

* `X`: the metric, in bits (implicit)
* `hX`: `X` meets the five axioms
* `A`, `Ω`, `[Nonempty A]`, `[Fintype Ω]`: the plans (implicit), at least one; the outcomes
  (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `B`, `Ω'`, `[Nonempty B]`, `[Fintype Ω']`: the further plans (implicit), at least one; the further
  outcomes (implicit), finitely many
* `q'`, `v'`, `d'`: the chance of each outcome under each plan; the volume and the time of each
  outcome (implicit)
* `h`: they make a prospect with fixed times (`Prospect.TimedOk`)
* `h'`: the further ones make one, too
* `κ`, `κ0`, `κ1`: the chances of the chance move (implicit): not negative, and at most 1 in sum
* `hv`: the volume that arrives at an outcome of the first prospect is no larger than the volume of
  this outcome
* `hd`: no outcome of the second prospect comes later than an outcome into which it may be turned
* `hq`: each plan of the first prospect does no better, for each outcome, than some finite mixture
  of plans of the second one, followed by the chance move

The result is the inequality. -/
theorem NoLotAxioms.timed_le (hX : NoLotAxioms X) (h : TimedOk q v d) (h' : TimedOk q' v' d')
    {κ : Ω' → Ω → ℝ} (κ0 : ∀ z y, 0 ≤ κ z y) (κ1 : ∀ z, ∑ y, κ z y ≤ 1)
    (hv : ∀ y, ∑ z, v' z * κ z y ≤ v y) (hd : ∀ z y, κ z y ≠ 0 → d' z ≤ d y)
    (hq : ∀ a, ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (g : I → B), IsLaw w ∧
      ∀ y, q a y ≤ ∑ i, w i * ∑ z, κ z y * q' (g i) z) :
    X (timed q v d) ≤ X (timed q' v' d') := by
  refine hX.le_of_channel h.ok h'.ok κ0 κ1 hv fun a => ?_
  obtain ⟨I, hI, w, g, hw, hb⟩ := hq a
  refine ⟨I, hI, w, g, hw, fun y t => (timed_Iic q v d a y t).le.trans ?_⟩
  split_ifs with ht
  · refine (ENNReal.ofReal_le_ofReal (hb y)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hw.1 i)
      (Finset.sum_nonneg fun z _ => mul_nonneg (κ0 z y) (h'.nonneg _ _))]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [ENNReal.ofReal_mul (hw.1 i)]
    refine mul_le_mul_right ?_ _
    rw [ENNReal.ofReal_sum_of_nonneg fun z _ => mul_nonneg (κ0 z y) (h'.nonneg _ _)]
    refine Finset.sum_le_sum fun (z : Ω') _ => ?_
    rw [ENNReal.ofReal_mul (κ0 z y)]
    rcases eq_or_ne (κ z y) 0 with hk | hk
    · rw [hk, ENNReal.ofReal_zero, zero_mul, zero_mul]
    · refine mul_le_mul_right (le_of_eq ?_) _
      exact ((timed_Iic q' v' d' (g i) z t).trans (ite_eq_left ((hd z y hk).trans ht))).symm
  · exact zero_le

/-- the powers of two prospects with fixed times, one after the other, add up.

* `X`: the metric, in bits (implicit)
* `hX`: `X` meets the five axioms
* `A`, `Ω`, `[Nonempty A]`, `[Fintype Ω]`: the plans (implicit), at least one; the outcomes
  (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `B`, `Ω'`, `[Nonempty B]`, `[Fintype Ω']`: the further plans (implicit), at least one; the further
  outcomes (implicit), finitely many
* `q'`, `v'`, `d'`: the chance of each outcome under each plan; the volume and the time of each
  outcome (implicit)
* `h`: they make a prospect with fixed times (`Prospect.TimedOk`)
* `h'`: the further ones make one, too

The result is the equation. -/
theorem NoLotAxioms.timed_mul (hX : NoLotAxioms X) (h : TimedOk q v d) (h' : TimedOk q' v' d') :
    X (timed (fun (f : A × (Ω → B)) (z : Ω × Ω') => q f.1 z.1 * q' (f.2 z.1) z.2)
      (fun z => v z.1 * v' z.2) fun z => d z.1 + d' z.2) =
        X (timed q v d) + X (timed q' v' d') := by
  rw [← timed_andThen h.nonneg]
  exact hX.oneAfterOther _ _ h.ok h'.ok

/-- a lot whose result is seen: one plan, whose outcomes come at once with the chances `γ` and have
volumes in proportion to these.

* `C`, `[Fintype C]`: the results of the lot (implicit), finitely many
* `γ`, `γ0`, `γ1`: the chances (implicit), positive and 1 in sum

The result is `Prospect.TimedOk`. -/
theorem timedOk_seen {C : Type} [Fintype C] {γ : C → ℝ} (γ0 : ∀ c, 0 < γ c) (γ1 : ∑ c, γ c = 1) :
    TimedOk (fun (_ : Unit) c => γ c) γ fun _ => 0 where
  nonneg := fun _ c => (γ0 c).le
  total := fun _ => γ1.le
  vol := γ0
  delay := fun _ => le_rfl
  some := by
    have : Nonempty C := by
      by_contra hC
      rw [not_nonempty_iff] at hC
      simp at γ1
    exact ⟨(), Classical.arbitrary C, γ0 _⟩

/-- one outcome of volume 1 that comes for sure and at once has power 0. The idea: two of them, one
after the other, are one.

* `X`: the metric, in bits (implicit)
* `hX`: `X` meets the five axioms

The result is the equation. -/
theorem NoLotAxioms.point_one (hX : NoLotAxioms X) :
    X (timed (fun (_ : Unit) (_ : Unit) => 1) (fun _ => 1) fun _ => 0) = 0 := by
  have o : TimedOk (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) (fun _ => 1) fun _ => 0 :=
    timedOk_seen (fun _ => one_pos) (by simp)
  have e := hX.timed_mul o o
  have le : X (timed (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) (fun _ => 1) fun _ => 0) ≤
      X (timed (fun (f : Unit × (Unit → Unit)) (z : Unit × Unit) => (1 : ℝ) * 1)
        (fun z => (1 : ℝ) * 1) fun z => (0 : ℝ) + 0) :=
    hX.timed_le o (o.mul o) (κ := fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ => by simp)
      (fun _ => by simp) (fun _ _ _ => by simp) fun _ => ⟨Unit, inferInstance, fun _ => 1,
        fun _ => ((), fun _ => ()), ⟨fun _ => zero_le_one, by simp⟩, fun _ => by simp⟩
  have ge : X (timed (fun (f : Unit × (Unit → Unit)) (z : Unit × Unit) => (1 : ℝ) * 1)
        (fun z => (1 : ℝ) * 1) fun z => (0 : ℝ) + 0) ≤
      X (timed (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) (fun _ => 1) fun _ => 0) :=
    hX.timed_le (o.mul o) o (κ := fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ => by simp)
      (fun _ => by simp) (fun _ _ _ => by simp) fun _ => ⟨Unit, inferInstance, fun _ => 1,
        fun _ => (), ⟨fun _ => zero_le_one, by simp⟩, fun _ => by simp⟩
  linarith

/-- **A lot whose result is seen has power 0** if the volumes are in proportion to the chances.

* `X`: the metric, in bits (implicit)
* `hX`: `X` meets the five axioms
* `C`, `[Fintype C]`: the results of the lot (implicit), finitely many
* `γ`, `γ0`, `γ1`: the chances (implicit), positive and 1 in sum

The result is the equation. -/
theorem NoLotAxioms.seen_eq (hX : NoLotAxioms X) {C : Type} [Fintype C] {γ : C → ℝ}
    (γ0 : ∀ c, 0 < γ c) (γ1 : ∑ c, γ c = 1) :
    X (timed (fun (_ : Unit) c => γ c) γ fun _ => 0) = 0 := by
  have o : TimedOk (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) (fun _ => 1) fun _ => 0 :=
    timedOk_seen (fun _ => one_pos) (by simp)
  have oC := timedOk_seen γ0 γ1
  refine (le_antisymm ?_ ?_ : _ = _).trans hX.point_one
  · exact hX.timed_le oC o (κ := fun _ c => γ c) (fun _ c => (γ0 c).le) (fun _ => γ1.le)
      (fun c => by simp) (fun _ _ _ => le_rfl) fun _ => ⟨Unit, inferInstance, fun _ => 1,
        fun _ => (), ⟨fun _ => zero_le_one, by simp⟩, fun c => by simp⟩
  · exact hX.timed_le o oC (κ := fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ => by simp)
      (fun _ => by simp [γ1]) (fun _ _ _ => le_rfl) fun _ => ⟨Unit, inferInstance, fun _ => 1,
        fun _ => (), ⟨fun _ => zero_le_one, by simp⟩, fun _ => by simp [γ1]⟩

/-- **A lot whose result is seen, before a prospect that does not depend on it, adds nothing.** So
two prospects may be compared separately for each result `c`: the outcome `z` of the second prospect
is then read as the outcome `f c z` of the first one, or as nothing.

* `X`: the metric, in bits (implicit)
* `hX`: `X` meets the five axioms
* `A`, `Ω`, `[Nonempty A]`, `[Fintype Ω]`: the plans (implicit), at least one; the outcomes
  (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `B`, `Ω'`, `[Nonempty B]`, `[Fintype Ω']`: the further plans (implicit), at least one; the further
  outcomes (implicit), finitely many
* `q'`, `v'`, `d'`: the chance of each outcome under each plan; the volume and the time of each
  outcome (implicit)
* `h`: they make a prospect with fixed times (`Prospect.TimedOk`)
* `h'`: the further ones make one, too
* `C`, `[Fintype C]`: the results of the lot (implicit), finitely many
* `γ`, `hγ`: the chances of the results (implicit), a law
* `f`: how the outcomes are read after each result
* `[(c : C) → (z : Ω') → (y : Ω) → Decidable (f c z = some y)]`: a test whether an outcome is read
  in a given way
* `hv`: on average over the lot, the volume that is read as an outcome is no larger than the volume
  of this outcome
* `hd`: no outcome comes later than the one it is read as
* `hq`: each plan of the first prospect does no better, for each outcome, than a mixture of plans of
  the second one that may depend on the result, on average over the lot

The result is the inequality. -/
theorem NoLotAxioms.timed_le_lot (hX : NoLotAxioms X) {C : Type} [Fintype C] {γ : C → ℝ}
    (hγ : IsLaw γ) (h : TimedOk q v d) (h' : TimedOk q' v' d')
    (f : C → Ω' → Option Ω) [∀ c z y, Decidable (f c z = Option.some y)]
    (hv : ∀ y, ∑ c, γ c * ∑ z, (if f c z = Option.some y then v' z else 0) ≤ v y)
    (hd : ∀ c z y, f c z = Option.some y → d' z ≤ d y)
    (hq : ∀ a, ∃ (I : Type) (_ : Fintype I) (w : C → I → ℝ) (g : C → I → B),
      (∀ c, IsLaw (w c)) ∧ ∀ y, q a y ≤
        ∑ c, γ c * ∑ i, w c i * ∑ z, if f c z = Option.some y then q' (g c i) z else 0) :
    X (timed q v d) ≤ X (timed q' v' d') := by
  classical
  -- only the results that can come
  let C' := {c : C // 0 < γ c}
  have sub : ∀ F : C → ℝ, ∑ c, γ c * F c = ∑ c : C', γ c.1 * F c.1 := fun F => by
    rw [← Finset.sum_filter_of_ne (p := fun c => 0 < γ c) fun c _ hc =>
      (hγ.1 c).lt_of_ne fun h0 => hc (by rw [← h0, zero_mul])]
    exact Finset.sum_subtype _ (fun c => by simp) fun c => γ c * F c
  have γ0 : ∀ c : C', 0 < γ c.1 := fun c => c.2
  have γ1 : ∑ c : C', γ c.1 = 1 := by
    have := sub fun _ => 1
    simp only [mul_one] at this
    rw [← this, hγ.2]
  have oC := timedOk_seen γ0 γ1
  have e := hX.timed_mul oC h'
  rw [hX.seen_eq γ0 γ1, zero_add] at e
  rw [← e]
  have one : ∀ o' : Option Ω, ∑ y, (if o' = Option.some y then (1 : ℝ) else 0) ≤ 1 := by
    rintro (_ | y₀) <;> simp
  refine hX.timed_le h (oC.mul h')
    (κ := fun z y => if f z.1.1 z.2 = Option.some y then 1 else 0)
    (fun z y => by split_ifs <;> norm_num) (fun z => ?_) (fun y => ?_) (fun z y hz => ?_)
    fun a => ?_
  · convert one (f z.1.1 z.2)
  · refine le_trans (le_of_eq ?_) (hv y)
    rw [sub, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    show γ c.1 * v' z * (if f c.1 z = Option.some y then 1 else 0) = _
    split_ifs <;> simp
  · show 0 + d' z.2 ≤ d y
    rw [zero_add]
    refine hd z.1.1 z.2 y ?_
    by_contra hn
    exact hz (ite_eq_right hn)
  · obtain ⟨I, hI, w, g, hw, hb⟩ := hq a
    obtain ⟨P, hP, hF⟩ := exists_table fun c : C' => hw c.1
    refine ⟨C' → I, inferInstance, P, fun k => ((), fun c => g c.1 (k c)), hP, fun y => ?_⟩
    refine (hb y).trans (le_of_eq ?_)
    have e1 : ∀ k : C' → I, ∑ z : C' × Ω', (if f z.1.1 z.2 = Option.some y then (1 : ℝ) else 0) *
        (γ z.1.1 * q' (g z.1.1 (k z.1)) z.2) =
          ∑ c : C', γ c.1 * ∑ z, if f c.1 z = Option.some y then q' (g c.1 (k c)) z else 0 :=
      fun k => by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs <;> simp
    show _ = ∑ k, P k * ∑ z : C' × Ω', (if f z.1.1 z.2 = Option.some y then (1 : ℝ) else 0) *
        (γ z.1.1 * q' (g z.1.1 (k z.1)) z.2)
    have e2 : ∀ c : C', γ c.1 * ∑ i, w c.1 i * ∑ z,
        (if f c.1 z = Option.some y then q' (g c.1 i) z else 0) = ∑ k, P k * (γ c.1 * ∑ z,
          if f c.1 z = Option.some y then q' (g c.1 (k c)) z else 0) := fun c => by
      rw [← hF c fun i => ∑ z, if f c.1 z = Option.some y then q' (g c.1 i) z else 0,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [sub, Finset.sum_congr rfl fun c _ => e2 c, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by rw [e1 k, Finset.mul_sum]

end GoalFree

end SafeAgents
