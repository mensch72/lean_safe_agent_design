import Trial.Power.WholeMetricRival
import Trial.Power.WholeLowSum
import Trial.Power.WholeAggRivals

/-!
# Trial: each axiom on the complete weighted metric is independent of all the others

For each of the 31 axioms of the list `MetricAxioms` (`MetricClause`,
`Trial/Power/WholeMetricClauses.lean`) there is a power metric on hierarchies that is in the frame
(P0), (L0), meets the other 30 axioms and does not meet the list: **`exists_onlyBreaks`**. So no
axiom can be left out of the characterisation `metricAxioms_iff`. The example does not even meet the
list with a free unit of long-term power, `MetricAxiomsUnit`, so none can be left out of
`metricAxiomsUnit_iff` either.

The examples, with `V` the count and `I` the power of one player:

| Axiom left out | Example |
|---|---|
| on the count | `Trial/Power/WholeMetricRival.lean` |
| `across` | the discount rate `ω_H` is the number of players |
| `samePower` | one bit more in a hierarchy in which every situation has a waypoint for the player |
| `bits` | twice the logarithm |
| `noPower` | one bit more everywhere |
| on `P` | the functions of `Trial/Power/WholeAggRivals.lean` |
| on `L` | the rules of `exists_onlyBreaks_low`, among them the undiscounted sum for the steady
state |

In the last five lines all numbers of the note are 1, up to the yardstick `p₀`.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open WholeLow WholeCount

namespace WholeMetric

variable {A Ar : Type}

/-! ### The note's own count and power, with all numbers 1 -/

/-- the numbers of the examples: all are 1, up to the yardstick.

* `p₀`: the yardstick

The result is the parameters. -/
def onePar (p₀ : ℝ) : MetricPar := ⟨1, 1, 1, 1, p₀, 1, 1⟩

/-- the note's counts at these numbers.

* `A`, `Ar`, `H`: the players' actions, the robot's actions, the players
* `[Fintype H]`: `H` is finite
* `p₀`: the yardstick
* the further arguments: the type of the players, and the hierarchy with its data

The result is the count of each player at each situation. -/
noncomputable def noteV (p₀ : ℝ) (H : Type) [Fintype H] : HierCount ℝ ℝ H A Ar :=
  fun _ _ Hy Vbar => Hy.metricV (onePar p₀) Vbar

/-- the note's power of one player at these numbers.

* `A`, `Ar`, `H`: the players' actions, the robot's actions, the players
* `[Fintype H]`: `H` is finite
* `p₀`: the yardstick
* the further arguments: the type of the players, and the hierarchy with its data

The result is the power of each player at each situation. -/
noncomputable def noteI (p₀ : ℝ) (H : Type) [Fintype H] : HierCount ℝ ℝ H A Ar :=
  fun _ _ Hy Vbar => Hy.metricI (onePar p₀) Vbar

/-- **The note's `V` and `I` meet the axioms on them**, whatever `P` and `L` are.

* `hP`: `∀ (b : WholeMetric.AggClause), c ≠ WholeMetric.MetricClause.together b`
* `hL`: `∀ (b : WholeLow.LowClause), c ≠ WholeMetric.MetricClause.long b`
* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick (implicit)
* `hp`: `0 < p₀`
* `Φ`, `R`: the parts for `P` and `L`
* `Φ'`, `R'`: the function and the rule that the clauses are read with
* `c`: a clause that is neither on `P` nor on `L`

The result is that the metric with these parts meets it. -/
theorem note_now [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) (Φ Φ' : Multiset (ℝ × ℝ) → ℝ)
    (R R' : MoveRule ℝ) (c : MetricClause) (hP : ∀ b, c ≠ .together b) (hL : ∀ b, c ≠ .long b) :
    c.Holds (metricOf (noteV p₀) (noteI p₀) Φ R : HierMetric A Ar) Φ' R' p₀ := by
  have h := (noteMetric_axioms (A := A) (Ar := Ar) (onePar p₀) hp one_pos zero_le_one one_pos
    one_pos one_pos).now
  cases c with
  | count a => exact fun H _ _ => countAxioms_iff_holds.1 (h.count H) a
  | across => exact h.across
  | samePower => exact h.samePower
  | bits => exact h.bits
  | noPower => exact h.noPower
  | together b => exact absurd rfl (hP b)
  | long b => exact absurd rfl (hL b)

/-! ### The axioms on `P` and on `L` -/

/-- for each axiom on the function of the profile some function breaks only this one.

* `b`: the axiom

The result is the existence of the function. -/
theorem exists_onlyFails_agg (b : AggClause) :
    ∃ Φ : Multiset (ℝ × ℝ) → ℝ, ∀ b' : AggClause, b'.Holds Φ ↔ b' ≠ b := by
  cases b with
  | split =>
    obtain ⟨Φ, h, h2, h3, h4, h5⟩ := WholeAgg.exists_not_split
    exact ⟨Φ, fun b' => by cases b' <;> simp [AggClause.Holds, *]⟩
  | separable =>
    obtain ⟨Φ, h, h2, h3, h4, h5⟩ := WholeAgg.exists_not_separable
    exact ⟨Φ, fun b' => by cases b' <;> simp [AggClause.Holds, *]⟩
  | ratio =>
    obtain ⟨Φ, h, h2, h3, h4, h5⟩ := WholeAgg.exists_not_ratio
    exact ⟨Φ, fun b' => by cases b' <;> simp [AggClause.Holds, *]⟩
  | noComp =>
    obtain ⟨Φ, h, h2, h3, h4, h5⟩ := WholeAgg.exists_not_noComp
    exact ⟨Φ, fun b' => by cases b' <;> simp [AggClause.Holds, *]⟩
  | unit =>
    obtain ⟨Φ, h, h2, h3, h4, h5⟩ := WholeAgg.exists_not_unit
    exact ⟨Φ, fun b' => by cases b' <;> simp [AggClause.Holds, *]⟩

/-- **The axioms on `P`**: with a function that breaks only one of them, the metric breaks only this
one.

* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick (implicit)
* `hp`: `0 < p₀`
* `b`, `Φ`: the axiom and the function (implicit)
* `h`: `Φ` breaks `b` and no other axiom on the function

The result is `OnlyBreaks`. -/
theorem onlyBreaks_together [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) {b : AggClause}
    {Φ : Multiset (ℝ × ℝ) → ℝ} (h : ∀ b' : AggClause, b'.Holds Φ ↔ b' ≠ b) :
    OnlyBreaks (metricOf (noteV p₀) (noteI p₀) Φ (lowRule 1 expDisc) : HierMetric A Ar) Φ
      (lowRule 1 expDisc) p₀ (.together b) where
  profile := metricOf_hasProfile _ _ _ _
  rule := metricOf_hasRule _ _ _ _
  others c hc := by
    cases c with
    | together b' => exact (h b').2 fun e => hc (e ▸ rfl)
    | long c => exact low_holds c
    | _ => exact note_now hp _ _ _ _ _ (fun _ => nofun) fun _ => nofun
  not_list hM := by
    obtain ⟨Φ', hΦ, hP⟩ := hM.now.together
    refine (h b).1 ?_ rfl
    obtain ⟨ξ, hξ, e⟩ := (WholeAgg.aggAxioms_iff Φ').1 hΦ
    refine (aggAxioms_iff_clauses Φ).1 ((WholeAgg.aggAxioms_iff Φ).2 ⟨ξ, hξ, fun m hm => ?_⟩) b
    obtain ⟨H, _, _, St, Hy, Vbar, s, hC, hs⟩ :=
      exists_profile_class A Ar (onePar p₀) one_pos m hm
    rw [← e m hm, ← hs]
    exact (metricOf_hasProfile (A := A) (Ar := Ar) (noteV p₀) (noteI p₀) Φ (lowRule 1 expDisc) H
      Unit St Hy Vbar hC s).symm.trans (hP H Unit St Hy Vbar hC s)

/-- **The axioms on `L`**: with a rule that breaks only one of them, the metric breaks only this
one.

* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick (implicit)
* `hp`: `0 < p₀`
* `c`, `R`: the axiom and the rule (implicit)
* `h`: `R` meets the other axioms on the rule
* `hR`: it does not meet the list of these axioms, not even with a free unit

The result is `OnlyBreaks`. -/
theorem onlyBreaks_long [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) {c : LowClause} {R : MoveRule ℝ}
    (h : ∀ c' : LowClause, c' ≠ c → c'.Holds R) (hR : ¬ LowAxiomsUnit R) :
    OnlyBreaks (metricOf (noteV p₀) (noteI p₀) (WholeAgg.aggOf 1) R : HierMetric A Ar)
      (WholeAgg.aggOf 1) R p₀ (.long c) where
  profile := metricOf_hasProfile _ _ _ _
  rule := metricOf_hasRule _ _ _ _
  others c' hc := by
    cases c' with
    | together b => exact agg_holds b
    | long b => exact h b fun e => hc (e ▸ rfl)
    | _ => exact note_now hp _ _ _ _ _ (fun _ => nofun) fun _ => nofun
  not_list hM := by
    obtain ⟨R', hR', hL⟩ := hM.long
    refine hR ?_
    obtain ⟨η, κ, a, hη, hκ, ha, e⟩ := (lowAxiomsUnit_iff ⟨1, one_pos⟩ R').1 hR'
    refine (lowAxiomsUnit_iff ⟨1, one_pos⟩ R).2 ⟨η, κ, a, hη, hκ, ha, fun p lam hlam => ?_⟩
    obtain ⟨St, Hy, Vbar, s, Lbar, hC, hs, hp', hv⟩ :=
      exists_move_class A Ar (onePar p₀) hp one_pos p lam hlam
    have h₁ := metricOf_hasRule (A := A) (Ar := Ar) (noteV p₀) (noteI p₀) (WholeAgg.aggOf 1) R Unit
      Unit St Hy Vbar hC Lbar
    have h₂ := hL Unit Unit St Hy Vbar hC Lbar
    have e₁ := h₁.2 s hs
    have e₂ := h₂.2 s hs
    rw [hv _ h₁.1] at e₁ e₂
    have eP : (metricOf (noteV p₀) (noteI p₀) (WholeAgg.aggOf 1) R : HierMetric A Ar).P Unit Unit St
        Hy Vbar s = p := (WholeAgg.aggOf_profileAt 1 Hy (Hy.metricI (onePar p₀) Vbar) s).trans hp'
    rw [eP] at e₁ e₂
    rw [← e p lam hlam, ← e₁, ← e₂]

/-! ### The axioms that tie the counts of different players, and `I` to `V` -/

/-- the four situations that tell the logarithm: two gates that count alike, one with the chance 1/2
to a situation of count 2, one that is sure to a situation of count 1; and these two situations.

* the argument: the number of the situation

The result is the list of its waypoints. -/
noncomputable def bitData : Fin 4 → Multiset WayDatum :=
  ![{⟨1, 1, (1 / 2 : ℝ) • Meas.pure 0, 2⟩}, {⟨1, 1, Meas.pure 0, 1⟩}, {⟨1, 1, Meas.pure 0, 1⟩}, 0]

/-- these data are good, and all actions have the weight 1.

* `A`: the humans' actions (implicit)
* `i`: the number of the situation
* `e`: a waypoint

The result is that it fits the weights 1. -/
theorem bitData_fits (i : Fin 4) : ∀ e ∈ bitData i, e.Fits fun _ : A => (1 : ℝ) := by
  intro e he
  fin_cases i
  · rw [Multiset.mem_singleton.1 he]
    exact ⟨Or.inl rfl, one_pos, isWaitLaw_sure le_rfl (by norm_num) (by norm_num), one_le_two⟩
  · rw [Multiset.mem_singleton.1 he]
    exact lawDatum_fits (isWaitLaw_pure le_rfl)
  · rw [Multiset.mem_singleton.1 he]
    exact lawDatum_fits (isWaitLaw_pure le_rfl)
  · exact absurd he (Multiset.notMem_zero e)

/-- **What the four situations give**: in some hierarchy of the class with one player there are a
situation of count 2 and one of count 1 whose powers must differ by one bit, by the axiom.

* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick (implicit)
* `hp`: `0 < p₀`

The result is the hierarchy with its situations: the last one shows no waypoint; and for every power
`J` in the place of `I` the axiom on bits gives `J(s′) = J(s) − 1`. -/
theorem exists_bit (A Ar : Type) [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) :
    ∃ (X : Type) (Hy : Hierarchy ℝ ℝ Unit A Ar Unit fun _ => X)
      (Vbar : Unit → Sit Unit (fun _ => X) → ℝ) (s s' : Sit Unit fun _ => X),
      MetricClass Unit (fun _ => X) Hy Vbar ∧
        Hy.metricV (onePar p₀) Vbar () s = 2 ∧ Hy.metricV (onePar p₀) Vbar () s' = 1 ∧
        Hy.Shows p₀ (Hy.metricV (onePar p₀) Vbar ()) () s' 0 ∧
        ∀ (J : (H : Type) → [Fintype H] → HierCount ℝ ℝ H A Ar) (Φ : Multiset (ℝ × ℝ) → ℝ)
          (R : MoveRule ℝ), AxiomBits (metricOf (noteV p₀) J Φ R) p₀ →
            J Unit Unit (fun _ => X) Hy Vbar () s' = J Unit Unit (fun _ => X) Hy Vbar () s - 1 := by
  obtain ⟨X, Hy, Vbar, s, hC, hs⟩ := exists_fan_note (A := A) (Ar := Ar) Unit (onePar p₀) hp bitData
    bitData_fits
  have e₀ : dataCount 1 1 (bitData 0) = 2 := by
    have : bitData 0 = {⟨1, 1, (1 / 2 : ℝ) • Meas.pure 0, 2⟩} := rfl
    rw [this, dataCount, Multiset.map_singleton, Multiset.sum_singleton]
    show 1 + termReal 1 (1 * 1) (Meas.expect ((1 / 2 : ℝ) • Meas.pure 0) (expFactor 1)) * 2 = 2
    rw [Meas.expect_smul, Meas.expect_pure, expFactor_zero, termReal]
    norm_num
  have e₁ : dataCount 1 1 {⟨1, 1, Meas.pure 0, 1⟩} = 2 := by
    rw [dataCount_wait, expFactor_zero]
    norm_num
  have v₂ : Hy.metricV (onePar p₀) Vbar () (s 2) = 2 := (hs () 2).2.trans e₁
  have v₃ : Hy.metricV (onePar p₀) Vbar () (s 3) = 1 := (hs () 3).2.trans (dataCount_zero 1 1)
  refine ⟨X, Hy, Vbar, s 2, s 3, hC, v₂, v₃, (hs () 3).1, fun J Φ R hJ => ?_⟩
  have h := hJ Unit Unit (fun _ => X) Hy Vbar hC () ⟨1, 1, Meas.pure 0, 1⟩ 0 (1 / 2) (s 2) (s 3)
    (s 0) (s 1) (by norm_num) (by norm_num)
    (by
      show Hy.Shows p₀ (Hy.metricV (onePar p₀) Vbar ()) () (s 0)
        {⟨1, 1, (1 / 2 : ℝ) • Meas.pure 0, Hy.metricV (onePar p₀) Vbar () (s 2)⟩}
      rw [v₂]
      exact (hs () 0).1)
    (by
      show Hy.Shows p₀ (Hy.metricV (onePar p₀) Vbar ()) () (s 1)
        {⟨1, 1, Meas.pure 0, Hy.metricV (onePar p₀) Vbar () (s 3)⟩}
      rw [v₃]
      exact (hs () 1).1)
    (((hs () 0).2.trans e₀).trans ((hs () 1).2.trans e₁).symm)
  rw [Real.logb_div one_ne_zero two_ne_zero, Real.logb_one, Real.logb_self_eq_one one_lt_two] at h
  have h' : J Unit Unit (fun _ => X) Hy Vbar () (s 3) =
      J Unit Unit (fun _ => X) Hy Vbar () (s 2) + (0 - 1) := h
  rw [h']
  ring

/-- **"One bit" is not redundant**: twice the logarithm.

* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick (implicit)
* `hp`: `0 < p₀`

The result is `OnlyBreaks`. -/
theorem onlyBreaks_bits [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) :
    OnlyBreaks (metricOf (noteV p₀) (fun H _ ι St Hy Vbar h s => 2 * noteI p₀ H ι St Hy Vbar h s)
      (WholeAgg.aggOf 1) (lowRule 1 expDisc) : HierMetric A Ar) (WholeAgg.aggOf 1)
      (lowRule 1 expDisc) p₀ .bits where
  profile := metricOf_hasProfile _ _ _ _
  rule := metricOf_hasRule _ _ _ _
  others c hc := by
    have h := note_now (A := A) (Ar := Ar) hp (WholeAgg.aggOf 1) (WholeAgg.aggOf 1)
      (lowRule 1 expDisc) (lowRule 1 expDisc)
    cases c with
    | count a => exact h (.count a) (fun _ => nofun) fun _ => nofun
    | across => exact h .across (fun _ => nofun) fun _ => nofun
    | samePower =>
      intro H _ ι St Hy Vbar hC H' _ ι' St' Hy' Vbar' hC' g g' s s' e
      exact congrArg (2 * ·) (h .samePower (fun _ => nofun) (fun _ => nofun) H ι St Hy Vbar hC H' ι'
        St' Hy' Vbar' hC' g g' s s' e)
    | bits => exact absurd rfl hc
    | noPower =>
      intro H _ ι St Hy Vbar hC g s hs
      have e : noteI p₀ H ι St Hy Vbar g s = 0 :=
        h .noPower (fun _ => nofun) (fun _ => nofun) H ι St Hy Vbar hC g s hs
      show 2 * noteI p₀ H ι St Hy Vbar g s = 0
      rw [e, mul_zero]
    | together b => exact agg_holds b
    | long c => exact low_holds c
  not_list hM := by
    obtain ⟨X, Hy, Vbar, s, s', _, v, v', _, hJ⟩ := exists_bit A Ar hp
    have h := hJ _ _ _ hM.now.bits
    have e : 2 * levelI 1 (Hy.metricV (onePar p₀) Vbar () s') =
        2 * levelI 1 (Hy.metricV (onePar p₀) Vbar () s) - 1 := h
    rw [v, v', levelI, levelI, Real.logb_one, Real.logb_self_eq_one one_lt_two] at e
    norm_num at e

/-- **"No waypoint, no power" is not redundant**: one bit more everywhere.

* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick (implicit)
* `hp`: `0 < p₀`

The result is `OnlyBreaks`. -/
theorem onlyBreaks_noPower [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) :
    OnlyBreaks (metricOf (noteV p₀) (fun H _ ι St Hy Vbar h s => noteI p₀ H ι St Hy Vbar h s + 1)
      (WholeAgg.aggOf 1) (lowRule 1 expDisc) : HierMetric A Ar) (WholeAgg.aggOf 1)
      (lowRule 1 expDisc) p₀ .noPower where
  profile := metricOf_hasProfile _ _ _ _
  rule := metricOf_hasRule _ _ _ _
  others c hc := by
    have h := note_now (A := A) (Ar := Ar) hp (WholeAgg.aggOf 1) (WholeAgg.aggOf 1)
      (lowRule 1 expDisc) (lowRule 1 expDisc)
    cases c with
    | count a => exact h (.count a) (fun _ => nofun) fun _ => nofun
    | across => exact h .across (fun _ => nofun) fun _ => nofun
    | samePower =>
      intro H _ ι St Hy Vbar hC H' _ ι' St' Hy' Vbar' hC' g g' s s' e
      exact congrArg (· + 1) (h .samePower (fun _ => nofun) (fun _ => nofun) H ι St Hy Vbar hC H' ι'
        St' Hy' Vbar' hC' g g' s s' e)
    | bits =>
      intro H _ ι St Hy Vbar hC g k n c s s' s₁ s₂ hc0 hc1 g₁ g₂ e
      have e' : noteI p₀ H ι St Hy Vbar g s' = noteI p₀ H ι St Hy Vbar g s + Real.logb 2 c :=
        h .bits (fun _ => nofun) (fun _ => nofun) H ι St Hy Vbar hC g k n c s s' s₁ s₂ hc0 hc1 g₁
          g₂ e
      show noteI p₀ H ι St Hy Vbar g s' + 1 = noteI p₀ H ι St Hy Vbar g s + 1 + Real.logb 2 c
      rw [e', add_right_comm]
    | noPower => exact absurd rfl hc
    | together b => exact agg_holds b
    | long c => exact low_holds c
  not_list hM := by
    obtain ⟨X, Hy, Vbar, s, s', hC, v, v', hs, _⟩ := exists_bit A Ar hp
    have e : levelI 1 (Hy.metricV (onePar p₀) Vbar () s') + 1 = 0 :=
      hM.now.noPower Unit Unit (fun _ => X) Hy Vbar hC () s' hs
    rw [v', levelI, Real.logb_one] at e
    norm_num at e

/-- the numbers of the note with the number of players as the discount rate of the count.

* `[Fintype H]`: `H` is finite
* `p₀`: the yardstick
* `H`: the players

The result is the parameters: `ω_H` is the number of the players, the other numbers are 1. -/
noncomputable def crowdPar (p₀ : ℝ) (H : Type) [Fintype H] : MetricPar :=
  ⟨1, 1, 1, 1, p₀, Fintype.card H, 1⟩

/-- **"The count does not depend on who else plays" is not redundant**: the discount rate `ω_H` is
the number of the players.

* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick (implicit)
* `hp`: `0 < p₀`

The result is `OnlyBreaks`. -/
theorem onlyBreaks_across [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) :
    OnlyBreaks (metricOf (fun H _ _ _ Hy Vbar => Hy.metricV (crowdPar p₀ H) Vbar)
      (fun H _ _ _ Hy Vbar => Hy.metricI (crowdPar p₀ H) Vbar)
      (WholeAgg.aggOf 1) (lowRule 1 expDisc) : HierMetric A Ar) (WholeAgg.aggOf 1)
      (lowRule 1 expDisc) p₀ .across where
  profile := metricOf_hasProfile _ _ _ _
  rule := metricOf_hasRule _ _ _ _
  others c hc := by
    cases c with
    | count a =>
      intro H _ _
      exact countAxioms_iff_holds.1 ((countAxioms_iff metricClass_rich hp _).2
        ⟨crowdPar p₀ H, one_pos, Nat.cast_nonneg _, rfl, fun _ _ _ _ _ => rfl⟩) a
    | across => exact absurd rfl hc
    | samePower =>
      intro H _ ι St Hy Vbar hC H' _ ι' St' Hy' Vbar' hC' g g' s s' e
      exact congrArg (levelI 1) e
    | bits =>
      intro H _ ι St Hy Vbar hC g k n c s s' s₁ s₂ hc0 hc1 g₁ g₂ e
      exact note_bits (s := s) (s' := s') (s₁ := s₁) (s₂ := s₂) hC (crowdPar p₀ H) hp one_pos g k
        n hc0 g₁ g₂ e
    | noPower =>
      intro H _ ι St Hy Vbar hC g s hs
      have e : Hy.metricV (crowdPar p₀ H) Vbar g s = 1 :=
        (metricV_shows hC (crowdPar p₀ H) hp hs).trans (dataCount_zero _ _)
      show levelI 1 (Hy.metricV (crowdPar p₀ H) Vbar g s) = 0
      rw [e, levelI, Real.logb_one, mul_zero]
    | together b => exact agg_holds b
    | long c => exact low_holds c
  not_list hM := by
    have hl : ∀ i : Unit, ∀ e ∈ (fun _ : Unit => ({⟨1, 1, Meas.pure 1, 1⟩} : Multiset WayDatum)) i,
        e.Fits fun _ : A => (1 : ℝ) := fun _ e he => by
      rw [Multiset.mem_singleton.1 he]
      exact lawDatum_fits (isWaitLaw_pure zero_le_one)
    obtain ⟨X, Hy, Vbar, s, hC, hs⟩ := exists_fan_note (A := A) (Ar := Ar) Unit
      (crowdPar p₀ Unit) hp _ hl
    obtain ⟨X', Hy', Vbar', s', hC', hs'⟩ := exists_fan_note (A := A) (Ar := Ar) Bool
      (crowdPar p₀ Bool) hp _ hl
    have e := hM.now.across Unit Unit (fun _ => X) Hy Vbar hC Bool Unit (fun _ => X') Hy' Vbar'
      hC' () true (s ()) (s' ()) _ (hs () ()).1 (hs' true ()).1
    have e' := ((hs () ()).2.symm.trans e).trans (hs' true ()).2
    rw [dataCount_wait, dataCount_wait] at e'
    have h₁ : expFactor (Fintype.card Unit : ℝ) 1 = Real.exp (-1) := by
      rw [expFactor, Fintype.card_unit, Nat.cast_one, mul_one]
    have h₂ : expFactor (Fintype.card Bool : ℝ) 1 = Real.exp (-2) := by
      rw [expFactor, Fintype.card_bool, Nat.cast_ofNat, mul_one]
    have e₃ : expFactor (Fintype.card Unit : ℝ) 1 ^ (1 : ℝ) * 1 + 1 =
        expFactor (Fintype.card Bool : ℝ) 1 ^ (1 : ℝ) * 1 + 1 := e'
    rw [h₁, h₂, Real.rpow_one, Real.rpow_one, mul_one, mul_one] at e₃
    have := Real.exp_injective (add_right_cancel e₃)
    norm_num at this

/-- **A fan without dead ends**: if every member of the family has a waypoint, no situation of the
fan is without one.

* `H`, `A`, `Ar`: the players, their actions and those of the robot (implicit)
* `p₀`: the yardstick (implicit)
* `hp`: `0 < p₀`
* `r`: the action of the robot
* `ψ`: the weights of the actions (implicit)
* `hψ`: they are positive
* `lab`: the names of the actions (implicit)
* `I`, `l`: the family (implicit)
* `hl`: the data are good
* `hne`: no list is empty
* `V`: counts
* `h`, `s`: a player and a situation

The result is that `s` does not show the empty list. -/
theorem fan_not_shows_zero {H : Type} {p₀ : ℝ} (hp : 0 < p₀) (r : Ar) {ψ : A → ℝ}
    (hψ : ∀ a, 0 < ψ a) {lab : WayDatum → Option A} {I : Type} {l : I → List WayDatum}
    (hl : ∀ i, ∀ e ∈ l i, 0 < e.vol ∧ IsWaitLaw e.law ∧ 1 ≤ e.later) (hne : ∀ i, l i ≠ [])
    (V : Sit Unit (fun _ => I × Option ℕ) → ℝ) (h : H) (s : Sit Unit fun _ => I × Option ℕ) :
    ¬ (fanHier (fanModel p₀ r ψ lab l) 1).Shows p₀ V h s 0 := by
  have hC := fan_countClass (H := H) (lab := lab) hp r hψ hl one_pos
  intro hs
  cases s with
  | nil => exact Bool.false_ne_true hs.inside.symm
  | cons ix up =>
    obtain ⟨u, i, o⟩ := ix
    cases o with
    | some j => exact Bool.false_ne_true hs.inside.symm
    | none =>
      have h0 : 0 < (l i).length := List.length_pos_iff.2 (hne i)
      let y : Option A × I × Option ℕ := (lab ((l i).getD 0 noDatum), (i, some 0))
      have hy : y ∈ ((fanHier (fanModel (H := H) p₀ r ψ lab l) 1).model u).ways h (i, none) :=
        Finset.mem_map.2 ⟨0, Finset.mem_range.2 h0, rfl⟩
      have hP := Hierarchy.settle_isProb hC.lawful.hand hC.sound (⟨u, y.2⟩ :: up)
      obtain ⟨s', hs'⟩ : ((fanHier (fanModel (H := H) p₀ r ψ lab l) 1).settle
          (⟨u, y.2⟩ :: up)).support.Nonempty := by
        rw [Finsupp.support_nonempty_iff]
        intro h1
        have h2 := hP.2
        rw [h1] at h2
        exact zero_ne_one (Eq.trans (by simp [Meas.mass]) h2)
      have hd := hs.data
      rw [Multiset.eq_zero_iff_forall_notMem] at hd
      exact hd _ (Multiset.mem_bind.2 ⟨y, hy, Multiset.mem_map.2 ⟨s', hs', rfl⟩⟩)

open Classical in
/-- the power that is higher by one bit in the hierarchies in which every situation has a waypoint
for the player.

* `A`, `Ar`, `H`: the players' actions, the robot's actions, the players
* `[Fintype H]`: `H` is finite
* `p₀`: the yardstick
* the further arguments: the type of the players, and the hierarchy with its data

The result is the power of each player at each situation. -/
noncomputable def openI (p₀ : ℝ) (H : Type) [Fintype H] : HierCount ℝ ℝ H A Ar :=
  fun ι St Hy Vbar h s => noteI p₀ H ι St Hy Vbar h s +
    if ∃ s', Hy.Shows p₀ (Hy.metricV (onePar p₀) Vbar h) h s' 0 then 0 else 1

/-- **"Equal counts, equal power" is not redundant**: one bit more in the hierarchies in which every
situation has a waypoint for the player. The axiom on bits compares situations of one hierarchy
only, and "no waypoint, no power" is not asked there.

* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick (implicit)
* `hp`: `0 < p₀`

The result is `OnlyBreaks`. -/
theorem onlyBreaks_samePower [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) :
    OnlyBreaks (metricOf (noteV p₀) (openI p₀) (WholeAgg.aggOf 1) (lowRule 1 expDisc) :
      HierMetric A Ar) (WholeAgg.aggOf 1) (lowRule 1 expDisc) p₀ .samePower where
  profile := metricOf_hasProfile _ _ _ _
  rule := metricOf_hasRule _ _ _ _
  others c hc := by
    have h := note_now (A := A) (Ar := Ar) hp (WholeAgg.aggOf 1) (WholeAgg.aggOf 1)
      (lowRule 1 expDisc) (lowRule 1 expDisc)
    cases c with
    | count a => exact h (.count a) (fun _ => nofun) fun _ => nofun
    | across => exact h .across (fun _ => nofun) fun _ => nofun
    | samePower => exact absurd rfl hc
    | bits =>
      intro H _ ι St Hy Vbar hC g k n c s s' s₁ s₂ hc0 hc1 g₁ g₂ e
      have e' : noteI p₀ H ι St Hy Vbar g s' = noteI p₀ H ι St Hy Vbar g s + Real.logb 2 c :=
        h .bits (fun _ => nofun) (fun _ => nofun) H ι St Hy Vbar hC g k n c s s' s₁ s₂ hc0 hc1 g₁
          g₂ e
      show openI p₀ H ι St Hy Vbar g s' = openI p₀ H ι St Hy Vbar g s + Real.logb 2 c
      rw [openI, openI, e', add_right_comm]
    | noPower =>
      intro H _ ι St Hy Vbar hC g s hs
      have e : noteI p₀ H ι St Hy Vbar g s = 0 :=
        h .noPower (fun _ => nofun) (fun _ => nofun) H ι St Hy Vbar hC g s hs
      show openI p₀ H ι St Hy Vbar g s = 0
      rw [openI, ite_eq_left ⟨s, hs⟩, e, add_zero]
    | together b => exact agg_holds b
    | long c => exact low_holds c
  not_list hM := by
    obtain ⟨X, Hy, Vbar, s, s', hC, v, _, hs', _⟩ := exists_bit A Ar hp
    obtain ⟨r⟩ := ‹Nonempty Ar›
    let l : Unit → List WayDatum := fun _ => [⟨1, 1, Meas.pure 0, 1⟩]
    have hl : ∀ i, ∀ e ∈ l i, 0 < e.vol ∧ IsWaitLaw e.law ∧ 1 ≤ e.later := fun _ e he => by
      rw [List.mem_singleton.1 he]
      exact ⟨one_pos, isWaitLaw_pure le_rfl, le_rfl⟩
    -- the hierarchy in which every situation has a waypoint
    let Hy' : Hierarchy ℝ ℝ Unit A Ar Unit fun _ => Unit × Option ℕ :=
      fanHier (fanModel p₀ r (fun _ => 1) (fun _ => none) l) 1
    have hC' : MetricClass Unit (fun _ => Unit × Option ℕ) Hy' (fanBar l) :=
      fan_mem metricClass_rich hp r (fun _ => one_pos) hl one_pos
    have hn : ¬ ∃ s₀, Hy'.Shows p₀ (Hy'.metricV (onePar p₀) (fanBar l) ()) () s₀ 0 :=
      fun ⟨s₀, h₀⟩ => fan_not_shows_zero hp r (fun _ => one_pos) hl
        (fun _ => List.cons_ne_nil _ _) _ () s₀ h₀
    have hs₁ : Hy'.Shows p₀ (Hy'.metricV (onePar p₀) (fanBar l) ()) () [⟨(), ((), none)⟩] (l ()) :=
      fan_shows hp r (fun _ e he => by rw [List.mem_singleton.1 he]; rfl) 1
        (fun i j => Hy'.count_edge _ _ _ (fanBar l) () (fanHier_hand _ _ _) rfl) () ()
    have v₁ : Hy'.metricV (onePar p₀) (fanBar l) () [⟨(), ((), none)⟩] = 2 := by
      refine (metricV_shows hC' (onePar p₀) hp hs₁).trans ?_
      show dataCount 1 1 {⟨1, 1, Meas.pure 0, 1⟩} = 2
      rw [dataCount_wait, expFactor_zero]
      norm_num
    have e : openI p₀ Unit Unit (fun _ => X) Hy Vbar () s =
        openI p₀ Unit Unit (fun _ => Unit × Option ℕ) Hy' (fanBar l) () [⟨(), ((), none)⟩] :=
      hM.now.samePower Unit Unit (fun _ => X) Hy Vbar hC Unit Unit _ Hy' (fanBar l) hC' () () s _
        (v.trans v₁.symm)
    rw [openI, openI, ite_eq_left ⟨s', hs'⟩, ite_eq_right hn] at e
    have e₃ : levelI 1 (Hy.metricV (onePar p₀) Vbar () s) + 0 =
        levelI 1 (Hy'.metricV (onePar p₀) (fanBar l) () [⟨(), ((), none)⟩]) + 1 := e
    rw [v, v₁] at e₃
    linarith

/-! ### The theorem -/

/-- **Each axiom of the complete list is independent of all the others**: for each of the 31 axioms
of `MetricAxioms` there is a power metric on hierarchies that has the frame (P0), (L0), meets the
other 30 and does not meet the list. The action of a human is needed for `sameData` only.

* `A`, `Ar`: the actions of the players and of the robot
* `[Nonempty A]`, `[Nonempty Ar]`: there are actions
* `p₀`: the yardstick (implicit)
* `hp`: `0 < p₀`
* `a`: the axiom

The result is the existence of a metric that breaks only this axiom, with the function that gives
its `P` and the rule that gives its `L`. -/
theorem exists_onlyBreaks (A Ar : Type) [Nonempty A] [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀)
    (a : MetricClause) :
    ∃ (M : HierMetric A Ar) (Φ : Multiset (ℝ × ℝ) → ℝ) (R : MoveRule ℝ), OnlyBreaks M Φ R p₀ a := by
  cases a with
  | count a =>
    obtain ⟨V, f, g, β, α, B, ζ, h⟩ := exists_countRival (A := A) (Ar := Ar) hp a
    exact ⟨_, _, _, h.onlyBreaks hp⟩
  | across => exact ⟨_, _, _, onlyBreaks_across hp⟩
  | samePower => exact ⟨_, _, _, onlyBreaks_samePower hp⟩
  | bits => exact ⟨_, _, _, onlyBreaks_bits hp⟩
  | noPower => exact ⟨_, _, _, onlyBreaks_noPower hp⟩
  | together b =>
    obtain ⟨Φ, h⟩ := exists_onlyFails_agg b
    exact ⟨_, _, _, onlyBreaks_together hp h⟩
  | long c =>
    obtain ⟨R, h, hR⟩ := exists_onlyBreaks_low c
    exact ⟨_, _, _, onlyBreaks_long hp h hR⟩

end WholeMetric

end SafeAgents
