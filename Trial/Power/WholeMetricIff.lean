import Trial.Power.WholeMetric

/-!
# Trial: the axioms characterise the complete weighted metric (plan task 3.12)

For the definitions of `Trial/Power/WholeMetric.lean`: a power metric on hierarchies of models gives
the count `V_h` and the power `I_h` of each player, the power `P` of all players now, and long-term
power `L`.

* **`metricAxioms_iff`**: a power metric meets the axioms if and only if there are numbers `ζ > 0`,
  `ω_H ≥ 0`, `ξ > 0`, `η > 0`, `ω_r > 0` such that on every hierarchy of the class its four values
  are those of the published note: `V = metricV`, `I = metricI`, `P = metricP`, and `L` is the
  solution of the note's equation with the weight `1 − e^(−ω_r d)` of a stay.
* **`metricAxiomsUnit_iff`**: with (L5′) for (L5) the weight of a stay is `κ (1 − e^(−ω_r d))` with
  one more free number `κ > 0`, the unit of `L`.
* **`noteMetric_axiomsUnit`** and `metricLUnit_note`: the metric of the note, with its weight
  `(1 − e^(−ω_r d))/ω_r` of a stay, is the case `κ = 1/ω_r`.

So state weights, action weights, the numbers of humans, random waits, the discounts of the humans
and of the robot, and hierarchies of any depth are in one statement. The axioms leave the numbers
`ζ`, `ω_H`, `ξ`, `η`, `ω_r` (and `κ`) free. The weights of the states and actions, the numbers of
humans and the yardstick `p₀` are given with the models.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open WholeAgg WholeLow

namespace WholeMetric

variable {A Ar : Type}

/-! ### The count at small lists of waypoints -/

/-- one more waypoint adds its term.

* `ζ`, `ω`: the exponent and the discount rate
* `e`: the waypoint
* `n`: the others

The result is the equation for `dataCount`. -/
theorem dataCount_cons (ζ ω : ℝ) (e : WayDatum) (n : Multiset WayDatum) :
    dataCount ζ ω (e ::ₘ n) =
      termReal ζ (e.act * e.vol) (Meas.expect e.law (expFactor ω)) * e.later + dataCount ζ ω n := by
  rw [dataCount, dataCount, Multiset.map_cons, Multiset.sum_cons]
  ring

/-- without a waypoint the count is 1.

* `ζ`, `ω`: the exponent and the discount rate

The result is `dataCount ζ ω 0 = 1`. -/
theorem dataCount_zero (ζ ω : ℝ) : dataCount ζ ω 0 = 1 := by
  rw [dataCount, Multiset.map_zero, Multiset.sum_zero, add_zero]

/-- a gate that opens at once with the probability `c` has the capability `c`.

* `ω`: the discount rate
* `c`: the probability

The result is the expectation of the discount. -/
theorem expect_gate (ω c : ℝ) : Meas.expect (c • (Meas.pure 0 : Meas ℝ ℝ)) (expFactor ω) = c := by
  rw [Meas.expect_smul, Meas.expect_pure, expFactor, mul_zero, neg_zero, Real.exp_zero, smul_eq_mul,
    mul_one]

/-- the count with one waypoint of volume 1, a gate.

* `ζ`, `ω`: the exponent and the discount rate
* `c`: the probability
* `x`: the count after the gate

The result is `dataCount ζ ω {⟨1, 1, c • Meas.pure 0, x⟩} = c ^ ζ * x + 1`. -/
theorem dataCount_gate (ζ ω c x : ℝ) :
    dataCount ζ ω {⟨1, 1, c • Meas.pure 0, x⟩} = c ^ ζ * x + 1 := by
  rw [← Multiset.cons_zero, dataCount_cons, dataCount_zero]
  show termReal ζ (1 * 1) (Meas.expect (c • Meas.pure (0 : ℝ)) (expFactor ω)) * x + 1 = _
  rw [expect_gate, termReal, mul_one, Real.one_rpow, one_mul]

/-- the count with one waypoint of volume 1 that is reached for sure after the wait `d`.

* `ζ`, `ω`: the exponent and the discount rate
* `d`: the wait
* `x`: the count after it

The result is the equation for `dataCount`. -/
theorem dataCount_wait (ζ ω d x : ℝ) :
    dataCount ζ ω {⟨1, 1, Meas.pure d, x⟩} = expFactor ω d ^ ζ * x + 1 := by
  rw [← Multiset.cons_zero, dataCount_cons, dataCount_zero]
  show termReal ζ (1 * 1) (Meas.expect (Meas.pure d) (expFactor ω)) * x + 1 = _
  rw [Meas.expect_pure, termReal, mul_one, Real.one_rpow, one_mul]

/-- a sure step is a gate that opens with the probability 1.

* `x`: the count after it

The result is an equation of waypoints. -/
theorem sureStep_eq (x : ℝ) :
    (⟨1, 1, Meas.pure 0, x⟩ : WayDatum) = ⟨1, 1, (1 : ℝ) • Meas.pure 0, x⟩ := by
  rw [one_smul]

/-- the count of the note at a situation that shows given waypoints.

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `H`, `ι`, `St`, `Hy`, `Vbar`: as in `MetricClass` (implicit)
* `hC`: the hierarchy is sound
* `m`: the parameters
* `hp`: the yardstick is positive
* `h`, `s`, `D`: the player, the situation and the waypoints (implicit)
* `hs`: the situation shows them

The result is `Hy.metricV m Vbar h s = dataCount m.ζ m.ωH D`. -/
theorem metricV_shows {H ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ ℝ H A Ar ι St}
    {Vbar : H → Sit ι St → ℝ} (hC : MetricClass ι St Hy Vbar) (m : MetricPar) (hp : 0 < m.p₀)
    {h : H} {s : Sit ι St} {D : Multiset WayDatum}
    (hs : Hy.Shows m.p₀ (Hy.metricV m Vbar h) h s D) :
    Hy.metricV m Vbar h s = dataCount m.ζ m.ωH D :=
  (Hierarchy.metricV_eq_dataCount hC.countClass m hp h hs.settled hs.inside).trans (by rw [hs.data])

/-- **Small hierarchies show every family of lists of waypoints**, with the counts of the note.

* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `H`: the players
* `m`: the parameters
* `hp`: the yardstick is positive
* `J`: the names of the lists (implicit)
* `l`: the lists
* `hl`: the waypoints are good data, and their actions have the weight 1

The result is a hierarchy of one model in the class with a situation for each list. -/
theorem exists_fan_note [Nonempty Ar] (H : Type) (m : MetricPar) (hp : 0 < m.p₀) {J : Type}
    (l : J → Multiset WayDatum) (hl : ∀ i, ∀ e ∈ l i, e.Fits fun _ : A => 1) :
    ∃ (X : Type) (Hy : Hierarchy ℝ ℝ H A Ar Unit fun _ => X)
      (Vbar : H → Sit Unit (fun _ => X) → ℝ) (s : J → Sit Unit fun _ => X),
      MetricClass Unit (fun _ => X) Hy Vbar ∧ ∀ h i,
        Hy.Shows m.p₀ (Hy.metricV m Vbar h) h (s i) (l i) ∧
          Hy.metricV m Vbar h (s i) = dataCount m.ζ m.ωH (l i) := by
  obtain ⟨r⟩ := ‹Nonempty Ar›
  obtain ⟨X, Hy, Vbar, s, hC, _, hs⟩ := exists_fan (H := H) metricClass_rich hp r
    (ψ := fun _ : A => 1) (fun _ => one_pos) l hl one_pos
  refine ⟨X, Hy, Vbar, s, hC, fun h i => ?_⟩
  have h1 := hs h (Hy.metricV m Vbar h) (fun s h0 h1 => Hy.count_edge _ _ _ Vbar h h0 h1) i
  exact ⟨h1, metricV_shows hC m hp h1⟩

/-! ### One pair of parameters for all types of players -/

/-- **The exponent and the discount rate do not depend on who plays.** If the count of a metric is
the note's for two types of players, with parameters `m` and `m'`, and it does not matter who else
plays, then `ζ` and `ω_H` are the same.

* `[Fintype H]`, `[Fintype H']`, `[Nonempty H]`, `[Nonempty H']`: `H` is finite; `H'` is finite; `H`
  is not empty; `H'` is not empty
* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `M`, `p₀`: the metric and the yardstick (implicit)
* `hacross`: it does not matter who else plays
* `H`, `H'`: the two types of players
* `m`, `m'`: the parameters (implicit)
* `hp`, `h0`, `h0'`: the yardstick is `p₀ > 0` in both
* `hζ`, `hζ'`: the exponents are positive
* `hV`, `hV'`: the counts are the note's

The result is the equality of the two pairs of numbers. -/
theorem par_eq [Nonempty Ar] {M : HierMetric A Ar} {p₀ : ℝ} (hacross : AxiomSameAcross M p₀)
    (H H' : Type) [Fintype H] [Fintype H'] [Nonempty H] [Nonempty H'] {m m' : MetricPar}
    (hp : 0 < p₀) (h0 : m.p₀ = p₀) (h0' : m'.p₀ = p₀) (hζ : 0 < m.ζ)
    (hV : ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Vbar : H → Sit ι St → ℝ),
      MetricClass ι St Hy Vbar → M.V H ι St Hy Vbar = Hy.metricV m Vbar)
    (hV' : ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H' A Ar ι St)
      (Vbar : H' → Sit ι St → ℝ),
      MetricClass ι St Hy Vbar → M.V H' ι St Hy Vbar = Hy.metricV m' Vbar) :
    m.ζ = m'.ζ ∧ m.ωH = m'.ωH := by
  let l : Bool → Multiset WayDatum := fun b =>
    bif b then {⟨1, 1, (1 / 2 : ℝ) • Meas.pure 0, 1⟩} else {⟨1, 1, Meas.pure 1, 1⟩}
  have hl : ∀ i, ∀ e ∈ l i, e.Fits fun _ : A => 1 := by
    rintro (_ | _) e he
    · rw [Multiset.mem_singleton.1 he]
      exact ⟨Or.inl rfl, one_pos, WholeCount.isWaitLaw_pure zero_le_one, le_rfl⟩
    · rw [Multiset.mem_singleton.1 he]
      exact ⟨Or.inl rfl, one_pos, WholeCount.isWaitLaw_sure le_rfl (by norm_num) (by norm_num),
        le_rfl⟩
  obtain ⟨X, Hy, Vbar, s, hC, hs⟩ := exists_fan_note (Ar := Ar) H m (h0 ▸ hp) l hl
  obtain ⟨X', Hy', Vbar', s', hC', hs'⟩ := exists_fan_note (Ar := Ar) H' m' (h0' ▸ hp) l hl
  obtain ⟨h⟩ := ‹Nonempty H›
  obtain ⟨h'⟩ := ‹Nonempty H'›
  have key : ∀ b, dataCount m.ζ m.ωH (l b) = dataCount m'.ζ m'.ωH (l b) := fun b => by
    have e := hacross H _ _ Hy Vbar hC H' _ _ Hy' Vbar' hC' h h' (s b) (s' b) (l b)
    rw [hV _ _ Hy Vbar hC, hV' _ _ Hy' Vbar' hC'] at e
    rw [← (hs h b).2, ← (hs' h' b).2]
    refine e ?_ ?_
    · rw [← h0]; exact (hs h b).1
    · rw [← h0']; exact (hs' h' b).1
  have k1 : ((1 / 2 : ℝ)) ^ m.ζ = (1 / 2 : ℝ) ^ m'.ζ := by
    have e := key true
    simp only [l, Bool.cond_true, dataCount_gate, mul_one] at e
    linarith
  have hζe : m.ζ = m'.ζ := by
    have e := congrArg Real.log k1
    rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at e
    exact mul_right_cancel₀ (Real.log_neg (by norm_num) (by norm_num)).ne e
  refine ⟨hζe, ?_⟩
  have e := key false
  simp only [l, Bool.cond_false, dataCount_wait, mul_one, expFactor] at e
  have e2 : Real.exp (-m.ωH) ^ m.ζ = Real.exp (-m'.ωH) ^ m.ζ := by
    rw [← hζe] at e
    linarith
  rw [← Real.exp_mul, ← Real.exp_mul] at e2
  have e3 := mul_right_cancel₀ hζ.ne' (Real.exp_injective e2)
  linarith

/-! ### The power of one player -/

/-- **The bit and the zero give the logarithm**: if the count of a metric is the note's, and the
power of a player meets the three axioms, then `I_h = (1/ζ) log₂ V_h`.

* `[Fintype H]`: `H` is finite
* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `M`, `m`: the metric and the parameters (implicit)
* `hp`, `hζ`: the yardstick and the exponent are positive
* `h1`, `h2`, `h3`: the axioms on the power of one player
* `hV`: the count is the note's
* `H`, `ι`, `St`, `Hy`, `Vbar`, `hC`: a hierarchy of the class (implicit, up to `hC`)
* `h`, `s`: the player and the situation

The result is the equation at `s`. -/
theorem power_eq [Nonempty Ar] {M : HierMetric A Ar} {m : MetricPar} (hp : 0 < m.p₀)
    (hζ : 0 < m.ζ) (h1 : AxiomSamePower M) (h2 : AxiomBits M m.p₀) (h3 : AxiomNoPower M m.p₀)
    (hV : ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
      (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Vbar : H → Sit ι St → ℝ), MetricClass ι St Hy Vbar →
        M.V H ι St Hy Vbar = Hy.metricV m Vbar)
    {H : Type} [Fintype H] {ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ ℝ H A Ar ι St}
    {Vbar : H → Sit ι St → ℝ} (hC : MetricClass ι St Hy Vbar) (h : H) (s : Sit ι St) :
    M.I H ι St Hy Vbar h s = Hy.metricI m Vbar h s := by
  have : Nonempty H := ⟨h⟩
  obtain ⟨x, hxe⟩ : ∃ x, Hy.metricV m Vbar h s = x := ⟨_, rfl⟩
  have hx : 1 ≤ x :=
    hxe ▸ Hierarchy.one_le_metricV hC.timed.lawful hC.timed.sound hp.le hC.one_le h s
  have hx0 : 0 < x := one_pos.trans_le hx
  -- a gate whose count is `x`
  obtain ⟨y, hy1, hyx⟩ : ∃ y : ℝ, 1 ≤ y ∧ x - 1 ≤ y := ⟨max 1 (x - 1), le_max_left _ _,
    le_max_right _ _⟩
  have hy0 : 0 < y := one_pos.trans_le hy1
  have hr0 : 0 ≤ (x - 1) / y := div_nonneg (by linarith) hy0.le
  have hr1 : (x - 1) / y ≤ 1 := (div_le_one hy0).2 hyx
  have hc1 : (((x - 1) / y) ^ (1 / m.ζ)) ^ m.ζ * y + 1 = x := by
    rw [← Real.rpow_mul hr0, one_div, inv_mul_cancel₀ hζ.ne', Real.rpow_one,
      div_mul_cancel₀ _ hy0.ne']
    ring
  -- a gate to `x` that counts as much as a sure step to the end of the play
  have hc2 : (x ^ (-(1 / m.ζ))) ^ m.ζ * x + 1 = 1 + 1 := by
    rw [← Real.rpow_mul hx0.le, neg_mul, one_div, inv_mul_cancel₀ hζ.ne', Real.rpow_neg_one,
      inv_mul_cancel₀ hx0.ne']
  have hc20 : 0 < x ^ (-(1 / m.ζ)) := Real.rpow_pos_of_pos hx0 _
  have hc21 : x ^ (-(1 / m.ζ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.2 (one_div_pos.2 hζ).le)
  let l : Bool × Bool → Multiset WayDatum := fun
    | (true, true) => 0
    | (true, false) => {⟨1, 1, ((x - 1) / y) ^ (1 / m.ζ) • Meas.pure 0, y⟩}
    | (false, true) => {⟨1, 1, x ^ (-(1 / m.ζ)) • Meas.pure 0, x⟩}
    | (false, false) => {⟨1, 1, Meas.pure 0, 1⟩}
  have hl : ∀ i, ∀ e ∈ l i, e.Fits fun _ : A => 1 := by
    rintro ⟨_ | _, _ | _⟩ e he
    · rw [Multiset.mem_singleton.1 he]
      exact ⟨Or.inl rfl, one_pos, WholeCount.isWaitLaw_pure le_rfl, le_rfl⟩
    · rw [Multiset.mem_singleton.1 he]
      exact ⟨Or.inl rfl, one_pos, WholeCount.isWaitLaw_sure le_rfl hc20.le hc21, hx⟩
    · rw [Multiset.mem_singleton.1 he]
      exact ⟨Or.inl rfl, one_pos, WholeCount.isWaitLaw_sure le_rfl (Real.rpow_nonneg hr0 _)
        (Real.rpow_le_one hr0 hr1 (one_div_pos.2 hζ).le), hy1⟩
    · exact absurd he (Multiset.notMem_zero e)
  obtain ⟨X, Hy', Vbar', t, hC', ht⟩ := exists_fan_note (Ar := Ar) Unit m hp l hl
  have e0 := ht () (true, true)
  have e1 := ht () (true, false)
  have e2 := ht () (false, true)
  have e3 := ht () (false, false)
  have v0 : Hy'.metricV m Vbar' () (t (true, true)) = 1 := e0.2.trans (dataCount_zero _ _)
  have v1 : Hy'.metricV m Vbar' () (t (true, false)) = x :=
    (e1.2.trans (dataCount_gate _ _ _ _)).trans hc1
  have v2 : Hy'.metricV m Vbar' () (t (false, true)) = 1 + 1 :=
    (e2.2.trans (dataCount_gate _ _ _ _)).trans hc2
  have v3 : Hy'.metricV m Vbar' () (t (false, false)) = 1 + 1 := by
    refine e3.2.trans ?_
    show dataCount _ _ {⟨1, 1, Meas.pure 0, 1⟩} = _
    rw [sureStep_eq, dataCount_gate, Real.one_rpow, one_mul]
  have hVu := hV Unit _ _ Hy' Vbar' hC'
  -- the power at the end of the play is 0
  have p0 := h3 Unit _ _ Hy' Vbar' hC' () (t (true, true))
  rw [hVu] at p0
  replace p0 := p0 e0.1
  -- the bits
  have pb := h2 Unit _ _ Hy' Vbar' hC' () ⟨1, 1, 0, 1⟩ 0 _ (t (true, false)) (t (true, true))
    (t (false, true)) (t (false, false)) hc20 hc21
  rw [hVu, v0, v1] at pb
  have p1 := pb e2.1 e3.1 (v2.trans v3.symm)
  rw [p0, Real.logb_rpow_eq_mul_logb_of_pos hx0] at p1
  -- equal counts
  have ps := h1 H _ _ Hy Vbar hC Unit _ _ Hy' Vbar' hC' h () s (t (true, false))
  rw [hVu, hV H _ _ Hy Vbar hC, v1, hxe] at ps
  rw [ps rfl, Hierarchy.metricI, levelI, hxe]
  linarith

/-- the note's power of one player meets the axiom of the bit.

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `H`, `ι`, `St`, `Hy`, `Vbar`, `hC`: a hierarchy of the class (implicit, up to `hC`)
* `m`: the parameters
* `hp`, `hζ`: the yardstick and the exponent are positive
* `h`: the player
* `k`, `n`: the waypoint and the others
* `c`, `hc`: the probability of the gate, positive
* `s`, `s'`, `s₁`, `s₂`: the situations
* `g₁`, `g₂`: the first shows the gate to `s`, the second the sure step to `s′`
* `e`: the counts at `s₁` and `s₂` are the same

The result is `I(s′) = I(s) + log₂ c`. -/
theorem note_bits {H ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ ℝ H A Ar ι St}
    {Vbar : H → Sit ι St → ℝ} (hC : MetricClass ι St Hy Vbar) (m : MetricPar) (hp : 0 < m.p₀)
    (hζ : 0 < m.ζ) (h : H) (k : WayDatum) (n : Multiset WayDatum) {c : ℝ} (hc : 0 < c)
    (s s' s₁ s₂ : Sit ι St)
    (g₁ : Hy.Shows m.p₀ (Hy.metricV m Vbar h) h s₁
      ({ k with law := c • Meas.pure 0, later := Hy.metricV m Vbar h s } ::ₘ n))
    (g₂ : Hy.Shows m.p₀ (Hy.metricV m Vbar h) h s₂
      ({ k with law := Meas.pure 0, later := Hy.metricV m Vbar h s' } ::ₘ n))
    (e : Hy.metricV m Vbar h s₁ = Hy.metricV m Vbar h s₂) :
    Hy.metricI m Vbar h s' = Hy.metricI m Vbar h s + Real.logb 2 c := by
  have hk := Hierarchy.of_mem_wayData hC.countClass hp g₁.settled g₁.inside
    (g₁.data ▸ Multiset.mem_cons_self _ _)
  have hw : 0 < (k.act * k.vol) ^ (1 - m.ζ) := Real.rpow_pos_of_pos (mul_pos hk.1 hk.2.1) _
  have hv : 0 < Hy.metricV m Vbar h s := one_pos.trans_le
    (Hierarchy.one_le_metricV hC.timed.lawful hC.timed.sound hp.le hC.one_le h s)
  rw [metricV_shows hC m hp g₁, metricV_shows hC m hp g₂, dataCount_cons, dataCount_cons] at e
  have e1 := add_right_cancel e
  rw [expect_gate, ← one_smul ℝ (Meas.pure (0 : ℝ)), expect_gate, termReal, termReal, Real.one_rpow,
    mul_assoc, mul_assoc, one_mul] at e1
  have e2 : Hy.metricV m Vbar h s' = c ^ m.ζ * Hy.metricV m Vbar h s :=
    (mul_left_cancel₀ hw.ne' e1).symm
  rw [Hierarchy.metricI, Hierarchy.metricI, e2, levelI_factor hζ.ne' hc hv]

/-! ### Long-term power -/

/-- **A function that follows the rule of the note is the solution of its equation**, with a
constant `c` added to the present power, that is, with the unit `κ = 2^(−η c)`.

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `H`, `ι`, `St`, `Hy`: as in `Hierarchy` (implicit)
* `hT`: the hierarchy is timed
* `η`, `ω`, `c`: the exponent, the rate and the constant (implicit)
* `hη`, `hω`: exponent and rate are positive
* `pow`, `Lbar`, `v`: the present power, the values at the edge, and the function (implicit)
* `he`: at the edge it has the given values
* `hs`: elsewhere it follows the rule
* `s`: the situation

The result is the formula for `v s`. -/
theorem long_eq {H ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ ℝ H A Ar ι St} (hT : Hy.Timed)
    {η ω c : ℝ} (hη : 0 < η) (hω : 0 < ω) {pow Lbar v : Sit ι St → ℝ}
    (he : ∀ s, Hy.IsEdge s → v s = Lbar s)
    (hs : ∀ s, ¬ Hy.IsEdge s → v s = lowRule η (expFactor ω) (pow s + c) (Hy.nextData v s))
    (s : Sit ι St) :
    v s = levelL η (Hy.lowCount (fun s => lowOf η (pow s))
      (fun d => lowOf η c * (1 - expFactor ω d)) (expFactor ω) (fun s => lowOf η (Lbar s)) s) := by
  have hr : HasRule (ruleLong (lowRule η (expFactor ω)) : HierLong ℝ H A Ar)
      (lowRule η (expFactor ω)) :=
    hasRule_ruleLong le_rfl _
  have ev : v = (ruleLong (lowRule η (expFactor ω)) : HierLong ℝ H A Ar) ι St Hy
      (fun s => pow s + c) Lbar :=
    eq_of_rule le_rfl _ hT _ Lbar he hs (hr.edge ι St Hy hT _ Lbar) (hr.step ι St Hy hT _ Lbar)
  have hd : IsDisc (expFactor ω) := isDisc_exp hω
  rw [← levelL_lowOf hη.ne' (v s), ev, hr.lowOf_eq hη.ne' hd hT]
  have e : (fun s => lowOf η (pow s + c)) = fun s => lowOf η c * lowOf η (pow s) :=
    funext fun s => by rw [lowOf_add, mul_comm]
  rw [e, lowCount_low_mul hT le_rfl _ (by rw [hd.zero, sub_self]) hd.zero]

/-- **The note's long-term power follows its rule**: at the edge it has the given values, and
elsewhere it is the rule at the present power plus the level L of the unit `κ`.

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `[Fintype H]`: `H` is finite
* `H`, `ι`, `St`, `Hy`: as in `Hierarchy` (implicit)
* `hT`: the hierarchy is timed
* `m`: the parameters
* `hη`, `hω`: exponent and rate are positive
* `κ`, `hκ`: the unit, positive
* `Vbar`, `Lbar`: the values at the edge

The result is the two statements. -/
theorem metricLUnit_rule {H ι : Type} {St : ι → Type} [Fintype H] {Hy : Hierarchy ℝ ℝ H A Ar ι St}
    (hT : Hy.Timed) (m : MetricPar) (hη : 0 < m.η) (hω : 0 < m.ωr) {κ : ℝ} (hκ : 0 < κ)
    (Vbar : H → Sit ι St → ℝ) (Lbar : Sit ι St → ℝ) :
    (∀ s, Hy.IsEdge s → Hy.metricLUnit m κ Vbar Lbar s = Lbar s) ∧
      ∀ s, ¬ Hy.IsEdge s → Hy.metricLUnit m κ Vbar Lbar s =
        lowRule m.η (expFactor m.ωr) (Hy.metricP m Vbar s + levelL m.η κ)
          (Hy.nextData (Hy.metricLUnit m κ Vbar Lbar) s) := by
  have hr : HasRule (ruleLong (lowRule m.η (expFactor m.ωr)) : HierLong ℝ H A Ar)
      (lowRule m.η (expFactor m.ωr)) := hasRule_ruleLong le_rfl _
  have ev : Hy.metricLUnit m κ Vbar Lbar =
      (ruleLong (lowRule m.η (expFactor m.ωr)) : HierLong ℝ H A Ar) ι St Hy
        (fun s => Hy.metricP m Vbar s + levelL m.η κ) Lbar := funext fun s => by
    rw [long_eq hT hη hω (c := levelL m.η κ) (pow := Hy.metricP m Vbar)
      (hr.edge ι St Hy hT _ Lbar) (hr.step ι St Hy hT _ Lbar) s, lowOf_levelL hη.ne' hκ]
    rfl
  rw [ev]
  exact ⟨hr.edge ι St Hy hT _ Lbar, hr.step ι St Hy hT _ Lbar⟩

/-- **The rule of the note with a constant added to the present power** meets the axioms with a free
unit.

* `η`, `ω`: exponent and rate (implicit)
* `hη`, `hω`: they are positive
* `c`: the constant

The result is `LowAxiomsUnit`. -/
theorem shiftedRule_axioms {η ω : ℝ} (hη : 0 < η) (hω : 0 < ω) (c : ℝ) :
    LowAxiomsUnit fun (p : ℝ) (lam : Meas ℝ (ℝ × ℝ)) => lowRule η (expFactor ω) (p + c) lam :=
  (lowAxiomsUnit_iff_shift _).2 ⟨c, (lowAxioms_iff_real _).2 ⟨η, ω, hη, hω, fun p lam _ => by
    rw [sub_add_cancel]; rfl⟩⟩

/-! ### From the axioms to the values -/

/-- **The axioms on power now give the note's `V`, `I` and `P`.**

* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `M`, `p₀`: the metric and the yardstick (implicit)
* `hp`: `0 < p₀`
* `h`: the axioms

The result is three numbers `ζ > 0`, `ω_H ≥ 0`, `ξ > 0` such that for all parameters with these
numbers the values are the note's. -/
theorem now_values [Nonempty Ar] {M : HierMetric A Ar} {p₀ : ℝ} (hp : 0 < p₀)
    (h : NowAxioms M p₀) : ∃ ζ ωH ξ : ℝ, 0 < ζ ∧ 0 ≤ ωH ∧ 0 < ξ ∧
      ∀ m : MetricPar, m.p₀ = p₀ → m.ζ = ζ → m.ωH = ωH → m.ξ = ξ →
        ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
          (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Vbar : H → Sit ι St → ℝ), MetricClass ι St Hy Vbar →
            M.V H ι St Hy Vbar = Hy.metricV m Vbar ∧ M.I H ι St Hy Vbar = Hy.metricI m Vbar ∧
              M.P H ι St Hy Vbar = Hy.metricP m Vbar := by
  obtain ⟨m₀, hζ, hω, hp₀, hV₀⟩ := (countAxioms_iff metricClass_rich hp (M.V Unit)).1 (h.count Unit)
  obtain ⟨Φ, hΦ, hP⟩ := h.together
  obtain ⟨ξ, hξ, eΦ⟩ := (aggAxioms_iff Φ).1 hΦ
  refine ⟨m₀.ζ, m₀.ωH, ξ, hζ, hω, hξ, fun m e1 e2 e3 e4 => ?_⟩
  have hpm : 0 < m.p₀ := by rw [e1]; exact hp
  have hζm : 0 < m.ζ := by rw [e2]; exact hζ
  have hV : ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
      (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Vbar : H → Sit ι St → ℝ), MetricClass ι St Hy Vbar →
        M.V H ι St Hy Vbar = Hy.metricV m Vbar := by
    intro H _ _ ι St Hy Vbar hC
    obtain ⟨m₁, hζ₁, _, hp₁, hV₁⟩ := (countAxioms_iff metricClass_rich hp (M.V H)).1 (h.count H)
    obtain ⟨k1, k2⟩ := par_eq h.across H Unit hp hp₁ hp₀ hζ₁ hV₁ hV₀
    rw [hV₁ ι St Hy Vbar hC]
    funext h'
    rw [Hierarchy.metricV, Hierarchy.metricV, k1, k2, hp₁, e1, e2, e3]
  have hI : ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
      (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Vbar : H → Sit ι St → ℝ), MetricClass ι St Hy Vbar →
        M.I H ι St Hy Vbar = Hy.metricI m Vbar := fun H _ _ ι St Hy Vbar hC =>
    funext fun h' => funext fun s => power_eq hpm hζm h.samePower (by rw [e1]; exact h.bits)
      (by rw [e1]; exact h.noPower) hV hC h' s
  intro H _ _ ι St Hy Vbar hC
  refine ⟨hV H ι St Hy Vbar hC, hI H ι St Hy Vbar hC, funext fun s => ?_⟩
  rw [hP H ι St Hy Vbar hC s, hI H ι St Hy Vbar hC, eΦ _ (isProfile_profileAt
    hC.timed.sound.humans_pos fun h' => Hierarchy.metricI_nonneg hC.timed.lawful hC.timed.sound
      hpm.le hζm hC.one_le h' s), aggOf_profileAt, Hierarchy.metricP, e4]

/-- **The axioms on long-term power give the note's `L`** at the note's `P`, for a rule that meets
(L1) to (L6) after a constant `c` is taken off the present power.

* `A`, `Ar`: the actions (implicit)
* `M`: the metric (implicit)
* `R`: the rule for one move (implicit)
* `c`: the constant (implicit)
* `hR`: the axioms on the rule
* `hL`: the long-term power of the metric follows the rule

The result is two numbers `η > 0` and `ω_r > 0` such that for all parameters with these numbers `L`
is the note's, with the unit `κ = 2^(−η c)`, wherever `P` is the note's. -/
theorem long_values {M : HierMetric A Ar} {R : MoveRule ℝ} {c : ℝ}
    (hR : LowAxioms fun p lam => R (p - c) lam)
    (hL : ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
      (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Vbar : H → Sit ι St → ℝ), MetricClass ι St Hy Vbar →
      ∀ Lbar : Sit ι St → ℝ,
        (∀ s, Hy.IsEdge s → M.L H ι St Hy Vbar Lbar s = Lbar s) ∧
        ∀ s, ¬ Hy.IsEdge s → M.L H ι St Hy Vbar Lbar s =
          R (M.P H ι St Hy Vbar s) (Hy.nextData (M.L H ι St Hy Vbar Lbar) s)) :
    ∃ η ωr : ℝ, 0 < η ∧ 0 < ωr ∧ ∀ m : MetricPar, m.η = η → m.ωr = ωr →
      ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
        (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Vbar : H → Sit ι St → ℝ), MetricClass ι St Hy Vbar →
          M.P H ι St Hy Vbar = Hy.metricP m Vbar →
            ∀ Lbar, M.L H ι St Hy Vbar Lbar = Hy.metricLUnit m (lowOf η c) Vbar Lbar := by
  obtain ⟨η, ω, hη, hω, e⟩ := (lowAxioms_iff_real _).1 hR
  refine ⟨η, ω, hη, hω, fun m e1 e2 H _ _ ι St Hy Vbar hC hP Lbar => funext fun s => ?_⟩
  obtain ⟨he, hs⟩ := hL H ι St Hy Vbar hC Lbar
  have hstep : ∀ s, ¬ Hy.IsEdge s → M.L H ι St Hy Vbar Lbar s =
      lowRule η (expFactor ω) (M.P H ι St Hy Vbar s + c)
        (Hy.nextData (M.L H ι St Hy Vbar Lbar) s) := fun s hse => by
    have e3 := e (M.P H ι St Hy Vbar s + c) _
      (hC.timed.isMoveLaw_nextData le_rfl (M.L H ι St Hy Vbar Lbar) hse)
    rw [add_sub_cancel_right] at e3
    exact (hs s hse).trans e3
  rw [long_eq hC.timed hη hω he hstep s, hP, Hierarchy.metricLUnit, e1, e2]
  subst e1
  rfl

/-! ### From the values to the axioms -/

/-- **The note's `V`, `I` and `P` meet the axioms on power now.**

* `A`, `Ar`: the actions (implicit)
* `M`, `m`: the metric and the parameters (implicit)
* `hp`, `hζ`, `hω`, `hξ`: the yardstick and the exponents are positive, the rate is not negative
* `hM`: the values of the metric are the note's

The result is `NowAxioms`. -/
theorem now_of_values {M : HierMetric A Ar} {m : MetricPar} (hp : 0 < m.p₀) (hζ : 0 < m.ζ)
    (hω : 0 ≤ m.ωH) (hξ : 0 < m.ξ)
    (hM : ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
      (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Vbar : H → Sit ι St → ℝ), MetricClass ι St Hy Vbar →
        M.V H ι St Hy Vbar = Hy.metricV m Vbar ∧ M.I H ι St Hy Vbar = Hy.metricI m Vbar ∧
          M.P H ι St Hy Vbar = Hy.metricP m Vbar) : NowAxioms M m.p₀ where
  count H _ _ := (countAxioms_iff metricClass_rich hp (M.V H)).2
    ⟨m, hζ, hω, rfl, fun ι St Hy Vbar hC => (hM H ι St Hy Vbar hC).1⟩
  across H _ ι St Hy Vbar hC H' _ ι' St' Hy' Vbar' hC' h h' s s' D g g' := by
    have : Nonempty H := ⟨h⟩
    have : Nonempty H' := ⟨h'⟩
    rw [(hM H ι St Hy Vbar hC).1] at g ⊢
    rw [(hM H' ι' St' Hy' Vbar' hC').1] at g' ⊢
    rw [metricV_shows hC m hp g, metricV_shows hC' m hp g']
  samePower H _ ι St Hy Vbar hC H' _ ι' St' Hy' Vbar' hC' h h' s s' e := by
    have : Nonempty H := ⟨h⟩
    have : Nonempty H' := ⟨h'⟩
    rw [(hM H ι St Hy Vbar hC).1, (hM H' ι' St' Hy' Vbar' hC').1] at e
    rw [(hM H ι St Hy Vbar hC).2.1, (hM H' ι' St' Hy' Vbar' hC').2.1, Hierarchy.metricI,
      Hierarchy.metricI, e]
  bits H _ ι St Hy Vbar hC h k n c s s' s₁ s₂ hc _ g₁ g₂ e := by
    have : Nonempty H := ⟨h⟩
    rw [(hM H ι St Hy Vbar hC).1] at g₁ g₂ e
    rw [(hM H ι St Hy Vbar hC).2.1]
    exact note_bits hC m hp hζ h k n hc s s' s₁ s₂ g₁ g₂ e
  noPower H _ ι St Hy Vbar hC h s g := by
    have : Nonempty H := ⟨h⟩
    rw [(hM H ι St Hy Vbar hC).1] at g
    rw [(hM H ι St Hy Vbar hC).2.1, Hierarchy.metricI, metricV_shows hC m hp g, dataCount_zero,
      levelI, Real.logb_one, mul_zero]
  together := ⟨aggOf m.ξ, (aggAxioms_iff _).2 ⟨m.ξ, hξ, fun _ _ => rfl⟩,
    fun H _ _ ι St Hy Vbar hC s => by
      rw [(hM H ι St Hy Vbar hC).2.2, (hM H ι St Hy Vbar hC).2.1, aggOf_profileAt]
      rfl⟩

/-- **The note's `L` follows the rule of the note**, for a metric with the note's `P` and `L`.

* `A`, `Ar`: the actions (implicit)
* `M`, `m`, `κ`: the metric, the parameters and the unit (implicit)
* `hη`, `hω`, `hκ`: they are positive
* `Low`: a list of axioms on rules (implicit)
* `hLow`: the rule of the note, at the present power plus the level L of `κ`, meets it
* `hM`: the values of the metric are the note's

The result is `AxiomsLong M Low`. -/
theorem long_of_values {M : HierMetric A Ar} {m : MetricPar} {κ : ℝ} (hη : 0 < m.η)
    (hω : 0 < m.ωr) (hκ : 0 < κ) {Low : MoveRule ℝ → Prop}
    (hLow : Low fun p lam => lowRule m.η (expFactor m.ωr) (p + levelL m.η κ) lam)
    (hM : ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
      (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Vbar : H → Sit ι St → ℝ), MetricClass ι St Hy Vbar →
        M.P H ι St Hy Vbar = Hy.metricP m Vbar ∧
          ∀ Lbar, M.L H ι St Hy Vbar Lbar = Hy.metricLUnit m κ Vbar Lbar) :
    AxiomsLong M Low := by
  refine ⟨_, hLow, fun H _ _ ι St Hy Vbar hC Lbar => ?_⟩
  rw [(hM H ι St Hy Vbar hC).1, (hM H ι St Hy Vbar hC).2 Lbar]
  exact metricLUnit_rule hC.timed m hη hω hκ Vbar Lbar

/-! ### The theorems -/

/-- **One list of axioms characterises the complete weighted metric** (main theorem). A power metric
on hierarchies of models meets the axioms if and only if there are numbers `ζ > 0`, `ω_H ≥ 0`,
`ξ > 0`, `η > 0`, `ω_r > 0` such that, on every hierarchy of the class, for every finite type of
players,

* `V_h(s) = 1 + ∑ v^(1−ζ) κ(μ)^ζ V_h(s′)` over the waypoints of the player `h` at `s`, where `v` is
  the weight of the action times the weight of the state in units of `p₀`, and `κ(μ)` is the
  discounted probability to reach the waypoint when aiming at it (`Hierarchy.metricV`),
* `I_h(s) = (1/ζ) log₂ V_h(s)` (`Hierarchy.metricI`),
* `P(s) = −(1/ξ) log₂ ∑_h ω_h 2^(−ξ I_h(s))` (`Hierarchy.metricP`),
* `L(s) = −(1/η) log₂ V(s)` with `V(s) = E[(1 − e^(−ω_r D)) 2^(−η P(s)) + e^(−ω_r D) V(s′)]`
  (`Hierarchy.metricLUnit` with the unit 1).

* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick, the weight of volume 1 (implicit)
* `hp`: `0 < p₀`
* `M`: the metric

The result is the equivalence. -/
theorem metricAxioms_iff [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) (M : HierMetric A Ar) :
    MetricAxioms M p₀ ↔ ∃ m : MetricPar, m.p₀ = p₀ ∧ 0 < m.ζ ∧ 0 ≤ m.ωH ∧ 0 < m.ξ ∧ 0 < m.η ∧
      0 < m.ωr ∧ ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
        (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Vbar : H → Sit ι St → ℝ), MetricClass ι St Hy Vbar →
          M.V H ι St Hy Vbar = Hy.metricV m Vbar ∧ M.I H ι St Hy Vbar = Hy.metricI m Vbar ∧
            M.P H ι St Hy Vbar = Hy.metricP m Vbar ∧
              ∀ Lbar, M.L H ι St Hy Vbar Lbar = Hy.metricLUnit m 1 Vbar Lbar := by
  constructor
  · rintro ⟨h, R, hR, hL⟩
    obtain ⟨ζ, ωH, ξ, hζ, hω, hξ, hN⟩ := now_values hp h
    obtain ⟨η, ωr, hη, hωr, hLv⟩ := long_values (c := 0)
      (by simpa only [sub_zero] using hR) hL
    refine ⟨⟨ζ, ξ, η, 1, p₀, ωH, ωr⟩, rfl, hζ, hω, hξ, hη, hωr, fun H _ _ ι St Hy Vbar hC => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hN ⟨ζ, ξ, η, 1, p₀, ωH, ωr⟩ rfl rfl rfl rfl H ι St Hy Vbar hC
    refine ⟨h1, h2, h3, fun Lbar => ?_⟩
    rw [hLv ⟨ζ, ξ, η, 1, p₀, ωH, ωr⟩ rfl rfl H ι St Hy Vbar hC h3 Lbar, lowOf_zero]
  · rintro ⟨m, rfl, hζ, hω, hξ, hη, hωr, hM⟩
    refine ⟨now_of_values hp hζ hω hξ fun H _ _ ι St Hy Vbar hC =>
      ⟨(hM H ι St Hy Vbar hC).1, (hM H ι St Hy Vbar hC).2.1, (hM H ι St Hy Vbar hC).2.2.1⟩,
      long_of_values hη hωr one_pos ?_ fun H _ _ ι St Hy Vbar hC =>
        ⟨(hM H ι St Hy Vbar hC).2.2.1, (hM H ι St Hy Vbar hC).2.2.2⟩⟩
    refine (lowAxioms_iff_real _).2 ⟨m.η, m.ωr, hη, hωr, fun p lam _ => ?_⟩
    rw [levelL, Real.logb_one, mul_zero, add_zero]
    rfl

/-- **The same with a free unit of long-term power.** With (L5′) in place of (L5), a power metric
meets the axioms if and only if its values are those of `metricAxioms_iff`, but with the weight
`κ (1 − e^(−ω_r D))` of a stay for one more number `κ > 0`.

* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick, the weight of volume 1 (implicit)
* `hp`: `0 < p₀`
* `M`: the metric

The result is the equivalence. -/
theorem metricAxiomsUnit_iff [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) (M : HierMetric A Ar) :
    MetricAxiomsUnit M p₀ ↔ ∃ (m : MetricPar) (κ : ℝ), m.p₀ = p₀ ∧ 0 < m.ζ ∧ 0 ≤ m.ωH ∧ 0 < m.ξ ∧
      0 < m.η ∧ 0 < m.ωr ∧ 0 < κ ∧ ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type)
        (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Vbar : H → Sit ι St → ℝ),
          MetricClass ι St Hy Vbar →
            M.V H ι St Hy Vbar = Hy.metricV m Vbar ∧ M.I H ι St Hy Vbar = Hy.metricI m Vbar ∧
              M.P H ι St Hy Vbar = Hy.metricP m Vbar ∧
                ∀ Lbar, M.L H ι St Hy Vbar Lbar = Hy.metricLUnit m κ Vbar Lbar := by
  constructor
  · rintro ⟨h, R, hR, hL⟩
    obtain ⟨ζ, ωH, ξ, hζ, hω, hξ, hN⟩ := now_values hp h
    obtain ⟨c, hc⟩ := (lowAxiomsUnit_iff_shift R).1 hR
    obtain ⟨η, ωr, hη, hωr, hLv⟩ := long_values hc hL
    refine ⟨⟨ζ, ξ, η, 1, p₀, ωH, ωr⟩, lowOf η c, rfl, hζ, hω, hξ, hη, hωr, lowOf_pos η c,
      fun H _ _ ι St Hy Vbar hC => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hN ⟨ζ, ξ, η, 1, p₀, ωH, ωr⟩ rfl rfl rfl rfl H ι St Hy Vbar hC
    exact ⟨h1, h2, h3, hLv ⟨ζ, ξ, η, 1, p₀, ωH, ωr⟩ rfl rfl H ι St Hy Vbar hC h3⟩
  · rintro ⟨m, κ, rfl, hζ, hω, hξ, hη, hωr, hκ, hM⟩
    exact ⟨now_of_values hp hζ hω hξ fun H _ _ ι St Hy Vbar hC =>
      ⟨(hM H ι St Hy Vbar hC).1, (hM H ι St Hy Vbar hC).2.1, (hM H ι St Hy Vbar hC).2.2.1⟩,
      long_of_values hη hωr hκ (shiftedRule_axioms hη hωr _) fun H _ _ ι St Hy Vbar hC =>
        ⟨(hM H ι St Hy Vbar hC).2.2.1, (hM H ι St Hy Vbar hC).2.2.2⟩⟩

/-! ### The metric of the published note -/

/-- **The note's `metricL` is the case `κ = 1/ω_r`**, with the powerlessness `2^(−η L̄)` at the
edge.

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `H`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Fintype H]`: finitely many players
* `Hy`: the hierarchy
* `m`: the parameters
* `Vbar`, `Lbar`: the values at the edge
* `s`: the situation

The result is the equation. -/
theorem metricLUnit_note {H ι : Type} {St : ι → Type} [Fintype H] (Hy : Hierarchy ℝ ℝ H A Ar ι St)
    (m : MetricPar) (Vbar : H → Sit ι St → ℝ) (Lbar : Sit ι St → ℝ) (s : Sit ι St) :
    Hy.metricLUnit m (1 / m.ωr) Vbar Lbar s =
      Hy.metricL m Vbar (fun s => lowOf m.η (Lbar s)) s := by
  have e : (fun d => 1 / m.ωr * (1 - expFactor m.ωr d)) = stayExp m.ωr := funext fun d => by
    rw [stayExp]
    ring
  rw [Hierarchy.metricLUnit, e]
  rfl

/-- **The metric of the published note meets the axioms with a free unit**, for all numbers `ζ > 0`,
`ω_H ≥ 0`, `ξ > 0`, `η > 0`, `ω_r > 0`, with the unit `κ = 1/ω_r`.

* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `m`: the parameters
* `hp`, `hζ`, `hω`, `hξ`, `hη`, `hωr`: their signs

The result is `MetricAxiomsUnit`. -/
theorem noteMetric_axiomsUnit [Nonempty Ar] (m : MetricPar) (hp : 0 < m.p₀) (hζ : 0 < m.ζ)
    (hω : 0 ≤ m.ωH) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hωr : 0 < m.ωr) :
    MetricAxiomsUnit (noteMetric m (1 / m.ωr) : HierMetric A Ar) m.p₀ :=
  (metricAxiomsUnit_iff hp _).2 ⟨m, 1 / m.ωr, rfl, hζ, hω, hξ, hη, hωr, one_div_pos.2 hωr,
    fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩⟩

/-- **With the unit 1 it meets the axioms with the steady state**, (L5).

* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `m`: the parameters
* `hp`, `hζ`, `hω`, `hξ`, `hη`, `hωr`: their signs

The result is `MetricAxioms`. -/
theorem noteMetric_axioms [Nonempty Ar] (m : MetricPar) (hp : 0 < m.p₀) (hζ : 0 < m.ζ)
    (hω : 0 ≤ m.ωH) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hωr : 0 < m.ωr) :
    MetricAxioms (noteMetric m 1 : HierMetric A Ar) m.p₀ :=
  (metricAxioms_iff hp _).2 ⟨m, rfl, hζ, hω, hξ, hη, hωr,
    fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩⟩

end WholeMetric

end SafeAgents
