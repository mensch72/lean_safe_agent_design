import Trial.GoalFree.BetweenOrder
import Trial.GoalFree.RegUnique
import Trial.GoalFree.OptionsMean

/-!
# The two ends of the family between Klyubin's empowerment and power (trial, for review)

`betweenPower β ζ r` takes the mean of order `β` of the numbers of options after a lot that is seen
(`Between.lean`); it grows with `β` (`BetweenOrder.lean`).

* `betweenPower_zero`: for `β → 0` it tends to `regKlyubin ζ r`, the regularised version of
  Klyubin's empowerment, which takes the mean in bits.
* `tendsto_betweenPower_one`: for `β → 1` it tends to `ζ * power ζ r`, which takes the arithmetic
  mean.
* `regKlyubin_le_betweenPower`: so each metric of the family is at least the regularised version.

The proofs use the characterisations of the two ends (`regKlyubin_unique`, `optionsMean_iff`): the
limits exist, since the family is monotone and bounded; the axioms carry over to the limits; so each
limit is a metric of the known form, and the sure outcomes fix its two numbers.

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents

open Pool Filter Topology

namespace GoalFree

variable {β ζ r : ℝ}

/-! ### A bound that does not depend on the order -/

/-- the metric meets the four axioms that individual power and Klyubin's empowerment share.

* `β`: a number (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `r`: the discount rate (implicit)
* `h0`, `h1`, `hζ`, `hr`: `0 < β`; `β < 1`; `1 ≤ ζ`; `0 ≤ r`
* `β` (implicit), with `h0`, `h1`: between 0 and 1
* `ζ` (implicit), with `hζ`: at least 1
* `r` (implicit), with `hr`: at least 0

The result is the list of the four axioms. -/
theorem betweenPower_shared (h0 : 0 < β) (h1 : β < 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    AxiomsShared (betweenPower β ζ r) :=
  have h := betweenPower_axioms h0 h1 hζ hr
  ⟨h.1.unsteered, h.1.morePlans, h.1.oneAfterOther, fun x => 2 ^ (β * x), fun _ _ hxy =>
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (mul_lt_mul_of_pos_left hxy h0), h.2⟩

/-- a lower bound of the metric that does not depend on its order: the value of one sure outcome
with the volume of all outcomes together and a delay `D` that no outcome exceeds.

* `β`, `D`: a number (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `r`: the discount rate (implicit)
* `S`: a situation (implicit)
* `h0`, `h1`, `hζ`, `hr`: `0 < β`; `β < 1`; `1 ≤ ζ`; `0 ≤ r`
* `hS`, `D0`, `hD`: `S.Ok`; `0 ≤ D`; `∀ (y : S.Out), S.delay y ≤ D`
* `β` (implicit), with `h0`, `h1`: between 0 and 1
* `ζ` (implicit), with `hζ`: at least 1
* `r` (implicit), with `hr`: at least 0
* `S` (implicit), with `hS`: a proper situation
* `D` (implicit), with `D0`: not negative, `hD`: no delay is longer

The result is the inequality. -/
theorem le_betweenPower (h0 : 0 < β) (h1 : β < 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) {S : Situation}
    (hS : S.Ok) {D : ℝ} (D0 : 0 ≤ D) (hD : ∀ y, S.delay y ≤ D) :
    -((ζ - 1) * Real.logb 2 (∑ y, S.vol y)) - ζ * r / Real.log 2 * D ≤ betweenPower β ζ r S := by
  obtain ⟨i⟩ := S.menu.ne
  obtain ⟨y0, _⟩ := IsLaw.exists_ne (hS.menu i)
  have hv : 0 < ∑ y, S.vol y := Finset.sum_pos (fun y _ => hS.vol y) ⟨y0, Finset.mem_univ y0⟩
  rw [← betweenPower_sure h0.ne' ζ r hv D]
  refine le_of_simulated (betweenPower_shared h0 h1 hζ hr) hS (ok_sure hv D0) (fun _ _ => 1)
    ⟨fun _ _ => zero_le_one, fun _ => ?_⟩ (fun _ => ?_) (fun y _ _ => hD y)
    fun _ => ⟨i, fun _ => ?_⟩
  · show ∑ _z : Unit, (1 : ℝ) = 1
    simp
  · show ∑ y, S.vol y = ∑ y, S.vol y * 1
    simp only [mul_one]
  · show (1 : ℝ) = ∑ y, S.menu.law i y * 1
    simp only [mul_one, (hS.menu i).2]

/-! ### Two limits of numbers -/

/-- `(2^(β x) − 1) / β` tends to `l ln 2` if `x` tends to `l` for `β → 0`.

* `h`: `Filter.Tendsto x (nhdsWithin 0 (Set.Ioi 0)) (nhds l)`
* `x`: a number for each order (implicit)
* `l`: its limit (implicit), with `h`: it tends to `l`

The result is the limit. -/
theorem tendsto_two_rpow_sub_one_div {x : ℝ → ℝ} {l : ℝ} (h : Tendsto x (𝓝[>] 0) (𝓝 l)) :
    Tendsto (fun β => ((2 : ℝ) ^ (β * x β) - 1) / β) (𝓝[>] 0) (𝓝 (l * Real.log 2)) := by
  have hβ : Tendsto (fun β : ℝ => β) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hz : Tendsto (fun β => Real.log 2 * (β * x β)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hβ.mul h).const_mul (Real.log 2)
  have hc : ContinuousAt (dslope Real.exp 0) 0 :=
    continuousAt_dslope_same.2 Real.differentiable_exp.differentiableAt
  have hs : Tendsto (fun β => dslope Real.exp 0 (Real.log 2 * (β * x β))) (𝓝[>] 0) (𝓝 1) := by
    have h1 := hc.tendsto.comp hz
    rwa [dslope_same, Real.deriv_exp, Real.exp_zero] at h1
  have hm := (h.mul_const (Real.log 2)).mul hs
  rw [mul_one] at hm
  refine hm.congr' (eventually_mem_nhdsWithin.mono fun β (hb : 0 < β) => ?_)
  have e := sub_smul_dslope Real.exp 0 (Real.log 2 * (β * x β))
  rw [sub_zero, Real.exp_zero, smul_eq_mul] at e
  show x β * Real.log 2 * dslope Real.exp 0 (Real.log 2 * (β * x β))
    = ((2 : ℝ) ^ (β * x β) - 1) / β
  rw [Real.rpow_def_of_pos two_pos, ← e]
  field_simp

/-- `2^(β x)` tends to `2^(b l)` if `β` tends to `b` and `x` to `l`.

* `hb`, `h`: `Filter.Tendsto (fun β ↦ β) F (nhds b)`; `Filter.Tendsto x F (nhds l)`
* `F`: the way in which the order moves (implicit)
* `b`: the limit of the order (implicit), with `hb`: the order tends to it
* `x`: a number for each order (implicit)
* `l`: its limit (implicit), with `h`: it tends to `l`

The result is the limit. -/
theorem tendsto_two_rpow_mul {F : Filter ℝ} {b : ℝ} (hb : Tendsto (fun β : ℝ => β) F (𝓝 b))
    {x : ℝ → ℝ} {l : ℝ} (h : Tendsto x F (𝓝 l)) :
    Tendsto (fun β => (2 : ℝ) ^ (β * x β)) F (𝓝 (2 ^ (b * l))) :=
  (Real.continuous_const_rpow two_ne_zero).continuousAt.tendsto.comp (hb.mul h)

/-! ### Order 0 -/

/-- **the regularised version of Klyubin's empowerment is the infimum of the family, and its limit
for the order 0.**

* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `r`: the discount rate (implicit)
* `S`: a situation (implicit)
* `hζ`, `hr`, `hS`: `1 ≤ ζ`; `0 ≤ r`; `S.Ok`
* `ζ` (implicit), with `hζ`: at least 1
* `r` (implicit), with `hr`: at least 0
* `S` (implicit), with `hS`: a proper situation

The result is the limit, and the equation for the infimum over the orders between 0 and 1. -/
theorem betweenPower_zero (hζ : 1 ≤ ζ) (hr : 0 ≤ r) {S : Situation} (hS : S.Ok) :
    Tendsto (fun β => betweenPower β ζ r S) (𝓝[>] 0) (𝓝 (regKlyubin ζ r S)) ∧
      regKlyubin ζ r S = sInf ((fun β => betweenPower β ζ r S) '' Set.Ioo 0 1) := by
  obtain ⟨L, hL⟩ : ∃ L : Situation → ℝ, ∀ S, L S
      = sInf ((fun β => betweenPower β ζ r S) '' Set.Ioo 0 1) := ⟨_, fun _ => rfl⟩
  have lim : ∀ {S : Situation}, S.Ok →
      Tendsto (fun β => betweenPower β ζ r S) (𝓝[>] 0) (𝓝 (L S)) := fun {S} hS => by
    rw [hL]
    refine MonotoneOn.tendsto_nhdsWithin_Ioo_right ⟨1 / 2, by norm_num, by norm_num⟩
      (fun β hβ β' hβ' h => betweenPower_mono hβ.1 h hβ'.2 hζ r hS)
      ⟨-((ζ - 1) * Real.logb 2 (∑ y, S.vol y)) - ζ * r / Real.log 2 * ∑ y, S.delay y, ?_⟩
    rintro _ ⟨β, hβ, rfl⟩
    exact le_betweenPower hβ.1 hβ.2 hζ hr hS (Finset.sum_nonneg fun y _ => hS.delay y) fun y =>
      Finset.single_le_sum (fun y _ => hS.delay y) (Finset.mem_univ y)
  have ev : ∀ᶠ β in 𝓝[>] (0 : ℝ), β ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have hb : Tendsto (fun β : ℝ => β) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have opt : ∀ {S : Situation}, S.Ok →
      Tendsto (fun β => (2 : ℝ) ^ betweenPower β ζ r S) (𝓝[>] 0) (𝓝 (2 ^ L S)) := fun hS =>
    (Real.continuous_const_rpow two_ne_zero).continuousAt.tendsto.comp (lim hS)
  have ax : RegAxioms L := by
    refine ⟨fun S Ω _ κ d hS hκ hs hd => ?_, fun Ω _ v d M L hv hd hM hL h => ?_,
      fun S T hS hT => ?_, fun C _ γ S hγ hγ1 hS => ?_, fun S T hS hT => ?_⟩
    · exact le_of_tendsto_of_tendsto (lim (hS.noise hκ hs hd)) (lim hS) (ev.mono fun β hβ =>
        (betweenPower_axioms hβ.1 hβ.2 hζ hr).1.unsteered S Ω κ d hS hκ hs hd)
    · exact le_of_tendsto_of_tendsto (lim ⟨hM, hv, hd⟩) (lim ⟨hL, hv, hd⟩) (ev.mono fun β hβ =>
        (betweenPower_axioms hβ.1 hβ.2 hζ hr).1.morePlans Ω v d M L hv hd hM hL h)
    · exact tendsto_nhds_unique (lim (hS.andThen hT)) (((lim hS).add (lim hT)).congr'
        (ev.mono fun β hβ =>
          ((betweenPower_axioms hβ.1 hβ.2 hζ hr).1.oneAfterOther S T hS hT).symm))
    · have h1 := tendsto_two_rpow_sub_one_div (lim (ok_lot hγ hγ1 hS))
      have h2 : Tendsto (fun β => ∑ c, γ c * (((2 : ℝ) ^ (β * betweenPower β ζ r (S c)) - 1) / β))
          (𝓝[>] 0) (𝓝 (∑ c, γ c * (L (S c) * Real.log 2))) :=
        tendsto_finsetSum _ fun c _ => (tendsto_two_rpow_sub_one_div (lim (hS c))).const_mul _
      have e := tendsto_nhds_unique h1 (h2.congr' (ev.mono fun β hβ => by
        show _ = ((2 : ℝ) ^ (β * betweenPower β ζ r (lot γ S)) - 1) / β
        rw [(betweenPower_axioms hβ.1 hβ.2 hζ hr).2 C γ S hγ hγ1 hS]
        simp only [mul_div_assoc', ← Finset.sum_div, mul_sub, mul_one, Finset.sum_sub_distrib,
          hγ1]))
      refine mul_right_cancel₀ (Real.log_pos one_lt_two).ne' (e.trans ?_)
      rw [Finset.sum_mul]
      simp only [mul_assoc]
    · exact tendsto_nhds_unique (opt (hS.choice hT)) (((opt hS).add (opt hT)).congr'
        (ev.mono fun β hβ => ((betweenPower_axioms hβ.1 hβ.2 hζ hr).1.optionsAdd S T hS hT).symm))
  obtain ⟨ζ', r', h1', -, e⟩ := regKlyubin_unique ax
  obtain ⟨rfl, rfl⟩ := regKlyubin_numbers (ζ := ζ) (r := r) (ζ' := ζ') (r' := r')
    (one_pos.trans_le hζ).ne' fun a δ ha hδ => by
      rw [← e _ (ok_sure ha hδ), regKlyubin_sure]
      exact (tendsto_nhds_unique (lim (ok_sure ha hδ)) (tendsto_const_nhds.congr' (ev.mono
        fun β hβ => (betweenPower_sure hβ.1.ne' ζ r ha δ).symm))).symm
  rw [← e S hS]
  exact ⟨lim hS, hL S⟩

/-- **each metric of the family is at least the regularised version of Klyubin's empowerment.**

* `β`: a number (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `r`: the discount rate (implicit)
* `S`: a situation (implicit)
* `h0`, `h1`, `hζ`, `hr`: `0 < β`; `β < 1`; `1 ≤ ζ`; `0 ≤ r`
* `hS`: `S.Ok`
* `β` (implicit), with `h0`, `h1`: between 0 and 1
* `ζ` (implicit), with `hζ`: at least 1
* `r` (implicit), with `hr`: at least 0
* `S` (implicit), with `hS`: a proper situation

The result is the inequality. -/
theorem regKlyubin_le_betweenPower (h0 : 0 < β) (h1 : β < 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r)
    {S : Situation} (hS : S.Ok) : regKlyubin ζ r S ≤ betweenPower β ζ r S := by
  rw [(betweenPower_zero hζ hr hS).2]
  refine csInf_le ⟨-((ζ - 1) * Real.logb 2 (∑ y, S.vol y))
    - ζ * r / Real.log 2 * ∑ y, S.delay y, ?_⟩ ⟨β, ⟨h0, h1⟩, rfl⟩
  rintro _ ⟨β', hβ, rfl⟩
  exact le_betweenPower hβ.1 hβ.2 hζ hr hS (Finset.sum_nonneg fun y _ => hS.delay y) fun y =>
    Finset.single_le_sum (fun y _ => hS.delay y) (Finset.mem_univ y)

/-! ### Order 1 -/

/-- **`ζ` times the individual power is the limit of the family for the order 1**, from below.

* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `r`: the discount rate (implicit)
* `S`: a situation (implicit)
* `hζ`, `hr`, `hS`: `1 ≤ ζ`; `0 ≤ r`; `S.Ok`
* `ζ` (implicit), with `hζ`: at least 1
* `r` (implicit), with `hr`: at least 0
* `S` (implicit), with `hS`: a proper situation

The result is the limit. -/
theorem tendsto_betweenPower_one (hζ : 1 ≤ ζ) (hr : 0 ≤ r) {S : Situation} (hS : S.Ok) :
    Tendsto (fun β => betweenPower β ζ r S) (𝓝[<] 1) (𝓝 (ζ * power ζ r S)) := by
  obtain ⟨L, hL⟩ : ∃ L : Situation → ℝ, ∀ S, L S
      = sSup ((fun β => betweenPower β ζ r S) '' Set.Ioo 0 1) := ⟨_, fun _ => rfl⟩
  have lim : ∀ {S : Situation}, S.Ok →
      Tendsto (fun β => betweenPower β ζ r S) (𝓝[<] 1) (𝓝 (L S)) := fun {S} hS => by
    rw [hL]
    refine MonotoneOn.tendsto_nhdsWithin_Ioo_left ⟨1 / 2, by norm_num, by norm_num⟩
      (fun β hβ β' hβ' h => betweenPower_mono hβ.1 h hβ'.2 hζ r hS) ⟨ζ * power ζ r S, ?_⟩
    rintro _ ⟨β, hβ, rfl⟩
    exact betweenPower_le_power hβ.1 hβ.2 hζ r hS
  have ev : ∀ᶠ β in 𝓝[<] (1 : ℝ), β ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
  have hb : Tendsto (fun β : ℝ => β) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have opt : ∀ {S : Situation}, S.Ok →
      Tendsto (fun β => (2 : ℝ) ^ betweenPower β ζ r S) (𝓝[<] 1) (𝓝 (2 ^ L S)) := fun hS =>
    (Real.continuous_const_rpow two_ne_zero).continuousAt.tendsto.comp (lim hS)
  have ax : OptionAxioms L ∧ AxiomSeenLotOptions L := by
    refine ⟨⟨fun S Ω _ κ d hS hκ hs hd => ?_, fun Ω _ v d M L hv hd hM hL h => ?_,
      fun S Ω _ v d hS hv hd => ?_, fun S T hS hT => ?_, fun S T hS hT => ?_⟩,
      fun C _ γ S hγ hγ1 hS => ?_⟩
    · exact le_of_tendsto_of_tendsto (lim (hS.noise hκ hs hd)) (lim hS) (ev.mono fun β hβ =>
        (betweenPower_axioms hβ.1 hβ.2 hζ hr).1.unsteered S Ω κ d hS hκ hs hd)
    · exact le_of_tendsto_of_tendsto (lim ⟨hM, hv, hd⟩) (lim ⟨hL, hv, hd⟩) (ev.mono fun β hβ =>
        (betweenPower_axioms hβ.1 hβ.2 hζ hr).1.morePlans Ω v d M L hv hd hM hL h)
    · exact tendsto_nhds_unique (lim (hS.idle hv hd)) ((lim hS).congr' (ev.mono fun β hβ =>
        ((betweenPower_axioms hβ.1 hβ.2 hζ hr).1.outOfReach S Ω v d hS hv hd).symm))
    · exact tendsto_nhds_unique (lim (hS.andThen hT)) (((lim hS).add (lim hT)).congr'
        (ev.mono fun β hβ =>
          ((betweenPower_axioms hβ.1 hβ.2 hζ hr).1.oneAfterOther S T hS hT).symm))
    · exact tendsto_nhds_unique (opt (hS.choice hT)) (((opt hS).add (opt hT)).congr'
        (ev.mono fun β hβ => ((betweenPower_axioms hβ.1 hβ.2 hζ hr).1.optionsAdd S T hS hT).symm))
    · have h1 := tendsto_two_rpow_mul hb (lim (ok_lot hγ hγ1 hS))
      have h2 : Tendsto (fun β => ∑ c, γ c * (2 : ℝ) ^ (β * betweenPower β ζ r (S c)))
          (𝓝[<] 1) (𝓝 (∑ c, γ c * 2 ^ (1 * L (S c)))) :=
        tendsto_finsetSum _ fun c _ => (tendsto_two_rpow_mul hb (lim (hS c))).const_mul _
      have e := tendsto_nhds_unique h1 (h2.congr' (ev.mono fun β hβ =>
        ((betweenPower_axioms hβ.1 hβ.2 hζ hr).2 C γ S hγ hγ1 hS).symm))
      simpa only [one_mul] using e
  obtain ⟨ζ', r', h1', -, e⟩ := (optionsMean_iff L).1 ax
  have z' : 0 < ζ' := one_pos.trans_le h1'
  obtain ⟨rfl, rfl⟩ := regKlyubin_numbers (ζ := ζ) (r := r) (ζ' := ζ') (r' := r')
    (one_pos.trans_le hζ).ne' fun a δ ha hδ => by
      have e1 := e _ (ok_sure ha hδ)
      rw [power_sure z' r' ha δ] at e1
      have e2 := tendsto_nhds_unique (lim (ok_sure ha hδ)) (tendsto_const_nhds.congr' (ev.mono
        fun β hβ => (betweenPower_sure hβ.1.ne' ζ r ha δ).symm))
      rw [regKlyubin_sure, regKlyubin_sure, ← e2, e1]
      field_simp
      ring
  rw [← e S hS]
  exact lim hS

end GoalFree

end SafeAgents
