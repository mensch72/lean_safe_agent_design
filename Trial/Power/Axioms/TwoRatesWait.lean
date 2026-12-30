import Trial.Power.Axioms.TwoRates
import SafeAgents.Power.CompoundMetric
import SafeAgents.Power.CompoundSingle

/-!
# Two rates: the mere wait in the metric of the main theorem

`notes/two-rates.md`, Section 2, in the metric of `SafeAgents/Power/CompoundMetric.lean`: one
person of weight 1, no choice, `K` stays of the length `d`, and one continuation at the edge.

* **`waitModel K d`**: the `WayModel` of the mere wait on the states `0, 1, …, K`, where `x` is
  the number of stays that are over; `K` is the edge. One robot action, one human action, no
  choice, one waypoint `x + 1` with duration `d` and weight 1.
* **`waitHier K d`**: `Hierarchy.single` of it, a hierarchy of one model with one person of
  weight 1.
* **`waitHier_count`**: the count `V` of the metric at state `x` is `waitCount a V0 (K − x)` with
  `a = expFactor ωH d ^ ζ`, where `V0` is the continuation count at the edge; so
  `V x = 1 + a V (x + 1)`.
* **`waitHier_lowCount`**: the powerlessness count `V_L` of the metric at state `x` is
  `tw d * ∑_{t < K − x} g^t * low (x + t) + g^(K − x) * VLbar K` with `g = discR d`; so
  `VL x = tw d * low x + g * VL (x + 1)`.
* **`waitHier_metricV`**, **`waitHier_metricVL`**: the same for the metric of the main theorem
  (`metricV`, `metricVL`), with `p₀ = 1`, one person of weight 1 and `stayExp ω_r d = (1 − g)/ω_r`.
* **`sum_range_mul_pow_inv`**: `∑_{t < K} g^t f(K − t) = g^K ∑_{t < K} g^(−t−1) f(t + 1)`.
* **`waitHier_metricVL_sub`**, **`waitHier_metricVL_sub_const`**: the difference of `V_L` at the
  start of the wait for two continuations is `g^K` times `promiseSum (1/ω_r) g (η/ζ) V₁ V₂ K`
  plus the difference of the continuation powerlessness.
* **`waitHier_promise_not_pays`**: for `a < g` the loss of a promise during the wait is at most
  `(1/ω_r)(1 − g) θ Δ a/(g − a)`; if the later loss is above it, the promise never pays.
* **`waitHier_promise_pays_eventually`**: for `g ≤ a < 1` every promise with `Vy0 > Vx0` pays
  from some length `K₀` of the wait on, however large the later loss.
* **`expFactor_rpow_lt_expFactor_iff`**, **`expFactor_le_expFactor_rpow_iff`**: `a < g` is
  `ω_r < ζ ω_H` and `g ≤ a` is `ζ ω_H ≤ ω_r`.
* **`waitHier_promise_not_pays_rates`**, **`waitHier_promise_pays_eventually_rates`**: the same two
  criteria written with the rates, the second with `ω_H > 0`.
* **`waitHier_axiomA_witness`**: if `ω_r < ζ ω_H`, some promise never pays, however long the wait
  before it is.
* **`waitHier_axiomA_witness_L`**: and in terms of the long-term power `L`, this promise never
  makes `L` larger than without it.
* **`waitHier_metricL_lt_of_metricVL_lt`**, **`waitHier_metricL_le_of_metricVL_le`**: a promise that
  lowers `V_L` at the start of the wait raises the long-term power `L` there (for positive
  continuation powerlessness); not lowering it does not raise `L`.
* **`waitHier_metricVL_pos`**: the powerlessness count at the start of the wait is positive when
  the continuation powerlessness at the edge is.
* **`waitWeight_succ_left`**, **`g_pow_geomTail_eq`**: `waitWeight a g (K+1) = g * waitWeight a g K
  + a^(K+1)`, and `g^K geomTail (a/g) K = waitWeight a g K − g^K` for `g ≠ 0`.
* **`waitHier_metricVL_sub_le`**, **`waitHier_metricVL_sub_ge`**: the value of an asset released at
  the edge (raising the continuation count by `δ ≥ 0`) is at most
  `(1/ω_r)(1 − g) θ δ (waitWeight a g K − g^K)` and at least a fixed multiple of it.
* **`waitHier_metricVL_sub_nonneg`**: the value of an asset at the edge is not negative.
* **`waitHier_asset_value_tendsto_zero`**: if `g ≤ a < 1` and `a R < 1`, the value of an asset of
  amount `ε R^K` released at the edge tends to 0 with `K`.
* **`waitWeight_le_of_le`**, **`waitWeight_tendsto_zero`**: `waitWeight a g K → 0` when `a < 1`
  and `g < 1`.
* **`waitHier_asset_value_tendsto_zero_fixed`**: for `a < 1` and fixed `δ ≥ 0`, the value of an
  asset released at the edge tends to 0 with `K`.
* **`waitWeight_sub_pow_le`**: for `0 < a < g`, `waitWeight a g K − g^K ≤ a/(g − a) g^K`.
* **`waitHier_asset_value_tendsto_zero_lt`**: for `a < g` and `R g < 1`, the value of an asset of
  amount `ε R^K` released at the edge tends to 0.
* **`waitModel_wayTerm_gen`**, **`waitHier_count_gen`**, **`waitHier_metricV_gen`**: for a general
  unit of volume `p₀ > 0` the count of the mere wait is
  `waitCount (p₀^(ζ−1) * expFactor ωH d ^ ζ) V0 (K − x)`.
* **`waitHier_metricVL_eq_lowCount_gen`**, **`waitHier_metricVL_gen`**: and the powerlessness
  count `V_L` has the same closed form with that `a`.
* **`waitHier_metricVL_sub_gen`**, **`waitHier_metricVL_sub_const_gen`**: the difference of `V_L`
  for two continuations, for a general unit of volume `p₀ > 0`.
* **`waitHier_promise_not_pays_gen`**, **`waitHier_promise_pays_eventually_gen`**: the two
  promise criteria for a general unit of volume `p₀ > 0` and
  `a = p₀^(ζ−1) * expFactor ωH d ^ ζ`.
* **`waitHier_metricVL_pos_gen`**, **`waitHier_metricL_lt_of_metricVL_lt_gen`**,
  **`waitHier_metricL_le_of_metricVL_le_gen`**: positivity of `V_L` at the start of the wait and the
  two comparisons of `L`, for a general unit of volume `p₀ > 0`.
* **`waitHier_metricVL_sub_le_gen`**, **`waitHier_metricVL_sub_ge_gen`**,
  **`waitHier_metricVL_sub_nonneg_gen`**: the bounds for the value of an asset at the edge and
  its nonnegativity, for a general unit of volume `p₀ > 0`.
* **`waitHier_asset_value_tendsto_zero_gen`**, **`waitHier_asset_value_tendsto_zero_fixed_gen`**,
  **`waitHier_asset_value_tendsto_zero_lt_gen`**: the three vanishing results for the value of an
  asset at the edge, for a general unit of volume `p₀ > 0`.
* **`waitHier_axiomA_witness_gen`**, **`waitHier_axiomA_witness_L_gen`**: the witness of Axiom A,
  and its form in terms of `L`, for a general unit of volume `p₀ > 0`.
* **`waitB_rate_below`**: when `ω_r < ζ ω_H`, no growth rate `r < ω_r` breaks Axiom B:
  at `R = e^(r d)` the product `R^K w(K)` tends to 0.
* **`waitHier_axiomB_bound`**: Axiom B on the mere wait for `g ≤ a < 1`: for `R` with `a R < 1`
  and large `K`, releasing `ε R^K` after `K` stays lowers `V_L` at the start by at most what a
  release at once (adding `ε` to the count at the start only) lowers it, for all `0 ≤ ε ≤ 1`.
* **`waitHier_once_pos`**: for `ε > 0` a release at once lowers `V_L` at the start by a positive
  amount.
* **`waitHier_axiomB_strict`**: for `g ≤ a < 1`, `a R < 1` and `0 < ε ≤ 1`, a release of
  `ε R^K` after `K` stays is, for all large `K`, strictly worse for `V_L` than a release at once.
* **`waitHier_axiomB_bound_gen`**, **`waitHier_axiomB_strict_gen`**: the same two forms for a
  general unit of volume `p₀ > 0`.
* **`waitHier_metricVL_sub_const_sum`**: the value of an asset at the edge is `stayExp ω_r d`
  times `∑_{t < K} g^(K − (t + 1)) (V(t + 1)^(−θ) − V′(t + 1)^(−θ))`.
* **`waitHier_axiomB_fails`**: Axiom B fails on the mere wait when `ω_r < ζ ω_H`: at the growth
  rate `R = e^((ζ ω_H + ω_r) d / 2)` (so `a R < 1`), for every `K₀` there are `K ≥ K₀` and
  `0 < ε ≤ 1` such that a release of `ε R^K` after `K` stays lowers `V_L` at the start strictly
  more than a release at once.
* **`waitHier_metricVL_sub_const_sum_gen`**, **`waitHier_axiomB_fails_gen`**: the same two
  results for a general unit of volume `p₀ > 0` (Axiom B fails if
  `p₀^(ζ − 1) expFactor ω_H d ^ ζ < expFactor ω_r d`).
-/

namespace SafeAgents

namespace TwoRates

open Finset Filter

open Classical in
/-- **The model of a mere wait**: the states are `0, 1, …`, where `x` is the number of stays
that are over; the states `x ≥ K` are terminal. No one chooses: the only waypoint of the wait at
`x < K` is `(none, x + 1)`, of duration `d` and weight 1.

* `K`: the number of stays
* `d`: the duration of one stay

The result is a `WayModel` over ℝ with one person, one human action and one robot action. -/
noncomputable def waitModel (K : ℕ) (d : ℝ) : WayModel ℝ ℝ Unit Unit Unit ℕ where
  terminal x := decide (K ≤ x)
  stateW _ := 1
  actW _ _ := 1
  ways _ x := if x < K then {((none : Option Unit), x + 1)} else ∅
  aimLaw _ _ _ := Meas.pure d
  moveLaw x := Meas.pure (d, if x < K then x + 1 else x)
  robotMenu _ := {()}
  moveLawOf x _ := Meas.pure (d, if x < K then x + 1 else x)
  rank x := K - x

/-- the waypoint of the wait at `x < K` is `(none, x + 1)`. -/
theorem waitModel_ways (K : ℕ) (d : ℝ) (x : ℕ) (hx : ¬ K ≤ x) :
    (waitModel K d).ways () x = {((none : Option Unit), x + 1)} := by
  have hlt : x < K := not_le.mp hx
  simp [waitModel, hlt]

/-- the waypoint of the wait at `K ≤ x` is none. -/
theorem waitModel_ways_empty (K : ℕ) (d : ℝ) (x : ℕ) (hx : K ≤ x) :
    (waitModel K d).ways () x = ∅ := by
  have hlt : ¬ x < K := not_lt.mpr hx
  simp [waitModel, hlt]

/-- the terminal states of the wait are those from `K` on. -/
theorem waitModel_terminal (K : ℕ) (d : ℝ) (x : ℕ) (hx : K ≤ x) :
    (waitModel K d).terminal x = true := by
  simp [waitModel, hx]

/-- the states below `K` are not terminal. -/
theorem waitModel_terminal_ne (K : ℕ) (d : ℝ) (x : ℕ) (hx : ¬ K ≤ x) :
    (waitModel K d).terminal x = false := by
  have hlt : x < K := not_le.mp hx
  simp [waitModel, hlt]

/-- the move of the wait at `x < K` is the pure law of `(d, x + 1)`. -/
theorem waitModel_moveLaw (K : ℕ) (d : ℝ) (x : ℕ) (hx : ¬ K ≤ x) :
    (waitModel K d).moveLaw x = Meas.pure (d, x + 1) := by
  have hlt : x < K := not_le.mp hx
  simp [waitModel, hlt]

/-- **The rank law of the mere wait**: every stay lowers `K − x`. -/
theorem waitModel_rankLaw (K : ℕ) (d : ℝ) : (waitModel K d).RankLaw := by
  intro x hx h y hy
  have hx' : ¬ K ≤ x := by simpa [waitModel] using hx
  have hways := waitModel_ways K d x hx'
  rw [hways, Finset.mem_singleton] at hy
  subst hy
  simp only [waitModel]
  omega

/-- the moves of the mere wait under `π⁰_H` lower the rank. -/
theorem waitModel_flow (K : ℕ) (d : ℝ) :
    ∀ x, (waitModel K d).terminal x = false →
      ∀ m ∈ ((waitModel K d).moveLaw x).support, (waitModel K d).rank m.2 < (waitModel K d).rank x := by
  intro x hx m hm
  have hx' : ¬ K ≤ x := by simpa [waitModel] using hx
  rw [waitModel_moveLaw K d x hx'] at hm
  have hm' : m = (d, x + 1) := by
    simpa [Meas.pure] using Finsupp.support_single_subset hm
  subst hm'
  have hlt : x < K := not_le.mp hx'
  simp only [waitModel]
  omega

/-- **The data of the mere wait are sound.** -/
theorem waitModel_sound (K : ℕ) (d : ℝ) : (waitModel K d).Sound where
  stateW_pos _ := zero_lt_one
  actW_pos _ _ := zero_lt_one
  aim_sub _ _ _ := ⟨(Meas.isProb_pure _).1, (Meas.isProb_pure (K := ℝ) _).2.le⟩
  move_prob _ _ := Meas.isProb_pure _
  menu_nonempty _ _ := ⟨(), Finset.mem_singleton_self _⟩
  moveOf_prob _ _ _ _ := Meas.isProb_pure _

/-- **The hierarchy of a mere wait**: one model, one person of weight 1. -/
noncomputable def waitHier (K : ℕ) (d : ℝ) :
    Hierarchy ℝ ℝ Unit Unit Unit Unit (fun _ => ℕ) :=
  Hierarchy.single (waitModel K d) (fun _ => 1)

theorem waitHier_lawful (K : ℕ) (d : ℝ) : (waitHier K d).Lawful :=
  Hierarchy.single_lawful (waitModel_rankLaw K d) (fun _ => 1)

theorem waitHier_sound (K : ℕ) (d : ℝ) : (waitHier K d).Sound :=
  Hierarchy.single_sound (waitModel_sound K d) (fun _ => zero_lt_one)

theorem waitHier_flowLaw (K : ℕ) (d : ℝ) : (waitHier K d).FlowLaw :=
  Hierarchy.single_flowLaw (waitModel_flow K d) (fun _ => 1)


/-! ### The count of the mere wait -/

/-- the term of the single waypoint of the mere wait is `a = expFactor ωH d ^ ζ`. -/
theorem waitModel_wayTerm (K : ℕ) (d : ℝ) (ζ ωH : ℝ) (x : ℕ) :
    (waitModel K d).wayTerm (termReal ζ) 1 (expFactor ωH) () x ((none : Option Unit), x + 1) =
      expFactor ωH d ^ ζ := by
  have h1 : (waitModel K d).wayW () ((none : Option Unit), x + 1) / 1 = 1 := by
    simp [WayModel.wayW, waitModel]
  have h2 : (waitModel K d).aimQ (expFactor ωH) () x ((none : Option Unit), x + 1) =
      expFactor ωH d := by
    show Meas.expect (Meas.pure d) (expFactor ωH) = expFactor ωH d
    exact Meas.expect_pure _ _
  rw [WayModel.wayTerm, h1, h2, termReal, Real.one_rpow, one_mul]

/-- the count of the mere wait at the edge is the continuation count. -/
theorem waitHier_count_edge (K : ℕ) (d : ℝ) (ζ ωH : ℝ)
    (Vbar : Unit → Sit Unit (fun _ => ℕ) → ℝ) :
    (waitHier K d).count (termReal ζ) 1 (expFactor ωH) Vbar () [⟨(), K⟩] = Vbar () [⟨(), K⟩] := by
  refine (waitHier K d).count_edge (termReal ζ) 1 (expFactor ωH) Vbar () ?_ ?_
  · exact Hierarchy.single_hand_one (waitModel K d) (fun _ => 1) ⟨(), K⟩
  · show (waitModel K d).terminal K = true
    exact waitModel_terminal K d K (le_refl K)

/-- the step of the count of the mere wait: `V x = 1 + a V (x + 1)` below the edge. -/
theorem waitHier_count_step (K : ℕ) (d : ℝ) (ζ ωH : ℝ)
    (Vbar : Unit → Sit Unit (fun _ => ℕ) → ℝ) (x : ℕ) (hx : x < K) :
    (waitHier K d).count (termReal ζ) 1 (expFactor ωH) Vbar () [⟨(), x⟩] =
      1 + expFactor ωH d ^ ζ *
        (waitHier K d).count (termReal ζ) 1 (expFactor ωH) Vbar () [⟨(), x + 1⟩] := by
  have hh : (waitHier K d).hand [⟨(), x⟩] = none :=
    Hierarchy.single_hand_one (waitModel K d) (fun _ => 1) ⟨(), x⟩
  have ht : ((waitHier K d).model ()).terminal x = false := waitModel_terminal_ne K d x (by omega)
  rw [(waitHier K d).count_move (waitHier_lawful K d).hand (waitHier_lawful K d).way
    (termReal ζ) 1 (expFactor ωH) Vbar () hh ht]
  simp only [waitHier, Hierarchy.single]
  rw [waitModel_ways K d x (by omega), Finset.sum_singleton, waitModel_wayTerm]

/-- **The count `V` of a mere wait**: `V x = waitCount a V0 (K − x)` with `a = expFactor ωH d ^ ζ`
and `V0` the continuation count at the edge. -/
theorem waitHier_count_aux (K : ℕ) (d : ℝ) (ζ ωH : ℝ)
    (Vbar : Unit → Sit Unit (fun _ => ℕ) → ℝ) :
    ∀ j x : ℕ, x + j = K →
      (waitHier K d).count (termReal ζ) 1 (expFactor ωH) Vbar () [⟨(), x⟩] =
        waitCount (expFactor ωH d ^ ζ) (Vbar () [⟨(), K⟩]) j := by
  intro j
  induction j with
  | zero =>
    intro x hx
    have hxK : x = K := by omega
    rw [hxK]
    simpa [waitCount] using waitHier_count_edge K d ζ ωH Vbar
  | succ j ih =>
    intro x hx
    have hlt : x < K := by omega
    rw [waitHier_count_step K d ζ ωH Vbar x hlt]
    rw [ih (x + 1) (by omega), waitCount_succ]

theorem waitHier_count (K : ℕ) (d : ℝ) (ζ ωH : ℝ)
    (Vbar : Unit → Sit Unit (fun _ => ℕ) → ℝ) (x : ℕ) (hx : x ≤ K) :
    (waitHier K d).count (termReal ζ) 1 (expFactor ωH) Vbar () [⟨(), x⟩] =
      waitCount (expFactor ωH d ^ ζ) (Vbar () [⟨(), K⟩]) (K - x) :=
  waitHier_count_aux K d ζ ωH Vbar (K - x) x (by omega)


/-! ### The powerlessness count of the mere wait -/

/-- the powerlessness count of the mere wait at the edge is the continuation powerlessness. -/
theorem waitHier_lowCount_edge (K : ℕ) (d : ℝ) (low : Sit Unit (fun _ => ℕ) → ℝ)
    (tw discR : ℝ → ℝ) (VLbar : Sit Unit (fun _ => ℕ) → ℝ) :
    (waitHier K d).lowCount low tw discR VLbar [⟨(), K⟩] = VLbar [⟨(), K⟩] := by
  refine (waitHier K d).lowCount_edge low tw discR VLbar ?_ ?_
  · exact Hierarchy.single_hand_one (waitModel K d) (fun _ => 1) ⟨(), K⟩
  · show (waitModel K d).terminal K = true
    exact waitModel_terminal K d K (le_refl K)

/-- the step of the powerlessness count of the mere wait:
`V_L x = tw d * low x + discR d * V_L (x + 1)` below the edge. -/
theorem waitHier_lowCount_step (K : ℕ) (d : ℝ) (low : Sit Unit (fun _ => ℕ) → ℝ)
    (tw discR : ℝ → ℝ) (VLbar : Sit Unit (fun _ => ℕ) → ℝ) (x : ℕ) (hx : x < K) :
    (waitHier K d).lowCount low tw discR VLbar [⟨(), x⟩] =
      low [⟨(), x⟩] * tw d + discR d * (waitHier K d).lowCount low tw discR VLbar [⟨(), x + 1⟩] := by
  have hh : (waitHier K d).hand [⟨(), x⟩] = none :=
    Hierarchy.single_hand_one (waitModel K d) (fun _ => 1) ⟨(), x⟩
  have ht : ((waitHier K d).model ()).terminal x = false := waitModel_terminal_ne K d x (by omega)
  rw [(waitHier K d).lowCount_move (waitHier_lawful K d).hand (waitHier_flowLaw K d)
    low tw discR VLbar hh ht]
  simp only [waitHier, Hierarchy.single]
  rw [waitModel_moveLaw K d x (by omega), Meas.expect_pure]

/-- **The powerlessness count of a mere wait**: `V_L x = tw d * ∑_{t < K − x} g^t * low (x + t)
+ g^(K − x) * VLbar K` with `g = discR d`. -/
theorem waitHier_lowCount_aux (K : ℕ) (d : ℝ) (low : Sit Unit (fun _ => ℕ) → ℝ)
    (tw discR : ℝ → ℝ) (VLbar : Sit Unit (fun _ => ℕ) → ℝ) :
    ∀ j x : ℕ, x + j = K →
      (waitHier K d).lowCount low tw discR VLbar [⟨(), x⟩] =
        tw d * (∑ t ∈ Finset.range j, (discR d) ^ t * low [⟨(), x + t⟩]) +
          (discR d) ^ j * VLbar [⟨(), K⟩] := by
  intro j
  induction j with
  | zero =>
    intro x hx
    have hxK : x = K := by omega
    rw [hxK]
    simp [waitHier_lowCount_edge K d low tw discR VLbar]
  | succ j ih =>
    intro x hx
    have hlt : x < K := by omega
    rw [waitHier_lowCount_step K d low tw discR VLbar x hlt]
    rw [ih (x + 1) (by omega)]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul]
    have hS : discR d *
        (∑ t ∈ Finset.range j, (discR d) ^ t * low [⟨(), x + 1 + t⟩]) =
        ∑ t ∈ Finset.range j, (discR d) ^ (t + 1) * low [⟨(), x + (t + 1)⟩] := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [pow_succ]
      have hidx : x + 1 + t = x + (t + 1) := by omega
      rw [hidx]
      ring
    have hgoal : low [⟨(), x⟩] * tw d + discR d *
        (tw d * (∑ t ∈ Finset.range j, (discR d) ^ t * low [⟨(), x + 1 + t⟩]) +
          (discR d) ^ j * VLbar [⟨(), K⟩]) =
        tw d * ((∑ t ∈ Finset.range j, (discR d) ^ (t + 1) * low [⟨(), x + (t + 1)⟩]) +
            low [⟨(), x⟩]) +
          (discR d) ^ (j + 1) * VLbar [⟨(), K⟩] := by
      rw [pow_succ, ← hS]
      ring
    exact hgoal

/-- **The powerlessness count `V_L` of a mere wait** at state `x ≤ K`. -/
theorem waitHier_lowCount (K : ℕ) (d : ℝ) (low : Sit Unit (fun _ => ℕ) → ℝ)
    (tw discR : ℝ → ℝ) (VLbar : Sit Unit (fun _ => ℕ) → ℝ) (x : ℕ) (hx : x ≤ K) :
    (waitHier K d).lowCount low tw discR VLbar [⟨(), x⟩] =
      tw d * (∑ t ∈ Finset.range (K - x), (discR d) ^ t * low [⟨(), x + t⟩]) +
        (discR d) ^ (K - x) * VLbar [⟨(), K⟩] :=
  waitHier_lowCount_aux K d low tw discR VLbar (K - x) x (by omega)


/-! ### The metric of the main theorem on a mere wait -/

/-- **The count `V` of the metric on a mere wait**: `V x = waitCount a V0 (K − x)`. -/
theorem waitHier_metricV (K : ℕ) (d : ℝ) (m : MetricPar) (hp : m.p₀ = 1)
    (Vbar : Unit → Sit Unit (fun _ => ℕ) → ℝ) (x : ℕ) (hx : x ≤ K) :
    (waitHier K d).metricV m Vbar () [⟨(), x⟩] =
      waitCount (expFactor m.ωH d ^ m.ζ) (Vbar () [⟨(), K⟩]) (K - x) := by
  unfold Hierarchy.metricV
  rw [hp]
  exact waitHier_count K d m.ζ m.ωH Vbar x hx

/-- the powerlessness `2^(−ηP)` of the metric on a mere wait, without logarithms: `V^(−η/ζ)`. -/
theorem waitHier_metricVL_eq_lowCount (K : ℕ) (d : ℝ) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : m.p₀ = 1)
    (Vbar : Unit → Sit Unit (fun _ => ℕ) → ℝ) (hV : ∀ h s, 1 ≤ Vbar h s)
    (VLbar : Sit Unit (fun _ => ℕ) → ℝ) :
    (waitHier K d).metricVL m Vbar VLbar =
      (waitHier K d).lowCount
        (fun s => (waitHier K d).metricV m Vbar () s ^ (-(m.η / m.ζ)))
        (stayExp m.ωr) (expFactor m.ωr) VLbar := by
  have hl := waitHier_lawful K d
  have hs := waitHier_sound K d
  have hp0 : 0 ≤ m.p₀ := by rw [hp]; norm_num
  rw [Hierarchy.metricVL_eq hl hs hp0 hV]
  congr 1
  funext s
  have h1 : 0 < (waitHier K d).metricV m Vbar () s :=
    zero_lt_one.trans_le (Hierarchy.one_le_metricV hl hs hp0 hV () s)
  unfold lowWeight lowAgg
  rw [Fintype.sum_unique]
  show (1 * (waitHier K d).metricV m Vbar () s ^ (-(m.ξ / m.ζ))) ^ (m.η / m.ξ) = _
  rw [one_mul, ← Real.rpow_mul h1.le]
  congr 1
  field_simp

/-- **The powerlessness count `V_L` of the metric on a mere wait**: at state `x ≤ K`,
`V_L x = stayExp ω_r d * ∑_{t < K − x} g^t * V(x + t)^(−η/ζ) + g^(K − x) * VLbar K`,
with `g = expFactor ω_r d` and `V = metricV`. -/
theorem waitHier_metricVL (K : ℕ) (d : ℝ) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : m.p₀ = 1)
    (Vbar : Unit → Sit Unit (fun _ => ℕ) → ℝ) (hV : ∀ h s, 1 ≤ Vbar h s)
    (VLbar : Sit Unit (fun _ => ℕ) → ℝ) (x : ℕ) (hx : x ≤ K) :
    (waitHier K d).metricVL m Vbar VLbar [⟨(), x⟩] =
      stayExp m.ωr d * (∑ t ∈ Finset.range (K - x),
        (expFactor m.ωr d) ^ t *
          waitCount (expFactor m.ωH d ^ m.ζ) (Vbar () [⟨(), K⟩]) (K - (x + t)) ^
            (-(m.η / m.ζ))) +
        (expFactor m.ωr d) ^ (K - x) * VLbar [⟨(), K⟩] := by
  rw [waitHier_metricVL_eq_lowCount K d m hζ hξ hη hp Vbar hV VLbar,
    waitHier_lowCount K d _ (stayExp m.ωr) (expFactor m.ωr) VLbar x hx]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hxt : x + t ≤ K := by
    have := Finset.mem_range.mp ht
    omega
  rw [waitHier_metricV K d m hp Vbar (x + t) hxt]


/-! ### The wait in the sums of a promise -/

/-- **Reindexing a wait by its end**: `∑_{t < K} g^t f(K − t) = g^K ∑_{t < K} g^(−t−1) f(t + 1)`
for `g ≠ 0`. -/
theorem sum_range_mul_pow_inv {g : ℝ} (hg : g ≠ 0) (K : ℕ) (f : ℕ → ℝ) :
    (∑ t ∈ Finset.range K, g ^ t * f (K - t)) =
      g ^ K * (∑ t ∈ Finset.range K, (g⁻¹) ^ (t + 1) * f (t + 1)) := by
  rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun t => g ^ t * f (K - t)) K]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t < K := Finset.mem_range.mp ht
  have h1 : K - (K - 1 - t) = t + 1 := by omega
  rw [h1]
  have hgpow : g ^ (K - 1 - t) = g ^ K * (g⁻¹) ^ (t + 1) := by
    rw [inv_pow]
    have hK : (K - 1 - t) + (t + 1) = K := by omega
    calc g ^ (K - 1 - t) = g ^ (K - 1 - t) * 1 := by rw [mul_one]
      _ = g ^ (K - 1 - t) * (g ^ (t + 1) * (g ^ (t + 1))⁻¹) := by
            rw [mul_inv_cancel₀ (pow_ne_zero _ hg)]
      _ = g ^ ((K - 1 - t) + (t + 1)) * (g ^ (t + 1))⁻¹ := by rw [pow_add]; ring
      _ = g ^ K * (g ^ (t + 1))⁻¹ := by rw [hK]
  rw [hgpow]
  ring


/-- **The mere wait in the loss of a promise**: if two continuations at the edge have the counts
`V̄₁`, `V̄₂` and the powerlessness `V̄_L₁`, `V̄_L₂`, the difference of `V_L` at the start of the wait
is `g^K` times the `promiseSum` of the wait plus the difference of the continuation
powerlessness, with `κ = 1/ω_r`. -/
theorem waitHier_metricVL_sub (K : ℕ) (d : ℝ) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : m.p₀ = 1)
    (Vbar₁ Vbar₂ : Unit → Sit Unit (fun _ => ℕ) → ℝ)
    (hV₁ : ∀ h s, 1 ≤ Vbar₁ h s) (hV₂ : ∀ h s, 1 ≤ Vbar₂ h s)
    (VLbar₁ VLbar₂ : Sit Unit (fun _ => ℕ) → ℝ) :
    (waitHier K d).metricVL m Vbar₁ VLbar₁ [⟨(), 0⟩] -
        (waitHier K d).metricVL m Vbar₂ VLbar₂ [⟨(), 0⟩] =
      (expFactor m.ωr d) ^ K *
        (promiseSum (1 / m.ωr) (expFactor m.ωr d) (m.η / m.ζ)
          (waitCount (expFactor m.ωH d ^ m.ζ) (Vbar₁ () [⟨(), K⟩]))
          (waitCount (expFactor m.ωH d ^ m.ζ) (Vbar₂ () [⟨(), K⟩])) K +
        (VLbar₁ [⟨(), K⟩] - VLbar₂ [⟨(), K⟩])) := by
  have h1 := waitHier_metricVL K d m hζ hξ hη hp Vbar₁ hV₁ VLbar₁ 0 (Nat.zero_le K)
  have h2 := waitHier_metricVL K d m hζ hξ hη hp Vbar₂ hV₂ VLbar₂ 0 (Nat.zero_le K)
  simp only [Nat.sub_zero, zero_add] at h1 h2
  rw [h1, h2]
  have hg0 : expFactor m.ωr d ≠ 0 := by simp [expFactor]
  have hS : (∑ t ∈ Finset.range K,
        (expFactor m.ωr d) ^ t *
          waitCount (expFactor m.ωH d ^ m.ζ) (Vbar₁ () [⟨(), K⟩]) (K - t) ^ (-(m.η / m.ζ))) -
      (∑ t ∈ Finset.range K,
        (expFactor m.ωr d) ^ t *
          waitCount (expFactor m.ωH d ^ m.ζ) (Vbar₂ () [⟨(), K⟩]) (K - t) ^ (-(m.η / m.ζ))) =
      (expFactor m.ωr d) ^ K *
        (∑ t ∈ Finset.range K, ((expFactor m.ωr d)⁻¹) ^ (t + 1) *
          (waitCount (expFactor m.ωH d ^ m.ζ) (Vbar₁ () [⟨(), K⟩]) (t + 1) ^ (-(m.η / m.ζ)) -
            waitCount (expFactor m.ωH d ^ m.ζ) (Vbar₂ () [⟨(), K⟩]) (t + 1) ^ (-(m.η / m.ζ)))) := by
    rw [← Finset.sum_sub_distrib]
    have e : ∀ t ∈ Finset.range K,
        (expFactor m.ωr d) ^ t *
          waitCount (expFactor m.ωH d ^ m.ζ) (Vbar₁ () [⟨(), K⟩]) (K - t) ^ (-(m.η / m.ζ)) -
        (expFactor m.ωr d) ^ t *
          waitCount (expFactor m.ωH d ^ m.ζ) (Vbar₂ () [⟨(), K⟩]) (K - t) ^ (-(m.η / m.ζ)) =
        (expFactor m.ωr d) ^ t *
          (waitCount (expFactor m.ωH d ^ m.ζ) (Vbar₁ () [⟨(), K⟩]) (K - t) ^ (-(m.η / m.ζ)) -
            waitCount (expFactor m.ωH d ^ m.ζ) (Vbar₂ () [⟨(), K⟩]) (K - t) ^
              (-(m.η / m.ζ))) := by
      intro t _; ring
    rw [Finset.sum_congr rfl e]
    exact sum_range_mul_pow_inv hg0 K (fun j =>
      waitCount (expFactor m.ωH d ^ m.ζ) (Vbar₁ () [⟨(), K⟩]) j ^ (-(m.η / m.ζ)) -
        waitCount (expFactor m.ωH d ^ m.ζ) (Vbar₂ () [⟨(), K⟩]) j ^ (-(m.η / m.ζ)))
  unfold stayExp promiseSum lossAt
  linear_combination ((1 - expFactor m.ωr d) / m.ωr) * hS


/-! ### A promise before a mere wait: when does it pay? -/

/-- the discount factor of a stay of length `d` raised to `ζ` is `e^(−ζ ω d)`. -/
theorem expFactor_rpow (ω d ζ : ℝ) :
    expFactor ω d ^ ζ = Real.exp (-(ζ * ω * d)) := by
  rw [expFactor, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  ring

/-- for a positive rate and a positive length of a stay the discount factor is below 1. -/
theorem expFactor_lt_one {ω d : ℝ} (hω : 0 < ω) (hd : 0 < d) : expFactor ω d < 1 := by
  rw [expFactor, ← Real.exp_zero]
  exact Real.exp_lt_exp.2 (by nlinarith)

/-- the wait count is bounded when `a < 1`: `waitCount a V0 j ≤ 1/(1 − a) + V0`. -/
theorem waitCount_le_of_lt_one {a V0 : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hV0 : 1 ≤ V0) (j : ℕ) :
    waitCount a V0 j ≤ 1 / (1 - a) + V0 := by
  rw [waitCount_closed]
  have h1 : geomSum a j ≤ 1 / (1 - a) := geomSum_le_inv ha0 ha1 j
  have hpow : a ^ j ≤ 1 := pow_le_one₀ ha0 ha1.le
  have h0 : 0 ≤ V0 := zero_le_one.trans hV0
  have h2 : a ^ j * V0 ≤ V0 := by
    have := mul_le_mul_of_nonneg_right hpow h0
    simpa using this
  linarith

/-- **The difference of `V_L` for two constant continuations** of a mere wait. -/
theorem waitHier_metricVL_sub_const (K : ℕ) (d : ℝ) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : m.p₀ = 1)
    {Vx0 Vy0 Lx Ly : ℝ} (hVx : 1 ≤ Vx0) (hVy : 1 ≤ Vy0) :
    (waitHier K d).metricVL m (fun _ _ => Vx0) (fun _ => Lx) [⟨(), 0⟩] -
        (waitHier K d).metricVL m (fun _ _ => Vy0) (fun _ => Ly) [⟨(), 0⟩] =
      (expFactor m.ωr d) ^ K *
        (promiseSum (1 / m.ωr) (expFactor m.ωr d) (m.η / m.ζ)
          (waitCount (expFactor m.ωH d ^ m.ζ) Vx0)
          (waitCount (expFactor m.ωH d ^ m.ζ) Vy0) K + (Lx - Ly)) := by
  have h := waitHier_metricVL_sub K d m hζ hξ hη hp (fun _ _ => Vx0) (fun _ _ => Vy0)
    (fun _ _ => hVx) (fun _ _ => hVy) (fun _ => Lx) (fun _ => Ly)
  simpa using h

/-- **A promise that never pays (`a < g`)**: if the later loss `Ly − Lx` is at least the bound
`(1/ω_r)(1 − g) θ Δ a/(g − a)` of the wait sum, the promise does not pay for any length `K` of
the wait; the wait helps `x` at most by that bound. -/
theorem waitHier_promise_not_pays {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : m.p₀ = 1)
    (hag : expFactor m.ωH d ^ m.ζ < expFactor m.ωr d)
    {Vx0 Vy0 Lx Ly : ℝ} (hVx : 1 ≤ Vx0) (hVy : 1 ≤ Vy0) (hVxy : Vx0 ≤ Vy0)
    (hloss : (1 / m.ωr) * (1 - expFactor m.ωr d) * (m.η / m.ζ) * (Vy0 - Vx0) *
        (expFactor m.ωH d ^ m.ζ / (expFactor m.ωr d - expFactor m.ωH d ^ m.ζ)) ≤ Ly - Lx)
    (K : ℕ) :
    (waitHier K d).metricVL m (fun _ _ => Vx0) (fun _ => Lx) [⟨(), 0⟩] ≤
      (waitHier K d).metricVL m (fun _ _ => Vy0) (fun _ => Ly) [⟨(), 0⟩] := by
  set a := expFactor m.ωH d ^ m.ζ
  set g := expFactor m.ωr d
  set θ := m.η / m.ζ
  have ha0 : 0 < a := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hg0 : 0 < g := Real.exp_pos _
  have hg1 : g < 1 := expFactor_lt_one hr hd
  have ha1 : a < 1 := hag.trans hg1
  have hθ : 0 < θ := div_pos hη hζ
  have hΔ : 0 ≤ Vy0 - Vx0 := sub_nonneg.2 hVxy
  have hbound : promiseSum (1 / m.ωr) g θ (waitCount a Vx0) (waitCount a Vy0) K ≤
      (1 / m.ωr) * (1 - g) * θ * (Vy0 - Vx0) * (a / (g - a)) := by
    refine promiseSum_le_of_lt (κ := 1 / m.ωr) (g := g) (θ := θ)
      (M := 1 / (1 - a) + Vy0) (Δ := Vy0 - Vx0) (a := a) ?_ ha0 hag hg1 hθ hΔ ?_ ?_ ?_
    · exact div_pos zero_lt_one hr |>.le
    · intro j _ _
      exact one_le_waitCount ha0.le hVx j
    · intro j _ _
      have := waitCount_sub a Vx0 Vy0 j
      simpa using this
    · intro j _ _
      exact waitCount_le_of_lt_one ha0.le ha1 hVy j
  have hid := waitHier_metricVL_sub_const K d m hζ hξ hη hp hVx hVy (Lx := Lx) (Ly := Ly)
  have hgk : 0 < g ^ K := pow_pos hg0 K
  have hle : promiseSum (1 / m.ωr) g θ (waitCount a Vx0) (waitCount a Vy0) K ≤ Ly - Lx :=
    hbound.trans hloss
  have hnonpos : g ^ K * (promiseSum (1 / m.ωr) g θ (waitCount a Vx0) (waitCount a Vy0) K +
      (Lx - Ly)) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos hgk.le
    linarith
  rw [← sub_nonpos]
  rw [hid]
  exact hnonpos

/-- **A promise that pays if it is made early enough (`g ≤ a < 1`)**: if the wait lowers the
count of the person (`a < 1`) and `g ≤ a`, then for any later loss there is a length `K₀` of
the wait from which on the promise pays. -/
theorem waitHier_promise_pays_eventually {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : m.p₀ = 1)
    (hga : expFactor m.ωr d ≤ expFactor m.ωH d ^ m.ζ)
    (ha1 : expFactor m.ωH d ^ m.ζ < 1)
    {Vx0 Vy0 Lx : ℝ} (hVx : 1 ≤ Vx0) (hVy : 1 ≤ Vy0) (hVxy : Vx0 < Vy0) (c : ℝ) :
    ∃ K0 : ℕ, ∀ K ≥ K0,
      (waitHier K d).metricVL m (fun _ _ => Vy0) (fun _ => c + Lx) [⟨(), 0⟩] <
        (waitHier K d).metricVL m (fun _ _ => Vx0) (fun _ => Lx) [⟨(), 0⟩] := by
  set a := expFactor m.ωH d ^ m.ζ
  set g := expFactor m.ωr d
  set θ := m.η / m.ζ
  have ha0 : 0 < a := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hg0 : 0 < g := Real.exp_pos _
  have hg1 : g < 1 := expFactor_lt_one hr hd
  have hθ : 0 < θ := div_pos hη hζ
  have hΔ : 0 < Vy0 - Vx0 := sub_pos.2 hVxy
  have hlim : Tendsto
      (fun K : ℕ => promiseSum (1 / m.ωr) g θ (waitCount a Vx0) (waitCount a Vy0) K)
      atTop atTop := by
    refine promiseSum_tendsto_atTop_of_ge (κ := 1 / m.ωr) (g := g) (θ := θ)
      (M := 1 / (1 - a) + Vy0) (Δ := Vy0 - Vx0) (a := a) ?_ hg0 hg1 hθ ?_ hΔ hga ha0 ?_ ?_ ?_
    · exact div_pos zero_lt_one hr
    · have : 0 ≤ 1 / (1 - a) := by positivity
      linarith
    · intro j _
      exact one_le_waitCount ha0.le hVx j
    · intro j _
      have := waitCount_sub a Vx0 Vy0 j
      simpa using this
    · intro j _
      exact waitCount_le_of_lt_one ha0.le ha1 hVy j
  have hev : ∀ᶠ K : ℕ in atTop,
      c < promiseSum (1 / m.ωr) g θ (waitCount a Vx0) (waitCount a Vy0) K :=
    hlim.eventually (Ioi_mem_atTop c)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K0, hK0⟩ := hev
  refine ⟨K0, fun K hK => ?_⟩
  have hid := waitHier_metricVL_sub_const K d m hζ hξ hη hp hVx hVy (Lx := Lx) (Ly := c + Lx)
  have hgk : 0 < g ^ K := pow_pos hg0 K
  have hgt : c < promiseSum (1 / m.ωr) g θ (waitCount a Vx0) (waitCount a Vy0) K := hK0 K hK
  have hpos : 0 < (waitHier K d).metricVL m (fun _ _ => Vx0) (fun _ => Lx) [⟨(), 0⟩] -
      (waitHier K d).metricVL m (fun _ _ => Vy0) (fun _ => c + Lx) [⟨(), 0⟩] := by
    rw [hid]
    apply mul_pos hgk
    linarith
  linarith


/-- the discount factor of the person of a stay is below `1` when `ζ ω_H d > 0`. -/
theorem expFactor_rpow_lt_one {ζ ωH d : ℝ} (h : 0 < ζ * ωH * d) :
    expFactor ωH d ^ ζ < 1 := by
  rw [expFactor_rpow, ← Real.exp_zero]
  exact Real.exp_lt_exp.2 (by linarith)

/-- **`a < g` is `ω_r < ζ ω_H`**, for the discount factors of the metric. -/
theorem expFactor_rpow_lt_expFactor_iff {ζ ωH ωr d : ℝ} (hd : 0 < d) :
    expFactor ωH d ^ ζ < expFactor ωr d ↔ ωr < ζ * ωH := by
  rw [expFactor_rpow]
  exact exp_wait_lt hd

/-- **`g ≤ a` is `ζ ω_H ≤ ω_r`**, for the discount factors of the metric. -/
theorem expFactor_le_expFactor_rpow_iff {ζ ωH ωr d : ℝ} (hd : 0 < d) :
    expFactor ωr d ≤ expFactor ωH d ^ ζ ↔ ζ * ωH ≤ ωr := by
  rw [expFactor_rpow]
  exact exp_wait_le hd

/-- **A promise that never pays (`ω_r < ζ ω_H`)**: the bound holds for every length `K` of the
wait. -/
theorem waitHier_promise_not_pays_rates {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : m.p₀ = 1)
    (hrate : m.ωr < m.ζ * m.ωH)
    {Vx0 Vy0 Lx Ly : ℝ} (hVx : 1 ≤ Vx0) (hVy : 1 ≤ Vy0) (hVxy : Vx0 ≤ Vy0)
    (hloss : (1 / m.ωr) * (1 - expFactor m.ωr d) * (m.η / m.ζ) * (Vy0 - Vx0) *
        (expFactor m.ωH d ^ m.ζ / (expFactor m.ωr d - expFactor m.ωH d ^ m.ζ)) ≤ Ly - Lx)
    (K : ℕ) :
    (waitHier K d).metricVL m (fun _ _ => Vx0) (fun _ => Lx) [⟨(), 0⟩] ≤
      (waitHier K d).metricVL m (fun _ _ => Vy0) (fun _ => Ly) [⟨(), 0⟩] :=
  waitHier_promise_not_pays hd m hζ hξ hη hr hp
    ((expFactor_rpow_lt_expFactor_iff hd).2 hrate) hVx hVy hVxy hloss K

/-- **A promise that pays from some wait on (`ζ ω_H ≤ ω_r` and `ω_H > 0`)**: every promise with
`Vx0 < Vy0` pays for all lengths `K` of the wait from some `K₀` on, however large the later
loss. -/
theorem waitHier_promise_pays_eventually_rates {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hH : 0 < m.ωH)
    (hp : m.p₀ = 1) (hrate : m.ζ * m.ωH ≤ m.ωr)
    {Vx0 Vy0 Lx : ℝ} (hVx : 1 ≤ Vx0) (hVy : 1 ≤ Vy0) (hVxy : Vx0 < Vy0) (c : ℝ) :
    ∃ K0 : ℕ, ∀ K ≥ K0,
      (waitHier K d).metricVL m (fun _ _ => Vy0) (fun _ => c + Lx) [⟨(), 0⟩] <
        (waitHier K d).metricVL m (fun _ _ => Vx0) (fun _ => Lx) [⟨(), 0⟩] :=
  waitHier_promise_pays_eventually hd m hζ hξ hη hr hp
    ((expFactor_le_expFactor_rpow_iff hd).2 hrate)
    (expFactor_rpow_lt_one (mul_pos (mul_pos hζ hH) hd)) hVx hVy hVxy c


/-- **Axiom A on a mere wait, the promise**: if `ω_r < ζ ω_H`, there is a promise that never pays,
however long the wait before it is: the continuation counts `1` and `2` and the later loss
`Ly − Lx` the bound of the wait sum. -/
theorem waitHier_axiomA_witness {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : m.p₀ = 1)
    (hrate : m.ωr < m.ζ * m.ωH) :
    ∃ (Vx0 Vy0 Lx Ly : ℝ), 1 ≤ Vx0 ∧ Vx0 < Vy0 ∧
      ∀ K : ℕ, (waitHier K d).metricVL m (fun _ _ => Vx0) (fun _ => Lx) [⟨(), 0⟩] ≤
        (waitHier K d).metricVL m (fun _ _ => Vy0) (fun _ => Ly) [⟨(), 0⟩] := by
  refine ⟨1, 2, 0, (1 / m.ωr) * (1 - expFactor m.ωr d) * (m.η / m.ζ) * 1 *
      (expFactor m.ωH d ^ m.ζ / (expFactor m.ωr d - expFactor m.ωH d ^ m.ζ)),
    le_rfl, one_lt_two, fun K => ?_⟩
  refine waitHier_promise_not_pays_rates hd m hζ hξ hη hr hp hrate le_rfl (by norm_num)
    (by norm_num) ?_ K
  norm_num


/-- **A promise that pays lowers `V_L` and so raises the long-term power `L`**: if the
continuation powerlessness at the edge is positive under both behaviours and `V_L` at the start
of the wait is smaller under `y`, then `L` at the start is larger under `y`. -/
theorem waitHier_metricL_lt_of_metricVL_lt {K : ℕ} {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : m.p₀ = 1)
    (Vbar_x Vbar_y : Unit → Sit Unit (fun _ => ℕ) → ℝ)
    (hVx : ∀ h s, 1 ≤ Vbar_x h s) (hVy : ∀ h s, 1 ≤ Vbar_y h s)
    (VLbar_x VLbar_y : Sit Unit (fun _ => ℕ) → ℝ)
    (hLx : 0 < VLbar_x [⟨(), K⟩]) (hLy : 0 < VLbar_y [⟨(), K⟩])
    (hlt : (waitHier K d).metricVL m Vbar_y VLbar_y [⟨(), 0⟩] <
      (waitHier K d).metricVL m Vbar_x VLbar_x [⟨(), 0⟩]) :
    (waitHier K d).metricL m Vbar_x VLbar_x [⟨(), 0⟩] <
      (waitHier K d).metricL m Vbar_y VLbar_y [⟨(), 0⟩] := by
  have hg0 : 0 < expFactor m.ωr d := Real.exp_pos _
  have hg1 : expFactor m.ωr d < 1 := expFactor_lt_one hr hd
  have hstay : 0 < stayExp m.ωr d := div_pos (sub_pos.2 hg1) hr
  have hpos : ∀ (Vbar : Unit → Sit Unit (fun _ => ℕ) → ℝ) (VLbar : Sit Unit (fun _ => ℕ) → ℝ),
      (∀ h s, 1 ≤ Vbar h s) → 0 < VLbar [⟨(), K⟩] →
        0 < (waitHier K d).metricVL m Vbar VLbar [⟨(), 0⟩] := by
    intro Vbar VLbar hV hL
    rw [waitHier_metricVL K d m hζ hξ hη hp Vbar hV VLbar 0 (Nat.zero_le K)]
    simp only [Nat.sub_zero, zero_add]
    have hS : 0 ≤ ∑ t ∈ Finset.range K, (expFactor m.ωr d) ^ t *
        waitCount (expFactor m.ωH d ^ m.ζ) (Vbar () [⟨(), K⟩]) (K - t) ^ (-(m.η / m.ζ)) := by
      refine Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg hg0.le _) ?_
      exact (Real.rpow_pos_of_pos (by
        have := one_le_waitCount (a := expFactor m.ωH d ^ m.ζ)
          (Real.rpow_pos_of_pos (Real.exp_pos _) _).le (hV () [⟨(), K⟩]) (K - t)
        linarith) _).le
    have h1 : 0 ≤ stayExp m.ωr d * (∑ t ∈ Finset.range K, (expFactor m.ωr d) ^ t *
        waitCount (expFactor m.ωH d ^ m.ζ) (Vbar () [⟨(), K⟩]) (K - t) ^ (-(m.η / m.ζ))) :=
      mul_nonneg hstay.le hS
    have h2 : 0 < (expFactor m.ωr d) ^ K * VLbar [⟨(), K⟩] := mul_pos (pow_pos hg0 K) hL
    linarith
  have hpos_x := hpos Vbar_x VLbar_x hVx hLx
  have hpos_y := hpos Vbar_y VLbar_y hVy hLy
  unfold Hierarchy.metricL levelL
  have hlog := Real.logb_lt_logb one_lt_two hpos_y hlt
  have hη' : 0 < 1 / m.η := one_div_pos.2 hη
  nlinarith


/-- the powerlessness count of a mere wait at the start is positive when the continuation
powerlessness at the edge is. -/
theorem waitHier_metricVL_pos {K : ℕ} {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : m.p₀ = 1)
    (Vbar : Unit → Sit Unit (fun _ => ℕ) → ℝ) (hV : ∀ h s, 1 ≤ Vbar h s)
    (VLbar : Sit Unit (fun _ => ℕ) → ℝ) (hL : 0 < VLbar [⟨(), K⟩]) :
    0 < (waitHier K d).metricVL m Vbar VLbar [⟨(), 0⟩] := by
  have hg0 : 0 < expFactor m.ωr d := Real.exp_pos _
  have hg1 : expFactor m.ωr d < 1 := expFactor_lt_one hr hd
  have hstay : 0 < stayExp m.ωr d := div_pos (sub_pos.2 hg1) hr
  rw [waitHier_metricVL K d m hζ hξ hη hp Vbar hV VLbar 0 (Nat.zero_le K)]
  simp only [Nat.sub_zero, zero_add]
  have hS : 0 ≤ ∑ t ∈ Finset.range K, (expFactor m.ωr d) ^ t *
      waitCount (expFactor m.ωH d ^ m.ζ) (Vbar () [⟨(), K⟩]) (K - t) ^ (-(m.η / m.ζ)) := by
    refine Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg hg0.le _) ?_
    exact (Real.rpow_pos_of_pos (by
      have := one_le_waitCount (a := expFactor m.ωH d ^ m.ζ)
        (Real.rpow_pos_of_pos (Real.exp_pos _) _).le (hV () [⟨(), K⟩]) (K - t)
      linarith) _).le
  have h1 : 0 ≤ stayExp m.ωr d * (∑ t ∈ Finset.range K, (expFactor m.ωr d) ^ t *
      waitCount (expFactor m.ωH d ^ m.ζ) (Vbar () [⟨(), K⟩]) (K - t) ^ (-(m.η / m.ζ))) :=
    mul_nonneg hstay.le hS
  have h2 : 0 < (expFactor m.ωr d) ^ K * VLbar [⟨(), K⟩] := mul_pos (pow_pos hg0 K) hL
  linarith

/-- a promise that does not lower `V_L` does not raise the long-term power `L`. -/
theorem waitHier_metricL_le_of_metricVL_le {K : ℕ} {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : m.p₀ = 1)
    (Vbar_x Vbar_y : Unit → Sit Unit (fun _ => ℕ) → ℝ)
    (hVx : ∀ h s, 1 ≤ Vbar_x h s) (hVy : ∀ h s, 1 ≤ Vbar_y h s)
    (VLbar_x VLbar_y : Sit Unit (fun _ => ℕ) → ℝ)
    (hLx : 0 < VLbar_x [⟨(), K⟩]) (hLy : 0 < VLbar_y [⟨(), K⟩])
    (hle : (waitHier K d).metricVL m Vbar_y VLbar_y [⟨(), 0⟩] ≤
      (waitHier K d).metricVL m Vbar_x VLbar_x [⟨(), 0⟩]) :
    (waitHier K d).metricL m Vbar_x VLbar_x [⟨(), 0⟩] ≤
      (waitHier K d).metricL m Vbar_y VLbar_y [⟨(), 0⟩] := by
  have hpos_x := waitHier_metricVL_pos hd m hζ hξ hη hr hp Vbar_x hVx VLbar_x hLx
  have hpos_y := waitHier_metricVL_pos hd m hζ hξ hη hr hp Vbar_y hVy VLbar_y hLy
  unfold Hierarchy.metricL levelL
  have hlog := Real.logb_le_logb_of_le one_lt_two hpos_y hle
  have hη' : 0 < 1 / m.η := one_div_pos.2 hη
  nlinarith


/-- **Axiom A on a mere wait in terms of the long-term power `L`**: if `ω_r < ζ ω_H`, there is a
promise whose long-term power `L` at the start of the wait is never larger than without it,
however long the wait before it is. -/
theorem waitHier_axiomA_witness_L {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : m.p₀ = 1)
    (hrate : m.ωr < m.ζ * m.ωH) :
    ∃ (Vx0 Vy0 Lx Ly : ℝ), 1 ≤ Vx0 ∧ Vx0 < Vy0 ∧ 0 < Lx ∧ 0 < Ly ∧
      ∀ K : ℕ, (waitHier K d).metricL m (fun _ _ => Vy0) (fun _ => Ly) [⟨(), 0⟩] ≤
        (waitHier K d).metricL m (fun _ _ => Vx0) (fun _ => Lx) [⟨(), 0⟩] := by
  set B : ℝ := (1 / m.ωr) * (1 - expFactor m.ωr d) * (m.η / m.ζ) * 1 *
      (expFactor m.ωH d ^ m.ζ / (expFactor m.ωr d - expFactor m.ωH d ^ m.ζ)) with hB
  have hg1 : expFactor m.ωr d < 1 := expFactor_lt_one hr hd
  have hag : expFactor m.ωH d ^ m.ζ < expFactor m.ωr d :=
    (expFactor_rpow_lt_expFactor_iff hd).2 hrate
  have hBpos : 0 < B := by
    rw [hB]
    have h1 : 0 < 1 / m.ωr := one_div_pos.2 hr
    have h2 : 0 < 1 - expFactor m.ωr d := by linarith
    have h3 : 0 < m.η / m.ζ := div_pos hη hζ
    have h4 : 0 < expFactor m.ωH d ^ m.ζ := Real.rpow_pos_of_pos (Real.exp_pos _) _
    have h5 : 0 < expFactor m.ωr d - expFactor m.ωH d ^ m.ζ := by linarith
    have h6 : 0 < expFactor m.ωH d ^ m.ζ / (expFactor m.ωr d - expFactor m.ωH d ^ m.ζ) :=
      div_pos h4 h5
    positivity
  refine ⟨1, 2, 1, 1 + B, le_rfl, one_lt_two, one_pos, by linarith, fun K => ?_⟩
  have hloss : (1 / m.ωr) * (1 - expFactor m.ωr d) * (m.η / m.ζ) * (2 - 1) *
      (expFactor m.ωH d ^ m.ζ / (expFactor m.ωr d - expFactor m.ωH d ^ m.ζ)) ≤
        (1 + B) - 1 := by
    rw [hB]; norm_num
  have hnot := waitHier_promise_not_pays_rates hd m hζ hξ hη hr hp hrate
    (Vx0 := 1) (Vy0 := 2) (Lx := 1) (Ly := 1 + B) le_rfl (by norm_num) (by norm_num)
    hloss K
  exact waitHier_metricL_le_of_metricVL_le hd m hζ hξ hη hr hp
    (fun _ _ => 2) (fun _ _ => 1)
    (fun _ _ => show (1 : ℝ) ≤ 2 by norm_num) (fun _ _ => le_rfl)
    (fun _ => 1 + B) (fun _ => 1)
    (by linarith : 0 < (1 + B)) one_pos hnot


/-! ### The value of an asset released at the edge -/

/-- the wait weight satisfies `waitWeight a g (K + 1) = g * waitWeight a g K + a^(K+1)`. -/
theorem waitWeight_succ_left (a g : ℝ) (K : ℕ) :
    waitWeight a g (K + 1) = g * waitWeight a g K + a ^ (K + 1) := by
  rw [waitWeight, waitWeight, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, pow_zero, one_mul]
  congr 1
  · refine Finset.sum_congr rfl fun t ht => ?_
    have ht' : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have h1 : K + 1 - (t + 1) = K - t := by omega
    rw [h1, pow_succ']
    ring

/-- **The geometric tail and the wait weight**: `g^K geomTail (a/g) K = waitWeight a g K − g^K`
for `g ≠ 0`. -/
theorem g_pow_geomTail_eq {a g : ℝ} (hg : g ≠ 0) (K : ℕ) :
    g ^ K * geomTail (a / g) K = waitWeight a g K - g ^ K := by
  induction K with
  | zero => simp [geomTail, waitWeight]
  | succ K ih =>
    rw [geomTail, Finset.sum_range_succ]
    have hstep : geomTail (a / g) K = ∑ t ∈ Finset.range K, (a / g) ^ (t + 1) := rfl
    rw [← hstep, mul_add, pow_succ']
    have hfirst : g * g ^ K * geomTail (a / g) K = g * (waitWeight a g K - g ^ K) := by
      rw [mul_assoc, ih]
    have hlast : g * g ^ K * (a / g) ^ (K + 1) = a ^ (K + 1) := by
      have hpow : g * g ^ K = g ^ (K + 1) := (pow_succ' g K).symm
      rw [hpow, div_pow]
      field_simp [pow_ne_zero _ hg]
    rw [hfirst, hlast, waitWeight_succ_left]
    ring


/-- **The value of an asset released at the edge is at most a multiple of `waitWeight`**: for
`a < g`, raising the continuation count at the edge by `δ ≥ 0` lowers `V_L` at the start of the
wait by at most `(1/ω_r)(1 − g) θ δ (waitWeight a g K − g^K)`. -/
theorem waitHier_metricVL_sub_le {K : ℕ} {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : m.p₀ = 1)
    {V0 δ Lx : ℝ} (hV0 : 1 ≤ V0) (hδ : 0 ≤ δ)
    (ha1 : expFactor m.ωH d ^ m.ζ < 1) :
    (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
      (waitHier K d).metricVL m (fun _ _ => V0 + δ) (fun _ => Lx) [⟨(), 0⟩] ≤
        (1 / m.ωr) * (1 - expFactor m.ωr d) * (m.η / m.ζ) * δ *
          (waitWeight (expFactor m.ωH d ^ m.ζ) (expFactor m.ωr d) K -
            (expFactor m.ωr d) ^ K) := by
  set a := expFactor m.ωH d ^ m.ζ with ha_def
  set g := expFactor m.ωr d with hg_def
  have ha0 : 0 < a := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hg0 : 0 < g := Real.exp_pos _
  have hg1 : g < 1 := expFactor_lt_one hr hd
  have hθ0 : 0 < m.η / m.ζ := div_pos hη hζ
  have hκ0 : 0 ≤ 1 / m.ωr := (one_div_pos.2 hr).le
  have hsub := waitHier_metricVL_sub_const K d m hζ hξ hη hp
    (Vx0 := V0) (Vy0 := V0 + δ) (Lx := Lx) (Ly := Lx) hV0 (by linarith)
  have hbound := (promiseSum_bounds (κ := 1 / m.ωr) (g := g) (θ := m.η / m.ζ)
      (M := 1 / (1 - a) + (V0 + δ)) (Δ := δ) (a := a) hκ0 hg0 hg1 hθ0 hδ ha0.le
      (fun j hj _ => one_le_waitCount ha0.le hV0 j)
      (by intro j _ _; have := waitCount_sub a V0 (V0 + δ) j; simpa using this)
      (fun j _ _ => waitCount_le_of_lt_one ha0.le ha1 (by linarith) j)
      (K := K)).2
  have hsub' : (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
      (waitHier K d).metricVL m (fun _ _ => V0 + δ) (fun _ => Lx) [⟨(), 0⟩] =
        g ^ K * promiseSum (1 / m.ωr) g (m.η / m.ζ) (waitCount a V0)
          (waitCount a (V0 + δ)) K := by
    rw [hsub]
    simp only [sub_self, add_zero]
    rw [← hg_def, ← ha_def]
  rw [hsub']
  calc g ^ K * promiseSum (1 / m.ωr) g (m.η / m.ζ) (waitCount a V0)
        (waitCount a (V0 + δ)) K
      ≤ g ^ K * ((1 / m.ωr) * (1 - g) * (m.η / m.ζ) * δ * geomTail (a / g) K) :=
        mul_le_mul_of_nonneg_left hbound (pow_nonneg hg0.le K)
    _ = (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * δ * (g ^ K * geomTail (a / g) K) := by ring
    _ = (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * δ * (waitWeight a g K - g ^ K) := by
          rw [g_pow_geomTail_eq hg0.ne' K]


/-- **The value of an asset released at the edge is at least a multiple of `waitWeight`**: for
`a < g`, raising the continuation count at the edge by `δ ≥ 0` lowers `V_L` at the start of the
wait by at least `(1/ω_r)(1 − g) θ M^(−θ−1) δ (waitWeight a g K − g^K)`, with
`M = 1/(1 − a) + V0 + δ`. -/
theorem waitHier_metricVL_sub_ge {K : ℕ} {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : m.p₀ = 1)
    {V0 δ Lx : ℝ} (hV0 : 1 ≤ V0) (hδ : 0 ≤ δ)
    (ha1 : expFactor m.ωH d ^ m.ζ < 1) :
    (1 / m.ωr) * (1 - expFactor m.ωr d) * (m.η / m.ζ) *
        (1 / (1 - expFactor m.ωH d ^ m.ζ) + (V0 + δ)) ^ (-(m.η / m.ζ + 1)) * δ *
        (waitWeight (expFactor m.ωH d ^ m.ζ) (expFactor m.ωr d) K -
          (expFactor m.ωr d) ^ K) ≤
      (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
        (waitHier K d).metricVL m (fun _ _ => V0 + δ) (fun _ => Lx) [⟨(), 0⟩] := by
  set a := expFactor m.ωH d ^ m.ζ with ha_def
  set g := expFactor m.ωr d with hg_def
  have ha0 : 0 < a := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hg0 : 0 < g := Real.exp_pos _
  have hg1 : g < 1 := expFactor_lt_one hr hd
  have hθ0 : 0 < m.η / m.ζ := div_pos hη hζ
  have hκ0 : 0 ≤ 1 / m.ωr := (one_div_pos.2 hr).le
  have hsub := waitHier_metricVL_sub_const K d m hζ hξ hη hp
    (Vx0 := V0) (Vy0 := V0 + δ) (Lx := Lx) (Ly := Lx) hV0 (by linarith)
  have hbound := (promiseSum_bounds (κ := 1 / m.ωr) (g := g) (θ := m.η / m.ζ)
      (M := 1 / (1 - a) + (V0 + δ)) (Δ := δ) (a := a) hκ0 hg0 hg1 hθ0 hδ ha0.le
      (fun j hj _ => one_le_waitCount ha0.le hV0 j)
      (by intro j _ _; have := waitCount_sub a V0 (V0 + δ) j; simpa using this)
      (fun j _ _ => waitCount_le_of_lt_one ha0.le ha1 (by linarith) j)
      (K := K)).1
  have hsub' : (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
      (waitHier K d).metricVL m (fun _ _ => V0 + δ) (fun _ => Lx) [⟨(), 0⟩] =
        g ^ K * promiseSum (1 / m.ωr) g (m.η / m.ζ) (waitCount a V0)
          (waitCount a (V0 + δ)) K := by
    rw [hsub]
    simp only [sub_self, add_zero]
    rw [← hg_def, ← ha_def]
  rw [hsub']
  calc (1 / m.ωr) * (1 - g) * (m.η / m.ζ) *
        (1 / (1 - a) + (V0 + δ)) ^ (-(m.η / m.ζ + 1)) * δ *
        (waitWeight a g K - g ^ K)
      = g ^ K * ((1 / m.ωr) * (1 - g) * (m.η / m.ζ) *
          (1 / (1 - a) + (V0 + δ)) ^ (-(m.η / m.ζ + 1)) * δ * geomTail (a / g) K) := by
            rw [← g_pow_geomTail_eq hg0.ne' K]; ring
    _ ≤ g ^ K * promiseSum (1 / m.ωr) g (m.η / m.ζ) (waitCount a V0)
          (waitCount a (V0 + δ)) K :=
          mul_le_mul_of_nonneg_left hbound (pow_nonneg hg0.le K)


/-- the value of an asset released at the edge is not negative. -/
theorem waitHier_metricVL_sub_nonneg {K : ℕ} {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : m.p₀ = 1)
    {V0 δ Lx : ℝ} (hV0 : 1 ≤ V0) (hδ : 0 ≤ δ) :
    0 ≤ (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
      (waitHier K d).metricVL m (fun _ _ => V0 + δ) (fun _ => Lx) [⟨(), 0⟩] := by
  set a := expFactor m.ωH d ^ m.ζ with ha_def
  set g := expFactor m.ωr d with hg_def
  have ha0 : 0 ≤ a := (Real.rpow_pos_of_pos (Real.exp_pos _) _).le
  have hg0 : 0 < g := Real.exp_pos _
  have hθ : 0 < m.η / m.ζ := div_pos hη hζ
  have hκ : 0 ≤ 1 / m.ωr := (one_div_pos.2 hr).le
  have hsub := waitHier_metricVL_sub_const K d m hζ hξ hη hp
    (Vx0 := V0) (Vy0 := V0 + δ) (Lx := Lx) (Ly := Lx) hV0 (by linarith)
  have hsub' : (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
      (waitHier K d).metricVL m (fun _ _ => V0 + δ) (fun _ => Lx) [⟨(), 0⟩] =
        g ^ K * promiseSum (1 / m.ωr) g (m.η / m.ζ) (waitCount a V0)
          (waitCount a (V0 + δ)) K := by
    rw [hsub]
    simp only [sub_self, add_zero]
    rw [← hg_def, ← ha_def]
  rw [hsub', promiseSum]
  refine mul_nonneg (pow_nonneg hg0.le K) ?_
  refine mul_nonneg (mul_nonneg hκ (sub_nonneg.2 (expFactor_lt_one hr hd).le)) ?_
  refine Finset.sum_nonneg fun t _ => ?_
  refine mul_nonneg (pow_nonneg (inv_nonneg.2 hg0.le) _) ?_
  dsimp [lossAt]
  have hle : waitCount a V0 (t + 1) ≤ waitCount a (V0 + δ) (t + 1) :=
    waitCount_mono ha0 (by linarith) (t + 1)
  have hpos : 0 < waitCount a V0 (t + 1) :=
    lt_of_lt_of_le zero_lt_one (one_le_waitCount ha0 hV0 (t + 1))
  have hrp := Real.rpow_le_rpow_of_nonpos hpos hle (by linarith : -(m.η / m.ζ) ≤ 0)
  linarith

/-- **An asset released after many stays is worth nothing (`g ≤ a < 1`)**: when `g ≤ a < 1` and
`a R < 1`, the lowering of `V_L` at the start of the wait by an asset of amount `ε R^K` at the
edge tends to 0 with `K`. -/
theorem waitHier_asset_value_tendsto_zero {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : m.p₀ = 1)
    {V0 ε Lx : ℝ} (hV0 : 1 ≤ V0) (hε : 0 ≤ ε) {R : ℝ} (hR : 0 < R)
    (hga : expFactor m.ωr d ≤ expFactor m.ωH d ^ m.ζ)
    (ha1 : expFactor m.ωH d ^ m.ζ < 1)
    (haR : expFactor m.ωH d ^ m.ζ * R < 1) :
    Tendsto (fun K : ℕ =>
      (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
        (waitHier K d).metricVL m (fun _ _ => V0 + ε * R ^ K) (fun _ => Lx) [⟨(), 0⟩])
      atTop (nhds 0) := by
  set a := expFactor m.ωH d ^ m.ζ with ha_def
  set g := expFactor m.ωr d with hg_def
  have ha0 : 0 ≤ a := (Real.rpow_pos_of_pos (Real.exp_pos _) _).le
  have hg0 : 0 < g := Real.exp_pos _
  have hg1 : g < 1 := expFactor_lt_one hr hd
  have hupper : ∀ K : ℕ,
      (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
        (waitHier K d).metricVL m (fun _ _ => V0 + ε * R ^ K) (fun _ => Lx) [⟨(), 0⟩] ≤
      (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * ε * (R ^ K * waitWeight a g K) := by
    intro K
    have h := waitHier_metricVL_sub_le (K := K) hd m hζ hξ hη hr hp (V0 := V0)
      (δ := ε * R ^ K) (Lx := Lx) hV0 (by positivity : (0 : ℝ) ≤ ε * R ^ K) ha1
    calc (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
          (waitHier K d).metricVL m (fun _ _ => V0 + ε * R ^ K) (fun _ => Lx) [⟨(), 0⟩]
        ≤ (1 / m.ωr) * (1 - expFactor m.ωr d) * (m.η / m.ζ) * (ε * R ^ K) *
            (waitWeight (expFactor m.ωH d ^ m.ζ) (expFactor m.ωr d) K -
              (expFactor m.ωr d) ^ K) := h
      _ = (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * (ε * R ^ K) *
            (waitWeight a g K - g ^ K) := by rw [← hg_def, ← ha_def]
      _ ≤ (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * (ε * R ^ K) * waitWeight a g K := by
            have h1 : waitWeight a g K - g ^ K ≤ waitWeight a g K := by
              linarith [pow_nonneg hg0.le K]
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * ε * (R ^ K * waitWeight a g K) := by ring
  have hlim : Tendsto (fun K : ℕ =>
      (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * ε * (R ^ K * waitWeight a g K)) atTop (nhds 0) := by
    have hw := waitWeight_R_tendsto_zero ha0 hg0.le hga hR.le haR
    simpa using hw.const_mul ((1 / m.ωr) * (1 - g) * (m.η / m.ζ) * ε)
  refine squeeze_zero (fun K => ?_) (fun K => hupper K) hlim
  exact waitHier_metricVL_sub_nonneg hd m hζ hξ hη hr hp hV0 (by positivity)


/-- for `a, g ≤ r` the wait weight is at most `(K + 1) r^K`. -/
theorem waitWeight_le_of_le {a g r : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (har : a ≤ r) (hgr : g ≤ r)
    (K : ℕ) : waitWeight a g K ≤ ((K : ℝ) + 1) * r ^ K := by
  have hr : 0 ≤ r := le_trans ha har
  rw [waitWeight]
  calc ∑ t ∈ Finset.range (K + 1), g ^ t * a ^ (K - t)
      ≤ ∑ _t ∈ Finset.range (K + 1), r ^ K := by
        refine Finset.sum_le_sum fun t ht => ?_
        have htK : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        calc g ^ t * a ^ (K - t)
            ≤ r ^ t * r ^ (K - t) :=
              mul_le_mul (pow_le_pow_left₀ hg hgr t) (pow_le_pow_left₀ ha har (K - t))
                (pow_nonneg ha _) (pow_nonneg hr _)
          _ = r ^ (t + (K - t)) := by rw [← pow_add]
          _ = r ^ K := by rw [Nat.add_sub_cancel' htK]
    _ = ((K : ℝ) + 1) * r ^ K := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- the wait weight tends to 0 when `a < 1` and `g < 1`. -/
theorem waitWeight_tendsto_zero {a g : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hg0 : 0 ≤ g)
    (hg1 : g < 1) :
    Tendsto (fun K : ℕ => waitWeight a g K) atTop (nhds 0) := by
  have hr0 : 0 ≤ max a g := le_trans ha0 (le_max_left _ _)
  have hr1 : max a g < 1 := max_lt ha1 hg1
  have hlim : Tendsto (fun K : ℕ => ((K : ℝ) + 1) * (max a g) ^ K) atTop (nhds 0) := by
    have h1 := tendsto_self_mul_const_pow_of_lt_one hr0 hr1
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    simpa [add_mul, one_mul] using h1.add h2
  refine squeeze_zero (fun K => ?_) (fun K => ?_) hlim
  · rw [waitWeight]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg hg0 _) (pow_nonneg ha0 _)
  · exact waitWeight_le_of_le ha0 hg0 (le_max_left _ _) (le_max_right _ _) K

/-- **The value of a fixed asset released at the edge tends to 0** when `a < 1`: raising the
continuation count at the edge by `δ ≥ 0` lowers `V_L` at the start of the wait by an amount
that tends to 0 with the length `K` of the wait. -/
theorem waitHier_asset_value_tendsto_zero_fixed {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : m.p₀ = 1)
    {V0 δ Lx : ℝ} (hV0 : 1 ≤ V0) (hδ : 0 ≤ δ)
    (ha1 : expFactor m.ωH d ^ m.ζ < 1) :
    Tendsto (fun K : ℕ =>
      (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
        (waitHier K d).metricVL m (fun _ _ => V0 + δ) (fun _ => Lx) [⟨(), 0⟩])
      atTop (nhds 0) := by
  set a := expFactor m.ωH d ^ m.ζ with ha_def
  set g := expFactor m.ωr d with hg_def
  have ha0 : 0 ≤ a := (Real.rpow_pos_of_pos (Real.exp_pos _) _).le
  have hg0 : 0 < g := Real.exp_pos _
  have hg1 : g < 1 := expFactor_lt_one hr hd
  have hlim : Tendsto (fun K : ℕ =>
      (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * δ * waitWeight a g K) atTop (nhds 0) := by
    have hw := waitWeight_tendsto_zero ha0 ha1 hg0.le hg1
    simpa using hw.const_mul ((1 / m.ωr) * (1 - g) * (m.η / m.ζ) * δ)
  refine squeeze_zero (fun K => ?_) (fun K => ?_) hlim
  · exact waitHier_metricVL_sub_nonneg hd m hζ hξ hη hr hp hV0 hδ
  · have h := waitHier_metricVL_sub_le (K := K) hd m hζ hξ hη hr hp (V0 := V0) (δ := δ) (Lx := Lx)
      hV0 hδ ha1
    calc (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
          (waitHier K d).metricVL m (fun _ _ => V0 + δ) (fun _ => Lx) [⟨(), 0⟩]
        ≤ (1 / m.ωr) * (1 - expFactor m.ωr d) * (m.η / m.ζ) * δ *
            (waitWeight (expFactor m.ωH d ^ m.ζ) (expFactor m.ωr d) K -
              (expFactor m.ωr d) ^ K) := h
      _ = (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * δ * (waitWeight a g K - g ^ K) := by
            rw [← hg_def, ← ha_def]
      _ ≤ (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * δ * waitWeight a g K := by
            have h1 : waitWeight a g K - g ^ K ≤ waitWeight a g K := by
              linarith [pow_nonneg hg0.le K]
            exact mul_le_mul_of_nonneg_left h1 (by positivity)


/-- for `0 < a < g`, `waitWeight a g K − g^K ≤ a/(g − a) g^K`. -/
theorem waitWeight_sub_pow_le {a g : ℝ} (ha : 0 < a) (hag : a < g) (K : ℕ) :
    waitWeight a g K - g ^ K ≤ a / (g - a) * g ^ K := by
  have hg : g ≠ 0 := (ha.trans hag).ne'
  have hgeom := geomTail_a_div_g_le ha hag K
  calc waitWeight a g K - g ^ K
      = g ^ K * geomTail (a / g) K := by rw [g_pow_geomTail_eq hg K]
    _ ≤ g ^ K * (a / (g - a)) :=
        mul_le_mul_of_nonneg_left hgeom (pow_nonneg (ha.trans hag).le K)
    _ = a / (g - a) * g ^ K := by ring

/-- **An asset below the critical growth rate is worth nothing when `a < g`**: for `a < g` and
`R g < 1`, the value of an asset of amount `ε R^K` released at the edge tends to 0 with `K`. -/
theorem waitHier_asset_value_tendsto_zero_lt {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : m.p₀ = 1)
    {V0 ε Lx : ℝ} (hV0 : 1 ≤ V0) (hε : 0 ≤ ε) {R : ℝ} (hR : 0 < R)
    (hag : expFactor m.ωH d ^ m.ζ < expFactor m.ωr d)
    (hRg : R * expFactor m.ωr d < 1) :
    Tendsto (fun K : ℕ =>
      (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
        (waitHier K d).metricVL m (fun _ _ => V0 + ε * R ^ K) (fun _ => Lx) [⟨(), 0⟩])
      atTop (nhds 0) := by
  set a := expFactor m.ωH d ^ m.ζ with ha_def
  set g := expFactor m.ωr d with hg_def
  have ha0 : 0 < a := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hg0 : 0 < g := Real.exp_pos _
  have hg1 : g < 1 := expFactor_lt_one hr hd
  have ha1 : a < 1 := hag.trans hg1
  have hlim : Tendsto (fun K : ℕ => R ^ K * g ^ K) atTop (nhds 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hR.le hg0.le) hRg
    simpa [mul_pow] using h
  have hlim2 : Tendsto (fun K : ℕ =>
      (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * ε * (a / (g - a)) * (R ^ K * g ^ K)) atTop (nhds 0) := by
    simpa using hlim.const_mul ((1 / m.ωr) * (1 - g) * (m.η / m.ζ) * ε * (a / (g - a)))
  refine squeeze_zero (fun K => ?_) (fun K => ?_) hlim2
  · exact waitHier_metricVL_sub_nonneg hd m hζ hξ hη hr hp hV0 (by positivity)
  · have h := waitHier_metricVL_sub_le (K := K) hd m hζ hξ hη hr hp (V0 := V0)
      (δ := ε * R ^ K) (Lx := Lx) hV0 (by positivity : (0 : ℝ) ≤ ε * R ^ K) ha1
    have hw := waitWeight_sub_pow_le ha0 hag K
    calc (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
          (waitHier K d).metricVL m (fun _ _ => V0 + ε * R ^ K) (fun _ => Lx) [⟨(), 0⟩]
        ≤ (1 / m.ωr) * (1 - expFactor m.ωr d) * (m.η / m.ζ) * (ε * R ^ K) *
            (waitWeight (expFactor m.ωH d ^ m.ζ) (expFactor m.ωr d) K -
              (expFactor m.ωr d) ^ K) := h
      _ = (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * (ε * R ^ K) * (waitWeight a g K - g ^ K) := by
            rw [← hg_def, ← ha_def]
      _ ≤ (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * (ε * R ^ K) * (a / (g - a) * g ^ K) := by
            apply mul_le_mul_of_nonneg_left hw
            positivity
      _ = (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * ε * (a / (g - a)) * (R ^ K * g ^ K) := by ring


/-! ### General unit of volume `p₀` -/

/-- the term of the single waypoint of the mere wait for a general unit of volume `p₀`:
`p₀^(ζ−1) * expFactor ωH d ^ ζ`. -/
theorem waitModel_wayTerm_gen (K : ℕ) (d : ℝ) (ζ ωH p₀ : ℝ) (hp : 0 < p₀) (x : ℕ) :
    (waitModel K d).wayTerm (termReal ζ) p₀ (expFactor ωH) () x ((none : Option Unit), x + 1) =
      p₀ ^ (ζ - 1) * expFactor ωH d ^ ζ := by
  have hw : (waitModel K d).wayW () ((none : Option Unit), x + 1) = 1 := by
    simp [WayModel.wayW, waitModel]
  have hq : (waitModel K d).aimQ (expFactor ωH) () x ((none : Option Unit), x + 1) =
      expFactor ωH d := by
    show Meas.expect (Meas.pure d) (expFactor ωH) = expFactor ωH d
    exact Meas.expect_pure _ _
  rw [WayModel.wayTerm, hw, hq, termReal]
  have hbase : (1 / p₀ : ℝ) ^ (1 - ζ) = p₀ ^ (ζ - 1) := by
    rw [one_div, Real.rpow_def_of_pos (inv_pos.2 hp), Real.rpow_def_of_pos hp]
    rw [show Real.log p₀⁻¹ * (1 - ζ) = Real.log p₀ * (ζ - 1) by rw [Real.log_inv]; ring]
  rw [hbase]

/-- the count of the mere wait for a general unit of volume at the edge. -/
theorem waitHier_count_edge_gen (K : ℕ) (d : ℝ) (ζ ωH p₀ : ℝ)
    (Vbar : Unit → Sit Unit (fun _ => ℕ) → ℝ) :
    (waitHier K d).count (termReal ζ) p₀ (expFactor ωH) Vbar () [⟨(), K⟩] = Vbar () [⟨(), K⟩] := by
  refine (waitHier K d).count_edge (termReal ζ) p₀ (expFactor ωH) Vbar () ?_ ?_
  · exact Hierarchy.single_hand_one (waitModel K d) (fun _ => 1) ⟨(), K⟩
  · show (waitModel K d).terminal K = true
    exact waitModel_terminal K d K (le_refl K)

/-- the step of the count of the mere wait for a general unit of volume. -/
theorem waitHier_count_step_gen (K : ℕ) (d : ℝ) (ζ ωH p₀ : ℝ) (hp : 0 < p₀)
    (Vbar : Unit → Sit Unit (fun _ => ℕ) → ℝ) (x : ℕ) (hx : x < K) :
    (waitHier K d).count (termReal ζ) p₀ (expFactor ωH) Vbar () [⟨(), x⟩] =
      1 + (p₀ ^ (ζ - 1) * expFactor ωH d ^ ζ) *
        (waitHier K d).count (termReal ζ) p₀ (expFactor ωH) Vbar () [⟨(), x + 1⟩] := by
  have hh : (waitHier K d).hand [⟨(), x⟩] = none :=
    Hierarchy.single_hand_one (waitModel K d) (fun _ => 1) ⟨(), x⟩
  have ht : ((waitHier K d).model ()).terminal x = false := waitModel_terminal_ne K d x (by omega)
  rw [(waitHier K d).count_move (waitHier_lawful K d).hand (waitHier_lawful K d).way
    (termReal ζ) p₀ (expFactor ωH) Vbar () hh ht]
  simp only [waitHier, Hierarchy.single]
  rw [waitModel_ways K d x (by omega), Finset.sum_singleton, waitModel_wayTerm_gen K d ζ ωH p₀ hp x]

/-- **The count of a mere wait for a general unit of volume**: `V x = waitCount a V0 (K − x)` with
`a = p₀^(ζ−1) * expFactor ωH d ^ ζ`. -/
theorem waitHier_count_gen_aux (K : ℕ) (d : ℝ) (ζ ωH p₀ : ℝ) (hp : 0 < p₀)
    (Vbar : Unit → Sit Unit (fun _ => ℕ) → ℝ) :
    ∀ j x : ℕ, x + j = K →
      (waitHier K d).count (termReal ζ) p₀ (expFactor ωH) Vbar () [⟨(), x⟩] =
        waitCount (p₀ ^ (ζ - 1) * expFactor ωH d ^ ζ) (Vbar () [⟨(), K⟩]) j := by
  intro j
  induction j with
  | zero =>
    intro x hx
    have hxK : x = K := by omega
    rw [hxK]
    simpa [waitCount] using waitHier_count_edge_gen K d ζ ωH p₀ Vbar
  | succ j ih =>
    intro x hx
    have hlt : x < K := by omega
    rw [waitHier_count_step_gen K d ζ ωH p₀ hp Vbar x hlt]
    rw [ih (x + 1) (by omega), waitCount_succ]

theorem waitHier_count_gen (K : ℕ) (d : ℝ) (ζ ωH p₀ : ℝ) (hp : 0 < p₀)
    (Vbar : Unit → Sit Unit (fun _ => ℕ) → ℝ) (x : ℕ) (hx : x ≤ K) :
    (waitHier K d).count (termReal ζ) p₀ (expFactor ωH) Vbar () [⟨(), x⟩] =
      waitCount (p₀ ^ (ζ - 1) * expFactor ωH d ^ ζ) (Vbar () [⟨(), K⟩]) (K - x) :=
  waitHier_count_gen_aux K d ζ ωH p₀ hp Vbar (K - x) x (by omega)

/-- **The count `V` of the metric on a mere wait with a general unit of volume**. -/
theorem waitHier_metricV_gen (K : ℕ) (d : ℝ) (m : MetricPar) (hp : 0 < m.p₀)
    (Vbar : Unit → Sit Unit (fun _ => ℕ) → ℝ) (x : ℕ) (hx : x ≤ K) :
    (waitHier K d).metricV m Vbar () [⟨(), x⟩] =
      waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) (Vbar () [⟨(), K⟩]) (K - x) := by
  unfold Hierarchy.metricV
  exact waitHier_count_gen K d m.ζ m.ωH m.p₀ hp Vbar x hx


/-- the powerlessness of the metric on a mere wait for a general unit of volume, without
logarithms: `V^(−η/ζ)`. -/
theorem waitHier_metricVL_eq_lowCount_gen (K : ℕ) (d : ℝ) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : 0 < m.p₀)
    (Vbar : Unit → Sit Unit (fun _ => ℕ) → ℝ) (hV : ∀ h s, 1 ≤ Vbar h s)
    (VLbar : Sit Unit (fun _ => ℕ) → ℝ) :
    (waitHier K d).metricVL m Vbar VLbar =
      (waitHier K d).lowCount
        (fun s => (waitHier K d).metricV m Vbar () s ^ (-(m.η / m.ζ)))
        (stayExp m.ωr) (expFactor m.ωr) VLbar := by
  have hl := waitHier_lawful K d
  have hs := waitHier_sound K d
  rw [Hierarchy.metricVL_eq hl hs hp.le hV]
  congr 1
  funext s
  have h1 : 0 < (waitHier K d).metricV m Vbar () s :=
    zero_lt_one.trans_le (Hierarchy.one_le_metricV hl hs hp.le hV () s)
  unfold lowWeight lowAgg
  rw [Fintype.sum_unique]
  show (1 * (waitHier K d).metricV m Vbar () s ^ (-(m.ξ / m.ζ))) ^ (m.η / m.ξ) = _
  rw [one_mul, ← Real.rpow_mul h1.le]
  congr 1
  field_simp

/-- **The powerlessness count `V_L` of the metric on a mere wait for a general unit of volume**:
at state `x ≤ K`, `V_L x = stayExp ω_r d * ∑_{t < K − x} g^t * V(x + t)^(−η/ζ) + g^(K − x)
VLbar K`, with `g = expFactor ω_r d` and `V = metricV`. -/
theorem waitHier_metricVL_gen (K : ℕ) (d : ℝ) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : 0 < m.p₀)
    (Vbar : Unit → Sit Unit (fun _ => ℕ) → ℝ) (hV : ∀ h s, 1 ≤ Vbar h s)
    (VLbar : Sit Unit (fun _ => ℕ) → ℝ) (x : ℕ) (hx : x ≤ K) :
    (waitHier K d).metricVL m Vbar VLbar [⟨(), x⟩] =
      stayExp m.ωr d * (∑ t ∈ Finset.range (K - x),
        (expFactor m.ωr d) ^ t *
          waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) (Vbar () [⟨(), K⟩])
            (K - (x + t)) ^ (-(m.η / m.ζ))) +
        (expFactor m.ωr d) ^ (K - x) * VLbar [⟨(), K⟩] := by
  rw [waitHier_metricVL_eq_lowCount_gen K d m hζ hξ hη hp Vbar hV VLbar,
    waitHier_lowCount K d _ (stayExp m.ωr) (expFactor m.ωr) VLbar x hx]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hxt : x + t ≤ K := by
    have := Finset.mem_range.mp ht
    omega
  rw [waitHier_metricV_gen K d m hp Vbar (x + t) hxt]


theorem waitHier_metricVL_sub_gen (K : ℕ) (d : ℝ) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : 0 < m.p₀)
    (Vbar₁ Vbar₂ : Unit → Sit Unit (fun _ => ℕ) → ℝ)
    (hV₁ : ∀ h s, 1 ≤ Vbar₁ h s) (hV₂ : ∀ h s, 1 ≤ Vbar₂ h s)
    (VLbar₁ VLbar₂ : Sit Unit (fun _ => ℕ) → ℝ) :
    (waitHier K d).metricVL m Vbar₁ VLbar₁ [⟨(), 0⟩] -
        (waitHier K d).metricVL m Vbar₂ VLbar₂ [⟨(), 0⟩] =
      (expFactor m.ωr d) ^ K *
        (promiseSum (1 / m.ωr) (expFactor m.ωr d) (m.η / m.ζ)
          (waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) (Vbar₁ () [⟨(), K⟩]))
          (waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) (Vbar₂ () [⟨(), K⟩])) K +
        (VLbar₁ [⟨(), K⟩] - VLbar₂ [⟨(), K⟩])) := by
  have h1 := waitHier_metricVL_gen K d m hζ hξ hη hp Vbar₁ hV₁ VLbar₁ 0 (Nat.zero_le K)
  have h2 := waitHier_metricVL_gen K d m hζ hξ hη hp Vbar₂ hV₂ VLbar₂ 0 (Nat.zero_le K)
  simp only [Nat.sub_zero, zero_add] at h1 h2
  rw [h1, h2]
  have hg0 : expFactor m.ωr d ≠ 0 := by simp [expFactor]
  have hS : (∑ t ∈ Finset.range K,
        (expFactor m.ωr d) ^ t *
          waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) (Vbar₁ () [⟨(), K⟩]) (K - t) ^ (-(m.η / m.ζ))) -
      (∑ t ∈ Finset.range K,
        (expFactor m.ωr d) ^ t *
          waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) (Vbar₂ () [⟨(), K⟩]) (K - t) ^ (-(m.η / m.ζ))) =
      (expFactor m.ωr d) ^ K *
        (∑ t ∈ Finset.range K, ((expFactor m.ωr d)⁻¹) ^ (t + 1) *
          (waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) (Vbar₁ () [⟨(), K⟩]) (t + 1) ^ (-(m.η / m.ζ)) -
            waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) (Vbar₂ () [⟨(), K⟩]) (t + 1) ^ (-(m.η / m.ζ)))) := by
    rw [← Finset.sum_sub_distrib]
    have e : ∀ t ∈ Finset.range K,
        (expFactor m.ωr d) ^ t *
          waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) (Vbar₁ () [⟨(), K⟩]) (K - t) ^ (-(m.η / m.ζ)) -
        (expFactor m.ωr d) ^ t *
          waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) (Vbar₂ () [⟨(), K⟩]) (K - t) ^ (-(m.η / m.ζ)) =
        (expFactor m.ωr d) ^ t *
          (waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) (Vbar₁ () [⟨(), K⟩]) (K - t) ^ (-(m.η / m.ζ)) -
            waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) (Vbar₂ () [⟨(), K⟩]) (K - t) ^
              (-(m.η / m.ζ))) := by
      intro t _; ring
    rw [Finset.sum_congr rfl e]
    exact sum_range_mul_pow_inv hg0 K (fun j =>
      waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) (Vbar₁ () [⟨(), K⟩]) j ^ (-(m.η / m.ζ)) -
        waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) (Vbar₂ () [⟨(), K⟩]) j ^ (-(m.η / m.ζ)))
  unfold stayExp promiseSum lossAt
  linear_combination ((1 - expFactor m.ωr d) / m.ωr) * hS

theorem waitHier_metricVL_sub_const_gen (K : ℕ) (d : ℝ) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : 0 < m.p₀)
    {Vx0 Vy0 Lx Ly : ℝ} (hVx : 1 ≤ Vx0) (hVy : 1 ≤ Vy0) :
    (waitHier K d).metricVL m (fun _ _ => Vx0) (fun _ => Lx) [⟨(), 0⟩] -
        (waitHier K d).metricVL m (fun _ _ => Vy0) (fun _ => Ly) [⟨(), 0⟩] =
      (expFactor m.ωr d) ^ K *
        (promiseSum (1 / m.ωr) (expFactor m.ωr d) (m.η / m.ζ)
          (waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) Vx0)
          (waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) Vy0) K + (Lx - Ly)) := by
  have h := waitHier_metricVL_sub_gen K d m hζ hξ hη hp (fun _ _ => Vx0) (fun _ _ => Vy0)
    (fun _ _ => hVx) (fun _ _ => hVy) (fun _ => Lx) (fun _ => Ly)
  simpa using h


theorem waitHier_promise_not_pays_gen {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : 0 < m.p₀)
    (hag : m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ < expFactor m.ωr d)
    {Vx0 Vy0 Lx Ly : ℝ} (hVx : 1 ≤ Vx0) (hVy : 1 ≤ Vy0) (hVxy : Vx0 ≤ Vy0)
    (hloss : (1 / m.ωr) * (1 - expFactor m.ωr d) * (m.η / m.ζ) * (Vy0 - Vx0) *
        (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ / (expFactor m.ωr d - m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ)) ≤ Ly - Lx)
    (K : ℕ) :
    (waitHier K d).metricVL m (fun _ _ => Vx0) (fun _ => Lx) [⟨(), 0⟩] ≤
      (waitHier K d).metricVL m (fun _ _ => Vy0) (fun _ => Ly) [⟨(), 0⟩] := by
  set a := m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ
  set g := expFactor m.ωr d
  set θ := m.η / m.ζ
  have ha0 : 0 < a := mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  have hg0 : 0 < g := Real.exp_pos _
  have hg1 : g < 1 := expFactor_lt_one hr hd
  have ha1 : a < 1 := hag.trans hg1
  have hθ : 0 < θ := div_pos hη hζ
  have hΔ : 0 ≤ Vy0 - Vx0 := sub_nonneg.2 hVxy
  have hbound : promiseSum (1 / m.ωr) g θ (waitCount a Vx0) (waitCount a Vy0) K ≤
      (1 / m.ωr) * (1 - g) * θ * (Vy0 - Vx0) * (a / (g - a)) := by
    refine promiseSum_le_of_lt (κ := 1 / m.ωr) (g := g) (θ := θ)
      (M := 1 / (1 - a) + Vy0) (Δ := Vy0 - Vx0) (a := a) ?_ ha0 hag hg1 hθ hΔ ?_ ?_ ?_
    · exact div_pos zero_lt_one hr |>.le
    · intro j _ _
      exact one_le_waitCount ha0.le hVx j
    · intro j _ _
      have := waitCount_sub a Vx0 Vy0 j
      simpa using this
    · intro j _ _
      exact waitCount_le_of_lt_one ha0.le ha1 hVy j
  have hid := waitHier_metricVL_sub_const_gen K d m hζ hξ hη hp hVx hVy (Lx := Lx) (Ly := Ly)
  have hgk : 0 < g ^ K := pow_pos hg0 K
  have hle : promiseSum (1 / m.ωr) g θ (waitCount a Vx0) (waitCount a Vy0) K ≤ Ly - Lx :=
    hbound.trans hloss
  have hnonpos : g ^ K * (promiseSum (1 / m.ωr) g θ (waitCount a Vx0) (waitCount a Vy0) K +
      (Lx - Ly)) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos hgk.le
    linarith
  rw [← sub_nonpos]
  rw [hid]
  exact hnonpos

theorem waitHier_promise_pays_eventually_gen {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : 0 < m.p₀)
    (hga : expFactor m.ωr d ≤ m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ)
    (ha1 : m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ < 1)
    {Vx0 Vy0 Lx : ℝ} (hVx : 1 ≤ Vx0) (hVy : 1 ≤ Vy0) (hVxy : Vx0 < Vy0) (c : ℝ) :
    ∃ K0 : ℕ, ∀ K ≥ K0,
      (waitHier K d).metricVL m (fun _ _ => Vy0) (fun _ => c + Lx) [⟨(), 0⟩] <
        (waitHier K d).metricVL m (fun _ _ => Vx0) (fun _ => Lx) [⟨(), 0⟩] := by
  set a := m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ
  set g := expFactor m.ωr d
  set θ := m.η / m.ζ
  have ha0 : 0 < a := mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  have hg0 : 0 < g := Real.exp_pos _
  have hg1 : g < 1 := expFactor_lt_one hr hd
  have hθ : 0 < θ := div_pos hη hζ
  have hΔ : 0 < Vy0 - Vx0 := sub_pos.2 hVxy
  have hlim : Tendsto
      (fun K : ℕ => promiseSum (1 / m.ωr) g θ (waitCount a Vx0) (waitCount a Vy0) K)
      atTop atTop := by
    refine promiseSum_tendsto_atTop_of_ge (κ := 1 / m.ωr) (g := g) (θ := θ)
      (M := 1 / (1 - a) + Vy0) (Δ := Vy0 - Vx0) (a := a) ?_ hg0 hg1 hθ ?_ hΔ hga ha0 ?_ ?_ ?_
    · exact div_pos zero_lt_one hr
    · have : 0 ≤ 1 / (1 - a) := by positivity
      linarith
    · intro j _
      exact one_le_waitCount ha0.le hVx j
    · intro j _
      have := waitCount_sub a Vx0 Vy0 j
      simpa using this
    · intro j _
      exact waitCount_le_of_lt_one ha0.le ha1 hVy j
  have hev : ∀ᶠ K : ℕ in atTop,
      c < promiseSum (1 / m.ωr) g θ (waitCount a Vx0) (waitCount a Vy0) K :=
    hlim.eventually (Ioi_mem_atTop c)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K0, hK0⟩ := hev
  refine ⟨K0, fun K hK => ?_⟩
  have hid := waitHier_metricVL_sub_const_gen K d m hζ hξ hη hp hVx hVy (Lx := Lx) (Ly := c + Lx)
  have hgk : 0 < g ^ K := pow_pos hg0 K
  have hgt : c < promiseSum (1 / m.ωr) g θ (waitCount a Vx0) (waitCount a Vy0) K := hK0 K hK
  have hpos : 0 < (waitHier K d).metricVL m (fun _ _ => Vx0) (fun _ => Lx) [⟨(), 0⟩] -
      (waitHier K d).metricVL m (fun _ _ => Vy0) (fun _ => c + Lx) [⟨(), 0⟩] := by
    rw [hid]
    apply mul_pos hgk
    linarith
  linarith




theorem waitHier_metricVL_pos_gen {K : ℕ} {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : 0 < m.p₀)
    (Vbar : Unit → Sit Unit (fun _ => ℕ) → ℝ) (hV : ∀ h s, 1 ≤ Vbar h s)
    (VLbar : Sit Unit (fun _ => ℕ) → ℝ) (hL : 0 < VLbar [⟨(), K⟩]) :
    0 < (waitHier K d).metricVL m Vbar VLbar [⟨(), 0⟩] := by
  have hg0 : 0 < expFactor m.ωr d := Real.exp_pos _
  have hg1 : expFactor m.ωr d < 1 := expFactor_lt_one hr hd
  have hstay : 0 < stayExp m.ωr d := div_pos (sub_pos.2 hg1) hr
  rw [waitHier_metricVL_gen K d m hζ hξ hη hp Vbar hV VLbar 0 (Nat.zero_le K)]
  simp only [Nat.sub_zero, zero_add]
  have hS : 0 ≤ ∑ t ∈ Finset.range K, (expFactor m.ωr d) ^ t *
      waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) (Vbar () [⟨(), K⟩]) (K - t) ^ (-(m.η / m.ζ)) := by
    refine Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg hg0.le _) ?_
    exact (Real.rpow_pos_of_pos (by
      have := one_le_waitCount (a := m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ)
        (mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos (Real.exp_pos _) _)).le (hV () [⟨(), K⟩]) (K - t)
      linarith) _).le
  have h1 : 0 ≤ stayExp m.ωr d * (∑ t ∈ Finset.range K, (expFactor m.ωr d) ^ t *
      waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) (Vbar () [⟨(), K⟩]) (K - t) ^ (-(m.η / m.ζ))) :=
    mul_nonneg hstay.le hS
  have h2 : 0 < (expFactor m.ωr d) ^ K * VLbar [⟨(), K⟩] := mul_pos (pow_pos hg0 K) hL
  linarith



theorem waitHier_metricL_lt_of_metricVL_lt_gen {K : ℕ} {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : 0 < m.p₀)
    (Vbar_x Vbar_y : Unit → Sit Unit (fun _ => ℕ) → ℝ)
    (hVx : ∀ h s, 1 ≤ Vbar_x h s) (hVy : ∀ h s, 1 ≤ Vbar_y h s)
    (VLbar_x VLbar_y : Sit Unit (fun _ => ℕ) → ℝ)
    (hLx : 0 < VLbar_x [⟨(), K⟩]) (hLy : 0 < VLbar_y [⟨(), K⟩])
    (hlt : (waitHier K d).metricVL m Vbar_y VLbar_y [⟨(), 0⟩] <
      (waitHier K d).metricVL m Vbar_x VLbar_x [⟨(), 0⟩]) :
    (waitHier K d).metricL m Vbar_x VLbar_x [⟨(), 0⟩] <
      (waitHier K d).metricL m Vbar_y VLbar_y [⟨(), 0⟩] := by
  have hg0 : 0 < expFactor m.ωr d := Real.exp_pos _
  have hg1 : expFactor m.ωr d < 1 := expFactor_lt_one hr hd
  have hstay : 0 < stayExp m.ωr d := div_pos (sub_pos.2 hg1) hr
  have hpos : ∀ (Vbar : Unit → Sit Unit (fun _ => ℕ) → ℝ) (VLbar : Sit Unit (fun _ => ℕ) → ℝ),
      (∀ h s, 1 ≤ Vbar h s) → 0 < VLbar [⟨(), K⟩] →
        0 < (waitHier K d).metricVL m Vbar VLbar [⟨(), 0⟩] := by
    intro Vbar VLbar hV hL
    rw [waitHier_metricVL_gen K d m hζ hξ hη hp Vbar hV VLbar 0 (Nat.zero_le K)]
    simp only [Nat.sub_zero, zero_add]
    have hS : 0 ≤ ∑ t ∈ Finset.range K, (expFactor m.ωr d) ^ t *
        waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) (Vbar () [⟨(), K⟩]) (K - t) ^ (-(m.η / m.ζ)) := by
      refine Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg hg0.le _) ?_
      exact (Real.rpow_pos_of_pos (by
        have := one_le_waitCount (a := m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ)
          (mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos (Real.exp_pos _) _)).le (hV () [⟨(), K⟩]) (K - t)
        linarith) _).le
    have h1 : 0 ≤ stayExp m.ωr d * (∑ t ∈ Finset.range K, (expFactor m.ωr d) ^ t *
        waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) (Vbar () [⟨(), K⟩]) (K - t) ^ (-(m.η / m.ζ))) :=
      mul_nonneg hstay.le hS
    have h2 : 0 < (expFactor m.ωr d) ^ K * VLbar [⟨(), K⟩] := mul_pos (pow_pos hg0 K) hL
    linarith
  have hpos_x := hpos Vbar_x VLbar_x hVx hLx
  have hpos_y := hpos Vbar_y VLbar_y hVy hLy
  unfold Hierarchy.metricL levelL
  have hlog := Real.logb_lt_logb one_lt_two hpos_y hlt
  have hη' : 0 < 1 / m.η := one_div_pos.2 hη
  nlinarith



theorem waitHier_metricL_le_of_metricVL_le_gen {K : ℕ} {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : 0 < m.p₀)
    (Vbar_x Vbar_y : Unit → Sit Unit (fun _ => ℕ) → ℝ)
    (hVx : ∀ h s, 1 ≤ Vbar_x h s) (hVy : ∀ h s, 1 ≤ Vbar_y h s)
    (VLbar_x VLbar_y : Sit Unit (fun _ => ℕ) → ℝ)
    (hLx : 0 < VLbar_x [⟨(), K⟩]) (hLy : 0 < VLbar_y [⟨(), K⟩])
    (hle : (waitHier K d).metricVL m Vbar_y VLbar_y [⟨(), 0⟩] ≤
      (waitHier K d).metricVL m Vbar_x VLbar_x [⟨(), 0⟩]) :
    (waitHier K d).metricL m Vbar_x VLbar_x [⟨(), 0⟩] ≤
      (waitHier K d).metricL m Vbar_y VLbar_y [⟨(), 0⟩] := by
  have hpos_x := waitHier_metricVL_pos_gen hd m hζ hξ hη hr hp Vbar_x hVx VLbar_x hLx
  have hpos_y := waitHier_metricVL_pos_gen hd m hζ hξ hη hr hp Vbar_y hVy VLbar_y hLy
  unfold Hierarchy.metricL levelL
  have hlog := Real.logb_le_logb_of_le one_lt_two hpos_y hle
  have hη' : 0 < 1 / m.η := one_div_pos.2 hη
  nlinarith




theorem waitHier_metricVL_sub_le_gen {K : ℕ} {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : 0 < m.p₀)
    {V0 δ Lx : ℝ} (hV0 : 1 ≤ V0) (hδ : 0 ≤ δ)
    (ha1 : m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ < 1) :
    (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
      (waitHier K d).metricVL m (fun _ _ => V0 + δ) (fun _ => Lx) [⟨(), 0⟩] ≤
        (1 / m.ωr) * (1 - expFactor m.ωr d) * (m.η / m.ζ) * δ *
          (waitWeight (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) (expFactor m.ωr d) K -
            (expFactor m.ωr d) ^ K) := by
  set a := m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ with ha_def
  set g := expFactor m.ωr d with hg_def
  have ha0 : 0 < a := mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  have hg0 : 0 < g := Real.exp_pos _
  have hg1 : g < 1 := expFactor_lt_one hr hd
  have hθ0 : 0 < m.η / m.ζ := div_pos hη hζ
  have hκ0 : 0 ≤ 1 / m.ωr := (one_div_pos.2 hr).le
  have hsub := waitHier_metricVL_sub_const_gen K d m hζ hξ hη hp
    (Vx0 := V0) (Vy0 := V0 + δ) (Lx := Lx) (Ly := Lx) hV0 (by linarith)
  have hbound := (promiseSum_bounds (κ := 1 / m.ωr) (g := g) (θ := m.η / m.ζ)
      (M := 1 / (1 - a) + (V0 + δ)) (Δ := δ) (a := a) hκ0 hg0 hg1 hθ0 hδ ha0.le
      (fun j hj _ => one_le_waitCount ha0.le hV0 j)
      (by intro j _ _; have := waitCount_sub a V0 (V0 + δ) j; simpa using this)
      (fun j _ _ => waitCount_le_of_lt_one ha0.le ha1 (by linarith) j)
      (K := K)).2
  have hsub' : (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
      (waitHier K d).metricVL m (fun _ _ => V0 + δ) (fun _ => Lx) [⟨(), 0⟩] =
        g ^ K * promiseSum (1 / m.ωr) g (m.η / m.ζ) (waitCount a V0)
          (waitCount a (V0 + δ)) K := by
    rw [hsub]
    simp only [sub_self, add_zero]
    rw [← hg_def, ← ha_def]
  rw [hsub']
  calc g ^ K * promiseSum (1 / m.ωr) g (m.η / m.ζ) (waitCount a V0)
        (waitCount a (V0 + δ)) K
      ≤ g ^ K * ((1 / m.ωr) * (1 - g) * (m.η / m.ζ) * δ * geomTail (a / g) K) :=
        mul_le_mul_of_nonneg_left hbound (pow_nonneg hg0.le K)
    _ = (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * δ * (g ^ K * geomTail (a / g) K) := by ring
    _ = (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * δ * (waitWeight a g K - g ^ K) := by
          rw [g_pow_geomTail_eq hg0.ne' K]



theorem waitHier_metricVL_sub_ge_gen {K : ℕ} {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : 0 < m.p₀)
    {V0 δ Lx : ℝ} (hV0 : 1 ≤ V0) (hδ : 0 ≤ δ)
    (ha1 : m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ < 1) :
    (1 / m.ωr) * (1 - expFactor m.ωr d) * (m.η / m.ζ) *
        (1 / (1 - m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) + (V0 + δ)) ^ (-(m.η / m.ζ + 1)) * δ *
        (waitWeight (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) (expFactor m.ωr d) K -
          (expFactor m.ωr d) ^ K) ≤
      (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
        (waitHier K d).metricVL m (fun _ _ => V0 + δ) (fun _ => Lx) [⟨(), 0⟩] := by
  set a := m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ with ha_def
  set g := expFactor m.ωr d with hg_def
  have ha0 : 0 < a := mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  have hg0 : 0 < g := Real.exp_pos _
  have hg1 : g < 1 := expFactor_lt_one hr hd
  have hθ0 : 0 < m.η / m.ζ := div_pos hη hζ
  have hκ0 : 0 ≤ 1 / m.ωr := (one_div_pos.2 hr).le
  have hsub := waitHier_metricVL_sub_const_gen K d m hζ hξ hη hp
    (Vx0 := V0) (Vy0 := V0 + δ) (Lx := Lx) (Ly := Lx) hV0 (by linarith)
  have hbound := (promiseSum_bounds (κ := 1 / m.ωr) (g := g) (θ := m.η / m.ζ)
      (M := 1 / (1 - a) + (V0 + δ)) (Δ := δ) (a := a) hκ0 hg0 hg1 hθ0 hδ ha0.le
      (fun j hj _ => one_le_waitCount ha0.le hV0 j)
      (by intro j _ _; have := waitCount_sub a V0 (V0 + δ) j; simpa using this)
      (fun j _ _ => waitCount_le_of_lt_one ha0.le ha1 (by linarith) j)
      (K := K)).1
  have hsub' : (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
      (waitHier K d).metricVL m (fun _ _ => V0 + δ) (fun _ => Lx) [⟨(), 0⟩] =
        g ^ K * promiseSum (1 / m.ωr) g (m.η / m.ζ) (waitCount a V0)
          (waitCount a (V0 + δ)) K := by
    rw [hsub]
    simp only [sub_self, add_zero]
    rw [← hg_def, ← ha_def]
  rw [hsub']
  calc (1 / m.ωr) * (1 - g) * (m.η / m.ζ) *
        (1 / (1 - a) + (V0 + δ)) ^ (-(m.η / m.ζ + 1)) * δ *
        (waitWeight a g K - g ^ K)
      = g ^ K * ((1 / m.ωr) * (1 - g) * (m.η / m.ζ) *
          (1 / (1 - a) + (V0 + δ)) ^ (-(m.η / m.ζ + 1)) * δ * geomTail (a / g) K) := by
            rw [← g_pow_geomTail_eq hg0.ne' K]; ring
    _ ≤ g ^ K * promiseSum (1 / m.ωr) g (m.η / m.ζ) (waitCount a V0)
          (waitCount a (V0 + δ)) K :=
          mul_le_mul_of_nonneg_left hbound (pow_nonneg hg0.le K)



theorem waitHier_metricVL_sub_nonneg_gen {K : ℕ} {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : 0 < m.p₀)
    {V0 δ Lx : ℝ} (hV0 : 1 ≤ V0) (hδ : 0 ≤ δ) :
    0 ≤ (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
      (waitHier K d).metricVL m (fun _ _ => V0 + δ) (fun _ => Lx) [⟨(), 0⟩] := by
  set a := m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ with ha_def
  set g := expFactor m.ωr d with hg_def
  have ha0 : 0 ≤ a := (mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos (Real.exp_pos _) _)).le
  have hg0 : 0 < g := Real.exp_pos _
  have hθ : 0 < m.η / m.ζ := div_pos hη hζ
  have hκ : 0 ≤ 1 / m.ωr := (one_div_pos.2 hr).le
  have hsub := waitHier_metricVL_sub_const_gen K d m hζ hξ hη hp
    (Vx0 := V0) (Vy0 := V0 + δ) (Lx := Lx) (Ly := Lx) hV0 (by linarith)
  have hsub' : (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
      (waitHier K d).metricVL m (fun _ _ => V0 + δ) (fun _ => Lx) [⟨(), 0⟩] =
        g ^ K * promiseSum (1 / m.ωr) g (m.η / m.ζ) (waitCount a V0)
          (waitCount a (V0 + δ)) K := by
    rw [hsub]
    simp only [sub_self, add_zero]
    rw [← hg_def, ← ha_def]
  rw [hsub', promiseSum]
  refine mul_nonneg (pow_nonneg hg0.le K) ?_
  refine mul_nonneg (mul_nonneg hκ (sub_nonneg.2 (expFactor_lt_one hr hd).le)) ?_
  refine Finset.sum_nonneg fun t _ => ?_
  refine mul_nonneg (pow_nonneg (inv_nonneg.2 hg0.le) _) ?_
  dsimp [lossAt]
  have hle : waitCount a V0 (t + 1) ≤ waitCount a (V0 + δ) (t + 1) :=
    waitCount_mono ha0 (by linarith) (t + 1)
  have hpos : 0 < waitCount a V0 (t + 1) :=
    lt_of_lt_of_le zero_lt_one (one_le_waitCount ha0 hV0 (t + 1))
  have hrp := Real.rpow_le_rpow_of_nonpos hpos hle (by linarith : -(m.η / m.ζ) ≤ 0)
  linarith



theorem waitHier_asset_value_tendsto_zero_gen {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : 0 < m.p₀)
    {V0 ε Lx : ℝ} (hV0 : 1 ≤ V0) (hε : 0 ≤ ε) {R : ℝ} (hR : 0 < R)
    (hga : expFactor m.ωr d ≤ m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ)
    (ha1 : m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ < 1)
    (haR : m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ * R < 1) :
    Tendsto (fun K : ℕ =>
      (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
        (waitHier K d).metricVL m (fun _ _ => V0 + ε * R ^ K) (fun _ => Lx) [⟨(), 0⟩])
      atTop (nhds 0) := by
  set a := m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ with ha_def
  set g := expFactor m.ωr d with hg_def
  have ha0 : 0 ≤ a := (mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos (Real.exp_pos _) _)).le
  have hg0 : 0 < g := Real.exp_pos _
  have hg1 : g < 1 := expFactor_lt_one hr hd
  have hupper : ∀ K : ℕ,
      (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
        (waitHier K d).metricVL m (fun _ _ => V0 + ε * R ^ K) (fun _ => Lx) [⟨(), 0⟩] ≤
      (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * ε * (R ^ K * waitWeight a g K) := by
    intro K
    have h := waitHier_metricVL_sub_le_gen (K := K) hd m hζ hξ hη hr hp (V0 := V0)
      (δ := ε * R ^ K) (Lx := Lx) hV0 (by positivity : (0 : ℝ) ≤ ε * R ^ K) ha1
    calc (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
          (waitHier K d).metricVL m (fun _ _ => V0 + ε * R ^ K) (fun _ => Lx) [⟨(), 0⟩]
        ≤ (1 / m.ωr) * (1 - expFactor m.ωr d) * (m.η / m.ζ) * (ε * R ^ K) *
            (waitWeight (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) (expFactor m.ωr d) K -
              (expFactor m.ωr d) ^ K) := h
      _ = (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * (ε * R ^ K) *
            (waitWeight a g K - g ^ K) := by rw [← hg_def, ← ha_def]
      _ ≤ (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * (ε * R ^ K) * waitWeight a g K := by
            have h1 : waitWeight a g K - g ^ K ≤ waitWeight a g K := by
              linarith [pow_nonneg hg0.le K]
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * ε * (R ^ K * waitWeight a g K) := by ring
  have hlim : Tendsto (fun K : ℕ =>
      (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * ε * (R ^ K * waitWeight a g K)) atTop (nhds 0) := by
    have hw := waitWeight_R_tendsto_zero ha0 hg0.le hga hR.le haR
    simpa using hw.const_mul ((1 / m.ωr) * (1 - g) * (m.η / m.ζ) * ε)
  refine squeeze_zero (fun K => ?_) (fun K => hupper K) hlim
  exact waitHier_metricVL_sub_nonneg_gen hd m hζ hξ hη hr hp hV0 (by positivity)



theorem waitHier_asset_value_tendsto_zero_fixed_gen {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : 0 < m.p₀)
    {V0 δ Lx : ℝ} (hV0 : 1 ≤ V0) (hδ : 0 ≤ δ)
    (ha1 : m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ < 1) :
    Tendsto (fun K : ℕ =>
      (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
        (waitHier K d).metricVL m (fun _ _ => V0 + δ) (fun _ => Lx) [⟨(), 0⟩])
      atTop (nhds 0) := by
  set a := m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ with ha_def
  set g := expFactor m.ωr d with hg_def
  have ha0 : 0 ≤ a := (mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos (Real.exp_pos _) _)).le
  have hg0 : 0 < g := Real.exp_pos _
  have hg1 : g < 1 := expFactor_lt_one hr hd
  have hlim : Tendsto (fun K : ℕ =>
      (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * δ * waitWeight a g K) atTop (nhds 0) := by
    have hw := waitWeight_tendsto_zero ha0 ha1 hg0.le hg1
    simpa using hw.const_mul ((1 / m.ωr) * (1 - g) * (m.η / m.ζ) * δ)
  refine squeeze_zero (fun K => ?_) (fun K => ?_) hlim
  · exact waitHier_metricVL_sub_nonneg_gen hd m hζ hξ hη hr hp hV0 hδ
  · have h := waitHier_metricVL_sub_le_gen (K := K) hd m hζ hξ hη hr hp (V0 := V0) (δ := δ) (Lx := Lx)
      hV0 hδ ha1
    calc (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
          (waitHier K d).metricVL m (fun _ _ => V0 + δ) (fun _ => Lx) [⟨(), 0⟩]
        ≤ (1 / m.ωr) * (1 - expFactor m.ωr d) * (m.η / m.ζ) * δ *
            (waitWeight (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) (expFactor m.ωr d) K -
              (expFactor m.ωr d) ^ K) := h
      _ = (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * δ * (waitWeight a g K - g ^ K) := by
            rw [← hg_def, ← ha_def]
      _ ≤ (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * δ * waitWeight a g K := by
            have h1 : waitWeight a g K - g ^ K ≤ waitWeight a g K := by
              linarith [pow_nonneg hg0.le K]
            exact mul_le_mul_of_nonneg_left h1 (by positivity)



theorem waitHier_asset_value_tendsto_zero_lt_gen {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : 0 < m.p₀)
    {V0 ε Lx : ℝ} (hV0 : 1 ≤ V0) (hε : 0 ≤ ε) {R : ℝ} (hR : 0 < R)
    (hag : m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ < expFactor m.ωr d)
    (hRg : R * expFactor m.ωr d < 1) :
    Tendsto (fun K : ℕ =>
      (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
        (waitHier K d).metricVL m (fun _ _ => V0 + ε * R ^ K) (fun _ => Lx) [⟨(), 0⟩])
      atTop (nhds 0) := by
  set a := m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ with ha_def
  set g := expFactor m.ωr d with hg_def
  have ha0 : 0 < a := mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  have hg0 : 0 < g := Real.exp_pos _
  have hg1 : g < 1 := expFactor_lt_one hr hd
  have ha1 : a < 1 := hag.trans hg1
  have hlim : Tendsto (fun K : ℕ => R ^ K * g ^ K) atTop (nhds 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hR.le hg0.le) hRg
    simpa [mul_pow] using h
  have hlim2 : Tendsto (fun K : ℕ =>
      (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * ε * (a / (g - a)) * (R ^ K * g ^ K)) atTop (nhds 0) := by
    simpa using hlim.const_mul ((1 / m.ωr) * (1 - g) * (m.η / m.ζ) * ε * (a / (g - a)))
  refine squeeze_zero (fun K => ?_) (fun K => ?_) hlim2
  · exact waitHier_metricVL_sub_nonneg_gen hd m hζ hξ hη hr hp hV0 (by positivity)
  · have h := waitHier_metricVL_sub_le_gen (K := K) hd m hζ hξ hη hr hp (V0 := V0)
      (δ := ε * R ^ K) (Lx := Lx) hV0 (by positivity : (0 : ℝ) ≤ ε * R ^ K) ha1
    have hw := waitWeight_sub_pow_le ha0 hag K
    calc (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
          (waitHier K d).metricVL m (fun _ _ => V0 + ε * R ^ K) (fun _ => Lx) [⟨(), 0⟩]
        ≤ (1 / m.ωr) * (1 - expFactor m.ωr d) * (m.η / m.ζ) * (ε * R ^ K) *
            (waitWeight (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) (expFactor m.ωr d) K -
              (expFactor m.ωr d) ^ K) := h
      _ = (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * (ε * R ^ K) * (waitWeight a g K - g ^ K) := by
            rw [← hg_def, ← ha_def]
      _ ≤ (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * (ε * R ^ K) * (a / (g - a) * g ^ K) := by
            apply mul_le_mul_of_nonneg_left hw
            positivity
      _ = (1 / m.ωr) * (1 - g) * (m.η / m.ζ) * ε * (a / (g - a)) * (R ^ K * g ^ K) := by ring


/-! ### General unit of volume `p₀` -/



/-- **Axiom A on a mere wait for a general unit of volume `p₀`**: if
`p₀^(ζ−1) expFactor ω_H d ^ ζ < expFactor ω_r d`, there is a promise that never pays, however
long the wait before it is. -/
theorem waitHier_axiomA_witness_gen {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : 0 < m.p₀)
    (hag : m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ < expFactor m.ωr d) :
    ∃ (Vx0 Vy0 Lx Ly : ℝ), 1 ≤ Vx0 ∧ Vx0 < Vy0 ∧
      ∀ K : ℕ, (waitHier K d).metricVL m (fun _ _ => Vx0) (fun _ => Lx) [⟨(), 0⟩] ≤
        (waitHier K d).metricVL m (fun _ _ => Vy0) (fun _ => Ly) [⟨(), 0⟩] := by
  refine ⟨1, 2, 0, (1 / m.ωr) * (1 - expFactor m.ωr d) * (m.η / m.ζ) * 1 *
      (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ / (expFactor m.ωr d - m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ)),
    le_rfl, one_lt_two, fun K => ?_⟩
  refine waitHier_promise_not_pays_gen hd m hζ hξ hη hr hp hag le_rfl (by norm_num)
    (by norm_num) ?_ K
  norm_num


theorem waitHier_axiomA_witness_L_gen {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : 0 < m.p₀)
    (hag : m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ < expFactor m.ωr d) :
    ∃ (Vx0 Vy0 Lx Ly : ℝ), 1 ≤ Vx0 ∧ Vx0 < Vy0 ∧ 0 < Lx ∧ 0 < Ly ∧
      ∀ K : ℕ, (waitHier K d).metricL m (fun _ _ => Vy0) (fun _ => Ly) [⟨(), 0⟩] ≤
        (waitHier K d).metricL m (fun _ _ => Vx0) (fun _ => Lx) [⟨(), 0⟩] := by
  set B : ℝ := (1 / m.ωr) * (1 - expFactor m.ωr d) * (m.η / m.ζ) * 1 *
      (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ / (expFactor m.ωr d - m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ)) with hB
  have hg1 : expFactor m.ωr d < 1 := expFactor_lt_one hr hd
  have hBpos : 0 < B := by
    rw [hB]
    have h1 : 0 < 1 / m.ωr := one_div_pos.2 hr
    have h2 : 0 < 1 - expFactor m.ωr d := by linarith
    have h3 : 0 < m.η / m.ζ := div_pos hη hζ
    have h4 : 0 < m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ := mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos (Real.exp_pos _) _)
    have h5 : 0 < expFactor m.ωr d - m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ := by linarith
    have h6 : 0 < m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ / (expFactor m.ωr d - m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) :=
      div_pos h4 h5
    positivity
  refine ⟨1, 2, 1, 1 + B, le_rfl, one_lt_two, one_pos, by linarith, fun K => ?_⟩
  have hloss : (1 / m.ωr) * (1 - expFactor m.ωr d) * (m.η / m.ζ) * (2 - 1) *
      (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ / (expFactor m.ωr d - m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ)) ≤
        (1 + B) - 1 := by
    rw [hB]; norm_num
  have hnot := waitHier_promise_not_pays_gen hd m hζ hξ hη hr hp hag
    (Vx0 := 1) (Vy0 := 2) (Lx := 1) (Ly := 1 + B) le_rfl (by norm_num) (by norm_num)
    hloss K
  exact waitHier_metricL_le_of_metricVL_le_gen hd m hζ hξ hη hr hp
    (fun _ _ => 2) (fun _ _ => 1)
    (fun _ _ => show (1 : ℝ) ≤ 2 by norm_num) (fun _ _ => le_rfl)
    (fun _ => 1 + B) (fun _ => 1)
    (by linarith : 0 < (1 + B)) one_pos hnot



/-- **Below `ω_r` no growth rate breaks Axiom B** when `ω_r < ζ ω_H`: for `r < ω_r` the asset
`R = e^(r d)` has `R^K w(K) → 0`, so a release after many stays is worth less than a release at
once. -/
theorem waitB_rate_below {ζ ωH ωr d r : ℝ} (hd : 0 < d) (hωrH : ωr < ζ * ωH) (hr : r < ωr) :
    ∃ K0 : ℕ, ∀ K ≥ K0, (Real.exp (r * d)) ^ K *
      waitWeight (Real.exp (-(ζ * ωH * d))) (Real.exp (-(ωr * d))) K ≤ 1 := by
  set a : ℝ := Real.exp (-(ζ * ωH * d)) with ha_def
  set g : ℝ := Real.exp (-(ωr * d)) with hg_def
  set R : ℝ := Real.exp (r * d) with hR_def
  have ha0 : 0 < a := Real.exp_pos _
  have hg0 : 0 < g := Real.exp_pos _
  have hR0 : 0 < R := Real.exp_pos _
  have hRg_lt : R * g < 1 := by
    rw [← Real.exp_add, Real.exp_lt_one_iff]
    nlinarith
  have hag : a < g := by
    rw [ha_def, hg_def]
    exact (exp_wait_lt hd).2 hωrH
  have hga : 0 < g - a := by linarith
  have hbound : ∀ K : ℕ, waitWeight a g K ≤ g ^ K * (g / (g - a)) := by
    intro K
    have h := waitWeight_sub_pow_le ha0 hag K
    have heq : 1 + a / (g - a) = g / (g - a) := by field_simp; ring
    calc waitWeight a g K ≤ g ^ K + a / (g - a) * g ^ K := by linarith
      _ = g ^ K * (1 + a / (g - a)) := by ring
      _ = g ^ K * (g / (g - a)) := by rw [heq]
  have hlim : Tendsto (fun K : ℕ => (R * g) ^ K * (g / (g - a))) atTop (nhds 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hR0.le hg0.le) hRg_lt
    simpa using h1.mul_const (g / (g - a))
  have hev : ∀ᶠ K : ℕ in atTop, (R * g) ^ K * (g / (g - a)) < 1 :=
    hlim.eventually (Iio_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K0, hK0⟩ := hev
  refine ⟨K0, fun K hK => ?_⟩
  have h1 : R ^ K * waitWeight a g K ≤ R ^ K * (g ^ K * (g / (g - a))) :=
    mul_le_mul_of_nonneg_left (hbound K) (pow_nonneg hR0.le K)
  have h2 : R ^ K * (g ^ K * (g / (g - a))) = (R * g) ^ K * (g / (g - a)) := by
    rw [← mul_assoc, ← mul_pow]
  rw [h2] at h1
  linarith [hK0 K hK]



/-- **Axiom B on the mere wait (`g ≤ a < 1`)**: for each growth rate `R` with `a R < 1` there is
`K₀` such that for every `K ≥ K₀` and every `ε ∈ [0, 1]`, a release of an asset of amount
`ε R^K` after the `K` stays lowers `V_L` at the start by at most the amount by which a release at
once (adding `ε` to the count at the start only) lowers it. -/
theorem waitHier_axiomB_bound {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : m.p₀ = 1)
    {V0 Lx : ℝ} (hV0 : 1 ≤ V0)
    (hga : expFactor m.ωr d ≤ expFactor m.ωH d ^ m.ζ)
    (ha1 : expFactor m.ωH d ^ m.ζ < 1)
    {R : ℝ} (hR : 0 < R) (haR : expFactor m.ωH d ^ m.ζ * R < 1) :
    ∃ K0 : ℕ, ∀ K ≥ K0, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
        (waitHier K d).metricVL m (fun _ _ => V0 + ε * R ^ K) (fun _ => Lx) [⟨(), 0⟩] ≤
      stayExp m.ωr d *
        (waitCount (expFactor m.ωH d ^ m.ζ) V0 K ^ (-(m.η / m.ζ)) -
          (waitCount (expFactor m.ωH d ^ m.ζ) V0 K + ε) ^ (-(m.η / m.ζ))) := by
  set a : ℝ := expFactor m.ωH d ^ m.ζ with ha_def
  set g : ℝ := expFactor m.ωr d with hg_def
  set θ : ℝ := m.η / m.ζ with hθ_def
  have ha0 : 0 < a := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hg0 : 0 < g := Real.exp_pos _
  have hg1 : g < 1 := expFactor_lt_one hr hd
  have hθ0 : 0 < θ := div_pos hη hζ
  have htw : 0 < stayExp m.ωr d := div_pos (sub_pos.2 hg1) hr
  set M : ℝ := 1 / (1 - a) + V0 with hM
  have hM0 : 0 < M := by
    have h1 : 0 < 1 / (1 - a) := by positivity
    rw [hM]; linarith
  have hpos : 0 < (M + 1) ^ (-(θ + 1)) := Real.rpow_pos_of_pos (by linarith) _
  have hwlim := waitWeight_R_tendsto_zero ha0.le hg0.le hga hR.le haR
  have hev : ∀ᶠ K : ℕ in atTop, R ^ K * waitWeight a g K < (M + 1) ^ (-(θ + 1)) :=
    hwlim.eventually (Iio_mem_nhds hpos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K0, hK0⟩ := hev
  refine ⟨K0, fun K hK ε hε hε1 => ?_⟩
  have hW1 : 1 ≤ waitCount a V0 K := one_le_waitCount ha0.le hV0 K
  have hWpos : 0 < waitCount a V0 K := by linarith
  have hWle : waitCount a V0 K ≤ M := waitCount_le_of_lt_one ha0.le ha1 hV0 K
  -- the value of the asset at the edge
  have hedge := waitHier_metricVL_sub_le (K := K) hd m hζ hξ hη hr hp (V0 := V0)
    (δ := ε * R ^ K) (Lx := Lx) hV0 (by positivity) ha1
  have hedge' : (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
      (waitHier K d).metricVL m (fun _ _ => V0 + ε * R ^ K) (fun _ => Lx) [⟨(), 0⟩] ≤
      stayExp m.ωr d * θ * (ε * (R ^ K * waitWeight a g K)) := by
    have h1 : (1 / m.ωr) * (1 - expFactor m.ωr d) * (m.η / m.ζ) * (ε * R ^ K) *
        (waitWeight (expFactor m.ωH d ^ m.ζ) (expFactor m.ωr d) K -
          (expFactor m.ωr d) ^ K) ≤
        stayExp m.ωr d * θ * (ε * (R ^ K * waitWeight a g K)) := by
      have hwge : 0 ≤ g ^ K := pow_nonneg hg0.le K
      have hsub : waitWeight a g K - g ^ K ≤ waitWeight a g K := by linarith
      have hfac : 0 ≤ (1 / m.ωr) * (1 - g) * θ * (ε * R ^ K) := by
        have h1 : 0 < 1 - g := by linarith
        positivity
      have h2 : (1 / m.ωr) * (1 - g) * θ * (ε * R ^ K) * (waitWeight a g K - g ^ K) ≤
          (1 / m.ωr) * (1 - g) * θ * (ε * R ^ K) * waitWeight a g K :=
        mul_le_mul_of_nonneg_left hsub hfac
      have h3 : stayExp m.ωr d = (1 - g) / m.ωr := rfl
      have h4 : (1 / m.ωr) * (1 - g) * θ * (ε * R ^ K) * waitWeight a g K =
          stayExp m.ωr d * θ * (ε * (R ^ K * waitWeight a g K)) := by
        rw [h3]; ring
      calc (1 / m.ωr) * (1 - expFactor m.ωr d) * (m.η / m.ζ) * (ε * R ^ K) *
            (waitWeight (expFactor m.ωH d ^ m.ζ) (expFactor m.ωr d) K -
              (expFactor m.ωr d) ^ K)
          = (1 / m.ωr) * (1 - g) * θ * (ε * R ^ K) * (waitWeight a g K - g ^ K) := by
            rw [← hg_def, ← ha_def, ← hθ_def]
        _ ≤ (1 / m.ωr) * (1 - g) * θ * (ε * R ^ K) * waitWeight a g K := h2
        _ = stayExp m.ωr d * θ * (ε * (R ^ K * waitWeight a g K)) := h4
    exact hedge.trans h1
  -- the value of a release at once
  have hdiff := (rpow_neg_sub_bounds (θ := θ) (x := waitCount a V0 K)
    (y := waitCount a V0 K + ε) (M := M + 1) hθ0 hW1 (le_add_of_nonneg_right hε)
    (by linarith)).1
  have hdiff' : θ * (M + 1) ^ (-(θ + 1)) * ε ≤
      waitCount a V0 K ^ (-θ) - (waitCount a V0 K + ε) ^ (-θ) := by
    have hεeq : waitCount a V0 K + ε - waitCount a V0 K = ε := by ring
    rwa [hεeq] at hdiff
  have honce : stayExp m.ωr d * θ * ((M + 1) ^ (-(θ + 1)) * ε) ≤
      stayExp m.ωr d * (waitCount a V0 K ^ (-θ) - (waitCount a V0 K + ε) ^ (-θ)) := by
    have h5 : θ * ((M + 1) ^ (-(θ + 1)) * ε) ≤
        waitCount a V0 K ^ (-θ) - (waitCount a V0 K + ε) ^ (-θ) := by
      have := hdiff'
      linarith [show θ * ((M + 1) ^ (-(θ + 1)) * ε) =
        θ * (M + 1) ^ (-(θ + 1)) * ε by ring]
    calc stayExp m.ωr d * θ * ((M + 1) ^ (-(θ + 1)) * ε)
        = stayExp m.ωr d * (θ * ((M + 1) ^ (-(θ + 1)) * ε)) := by ring
      _ ≤ stayExp m.ωr d *
          (waitCount a V0 K ^ (-θ) - (waitCount a V0 K + ε) ^ (-θ)) :=
          mul_le_mul_of_nonneg_left h5 htw.le
  have hbound := hK0 K hK
  have hkey : R ^ K * waitWeight a g K ≤ (M + 1) ^ (-(θ + 1)) := hbound.le
  have hle : stayExp m.ωr d * θ * (ε * (R ^ K * waitWeight a g K)) ≤
      stayExp m.ωr d * θ * ((M + 1) ^ (-(θ + 1)) * ε) := by
    have h1 : ε * (R ^ K * waitWeight a g K) ≤ (M + 1) ^ (-(θ + 1)) * ε := by
      nlinarith [hkey, hε]
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg htw.le hθ0.le)
  exact hedge'.trans (hle.trans honce)


/-- **A release at once helps strictly**: for `ε > 0` adding `ε` to the count at the start lowers
`V_L` at the start by a positive amount `stayExp ω_r d * (V(0)^(−θ) − (V(0) + ε)^(−θ))`. -/
theorem waitHier_once_pos {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hη : 0 < m.η) (hr : 0 < m.ωr)
    {V0 ε : ℝ} (hV0 : 1 ≤ V0) (hε : 0 < ε) (K : ℕ) :
    0 < stayExp m.ωr d *
      (waitCount (expFactor m.ωH d ^ m.ζ) V0 K ^ (-(m.η / m.ζ)) -
        (waitCount (expFactor m.ωH d ^ m.ζ) V0 K + ε) ^ (-(m.η / m.ζ))) := by
  have ha0 : 0 ≤ expFactor m.ωH d ^ m.ζ := (Real.rpow_pos_of_pos (Real.exp_pos _) _).le
  have hg1 : expFactor m.ωr d < 1 := expFactor_lt_one hr hd
  have htw : 0 < stayExp m.ωr d := div_pos (sub_pos.2 hg1) hr
  have hθ0 : 0 < m.η / m.ζ := div_pos hη hζ
  have hW1 : 1 ≤ waitCount (expFactor m.ωH d ^ m.ζ) V0 K := one_le_waitCount ha0 hV0 K
  have hWpos : 0 < waitCount (expFactor m.ωH d ^ m.ζ) V0 K := by linarith
  have hlt : (waitCount (expFactor m.ωH d ^ m.ζ) V0 K + ε) ^ (-(m.η / m.ζ)) <
      waitCount (expFactor m.ωH d ^ m.ζ) V0 K ^ (-(m.η / m.ζ)) :=
    Real.rpow_lt_rpow_of_neg hWpos (by linarith) (by linarith)
  apply mul_pos htw
  linarith


/-- **Axiom B on the mere wait, strict form (`g ≤ a < 1`)**: for `R` with `a R < 1` and
`0 < ε ≤ 1`, a release of `ε R^K` after `K` stays is, for all large `K`, strictly worse for `V_L`
at the start than a release at once. -/
theorem waitHier_axiomB_strict {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : m.p₀ = 1)
    {V0 Lx : ℝ} (hV0 : 1 ≤ V0)
    (hga : expFactor m.ωr d ≤ expFactor m.ωH d ^ m.ζ)
    (ha1 : expFactor m.ωH d ^ m.ζ < 1)
    {R : ℝ} (hR : 0 < R) (haR : expFactor m.ωH d ^ m.ζ * R < 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K0 : ℕ, ∀ K ≥ K0,
      (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
        (waitHier K d).metricVL m (fun _ _ => V0 + ε * R ^ K) (fun _ => Lx) [⟨(), 0⟩] <
      stayExp m.ωr d *
        (waitCount (expFactor m.ωH d ^ m.ζ) V0 K ^ (-(m.η / m.ζ)) -
          (waitCount (expFactor m.ωH d ^ m.ζ) V0 K + ε) ^ (-(m.η / m.ζ))) := by
  set a : ℝ := expFactor m.ωH d ^ m.ζ with ha_def
  set g : ℝ := expFactor m.ωr d with hg_def
  set θ : ℝ := m.η / m.ζ with hθ_def
  have ha0 : 0 < a := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hg0 : 0 < g := Real.exp_pos _
  have hg1 : g < 1 := expFactor_lt_one hr hd
  have hθ0 : 0 < θ := div_pos hη hζ
  have htw : 0 < stayExp m.ωr d := div_pos (sub_pos.2 hg1) hr
  set M : ℝ := 1 / (1 - a) + V0 with hM
  have hM0 : 0 < M := by
    have h1 : 0 < 1 / (1 - a) := by positivity
    rw [hM]; linarith
  have hcpos : 0 < stayExp m.ωr d * θ * ((M + 1) ^ (-(θ + 1)) * ε) := by
    have h1 : 0 < (M + 1) ^ (-(θ + 1)) := Real.rpow_pos_of_pos (by linarith) _
    positivity
  have hlim := waitHier_asset_value_tendsto_zero hd m hζ hξ hη hr hp (V0 := V0) (ε := ε)
    (Lx := Lx) hV0 hε0.le hR hga ha1 haR
  have hev : ∀ᶠ K : ℕ in atTop,
      (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
        (waitHier K d).metricVL m (fun _ _ => V0 + ε * R ^ K) (fun _ => Lx) [⟨(), 0⟩] <
        stayExp m.ωr d * θ * ((M + 1) ^ (-(θ + 1)) * ε) :=
    hlim.eventually (Iio_mem_nhds hcpos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K0, hK0⟩ := hev
  refine ⟨K0, fun K hK => ?_⟩
  have hW1 : 1 ≤ waitCount a V0 K := one_le_waitCount ha0.le hV0 K
  have hWpos : 0 < waitCount a V0 K := by linarith
  have hWle : waitCount a V0 K ≤ M := waitCount_le_of_lt_one ha0.le ha1 hV0 K
  have hdiff := (rpow_neg_sub_bounds (θ := θ) (x := waitCount a V0 K)
    (y := waitCount a V0 K + ε) (M := M + 1) hθ0 hW1 (le_add_of_nonneg_right hε0.le)
    (by linarith)).1
  have hdiff' : θ * (M + 1) ^ (-(θ + 1)) * ε ≤
      waitCount a V0 K ^ (-θ) - (waitCount a V0 K + ε) ^ (-θ) := by
    have hεeq : waitCount a V0 K + ε - waitCount a V0 K = ε := by ring
    rwa [hεeq] at hdiff
  have honce : stayExp m.ωr d * θ * ((M + 1) ^ (-(θ + 1)) * ε) ≤
      stayExp m.ωr d * (waitCount a V0 K ^ (-θ) - (waitCount a V0 K + ε) ^ (-θ)) := by
    have h5 : θ * ((M + 1) ^ (-(θ + 1)) * ε) ≤
        waitCount a V0 K ^ (-θ) - (waitCount a V0 K + ε) ^ (-θ) := by
      have := hdiff'
      linarith [show θ * ((M + 1) ^ (-(θ + 1)) * ε) =
        θ * (M + 1) ^ (-(θ + 1)) * ε by ring]
    calc stayExp m.ωr d * θ * ((M + 1) ^ (-(θ + 1)) * ε)
        = stayExp m.ωr d * (θ * ((M + 1) ^ (-(θ + 1)) * ε)) := by ring
      _ ≤ stayExp m.ωr d *
          (waitCount a V0 K ^ (-θ) - (waitCount a V0 K + ε) ^ (-θ)) :=
          mul_le_mul_of_nonneg_left h5 htw.le
  exact lt_of_lt_of_le (hK0 K hK) honce


theorem waitHier_axiomB_bound_gen {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : 0 < m.p₀)
    {V0 Lx : ℝ} (hV0 : 1 ≤ V0)
    (hga : expFactor m.ωr d ≤ m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ)
    (ha1 : m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ < 1)
    {R : ℝ} (hR : 0 < R) (haR : m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ * R < 1) :
    ∃ K0 : ℕ, ∀ K ≥ K0, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
        (waitHier K d).metricVL m (fun _ _ => V0 + ε * R ^ K) (fun _ => Lx) [⟨(), 0⟩] ≤
      stayExp m.ωr d *
        (waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) V0 K ^ (-(m.η / m.ζ)) -
          (waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) V0 K + ε) ^ (-(m.η / m.ζ))) := by
  set a : ℝ := m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ with ha_def
  set g : ℝ := expFactor m.ωr d with hg_def
  set θ : ℝ := m.η / m.ζ with hθ_def
  have ha0 : 0 < a := mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  have hg0 : 0 < g := Real.exp_pos _
  have hg1 : g < 1 := expFactor_lt_one hr hd
  have hθ0 : 0 < θ := div_pos hη hζ
  have htw : 0 < stayExp m.ωr d := div_pos (sub_pos.2 hg1) hr
  set M : ℝ := 1 / (1 - a) + V0 with hM
  have hM0 : 0 < M := by
    have h1 : 0 < 1 / (1 - a) := by positivity
    rw [hM]; linarith
  have hpos : 0 < (M + 1) ^ (-(θ + 1)) := Real.rpow_pos_of_pos (by linarith) _
  have hwlim := waitWeight_R_tendsto_zero ha0.le hg0.le hga hR.le haR
  have hev : ∀ᶠ K : ℕ in atTop, R ^ K * waitWeight a g K < (M + 1) ^ (-(θ + 1)) :=
    hwlim.eventually (Iio_mem_nhds hpos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K0, hK0⟩ := hev
  refine ⟨K0, fun K hK ε hε hε1 => ?_⟩
  have hW1 : 1 ≤ waitCount a V0 K := one_le_waitCount ha0.le hV0 K
  have hWpos : 0 < waitCount a V0 K := by linarith
  have hWle : waitCount a V0 K ≤ M := waitCount_le_of_lt_one ha0.le ha1 hV0 K
  -- the value of the asset at the edge
  have hedge := waitHier_metricVL_sub_le_gen (K := K) hd m hζ hξ hη hr hp (V0 := V0)
    (δ := ε * R ^ K) (Lx := Lx) hV0 (by positivity) ha1
  have hedge' : (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
      (waitHier K d).metricVL m (fun _ _ => V0 + ε * R ^ K) (fun _ => Lx) [⟨(), 0⟩] ≤
      stayExp m.ωr d * θ * (ε * (R ^ K * waitWeight a g K)) := by
    have h1 : (1 / m.ωr) * (1 - expFactor m.ωr d) * (m.η / m.ζ) * (ε * R ^ K) *
        (waitWeight (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) (expFactor m.ωr d) K -
          (expFactor m.ωr d) ^ K) ≤
        stayExp m.ωr d * θ * (ε * (R ^ K * waitWeight a g K)) := by
      have hwge : 0 ≤ g ^ K := pow_nonneg hg0.le K
      have hsub : waitWeight a g K - g ^ K ≤ waitWeight a g K := by linarith
      have hfac : 0 ≤ (1 / m.ωr) * (1 - g) * θ * (ε * R ^ K) := by
        have h1 : 0 < 1 - g := by linarith
        positivity
      have h2 : (1 / m.ωr) * (1 - g) * θ * (ε * R ^ K) * (waitWeight a g K - g ^ K) ≤
          (1 / m.ωr) * (1 - g) * θ * (ε * R ^ K) * waitWeight a g K :=
        mul_le_mul_of_nonneg_left hsub hfac
      have h3 : stayExp m.ωr d = (1 - g) / m.ωr := rfl
      have h4 : (1 / m.ωr) * (1 - g) * θ * (ε * R ^ K) * waitWeight a g K =
          stayExp m.ωr d * θ * (ε * (R ^ K * waitWeight a g K)) := by
        rw [h3]; ring
      calc (1 / m.ωr) * (1 - expFactor m.ωr d) * (m.η / m.ζ) * (ε * R ^ K) *
            (waitWeight (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) (expFactor m.ωr d) K -
              (expFactor m.ωr d) ^ K)
          = (1 / m.ωr) * (1 - g) * θ * (ε * R ^ K) * (waitWeight a g K - g ^ K) := by
            rw [← hg_def, ← ha_def, ← hθ_def]
        _ ≤ (1 / m.ωr) * (1 - g) * θ * (ε * R ^ K) * waitWeight a g K := h2
        _ = stayExp m.ωr d * θ * (ε * (R ^ K * waitWeight a g K)) := h4
    exact hedge.trans h1
  -- the value of a release at once
  have hdiff := (rpow_neg_sub_bounds (θ := θ) (x := waitCount a V0 K)
    (y := waitCount a V0 K + ε) (M := M + 1) hθ0 hW1 (le_add_of_nonneg_right hε)
    (by linarith)).1
  have hdiff' : θ * (M + 1) ^ (-(θ + 1)) * ε ≤
      waitCount a V0 K ^ (-θ) - (waitCount a V0 K + ε) ^ (-θ) := by
    have hεeq : waitCount a V0 K + ε - waitCount a V0 K = ε := by ring
    rwa [hεeq] at hdiff
  have honce : stayExp m.ωr d * θ * ((M + 1) ^ (-(θ + 1)) * ε) ≤
      stayExp m.ωr d * (waitCount a V0 K ^ (-θ) - (waitCount a V0 K + ε) ^ (-θ)) := by
    have h5 : θ * ((M + 1) ^ (-(θ + 1)) * ε) ≤
        waitCount a V0 K ^ (-θ) - (waitCount a V0 K + ε) ^ (-θ) := by
      have := hdiff'
      linarith [show θ * ((M + 1) ^ (-(θ + 1)) * ε) =
        θ * (M + 1) ^ (-(θ + 1)) * ε by ring]
    calc stayExp m.ωr d * θ * ((M + 1) ^ (-(θ + 1)) * ε)
        = stayExp m.ωr d * (θ * ((M + 1) ^ (-(θ + 1)) * ε)) := by ring
      _ ≤ stayExp m.ωr d *
          (waitCount a V0 K ^ (-θ) - (waitCount a V0 K + ε) ^ (-θ)) :=
          mul_le_mul_of_nonneg_left h5 htw.le
  have hbound := hK0 K hK
  have hkey : R ^ K * waitWeight a g K ≤ (M + 1) ^ (-(θ + 1)) := hbound.le
  have hle : stayExp m.ωr d * θ * (ε * (R ^ K * waitWeight a g K)) ≤
      stayExp m.ωr d * θ * ((M + 1) ^ (-(θ + 1)) * ε) := by
    have h1 : ε * (R ^ K * waitWeight a g K) ≤ (M + 1) ^ (-(θ + 1)) * ε := by
      nlinarith [hkey, hε]
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg htw.le hθ0.le)
  exact hedge'.trans (hle.trans honce)



theorem waitHier_axiomB_strict_gen {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : 0 < m.p₀)
    {V0 Lx : ℝ} (hV0 : 1 ≤ V0)
    (hga : expFactor m.ωr d ≤ m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ)
    (ha1 : m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ < 1)
    {R : ℝ} (hR : 0 < R) (haR : m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ * R < 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K0 : ℕ, ∀ K ≥ K0,
      (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
        (waitHier K d).metricVL m (fun _ _ => V0 + ε * R ^ K) (fun _ => Lx) [⟨(), 0⟩] <
      stayExp m.ωr d *
        (waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) V0 K ^ (-(m.η / m.ζ)) -
          (waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) V0 K + ε) ^ (-(m.η / m.ζ))) := by
  set a : ℝ := m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ with ha_def
  set g : ℝ := expFactor m.ωr d with hg_def
  set θ : ℝ := m.η / m.ζ with hθ_def
  have ha0 : 0 < a := mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  have hg0 : 0 < g := Real.exp_pos _
  have hg1 : g < 1 := expFactor_lt_one hr hd
  have hθ0 : 0 < θ := div_pos hη hζ
  have htw : 0 < stayExp m.ωr d := div_pos (sub_pos.2 hg1) hr
  set M : ℝ := 1 / (1 - a) + V0 with hM
  have hM0 : 0 < M := by
    have h1 : 0 < 1 / (1 - a) := by positivity
    rw [hM]; linarith
  have hcpos : 0 < stayExp m.ωr d * θ * ((M + 1) ^ (-(θ + 1)) * ε) := by
    have h1 : 0 < (M + 1) ^ (-(θ + 1)) := Real.rpow_pos_of_pos (by linarith) _
    positivity
  have hlim := waitHier_asset_value_tendsto_zero_gen hd m hζ hξ hη hr hp (V0 := V0) (ε := ε)
    (Lx := Lx) hV0 hε0.le hR hga ha1 haR
  have hev : ∀ᶠ K : ℕ in atTop,
      (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
        (waitHier K d).metricVL m (fun _ _ => V0 + ε * R ^ K) (fun _ => Lx) [⟨(), 0⟩] <
        stayExp m.ωr d * θ * ((M + 1) ^ (-(θ + 1)) * ε) :=
    hlim.eventually (Iio_mem_nhds hcpos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K0, hK0⟩ := hev
  refine ⟨K0, fun K hK => ?_⟩
  have hW1 : 1 ≤ waitCount a V0 K := one_le_waitCount ha0.le hV0 K
  have hWpos : 0 < waitCount a V0 K := by linarith
  have hWle : waitCount a V0 K ≤ M := waitCount_le_of_lt_one ha0.le ha1 hV0 K
  have hdiff := (rpow_neg_sub_bounds (θ := θ) (x := waitCount a V0 K)
    (y := waitCount a V0 K + ε) (M := M + 1) hθ0 hW1 (le_add_of_nonneg_right hε0.le)
    (by linarith)).1
  have hdiff' : θ * (M + 1) ^ (-(θ + 1)) * ε ≤
      waitCount a V0 K ^ (-θ) - (waitCount a V0 K + ε) ^ (-θ) := by
    have hεeq : waitCount a V0 K + ε - waitCount a V0 K = ε := by ring
    rwa [hεeq] at hdiff
  have honce : stayExp m.ωr d * θ * ((M + 1) ^ (-(θ + 1)) * ε) ≤
      stayExp m.ωr d * (waitCount a V0 K ^ (-θ) - (waitCount a V0 K + ε) ^ (-θ)) := by
    have h5 : θ * ((M + 1) ^ (-(θ + 1)) * ε) ≤
        waitCount a V0 K ^ (-θ) - (waitCount a V0 K + ε) ^ (-θ) := by
      have := hdiff'
      linarith [show θ * ((M + 1) ^ (-(θ + 1)) * ε) =
        θ * (M + 1) ^ (-(θ + 1)) * ε by ring]
    calc stayExp m.ωr d * θ * ((M + 1) ^ (-(θ + 1)) * ε)
        = stayExp m.ωr d * (θ * ((M + 1) ^ (-(θ + 1)) * ε)) := by ring
      _ ≤ stayExp m.ωr d *
          (waitCount a V0 K ^ (-θ) - (waitCount a V0 K + ε) ^ (-θ)) :=
          mul_le_mul_of_nonneg_left h5 htw.le
  exact lt_of_lt_of_le (hK0 K hK) honce


/-- **The value of an asset at the edge as a sum over the moments before it**: raising the
continuation count at the edge by `δ ≥ 0` lowers `V_L` at the start by `stayExp ω_r d` times
`∑_{t < K} g^(K − (t + 1)) (V(t + 1)^(−θ) − V′(t + 1)^(−θ))`, with `V = waitCount a V0`,
`V′ = waitCount a (V0 + δ)`, `a = expFactor ω_H d ^ ζ`, `g = expFactor ω_r d`, `θ = η/ζ`. -/
theorem waitHier_metricVL_sub_const_sum {K : ℕ} (d : ℝ) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : m.p₀ = 1)
    {V0 δ Lx : ℝ} (hV0 : 1 ≤ V0) (hδ : 0 ≤ δ) :
    (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
        (waitHier K d).metricVL m (fun _ _ => V0 + δ) (fun _ => Lx) [⟨(), 0⟩] =
      stayExp m.ωr d * ∑ t ∈ Finset.range K,
        (expFactor m.ωr d) ^ (K - (t + 1)) *
          (waitCount (expFactor m.ωH d ^ m.ζ) V0 (t + 1) ^ (-(m.η / m.ζ)) -
            waitCount (expFactor m.ωH d ^ m.ζ) (V0 + δ) (t + 1) ^ (-(m.η / m.ζ))) := by
  have h := waitHier_metricVL_sub_const (K := K) d m hζ hξ hη hp (Vx0 := V0) (Vy0 := V0 + δ)
    (Lx := Lx) (Ly := Lx) hV0 (by linarith)
  simp only [sub_self, add_zero] at h
  rw [h]
  set a := expFactor m.ωH d ^ m.ζ with ha_def
  set g := expFactor m.ωr d with hg_def
  set θ := m.η / m.ζ with hθ_def
  have hgne : g ≠ 0 := by
    rw [hg_def, expFactor]
    exact (Real.exp_pos _).ne'
  unfold promiseSum lossAt
  rw [show stayExp m.ωr d = (1 - g) / m.ωr by rw [stayExp, ← hg_def]]
  have hterm : ∀ t ∈ Finset.range K,
      g ^ K * ((g⁻¹) ^ (t + 1) * (waitCount a V0 (t + 1) ^ (-θ) -
          waitCount a (V0 + δ) (t + 1) ^ (-θ))) =
        g ^ (K - (t + 1)) * (waitCount a V0 (t + 1) ^ (-θ) -
          waitCount a (V0 + δ) (t + 1) ^ (-θ)) := by
    intro t ht
    have hlt : t + 1 ≤ K := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
    have hpow : g ^ K * (g⁻¹) ^ (t + 1) = g ^ (K - (t + 1)) := by
      rw [inv_pow, ← pow_sub₀ g hgne hlt]
    calc g ^ K * ((g⁻¹) ^ (t + 1) * (waitCount a V0 (t + 1) ^ (-θ) -
          waitCount a (V0 + δ) (t + 1) ^ (-θ)))
        = (g ^ K * (g⁻¹) ^ (t + 1)) * (waitCount a V0 (t + 1) ^ (-θ) -
          waitCount a (V0 + δ) (t + 1) ^ (-θ)) := by ring
      _ = g ^ (K - (t + 1)) * (waitCount a V0 (t + 1) ^ (-θ) -
          waitCount a (V0 + δ) (t + 1) ^ (-θ)) := by rw [hpow]
  calc g ^ K * ((1 / m.ωr) * (1 - g) * ∑ t ∈ Finset.range K,
        (g⁻¹) ^ (t + 1) * (waitCount a V0 (t + 1) ^ (-θ) -
          waitCount a (V0 + δ) (t + 1) ^ (-θ)))
      = (1 - g) / m.ωr * (g ^ K * ∑ t ∈ Finset.range K,
          (g⁻¹) ^ (t + 1) * (waitCount a V0 (t + 1) ^ (-θ) -
            waitCount a (V0 + δ) (t + 1) ^ (-θ))) := by ring
    _ = (1 - g) / m.ωr * ∑ t ∈ Finset.range K, g ^ K *
          ((g⁻¹) ^ (t + 1) * (waitCount a V0 (t + 1) ^ (-θ) -
            waitCount a (V0 + δ) (t + 1) ^ (-θ))) := by rw [Finset.mul_sum]
    _ = (1 - g) / m.ωr * ∑ t ∈ Finset.range K, g ^ (K - (t + 1)) *
          (waitCount a V0 (t + 1) ^ (-θ) -
            waitCount a (V0 + δ) (t + 1) ^ (-θ)) := by
          congr 1
          exact Finset.sum_congr rfl hterm


/-- **Axiom B fails on the mere wait when `ω_r < ζ ω_H`**: at the growth rate
`R = e^((ζ ω_H + ω_r) d / 2)` (so `a R < 1`), for every `K₀` there are `K ≥ K₀` and
`0 < ε ≤ 1` such that a release of `ε R^K` after `K` stays lowers `V_L` at the start strictly
more than a release at once (adding `ε` to the count at the start only). -/
theorem waitHier_axiomB_fails {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : m.p₀ = 1)
    (hrate : m.ωr < m.ζ * m.ωH)
    {V0 Lx : ℝ} (hV0 : 1 ≤ V0) :
    ∃ R : ℝ, 0 < R ∧ expFactor m.ωH d ^ m.ζ * R < 1 ∧
      ∀ K0 : ℕ, ∃ K : ℕ, K0 ≤ K ∧ ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
        stayExp m.ωr d *
          (waitCount (expFactor m.ωH d ^ m.ζ) V0 K ^ (-(m.η / m.ζ)) -
            (waitCount (expFactor m.ωH d ^ m.ζ) V0 K + ε) ^ (-(m.η / m.ζ))) <
        (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
          (waitHier K d).metricVL m (fun _ _ => V0 + ε * R ^ K) (fun _ => Lx) [⟨(), 0⟩] := by
  set A : ℝ := m.ζ * m.ωH with hA
  set G : ℝ := m.ωr with hG
  set θ : ℝ := m.η / m.ζ with hθ
  set a : ℝ := expFactor m.ωH d ^ m.ζ with ha_def
  set g : ℝ := expFactor m.ωr d with hg_def
  set R : ℝ := Real.exp ((A + G) / 2 * d) with hR_def
  have hG0 : 0 < G := hr
  have hGltA : G < A := hrate
  have hA0 : 0 < A := lt_trans hG0 hGltA
  have hAeq : a = Real.exp (-(A * d)) := by
    rw [ha_def, expFactor_rpow, hA]
  have hg_eq : g = Real.exp (-(G * d)) := by
    rw [hg_def, hG, expFactor]
  have ha0 : 0 < a := by rw [hAeq]; exact Real.exp_pos _
  have hg0 : 0 < g := by rw [hg_eq]; exact Real.exp_pos _
  have ha1 : a < 1 := by
    rw [hAeq, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by nlinarith)
  have hg1 : g < 1 := by
    rw [hg_eq, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by nlinarith)
  have hθ0 : 0 < θ := div_pos hη hζ
  have htw : 0 < stayExp m.ωr d := by
    rw [stayExp, ← hg_def]
    exact div_pos (sub_pos.2 hg1) hr
  have hR0 : 0 < R := by rw [hR_def]; exact Real.exp_pos _
  have haR : a * R < 1 := by
    rw [hAeq, hR_def, ← Real.exp_add, ← Real.exp_zero, Real.exp_lt_exp]
    nlinarith [hd, hGltA]
  refine ⟨R, hR0, haR, fun K0 => ?_⟩
  set M : ℝ := 1 / (1 - a) + V0 + 1 with hM
  have hMpos : 0 < M := by
    have h1 : 0 < 1 / (1 - a) := by positivity
    rw [hM]; linarith
  set lam : ℝ := (A - G) / 4 * d with hlam
  have hlampos : 0 < lam := by
    have h1 : 0 < A - G := sub_pos.2 hGltA
    rw [hlam]; positivity
  have htend : Tendsto (fun K : ℕ => Real.exp (lam * (K : ℝ))) atTop atTop := by
    have h1 : Tendsto (fun K : ℕ => lam * (K : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hlampos (tendsto_natCast_atTop_atTop (R := ℝ))
    exact Real.tendsto_exp_atTop.comp h1
  have hev : ∀ᶠ K : ℕ in atTop, M ^ (θ + 1) < Real.exp (lam * (K : ℝ)) :=
    htend.eventually (Ioi_mem_atTop (M ^ (θ + 1)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K1, hK1⟩ := hev
  set K : ℕ := max K0 (max K1 8) with hK_def
  have hKge : K0 ≤ K := by rw [hK_def]; exact le_max_left _ _
  have hK8 : 8 ≤ K := by
    rw [hK_def]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hKK1 : K1 ≤ K := by
    rw [hK_def]; exact le_trans (le_max_left K1 8) (le_max_right K0 (max K1 8))
  refine ⟨K, hKge, ?_⟩
  set j1 : ℕ := K / 4 with hj1_def
  have hj1pos : 1 ≤ j1 := by rw [hj1_def]; omega
  have hj1K : j1 ≤ K := by rw [hj1_def]; omega
  have hj1le : (j1 : ℝ) ≤ (K : ℝ) / 4 := by
    rw [hj1_def]
    exact Nat.cast_div_le
  set δ : ℝ := (a ^ j1)⁻¹ with hδ_def
  set ε : ℝ := δ / R ^ K with hε_def
  have hδpos : 0 < δ := by rw [hδ_def]; exact inv_pos.2 (pow_pos ha0 j1)
  have hRpow : 0 < R ^ K := pow_pos hR0 K
  have hεpos : 0 < ε := by rw [hε_def]; exact div_pos hδpos hRpow
  have hεδ : ε * R ^ K = δ := by
    rw [hε_def]
    field_simp [hRpow.ne']
  have hja : a ^ j1 * δ = 1 := by
    rw [hδ_def]; exact mul_inv_cancel₀ (pow_ne_zero _ ha0.ne')
  have haj : a ^ j1 ≠ 0 := pow_ne_zero _ ha0.ne'
  have hε1 : ε ≤ 1 := by
    have hprod : a ^ j1 * R ^ K = Real.exp (d * ((A + G) / 2 * (K : ℝ) - A * (j1 : ℝ))) := by
      have h2 : a ^ j1 = Real.exp (-(A * d) * (j1 : ℝ)) := by
        rw [hAeq, ← Real.exp_nat_mul]
        congr 1; ring
      have h3 : R ^ K = Real.exp ((A + G) / 2 * d * (K : ℝ)) := by
        rw [hR_def, ← Real.exp_nat_mul]
        congr 1; ring
      rw [h2, h3, ← Real.exp_add]
      congr 1; ring
    have hexp : 0 ≤ d * ((A + G) / 2 * (K : ℝ) - A * (j1 : ℝ)) := by
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      have hkj : (j1 : ℝ) * 4 ≤ (K : ℝ) := by linarith
      have hmul : A * ((j1 : ℝ) * 4) ≤ A * (K : ℝ) := mul_le_mul_of_nonneg_left hkj hA0.le
      have hnonneg : 0 ≤ (A + G) / 2 * (K : ℝ) - A * (j1 : ℝ) := by nlinarith [hmul, hA0, hG0, hK0]
      exact mul_nonneg hd.le hnonneg
    have hge1 : 1 ≤ a ^ j1 * R ^ K := by
      rw [hprod, ← Real.exp_zero]
      exact Real.exp_le_exp.2 hexp
    have h4 : δ ≤ R ^ K := by
      rw [hδ_def]
      have h5 := mul_le_mul_of_nonneg_left hge1 (inv_nonneg.2 (pow_pos ha0 j1).le)
      rw [mul_one] at h5
      have heq : (a ^ j1)⁻¹ * (a ^ j1 * R ^ K) = R ^ K := by
        rw [← mul_assoc, inv_mul_cancel₀ haj, one_mul]
      rwa [heq] at h5
    rw [hε_def, div_le_one hRpow]
    exact h4
  refine ⟨ε, hεpos, hε1, ?_⟩
  have hsum := waitHier_metricVL_sub_const_sum (K := K) d m hζ hξ hη hp
    (V0 := V0) (δ := ε * R ^ K) (Lx := Lx) hV0 (by positivity)
  have hVplus : ∀ j : ℕ, waitCount a (V0 + ε * R ^ K) j =
      waitCount a V0 j + a ^ j * δ := by
    intro j
    rw [hεδ]
    have h := waitCount_sub a V0 (V0 + δ) j
    have h' : V0 + δ - V0 = δ := by ring
    rw [h'] at h
    linarith
  have hVle : ∀ j : ℕ, waitCount a V0 j ≤ 1 / (1 - a) + V0 :=
    fun j => waitCount_le_of_lt_one ha0.le ha1 hV0 j
  have hVge : ∀ j : ℕ, 1 ≤ waitCount a V0 j :=
    fun j => one_le_waitCount ha0.le hV0 j
  have hterm_nonneg : ∀ t ∈ Finset.range K,
      0 ≤ g ^ (K - (t + 1)) *
        (waitCount a V0 (t + 1) ^ (-θ) - waitCount a (V0 + ε * R ^ K) (t + 1) ^ (-θ)) := by
    intro t ht
    apply mul_nonneg (pow_nonneg hg0.le _)
    rw [hVplus (t + 1)]
    have hx1 : 1 ≤ waitCount a V0 (t + 1) := hVge _
    have hxpos : 0 < waitCount a V0 (t + 1) := by linarith
    have hle : waitCount a V0 (t + 1) ≤ waitCount a V0 (t + 1) + a ^ (t + 1) * δ := by
      have hnn : 0 ≤ a ^ (t + 1) * δ := mul_nonneg (pow_nonneg ha0.le _) hδpos.le
      linarith
    have hrp := Real.rpow_le_rpow_of_nonpos hxpos hle (by linarith : -θ ≤ 0)
    linarith
  have hj1mem : j1 - 1 ∈ Finset.range K := Finset.mem_range.2 (by omega)
  have hsingle := Finset.single_le_sum
    (f := fun t : ℕ => g ^ (K - (t + 1)) *
      (waitCount a V0 (t + 1) ^ (-θ) - waitCount a (V0 + ε * R ^ K) (t + 1) ^ (-θ)))
    hterm_nonneg hj1mem
  have hj1sub : j1 - 1 + 1 = j1 := Nat.sub_add_cancel hj1pos
  rw [hj1sub] at hsingle
  have hx1 : 1 ≤ waitCount a V0 j1 := hVge j1
  have hxle : waitCount a V0 j1 ≤ 1 / (1 - a) + V0 := hVle j1
  have hVp : waitCount a (V0 + ε * R ^ K) j1 = waitCount a V0 j1 + 1 := by
    rw [hVplus j1, hja]
  have hyM : waitCount a (V0 + ε * R ^ K) j1 ≤ M := by
    rw [hVp, hM]; linarith
  have hxy : waitCount a V0 j1 ≤ waitCount a (V0 + ε * R ^ K) j1 := by
    rw [hVp]; linarith
  have hpt := (rpow_neg_sub_bounds (θ := θ) (x := waitCount a V0 j1)
    (y := waitCount a (V0 + ε * R ^ K) j1) (M := M) hθ0 hx1 hxy hyM).1
  have hdiff1 : waitCount a (V0 + ε * R ^ K) j1 - waitCount a V0 j1 = 1 := by
    rw [hVp]; ring
  rw [hdiff1, mul_one] at hpt
  have hterm_lb : θ * M ^ (-(θ + 1)) * g ^ (K - j1) ≤
      g ^ (K - j1) * (waitCount a V0 j1 ^ (-θ) -
        waitCount a (V0 + ε * R ^ K) j1 ^ (-θ)) := by
    have hgK : 0 ≤ g ^ (K - j1) := pow_nonneg hg0.le _
    have h1 := mul_le_mul_of_nonneg_left hpt hgK
    linarith [mul_comm (g ^ (K - j1)) (θ * M ^ (-(θ + 1)))]
  have hD_lb : stayExp m.ωr d * (θ * M ^ (-(θ + 1)) * g ^ (K - j1)) ≤
      (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
        (waitHier K d).metricVL m (fun _ _ => V0 + ε * R ^ K) (fun _ => Lx) [⟨(), 0⟩] := by
    rw [hsum]
    exact mul_le_mul_of_nonneg_left (hterm_lb.trans hsingle) htw.le
  have hupper : stayExp m.ωr d *
        (waitCount a V0 K ^ (-θ) - (waitCount a V0 K + ε) ^ (-θ)) ≤
      stayExp m.ωr d * (θ * ε) := by
    apply mul_le_mul_of_nonneg_left _ htw.le
    have hK1' : 1 ≤ waitCount a V0 K := hVge K
    have hxy' : waitCount a V0 K ≤ waitCount a V0 K + ε := by linarith
    have hpt' := (rpow_neg_sub_bounds (θ := θ) (x := waitCount a V0 K)
      (y := waitCount a V0 K + ε) (M := waitCount a V0 K + ε) hθ0 hK1' hxy' le_rfl).2
    have hsub : waitCount a V0 K + ε - waitCount a V0 K = ε := by ring
    rwa [hsub] at hpt'
  have hprod_ge : Real.exp (lam * (K : ℝ)) ≤ g ^ (K - j1) * a ^ j1 * R ^ K := by
    have h1 : g ^ (K - j1) = Real.exp (-(G * d) * ((K : ℝ) - j1)) := by
      rw [hg_eq, ← Real.exp_nat_mul]
      congr 1
      rw [Nat.cast_sub hj1K]
      ring
    have h2 : a ^ j1 = Real.exp (-(A * d) * (j1 : ℝ)) := by
      rw [hAeq, ← Real.exp_nat_mul]
      congr 1; ring
    have h3 : R ^ K = Real.exp ((A + G) / 2 * d * (K : ℝ)) := by
      rw [hR_def, ← Real.exp_nat_mul]
      congr 1; ring
    rw [h1, h2, h3, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    rw [hlam]
    have hgoal : -(G * d) * ((K : ℝ) - j1) + -(A * d) * (j1 : ℝ) + (A + G) / 2 * d * (K : ℝ) -
        (A - G) / 4 * d * (K : ℝ) = (A - G) * d * ((K : ℝ) / 4 - (j1 : ℝ)) := by ring
    have hnonneg : 0 ≤ (A - G) * d * ((K : ℝ) / 4 - (j1 : ℝ)) := by
      refine mul_nonneg (mul_nonneg (sub_pos.2 hGltA).le hd.le) ?_
      linarith [hj1le]
    linarith [hgoal, hnonneg]
  have hKM : M ^ (θ + 1) < g ^ (K - j1) * a ^ j1 * R ^ K :=
    lt_of_lt_of_le (hK1 K hKK1) hprod_ge
  have hmul : M ^ (θ + 1) * ε < g ^ (K - j1) * a ^ j1 * R ^ K * ε :=
    mul_lt_mul_of_pos_right hKM hεpos
  have hcancel : g ^ (K - j1) * a ^ j1 * R ^ K * ε = g ^ (K - j1) := by
    rw [hε_def, hδ_def]
    have hRne : R ^ K ≠ 0 := hRpow.ne'
    field_simp [haj, hRne]
  rw [hcancel] at hmul
  have hMpow : M ^ (-(θ + 1)) * M ^ (θ + 1) = 1 := by
    rw [Real.rpow_neg hMpos.le]
    exact inv_mul_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hMpos _))
  have hfac : 0 < stayExp m.ωr d * θ * M ^ (-(θ + 1)) := by
    have h1 : 0 < M ^ (-(θ + 1)) := Real.rpow_pos_of_pos hMpos _
    positivity
  have hstep := mul_lt_mul_of_pos_left hmul hfac
  have hL : stayExp m.ωr d * θ * M ^ (-(θ + 1)) * (M ^ (θ + 1) * ε) =
      stayExp m.ωr d * θ * ε := by
    calc stayExp m.ωr d * θ * M ^ (-(θ + 1)) * (M ^ (θ + 1) * ε)
        = stayExp m.ωr d * θ * (M ^ (-(θ + 1)) * M ^ (θ + 1)) * ε := by ring
      _ = stayExp m.ωr d * θ * 1 * ε := by rw [hMpow]
      _ = stayExp m.ωr d * θ * ε := by ring
  rw [hL] at hstep
  calc stayExp m.ωr d *
        (waitCount a V0 K ^ (-θ) - (waitCount a V0 K + ε) ^ (-θ))
      ≤ stayExp m.ωr d * (θ * ε) := hupper
    _ < stayExp m.ωr d * θ * M ^ (-(θ + 1)) * g ^ (K - j1) := by
        simpa [mul_assoc] using hstep
    _ ≤ (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
          (waitHier K d).metricVL m (fun _ _ => V0 + ε * R ^ K) (fun _ => Lx) [⟨(), 0⟩] := by
        simpa [mul_assoc] using hD_lb


/-- **The value of an asset at the edge as a sum over the moments before it**, for a general unit
of volume `p₀ > 0`: raising the continuation count at the edge by `δ ≥ 0` lowers `V_L` at the
start by `stayExp ω_r d` times
`∑_{t < K} g^(K − (t + 1)) (V(t + 1)^(−θ) − V′(t + 1)^(−θ))`, with `V = waitCount a V0`,
`V′ = waitCount a (V0 + δ)`, `a = p₀^(ζ − 1) * expFactor ω_H d ^ ζ`, `g = expFactor ω_r d`,
`θ = η/ζ`. -/
theorem waitHier_metricVL_sub_const_sum_gen {K : ℕ} (d : ℝ) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : 0 < m.p₀)
    {V0 δ Lx : ℝ} (hV0 : 1 ≤ V0) (hδ : 0 ≤ δ) :
    (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
        (waitHier K d).metricVL m (fun _ _ => V0 + δ) (fun _ => Lx) [⟨(), 0⟩] =
      stayExp m.ωr d * ∑ t ∈ Finset.range K,
        (expFactor m.ωr d) ^ (K - (t + 1)) *
          (waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) V0 (t + 1) ^ (-(m.η / m.ζ)) -
            waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) (V0 + δ) (t + 1) ^
              (-(m.η / m.ζ))) := by
  have h := waitHier_metricVL_sub_const_gen (K := K) d m hζ hξ hη hp (Vx0 := V0) (Vy0 := V0 + δ)
    (Lx := Lx) (Ly := Lx) hV0 (by linarith)
  simp only [sub_self, add_zero] at h
  rw [h]
  set a := m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ with ha_def
  set g := expFactor m.ωr d with hg_def
  set θ := m.η / m.ζ with hθ_def
  have hgne : g ≠ 0 := by
    rw [hg_def, expFactor]
    exact (Real.exp_pos _).ne'
  unfold promiseSum lossAt
  rw [show stayExp m.ωr d = (1 - g) / m.ωr by rw [stayExp, ← hg_def]]
  have hterm : ∀ t ∈ Finset.range K,
      g ^ K * ((g⁻¹) ^ (t + 1) * (waitCount a V0 (t + 1) ^ (-θ) -
          waitCount a (V0 + δ) (t + 1) ^ (-θ))) =
        g ^ (K - (t + 1)) * (waitCount a V0 (t + 1) ^ (-θ) -
          waitCount a (V0 + δ) (t + 1) ^ (-θ)) := by
    intro t ht
    have hlt : t + 1 ≤ K := Nat.succ_le_of_lt (Finset.mem_range.mp ht)
    have hpow : g ^ K * (g⁻¹) ^ (t + 1) = g ^ (K - (t + 1)) := by
      rw [inv_pow, ← pow_sub₀ g hgne hlt]
    calc g ^ K * ((g⁻¹) ^ (t + 1) * (waitCount a V0 (t + 1) ^ (-θ) -
          waitCount a (V0 + δ) (t + 1) ^ (-θ)))
        = (g ^ K * (g⁻¹) ^ (t + 1)) * (waitCount a V0 (t + 1) ^ (-θ) -
          waitCount a (V0 + δ) (t + 1) ^ (-θ)) := by ring
      _ = g ^ (K - (t + 1)) * (waitCount a V0 (t + 1) ^ (-θ) -
          waitCount a (V0 + δ) (t + 1) ^ (-θ)) := by rw [hpow]
  calc g ^ K * ((1 / m.ωr) * (1 - g) * ∑ t ∈ Finset.range K,
        (g⁻¹) ^ (t + 1) * (waitCount a V0 (t + 1) ^ (-θ) -
          waitCount a (V0 + δ) (t + 1) ^ (-θ)))
      = (1 - g) / m.ωr * (g ^ K * ∑ t ∈ Finset.range K,
          (g⁻¹) ^ (t + 1) * (waitCount a V0 (t + 1) ^ (-θ) -
            waitCount a (V0 + δ) (t + 1) ^ (-θ))) := by ring
    _ = (1 - g) / m.ωr * ∑ t ∈ Finset.range K, g ^ K *
          ((g⁻¹) ^ (t + 1) * (waitCount a V0 (t + 1) ^ (-θ) -
            waitCount a (V0 + δ) (t + 1) ^ (-θ))) := by rw [Finset.mul_sum]
    _ = (1 - g) / m.ωr * ∑ t ∈ Finset.range K, g ^ (K - (t + 1)) *
          (waitCount a V0 (t + 1) ^ (-θ) -
            waitCount a (V0 + δ) (t + 1) ^ (-θ)) := by
          congr 1
          exact Finset.sum_congr rfl hterm


/-- **Axiom B fails on the mere wait for a general unit of volume `p₀ > 0` when
`p₀^(ζ − 1) expFactor ω_H d ^ ζ < expFactor ω_r d`**: there is a growth rate `R > 0` with
`p₀^(ζ − 1) expFactor ω_H d ^ ζ * R < 1` such that for every `K₀` there are `K ≥ K₀` and
`0 < ε ≤ 1` with a release of `ε R^K` after `K` stays strictly better for `V_L` than a release at
once. -/
theorem waitHier_axiomB_fails_gen {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hp : 0 < m.p₀)
    (hag : m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ < expFactor m.ωr d)
    {V0 Lx : ℝ} (hV0 : 1 ≤ V0) :
    ∃ R : ℝ, 0 < R ∧ m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ * R < 1 ∧
      ∀ K0 : ℕ, ∃ K : ℕ, K0 ≤ K ∧ ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
        stayExp m.ωr d *
          (waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) V0 K ^ (-(m.η / m.ζ)) -
            (waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) V0 K + ε) ^
              (-(m.η / m.ζ))) <
        (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
          (waitHier K d).metricVL m (fun _ _ => V0 + ε * R ^ K) (fun _ => Lx) [⟨(), 0⟩] := by
  set Ea : ℝ := m.ζ * m.ωH * d - (m.ζ - 1) * Real.log m.p₀ with hEa
  set Eg : ℝ := m.ωr * d with hEg
  set θ : ℝ := m.η / m.ζ with hθ
  set a : ℝ := m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ with ha_def
  set g : ℝ := expFactor m.ωr d with hg_def
  set R : ℝ := Real.exp ((Ea + Eg) / 2) with hR_def
  have hEg0 : 0 < Eg := by rw [hEg]; positivity
  have hag' : a < g := hag
  have hEa_eq : a = Real.exp (-Ea) := by
    rw [ha_def, hEa, expFactor_rpow, Real.rpow_def_of_pos hp, ← Real.exp_add]
    congr 1
    ring
  have hg_eq : g = Real.exp (-Eg) := by
    rw [hg_def, hEg, expFactor]
  have hEgltA : Eg < Ea := by
    have h := hag'
    rw [hEa_eq, hg_eq, Real.exp_lt_exp] at h
    linarith
  have hEa0 : 0 < Ea := lt_trans hEg0 hEgltA
  have ha0 : 0 < a := by rw [hEa_eq]; exact Real.exp_pos _
  have hg0 : 0 < g := by rw [hg_eq]; exact Real.exp_pos _
  have ha1 : a < 1 := by
    rw [hEa_eq, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hg1 : g < 1 := by
    rw [hg_eq, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hθ0 : 0 < θ := div_pos hη hζ
  have htw : 0 < stayExp m.ωr d := by
    rw [stayExp, ← hg_def]
    exact div_pos (sub_pos.2 hg1) hr
  have hR0 : 0 < R := by rw [hR_def]; exact Real.exp_pos _
  have haR : a * R < 1 := by
    rw [hEa_eq, hR_def, ← Real.exp_add, ← Real.exp_zero, Real.exp_lt_exp]
    nlinarith [hEgltA]
  refine ⟨R, hR0, haR, fun K0 => ?_⟩
  set M : ℝ := 1 / (1 - a) + V0 + 1 with hM
  have hMpos : 0 < M := by
    have h1 : 0 < 1 / (1 - a) := by positivity
    rw [hM]; linarith
  set lam : ℝ := (Ea - Eg) / 4 with hlam
  have hlampos : 0 < lam := by
    have h1 : 0 < Ea - Eg := sub_pos.2 hEgltA
    rw [hlam]; positivity
  have htend : Tendsto (fun K : ℕ => Real.exp (lam * (K : ℝ))) atTop atTop := by
    have h1 : Tendsto (fun K : ℕ => lam * (K : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hlampos (tendsto_natCast_atTop_atTop (R := ℝ))
    exact Real.tendsto_exp_atTop.comp h1
  have hev : ∀ᶠ K : ℕ in atTop, M ^ (θ + 1) < Real.exp (lam * (K : ℝ)) :=
    htend.eventually (Ioi_mem_atTop (M ^ (θ + 1)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K1, hK1⟩ := hev
  set K : ℕ := max K0 (max K1 8) with hK_def
  have hKge : K0 ≤ K := by rw [hK_def]; exact le_max_left _ _
  have hKK1 : K1 ≤ K := by
    rw [hK_def]; exact le_trans (le_max_left K1 8) (le_max_right K0 (max K1 8))
  refine ⟨K, hKge, ?_⟩
  set j1 : ℕ := K / 4 with hj1_def
  have hj1pos : 1 ≤ j1 := by rw [hj1_def]; omega
  have hj1K : j1 ≤ K := by rw [hj1_def]; omega
  have hj1le : (j1 : ℝ) ≤ (K : ℝ) / 4 := by
    rw [hj1_def]
    exact Nat.cast_div_le
  set δ : ℝ := (a ^ j1)⁻¹ with hδ_def
  set ε : ℝ := δ / R ^ K with hε_def
  have hδpos : 0 < δ := by rw [hδ_def]; exact inv_pos.2 (pow_pos ha0 j1)
  have hRpow : 0 < R ^ K := pow_pos hR0 K
  have hεpos : 0 < ε := by rw [hε_def]; exact div_pos hδpos hRpow
  have hεδ : ε * R ^ K = δ := by
    rw [hε_def]
    field_simp [hRpow.ne']
  have hja : a ^ j1 * δ = 1 := by
    rw [hδ_def]; exact mul_inv_cancel₀ (pow_ne_zero _ ha0.ne')
  have haj : a ^ j1 ≠ 0 := pow_ne_zero _ ha0.ne'
  have hε1 : ε ≤ 1 := by
    have hprod : a ^ j1 * R ^ K = Real.exp ((Ea + Eg) / 2 * (K : ℝ) - Ea * (j1 : ℝ)) := by
      have h2 : a ^ j1 = Real.exp (-Ea * (j1 : ℝ)) := by
        rw [hEa_eq, ← Real.exp_nat_mul]
        congr 1; ring
      have h3 : R ^ K = Real.exp ((Ea + Eg) / 2 * (K : ℝ)) := by
        rw [hR_def, ← Real.exp_nat_mul]
        congr 1; ring
      rw [h2, h3, ← Real.exp_add]
      congr 1; ring
    have hexp : 0 ≤ (Ea + Eg) / 2 * (K : ℝ) - Ea * (j1 : ℝ) := by
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      have hkj : (j1 : ℝ) * 4 ≤ (K : ℝ) := by linarith
      have hmul : Ea * ((j1 : ℝ) * 4) ≤ Ea * (K : ℝ) := mul_le_mul_of_nonneg_left hkj hEa0.le
      have hnonneg : 0 ≤ (Ea + Eg) / 2 * (K : ℝ) - Ea * (j1 : ℝ) := by nlinarith [hmul, hEa0, hEg0, hK0]
      exact hnonneg
    have hge1 : 1 ≤ a ^ j1 * R ^ K := by
      rw [hprod, ← Real.exp_zero]
      exact Real.exp_le_exp.2 hexp
    have h4 : δ ≤ R ^ K := by
      rw [hδ_def]
      have h5 := mul_le_mul_of_nonneg_left hge1 (inv_nonneg.2 (pow_pos ha0 j1).le)
      rw [mul_one] at h5
      have heq : (a ^ j1)⁻¹ * (a ^ j1 * R ^ K) = R ^ K := by
        rw [← mul_assoc, inv_mul_cancel₀ haj, one_mul]
      rwa [heq] at h5
    rw [hε_def, div_le_one hRpow]
    exact h4
  refine ⟨ε, hεpos, hε1, ?_⟩
  have hsum := waitHier_metricVL_sub_const_sum_gen (K := K) d m hζ hξ hη hp
    (V0 := V0) (δ := ε * R ^ K) (Lx := Lx) hV0 (by positivity)
  have hVplus : ∀ j : ℕ, waitCount a (V0 + ε * R ^ K) j =
      waitCount a V0 j + a ^ j * δ := by
    intro j
    rw [hεδ]
    have h := waitCount_sub a V0 (V0 + δ) j
    have h' : V0 + δ - V0 = δ := by ring
    rw [h'] at h
    linarith
  have hVle : ∀ j : ℕ, waitCount a V0 j ≤ 1 / (1 - a) + V0 :=
    fun j => waitCount_le_of_lt_one ha0.le ha1 hV0 j
  have hVge : ∀ j : ℕ, 1 ≤ waitCount a V0 j :=
    fun j => one_le_waitCount ha0.le hV0 j
  have hterm_nonneg : ∀ t ∈ Finset.range K,
      0 ≤ g ^ (K - (t + 1)) *
        (waitCount a V0 (t + 1) ^ (-θ) - waitCount a (V0 + ε * R ^ K) (t + 1) ^ (-θ)) := by
    intro t ht
    apply mul_nonneg (pow_nonneg hg0.le _)
    rw [hVplus (t + 1)]
    have hx1 : 1 ≤ waitCount a V0 (t + 1) := hVge _
    have hxpos : 0 < waitCount a V0 (t + 1) := by linarith
    have hle : waitCount a V0 (t + 1) ≤ waitCount a V0 (t + 1) + a ^ (t + 1) * δ := by
      have hnn : 0 ≤ a ^ (t + 1) * δ := mul_nonneg (pow_nonneg ha0.le _) hδpos.le
      linarith
    have hrp := Real.rpow_le_rpow_of_nonpos hxpos hle (by linarith : -θ ≤ 0)
    linarith
  have hj1mem : j1 - 1 ∈ Finset.range K := Finset.mem_range.2 (by omega)
  have hsingle := Finset.single_le_sum
    (f := fun t : ℕ => g ^ (K - (t + 1)) *
      (waitCount a V0 (t + 1) ^ (-θ) - waitCount a (V0 + ε * R ^ K) (t + 1) ^ (-θ)))
    hterm_nonneg hj1mem
  have hj1sub : j1 - 1 + 1 = j1 := Nat.sub_add_cancel hj1pos
  rw [hj1sub] at hsingle
  have hx1 : 1 ≤ waitCount a V0 j1 := hVge j1
  have hxle : waitCount a V0 j1 ≤ 1 / (1 - a) + V0 := hVle j1
  have hVp : waitCount a (V0 + ε * R ^ K) j1 = waitCount a V0 j1 + 1 := by
    rw [hVplus j1, hja]
  have hyM : waitCount a (V0 + ε * R ^ K) j1 ≤ M := by
    rw [hVp, hM]; linarith
  have hxy : waitCount a V0 j1 ≤ waitCount a (V0 + ε * R ^ K) j1 := by
    rw [hVp]; linarith
  have hpt := (rpow_neg_sub_bounds (θ := θ) (x := waitCount a V0 j1)
    (y := waitCount a (V0 + ε * R ^ K) j1) (M := M) hθ0 hx1 hxy hyM).1
  have hdiff1 : waitCount a (V0 + ε * R ^ K) j1 - waitCount a V0 j1 = 1 := by
    rw [hVp]; ring
  rw [hdiff1, mul_one] at hpt
  have hterm_lb : θ * M ^ (-(θ + 1)) * g ^ (K - j1) ≤
      g ^ (K - j1) * (waitCount a V0 j1 ^ (-θ) -
        waitCount a (V0 + ε * R ^ K) j1 ^ (-θ)) := by
    have hgK : 0 ≤ g ^ (K - j1) := pow_nonneg hg0.le _
    have h1 := mul_le_mul_of_nonneg_left hpt hgK
    linarith [mul_comm (g ^ (K - j1)) (θ * M ^ (-(θ + 1)))]
  have hD_lb : stayExp m.ωr d * (θ * M ^ (-(θ + 1)) * g ^ (K - j1)) ≤
      (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
        (waitHier K d).metricVL m (fun _ _ => V0 + ε * R ^ K) (fun _ => Lx) [⟨(), 0⟩] := by
    rw [hsum]
    exact mul_le_mul_of_nonneg_left (hterm_lb.trans hsingle) htw.le
  have hupper : stayExp m.ωr d *
        (waitCount a V0 K ^ (-θ) - (waitCount a V0 K + ε) ^ (-θ)) ≤
      stayExp m.ωr d * (θ * ε) := by
    apply mul_le_mul_of_nonneg_left _ htw.le
    have hK1' : 1 ≤ waitCount a V0 K := hVge K
    have hxy' : waitCount a V0 K ≤ waitCount a V0 K + ε := by linarith
    have hpt' := (rpow_neg_sub_bounds (θ := θ) (x := waitCount a V0 K)
      (y := waitCount a V0 K + ε) (M := waitCount a V0 K + ε) hθ0 hK1' hxy' le_rfl).2
    have hsub : waitCount a V0 K + ε - waitCount a V0 K = ε := by ring
    rwa [hsub] at hpt'
  have hprod_ge : Real.exp (lam * (K : ℝ)) ≤ g ^ (K - j1) * a ^ j1 * R ^ K := by
    have h1 : g ^ (K - j1) = Real.exp (-Eg * ((K : ℝ) - j1)) := by
      rw [hg_eq, ← Real.exp_nat_mul]
      congr 1
      rw [Nat.cast_sub hj1K]
      ring
    have h2 : a ^ j1 = Real.exp (-Ea * (j1 : ℝ)) := by
      rw [hEa_eq, ← Real.exp_nat_mul]
      congr 1; ring
    have h3 : R ^ K = Real.exp ((Ea + Eg) / 2 * (K : ℝ)) := by
      rw [hR_def, ← Real.exp_nat_mul]
      congr 1; ring
    rw [h1, h2, h3, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    rw [hlam]
    have hgoal : -Eg * ((K : ℝ) - j1) + -Ea * (j1 : ℝ) + (Ea + Eg) / 2 * (K : ℝ) -
        (Ea - Eg) / 4 * (K : ℝ) = (Ea - Eg) * ((K : ℝ) / 4 - (j1 : ℝ)) := by ring
    have hnonneg : 0 ≤ (Ea - Eg) * ((K : ℝ) / 4 - (j1 : ℝ)) := by
      refine mul_nonneg (sub_pos.2 hEgltA).le ?_
      linarith [hj1le]
    linarith [hgoal, hnonneg]
  have hKM : M ^ (θ + 1) < g ^ (K - j1) * a ^ j1 * R ^ K :=
    lt_of_lt_of_le (hK1 K hKK1) hprod_ge
  have hmul : M ^ (θ + 1) * ε < g ^ (K - j1) * a ^ j1 * R ^ K * ε :=
    mul_lt_mul_of_pos_right hKM hεpos
  have hcancel : g ^ (K - j1) * a ^ j1 * R ^ K * ε = g ^ (K - j1) := by
    rw [hε_def, hδ_def]
    have hRne : R ^ K ≠ 0 := hRpow.ne'
    field_simp [haj, hRne]
  rw [hcancel] at hmul
  have hMpow : M ^ (-(θ + 1)) * M ^ (θ + 1) = 1 := by
    rw [Real.rpow_neg hMpos.le]
    exact inv_mul_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hMpos _))
  have hfac : 0 < stayExp m.ωr d * θ * M ^ (-(θ + 1)) := by
    have h1 : 0 < M ^ (-(θ + 1)) := Real.rpow_pos_of_pos hMpos _
    positivity
  have hstep := mul_lt_mul_of_pos_left hmul hfac
  have hL : stayExp m.ωr d * θ * M ^ (-(θ + 1)) * (M ^ (θ + 1) * ε) =
      stayExp m.ωr d * θ * ε := by
    calc stayExp m.ωr d * θ * M ^ (-(θ + 1)) * (M ^ (θ + 1) * ε)
        = stayExp m.ωr d * θ * (M ^ (-(θ + 1)) * M ^ (θ + 1)) * ε := by ring
      _ = stayExp m.ωr d * θ * 1 * ε := by rw [hMpow]
      _ = stayExp m.ωr d * θ * ε := by ring
  rw [hL] at hstep
  calc stayExp m.ωr d *
        (waitCount a V0 K ^ (-θ) - (waitCount a V0 K + ε) ^ (-θ))
      ≤ stayExp m.ωr d * (θ * ε) := hupper
    _ < stayExp m.ωr d * θ * M ^ (-(θ + 1)) * g ^ (K - j1) := by
        simpa [mul_assoc] using hstep
    _ ≤ (waitHier K d).metricVL m (fun _ _ => V0) (fun _ => Lx) [⟨(), 0⟩] -
          (waitHier K d).metricVL m (fun _ _ => V0 + ε * R ^ K) (fun _ => Lx) [⟨(), 0⟩] := by
        simpa [mul_assoc] using hD_lb


end TwoRates

end SafeAgents
