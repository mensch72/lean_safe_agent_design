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
* **`waitHier_metricVL_sub`**: the difference of `V_L` at the start of the wait for two
  continuations is `g^K` times `promiseSum (1/ω_r) g (η/ζ) V₁ V₂ K` plus the difference of the
  continuation powerlessness.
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

end TwoRates

end SafeAgents
