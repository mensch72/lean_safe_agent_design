import SafeAgents.Power.CompoundAct
import SafeAgents.Power.CompoundMerge
import SafeAgents.Power.WholeLowSat
import Trial.Power.EventSpread
import Trial.Power.RefineTimeLow

/-!
# A metric in continuous time, and the metric when events are recorded

If a finer model records events during the stays, the count of a person takes one goal for each of
them. Divided by the rate of the records this count comes near to a count of time. This file defines
the metric that goes with the count of time, and brings the metric of a refined hierarchy
(`Hierarchy.ticks`) into a form whose limit can be taken; the limits of the higher levels are in
`RefineTimeDense.lean` and `RefineTimeRule.lean`.

* **The metric in continuous time**: `Hierarchy.timeCount` (every stay adds its discounted length),
  the lack of power at the time `τ` of a stay, `Hierarchy.timeLow`, which reads
  `e^(ζ ω_H τ) (V − ∫₀^τ e^(−ζ ω_H s) ds)` in place of the count `V` at the beginning, and
  `Hierarchy.timeVL`, in which a stay of the length `ℓ` adds `∫₀^ℓ e^(−ω_r τ) low(τ) dτ`. From them
  the levels `timeP`, `timeL`, the values `timeQ` of the robot's actions and its soft rule `timePi`.
* **Ever denser records** (`Hierarchy.DenseRecords`): in every state the events are evenly spread in
  the limit (`EvenlySpread`), at one rate for all states.
* `Hierarchy.tendsto_count_dense`: the count divided by the rate tends to the count of time.
* `Hierarchy.metricVL_ticks`: the count of powerlessness of the refined hierarchy is that of the
  coarse one in which every part of a stay has the lack of power at its beginning.
* `EvenlySpread.tendsto_leftAfter`, `EvenlySpread.le_leftAfter`: what is left of a count at a time
  of the stay has a limit, and it is never less than what lies beyond the stay.
-/

open MeasureTheory Filter Topology

namespace SafeAgents

/-! ### The weight of powerlessness as a function of the counts -/

section Weight

variable {H : Type} [Fintype H] {ζ ξ η : ℝ} {ω : H → ℝ}

/-- The weight of powerlessness changes by a power of the unit in which the counts are given.

* `H`, `[Fintype H]`, `ζ`, `ξ`, `η`, `ω`: as in `lowWeight` (implicit)
* `hξ`: the exponent `ξ` is not 0
* `c`, `hc`: the change of the unit, positive (the first one implicit)
* `hω`: no weight of a player is negative
* `V`, `hV`: the counts, not negative (the first one implicit)

The result is an equality. -/
theorem lowWeight_mul (hξ : ξ ≠ 0) {c : ℝ} (hc : 0 < c) (hω : ∀ h, 0 ≤ ω h) {V : H → ℝ}
    (hV : ∀ h, 0 ≤ V h) :
    lowWeight ζ ξ η ω (fun h => c * V h) = c ^ (-(η / ζ)) * lowWeight ζ ξ η ω V := by
  have h1 : lowAgg ζ ξ ω (fun h => c * V h) = c ^ (-(ξ / ζ)) * lowAgg ζ ξ ω V := by
    unfold lowAgg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Real.mul_rpow hc.le (hV h)]
    ring
  have h2 : 0 ≤ lowAgg ζ ξ ω V :=
    Finset.sum_nonneg fun h _ => mul_nonneg (hω h) (Real.rpow_nonneg (hV h) _)
  rw [lowWeight, h1, Real.mul_rpow (Real.rpow_nonneg hc.le _) h2, ← Real.rpow_mul hc.le, lowWeight]
  congr 2
  field_simp

/-- It does not grow with the counts.

* `H`, `[Fintype H]`, `ζ`, `ξ`, `η`, `ω`: as in `lowWeight` (implicit)
* `hζ`, `hξ`, `hη`: the exponents are positive
* `hω`: no weight of a player is negative
* `V`, `V'`, `hV`, `h`: the counts, the first ones positive and at most the second ones (the first
  two implicit)

The result is an inequality. -/
theorem lowWeight_anti (hζ : 0 < ζ) (hξ : 0 < ξ) (hη : 0 < η) (hω : ∀ h, 0 ≤ ω h) {V V' : H → ℝ}
    (hV : ∀ h, 0 < V h) (h : ∀ h, V h ≤ V' h) : lowWeight ζ ξ η ω V' ≤ lowWeight ζ ξ η ω V :=
  Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => mul_nonneg (hω i)
      (Real.rpow_nonneg ((hV i).le.trans (h i)) _))
    (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (neg_nonpos.2 (by positivity)) (hV i)
        ((hV i).trans_le (h i)) (h i)) (hω i))
    (by positivity)

/-- It is continuous in positive counts.

* `H`, `[Fintype H]`, `[Nonempty H]`, `ω`: as in `lowWeight`, with at least one player (implicit)
* `ζ`, `ξ`, `η`: the exponents
* `hω`: the weights of the players are positive
* `J`, `l`, `V`, `V'`, `hV'`, `hV`: counts that tend to positive ones (the first four implicit)

The result is a limit. -/
theorem tendsto_lowWeight [Nonempty H] (ζ ξ η : ℝ) (hω : ∀ h, 0 < ω h) {J : Type*} {l : Filter J}
    {V : J → H → ℝ} {V' : H → ℝ} (hV' : ∀ h, 0 < V' h)
    (hV : ∀ h, Tendsto (fun j => V j h) l (𝓝 (V' h))) :
    Tendsto (fun j => lowWeight ζ ξ η ω (V j)) l (𝓝 (lowWeight ζ ξ η ω V')) := by
  have hA : 0 < lowAgg ζ ξ ω V' := Finset.sum_pos
    (fun h _ => mul_pos (hω h) (Real.rpow_pos_of_pos (hV' h) _)) Finset.univ_nonempty
  exact (tendsto_finsetSum _ fun h _ => ((hV h).rpow_const (Or.inl (hV' h).ne')).const_mul _)
    |>.rpow_const (Or.inl hA.ne')

/-- It is positive for positive counts.

* `H`, `[Fintype H]`, `[Nonempty H]`, `ω`: as in `lowWeight`, with at least one player (implicit)
* `ζ`, `ξ`, `η`: the exponents
* `hω`: the weights of the players are positive
* `V`, `hV`: the counts, positive (the first one implicit)

The result is an inequality. -/
theorem lowWeight_pos [Nonempty H] (ζ ξ η : ℝ) (hω : ∀ h, 0 < ω h) {V : H → ℝ}
    (hV : ∀ h, 0 < V h) : 0 < lowWeight ζ ξ η ω V :=
  Real.rpow_pos_of_pos (Finset.sum_pos
    (fun h _ => mul_pos (hω h) (Real.rpow_pos_of_pos (hV h) _)) Finset.univ_nonempty) _

end Weight

/-! ### What is left of a count, for ever denser records -/

namespace EvenlySpread

open Hierarchy

variable {I : Type*} {l : Filter I} {lam : I → ℝ} {n : I → ℕ} {t : I → ℕ → ℝ} {ℓ : ℝ}

/-- The sum over the beginnings of the parts up to an event, by the events up to it.

* `I`, `l`, `lam`, `n`, `t`, `ℓ`: the records (implicit)
* `h`: they are evenly spread
* `ρ`: the rate of the discount
* `τ`: a time
* `j`: a record

The result is an equality. -/
theorem sum_range_upTo (h : EvenlySpread l lam n t ℓ) (ρ τ : ℝ) (j : I) :
    ∑ i ∈ Finset.range (upTo (n j) (t j) τ), expFactor ρ (t j i) =
      (∑ k ∈ Finset.range (n j), if t j (k + 1) ≤ τ then expFactor ρ (t j (k + 1)) else 0) +
        (1 - expFactor ρ (t j (upTo (n j) (t j) τ))) := by
  have e1 : ((Finset.range (n j)).filter fun k => t j (k + 1) ≤ τ) =
      Finset.range (upTo (n j) (t j) τ) := by
    ext k
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, lt_upTo_iff (h.mono j)]
  have e2 := Finset.sum_range_succ (fun i => expFactor ρ (t j i)) (upTo (n j) (t j) τ)
  rw [Finset.sum_range_succ', h.zero j, expFactor_zero] at e2
  rw [← Finset.sum_filter, e1]
  linarith

/-- **What is left of a count at a time of the stay**, divided by the rate, tends to what is left if
the count of time up to then is taken away.

* `I`, `l`, `[l.IsCountablyGenerated]`, `lam`, `n`, `t`, `ℓ`: the records (implicit)
* `h`: they are evenly spread
* `hlam`: the rates grow without bound
* `ρ`: the rate of the discount
* `V`, `V'`, `hV`: the counts at the beginning, which divided by the rate tend to `V'` (the first
  two implicit)
* `τ`, `hτ`, `hτ'`: a time in the stay (the first one implicit)

The result is a limit. -/
theorem tendsto_leftAfter [l.IsCountablyGenerated] (h : EvenlySpread l lam n t ℓ)
    (hlam : Tendsto lam l atTop) (ρ : ℝ) {V : I → ℝ} {V' : ℝ}
    (hV : Tendsto (fun j => (lam j)⁻¹ * V j) l (𝓝 V')) {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ ℓ) :
    Tendsto (fun j => (lam j)⁻¹ * leftAfter ρ (t j) (V j) (upTo (n j) (t j) τ)) l
      (𝓝 (expFactor ρ (-τ) * (V' - stayLen ρ τ))) := by
  have hpos := hlam.eventually_gt_atTop 0
  have h1 := h.tendsto_last hpos hτ hτ'
  have h2 := h.tendsto_sum hpos ρ hτ hτ'
  have h3 : Tendsto (fun j => (1 - expFactor ρ (t j (upTo (n j) (t j) τ))) / lam j) l (𝓝 0) :=
    (tendsto_const_nhds.sub (((continuous_expFactor ρ).tendsto τ).comp h1)).div_atTop hlam
  have h4 := (((continuous_expFactor ρ).tendsto (-τ)).comp h1.neg).mul ((hV.sub h2).sub h3)
  rw [sub_zero] at h4
  refine h4.congr fun j => ?_
  rw [leftAfter, h.sum_range_upTo ρ τ j]
  simp only [Function.comp_apply]
  ring

/-- The sum over the beginnings of all parts of the stay, divided by the rate, tends to the
discounted length of the stay.

* `I`, `l`, `[l.IsCountablyGenerated]`, `lam`, `n`, `t`, `ℓ`: the records (implicit)
* `h`: they are evenly spread
* `hlam`: the rates grow without bound
* `ρ`: the rate of the discount
* `hℓ`: the length of the stay is not negative

The result is a limit. -/
theorem tendsto_all [l.IsCountablyGenerated] (h : EvenlySpread l lam n t ℓ)
    (hlam : Tendsto lam l atTop) (ρ : ℝ) (hℓ : 0 ≤ ℓ) :
    Tendsto (fun j => (lam j)⁻¹ *
      (1 + ∑ k ∈ Finset.range (n j), expFactor ρ (t j (k + 1)))) l (𝓝 (stayLen ρ ℓ)) := by
  have h2 := h.tendsto_sum (hlam.eventually_gt_atTop 0) ρ hℓ le_rfl
  have h3 : Tendsto (fun j => (1 : ℝ) / lam j) l (𝓝 0) := tendsto_const_nhds.div_atTop hlam
  have h4 := h3.add h2
  rw [zero_add] at h4
  refine h4.congr fun j => ?_
  have e : ∀ k ∈ Finset.range (n j), (if t j (k + 1) ≤ ℓ then expFactor ρ (t j (k + 1)) else 0) =
      expFactor ρ (t j (k + 1)) := fun k hk => by
    refine ite_eq_left (le_trans ?_ (h.last j))
    have hk' := Finset.mem_range.1 hk
    have hmono : ∀ a b, a ≤ b → b ≤ n j → t j a ≤ t j b := fun a b hab => by
      induction b, hab using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ b _ ih => exact fun hb => (ih (by omega)).trans (h.mono j b (by omega))
    exact hmono _ _ (by omega) le_rfl
  rw [Finset.sum_congr rfl e]
  ring

/-- **At every event at least what lies beyond the stay is left.**

* `I`, `l`, `lam`, `n`, `t`, `ℓ`: the records (implicit)
* `h`: they are evenly spread
* `ρ`, `hρ`: the rate of the discount, not negative (the first one implicit)
* `j`: a record
* `V`, `hV`: the count at the beginning is at least the discounted number of all events (the first
  one implicit)
* `k`, `hk`: the number of an event (the first one implicit)

The result is an inequality. -/
theorem le_leftAfter (h : EvenlySpread l lam n t ℓ) {ρ : ℝ} (hρ : 0 ≤ ρ) (j : I) {V : ℝ}
    (hV : 1 + ∑ k ∈ Finset.range (n j), expFactor ρ (t j (k + 1)) ≤ V) {k : ℕ} (hk : k ≤ n j) :
    V - (1 + ∑ k ∈ Finset.range (n j), expFactor ρ (t j (k + 1))) ≤ leftAfter ρ (t j) V k := by
  have e : 1 + ∑ k ∈ Finset.range (n j), expFactor ρ (t j (k + 1)) =
      ∑ i ∈ Finset.range (n j + 1), expFactor ρ (t j i) := by
    rw [Finset.sum_range_succ', h.zero j, expFactor_zero, add_comm]
  rw [e] at hV ⊢
  have h1 : ∑ i ∈ Finset.range k, expFactor ρ (t j i) ≤
      ∑ i ∈ Finset.range (n j + 1), expFactor ρ (t j i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun _ _ _ => (expFactor_pos _ _).le
  have h2 : 1 ≤ expFactor ρ (-t j k) := by
    unfold expFactor
    rw [mul_neg, neg_neg]
    exact Real.one_le_exp (mul_nonneg hρ (h.nonneg j k hk))
  unfold leftAfter
  nlinarith

end EvenlySpread

/-- **The usual signs of the parameters of the metric**: the exponents, the yardstick and the
discount rate of the robot are positive, and the discount rate of the persons is not negative.

* `m`: the parameters

The result is a proposition. -/
structure MetricPar.Usual (m : MetricPar) : Prop where
  /-- the exponent of the counts is positive -/
  hζ : 0 < m.ζ
  /-- the exponent of the power of all is positive -/
  hξ : 0 < m.ξ
  /-- the exponent of the long-term power is positive -/
  hη : 0 < m.η
  /-- the yardstick is positive -/
  hp : 0 < m.p₀
  /-- the discount rate of the persons is not negative -/
  hH : 0 ≤ m.ωH
  /-- the discount rate of the robot is positive -/
  hr : 0 < m.ωr

namespace Hierarchy

variable {A Ar ι : Type} {St : ι → Type} {H : Type}

/-! ### The metric in continuous time -/

/-- **The count of time**: every stay adds its discounted length in place of 1.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `m`: the parameters of the metric
* `ℓ`: the length of each stay
* `W`: the counts of time at the edge
* `h`: the player

The result is a function on the situations. -/
noncomputable def timeCount (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar)
    (ℓ : (i : ι) → St i → ℝ) (W : H → Sit ι St → ℝ) (h : H) : Sit ι St → ℝ :=
  Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) (fun i x => stayLen (m.ζ * m.ωH) (ℓ i x)) W h

/-- **The lack of power at a moment of a stay**: `2^(−η P)` for the power `P` of the counts of time
that are left at this moment.

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `m`, `ℓ`, `W`: as in `timeCount`
* `s`: the situation
* `τ`: the time since the beginning of the stay

The result is a real number. -/
noncomputable def timeLow [Fintype H] (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar)
    (ℓ : (i : ι) → St i → ℝ) (W : H → Sit ι St → ℝ) (s : Sit ι St) (τ : ℝ) : ℝ :=
  lowWeight m.ζ m.ξ m.η Hy.humans fun h =>
    expFactor (m.ζ * m.ωH) (-τ) * (Hy.timeCount m ℓ W h s - stayLen (m.ζ * m.ωH) τ)

/-- **What a stay adds to the count of powerlessness in continuous time**: the lack of power is
added up over every moment of the stay, discounted by the rate of the robot.

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `m`, `ℓ`, `W`: as in `timeCount`
* the last argument: the situation

The result is a real number (0 for the empty list, which is no situation). -/
noncomputable def timeStay [Fintype H] (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar)
    (ℓ : (i : ι) → St i → ℝ) (W : H → Sit ι St → ℝ) : Sit ι St → ℝ
  | [] => 0
  | ix :: up => ∫ τ in (0 : ℝ)..ℓ ix.1 ix.2, expFactor m.ωr τ * Hy.timeLow m ℓ W (ix :: up) τ

/-- **The count of powerlessness in continuous time**: the lack of power is added up over every
moment of every stay, discounted by the rate of the robot.

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `m`, `ℓ`, `W`: as in `timeCount`
* `VLbar`: the values at the edge

The result is a function on the situations. -/
noncomputable def timeVL [Fintype H] (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar)
    (ℓ : (i : ι) → St i → ℝ) (W : H → Sit ι St → ℝ) (VLbar : Sit ι St → ℝ) : Sit ι St → ℝ :=
  Hy.stayLow (Hy.timeStay m ℓ W) (expFactor m.ωr) VLbar

/-- **The power of all in continuous time**, `P` from the counts of time.

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `m`, `ℓ`, `W`: as in `timeCount`
* `s`: the situation

The result is a real number. -/
noncomputable def timeP [Fintype H] (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar)
    (ℓ : (i : ι) → St i → ℝ) (W : H → Sit ι St → ℝ) (s : Sit ι St) : ℝ :=
  levelP m.ξ Hy.humans fun h => levelI m.ζ (Hy.timeCount m ℓ W h s)

/-- **The long-term power in continuous time**, which follows the power through every stay.

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `m`, `ℓ`, `W`, `VLbar`: as in `timeVL`
* `s`: the situation

The result is a real number. -/
noncomputable def timeL [Fintype H] (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar)
    (ℓ : (i : ι) → St i → ℝ) (W : H → Sit ι St → ℝ) (VLbar : Sit ι St → ℝ) (s : Sit ι St) : ℝ :=
  levelL m.η (Hy.timeVL m ℓ W VLbar s)

/-- **The value of an action of the robot in continuous time.**

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `m`, `ℓ`, `W`, `VLbar`: as in `timeVL`
* `s`: the situation
* `a`: the action

The result is a real number. -/
noncomputable def timeQ [Fintype H] (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar)
    (ℓ : (i : ι) → St i → ℝ) (W : H → Sit ι St → ℝ) (VLbar : Sit ι St → ℝ) (s : Sit ι St) (a : Ar) :
    ℝ :=
  levelL m.η (Hy.afterLow (Hy.timeVL m ℓ W VLbar) a s)

/-- **The robot's soft rule in continuous time.**

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `m`, `ℓ`, `W`, `VLbar`: as in `timeVL`
* `s`: the situation
* `a`: the action

The result is a real number, the probability of the action. -/
noncomputable def timePi [Fintype H] (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar)
    (ℓ : (i : ι) → St i → ℝ) (W : H → Sit ι St → ℝ) (VLbar : Sit ι St → ℝ) (s : Sit ι St) (a : Ar) :
    ℝ :=
  softRule (Hy.menuAt s) m.β (Hy.timeQ m ℓ W VLbar s) a

/-- **Ever denser records of a hierarchy**: in every state events are recorded that are evenly
spread in the limit, at one rate for all states.

* `I`, `l`, `lam`: the records, the filter that says "in the limit", and the rate of each record
  (the first one implicit)
* `ι`, `St`: the models and their states (implicit)
* `N`: a bound on the numbers of the events of each record
* `n`, `t`: the numbers of the events in each state, and their times
* `ℓ`: the lengths of the stays

The result is a proposition. -/
structure DenseRecords {I : Type*} (l : Filter I) (lam : I → ℝ) (N : I → ℕ)
    (n : I → (i : ι) → St i → ℕ) (t : I → (i : ι) → St i → ℕ → ℝ) (ℓ : (i : ι) → St i → ℝ) :
    Prop where
  /-- in every state the events are evenly spread in the limit -/
  spread : ∀ i x, EvenlySpread l lam (fun j => n j i x) (fun j => t j i x) (ℓ i x)
  /-- the bounds are bounds -/
  bound : ∀ j i x, n j i x ≤ N j
  /-- the rates grow without bound -/
  grow : Tendsto lam l atTop
  /-- no stay has a negative length -/
  length : ∀ i x, 0 ≤ ℓ i x

section Limit

variable {Hy : Hierarchy ℝ ℝ H A Ar ι St} {m : MetricPar} {I : Type*} {l : Filter I}
  [l.IsCountablyGenerated] {lam : I → ℝ} {N : I → ℕ} {n : I → (i : ι) → St i → ℕ}
  {t : I → (i : ι) → St i → ℕ → ℝ} {ℓ : (i : ι) → St i → ℝ}

/-- The count of the coarse hierarchy with the number of recorded events for each stay, divided by
the rate of the records, tends to the count of time.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy and the parameters of the metric (implicit)
* `I`, `l`, `[l.IsCountablyGenerated]`, `lam`, `N`, `n`, `t`, `ℓ`: the records, their rates, bounds
  on the numbers of events, the numbers, the times, and the lengths of the stays (implicit)
* `hl`: the hierarchy is lawful
* `hd`: the records are ever denser
* `h`: the player
* `V`, `W`, `hV`: counts at the edge that, divided by the rate, tend to `W` (the first two implicit)
* `s`: the situation

The result is a limit. -/
theorem tendsto_stayCount_dense (hl : Hy.Lawful) (hd : DenseRecords l lam N n t ℓ) (h : H)
    {V : I → H → Sit ι St → ℝ} {W : H → Sit ι St → ℝ}
    (hV : ∀ s, Tendsto (fun j => (lam j)⁻¹ * V j h s) l (𝓝 (W h s))) (s : Sit ι St) :
    Tendsto (fun j => (lam j)⁻¹ * Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH)
      (fun i x => 1 + ∑ k ∈ Finset.range (n j i x), expFactor (m.ζ * m.ωH) (t j i x (k + 1)))
      (V j) h s) l (𝓝 (Hy.timeCount m ℓ W h s)) := by
  have key := tendsto_stayCount hl (termReal m.ζ) m.p₀ (expFactor m.ωH) h
    (μ := Measure.dirac ()) (l := l) (u := fun j _ i x => (lam j)⁻¹ *
      (1 + ∑ k ∈ Finset.range (n j i x), expFactor (m.ζ * m.ωH) (t j i x (k + 1))))
    (u' := fun i x => stayLen (m.ζ * m.ωH) (ℓ i x)) (V := fun j h s => (lam j)⁻¹ * V j h s)
    (V' := W) (fun i x => Eventually.of_forall fun _ =>
      (hd.spread i x).tendsto_all hd.grow _ (hd.length i x)) hV s
  rw [ae_dirac_eq] at key
  exact (show Tendsto _ _ _ from key).congr fun j => stayCount_smul _ _ _ _ _ _ _ _ _

/-- **The count of ever denser records, divided by their rate, tends to the count of time.** This is
`Hierarchy.tendsto_count_ticks` without chance: the events may come at any times that are evenly
spread in the limit.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy and the parameters of the metric (implicit)
* `I`, `l`, `[l.IsCountablyGenerated]`, `lam`, `N`, `n`, `t`, `ℓ`: the records, their rates, bounds
  on the numbers of events, the numbers, the times, and the lengths of the stays (implicit)
* `hl`, `hs`: the hierarchy is lawful and sound
* `hp`: the yardstick is positive
* `hd`: the records are ever denser
* `h`: the player
* `V`, `W`, `hV`: counts at the edge that, divided by the rate, tend to `W` (the first two implicit)
* `s`: the situation

The result is a limit. -/
theorem tendsto_count_dense (hl : Hy.Lawful) (hs : Hy.Sound) (hp : 0 < m.p₀)
    (hd : DenseRecords l lam N n t ℓ) (h : H)
    {V : I → H → Sit ι St → ℝ} {W : H → Sit ι St → ℝ}
    (hV : ∀ s, Tendsto (fun j => (lam j)⁻¹ * V j h s) l (𝓝 (W h s))) (s : Sit ι St) :
    Tendsto (fun j => (lam j)⁻¹ * (Hy.ticks (N j) m.p₀ (n j) (t j)).metricV m
      (fun h s => V j h (forget s)) h (label (N j + 1) s)) l (𝓝 (Hy.timeCount m ℓ W h s)) := by
  refine (tendsto_stayCount_dense (m := m) hl hd h hV s).congr fun j => ?_
  rw [metricV, count_ticks hl hs (hd.bound j) hp fun i x => (hd.spread i x).zero j]

variable [Fintype H]

/-- **The lack of power after each event of a stay**, from the count at its beginning.

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `m`: the coarse hierarchy and the parameters of the metric
* `n`, `t`: the numbers and the times of the events
* `Vbar`: the counts at the edge
* the last two arguments: the situation and the number of the event

The result is a real number. -/
noncomputable def leftLow (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar)
    (n : (i : ι) → St i → ℕ) (t : (i : ι) → St i → ℕ → ℝ) (Vbar : H → Sit ι St → ℝ) :
    Sit ι St → ℕ → ℝ
  | [], _ => 0
  | ix :: up, k => lowWeight m.ζ m.ξ m.η Hy.humans fun h =>
      leftAfter (m.ζ * m.ωH) (t ix.1 ix.2) (Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH)
        (fun i x => 1 + ∑ k ∈ Finset.range (n i x), expFactor (m.ζ * m.ωH) (t i x (k + 1)))
        Vbar h (ix :: up)) (min k (n ix.1 ix.2))

/-- **The count of powerlessness of the metric when events are recorded**: the count of the coarse
hierarchy in which every part of a stay has the lack of power at its beginning.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely
  many players, at least one, and the parameters of the metric (implicit)
* `hl`, `hs`, `hf`: the hierarchy is lawful and sound, and its moves lower the rank
* `hp`: the yardstick is positive
* `N`, `n`, `t`, `hn`, `ht`: the events: a bound on their numbers, the numbers and the times, which
  begin at 0 (the first three implicit)
* `Vbar`, `hV`: the counts at the edge, at least 1 (the first one implicit)
* `VLbar`: the values of `V_L` at the edge

The result is an equality of functions. -/
theorem metricVL_ticks_eq [Nonempty H] (hl : Hy.Lawful) (hs : Hy.Sound)
    (hf : Hy.FlowLaw) (hp : 0 < m.p₀) {N : ℕ} {n : (i : ι) → St i → ℕ}
    {t : (i : ι) → St i → ℕ → ℝ} (hn : ∀ i x, n i x ≤ N) (ht : ∀ i x, t i x 0 = 0)
    {Vbar : H → Sit ι St → ℝ} (hV : ∀ h s, 1 ≤ Vbar h s) (VLbar : Sit ι St → ℝ) :
    (Hy.ticks N m.p₀ n t).metricVL m (fun h s => Vbar h (forget s)) (fun s => VLbar (forget s)) =
      Hy.tickValue n t m.ωr (Hy.tickPart n t m.ωr (Hy.leftLow m n t Vbar))
        (Hy.stayLow (Hy.tickStay n t m.ωr (Hy.leftLow m n t Vbar)) (expFactor m.ωr) VLbar) := by
  rw [metricVL_eq (ticks_lawful hl hn m.p₀ t) (ticks_sound hs N hp n t) hp.le
    fun h s => hV h (forget s)]
  refine lowCount_ticks_eq hl hs hf hn ht m.ωr (fun i x k up hh hx => ?_) VLbar
  simp only [leftLow, metricV, count_ticks_label hl hs hn hp ht m.ζ m.ωH Vbar _ hh hx]
  rfl

/-- The count of powerlessness at the beginning of a stay.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely
  many players, at least one, and the parameters of the metric (implicit)
* `hl`, `hs`, `hf`, `hp`, `N`, `n`, `t`, `hn`, `ht`, `Vbar`, `hV`, `VLbar`: as in
  `metricVL_ticks_eq`
* `s`: the situation

The result is an equality. -/
theorem metricVL_ticks [Nonempty H] (hl : Hy.Lawful) (hs : Hy.Sound)
    (hf : Hy.FlowLaw) (hp : 0 < m.p₀) {N : ℕ} {n : (i : ι) → St i → ℕ}
    {t : (i : ι) → St i → ℕ → ℝ} (hn : ∀ i x, n i x ≤ N) (ht : ∀ i x, t i x 0 = 0)
    {Vbar : H → Sit ι St → ℝ} (hV : ∀ h s, 1 ≤ Vbar h s) (VLbar : Sit ι St → ℝ) (s : Sit ι St) :
    (Hy.ticks N m.p₀ n t).metricVL m (fun h s => Vbar h (forget s)) (fun s => VLbar (forget s))
        (label (N + 1) s) =
      Hy.stayLow (Hy.tickStay n t m.ωr (Hy.leftLow m n t Vbar)) (expFactor m.ωr) VLbar s := by
  rw [metricVL_ticks_eq hl hs hf hp hn ht hV]
  cases s with
  | nil => rfl
  | cons ix up =>
    exact (tickValue_zero Hy ht _ _ _ _ _ _).trans (congrArg (fun u => Hy.stayLow (Hy.tickStay n t
      m.ωr (Hy.leftLow m n t Vbar)) (expFactor m.ωr) VLbar (ix :: u)) (forget_label (N + 1) up))

end Limit

end Hierarchy

end SafeAgents
