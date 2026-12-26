import Trial.Power.VersionsCutTimeLow

/-!
# Long-term power if a play is cut at a time: the limits

A play is cut at the time `T`, or after `n` steps if that comes first, and some numbers `b` and `b'`
are written there (`Hierarchy.timedLow`). What does the limit of long-term power need?

* **A cut at a time needs only a positive discount rate** (`tendsto_timeLong`): when `T` grows, the
  long-term power of the play that is cut at `T` goes to that of the play without a cut, whatever
  number `b` is written at the cut. For at the time `T` all that is still to come has a weight of at
  most `e^(−ω T)`.
* **A cut after `n` steps needs that time runs on** (`Hierarchy.RunsOn`): then the values have the
  same limit for all numbers `b` and `b'`, however `n` and `T` grow together (`tendsto_bothLong`).
* **Time runs on exactly if in any given time a play makes only finitely many steps**
  (`runsOn_iff_late`): for every `T`, the chance that the play still goes on after `n` steps
  although no more than `T` has passed goes to 0 when `n` grows.
-/

namespace SafeAgents

open MeasureTheory Filter WholeLow WholeMetric Endless
open scoped ENNReal Topology

variable {H A Ar ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ RandTime H A Ar ι St}

/-- **for each number of steps, the cut at `T` changes the value by at most `C e^(−ω T)`.**

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the players, the players' actions, the robot's actions, the names
  of the models, the states of each model, the hierarchy (implicit)
* `hs`: the data of the hierarchy are sound
* `ω`, `T`: the discount rate and the time of the cut (implicit)
* `hω`, `hT`: they are not negative
* `κ`, `low`, `VLbar`: the weight of a stay without end, what the power of all counts in each
  situation, the value at the edge (implicit)
* `C`, `b`, `b'`: a bound, the number at the time `T`, the number after `n` steps (implicit)
* `hl`: what a stay without end counts lies between 0 and `C`
* `he`: the value at the edge lies between 0 and `C`
* `hb`, `hb'`: the two numbers lie between 0 and `C`
* `n`, `s`: the number of steps, and the situation

The result is the bound of the distance to the value of the play that is only cut after `n`
steps. -/
theorem timedLow_close (hs : Hy.Sound) {ω T κ : ℝ} (hω : 0 ≤ ω) (hT : 0 ≤ T)
    {low VLbar : Sit ι St → ℝ} {C b b' : ℝ} (hl : ∀ s, 0 ≤ low s * κ ∧ low s * κ ≤ C)
    (he : ∀ s, 0 ≤ VLbar s ∧ VLbar s ≤ C) (hb : 0 ≤ b ∧ b ≤ C) (hb' : 0 ≤ b' ∧ b' ≤ C) (n : ℕ)
    (s : Sit ι St) : |Hy.timedLow ω T κ low VLbar b b' n (Measure.dirac 0) s -
      Hy.cutLow (fun _ => low) (fun d => κ * (1 - RandTime.disc ω d)) (RandTime.disc ω) VLbar b'
        n s| ≤ C * expFactor ω T := by
  obtain ⟨h1, h2⟩ := timedLow_bounds hs hω hT hl he hb hb' n _ s (isTimeLaw_dirac le_rfl)
  obtain ⟨e1, e2, e3, -⟩ := parts_start ω hT
  rw [e1, e2, one_mul] at h2
  rw [e1, e3, one_mul, mul_one] at h1
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- the discount factor of a time that grows goes to 0.

* `ω`: the discount rate (implicit)
* `hω`: it is positive
* `C`: a factor

The result is the limit, with the factor. -/
theorem tendsto_mul_expFactor {ω : ℝ} (hω : 0 < ω) (C : ℝ) :
    Tendsto (fun T => C * expFactor ω T) atTop (𝓝 0) := by
  have h : Tendsto (fun T => expFactor ω T) atTop (𝓝 0) := by
    unfold expFactor
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hω)
  simpa only [mul_zero] using h.const_mul C

/-- **what stays close to something that converges has the same limit.**

* `X`, `F`: the places, and the way in which they grow (implicit)
* `u`, `v`, `ε`: two families in `[0, ∞]`, and a bound for their distance (implicit)
* `l`: the limit (implicit)
* `hv`, `hε`: the second family goes to `l`, and the bound goes to 0
* `h`: in the end the two families differ by at most the bound

The result is the limit of the first family. -/
theorem tendsto_of_close {X : Type} {F : Filter X} {u v ε : X → ℝ≥0∞} {l : ℝ≥0∞}
    (hv : Tendsto v F (𝓝 l)) (hε : Tendsto ε F (𝓝 0))
    (h : ∀ᶠ x in F, v x - ε x ≤ u x ∧ u x ≤ v x + ε x) : Tendsto u F (𝓝 l) := by
  have h1 := ENNReal.Tendsto.sub hv hε (Or.inr ENNReal.zero_ne_top)
  have h2 := hv.add hε
  rw [tsub_zero] at h1
  rw [add_zero] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 (h.mono fun _ h => h.1)
    (h.mono fun _ h => h.2)

/-- **two suprema of numbers that are close are close.**

* `u`, `v`: two families of reals (implicit)
* `h`: at each place they differ by at most `ε`
* `ε`: the bound (implicit)

The result is the pair of inequalities between the suprema in `[0, ∞]`. -/
theorem iSup_close {u v : ℕ → ℝ} {ε : ℝ} (h : ∀ n, |u n - v n| ≤ ε) :
    (⨆ n, ENNReal.ofReal (v n)) - ENNReal.ofReal ε ≤ ⨆ n, ENNReal.ofReal (u n) ∧
      ⨆ n, ENNReal.ofReal (u n) ≤ (⨆ n, ENNReal.ofReal (v n)) + ENNReal.ofReal ε := by
  have key : ∀ {u v : ℕ → ℝ}, (∀ n, u n ≤ v n + ε) →
      ⨆ n, ENNReal.ofReal (u n) ≤ (⨆ n, ENNReal.ofReal (v n)) + ENNReal.ofReal ε := fun h =>
    iSup_le fun n => (ENNReal.ofReal_le_ofReal (h n)).trans (ENNReal.ofReal_add_le.trans
      (add_le_add_left (le_iSup (fun n => ENNReal.ofReal _) n) _))
  constructor
  · exact tsub_le_iff_right.2 (key fun n => by linarith [(abs_le.1 (h n)).1])
  · exact key fun n => by linarith [(abs_le.1 (h n)).2]

/-- what the power of all counts in long-term power, `2^(−η P)`, where `P` is that of the play
without a cut.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many players
* `Hy`: the hierarchy
* `n`: the numbers of the metric
* `p₀`: the yardstick of volumes
* `Vbar`: the count of each player at the edge
* `s`: the situation

The result is a real that is not negative. -/
noncomputable def Hierarchy.lackAll [Fintype H] (Hy : Hierarchy ℝ RandTime H A Ar ι St)
    (n : Numbers) (p₀ : ℝ) (Vbar : H → Sit ι St → ℝ) (s : Sit ι St) : ℝ :=
  (lack n.η ((endlessMetric n p₀).P H ι St Hy Vbar s)).toReal

/-- **long-term power of a play that is cut at the time `T`**, with the long-term power `b` written
there.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many players
* `Hy`: the hierarchy
* `n`: the numbers of the metric
* `p₀`: the yardstick of volumes
* `Vbar`, `Lbar`: the count of each player and the long-term power at the edge
* `b`: the long-term power that is written at the cut
* `T`: the time of the cut
* `s`: the situation

The result is an extended real. -/
noncomputable def Hierarchy.timeLong [Fintype H] (Hy : Hierarchy ℝ RandTime H A Ar ι St)
    (n : Numbers) (p₀ : ℝ) (Vbar : H → Sit ι St → ℝ) (Lbar : Sit ι St → ℝ) (b T : ℝ)
    (s : Sit ι St) : EReal :=
  bits (-(1 / n.η)) (⨆ k, ENNReal.ofReal (Hy.timedLow n.ωr T n.κ (Hy.lackAll n p₀ Vbar)
    (fun s => lowOf n.η (Lbar s)) (lowOf n.η b) 0 k (Measure.dirac 0) s))

/-- **long-term power of a play that is cut at the time `T` or after `k` steps**, whichever comes
first, with a long-term power written at each of the two cuts.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many players
* `Hy`: the hierarchy
* `n`: the numbers of the metric
* `p₀`: the yardstick of volumes
* `Vbar`, `Lbar`: the count of each player and the long-term power at the edge
* `b`, `b'`: the long-term power that is written at the time `T`, and the one after `k` steps
* `k`, `T`: the number of steps and the time
* `s`: the situation

The result is an extended real. -/
noncomputable def Hierarchy.bothLong [Fintype H] (Hy : Hierarchy ℝ RandTime H A Ar ι St)
    (n : Numbers) (p₀ : ℝ) (Vbar : H → Sit ι St → ℝ) (Lbar : Sit ι St → ℝ) (b b' : ℝ) (k : ℕ)
    (T : ℝ) (s : Sit ι St) : EReal :=
  bits (-(1 / n.η)) (ENNReal.ofReal (Hy.timedLow n.ωr T n.κ (Hy.lackAll n p₀ Vbar)
    (fun s => lowOf n.η (Lbar s)) (lowOf n.η b) (lowOf n.η b') k (Measure.dirac 0) s))

section Long

variable [Fintype H] [Nonempty H] (hs : Hy.Sound) {Vbar : H → Sit ι St → ℝ}
  (hV : ∀ h s, 1 ≤ Vbar h s) {n : Numbers} (hn : n.Ok) {p₀ : ℝ} (hp : 0 < p₀)
  {Lbar : Sit ι St → ℝ} {B : ℝ} (hB : ∀ s, B ≤ Lbar s)

include hs hV hn hp hB in
/-- all that can count lies between 0 and one bound.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `Hy`: the hierarchy (implicit)
* `hs`: its data are sound
* `Vbar`: the counts at the edge (implicit)
* `hV`: it is at least 1
* `n`: the numbers of the metric (implicit)
* `hn`: they are in their ranges
* `p₀`: the yardstick of volumes (implicit)
* `hp`: it is positive
* `Lbar`, `B`: the long-term power at the edge and a lower bound (implicit)
* `hB`: it is a bound
* `b`, `b'`: two numbers

The result is a bound for what a stay without end counts, for the value at the edge, and for the two
numbers at the cut. -/
theorem exists_long_bound (b b' : ℝ) : ∃ C, (∀ s, 0 ≤ Hy.lackAll n p₀ Vbar s * n.κ ∧
      Hy.lackAll n p₀ Vbar s * n.κ ≤ C) ∧
    (∀ s, 0 ≤ lowOf n.η (Lbar s) ∧ lowOf n.η (Lbar s) ≤ C) ∧
    lowOf n.η b ≤ C ∧ lowOf n.η b' ≤ C := by
  set C₁ : ℝ := lowOf n.η (0 - 1 / n.ξ * Real.logb 2 (∑ h, Hy.humans h))
  have hlow : ∀ {x y : ℝ}, x ≤ y → lowOf n.η y ≤ lowOf n.η x := fun h =>
    Real.rpow_le_rpow_of_exponent_le one_le_two
      (neg_le_neg (mul_le_mul_of_nonneg_left h hn.η_pos.le))
  have h1 : ∀ s, Hy.lackAll n p₀ Vbar s ≤ C₁ := fun s =>
    ENNReal.toReal_le_of_le_ofReal (lowOf_pos _ _).le (lack_power_le hs hV hn hp s)
  refine ⟨max (C₁ * n.κ) (max (lowOf n.η B) (max (lowOf n.η b) (lowOf n.η b'))), fun s => ⟨?_, ?_⟩,
    fun s => ⟨(lowOf_pos _ _).le, ?_⟩, ?_, ?_⟩
  · exact mul_nonneg ENNReal.toReal_nonneg hn.κ_pos.le
  · exact (mul_le_mul_of_nonneg_right (h1 s) hn.κ_pos.le).trans (le_max_left _ _)
  · exact (hlow (hB s)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

include hs hV hn hp hB in
/-- **cuts after ever longer times have the long-term power of the play without a cut as their
limit**, whatever number is written at the cut. It is not needed that time runs on.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `Hy`: the hierarchy (implicit)
* `hs`: its data are sound
* `Vbar`: the counts at the edge (implicit)
* `hV`: it is at least 1
* `n`: the numbers of the metric (implicit)
* `hn`: they are in their ranges
* `p₀`: the yardstick of volumes (implicit)
* `hp`: it is positive
* `Lbar`, `B`: the long-term power at the edge and a lower bound (implicit)
* `hB`: it is a bound
* `b`: the long-term power that is written at the cut
* `s`: the situation

The result is the limit when the time `T` of the cut grows. -/
theorem tendsto_timeLong (b : ℝ) (s : Sit ι St) :
    Tendsto (fun T => Hy.timeLong n p₀ Vbar Lbar b T s) atTop
      (𝓝 ((endlessMetric n p₀).L H ι St Hy Vbar Lbar s)) := by
  obtain ⟨C, hl, he, hb, -⟩ := exists_long_bound hs hV hn hp hB b b
  refine ((continuous_bits _).tendsto _).comp ?_
  have h0 : Tendsto (fun T => ENNReal.ofReal (C * expFactor n.ωr T)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_mul_expFactor hn.ωr_pos C)
  exact tendsto_of_close tendsto_const_nhds h0 ((eventually_ge_atTop 0).mono fun T hT =>
    iSup_close fun k => timedLow_close (b := lowOf n.η b) hs hn.ωr_pos.le hT hl he
      ⟨(lowOf_pos _ _).le, hb⟩ ⟨le_rfl, (hl s).1.trans (hl s).2⟩ k s)

include hs hV hn hp hB in
/-- **where time runs on, the cut after `k` steps and the cut at `T` may grow together in any way**:
the limit is always the long-term power of the play without a cut, whatever numbers are written at
the cuts.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `Hy`: the hierarchy (implicit)
* `hs`: its data are sound
* `Vbar`: the counts at the edge (implicit)
* `hV`: it is at least 1
* `n`: the numbers of the metric (implicit)
* `hn`: they are in their ranges
* `p₀`: the yardstick of volumes (implicit)
* `hp`: it is positive
* `Lbar`, `B`: the long-term power at the edge and a lower bound (implicit)
* `hB`: it is a bound
* `hr`: time runs on
* `b`, `b'`: the long-term power that is written at the time `T`, and the one after `k` steps
* `s`: the situation

The result is the limit when both `k` and `T` grow. -/
theorem tendsto_bothLong (hr : Hy.RunsOn) (b b' : ℝ) (s : Sit ι St) :
    Tendsto (fun x : ℕ × ℝ => Hy.bothLong n p₀ Vbar Lbar b b' x.1 x.2 s) (atTop ×ˢ atTop)
      (𝓝 ((endlessMetric n p₀).L H ι St Hy Vbar Lbar s)) := by
  obtain ⟨C, hl, he, hb, hb'⟩ := exists_long_bound hs hV hn hp hB b b'
  refine ((continuous_bits _).tendsto _).comp ?_
  have hm := fun d => RandTime.disc_mem hn.ωr_pos.le d
  have h1 := hs.tendsto_cutLow (disc := RandTime.disc n.ωr) (κ := n.κ) (C := C)
    (b := lowOf n.η b') (low := fun _ => Hy.lackAll n p₀ Vbar)
    (VLbar := fun s => lowOf n.η (Lbar s)) (fun d => (hm d).1.le) (fun d => (hm d).2)
    (hr n.ωr hn.ωr_pos) hn.κ_pos.le (fun _ => tendsto_const_nhds)
    (fun _ _ => ENNReal.toReal_nonneg) (fun _ s => (mul_comm _ _).le.trans (hl s).2)
    (fun s => (he s).1) (fun s => (he s).2) (lowOf_pos _ _).le hb' s
  have h : Tendsto (fun T => ENNReal.ofReal (C * expFactor n.ωr T)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_mul_expFactor hn.ωr_pos C)
  have h0 := h.comp (tendsto_snd (f := (atTop : Filter ℕ)) (g := atTop))
  refine tendsto_of_close (h1.comp tendsto_fst) h0 ?_
  filter_upwards [tendsto_snd.eventually (eventually_ge_atTop (0 : ℝ))] with x hT
  obtain ⟨h3, h4⟩ := abs_le.1 (timedLow_close (b := lowOf n.η b) (b' := lowOf n.η b') hs
    hn.ωr_pos.le hT hl he ⟨(lowOf_pos _ _).le, hb⟩ ⟨(lowOf_pos _ _).le, hb'⟩ x.1 s)
  constructor
  · exact tsub_le_iff_right.2 ((ENNReal.ofReal_le_ofReal (by linarith)).trans
      ENNReal.ofReal_add_le)
  · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le

end Long

end SafeAgents
