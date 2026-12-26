import Trial.GoalFree.ProspectsAgree
import Trial.GoalFree.ProspectsUnique

/-!
# The family of metrics for random times, and times without a bound (trial, for review)

`ProspectsAgree.lean` compares two metrics on prospects whose outcomes come within some time. This
file has the step to all prospects. What comes after the time `N` can be lost (`Prospect.cut`), or
it can come at `N` already (`Prospect.early`). For the metrics of the family both changes vanish as
`N` grows: the first one makes the sums only a little smaller (`Prospect.exists_cut`,
`exists_cut_value`), the second one only a little greater (`Prospect.exists_early`,
`exists_early_value`).

**Main result.** `ProspectOptionAxioms.eq_family`: a metric that meets the list
`ProspectOptionAxioms` and is `familyPower β ζ r` on situations, with `0 < β ≤ 1`, `ζ ≥ 1` and
`r ≥ 0`, is `prospectFamily β ζ r` on all prospects.

**Status**: proved with the standard axioms only; no `sorry`. No new definition.
-/

namespace SafeAgents

open Pool MeasureTheory Set Filter

open scoped ENNReal Topology

namespace GoalFree

/-! ### A small gain in all chances -/

section
variable {ι Ω : Type} [Fintype ι] [Fintype Ω]

/-- **if all numbers grow by at most `g`, the root of the sum grows by at most a multiple of `g`.**

* `ι`, `Ω`: the indices; the outcomes, finitely many (implicit)
* `[Fintype ι]`, `[Fintype Ω]`: `ι` is finite; `Ω` is finite
* `α`, `z`: a number (implicit)
* `hα`, `hz`, `hv`, `hx`: `1 ≤ α`; `1 ≤ z`; `∀ (y : Ω), 0 < v y`; `∀ (i : ι) (y : Ω), 0 ≤ x i y`
* `hw`, `hg`: `GoalFree.IsLaw w`; `0 ≤ g`
* `α`, `z` (implicit), with `hα`, `hz`: at least 1
* `v`, `x`, `w`: as in `rowSum` (implicit), with `hv`: positive volumes, `hx`: no negative numbers,
  `hw`: a law
* `g`: the gain (implicit), with `hg`: not negative

The result is the inequality. -/
theorem rowSum_add_le {α z : ℝ} (hα : 1 ≤ α) (hz : 1 ≤ z) {v : Ω → ℝ} (hv : ∀ y, 0 < v y)
    {x : ι → Ω → ℝ} (hx : ∀ i y, 0 ≤ x i y) {w : ι → ℝ} (hw : IsLaw w) {g : ℝ} (hg : 0 ≤ g) :
    rowSum α z v (fun i y => x i y + g) w ^ (1 / z)
      ≤ rowSum α z v x w ^ (1 / z) + g * (∑ y, v y ^ (1 - z)) ^ (1 / z) := by
  have a0 : 0 < α := one_pos.trans_le hα
  have z0 : 0 < z := one_pos.trans_le hz
  have u0 : ∀ y, 0 ≤ v y ^ (1 - z) := fun y => Real.rpow_nonneg (hv y).le _
  have h1 : ∀ y, meanOrder α w (fun i => x i y + g) ≤ meanOrder α w (fun i => x i y) + g :=
    fun y => by
      refine (meanOrder_add_le hα hw.1 (fun i => hx i y) fun _ => hg).trans (le_of_eq ?_)
      have e : meanOrder α w (fun _ => g) = g := by
        rw [meanOrder, ← Finset.sum_mul, hw.2, one_mul, ← Real.rpow_mul hg,
          mul_one_div_cancel a0.ne', Real.rpow_one]
      rw [e]
  have m0 : ∀ y, 0 ≤ meanOrder α w fun i => x i y := fun y => meanOrder_nonneg hw.1 fun i => hx i y
  have m1 : ∀ y, 0 ≤ meanOrder α w fun i => x i y + g := fun y =>
    meanOrder_nonneg hw.1 fun i => add_nonneg (hx i y) hg
  have h2 : meanOrder z (fun y => v y ^ (1 - z)) (fun y => meanOrder α w fun i => x i y + g)
      ≤ meanOrder z (fun y => v y ^ (1 - z)) fun y => meanOrder α w (fun i => x i y) + g :=
    Real.rpow_le_rpow (meanOrder_sum_nonneg u0 m1) (Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (m1 y) (h1 y) z0.le) (u0 y))
      (one_div_pos.2 z0).le
  refine h2.trans ((meanOrder_add_le hz u0 m0 fun _ => hg).trans (le_of_eq ?_))
  have e : meanOrder z (fun y => v y ^ (1 - z)) (fun _ => g)
      = g * (∑ y, v y ^ (1 - z)) ^ (1 / z) := by
    rw [meanOrder, ← Finset.sum_mul, Real.mul_rpow (Finset.sum_nonneg fun y _ => u0 y)
      (Real.rpow_nonneg hg _), ← Real.rpow_mul hg, mul_one_div_cancel z0.ne', Real.rpow_one,
      mul_comm]
  rw [e]
  rfl

end

namespace Prospect

variable {S : Prospect} {α z s : ℝ}

/-! ### One plan -/

/-- the discounted chance up to `N` tends to the whole one.

* `hS`, `hs`: `S.Ok`; `0 ≤ s`
* `S`: the prospect (implicit), with `hS`: its laws
* `s`: the rate (implicit), with `hs`: not negative
* `a`, `y`: the plan and the outcome

The result is the limit. -/
theorem Ok.tendsto_disc_cut (hS : S.Ok) (hs : 0 ≤ s) (a : S.Opt) (y : S.Out) :
    Tendsto (fun N : ℕ => (S.cut N).disc s a y) atTop (𝓝 (S.disc s a y)) := by
  have hm : Monotone fun N : ℕ => meanDisc s ((S.law a y).restrict (Iic (N : ℝ))) :=
    fun N N' h => lintegral_mono' (Measure.restrict_mono
      (Iic_subset_Iic.2 (Nat.cast_le.2 h)) le_rfl) le_rfl
  have e : ⨆ N : ℕ, meanDisc s ((S.law a y).restrict (Iic (N : ℝ))) = meanDisc s (S.law a y) := by
    have hd : Directed (· ⊆ ·) fun N : ℕ => Iic (N : ℝ) :=
      (monotone_nat_of_le_succ fun n => Iic_subset_Iic.2 (by push_cast; linarith)).directed_le
    have hu : ⋃ N : ℕ, Iic (N : ℝ) = univ :=
      eq_univ_of_forall fun x => mem_iUnion.2 ((exists_nat_ge x).imp fun _ h => mem_Iic.2 h)
    have h1 := setLIntegral_iUnion_of_directed (μ := S.law a y)
      (fun d => ENNReal.ofReal (Real.exp (-(s * d)))) hd
    rw [hu, Measure.restrict_univ] at h1
    exact h1.symm
  have l := tendsto_atTop_iSup hm
  rw [e] at l
  exact (ENNReal.tendsto_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hS.meanDisc_le_one hs a y))).comp l

/-- the gain is not negative.

* `s`: the rate
* `N`: the time

The result is the inequality. -/
theorem earlyGain_nonneg (s : ℝ) (N : ℕ) : 0 ≤ earlyGain s N := by
  unfold earlyGain
  split_ifs
  exacts [le_rfl, (Real.exp_pos _).le]

/-- the discounted chance if everything after `N` comes at `N`.

* `hS`, `hs`: `S.Ok`; `0 ≤ s`
* `S`: the prospect (implicit), with `hS`: its laws
* `s`: the rate (implicit), with `hs`: not negative
* `N`: the time
* `a`, `y`: the plan and the outcome

The result is the inequality. -/
theorem Ok.disc_early_le (hS : S.Ok) (hs : 0 ≤ s) (N : ℕ) (a : S.Opt) (y : S.Out) :
    (S.early N).disc s a y ≤ S.disc s a y + earlyGain s N := by
  have g0 := earlyGain_nonneg s N
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg (S.disc_nonneg s a y) g0) ?_
  rw [ENNReal.ofReal_add (S.disc_nonneg s a y) g0, disc, ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hS.meanDisc_le_one hs a y))]
  unfold earlyGain
  split_ifs with h0
  · subst h0
    have u : ∀ μ : Measure ℝ, meanDisc 0 μ = μ univ := fun μ => by simp [meanDisc]
    rw [u, u, S.early_univ N a y, ENNReal.ofReal_zero, add_zero]
  · change meanDisc s ((S.law a y).restrict (Iic (N : ℝ)) +
      S.law a y (Ioi (N : ℝ)) • Measure.dirac (N : ℝ)) ≤ _
    have e : meanDisc s ((S.law a y).restrict (Iic (N : ℝ)) +
        S.law a y (Ioi (N : ℝ)) • Measure.dirac (N : ℝ)) =
        meanDisc s ((S.law a y).restrict (Iic (N : ℝ))) +
          S.law a y (Ioi (N : ℝ)) * ENNReal.ofReal (Real.exp (-(s * N))) := by
      rw [← meanDisc_dirac, ← meanDisc_smul]
      exact lintegral_add_measure _ _ _
    rw [e]
    refine add_le_add (lintegral_mono' Measure.restrict_le_self le_rfl) ?_
    exact mul_le_of_le_one_left zero_le ((measure_mono (subset_univ _)).trans (hS.law_le a y))

/-! ### The greatest sum -/

/-- something comes up to some time.

* `hS`: `S.Ok`
* `S`: the prospect (implicit), with `hS`: its laws

The result is that the part up to `N` has its laws, for all large `N`. -/
theorem Ok.eventually_cut (hS : S.Ok) : ∀ᶠ N : ℕ in atTop, (S.cut N).Ok := by
  obtain ⟨a, y, h⟩ := hS.some
  have hp : meanDisc 1 (S.law a y) ≠ 0 := fun h' => h ((meanDisc_eq_zero_iff 1 _).1 h')
  have hd : 0 < S.disc 1 a y := ENNReal.toReal_pos hp
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hS.meanDisc_le_one zero_le_one a y))
  have l := (hS.tendsto_disc_cut zero_le_one a y).eventually (lt_mem_nhds hd)
  refine l.mono fun N hN => hS.cut ⟨a, y, fun h0 => ?_⟩
  have h2 : (S.law a y).restrict (Iic (N : ℝ)) = 0 := Measure.restrict_eq_zero.2 h0
  have h1 : (S.cut N).disc 1 a y = 0 := by
    show (meanDisc 1 ((S.law a y).restrict (Iic (N : ℝ)))).toReal = 0
    rw [h2, (meanDisc_eq_zero_iff 1 0).2 rfl, ENNReal.toReal_zero]
  rw [h1] at hN
  exact lt_irrefl _ hN

/-- **what comes up to some time gives almost the greatest sum.**

* `α`, `z`, `s`: a number (implicit)
* `hS`, `hs`, `hα`, `hz`: `S.Ok`; `0 ≤ s`; `0 < α`; `0 ≤ z`
* `ht`: `t < GoalFree.Prospect.bestSum α z s S`
* `S`: the prospect (implicit), with `hS`: its laws
* `α`, `z`, `s` (implicit), with `hs`: not negative, `hα`: positive, `hz`: not negative
* `t`: a number (implicit), with `ht`: smaller than the greatest sum

The result is the time. -/
theorem Ok.exists_cut (hS : S.Ok) (hs : 0 ≤ s) (hα : 0 < α) (hz : 0 ≤ z) {t : ℝ}
    (ht : t < S.bestSum α z s) : ∃ N : ℕ, (S.cut N).Ok ∧ t < (S.cut N).bestSum α z s := by
  obtain ⟨n, h, w, hw, hlt⟩ := exists_lt_rowSum ht
  have l : Tendsto (fun N : ℕ => rowSum α z S.vol (fun i (y : S.Out) => (S.cut N).disc s (h i) y) w)
      atTop (𝓝 (rowSum α z S.vol (fun i => S.disc s (h i)) w)) := by
    refine tendsto_finsetSum _ fun y _ => Tendsto.const_mul _ (Tendsto.rpow_const ?_ (Or.inr hz))
    refine Tendsto.rpow_const ?_ (Or.inr (one_div_pos.2 hα).le)
    refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
    exact (hS.tendsto_disc_cut hs (h i) y).rpow_const (Or.inr hα.le)
  obtain ⟨N, h1, h2⟩ := (hS.eventually_cut.and (l.eventually (lt_mem_nhds hlt))).exists
  exact ⟨N, h1, h2.trans_le (h1.rowSum_le hs hα hz h hw)⟩

/-- the greatest sum if everything after `N` comes at `N`.

* `α`, `z`, `s`: a number (implicit)
* `hS`, `hs`, `hα`, `hz`: `S.Ok`; `0 ≤ s`; `1 ≤ α`; `1 ≤ z`
* `S`: the prospect (implicit), with `hS`: its laws
* `α`, `z`, `s` (implicit), with `hs`: not negative, `hα`, `hz`: at least 1
* `N`: the time

The result is the inequality. -/
theorem Ok.bestSum_early_le (hS : S.Ok) (hs : 0 ≤ s) (hα : 1 ≤ α) (hz : 1 ≤ z) (N : ℕ) :
    (S.early N).bestSum α z s ≤ (S.bestSum α z s ^ (1 / z)
      + earlyGain s N * (∑ y, S.vol y ^ (1 - z)) ^ (1 / z)) ^ z := by
  have a0 : 0 < α := one_pos.trans_le hα
  have z0 : 0 < z := one_pos.trans_le hz
  have g0 := earlyGain_nonneg s N
  refine bestSum_le fun n (h : Fin n → S.Opt) w hw => ?_
  have h1 : rowSum α z S.vol (fun i (y : S.Out) => (S.early N).disc s (h i) y) w
      ≤ rowSum α z S.vol (fun i y => S.disc s (h i) y + earlyGain s N) w :=
    rowSum_le_of a0 z0.le hS.vol (fun i y => (S.early N).disc_nonneg s _ y) hw.1 fun y =>
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        ((S.early N).disc_nonneg s _ y) (hS.disc_early_le hs N (h i) y) a0.le) (hw.1 i)
  have h2 := rowSum_add_le hα hz hS.vol (fun i y => S.disc_nonneg s (h i) y) hw g0
  have h3 := hS.rowSum_le hs a0 z0.le h hw
  have R0 : 0 ≤ rowSum α z S.vol (fun i y => S.disc s (h i) y + earlyGain s N) w :=
    rowSum_nonneg hS.vol (fun i y => add_nonneg (S.disc_nonneg s _ y) g0) hw.1
  refine h1.trans ?_
  calc rowSum α z S.vol (fun i y => S.disc s (h i) y + earlyGain s N) w
      = (rowSum α z S.vol (fun i y => S.disc s (h i) y + earlyGain s N) w ^ (1 / z)) ^ z := by
        rw [← Real.rpow_mul R0, one_div_mul_cancel z0.ne', Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg R0 _) (h2.trans (add_le_add_left
        (Real.rpow_le_rpow (rowSum_nonneg hS.vol (fun i y => S.disc_nonneg s _ y) hw.1) h3
          (one_div_pos.2 z0).le) _)) z0.le

/-- **if everything after some time comes at that time, the greatest sum hardly grows.**

* `α`, `z`, `s`: a number (implicit)
* `hS`, `hs`, `hα`, `hz`: `S.Ok`; `0 ≤ s`; `1 ≤ α`; `1 ≤ z`
* `ht`: `GoalFree.Prospect.bestSum α z s S < t`
* `S`: the prospect (implicit), with `hS`: its laws
* `α`, `z`, `s` (implicit), with `hs`: not negative, `hα`, `hz`: at least 1
* `t`: a number (implicit), with `ht`: greater than the greatest sum

The result is the time. -/
theorem Ok.exists_early (hS : S.Ok) (hs : 0 ≤ s) (hα : 1 ≤ α) (hz : 1 ≤ z) {t : ℝ}
    (ht : S.bestSum α z s < t) : ∃ N : ℕ, (S.early N).bestSum α z s < t := by
  have z0 : 0 < z := one_pos.trans_le hz
  have B0 := (hS.bestSum_pos hs (one_pos.trans_le hα) z0.le).le
  have l : Tendsto (fun N : ℕ => (S.bestSum α z s ^ (1 / z)
      + earlyGain s N * (∑ y, S.vol y ^ (1 - z)) ^ (1 / z)) ^ z) atTop (𝓝 (S.bestSum α z s)) := by
    have l1 := (((tendsto_earlyGain hs).mul_const ((∑ y, S.vol y ^ (1 - z)) ^ (1 / z))).const_add
      (S.bestSum α z s ^ (1 / z))).rpow_const (p := z) (Or.inr z0.le)
    rwa [zero_mul, add_zero, ← Real.rpow_mul B0, one_div_mul_cancel z0.ne', Real.rpow_one] at l1
  obtain ⟨N, hN⟩ := (l.eventually (gt_mem_nhds ht)).exists
  exact ⟨N, (hS.bestSum_early_le hs hα hz N).trans_lt hN⟩

end Prospect

/-! ### The count of the individual power -/

variable {S : Prospect} {ζ r β : ℝ}

/-- **what comes up to some time gives almost the whole count.**

* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `r`: the discount rate (implicit)
* `hS`, `hζ`, `hr`, `ht`: `S.Ok`; `0 < ζ`; `0 ≤ r`; `t < GoalFree.prospectValue ζ r S`
* `S`: the prospect (implicit), with `hS`: its laws
* `ζ`, `r` (implicit), with `hζ`: positive, `hr`: not negative
* `t`: a number (implicit), with `ht`: smaller than the count

The result is the time. -/
theorem exists_cut_value (hS : S.Ok) (hζ : 0 < ζ) (hr : 0 ≤ r) {t : ℝ}
    (ht : t < prospectValue ζ r S) : ∃ N : ℕ, (S.cut N).Ok ∧ t < prospectValue ζ r (S.cut N) := by
  have l : Tendsto (fun N : ℕ => ∑ y, S.vol y ^ (1 - ζ) * (S.cut N).best r y ^ ζ) atTop
      (𝓝 (∑ y, S.vol y ^ (1 - ζ) * S.best r y ^ ζ)) :=
    tendsto_finsetSum _ fun y _ => Tendsto.const_mul _
      ((tendsto_best_cut hS hr y).rpow_const (Or.inr hζ.le))
  exact (hS.eventually_cut.and (l.eventually (lt_mem_nhds ht))).exists

/-- **if everything after some time comes at that time, the count hardly grows.**

* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `r`: the discount rate (implicit)
* `hS`, `hζ`, `hr`, `ht`: `S.Ok`; `0 < ζ`; `0 ≤ r`; `GoalFree.prospectValue ζ r S < t`
* `S`: the prospect (implicit), with `hS`: its laws
* `ζ`, `r` (implicit), with `hζ`: positive, `hr`: not negative
* `t`: a number (implicit), with `ht`: greater than the count

The result is the time. -/
theorem exists_early_value (hS : S.Ok) (hζ : 0 < ζ) (hr : 0 ≤ r) {t : ℝ}
    (ht : prospectValue ζ r S < t) : ∃ N : ℕ, prospectValue ζ r (S.early N) < t := by
  have l : Tendsto (fun N : ℕ => ∑ y, S.vol y ^ (1 - ζ) * (S.best r y + earlyGain r N) ^ ζ)
      atTop (𝓝 (∑ y, S.vol y ^ (1 - ζ) * S.best r y ^ ζ)) := by
    refine tendsto_finsetSum _ fun y _ => Tendsto.const_mul _ ?_
    have l3 := (tendsto_earlyGain hr).const_add (S.best r y)
    rw [add_zero] at l3
    exact l3.rpow_const (Or.inr hζ.le)
  obtain ⟨N, hN⟩ := (l.eventually (gt_mem_nhds ht)).exists
  refine ⟨N, lt_of_le_of_lt ?_ hN⟩
  exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Prospect.best_nonneg _ _ _) (best_early_le hS hr N y) hζ.le)
    (Real.rpow_nonneg (hS.vol y).le _)

/-! ### All prospects -/

variable {X Y : Prospect → ℝ}

/-- **One half of the step to all prospects.** Of two metrics that meet the list let the first one
be at most the second one on situations. Then this holds for a prospect as well, if the second one
hardly changes when what comes late comes earlier.

* `V`: a function of prospects (implicit)
* `hX`, `hY`, `hβ`, `hV`: `GoalFree.ProspectOptionAxioms X`; `GoalFree.ProspectOptionAxioms Y`; `0 <
  β`; `∀ (S : GoalFree.Prospect), S.Ok → 2 ^ (β * Y S) = V S`
* `hS`: `S.Ok`
* `X`, `Y`: the metrics (implicit), with `hX`, `hY`: the list of axioms
* `h`: on situations the first one is at most the second one
* `β`: a positive number (implicit), with `hβ`; `V`: the values `2^(β Y)`, with `hV`
* `S`: the prospect (implicit), with `hS`: its laws
* `up`: the limit for `V`

The result is the inequality. -/
theorem ProspectOptionAxioms.le_of_limit (hX : ProspectOptionAxioms X)
    (hY : ProspectOptionAxioms Y) (h : ∀ T : Situation, T.Ok → X T.toProspect ≤ Y T.toProspect)
    (hβ : 0 < β) {V : Prospect → ℝ} (hV : ∀ S : Prospect, S.Ok → (2 : ℝ) ^ (β * Y S) = V S)
    (hS : S.Ok) (up : ∀ t, V S < t → ∃ N : ℕ, V (S.early N) < t) : X S ≤ Y S := by
  by_contra hn
  obtain ⟨N, hN⟩ := up _ (hV S hS ▸
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (mul_lt_mul_of_pos_left (not_le.1 hn) hβ))
  have hE := hS.early N
  have hle : X S ≤ X (S.early N) := hX.le_of_equiv hS hE (Equiv.refl _) (fun _ => rfl)
    fun a => ⟨a, fun y t => S.le_early N a y t⟩
  have hb : ∀ a y, (S.early N).law a y (Ioi (N : ℝ)) = 0 := fun a y => by
    change ((S.law a y).restrict (Iic (N : ℝ)) +
      S.law a y (Ioi (N : ℝ)) • Measure.dirac (N : ℝ)) (Ioi (N : ℝ)) = 0
    rw [_root_.add_apply, _root_.smul_apply, Measure.restrict_apply measurableSet_Ioi,
      Ioi_inter_Iic, Ioc_self, measure_empty, Measure.dirac_apply' _ measurableSet_Ioi,
      indicator_of_notMem (by simp), smul_zero, add_zero]
  exact absurd hN (hV _ hE ▸ Real.rpow_le_rpow_of_exponent_le one_le_two
    (mul_le_mul_of_nonneg_left (hle.trans (hX.le_of_bounded hY h hE hb)) hβ.le)).not_gt

/-- **The step to all prospects.** Two metrics that meet the list and agree on situations agree on a
prospect if one of them hardly changes when what comes late is lost, or comes earlier.

* `V`: a function of prospects (implicit)
* `hX`, `hY`, `hβ`, `hV`: `GoalFree.ProspectOptionAxioms X`; `GoalFree.ProspectOptionAxioms Y`; `0 <
  β`; `∀ (S : GoalFree.Prospect), S.Ok → 2 ^ (β * Y S) = V S`
* `hS`: `S.Ok`
* `X`, `Y`: the metrics (implicit), with `hX`, `hY`: the list of axioms
* `h`: they agree on situations
* `β`: a positive number (implicit), with `hβ`; `V`: the values `2^(β Y)`, with `hV`
* `S`: the prospect (implicit), with `hS`: its laws
* `lo`, `up`: the two limits for `V`

The result is the equation. -/
theorem ProspectOptionAxioms.eq_of_limits (hX : ProspectOptionAxioms X)
    (hY : ProspectOptionAxioms Y) (h : ∀ T : Situation, T.Ok → X T.toProspect = Y T.toProspect)
    (hβ : 0 < β) {V : Prospect → ℝ} (hV : ∀ S : Prospect, S.Ok → (2 : ℝ) ^ (β * Y S) = V S)
    (hS : S.Ok) (lo : ∀ t < V S, ∃ N : ℕ, (S.cut N).Ok ∧ t < V (S.cut N))
    (up : ∀ t, V S < t → ∃ N : ℕ, V (S.early N) < t) : X S = Y S := by
  refine le_antisymm (hX.le_of_limit hY (fun T hT => (h T hT).le) hβ hV hS up) ?_
  by_contra hn
  obtain ⟨N, hC, hN⟩ := lo _ (hV S hS ▸
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (mul_lt_mul_of_pos_left (not_le.1 hn) hβ))
  have hb : ∀ a y, (S.cut N).law a y (Ioi (N : ℝ)) = 0 := fun a y => by
    change (S.law a y).restrict (Iic (N : ℝ)) (Ioi (N : ℝ)) = 0
    rw [Measure.restrict_apply measurableSet_Ioi, Ioi_inter_Iic, Ioc_self, measure_empty]
  have hle := hX.cut_le hS hC
  rw [hX.eq_of_bounded hY h hC hb] at hle
  exact absurd hN (hV _ hC ▸ Real.rpow_le_rpow_of_exponent_le one_le_two
    (mul_le_mul_of_nonneg_left hle hβ.le)).not_gt

/-- the values of a member of the family, and their limit when what comes late comes earlier.

* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `r`: the discount rate (implicit)
* `β`: a number (implicit)
* `h0`, `h1`, `hζ`, `hr`: `0 < β`; `β ≤ 1`; `1 ≤ ζ`; `0 ≤ r`
* `β` (implicit), with `h0`, `h1`: positive and at most 1
* `ζ` (implicit), with `hζ`: at least 1
* `r` (implicit), with `hr`: at least 0

The result has a function `V` with `2^(β X_β) = V` and the two limits. -/
theorem exists_family_limits (h0 : 0 < β) (h1 : β ≤ 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    ∃ V : Prospect → ℝ, (∀ S : Prospect, S.Ok → (2 : ℝ) ^ (β * prospectFamily β ζ r S) = V S) ∧
      ∀ S : Prospect, S.Ok → (∀ t < V S, ∃ N : ℕ, (S.cut N).Ok ∧ t < V (S.cut N)) ∧
        ∀ t, V S < t → ∃ N : ℕ, V (S.early N) < t := by
  have z0 : 0 < ζ := one_pos.trans_le hζ
  rcases h1.eq_or_lt with rfl | h1
  · refine ⟨prospectValue ζ r, fun S hS => ?_, fun S hS =>
      ⟨fun t ht => exists_cut_value hS z0 hr ht, fun t ht => exists_early_value hS z0 hr ht⟩⟩
    rw [prospectFamily, ite_eq_left rfl, one_mul, two_rpow_prospectPower z0 hr hS]
  · have z1 := one_le_betweenExp h0.le hζ
    have hz : (0 : ℝ) < 1 + (ζ - 1) * β := one_pos.trans_le z1
    have ho := one_lt_betweenOrder h0 h1 hζ
    have hs : 0 ≤ ζ * r * β / (1 + (ζ - 1) * β) :=
      div_nonneg (mul_nonneg (mul_nonneg z0.le hr) h0.le) hz.le
    refine ⟨fun S => S.bestSum ((1 + (ζ - 1) * β) / (1 - β)) (1 + (ζ - 1) * β)
      (ζ * r * β / (1 + (ζ - 1) * β)), fun S hS => ?_, fun S hS =>
      ⟨fun t ht => hS.exists_cut hs (one_pos.trans ho) hz.le ht,
        fun t ht => hS.exists_early hs ho.le z1 ht⟩⟩
    rw [prospectFamily, ite_eq_right h1.ne, prospectBetween, ← mul_assoc,
      mul_one_div_cancel h0.ne', one_mul, Real.rpow_logb two_pos (by norm_num)
        (hS.bestSum_pos hs (one_pos.trans ho) hz.le)]

/-- **A metric that meets the list and is a member of the family on situations is this member of the
family on all prospects.**

* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `r`: the discount rate (implicit)
* `β`: a number (implicit)
* `hX`, `h0`, `h1`, `hζ`: `GoalFree.ProspectOptionAxioms X`; `0 < β`; `β ≤ 1`; `1 ≤ ζ`
* `hr`, `hS`: `0 ≤ r`; `S.Ok`
* `X`: the metric (implicit), with `hX`: the list of axioms
* `β` (implicit), with `h0`, `h1`: positive and at most 1
* `ζ` (implicit), with `hζ`: at least 1
* `r` (implicit), with `hr`: at least 0
* `h`: on situations it is `familyPower β ζ r`
* `S`: the prospect (implicit), with `hS`: its laws

The result is the equation. -/
theorem ProspectOptionAxioms.eq_family (hX : ProspectOptionAxioms X) (h0 : 0 < β) (h1 : β ≤ 1)
    (hζ : 1 ≤ ζ) (hr : 0 ≤ r) (h : ∀ T : Situation, T.Ok → X T.toProspect = familyPower β ζ r T)
    (hS : S.Ok) : X S = prospectFamily β ζ r S := by
  have hY := (prospectFamily_axioms h0 h1 hζ hr).1
  have h' : ∀ T : Situation, T.Ok → X T.toProspect = prospectFamily β ζ r T.toProspect :=
    fun T hT => (h T hT).trans (prospectFamily_toProspect h0 h1 hζ hr hT).symm
  obtain ⟨V, hV, hl⟩ := exists_family_limits h0 h1 hζ hr
  exact hX.eq_of_limits hY h' h0 hV hS (hl S hS).1 (hl S hS).2

end GoalFree

end SafeAgents
