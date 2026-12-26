import Trial.GoalFree.ProspectsRepeat

/-!
# The five axioms on prospects force the note's metric, also for random times

**Theorem** (`prospectAxioms_iff`). A metric on prospects meets the five axioms exactly if there are
numbers `ζ ≥ 1` and `r ≥ 0` such that it is

`(1/ζ) log₂ ∑_y v_y^(1−ζ) (sup_a E_a[e^(−r D); y])^ζ`

for every prospect; the two numbers are unique (`prospectAxioms_existsUnique`). So how a random time
counts follows from the axioms: by the mean of `e^(−r D)`, taken where the outcome comes; a plan
that comes to nothing counts 0 there. No axiom names a mean over times.

**Proof.**

1. On situations, where each outcome has a fixed delay, the metric is the note's, with two numbers
   `ζ`, `r` (`ProspectsFixed.lean`). A chance `p` that the plan is carried out costs `log₂ (1/p)`
   (`ProspectsLoss.lean`).
2. If all outcomes come up to the time `N`, the count `2^(ζ X)` agrees with that of the metric up to
   a factor of the order `N^ζ` (`ProspectsSandwich.lean`), and for many copies of the prospect this
   factor does not matter: the two are equal (`ProspectsRepeat.lean`).
3. For times without a bound: what comes after `N` may be lost, or it may come at `N` already. The
   first gives a prospect of no more power, the second one of no less, and for `N → ∞` the counts of
   both tend to the same (`HasNumbers.count_eq`).

**Status**: trial, all proved, no `sorry`. New definitions: `Prospect.cut`, `Prospect.early`,
`earlyGain`, devices of the proof.
-/

namespace SafeAgents

open Pool MeasureTheory Set Filter

open scoped ENNReal Topology

namespace GoalFree

variable {X : Prospect → ℝ} {ζ r : ℝ}

/-! ### Times without a bound -/

namespace Prospect

/-- **What comes after the time `N` is lost.**

* `S`: the prospect
* `N`: the time

The result is a prospect with the same outcomes, plans and volumes. -/
noncomputable def cut (S : Prospect) (N : ℕ) : Prospect where
  Out := S.Out
  Opt := S.Opt
  law := fun a y => (S.law a y).restrict (Iic (N : ℝ))
  vol := S.vol

/-- **What comes after the time `N` comes at `N` already.**

* `S`: the prospect
* `N`: the time

The result is a prospect with the same outcomes, plans and volumes. -/
noncomputable def early (S : Prospect) (N : ℕ) : Prospect where
  Out := S.Out
  Opt := S.Opt
  law := fun a y => (S.law a y).restrict (Iic (N : ℝ)) +
    S.law a y (Ioi (N : ℝ)) • Measure.dirac (N : ℝ)
  vol := S.vol

/-- if everything after `N` comes at `N` already, the chances up to a time are no smaller.

* `S`: the prospect
* `N`: the time
* `a`, `y`: a plan and an outcome
* `t`: the time looked at

The result is the inequality. -/
theorem le_early (S : Prospect) (N : ℕ) (a : S.Opt) (y : S.Out) (t : ℝ) :
    S.law a y (Iic t) ≤ (S.early N).law a y (Iic t) := by
  change _ ≤ ((S.law a y).restrict (Iic (N : ℝ)) +
    S.law a y (Ioi (N : ℝ)) • Measure.dirac (N : ℝ)) (Iic t)
  rw [_root_.add_apply, _root_.smul_apply, Measure.restrict_apply measurableSet_Iic,
    Measure.dirac_apply' _ measurableSet_Iic, smul_eq_mul]
  by_cases ht : (N : ℝ) ≤ t
  · rw [indicator_of_mem (mem_Iic.2 ht), Pi.one_apply, mul_one,
      inter_eq_self_of_subset_right (Iic_subset_Iic.2 ht)]
    refine (measure_mono (fun x _ => ?_)).trans (measure_union_le _ _)
    exact (le_or_gt x N).imp mem_Iic.2 mem_Ioi.2
  · rw [inter_eq_self_of_subset_left (Iic_subset_Iic.2 (not_le.1 ht).le)]
    exact le_self_add

/-- the chance that an outcome comes at all, if everything after `N` comes at `N`.

* `S`: the prospect
* `N`: the time
* `a`, `y`: a plan and an outcome

The result is that it is unchanged. -/
theorem early_univ (S : Prospect) (N : ℕ) (a : S.Opt) (y : S.Out) :
    (S.early N).law a y univ = S.law a y univ := by
  change ((S.law a y).restrict (Iic (N : ℝ)) +
    S.law a y (Ioi (N : ℝ)) • Measure.dirac (N : ℝ)) univ = _
  rw [_root_.add_apply, _root_.smul_apply, Measure.restrict_apply_univ, measure_univ, smul_eq_mul,
    mul_one, ← measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi, Iic_union_Ioi]

/-- the laws of `Prospect.early`.

* `hS`: `S.Ok`
* `S`: the prospect (implicit), with `hS`: its laws
* `N`: the time

The result is `Prospect.Ok`. -/
theorem Ok.early {S : Prospect} (hS : S.Ok) (N : ℕ) : (S.early N).Ok where
  mass := fun a => by
    refine le_trans (le_of_eq ?_) (hS.mass a)
    exact Finset.sum_congr rfl fun y _ => S.early_univ N a y
  later := fun a y => by
    change ((S.law a y).restrict (Iic (N : ℝ)) +
      S.law a y (Ioi (N : ℝ)) • Measure.dirac (N : ℝ)) (Iio 0) = 0
    rw [_root_.add_apply, _root_.smul_apply, Measure.dirac_apply' _ measurableSet_Iio,
      indicator_of_notMem (by simp), smul_zero, add_zero]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (hS.later a y).le) zero_le
  vol := hS.vol
  some := by
    obtain ⟨a, y, h⟩ := hS.some
    refine ⟨a, y, fun h0 => h ?_⟩
    have h1 := S.early_univ N a y
    rw [h0] at h1
    exact Measure.measure_univ_eq_zero.1 h1.symm

/-- the laws of `Prospect.cut`, if something still comes.

* `hS`: `S.Ok`
* `S`: the prospect (implicit), with `hS`: its laws
* `N`: the time (implicit)
* `h`: some outcome comes up to `N` under some plan

The result is `Prospect.Ok`. -/
theorem Ok.cut {S : Prospect} (hS : S.Ok) {N : ℕ} (h : ∃ a y, S.law a y (Iic (N : ℝ)) ≠ 0) :
    (S.cut N).Ok where
  mass := fun a => (Finset.sum_le_sum fun y _ => Measure.restrict_apply_le _ _).trans (hS.mass a)
  later := fun a y =>
    le_antisymm ((Measure.restrict_apply_le _ _).trans (hS.later a y).le) zero_le
  vol := hS.vol
  some := by
    obtain ⟨a, y, h⟩ := h
    refine ⟨a, y, fun h0 => h ?_⟩
    have h1 : (S.law a y).restrict (Iic (N : ℝ)) = 0 := h0
    exact Measure.restrict_eq_zero.1 h1

end Prospect

/-- the mean discount up to `N` tends to the whole one, uniformly in the plan.

* `hS`, `hr`: `S.Ok`; `0 ≤ r`
* `S`: the prospect (implicit), with `hS`: its laws
* `r`: the rate (implicit), with `hr`: `0 ≤ r`
* `y`: the outcome

The result is the limit of the best discounted chances. -/
theorem tendsto_best_cut {S : Prospect} (hS : S.Ok) (hr : 0 ≤ r) (y : S.Out) :
    Tendsto (fun N : ℕ => (S.cut N).best r y) atTop (𝓝 (S.best r y)) := by
  have hm : Monotone fun N : ℕ => ⨆ a, meanDisc r ((S.law a y).restrict (Iic (N : ℝ))) :=
    fun N N' h => iSup_mono fun a => lintegral_mono' (Measure.restrict_mono
      (Iic_subset_Iic.2 (Nat.cast_le.2 h)) le_rfl) le_rfl
  have e : ⨆ N : ℕ, ⨆ a, meanDisc r ((S.law a y).restrict (Iic (N : ℝ))) =
      ⨆ a, meanDisc r (S.law a y) := by
    rw [iSup_comm]
    refine iSup_congr fun a => ?_
    have hd : Directed (· ⊆ ·) fun N : ℕ => Iic (N : ℝ) :=
      (monotone_nat_of_le_succ fun n => Iic_subset_Iic.2 (by push_cast; linarith)).directed_le
    have hu : ⋃ N : ℕ, Iic (N : ℝ) = univ :=
      eq_univ_of_forall fun x => mem_iUnion.2 ((exists_nat_ge x).imp fun _ h => mem_Iic.2 h)
    have h1 := setLIntegral_iUnion_of_directed (μ := S.law a y)
      (fun d => ENNReal.ofReal (Real.exp (-(r * d)))) hd
    rw [hu, Measure.restrict_univ] at h1
    exact h1.symm
  have l := tendsto_atTop_iSup hm
  rw [e] at l
  exact (ENNReal.tendsto_toReal ((hS.iSup_le_one hr y).trans_lt ENNReal.one_lt_top).ne).comp l

/-- what is gained in the discounted chance if everything after `N` comes at `N`.

* `r`: the rate
* `N`: the time

The result is a real: 0 without discounting, `e^(−r N)` else. -/
noncomputable def earlyGain (r : ℝ) (N : ℕ) : ℝ := if r = 0 then 0 else Real.exp (-(r * N))

/-- the best discounted chance if everything after `N` comes at `N`.

* `hS`, `hr`: `S.Ok`; `0 ≤ r`
* `S`: the prospect (implicit), with `hS`: its laws
* `r`: the rate (implicit), with `hr`: `0 ≤ r`
* `N`: the time
* `y`: the outcome

The result is the inequality. -/
theorem best_early_le {S : Prospect} (hS : S.Ok) (hr : 0 ≤ r) (N : ℕ) (y : S.Out) :
    (S.early N).best r y ≤ S.best r y + earlyGain r N := by
  have g0 : 0 ≤ earlyGain r N := by
    unfold earlyGain
    split_ifs
    exacts [le_rfl, (Real.exp_pos _).le]
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg (S.best_nonneg r y) g0) (iSup_le fun a => ?_)
  rw [ENNReal.ofReal_add (S.best_nonneg r y) g0, hS.ofReal_best hr y]
  refine le_trans ?_ (add_le_add_left (le_iSup (fun a => meanDisc r (S.law a y)) a) _)
  unfold earlyGain
  split_ifs with h0
  · subst h0
    have u : ∀ μ : Measure ℝ, meanDisc 0 μ = μ univ := fun μ => by simp [meanDisc]
    rw [u, u, S.early_univ N a y, ENNReal.ofReal_zero, add_zero]
  · change meanDisc r ((S.law a y).restrict (Iic (N : ℝ)) +
      S.law a y (Ioi (N : ℝ)) • Measure.dirac (N : ℝ)) ≤ _
    have e : meanDisc r ((S.law a y).restrict (Iic (N : ℝ)) +
        S.law a y (Ioi (N : ℝ)) • Measure.dirac (N : ℝ)) =
        meanDisc r ((S.law a y).restrict (Iic (N : ℝ))) +
          S.law a y (Ioi (N : ℝ)) * ENNReal.ofReal (Real.exp (-(r * N))) := by
      rw [← meanDisc_dirac, ← meanDisc_smul]
      exact lintegral_add_measure _ _ _
    rw [e]
    refine add_le_add (lintegral_mono' Measure.restrict_le_self le_rfl) ?_
    exact mul_le_of_le_one_left zero_le ((measure_mono (subset_univ _)).trans (hS.law_le a y))

/-- the gain vanishes in the limit.

* `hr`: `0 ≤ r`
* `r`: the rate (implicit), with `hr`: `0 ≤ r`

The result is the limit. -/
theorem tendsto_earlyGain (hr : 0 ≤ r) : Tendsto (earlyGain r) atTop (𝓝 0) := by
  unfold earlyGain
  by_cases h0 : r = 0
  · simp [h0]
  · simp only [h0, ite_false]
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (hr.lt_of_ne' h0)

/-- a greater power means a greater count.

* `hζ`, `h`: `0 < ζ`; `X S ≤ X T`
* `X`, `ζ`: the metric and the exponent (implicit), with `hζ`: `0 < ζ`
* `S`, `T`: two prospects (implicit), with `h`: `T` has at least the power of `S`

The result is the inequality of the counts. -/
theorem count_mono (hζ : 0 < ζ) {S T : Prospect} (h : X S ≤ X T) :
    (2 : ℝ) ^ (ζ * X S) ≤ 2 ^ (ζ * X T) :=
  Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left h hζ.le)

/-- the upper bound for times without a bound: everything after `N` comes at `N`, and `N → ∞`.

* `h`, `hS`: `GoalFree.HasNumbers X ζ r`; `S.Ok`
* `X`, `ζ`, `r`: the metric and its numbers (implicit), with `h`
* `S`: the prospect (implicit), with `hS`: its laws

The result is the inequality. -/
theorem HasNumbers.count_le_value (h : HasNumbers X ζ r) {S : Prospect} (hS : S.Ok) :
    (2 : ℝ) ^ (ζ * X S) ≤ prospectValue ζ r S := by
  have hz := h.pos
  have hr := h.rate
  have l1 : ∀ N : ℕ, (2 : ℝ) ^ (ζ * X S) ≤
      ∑ y, S.vol y ^ (1 - ζ) * (S.best r y + earlyGain r N) ^ ζ := fun N => by
    have hE := hS.early N
    have hle : X S ≤ X (S.early N) := h.ax.le_of_equiv hS hE (Equiv.refl _) (fun _ => rfl)
      fun a => ⟨a, fun y t => S.le_early N a y t⟩
    have hN : ∀ a y, (S.early N).law a y (Ioi (N : ℝ)) = 0 := fun a y => by
      change ((S.law a y).restrict (Iic (N : ℝ)) +
        S.law a y (Ioi (N : ℝ)) • Measure.dirac (N : ℝ)) (Ioi (N : ℝ)) = 0
      rw [_root_.add_apply, _root_.smul_apply, Measure.restrict_apply measurableSet_Ioi,
        Ioi_inter_Iic, Ioc_self, measure_empty, Measure.dirac_apply' _ measurableSet_Ioi,
        indicator_of_notMem (by simp), smul_zero, add_zero]
    refine (count_mono hz hle).trans ((h.eq_of_bounded hE hN).le.trans ?_)
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Prospect.best_nonneg _ _ _) (best_early_le hS hr N y) hz.le)
      (Real.rpow_nonneg (hS.vol y).le _)
  have l2 : Tendsto (fun N : ℕ => ∑ y, S.vol y ^ (1 - ζ) * (S.best r y + earlyGain r N) ^ ζ)
      atTop (𝓝 (∑ y, S.vol y ^ (1 - ζ) * S.best r y ^ ζ)) := by
    refine tendsto_finsetSum _ fun y _ => Tendsto.const_mul _ ?_
    have l3 := (tendsto_earlyGain hr).const_add (S.best r y)
    rw [add_zero] at l3
    exact l3.rpow_const (Or.inr hz.le)
  exact ge_of_tendsto' l2 l1

/-- if an outcome has a positive discounted chance up to `N`, it comes up to `N` under some plan.

* `h`: `0 < (S.cut N).best r y`
* `S`: the prospect (implicit)
* `r`: the rate (implicit)
* `N`: the time (implicit)
* `y`: the outcome (implicit), with `h`: the positive chance

The result is the existence. -/
theorem exists_of_best_cut {S : Prospect} {N : ℕ} {y : S.Out} (h : 0 < (S.cut N).best r y) :
    ∃ a y, S.law a y (Iic (N : ℝ)) ≠ 0 := by
  by_contra hn
  push Not at hn
  have h1 : ∀ a, meanDisc r ((S.law a y).restrict (Iic (N : ℝ))) = 0 := fun a =>
    (meanDisc_eq_zero_iff r _).2 (Measure.restrict_eq_zero.2 (hn a y))
  have h2 : (S.cut N).best r y = 0 := by
    change (⨆ a, meanDisc r ((S.law a y).restrict (Iic (N : ℝ)))).toReal = 0
    simp only [h1]
    simp
  exact absurd h (h2 ▸ lt_irrefl _)

/-- what comes up to `N` gives no more power.

* `hX`, `hS`, `hC`: `GoalFree.ProspectShared X`; `S.Ok`; `(S.cut N).Ok`
* `X`: the metric (implicit), with `hX`: the axioms
* `S`: the prospect (implicit), with `hS`: its laws
* `N`: the time (implicit), with `hC`: the laws of the part up to `N`

The result is the inequality. -/
theorem ProspectShared.cut_le (hX : ProspectShared X) {S : Prospect} (hS : S.Ok) {N : ℕ}
    (hC : (S.cut N).Ok) : X (S.cut N) ≤ X S :=
  hX.le_of_equiv hC hS (Equiv.refl _) (fun _ => rfl)
    fun a => ⟨a, fun _ _ => Measure.restrict_apply_le _ _⟩

/-- the lower bound for times without a bound: everything after `N` is lost, and `N → ∞`.

* `h`, `hS`: `GoalFree.HasNumbers X ζ r`; `S.Ok`
* `X`, `ζ`, `r`: the metric and its numbers (implicit), with `h`
* `S`: the prospect (implicit), with `hS`: its laws

The result is the inequality. -/
theorem HasNumbers.value_le_count (h : HasNumbers X ζ r) {S : Prospect} (hS : S.Ok) :
    prospectValue ζ r S ≤ (2 : ℝ) ^ (ζ * X S) := by
  have hz := h.pos
  have hr := h.rate
  have l1 : Tendsto (fun N : ℕ => ∑ y, S.vol y ^ (1 - ζ) * (S.cut N).best r y ^ ζ) atTop
      (𝓝 (∑ y, S.vol y ^ (1 - ζ) * S.best r y ^ ζ)) := by
    refine tendsto_finsetSum _ fun y _ => Tendsto.const_mul _ ?_
    exact (tendsto_best_cut hS hr y).rpow_const (Or.inr hz.le)
  obtain ⟨y₀, h0⟩ := hS.exists_best_pos hr
  have l2 : ∀ᶠ N : ℕ in atTop, prospectValue ζ r (S.cut N) ≤ (2 : ℝ) ^ (ζ * X S) := by
    filter_upwards [(tendsto_best_cut hS hr y₀).eventually (lt_mem_nhds h0)] with N hN
    have hC := hS.cut (exists_of_best_cut hN)
    have hb : ∀ a y, (S.cut N).law a y (Ioi (N : ℝ)) = 0 := fun a y => by
      change (S.law a y).restrict (Iic (N : ℝ)) (Ioi (N : ℝ)) = 0
      rw [Measure.restrict_apply measurableSet_Ioi, Ioi_inter_Iic, Ioc_self, measure_empty]
    exact (h.eq_of_bounded hC hb).ge.trans (count_mono hz (h.ax.cut_le hS hC))
  exact le_of_tendsto l1 l2

/-- **The count of a metric that meets the axioms is that of the note, for every prospect.**

* `h`, `hS`: `GoalFree.HasNumbers X ζ r`; `S.Ok`
* `X`, `ζ`, `r`: the metric and its numbers (implicit), with `h`
* `S`: the prospect (implicit), with `hS`: its laws

The result is the equation. -/
theorem HasNumbers.count_eq (h : HasNumbers X ζ r) {S : Prospect} (hS : S.Ok) :
    (2 : ℝ) ^ (ζ * X S) = prospectValue ζ r S :=
  le_antisymm (h.count_le_value hS) (h.value_le_count hS)

/-! ### The theorem -/

/-- **A metric on prospects that meets the five axioms is the note's metric**, with two numbers.

* `hX`: `GoalFree.ProspectAxioms X`
* `X`: the metric (implicit), with `hX`: the axioms

The result is the existence of the exponent and the rate. -/
theorem ProspectAxioms.unique (hX : ProspectAxioms X) : ∃ ζ r : ℝ, 1 ≤ ζ ∧ 0 ≤ r ∧
    ∀ S : Prospect, S.Ok → X S = prospectPower ζ r S := by
  obtain ⟨ζ, r, hζ, hr, e⟩ := hX.exists_numbers
  have h : HasNumbers X ζ r := ⟨hX, hζ, hr, e⟩
  refine ⟨ζ, r, hζ, hr, fun S hS => ?_⟩
  have e1 := (h.count_eq hS).trans (two_rpow_prospectPower h.pos hr hS).symm
  exact mul_left_cancel₀ h.pos.ne' ((Real.strictMono_rpow_of_base_gt_one one_lt_two).injective e1)

/-- the axioms speak of prospects with their laws only.

* `hY`: `GoalFree.ProspectAxioms Y`
* `X`, `Y`: the two metrics (implicit), with `hY`: the axioms for the second one
* `h`: they agree on all prospects with their laws

The result is the list of axioms for the first one. -/
theorem ProspectAxioms.congr {Y : Prospect → ℝ} (hY : ProspectAxioms Y)
    (h : ∀ S : Prospect, S.Ok → X S = Y S) : ProspectAxioms X := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro S Ω _ κ hS hκ hz
    rw [h _ hS, h _ (hS.noise hκ hz)]
    exact hY.unsteered S Ω κ hS hκ hz
  · intro Ω _ v A B _ _ P Q hP hQ hd
    rw [h _ hP, h _ hQ]
    exact hY.morePlans Ω v A B P Q hP hQ hd
  · intro S T hS hT
    rw [h _ hS, h _ hT, h _ (hS.andThen hT)]
    exact hY.oneAfterOther S T hS hT
  · obtain ⟨φ, hφ, e⟩ := hY.seenLot
    refine ⟨φ, hφ, fun C _ γ S h0 h1 hS => ?_⟩
    rw [h _ (Prospect.ok_lot h0 h1 hS), e C γ S h0 h1 hS]
    exact Finset.sum_congr rfl fun c _ => by rw [h _ (hS c)]
  · intro S T hS hT
    rw [h _ (hS.coin hT), h _ (hS.choice hT)]
    exact hY.lotForChoice S T hS hT

/-- **The characterisation on prospects.** The five axioms, none of which names a goal or a mean
over times, hold exactly for the metrics `prospectPower ζ r` with `ζ ≥ 1` and `r ≥ 0`.

* `X`: the metric

The result is the equivalence. -/
theorem prospectAxioms_iff (X : Prospect → ℝ) : ProspectAxioms X ↔ ∃ ζ r : ℝ, 1 ≤ ζ ∧ 0 ≤ r ∧
    ∀ S : Prospect, S.Ok → X S = prospectPower ζ r S :=
  ⟨fun hX => hX.unique, fun ⟨_, _, hζ, hr, h⟩ => (prospect_axioms hζ hr).congr h⟩

/-- **The characterisation, for exactly one pair of numbers.**

* `X`: the metric

The result is the equivalence. -/
theorem prospectAxioms_existsUnique (X : Prospect → ℝ) : ProspectAxioms X ↔
    ∃! p : ℝ × ℝ, 1 ≤ p.1 ∧ 0 ≤ p.2 ∧
      ∀ S : Prospect, S.Ok → X S = prospectPower p.1 p.2 S := by
  constructor
  · intro hX
    obtain ⟨ζ, r, hζ, hr, h⟩ := hX.unique
    refine ⟨(ζ, r), ⟨hζ, hr, h⟩, ?_⟩
    rintro ⟨ζ', r'⟩ ⟨hζ', hr', h'⟩
    obtain ⟨e1, e2⟩ := numbers_unique (zero_lt_one.trans_le hζ') (zero_lt_one.trans_le hζ)
      fun S hS => by
        rw [← prospectPower_toProspect ζ' r' hS, ← prospectPower_toProspect ζ r hS,
          ← h' _ hS.toProspect, h _ hS.toProspect]
    exact Prod.ext e1 e2
  · rintro ⟨p, ⟨hζ, hr, h⟩, _⟩
    exact (prospect_axioms hζ hr).congr h

end GoalFree

end SafeAgents
