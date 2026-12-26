import Trial.GoalFree.ProspectsNet
import Trial.GoalFree.ProspectsRepeat

/-!
# Trial: Prospects whose outcomes are split by slots of time

A step on the way to `ProspectsAgree.lean`. Let all outcomes of a prospect come up to the time `M`.
Each outcome `y` is split into the outcomes `(y, k)`, one for each of the slots of time from `k` to
`k + 1` with `k = 0, …, M`, and what comes within a slot comes at its beginning. So each outcome has
a fixed time.

**Main results**, for each metric `X` that meets the list `ProspectOptionAxioms` (the first four
axioms suffice).

* `ProspectShared.le_slots`: the prospect has at most the power of the one with slots.
* `ProspectShared.slots_le`: the one with slots has at most the power of the prospect, up to what a
  delay by 1 costs and what a failure costs that lets the plan be carried out with the chance
  `1/(M + 1)`.

**Status**: proved with the standard axioms only; no `sorry`. New definitions, devices of the
proof: `Prospect.slot`, `Prospect.slots`.
-/

namespace SafeAgents

open Pool MeasureTheory Set Filter

open scoped ENNReal Topology

namespace GoalFree

variable {X : Prospect → ℝ}

/-! ### The slots of a law -/

/-- **The slots cover the time up to `M`**: the chance that an outcome has come by the time `t` is
at most the sum over the slots that have begun by then.

* `h0`, `hM`: `μ (Set.Iio 0) = 0`; `μ (Set.Ioi ↑M) = 0`
* `μ`: the law of the time (implicit), with `h0`: nothing comes before now
* `M`: the last time (implicit), with `hM`: nothing comes after it
* `t`: the time looked at

The result is the inequality. -/
theorem le_sum_slots {μ : Measure ℝ} {M : ℕ} (h0 : μ (Iio 0) = 0) (hM : μ (Ioi (M : ℝ)) = 0)
    (t : ℝ) : μ (Iic t) ≤ ∑ k : Fin (M + 1), μ (Ico ((k : ℕ) : ℝ) ((k : ℕ) + 1))
      * (Measure.dirac ((k : ℕ) : ℝ)) (Iic t) := by
  classical
  have hsub : Iic t ⊆ Iio 0 ∪ (Ioi (M : ℝ) ∪ ⋃ k : Fin (M + 1),
      if ((k : ℕ) : ℝ) ≤ t then Ico ((k : ℕ) : ℝ) ((k : ℕ) + 1) else ∅) := fun x hx => by
    rcases lt_or_ge x 0 with h | h
    · exact Or.inl h
    rcases lt_or_ge (M : ℝ) x with h' | h'
    · exact Or.inr (Or.inl h')
    refine Or.inr (Or.inr (mem_iUnion.2 ⟨⟨⌊x⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le h')⟩, ?_⟩))
    have h1 : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le h
    rw [ite_eq_left (h1.trans hx)]
    exact ⟨h1, Nat.lt_floor_add_one x⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [h0, zero_add]
  refine (measure_union_le _ _).trans ?_
  rw [hM, zero_add]
  refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Measure.dirac_apply' _ measurableSet_Iic]
  split_ifs with h
  · rw [indicator_of_mem (mem_Iic.2 h), Pi.one_apply, mul_one]
  · rw [measure_empty]
    exact zero_le

/-- the chances of the slots add up to at most the chance that the outcome comes.

* `μ`: the law of the time
* `M`: the last time

The result is the inequality. -/
theorem sum_slots_le (μ : Measure ℝ) (M : ℕ) :
    ∑ k : Fin (M + 1), μ (Ico ((k : ℕ) : ℝ) ((k : ℕ) + 1)) ≤ μ univ := by
  refine sum_measure_le_measure_univ (s := Finset.univ)
    (fun k _ => measurableSet_Ico.nullMeasurableSet) fun i _ j _ hij => Disjoint.aedisjoint ?_
  refine Set.disjoint_left.2 ?_
  rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
  have a : (i : ℕ) < (j : ℕ) + 1 := by exact_mod_cast h1.trans_lt h4
  have b : (j : ℕ) < (i : ℕ) + 1 := by exact_mod_cast h3.trans_lt h2
  exact hij (Fin.ext (by omega))

/-! ### The prospect with slots -/

namespace Prospect

/-- **The chance that an outcome comes within a slot of time.** (A device of the proof.)

* `P`: the prospect
* `M`: the last time
* `a`: the plan
* `p`: the outcome together with the slot, which reaches from `k` to `k + 1`

The result is a real. -/
noncomputable def slot (P : Prospect) (M : ℕ) (a : P.Opt) (p : P.Out × Fin (M + 1)) : ℝ :=
  (P.law a p.1 (Ico ((p.2 : ℕ) : ℝ) ((p.2 : ℕ) + 1))).toReal

/-- **The prospect with slots**: each outcome is split by the slot of time in which it comes, and it
comes at the beginning of the slot, or later by the time `δ`. (A device of the proof.)

* `P`: the prospect
* `M`: the last time
* `δ`: the further delay

The result is a prospect with fixed times; the parts of an outcome share its volume evenly. -/
noncomputable def slots (P : Prospect) (M : ℕ) (δ : ℝ) : Prospect :=
  timed (P.slot M) (fun p => P.vol p.1 / (M + 1)) fun p => ((p.2 : ℕ) : ℝ) + δ

variable {P : Prospect}

/-- the chance as an extended real.

* `P`: a prospect (implicit)
* `hP`: `P.Ok`
* `P` (implicit), with `hP`: its laws
* `M`, `a`, `p`: as in `Prospect.slot`

The result is the equation. -/
theorem Ok.ofReal_slot (hP : P.Ok) (M : ℕ) (a : P.Opt) (p : P.Out × Fin (M + 1)) :
    ENNReal.ofReal (P.slot M a p) = P.law a p.1 (Ico ((p.2 : ℕ) : ℝ) ((p.2 : ℕ) + 1)) := by
  have := hP.finite a p.1
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- the chances of all slots add up to at most 1.

* `P`: a prospect (implicit)
* `hP`: `P.Ok`
* `P` (implicit), with `hP`: its laws
* `M`, `a`: the last time and the plan

The result is the inequality. -/
theorem Ok.sum_slot_le (hP : P.Ok) (M : ℕ) (a : P.Opt) : ∑ p, P.slot M a p ≤ 1 := by
  have h1 : ∑ p, ENNReal.ofReal (P.slot M a p) ≤ 1 := by
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun y _ => ?_).trans (hP.mass a)
    simp only [hP.ofReal_slot]
    exact sum_slots_le _ M
  have h0 : ∀ p, 0 ≤ P.slot M a p := fun p => ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => h0 p] at h1
  exact ENNReal.ofReal_le_one.1 h1

/-- some outcome comes within some slot.

* `P`: a prospect (implicit)
* `hP`, `hM`: `P.Ok`; `∀ (a : P.Opt) (y : P.Out), (P.law a y) (Set.Ioi ↑M) = 0`
* `P` (implicit), with `hP`: its laws
* `M`: the last time (implicit), with `hM`: nothing comes after it

The result is the existence. -/
theorem Ok.exists_slot (hP : P.Ok) {M : ℕ} (hM : ∀ a y, P.law a y (Ioi (M : ℝ)) = 0) :
    ∃ a p, 0 < P.slot M a p := by
  obtain ⟨a, y, h⟩ := hP.some
  by_contra hn
  push Not at hn
  refine h (Measure.measure_univ_eq_zero.1 (le_antisymm ?_ zero_le))
  have h1 : P.law a y (Iic (M : ℝ)) ≤ 0 := by
    refine (le_sum_slots (hP.later a y) (hM a y) M).trans (Finset.sum_nonpos fun k _ => ?_)
    have h2 := hP.ofReal_slot M a (y, k)
    rw [ENNReal.ofReal_of_nonpos (hn a (y, k))] at h2
    rw [← h2, zero_mul]
  rw [← Iic_union_Ioi (a := (M : ℝ))]
  refine (measure_union_le _ _).trans ?_
  rw [hM a y, add_zero]
  exact h1

/-- the laws of the prospect with slots.

* `P`: a prospect (implicit)
* `hP`, `hM`, `hδ`: `P.Ok`; `∀ (a : P.Opt) (y : P.Out), (P.law a y) (Set.Ioi ↑M) = 0`; `0 ≤ δ`
* `P` (implicit), with `hP`: its laws
* `M`: the last time (implicit), with `hM`: nothing comes after it
* `δ`: the further delay (implicit), with `hδ`: not negative

The result is `Prospect.Ok`. -/
theorem Ok.slots (hP : P.Ok) {M : ℕ} (hM : ∀ a y, P.law a y (Ioi (M : ℝ)) = 0) {δ : ℝ}
    (hδ : 0 ≤ δ) : (P.slots M δ).Ok :=
  ok_timed (fun _ _ => ENNReal.toReal_nonneg) (hP.sum_slot_le M)
    (fun p => div_pos (hP.vol p.1) (by positivity))
    (fun p => add_nonneg (Nat.cast_nonneg _) hδ) (hP.exists_slot hM)

end Prospect

open Prospect

variable {P : Prospect} {M : ℕ}

/-- **A prospect has at most the power of the one with slots.**

* `hX`, `hP`, `hM`: `GoalFree.ProspectShared X`; `P.Ok`; `∀ (a : P.Opt) (y : P.Out), (P.law a y)
  (Set.Ioi ↑M) = 0`
* `X`: the metric (implicit), with `hX`: the four shared axioms
* `P`: the prospect (implicit), with `hP`: its laws
* `M`: the last time (implicit), with `hM`: nothing comes after it

The result is the inequality. -/
theorem ProspectShared.le_slots (hX : ProspectShared X) (hP : P.Ok)
    (hM : ∀ a y, P.law a y (Ioi (M : ℝ)) = 0) : X P ≤ X (P.slots M 0) := by
  classical
  have s : ∀ {K : Type} [AddCommMonoid K] (F : P.Out × Fin (M + 1) → K) (y : P.Out),
      (∑ z : P.Out × Fin (M + 1), if z.1 = y then F z else 0) = ∑ k, F (y, k) := fun F y => by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single y
      (fun y' _ h => Finset.sum_eq_zero fun k _ => ite_eq_right h)
      (fun h => absurd (Finset.mem_univ _) h)]
    exact Finset.sum_congr rfl fun k _ => ite_eq_left rfl
  refine hX.le_of_map hP (hP.slots hM le_rfl) (fun p : P.Out × Fin (M + 1) => p.1)
    (fun y => ⟨(y, 0), rfl⟩) (fun y => ?_) fun a => ⟨a, fun y t => ?_⟩
  · refine (s (fun p => P.vol p.1 / (M + 1)) y).trans ?_
    show ∑ _k : Fin (M + 1), P.vol y / (M + 1) = P.vol y
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_div_cancel₀ _ (by positivity)
  · refine (le_sum_slots (hP.later a y) (hM a y) t).trans (le_of_eq ?_)
    refine Eq.trans ?_ (s (fun p => (ENNReal.ofReal (P.slot M a p)
      • Measure.dirac (((p.2 : ℕ) : ℝ) + 0) : Measure ℝ) (Iic t)) y).symm
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [_root_.smul_apply, smul_eq_mul, hP.ofReal_slot, add_zero]

/-- **A delay by 1 adds up with the power of a prospect with slots.**

* `hX`, `hP`, `hM`: `GoalFree.ProspectShared X`; `P.Ok`; `∀ (a : P.Opt) (y : P.Out), (P.law a y)
  (Set.Ioi ↑M) = 0`
* `X`: the metric (implicit), with `hX`: the four shared axioms
* `P`: the prospect (implicit), with `hP`: its laws
* `M`: the last time (implicit), with `hM`: nothing comes after it

The result is the inequality. -/
theorem ProspectShared.slots_shift (hX : ProspectShared X) (hP : P.Ok)
    (hM : ∀ a y, P.law a y (Ioi (M : ℝ)) = 0) :
    X (P.slots M 0) + X (point 1 1 1) ≤ X (P.slots M 1) := by
  have h1 : (point 1 1 1).Ok := ok_point one_pos le_rfl one_pos zero_le_one
  have h0 := hP.slots hM le_rfl
  rw [← hX.oneAfterOther _ _ h0 h1]
  refine hX.le_of_equiv (h0.andThen h1) (hP.slots hM zero_le_one)
    ⟨Prod.fst, fun p => (p, ()), fun _ => rfl, fun _ => rfl⟩ (fun p => (mul_one _).symm)
    fun a => ⟨a.1, fun p t => le_of_eq ?_⟩
  show ((ENNReal.ofReal (P.slot M a.1 p.1) • Measure.dirac (((p.1.2 : ℕ) : ℝ) + 0))
    ∗ (ENNReal.ofReal 1 • Measure.dirac 1) : Measure ℝ) (Iic t)
      = (ENNReal.ofReal (P.slot M a.1 p.1) • Measure.dirac (((p.1.2 : ℕ) : ℝ) + 1) : Measure ℝ)
        (Iic t)
  rw [Measure.conv_smul_left, Measure.conv_smul_right, Measure.dirac_conv_dirac,
    ENNReal.ofReal_one, one_smul, add_zero]

/-- **The prospect with slots has at most the power of the prospect, up to two losses**: a delay by
1, and a failure that lets the plan be carried out with the chance `1/(M + 1)`.

* `hX`, `hP`, `hM`: `GoalFree.ProspectShared X`; `P.Ok`; `∀ (a : P.Opt) (y : P.Out), (P.law a y)
  (Set.Ioi ↑M) = 0`
* `X`: the metric (implicit), with `hX`: the four shared axioms
* `P`: the prospect (implicit), with `hP`: its laws
* `M`: the last time (implicit), with `hM`: nothing comes after it

The result is the inequality. The idea: a lot that is seen and does not matter draws one of the
slots; with the chance `1/(M + 1)` it is the one in which the outcome comes. -/
theorem ProspectShared.slots_le (hX : ProspectShared X) (hP : P.Ok)
    (hM : ∀ a y, P.law a y (Ioi (M : ℝ)) = 0) :
    X (P.slots M 0) + X (point 1 1 1) + X (point (1 / (M + 1)) 1 0) ≤ X P := by
  have c0 : (0 : ℝ) < 1 / (M + 1) := by positivity
  have c1 : (1 : ℝ) / (M + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg M)
  have g0 : ∀ _ : Fin (M + 1), (0 : ℝ) < 1 / (M + 1) := fun _ => c0
  have g1 : ∑ _k : Fin (M + 1), (1 : ℝ) / (M + 1) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_one_div_cancel (by positivity)
  have e : X (Prospect.lot (fun _ : Fin (M + 1) => (1 : ℝ) / (M + 1)) fun _ => P) = X P := by
    obtain ⟨φ, hφ, h⟩ := hX.seenLot
    refine hφ.injective ?_
    rw [h _ _ _ g0 g1 fun _ => hP, ← Finset.sum_mul, g1, one_mul]
  have h1 := hP.slots hM zero_le_one
  have h2 := hX.thin_eq h1 c0 c1
  have h3 : X ((P.slots M 1).thin (1 / (M + 1)))
      ≤ X (Prospect.lot (fun _ : Fin (M + 1) => (1 : ℝ) / (M + 1)) fun _ => P) := by
    refine hX.le_of_equiv (h1.thin c0 c1) (Prospect.ok_lot g0 g1 fun _ => hP)
      ⟨fun p : P.Out × Fin (M + 1) => ⟨p.2, p.1⟩, fun s => (s.2, s.1), fun _ => rfl, fun _ => rfl⟩
      (fun p => ?_) fun a => ⟨fun _ => a, fun p t => ?_⟩
    · show (1 : ℝ) / (M + 1) * P.vol p.1 = P.vol p.1 / (M + 1)
      ring
    · show (ENNReal.ofReal (1 / (M + 1)) • ENNReal.ofReal (P.slot M a p)
        • Measure.dirac (((p.2 : ℕ) : ℝ) + 1) : Measure ℝ) (Iic t)
          ≤ (ENNReal.ofReal (1 / (M + 1)) • P.law a p.1 : Measure ℝ) (Iic t)
      simp only [_root_.smul_apply, smul_eq_mul]
      refine mul_le_mul_right ?_ _
      rw [hP.ofReal_slot M a p, Measure.dirac_apply' _ measurableSet_Iic]
      by_cases ht : ((p.2 : ℕ) : ℝ) + 1 ≤ t
      · rw [indicator_of_mem (mem_Iic.2 ht), Pi.one_apply, mul_one]
        exact measure_mono fun x hx => mem_Iic.2 (hx.2.le.trans ht)
      · rw [indicator_of_notMem (by simpa using ht), mul_zero]
        exact zero_le
  have h4 := hX.slots_shift hP hM
  linarith

end GoalFree

end SafeAgents
