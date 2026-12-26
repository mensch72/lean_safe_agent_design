import Trial.GoalFree.NoLotsValue
import Trial.GoalFree.ProspectsSlots

/-!
# Prospects without the axiom on seen lots: random times, in slots

If everything comes up to the time `M`, each outcome is split by the slot of time `[k, k + 1)` in
which it comes, and it then comes at the beginning of its slot: the prospect with fixed times
`Prospect.slots P M 0` (`ProspectsSlots.lean`). This changes power only by a bounded number of bits.

* `NoLotAxioms.le_slots`: it does not lower power.
* **`NoLotAxioms.slots_le`**: what it adds is at most the price of a wait of length 1 and of the
  chance `1/(M + 1)`.

`ProspectsSlots.lean` proves such bounds with the axiom on seen lots; here the five axioms
`NoLotAxioms` are enough.
-/

namespace SafeAgents

open Pool MeasureTheory Set Filter

open scoped ENNReal Topology

namespace GoalFree

open Prospect

variable {X Y : Prospect → ℝ} {c χ ρ : ℝ} {P : Prospect} {M : ℕ}

/-- the chances, volumes and times of the prospect with slots.

* `P`, `hP`: the prospect (implicit), whose laws are as they should be (`Prospect.Ok`)
* `M`, `hM`: a time (implicit) after which nothing comes

The result is `Prospect.TimedOk`. -/
theorem _root_.SafeAgents.GoalFree.Prospect.Ok.timedOk_slots (hP : P.Ok)
    (hM : ∀ a y, P.law a y (Ioi (M : ℝ)) = 0) :
    TimedOk (P.slot M) (fun p => P.vol p.1 / ((M : ℝ) + 1)) fun p => ((p.2 : ℕ) : ℝ) + 0 where
  nonneg := fun _ _ => ENNReal.toReal_nonneg
  total := hP.sum_slot_le M
  vol := fun p => div_pos (hP.vol p.1) (by positivity)
  delay := fun p => add_nonneg (Nat.cast_nonneg _) le_rfl
  some := hP.exists_slot hM

/-- **A prospect has at most the power of the one with slots.** The idea: whoever sees the slot can
forget it.

* `X`: the metric, in bits (implicit)
* `hX`: `X` meets the five axioms
* `P`, `hP`: the prospect (implicit), whose laws are as they should be (`Prospect.Ok`)
* `M`, `hM`: a time (implicit) after which nothing comes

The result is the inequality. -/
theorem NoLotAxioms.le_slots (hX : NoLotAxioms X) (hP : P.Ok)
    (hM : ∀ a y, P.law a y (Ioi (M : ℝ)) = 0) : X P ≤ X (P.slots M 0) := by
  classical
  have M0 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  refine hX.le_of_channel hP (hP.slots hM le_rfl)
    (κ := fun (z : P.Out × Fin (M + 1)) y => if z.1 = y then 1 else 0)
    (fun z y => by split_ifs <;> norm_num) (fun z => by simp) (fun y => ?_)
    fun a => ⟨Unit, inferInstance, fun _ => 1, fun _ => a, ⟨fun _ => zero_le_one, by simp⟩,
      fun y t => ?_⟩
  · show ∑ z : P.Out × Fin (M + 1), P.vol z.1 / ((M : ℝ) + 1) * (if z.1 = y then 1 else 0) ≤ _
    rw [Fintype.sum_prod_type]
    refine le_of_eq ?_
    rw [Finset.sum_eq_single y (fun y' _ h => Finset.sum_eq_zero fun k _ => by
      rw [ite_eq_right h, mul_zero]) fun h => absurd (Finset.mem_univ _) h]
    have e : ∀ k : Fin (M + 1), P.vol ((y, k) : P.Out × Fin (M + 1)).1 / ((M : ℝ) + 1) *
        (if ((y, k) : P.Out × Fin (M + 1)).1 = y then 1 else 0) = P.vol y / ((M : ℝ) + 1) :=
      fun k => by rw [ite_eq_left rfl, mul_one]
    rw [Finset.sum_congr rfl fun k _ => e k,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    exact mul_div_cancel₀ _ M0.ne'
  · refine (le_sum_slots (hP.later a y) (hM a y) t).trans (le_of_eq ?_)
    show _ = ∑ _i : Unit, ENNReal.ofReal 1 * ∑ z : P.Out × Fin (M + 1),
      ENNReal.ofReal (if z.1 = y then 1 else 0) * (ENNReal.ofReal (P.slot M a z)
        • Measure.dirac (((z.2 : ℕ) : ℝ) + 0) : Measure ℝ) (Iic t)
    rw [Fintype.sum_unique (ι := Unit), ENNReal.ofReal_one, one_mul, Fintype.sum_prod_type,
      Finset.sum_eq_single y (fun y' _ h => Finset.sum_eq_zero fun k _ => by
        rw [ite_eq_right h, ENNReal.ofReal_zero, zero_mul]) fun h => absurd (Finset.mem_univ _) h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ite_eq_left rfl, ENNReal.ofReal_one, one_mul, _root_.smul_apply, smul_eq_mul,
      hP.ofReal_slot, add_zero]

/-- **The prospect with slots has at most the power of the prospect, up to a wait of length 1 and a
chance to fail.** The idea: whoever does not see the slot guesses it and is right with the chance
`1/(M + 1)`.

* `X`: the metric, in bits (implicit)
* `hX`: `X` meets the five axioms
* `P`, `hP`: the prospect (implicit), whose laws are as they should be (`Prospect.Ok`)
* `M`, `hM`: a time (implicit) after which nothing comes

The result is the inequality. -/
theorem NoLotAxioms.slots_le (hX : NoLotAxioms X) (hP : P.Ok)
    (hM : ∀ a y, P.law a y (Ioi (M : ℝ)) = 0) :
    X (P.slots M 0) + X (point (1 / ((M : ℝ) + 1)) 1 1) ≤ X P := by
  classical
  have M0 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have m0 : 0 < 1 / ((M : ℝ) + 1) := one_div_pos.2 M0
  have m1 : 1 / ((M : ℝ) + 1) ≤ 1 := (div_le_one M0).2 (by
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    linarith)
  have o := hP.timedOk_slots hM
  have o1 := timedOk_point m0 m1 one_pos (zero_le_one' ℝ)
  refine (hX.timed_mul o o1).symm.le.trans ?_
  refine hX.le_of_channel (o.mul o1).ok hP
    (κ := fun y (z : (P.Out × Fin (M + 1)) × Unit) => if z.1.1 = y then 1 / ((M : ℝ) + 1) else 0)
    (fun y z => by split_ifs; exacts [m0.le, le_rfl]) (fun y => ?_) (fun z => ?_)
    fun a => ⟨Unit, inferInstance, fun _ => 1, fun _ => a.1, ⟨fun _ => zero_le_one, by simp⟩,
      fun z t => ?_⟩
  · show ∑ z : (P.Out × Fin (M + 1)) × Unit, (if z.1.1 = y then 1 / ((M : ℝ) + 1) else 0) ≤ 1
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single y (fun y' _ h =>
      Finset.sum_eq_zero fun k _ => ite_eq_right h) fun h => absurd (Finset.mem_univ _) h]
    have e : ∀ k : Fin (M + 1), (if ((y, k) : P.Out × Fin (M + 1)).1 = y
        then 1 / ((M : ℝ) + 1) else 0) = 1 / ((M : ℝ) + 1) := fun k => ite_eq_left rfl
    rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact (mul_one_div_cancel M0.ne').le
  · show ∑ y, P.vol y * (if z.1.1 = y then 1 / ((M : ℝ) + 1) else 0) ≤
      P.vol z.1.1 / ((M : ℝ) + 1) * 1
    rw [Finset.sum_congr rfl fun y _ => mul_ite _ _ _ _, Finset.sum_congr rfl fun y _ => by
      rw [mul_zero], Finset.sum_ite_eq Finset.univ z.1.1, ite_eq_left (Finset.mem_univ _), mul_one,
      mul_one_div]
  · refine (timed_Iic _ _ _ a z t).le.trans ?_
    rw [Fintype.sum_unique, ENNReal.ofReal_one, one_mul]
    split_ifs with ht
    · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ z.1.1))
      rw [ite_eq_left rfl, mul_comm, ENNReal.ofReal_mul m0.le, hP.ofReal_slot]
      refine mul_le_mul_right (measure_mono fun x hx => ?_) _
      have h3 : ((z.1.2 : ℕ) : ℝ) + 0 + 1 ≤ t := ht
      have := hx.2
      exact mem_Iic.2 (by linarith)
    · exact zero_le

end GoalFree

end SafeAgents
