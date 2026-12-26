import Trial.AxiomPool.TransfersLives
import Trial.AxiomPool.AcrossHumans
import Trial.AxiomPool.LaterLives

/-!
# A metric that adds up bits (trial, for review)

Some axioms of this folder hold for all three orders and all numbers of the family. They still say
something: here is a metric that fails them. `addBits` adds up the powers of all humans, discounts
them over time and takes the expectation. So a bit counts the same whoever has it. It fails
`AxiomTellsLosers`, `AxiomTransferMoment`, `AxiomTransferEvenly` and `AxiomReplication`.
Without discounting (`r = 0`) it counts only the last situation, which lasts for ever, and then it
fails `AxiomSmoothing` too.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definition for
review: `addBits`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

/-- **The expected discounted sum of all powers**, in bits.

* `r`: the discount rate
* `κ`: a factor
* the situations, the prospect and the population are the arguments of every `LongMetric`

The result is the metric `E ∑ κ e^(−r t)(1 − e^(−r d)) ∑_h ω_h x_h(s)`. -/
noncomputable def addBits (r κ : ℝ) : LongMetric := fun _ μ m =>
  Meas.expect μ fun c => c.total r κ fun s => (m.map fun q => q.1 * q.2 s).sum

/-- the metric in the world with one situation that lasts for ever.

* `r`, `κ`: the discount rate and the factor
* `m`: the population

The result: `κ` times the sum of all powers. -/
theorem addBits_stay (r κ : ℝ) (m : Population (Unit → ℝ)) :
    addBits r κ Unit (Meas.pure (.stay ())) m = κ * (m.map fun q => q.1 * q.2 ()).sum := by
  rw [addBits, Meas.expect_pure, Course.total]

/-- **Adding up bits, it never matters who loses.**

* `r`, `κ`: the discount rate and the factor

The result is the negation of `AxiomTellsLosers`. -/
theorem addBits_not_tellsLosers (r κ : ℝ) : ¬ AxiomTellsLosers (addBits r κ) :=
  fun ⟨S, μ, T, _, hne⟩ => hne (by
    have h : (fun s => (T.own.map fun q => q.1 * q.2 s).sum) =
        fun s => (T.cross.map fun q => q.1 * q.2 s).sum := funext fun s => by
      simp only [Trade.own, Trade.cross, Multiset.map_cons, Multiset.sum_cons]
      ring
    simp only [addBits, h])

/-- **Adding up bits, no transfer changes anything**, neither one in one situation nor an even one.

* `r`, `κ`: the discount rate and the factor

The result is the negation of `AxiomTransferMoment` and of `AxiomTransferEvenly`. -/
theorem addBits_not_transfer (r κ : ℝ) :
    ¬ AxiomTransferMoment (addBits r κ) ∧ ¬ AxiomTransferEvenly (addBits r κ) := by
  have hc : (Course.stay ()).Ok := trivial
  have hs : (Course.stay ()).Spends () := rfl
  have e : ∀ x y : ℝ, addBits r κ Unit (Meas.pure (.stay ()))
      ((1, fun _ => x) ::ₘ (1, fun _ => y) ::ₘ 0) = κ * (x + y) := fun x y => by
    rw [addBits_stay]
    simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero]
    ring
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := h Unit _ () 1 1 1 1 (fun _ => 2) (fun _ => 2 - 1) (fun _ => 0) (fun _ => 0 + 1) 0
      (pure_ok hc) (meets_pure hs) one_pos one_pos one_pos one_pos rfl posNumbers_zero
      (fun s hs => absurd rfl hs) rfl rfl (by norm_num)
    rw [e, e] at h1
    exact h1.ne (by ring)
  · have h1 := h Unit _ 1 1 1 1 (fun _ => 2) (fun _ => 0) 0 (pure_ok hc) one_pos one_pos one_pos
      one_pos rfl posNumbers_zero fun _ => by norm_num
    rw [e, e] at h1
    exact h1.ne (by ring)

/-- **Adding up bits, the value grows with the number of humans** and is not only shifted.

* `hκ`: `κ ≠ 0`
* `r`, `κ`: the discount rate and the factor, `hκ`: the factor is not 0

The result is the negation of `AxiomReplication`. -/
theorem addBits_not_replication (r : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    ¬ AxiomReplication (addBits r κ) := fun ⟨c, h⟩ => by
  have hc : (Course.stay ()).Ok := trivial
  have h1 := fun x : ℝ => h Unit (Meas.pure (.stay ())) ((1, fun _ => x) ::ₘ 0) 2 (pure_ok hc)
    (peopled_cons one_pos _ posNumbers_zero) two_pos
  simp only [addBits_stay, scale, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
    Multiset.sum_zero, Real.logb_self_eq_one one_lt_two] at h1
  exact hκ (by linarith [h1 0, h1 1])

/-- **Without discounting only the last situation counts**, so it does not matter how power is
spread over the time before.

* `κ`: the factor

The result is the negation of `AxiomSmoothing`. -/
theorem addBits_not_smoothing (κ : ℝ) : ¬ AxiomSmoothing (addBits 0 κ) := fun H => by
  -- one unit of time without power, one unit with 2 bits, then for ever without power
  have h := H (Fin 3) (.move 1 0 (.move 1 1 (.stay 2))) 0 1 0 (1 + 0) 1 (1 / 2) 1 ![0, 2, 0]
    ![0 + 1 / 2, 2 - 1 / 2, 0] ⟨zero_le_one, zero_le_one, trivial⟩ (.here 1 _ (by decide))
    (.there 1 0 1 0 _ (by decide) (.here 1 _ (by decide))) (by norm_num) one_pos (by norm_num)
    one_pos rfl rfl (fun s h0 h1 => by fin_cases s <;> simp_all) (by
      show (0 : ℝ) + 1 / 2 ≤ 2 - 1 / 2
      norm_num)
  refine h.ne ?_
  have hd : expFactor 0 1 = 1 := by rw [expFactor, zero_mul, neg_zero, Real.exp_zero]
  simp [addBits, Meas.expect_pure, Course.total, hd]

end Pool

end SafeAgents
