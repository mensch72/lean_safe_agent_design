import Trial.GoalFree.BitsAbove
import Trial.GoalFree.BitsBelow
import Trial.GoalFree.Unique

/-!
# Power without goals, in bits: six axioms, and one metric (trial, for review)

The main theorems on the axioms of `BitsBasics.lean`, none of which mentions a goal.

| Theorem | Statement |
|---|---|
| `klyubin_iff` | The six axioms hold exactly for Klyubin's empowerment, `klyubin`. |
| `klyubin_multiple_iff` | Without the unit: exactly for `c * klyubin` with some `c ≥ 0`. |
| `bits_freeChoice` | They give `log₂ n` bits to a free choice among `n` sure outcomes. |

`klyubin S` is the channel capacity from the plan to the outcome, in bits. "Exactly" is meant for
situations with their laws (`Situation.Ok`): the axioms say nothing about others.

**The two lists.** `BitsAxioms` and the list `GoalFreeAxioms` of `Unique.lean` share the first three
axioms, and both imply `AxiomSeenLot`: after a lot that is seen, power is a mean on some scale. They
differ in what fixes the scale. Here the mean is taken in bits (`AxiomSeenLotBits`); there a lot in
the place of a choice costs one bit (`AxiomLotForChoice`). No metric that meets the shared axioms
does both (`not_lotLoss_of_bits`). Among the metrics that read the menu only, each list leaves
exactly one: this one leaves `klyubin`, that one `log₂ ∑_y max_a W_a(y)` with the chance `W_a(y)` of
the outcome `y` under the plan `a` (`goalFree_menuOnly_iff`). `BitsNeeded.lean` shows for four of
the six axioms that they cannot be left out.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. No new definitions.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X Y : Situation → ℝ}

/-! ### The five axioms without the unit -/

/-- the first five axioms speak of situations with their laws only.

* `hY`: `GoalFree.AxiomUnsteered Y ∧ GoalFree.AxiomMorePlans Y ∧ GoalFree.AxiomOneAfterOther Y ∧
  GoalFree.AxiomSeenLotBits Y ∧ GoalFree.AxiomMenuOnly Y`
* `X`, `Y`: two metrics (implicit), with `hY`: the second meets the five axioms
* `h`: they agree on all situations with their laws

The result: the first meets them too. -/
theorem fiveBits_congr (hY : AxiomUnsteered Y ∧ AxiomMorePlans Y ∧ AxiomOneAfterOther Y ∧
      AxiomSeenLotBits Y ∧ AxiomMenuOnly Y) (h : ∀ S : Situation, S.Ok → X S = Y S) :
    AxiomUnsteered X ∧ AxiomMorePlans X ∧ AxiomOneAfterOther X ∧ AxiomSeenLotBits X ∧
      AxiomMenuOnly X := by
  obtain ⟨y1, y2, y3, y4, y5⟩ := hY
  obtain ⟨x1, x2, x3, -⟩ := AxiomsShared.congr
    ⟨y1, y2, y3, id, strictMono_id, fun C _ γ S h0 h1 hS => y4 C γ S h0 h1 hS⟩ h
  refine ⟨x1, x2, x3, fun C _ γ S h0 h1 hS => ?_, fun Ω _ M v d v' d' hM hv hd hv' hd' => ?_⟩
  · rw [h _ (ok_lot h0 h1 hS), y4 C γ S h0 h1 hS]
    exact Finset.sum_congr rfl fun c _ => by rw [h _ (hS c)]
  · rw [h _ ⟨hM, hv, hd⟩, h _ ⟨hM, hv', hd'⟩]
    exact y5 Ω M v d v' d' hM hv hd hv' hd'

/-- sums of two metrics with factors that are not negative meet the first five axioms again.

* `a0`, `b0`: `0 ≤ a`; `0 ≤ b`
* `hX`: `GoalFree.AxiomUnsteered X ∧ GoalFree.AxiomMorePlans X ∧ GoalFree.AxiomOneAfterOther X ∧
  GoalFree.AxiomSeenLotBits X ∧ GoalFree.AxiomMenuOnly X`
* `hY`: `GoalFree.AxiomUnsteered Y ∧ GoalFree.AxiomMorePlans Y ∧ GoalFree.AxiomOneAfterOther Y ∧
  GoalFree.AxiomSeenLotBits Y ∧ GoalFree.AxiomMenuOnly Y`
* `X`, `Y`: two metrics (implicit), with `hX`, `hY`: they meet the five axioms
* `a`, `b`: the factors (implicit), with `a0`, `b0`: not negative

The result: the sum meets them too. -/
theorem fiveBits_add (hX : AxiomUnsteered X ∧ AxiomMorePlans X ∧ AxiomOneAfterOther X ∧
      AxiomSeenLotBits X ∧ AxiomMenuOnly X)
    (hY : AxiomUnsteered Y ∧ AxiomMorePlans Y ∧ AxiomOneAfterOther Y ∧ AxiomSeenLotBits Y ∧
      AxiomMenuOnly Y) {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) :
    AxiomUnsteered (fun S => a * X S + b * Y S) ∧ AxiomMorePlans (fun S => a * X S + b * Y S) ∧
      AxiomOneAfterOther (fun S => a * X S + b * Y S) ∧
        AxiomSeenLotBits (fun S => a * X S + b * Y S) ∧
          AxiomMenuOnly fun S => a * X S + b * Y S := by
  obtain ⟨x1, x2, x3, x4, x5⟩ := hX
  obtain ⟨y1, y2, y3, y4, y5⟩ := hY
  refine ⟨fun S Ω _ κ d hS hκ hr hd => ?_, fun Ω _ v d M L hv hd hM hL h => ?_,
    fun S T hS hT => ?_, fun C _ γ S h0 h1 hS => ?_, fun Ω _ M v d v' d' hM hv hd hv' hd' => ?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left (x1 S Ω κ d hS hκ hr hd) a0)
      (mul_le_mul_of_nonneg_left (y1 S Ω κ d hS hκ hr hd) b0)
  · exact add_le_add (mul_le_mul_of_nonneg_left (x2 Ω v d M L hv hd hM hL h) a0)
      (mul_le_mul_of_nonneg_left (y2 Ω v d M L hv hd hM hL h) b0)
  · show a * X (S.andThen T) + b * Y (S.andThen T) = a * X S + b * Y S + (a * X T + b * Y T)
    rw [x3 S T hS hT, y3 S T hS hT]
    ring
  · show a * X (lot γ S) + b * Y (lot γ S) = ∑ c, γ c * (a * X (S c) + b * Y (S c))
    rw [x4 C γ S h0 h1 hS, y4 C γ S h0 h1 hS, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  · show a * X _ + b * Y _ = a * X _ + b * Y _
    rw [x5 Ω M v d v' d' hM hv hd hv' hd', y5 Ω M v d v' d' hM hv hd hv' hd']

/-! ### The main theorem -/

/-- **Klyubin's empowerment meets the six axioms.**

The result is the list for this metric. -/
theorem klyubin_bits : BitsAxioms klyubin where
  unsteered := klyubin_shared.unsteered
  morePlans := klyubin_shared.morePlans
  oneAfterOther := klyubin_shared.oneAfterOther
  seenLotBits := klyubin_seenLotBits
  menuOnly _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  oneBit := by simp [AxiomOneBit, klyubin_freeChoice]

/-- the list speaks of situations with their laws only.

* `hY`: `GoalFree.BitsAxioms Y`
* `X`, `Y`: two metrics (implicit), with `hY`: the second meets the axioms of the list
* `h`: they agree on all situations with their laws

The result: the first meets them too. -/
theorem BitsAxioms.congr (hY : BitsAxioms Y) (h : ∀ S : Situation, S.Ok → X S = Y S) :
    BitsAxioms X := by
  obtain ⟨x1, x2, x3, x4, x5⟩ := fiveBits_congr
    ⟨hY.unsteered, hY.morePlans, hY.oneAfterOther, hY.seenLotBits, hY.menuOnly⟩ h
  exact ⟨x1, x2, x3, x4, x5, (h _ (ok_freeChoice Bool)).trans hY.oneBit⟩

/-- **the six axioms hold exactly for Klyubin's empowerment.** None of them names a goal, and none
speaks of information.

* `X`: the metric

The result is the equivalence. -/
theorem klyubin_iff (X : Situation → ℝ) :
    BitsAxioms X ↔ ∀ S : Situation, S.Ok → X S = klyubin S :=
  ⟨fun hX _ hS => le_antisymm (le_klyubin hX hS) (klyubin_le_bits hX hS),
    fun h => klyubin_bits.congr h⟩

/-- **the free choice among `n` sure outcomes has `log₂ n` bits**, under every metric that meets the
axioms; only the case of two outcomes is an axiom.

* `[Fintype B]`, `[Nonempty B]`: `B` is finite; `B` is not empty
* `hX`: `GoalFree.BitsAxioms X`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `B`: the outcomes, finitely many and at least one

The result is the equation. -/
theorem bits_freeChoice (hX : BitsAxioms X) (B : Type) [Fintype B] [Nonempty B] :
    X (freeChoice B) = Real.logb 2 (Fintype.card B) :=
  ((klyubin_iff X).1 hX _ (ok_freeChoice B)).trans (klyubin_freeChoice B)

/-- **the characterisation without a unit**: the other five axioms hold exactly for the multiples of
Klyubin's empowerment with a factor that is not negative.

* `X`: the metric

The result is the equivalence; the factor `c` is the power of a free choice between two sure
outcomes. -/
theorem klyubin_multiple_iff (X : Situation → ℝ) : (AxiomUnsteered X ∧ AxiomMorePlans X ∧
    AxiomOneAfterOther X ∧ AxiomSeenLotBits X ∧ AxiomMenuOnly X) ↔
      ∃ c : ℝ, 0 ≤ c ∧ ∀ S : Situation, S.Ok → X S = c * klyubin S := by
  have hK := klyubin_bits
  have five := (⟨hK.unsteered, hK.morePlans, hK.oneAfterOther, hK.seenLotBits, hK.menuOnly⟩ :
    AxiomUnsteered klyubin ∧ AxiomMorePlans klyubin ∧ AxiomOneAfterOther klyubin ∧
      AxiomSeenLotBits klyubin ∧ AxiomMenuOnly klyubin)
  constructor
  · intro hX
    obtain ⟨c, hc⟩ : ∃ c, X (freeChoice Bool) = c := ⟨_, rfl⟩
    -- add so much of Klyubin's empowerment that the unit is positive
    obtain ⟨k, k0, ck⟩ : ∃ k : ℝ, 0 ≤ k ∧ 0 < c + k :=
      ⟨|c| + 1, by positivity, by linarith [neg_abs_le c]⟩
    obtain ⟨y1, y2, y3, y4, y5⟩ := fiveBits_add hX five (inv_pos.2 ck).le
      (mul_nonneg (inv_pos.2 ck).le k0)
    have hY : BitsAxioms fun S => (c + k)⁻¹ * X S + (c + k)⁻¹ * k * klyubin S :=
      ⟨y1, y2, y3, y4, y5, by
        have e : klyubin (freeChoice Bool) = 1 := hK.oneBit
        show (c + k)⁻¹ * X (freeChoice Bool) + (c + k)⁻¹ * k * klyubin (freeChoice Bool) = 1
        rw [hc, e]
        field_simp⟩
    have eq : ∀ S : Situation, S.Ok → X S = c * klyubin S := fun S hS => by
      have e := (klyubin_iff _).1 hY S hS
      field_simp at e
      linarith
    refine ⟨c, ?_, eq⟩
    -- a single plan has no power, and it is one of the two plans of the free choice
    have o := ok_freeChoice Bool
    have le1 := hX.2.1 Bool (fun _ => 1) (fun _ => 0) ⟨Unit, fun _ => (pickOne Bool).law true⟩
      (pickOne Bool) (fun _ => one_pos) (fun _ => le_rfl) (fun _ => o.menu true) o.menu
      (Menu.Sub.within fun _ => ⟨true, rfl⟩)
    have e : X ⟨Bool, ⟨Unit, fun _ => (pickOne Bool).law true⟩, fun _ => 1, fun _ => 0⟩ = 0 := by
      rw [eq _ ⟨fun _ => o.menu true, fun _ => one_pos, fun _ => le_rfl⟩]
      exact mul_eq_zero_of_right c (klyubin_const (fun _ => o.menu true) fun _ _ => rfl)
    rw [e] at le1
    exact le1.trans_eq hc
  · rintro ⟨c, c0, h⟩
    exact fiveBits_congr (fiveBits_add five five c0 le_rfl) fun S hS => by rw [h S hS]; ring

end GoalFree

end SafeAgents
