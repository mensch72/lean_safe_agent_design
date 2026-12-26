import Trial.Power.CountRand

/-!
# Trial: A move of random time: the axiom read through the mean discount of the count

The variant of (Cap) (`AxiomG5Cap`, `Trial/Power/CountRand.lean`) in which the count depends on
the wait only through the mean of the discount of the count, `E a^(ζD)` (`AxiomG5CapZ`). With the
compatibility axiom it characterises the event rule, for `0 < a < 1` and `ζ > 0`
(`eventRule_capZ`, `eventRule_of_capZ`): given Sure, (Chance) and this variant say the same.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Set

/-- **Axiom (Cap), read through `E a^(ζD)`** (ruling 112, the variant of `AxiomG5Cap`): two
random waits with the same mean of `a^(ζD)` give the same count.

* `R`: the rule, a count from the random wait and the pairs of the successors
* `a`: the discount per step
* `ζ`: the exponent

The result is that proposition. -/
def AxiomG5CapZ (R : Multiset (ℝ × ℝ) → Multiset (ℝ × ℝ) → ℝ) (a ζ : ℝ) : Prop :=
  ∀ D D' : Multiset (ℝ × ℝ), IsWait D → IsWait D' →
    waitMean (fun d => a ^ (ζ * d)) D = waitMean (fun d => a ^ (ζ * d)) D' →
    ∀ m : Multiset (ℝ × ℝ), PairsIn (Ici 0) m → R D m = R D' m

/-- **The event rule meets the variant of (Cap)**.

* `a`, `ζ`: the discount and the exponent

The result is `AxiomG5CapZ (eventRule a ζ) a ζ`. -/
theorem eventRule_capZ (a ζ : ℝ) : AxiomG5CapZ (eventRule a ζ) a ζ := by
  intro D D' hD hD' h m _
  rw [eventRule_eq a ζ m hD, eventRule_eq a ζ m hD', h]

/-- **Sure and the variant of (Cap) characterise the event rule**, for `0 < a < 1` and `ζ > 0`.

* `R`: the rule (implicit)
* `a`, `ζ`: the discount and the exponent (implicit)
* `ha`: `0 < a`
* `ha1`: `a < 1`
* `hζ`: `0 < ζ`
* `hS`: the compatibility axiom
* `hK`: the variant of (Cap)
* `D`: the wait, a law of durations

The result is that `R D m = eventRule a ζ D m` on random waits. -/
theorem eventRule_of_capZ {R : Multiset (ℝ × ℝ) → Multiset (ℝ × ℝ) → ℝ} {a ζ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hζ : 0 < ζ) (hS : AxiomG5Sure R a ζ) (hK : AxiomG5CapZ R a ζ) :
    ∀ D : Multiset (ℝ × ℝ), IsWait D → ∀ m : Multiset (ℝ × ℝ), PairsIn (Ici 0) m →
      R D m = eventRule a ζ D m := by
  intro D hD m hm
  obtain ⟨hE0, hE1⟩ := waitMean_pos_le_one (f := fun d => a ^ (ζ * d)) hD
    (fun d _ => Real.rpow_pos_of_pos ha _)
    (fun d hd => Real.rpow_le_one ha.le ha1.le (mul_nonneg hζ.le hd))
  have hla : Real.log a < 0 := Real.log_neg ha ha1
  rw [eventRule_eq a ζ m hD]
  set E := waitMean (fun d => a ^ (ζ * d)) D with hE
  have hd : 0 ≤ Real.log E / (ζ * Real.log a) :=
    div_nonneg_of_nonpos (Real.log_nonpos hE0.le hE1) (mul_nonpos_of_nonneg_of_nonpos hζ.le hla.le)
  have hpow : a ^ (ζ * (Real.log E / (ζ * Real.log a))) = E := by
    rw [Real.rpow_def_of_pos ha]
    have : Real.log a * (ζ * (Real.log E / (ζ * Real.log a))) = Real.log E := by
      field_simp [hla.ne, hζ.ne']
    rw [this, Real.exp_log hE0]
  obtain ⟨hw, hm1⟩ := isWait_sure (fun d => a ^ (ζ * d)) hd
  rw [hK D _ hD hw (by rw [hm1, hpow]) m hm, hS _ hd m hm]
  simp only [dtRule, durRule, hpow]

end SafeAgents
