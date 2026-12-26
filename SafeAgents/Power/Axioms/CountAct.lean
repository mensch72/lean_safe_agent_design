import SafeAgents.Power.Axioms.Weight

/-!
# Step G6 of the bridge: the weight of an action and of a state together

Step G6 of `notes/phase-a-g-semimarkov.md`, Section 5.6. A weight `W v p` of the volume `v` of
an action and of the mass `p` of a state that meets (W2) (`AxiomW2`) in each argument, is not
negative and is 1 at the unit volume and the precision `p₀`, is `(v p / p₀)^(1 − ζ)`
(`weightTheorem_two`); the kernel is then `(v p / p₀)^(1 − ζ) q^ζ`. The readings of the split of
an action under which (W2) in the volume is the axiom are in `Trial/Power/CountAct.lean`.

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- **The weight theorem in two arguments** (step G6): a weight of the volume of an action and
of the mass of a state that meets (W2) in each argument on `(0, 1]`, is not negative there and
is 1 at the volume 1 and the mass `p₀`, is `W v p = (v p / p₀)^(1 − ζ)`.

* `hv`, `hv1`, `hp`, `hp1`: `0 < v`; `v ≤ 1`; `0 < p`; `p ≤ 1`
* `ζ`: the exponent of the contributions
* `p₀`: the precision
* `W`: the weight, a function of the volume and of the mass
* `h0`, `h1`: `0 < p₀ ≤ 1`
* `hnn`: `W` is not negative on `(0, 1]²`
* `hW1`: `W 1 p₀ = 1`
* `hA`: (W2) in the volume, at every mass in `(0, 1]`
* `hS`: (W2) in the mass, at the volume 1
* `v`, `p`: the volume and the mass, with `hv`, `hv1`, `hp`, `hp1`: both in `(0, 1]`

The result is `W v p = (v * p / p₀) ^ (1 − ζ)`. -/
theorem weightTheorem_two (ζ p₀ : ℝ) (W : ℝ → ℝ → ℝ) (h0 : 0 < p₀) (h1 : p₀ ≤ 1)
    (hnn : ∀ v p, 0 < v → v ≤ 1 → 0 < p → p ≤ 1 → 0 ≤ W v p) (hW1 : W 1 p₀ = 1)
    (hA : ∀ p, 0 < p → p ≤ 1 → AxiomW2 ζ (fun v => W v p)) (hS : AxiomW2 ζ (W 1))
    (v p : ℝ) (hv : 0 < v) (hv1 : v ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1) :
    W v p = (v * p / p₀) ^ (1 - ζ) := by
  obtain ⟨c, -, hc⟩ := (weight_nonneg_axiomW2_iff ζ (fun v => W v p)).1
    ⟨fun v hv hv1 => hnn v p hv hv1 hp hp1, hA p hp hp1⟩
  have hc1 := hc 1 one_pos le_rfl
  simp only [Real.one_rpow, mul_one] at hc1
  have hs := weightTheorem ζ p₀ (W 1) h0 h1 (fun p hp hp1 => hnn 1 p one_pos le_rfl hp hp1)
    hW1 hS p hp hp1
  have := hc v hv hv1
  rw [this, ← hc1, hs, mul_div_assoc, Real.mul_rpow hv.le (div_pos hp h0).le, mul_comm]

end SafeAgents
