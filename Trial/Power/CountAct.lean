import SafeAgents.Power.Axioms.CountAct

/-!
# Trial: Which weight of an action does its split into copies force?

Step G6 of `notes/phase-a-g-semimarkov.md`, Section 5.6, on the kernel of one contribution: a
goal "the action of volume `v`, then the state of mass `p`", aimed at with the discounted
probability `q`, contributes `W v p · q^ζ`. The definitions are meanings for review (plan rule
37); every theorem is proved.

* **The split of an action** (`AxiomG6ActSplit θ ζ W`): an action of volume `v₁ + v₂` is split
  into copies of volumes `v₁`, `v₂` with the same consequences, and the copy `i` is reached with
  the probability `q (vᵢ/(v₁ + v₂))^θ`. At `θ = 1` the human aiming at the goal does not tell the
  copies apart and the tie rule of ruling 64 chooses by volume; this is (W2) in the volume
  (`actSplit_one_iff`). At `θ = 0` the human can aim at a copy.
* **The exponent of the weight** (`actSplit_iff`): a weight that is not negative meets the split
  with `θ` exactly if `W v = c v^(1 − θζ)` on `(0, 1]`, `c ≥ 0`. So the exponent is `1 − ζ` with
  the volumes of ruling 64 (`actSplit_form` at `θ = 1`) and 1 if copies can be aimed at; the
  family the splitting axioms allow is `1 − θζ`.
* **The kernel** (`actKernel`, `actKernel_forced`): the split at `θ = 1` in the volume, (W2) in
  the mass and the normalisation at the unit volume and `p₀` force the kernel
  `(v p / p₀)^(1 − ζ) q^ζ` of the note of the candidate metric; at the unit volume it is the
  kernel of G2 (`actKernel_unit`).

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- **The split of an action, with the share exponent `θ`** (step G6): the contribution of a
goal through an action of volume `v₁ + v₂`, aimed at with probability `q`, is the sum of the
contributions through two copies of volumes `v₁` and `v₂`, the copy `i` reached with probability
`q (vᵢ/(v₁ + v₂))^θ`. Why this form: at `θ = 1` the copies are chosen by volume (the tie rule of
ruling 64), at `θ = 0` each copy can be aimed at; the readings stand side by side.

* `θ`: the share exponent
* `ζ`: the exponent of the contributions
* `W`: the weight, a function of the volume

The result is that proposition. -/
def AxiomG6ActSplit (θ ζ : ℝ) (W : ℝ → ℝ) : Prop :=
  ∀ v₁ v₂ q : ℝ, 0 < v₁ → 0 < v₂ → v₁ + v₂ ≤ 1 → 0 < q → q ≤ 1 →
    W (v₁ + v₂) * q ^ ζ =
      W v₁ * (q * (v₁ / (v₁ + v₂)) ^ θ) ^ ζ + W v₂ * (q * (v₂ / (v₁ + v₂)) ^ θ) ^ ζ

/-- **The kernel with weights on actions and states** (D-a in the note of the candidate
metric): `(v p / p₀)^(1 − ζ) q^ζ`.

* `ζ`: the exponent
* `p₀`: the precision
* `v`: the volume of the action
* `p`: the mass of the state
* `q`: the discounted aim probability

The result is a real. -/
noncomputable def actKernel (ζ p₀ v p q : ℝ) : ℝ := (v * p / p₀) ^ (1 - ζ) * q ^ ζ

/-- **At `θ = 1` the split of an action is (W2), binary reading, in the volume**.

* `ζ`: the exponent
* `W`: the weight

The result is the equivalence. -/
theorem actSplit_one_iff (ζ : ℝ) (W : ℝ → ℝ) : AxiomG6ActSplit 1 ζ W ↔ AxiomW2Binary ζ W := by
  simp only [AxiomG6ActSplit, AxiomW2Binary, Real.rpow_one, mul_div_assoc]

/-- the contribution of a copy: `(q (x/s)^θ)^ζ = q^ζ x^(θζ) / s^(θζ)` for positive `q`, `x`, `s`.

* `θ`, `ζ`: the exponents
* `q`, `x`, `s`: the probability, the volume of the copy and the volume of the action (implicit)
* `hq`, `hx`, `hs`: they are positive

The result is the equation. -/
theorem copy_rpow (θ ζ : ℝ) {q x s : ℝ} (hq : 0 < q) (hx : 0 < x) (hs : 0 < s) :
    (q * (x / s) ^ θ) ^ ζ = q ^ ζ * x ^ (θ * ζ) / s ^ (θ * ζ) := by
  rw [Real.mul_rpow hq.le (Real.rpow_nonneg (div_pos hx hs).le θ), ← Real.rpow_mul
    (div_pos hx hs).le, Real.div_rpow hx.le hs.le, mul_div_assoc]

/-- **The exponent of the weight of an action**: a weight that is not negative on `(0, 1]` meets
the split with the share exponent `θ` exactly if `W v = c v^(1 − θζ)` there, with `c ≥ 0`.

* `θ`: the share exponent
* `ζ`: the exponent of the contributions
* `W`: the weight

The result is the equivalence. -/
theorem actSplit_iff (θ ζ : ℝ) (W : ℝ → ℝ) :
    ((∀ v, 0 < v → v ≤ 1 → 0 ≤ W v) ∧ AxiomG6ActSplit θ ζ W) ↔
      ∃ c, 0 ≤ c ∧ ∀ v, 0 < v → v ≤ 1 → W v = c * v ^ (1 - θ * ζ) := by
  constructor
  · rintro ⟨hnn, h⟩
    have hH : WeightAdditive (fun v => W v * v ^ (θ * ζ)) := by
      intro a b ha hb hab
      have hs : 0 < a + b := add_pos ha hb
      have hk : 0 < (a + b) ^ (θ * ζ) := Real.rpow_pos_of_pos hs _
      have := h a b 1 ha hb hab one_pos le_rfl
      rw [copy_rpow θ ζ one_pos ha hs, copy_rpow θ ζ one_pos hb hs] at this
      simp only [Real.one_rpow, mul_one, one_mul] at this
      simp only [this]
      field_simp
    have hHnn : ∀ v, 0 < v → v ≤ 1 → 0 ≤ W v * v ^ (θ * ζ) := fun v hv hv1 =>
      mul_nonneg (hnn v hv hv1) (Real.rpow_nonneg hv.le _)
    refine ⟨W 1, hnn 1 one_pos le_rfl, fun v hv hv1 => ?_⟩
    have hl := weightAdditive_linear hH hHnn v hv hv1
    simp only [Real.one_rpow, mul_one] at hl
    have hk : 0 < v ^ (θ * ζ) := Real.rpow_pos_of_pos hv _
    rw [Real.rpow_sub hv, Real.rpow_one, mul_div_assoc', eq_div_iff hk.ne', hl, mul_comm]
  · rintro ⟨c, hc, hW⟩
    refine ⟨fun v hv hv1 => ?_, fun v₁ v₂ q h₁ h₂ hs hq _ => ?_⟩
    · rw [hW v hv hv1]
      exact mul_nonneg hc (Real.rpow_nonneg hv.le _)
    · have hs0 : 0 < v₁ + v₂ := add_pos h₁ h₂
      rw [hW _ hs0 hs, hW v₁ h₁ (by linarith), hW v₂ h₂ (by linarith), copy_rpow θ ζ hq h₁ hs0,
        copy_rpow θ ζ hq h₂ hs0, Real.rpow_sub hs0, Real.rpow_sub h₁, Real.rpow_sub h₂]
      simp only [Real.rpow_one]
      have k0 := (Real.rpow_pos_of_pos hs0 (θ * ζ)).ne'
      have k1 := (Real.rpow_pos_of_pos h₁ (θ * ζ)).ne'
      have k2 := (Real.rpow_pos_of_pos h₂ (θ * ζ)).ne'
      field_simp

/-- **The weight of an action, normalised**: with `W 1 = 1`, a weight that is not negative and
meets the split with the share exponent `θ` is `v^(1 − θζ)`; at `θ = 1` (the volumes of ruling
64) the exponent is `1 − ζ`, at `θ = 0` it is 1.

* `θ`, `ζ`: the exponents (implicit)
* `W`: the weight (implicit)
* `hnn`: `W` is not negative on `(0, 1]`
* `h`: the split
* `hW1`: `W 1 = 1`
* `v`: the volume, with `hv`, `hv1`: `0 < v ≤ 1`
* `hv`, `hv1`: the volume `v` is in `(0, 1]`

The result is `W v = v ^ (1 − θ * ζ)`. -/
theorem actSplit_form {θ ζ : ℝ} {W : ℝ → ℝ} (hnn : ∀ v, 0 < v → v ≤ 1 → 0 ≤ W v)
    (h : AxiomG6ActSplit θ ζ W) (hW1 : W 1 = 1) (v : ℝ) (hv : 0 < v) (hv1 : v ≤ 1) :
    W v = v ^ (1 - θ * ζ) := by
  obtain ⟨c, -, hc⟩ := (actSplit_iff θ ζ W).1 ⟨hnn, h⟩
  have h1 := hc 1 one_pos le_rfl
  rw [hW1, Real.one_rpow, mul_one] at h1
  rw [hc v hv hv1, ← h1, one_mul]

/-- **The splitting axioms force the kernel of the note** (step G6): a weight of the volume and
the mass that is not negative on `(0, 1]²`, is 1 at the unit volume and the precision, meets
the split of an action with the volumes of ruling 64 (`θ = 1`) at every mass and (W2) in the
mass at the unit volume, has the kernel `W v p · q^ζ = (v p / p₀)^(1 − ζ) q^ζ`.

* `ζ`, `p₀`: the exponent and the precision (implicit)
* `W`: the weight (implicit)
* `h0`, `h1`: `0 < p₀ ≤ 1`
* `hnn`: `W` is not negative on `(0, 1]²`
* `hW1`: `W 1 p₀ = 1`
* `hA`: the split of an action at `θ = 1`, at every mass
* `hS`: (W2) in the mass at the unit volume
* `v`, `p`, `q`: the volume, the mass and the probability; `hv`, `hv1`, `hp`, `hp1`: `v`, `p`
  in `(0, 1]`
* `hv`, `hv1`, `hp`, `hp1`: the volume `v` and the mass `p` are in `(0, 1]`

The result is `W v p * q ^ ζ = actKernel ζ p₀ v p q`. -/
theorem actKernel_forced {ζ p₀ : ℝ} {W : ℝ → ℝ → ℝ} (h0 : 0 < p₀) (h1 : p₀ ≤ 1)
    (hnn : ∀ v p, 0 < v → v ≤ 1 → 0 < p → p ≤ 1 → 0 ≤ W v p) (hW1 : W 1 p₀ = 1)
    (hA : ∀ p, 0 < p → p ≤ 1 → AxiomG6ActSplit 1 ζ (fun v => W v p)) (hS : AxiomW2 ζ (W 1))
    (v p q : ℝ) (hv : 0 < v) (hv1 : v ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1) :
    W v p * q ^ ζ = actKernel ζ p₀ v p q := by
  rw [actKernel, weightTheorem_two ζ p₀ W h0 h1 hnn hW1
    (fun p hp hp1 => (axiomW2_iff_binary ζ _).2 ((actSplit_one_iff ζ _).1 (hA p hp hp1))) hS
    v p hv hv1 hp hp1]

/-- **Compatibility of G6**: at the unit volume the kernel is that of G2,
`(p / p₀)^(1 − ζ) q^ζ`.

* `ζ`, `p₀`, `p`, `q`: the exponent, the precision, the mass and the probability

The result is the equation. -/
theorem actKernel_unit (ζ p₀ p q : ℝ) :
    actKernel ζ p₀ 1 p q = (p / p₀) ^ (1 - ζ) * q ^ ζ := by
  rw [actKernel, one_mul]

end SafeAgents
