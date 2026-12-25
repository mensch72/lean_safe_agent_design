import Trial.Power.IPPointwiseGen

/-!
# Individual power of a goal set over the reals, as a relation (trial)

Task 3.2 (a) of the plan (Phase B), continued from `Trial/Power/IPPointwiseGen.lean`: "over `ℝ`
through logarithms".

* `listPowSum_map_mono`: the count is monotone in the capabilities, goal by goal.
* `GoalSet.IsIndividualPower`: individual power of a goal set on the scale `lam`, as a relation:
  `i = lam · ld v` for the count `v` of the goal set, where the count is positive.  Where the
  count is `0` the EMPO paper's individual power is `−∞` and the relation has no value.
* Laws: the value is unique; the count is recovered as `2^(κ i)` for `κ · lam = 1`; a change of
  the scale factor multiplies the value (the rescaling of ruling 70 is the factor `1/ζ`); for an
  unweighted listed goal set with a certain goal the value exists and is not negative for
  `lam ≥ 0`.

The definition is for review (plan rule 37).  The note is `notes/phase-b-ip-lp.md`.
-/

namespace SafeAgents

variable {Γ A X : Type}

/-! ### Monotonicity of the count -/

/-- **The count is monotone in the capabilities**: if the capability for every listed goal is
not negative and does not decrease, the power sum does not decrease.

* `Γ`: the goal labels (implicit)
* `K`: the scalars (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `z`: the exponent
* `gl`: the list of the goals (implicit)
* `f`, `f'`: the capabilities before and after (implicit)
* `h0`: `0 ≤ f g` for every listed goal `g`
* `hff`: `f g ≤ f' g` for every listed goal `g`

The result is `listPowSum z (gl.map f) ≤ listPowSum z (gl.map f')`. -/
theorem listPowSum_map_mono {K : Type} [Semiring K] [PartialOrder K] [IsOrderedRing K] (z : ℕ)
    {gl : List Γ} {f f' : Γ → K} (h0 : ∀ g ∈ gl, 0 ≤ f g) (hff : ∀ g ∈ gl, f g ≤ f' g) :
    listPowSum z (gl.map f) ≤ listPowSum z (gl.map f') := by
  induction gl with
  | nil => exact le_rfl
  | cons g gl ih =>
    rw [List.map_cons, List.map_cons, listPowSum_cons, listPowSum_cons]
    exact add_le_add
      (pow_le_pow_left₀ (h0 g (List.mem_cons_self ..)) (hff g (List.mem_cons_self ..)) z)
      (ih (fun g' hg' => h0 g' (List.mem_cons_of_mem _ hg'))
        fun g' hg' => hff g' (List.mem_cons_of_mem _ hg'))

/-! ### Individual power as a relation -/

/-- **Individual power of a goal set on the scale `lam`, as a relation**: `i = lam · ld v`,
where `v` is the count of the goal set for the capabilities `cap` at one state
(`GoalSet.IsPowerCount`) and `v > 0`.  With `lam = 1` it is the EMPO paper's individual power
`ld ∑_g C^ζ` (for an unweighted goal set, `GoalSet.isPowerCount_unweighted`); with `lam = 1/ζ`
it is the rescaled individual power of ruling 70.  The count must be positive: the logarithm of
Mathlib is `0` at `0`, where the paper's value is `−∞`.

* `Γ`, `A`, `X`: the goal labels, the aims and the states (implicit)
* `𝒢`: the goal set
* `lam`: the scale factor
* `z`: the exponent `ζ`, a natural number
* `cap`: the capability for each goal label, at one state
* `i`: the claimed individual power

The result is a proposition. -/
def GoalSet.IsIndividualPower (𝒢 : GoalSet Γ A X ℝ) (lam : ℝ) (z : ℕ) (cap : Γ → ℝ) (i : ℝ) :
    Prop :=
  ∃ v, 𝒢.IsPowerCount z cap v ∧ 0 < v ∧ i = lam * Real.logb 2 v

variable {𝒢 : GoalSet Γ A X ℝ} {lam : ℝ} {z : ℕ} {cap : Γ → ℝ}

/-- Individual power of a goal set is unique.

* `Γ`, `A`, `X`: as in `GoalSet.IsIndividualPower` (implicit)
* `𝒢`: the goal set (implicit)
* `lam`: the scale factor (implicit)
* `z`: the exponent (implicit)
* `cap`: the capabilities (implicit)
* `i`, `i'`: two values (implicit)
* `h`, `h'`: both are individual power of `𝒢` for `cap`

The result is `i = i'`. -/
theorem GoalSet.IsIndividualPower.unique {i i' : ℝ} (h : 𝒢.IsIndividualPower lam z cap i)
    (h' : 𝒢.IsIndividualPower lam z cap i') : i = i' := by
  obtain ⟨v, hv, -, rfl⟩ := h
  obtain ⟨v', hv', -, rfl⟩ := h'
  rw [hv.unique hv']

/-- **The count is recovered from individual power** as a power of two.

* `Γ`, `A`, `X`, `𝒢`, `lam`, `z`, `cap`: as in `GoalSet.IsIndividualPower.unique` (implicit)
* `κ`: the factor that undoes the scale (implicit)
* `i`: individual power (implicit)
* `hκ`: `κ * lam = 1`
* `h`: `i` is individual power of `𝒢` for `cap`

The result is that `2 ^ (κ * i)` is the count of `𝒢` for `cap`. -/
theorem GoalSet.IsIndividualPower.two_rpow {κ i : ℝ} (hκ : κ * lam = 1)
    (h : 𝒢.IsIndividualPower lam z cap i) : 𝒢.IsPowerCount z cap ((2 : ℝ) ^ (κ * i)) := by
  obtain ⟨v, hv, hpos, rfl⟩ := h
  rw [two_rpow_scaledLogb hκ hpos]
  exact hv

/-- **A change of the scale factor multiplies individual power.**

* `Γ`, `A`, `X`, `𝒢`, `lam`, `z`, `cap`: as in `GoalSet.IsIndividualPower.unique` (implicit)
* `i`: individual power on the scale `lam` (implicit)
* `c`: the factor
* `h`: `i` is individual power of `𝒢` for `cap` on the scale `lam`

The result is that `c * i` is individual power on the scale `c * lam`. -/
theorem GoalSet.IsIndividualPower.rescale {i : ℝ} (c : ℝ)
    (h : 𝒢.IsIndividualPower lam z cap i) : 𝒢.IsIndividualPower (c * lam) z cap (c * i) := by
  obtain ⟨v, hv, hpos, rfl⟩ := h
  exact ⟨v, hv, hpos, (mul_assoc c lam _).symm⟩

/-- **Individual power of an unweighted listed goal set with a certain goal** exists: it is
`lam · ld ∑_g C^z`.

* `Γ`, `A`, `X`: as in `GoalSet.IsIndividualPower` (implicit)
* `𝒢`: the goal set
* `h𝒢`: every goal of the carrier has the volume `1`
* `lam`: the scale factor
* `z`: the exponent
* `cap`: the capabilities (implicit)
* `gl`: the list of the goals (implicit)
* `hnd`: `gl` has no repetitions
* `hgl`: the goals of the carrier are exactly the entries of `gl`
* `h0`: the capability for every goal of the carrier is `≥ 0`
* `g₀`: a goal (implicit)
* `hg₀`: `g₀` is in the carrier
* `h1`: the capability for `g₀` is `1`

The result is `IsIndividualPower` with the value `lam * Real.logb 2 (listPowSum z (gl.map cap))`.
-/
theorem GoalSet.isIndividualPower_unweighted (𝒢 : GoalSet Γ A X ℝ) (h𝒢 : 𝒢.Unweighted)
    (lam : ℝ) (z : ℕ) {cap : Γ → ℝ} {gl : List Γ} (hnd : gl.Nodup)
    (hgl : ∀ g, 𝒢.carrier g ↔ g ∈ gl) (h0 : ∀ g, 𝒢.carrier g → 0 ≤ cap g) {g₀ : Γ}
    (hg₀ : 𝒢.carrier g₀) (h1 : cap g₀ = 1) :
    𝒢.IsIndividualPower lam z cap (lam * Real.logb 2 (listPowSum z (gl.map cap))) :=
  have hv := 𝒢.isPowerCount_unweighted h𝒢 z cap hnd hgl
  ⟨_, hv, lt_of_lt_of_le one_pos (GoalSet.one_le_of_isPowerCount h𝒢 hnd hgl h0 hg₀ h1 hv), rfl⟩

/-- **Individual power is not negative where a goal is certain**, for an unweighted listed goal
set, capabilities that are not negative and a scale factor that is not negative: the paper's
`I_h ≥ 0` under coverage (G1).

* `Γ`, `A`, `X`, `𝒢`, `lam`, `z`, `cap`: as in `GoalSet.IsIndividualPower.unique` (implicit)
* `h𝒢`: every goal of the carrier has the volume `1`
* `hlam`: `0 ≤ lam`
* `gl`: the list of the goals (implicit)
* `hnd`: `gl` has no repetitions
* `hgl`: the goals of the carrier are exactly the entries of `gl`
* `h0`: the capability for every goal of the carrier is `≥ 0`
* `g₀`: a goal (implicit)
* `hg₀`: `g₀` is in the carrier
* `h1`: the capability for `g₀` is `1`
* `i`: individual power (implicit)
* `h`: `i` is individual power of `𝒢` for `cap`

The result is `0 ≤ i`. -/
theorem GoalSet.IsIndividualPower.nonneg (h𝒢 : 𝒢.Unweighted) (hlam : 0 ≤ lam) {gl : List Γ}
    (hnd : gl.Nodup) (hgl : ∀ g, 𝒢.carrier g ↔ g ∈ gl) (h0 : ∀ g, 𝒢.carrier g → 0 ≤ cap g)
    {g₀ : Γ} (hg₀ : 𝒢.carrier g₀) (h1 : cap g₀ = 1) {i : ℝ}
    (h : 𝒢.IsIndividualPower lam z cap i) : 0 ≤ i := by
  obtain ⟨v, hv, -, rfl⟩ := h
  exact scaledLogb_nonneg hlam (GoalSet.one_le_of_isPowerCount h𝒢 hnd hgl h0 hg₀ h1 hv)

end SafeAgents
