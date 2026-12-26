import SafeAgents.Power.IPPointwise

/-!
# Individual power on models in rounds is not negative where every state lies in a goal

Task 3.2 (a) of the plan (Phase B), continued from `SafeAgents/Power/IPPointwise.lean`.  The laws of
the power sum of a list are read here for the count `RoundGACObject.powerCount` of a model of
the Round domain, and for an individual power object `I` that is the scaled logarithm of the
paper's sum with a natural exponent (the instance of `IPPaperForm` at one state):

* under coverage (G1), with capabilities that are not negative and equal `1` at the states of
  the goal, the count is at least `1` (`RoundGACObject.one_le_powerCount`); with capabilities in
  `[0, 1]` it is at most the number of goals (`RoundGACObject.powerCount_le_length`);
* `I = lam · ld` of the count (`ipPointwise_eq_scaledLogb`), hence `I ≥ 0` for `lam ≥ 0`
  (`ipPointwise_nonneg`), and the count is recovered as `2^(κ I)` for `κ · lam = 1`
  (`ipPointwise_two_rpow`).

The plan asks for (G1) as a hypothesis "where results need `I_h ≥ 0` or `∑_g C^ζ > 0`"; it
enters here through `RoundModel.WF.coverage`.  The note is `notes/phase-b-ip-lp.md`.
-/

namespace SafeAgents

variable {K : Type} {n : ℕ} {St Ar Ah Γ : Type}

/-! ### The count -/

namespace RoundGACObject

variable [Semiring K] [PartialOrder K] [IsOrderedRing K]

/-- The count of capabilities that are not negative is not negative.

* `K`: the scalars (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions and the goal labels of the model (implicit)
* `C`: goal-attainment capability
* `z`: the exponent
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `s`: the state
* `hC0`: the capability of `h` for every listed goal is `≥ 0` at `s`

The result is `0 ≤ C.powerCount z M πr h s`. -/
theorem powerCount_nonneg (C : RoundGACObject K) (z : ℕ) (M : RoundModel n St Ar Ah Γ K)
    (πr : St → FinDist K Ar) (h : Fin n) (s : St)
    (hC0 : ∀ g ∈ M.goals h, 0 ≤ C.val M πr h g s) : 0 ≤ C.powerCount z M πr h s := by
  rw [C.powerCount_eq_listPowSum]
  refine listPowSum_nonneg z fun x hx => ?_
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
  exact hC0 g hg

/-- **Under coverage (G1) the count is at least one.**  The state lies in a listed goal of the
human; the capability for that goal is `1` there.

* `K`: the scalars (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `powerCount_nonneg` (implicit)
* `C`: goal-attainment capability
* `z`: the exponent
* `M`: the model (implicit)
* `hM`: `M` satisfies the laws of the Round domain, among them coverage (G1)
* `πr`: the robot's policy
* `h`: the human
* `s`: the state
* `hC0`: the capability of `h` for every listed goal is `≥ 0` at `s`
* `hC1`: the capability of `h` for every listed goal that contains `s` is `1` at `s`

The result is `1 ≤ C.powerCount z M πr h s`. -/
theorem one_le_powerCount (C : RoundGACObject K) (z : ℕ) {M : RoundModel n St Ar Ah Γ K}
    (hM : M.WF) (πr : St → FinDist K Ar) (h : Fin n) (s : St)
    (hC0 : ∀ g ∈ M.goals h, 0 ≤ C.val M πr h g s)
    (hC1 : ∀ g ∈ M.goals h, M.target g s = true → C.val M πr h g s = 1) :
    1 ≤ C.powerCount z M πr h s := by
  obtain ⟨g, hg, hgs⟩ := hM.coverage h s
  rw [C.powerCount_eq_listPowSum]
  refine one_le_listPowSum z (fun x hx => ?_) (List.mem_map.2 ⟨g, hg, hC1 g hg hgs⟩)
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hx
  exact hC0 g' hg'

/-- **The count is at most the number of listed goals**, for capabilities in `[0, 1]`.

* `K`: the scalars (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `powerCount_nonneg` (implicit)
* `C`: goal-attainment capability
* `z`: the exponent
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `s`: the state
* `hC0`: the capability of `h` for every listed goal is `≥ 0` at `s`
* `hC1`: the capability of `h` for every listed goal is `≤ 1` at `s`

The result is `C.powerCount z M πr h s ≤ (M.goals h).length`. -/
theorem powerCount_le_length (C : RoundGACObject K) (z : ℕ) (M : RoundModel n St Ar Ah Γ K)
    (πr : St → FinDist K Ar) (h : Fin n) (s : St)
    (hC0 : ∀ g ∈ M.goals h, 0 ≤ C.val M πr h g s)
    (hC1 : ∀ g ∈ M.goals h, C.val M πr h g s ≤ 1) :
    C.powerCount z M πr h s ≤ ((M.goals h).length : K) := by
  have hl := listPowSum_le_length z (xs := (M.goals h).map fun g => C.val M πr h g s)
    (fun x hx => by obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx; exact hC0 g hg)
    (fun x hx => by obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx; exact hC1 g hg)
  rw [List.length_map] at hl
  rw [C.powerCount_eq_listPowSum]
  exact hl

end RoundGACObject

/-! ### Individual power as the scaled logarithm of the count -/

section Real

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {lam : ℝ} {z : ℕ}
  {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar} {h : Fin n} {s : St}

/-- **Individual power is the scaled logarithm of the count**: if `I` at `(M, πr, h, s)` has the
paper's form with the scale factor `lam` and the natural exponent `z` (the equation of
`IPPaperForm`), it is `lam · ld` of the count of the exact layer.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions and the goal labels of the model (implicit)
* `C`: goal-attainment capability (implicit)
* `I`: individual power (implicit)
* `lam`: the scale factor (implicit)
* `z`: the exponent (implicit)
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `h`: the human (implicit)
* `s`: the state (implicit)
* `hI`: `I = lam · ld ∑_g C^ζ` at `(M, πr, h, s)` with the real exponent `ζ = (z : ℝ)`

The result is `I.val M πr h s = lam * Real.logb 2 (C.powerCount z M πr h s)`. -/
theorem ipPointwise_eq_scaledLogb
    (hI : I.val M πr h s = lam * Real.logb 2
      (((M.goals h).map fun g => C.val M πr h g s ^ (z : ℝ)).sum)) :
    I.val M πr h s = lam * Real.logb 2 (C.powerCount z M πr h s) := by
  rw [hI, C.rpow_sum_eq_powerCount]

/-- **Individual power is not negative under coverage (G1)**, for a scale factor that is not
negative.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `C`, `I`, `lam`, `z`, `M`, `πr`, `h`, `s`: as in
  `ipPointwise_eq_scaledLogb` (implicit)
* `hM`: `M` satisfies the laws of the Round domain, among them coverage (G1)
* `hlam`: `0 ≤ lam`
* `hI`: `I = lam · ld ∑_g C^ζ` at `(M, πr, h, s)` with `ζ = (z : ℝ)`
* `hC0`: the capability of `h` for every listed goal is `≥ 0` at `s`
* `hC1`: the capability of `h` for every listed goal that contains `s` is `1` at `s`

The result is `0 ≤ I.val M πr h s`. -/
theorem ipPointwise_nonneg (hM : M.WF) (hlam : 0 ≤ lam)
    (hI : I.val M πr h s = lam * Real.logb 2
      (((M.goals h).map fun g => C.val M πr h g s ^ (z : ℝ)).sum))
    (hC0 : ∀ g ∈ M.goals h, 0 ≤ C.val M πr h g s)
    (hC1 : ∀ g ∈ M.goals h, M.target g s = true → C.val M πr h g s = 1) :
    0 ≤ I.val M πr h s := by
  rw [ipPointwise_eq_scaledLogb hI]
  exact scaledLogb_nonneg hlam (C.one_le_powerCount z hM πr h s hC0 hC1)

/-- **The count is recovered from individual power** under coverage (G1): `2^(κ I) = ∑_g C^z`
for `κ · lam = 1`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `C`, `I`, `lam`, `z`, `M`, `πr`, `h`, `s`: as in
  `ipPointwise_eq_scaledLogb` (implicit)
* `κ`: the factor that undoes the scale (implicit)
* `hM`: `M` satisfies the laws of the Round domain, among them coverage (G1)
* `hκ`: `κ * lam = 1`
* `hI`: `I = lam · ld ∑_g C^ζ` at `(M, πr, h, s)` with `ζ = (z : ℝ)`
* `hC0`: the capability of `h` for every listed goal is `≥ 0` at `s`
* `hC1`: the capability of `h` for every listed goal that contains `s` is `1` at `s`

The result is `2 ^ (κ * I.val M πr h s) = C.powerCount z M πr h s`. -/
theorem ipPointwise_two_rpow {κ : ℝ} (hM : M.WF) (hκ : κ * lam = 1)
    (hI : I.val M πr h s = lam * Real.logb 2
      (((M.goals h).map fun g => C.val M πr h g s ^ (z : ℝ)).sum))
    (hC0 : ∀ g ∈ M.goals h, 0 ≤ C.val M πr h g s)
    (hC1 : ∀ g ∈ M.goals h, M.target g s = true → C.val M πr h g s = 1) :
    (2 : ℝ) ^ (κ * I.val M πr h s) = C.powerCount z M πr h s := by
  rw [ipPointwise_eq_scaledLogb hI]
  exact two_rpow_scaledLogb hκ
    (lt_of_lt_of_le one_pos (C.one_le_powerCount z hM πr h s hC0 hC1))

end Real

end SafeAgents
