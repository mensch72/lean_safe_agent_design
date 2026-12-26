import Trial.Rules.SeveralMargin
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Several constraints near the critical level: what excludes what, and two versions (trial)

The axioms are those of `SeveralMargin.lean`: `p` is long-term power, `m` the margin of the present
state above `L_crit`, and the factors of the rule are functions of `m`.

**Three axioms that exclude each other.** `Protects p Δ` with `Δ > 0` (the last of the margin
outweighs `Δ` units of all else), `FinitePenalty p`, and `Stays j` or `AssistStays` do not hold
together (`not_all_three`, `not_all_three_assist`); each two of them do (`each_two`).

* If the last of the margin is protected and the penalty stays finite, all other factors go to 0
  with the margin (`giveWay`): steerability and assistance give way.
* If something else keeps its weight and the last of the margin is protected, the penalty grows at
  least like `1/m` (`penalty_grows`).

**Two versions** (`stay_verdicts`, `yield_verdicts`): `stayFactors`, constant factors and the
penalty `K/m`; `yieldFactors`, a weight `min(1, m/h)` on everything but long-term power, and the
penalty `K/max(m, e)`.

| axiom | `stayFactors` | `yieldFactors` |
|---|---|---|
| `OnlyShares` | holds | fails |
| `Protects Δ` | iff `Δ (α + ∑ β_j) ≤ K` | iff `Δ (α + ∑ β_j) max(1, e/h) ≤ K` |
| `FinitePenalty` | fails | holds |
| `Stays j`, `AssistStays` | hold | fail |

(for positive factors). `stay_iff`: a family whose members meet the axioms of the form has
`OnlyShares p` exactly if its factors of long-term power are inverse to the margin and the others
are constant.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `stayFactors`, `yieldFactors`. The axioms that single out the second version, with equal
thresholds, are in `SeveralOrderForm.lean`.
-/

namespace SafeAgents.Constrained

open Filter Topology

variable {I A : Type}

/-! ### Three axioms that exclude each other -/

/-- each of the other factors is at most their total.

* `I`: the constraints (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hm`: `0 < m`
* `F`, `hF`: the factors, not negative (`F` implicit)
* `p`, `m`: the constraint that stands for long-term power, and the margin (`m` implicit), with
  `hm`: positive

The result is the bound of the factor of assistance, and that of each other factor of a shortfall
and of a surplus. -/
theorem le_others [Fintype I] [DecidableEq I] {F : Factors I} (hF : F.Ok) (p : I)
    {m : ℝ} (hm : 0 < m) :
    F.assist m ≤ F.others p m ∧
      ∀ j, j ≠ p → F.short m j ≤ F.others p m ∧ F.surplus m j ≤ F.others p m := by
  have h0 : ∀ j ∈ Finset.univ.erase p, 0 ≤ max (F.short m j) (F.surplus m j) := fun j _ =>
    (hF.short_nonneg m hm j).trans (le_max_left _ _)
  refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg h0), fun j hj => ?_⟩
  have h1 := Finset.single_le_sum h0 (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  have h2 := hF.assist_nonneg m hm
  exact ⟨((le_max_left _ _).trans h1).trans (le_add_of_nonneg_left h2),
    ((le_max_right _ _).trans h1).trans (le_add_of_nonneg_left h2)⟩

/-- **Protection with a finite penalty: everything else gives way.** If the last of the margin
outweighs `Δ > 0` units of everything else and the penalty is at most `B`, then all other factors
together are at most `m B/Δ`, so they go to 0 with the margin.

* `hF`, `hΔ`, `h`, `hB`: `F.Ok`; `0 < Δ`; `Constrained.Protects p Δ (Constrained.marginRule p t F)`;
  `∀ (m : ℝ), 0 < m → F.short m p ≤ B`
* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `hA`: there are two different actions
* `p`, `t`: the constraint that stands for long-term power, and the targets of the others
* `F`: the factors (implicit), with `hF`: not negative
* `Δ`: the number of units (implicit), with `hΔ`: positive, `h`: the last of the margin outweighs
  them
* `B`: the bound of the penalty (implicit), with `hB`

The result is the bound at every margin, and the limit. -/
theorem giveWay [Fintype I] [DecidableEq I] (hA : ∃ a b : A, a ≠ b) (p : I) (t : I → ℝ)
    {F : Factors I} (hF : F.Ok) {Δ : ℝ} (hΔ : 0 < Δ)
    (h : Protects p Δ (marginRule p t F : ℝ → DataRule (ManyData I) A)) {B : ℝ}
    (hB : ∀ m, 0 < m → F.short m p ≤ B) :
    (∀ m, 0 < m → F.others p m ≤ m * (B / Δ)) ∧ Tendsto (F.others p) (𝓝[>] 0) (𝓝 0) := by
  have h1 : ∀ m, 0 < m → F.others p m ≤ m * (B / Δ) := fun m hm => by
    have h2 := ((protects_iff hA p t hF hΔ.le).1 h m hm).trans
      (mul_le_mul_of_nonneg_left (hB m hm) hm.le)
    rw [← mul_div_assoc, le_div_iff₀ hΔ, mul_comm]
    exact h2
  refine ⟨h1, tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (0 : ℝ))
    (h := fun m => m * (B / Δ)) tendsto_const_nhds ?_ ?_ ?_⟩
  · have h2 : Tendsto (fun m : ℝ => m * (B / Δ)) (𝓝 0) (𝓝 (0 * (B / Δ))) :=
      (continuous_id.mul continuous_const).tendsto 0
    rw [zero_mul] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with m hm
    exact (hF.assist_nonneg m hm).trans (le_others hF p hm).1
  · filter_upwards [self_mem_nhdsWithin] with m hm
    exact h1 m hm

/-- **Protection where something else keeps its weight: the penalty grows at least like `1/m`.**

* `hF`, `hΔ`, `h`, `hβ`: `F.Ok`; `0 ≤ Δ`; `Constrained.Protects p Δ (Constrained.marginRule p t F)`;
  `∀ (m : ℝ), 0 < m → β ≤ F.others p m`
* `hm`: `0 < m`
* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `hA`: there are two different actions
* `p`, `t`: the constraint that stands for long-term power, and the targets of the others
* `F`: the factors (implicit), with `hF`: not negative
* `Δ`: the number of units (implicit), with `hΔ`: not negative, `h`: the last of the margin
  outweighs them
* `β`: a lower bound of all other factors together (implicit), with `hβ`
* `m`: the margin (implicit), with `hm`: positive

The result is the lower bound of the penalty. -/
theorem penalty_grows [Fintype I] [DecidableEq I] (hA : ∃ a b : A, a ≠ b) (p : I) (t : I → ℝ)
    {F : Factors I} (hF : F.Ok) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (h : Protects p Δ (marginRule p t F : ℝ → DataRule (ManyData I) A)) {β : ℝ}
    (hβ : ∀ m, 0 < m → β ≤ F.others p m) {m : ℝ} (hm : 0 < m) : Δ * β / m ≤ F.short m p := by
  rw [div_le_iff₀ hm, mul_comm (F.short m p)]
  exact (mul_le_mul_of_nonneg_left (hβ m hm) hΔ).trans ((protects_iff hA p t hF hΔ).1 h m hm)

/-- protection, a finite penalty and a positive lower bound of all other factors together exclude
each other.

* `I`, `A`: the constraints, the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `h0`, `hβ`: `0 < β`; `∀ (m : ℝ), 0 < m → β ≤ F.others p m`
* `hA`, `p`, `t`, `F`, `hF`, `Δ`, `hΔ`, `h`: as in `giveWay`
* `hf`: the penalty stays finite
* `β`: the lower bound (implicit), with `h0`: positive, `hβ`: it is one

The result is a contradiction. -/
theorem not_all_low [Fintype I] [DecidableEq I] (hA : ∃ a b : A, a ≠ b) (p : I) (t : I → ℝ)
    {F : Factors I} (hF : F.Ok) {Δ : ℝ} (hΔ : 0 < Δ)
    (h : Protects p Δ (marginRule p t F : ℝ → DataRule (ManyData I) A))
    (hf : FinitePenalty p (marginRule p t F : ℝ → DataRule (ManyData I) A)) {β : ℝ} (h0 : 0 < β)
    (hβ : ∀ m, 0 < m → β ≤ F.others p m) : False := by
  obtain ⟨B, hB⟩ := (finitePenalty_iff hA p t F).1 hf
  have h1 := (giveWay hA p t hF hΔ h hB).2
  have h2 : ∀ᶠ m in 𝓝[>] (0 : ℝ), F.others p m < β := h1.eventually (gt_mem_nhds h0)
  obtain ⟨m, h3, hm⟩ := (h2.and self_mem_nhdsWithin).exists
  exact absurd (hβ m hm) (not_le.2 h3)

/-- **Protection of the last of the margin, a finite penalty, and another constraint that keeps its
weight exclude each other.**

* `hF`, `hΔ`, `hj`: `F.Ok`; `0 < Δ`; `j ≠ p`
* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `hA`: there are two different actions
* `p`, `t`: the constraint that stands for long-term power, and the targets of the others
* `F`: the factors (implicit), with `hF`: not negative
* `Δ`: the number of units (implicit), with `hΔ`: positive
* `j`: another constraint (implicit), with `hj`

The result is the negation of the conjunction. -/
theorem not_all_three [Fintype I] [DecidableEq I] (hA : ∃ a b : A, a ≠ b) (p : I) (t : I → ℝ)
    {F : Factors I} (hF : F.Ok) {Δ : ℝ} (hΔ : 0 < Δ) {j : I} (hj : j ≠ p) :
    ¬ (Protects p Δ (marginRule p t F : ℝ → DataRule (ManyData I) A) ∧
      FinitePenalty p (marginRule p t F : ℝ → DataRule (ManyData I) A) ∧
        Stays t j (marginRule p t F : ℝ → DataRule (ManyData I) A)) := by
  rintro ⟨h, hf, hs⟩
  obtain ⟨β, h0, hβ⟩ := (stays_iff hA p t F hj).1 hs
  exact not_all_low hA p t hF hΔ h hf h0 fun m hm =>
    (hβ m hm).trans ((le_others hF p hm).2 j hj).1

/-- **The same with assistance in the place of another constraint.**

* `hF`, `hΔ`: `F.Ok`; `0 < Δ`
* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `hA`: there are two different actions
* `p`, `t`: the constraint that stands for long-term power, and the targets of the others
* `F`: the factors (implicit), with `hF`: not negative
* `Δ`: the number of units (implicit), with `hΔ`: positive

The result is the negation of the conjunction. -/
theorem not_all_three_assist [Fintype I] [DecidableEq I] (hA : ∃ a b : A, a ≠ b) (p : I) (t : I → ℝ)
    {F : Factors I} (hF : F.Ok) {Δ : ℝ} (hΔ : 0 < Δ) :
    ¬ (Protects p Δ (marginRule p t F : ℝ → DataRule (ManyData I) A) ∧
      FinitePenalty p (marginRule p t F : ℝ → DataRule (ManyData I) A) ∧
        AssistStays (marginRule p t F : ℝ → DataRule (ManyData I) A)) := by
  rintro ⟨h, hf, hs⟩
  obtain ⟨β, h0, hβ⟩ := (assistStays_iff hA p t F).1 hs
  exact not_all_low hA p t hF hΔ h hf h0 fun m hm => (hβ m hm).trans (le_others hF p hm).1

/-! ### Two versions -/

/-- **The version in which nothing gives way**: constant factors of assistance and of the other
constraints, and the penalty `K/m` on a shortfall of long-term power.

* `I`, `[DecidableEq I]`: the constraints
* `p`: the constraint that stands for long-term power
* `α`: the factor of assistance
* `K`: the penalty at the margin 1
* `β`: the factors of the other constraints (the value at `p` is not read)

The result is a family of factors, without surplus terms. -/
noncomputable def stayFactors [DecidableEq I] (p : I) (α K : ℝ) (β : I → ℝ) : Factors I where
  assist _ := α
  short m := Function.update β p (K / m)
  surplus _ _ := 0

/-- **The version in which everything but long-term power gives way**: a weight `min(1, m/h)` on
assistance and on the other constraints, and the penalty `K/max(m, e)`, which stays finite.

* `I`, `[DecidableEq I]`: the constraints
* `p`: the constraint that stands for long-term power
* `α`: the factor of assistance from the margin `h` on
* `K`: the penalty times the margin, from the margin `e` on
* `h`: the margin below which the others give way
* `e`: the least margin that the penalty reads
* `β`: the factors of the other constraints from the margin `h` on (the value at `p` is not read)

The result is a family of factors, without surplus terms. -/
noncomputable def yieldFactors [DecidableEq I] (p : I) (α K h e : ℝ) (β : I → ℝ) : Factors I where
  assist m := min 1 (m / h) * α
  short m := Function.update (fun j => min 1 (m / h) * β j) p (K / max m e)
  surplus _ _ := 0

/-- the factors of the first version are not negative.

* `I`: the constraints (implicit)
* `[DecidableEq I]`: equality in `I` can be decided
* `hα`, `hK`, `hβ`: `0 ≤ α`; `0 ≤ K`; `∀ (j : I), 0 ≤ β j`
* `p`: the constraint that stands for long-term power
* `α`, `K`, `β`: the numbers (implicit), with `hα`, `hK`, `hβ`: not negative

The result is the property. -/
theorem stayFactors_ok [DecidableEq I] (p : I) {α K : ℝ} {β : I → ℝ} (hα : 0 ≤ α) (hK : 0 ≤ K)
    (hβ : ∀ j, 0 ≤ β j) : (stayFactors p α K β).Ok where
  assist_nonneg _ _ := hα
  short_nonneg m hm i := by
    show 0 ≤ Function.update β p (K / m) i
    by_cases hi : i = p
    · rw [hi, Function.update_self]
      exact div_nonneg hK hm.le
    · rw [Function.update_of_ne hi]
      exact hβ i
  surplus_nonneg _ _ _ := le_rfl

/-- the factors of the second version are not negative.

* `I`: the constraints (implicit)
* `[DecidableEq I]`: equality in `I` can be decided
* `hα`, `hK`, `hh`, `hβ`: `0 ≤ α`; `0 ≤ K`; `0 < h`; `∀ (j : I), 0 ≤ β j`
* `p`: the constraint that stands for long-term power
* `α`, `K`, `h`, `e`, `β`: the numbers (implicit), with `hα`, `hK`, `hh`, `hβ`: not negative

The result is the property. -/
theorem yieldFactors_ok [DecidableEq I] (p : I) {α K h e : ℝ} {β : I → ℝ} (hα : 0 ≤ α) (hK : 0 ≤ K)
    (hh : 0 < h) (hβ : ∀ j, 0 ≤ β j) : (yieldFactors p α K h e β).Ok where
  assist_nonneg m hm := mul_nonneg (le_min zero_le_one (div_nonneg hm.le hh.le)) hα
  short_nonneg m hm i := by
    show 0 ≤ Function.update (fun j => min 1 (m / h) * β j) p (K / max m e) i
    by_cases hi : i = p
    · rw [hi, Function.update_self]
      exact div_nonneg hK (hm.le.trans (le_max_left _ _))
    · rw [Function.update_of_ne hi]
      exact mul_nonneg (le_min zero_le_one (div_nonneg hm.le hh.le)) (hβ i)
  surplus_nonneg _ _ _ := le_rfl

/-- all other factors of the first version together.

* `I`: the constraints (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hβ`: `∀ (j : I), 0 ≤ β j`
* `p`, `α`, `K`: the constraint that stands for long-term power, and the numbers
* `β`: the factors of the other constraints (implicit), with `hβ`: not negative
* `m`: the margin

The result is the equation. -/
theorem stay_others [Fintype I] [DecidableEq I] (p : I) (α K : ℝ) {β : I → ℝ} (hβ : ∀ j, 0 ≤ β j)
    (m : ℝ) : (stayFactors p α K β).others p m = α + ∑ j ∈ Finset.univ.erase p, β j := by
  refine congrArg (α + ·) (Finset.sum_congr rfl fun j hj => ?_)
  show max (Function.update β p (K / m) j) 0 = β j
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), max_eq_left (hβ j)]

/-- all other factors of the second version together.

* `I`: the constraints (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hh`, `hβ`, `hm`: `0 < h`; `∀ (j : I), 0 ≤ β j`; `0 < m`
* `p`, `α`, `K`, `e`: the constraint that stands for long-term power, and the numbers
* `h`: the margin below which the others give way (implicit), with `hh`: positive
* `β`: the factors of the other constraints (implicit), with `hβ`: not negative
* `m`: the margin (implicit), with `hm`: positive

The result is the equation. -/
theorem yield_others [Fintype I] [DecidableEq I] (p : I) (α K : ℝ) {h : ℝ} (hh : 0 < h) (e : ℝ)
    {β : I → ℝ} (hβ : ∀ j, 0 ≤ β j) {m : ℝ} (hm : 0 < m) : (yieldFactors p α K h e β).others p m =
      min 1 (m / h) * (α + ∑ j ∈ Finset.univ.erase p, β j) := by
  rw [mul_add, Finset.mul_sum]
  refine congrArg (min 1 (m / h) * α + ·) (Finset.sum_congr rfl fun j hj => ?_)
  show max (Function.update (fun j => min 1 (m / h) * β j) p (K / max m e) j) 0 = _
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  exact max_eq_left (mul_nonneg (le_min zero_le_one (div_nonneg hm.le hh.le)) (hβ j))

/-- **The verdicts on the version in which nothing gives way.**

* `hα`, `hK`, `hβ`: `0 ≤ α`; `0 ≤ K`; `∀ (j : I), 0 ≤ β j`
* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `hA`: there are two different actions
* `p`, `t`: the constraint that stands for long-term power, and the targets of the others
* `α`, `K`, `β`: the numbers of the version (implicit), with `hα`, `hK`, `hβ`: not negative

The result is: only shares count; the last of the margin outweighs `Δ` units exactly if
`Δ (α + ∑ β_j) ≤ K`; the penalty is not finite if `K > 0`; every other constraint and assistance
keep their weight if their factors are positive. -/
theorem stay_verdicts [Fintype I] [DecidableEq I] (hA : ∃ a b : A, a ≠ b) (p : I) (t : I → ℝ)
    {α K : ℝ} {β : I → ℝ} (hα : 0 ≤ α) (hK : 0 ≤ K) (hβ : ∀ j, 0 ≤ β j) :
    OnlyShares p (marginRule p t (stayFactors p α K β) : ℝ → DataRule (ManyData I) A) ∧
    (∀ Δ, 0 ≤ Δ →
      (Protects p Δ (marginRule p t (stayFactors p α K β) : ℝ → DataRule (ManyData I) A) ↔
      Δ * (α + ∑ j ∈ Finset.univ.erase p, β j) ≤ K)) ∧
    (0 < K → ¬ FinitePenalty p
      (marginRule p t (stayFactors p α K β) : ℝ → DataRule (ManyData I) A)) ∧
    (∀ j, j ≠ p → 0 < β j →
      Stays t j (marginRule p t (stayFactors p α K β) : ℝ → DataRule (ManyData I) A)) ∧
    (0 < α → AssistStays (marginRule p t (stayFactors p α K β) : ℝ → DataRule (ManyData I) A)) := by
  refine ⟨(onlyShares_iff hA p t _).2 fun m _ => ⟨rfl, ?_, ?_⟩, fun Δ hΔ => ?_, fun h H => ?_,
    fun j hj h => ?_, fun h => ?_⟩
  · show Function.update β p (K / m) = Function.update (Function.update β p (K / 1)) p
      (Function.update β p (K / 1) p / m)
    rw [Function.update_self, Function.update_idem, div_one]
  · show (fun _ : I => (0 : ℝ)) = Function.update (fun _ => 0) p (0 / m)
    rw [zero_div]
    exact (Function.update_eq_self p (fun _ : I => (0 : ℝ))).symm
  · rw [protects_iff hA p t (stayFactors_ok p hα hK hβ) hΔ]
    have e : ∀ m : ℝ, 0 < m → m * (stayFactors p α K β).short m p = K := fun m hm => by
      show m * Function.update β p (K / m) p = K
      rw [Function.update_self, mul_div_cancel₀ _ hm.ne']
    constructor
    · intro H
      have h1 := H 1 one_pos
      rwa [e 1 one_pos, stay_others p α K hβ] at h1
    · intro H m hm
      rwa [e m hm, stay_others p α K hβ]
  · obtain ⟨B, hB⟩ := (finitePenalty_iff hA p t _).1 H
    have hB' : 0 < |B| + 1 := by positivity
    have h1 := hB (K / (|B| + 1)) (div_pos h hB')
    have h2 : Function.update β p (K / (K / (|B| + 1))) p ≤ B := h1
    rw [Function.update_self, div_div_cancel₀ h.ne'] at h2
    linarith [le_abs_self B]
  · refine (stays_iff hA p t _ hj).2 ⟨β j, h, fun m _ => ?_⟩
    show β j ≤ Function.update β p (K / m) j
    rw [Function.update_of_ne hj]
  · exact (assistStays_iff hA p t _).2 ⟨α, h, fun _ _ => le_rfl⟩

/-- the least share that the second version keeps: a bound for its protection.

* `he`, `hm`: `0 < e`; `0 < m`
* `h`, `e`: the two margins of the version (implicit), with `he`: the second is positive
* `m`: the margin (implicit), with `hm`: positive

The result is `min(1, m/h) max(m, e) ≤ m max(1, e/h)`. -/
theorem yield_bound {h e m : ℝ} (he : 0 < e) (hm : 0 < m) :
    min 1 (m / h) * max m e ≤ m * max 1 (e / h) := by
  rcases le_total e m with h1 | h1
  · rw [max_eq_left h1, mul_comm]
    exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (le_max_left _ _)) hm.le
  · rw [max_eq_right h1]
    calc min 1 (m / h) * e ≤ m / h * e := mul_le_mul_of_nonneg_right (min_le_right _ _) he.le
      _ = m * (e / h) := by ring
      _ ≤ m * max 1 (e / h) := mul_le_mul_of_nonneg_left (le_max_right _ _) hm.le

/-- **The verdicts on the version in which everything but long-term power gives way.**

* `hα`, `hK`, `hβ`, `hh`: `0 ≤ α`; `0 ≤ K`; `∀ (j : I), 0 ≤ β j`; `0 < h`
* `he`: `0 < e`
* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `hA`: there are two different actions
* `p`, `t`: the constraint that stands for long-term power, and the targets of the others
* `α`, `K`, `h`, `e`, `β`: the numbers of the version (implicit), with `hα`, `hK`, `hβ`: not
  negative, `hh`, `he`: positive

The result is: not only shares count, if `K > 0`; the last of the margin outweighs `Δ` units exactly
if `Δ (α + ∑ β_j) max(1, e/h) ≤ K`; the penalty stays finite; no other constraint and not assistance
keep their weight. -/
theorem yield_verdicts [Fintype I] [DecidableEq I] (hA : ∃ a b : A, a ≠ b) (p : I) (t : I → ℝ)
    {α K h e : ℝ} {β : I → ℝ} (hα : 0 ≤ α) (hK : 0 ≤ K) (hβ : ∀ j, 0 ≤ β j) (hh : 0 < h)
    (he : 0 < e) :
    (0 < K → ¬ OnlyShares p
      (marginRule p t (yieldFactors p α K h e β) : ℝ → DataRule (ManyData I) A)) ∧
    (∀ Δ, 0 ≤ Δ →
      (Protects p Δ (marginRule p t (yieldFactors p α K h e β) : ℝ → DataRule (ManyData I) A) ↔
        Δ * (α + ∑ j ∈ Finset.univ.erase p, β j) * max 1 (e / h) ≤ K)) ∧
    FinitePenalty p (marginRule p t (yieldFactors p α K h e β) : ℝ → DataRule (ManyData I) A) ∧
    (∀ j, j ≠ p →
      ¬ Stays t j (marginRule p t (yieldFactors p α K h e β) : ℝ → DataRule (ManyData I) A)) ∧
    ¬ AssistStays (marginRule p t (yieldFactors p α K h e β) : ℝ → DataRule (ManyData I) A) := by
  have hs : ∀ m, (yieldFactors p α K h e β).short m p = K / max m e := fun m => by
    show Function.update (fun j => min 1 (m / h) * β j) p (K / max m e) p = _
    rw [Function.update_self]
  have hT : 0 ≤ α + ∑ j ∈ Finset.univ.erase p, β j :=
    add_nonneg hα (Finset.sum_nonneg fun j _ => hβ j)
  -- a number that is at least a positive one at all margins cannot go down to 0 with the margin
  have low : ∀ (x β₀ : ℝ), 0 < β₀ → ¬ ∀ m, 0 < m → β₀ ≤ min 1 (m / h) * x := fun x β₀ h0 H => by
    have hx : 0 < |x| + 1 := by positivity
    have hm : 0 < β₀ * h / (2 * (|x| + 1)) := by positivity
    have h1 := H _ hm
    have h2 : min 1 (β₀ * h / (2 * (|x| + 1)) / h) * x ≤ β₀ * h / (2 * (|x| + 1)) / h * (|x| + 1) :=
      (mul_le_mul_of_nonneg_left ((le_abs_self x).trans (by linarith))
        (le_min zero_le_one (by positivity))).trans
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hx.le)
    have h3 : β₀ * h / (2 * (|x| + 1)) / h * (|x| + 1) = β₀ / 2 := by field_simp
    linarith
  refine ⟨fun h0 H => ?_, fun Δ hΔ => ?_, (finitePenalty_iff hA p t _).2 ⟨K / e, fun m hm => ?_⟩,
    fun j hj H => ?_, fun H => ?_⟩
  · have hM : 0 < max 1 e := one_pos.trans_le (le_max_left _ _)
    have hm : 0 < e / (2 * max 1 e) := by positivity
    have h1 := congrFun ((onlyShares_iff hA p t _).1 H _ hm).2.1 p
    rw [Function.update_self, hs, hs, div_div] at h1
    have hx : 0 < max (e / (2 * max 1 e)) e := he.trans_le (le_max_right _ _)
    rw [div_eq_div_iff hx.ne' (mul_pos hM hm).ne'] at h1
    have h2 := mul_left_cancel₀ h0.ne' h1
    have h3 : max 1 e * (e / (2 * max 1 e)) = e / 2 := by field_simp
    rw [h3] at h2
    linarith [le_max_right (e / (2 * max 1 e)) e]
  · rw [protects_iff hA p t (yieldFactors_ok p hα hK hh hβ) hΔ]
    constructor
    · intro H
      have h1 := H h hh
      rw [yield_others p α K hh e hβ hh, hs, div_self hh.ne', min_self, one_mul, ← mul_div_assoc,
        le_div_iff₀ (hh.trans_le (le_max_left _ _))] at h1
      have h2 : max h e = h * max 1 (e / h) := by
        rw [mul_max_of_nonneg _ _ hh.le, mul_one, mul_div_cancel₀ _ hh.ne']
      rw [h2] at h1
      have h3 : h * (Δ * (α + ∑ j ∈ Finset.univ.erase p, β j) * max 1 (e / h)) ≤ h * K := by
        linarith
      exact le_of_mul_le_mul_left h3 hh
    · intro H m hm
      have hM : 0 < max m e := hm.trans_le (le_max_left _ _)
      rw [yield_others p α K hh e hβ hm, hs, ← mul_div_assoc, le_div_iff₀ hM]
      calc Δ * (min 1 (m / h) * (α + ∑ j ∈ Finset.univ.erase p, β j)) * max m e
          = Δ * (α + ∑ j ∈ Finset.univ.erase p, β j) * (min 1 (m / h) * max m e) := by ring
        _ ≤ Δ * (α + ∑ j ∈ Finset.univ.erase p, β j) * (m * max 1 (e / h)) :=
            mul_le_mul_of_nonneg_left (yield_bound he hm) (mul_nonneg hΔ hT)
        _ = m * (Δ * (α + ∑ j ∈ Finset.univ.erase p, β j) * max 1 (e / h)) := by ring
        _ ≤ m * K := mul_le_mul_of_nonneg_left H hm.le
  · rw [hs]
    exact div_le_div_of_nonneg_left hK he (le_max_right _ _)
  · obtain ⟨β₀, h0, H⟩ := (stays_iff hA p t _ hj).1 H
    refine low (β j) β₀ h0 fun m hm => ?_
    have h1 : β₀ ≤ Function.update (fun j => min 1 (m / h) * β j) p (K / max m e) j := H m hm
    rwa [Function.update_of_ne hj] at h1
  · obtain ⟨β₀, h0, H⟩ := (assistStays_iff hA p t _).1 H
    exact low α β₀ h0 H

/-- **Each two of the three axioms can hold together**, for every number `Δ` of units.

* `hΔ`: `0 ≤ Δ`
* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `hA`: there are two different actions
* `p`, `t`: the constraint that stands for long-term power, and the targets of the others
* `Δ`: the number of units (implicit), with `hΔ`: not negative

The result is three choices of the factors: protection where every other constraint and assistance
keep their weight; protection with a finite penalty and a positive factor of assistance at every
margin; and a finite penalty where every constraint and assistance keep their weight. -/
theorem each_two [Fintype I] [DecidableEq I] (hA : ∃ a b : A, a ≠ b) (p : I) (t : I → ℝ) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) :
    (∃ F : Factors I, F.Ok ∧ Protects p Δ (marginRule p t F : ℝ → DataRule (ManyData I) A) ∧
      (∀ j, j ≠ p → Stays t j (marginRule p t F : ℝ → DataRule (ManyData I) A)) ∧
        AssistStays (marginRule p t F : ℝ → DataRule (ManyData I) A)) ∧
    (∃ F : Factors I, F.Ok ∧ Protects p Δ (marginRule p t F : ℝ → DataRule (ManyData I) A) ∧
      FinitePenalty p (marginRule p t F : ℝ → DataRule (ManyData I) A) ∧
        ∀ m, 0 < m → 0 < F.assist m) ∧
    ∃ F : Factors I, F.Ok ∧ FinitePenalty p (marginRule p t F : ℝ → DataRule (ManyData I) A) ∧
      (∀ j, j ≠ p → Stays t j (marginRule p t F : ℝ → DataRule (ManyData I) A)) ∧
        AssistStays (marginRule p t F : ℝ → DataRule (ManyData I) A) := by
  have hK : 0 ≤ Δ * (1 + ∑ j ∈ Finset.univ.erase p, (fun _ : I => (1 : ℝ)) j) :=
    mul_nonneg hΔ (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => zero_le_one))
  have h1 : ∀ _ : I, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  refine ⟨⟨_, stayFactors_ok p zero_le_one hK h1, ?_⟩, ⟨yieldFactors p 1 _ 1 1 fun _ => 1,
      yieldFactors_ok p zero_le_one hK one_pos h1, ?_⟩,
    ⟨fun _ => 1, fun _ _ => 1, fun _ _ => 0⟩,
    ⟨fun _ _ => zero_le_one, fun _ _ _ => zero_le_one, fun _ _ _ => le_rfl⟩,
    (finitePenalty_iff hA p t _).2 ⟨1, fun _ _ => le_rfl⟩,
    fun j hj => (stays_iff hA p t _ hj).2 ⟨1, one_pos, fun _ _ => le_rfl⟩,
    (assistStays_iff hA p t _).2 ⟨1, one_pos, fun _ _ => le_rfl⟩⟩
  · obtain ⟨-, h2, -, h3, h4⟩ := stay_verdicts (A := A) hA p t zero_le_one hK h1
    exact ⟨(h2 Δ hΔ).2 le_rfl, fun j hj => h3 j hj one_pos, h4 one_pos⟩
  · obtain ⟨-, h2, h3, -⟩ := yield_verdicts (A := A) hA p t (h := 1) (e := 1) zero_le_one hK h1
      one_pos one_pos
    refine ⟨(h2 Δ hΔ).2 (by rw [div_one, max_self, mul_one]), h3, fun m hm => ?_⟩
    show 0 < min 1 (m / 1) * 1
    rw [mul_one, div_one]
    exact lt_min one_pos hm

/-! ### Rules that are given by axioms -/

/-- **A family whose members meet the axioms of the form is given by factors.**

* `hR`: `∀ (m : ℝ), 0 < m → DataRule.IsRuleOn Set.univ (R m)`
* `h`: `∀ (m : ℝ), 0 < m → ∀ (X : Constrained.SeveralAxiom I), Constrained.SeveralAxiom.Holds
  (Constrained.aimAt p t m) (R m) X`
* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `hA`: there are three different actions
* `p`, `t`: the constraint that stands for long-term power, and the targets of the others
* `R`: the rule at each margin (implicit), with `hR`: at positive margins it obeys the laws of a
  rule, `h`: and meets the axioms

The result is factors that give the same probabilities at every positive margin. -/
theorem exists_factors [Fintype I] [DecidableEq I] (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (p : I)
    (t : I → ℝ) {R : ℝ → DataRule (ManyData I) A} (hR : ∀ m, 0 < m → (R m).IsRuleOn Set.univ)
    (h : ∀ m, 0 < m → ∀ X : SeveralAxiom I, X.Holds (aimAt p t m) (R m)) :
    ∃ F : Factors I, F.Ok ∧ ∀ m, 0 < m → SameOn Set.univ (R m) (marginRule p t F m) := by
  have h1 : ∀ m : ℝ, ∃ (α : ℝ) (b c : I → ℝ), 0 < m → 0 ≤ α ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, 0 ≤ c i) ∧
      SameOn Set.univ (R m) (severalRule (aimAt p t m) α b c) := fun m => by
    by_cases hm : 0 < m
    · obtain ⟨α, b, c, h2⟩ := severalForm_of_axioms hA (hR m hm) (h m hm)
      exact ⟨α, b, c, fun _ => h2⟩
    · exact ⟨0, 0, 0, fun h => absurd h hm⟩
  choose α b c h2 using h1
  exact ⟨⟨α, b, c⟩,
    ⟨fun m hm => (h2 m hm).1, fun m hm => (h2 m hm).2.1, fun m hm => (h2 m hm).2.2.1⟩,
    fun m hm => (h2 m hm).2.2.2⟩

/-- **The version with the penalty `K/m`, characterised.** A family whose members meet the axioms of
the form has the property that only shares of the margin count exactly if its factors of long-term
power are inverse to the margin and all other factors are constant.

* `hR`: `∀ (m : ℝ), 0 < m → DataRule.IsRuleOn Set.univ (R m)`
* `h`: `∀ (m : ℝ), 0 < m → ∀ (X : Constrained.SeveralAxiom I), Constrained.SeveralAxiom.Holds
  (Constrained.aimAt p t m) (R m) X`
* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `hA`: there are three different actions
* `p`, `t`: the constraint that stands for long-term power, and the targets of the others
* `R`: the rule at each margin (implicit), with `hR`: at positive margins it obeys the laws of a
  rule, `h`: and meets the axioms

The result is the equivalence; `b p` and `c p` are the factors of long-term power at the margin 1.
-/
theorem stay_iff [Fintype I] [DecidableEq I] (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (p : I)
    (t : I → ℝ) {R : ℝ → DataRule (ManyData I) A} (hR : ∀ m, 0 < m → (R m).IsRuleOn Set.univ)
    (h : ∀ m, 0 < m → ∀ X : SeveralAxiom I, X.Holds (aimAt p t m) (R m)) :
    OnlyShares p R ↔ ∃ (α : ℝ) (b c : I → ℝ), 0 ≤ α ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, 0 ≤ c i) ∧
      ∀ m, 0 < m → SameOn Set.univ (R m) (severalRule (aimAt p t m) α
        (Function.update b p (b p / m)) (Function.update c p (c p / m))) := by
  have hA2 : ∃ a b : A, a ≠ b := let ⟨a, b, _, h, _⟩ := hA; ⟨a, b, h⟩
  -- the axiom reads only the probabilities at positive margins
  have congr : ∀ F : Factors I, (∀ m, 0 < m → SameOn Set.univ (R m) (marginRule p t F m)) →
      (OnlyShares p R ↔ OnlyShares p (marginRule p t F : ℝ → DataRule (ManyData I) A)) :=
    fun F hF => by
    have e : ∀ m s : ℝ, 0 < m → 0 < s → ∀ l x, IsMenu Set.univ l x → ∀ a ∈ l,
        actProb (R (s * m)) l (fun a => scaleAt p s (x a)) a =
          actProb (marginRule p t F (s * m)) l (fun a => scaleAt p s (x a)) a :=
      fun m s hm hs l x hl a ha => hF _ (mul_pos hs hm) l _
        ⟨hl.ne_nil, hl.nodup, fun _ _ => Set.mem_univ _⟩ a ha
    exact ⟨fun H m s hm hs l x hl a ha => (e m s hm hs l x hl a ha).symm.trans
        ((H m s hm hs l x hl a ha).trans (hF m hm l x hl a ha)),
      fun H m s hm hs l x hl a ha => (e m s hm hs l x hl a ha).trans
        ((H m s hm hs l x hl a ha).trans (hF m hm l x hl a ha).symm)⟩
  constructor
  · intro H
    obtain ⟨F, hF, hs⟩ := exists_factors hA p t hR h
    have h1 := (onlyShares_iff hA2 p t F).1 ((congr F hs).1 H)
    refine ⟨F.assist 1, F.short 1, F.surplus 1, hF.assist_nonneg 1 one_pos,
      hF.short_nonneg 1 one_pos, hF.surplus_nonneg 1 one_pos, fun m hm => ?_⟩
    obtain ⟨g1, g2, g3⟩ := h1 m hm
    rw [← g1, ← g2, ← g3]
    exact hs m hm
  · rintro ⟨α, b, c, -, -, -, hs⟩
    refine (congr ⟨fun _ => α, fun m => Function.update b p (b p / m),
      fun m => Function.update c p (c p / m)⟩ hs).2 ((onlyShares_iff hA2 p t _).2 fun m _ => ?_)
    have e : ∀ f : I → ℝ, Function.update f p (f p / m) = Function.update
        (Function.update f p (f p / 1)) p (Function.update f p (f p / 1) p / m) := fun f => by
      rw [Function.update_self, Function.update_idem, div_one]
    exact ⟨rfl, e b, e c⟩

end SafeAgents.Constrained
