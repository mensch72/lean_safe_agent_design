import SafeAgents.Power.WholeLowUnit
import Trial.Power.VersionsNoCompensation

/-!
# Long-term power without the axiom against compensation, with a free unit

`VersionsNoCompensation.lean` shows what the axioms for long-term power leave without (L6), if a
power that never changes is its own long-term power. Here this holds only up to a constant, as in
`WholeLowUnit.lean`.

**Result** (`lowAxiomsUnitFree_iff`). The same formula, any real exponent `η`, and one more number
`c` that is added to the present power. For `η ≠ 0` this is the factor `κ = 2^(−ηc)` on the present
powerlessness (`lowRuleAny_unit`). For `η = 0` it is discounted sums of power plus a constant.
-/

namespace SafeAgents

namespace WholeLow

variable {D : Type} [AddCommMonoid D] [PartialOrder D]

/-- **The axioms with a free unit, without (L6)**: (L1) to (L4) and (L5′).

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `R`: the rule

The result is a proposition, the conjunction of the fields. -/
structure LowAxiomsUnitFree (R : MoveRule D) : Prop where
  /-- (L1) without a wait the present power plays no role -/
  noTime : AxiomNoTime R
  /-- (L2) the value does not depend on how a process is cut into moves -/
  cut : AxiomCut R
  /-- (L3) a common shift of the present power and of all later values shifts the value -/
  shift : AxiomShift R
  /-- (L4) strictly increasing in each later value -/
  monoLater : AxiomMonoLater R
  /-- (L4) strictly increasing in the present power, for a positive wait -/
  monoPower : AxiomMonoPower R
  /-- (L5′) a power that never changes is its own long-term power up to a constant -/
  steady : AxiomSteadyUnit R

/-- the list of `WholeLowUnit.lean` is this list with (L6).

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `R`: the rule

The result is the equivalence. -/
theorem lowAxiomsUnit_iff_free (R : MoveRule D) :
    LowAxiomsUnit R ↔ LowAxiomsUnitFree R ∧ AxiomNoComp R :=
  ⟨fun h => ⟨⟨h.noTime, h.cut, h.shift, h.monoLater, h.monoPower, h.steady⟩, h.noComp⟩,
    fun ⟨h, h'⟩ => ⟨h.noTime, h.cut, h.shift, h.monoLater, h.monoPower, h.steady, h'⟩⟩

/-- the free unit is a shift of the present power.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (implicit)
* `R`: the rule

The result: the rule meets the list with (L5′) if and only if, for some constant `c`, the rule that
reads the present power minus `c` meets the list with (L5). -/
theorem lowAxiomsUnitFree_iff_shift (R : MoveRule D) :
    LowAxiomsUnitFree R ↔ ∃ c : ℝ, LowAxiomsFree fun p lam => R (p - c) lam := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h4', c, h5⟩
    refine ⟨c, fun p p' μ hμ => h1 _ _ μ hμ, fun p M hM h => h2 _ M hM h, fun p t lam hlam => ?_,
      fun p => h4 _, fun p p' d x hp hd => h4' _ _ d x (by linarith) hd, fun p d hd => ?_⟩
    · show R (p + t - c) _ = _
      rw [show p + t - c = p - c + t by ring]
      exact h3 (p - c) t lam hlam
    · have e := h5 (p - c) d hd
      rwa [sub_add_cancel] at e
  · rintro ⟨c, h1, h2, h3, h4, h4', h5⟩
    refine ⟨fun p p' μ hμ => ?_, fun p M hM h => ?_, fun p t lam hlam => ?_, fun p => ?_,
      fun p p' d x hp hd => ?_, c, fun p d hd => ?_⟩
    · have e := h1 (p + c) (p' + c) μ hμ
      simp only [valueChance, add_sub_cancel_right] at e
      exact e
    · have e := h2 (p + c) M hM h
      simp only [add_sub_cancel_right] at e
      exact e
    · have e := h3 (p + c) t lam hlam
      simp only [add_sub_cancel_right, show p + c + t - c = p + t by ring] at e
      exact e
    · have e := h4 (p + c)
      simp only [add_sub_cancel_right] at e
      exact e
    · have e := h4' (p + c) (p' + c) d x (by linarith) hd
      simp only [valueSure, add_sub_cancel_right] at e
      exact e
    · have e := h5 (p + c) d hd
      simp only [valueSure, add_sub_cancel_right] at e
      exact e

/-- **Long-term power without the axiom against compensation, with a free unit**: a rule meets (L1)
to (L4) and (L5′) if and only if it is the formula with some real exponent `η`, some discount `a`
and some constant `c` that is added to the present power.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`, `[IsOrderedAddMonoid D]`: the durations
* `R`: the rule

The result is the equivalence. -/
theorem lowAxiomsUnitFree_iff [IsOrderedAddMonoid D] (R : MoveRule D) : LowAxiomsUnitFree R ↔
    ∃ (η c : ℝ) (a : D → ℝ), IsDisc a ∧
      ∀ p lam, IsMoveLaw lam → R p lam = lowRuleAny η a (p + c) lam := by
  rw [lowAxiomsUnitFree_iff_shift]
  constructor
  · rintro ⟨c, h⟩
    obtain ⟨η, a, ha, e⟩ := (lowAxiomsFree_iff _).1 h
    refine ⟨η, c, a, ha, fun p lam hlam => ?_⟩
    rw [← e (p + c) lam hlam, add_sub_cancel_right]
  · rintro ⟨η, c, a, ha, e⟩
    refine ⟨c, (lowAxiomsFree_iff _).2 ⟨η, a, ha, fun p lam hlam => ?_⟩⟩
    rw [e _ lam hlam, sub_add_cancel]

omit [AddCommMonoid D] [PartialOrder D] in
/-- **The constant is the factor of the note** if the exponent is not 0.

* `D`: the durations (implicit)
* `η`: the exponent (implicit)
* `hη`: it is not 0
* `c`: the constant
* `a`: the discount
* `p`: the present power
* `lam`: the law of the move

The result: the formula with `c` added to the present power is the rule of the note with the factor
`κ = 2^(−ηc)`. -/
theorem lowRuleAny_unit {η : ℝ} (hη : η ≠ 0) (c : ℝ) (a : D → ℝ) (p : ℝ) (lam : Meas ℝ (D × ℝ)) :
    lowRuleAny η a (p + c) lam = lowRuleUnit η (lowOf η c) a p lam := by
  rw [lowRuleUnit_eq hη (lowOf_pos η c), levelL_lowOf hη, lowRuleAny, ite_eq_right hη]

end WholeLow

end SafeAgents
