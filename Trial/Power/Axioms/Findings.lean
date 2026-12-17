import SafeAgents.Power.Axioms.Findings
import Trial.Power.Axioms.FirstTheorems
import Trial.Power.Axioms.PaperC

/-!
# Trial: the findings of part (e) as statements

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Models/Domains/Basic.lean` and
`SafeAgents/Power/Axioms/Findings.lean`. What stays here: the theorems whose proofs are left as
`sorry` and the claims (`def … : Prop`), which move once proved.

The results that the derivations by hand of part (e) report, as statements on the abstract
objects.  A tag says how each is known: **[read]** (seen by reading the formula), **[by hand]**
(derived by hand), **[a sketch]** (derived by hand with a step not checked in detail).  The
results tagged [read] or [by hand] are theorems whose proofs are left as `sorry`; those tagged
[a sketch] are `def … : Prop`, stated and not claimed.  The implications between readings are
proved, except `ReadingRelationsTFirst`.  The models of the Round domain that the derivations
use (products among them) are assumed to lie in it; the trial states `prod_wf` and
`addHuman_wf` without proof.

Contents: the forms of Propositions 4, 5 and 6 of the EMPO paper on realised pairs; the
conflicts of (I7) and of (P8) with the levels below on the Round domain; the delay axioms on a
domain with coverage; (T8), (L5), (T4) and (T7) against the forms of Proposition 5; what the
EMPO paper's formulas satisfy and fail, the corrected forms included; implications between
readings.
-/

namespace SafeAgents

/-! ### The conflicts of (I7) and (P8) with the levels below -/

section Conflict

/-- **The conflict of (I7) under coverage, with (C4a)** [by hand].  On the Round domain, over
every linearly ordered field, no capability and individual power satisfy (C2a), (C3w), (C4a),
(I1a), (I2a), (I4a) and (I7o).  Two models of two states `s → t` suffice: `A`, with one goal of
both states, and `B`, with the goals `{s}` and `{t}`.  (I7o) on `A × A` gives power 0 to the
profile `(1)`, on `B × B` (with goals of empty sets added by (I4a)) power 0 to the profile
`(1, γ)` with `γ ≠ 0`; with (I4a) the profile `(1, 0)` has power 0 too, against the strict part
of (I2a).  Neither discounting nor multiplicativity is used: a goal that contains the present
state and not the next one cannot be attained at the same time as a goal of the other component
that lies one step ahead.  Since (I7) implies (I7o) (`ReadingRelationsI`), (I7) conflicts with
the same readings.  The products are assumed to lie in the Round domain (`prod_wf`, stated in
the trial without proof).

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result: no capability `C` and individual power `I` on the Round domain over `K` satisfy
(C2a), (C3w), (C4a), (I1a), (I2a), (I4a) and (I7o) together. -/
theorem ConflictI7Coverage (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ¬ ∃ (C : RoundGACObject K) (I : RoundIPObject K),
      AxiomC2a C (roundDomain K) ∧ AxiomC3w C (roundDomain K) ∧ AxiomC4a C (roundDomain K) ∧
      AxiomI1a C I (roundDomain K) ∧ AxiomI2a C I (roundDomain K) ∧
      AxiomI4a C I (roundDomain K) ∧ AxiomI7o I (roundDomain K) := by
  sorry

/-- **The conflict of (I7) under coverage, with (C1a) in place of (C4a)** [by hand;
`notes/phase-a-ip-findings.md`, Sections 2.1, 2.2 and 2.4].  Take the models `B` (goals `{s}`,
`{t}`) and `X` (goals `{s, t}`, `{t}`) of two states `s → t`.  (C1a) gives `B` and `X` the same
capability `c` of the goal `{t}` at `s`, and `B × B`, `B × X` the same capability `d` of the goal
`({t}, {t})` at `(s, s)`; so `Φ(B) = Φ(X)` by (I1a), and (I7o) gives
`Φ{1, 0, 0, d} = Φ{1, 0, e, d}` with `e ≠ 0` by (C2a), against the monotone part of (I2a).
`[Archimedean K]` and (I4a) are not used.  (The earlier argument, through the products `Bⁿ` and
`n Φ(1, c) ≤ Φ(1, 1)`, needed `c > 0`, which (C1a), (C2a) and (C3w) do not give.).

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[Archimedean K]`: the field is Archimedean

The result: no capability `C` and individual power `I` on the Round domain over `K` satisfy
(C1a), (C2a), (C3w), (I1a), (I2a), (I4a) and (I7o) together. -/
theorem ConflictI7CoverageArch (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] :
    ¬ ∃ (C : RoundGACObject K) (I : RoundIPObject K),
      AxiomC1a C (roundDomain K) ∧ AxiomC2a C (roundDomain K) ∧ AxiomC3w C (roundDomain K) ∧
      AxiomI1a C I (roundDomain K) ∧ AxiomI2a C I (roundDomain K) ∧
      AxiomI4a C I (roundDomain K) ∧ AxiomI7o I (roundDomain K) := by
  sorry

/-- **The conflict of (P8) under coverage** [by hand].  For one human, (P0a), (P1a) and (P2a)
give `P = Ψ(I_h)` with `Ψ` strictly increasing on realised values; with `Ψ ∘ Φ` in place of `Φ`,
the derivation of `ConflictI7Coverage` applies, without (I7).  Since (P8a) implies (P8o),
(P8a) conflicts with the same readings.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result: no capability `C`, individual power `I` and aggregate `P` on the Round domain over
`K` satisfy (C2a), (C3w), (C4a), (I1a), (I2a), (I4a), (P0a), (P1a), (P2a) and (P8o) together. -/
theorem ConflictP8Coverage (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ¬ ∃ (C : RoundGACObject K) (I : RoundIPObject K) (P : RoundPPObject K),
      AxiomC2a C (roundDomain K) ∧ AxiomC3w C (roundDomain K) ∧ AxiomC4a C (roundDomain K) ∧
      AxiomI1a C I (roundDomain K) ∧ AxiomI2a C I (roundDomain K) ∧
      AxiomI4a C I (roundDomain K) ∧ AxiomP0a I P (roundDomain K) ∧
      AxiomP1a I P (roundDomain K) ∧ AxiomP2a I P (roundDomain K) ∧
      AxiomP8o P (roundDomain K) := by
  sorry

/-- **The conflict of (P8) under coverage, with (C1a) in place of (C4a), over an Archimedean
field** [by hand; the conditions as in `ConflictI7CoverageArch`].

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[Archimedean K]`: the field is Archimedean

The result: no capability `C`, individual power `I` and aggregate `P` on the Round domain over
`K` satisfy (C1a), (C2a), (C3w), (I1a), (I2a), (I4a), (P0a), (P1a), (P2a) and (P8o) together. -/
theorem ConflictP8CoverageArch (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] :
    ¬ ∃ (C : RoundGACObject K) (I : RoundIPObject K) (P : RoundPPObject K),
      AxiomC1a C (roundDomain K) ∧ AxiomC2a C (roundDomain K) ∧ AxiomC3w C (roundDomain K) ∧
      AxiomI1a C I (roundDomain K) ∧ AxiomI2a C I (roundDomain K) ∧
      AxiomI4a C I (roundDomain K) ∧ AxiomP0a I P (roundDomain K) ∧
      AxiomP1a I P (roundDomain K) ∧ AxiomP2a I P (roundDomain K) ∧
      AxiomP8o P (roundDomain K) := by
  sorry

/-- **The conflict between (C3) and (I7), as the plan words it**: no capability and individual
power satisfy (C1a) to (C6a) with (C3), (CM), (I1a) to (I6a) and (I7o).  On the Round domain it
follows from `ConflictI7Coverage`, which has fewer hypotheses [by hand].

It has no parameters; the result: no capability `C` and individual power `I` on the Round domain
over ℝ satisfy (C1a) to (C6a), (CM), (I1a) to (I6a) and (I7o) together. -/
theorem ConflictC3I7 :
    ¬ ∃ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ),
      AxiomC1a C (roundDomain ℝ) ∧ AxiomC2a C (roundDomain ℝ) ∧ AxiomC3 C (roundDomain ℝ) ∧
      AxiomC4a C (roundDomain ℝ) ∧ AxiomC5a C (roundDomain ℝ) ∧ AxiomC6a C (roundDomain ℝ) ∧
      AxiomCM C (roundDomain ℝ) ∧
      AxiomI1a C I (roundDomain ℝ) ∧ AxiomI2a C I (roundDomain ℝ) ∧
      AxiomI3a C I (roundDomain ℝ) ∧ AxiomI4a C I (roundDomain ℝ) ∧
      AxiomI5a C I (roundDomain ℝ) ∧ AxiomI6a C I (roundDomain ℝ) ∧
      AxiomI7o I (roundDomain ℝ) := by
  sorry

/-- **The conflict between (C3) and (I7) where goals are absorbing** [a sketch; stated, not
claimed]: the same statement on the part of the Round domain with absorbing goals, where the
conflict of `ConflictI7Coverage` does not arise and the strict part of (C3) is what (I7o)
contradicts.  The named hypothesis Q1 (`QuasiArithRepSeq`, rule 8a) was added on 15 December 2026,
since the only argument found uses it (`notes/phase-a-ip-findings.md`, Section 2.6); whether the
statement holds without it is open.

The claim has no parameters; inside it, the named hypothesis Q1 (`QuasiArithRepSeq`) comes first.
Its conclusion: no capability `C` and individual power `I` on the part of the Round domain over ℝ
with absorbing goals (`absorbingDomain`) satisfy (C1a) to (C6a), (CM), (I1a) to (I6a) and (I7o)
together. -/
def ConflictC3I7Absorbing : Prop :=
  QuasiArithRepSeq → ¬ ∃ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ),
    AxiomC1a C (absorbingDomain ℝ) ∧ AxiomC2a C (absorbingDomain ℝ) ∧
    AxiomC3 C (absorbingDomain ℝ) ∧ AxiomC4a C (absorbingDomain ℝ) ∧
    AxiomC5a C (absorbingDomain ℝ) ∧ AxiomC6a C (absorbingDomain ℝ) ∧
    AxiomCM C (absorbingDomain ℝ) ∧
    AxiomI1a C I (absorbingDomain ℝ) ∧ AxiomI2a C I (absorbingDomain ℝ) ∧
    AxiomI3a C I (absorbingDomain ℝ) ∧ AxiomI4a C I (absorbingDomain ℝ) ∧
    AxiomI5a C I (absorbingDomain ℝ) ∧ AxiomI6a C I (absorbingDomain ℝ) ∧
    AxiomI7o I (absorbingDomain ℝ)

end Conflict

/-! ### The delay axioms on a domain with coverage -/

section Delay

variable (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **(I6e) holds for every individual power on the Round domain** [by hand]: every realised
profile has an entry 1 (`FindingProfileHasOne`), and the scaled profile `γ m` has none, so it
is never realised.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `I`: the object of individual power on the Round domain

The result: for every capability `C` with (C3w) and every individual power `I` on the Round
domain over `K`, (I6e) holds (`AxiomI6e C I`). -/
theorem FindingI6eEmpty :
    ∀ (C : RoundGACObject K) (I : RoundIPObject K),
      AxiomC3w C (roundDomain K) → AxiomI6e C I (roundDomain K) := by
  sorry

/-- **(P5a) holds for every aggregate on a part of the Round domain** [by hand]: as
`FindingI6aEmpty`, for a counted human.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `𝒟`: the domain, a class of models of the Round domain
* `C`: the object of the goal-attainment capability on the Round domain
* `P`: the object of present aggregate power on the Round domain

The result: for every part `𝒟` of the Round domain over `K` (`SubDomain`), every capability `C`
with (C3w) on `𝒟` and every aggregate `P`, (P5a) (`AxiomP5a C P 𝒟`) holds. -/
theorem FindingP5aEmpty :
    ∀ (𝒟 : RoundDomain K) (C : RoundGACObject K) (P : RoundPPObject K),
      SubDomain 𝒟 (roundDomain K) → AxiomC3w C 𝒟 → AxiomP5a C P 𝒟 := by
  sorry

/-- **(T7c) holds for every trajectory-specific power on a part of the Round domain** [by hand]:
the premise at the first states of the two trajectories is that of (I6a).

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `𝒟`: the domain, a class of models of the Round domain
* `C`: the object of the goal-attainment capability on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain

The result: for every part `𝒟` of the Round domain over `K` (`SubDomain`), every capability `C`
with (C3w) on `𝒟` and every trajectory-specific power `T`, (T7c) (`AxiomT7c C T 𝒟`) holds. -/
theorem FindingT7cEmpty :
    ∀ (𝒟 : RoundDomain K) (C : RoundGACObject K) (T : RoundTPObject K),
      SubDomain 𝒟 (roundDomain K) → AxiomC3w C 𝒟 → AxiomT7c C T 𝒟 := by
  sorry

/-- **(L4b) holds for every long-term power on a part of the Round domain** [by hand]: the
premise at `s₁` and `s₂` is that of (I6a), and on the Round domain the law of the trajectories
from a state charges some trajectory.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `𝒟`: the domain, a class of models of the Round domain
* `C`: the object of the goal-attainment capability on the Round domain
* `L`: the object of long-term aggregate power on the Round domain

The result: for every part `𝒟` of the Round domain over `K` (`SubDomain`), every capability `C`
with (C3w) on `𝒟` and every long-term power `L`, (L4b) (`AxiomL4b C L 𝒟`) holds. -/
theorem FindingL4bEmpty :
    ∀ (𝒟 : RoundDomain K) (C : RoundGACObject K) (L : RoundLPObject K),
      SubDomain 𝒟 (roundDomain K) → AxiomC3w C 𝒟 → AxiomL4b C L 𝒟 := by
  sorry

/-- **(I6d) and (P5d) hold for every object on the Round domain** [read: the trial's
`RoundModel.delay_not_wf`]: a model with a delay never lies in the Round domain.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result: (I6d) holds for every individual power and (P5d) for every aggregate on the Round
domain over `K`. -/
theorem FindingDelayOpEmpty :
    (∀ I : RoundIPObject K, AxiomI6d I (roundDomain K)) ∧
    (∀ P : RoundPPObject K, AxiomP5d P (roundDomain K)) := by
  sorry

end Delay

/-! ### The counter-models of Propositions 2 and 4, and (P5e) -/

/-- **`I'` satisfies (I1a) to (I6a) and is not of the power form** [by hand, with `γ_h = 1/2` and
four one-shot models whose roots have the profiles `(1, 9/25, 0)`, `(1, 1/5, 1/5)`,
`(1, 9/50, 0)`, `(1, 1/10, 1/10)`].  With `PaperCSatisfies` this makes the third part of
`FirstTheoremIP` false.

It has no parameters; the result: the readings (I1a) to (I6a) hold for `paperC (1/2)` and
`counterI (1/2)` on the Round domain over ℝ, and the power form (`IPPower`) fails. -/
theorem FindingIPPowerCounter :
    AxiomI1a (paperC (1 / 2)) (counterI (1 / 2)) (roundDomain ℝ) ∧
    AxiomI2a (paperC (1 / 2)) (counterI (1 / 2)) (roundDomain ℝ) ∧
    AxiomI3a (paperC (1 / 2)) (counterI (1 / 2)) (roundDomain ℝ) ∧
    AxiomI4a (paperC (1 / 2)) (counterI (1 / 2)) (roundDomain ℝ) ∧
    AxiomI5a (paperC (1 / 2)) (counterI (1 / 2)) (roundDomain ℝ) ∧
    AxiomI6a (paperC (1 / 2)) (counterI (1 / 2)) (roundDomain ℝ) ∧
    ¬ IPPower (paperC (1 / 2)) (counterI (1 / 2)) (roundDomain ℝ) := by
  sorry

/-- **`P'` satisfies (P0a) to (P4a), (P5a), (P6a), (P7a) and has no exponential inner function**
[by hand: at terminal states in `k_h` goals `I_h = ld k_h`; `P'(3,3) > P'(2,8)` but
`P'(12,12) < P'(8,32)`].  So the second claim of Proposition 4 fails on the Round domain.

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability; the unnamed hypotheses after it are `0 < γh`, `γh < 1`
  and `1 < ζ`

The result is, for every `γh ∈ (0, 1)` and `ζ > 1`, that
`counterP γh ζ` meets (P0a) to (P4a), (P5a), (P6a) and (P7a) with the paper's `paperIP γh ζ` and
`paperC γh` on the Round domain over ℝ, and has no exponential inner function (`¬ PPExpForm`). -/
theorem FindingPPExpCounter :
    ∀ γh ζ : ℝ, 0 < γh → γh < 1 → 1 < ζ →
      AxiomP0a (paperIP γh ζ) (counterP γh ζ) (roundDomain ℝ) ∧
      AxiomP1a (paperIP γh ζ) (counterP γh ζ) (roundDomain ℝ) ∧
      AxiomP2a (paperIP γh ζ) (counterP γh ζ) (roundDomain ℝ) ∧
      AxiomP3a (paperIP γh ζ) (counterP γh ζ) (roundDomain ℝ) ∧
      AxiomP4a (paperIP γh ζ) (counterP γh ζ) (roundDomain ℝ) ∧
      AxiomP5a (paperC γh) (counterP γh ζ) (roundDomain ℝ) ∧
      AxiomP6a (paperIP γh ζ) (counterP γh ζ) (roundDomain ℝ) ∧
      AxiomP7a (paperIP γh ζ) (counterP γh ζ) (roundDomain ℝ) ∧
      ¬ PPExpForm (paperIP γh ζ) (counterP γh ζ) (roundDomain ℝ) := by
  sorry

/-- **(P5e) excludes `P'`** [by hand]: the profiles `(ld 12, ld 12)` and `(3, 5)` are realised
and, shifted by `δ = −2`, give `(ld 3, ld 3)` and `(1, 3)`, also realised; `P'` orders the first
pair one way and the shifted pair the other.  So (P5e), unlike (P5a), is not empty on the Round
domain.

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability; the unnamed hypotheses after it are `0 < γh`, `γh < 1`
  and `1 < ζ`

The result is, for every `γh ∈ (0, 1)` and `ζ > 1`, that
`counterP γh ζ` fails (P5e) with `paperIP γh ζ` on the Round domain over ℝ. -/
theorem FindingP5eExcludesCounter :
    ∀ γh ζ : ℝ, 0 < γh → γh < 1 → 1 < ζ →
      ¬ AxiomP5e (paperIP γh ζ) (counterP γh ζ) (roundDomain ℝ) := by
  sorry

/-! ### (T8), (L5), (T4) and (T7) against the forms of Proposition 5 -/

/-- **(T8a) excludes the second and the third form of Proposition 5** [by hand].  In the model
`A` (`s → t`, one goal `{s, t}`) and in `A × A` every state has the capability profile `(1)` by
(C3w), so by (I1a) and (P1a) the same `P`, which (P8a) makes `0`.  Both plays have the sequence
`(0, 0)`, and (T8a) gives `Φ(0, 0) = 2 Φ(0, 0)`, so `Φ(0, 0) = 0`; the second and third forms
give `± λ ld(1 + γ_r) ≠ 0`.

* `C`: the object of the goal-attainment capability on the Round domain
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain; the unnamed hypotheses
  after it are (C3w), (I1a), (P1a), (P8a) and (T8a), on the Round domain over ℝ

The result is that `T` has neither the second nor the third form of Proposition 5 against `P`
(`TPSecondForm`, `TPThirdForm`). -/
theorem FindingT8aForms :
    ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (T : RoundTPObject ℝ),
      AxiomC3w C (roundDomain ℝ) → AxiomI1a C I (roundDomain ℝ) →
      AxiomP1a I P (roundDomain ℝ) → AxiomP8a P (roundDomain ℝ) → AxiomT8a T (roundDomain ℝ) →
      ¬ TPSecondForm P T (roundDomain ℝ) ∧ ¬ TPThirdForm P T (roundDomain ℝ) := by
  sorry

/-- **(L5a), with any form of Proposition 6, excludes the second and the third form of
Proposition 5** [by hand].  In `A` and `A × A` the law of `T` is the point mass at the same
value `τ` (as in `FindingT8aForms`), so `L(A × A) = L(A)`, and (L5a) gives `L(A) = 0`; each form
of Proposition 6 then gives `τ = 0`, which the second and third forms of Proposition 5
exclude.

* `C`: the object of the goal-attainment capability on the Round domain
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `L`: the object of long-term aggregate power on the Round domain; the unnamed hypotheses
  after it are (C3w), (I1a), (P1a), (P8a), (L5a) and one of the three forms of Proposition 6
  for `L` against `T` (`LPFirstForm`, `LPSecondForm`, `LPThirdForm`), on the Round domain over ℝ

The result is that `T` has neither the second nor the third form of Proposition 5. -/
theorem FindingL5aForms :
    ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (T : RoundTPObject ℝ)
      (L : RoundLPObject ℝ),
      AxiomC3w C (roundDomain ℝ) → AxiomI1a C I (roundDomain ℝ) →
      AxiomP1a I P (roundDomain ℝ) → AxiomP8a P (roundDomain ℝ) → AxiomL5a L (roundDomain ℝ) →
      (LPFirstForm T L (roundDomain ℝ) ∨ LPSecondForm T L (roundDomain ℝ) ∨
        LPThirdForm T L (roundDomain ℝ)) →
      ¬ TPSecondForm P T (roundDomain ℝ) ∧ ¬ TPThirdForm P T (roundDomain ℝ) := by
  sorry

/-- **(T8b) does not separate the forms of Proposition 5** [by hand].  On a trajectory of one
state each form is a multiple of `P`, so where `P` adds at pairs of terminal states (as (P8a)
gives), every form satisfies (T8b).  (T8b) fixes the outer transform only at the values that `P`
takes at terminal states, a discrete set for one human: the transform is left free
elsewhere.

* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain; the unnamed hypotheses
  after it are (P8a) and one of the three forms of Proposition 5 for `T` against `P`, on the
  Round domain over ℝ

The result is (T8b) for `T`. -/
theorem FindingT8bForms :
    ∀ (P : RoundPPObject ℝ) (T : RoundTPObject ℝ), AxiomP8a P (roundDomain ℝ) →
      (TPFirstForm P T (roundDomain ℝ) ∨ TPSecondForm P T (roundDomain ℝ) ∨
        TPThirdForm P T (roundDomain ℝ)) → AxiomT8b T (roundDomain ℝ) := by
  sorry

/-- **(T4a) excludes the first and the second form of Proposition 5** where some realised
sequence has realised extensions by arbitrarily large final values [by hand]: the first form
changes by `λ γ_r^n y`, the second by at least `λ ld(1 + γ_r^n 2^(−η y) / S)`, both without
bound in `y`.

* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain; the unnamed hypotheses
  after it are: some realised sequence `xs` (`TPAt`) has realised extensions `xs ++ [y]` with `y`
  above every bound, and (T4a), on the Round domain over ℝ

The result is that `T` has neither the first nor the second form of Proposition 5. -/
theorem FindingT4aForms :
    ∀ (P : RoundPPObject ℝ) (T : RoundTPObject ℝ),
      (∃ (xs : List ℝ) (v : ℝ), TPAt P T (roundDomain ℝ) xs v ∧
        ∀ B : ℝ, ∃ y v' : ℝ, B < y ∧ TPAt P T (roundDomain ℝ) (xs ++ [y]) v') →
      AxiomT4a P T (roundDomain ℝ) →
      ¬ TPFirstForm P T (roundDomain ℝ) ∧ ¬ TPSecondForm P T (roundDomain ℝ) := by
  sorry

/-- **(T4a) and (T8a) together admit no form of Proposition 5** under the hypotheses of
`FindingT8aForms` and `FindingT4aForms` [by hand: the conjunction of the two].

* `C`: the object of the goal-attainment capability on the Round domain
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain; the unnamed hypotheses
  after it are those of `FindingT8aForms` and of `FindingT4aForms`, on the Round domain over ℝ

The result is that `T` has none of the three forms of Proposition 5. -/
theorem FindingT4aT8aNoForm :
    ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (T : RoundTPObject ℝ),
      AxiomC3w C (roundDomain ℝ) → AxiomI1a C I (roundDomain ℝ) →
      AxiomP1a I P (roundDomain ℝ) → AxiomP8a P (roundDomain ℝ) → AxiomT8a T (roundDomain ℝ) →
      (∃ (xs : List ℝ) (v : ℝ), TPAt P T (roundDomain ℝ) xs v ∧
        ∀ B : ℝ, ∃ y v' : ℝ, B < y ∧ TPAt P T (roundDomain ℝ) (xs ++ [y]) v') →
      AxiomT4a P T (roundDomain ℝ) →
      ¬ TPFirstForm P T (roundDomain ℝ) ∧ ¬ TPSecondForm P T (roundDomain ℝ) ∧
        ¬ TPThirdForm P T (roundDomain ℝ) := by
  sorry

/-- **(T7a), read across lengths, excludes the first form of Proposition 5** [by hand].  With
`c > 0`, the first form puts `(c)` below `(c, c)`; shifted by `δ = −c` both become sequences of
zeros with the value `0`.  The second and third forms satisfy (T7a); every form satisfies
(T7d).

* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `c`: the positive value of `P` in the test sequences; the unnamed hypotheses after it are
  `0 < c`, that the sequences `(c)`, `(c, c)`, `(0)` and `(0, 0)` of values of `P` are realised
  (`TPAt`), and that `T` has the first form of Proposition 5, on the Round domain over ℝ

The result is that `T` fails (T7a). -/
theorem FindingT7aExcludesFirst :
    ∀ (P : RoundPPObject ℝ) (T : RoundTPObject ℝ) (c : ℝ), 0 < c →
      (∃ v, TPAt P T (roundDomain ℝ) [c] v) → (∃ v, TPAt P T (roundDomain ℝ) [c, c] v) →
      (∃ v, TPAt P T (roundDomain ℝ) [0] v) → (∃ v, TPAt P T (roundDomain ℝ) [0, 0] v) →
      TPFirstForm P T (roundDomain ℝ) → ¬ AxiomT7a P T (roundDomain ℝ) := by
  sorry

/-! ### What the EMPO paper's formulas satisfy and fail -/

/-- **The EMPO paper's individual power satisfies (I1a) to (I5a)** in the paper's ranges [read:
`0^ζ = 0` gives (I4a), `ζ > 1` gives (I5a)]; (I6a) holds emptily (`FindingI6aEmpty`).

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability; the unnamed hypotheses after it are `0 < γh`, `γh < 1`
  and `1 < ζ`

The result is, for every `γh ∈ (0, 1)` and `ζ > 1`, that
`paperIP γh ζ` meets (I1a) to (I5a) with `paperC γh` on the Round domain over ℝ. -/
theorem PaperISatisfies :
    ∀ γh ζ : ℝ, 0 < γh → γh < 1 → 1 < ζ →
      AxiomI1a (paperC γh) (paperIP γh ζ) (roundDomain ℝ) ∧
      AxiomI2a (paperC γh) (paperIP γh ζ) (roundDomain ℝ) ∧
      AxiomI3a (paperC γh) (paperIP γh ζ) (roundDomain ℝ) ∧
      AxiomI4a (paperC γh) (paperIP γh ζ) (roundDomain ℝ) ∧
      AxiomI5a (paperC γh) (paperIP γh ζ) (roundDomain ℝ) := by
  sorry

/-- **The EMPO paper's individual power fails (I1b) and (I7o)** [by hand: for (I1b), the
profiles `(1)` (power `0`) and `(1, 1)` (power `1`) have the same relative frequencies; for
(I7o), in the model `B` (goals `{s}` and `{t}`) and in `B × B` the power at the root is
`ld(1 + γ_h^ζ)`, not twice that].

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability; the unnamed hypotheses after it are `0 < γh`, `γh < 1`
  and `1 < ζ`

The result is, for every `γh ∈ (0, 1)` and `ζ > 1`, that
`paperIP γh ζ` fails (I1b) and (I7o) on the Round domain over ℝ. -/
theorem PaperIFails :
    ∀ γh ζ : ℝ, 0 < γh → γh < 1 → 1 < ζ →
      ¬ AxiomI1b (paperC γh) (paperIP γh ζ) (roundDomain ℝ) ∧
      ¬ AxiomI7o (paperIP γh ζ) (roundDomain ℝ) := by
  sorry

/-- **The EMPO paper's individual power fails (I6n)** [by hand]: with `S = ∑ x^ζ` over the goals
not yet attained, it is `ld(k + S)`, which scales to `ld(k + γ^ζ S)`; the pairs `(k, S) = (2, 0)`
and `(1, 1.2)` give `2 < 2.2`, and at `γ^ζ = 1/2` they give `2 > 1.6`.

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability; the unnamed hypotheses after it are `0 < γh`, `γh < 1`
  and `1 < ζ`

The result is, for every `γh ∈ (0, 1)` and `ζ > 1`, that
`paperIP γh ζ` fails (I6n) with `paperC γh` on the Round domain over ℝ. -/
theorem PaperIFailsI6n :
    ∀ γh ζ : ℝ, 0 < γh → γh < 1 → 1 < ζ →
      ¬ AxiomI6n (paperC γh) (paperIP γh ζ) (roundDomain ℝ) := by
  sorry

/-- **The EMPO paper's individual power satisfies the corrected forms (I7-S), (I6-E) and
(I-RK)** [by hand]: a static component in which the human lies in `k` goals multiplies the sum
`∑ C^ζ` by `k`; a gadget with factor `c = γ_h (p + q γ_h)` turns the sum `S` at the state after
it into `1 + (γ_h q)^ζ + (γ_h r)^ζ + c^ζ S`, strictly increasing in `S`.

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability; the unnamed hypotheses after it are `0 < γh`, `γh < 1`
  and `1 < ζ`

The result is, for every `γh ∈ (0, 1)` and `ζ > 1`, that
`paperIP γh ζ` meets (I7-S), the random version of (I6-E) and (I-RK) on the Round domain over ℝ. -/
theorem PaperICorrected :
    ∀ γh ζ : ℝ, 0 < γh → γh < 1 → 1 < ζ →
      AxiomI7S (paperIP γh ζ) (roundDomain ℝ) ∧ AxiomI6ERandom (paperIP γh ζ) (roundDomain ℝ) ∧
      AxiomIRK (paperIP γh ζ) (roundDomain ℝ) := by
  sorry

/-- **The EMPO paper's aggregate satisfies (P0a), (P1a), (P5e), (P6a) and (P7a)** in the paper's
ranges [read: a shift by `δ` adds `ξ δ` to `P`; `2^(−ξx)` is strictly convex; for (P7a) take
`x₂ − x₁ ≥ 1/ξ`].

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability
* `ξ`: the weight of individual power; the unnamed hypotheses after it are `0 < γh`, `γh < 1`,
  `1 < ζ` and `0 < ξ`

The result is, for every `γh ∈ (0, 1)`, `ζ > 1` and `ξ > 0`,
that `paperPP γh ζ ξ` meets (P0a), (P1a), (P5e), (P6a) and (P7a) with `paperIP γh ζ` on the Round
domain over ℝ. -/
theorem PaperPSatisfies :
    ∀ γh ζ ξ : ℝ, 0 < γh → γh < 1 → 1 < ζ → 0 < ξ →
      AxiomP0a (paperIP γh ζ) (paperPP γh ζ ξ) (roundDomain ℝ) ∧
      AxiomP1a (paperIP γh ζ) (paperPP γh ζ ξ) (roundDomain ℝ) ∧
      AxiomP5e (paperIP γh ζ) (paperPP γh ζ ξ) (roundDomain ℝ) ∧
      AxiomP6a (paperIP γh ζ) (paperPP γh ζ ξ) (roundDomain ℝ) ∧
      AxiomP7a (paperIP γh ζ) (paperPP γh ζ ξ) (roundDomain ℝ) := by
  sorry

/-- **The EMPO paper's aggregate fails (P1b) and (P8o)** [by hand: for (P1b), the profiles `(x)`
and `(x, x)` give `ξ x` and `ξ x − 1`; for (P8o), for one human `P = ξ I`, and (I7o) fails].

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability
* `ξ`: the weight of individual power; the unnamed hypotheses after it are `0 < γh`, `γh < 1`,
  `1 < ζ` and `0 < ξ`

The result is, for every `γh ∈ (0, 1)`, `ζ > 1` and `ξ > 0`,
that `paperPP γh ζ ξ` fails (P1b) and (P8o) on the Round domain over ℝ. -/
theorem PaperPFails :
    ∀ γh ζ ξ : ℝ, 0 < γh → γh < 1 → 1 < ζ → 0 < ξ →
      ¬ AxiomP1b (paperIP γh ζ) (paperPP γh ζ ξ) (roundDomain ℝ) ∧
      ¬ AxiomP8o (paperPP γh ζ ξ) (roundDomain ℝ) := by
  sorry

/-- **The EMPO paper's aggregate satisfies the corrected forms (P5-S), (P5-SC) and (P8-S)**
[by hand]: with (I7-S) for its individual power, a static component in which every counted human
lies in `k` goals adds `ld k` to every individual power, hence `ξ ld k` to `P`.

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability
* `ξ`: the weight of individual power; the unnamed hypotheses after it are `0 < γh`, `γh < 1`,
  `1 < ζ` and `0 < ξ`

The result is, for every `γh ∈ (0, 1)`, `ζ > 1` and `ξ > 0`,
that `paperPP γh ζ ξ` meets (P5-S), (P5-SC) and (P8-S) on the Round domain over ℝ. -/
theorem PaperPCorrected :
    ∀ γh ζ ξ : ℝ, 0 < γh → γh < 1 → 1 < ζ → 0 < ξ →
      AxiomP5S (paperPP γh ζ ξ) (roundDomain ℝ) ∧ AxiomP5SC (paperPP γh ζ ξ) (roundDomain ℝ) ∧
      AxiomP8S (paperPP γh ζ ξ) (roundDomain ℝ) := by
  sorry

/-- **The EMPO paper's trajectory-specific and long-term power fail (T8a) and (L5a)** [by hand:
in `A` and `A × A`, `T = −ld(1 + γ_r)` and `L = T`, where (T8a) and (L5a) ask for twice
that].

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability
* `ξ`: the weight of individual power
* `γr`: the robot's discount factor
* `η`: the weight of present power
* `ρ`: the weight of trajectory power; the unnamed hypothesis after it is
  `PaperRange γh ζ ξ γr η ρ`, that the six lie in the paper's ranges

The result is, for all parameters in the paper's ranges (`PaperRange`), that
`paperTP` fails (T8a) and `paperLP` fails (L5a) on the Round domain over ℝ. -/
theorem PaperTLFail :
    ∀ γh ζ ξ γr η ρ : ℝ, PaperRange γh ζ ξ γr η ρ →
      ¬ AxiomT8a (paperTP γh ζ ξ γr η) (roundDomain ℝ) ∧
      ¬ AxiomL5a (paperLP γh ζ ξ γr η ρ) (roundDomain ℝ) := by
  sorry

/-- **The EMPO paper's trajectory-specific and long-term power satisfy (T8b) and (L5b)** [by
hand: on a trajectory of one state `T = η P` and `L = T`, and at a pair of terminal states the
paper's `P` adds, since the pair lies in `k₁ k₂` goals].

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability
* `ξ`: the weight of individual power
* `γr`: the robot's discount factor
* `η`: the weight of present power
* `ρ`: the weight of trajectory power; the unnamed hypothesis after it is
  `PaperRange γh ζ ξ γr η ρ`, that the six lie in the paper's ranges

The result is, for all parameters in the paper's ranges (`PaperRange`), that
`paperTP` meets (T8b) and `paperLP` meets (L5b) on the Round domain over ℝ. -/
theorem PaperTLTerminal :
    ∀ γh ζ ξ γr η ρ : ℝ, PaperRange γh ζ ξ γr η ρ →
      AxiomT8b (paperTP γh ζ ξ γr η) (roundDomain ℝ) ∧
      AxiomL5b (paperLP γh ζ ξ γr η ρ) (roundDomain ℝ) := by
  sorry

/-- **The EMPO paper's trajectory-specific and long-term power satisfy the corrected forms
(T8-S), (L4-S), (L4-SC) and (L5-S)** [by hand]: along a play of a product with a static
component, `P` is raised by the same amount `c` at every state, so `T` is raised by `η c`, and
so is `L`.

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability
* `ξ`: the weight of individual power
* `γr`: the robot's discount factor
* `η`: the weight of present power
* `ρ`: the weight of trajectory power; the unnamed hypothesis after it is
  `PaperRange γh ζ ξ γr η ρ`, that the six lie in the paper's ranges

The result is, for all parameters in the paper's ranges (`PaperRange`), that
`paperTP` meets (T8-S) and `paperLP` meets (L4-S), (L4-SC) and (L5-S) on the
Round domain over ℝ. -/
theorem PaperTLCorrected :
    ∀ γh ζ ξ γr η ρ : ℝ, PaperRange γh ζ ξ γr η ρ →
      AxiomT8S (paperTP γh ζ ξ γr η) (roundDomain ℝ) ∧
      AxiomL4S (paperLP γh ζ ξ γr η ρ) (roundDomain ℝ) ∧
      AxiomL4SC (paperLP γh ζ ξ γr η ρ) (roundDomain ℝ) ∧
      AxiomL5S (paperLP γh ζ ξ γr η ρ) (roundDomain ℝ) := by
  sorry

/-- **The EMPO paper's long-term power fails (L2b)** [a sketch; stated, not claimed]: a branch
of probability `ε` with many humans of power `0` moves `E 2^(−ρT)` by an unbounded amount, and
`RoundModel.addGoal` and `addHuman` realise such laws.

The claim has no parameters; inside it, for all parameters in the paper's ranges (`PaperRange`),
its conclusion is that `paperLP` fails (L2b) with `paperTP` on the Round domain over ℝ. -/
def PaperL2bFails : Prop :=
  ∀ γh ζ ξ γr η ρ : ℝ, PaperRange γh ζ ξ γr η ρ →
    ¬ AxiomL2b (paperTP γh ζ ξ γr η) (paperLP γh ζ ξ γr η ρ) (roundDomain ℝ)

/-- **The EMPO paper's long-term power fails (L3b)** [a sketch; stated, not claimed]: two
trajectories of the same probability `z` and different values of `T`; that the four laws are
realised is not checked.

The claim has no parameters; inside it, for all parameters in the paper's ranges (`PaperRange`),
its conclusion is that `paperLP` fails (L3b) with `paperTP` on the Round domain over ℝ. -/
def PaperL3bFails : Prop :=
  ∀ γh ζ ξ γr η ρ : ℝ, PaperRange γh ζ ξ γr η ρ →
    ¬ AxiomL3b (paperTP γh ζ ξ γr η) (paperLP γh ζ ξ γr η ρ) (roundDomain ℝ)

/-! ### Implications between readings

Proved by unfolding the definitions: the premises of the weaker statement give those of the
stronger, except where a hypothesis of the domain is named. -/

section Relations

variable (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **(C1a) follows from (C2a), (C3w) and (C4a) on the Round domain** [a sketch; stated, not
claimed]: by induction on the rank, the capability at a state is fixed by the law of the
trajectories from it and the set of states of the goal.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order

The result is the proposition: every capability `C` with (C2a), (C3w) and (C4a) on the Round
domain over `K` meets (C1a). -/
def FindingC1aFromC4a : Prop :=
  ∀ C : RoundGACObject K, AxiomC2a C (roundDomain K) → AxiomC3w C (roundDomain K) →
    AxiomC4a C (roundDomain K) → AxiomC1a C (roundDomain K)

/-- **(T1a) implies (T1b) on the Round domain** [by hand]: a trajectory of positive probability
under a policy of the robot and the believed behaviour without a goal is a possible one.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain

The result: for every `P` and `T` on the Round domain over `K`, (T1a) gives (T1b). -/
theorem ReadingRelationsTFirst :
    ∀ (P : RoundPPObject K) (T : RoundTPObject K),
      AxiomT1a P T (roundDomain K) → AxiomT1b P T (roundDomain K) := by
  sorry

end Relations

end SafeAgents
