import SafeAgents.Power.Axioms.Realise
import Trial.Power.Axioms.Findings
import Trial.Power.Axioms.Parallel

/-!
# Trial: three findings against the first theorems of individual power, as statements

Steps T2, T4 and T7 of `notes/phase-a-gac-ip.md`, Section 9: the findings of Sections 4, 5.2 and
7 of that note, stated for review (plan rule 37) before any proof; reviewed by the main session
on 15 December 2026 (the note's Section 9). The three theorems have `sorry` proofs; the
definitions they use are complete.

* `lexIP` (with `lexOnes`, `lexSquares`, `lexPower`): the lexicographic power
  `k(m) + S(m) / (1 + S(m))` of the profile `m` at the state (Section 4).
* `FindingIPLexCounter` (T2): for every capability with (C1a) to (C6a) on the Round domain,
  `lexIP` satisfies (I1a) to (I6a) and is not separable, so the first part of `FirstTheoremIP`
  fails.
* `convexCounterIP` (with `convexCounterExp`, `convexCounterInner`): `log₂ ∑ φ(C)`, with `φ` a
  power up to `γ_C` and affine above it (Section 5.2).
* `FindingIP4SConvexCounter` (T4): it meets the hypotheses of `FirstTheoremIP4S` and fails the
  conclusion `IPLogFormConvex` of its second part.
* `FindingIPZEmpty` (T7): on the general layer the separable form excludes (I7-Z), and also
  (I7-S), on `coverageDomain`, for every individual power; so `FirstTheoremIPZ` holds emptily.
-/

namespace SafeAgents

/-! ### Step T2: the lexicographic power (Section 4) -/

/-- **`k(m)`, the number of entries 1 of a profile** (`notes/phase-a-gac-ip.md`, Section 4) -/
noncomputable def lexOnes (m : Multiset ℝ) : ℕ := m.count 1

/-- **`S(m)`, the sum of the squares of the entries of a profile other than 1** -/
noncomputable def lexSquares (m : Multiset ℝ) : ℝ :=
  ((m.filter fun x => x ≠ 1).map fun x => x ^ 2).sum

/-- **the lexicographic power of a profile**, `k(m) + S(m) / (1 + S(m))`.  Since
`S / (1 + S) ∈ [0, 1)` for `S ≥ 0`, it orders the profiles as the pairs `(k(m), S(m))`
lexicographically. -/
noncomputable def lexPower (m : Multiset ℝ) : ℝ :=
  lexOnes m + lexSquares m / (1 + lexSquares m)

/-- **the lexicographic individual power** (`notes/phase-a-gac-ip.md`, Section 4): `lexPower` of
the profile of capabilities of the human at the state (`capProfile`) -/
noncomputable def lexIP (C : RoundGACObject ℝ) : RoundIPObject ℝ :=
  ⟨fun M πr h s => lexPower (capProfile C M πr h s)⟩

/-- **The lexicographic power refutes the first part of Proposition 2 on the Round domain**
(step T2; `notes/phase-a-gac-ip.md`, Section 4) [by hand]: for every capability `C` with (C1a)
to (C6a) on the Round domain, `lexIP C` satisfies (I1a) to (I6a) and is not separable.

The capabilities that occur are `V₀ = [0, γ_C] ∪ {1}` with `0 < γ_C < 1` (`LemmaV1`, `LemmaV3`),
and the realised profiles are the multisets `{1} + m` with `m` on `V₀` (`LemmaV4`).  (I1a): the
power is a function of the profile.  (I2a): raising an entry within `[0, γ_C]` raises `S`;
raising it to 1 raises `k` by 1 and changes `S / (1 + S) ∈ [0, 1)` by less than 1; two realised
profiles within `δ < 1 − γ_C` (`NearProfile`) pair entries 1 with entries 1, so `k` stays and `S`
moves little.  (I3a): the powers are ordered as the pairs `(k, S)`, and replacing a common entry
adds the same to both `k` or to both `S`.  (I4a): the old goals keep their capabilities under
`addGoal` (`GACSim.addGoal`), and an entry 0 changes neither `k` nor `S`.  (I5a): a transfer
within `[0, γ_C]` raises `S` (`x²` is strictly convex), one that ends at 1 raises `k`, and no
other stays in `V₀`.  (I6a): holds for every individual power (`FindingI6aEmpty`).  Not
separable: the profile `{1, 1}` has the power 2 and `{1, γ_C, …, γ_C}`, with `n` entries `γ_C`, a
power below 2, so a separable form would give `n f(γ_C) < f(1)` for every `n`, against
`f(γ_C) > f(0) = 0`.  (I3b) holds too; it is not stated here.

The hypotheses hold for the EMPO paper's capability (`PaperCSatisfies`); with it and the three
statements that `FirstTheoremIP` assumes (true by the checks of 14 December 2026, not proved in
Lean), `FirstTheoremIP` is false.  `lexIP` fails (I7-S), so it does not refute
`FirstTheoremIP7S`. -/
theorem FindingIPLexCounter :
    ∀ C : RoundGACObject ℝ,
      AxiomC1a C (roundDomain ℝ) → AxiomC2a C (roundDomain ℝ) → AxiomC3 C (roundDomain ℝ) →
      AxiomC4a C (roundDomain ℝ) → AxiomC5a C (roundDomain ℝ) → AxiomC6a C (roundDomain ℝ) →
      AxiomI1a C (lexIP C) (roundDomain ℝ) ∧ AxiomI2a C (lexIP C) (roundDomain ℝ) ∧
      AxiomI3a C (lexIP C) (roundDomain ℝ) ∧ AxiomI4a C (lexIP C) (roundDomain ℝ) ∧
      AxiomI5a C (lexIP C) (roundDomain ℝ) ∧ AxiomI6a C (lexIP C) (roundDomain ℝ) ∧
      ¬ IPSeparable C (lexIP C) (roundDomain ℝ) := by
  sorry

/-! ### Step T4: a counterexample to the second part of `FirstTheoremIP4S` (Section 5.2) -/

/-- **the exponent `k` of the counterexample**: an integer `k > max(1, γ / (1 − γ))`, here
`⌊γ / (1 − γ)⌋₊ + 2` -/
noncomputable def convexCounterExp (γ : ℝ) : ℕ := ⌊γ / (1 - γ)⌋₊ + 2

/-- **the inner function of the counterexample**: `φ x = (x / γ)ᵏ / 2` up to `γ`, with
`k = convexCounterExp γ`, and affine from `1/2` at `γ` to `1` at `1` above it.  For `0 < γ < 1`
it is continuous and strictly increasing on `[0, 1]`, with `φ 0 = 0` and `φ 1 = 1`, and strictly
convex on `[0, γ]`; its slope at `γ` from the left, `k / (2 γ)`, exceeds the slope
`1 / (2 (1 − γ))` of its affine part, so it is not convex on `[0, 1]` [by hand]. -/
noncomputable def convexCounterInner (γ x : ℝ) : ℝ :=
  if x ≤ γ then (x / γ) ^ convexCounterExp γ / 2 else (1 + (x - γ) / (1 - γ)) / 2

/-- **the counterexample** of `notes/phase-a-gac-ip.md`, Section 5.2: `log₂ ∑_g φ(C^g)` with
`φ = convexCounterInner γ_C` (`gacGap`) -/
noncomputable def convexCounterIP (C : RoundGACObject ℝ) : RoundIPObject ℝ :=
  ldSumIP C (convexCounterInner (gacGap C))

/-- **A counterexample to the second part of `FirstTheoremIP4S` on the Round domain** (step T4;
`notes/phase-a-gac-ip.md`, Section 5.2) [by hand]: for every capability `C` with (C1a) to (C6a)
on the Round domain, `convexCounterIP C` has the separable form and satisfies (I1a) to (I5a) and
(I7-S), and `IPLogFormConvex` fails for it.

Write `γ = γ_C`, `k = convexCounterExp γ` and `φ = convexCounterInner γ`.  The separable form
holds with `f = φ` and `F = log₂`.  (I1a) to (I4a): `φ` is continuous and strictly increasing on
`[0, 1]` with `φ 0 = 0`, and every realised sum is at least `φ 1 = 1`.  (I7-S): a static component
in which the human lies in `k′` goals multiplies `∑ φ` by `k′` (`LemmaV5`), and
`log₂ (k′ X) = log₂ X + log₂ k′`.  (I5a): a transfer within `[0, γ]` raises `∑ φ` (`xᵏ` is
strictly convex), one that ends at 1 also (`φ x + φ y < 1`), and no other stays in `V₀`.  But
the realised profiles `{1, 1}` and `{1, x}`, `x ∈ [0, γ]`, force `λ = 1` and `φ′ = φ` on `[0, γ]`
for the `λ` and `φ′` of `IPLogFormConvex`, and a convex `φ′` with these values has
`φ′ 1 ≥ 1/2 + k (1 − γ) / (2 γ) > 1`, against `φ′ 1 = 1`.  For `paperC (1/4)`, `γ_C = 1/4`, `k = 2`
and `φ x = 8 x²` on `[0, 1/4]`.

So the hypotheses of `FirstTheoremIP4S` hold and the conclusion of its second part fails; with
`PaperCSatisfies` and `AdditiveOuter` (true, not proved in Lean), `FirstTheoremIP4S` is false.
`convexCounterIP C` satisfies `IPLogFormConvexRealised` (`φ` is strictly convex on `[0, γ]`), so
it does not refute `FirstTheoremIP4SRound`, the statement of ruling 98. -/
theorem FindingIP4SConvexCounter :
    ∀ C : RoundGACObject ℝ,
      AxiomC1a C (roundDomain ℝ) → AxiomC2a C (roundDomain ℝ) → AxiomC3 C (roundDomain ℝ) →
      AxiomC4a C (roundDomain ℝ) → AxiomC5a C (roundDomain ℝ) → AxiomC6a C (roundDomain ℝ) →
      IPSeparable C (convexCounterIP C) (roundDomain ℝ) ∧
      AxiomI1a C (convexCounterIP C) (roundDomain ℝ) ∧
      AxiomI2a C (convexCounterIP C) (roundDomain ℝ) ∧
      AxiomI3a C (convexCounterIP C) (roundDomain ℝ) ∧
      AxiomI4a C (convexCounterIP C) (roundDomain ℝ) ∧
      AxiomI5a C (convexCounterIP C) (roundDomain ℝ) ∧
      AxiomI7S (convexCounterIP C) (roundDomain ℝ) ∧
      ¬ IPLogFormConvex C (convexCounterIP C) (roundDomain ℝ) := by
  sorry

/-! ### Step T7: the hypotheses of `FirstTheoremIPZ` contradict each other (Section 7) -/

/-- **The separable form excludes (I7-Z) and (I7-S) on the coverage domain** (step T7;
`notes/phase-a-gac-ip.md`, Section 7) [by hand]: on the general layer, for every family of rules
`ρ` and every individual power `I`, if `I` has the separable form for `paperGAC ρ` on
`coverageDomain`, then (I7-Z) fails there, and so does (I7-S).  So both parts of
`FirstTheoremIPZ`, whose capability is the case `ρ = RuleFamily.paper dr (Discount.ofRate ω)`,
hold emptily.

`IPSumFormGen` covers every mover, one without goals included (the value `F 0`), while
`coverageDomain` asks coverage only of relevant humans, and `HumanModel.par` makes a human
relevant at a pair only where it is relevant in both components.  The instance: a first component
with one terminal state `x₁` at which `h` is relevant and lies in `k ≥ 1` goals, each of
capability 1 there (`gac` is 1 in the goal); a second with one terminal state `r` at which `h`
(matched by the identity) has no goals and is not relevant.  Neither has a draw, so the product
has none, all its states are terminal, and it lies in `coverageDomain` without relevant humans;
the side conditions of both axioms hold (the goal part of `DecidedAtOnceFor` is empty, and the
others speak only of moves and draws; the times are 0).  The pair has no goals for
`h`, so either axiom gives `F 0 = F (k f 1) + F 0`, that is `F (k f 1) = 0` for `k = 1` and
`k = 2`, against `StrictMonoOn F (Set.Ioi 0)`, since `f 1 > f 0 = 0`.  Since `Real.logb 2 0 = 0`,
the EMPO paper's power itself fails (I7-S) of the general layer at such a pair for `k ≥ 2`.

The corrected statement `FirstTheoremIPZRel` asks (I7-Zr) and (I7-Sr) only where `μ h` is
relevant in the second component, which excludes this instance; this finding says nothing of
it. -/
theorem FindingIPZEmpty :
    ∀ (ρ : RuleFamily ℝ) (I : IPObject ℝ),
      IPSeparableGen (paperGAC ρ) I coverageDomain →
        ¬ AxiomI7ZGen I coverageDomain ∧ ¬ AxiomI7SGen I coverageDomain := by
  sorry

end SafeAgents
