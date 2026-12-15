import SafeAgents.Power.Axioms.FirstTheorems
import Trial.Power.Axioms.Paper

/-!
# Trial: the representation results Q1 to Q3 as named hypotheses, and the statements of the
# first theorems of Phase A

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Axiomatics/Classical.lean` and
`SafeAgents/Power/Axioms/FirstTheorems.lean`. What stays here: the claims (`def … : Prop`), which
move once proved and `InvariantGeneratorScale`, which is stronger than its sources and so not a
named hypothesis (plan rule 8a). Added on 15 December 2026, for review (rule 37): the statements
of rulings 97 and 98, `FirstTheoremIP7S` and `FirstTheoremIP4SRound`, with the two definitions
the second needs, `RealisedCap` and `IPLogFormConvexRealised`.

Everything here is a `def … : Prop`: a statement, neither assumed nor proved.

* **Named hypotheses** (plan rule 8a), with Mathlib's types only: `QuasiArithRepSeq` and
  `QuasiArithRepLottery` (Q1), `InvariantGeneratorScale` and `InvariantGeneratorShift` (Q2),
  `AdditiveOuter` (Q3).  They are written from the standard statements and from the form in
  which the EMPO paper uses them.  They were checked against their sources on 14 December 2026
  (plan task 2.1 (e)): all five are true; the corrections the check proposes (uniqueness in Q1,
  no `OrdConnected`, restricted forms that the Round domain delivers) are for Phase A.
* **Forms**: `GACForm` (Proposition 1 of the EMPO paper), `IPSeparable`, `IPConvex`, `IPPower`,
  `IPPaperForm` (the four claims of its Proposition 2), and `IPLogForm`, `IPLogFormConvex` (the
  family that the composition with a static component leaves).
* **Statements of first theorems**: `FirstTheoremGAC`, `FirstTheoremIP`: Propositions 1 and 2
  of the EMPO paper, each with the readings named in its doc comment.  The paper's claims are
  stated, not endorsed: `notes/phase-a-gac-ip.md` (Sections 4 to 7) and `Findings.lean` state
  which parts fail on the Round domain.
* **Corrected statements of Proposition 2** (the user's review of 13 December 2026: kept beside
  the original, with other axioms where the original does not hold or holds emptily):
  `FirstTheoremIP4S` (part 4 with (I7-S)), `FirstTheoremIP34E` (parts 3 and 4 with (I7-S) and
  (I6-E) or (I-RK)); `FirstTheoremIP7S`, the Round candidate for part 1 with (I7-S) (ruling 97);
  `FirstTheoremIP4SRound`, `FirstTheoremIP4S` with the conclusion of ruling 98 in its second
  part; `FirstTheoremIPZ` and its corrected form `FirstTheoremIPZRel`, on the parallel
  evolution, are in `Trial/Power/Axioms/Parallel.lean`.
-/

namespace SafeAgents

/-! ### Q2: invariance forces the generator -/

/-- **Q2, scaling**.  A continuous strictly increasing `f` on `(0, 1]` for which scaling all
entries by a factor in `(0, 1)` keeps the ordering of the sums `∑ f (xᵢ)` is a power function
or a logarithm, up to an affine change.

Source: the EMPO paper cites K. W. S. Roberts, "Possibility theorems with interpersonally
comparable welfare levels", *Review of Economic Studies* 47 (1980); the functional equation is
of the type `f (c x) = A c · f x + B c`, J. Aczél, *Lectures on Functional Equations and Their
Applications*, Academic Press, 1966, Section 3.1 (not seen).  Checked (14 December 2026):
stronger than the results seen (M. Nagumo, "Über eine Klasse der Mittelwerte", *Japanese Journal
of Mathematics* 7 (1930), §6; G. H. Hardy, J. E. Littlewood, G. Pólya, *Inequalities*, 1934,
Theorem 84), which assume invariance on (0, ∞) under all factors; true by a direct argument, not
yet in Lean. -/
def InvariantGeneratorScale : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Set.Ioc 0 1) → StrictMonoOn f (Set.Ioc 0 1) →
    (∀ (n : ℕ) (x y : Fin n → ℝ) (c : ℝ), (∀ i, x i ∈ Set.Ioc (0 : ℝ) 1) →
      (∀ i, y i ∈ Set.Ioc (0 : ℝ) 1) → 0 < c → c < 1 →
      (Finset.univ.sum fun i => f (x i)) < (Finset.univ.sum fun i => f (y i)) →
      (Finset.univ.sum fun i => f (c * x i)) < (Finset.univ.sum fun i => f (c * y i))) →
    (∃ a b r : ℝ, 0 < a ∧ 0 < r ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1, f x = a * x ^ r + b) ∨
    (∃ a b r : ℝ, 0 < a ∧ 0 < r ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1, f x = -a * x ^ (-r) + b) ∨
    (∃ a b : ℝ, 0 < a ∧ ∀ x ∈ Set.Ioc (0 : ℝ) 1, f x = a * Real.log x + b)

/-! ### The form of the capability (Proposition 1) -/

/-- **Statement of the first theorem at the level C** (Proposition 1 of the EMPO paper), with the
readings (C1a), (C2a), (C3), (C4a), (C5a), (C6a): on the Round domain over the real numbers they
imply the form `GACForm`; the expected-utility representation enters as a named hypothesis.  The
same claim with other readings is another statement. -/
def FirstTheoremGAC : Prop :=
  QuasiArithRepLottery → ∀ C : RoundGACObject ℝ,
    AxiomC1a C (roundDomain ℝ) → AxiomC2a C (roundDomain ℝ) → AxiomC3 C (roundDomain ℝ) →
    AxiomC4a C (roundDomain ℝ) → AxiomC5a C (roundDomain ℝ) → AxiomC6a C (roundDomain ℝ) →
    GACForm C (roundDomain ℝ)

/-! ### The forms of individual power (Proposition 2) -/

/-- **Statement of the necessity theorem at the level I, as the EMPO paper claims it**
(Proposition 2), with the readings (C1a) to (C6a) as in `FirstTheoremGAC` and (I1a), (I2a),
(I3a), (I4a), (I5a), (I6a), (I7), on the Round domain over the real numbers: (I1)–(I4) give
separability, (I5) convexity, (I6) the power form, (I7) the logarithm.  The same claim with other
readings is another statement.

Status (by hand; `notes/phase-a-gac-ip.md`, Section 4; `Findings.lean`): on the Round domain
none of the four parts is a theorem as it stands; since the three statements it assumes are true
(the checks of 14 December 2026), it is false.  The capabilities that occur are `[0, γ_C] ∪ {1}`
with `γ_C < 1`, and for every `C` with (C1a) to (C6a) the lexicographic power
`k(m) + S(m) / (1 + S(m))` of the profile `m` (`k(m)` its number of entries 1, `S(m)` the sum of
the squares of its other entries) satisfies (I1a) to (I6a) and is not separable.  So the first
part fails, and with it the second and the third, whose forms are separable; this finding is not
yet stated in Lean.  The third part fails also with separability: (I6a) asks nothing there
(`FindingI6aEmpty`), and a counter-model satisfies (I1a) to (I6a) without the power form
(`FindingIPPowerCounter`).  The hypotheses of the fourth part contradict each other
(`ConflictI7Coverage`), so that part holds emptily.  The Round candidate for the first part, with
(I7-S) added, is `FirstTheoremIP7S` (ruling 97). -/
def FirstTheoremIP : Prop :=
  QuasiArithRepSeq → InvariantGeneratorScale → AdditiveOuter →
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ),
    AxiomC1a C (roundDomain ℝ) → AxiomC2a C (roundDomain ℝ) → AxiomC3 C (roundDomain ℝ) →
    AxiomC4a C (roundDomain ℝ) → AxiomC5a C (roundDomain ℝ) → AxiomC6a C (roundDomain ℝ) →
    AxiomI1a C I (roundDomain ℝ) → AxiomI2a C I (roundDomain ℝ) →
    AxiomI3a C I (roundDomain ℝ) → AxiomI4a C I (roundDomain ℝ) →
    IPSeparable C I (roundDomain ℝ) ∧
    (AxiomI5a C I (roundDomain ℝ) → IPConvex C I (roundDomain ℝ) ∧
      (AxiomI6a C I (roundDomain ℝ) → IPPower C I (roundDomain ℝ) ∧
        (AxiomI7 I (roundDomain ℝ) → IPPaperForm C I (roundDomain ℝ))))

/-! ### Corrected statements of Proposition 2 -/

/-- **Part 1 of Proposition 2 on the Round domain, with (I7-S) added** (ruling 97): with the
readings of the level C as in `FirstTheoremIP`, (I1a) to (I4a) and (I7-S) give the separable
form on the Round domain over the real numbers.  A statement only, for review (rule 37); its
proof is open.

Status [a sketch; open] (`notes/phase-a-gac-ip.md`, Section 4): on the realised profiles with
`k` entries 1, Q1 for sequences on `[0, γ_C]ⁿ` (`n ≥ 3` by entries 0 and (I4a)) gives an additive
form for each `k`; a uniqueness lemma for additive generators (Q1 as stated has no uniqueness
clause) glues the sizes, and (I7-S) with static components relates the forms for different `k`.
Whether the pieces glue is not checked.  The lexicographic counter-model of `FirstTheoremIP`
fails (I7-S), so it does not refute this statement. -/
def FirstTheoremIP7S : Prop :=
  QuasiArithRepSeq →
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ),
    AxiomC1a C (roundDomain ℝ) → AxiomC2a C (roundDomain ℝ) → AxiomC3 C (roundDomain ℝ) →
    AxiomC4a C (roundDomain ℝ) → AxiomC5a C (roundDomain ℝ) → AxiomC6a C (roundDomain ℝ) →
    AxiomI1a C I (roundDomain ℝ) → AxiomI2a C I (roundDomain ℝ) →
    AxiomI3a C I (roundDomain ℝ) → AxiomI4a C I (roundDomain ℝ) →
    AxiomI7S I (roundDomain ℝ) → IPSeparable C I (roundDomain ℝ)

/-- **Part 4 of Proposition 2, corrected with (I7-S)**: with the readings of the level C as in
`FirstTheoremIP`, (I1a) to (I4a) and the separable form (the first part), composition with a
static component fixes the outer function: individual power is `λ ld ∑_g φ(C^g)` on the Round
domain over the real numbers, for some `φ` with `φ 0 = 0` and `φ 1 = 1`; with (I5a), `φ` is
strictly convex.  The inner function is left free; the EMPO paper's is `φ x = x^ζ`.

Status [by hand]: at the level C a static component multiplies the profile of every human by
the number `k` of goals that contain its state (with (C2a), (C3) and (C4a), by induction on the
rank), so (I7-S) reads `F(k X) = F(X) + F(k f(1))` on the values `X` of `∑ f` that occur, which
the static components close under multiplication by `k`; the logarithmic equation on these
multipliers (named hypothesis Q3) gives `F = λ ld (· / f(1))`.

Status of the second part (by hand; `notes/phase-a-gac-ip.md`, Section 5.2): false as stated on
the Round domain.  No capability between `γ_C` and 1 occurs, so (I5a) says nothing of `φ` there,
and a counterexample meets every hypothesis.  By ruling 98 this printed conclusion is kept for the
SemiMarkov domain, where it is expected to hold [a sketch] and is not yet stated; on the Round
domain the conclusion of ruling 98 is stated in `FirstTheoremIP4SRound`. -/
def FirstTheoremIP4S : Prop :=
  AdditiveOuter →
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ),
    AxiomC1a C (roundDomain ℝ) → AxiomC2a C (roundDomain ℝ) → AxiomC3 C (roundDomain ℝ) →
    AxiomC4a C (roundDomain ℝ) → AxiomC5a C (roundDomain ℝ) → AxiomC6a C (roundDomain ℝ) →
    AxiomI1a C I (roundDomain ℝ) → AxiomI2a C I (roundDomain ℝ) →
    AxiomI3a C I (roundDomain ℝ) → AxiomI4a C I (roundDomain ℝ) →
    IPSeparable C I (roundDomain ℝ) → AxiomI7S I (roundDomain ℝ) →
    IPLogForm C I (roundDomain ℝ) ∧
      (AxiomI5a C I (roundDomain ℝ) → IPLogFormConvex C I (roundDomain ℝ))

/-- **a capability that occurs on the domain**: the value of `C` for a goal of a human at a state
of an admissible pair -/
def RealisedCap (C : RoundGACObject ℝ) (𝒟 : RoundDomain ℝ) (c : ℝ) : Prop :=
  ∃ (n : ℕ) (St Ar Ah Γ : Type) (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (h : Fin n) (g : Γ) (s : St), Adm 𝒟 M πr ∧ g ∈ M.goals h ∧ C.val M πr h g s = c

/-- **the family of `IPLogForm` with `φ` strictly convex where it matters** (ruling 98): `φ` is
strictly convex on `[0, c]` for every capability `c < 1` that occurs on the domain.  On the Round
domain the capabilities below 1 that occur fill `[0, γ_C]` with `γ_C < 1`
(`notes/phase-a-gac-ip.md`, Section 2, by hand), so there this is strict convexity on
`[0, γ_C]`. -/
def IPLogFormConvexRealised (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (𝒟 : RoundDomain ℝ) :
    Prop :=
  ∃ (lam : ℝ) (φ : ℝ → ℝ), 0 < lam ∧ ContinuousOn φ (Set.Icc 0 1) ∧
    StrictMonoOn φ (Set.Icc 0 1) ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
    (∀ c : ℝ, RealisedCap C 𝒟 c → c < 1 → StrictConvexOn ℝ (Set.Icc 0 c) φ) ∧
    IPSumForm C I 𝒟 φ fun y => lam * Real.logb 2 y

/-- **Part 4 of Proposition 2, corrected with (I7-S), with the conclusion of ruling 98 in its
second part**: `FirstTheoremIP4S` on the Round domain with `φ` strictly convex on `[0, c]` for
every capability `c < 1` that occurs (`IPLogFormConvexRealised`), that is on `[0, γ_C]`, in place
of all of `[0, 1]`.  The printed second part is kept in `FirstTheoremIP4S`, for the SemiMarkov
domain.  For review (rule 37).

Status [by hand] (`notes/phase-a-gac-ip.md`, Sections 5.1 and 5.3): the first part as in
`FirstTheoremIP4S`; for the second, (I5a) on the realised profiles `{1, x, y}` and continuity give
`φ(m − δ) + φ(m + δ) ≥ 2 φ(m)` on `[0, γ_C]`, so `φ` is convex there, and an affine piece would
let a transfer inside it keep `∑ φ`, against (I5a). -/
def FirstTheoremIP4SRound : Prop :=
  AdditiveOuter →
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ),
    AxiomC1a C (roundDomain ℝ) → AxiomC2a C (roundDomain ℝ) → AxiomC3 C (roundDomain ℝ) →
    AxiomC4a C (roundDomain ℝ) → AxiomC5a C (roundDomain ℝ) → AxiomC6a C (roundDomain ℝ) →
    AxiomI1a C I (roundDomain ℝ) → AxiomI2a C I (roundDomain ℝ) →
    AxiomI3a C I (roundDomain ℝ) → AxiomI4a C I (roundDomain ℝ) →
    IPSeparable C I (roundDomain ℝ) → AxiomI7S I (roundDomain ℝ) →
    IPLogForm C I (roundDomain ℝ) ∧
      (AxiomI5a C I (roundDomain ℝ) → IPLogFormConvexRealised C I (roundDomain ℝ))

/-- **Parts 3 and 4 of Proposition 2, corrected with (I7-S) and a delay gadget**: for the EMPO
paper's capability with `γ_h ∈ (0, 1)`, the separable form, (I5a), (I7-S), and the random
version of (I6-E) or (I-RK) give the EMPO paper's formula (2), `λ > 0` and `ζ > 1` left.

Status [by hand]: a gadget with factor `c` multiplies the profile at the state after it by `c`
and adds entries fixed by the gadget; the random gadgets realise every factor in `(0, γ_h)`, so
the ordering kept by every such factor forces `f(c x) = c^ζ f(x)` on the capabilities that occur,
and (I7-S) fixes the outer function as in `FirstTheoremIP4S`.  With the sure version of (I6-E)
only, a log-periodic family of inner functions remains, so the statement with `AxiomI6ESure` in
place of the disjunction is not expected to hold. -/
def FirstTheoremIP34E : Prop :=
  InvariantGeneratorScale → AdditiveOuter →
  ∀ (γh : ℝ) (I : RoundIPObject ℝ), 0 < γh → γh < 1 →
    IPSeparable (paperC γh) I (roundDomain ℝ) → AxiomI5a (paperC γh) I (roundDomain ℝ) →
    AxiomI7S I (roundDomain ℝ) →
    (AxiomI6ERandom I (roundDomain ℝ) ∨ AxiomIRK I (roundDomain ℝ)) →
    IPPaperForm (paperC γh) I (roundDomain ℝ)

end SafeAgents
