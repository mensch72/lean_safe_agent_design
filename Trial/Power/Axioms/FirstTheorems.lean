import Trial.Power.Axioms.Paper
import Mathlib.Analysis.Convex.Function

/-!
# Trial: the representation results Q1 to Q3 as named hypotheses, and the statements of the
# first theorems of Phase A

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
  stated, not endorsed: `Findings.lean` states which parts fail on the Round domain.
* **Corrected statements of Proposition 2** (the user's review of 13 December 2026: kept beside
  the original, with other axioms where the original does not hold or holds emptily):
  `FirstTheoremIP4S` (part 4 with (I7-S)), `FirstTheoremIP34E` (parts 3 and 4 with (I7-S) and
  (I6-E) or (I-RK)); `FirstTheoremIPZ`, on the parallel evolution, is in
  `Trial/Power/Axioms/Parallel.lean`.
-/

namespace SafeAgents

/-! ### Q1: the quasi-arithmetic representation -/

/-- **Q1 for sequences** (additive separability).  A real function on `Sⁿ`, `S` an interval and
`n ≥ 3`, that is continuous, strictly increasing in each entry, and whose ordering of two points
with a common entry does not depend on that entry, has the form `F (∑ᵢ fᵢ (xᵢ))` with continuous
strictly increasing `fᵢ` and `F`.

Source: G. Debreu, "Topological methods in cardinal utility theory", in K. J. Arrow, S. Karlin
and P. Suppes (eds.), *Mathematical Methods in the Social Sciences 1959*, Stanford University
Press, 1960, Theorem 3 (for a continuous complete preorder on a product of at least three
connected separable spaces with independent factors).  Checked (14 December 2026): implied by
that theorem (seen in Cowles Foundation Discussion Paper No. 76, 1959), which asks more than two
essential factors and independence of every subset of factors; its uniqueness clause is not
stated here. -/
def QuasiArithRepSeq : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (S : Set ℝ), S.OrdConnected → ∀ (Φ : (Fin n → ℝ) → ℝ),
    ContinuousOn Φ {x | ∀ i, x i ∈ S} →
    (∀ (i : Fin n) (x : Fin n → ℝ) (a b : ℝ), (∀ j, x j ∈ S) → a ∈ S → b ∈ S → a < b →
      Φ (Function.update x i a) < Φ (Function.update x i b)) →
    (∀ (i : Fin n) (x y : Fin n → ℝ) (a b : ℝ), (∀ j, x j ∈ S) → (∀ j, y j ∈ S) →
      a ∈ S → b ∈ S →
      (Φ (Function.update x i a) < Φ (Function.update y i a) ↔
        Φ (Function.update x i b) < Φ (Function.update y i b))) →
    ∃ (f : Fin n → ℝ → ℝ) (F : ℝ → ℝ),
      (∀ i, ContinuousOn (f i) S ∧ StrictMonoOn (f i) S) ∧
      ContinuousOn F ((fun x : Fin n → ℝ => Finset.univ.sum fun i => f i (x i)) ''
        {x | ∀ i, x i ∈ S}) ∧
      StrictMonoOn F ((fun x : Fin n → ℝ => Finset.univ.sum fun i => f i (x i)) ''
        {x | ∀ i, x i ∈ S}) ∧
      ∀ x : Fin n → ℝ, (∀ i, x i ∈ S) → Φ x = F (Finset.univ.sum fun i => f i (x i))

/-- the lotteries with finite support on the set `S`: non-negative weights of total 1 -/
def finLotteries (S : Set ℝ) : Set (ℝ →₀ ℝ) :=
  {ℓ | (∀ x, 0 ≤ ℓ x) ∧ (ℓ.sum fun _ w => w) = 1 ∧ ∀ x ∈ ℓ.support, x ∈ S}

/-- **Q1 for lotteries** (expected utility).  A real function `Φ` on the lotteries with finite
support on an interval `S` that is strictly increasing and continuous on the sure outcomes,
continuous along every mixture, and independent (mixing both sides with a common lottery keeps
the ordering) has the form `Φ ℓ = F (E_ℓ f)` with continuous strictly increasing `f` and `F`.

Source: J. von Neumann and O. Morgenstern, *Theory of Games and Economic Behavior*, 2nd edition,
Princeton University Press, 1947, Appendix; in the form for mixture sets, I. N. Herstein and
J. Milnor, "An axiomatic approach to measurable utility", *Econometrica* 21 (1953), Theorem 8.
Checked (14 December 2026; the source seen in secondary accounts only): implied by Theorem 8;
`S.OrdConnected` is not needed, and the uniqueness clause is not stated here. -/
def QuasiArithRepLottery : Prop :=
  ∀ (S : Set ℝ), S.OrdConnected → ∀ (Φ : (ℝ →₀ ℝ) → ℝ),
    (∀ x ∈ S, ∀ y ∈ S, x < y → Φ (Finsupp.single x 1) < Φ (Finsupp.single y 1)) →
    ContinuousOn (fun x : ℝ => Φ (Finsupp.single x 1)) S →
    (∀ ℓ₁ ∈ finLotteries S, ∀ ℓ₂ ∈ finLotteries S,
      ContinuousOn (fun α : ℝ => Φ (α • ℓ₁ + (1 - α) • ℓ₂)) (Set.Icc 0 1)) →
    (∀ ℓ₁ ∈ finLotteries S, ∀ ℓ₂ ∈ finLotteries S, ∀ ρ ∈ finLotteries S,
      ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      (Φ ℓ₁ ≤ Φ ℓ₂ ↔ Φ (α • ℓ₁ + (1 - α) • ρ) ≤ Φ (α • ℓ₂ + (1 - α) • ρ))) →
    ∃ f F : ℝ → ℝ, ContinuousOn f S ∧ StrictMonoOn f S ∧
      ContinuousOn F ((fun ℓ : ℝ →₀ ℝ => ℓ.sum fun x w => w * f x) '' finLotteries S) ∧
      StrictMonoOn F ((fun ℓ : ℝ →₀ ℝ => ℓ.sum fun x w => w * f x) '' finLotteries S) ∧
      ∀ ℓ ∈ finLotteries S, Φ ℓ = F (ℓ.sum fun x w => w * f x)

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

/-- **Q2, translation**.  A continuous strictly increasing `f` on the real line for which
adding a negative number to all entries keeps the ordering of the sums `∑ f (xᵢ)` is affine or
an exponential function, up to an affine change.

Source: J. Pfanzagl, "A general theory of measurement: applications to utility", *Naval
Research Logistics Quarterly* 6 (1959), as cited by the EMPO paper (not seen).  Checked (14
December 2026): implied by Nagumo (1930), §6, "Satz", on the same domain. -/
def InvariantGeneratorShift : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → StrictMono f →
    (∀ (n : ℕ) (x y : Fin n → ℝ) (d : ℝ), d < 0 →
      (Finset.univ.sum fun i => f (x i)) < (Finset.univ.sum fun i => f (y i)) →
      (Finset.univ.sum fun i => f (x i + d)) < (Finset.univ.sum fun i => f (y i + d))) →
    (∃ a b : ℝ, 0 < a ∧ ∀ x, f x = a * x + b) ∨
    (∃ a b r : ℝ, 0 < a ∧ 0 < r ∧ ∀ x, f x = a * Real.exp (r * x) + b) ∨
    (∃ a b r : ℝ, 0 < a ∧ 0 < r ∧ ∀ x, f x = -a * Real.exp (-(r * x)) + b)

/-! ### Q3: additivity forces the outer function -/

/-- **Q3**.  A strictly increasing function on the positive reals that turns products into
sums is a positive multiple of the logarithm to the base 2.

Source: Cauchy's logarithmic equation under monotonicity; J. Aczél, *Lectures on Functional
Equations and Their Applications*, Academic Press, 1966, Section 2.1 (not seen).  Checked (14
December 2026): follows from Cauchy, *Cours d'analyse* (1821), Chapter V, §1, by an elementary
step (a monotone additive map is linear). -/
def AdditiveOuter : Prop :=
  ∀ G : ℝ → ℝ, StrictMonoOn G (Set.Ioi 0) →
    (∀ x y : ℝ, 0 < x → 0 < y → G (x * y) = G x + G y) →
    ∃ lam : ℝ, 0 < lam ∧ ∀ x : ℝ, 0 < x → G x = lam * Real.logb 2 x

/-! ### The form of the capability (Proposition 1) -/

/-- **The form of Proposition 1**: `C(s) = 1` in the goal, `0` at a terminal state outside it,
and otherwise `F (E f (C(s′)))`, for continuous strictly increasing `f` on `[0, 1]` and `F` on
`[f 0, f 1]` with `F (f 0) = 0` and `F (f 1) < 1`.  The sets on which `f` and `F` are continuous
and increasing are a choice of this file; the EMPO paper does not name them. -/
def GACForm (C : RoundGACObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ f F : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) ∧ StrictMonoOn f (Set.Icc 0 1) ∧
    ContinuousOn F (Set.Icc (f 0) (f 1)) ∧ StrictMonoOn F (Set.Icc (f 0) (f 1)) ∧
    F (f 0) = 0 ∧ F (f 1) < 1 ∧
    ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
      (h : Fin n) (g : Γ) (s : St), Adm 𝒟 M πr → g ∈ M.goals h →
      C.val M πr h g s =
        if M.target g s then 1 else if M.terminal s then 0
        else F ((M.stepLaw πr (M.cond h g) s).expect fun s' => f (C.val M πr h g s'))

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

/-- individual power is `F` of the sum of `f` of the capabilities, on the domain -/
def IPSumForm (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (𝒟 : RoundDomain ℝ) (f F : ℝ → ℝ) :
    Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (h : Fin n) (s : St), Adm 𝒟 M πr →
    I.val M πr h s = F (((M.goals h).map fun g => f (C.val M πr h g s)).sum)

/-- **first claim of Proposition 2**: separable, with continuous strictly increasing `f` on
`[0, 1]`, `f 0 = 0`, and `F` on the positive reals -/
def IPSeparable (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ f F : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) ∧ StrictMonoOn f (Set.Icc 0 1) ∧ f 0 = 0 ∧
    ContinuousOn F (Set.Ioi 0) ∧ StrictMonoOn F (Set.Ioi 0) ∧ IPSumForm C I 𝒟 f F

/-- **second claim**: moreover `f` is strictly convex -/
def IPConvex (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ f F : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) ∧ StrictMonoOn f (Set.Icc 0 1) ∧ f 0 = 0 ∧
    StrictConvexOn ℝ (Set.Icc 0 1) f ∧
    ContinuousOn F (Set.Ioi 0) ∧ StrictMonoOn F (Set.Ioi 0) ∧ IPSumForm C I 𝒟 f F

/-- **third claim**: `f x = α x^ζ` with `ζ > 1` and `α > 0` -/
def IPPower (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ (α ζ : ℝ) (F : ℝ → ℝ), 0 < α ∧ 1 < ζ ∧
    ContinuousOn F (Set.Ioi 0) ∧ StrictMonoOn F (Set.Ioi 0) ∧
    IPSumForm C I 𝒟 (fun x => α * x ^ ζ) F

/-- **fourth claim**: `I_h(s) = λ ld ∑_g C_h^g(s)^ζ` with `λ > 0` and `ζ > 1` -/
def IPPaperForm (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧
    ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
      (h : Fin n) (s : St), Adm 𝒟 M πr →
      I.val M πr h s = lam * Real.logb 2 (((M.goals h).map fun g => C.val M πr h g s ^ ζ).sum)

/-- **Statement of the necessity theorem at the level I, as the EMPO paper claims it**
(Proposition 2), with the readings (C1a) to (C6a) as in `FirstTheoremGAC` and (I1a), (I2a),
(I3a), (I4a), (I5a), (I6a), (I7), on the Round domain over the real numbers: (I1)–(I4) give
separability, (I5) convexity, (I6) the power form, (I7) the logarithm.  The same claim with other
readings is another statement.

Status (by hand; `Findings.lean`): the third and fourth parts are not theorems as they
stand.  On the Round domain (I6a) asks nothing
(`FindingI6aEmpty`), and a counter-model satisfies (I1a) to (I6a) without the power form
(`FindingIPPowerCounter`); the hypotheses of the fourth part contradict each other
(`ConflictI7Coverage`), so that part holds emptily. -/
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

/-- **the family that the composition with a static component leaves**: individual power is
`λ ld ∑_g φ(C^g)` with `λ > 0` and `φ` continuous and strictly increasing on `[0, 1]`,
`φ 0 = 0`, `φ 1 = 1` -/
def IPLogForm (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ (lam : ℝ) (φ : ℝ → ℝ), 0 < lam ∧ ContinuousOn φ (Set.Icc 0 1) ∧
    StrictMonoOn φ (Set.Icc 0 1) ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
    IPSumForm C I 𝒟 φ fun y => lam * Real.logb 2 y

/-- **the same family with `φ` strictly convex** -/
def IPLogFormConvex (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ (lam : ℝ) (φ : ℝ → ℝ), 0 < lam ∧ ContinuousOn φ (Set.Icc 0 1) ∧
    StrictMonoOn φ (Set.Icc 0 1) ∧ φ 0 = 0 ∧ φ 1 = 1 ∧ StrictConvexOn ℝ (Set.Icc 0 1) φ ∧
    IPSumForm C I 𝒟 φ fun y => lam * Real.logb 2 y

/-- **Part 4 of Proposition 2, corrected with (I7-S)**: with the readings of the level C as in
`FirstTheoremIP`, (I1a) to (I4a) and the separable form (the first part), composition with a
static component fixes the outer function: individual power is `λ ld ∑_g φ(C^g)` on the Round
domain over the real numbers, for some `φ` with `φ 0 = 0` and `φ 1 = 1`; with (I5a), `φ` is
strictly convex.  The inner function is left free; the EMPO paper's is `φ x = x^ζ`.

Status [by hand]: at the level C a static component multiplies the profile of every human by
the number `k` of goals that contain its state (with (C2a), (C3) and (C4a), by induction on the
rank), so (I7-S) reads `F(k X) = F(X) + F(k f(1))` on the values `X` of `∑ f` that occur, which
the static components close under multiplication by `k`; the logarithmic equation on these
multipliers (named hypothesis Q3) gives `F = λ ld (· / f(1))`. -/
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
