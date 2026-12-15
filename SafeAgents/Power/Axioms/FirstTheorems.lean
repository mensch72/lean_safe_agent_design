import SafeAgents.Axiomatics.Classical
import SafeAgents.Models.Domains.Basic
import SafeAgents.Power.Axioms.Objects

/-!
# The forms of the first theorems of Phase A

`GACForm` (the form of Proposition 1 of the EMPO paper), `IPSumForm`, `IPSeparable`, `IPConvex`,
`IPPower`, `IPPaperForm` (the four claims of its Proposition 2), and `IPLogForm`, `IPLogFormConvex`
(the family that the composition with a static component leaves). The statements of the theorems
themselves are claims (`def … : Prop`) and stay trial statements until they are proved.

Moved from `Trial/Power/Axioms/FirstTheorems.lean` in Phase A, step 1 (`notes/phase-a-move.md`),
with names, statements, proofs and documentation comments unchanged. Specification: plan task 2.1
(e).
-/

namespace SafeAgents

/-! ### The form of the capability (Proposition 1) -/

/-- **The form of Proposition 1**: `C(s) = 1` in the goal, `0` at a terminal state outside it,
and otherwise `F (E f (C(s′)))`, for continuous strictly increasing `f` on `[0, 1]` and `F` on
`[f 0, f 1]` with `F (f 0) = 0` and `F (f 1) < 1`.  The sets on which `f` and `F` are continuous
and increasing are a choice of this file; the EMPO paper does not name them.

Mathematically: there are `f` and `F` as above such that, for every model `M` of the domain `𝒟`,
every policy `πr` of the robot with `(M, πr)` admissible (`Adm`), every human `h` and every goal
`g ∈ 𝒢_h` of `h`, the value `C.val M πr h g s` is 1 if `s` is in the goal (`M.target g s`), 0 if
`s` is terminal, and else `F (E_{s′} f (C(s′)))`, the expectation over the next state `s′` under
the law of one step while `h` has the goal `g` (`M.stepLaw πr (M.cond h g) s`).

* `C`: the goal-attainment capability, the abstract object (level C) whose form is claimed
* `𝒟`: the domain (a class of models of the Round domain) on which the form is claimed

The result is the proposition that `C` has this form on `𝒟`. -/
def GACForm (C : RoundGACObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ f F : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) ∧ StrictMonoOn f (Set.Icc 0 1) ∧
    ContinuousOn F (Set.Icc (f 0) (f 1)) ∧ StrictMonoOn F (Set.Icc (f 0) (f 1)) ∧
    F (f 0) = 0 ∧ F (f 1) < 1 ∧
    ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
      (h : Fin n) (g : Γ) (s : St), Adm 𝒟 M πr → g ∈ M.goals h →
      C.val M πr h g s =
        if M.target g s then 1 else if M.terminal s then 0
        else F ((M.stepLaw πr (M.cond h g) s).expect fun s' => f (C.val M πr h g s'))

/-! ### The forms of individual power (Proposition 2) -/

/-- individual power is `F` of the sum of `f` of the capabilities, on the domain: for every
admissible pair `(M, πr)` of `𝒟`, every human `h` and state `s`,
`I_h(s) = F (∑_{g ∈ 𝒢_h} f (C_h^g(s)))`, the sum over the list of goals `M.goals h`.

* `C`: the goal-attainment capability (level C), whose values are summed
* `I`: individual power (level I), whose form is claimed
* `𝒟`: the domain (a class of models of the Round domain) on which the form is claimed
* `f`: the inner function, applied to each capability `C_h^g(s)`
* `F`: the outer function, applied to the sum

The result is the proposition that `I` is `F` of the sum of `f ∘ C` on `𝒟`. -/
def IPSumForm (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (𝒟 : RoundDomain ℝ) (f F : ℝ → ℝ) :
    Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (h : Fin n) (s : St), Adm 𝒟 M πr →
    I.val M πr h s = F (((M.goals h).map fun g => f (C.val M πr h g s)).sum)

/-- **first claim of Proposition 2**: separable, with continuous strictly increasing `f` on
`[0, 1]`, `f 0 = 0`, and `F` on the positive reals: there are such `f` and `F` with
`IPSumForm C I 𝒟 f F`, that is `I_h(s) = F (∑_g f (C_h^g(s)))`.

* `C`: the goal-attainment capability (level C)
* `I`: individual power (level I), whose form is claimed
* `𝒟`: the domain on which the form is claimed

The result is the proposition that `I` is separable in this sense on `𝒟`. -/
def IPSeparable (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ f F : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) ∧ StrictMonoOn f (Set.Icc 0 1) ∧ f 0 = 0 ∧
    ContinuousOn F (Set.Ioi 0) ∧ StrictMonoOn F (Set.Ioi 0) ∧ IPSumForm C I 𝒟 f F

/-- **second claim**: moreover `f` is strictly convex: as `IPSeparable`, with `f` also strictly
convex on `[0, 1]`.

* `C`: the goal-attainment capability (level C)
* `I`: individual power (level I), whose form is claimed
* `𝒟`: the domain on which the form is claimed

The result is the proposition that `I` has the separable form with a strictly convex `f`. -/
def IPConvex (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ f F : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) ∧ StrictMonoOn f (Set.Icc 0 1) ∧ f 0 = 0 ∧
    StrictConvexOn ℝ (Set.Icc 0 1) f ∧
    ContinuousOn F (Set.Ioi 0) ∧ StrictMonoOn F (Set.Ioi 0) ∧ IPSumForm C I 𝒟 f F

/-- **third claim**: `f x = α x^ζ` with `ζ > 1` and `α > 0`: there are such `α`, `ζ` and a
continuous strictly increasing `F` on the positive reals with `I_h(s) = F (∑_g α C_h^g(s)^ζ)`.

* `C`: the goal-attainment capability (level C)
* `I`: individual power (level I), whose form is claimed
* `𝒟`: the domain on which the form is claimed

The result is the proposition that `I` has the separable form with a power `f`. -/
def IPPower (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ (α ζ : ℝ) (F : ℝ → ℝ), 0 < α ∧ 1 < ζ ∧
    ContinuousOn F (Set.Ioi 0) ∧ StrictMonoOn F (Set.Ioi 0) ∧
    IPSumForm C I 𝒟 (fun x => α * x ^ ζ) F

/-- **fourth claim**: `I_h(s) = λ ld ∑_g C_h^g(s)^ζ` with `λ > 0` and `ζ > 1` (`ld` the
logarithm to the base 2), for every admissible pair `(M, πr)` of `𝒟`, every human `h` and every
state `s`; the sum is over the list of goals `M.goals h`.

* `C`: the goal-attainment capability (level C)
* `I`: individual power (level I), whose form is claimed
* `𝒟`: the domain on which the form is claimed

The result is the proposition that `I` has the paper's form on `𝒟` for some `λ` and `ζ`. -/
def IPPaperForm (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧
    ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
      (h : Fin n) (s : St), Adm 𝒟 M πr →
      I.val M πr h s = lam * Real.logb 2 (((M.goals h).map fun g => C.val M πr h g s ^ ζ).sum)

/-! ### Corrected statements of Proposition 2 -/

/-- **the family that the composition with a static component leaves**: individual power is
`λ ld ∑_g φ(C^g)` with `λ > 0` and `φ` continuous and strictly increasing on `[0, 1]`,
`φ 0 = 0`, `φ 1 = 1`; that is `IPSumForm C I 𝒟 φ (λ ld ·)`.

* `C`: the goal-attainment capability (level C)
* `I`: individual power (level I), whose form is claimed
* `𝒟`: the domain on which the form is claimed

The result is the proposition that `I` has this logarithmic form on `𝒟` for some `λ` and `φ`. -/
def IPLogForm (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ (lam : ℝ) (φ : ℝ → ℝ), 0 < lam ∧ ContinuousOn φ (Set.Icc 0 1) ∧
    StrictMonoOn φ (Set.Icc 0 1) ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
    IPSumForm C I 𝒟 φ fun y => lam * Real.logb 2 y

/-- **the same family with `φ` strictly convex**: as `IPLogForm`, with `φ` also strictly convex
on `[0, 1]`.

* `C`: the goal-attainment capability (level C)
* `I`: individual power (level I), whose form is claimed
* `𝒟`: the domain on which the form is claimed

The result is the proposition that `I` has the logarithmic form with a strictly convex `φ`. -/
def IPLogFormConvex (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ (lam : ℝ) (φ : ℝ → ℝ), 0 < lam ∧ ContinuousOn φ (Set.Icc 0 1) ∧
    StrictMonoOn φ (Set.Icc 0 1) ∧ φ 0 = 0 ∧ φ 1 = 1 ∧ StrictConvexOn ℝ (Set.Icc 0 1) φ ∧
    IPSumForm C I 𝒟 φ fun y => lam * Real.logb 2 y

end SafeAgents
