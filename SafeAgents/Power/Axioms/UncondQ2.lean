import SafeAgents.Axiomatics.ClassicalProofsShift
import SafeAgents.Power.Axioms.FirstL

/-!
# Corollaries without the named hypothesis Q2

Q2 (`InvariantGeneratorShift`) is proved (`invariantGeneratorShift_holds`,
`SafeAgents/Axiomatics/ClassicalProofsShift`).  Each theorem here is a theorem of
`SafeAgents/Power/Axioms/FirstL.lean` applied to that proof, so that the hypothesis `hG`
disappears; Q1 for lotteries remains an argument (plan rule 8a).  The original theorems are
unchanged (ruling 112, variant).
-/

namespace SafeAgents

open Set

/-- `firstL_generator` without Q2.

* `T`, `L`: the objects of the levels T and L on the Round domain (implicit)
* `h1`: (L1a)
* `h4`: (L4a)
* `hreal`: every finite lottery on the real line has a value of `L`
* `f`, `F`: the generator and the outer function of the representation (implicit)
* `hfc`: `f` is continuous
* `hfm`: `f` is strictly increasing
* `hFm`: `F` is strictly increasing on the expectations of `f`
* `hrep`: the representation, `firstLOfLaw T L ℓ = F (E_ℓ f)`

The result: `f` is `a x + b`, or `a e^{r x} + b`, or `-a e^{-r x} + b`, with `a, r > 0`. -/
theorem firstL_generator_uncond {T : RoundTPObject ℝ} {L : RoundLPObject ℝ}
    (h1 : AxiomL1a T L (roundDomain ℝ))
    (h4 : AxiomL4a T L (roundDomain ℝ))
    (hreal : ∀ ℓ ∈ finLotteries univ, ∃ v, LPAt T L (roundDomain ℝ) ℓ v) {f F : ℝ → ℝ}
    (hfc : ContinuousOn f univ) (hfm : StrictMonoOn f univ)
    (hFm : StrictMonoOn F ((fun ℓ : ℝ →₀ ℝ => ℓ.sum fun x w => w * f x) '' finLotteries univ))
    (hrep : ∀ ℓ ∈ finLotteries univ, firstLOfLaw T L ℓ = F (ℓ.sum fun x w => w * f x)) :
    (∃ a b : ℝ, 0 < a ∧ ∀ x, f x = a * x + b) ∨
      (∃ a b r : ℝ, 0 < a ∧ 0 < r ∧ ∀ x, f x = a * Real.exp (r * x) + b) ∨
      (∃ a b r : ℝ, 0 < a ∧ 0 < r ∧ ∀ x, f x = -a * Real.exp (-(r * x)) + b) :=
  firstL_generator invariantGeneratorShift_holds h1 h4 hreal hfc hfm hFm hrep

/-- `firstL_forms_pos` without Q2.

* `C`, `I`, `P`, `T`, `L`: the objects of the levels C, I, P, T and L on the Round domain
  (implicit)
* `hQ`: Q1 for lotteries (`QuasiArithRepLottery`)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a) and (C5a)
* `hIP`: the form of individual power (`IPLogForm`)
* `h7`: (I7-S)
* `hPP`: the form of the aggregate (`PPLogSumForm`)
* `hTP`: the form of trajectory-specific power (`TPThirdForm`)
* `l1`, `l2`, `l3`, `l4`: (L1a), (L2a), (L3c) and (L4a)
* `l4sc`: (L4-SC)
* `l5`: (L5-S)

The result: `L` is, as a function of the law, `λ E x`, or `λ log₂ E 2^{-ρ x}` with `ρ < 0`, or
`-λ log₂ E 2^{-ρ x}` with `ρ > 0`; `λ > 0`. -/
theorem firstL_forms_pos_uncond {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {P : RoundPPObject ℝ}
    {T : RoundTPObject ℝ} {L : RoundLPObject ℝ} (hQ : QuasiArithRepLottery)
    (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (h7 : AxiomI7S I (roundDomain ℝ))
    (hPP : PPLogSumForm I P (roundDomain ℝ)) (hTP : TPThirdForm P T (roundDomain ℝ))
    (l1 : AxiomL1a T L (roundDomain ℝ)) (l2 : AxiomL2a T L (roundDomain ℝ))
    (l3 : AxiomL3c T L (roundDomain ℝ)) (l4 : AxiomL4a T L (roundDomain ℝ))
    (l4sc : AxiomL4SC L (roundDomain ℝ)) (l5 : AxiomL5S L (roundDomain ℝ)) :
    (∃ lam : ℝ, 0 < lam ∧ LPOfLaw T L (roundDomain ℝ) fun ℓ => lam * ℓ.sum fun x w => w * x) ∨
    (∃ lam ρ : ℝ, 0 < lam ∧ ρ < 0 ∧ LPOfLaw T L (roundDomain ℝ) fun ℓ =>
      lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))) ∨
    (∃ lam ρ : ℝ, 0 < lam ∧ 0 < ρ ∧ LPOfLaw T L (roundDomain ℝ) fun ℓ =>
      -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))))) :=
  firstL_forms_pos hQ invariantGeneratorShift_holds h2 h3 h4 h5 hIP h7 hPP hTP l1 l2 l3 l4
    l4sc l5

/-- `firstL_forms` without Q2.

* `C`, `I`, `P`, `T`, `L`: the objects of the levels C, I, P, T and L on the Round domain
  (implicit)
* `hQ`: Q1 for lotteries (`QuasiArithRepLottery`)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a) and (C5a)
* `hIP`: the form of individual power (`IPLogForm`)
* `h7`: (I7-S)
* `hPP`: the form of the aggregate (`PPLogSumForm`)
* `hTP`: the form of trajectory-specific power (`TPThirdForm`)
* `l1`, `l2`, `l3`, `l4`: (L1a), (L2a), (L3c) and (L4a)
* `l4sc`: (L4-SC)
* `l5`: (L5-S)

The result: `L` has `LPFirstForm`, `LPSecondForm` or `LPThirdForm`. -/
theorem firstL_forms_uncond {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {P : RoundPPObject ℝ}
    {T : RoundTPObject ℝ} {L : RoundLPObject ℝ} (hQ : QuasiArithRepLottery)
    (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (h7 : AxiomI7S I (roundDomain ℝ))
    (hPP : PPLogSumForm I P (roundDomain ℝ)) (hTP : TPThirdForm P T (roundDomain ℝ))
    (l1 : AxiomL1a T L (roundDomain ℝ)) (l2 : AxiomL2a T L (roundDomain ℝ))
    (l3 : AxiomL3c T L (roundDomain ℝ)) (l4 : AxiomL4a T L (roundDomain ℝ))
    (l4sc : AxiomL4SC L (roundDomain ℝ)) (l5 : AxiomL5S L (roundDomain ℝ)) :
    LPFirstForm T L (roundDomain ℝ) ∨ LPSecondForm T L (roundDomain ℝ) ∨
      LPThirdForm T L (roundDomain ℝ) :=
  firstL_forms hQ invariantGeneratorShift_holds h2 h3 h4 h5 hIP h7 hPP hTP l1 l2 l3 l4
    l4sc l5

/-- `firstL_forms_RA` without Q2.

* `C`, `I`, `P`, `T`, `L`: the objects of the levels C, I, P, T and L on the Round domain
  (implicit)
* `hQ`: Q1 for lotteries (`QuasiArithRepLottery`)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a) and (C5a)
* `hIP`: the form of individual power (`IPLogForm`)
* `h7`: (I7-S)
* `hPP`: the form of the aggregate (`PPLogSumForm`)
* `hTP`: the form of trajectory-specific power (`TPThirdForm`)
* `l1`, `l2`, `l3`, `l4`: (L1a), (L2a), (L3c) and (L4a)
* `l4sc`: (L4-SC)
* `l5`: (L5-S)
* `lRA`: (L-RA)

The result: `L` is, as a function of the law, `-λ log₂ E 2^{-ρ x}` with `λ, ρ > 0`. -/
theorem firstL_forms_RA_uncond {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {P : RoundPPObject ℝ}
    {T : RoundTPObject ℝ} {L : RoundLPObject ℝ} (hQ : QuasiArithRepLottery)
    (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (h7 : AxiomI7S I (roundDomain ℝ))
    (hPP : PPLogSumForm I P (roundDomain ℝ)) (hTP : TPThirdForm P T (roundDomain ℝ))
    (l1 : AxiomL1a T L (roundDomain ℝ)) (l2 : AxiomL2a T L (roundDomain ℝ))
    (l3 : AxiomL3c T L (roundDomain ℝ)) (l4 : AxiomL4a T L (roundDomain ℝ))
    (l4sc : AxiomL4SC L (roundDomain ℝ)) (l5 : AxiomL5S L (roundDomain ℝ))
    (lRA : AxiomLRA T L (roundDomain ℝ)) :
    ∃ lam ρ : ℝ, 0 < lam ∧ 0 < ρ ∧ LPOfLaw T L (roundDomain ℝ) fun ℓ =>
      -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))) :=
  firstL_forms_RA hQ invariantGeneratorShift_holds h2 h3 h4 h5 hIP h7 hPP hTP l1 l2 l3 l4
    l4sc l5 lRA

/-- `firstL_forms_T4` without Q2.

* `C`, `I`, `P`, `T`, `L`: the objects of the levels C, I, P, T and L on the Round domain
  (implicit)
* `hQ`: Q1 for lotteries (`QuasiArithRepLottery`)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a) and (C5a)
* `hIP`: the form of individual power (`IPLogForm`)
* `h7`: (I7-S)
* `hPP`: the form of the aggregate (`PPLogSumForm`)
* `hTP`: the form of trajectory-specific power (`TPThirdForm`)
* `l1`, `l2`, `l3`, `l4`: (L1a), (L2a), (L3c) and (L4a)
* `l4sc`: (L4-SC)
* `l5`: (L5-S)
* `lT4`: (L-T4)

The result: `L` has `LPThirdForm`. -/
theorem firstL_forms_T4_uncond {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {P : RoundPPObject ℝ}
    {T : RoundTPObject ℝ} {L : RoundLPObject ℝ} (hQ : QuasiArithRepLottery)
    (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (h7 : AxiomI7S I (roundDomain ℝ))
    (hPP : PPLogSumForm I P (roundDomain ℝ)) (hTP : TPThirdForm P T (roundDomain ℝ))
    (l1 : AxiomL1a T L (roundDomain ℝ)) (l2 : AxiomL2a T L (roundDomain ℝ))
    (l3 : AxiomL3c T L (roundDomain ℝ)) (l4 : AxiomL4a T L (roundDomain ℝ))
    (l4sc : AxiomL4SC L (roundDomain ℝ)) (l5 : AxiomL5S L (roundDomain ℝ))
    (lT4 : AxiomLT4 T L (roundDomain ℝ)) :
    LPThirdForm T L (roundDomain ℝ) :=
  firstL_forms_T4 hQ invariantGeneratorShift_holds h2 h3 h4 h5 hIP h7 hPP hTP l1 l2 l3 l4
    l4sc l5 lT4

end SafeAgents
