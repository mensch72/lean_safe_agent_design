import SafeAgents.Power.Axioms.P5aExpSatTick
import Trial.Power.LevelCEnd

/-!
# Trial: If scaling all capabilities keeps the order of present power, its sum is of exponentials

The claims `FindingP5aExpSM` (`Trial/Power/SemiMarkovReadings.lean`) and `FindingP5aExpWC`
(`Trial/Power/TickReadings.lean`) say: under weak coverage, (P5a) with the additive form (A-P) and
formula (2) for the individual power leaves the function `f` of (A-P) affine, `a x + b`, or
exponential, `a e^(r x) + b`.  **Both hold** (`findingP5aExpSM`, `findingP5aExpWC`), and not
emptily.  They are not sharp:

* (P5a) as stated (`AxiomP5aSM`, `AxiomP5aTick`) compares situations with different numbers of
  counted humans.  So `f` is `a e^(r x)`, without the affine case (except for constants) and without
  an additive constant (`FindingP5aExpSMSharp`, `FindingP5aExpWCSharp`), and every such `f` occurs
  (`findingP5aExpSM_iff`, `findingP5aExpWC_iff`).
* The conclusion of the claims belongs to (P5a) between situations with equally many counted
  humans (`AxiomP5aSMEq`, `AxiomP5aTickEq`; `FindingP5aExpSMEq`, `FindingP5aExpWCEq`), where every
  such `f` occurs (`findingP5aExpSMEq_iff`, `findingP5aExpWCEq_iff`).
* The hypothesis of the claims that the realised profiles are closed under common shifts is not
  needed; it holds by the gadgets (`P5aExp.sm_pair`, `P5aExp.tick_pair`).

With the claims hold their restatements by the axioms of the level C with the steps read at the end
of the event (`Trial/Power/LevelCEnd.lean`): `FindingP5aExpSMCDtEnd`, `FindingP5aExpSMCFtEnd`,
`FindingP5aExpWCCDtEnd`, `FindingP5aExpWCCDtrEnd`.

For the user's review: the definitions `AxiomP5aSMEq`, `AxiomP5aTickEq` and the four claims
`FindingP5aExpSMSharp`, `FindingP5aExpWCSharp`, `FindingP5aExpSMEq`, `FindingP5aExpWCEq`.

**Status**: every claim of this file is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-! ### The claims as stated -/

/-- **`FindingP5aExpSM` holds** [proved]: by `P5aExp.sm_exp_of_pow` the function `f` is even
`a e^(r x)`; the hypothesis on the shifts of the realised profiles is not used.

It has no parameters; the result is the claim `FindingP5aExpSM`. -/
theorem findingP5aExpSM : FindingP5aExpSM := fun _ _ _ _ _ hC hI hP h5 _ =>
  P5aExp.shape_of_exp (P5aExp.sm_exp_of_pow hC hI hP h5)

/-- **`FindingP5aExpWC` holds** [proved]: by `P5aExp.tick_exp_of_pow` the function `f` is even
`a e^(r x)`; the hypothesis on the shifts of the realised profiles is not used.

It has no parameters; the result is the claim `FindingP5aExpWC`. -/
theorem findingP5aExpWC : FindingP5aExpWC := fun _ _ _ _ _ hC hI hP h5 _ =>
  P5aExp.shape_of_exp (P5aExp.tick_exp_of_pow hC hI hP h5)

/-- **`FindingP5aExpSMCDtEnd` holds** [proved]: it follows from `FindingP5aExpSM`.

It has no parameters; the result is the claim `FindingP5aExpSMCDtEnd`. -/
theorem findingP5aExpSMCDtEnd : FindingP5aExpSMCDtEnd :=
  findingP5aExpSMCDtEnd_of_form findingP5aExpSM

/-- **`FindingP5aExpSMCFtEnd` holds** [proved]: it follows from `FindingP5aExpSM`.

It has no parameters; the result is the claim `FindingP5aExpSMCFtEnd`. -/
theorem findingP5aExpSMCFtEnd : FindingP5aExpSMCFtEnd :=
  findingP5aExpSMCFtEnd_of_form findingP5aExpSM

/-- **`FindingP5aExpWCCDtrEnd` holds** [proved]: it follows from `FindingP5aExpWC`.

It has no parameters; the result is the claim `FindingP5aExpWCCDtrEnd`. -/
theorem findingP5aExpWCCDtrEnd : FindingP5aExpWCCDtrEnd :=
  findingP5aExpWCCDtrEnd_of_form findingP5aExpWC

/-- **`FindingP5aExpWCCDtEnd` holds** [proved]: the capability need not have the power form, which
(CD-t) does not give on the Tick domain (`not_tickFirstTheoremGACPowEnd`); the general form of the
first theorem of the level C is enough (`P5aExp.tick_exp_of_axioms`).

It has no parameters; the result is the claim `FindingP5aExpWCCDtEnd`. -/
theorem findingP5aExpWCCDtEnd : FindingP5aExpWCCDtEnd :=
  fun hQL _ _ _ _ _ h1 h2 h3 h4 h5 _ hI hP h5a _ =>
    P5aExp.shape_of_exp (P5aExp.tick_exp_of_axioms hQL h1 h2 h3 h4 h5 hI hP h5a)

/-! ### The sharp conclusion for (P5a) as stated -/

/-- **`FindingP5aExpSM` with the sharp conclusion** (new, for the user's review): (P5a) with (A-P)
and formula (2) leaves `f x = a e^(r x)`; the affine `f` with a slope and the additive constant do
not occur, since (P5a) compares situations with different numbers of counted humans.  Status
[proved] (`findingP5aExpSMSharp`).

The claim has no parameters; inside it, for every capability object `C`, individual power `I`,
aggregate `P` and functions `f`, `F` over ℝ, the hypotheses are: `C` has the form `SMGACPowForm`,
`I` is formula (2), `P` has the sum form (A-P) with `f` and `F`, and (P5a) holds.  The result is a
proposition. -/
def FindingP5aExpSMSharp : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (f F : ℝ → ℝ), SMGACPowForm C →
    SMIPPaperForm C I → SMPPSumForm I P f F → AxiomP5aSM C P →
    ∃ a r : ℝ, ∀ x, f x = a * Real.exp (r * x)

/-- **`FindingP5aExpSMSharp` holds** [proved]: by `P5aExp.sm_exp_of_pow`.

It has no parameters; the result is the claim `FindingP5aExpSMSharp`. -/
theorem findingP5aExpSMSharp : FindingP5aExpSMSharp := fun _ _ _ _ _ hC hI hP h5 =>
  P5aExp.sm_exp_of_pow hC hI hP h5

/-- **`FindingP5aExpWC` with the sharp conclusion** (new, for the user's review): on the Tick domain
(P5a) with (A-P) and formula (2) leaves `f x = a e^(r x)`, as in `FindingP5aExpSMSharp`.  Status
[proved] (`findingP5aExpWCSharp`).

The claim has no parameters; inside it, for every capability object `C`, individual power `I`,
aggregate `P` and functions `f`, `F` over ℝ, the hypotheses are: `C` has the form `TickGACPowForm`,
`I` is formula (2), `P` has the sum form (A-P) with `f` and `F`, and (P5a) holds.  The result is a
proposition. -/
def FindingP5aExpWCSharp : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (f F : ℝ → ℝ), TickGACPowForm C →
    TickIPPaperForm C I → TickPPSumForm I P f F → AxiomP5aTick C P →
    ∃ a r : ℝ, ∀ x, f x = a * Real.exp (r * x)

/-- **`FindingP5aExpWCSharp` holds** [proved]: by `P5aExp.tick_exp_of_pow`.

It has no parameters; the result is the claim `FindingP5aExpWCSharp`. -/
theorem findingP5aExpWCSharp : FindingP5aExpWCSharp := fun _ _ _ _ _ hC hI hP h5 =>
  P5aExp.tick_exp_of_pow hC hI hP h5

/-- **The hypotheses of `FindingP5aExpSM` are satisfiable, and leave exactly the functions
`a e^(r x)`** [proved]: some objects meet them with the function `f` if and only if `f` is one of
these (`P5aExp.sm_exp_iff`; the objects are `levelCEndGAC 1`, `P5aExp.ldIP`, `P5aExp.aggPP`).

* `f`: the function

The result is that equivalence. -/
theorem findingP5aExpSM_iff (f : ℝ → ℝ) :
    (∃ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (F : ℝ → ℝ), SMGACPowForm C ∧
      SMIPPaperForm C I ∧ SMPPSumForm I P f F ∧ AxiomP5aSM C P ∧
      ∀ (m : Multiset ℝ) (v δ : ℝ), SMPPAt I P m v → δ < 0 →
        ∃ w, SMPPAt I P (m.map fun a => a + δ) w) ↔
    ∃ a r : ℝ, ∀ x, f x = a * Real.exp (r * x) :=
  P5aExp.sm_exp_iff f

/-- **The hypotheses of `FindingP5aExpWC` are satisfiable, and leave exactly the functions
`a e^(r x)`** [proved]: some objects meet them with the function `f` if and only if `f` is one of
these (`P5aExp.tick_exp_iff`, with the objects of `findingP5aExpSM_iff`).

* `f`: the function

The result is that equivalence. -/
theorem findingP5aExpWC_iff (f : ℝ → ℝ) :
    (∃ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (F : ℝ → ℝ), TickGACPowForm C ∧
      TickIPPaperForm C I ∧ TickPPSumForm I P f F ∧ AxiomP5aTick C P ∧
      ∀ (m : Multiset ℝ) (v δ : ℝ), TickPPAt I P m v → δ < 0 →
        ∃ w, TickPPAt I P (m.map fun a => a + δ) w) ↔
    ∃ a r : ℝ, ∀ x, f x = a * Real.exp (r * x) :=
  P5aExp.tick_exp_iff f

/-! ### (P5a) between situations with equally many counted humans -/

/-- **(P5a) on the SemiMarkov domain between situations with equally many counted humans** (new,
for the user's review): `AxiomP5aSM` with the further hypothesis that `σ` and `σ'` count equally
many humans.  Inside: `σ`, `σ'` are admissible situations with unit weights and counted humans, the
capabilities at `x₁` are `γ` times those at `x₂` (and at `x₁'` those at `x₂'`), `γ ∈ (0, 1)`.

* `K`: the scalars (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: ordered-field scalars
* `C`: the capability object
* `P`: the aggregate object

The result is the axiom, a proposition. -/
def AxiomP5aSMEq {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (C : GACObject K)
    (P : PPObject K) : Prop :=
  ∀ (σ : SemiMarkovSit K) (x₁ x₂ : σ.X) (σ' : SemiMarkovSit K) (x₁' x₂' : σ'.X) (γ : K),
    σ.Adm → σ'.Adm → σ.Unit → σ'.Unit → σ.humans ≠ [] → σ'.humans ≠ [] →
    σ.humans.length = σ'.humans.length → 0 < γ → γ < 1 →
    (∀ h ∈ σ.humans, ∀ g, (σ.H.goals h).carrier g →
      σ.capv C h g x₁ = γ * σ.capv C h g x₂) →
    (∀ h ∈ σ'.humans, ∀ g, (σ'.H.goals h).carrier g →
      σ'.capv C h g x₁' = γ * σ'.capv C h g x₂') →
    σ.ppv P x₂ < σ'.ppv P x₂' → σ.ppv P x₁ < σ'.ppv P x₁'

/-- **`FindingP5aExpSM` for equally many counted humans** (new, for the user's review): the weaker
(P5a) `AxiomP5aSMEq` leaves `f` affine or exponential, with an additive constant, the conclusion of
`FindingP5aExpSM`.  Status [proved] (`findingP5aExpSMEq`).

The claim has no parameters; inside it, for every capability object `C`, individual power `I`,
aggregate `P` and functions `f`, `F` over ℝ, the hypotheses are: `C` has the form `SMGACPowForm`,
`I` is formula (2), `P` has the sum form (A-P) with `f` and `F`, and (P5a) holds between situations
with equally many counted humans.  The result is a proposition. -/
def FindingP5aExpSMEq : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (f F : ℝ → ℝ), SMGACPowForm C →
    SMIPPaperForm C I → SMPPSumForm I P f F → AxiomP5aSMEq C P →
    ∃ a b r : ℝ, a ≠ 0 ∧ ((∀ x, f x = a * x + b) ∨ ∀ x, f x = a * Real.exp (r * x) + b)

/-- **`FindingP5aExpSMEq` holds** [proved]: by `P5aExp.sm_affine_or_exp`.

It has no parameters; the result is the claim `FindingP5aExpSMEq`. -/
theorem findingP5aExpSMEq : FindingP5aExpSMEq := by
  rintro C I P f F hC ⟨lam, ζ, hlam, hζ, hI⟩ hP h5
  obtain ⟨hF, hmem⟩ := P5aExp.smForm_of_pow hC
  exact P5aExp.sm_affine_or_exp hF hmem hlam (zero_lt_one.trans hζ) hI hP h5

/-- **(P5a) on the Tick domain between situations with equally many counted humans** (new, for the
user's review): `AxiomP5aTick` with the further hypothesis that `σ` and `σ'` count equally many
humans.  Inside: `σ`, `σ'` are admissible situations with counted humans, the capabilities at `x₁`
are `γ` times those at `x₂` (and at `x₁'` those at `x₂'`), `γ ∈ (0, 1)`.

* `K`: the scalars (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: ordered-field scalars
* `C`: the capability object
* `P`: the aggregate object

The result is the axiom, a proposition. -/
def AxiomP5aTickEq {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (C : GACObject K)
    (P : PPObject K) : Prop :=
  ∀ (σ : TickSit K) (x₁ x₂ : σ.X) (σ' : TickSit K) (x₁' x₂' : σ'.X) (γ : K),
    σ.Adm → σ'.Adm → σ.humans ≠ [] → σ'.humans ≠ [] →
    σ.humans.length = σ'.humans.length → 0 < γ → γ < 1 →
    (∀ h ∈ σ.humans, ∀ g, (σ.H.goals h).carrier g →
      σ.capv C h g x₁ = γ * σ.capv C h g x₂) →
    (∀ h ∈ σ'.humans, ∀ g, (σ'.H.goals h).carrier g →
      σ'.capv C h g x₁' = γ * σ'.capv C h g x₂') →
    σ.ppv P x₂ < σ'.ppv P x₂' → σ.ppv P x₁ < σ'.ppv P x₁'

/-- **`FindingP5aExpWC` for equally many counted humans** (new, for the user's review): the weaker
(P5a) `AxiomP5aTickEq` leaves `f` affine or exponential, with an additive constant, the conclusion
of `FindingP5aExpWC`.  Status [proved] (`findingP5aExpWCEq`).

The claim has no parameters; inside it, for every capability object `C`, individual power `I`,
aggregate `P` and functions `f`, `F` over ℝ, the hypotheses are: `C` has the form `TickGACPowForm`,
`I` is formula (2), `P` has the sum form (A-P) with `f` and `F`, and (P5a) holds between situations
with equally many counted humans.  The result is a proposition. -/
def FindingP5aExpWCEq : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (f F : ℝ → ℝ), TickGACPowForm C →
    TickIPPaperForm C I → TickPPSumForm I P f F → AxiomP5aTickEq C P →
    ∃ a b r : ℝ, a ≠ 0 ∧ ((∀ x, f x = a * x + b) ∨ ∀ x, f x = a * Real.exp (r * x) + b)

/-- **`FindingP5aExpWCEq` holds** [proved]: by `P5aExp.tick_affine_or_exp`.

It has no parameters; the result is the claim `FindingP5aExpWCEq`. -/
theorem findingP5aExpWCEq : FindingP5aExpWCEq := by
  rintro C I P f F hC ⟨lam, ζ, hlam, hζ, hI⟩ hP h5
  obtain ⟨hF, hmem⟩ := P5aExp.tickForm_of_pow hC
  exact P5aExp.tick_affine_or_exp hF hmem hlam (zero_lt_one.trans hζ) hI hP h5

/-- **The hypotheses of `FindingP5aExpSMEq` are satisfiable, and leave exactly the functions of its
conclusion** [proved]: `a x + b` and `a e^(r x) + b` (`P5aExp.sm_affine_or_exp_iff`).

* `f`: the function

The result is that some objects meet the hypotheses with the function `f` if and only if `f` is one
of these. -/
theorem findingP5aExpSMEq_iff (f : ℝ → ℝ) :
    (∃ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (F : ℝ → ℝ), SMGACPowForm C ∧
      SMIPPaperForm C I ∧ SMPPSumForm I P f F ∧ AxiomP5aSMEq C P ∧
      ∀ (m : Multiset ℝ) (v δ : ℝ), SMPPAt I P m v → δ < 0 →
        ∃ w, SMPPAt I P (m.map fun a => a + δ) w) ↔
    ∃ a b r : ℝ, a ≠ 0 ∧ ((∀ x, f x = a * x + b) ∨ ∀ x, f x = a * Real.exp (r * x) + b) :=
  P5aExp.sm_affine_or_exp_iff f

/-- **The hypotheses of `FindingP5aExpWCEq` are satisfiable, and leave exactly the functions of its
conclusion** [proved]: `a x + b` and `a e^(r x) + b` (`P5aExp.tick_affine_or_exp_iff`).

* `f`: the function

The result is that some objects meet the hypotheses with the function `f` if and only if `f` is one
of these. -/
theorem findingP5aExpWCEq_iff (f : ℝ → ℝ) :
    (∃ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (F : ℝ → ℝ), TickGACPowForm C ∧
      TickIPPaperForm C I ∧ TickPPSumForm I P f F ∧ AxiomP5aTickEq C P ∧
      ∀ (m : Multiset ℝ) (v δ : ℝ), TickPPAt I P m v → δ < 0 →
        ∃ w, TickPPAt I P (m.map fun a => a + δ) w) ↔
    ∃ a b r : ℝ, a ≠ 0 ∧ ((∀ x, f x = a * x + b) ∨ ∀ x, f x = a * Real.exp (r * x) + b) :=
  P5aExp.tick_affine_or_exp_iff f

end SafeAgents
