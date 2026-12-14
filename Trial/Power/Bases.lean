import Trial.Power.Axioms.L
import SafeAgents.Power.Metrics

/-!
# Trial: robot-policy bases of C and of L (rulings 63 and 69)

The specification is `notes/robot-policy-bases.md`.  A *basis* fixes the behaviour of the AI
players under which a value is computed: the planned policy itself (the EMPO paper's basis), a
reference policy (passive), the worst case (adversarial), or the planned policy left for a fixed
alternative at most once and for good, with a probability per unit of time (switching).

* **Bases that are maps** are operations on objects (`RoundGACObject.planned`, `.passive`,
  `.switching`; `RoundLBasis.planned`, `.passive`, `.switching`), so every reading of part (e)
  applies to the candidate they give.
* **Bases that are worst cases** are named properties relating two objects: `B` is adversarial
  for `C` if it takes the least value wherever one exists (`RoundGACObject.IsAdversarialOf`,
  `.IsSwitchEvilOf`, `RoundLPObject.IsAdversarialOf`, `GACObject.IsAdversarialOf`).  Over a
  generic ordered field a least value over randomised policies need not exist; the forms over a
  finite list of policies (`adversarialOver`) and over the real numbers (`adversarialInf`) are
  defined beside it.
* **The switch flag** is a component of the state of the computation (`RoundModel.withSwitch`).
  On the general layer the probability of staying unswitched during a move is the discount
  weight of its wait at the switch rate (`switchStay`); an event with no wait, or of duration 0,
  carries no switch (`switchStay_none`, `switchStay_fixed_zero`).
* **The minimiser reads the AI players' information states** (ruling 65): on the general layer the
  minimum ranges over the profiles that are policies, which are laws per event type and information
  state. On the Round domain the robot's policy reads the state, the special case.  The state-wise
  minimum of the library is a lower bound (`gacMinOver_le_profile`, stated).
* By ruling 74 (c) the switching basis is the only model of the hedge against a robot that turns
  adversarial or stops acting; no other form of it is defined here.
* *14 December 2026, ruling 57* (`notes/model-design.md`, Section 8.1a): on the general layer the
  rule is a part of the object.  `GACObject.passive` keeps the rule of `C`;
  `GACObject.IsAdversarialOf` compares the values of `B` and `C` without a rule argument and asks
  that `B` has the rule of `C` (before, both were evaluated at one rule given as an input), a
  change of scope.  The bases on the Round domain are unchanged.

The readings of level C and L in `Trial/Power/Axioms/` are those for the planned basis
(`forBasisC_planned`, `lpAtB_planned`, `axiomL1aB_planned`, `axiomL1bB_planned`).
-/

namespace SafeAgents

variable {K : Type} {n : ℕ}

/-! ### Reference policies and the switch flag on the Round domain -/

/-- **a reference policy of the AI players** on the Round domain: a policy of the robot for every
model.  It is arbitrary; "doing nothing" is one choice of it. -/
abbrev RoundReference (K : Type) : Type 1 :=
  ∀ ⦃n : ℕ⦄ ⦃St Ar Ah Γ : Type⦄, RoundModel n St Ar Ah Γ K → St → FinDist K Ar

/-- the reference policy is a policy of every model -/
def RoundReference.IsPolicy [Semiring K] [PartialOrder K] (ρ : RoundReference K) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃St Ar Ah Γ : Type⦄ (M : RoundModel n St Ar Ah Γ K),
    SafeAgents.IsPolicy M.robotMenu (ρ M)

/-- **a list of policies of the robot for every model** (the form (ii) of the least value) -/
abbrev RoundPolicyList (K : Type) : Type 1 :=
  ∀ ⦃n : ℕ⦄ ⦃St Ar Ah Γ : Type⦄, RoundModel n St Ar Ah Γ K → List (St → FinDist K Ar)

namespace RoundModel

variable {St Ar Ah Γ : Type}

/-- **the model with the switch flag**: the states are pairs of a state and the flag (`true`:
the switch has happened).  A step from an unswitched state lands at a switched copy with
probability `p` and at an unswitched one with `1 − p`; a step from a switched state stays
switched.  Menus, goals, believed behaviour and rank read the first component; the weight sits on
the unswitched states.  Each step of the Round domain takes one unit of time, so `p` is the
probability per unit of time. -/
def withSwitch [Ring K] (M : RoundModel n St Ar Ah Γ K) (p : K) :
    RoundModel n (St × Bool) Ar Ah Γ K where
  terminal := fun x => M.terminal x.1
  robotMenu := fun x => M.robotMenu x.1
  humanMenu := fun h x => M.humanMenu h x.1
  trans := fun x a as => (M.trans x.1 a as).bind fun s' =>
    if x.2 then FinDist.pure (s', true) else ⟨[((s', true), p), ((s', false), 1 - p)]⟩
  rank := fun x => M.rank x.1
  goals := M.goals
  target := fun g x => M.target g x.1
  cond := fun h g x => M.cond h g x.1
  joint := fun x => M.joint x.1
  weight := M.weight.map fun s => (s, false)

/-- **the switching behaviour**: the planned policy `πr` at unswitched states, the alternative
`α` at switched ones -/
def switchPolicy (πr α : St → FinDist K Ar) : St × Bool → FinDist K Ar :=
  fun x => if x.2 then α x.1 else πr x.1

/-- **the law of the trajectories under switching**, read on the original states: from `s`
unswitched, under the switching behaviour, with the believed behaviour of the humans without a
goal -/
def switchLaw [Ring K] (M : RoundModel n St Ar Ah Γ K) (p : K) (πr α : St → FinDist K Ar)
    (s : St) : FinDist K (List St) :=
  ((M.withSwitch p).restLaw (switchPolicy πr α) (M.withSwitch p).joint (s, false)).map
    (List.map Prod.fst)

end RoundModel

/-! ### The bases of C on the Round domain -/

namespace RoundGACObject

/-- **the planned basis**: the object itself, evaluated under the planned policy -/
def planned (C : RoundGACObject K) : RoundGACObject K := C

/-- **the passive basis** for the reference policy `ρ`: the value under `ρ`, whatever the
planned policy -/
def passive (C : RoundGACObject K) (ρ : RoundReference K) : RoundGACObject K :=
  ⟨fun {_ _ _ _ _} M _ h g s => C.val M (ρ M) h g s⟩

/-- **the switching basis to the reference policy** ("defunct"), with the probability `p` per
unit of time: the value on the model with the switch flag, under the switching behaviour, from
the unswitched copy of the state -/
def switching [Ring K] (C : RoundGACObject K) (p : K) (ρ : RoundReference K) : RoundGACObject K :=
  ⟨fun {_ _ _ _ _} M πr h g s =>
    C.val (M.withSwitch p) (RoundModel.switchPolicy πr (ρ M)) h g (s, false)⟩

/-- the values of `C` for `h`, `g` and `s` over the robot's policies of the model -/
def advValues [Semiring K] [PartialOrder K] {St Ar Ah Γ : Type} (C : RoundGACObject K)
    (M : RoundModel n St Ar Ah Γ K) (h : Fin n) (g : Γ) (s : St) : Set K :=
  (fun σ => C.val M σ h g s) '' {σ | IsPolicy M.robotMenu σ}

/-- **`B` is the adversarial basis of `C`** (ruling 69 (b)), in the form (i): for each human,
goal and state at which the values of `C` over the robot's policies have a least value, `B` takes
it; different goals may have different minimisers -/
def IsAdversarialOf [Semiring K] [PartialOrder K] (C B : RoundGACObject K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (h : Fin n) (g : Γ) (s : St) (v : K), IsLeast (C.advValues M h g s) v → B.val M πr h g s = v

/-- **`B` is the switching basis of `C` to an adversarial alternative** ("evil"), with the
probability `p` per unit of time: per human, goal and state, the least value over the
alternatives `σ` of the switching value (working default for the open point of ruling 69) -/
def IsSwitchEvilOf [Ring K] [PartialOrder K] (C B : RoundGACObject K) (p : K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (h : Fin n) (g : Γ) (s : St) (v : K),
    IsLeast ((fun σ => C.val (M.withSwitch p) (RoundModel.switchPolicy πr σ) h g (s, false)) ''
      {σ | IsPolicy M.robotMenu σ}) v → B.val M πr h g s = v

/-- **the form (ii)**: the least value over a list of policies given for every model (0 for an
empty list) -/
def adversarialOver [LinearOrder K] [Zero K] (C : RoundGACObject K) (Φ : RoundPolicyList K) :
    RoundGACObject K :=
  ⟨fun {_ _ _ _ _} M _ h g s => (((Φ M).map fun σ => C.val M σ h g s).min?).getD 0⟩

/-- **the form (iii)**: the infimum over the real numbers -/
noncomputable def adversarialInf (C : RoundGACObject ℝ) : RoundGACObject ℝ :=
  ⟨fun {_ _ _ _ _} M _ h g s => sInf (C.advValues M h g s)⟩

/-- the infimum is the adversarial basis in the form (i) -/
theorem adversarialInf_isAdversarial (C : RoundGACObject ℝ) :
    C.IsAdversarialOf C.adversarialInf :=
  fun _ _ _ _ _ _ hv => hv.csInf_eq

end RoundGACObject

/-- **a reading of level C for a basis**: the reading `A` of the candidate that the basis `β`
gives -/
def ForBasisC (A : RoundGACObject K → RoundDomain K → Prop)
    (β : RoundGACObject K → RoundGACObject K) (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  A (β C) 𝒟

/-- **the readings of level C are those of the planned basis** -/
theorem forBasisC_planned (A : RoundGACObject K → RoundDomain K → Prop) (C : RoundGACObject K)
    (𝒟 : RoundDomain K) : ForBasisC A RoundGACObject.planned C 𝒟 ↔ A C 𝒟 :=
  Iff.rfl

/-! ### The bases of the aggregation in L on the Round domain -/

/-- **a basis of the aggregation in L**: for every model, planned policy and state, the law of
the trajectories along which the values of T are aggregated -/
structure RoundLBasis (K : Type) where
  /-- the law of the trajectories -/
  law : ∀ {n : ℕ} {St Ar Ah Γ : Type}, RoundModel n St Ar Ah Γ K → (St → FinDist K Ar) → St →
    FinDist K (List St)

namespace RoundLBasis

/-- **the planned basis**: the law under the planned policy and the believed behaviour of the
humans without a goal -/
def planned [One K] [Mul K] : RoundLBasis K :=
  ⟨fun {_ _ _ _ _} M πr s => M.restLaw πr M.joint s⟩

/-- **the passive basis** for the reference policy `ρ` -/
def passive [One K] [Mul K] (ρ : RoundReference K) : RoundLBasis K :=
  ⟨fun {_ _ _ _ _} M _ s => M.restLaw (ρ M) M.joint s⟩

/-- **the switching basis to the reference policy** ("defunct"), with the probability `p` per
unit of time -/
def switching [Ring K] (p : K) (ρ : RoundReference K) : RoundLBasis K :=
  ⟨fun {_ _ _ _ _} M πr s => M.switchLaw p πr (ρ M) s⟩

end RoundLBasis

/-- **the candidate L of a statistic of laws with a basis**: `Φ` of the law of the values of T
over the basis's law of trajectories; T keeps its own basis of C (the planned policy) -/
noncomputable def RoundLPObject.ofLaw [Semiring K] (T : RoundTPObject K) (Φ : Meas K K → K)
    (β : RoundLBasis K) : RoundLPObject K :=
  ⟨fun {_ _ _ _ _} M πr who s => Φ (valueLaw (β.law M πr s) fun rest => T.val M πr who s rest)⟩

/-- **`B` is the adversarial basis of the statistic `Φ`** (ruling 69 (c)): at each state, the
least value over the robot's policies `σ` of `Φ` of the law of T under `σ`; one minimiser for the
whole aggregation from the state -/
def RoundLPObject.IsAdversarialOf [Semiring K] [PartialOrder K] (T : RoundTPObject K)
    (Φ : Meas K K → K) (B : RoundLPObject K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (who : List (Fin n)) (s : St) (v : K),
    IsLeast ((fun σ => Φ (valueLaw (M.restLaw σ M.joint s) fun rest => T.val M πr who s rest)) ''
      {σ | IsPolicy M.robotMenu σ}) v → B.val M πr who s = v

/-- **`B` is the switching basis of `Φ` to an adversarial alternative**, with the probability
`p` per unit of time: one minimiser of the alternative for the whole aggregation from the state
(working default for the open point of ruling 69) -/
def RoundLPObject.IsSwitchEvilOf [Ring K] [PartialOrder K] (T : RoundTPObject K)
    (Φ : Meas K K → K) (p : K) (B : RoundLPObject K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (who : List (Fin n)) (s : St) (v : K),
    IsLeast ((fun σ => Φ (valueLaw (M.switchLaw p πr σ s) fun rest => T.val M πr who s rest)) ''
      {σ | IsPolicy M.robotMenu σ}) v → B.val M πr who s = v

section Readings

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **`LPAt` with a basis**: in some admissible situation, the law of the value of T over the
basis's law of trajectories is `ℓ`, and the value of L is `v` -/
def LPAtB (T : RoundTPObject K) (L : RoundLPObject K) (𝒟 : RoundDomain K) (β : RoundLBasis K)
    (ℓ : Meas K K) (v : K) : Prop :=
  ∃ (n : ℕ) (St Ar Ah Γ : Type) (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (who : List (Fin n)) (s : St), Adm 𝒟 M πr ∧ who.Nodup ∧ who ≠ [] ∧
    valueLaw (β.law M πr s) (fun rest => T.val M πr who s rest) = ℓ ∧
    L.val M πr who s = v

omit [IsStrictOrderedRing K] in
/-- **the realised laws of L are those of the planned basis** -/
theorem lpAtB_planned (T : RoundTPObject K) (L : RoundLPObject K) (𝒟 : RoundDomain K) :
    LPAtB T L 𝒟 RoundLBasis.planned = LPAt T L 𝒟 :=
  rfl

/-- **Axiom (L1), reading (L1a), for a basis**: equal realised laws of T under the basis give
equal values of L -/
def AxiomL1aB (T : RoundTPObject K) (L : RoundLPObject K) (𝒟 : RoundDomain K) (β : RoundLBasis K) :
    Prop :=
  ∀ (ℓ : Meas K K) (v v' : K), LPAtB T L 𝒟 β ℓ v → LPAtB T L 𝒟 β ℓ v' → v = v'

/-- **Axiom (L1), reading (L1b), for a basis**: two situations of one model with the same law
of T under the basis have the same value of L -/
def AxiomL1bB (T : RoundTPObject K) (L : RoundLPObject K) (𝒟 : RoundDomain K) (β : RoundLBasis K) :
    Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (π₁ π₂ : St → FinDist K Ar)
    (who₁ who₂ : List (Fin n)) (s₁ s₂ : St), Adm 𝒟 M π₁ → Adm 𝒟 M π₂ →
    who₁.Nodup → who₁ ≠ [] → who₂.Nodup → who₂ ≠ [] →
    valueLaw (β.law M π₁ s₁) (fun rest => T.val M π₁ who₁ s₁ rest)
      = valueLaw (β.law M π₂ s₂) (fun rest => T.val M π₂ who₂ s₂ rest) →
    L.val M π₁ who₁ s₁ = L.val M π₂ who₂ s₂

omit [IsStrictOrderedRing K] in
/-- (L1a) for the planned basis is the reading (L1a) -/
theorem axiomL1aB_planned (T : RoundTPObject K) (L : RoundLPObject K) (𝒟 : RoundDomain K) :
    AxiomL1aB T L 𝒟 RoundLBasis.planned ↔ AxiomL1a T L 𝒟 :=
  Iff.rfl

omit [IsStrictOrderedRing K] in
/-- (L1b) for the planned basis is the reading (L1b) -/
theorem axiomL1bB_planned (T : RoundTPObject K) (L : RoundLPObject K) (𝒟 : RoundDomain K) :
    AxiomL1bB T L 𝒟 RoundLBasis.planned ↔ AxiomL1b T L 𝒟 :=
  Iff.rfl

omit [IsStrictOrderedRing K] in
/-- **the candidate of a statistic satisfies (L1a) for its own basis** -/
theorem RoundLPObject.ofLaw_axiomL1aB (T : RoundTPObject K) (Φ : Meas K K → K) (β : RoundLBasis K)
    (𝒟 : RoundDomain K) : AxiomL1aB T (RoundLPObject.ofLaw T Φ β) 𝒟 β := by
  rintro ℓ v v' ⟨_, _, _, _, _, M, πr, who, s, -, -, -, hℓ, rfl⟩
    ⟨_, _, _, _, _, M', πr', who', s', -, -, -, hℓ', rfl⟩
  show Φ _ = Φ _
  rw [hℓ, hℓ']

end Readings

/-! ### The general layer -/

/-- **a reference profile** of the modeller's own movers, for every world model -/
abbrev Reference (K : Type) : Type 1 :=
  ∀ ⦃S : GameSig⦄ ⦃X : Type⦄, WorldModel S X K → Profile S K

/-- **the passive basis on the general layer**: the value under the reference profile; the
discount rule is that of `C` (a basis changes the behaviour of the AI players, not the rule) -/
def GACObject.passive (C : GACObject K) (ρ : Reference K) : GACObject K where
  rule := C.rule
  val := fun {_ _ _ _} W H _ h g x => C.val W H (ρ W) h g x

/-- **`B` is the adversarial basis of `C` on the general layer** (rulings 65 and 69 (b)): `B` has
the rule of `C`, and its value is the least value of `C` over the profiles that are policies,
which are laws per event type and information state, so the minimiser reads the information
states of the movers it replaces.  (Before ruling 57 both were evaluated at one rule given as an
input; the clause on the rule takes its place.) -/
def GACObject.IsAdversarialOf [Semiring K] [PartialOrder K] (C B : GACObject K) : Prop :=
  (∀ {S : GameSig} {X : Type} (W : WorldModel S X K), B.rule W = C.rule W) ∧
  ∀ {S : GameSig} {Γ A X : Type} (W : WorldModel S X K) (H : HumanModel S (GoalSet Γ A X K) A X K)
    (π : Profile S K) (h : S.M) (g : Γ) (x : X) (v : K),
    IsLeast ((fun σ => C.val W H σ h g x) '' {σ : Profile S K | σ.IsPolicy}) v →
      B.val W H π h g x = v

/-- **the probability of staying unswitched during a wait**, for a switch with the rate and
factor function `sw` per unit of time: the discount weight of the wait at the switch rate
(`e^(−λd)` for a fixed duration `d`, `Λ / (Λ + λ)` for a clock of rate `Λ`) -/
def switchStay [Field K] (sw : Discount K) (l : WaitLaw K) : K :=
  sw.weight l

/-- **an event with no wait carries no switch** -/
theorem switchStay_none [Field K] (sw : Discount K) : switchStay sw WaitLaw.none = 1 := by
  simp [switchStay, Discount.weight, WaitLaw.discount, WaitLaw.weightOf, WaitLaw.none,
    FinDist.expect, FinDist.pure]

/-- **an event of duration 0 carries no switch**, where the factor of the duration 0 is 1 (over
the real numbers it is: `expFactor_zero`) -/
theorem switchStay_fixed_zero [Field K] (sw : Discount K) (h0 : sw.factor 0 = 1) :
    switchStay sw (WaitLaw.fixed 0) = 1 := by
  simp [switchStay, Discount.weight, WaitLaw.discount, WaitLaw.weightOf, WaitLaw.fixed,
    FinDist.expect, FinDist.pure, WaitPiece.discount, h0]

/-- **the state-wise minimum is a lower bound of the adversarial capability** (ruling 65): the
capability with the action stage of the modeller's own movers replaced by the minimum over their
menus at each state is at most the capability under every profile that is a policy.

Status: stated; the proof compares the two staged recursions state by state (every profile that is a
policy gives, at each state, a mixture of the actions of the menu). -/
theorem gacMinOver_le_profile [Field K] [LinearOrder K] [IsStrictOrderedRing K] {S : GameSig}
    {Γ A X : Type} (W : WorldModel S X K) (H : HumanModel S (GoalSet Γ A X K) A X K)
    (w : Move S X → K) (π σ : Profile S K) (h : S.M) (a : A) (tg : X → Bool) (x : X)
    (hW : W.WF) (hw : ∀ m, 0 ≤ w m) (hσ : σ.IsPolicy) :
    W.toEventGameForm.gacMinOver H.own w (H.aimed W.toEventGameForm π h a) tg (fun _ => 0) x
      ≤ W.toEventGameForm.gac w (H.aimed W.toEventGameForm σ h a) tg (fun _ => 0) x := by
  sorry

end SafeAgents
