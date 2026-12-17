import SafeAgents.Models.Domains.Basic
import SafeAgents.Power.Axioms.Common
import SafeAgents.Power.Axioms.Gadgets
import SafeAgents.Power.Axioms.Objects

/-!
# The axioms (T1) to (T8) of trajectory-specific aggregate power

The predicates take `P : RoundPPObject K`, `T : RoundTPObject K`, a domain, and `C : RoundGACObject
K` for (T7c). In the EMPO paper, (T1) makes T a function `Φ` of the sequence of the values of P
along the trajectory, and (T2), (T3), (T5), (T6), (T7) are stated for `Φ`. Here `Φ(x) = v` is the
relation `TPAt P T 𝒟 x v`: some possible trajectory of some admissible situation has the sequence
`x` of values of `P` and the value `v` of `T`.

Moved from `Trial/Power/Axioms/T.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with names,
statements, proofs and documentation comments unchanged. Specification: plan task 2.1 (e), level T.
-/

namespace SafeAgents

/- `K`: the scalars, an ordered field (`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`); it
is an argument of every declaration below. -/
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the values of present aggregate power along the trajectory that starts in `s` and continues
with `rest`: the list `[P(s), P(s₁), …, P(s_k)]` for `rest = [s₁, …, s_k]`.

* `K`: the scalars
* `P`: the object of present aggregate power on the Round domain
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions, the goal labels
* `M`: the model of the Round domain
* `πr`: the robot's policy
* `who`: the counted humans
* `s`: the start state
* `rest`: the later states of the trajectory

The result is the list of the values of `P`, one per state. -/
def ppSeq (P : RoundPPObject K) {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K)
    (πr : St → FinDist K Ar) (who : List (Fin n)) (s : St) (rest : List St) : List K :=
  (s :: rest).map fun s' => P.val M πr who s'

/-- **Trajectory-specific power against the sequence of present aggregate power, as far as the
models of the domain realise it.**  `TPAt P T 𝒟 xs v`: in some admissible situation, for some
list of counted humans (no repetitions, not empty), some possible trajectory (up to a terminal
state) has the sequence `xs` of values of `P` and the value `v` of `T`.  In a formula:
`∃ M πr who s rest` with `Adm 𝒟 M πr`, `who` without repetitions and not empty,
`M.IsPlay s rest`, `ppSeq P M πr who s rest = xs` and `T(s, rest) = v`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain
* `xs`: the sequence of values of `P`
* `v`: the value of `T`

The result is that proposition (the relation `Φ(xs) = v` of the module docstring). -/
def TPAt (P : RoundPPObject K) (T : RoundTPObject K) (𝒟 : RoundDomain K) (xs : List K)
    (v : K) : Prop :=
  ∃ (n : ℕ) (St Ar Ah Γ : Type) (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (who : List (Fin n)) (s : St) (rest : List St),
    Adm 𝒟 M πr ∧ who.Nodup ∧ who ≠ [] ∧ M.IsPlay s rest ∧
    ppSeq P M πr who s rest = xs ∧ T.val M πr who s rest = v

/-- `TPAt` for the trajectories that have positive probability under the robot's policy and the
believed behaviour without a goal, `M.joint`: as `TPAt`, with `M.IsPlay s rest` replaced by
`0 < P(rest | s)` under `M.restLaw πr M.joint s`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `𝒟`: the domain
* `xs`: the sequence of values of `P`
* `v`: the value of `T`

The result is that proposition. -/
def TPAtProb (P : RoundPPObject K) (T : RoundTPObject K) (𝒟 : RoundDomain K) (xs : List K)
    (v : K) : Prop :=
  ∃ (n : ℕ) (St Ar Ah Γ : Type) (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (who : List (Fin n)) (s : St) (rest : List St),
    Adm 𝒟 M πr ∧ who.Nodup ∧ who ≠ [] ∧ 0 < (M.restLaw πr M.joint s).toFinsupp rest ∧
    ppSeq P M πr who s rest = xs ∧ T.val M πr who s rest = v

/-- `TPAt` for every list of states after `s`, possible or not: as `TPAt` without the clause
`M.IsPlay s rest`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `𝒟`: the domain
* `xs`: the sequence of values of `P`
* `v`: the value of `T`

The result is that proposition. -/
def TPAtAny (P : RoundPPObject K) (T : RoundTPObject K) (𝒟 : RoundDomain K) (xs : List K)
    (v : K) : Prop :=
  ∃ (n : ℕ) (St Ar Ah Γ : Type) (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (who : List (Fin n)) (s : St) (rest : List St),
    Adm 𝒟 M πr ∧ who.Nodup ∧ who ≠ [] ∧
    ppSeq P M πr who s rest = xs ∧ T.val M πr who s rest = v

/-! ### (T1) "momentism": four readings -/

/-- **Axiom (T1), reading (T1a)**: the trajectories are the possible ones of the game form, up
to a terminal state; one dependence `Φ` for all models: equal realised sequences of `P` give
equal values of `T`.  In a formula: `TPAt xs v ∧ TPAt xs v' → v = v'`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `𝒟`: the domain

The result is that proposition. -/
def AxiomT1a (P : RoundPPObject K) (T : RoundTPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (xs : List K) (v v' : K), TPAt P T 𝒟 xs v → TPAt P T 𝒟 xs v' → v = v'

/-- **Axiom (T1), reading (T1b)**: as (T1a), for the trajectories that have positive probability
under the robot's policy and the believed behaviour without a goal.  In a formula:
`TPAtProb xs v ∧ TPAtProb xs v' → v = v'`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `𝒟`: the domain

The result is that proposition. -/
def AxiomT1b (P : RoundPPObject K) (T : RoundTPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (xs : List K) (v v' : K), TPAtProb P T 𝒟 xs v → TPAtProb P T 𝒟 xs v' → v = v'

/-- **Axiom (T1), reading (T1c)**: as (T1a), for every list of states after a state, possible or
not.  In a formula: `TPAtAny xs v ∧ TPAtAny xs v' → v = v'`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `𝒟`: the domain

The result is that proposition. -/
def AxiomT1c (P : RoundPPObject K) (T : RoundTPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (xs : List K) (v v' : K), TPAtAny P T 𝒟 xs v → TPAtAny P T 𝒟 xs v' → v = v'

/-- **Axiom (T1), reading (T1d)**: one dependence for each model: two possible trajectories of
one model (under two policies, for two lists of counted humans) with the same sequence of `P`
have the same value of `T`.  In a formula: for every model `M` of `𝒟`, admissible robot
policies `π₁`, `π₂`, lists `who₁`, `who₂` of counted humans (no repetitions, not empty) and
possible trajectories `(s₁, rest₁)`, `(s₂, rest₂)`: equal sequences of `P` give equal values
`T.val M π₁ who₁ s₁ rest₁ = T.val M π₂ who₂ s₂ rest₂`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `𝒟`: the domain

The result is that proposition. -/
def AxiomT1d (P : RoundPPObject K) (T : RoundTPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (π₁ π₂ : St → FinDist K Ar)
    (who₁ who₂ : List (Fin n)) (s₁ s₂ : St) (rest₁ rest₂ : List St),
    Adm 𝒟 M π₁ → Adm 𝒟 M π₂ → who₁.Nodup → who₁ ≠ [] → who₂.Nodup → who₂ ≠ [] →
    M.IsPlay s₁ rest₁ → M.IsPlay s₂ rest₂ →
    ppSeq P M π₁ who₁ s₁ rest₁ = ppSeq P M π₂ who₂ s₂ rest₂ →
    T.val M π₁ who₁ s₁ rest₁ = T.val M π₂ who₂ s₂ rest₂

/-! ### (T2) continuity and monotonicity: two readings -/

/-- the continuity part of (T2): continuous jointly in the entries of realised sequences of one
length (`NearList`).  In a formula: if `TPAt xs v`, then for every `ε > 0` there is `δ > 0`
such that `TPAt ys v'` with `NearList δ xs ys` gives `|v' − v| < ε`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `𝒟`: the domain

The result is that proposition. -/
def TPContinuous (P : RoundPPObject K) (T : RoundTPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (xs : List K) (v : K), TPAt P T 𝒟 xs v → ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
    ∀ (ys : List K) (v' : K), TPAt P T 𝒟 ys v' → NearList δ xs ys → |v' - v| < ε

/-- **Axiom (T2), reading (T2a)**: strictly increasing in one entry of the sequence while the
others stay; continuous as `TPContinuous`.  In a formula: `TPAt (a ++ x :: b) v`,
`TPAt (a ++ y :: b) w` and `x < y` give `v < w`; and `TPContinuous P T 𝒟`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `𝒟`: the domain

The result is that proposition. -/
def AxiomT2a (P : RoundPPObject K) (T : RoundTPObject K) (𝒟 : RoundDomain K) : Prop :=
  (∀ (a b : List K) (x y v w : K), TPAt P T 𝒟 (a ++ x :: b) v → TPAt P T 𝒟 (a ++ y :: b) w →
    x < y → v < w) ∧ TPContinuous P T 𝒟

/-- **Axiom (T2), reading (T2b)**: strictly increasing for the order entry by entry (`x ≤ y`
everywhere and `x ≠ y`); continuous as `TPContinuous`.  In a formula: `TPAt xs v`, `TPAt ys w`,
`xs ≤ ys` entry by entry (same length) and `xs ≠ ys` give `v < w`; and `TPContinuous P T 𝒟`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `𝒟`: the domain

The result is that proposition. -/
def AxiomT2b (P : RoundPPObject K) (T : RoundTPObject K) (𝒟 : RoundDomain K) : Prop :=
  (∀ (xs ys : List K) (v w : K), TPAt P T 𝒟 xs v → TPAt P T 𝒟 ys w →
    List.Forall₂ (· ≤ ·) xs ys → xs ≠ ys → v < w) ∧ TPContinuous P T 𝒟

/-! ### (T3) independence: two readings -/

/-- **Axiom (T3), reading (T3a)**: if two realised sequences have the same value `z` at the same
place counted from the start, the ordering of their values stays when `z` is replaced by `z'` in
both; the two sequences may differ in length.  In a formula: for `|a| = |a'|`, the values
`v, w` of `a ++ z :: b`, `a' ++ z :: b'` and `v', w'` of `a ++ z' :: b`, `a' ++ z' :: b'` satisfy
`v < w ↔ v' < w'`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `𝒟`: the domain

The result is that proposition. -/
def AxiomT3a (P : RoundPPObject K) (T : RoundTPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (a b a' b' : List K) (z z' v w v' w' : K), a.length = a'.length →
    TPAt P T 𝒟 (a ++ z :: b) v → TPAt P T 𝒟 (a' ++ z :: b') w →
    TPAt P T 𝒟 (a ++ z' :: b) v' → TPAt P T 𝒟 (a' ++ z' :: b') w' →
    (v < w ↔ v' < w')

/-- **Axiom (T3), reading (T3b)**: as (T3a), for two sequences of the same length (`|a| = |a'|`
and `|b| = |b'|`).

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `𝒟`: the domain

The result is that proposition. -/
def AxiomT3b (P : RoundPPObject K) (T : RoundTPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (a b a' b' : List K) (z z' v w v' w' : K), a.length = a'.length → b.length = b'.length →
    TPAt P T 𝒟 (a ++ z :: b) v → TPAt P T 𝒟 (a' ++ z :: b') w →
    TPAt P T 𝒟 (a ++ z' :: b) v' → TPAt P T 𝒟 (a' ++ z' :: b') w' →
    (v < w ↔ v' < w')

/-! ### (T4) disempowerment focus: one reading that the types carry -/

/-- **Axiom (T4), reading (T4a)** (the form `lim_{y→∞} Φ(x₁, …, xₙ, y) = Φ(x₁, …, xₙ)` on
sequences): on realised sequences of the values of `P`, a further final value `y` changes `T`
by less than `ε` once `y` is large enough.  The readings (T4b) and (T4c), on models, need an
operation that adds a final state; the trial has none.  In a formula: if `TPAt xs v`, then for
every `ε > 0` there is `B` such that `TPAt (xs ++ [y]) v'` with `y > B` gives `|v' − v| < ε`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `𝒟`: the domain

The result is that proposition. -/
def AxiomT4a (P : RoundPPObject K) (T : RoundTPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (xs : List K) (v : K), TPAt P T 𝒟 xs v → ∀ ε : K, 0 < ε → ∃ B : K,
    ∀ (y v' : K), TPAt P T 𝒟 (xs ++ [y]) v' → B < y → |v' - v| < ε

/-! ### (T5) prefix independence: two readings -/

/-- **Axiom (T5), reading (T5a)**: one direction and `<` only, as in the formula: if
`Φ(x) < Φ(y)` then `Φ(z, x) < Φ(z, y)`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `𝒟`: the domain

The result is that proposition. -/
def AxiomT5a (P : RoundPPObject K) (T : RoundTPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (xs ys : List K) (z a b a' b' : K), TPAt P T 𝒟 xs a → TPAt P T 𝒟 ys b →
    TPAt P T 𝒟 (z :: xs) a' → TPAt P T 𝒟 (z :: ys) b' → a < b → a' < b'

/-- **Axiom (T5), reading (T5b)**: the whole ordering, as in the words of the axiom:
`Φ(x) < Φ(y)` exactly when `Φ(z, x) < Φ(z, y)`; with the two sequences exchanged,
equality is kept too.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `𝒟`: the domain

The result is that proposition. -/
def AxiomT5b (P : RoundPPObject K) (T : RoundTPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (xs ys : List K) (z a b a' b' : K), TPAt P T 𝒟 xs a → TPAt P T 𝒟 ys b →
    TPAt P T 𝒟 (z :: xs) a' → TPAt P T 𝒟 (z :: ys) b' → (a < b ↔ a' < b')

/-! ### (T6) impatience: one reading -/

/-- **Axiom (T6), impatience**: moving power to the front increases the value: if `x < y` then
`Φ(x, y, z…) < Φ(y, x, z…)`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `𝒟`: the domain

The result is that proposition. -/
def AxiomT6 (P : RoundPPObject K) (T : RoundTPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (zs : List K) (x y a b : K), x < y →
    TPAt P T 𝒟 (x :: y :: zs) a → TPAt P T 𝒟 (y :: x :: zs) b → a < b

/-! ### (T7) goal-attainment delay invariance: four readings -/

/-- **Axiom (T7), reading (T7a)**: for every `δ < 0`: if `Φ(x) < Φ(y)` then
`Φ(x + δ) < Φ(y + δ)`, `δ` added to every entry; the two sequences may differ in length.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `𝒟`: the domain

The result is that proposition. -/
def AxiomT7a (P : RoundPPObject K) (T : RoundTPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (xs ys : List K) (δ a b a' b' : K), δ < 0 → TPAt P T 𝒟 xs a → TPAt P T 𝒟 ys b →
    TPAt P T 𝒟 (xs.map fun x => x + δ) a' → TPAt P T 𝒟 (ys.map fun x => x + δ) b' →
    a < b → a' < b'

/-- **Axiom (T7), reading (T7b)**: for the one shift `δ` of a given candidate (for the EMPO
paper's candidate a multiple of the logarithm of the humans' discount factor), which is an
argument.  In a formula: if `δ < 0`, then `Φ(x) < Φ(y)` gives `Φ(x + δ) < Φ(y + δ)`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `δ`: the shift of the candidate
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `𝒟`: the domain

The result is that proposition. -/
def AxiomT7b (δ : K) (P : RoundPPObject K) (T : RoundTPObject K) (𝒟 : RoundDomain K) : Prop :=
  δ < 0 → ∀ (xs ys : List K) (a b a' b' : K), TPAt P T 𝒟 xs a → TPAt P T 𝒟 ys b →
    TPAt P T 𝒟 (xs.map fun x => x + δ) a' → TPAt P T 𝒟 (ys.map fun x => x + δ) b' →
    a < b → a' < b'

/-- **Axiom (T7), reading (T7c)**, on models, the words before the formula: four possible
trajectories, two of a model `M` and two of a model `M'` (which may be `M`); along the first two,
state by state, every capability of every counted human is `γ` times that along the second, and
likewise along the other two; then `T` of the second below `T` of the fourth gives `T` of the
first below `T` of the third.  In a formula: for `0 < γ < 1`, if
`C_h^g(x_u) = γ · C_h^g(y_u)` at every place `u` of `(s₁, rest₁)` and `(s₂, rest₂)` in `M`, and
likewise of `(s₁', rest₁')` and `(s₂', rest₂')` in `M'`, then
`T(s₂, rest₂) < T'(s₂', rest₂')` gives `T(s₁, rest₁) < T'(s₁', rest₁')`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `C`: the object of the goal-attainment capability on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `𝒟`: the domain

The result is that proposition. -/
def AxiomT7c (C : RoundGACObject K) (T : RoundTPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (who : List (Fin n)) (s₁ s₂ : St) (rest₁ rest₂ : List St)
    {n' : ℕ} {St' Ar' Ah' Γ' : Type} (M' : RoundModel n' St' Ar' Ah' Γ' K)
    (πr' : St' → FinDist K Ar') (who' : List (Fin n')) (s₁' s₂' : St')
    (rest₁' rest₂' : List St') (γ : K),
    Adm 𝒟 M πr → Adm 𝒟 M' πr' → who.Nodup → who ≠ [] → who'.Nodup → who' ≠ [] →
    M.IsPlay s₁ rest₁ → M.IsPlay s₂ rest₂ → M'.IsPlay s₁' rest₁' → M'.IsPlay s₂' rest₂' →
    0 < γ → γ < 1 →
    List.Forall₂ (fun x y => ∀ h ∈ who, ∀ g ∈ M.goals h,
      C.val M πr h g x = γ * C.val M πr h g y) (s₁ :: rest₁) (s₂ :: rest₂) →
    List.Forall₂ (fun x y => ∀ h ∈ who', ∀ g ∈ M'.goals h,
      C.val M' πr' h g x = γ * C.val M' πr' h g y) (s₁' :: rest₁') (s₂' :: rest₂') →
    T.val M πr who s₂ rest₂ < T.val M' πr' who' s₂' rest₂' →
    T.val M πr who s₁ rest₁ < T.val M' πr' who' s₁' rest₁'

/-- **Axiom (T7), reading (T7d)**: as (T7a), for two sequences of the same length.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `𝒟`: the domain

The result is that proposition. -/
def AxiomT7d (P : RoundPPObject K) (T : RoundTPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (xs ys : List K) (δ a b a' b' : K), δ < 0 → xs.length = ys.length →
    TPAt P T 𝒟 xs a → TPAt P T 𝒟 ys b →
    TPAt P T 𝒟 (xs.map fun x => x + δ) a' → TPAt P T 𝒟 (ys.map fun x => x + δ) b' →
    a < b → a' < b'

/-! ### (T8) one-shot single-human composition additivity: two readings and the neighbouring
(T8b) -/

/-- **Axiom (T8), reading (T8a)**: "one-shot" is horizon 1 at the state, so each trajectory has
two states; with one human, for the product of two models under the product of two policies, the
value of the trajectory of pairs is the sum of the two values.  In a formula: for admissible
`(M₁, π₁)`, `(M₂, π₂)` with one human, `M₁ × M₂` in `𝒟`, horizon 1 at `s₁` and at `s₂`, and
possible trajectories `(s₁, rest₁)`, `(s₂, rest₂)`:
`T_{M₁×M₂}((s₁, s₂), zip rest₁ rest₂) = T_{M₁}(s₁, rest₁) + T_{M₂}(s₂, rest₂)`, with the
human `0` counted.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `𝒟`: the domain

The result is that proposition. -/
def AxiomT8a (T : RoundTPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    (M₁ : RoundModel 1 St₁ Ar₁ Ah₁ Γ₁ K) (π₁ : St₁ → FinDist K Ar₁)
    (M₂ : RoundModel 1 St₂ Ar₂ Ah₂ Γ₂ K) (π₂ : St₂ → FinDist K Ar₂)
    (s₁ : St₁) (s₂ : St₂) (rest₁ : List St₁) (rest₂ : List St₂),
    Adm 𝒟 M₁ π₁ → Adm 𝒟 M₂ π₂ → 𝒟 (M₁.prod M₂) → OneShotAt M₁ s₁ → OneShotAt M₂ s₂ →
    M₁.IsPlay s₁ rest₁ → M₂.IsPlay s₂ rest₂ →
    T.val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) [0] (s₁, s₂) (rest₁.zip rest₂)
      = T.val M₁ π₁ [0] s₁ rest₁ + T.val M₂ π₂ [0] s₂ rest₂

/-- **Axiom (T8), reading (T8c)**: "one-shot" is a property of the whole model (`OneShot`); then
as (T8a).

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `𝒟`: the domain

The result is that proposition. -/
def AxiomT8c (T : RoundTPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    (M₁ : RoundModel 1 St₁ Ar₁ Ah₁ Γ₁ K) (π₁ : St₁ → FinDist K Ar₁)
    (M₂ : RoundModel 1 St₂ Ar₂ Ah₂ Γ₂ K) (π₂ : St₂ → FinDist K Ar₂)
    (s₁ : St₁) (s₂ : St₂) (rest₁ : List St₁) (rest₂ : List St₂),
    Adm 𝒟 M₁ π₁ → Adm 𝒟 M₂ π₂ → 𝒟 (M₁.prod M₂) → OneShot M₁ → OneShot M₂ →
    OneShotAt M₁ s₁ → OneShotAt M₂ s₂ → M₁.IsPlay s₁ rest₁ → M₂.IsPlay s₂ rest₂ →
    T.val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) [0] (s₁, s₂) (rest₁.zip rest₂)
      = T.val M₁ π₁ [0] s₁ rest₁ + T.val M₂ π₂ [0] s₂ rest₂

/-- **Axiom (T8) for trajectories of one state** (code (T8b); a neighbouring statement, not a
reading): the same at a pair of terminal states, whose trajectories have one state each.
Neither of (T8a) and (T8b) contains the other.  In a formula: for terminal `s₁`, `s₂`,
`T_{M₁×M₂}((s₁, s₂), []) = T_{M₁}(s₁, []) + T_{M₂}(s₂, [])`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `𝒟`: the domain

The result is that proposition. -/
def AxiomT8b (T : RoundTPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    (M₁ : RoundModel 1 St₁ Ar₁ Ah₁ Γ₁ K) (π₁ : St₁ → FinDist K Ar₁)
    (M₂ : RoundModel 1 St₂ Ar₂ Ah₂ Γ₂ K) (π₂ : St₂ → FinDist K Ar₂) (s₁ : St₁) (s₂ : St₂),
    Adm 𝒟 M₁ π₁ → Adm 𝒟 M₂ π₂ → 𝒟 (M₁.prod M₂) →
    M₁.terminal s₁ = true → M₂.terminal s₂ = true →
    T.val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) [0] (s₁, s₂) []
      = T.val M₁ π₁ [0] s₁ [] + T.val M₂ π₂ [0] s₂ []


/-- **(T8b) on pairs of models with a common horizon** (code (T8b-h); a further reading of (T8), a
candidate beside (T8b): ruling 110, `notes/phase-a-ptl-findings.md`, Sections 4.3 and 8):
(T8b) at the pairs of terminal states at which the two models have the same time horizon
(`SameHorizon`, as in (P8a)).  At terminal states both horizons are 0, so the condition is that
both models have a time horizon.  (T8b) implies it.  In a formula: for terminal `s₁`, `s₂` with
`SameHorizon M₁ M₂ s₁ s₂`, `T_{M₁×M₂}((s₁, s₂), []) = T_{M₁}(s₁, []) + T_{M₂}(s₂, [])`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `𝒟`: the domain

The result is that proposition. -/
def AxiomT8bh (T : RoundTPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    (M₁ : RoundModel 1 St₁ Ar₁ Ah₁ Γ₁ K) (π₁ : St₁ → FinDist K Ar₁)
    (M₂ : RoundModel 1 St₂ Ar₂ Ah₂ Γ₂ K) (π₂ : St₂ → FinDist K Ar₂) (s₁ : St₁) (s₂ : St₂),
    Adm 𝒟 M₁ π₁ → Adm 𝒟 M₂ π₂ → 𝒟 (M₁.prod M₂) → SameHorizon M₁ M₂ s₁ s₂ →
    M₁.terminal s₁ = true → M₂.terminal s₂ = true →
    T.val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) [0] (s₁, s₂) []
      = T.val M₁ π₁ [0] s₁ [] + T.val M₂ π₂ [0] s₂ []

/-! ### The corrected form (T8-S) -/

/-- **(T8-S), single-human composition with a static component** (a new axiom beside the
readings, from the user's review of 13 December 2026): for models with one human, who is
counted, and a static second model, the value of a possible trajectory of the product
(`RoundModel.prodStatic`), on which the second component stays at its state `t₂`, is the value
of the trajectory of the first component plus the value of the one-state trajectory of `t₂`.
No time horizon is asked.  In a formula: for admissible `(M₁, π₁)`, `(M₂, π₂)` with `M₂` static
and `M₁ ⊗ M₂` (`prodStatic`) in `𝒟`, and a possible trajectory `(s₁, rest₁)` of `M₁`:
`T((s₁, t₂), [(s, t₂) | s ∈ rest₁]) = T_{M₁}(s₁, rest₁) + T_{M₂}(t₂, [])`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `𝒟`: the domain

The result is that proposition. -/
def AxiomT8S (T : RoundTPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    (M₁ : RoundModel 1 St₁ Ar₁ Ah₁ Γ₁ K) (π₁ : St₁ → FinDist K Ar₁)
    (M₂ : RoundModel 1 St₂ Ar₂ Ah₂ Γ₂ K) (π₂ : St₂ → FinDist K Ar₂)
    (s₁ : St₁) (t₂ : St₂) (rest₁ : List St₁),
    Adm 𝒟 M₁ π₁ → Adm 𝒟 M₂ π₂ → M₂.IsStatic → 𝒟 (M₁.prodStatic M₂) → M₁.IsPlay s₁ rest₁ →
    T.val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) [0] (s₁, t₂)
        (rest₁.map fun s => (s, t₂))
      = T.val M₁ π₁ [0] s₁ rest₁ + T.val M₂ π₂ [0] t₂ []

end SafeAgents
