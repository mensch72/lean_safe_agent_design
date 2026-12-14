import Trial.Power.Axioms.C
import Trial.Power.Axioms.Gadgets

/-!
# Trial: the axioms (I1) to (I7) of individual power

Part (e) of plan task 2.1, level I.  The predicates take `C : RoundGACObject K`,
`I : RoundIPObject K` and a domain.  Every reading is a predicate of its own (ruling 46):
(I1a) to (I1c), (I2a), (I2b), (I3a) to (I3c), (I4a) to (I4c), (I5a), (I5b), (I6a), (I6e),
(I6n); (I7) has one reading on the synchronous product and the bare name.  Of the readings of
(I1), the user takes (I1a) for the meaning of the EMPO paper.

* **(I5) without its proviso.**  The printed proviso, that after the transfer the less
  attainable goal is still at most as attainable as the other, is vacuous
  (`x − δ < x < y < y + δ`).  `AxiomI5a` and `AxiomI5b`
  are stated without it; `AxiomI5aPrinted` and `AxiomI5bPrinted` keep it, and the two forms are
  equivalent (`axiomI5a_iff_printed`, `axiomI5b_iff_printed`, proved).
* **(I6n)** (the user's reading, for bookkeeping): "every capability" are those of the goals
  not yet attained.  A profile is written as `k` entries 1 and the rest below 1, and the rest is
  scaled.
* **Neighbouring statements**: (I6d), the delay with the operation `RoundModel.delay`; (I7o),
  (I7) for one-shot products.  The alternative way of reading a dependence is compiled for
  (I6e) as `AxiomI6eOn`.
* **Corrected forms** (new axioms beside the readings, which they do not replace): (I7-S),
  composition with a static component (`RoundModel.prodStatic`); (I6-E), a delay gadget with
  new goals (`RoundModel.gadget`), in a random and a sure version; (I-RK), invariance under a
  common risk (a gadget with a dead end and no second path).  The forms on the general layer,
  (I7p) and (I7-Z) on the parallel evolution and (I6-D), a wait of any real duration, are in
  `Trial/Power/Axioms/Parallel.lean`.
-/

namespace SafeAgents

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **The capabilities of the goals of `h` at `s`, as a multiset**: the distribution of the
capabilities within the goal set, of which (I1) speaks.  A value is counted as often as goals
have it. -/
def capProfile (C : RoundGACObject K) {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K)
    (πr : St → FinDist K Ar) (h : Fin n) (s : St) : Multiset K :=
  (((M.goals h).map fun g => C.val M πr h g s : List K) : Multiset K)

/-- **Individual power against the profile of capabilities, as far as the models of the domain
realise it.**  `IPAt C I 𝒟 m v`: in some model of the domain, under some policy of the robot,
some human has at some state the multiset `m` of capabilities and the individual power `v`. -/
def IPAt (C : RoundGACObject K) (I : RoundIPObject K) (𝒟 : RoundDomain K) (m : Multiset K)
    (v : K) : Prop :=
  ∃ (n : ℕ) (St Ar Ah Γ : Type) (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (h : Fin n) (s : St), Adm 𝒟 M πr ∧ capProfile C M πr h s = m ∧ I.val M πr h s = v

/-! ### (I1) neutrality: three readings -/

/-- **Axiom (I1), reading (I1a)**: "distribution" is the multiset of the capabilities; one
dependence for all models, humans and states: equal realised multisets give equal power. -/
def AxiomI1a (C : RoundGACObject K) (I : RoundIPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (m : Multiset K) (v v' : K), IPAt C I 𝒟 m v → IPAt C I 𝒟 m v' → v = v'

/-- **Axiom (I1), reading (I1b)**: "distribution" is the relative frequency of the capabilities:
two realised profiles that are not empty and in which every value has the same relative
frequency (`|m'| · m = |m| · m'`) give equal power. -/
def AxiomI1b (C : RoundGACObject K) (I : RoundIPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (m m' : Multiset K) (v v' : K), m ≠ 0 → m' ≠ 0 →
    Multiset.card m' • m = Multiset.card m • m' → IPAt C I 𝒟 m v → IPAt C I 𝒟 m' v' → v = v'

/-- **Axiom (I1), reading (I1c)**: one dependence for each model and human: in one model, for
one human, two situations (two states, under two policies of the robot) with the same multiset of
capabilities have the same power. -/
def AxiomI1c (C : RoundGACObject K) (I : RoundIPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (π₁ π₂ : St → FinDist K Ar)
    (h : Fin n) (s₁ s₂ : St), Adm 𝒟 M π₁ → Adm 𝒟 M π₂ →
    capProfile C M π₁ h s₁ = capProfile C M π₂ h s₂ → I.val M π₁ h s₁ = I.val M π₂ h s₂

/-! ### (I2) continuity and monotonicity: two readings -/

/-- the monotonicity part of (I2): power is strictly increasing in one entry of the realised
profile while the others stay -/
def IPIncreasing (C : RoundGACObject K) (I : RoundIPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (r : Multiset K) (x y v w : K), IPAt C I 𝒟 (x ::ₘ r) v → IPAt C I 𝒟 (y ::ₘ r) w →
    x < y → v < w

/-- **Axiom (I2), reading (I2a)**: strictly increasing in one entry of the profile while the
others stay; continuous jointly in all entries (`NearProfile`), at every realised profile. -/
def AxiomI2a (C : RoundGACObject K) (I : RoundIPObject K) (𝒟 : RoundDomain K) : Prop :=
  IPIncreasing C I 𝒟 ∧
  (∀ (m : Multiset K) (v : K), IPAt C I 𝒟 m v → ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
    ∀ (m' : Multiset K) (v' : K), IPAt C I 𝒟 m' v' → NearProfile δ m m' → |v' - v| < ε)

/-- **Axiom (I2), reading (I2b)**: strictly increasing as in (I2a); continuous in one entry while
the others stay. -/
def AxiomI2b (C : RoundGACObject K) (I : RoundIPObject K) (𝒟 : RoundDomain K) : Prop :=
  IPIncreasing C I 𝒟 ∧
  (∀ (r : Multiset K) (x v : K), IPAt C I 𝒟 (x ::ₘ r) v → ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
    ∀ (y w : K), IPAt C I 𝒟 (y ::ₘ r) w → |y - x| < δ → |w - v| < ε)

/-! ### (I3) independence: three readings -/

/-- **Axiom (I3), reading (I3a)**: if two realised profiles of the same size share the value `z`,
the ordering of the two powers stays when `z` is replaced by `z'` in both.  The two states of
the axiom are read as "both states". -/
def AxiomI3a (C : RoundGACObject K) (I : RoundIPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (r₁ r₂ : Multiset K) (z z' v₁ v₂ v₁' v₂' : K), Multiset.card r₁ = Multiset.card r₂ →
    IPAt C I 𝒟 (z ::ₘ r₁) v₁ → IPAt C I 𝒟 (z ::ₘ r₂) v₂ →
    IPAt C I 𝒟 (z' ::ₘ r₁) v₁' → IPAt C I 𝒟 (z' ::ₘ r₂) v₂' →
    (v₁ < v₂ ↔ v₁' < v₂')

/-- **Axiom (I3), reading (I3b)**: as (I3a), for profiles of any sizes. -/
def AxiomI3b (C : RoundGACObject K) (I : RoundIPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (r₁ r₂ : Multiset K) (z z' v₁ v₂ v₁' v₂' : K),
    IPAt C I 𝒟 (z ::ₘ r₁) v₁ → IPAt C I 𝒟 (z ::ₘ r₂) v₂ →
    IPAt C I 𝒟 (z' ::ₘ r₁) v₁' → IPAt C I 𝒟 (z' ::ₘ r₂) v₂' →
    (v₁ < v₂ ↔ v₁' < v₂')

/-- **Axiom (I3), reading (I3c)**: four states of one model under one policy, one human, one goal
`g` (a label): `g` has the common capability `z` at `s₁, s₂` and `z'` at `s₁', s₂'`, and every
other goal has the same capability at `s₁` as at `s₁'`, and at `s₂` as at `s₂'`; then the
ordering of the powers at `s₁, s₂` is that at `s₁', s₂'`. -/
def AxiomI3c (C : RoundGACObject K) (I : RoundIPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (h : Fin n) (g : Γ) (s₁ s₂ s₁' s₂' : St), Adm 𝒟 M πr → g ∈ M.goals h →
    C.val M πr h g s₁ = C.val M πr h g s₂ → C.val M πr h g s₁' = C.val M πr h g s₂' →
    (∀ g' ∈ M.goals h, g' ≠ g →
      C.val M πr h g' s₁ = C.val M πr h g' s₁' ∧ C.val M πr h g' s₂ = C.val M πr h g' s₂') →
    (I.val M πr h s₁ < I.val M πr h s₂ ↔ I.val M πr h s₁' < I.val M πr h s₂')

/-! ### (I4) unreachable goal invariance: three readings -/

/-- **Axiom (I4), reading (I4a)**: on models: adding a new goal (`RoundModel.addGoal`,
label `none`, any set of states `t`, any believed joint law `σ`) whose capability at `s` is 0
does not change the individual power at `s`; the model with the new goal must lie in the domain.
Nothing is assumed about the capabilities of the old goals in the new model. -/
def AxiomI4a (C : RoundGACObject K) (I : RoundIPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (h : Fin n) (t : St → Bool) (σ : St → FinDist K (List Ah)) (s : St),
    Adm 𝒟 M πr → 𝒟 (M.addGoal h t σ) →
    C.val (M.addGoal h t σ) πr h none s = 0 →
    I.val (M.addGoal h t σ) πr h s = I.val M πr h s

/-- **Axiom (I4), reading (I4b)** (the form `Φ(x₁, …, xₙ, 0) = Φ(x₁, …, xₙ)` on profiles): a
realised profile and the realised profile with one more entry 0 have the same power. -/
def AxiomI4b (C : RoundGACObject K) (I : RoundIPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (m : Multiset K) (v v' : K), IPAt C I 𝒟 m v → IPAt C I 𝒟 (0 ::ₘ m) v' → v = v'

/-- **Axiom (I4), reading (I4c)**: as (I4a), only where the old goals keep their capabilities at
`s` in the model with the new goal. -/
def AxiomI4c (C : RoundGACObject K) (I : RoundIPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (h : Fin n) (t : St → Bool) (σ : St → FinDist K (List Ah)) (s : St),
    Adm 𝒟 M πr → 𝒟 (M.addGoal h t σ) →
    (∀ g ∈ M.goals h, C.val (M.addGoal h t σ) πr h (some g) s = C.val M πr h g s) →
    C.val (M.addGoal h t σ) πr h none s = 0 →
    I.val (M.addGoal h t σ) πr h s = I.val M πr h s

/-! ### (I5) reliability preference: two readings -/

/-- **Axiom (I5), reading (I5a)**: on realised profiles, in any two situations: transferring
capability `δ` from a less attainable goal (capability `x`) to a more attainable one (`y > x`),
with the other capabilities unchanged, increases power.  Stated without the vacuous proviso
`x − δ ≤ y + δ` (`axiomI5a_iff_printed`). -/
def AxiomI5a (C : RoundGACObject K) (I : RoundIPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (r : Multiset K) (x y δ v₁ v₂ : K), x < y → 0 < δ →
    IPAt C I 𝒟 (x ::ₘ y ::ₘ r) v₁ → IPAt C I 𝒟 ((x - δ) ::ₘ (y + δ) ::ₘ r) v₂ → v₁ < v₂

/-- **(I5a) with the printed proviso** `x − δ ≤ y + δ` -/
def AxiomI5aPrinted (C : RoundGACObject K) (I : RoundIPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (r : Multiset K) (x y δ v₁ v₂ : K), x < y → 0 < δ → x - δ ≤ y + δ →
    IPAt C I 𝒟 (x ::ₘ y ::ₘ r) v₁ → IPAt C I 𝒟 ((x - δ) ::ₘ (y + δ) ::ₘ r) v₂ → v₁ < v₂

/-- **the proviso of (I5a) is vacuous**: the two forms are equivalent -/
theorem axiomI5a_iff_printed (C : RoundGACObject K) (I : RoundIPObject K) (𝒟 : RoundDomain K) :
    AxiomI5a C I 𝒟 ↔ AxiomI5aPrinted C I 𝒟 := by
  constructor
  · intro h r x y δ v₁ v₂ hxy hδ _ h₁ h₂
    exact h r x y δ v₁ v₂ hxy hδ h₁ h₂
  · intro h r x y δ v₁ v₂ hxy hδ h₁ h₂
    exact h r x y δ v₁ v₂ hxy hδ (by linarith) h₁ h₂

/-- **Axiom (I5), reading (I5b)**: two states of one model under one policy, one human, two goals
`g ≠ g'` as labels: the transfer from `g` to `g'` between `s₁` and `s₂`, the other goals
unchanged, increases power.  Stated without the vacuous proviso (`axiomI5b_iff_printed`). -/
def AxiomI5b (C : RoundGACObject K) (I : RoundIPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (h : Fin n) (g g' : Γ) (s₁ s₂ : St) (δ : K), Adm 𝒟 M πr →
    g ∈ M.goals h → g' ∈ M.goals h → g ≠ g' →
    C.val M πr h g s₁ < C.val M πr h g' s₁ → 0 < δ →
    C.val M πr h g s₂ = C.val M πr h g s₁ - δ → C.val M πr h g' s₂ = C.val M πr h g' s₁ + δ →
    (∀ g'' ∈ M.goals h, g'' ≠ g → g'' ≠ g' → C.val M πr h g'' s₂ = C.val M πr h g'' s₁) →
    I.val M πr h s₁ < I.val M πr h s₂

/-- **(I5b) with the printed proviso**: the less attainable goal stays at most as attainable as
the other after the transfer -/
def AxiomI5bPrinted (C : RoundGACObject K) (I : RoundIPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (h : Fin n) (g g' : Γ) (s₁ s₂ : St) (δ : K), Adm 𝒟 M πr →
    g ∈ M.goals h → g' ∈ M.goals h → g ≠ g' →
    C.val M πr h g s₁ < C.val M πr h g' s₁ → 0 < δ →
    C.val M πr h g s₂ = C.val M πr h g s₁ - δ → C.val M πr h g' s₂ = C.val M πr h g' s₁ + δ →
    C.val M πr h g s₂ ≤ C.val M πr h g' s₂ →
    (∀ g'' ∈ M.goals h, g'' ≠ g → g'' ≠ g' → C.val M πr h g'' s₂ = C.val M πr h g'' s₁) →
    I.val M πr h s₁ < I.val M πr h s₂

/-- **the proviso of (I5b) is vacuous**: the two forms are equivalent -/
theorem axiomI5b_iff_printed (C : RoundGACObject K) (I : RoundIPObject K) (𝒟 : RoundDomain K) :
    AxiomI5b C I 𝒟 ↔ AxiomI5bPrinted C I 𝒟 := by
  constructor
  · intro h n St Ar Ah Γ M πr hh g g' s₁ s₂ δ hM hg hg' hne hlt hδ h₁ h₂ _ hrest
    exact h M πr hh g g' s₁ s₂ δ hM hg hg' hne hlt hδ h₁ h₂ hrest
  · intro h n St Ar Ah Γ M πr hh g g' s₁ s₂ δ hM hg hg' hne hlt hδ h₁ h₂ hrest
    exact h M πr hh g g' s₁ s₂ δ hM hg hg' hne hlt hδ h₁ h₂ (by rw [h₁, h₂]; linarith) hrest

/-! ### (I6) delay invariance: three readings, a neighbouring statement, and the alternative
way of reading a dependence -/

/-- **Axiom (I6), reading (I6a)**, on states: if `I(s₂) < I(s₂')`, `0 < γ < 1`, every
capability at `s₁` is `γ` times that at `s₂`, and every capability at `s₁'` is `γ` times that at
`s₂'`, then `I(s₁) < I(s₁')`.  `s₁, s₂` are states of one model, since they are compared goal by
goal; `s₁', s₂'` are states of a second model, which may be the same. -/
def AxiomI6a (C : RoundGACObject K) (I : RoundIPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (h : Fin n) (s₁ s₂ : St)
    {n' : ℕ} {St' Ar' Ah' Γ' : Type} (M' : RoundModel n' St' Ar' Ah' Γ' K)
    (πr' : St' → FinDist K Ar') (h' : Fin n') (s₁' s₂' : St') (γ : K),
    Adm 𝒟 M πr → Adm 𝒟 M' πr' → 0 < γ → γ < 1 →
    (∀ g ∈ M.goals h, C.val M πr h g s₁ = γ * C.val M πr h g s₂) →
    (∀ g ∈ M'.goals h', C.val M' πr' h' g s₁' = γ * C.val M' πr' h' g s₂') →
    I.val M πr h s₂ < I.val M' πr' h' s₂' → I.val M πr h s₁ < I.val M' πr' h' s₁'

/-- **Axiom (I6), reading (I6e)** (on realised profiles): if `m`, `m'`,
`γ m` and `γ m'` are realised, `0 < γ < 1`, and the power of `m` is below that of `m'`, then the
power of `γ m` is below that of `γ m'`. -/
def AxiomI6e (C : RoundGACObject K) (I : RoundIPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (m m' : Multiset K) (γ v v' w w' : K), 0 < γ → γ < 1 →
    IPAt C I 𝒟 m v → IPAt C I 𝒟 m' v' →
    IPAt C I 𝒟 (m.map fun x => γ * x) w → IPAt C I 𝒟 (m'.map fun x => γ * x) w' →
    v < v' → w < w'

/-- **(I6e) on a named set of inputs** (the alternative way of reading a dependence,
`OnInputs`): the realised pairs extend to a function `Φ` on the profiles `S` that is strictly
increasing in each entry within `S` and whose ordering is kept by every scaling by
`γ ∈ (0, 1)` within `S`. -/
def AxiomI6eOn (C : RoundGACObject K) (I : RoundIPObject K) (𝒟 : RoundDomain K)
    (S : Set (Multiset K)) : Prop :=
  OnInputs (IPAt C I 𝒟) S fun Φ =>
    (∀ (r : Multiset K) (x y : K), x ::ₘ r ∈ S → y ::ₘ r ∈ S → x < y →
      Φ (x ::ₘ r) < Φ (y ::ₘ r)) ∧
    (∀ (m m' : Multiset K) (γ : K), 0 < γ → γ < 1 → m ∈ S → m' ∈ S →
      m.map (fun x => γ * x) ∈ S → m'.map (fun x => γ * x) ∈ S →
      Φ m < Φ m' → Φ (m.map fun x => γ * x) < Φ (m'.map fun x => γ * x))

/-- **Axiom (I6), reading (I6n)** (the user's reading, for bookkeeping): "every capability" are
those of the goals not yet attained.  A realised profile is written as `k` entries 1 (the goals
attained at the state) and a rest `x` with entries below 1; if `1ᵏ + x`, `1ᵏ' + x'`, `1ᵏ + γx`
and `1ᵏ' + γx'` are realised, `0 < γ < 1`, and the power of the first is below that of the
second, then the power of the third is below that of the fourth. -/
def AxiomI6n (C : RoundGACObject K) (I : RoundIPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (k k' : ℕ) (x x' : Multiset K) (γ v v' w w' : K), 0 < γ → γ < 1 →
    (∀ a ∈ x, a < 1) → (∀ a ∈ x', a < 1) →
    IPAt C I 𝒟 (Multiset.replicate k 1 + x) v → IPAt C I 𝒟 (Multiset.replicate k' 1 + x') v' →
    IPAt C I 𝒟 (Multiset.replicate k 1 + x.map fun a => γ * a) w →
    IPAt C I 𝒟 (Multiset.replicate k' 1 + x'.map fun a => γ * a) w' →
    v < v' → w < w'

/-- **Delay invariance with the operation `RoundModel.delay`** (code (I6d), a proposal: the
example that the EMPO paper gives for (I6), made the axiom; a neighbouring statement, not a
reading): a deterministic step before each of two states of a model keeps the ordering of the
individual power.  The two models with a delay must lie in the domain; they never lie in the
Round domain (`RoundModel.delay_not_wf`). -/
def AxiomI6d (I : RoundIPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (h : Fin n) (s s' : St) (ar : Ar) (ah : Ah),
    Adm 𝒟 M πr → 𝒟 (M.delay s ar ah) → 𝒟 (M.delay s' ar ah) →
    I.val M πr h s < I.val M πr h s' →
    I.val (M.delay s ar ah) (RoundModel.delayPolicy πr ar) h none
      < I.val (M.delay s' ar ah) (RoundModel.delayPolicy πr ar) h none

/-! ### (I7) composition additivity: one reading, and the neighbouring (I7o) -/

/-- **Axiom (I7), composition additivity**: for the product of two models with the same
humans, under the product of two policies of the robot, the individual power at a pair of
states with the same time horizon (ruling 5) is the sum of the two individual powers.  The
product is `RoundModel.prod`: independent transitions, a goal is a pair of goals, attained where
both are attained at the same time, and the believed behaviour for a pair of goals is the
product of the two; the product must lie in the domain. -/
def AxiomI7 (I : RoundIPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K) (π₁ : St₁ → FinDist K Ar₁)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) (π₂ : St₂ → FinDist K Ar₂)
    (h : Fin n) (s₁ : St₁) (s₂ : St₂),
    Adm 𝒟 M₁ π₁ → Adm 𝒟 M₂ π₂ → 𝒟 (M₁.prod M₂) → SameHorizon M₁ M₂ s₁ s₂ →
    I.val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) h (s₁, s₂)
      = I.val M₁ π₁ h s₁ + I.val M₂ π₂ h s₂

/-- **Axiom (I7) for one-shot products only** (code (I7o); a neighbouring statement, not a
reading): the same, where both components are one-shot at their state.  (I7) implies it. -/
def AxiomI7o (I : RoundIPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K) (π₁ : St₁ → FinDist K Ar₁)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) (π₂ : St₂ → FinDist K Ar₂)
    (h : Fin n) (s₁ : St₁) (s₂ : St₂),
    Adm 𝒟 M₁ π₁ → Adm 𝒟 M₂ π₂ → 𝒟 (M₁.prod M₂) → OneShotAt M₁ s₁ → OneShotAt M₂ s₂ →
    I.val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) h (s₁, s₂)
      = I.val M₁ π₁ h s₁ + I.val M₂ π₂ h s₂

/-! ### Corrected forms of (I6) and (I7) on the Round domain as a type

New axioms beside the readings (ruling 46), from the user's review of 13 December 2026. -/

/-- **(I7-S), composition with a static component**: if the second model is static, the
individual power at a pair of states of the product (`RoundModel.prodStatic`) is the sum of the
two individual powers.  The product must lie in the domain. -/
def AxiomI7S (I : RoundIPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K) (π₁ : St₁ → FinDist K Ar₁)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) (π₂ : St₂ → FinDist K Ar₂)
    (h : Fin n) (s₁ : St₁) (t₂ : St₂),
    Adm 𝒟 M₁ π₁ → Adm 𝒟 M₂ π₂ → M₂.IsStatic → 𝒟 (M₁.prodStatic M₂) →
    I.val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) h (s₁, t₂)
      = I.val M₁ π₁ h s₁ + I.val M₂ π₂ h t₂

/-- **(I6-E) with the gadgets that `ok` admits**: if `I(s₂) < I(s₂')`, and `s₁`, `s₁'` are the
new states of the same delay gadget (`RoundModel.gadget`, probabilities `p` and `q`, placement E)
before `s₂` and `s₂'`, then `I(s₁) < I(s₁')`.  The two states may lie in two models; the two
models with a gadget must lie in the domain. -/
def AxiomI6EWith (I : RoundIPObject K) (𝒟 : RoundDomain K) (ok : K → K → Prop) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (h : Fin n) (s₂ : St) (ar : Ar) (ah : Ah)
    {n' : ℕ} {St' Ar' Ah' Γ' : Type} (M' : RoundModel n' St' Ar' Ah' Γ' K)
    (πr' : St' → FinDist K Ar') (h' : Fin n') (s₂' : St') (ar' : Ar') (ah' : Ah') (p q : K),
    ok p q → Adm 𝒟 M πr → Adm 𝒟 M' πr' →
    𝒟 (M.gadget s₂ p q ar ah) → 𝒟 (M'.gadget s₂' p q ar' ah') →
    I.val M πr h s₂ < I.val M' πr' h' s₂' →
    I.val (M.gadget s₂ p q ar ah) (RoundModel.gadgetPolicy πr ar) h (.inr 0)
      < I.val (M'.gadget s₂' p q ar' ah') (RoundModel.gadgetPolicy πr' ar') h' (.inr 0)

/-- **(I6-E), random version**: every gadget, `0 < p`, `0 ≤ q`, `p + q ≤ 1` -/
def AxiomI6ERandom (I : RoundIPObject K) (𝒟 : RoundDomain K) : Prop :=
  AxiomI6EWith I 𝒟 fun p q => 0 < p ∧ 0 ≤ q ∧ p + q ≤ 1

/-- **(I6-E), sure version**: the sure gadget only, `p = 1`, `q = 0` (chains of sure gadgets are
gadgets applied again at the new state) -/
def AxiomI6ESure (I : RoundIPObject K) (𝒟 : RoundDomain K) : Prop :=
  AxiomI6EWith I 𝒟 fun p q => p = 1 ∧ q = 0

/-- **(I-RK), invariance under a common risk**: the gadgets that move on with a probability
`0 < p < 1` and otherwise to the dead end (`q = 0`) -/
def AxiomIRK (I : RoundIPObject K) (𝒟 : RoundDomain K) : Prop :=
  AxiomI6EWith I 𝒟 fun p q => 0 < p ∧ p < 1 ∧ q = 0

omit [IsStrictOrderedRing K] in
/-- **(I-RK) is a part of the random version of (I6-E)** -/
theorem AxiomI6ERandom.irk {I : RoundIPObject K} {𝒟 : RoundDomain K} (h : AxiomI6ERandom I 𝒟) :
    AxiomIRK I 𝒟 := by
  intro n St Ar Ah Γ M πr hh s₂ ar ah n' St' Ar' Ah' Γ' M' πr' h' s₂' ar' ah' p q hpq
  obtain ⟨hp, hp1, hq⟩ := hpq
  exact h M πr hh s₂ ar ah M' πr' h' s₂' ar' ah' p q ⟨hp, hq.symm ▸ le_refl 0, by
    rw [hq, add_zero]; exact hp1.le⟩

/-- **the sure version of (I6-E) is a part of the random version** -/
theorem AxiomI6ERandom.sure {I : RoundIPObject K} {𝒟 : RoundDomain K} (h : AxiomI6ERandom I 𝒟) :
    AxiomI6ESure I 𝒟 := by
  intro n St Ar Ah Γ M πr hh s₂ ar ah n' St' Ar' Ah' Γ' M' πr' h' s₂' ar' ah' p q hpq
  obtain ⟨hp, hq⟩ := hpq
  exact h M πr hh s₂ ar ah M' πr' h' s₂' ar' ah' p q ⟨hp ▸ one_pos, hq.symm ▸ le_refl 0, by
    rw [hp, hq, add_zero]⟩

end SafeAgents
