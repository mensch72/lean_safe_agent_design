import SafeAgents.Power.Axioms.L
import SafeAgents.Power.Axioms.SMLevels
import SafeAgents.Power.Axioms.TForms

/-!
# The readings of the levels T and L on the SemiMarkov domain

The readings of `notes/phase-a-g-semimarkov.md`, Sections 3.5 to 3.7 (steps Y8 and Y11) that
`SemiMarkovReadings.lean` does not have.

* **T per event**: (T2) to (T7) on the event pairs (value of P, duration) of a play
  (`SMTPAtEv`), (T4a), and the compositions with a static component (T8-S) and (T8-SC), with
  the forms of Proposition 5 whose weights are `γ^(t_k − t_0) [d_k]`, `[d] = (1 − γ^d)/(1 − γ)`
  (`evDiscSum`).
* **L per event**: (L1a) to (L4a), (L4-SC), (L5-S), (L-RA) and (L-T4) on the laws of T per
  event (`SMLPAtEv`), with the forms of Proposition 6.
* **T, instant reading**: the path of P along a play, with P inside a wait read at a split of
  the wait that has a start state at that age (`InstValue`, `InstPath`), and (T1) to (T7) on
  paths. The compositions (T8-S), (T8-SC) and (T8-w) are statements on the values of T alone,
  so they serve the instant reading as they are.

The readings stand beside those of the Round and Tick domains (rulings 107 to 109); they are
definitions, and the claims about them are trial statements.
-/

namespace SafeAgents

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Level T, per event -/

/-- **continuity per event**: T is continuous in the values and the durations of the realised
event pairs jointly (nearness of lists is `NearList`, entry by entry).

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T)

The result is that proposition. -/
def SMTPContinuousEv (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (ps : List (K × K)) (v : K), SMTPAtEv P T ps v → ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
    ∀ (qs : List (K × K)) (v' : K), SMTPAtEv P T qs v' →
      NearList δ (ps.map Prod.fst) (qs.map Prod.fst) →
      NearList δ (ps.map Prod.snd) (qs.map Prod.snd) → |v' - v| < ε

/-- **(T2-w), per event**: strictly increasing in the value of one pair of positive duration,
the rest fixed; continuous (`SMTPContinuousEv`).

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (T2-w) per event. -/
def AxiomT2wEv (P : PPObject K) (T : TPObject K) : Prop :=
  (∀ (a b : List (K × K)) (x y d v w : K), 0 < d → SMTPAtEv P T (a ++ (x, d) :: b) v →
    SMTPAtEv P T (a ++ (y, d) :: b) w → x < y → v < w) ∧ SMTPContinuousEv P T

/-- **(T3-w), per event**: in two realised lists of pairs with a common pair `(z, d)` after the
same total duration, replacing `z` by `z'` in both keeps the ordering.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (T3-w) per event. -/
def AxiomT3wEv (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (a b a' b' : List (K × K)) (z z' d v w v' w' : K),
    (a.map Prod.snd).sum = (a'.map Prod.snd).sum →
    SMTPAtEv P T (a ++ (z, d) :: b) v → SMTPAtEv P T (a' ++ (z, d) :: b') w →
    SMTPAtEv P T (a ++ (z', d) :: b) v' → SMTPAtEv P T (a' ++ (z', d) :: b') w' →
    (v < w ↔ v' < w')

/-- **(T4a), per event**: a last pair `(y, 1)` with `y` large changes T by little.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (T4a) per event. -/
def AxiomT4aEv (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (ps : List (K × K)) (v : K), SMTPAtEv P T ps v → ∀ ε : K, 0 < ε → ∃ B : K,
    ∀ (y v' : K), SMTPAtEv P T (ps ++ [(y, 1)]) v' → B < y → |v' - v| < ε

/-- **(T5-w), per event**: a common first pair keeps the ordering, both ways.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (T5-w) per event. -/
def AxiomT5wEv (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (ps qs : List (K × K)) (z d a b a' b' : K), SMTPAtEv P T ps a → SMTPAtEv P T qs b →
    SMTPAtEv P T ((z, d) :: ps) a' → SMTPAtEv P T ((z, d) :: qs) b' → (a < b ↔ a' < b')

/-- **(T6-w), per event**: of two first pairs of one positive duration, the larger value later
is better.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (T6-w) per event. -/
def AxiomT6wEv (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (zs : List (K × K)) (x y d a b : K), x < y → 0 < d →
    SMTPAtEv P T ((x, d) :: (y, d) :: zs) a → SMTPAtEv P T ((y, d) :: (x, d) :: zs) b → a < b

/-- **(T7-w), per event** (as (T7d)): lowering every value by the same `δ < 0` keeps the
ordering of two realised lists with the same durations.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (T7-w) per event. -/
def AxiomT7wEv (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (ps qs : List (K × K)) (δ a b a' b' : K), δ < 0 → ps.map Prod.snd = qs.map Prod.snd →
    SMTPAtEv P T ps a → SMTPAtEv P T qs b →
    SMTPAtEv P T (ps.map fun p => (p.1 + δ, p.2)) a' →
    SMTPAtEv P T (qs.map fun p => (p.1 + δ, p.2)) b' → a < b → a' < b'

/-- **(T8-S), per event**: with one counted human and unit weights, T of a play of the race
product with a static component, from `(x₁, x₂, fresh)`, is T of the play of the first
component plus T of the empty history at `x₂`. Weak coverage is asked at the start states of the
plays of the product from the pair, as in `AxiomT8wEv`.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (T8-S) on the timed part. -/
def AxiomT8SEv (T : TPObject K) : Prop :=
  ∀ (σ₁ σ₂ : TimedSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M) (x₁ : σ₁.X)
    (x₂ : σ₂.X) (hist : List (Move (σ₁.par σ₂ μ κ).S (σ₁.par σ₂ μ κ).X)),
    StaticPairSM σ₁ σ₂ μ κ x₁ x₂ → σ₁.Unit → σ₂.Unit → σ₁.humans = [h] →
    WeakCoverage (σ₁.par σ₂ μ κ).W (σ₁.par σ₂ μ κ).H (σ₁.par σ₂ μ κ).π σ₁.humans
      ((σ₁.par σ₂ μ κ).playStarts (x₁, x₂, .fresh)) →
    (σ₁.par σ₂ μ κ).IsPlay (x₁, x₂, .fresh) hist →
    (σ₁.par σ₂ μ κ).tpv T (x₁, x₂, .fresh) hist = σ₁.tpv T x₁ (parHist₁ hist) + σ₂.tpv T x₂ []

/-- **(T8-SC), per event**: the change `T(play of the product) − T(play of the first
component)` that a static component brings depends only on the number `k` of goals of each
counted human that contain its state and on the number of counted humans, with unit weights.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (T8-SC) on the timed part. -/
def AxiomT8SCEv (T : TPObject K) : Prop :=
  ∀ (σ₁ σ₂ : TimedSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (x₁ : σ₁.X) (x₂ : σ₂.X)
    (hist : List (Move (σ₁.par σ₂ μ κ).S (σ₁.par σ₂ μ κ).X))
    (σ₁' σ₂' : TimedSit K) (μ' : σ₁'.S.M → σ₂'.S.M) (κ' : σ₂'.S.M → σ₁'.S.M) (x₁' : σ₁'.X)
    (x₂' : σ₂'.X) (hist' : List (Move (σ₁'.par σ₂' μ' κ').S (σ₁'.par σ₂' μ' κ').X)) (k : ℕ),
    StaticPairSM σ₁ σ₂ μ κ x₁ x₂ → σ₁.Unit → σ₂.Unit → σ₁.humans ≠ [] →
    WeakCoverage (σ₁.par σ₂ μ κ).W (σ₁.par σ₂ μ κ).H (σ₁.par σ₂ μ κ).π σ₁.humans
      ((σ₁.par σ₂ μ κ).playStarts (x₁, x₂, .fresh)) →
    (σ₁.par σ₂ μ κ).IsPlay (x₁, x₂, .fresh) hist →
    StaticPairSM σ₁' σ₂' μ' κ' x₁' x₂' → σ₁'.Unit → σ₂'.Unit → σ₁'.humans ≠ [] →
    WeakCoverage (σ₁'.par σ₂' μ' κ').W (σ₁'.par σ₂' μ' κ').H (σ₁'.par σ₂' μ' κ').π σ₁'.humans
      ((σ₁'.par σ₂' μ' κ').playStarts (x₁', x₂', .fresh)) →
    (σ₁'.par σ₂' μ' κ').IsPlay (x₁', x₂', .fresh) hist' →
    σ₁.humans.length = σ₁'.humans.length →
    σ₂.GoalCountAt σ₂.humans x₂ k → σ₂'.GoalCountAt σ₂'.humans x₂' k →
    (σ₁.par σ₂ μ κ).tpv T (x₁, x₂, .fresh) hist - σ₁.tpv T x₁ (parHist₁ hist)
      = (σ₁'.par σ₂' μ' κ').tpv T (x₁', x₂', .fresh) hist' - σ₁'.tpv T x₁' (parHist₁ hist')

/-- **the discounted sum per event**: `Σ_k γ^(t_k − t_0) [d_k] y_k` for the pairs `(y_k, d_k)`,
with `t_k − t_0 = d_0 + … + d_(k−1)` and `[d] = (1 − γ^d)/(1 − γ)`; on unit durations it is
`discSum γ` of the values.

* `γ`: the discount factor
* `ps`: the pairs (value, duration)

The result is that sum, a real number. -/
noncomputable def evDiscSum (γ : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p :: ps => (1 - γ ^ p.2) / (1 - γ) * p.1 + γ ^ p.2 * evDiscSum γ ps

/-- **on unit durations the weights are those of the Round domain**: for `γ ≠ 1`, the sum per
event of the pairs `(x, 1)` is `discSum γ` of the values.

* `γ`: the discount factor
* `hγ`: the hypothesis `γ ≠ 1`
* `xs`: the values

The result is `evDiscSum γ (xs.map fun x => (x, 1)) = discSum γ xs`. -/
theorem evDiscSum_unit (γ : ℝ) (hγ : γ ≠ 1) (xs : List ℝ) :
    evDiscSum γ (xs.map fun x => (x, 1)) = discSum γ xs := by
  have h1 : (1 : ℝ) - γ ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  induction xs with
  | nil => simp [evDiscSum, discSum]
  | cons x xs ih =>
    rw [List.map_cons, evDiscSum, discSum_cons, ih, Real.rpow_one, div_self h1, one_mul]

/-- **a pair of duration 0 adds nothing** to the sum per event (as (T0-w) asks).

* `γ`: the discount factor
* `y`: the value of the pair
* `ps`: the later pairs

The result is `evDiscSum γ ((y, 0) :: ps) = evDiscSum γ ps`. -/
theorem evDiscSum_zero_dur (γ y : ℝ) (ps : List (ℝ × ℝ)) :
    evDiscSum γ ((y, 0) :: ps) = evDiscSum γ ps := by
  simp [evDiscSum]

/-- **two consecutive pairs with one value merge** in the sum per event (as the merge asks), for
`γ > 0`.

* `γ`: the discount factor
* `hγ`: the hypothesis `0 < γ`
* `y`: the common value
* `d`, `d'`: the two durations
* `ps`: the later pairs

The result is `evDiscSum γ ((y, d) :: (y, d') :: ps) = evDiscSum γ ((y, d + d') :: ps)`. -/
theorem evDiscSum_merge (γ : ℝ) (hγ : 0 < γ) (y d d' : ℝ) (ps : List (ℝ × ℝ)) :
    evDiscSum γ ((y, d) :: (y, d') :: ps) = evDiscSum γ ((y, d + d') :: ps) := by
  simp only [evDiscSum]
  rw [Real.rpow_add hγ]
  ring

/-- on realised pairs per event, T is the function `Φ` of the event pairs.

* `P`: the aggregate object (level P) over ℝ
* `T`: the trajectory-specific object (level T) over ℝ, whose form is claimed
* `Φ`: the function of the event pairs

The result is the proposition that `v = Φ ps` whenever `SMTPAtEv P T ps v`. -/
def SMTPOfPairs (P : PPObject ℝ) (T : TPObject ℝ) (Φ : List (ℝ × ℝ) → ℝ) : Prop :=
  ∀ (ps : List (ℝ × ℝ)) (v : ℝ), SMTPAtEv P T ps v → v = Φ ps

/-- **the second form of Proposition 5, per event**:
`T = λ ld Σ_k γ^(t_k − t_0) [d_k] 2^(−η P_k)` with `λ > 0`, `γ ∈ (0, 1)`, `η < 0`.

* `P`: the aggregate object (level P) over ℝ
* `T`: the trajectory-specific object (level T) over ℝ, whose form is claimed

The result is the proposition that `T` has that form for some `λ`, `γ`, `η`. -/
def SMTPSecondFormEv (P : PPObject ℝ) (T : TPObject ℝ) : Prop :=
  ∃ lam γ η : ℝ, 0 < lam ∧ 0 < γ ∧ γ < 1 ∧ η < 0 ∧
    SMTPOfPairs P T fun ps =>
      lam * Real.logb 2 (evDiscSum γ (ps.map fun p => ((2 : ℝ) ^ (-(η * p.1)), p.2)))

/-- **the third form of Proposition 5, per event**:
`T = −λ ld Σ_k γ^(t_k − t_0) [d_k] 2^(−η P_k)` with `λ > 0`, `γ ∈ (0, 1)`, `η > 0`.

* `P`: the aggregate object (level P) over ℝ
* `T`: the trajectory-specific object (level T) over ℝ, whose form is claimed

The result is the proposition that `T` has that form for some `λ`, `γ`, `η`. -/
def SMTPThirdFormEv (P : PPObject ℝ) (T : TPObject ℝ) : Prop :=
  ∃ lam γ η : ℝ, 0 < lam ∧ 0 < γ ∧ γ < 1 ∧ 0 < η ∧
    SMTPOfPairs P T fun ps =>
      -(lam * Real.logb 2 (evDiscSum γ (ps.map fun p => ((2 : ℝ) ^ (-(η * p.1)), p.2))))

/-! ### Level L, on T per event -/

/-- **long-term power against the law of T per event**: in some admissible timed situation with
unit weights and counted humans, at some start state `x`, the law of T over the plays from `x`
(under the plain law) is `ℓ` and L at `x` is `v`.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `T`: the trajectory-specific object (level T)
* `L`: the long-term object (level L)
* `ℓ`: the law of the value of T, a finite measure
* `v`: the value of L

The result is the proposition that some such situation realises `(ℓ, v)`. -/
def SMLPAtEv (T : TPObject K) (L : LPObject K) (ℓ : Meas K K) (v : K) : Prop :=
  ∃ (σ : TimedSit K) (x : σ.X), σ.Adm ∧ σ.Unit ∧ σ.humans ≠ [] ∧ σ.start x = true ∧
    valueLaw (σ.plainLaw x) (σ.tpv T x) = ℓ ∧ σ.lpv L x = v

/-- **(L1a), per event**: equal realised laws give equal values of L.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `T`: the trajectory-specific object (level T)
* `L`: the long-term object (level L) that the axiom constrains

The result is the proposition that `L` meets (L1a) per event. -/
def AxiomL1aEv (T : TPObject K) (L : LPObject K) : Prop :=
  ∀ (ℓ : Meas K K) (v v' : K), SMLPAtEv T L ℓ v → SMLPAtEv T L ℓ v' → v = v'

/-- **raising the law raises L, per event** (the first half of (L2a)).

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `T`: the trajectory-specific object (level T)
* `L`: the long-term object (level L)

The result is the proposition that `RaisesLaw ℓ ℓ'` gives `v < v'` on realised pairs. -/
def LPRaisesEv (T : TPObject K) (L : LPObject K) : Prop :=
  ∀ (ℓ ℓ' : Meas K K) (v v' : K), SMLPAtEv T L ℓ v → SMLPAtEv T L ℓ' v' → RaisesLaw ℓ ℓ' →
    v < v'

/-- **continuity on bounded laws, per event** (the second half of (L2a)).

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `T`: the trajectory-specific object (level T)
* `L`: the long-term object (level L)

The result is the proposition that L is continuous in the law (`NearLaw`) among realised laws
bounded by any `R`. -/
def LPContBoundedEv (T : TPObject K) (L : LPObject K) : Prop :=
  ∀ (ℓ : Meas K K) (v : K), SMLPAtEv T L ℓ v → ∀ R ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
    ∀ (ℓ' : Meas K K) (v' : K), SMLPAtEv T L ℓ' v' → BoundedLaw R ℓ' → NearLaw δ ℓ ℓ' →
      |v' - v| < ε

/-- **(L2a), per event**: `LPRaisesEv` and `LPContBoundedEv`.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `T`: the trajectory-specific object (level T)
* `L`: the long-term object (level L) that the axiom constrains

The result is the proposition that `L` meets (L2a) per event. -/
def AxiomL2aEv (T : TPObject K) (L : LPObject K) : Prop :=
  LPRaisesEv T L ∧ LPContBoundedEv T L

/-- **(L3a), per event**: a common atom `p δ_x` of two realised laws, replaced by `p δ_x'` in
both, keeps the ordering.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `T`: the trajectory-specific object (level T)
* `L`: the long-term object (level L) that the axiom constrains

The result is the proposition that `L` meets (L3a) per event. -/
def AxiomL3aEv (T : TPObject K) (L : LPObject K) : Prop :=
  ∀ (μ₁ μ₂ : Meas K K) (p x x' v₁ v₂ v₁' v₂' : K), 0 < p →
    SMLPAtEv T L (μ₁ + Finsupp.single x p) v₁ → SMLPAtEv T L (μ₂ + Finsupp.single x p) v₂ →
    SMLPAtEv T L (μ₁ + Finsupp.single x' p) v₁' → SMLPAtEv T L (μ₂ + Finsupp.single x' p) v₂' →
    (v₁ < v₂ ↔ v₁' < v₂')

/-- **(L3c), per event**: a common part `ρ` of two realised laws, replaced by a part `ρ'` of the
same mass in both, keeps the ordering.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `T`: the trajectory-specific object (level T)
* `L`: the long-term object (level L) that the axiom constrains

The result is the proposition that `L` meets (L3c) per event. -/
def AxiomL3cEv (T : TPObject K) (L : LPObject K) : Prop :=
  ∀ (μ₁ μ₂ ρ ρ' : Meas K K) (v₁ v₂ v₁' v₂' : K), (∀ x, 0 ≤ ρ x) → (∀ x, 0 ≤ ρ' x) →
    Meas.mass ρ = Meas.mass ρ' →
    SMLPAtEv T L (μ₁ + ρ) v₁ → SMLPAtEv T L (μ₂ + ρ) v₂ →
    SMLPAtEv T L (μ₁ + ρ') v₁' → SMLPAtEv T L (μ₂ + ρ') v₂' →
    (v₁ < v₂ ↔ v₁' < v₂')

/-- **(L4a), per event**: shifting two realised laws by the same `δ < 0` keeps the ordering.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `T`: the trajectory-specific object (level T)
* `L`: the long-term object (level L) that the axiom constrains

The result is the proposition that `L` meets (L4a) per event. -/
def AxiomL4aEv (T : TPObject K) (L : LPObject K) : Prop :=
  ∀ (ℓ ℓ' : Meas K K) (δ a b a' b' : K), δ < 0 → SMLPAtEv T L ℓ a → SMLPAtEv T L ℓ' b →
    SMLPAtEv T L (Finsupp.mapDomain (fun x => x + δ) ℓ) a' →
    SMLPAtEv T L (Finsupp.mapDomain (fun x => x + δ) ℓ') b' → a < b → a' < b'

/-- **(L4-SC), per event**: the change `L(x₁, x₂) − L(x₁)` that a static component brings
depends only on the number `k` of goals of each counted human that contain its state and on the
number of counted humans, with unit weights and weak coverage at the start states of the plays of
the products.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `L`: the long-term object (level L) that the axiom constrains

The result is the proposition that `L` meets (L4-SC) on the timed part. -/
def AxiomL4SCEv (L : LPObject K) : Prop :=
  ∀ (σ₁ σ₂ : TimedSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (x₁ : σ₁.X) (x₂ : σ₂.X)
    (σ₁' σ₂' : TimedSit K) (μ' : σ₁'.S.M → σ₂'.S.M) (κ' : σ₂'.S.M → σ₁'.S.M) (x₁' : σ₁'.X)
    (x₂' : σ₂'.X) (k : ℕ),
    StaticPairSM σ₁ σ₂ μ κ x₁ x₂ → σ₁.Unit → σ₂.Unit → σ₁.humans ≠ [] →
    WeakCoverage (σ₁.par σ₂ μ κ).W (σ₁.par σ₂ μ κ).H (σ₁.par σ₂ μ κ).π σ₁.humans
      ((σ₁.par σ₂ μ κ).playStarts (x₁, x₂, .fresh)) →
    StaticPairSM σ₁' σ₂' μ' κ' x₁' x₂' → σ₁'.Unit → σ₂'.Unit → σ₁'.humans ≠ [] →
    WeakCoverage (σ₁'.par σ₂' μ' κ').W (σ₁'.par σ₂' μ' κ').H (σ₁'.par σ₂' μ' κ').π σ₁'.humans
      ((σ₁'.par σ₂' μ' κ').playStarts (x₁', x₂', .fresh)) →
    σ₁.humans.length = σ₁'.humans.length →
    σ₂.GoalCountAt σ₂.humans x₂ k → σ₂'.GoalCountAt σ₂'.humans x₂' k →
    (σ₁.par σ₂ μ κ).lpv L (x₁, x₂, .fresh) - σ₁.lpv L x₁
      = (σ₁'.par σ₂' μ' κ').lpv L (x₁', x₂', .fresh) - σ₁'.lpv L x₁'

/-- **(L5-S), per event**: with one counted human and unit weights, L at `(x₁, x₂, fresh)` in
the race product with a static component is `L(x₁) + L(x₂)`.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `L`: the long-term object (level L) that the axiom constrains

The result is the proposition that `L` meets (L5-S) on the timed part. -/
def AxiomL5SEv (L : LPObject K) : Prop :=
  ∀ (σ₁ σ₂ : TimedSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M) (x₁ : σ₁.X)
    (x₂ : σ₂.X), StaticPairSM σ₁ σ₂ μ κ x₁ x₂ → σ₁.Unit → σ₂.Unit → σ₁.humans = [h] →
    WeakCoverage (σ₁.par σ₂ μ κ).W (σ₁.par σ₂ μ κ).H (σ₁.par σ₂ μ κ).π σ₁.humans
      ((σ₁.par σ₂ μ κ).playStarts (x₁, x₂, .fresh)) →
    (σ₁.par σ₂ μ κ).lpv L (x₁, x₂, .fresh) = σ₁.lpv L x₁ + σ₂.lpv L x₂

/-- **(L-RA), per event**: a mean-preserving spread of a realised law lowers L.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `T`: the trajectory-specific object (level T)
* `L`: the long-term object (level L) that the axiom constrains

The result is the proposition that `L` meets (L-RA) per event. -/
def AxiomLRAEv (T : TPObject K) (L : LPObject K) : Prop :=
  ∀ (ℓ ℓ' : Meas K K) (v v' : K), SMLPAtEv T L ℓ v → SMLPAtEv T L ℓ' v' → SpreadsLaw ℓ ℓ' →
    v' < v

/-- **(L-T4), per event**: an atom of a fixed weight `p ∈ (0, 1)` moved upwards changes L by a
bounded amount.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `T`: the trajectory-specific object (level T)
* `L`: the long-term object (level L) that the axiom constrains

The result is the proposition that `L` meets (L-T4) per event. -/
def AxiomLT4Ev (T : TPObject K) (L : LPObject K) : Prop :=
  ∀ (μ : Meas K K) (p y₀ v₀ : K), (∀ u, 0 ≤ μ u) → 0 < p → p < 1 →
    SMLPAtEv T L (μ + Finsupp.single y₀ p) v₀ → ∃ B : K,
      ∀ (y v : K), y₀ ≤ y → SMLPAtEv T L (μ + Finsupp.single y p) v → |v - v₀| ≤ B

/-- on realised pairs per event, L is the function `Ψ` of the law of T.

* `T`: the trajectory-specific object (level T) over ℝ, whose law is read
* `L`: the long-term object (level L) over ℝ, whose form is claimed
* `Ψ`: the function of the law

The result is the proposition that `v = Ψ ℓ` whenever `SMLPAtEv T L ℓ v`. -/
def SMLPOfLawEv (T : TPObject ℝ) (L : LPObject ℝ) (Ψ : Meas ℝ ℝ → ℝ) : Prop :=
  ∀ (ℓ : Meas ℝ ℝ) (v : ℝ), SMLPAtEv T L ℓ v → v = Ψ ℓ

/-- **the first form of Proposition 6, per event**: `L = λ E T`, `λ ≠ 0`.

* `T`: the trajectory-specific object (level T) over ℝ
* `L`: the long-term object (level L) over ℝ, whose form is claimed

The result is the proposition that `L` has that form for some `λ`. -/
def SMLPFirstFormEv (T : TPObject ℝ) (L : LPObject ℝ) : Prop :=
  ∃ lam : ℝ, lam ≠ 0 ∧ SMLPOfLawEv T L fun ℓ => lam * ℓ.sum fun x w => w * x

/-- **the second form of Proposition 6, per event**: `L = λ ld E 2^(−ρT)`, `λ ≠ 0`, `ρ < 0`.

* `T`: the trajectory-specific object (level T) over ℝ
* `L`: the long-term object (level L) over ℝ, whose form is claimed

The result is the proposition that `L` has that form for some `λ`, `ρ`. -/
def SMLPSecondFormEv (T : TPObject ℝ) (L : LPObject ℝ) : Prop :=
  ∃ lam ρ : ℝ, lam ≠ 0 ∧ ρ < 0 ∧
    SMLPOfLawEv T L fun ℓ => lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))

/-- **the third form of Proposition 6, per event**: `L = −λ ld E 2^(−ρT)`, `λ ≠ 0`, `ρ > 0`.

* `T`: the trajectory-specific object (level T) over ℝ
* `L`: the long-term object (level L) over ℝ, whose form is claimed

The result is the proposition that `L` has that form for some `λ`, `ρ`. -/
def SMLPThirdFormEv (T : TPObject ℝ) (L : LPObject ℝ) : Prop :=
  ∃ lam ρ : ℝ, lam ≠ 0 ∧ 0 < ρ ∧
    SMLPOfLawEv T L fun ℓ => -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))))

/-! ### Level T, instant reading -/

/-- **the value of P at the age `u` of a play, as a split exposes it**: some admissible split
`σ'` of waits of `σ` with unit weights has a play from `ι x` whose start states, the new ones
left out, are the images of those of `hist`, and whose last start state at the age `u` (time
`u` after `x`) has the aggregate `p₀`.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `P`: the aggregate object (level P)
* `σ`: the timed situation
* `x`: the start state of the play
* `hist`: the play
* `u`: the age, counted from the time of `x`
* `p₀`: the value of P

The result is that proposition. -/
def InstValue (P : PPObject K) (σ : TimedSit K) (x : σ.X) (hist : List (Move σ.S σ.X))
    (u p₀ : K) : Prop :=
  ∃ (σ' : TimedSit K) (ι : σ.X → σ'.X) (new : σ'.X → Bool) (hist' : List (Move σ'.S σ'.X))
    (a b : List σ'.X) (y : σ'.X),
    σ'.Adm ∧ σ'.Unit ∧ σ.SplitOf σ' ι new ∧ σ'.IsPlay (ι x) hist' ∧
    (σ'.W.startSeq (ι x) hist').filter (fun z => !new z) = (σ.W.startSeq x hist).map ι ∧
    σ'.W.startSeq (ι x) hist' = a ++ y :: b ∧ σ'.t y - σ.t x = u ∧
    (∀ z ∈ b, u < σ'.t z - σ.t x) ∧ σ'.ppv P y = p₀

/-- **the path of P along a play**: `p` is `0` before the start, the value that the splits
expose at every age `u` before the end (`InstValue`; every such age is exposed, and all splits
agree), and P at the end state from the end on.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `P`: the aggregate object (level P)
* `σ`: the timed situation
* `x`: the start state of the play
* `hist`: the play
* `p`: the path, a function of the age

The result is the proposition that `p` is the path of P along `hist`. -/
def InstPath (P : PPObject K) (σ : TimedSit K) (x : σ.X) (hist : List (Move σ.S σ.X))
    (p : K → K) : Prop :=
  (∀ u, u < 0 → p u = 0) ∧
  (∀ u, 0 ≤ u → u < σ.t (EventGameForm.endState x hist) - σ.t x →
    (∃ p₀, InstValue P σ x hist u p₀) ∧ ∀ p₀, InstValue P σ x hist u p₀ → p u = p₀) ∧
  ∀ u, σ.t (EventGameForm.endState x hist) - σ.t x ≤ u →
    p u = σ.ppv P (EventGameForm.endState x hist)

/-- **trajectory-specific power against the path of P**, as far as the timed part with unit
weights realises it: some play of some admissible timed situation with unit weights and counted
humans has the path `p` of P (`InstPath`), the duration `D` and the value `v` of T.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T)
* `p`: the path of P
* `D`: the duration of the play (the time of its end state after its start)
* `v`: the value of T

The result is the proposition that `(p, D, v)` is realised. -/
def SMTPAtInst (P : PPObject K) (T : TPObject K) (p : K → K) (D v : K) : Prop :=
  ∃ (σ : TimedSit K) (x : σ.X) (hist : List (Move σ.S σ.X)), σ.Adm ∧ σ.Unit ∧
    σ.humans ≠ [] ∧ σ.IsPlay x hist ∧ σ.t (EventGameForm.endState x hist) - σ.t x = D ∧
    InstPath P σ x hist p ∧ σ.tpv T x hist = v

/-- **a path with a first segment**: the value `z` on `[0, d)`, then the path `p` delayed by
`d`; `0` before the start.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `z`: the value of the first segment
* `d`: its length
* `p`: the path after it

The result is the new path. -/
def prefixPath (z d : K) (p : K → K) : K → K := fun u =>
  if u < 0 then 0 else if u < d then z else p (u - d)

/-- **a path lowered by `δ`** from the start on; `0` before the start.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `δ`: the shift
* `p`: the path

The result is the new path. -/
def shiftPath (δ : K) (p : K → K) : K → K := fun u => if u < 0 then 0 else p u + δ

/-- **(T1), instant reading**: T is one function of the path of P.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (T1) on the instant reading. -/
def AxiomT1Inst (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (p : K → K) (D D' v v' : K), SMTPAtInst P T p D v → SMTPAtInst P T p D' v' → v = v'

/-- **(T2), instant reading**: a path at least as high everywhere and higher on an interval of
positive length gives a higher T; T is continuous in the path, uniformly in the age.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (T2) on the instant reading. -/
def AxiomT2Inst (P : PPObject K) (T : TPObject K) : Prop :=
  (∀ (p q : K → K) (a b D D' v w : K), a < b → (∀ u, p u ≤ q u) →
    (∀ u, a ≤ u → u < b → p u < q u) → SMTPAtInst P T p D v → SMTPAtInst P T q D' w → v < w) ∧
  ∀ (p : K → K) (D v : K), SMTPAtInst P T p D v → ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
    ∀ (q : K → K) (D' w : K), SMTPAtInst P T q D' w → (∀ u, |q u - p u| < δ) → |w - v| < ε

/-- **(T3), instant reading**: two paths with a common segment on `[a, b)`, the segment replaced
by another common one in both, keep the ordering.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (T3) on the instant reading. -/
def AxiomT3Inst (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (p₁ p₂ p₁' p₂' : K → K) (a b D₁ D₂ D₁' D₂' v₁ v₂ v₁' v₂' : K),
    (∀ u, a ≤ u → u < b → p₁ u = p₂ u ∧ p₁' u = p₂' u) →
    (∀ u, u < a ∨ b ≤ u → p₁' u = p₁ u ∧ p₂' u = p₂ u) →
    SMTPAtInst P T p₁ D₁ v₁ → SMTPAtInst P T p₂ D₂ v₂ →
    SMTPAtInst P T p₁' D₁' v₁' → SMTPAtInst P T p₂' D₂' v₂' → (v₁ < v₂ ↔ v₁' < v₂')

/-- **(T4a), instant reading**: the end state held one unit longer and then a last value `y`,
with `y` large, changes T by little.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (T4a) on the instant reading. -/
def AxiomT4aInst (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (p : K → K) (D v : K), SMTPAtInst P T p D v → ∀ ε : K, 0 < ε → ∃ B : K,
    ∀ (q : K → K) (D' y v' : K), SMTPAtInst P T q D' v' → (∀ u, u < D + 1 → q u = p u) →
      (∀ u, D + 1 ≤ u → q u = y) → B < y → |v' - v| < ε

/-- **(T5), instant reading**: a common first segment of positive length keeps the ordering,
both ways.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (T5) on the instant reading. -/
def AxiomT5Inst (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (p q : K → K) (z d D₁ D₂ D₁' D₂' a b a' b' : K), 0 < d →
    SMTPAtInst P T p D₁ a → SMTPAtInst P T q D₂ b →
    SMTPAtInst P T (prefixPath z d p) D₁' a' → SMTPAtInst P T (prefixPath z d q) D₂' b' →
    (a < b ↔ a' < b')

/-- **(T6), instant reading**: of two first segments of one positive length, the larger value
later is better.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (T6) on the instant reading. -/
def AxiomT6Inst (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (r : K → K) (x y d D D' a b : K), x < y → 0 < d →
    SMTPAtInst P T (prefixPath x d (prefixPath y d r)) D a →
    SMTPAtInst P T (prefixPath y d (prefixPath x d r)) D' b → a < b

/-- **(T7), instant reading** (as (T7d)): lowering two paths of plays of the same duration by
the same `δ < 0` keeps their ordering.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `P`: the aggregate object (level P)
* `T`: the trajectory-specific object (level T) that the axiom constrains

The result is the proposition that `T` meets (T7) on the instant reading. -/
def AxiomT7Inst (P : PPObject K) (T : TPObject K) : Prop :=
  ∀ (p q : K → K) (δ D D₁ D₂ a b a' b' : K), δ < 0 →
    SMTPAtInst P T p D a → SMTPAtInst P T q D b →
    SMTPAtInst P T (shiftPath δ p) D₁ a' → SMTPAtInst P T (shiftPath δ q) D₂ b' →
    a < b → a' < b'

end SafeAgents
