import SafeAgents.Power.Axioms.T

/-!
# The levels T and L weighted by duration

On the Tick domain T weights the values of P by time: a state that lasts no time contributes nothing
(ruling 56 (4)); in the instant reading (ruling 62 (a)) T reads P at every instant, so a pair `(x,
d)` of a value and a duration means "P has the value `x` for the time `d`". The readings are stated
on a realised relation `R : List (K × K) → K → Prop` between sequences of pairs (value of P,
duration) and values of T, so that they apply on every domain.

Moved from `Trial/Power/Axioms/Duration.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with
names, statements, proofs and documentation comments unchanged. Specification: plan task 2.1 (e).
`FindingTicks` followed in step W8 of `notes/phase-a-ptl-findings.md` (Section 4.7), proved, with
its statement and docstring unchanged but for its status.

Below, `R ps v` reads "the sequence `ps = [(x₁, d₁), …, (x_k, d_k)]` of pairs (value of P,
duration) is realised with the value `v` of T"; every axiom is a property of `R`.
-/

namespace SafeAgents

namespace Duration

/- `K`: the scalars, an ordered field (the values of P and T and the durations). -/
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Level T on sequences of pairs (value, duration) -/

/-- **(T0) instants**: an entry of duration 0 contributes nothing.  In a formula: for all
sequences `a`, `b` and values `x`, `R(a ++ (x, 0) :: b, v)` and `R(a ++ b, v')` give `v = v'`.

* `K`: the scalars
* `[Field K]`: `K` is a field
* `R`: the realised relation between sequences of pairs (value of P, duration) and values of T

The result is that proposition. -/
def AxiomT0 (R : List (K × K) → K → Prop) : Prop :=
  ∀ (a b : List (K × K)) (x v v' : K), R (a ++ (x, 0) :: b) v → R (a ++ b) v' → v = v'

/-- **(T1) on pairs**: T is one function of the sequence of pairs (value, duration): `R ps v` and
`R ps v'` give `v = v'`.

* `K`: the scalars
* `R`: the realised relation between sequences of pairs and values of T

The result is that proposition. -/
def AxiomT1 (R : List (K × K) → K → Prop) : Prop :=
  ∀ (ps : List (K × K)) (v v' : K), R ps v → R ps v' → v = v'

/-- **splitting an entry**: the entry `(x, d₁ + d₂)` and the two entries `(x, d₁)`, `(x, d₂)`
give the same value (the instant reading of a split wait).  In a formula: for `d₁, d₂ ≥ 0`,
`R(a ++ (x, d₁ + d₂) :: b, v)` and `R(a ++ (x, d₁) :: (x, d₂) :: b, v')` give `v = v'`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `R`: the realised relation between sequences of pairs and values of T

The result is that proposition. -/
def AxiomTSplit (R : List (K × K) → K → Prop) : Prop :=
  ∀ (a b : List (K × K)) (x d₁ d₂ v v' : K), 0 ≤ d₁ → 0 ≤ d₂ →
    R (a ++ (x, d₁ + d₂) :: b) v → R (a ++ (x, d₁) :: (x, d₂) :: b) v' → v = v'

/-- **(T2) on pairs**: strictly increasing in the value of one entry of positive duration.  In a
formula: for `d > 0` and `x < y`, `R(a ++ (x, d) :: b, v)` and `R(a ++ (y, d) :: b, w)` give
`v < w`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `R`: the realised relation between sequences of pairs and values of T

The result is that proposition. -/
def AxiomT2 (R : List (K × K) → K → Prop) : Prop :=
  ∀ (a b : List (K × K)) (x y d v w : K), 0 < d →
    R (a ++ (x, d) :: b) v → R (a ++ (y, d) :: b) w → x < y → v < w

/-- the total duration of a sequence of pairs, `∑_i d_i`

* `K`: the scalars
* `[Field K]`: `K` is a field
* `a`: the sequence of pairs (value, duration)

The result is the sum of the durations. -/
def totalDur (a : List (K × K)) : K := (a.map Prod.snd).sum

/-- **(T3) on pairs**: a common entry at the same time (after prefixes of equal total duration)
replaced in both sequences keeps the ordering.  In a formula: if `totalDur a = totalDur a'`, the
values `v, w` of `a ++ (z, d) :: b` and `a' ++ (z, d) :: b'` and the values `v', w'` of the
same with `z'` in place of `z` satisfy `v < w ↔ v' < w'`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `R`: the realised relation between sequences of pairs and values of T

The result is that proposition. -/
def AxiomT3 (R : List (K × K) → K → Prop) : Prop :=
  ∀ (a b a' b' : List (K × K)) (z z' d v w v' w' : K), totalDur a = totalDur a' →
    R (a ++ (z, d) :: b) v → R (a' ++ (z, d) :: b') w →
    R (a ++ (z', d) :: b) v' → R (a' ++ (z', d) :: b') w' → (v < w ↔ v' < w')

/-- **(T4) on pairs**: a final entry of positive duration with a value large enough changes T by
less than `ε`.  In a formula: if `R(ps, v)` and `d > 0`, then for every `ε > 0` there is a bound
`B` such that `R(ps ++ [(y, d)], v')` with `y > B` gives `|v' − v| < ε`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `R`: the realised relation between sequences of pairs and values of T

The result is that proposition. -/
def AxiomT4 (R : List (K × K) → K → Prop) : Prop :=
  ∀ (ps : List (K × K)) (v d : K), R ps v → 0 < d → ∀ ε : K, 0 < ε → ∃ B : K,
    ∀ (y v' : K), R (ps ++ [(y, d)]) v' → B < y → |v' - v| < ε

/-- **(T5) on pairs**: prepending an entry keeps the ordering.  In a formula: if `R(xs, a)`,
`R(ys, b)`, `R((z, d) :: xs, a')` and `R((z, d) :: ys, b')`, then `a < b ↔ a' < b'`.

* `K`: the scalars
* `[LinearOrder K]`: a linear order on `K`
* `R`: the realised relation between sequences of pairs and values of T

The result is that proposition. -/
def AxiomT5 (R : List (K × K) → K → Prop) : Prop :=
  ∀ (xs ys : List (K × K)) (z d a b a' b' : K), R xs a → R ys b →
    R ((z, d) :: xs) a' → R ((z, d) :: ys) b' → (a < b ↔ a' < b')

/-- **(T6) on pairs**: of two consecutive entries of equal positive duration, the larger value
first gives the larger T.  In a formula: for `d > 0` and `x < y`, `R((x, d) :: (y, d) :: zs, a)`
and `R((y, d) :: (x, d) :: zs, b)` give `a < b`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `R`: the realised relation between sequences of pairs and values of T

The result is that proposition. -/
def AxiomT6 (R : List (K × K) → K → Prop) : Prop :=
  ∀ (zs : List (K × K)) (x y d a b : K), 0 < d → x < y →
    R ((x, d) :: (y, d) :: zs) a → R ((y, d) :: (x, d) :: zs) b → a < b

/-- **(T7) on pairs**: shifting every value by `δ < 0`, the durations fixed, keeps the
ordering.  In a formula: if `R(xs, a)`, `R(ys, b)` and `a < b`, and `a'`, `b'` are the values of
`xs` and `ys` with every `x_i` replaced by `x_i + δ`, then `a' < b'`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `R`: the realised relation between sequences of pairs and values of T

The result is that proposition. -/
def AxiomT7 (R : List (K × K) → K → Prop) : Prop :=
  ∀ (xs ys : List (K × K)) (δ a b a' b' : K), δ < 0 → R xs a → R ys b →
    R (xs.map fun p => (p.1 + δ, p.2)) a' → R (ys.map fun p => (p.1 + δ, p.2)) b' →
    a < b → a' < b'

/-! ### Level L on laws of sequences of pairs -/

/-- a sequence without its instants: the entries of duration 0 removed

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `ps`: the sequence of pairs (value, duration)

The result is the subsequence of the entries with `d ≠ 0`. -/
def dropInstants (ps : List (K × K)) : List (K × K) := ps.filter fun p => p.2 ≠ 0

/-- one split of an entry: `qs` arises from `ps` by replacing one entry `(x, d₁ + d₂)` with
`(x, d₁), (x, d₂)`, where `d₁, d₂ ≥ 0`

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `ps`: the sequence before the split
* `qs`: the sequence after it

The result is that proposition. -/
def SplitStep (ps qs : List (K × K)) : Prop :=
  ∃ (a b : List (K × K)) (x d₁ d₂ : K), 0 ≤ d₁ ∧ 0 ≤ d₂ ∧
    ps = a ++ (x, d₁ + d₂) :: b ∧ qs = a ++ (x, d₁) :: (x, d₂) :: b

/-- `qs` refines `ps` by splits: the reflexive and transitive closure of `SplitStep`

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order

The result is the relation `Refines ps qs` on sequences of pairs: `qs` arises from `ps` by
finitely many splits (none included). -/
def Refines : List (K × K) → List (K × K) → Prop := Relation.ReflTransGen SplitStep

/-- **(L0) instants**: L read on the law of the sequences of pairs is unchanged when every
trajectory drops its instants.  In a formula: `RL(ℓ, v)` and `RL(dropInstants_* ℓ, v')` give
`v = v'`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `RL`: the realised relation between laws `ℓ` of sequences of pairs (value of P, duration)
  and values of L

The result is that proposition. -/
def AxiomL0 (RL : Meas K (List (K × K)) → K → Prop) : Prop :=
  ∀ (ℓ : Meas K (List (K × K))) (v v' : K), RL ℓ v →
    RL (Finsupp.mapDomain dropInstants ℓ) v' → v = v'

/-- **splitting in L**: L read on the law of the sequences of pairs is unchanged when every
trajectory is refined by splits.  In a formula: for every map `sp` with `Refines ps (sp ps)` for
all `ps`, `RL(ℓ, v)` and `RL(sp_* ℓ, v')` give `v = v'`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `RL`: the realised relation between laws of sequences of pairs and values of L

The result is that proposition. -/
def AxiomLSplit (RL : Meas K (List (K × K)) → K → Prop) : Prop :=
  ∀ (ℓ : Meas K (List (K × K))) (sp : List (K × K) → List (K × K)) (v v' : K),
    (∀ ps, Refines ps (sp ps)) → RL ℓ v → RL (Finsupp.mapDomain sp ℓ) v' → v = v'

/-! ### The Round domain, and tick sequences -/

/-- **the realised pairs on the Round domain**: every duration is 1.  `TPAtUnit P T 𝒟 ps v`:
the values of P in `ps` with the value `v` of T are realised on `𝒟` (`TPAt`), and every
duration in `ps` is 1.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain
* `ps`: the sequence of pairs (value of P, duration)
* `v`: the value of T

The result is that proposition. -/
def TPAtUnit (P : RoundPPObject K) (T : RoundTPObject K) (𝒟 : RoundDomain K) (ps : List (K × K))
    (v : K) : Prop :=
  TPAt P T 𝒟 (ps.map Prod.fst) v ∧ ∀ p ∈ ps, p.2 = 1

omit [IsStrictOrderedRing K] in
/-- **on the Round domain (T1) on pairs is (T1a)**

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `𝒟`: the domain

The result: (T1) for the relation `TPAtUnit P T 𝒟` holds if and only if (T1a) holds for `P`,
`T` and `𝒟`. -/
theorem axiomT1_unit_iff (P : RoundPPObject K) (T : RoundTPObject K) (𝒟 : RoundDomain K) :
    AxiomT1 (TPAtUnit P T 𝒟) ↔ AxiomT1a P T 𝒟 := by
  constructor
  · intro h xs v v' hv hv'
    have hx : (xs.map fun x => (x, (1 : K))).map Prod.fst = xs := by
      simp [List.map_map, Function.comp_def]
    have h1 : ∀ p ∈ xs.map fun x => (x, (1 : K)), p.2 = 1 := by simp
    exact h _ v v' ⟨by rw [hx]; exact hv, h1⟩ ⟨by rw [hx]; exact hv', h1⟩
  · rintro h ps v v' ⟨hv, -⟩ ⟨hv', -⟩
    exact h _ v v' hv hv'

/-- the tick sequence of pairs with durations in ℕ: each value once for each unit of time; for
`[(x₁, d₁), …]` the list of `d₁` copies of `x₁`, then `d₂` copies of `x₂`, and so on

* `K`: the scalars
* `ps`: the sequence of pairs (value, duration in ℕ)

The result is the list of values, one per tick. -/
def ticksOf (ps : List (K × ℕ)) : List K := ps.flatMap fun p => List.replicate p.2 p.1

/-- pairs with durations in ℕ, read in the field

* `K`: the scalars
* `[Field K]`: `K` is a field
* `ps`: the sequence of pairs (value, duration in ℕ)

The result is the same sequence with each duration cast to `K`. -/
def castDur (ps : List (K × ℕ)) : List (K × K) := ps.map fun p => (p.1, (p.2 : K))

/-- the domain realises the steps: removing an instant and splitting an entry of a realised
sequence give realised sequences.  In a formula: if `a ++ (x, 0) :: b` is realised (with some
value) then so is `a ++ b`; if `a ++ (x, d₁ + d₂) :: b` is realised with `d₁, d₂ ≥ 0`, then so
is `a ++ (x, d₁) :: (x, d₂) :: b`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `R`: the realised relation between sequences of pairs and values of T

The result is that proposition. -/
def ClosedUnderSteps (R : List (K × K) → K → Prop) : Prop :=
  (∀ (a b : List (K × K)) (x v : K), R (a ++ (x, 0) :: b) v → ∃ v', R (a ++ b) v') ∧
  (∀ (a b : List (K × K)) (x d₁ d₂ v : K), 0 ≤ d₁ → 0 ≤ d₂ → R (a ++ (x, d₁ + d₂) :: b) v →
    ∃ v', R (a ++ (x, d₁) :: (x, d₂) :: b) v')

/-! ### With durations in ℕ, T is a function of the tick sequence (step W8) -/

/-- **A realised sequence of pairs with durations in ℕ reaches its tick sequence** (the claim of
`notes/phase-a-ptl-findings.md`, Section 4.7): if `a ++ castDur ps` is realised with the value
`v`, then `a` followed by the ticks of `ps`, each with duration 1, is realised with a value
`w = v`.  By induction on `ps`, then on the duration `k` of its head: an entry `(x, 0)` is removed
by the first part of `ClosedUnderSteps` and (T0); an entry `(x, k + 1)` is split into `(x, 1)`
and `(x, k)` by the second part and `AxiomTSplit`, and `(x, 1)` is moved into `a`.

* `K`: the scalars (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `R`: the realised relation between sequences of pairs (value of P, duration) and values of T
* `hc`: the domain realises the steps (`ClosedUnderSteps R`)
* `h0`: the reading (T0), an entry of duration 0 contributes nothing
* `hs`: the split reading `AxiomTSplit`
* `ps`: the sequence of pairs (value, duration in ℕ) that is brought to its ticks
* `a`: the sequence of pairs before it
* `v`: the value realised with `a ++ castDur ps`; the unnamed hypothesis after it is that `R`
  relates `a ++ castDur ps` to `v`

The result is a value `w` with `R (a ++ (ticksOf ps).map fun x => (x, 1)) w` and `v = w`. -/
private theorem findingTicks_normalForm (R : List (K × K) → K → Prop) (hc : ClosedUnderSteps R)
    (h0 : AxiomT0 R) (hs : AxiomTSplit R) :
    ∀ (ps : List (K × ℕ)) (a : List (K × K)) (v : K), R (a ++ castDur ps) v →
      ∃ w, R (a ++ (ticksOf ps).map fun x => (x, (1 : K))) w ∧ v = w
  | [], a, v, hv => ⟨v, by simpa [castDur, ticksOf] using hv, rfl⟩
  | (x, k) :: ps, a, v, hv => by
    induction k generalizing a v with
    | zero =>
      -- the entry `(x, 0)` is removed: (T0)
      have hv0 : R (a ++ (x, 0) :: castDur ps) v := by simpa [castDur] using hv
      obtain ⟨v', hv'⟩ := hc.1 a _ x v hv0
      obtain ⟨w, hw, rfl⟩ := findingTicks_normalForm R hc h0 hs ps a v' hv'
      exact ⟨v', by simpa [ticksOf] using hw, h0 a _ x v v' hv0 hv'⟩
    | succ k ih =>
      -- the entry `(x, k + 1)` is split into `(x, 1)`, `(x, k)`, and `(x, 1)` moves into `a`
      have hv1 : R (a ++ (x, 1 + (k : K)) :: castDur ps) v := by
        simpa [castDur, add_comm] using hv
      obtain ⟨v', hv'⟩ := hc.2 a _ x 1 k v zero_le_one (Nat.cast_nonneg k) hv1
      have e := hs a _ x 1 k v v' zero_le_one (Nat.cast_nonneg k) hv1 hv'
      have hv'' : R ((a ++ [(x, 1)]) ++ castDur ((x, k) :: ps)) v' := by
        simpa [castDur] using hv'
      obtain ⟨w, hw, rfl⟩ := ih (a ++ [(x, 1)]) v' hv''
      refine ⟨v', ?_, e⟩
      simpa [ticksOf, List.replicate_succ] using hw

/-- **with durations in ℕ, T is a function of the tick sequence**: under (T0), the split and
(T1), on a domain that realises the steps, two realised sequences of pairs with the same tick
sequence have the same value.

Status [proved]: split every entry `(x, k)` into `k` entries `(x, 1)` and remove the entries
`(x, 0)`; every step keeps the value, and both sequences end at the sequence of their ticks, each
with duration 1.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `R`: the realised relation between sequences of pairs (value of P, duration) and values of T
* `hc`: the domain realises the steps (`ClosedUnderSteps R`: removing an instant and splitting
  an entry keep a sequence realised)
* `h0`: the reading (T0), an entry of duration 0 contributes nothing
* `hs`: the split reading, `(x, d₁ + d₂)` and `(x, d₁), (x, d₂)` give the same value
* `h1`: the reading (T1) on pairs, T is one function of the sequence of pairs
* `ps`, `qs`: two sequences of pairs (value, duration in ℕ)
* `v`, `v'`: the values of T realised with `ps` and with `qs`
* `ht`: `ps` and `qs` have the same tick sequence (`ticksOf`: each value once per unit of time)
* `hv`: `R` relates `ps`, its durations cast to `K` (`castDur`), to `v`
* `hv'`: `R` relates `qs`, cast likewise, to `v'`

The result is `v = v'`. -/
theorem FindingTicks (R : List (K × K) → K → Prop) (hc : ClosedUnderSteps R) (h0 : AxiomT0 R)
    (hs : AxiomTSplit R) (h1 : AxiomT1 R) (ps qs : List (K × ℕ)) (v v' : K)
    (ht : ticksOf ps = ticksOf qs) (hv : R (castDur ps) v) (hv' : R (castDur qs) v') :
    v = v' := by
  obtain ⟨w, hw, rfl⟩ := findingTicks_normalForm R hc h0 hs ps [] v hv
  obtain ⟨w', hw', rfl⟩ := findingTicks_normalForm R hc h0 hs qs [] v' hv'
  rw [ht] at hw
  exact h1 _ _ _ hw hw'

end Duration

end SafeAgents
