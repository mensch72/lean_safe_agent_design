import Trial.Power.Axioms.T

/-!
# Trial: the levels T and L weighted by duration

On the Tick domain T weights the values of P by time: a state that lasts no time contributes
nothing (ruling 56 (4)); in the instant reading (ruling 62 (a)) T reads P at every instant, so a
pair `(x, d)` of a value and a duration means "P has the value `x` for the time `d`".  The
readings here are stated on a realised relation `R : List (K × K) → K → Prop` between sequences
of pairs (value of P, duration) and values of T, so that they apply on every domain; durations
are elements of the field.

* **Instances.**  On the Round domain every duration is 1 (`TPAtUnit`), and the reading (T1) on
  pairs is (T1a) (`Duration.axiomT1_unit_iff`).  On the Tick domain, with durations 0 or 1, the
  readings of `Trial/Power/TickReadings.lean` on tick sequences are the instances.
* **Readings** (namespace `Duration`, each a predicate of its own): (T0) an entry of duration 0
  can be removed; (T1) one function of the pairs; `AxiomTSplit` splitting an entry
  `(x, d₁ + d₂)` into `(x, d₁)`, `(x, d₂)`; (T2) to (T7) in the forms of `T.lean`, with
  durations: a common entry "at the same place" is one at the same time (prefixes of equal total
  duration), impatience compares two entries of equal positive duration, the shift of (T7)
  leaves the durations.
* **Level L.**  The readings of `L.lean` read the law of the values of T and apply unchanged to
  a T weighted by duration.  Read on the law of the sequences of pairs, L is unchanged when every
  trajectory drops its instants (`Duration.AxiomL0`) or is refined by splits
  (`Duration.AxiomLSplit`).
* **Stated** (by hand, without proof): `Duration.FindingTicks`, with durations that are natural
  numbers (T0), the split and (T1) make T a function of the tick sequence, where the domain
  realises the steps.
-/

namespace SafeAgents

namespace Duration

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Level T on sequences of pairs (value, duration) -/

/-- **(T0) instants**: an entry of duration 0 contributes nothing -/
def AxiomT0 (R : List (K × K) → K → Prop) : Prop :=
  ∀ (a b : List (K × K)) (x v v' : K), R (a ++ (x, 0) :: b) v → R (a ++ b) v' → v = v'

/-- **(T1) on pairs**: T is one function of the sequence of pairs (value, duration) -/
def AxiomT1 (R : List (K × K) → K → Prop) : Prop :=
  ∀ (ps : List (K × K)) (v v' : K), R ps v → R ps v' → v = v'

/-- **splitting an entry**: the entry `(x, d₁ + d₂)` and the two entries `(x, d₁)`, `(x, d₂)`
give the same value (the instant reading of a split wait) -/
def AxiomTSplit (R : List (K × K) → K → Prop) : Prop :=
  ∀ (a b : List (K × K)) (x d₁ d₂ v v' : K), 0 ≤ d₁ → 0 ≤ d₂ →
    R (a ++ (x, d₁ + d₂) :: b) v → R (a ++ (x, d₁) :: (x, d₂) :: b) v' → v = v'

/-- **(T2) on pairs**: strictly increasing in the value of one entry of positive duration -/
def AxiomT2 (R : List (K × K) → K → Prop) : Prop :=
  ∀ (a b : List (K × K)) (x y d v w : K), 0 < d →
    R (a ++ (x, d) :: b) v → R (a ++ (y, d) :: b) w → x < y → v < w

/-- the total duration of a sequence of pairs -/
def totalDur (a : List (K × K)) : K := (a.map Prod.snd).sum

/-- **(T3) on pairs**: a common entry at the same time (after prefixes of equal total duration)
replaced in both sequences keeps the ordering -/
def AxiomT3 (R : List (K × K) → K → Prop) : Prop :=
  ∀ (a b a' b' : List (K × K)) (z z' d v w v' w' : K), totalDur a = totalDur a' →
    R (a ++ (z, d) :: b) v → R (a' ++ (z, d) :: b') w →
    R (a ++ (z', d) :: b) v' → R (a' ++ (z', d) :: b') w' → (v < w ↔ v' < w')

/-- **(T4) on pairs**: a final entry of positive duration with a value large enough changes T by
less than `ε` -/
def AxiomT4 (R : List (K × K) → K → Prop) : Prop :=
  ∀ (ps : List (K × K)) (v d : K), R ps v → 0 < d → ∀ ε : K, 0 < ε → ∃ B : K,
    ∀ (y v' : K), R (ps ++ [(y, d)]) v' → B < y → |v' - v| < ε

/-- **(T5) on pairs**: prepending an entry keeps the ordering -/
def AxiomT5 (R : List (K × K) → K → Prop) : Prop :=
  ∀ (xs ys : List (K × K)) (z d a b a' b' : K), R xs a → R ys b →
    R ((z, d) :: xs) a' → R ((z, d) :: ys) b' → (a < b ↔ a' < b')

/-- **(T6) on pairs**: of two consecutive entries of equal positive duration, the larger value
first gives the larger T -/
def AxiomT6 (R : List (K × K) → K → Prop) : Prop :=
  ∀ (zs : List (K × K)) (x y d a b : K), 0 < d → x < y →
    R ((x, d) :: (y, d) :: zs) a → R ((y, d) :: (x, d) :: zs) b → a < b

/-- **(T7) on pairs**: shifting every value by `δ < 0`, the durations fixed, keeps the
ordering -/
def AxiomT7 (R : List (K × K) → K → Prop) : Prop :=
  ∀ (xs ys : List (K × K)) (δ a b a' b' : K), δ < 0 → R xs a → R ys b →
    R (xs.map fun p => (p.1 + δ, p.2)) a' → R (ys.map fun p => (p.1 + δ, p.2)) b' →
    a < b → a' < b'

/-! ### Level L on laws of sequences of pairs -/

/-- a sequence without its instants -/
def dropInstants (ps : List (K × K)) : List (K × K) := ps.filter fun p => p.2 ≠ 0

/-- one split of an entry -/
def SplitStep (ps qs : List (K × K)) : Prop :=
  ∃ (a b : List (K × K)) (x d₁ d₂ : K), 0 ≤ d₁ ∧ 0 ≤ d₂ ∧
    ps = a ++ (x, d₁ + d₂) :: b ∧ qs = a ++ (x, d₁) :: (x, d₂) :: b

/-- `qs` refines `ps` by splits -/
def Refines : List (K × K) → List (K × K) → Prop := Relation.ReflTransGen SplitStep

/-- **(L0) instants**: L read on the law of the sequences of pairs is unchanged when every
trajectory drops its instants -/
def AxiomL0 (RL : Meas K (List (K × K)) → K → Prop) : Prop :=
  ∀ (ℓ : Meas K (List (K × K))) (v v' : K), RL ℓ v →
    RL (Finsupp.mapDomain dropInstants ℓ) v' → v = v'

/-- **splitting in L**: L read on the law of the sequences of pairs is unchanged when every
trajectory is refined by splits -/
def AxiomLSplit (RL : Meas K (List (K × K)) → K → Prop) : Prop :=
  ∀ (ℓ : Meas K (List (K × K))) (sp : List (K × K) → List (K × K)) (v v' : K),
    (∀ ps, Refines ps (sp ps)) → RL ℓ v → RL (Finsupp.mapDomain sp ℓ) v' → v = v'

/-! ### The Round domain, and tick sequences -/

/-- **the realised pairs on the Round domain**: every duration is 1 -/
def TPAtUnit (P : RoundPPObject K) (T : RoundTPObject K) (𝒟 : RoundDomain K) (ps : List (K × K))
    (v : K) : Prop :=
  TPAt P T 𝒟 (ps.map Prod.fst) v ∧ ∀ p ∈ ps, p.2 = 1

omit [IsStrictOrderedRing K] in
/-- **on the Round domain (T1) on pairs is (T1a)** -/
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

/-- the tick sequence of pairs with durations in ℕ: each value once for each unit of time -/
def ticksOf (ps : List (K × ℕ)) : List K := ps.flatMap fun p => List.replicate p.2 p.1

/-- pairs with durations in ℕ, read in the field -/
def castDur (ps : List (K × ℕ)) : List (K × K) := ps.map fun p => (p.1, (p.2 : K))

/-- the domain realises the steps: removing an instant and splitting an entry of a realised
sequence give realised sequences -/
def ClosedUnderSteps (R : List (K × K) → K → Prop) : Prop :=
  (∀ (a b : List (K × K)) (x v : K), R (a ++ (x, 0) :: b) v → ∃ v', R (a ++ b) v') ∧
  (∀ (a b : List (K × K)) (x d₁ d₂ v : K), 0 ≤ d₁ → 0 ≤ d₂ → R (a ++ (x, d₁ + d₂) :: b) v →
    ∃ v', R (a ++ (x, d₁) :: (x, d₂) :: b) v')

/-- **with durations in ℕ, T is a function of the tick sequence**: under (T0), the split and
(T1), on a domain that realises the steps, two realised sequences of pairs with the same tick
sequence have the same value.

Status [by hand]: split every entry `(x, k)` into `k` entries `(x, 1)` and remove the entries
`(x, 0)`; every step keeps the value, and both sequences end at the sequence of their ticks, each
with duration 1. -/
theorem FindingTicks (R : List (K × K) → K → Prop) (hc : ClosedUnderSteps R) (h0 : AxiomT0 R)
    (hs : AxiomTSplit R) (h1 : AxiomT1 R) (ps qs : List (K × ℕ)) (v v' : K)
    (ht : ticksOf ps = ticksOf qs) (hv : R (castDur ps) v) (hv' : R (castDur qs) v') :
    v = v' := by
  sorry

end Duration

end SafeAgents
