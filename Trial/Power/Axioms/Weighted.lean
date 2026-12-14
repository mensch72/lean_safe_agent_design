import Trial.Power.Axioms.L

/-!
# Trial: the axioms of aggregation across humans for weighted players

In a coarse model a player that stands for a group of humans carries a weight (ruling 58: the
weights are in the modeller's record, default 1; the first domain is unweighted).  This file
states weighted versions of the axioms of level P, and of those of the levels T and L that
aggregate across humans.

* **Where the weights are.**  Neither the first domain nor the record of the trial has a weight
  of a human, so the weights are an explicit argument `wt : Fin n → K` of the weighted objects
  (`SyncWPPObject`, `SyncWTPObject`, `SyncWLPObject`), standing for the record's weights;
  admissible weights are positive (`WeightsOK`).  The unweighted object of a weighted one is its
  value at the weights 1 (`atUnit`); the readings of `P.lean`, `T.lean` and `L.lean` apply to it.
* **Which axioms.**  Where T reads P and L reads T (the order of `T.lean` and `L.lean`), the
  weights enter through P only.  Where the aggregate across humans is taken last, it has the type
  of T or L and reads the individual trajectory powers (`SyncITPObject`) or the individual
  long-term powers (`SyncILPObject`); its axioms are those of level P with that input.  So one
  list of readings on realised *weighted profiles*, multisets of pairs (weight, value), serves
  the three levels: with `WPPAt` (pairs of a weight and an individual power), `WTPAt` (pairs of
  a weight and an individual trajectory power along a possible play) and `WLPAt` (pairs of a
  weight and an individual long-term power).
* **Readings** (namespace `Weighted`, each a predicate of its own): (P1a), (P1b), (P2), (P3a),
  (P3b), (P4b), (P5e), (P6a), (P7a) on weighted profiles; `AxiomSplit` and `AxiomSplitWith`, a
  group of weight `w₁ + w₂` against two groups of weights `w₁` and `w₂`; (P0a) and (P8b) on
  models.  (P6a) and (P7a) compare entries of equal weight.
* **Proved**: `Weighted.axiomP1a_atUnit` (the weighted (P1a) gives (P1a) for the unweighted
  object), `Weighted.axiomSplit_eq`.
-/

namespace SafeAgents

variable {K : Type}

/-! ### Weighted objects -/

/-- **present aggregate power with weights**: `val M πr wt who s`, the weights `wt` of the
humans being those of the modeller's record -/
structure SyncWPPObject (K : Type) where
  /-- the value, for every model -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    SyncModel n St Ar Ah Γ K → (St → FinDist K Ar) → (Fin n → K) → List (Fin n) → St → K

/-- **the aggregate across humans along a trajectory, with weights** (the order in which the
aggregate across humans is taken after the aggregate along the trajectory) -/
structure SyncWTPObject (K : Type) where
  /-- the value, for every model -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    SyncModel n St Ar Ah Γ K → (St → FinDist K Ar) → (Fin n → K) → List (Fin n) → St →
      List St → K

/-- **the aggregate across humans of long-term power, with weights** (the order in which the
aggregate across humans is taken last) -/
structure SyncWLPObject (K : Type) where
  /-- the value, for every model -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    SyncModel n St Ar Ah Γ K → (St → FinDist K Ar) → (Fin n → K) → List (Fin n) → St → K

/-- the unweighted object: the value at the weights 1 -/
def SyncWPPObject.atUnit [One K] (P : SyncWPPObject K) : SyncPPObject K :=
  ⟨fun {_ _ _ _ _} M πr who s => P.val M πr (fun _ => 1) who s⟩

/-- the unweighted object: the value at the weights 1 -/
def SyncWTPObject.atUnit [One K] (T : SyncWTPObject K) : SyncTPObject K :=
  ⟨fun {_ _ _ _ _} M πr who s rest => T.val M πr (fun _ => 1) who s rest⟩

/-- the unweighted object: the value at the weights 1 -/
def SyncWLPObject.atUnit [One K] (L : SyncWLPObject K) : SyncLPObject K :=
  ⟨fun {_ _ _ _ _} M πr who s => L.val M πr (fun _ => 1) who s⟩

/-- admissible weights are positive -/
def WeightsOK [Zero K] [LT K] {n : ℕ} (wt : Fin n → K) : Prop := ∀ h, 0 < wt h

/-- **the weighted profile** of the counted humans: the multiset of the pairs of a weight and a
value -/
def wProfile {n : ℕ} (wt : Fin n → K) (who : List (Fin n)) (x : Fin n → K) :
    Multiset (K × K) :=
  ((who.map fun h => (wt h, x h) : List (K × K)) : Multiset (K × K))

section Realised

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **the weighted aggregate against the weighted profile of individual powers, as far as the
models of the domain realise it** -/
def WPPAt (I : SyncIPObject K) (P : SyncWPPObject K) (𝒟 : SyncDomain K) (m : Multiset (K × K))
    (v : K) : Prop :=
  ∃ (n : ℕ) (St Ar Ah Γ : Type) (M : SyncModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (wt : Fin n → K) (who : List (Fin n)) (s : St),
    Adm 𝒟 M πr ∧ WeightsOK wt ∧ who.Nodup ∧ who ≠ [] ∧
    wProfile wt who (fun h => I.val M πr h s) = m ∧ P.val M πr wt who s = v

/-- **the weighted aggregate along a trajectory against the weighted profile of individual
trajectory powers**, along possible plays -/
def WTPAt (I : SyncITPObject K) (T : SyncWTPObject K) (𝒟 : SyncDomain K) (m : Multiset (K × K))
    (v : K) : Prop :=
  ∃ (n : ℕ) (St Ar Ah Γ : Type) (M : SyncModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (wt : Fin n → K) (who : List (Fin n)) (s : St) (rest : List St),
    Adm 𝒟 M πr ∧ WeightsOK wt ∧ who.Nodup ∧ who ≠ [] ∧ M.IsPlay s rest ∧
    wProfile wt who (fun h => I.val M πr h s rest) = m ∧ T.val M πr wt who s rest = v

/-- **the weighted long-term aggregate against the weighted profile of individual long-term
powers** -/
def WLPAt (I : SyncILPObject K) (L : SyncWLPObject K) (𝒟 : SyncDomain K) (m : Multiset (K × K))
    (v : K) : Prop :=
  ∃ (n : ℕ) (St Ar Ah Γ : Type) (M : SyncModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (wt : Fin n → K) (who : List (Fin n)) (s : St),
    Adm 𝒟 M πr ∧ WeightsOK wt ∧ who.Nodup ∧ who ≠ [] ∧
    wProfile wt who (fun h => I.val M πr h s) = m ∧ L.val M πr wt who s = v

end Realised

/-! ### Readings on realised weighted profiles -/

namespace Weighted

section Profiles

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **(P1a) for weighted players**: the aggregate depends only on the multiset of the pairs
(weight, value) -/
def AxiomP1a (R : Multiset (K × K) → K → Prop) : Prop :=
  ∀ (m : Multiset (K × K)) (v v' : K), R m v → R m v' → v = v'

/-- the weighted distribution of the values of a weighted profile: each value with the share of
the total weight of the entries that have it -/
noncomputable def wDist (m : Multiset (K × K)) : Meas K K :=
  (m.map fun p => Finsupp.single p.2 (p.1 / (m.map Prod.fst).sum)).sum

/-- **(P1b) for weighted players**: only the weighted distribution of the values counts -/
def AxiomP1b (R : Multiset (K × K) → K → Prop) : Prop :=
  ∀ (m m' : Multiset (K × K)) (v v' : K), m ≠ 0 → m' ≠ 0 → wDist m = wDist m' →
    R m v → R m' v' → v = v'

/-- **a group against its parts, with a law of the parts' values**: a group of weight `w₁ + w₂`
with the value `x` has the aggregate of two groups of weights `w₁` and `w₂` with the values
`part w₁ (w₁ + w₂) x` and `part w₂ (w₁ + w₂) x`.  A law other than the plain one describes a
group whose members complement each other. -/
def AxiomSplitWith (part : K → K → K → K) (R : Multiset (K × K) → K → Prop) : Prop :=
  ∀ (m : Multiset (K × K)) (w₁ w₂ x v v' : K), 0 < w₁ → 0 < w₂ →
    R ((w₁ + w₂, x) ::ₘ m) v →
    R ((w₁, part w₁ (w₁ + w₂) x) ::ₘ (w₂, part w₂ (w₁ + w₂) x) ::ₘ m) v' → v = v'

/-- **a group against its parts**: a group of weight `w₁ + w₂` with the value `x` has the
aggregate of two groups of weights `w₁` and `w₂`, each with the value `x` -/
def AxiomSplit (R : Multiset (K × K) → K → Prop) : Prop :=
  ∀ (m : Multiset (K × K)) (w₁ w₂ x v v' : K), 0 < w₁ → 0 < w₂ →
    R ((w₁ + w₂, x) ::ₘ m) v → R ((w₁, x) ::ₘ (w₂, x) ::ₘ m) v' → v = v'

omit [IsStrictOrderedRing K] in
/-- the plain split is the split with the law that keeps the value -/
theorem axiomSplit_eq (R : Multiset (K × K) → K → Prop) :
    AxiomSplit R ↔ AxiomSplitWith (fun _ _ x => x) R :=
  Iff.rfl

/-- **(P2) for weighted players**: strictly increasing in the value of one entry, the weights
fixed; continuous in it -/
def AxiomP2 (R : Multiset (K × K) → K → Prop) : Prop :=
  (∀ (r : Multiset (K × K)) (w x y v v' : K), R ((w, x) ::ₘ r) v → R ((w, y) ::ₘ r) v' →
    x < y → v < v') ∧
  (∀ (r : Multiset (K × K)) (w x v : K), R ((w, x) ::ₘ r) v → ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
    ∀ (y v' : K), R ((w, y) ::ₘ r) v' → |y - x| < δ → |v' - v| < ε)

/-- **(P3a) for weighted players**: in two profiles of the same size with a common entry
`(w, z)`, replacing `z` by `z'` in both keeps the ordering -/
def AxiomP3a (R : Multiset (K × K) → K → Prop) : Prop :=
  ∀ (r₁ r₂ : Multiset (K × K)) (w z z' v₁ v₂ v₁' v₂' : K), Multiset.card r₁ = Multiset.card r₂ →
    R ((w, z) ::ₘ r₁) v₁ → R ((w, z) ::ₘ r₂) v₂ → R ((w, z') ::ₘ r₁) v₁' →
    R ((w, z') ::ₘ r₂) v₂' → (v₁ < v₂ ↔ v₁' < v₂')

/-- **(P3b) for weighted players**: as (P3a), for profiles of any sizes -/
def AxiomP3b (R : Multiset (K × K) → K → Prop) : Prop :=
  ∀ (r₁ r₂ : Multiset (K × K)) (w z z' v₁ v₂ v₁' v₂' : K),
    R ((w, z) ::ₘ r₁) v₁ → R ((w, z) ::ₘ r₂) v₂ → R ((w, z') ::ₘ r₁) v₁' →
    R ((w, z') ::ₘ r₂) v₂' → (v₁ < v₂ ↔ v₁' < v₂')

/-- **(P4b) for weighted players**: a further entry `(w, y)` changes the aggregate by less than
`ε` once `y` is large enough; the bound may depend on the weight -/
def AxiomP4b (R : Multiset (K × K) → K → Prop) : Prop :=
  ∀ (m : Multiset (K × K)) (v w : K), R m v → 0 < w → ∀ ε : K, 0 < ε → ∃ B : K,
    ∀ (y v' : K), R ((w, y) ::ₘ m) v' → B < y → |v' - v| < ε

/-- **(P5e) for weighted players**: shifting every value by `δ < 0`, the weights fixed, keeps the
ordering of two aggregates -/
def AxiomP5e (R : Multiset (K × K) → K → Prop) : Prop :=
  ∀ (m m' : Multiset (K × K)) (δ v v' u u' : K), δ < 0 → R m v → R m' v' →
    R (m.map fun p => (p.1, p.2 + δ)) u → R (m'.map fun p => (p.1, p.2 + δ)) u' →
    v < v' → u < u'

/-- **(P6a) for weighted players**: a transfer of `δ` from an entry with the value `x` to one with
the value `y < x` and the same weight, such that still `x − δ ≥ y + δ`, increases the
aggregate -/
def AxiomP6a (R : Multiset (K × K) → K → Prop) : Prop :=
  ∀ (r : Multiset (K × K)) (w x y δ v₁ v₂ : K), y < x → 0 < δ → y + δ ≤ x - δ →
    R ((w, x) ::ₘ (w, y) ::ₘ r) v₁ → R ((w, x - δ) ::ₘ (w, y + δ) ::ₘ r) v₂ → v₁ < v₂

/-- **(P7a) for weighted players**: there are `x₁ < x₂`, the same for all weights and all other
entries, such that for no `x₃ > x₂` the aggregate rises when, of two entries of equal weight with
the value `x₂`, one goes down to `x₁` and the other up to `x₃` -/
def AxiomP7a (R : Multiset (K × K) → K → Prop) : Prop :=
  ∃ x₁ x₂ : K, x₁ < x₂ ∧ ∀ (w x₃ : K) (r : Multiset (K × K)) (v v' : K), x₂ < x₃ →
    R ((w, x₂) ::ₘ (w, x₂) ::ₘ r) v → R ((w, x₁) ::ₘ (w, x₃) ::ₘ r) v' → ¬ v < v'

end Profiles

/-! ### Readings on models -/

section Models

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **(P0a) for weighted players**: two situations with the same number of humans, the same
counted humans and the same weights, in which every counted human has the same individual power,
have the same aggregate -/
def AxiomP0a (I : SyncIPObject K) (P : SyncWPPObject K) (𝒟 : SyncDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : SyncModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (s : St) {St' Ar' Ah' Γ' : Type} (M' : SyncModel n St' Ar' Ah' Γ' K)
    (πr' : St' → FinDist K Ar') (s' : St') (wt : Fin n → K) (who : List (Fin n)),
    Adm 𝒟 M πr → Adm 𝒟 M' πr' → WeightsOK wt → who.Nodup → who ≠ [] →
    (∀ h ∈ who, I.val M πr h s = I.val M' πr' h s') →
    P.val M πr wt who s = P.val M' πr' wt who s'

/-- **(P8b) for weighted players**: one counted player, of any weight; for the product of two
models with the same weights, the aggregate of the product is the sum of the aggregates -/
def AxiomP8b (P : SyncWPPObject K) (𝒟 : SyncDomain K) : Prop :=
  ∀ {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    (M₁ : SyncModel n St₁ Ar₁ Ah₁ Γ₁ K) (π₁ : St₁ → FinDist K Ar₁)
    (M₂ : SyncModel n St₂ Ar₂ Ah₂ Γ₂ K) (π₂ : St₂ → FinDist K Ar₂) (wt : Fin n → K) (h : Fin n)
    (s₁ : St₁) (s₂ : St₂),
    Adm 𝒟 M₁ π₁ → Adm 𝒟 M₂ π₂ → 𝒟 (M₁.prod M₂) → WeightsOK wt → SameHorizon M₁ M₂ s₁ s₂ →
    P.val (M₁.prod M₂) (SyncModel.prodPolicy π₁ π₂) wt [h] (s₁, s₂)
      = P.val M₁ π₁ wt [h] s₁ + P.val M₂ π₂ wt [h] s₂

end Models

/-! ### The unweighted case -/

section Unit

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- a realised profile of the unweighted object is a realised weighted profile with the
weights 1 -/
theorem ppAt_atUnit {I : SyncIPObject K} {P : SyncWPPObject K} {𝒟 : SyncDomain K}
    {m : Multiset K} {v : K} (h : PPAt I P.atUnit 𝒟 m v) :
    WPPAt I P 𝒟 (m.map fun x => ((1 : K), x)) v := by
  obtain ⟨n, St, Ar, Ah, Γ, M, πr, who, s, hA, hnd, hne, hm, hv⟩ := h
  refine ⟨n, St, Ar, Ah, Γ, M, πr, fun _ => 1, who, s, hA, fun _ => one_pos, hnd, hne, ?_, hv⟩
  rw [← hm]
  simp only [wProfile, ipProfile, Multiset.map_coe, List.map_map]
  rfl

/-- **the weighted (P1a) gives (P1a) for the unweighted object** -/
theorem axiomP1a_atUnit {I : SyncIPObject K} {P : SyncWPPObject K} {𝒟 : SyncDomain K}
    (h : AxiomP1a (WPPAt I P 𝒟)) : SafeAgents.AxiomP1a I P.atUnit 𝒟 :=
  fun _ _ _ hv hv' => h _ _ _ (ppAt_atUnit hv) (ppAt_atUnit hv')

end Unit

end Weighted

end SafeAgents
