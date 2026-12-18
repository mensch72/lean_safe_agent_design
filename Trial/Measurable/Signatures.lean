import SafeAgents.Bridges.Mathlib
import SafeAgents.Examples.Toy
import Trial.Models.Discount
import Mathlib.Probability.Kernel.IonescuTulcea.PartialTraj
import Mathlib.Probability.Kernel.Disintegration.Basic
import Mathlib.Probability.Distributions.Exponential

/-!
# Trial: the measurable layer in signature (plan task 2.11)

The specification is `notes/measurable-layer.md`; the declarations follow its Section 1.1, groups
A to F, in that order.  The file tests which names and types of the finite core a measurable
counterpart built on Mathlib's `ProbabilityTheory.Kernel` uses unchanged, which it declares in
parallel, and which it copies.  Nothing in the core changes.

* A. σ-algebras on moves and on lists (Mathlib has none on `Option α` or `List α`).
* B. The measurable form `Measurable.EventGameForm`: the pre-event kernel κ (`draw`), the
  occupation kernel O (`occ`), landing kernels, information maps, flags, rank; R⁰ (`pre`) and
  the law of the waiting time (`hold`) are derived; the laws and the named properties.
* C. Policies: the core's types at `K := ℝ`, the bridge `Meas.toMeasure`, measurability as a
  named property.
* D. Closed kernels, path laws (by the finite recursion and by `Kernel.partialTraj`), linear
  values through the core's `rankFix`.
* E. Agreement in signature (the shape of plan task 7.2): `ofFinite`, the image of a finite form.
* F. The toy model's image.

Statements marked as such in the note (S) may stay `sorry`; their proofs are Stage 7.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace SafeAgents

/-! ## A. σ-algebras on types of the core -/

section SigmaAlgebras

variable {S : GameSig} {X : Type}

/-- the five components of a move -/
def Move.toTuple (m : Move S X) : X × S.E × X × S.A × X := (m.src, m.e, m.y, m.a, m.dst)

/-- the move with the given five components -/
def Move.ofTuple (t : X × S.E × X × S.A × X) : Move S X :=
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩

variable [MeasurableSpace X] [MeasurableSpace S.E] [MeasurableSpace S.A]

/-- the σ-algebra on moves, pulled back along `Move.toTuple` -/
instance instMeasurableSpaceMove : MeasurableSpace (Move S X) :=
  MeasurableSpace.comap Move.toTuple inferInstance

/-- moves and their tuples are measurably equivalent -/
def Move.measurableEquiv : Move S X ≃ᵐ X × S.E × X × S.A × X where
  toFun := Move.toTuple
  invFun := Move.ofTuple
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := comap_measurable _
  measurable_invFun := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
    exact ht

theorem Move.measurable_toTuple : Measurable (Move.toTuple : Move S X → _) :=
  comap_measurable _

theorem Move.measurable_dst : Measurable (Move.dst : Move S X → X) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp Move.measurable_toTuple)))

variable {α : Type} [MeasurableSpace α]

/-- the σ-algebra on lists, pulled back along `l ↦ ⟨l.length, l.get⟩` into the sigma type of
tuples (Mathlib's equivalence `List.equivSigmaTuple`, and Mathlib's σ-algebra on sigma types) -/
instance instMeasurableSpaceList : MeasurableSpace (List α) :=
  MeasurableSpace.comap List.equivSigmaTuple inferInstance

/-- lists and the sigma type of tuples are measurably equivalent -/
def List.toSigma : List α ≃ᵐ Σ n, Fin n → α where
  toEquiv := List.equivSigmaTuple
  measurable_toFun := comap_measurable _
  measurable_invFun := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
    rwa [← Set.preimage_comp, Equiv.self_comp_symm, Set.preimage_id]

theorem List.toSigma_cons (a : α) (l : List α) :
    List.toSigma (a :: l) = ⟨l.length + 1, Fin.cons a l.get⟩ := by
  show (⟨l.length + 1, (a :: l).get⟩ : Σ n, Fin n → α) = _
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem List.toSigma_symm_mk {n : ℕ} (f : Fin n → α) : List.toSigma.symm ⟨n, f⟩ = List.ofFn f :=
  rfl

/-- the inclusion of the tuples of one length into the sigma type is a measurable embedding -/
theorem measurableEmbedding_sigmaMk {β : ℕ → Type} [∀ n, MeasurableSpace (β n)] (n : ℕ) :
    MeasurableEmbedding (Sigma.mk n : β n → Σ n, β n) where
  injective := sigma_mk_injective
  measurable := fun _ hs => MeasurableSpace.measurableSet_iInf.1 hs n
  measurableSet_image' := by
    intro s hs
    refine MeasurableSpace.measurableSet_iInf.2 fun m => ?_
    show MeasurableSet (Sigma.mk m ⁻¹' (Sigma.mk n '' s))
    by_cases h : m = n
    · subst h
      rwa [Set.preimage_image_eq _ sigma_mk_injective]
    · convert MeasurableSet.empty
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro y _ hy
      exact h (congrArg Sigma.fst hy).symm

theorem measurable_finCons {n : ℕ} :
    Measurable fun q : α × (Fin n → α) => (Fin.cons q.1 q.2 : Fin (n + 1) → α) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    exact measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

/-- consing is measurable -/
theorem measurable_cons : Measurable fun p : α × List α => p.1 :: p.2 := by
  refine (List.toSigma.measurableEmbedding.measurable_comp_iff
    (f := fun p : α × List α => p.1 :: p.2)).1 ?_
  intro t ht
  have key : (List.toSigma ∘ fun p : α × List α => p.1 :: p.2) ⁻¹' t =
      ⋃ n : ℕ, Prod.map id (List.toSigma.symm ∘ Sigma.mk n) ''
        {q : α × (Fin n → α) | (⟨n + 1, Fin.cons q.1 q.2⟩ : Σ n, Fin n → α) ∈ t} := by
    ext ⟨a, l⟩
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_iUnion, Set.mem_image,
      Set.mem_ofPred_eq, Prod.exists, Prod.map_apply, id_eq, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨l.length, a, l.get, ?_, rfl, ?_⟩
      · rwa [List.toSigma_cons] at h
      · exact List.toSigma.symm_apply_apply l
    · rintro ⟨n, a', f, hf, rfl, rfl⟩
      have : a' :: List.toSigma.symm ⟨n, f⟩ = List.toSigma.symm ⟨n + 1, Fin.cons a' f⟩ := by
        simp [List.toSigma_symm_mk, List.ofFn_succ]
      rw [this, MeasurableEquiv.apply_symm_apply]
      exact hf
  rw [key]
  refine MeasurableSet.iUnion fun n => ?_
  refine (MeasurableEmbedding.id.prodMap (List.toSigma.symm.measurableEmbedding.comp
    (measurableEmbedding_sigmaMk n))).measurableSet_image' ?_
  exact ((measurableEmbedding_sigmaMk (β := fun n => Fin n → α) (n + 1)).measurable.comp
    measurable_finCons) ht

end SigmaAlgebras

/-- Lebesgue measure on `ℝ≥0`, pulled back from `ℝ` (Mathlib has no `MeasureSpace ℝ≥0`) -/
noncomputable def lebesgueNNReal : Measure ℝ≥0 := (volume : Measure ℝ).comap (↑)

instance : SigmaFinite lebesgueNNReal := by
  have h : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) := NNReal.isClosedEmbedding_coe.measurableEmbedding
  refine SigmaFinite.of_map _ h.measurable.aemeasurable ?_
  rw [lebesgueNNReal, h.map_comap]
  infer_instance

/-! ## B. The measurable form -/

namespace Measurable

/-- **The measurable event game form** over the signature `S` (unchanged) and a measurable space
of states `X`: the pre-event kernel κ(x; dτ, de, dy) (`draw`), the occupation kernel O(x; ds, dz)
without a rate (`occ`), the landing kernels, the information maps, the waypoint flags and the
rank.  No law and no class is a field. -/
structure EventGameForm (S : GameSig) (X : Type) [MeasurableSpace X] [MeasurableSpace S.E]
    [MeasurableSpace S.A] where
  /-- information maps, as in the finite form -/
  info : S.M → X → S.B
  /-- the pre-event kernel κ: the joint law of the wait, the event type and the pre-event state -/
  draw : Kernel X (ℝ≥0 × S.E × X)
  /-- the occupation kernel O: the time spent in a set of states before the next event -/
  occ : Kernel X (ℝ≥0 × X)
  /-- the landing kernel of an event type, in the pre-event state and the action -/
  land : S.E → Kernel (X × S.A) X
  /-- waypoint flags, as in the finite form -/
  wp : S.E → X → Bool
  /-- the rank, as in the finite form -/
  rank : X → ℕ

namespace EventGameForm

variable {S : GameSig} {X : Type} [MeasurableSpace X] [MeasurableSpace S.E] [MeasurableSpace S.A]
  (G : EventGameForm S X)

/-! ### Derived data: R⁰, the law of the wait, the weight -/

/-- R⁰, the undiscounted pre-event kernel: the image of κ on `S.E × X` -/
noncomputable def pre : Kernel X (S.E × X) := G.draw.map Prod.snd

instance [IsSFiniteKernel G.draw] : IsSFiniteKernel G.pre := by
  unfold pre; infer_instance

instance [IsFiniteKernel G.draw] : IsFiniteKernel G.pre := by
  unfold pre; infer_instance

section Hold

variable [StandardBorelSpace X] [MeasurableSpace.CountablyGenerated S.E] [IsFiniteKernel G.draw]

/-- the law of the wait given the source, the event type and the pre-event state: Mathlib's
conditional kernel of κ with the wait moved last -/
noncomputable def holdKernel : Kernel (X × (S.E × X)) ℝ≥0 :=
  (G.draw.map fun p => (p.2, p.1)).condKernel

instance : IsMarkovKernel G.holdKernel := by
  unfold holdKernel; infer_instance

/-- the law of the waiting time of a move: it reads neither the action nor the landing state -/
noncomputable def hold (m : Move S X) : ProbabilityMeasure ℝ≥0 :=
  ⟨G.holdKernel (m.src, (m.e, m.y)), inferInstance⟩

/-- κ is R⁰ composed with the law of the wait, up to the order of the components -/
theorem draw_eq : G.draw.map (fun p => (p.2, p.1)) = G.pre ⊗ₖ G.holdKernel := by
  have hfst : (G.draw.map fun p => (p.2, p.1)).fst = G.pre := by
    ext x : 1
    rw [Kernel.fst_apply, Kernel.map_apply _ (measurable_snd.prodMk measurable_fst),
      Measure.map_map measurable_fst (measurable_snd.prodMk measurable_fst), pre,
      Kernel.map_apply _ measurable_snd]
    rfl
  rw [holdKernel, ← hfst, Kernel.disintegrate]

/-- the weight of a move under a weight function on laws of waiting times -/
noncomputable def weight {K : Type} (δ : ProbabilityMeasure ℝ≥0 → K) : Move S X → K :=
  fun m => δ (G.hold m)

end Hold

/-! ### Copies of the finite definitions on the information map and the menu -/

/-- copy of `SafeAgents.EventGameForm.infoAt` -/
def infoAt (e : S.E) (y : X) : S.B := G.info (S.owner e) y

/-- copy of `SafeAgents.EventGameForm.label` -/
def label (e : S.E) (y : X) : S.Label := (e, G.infoAt e y)

/-- copy of `SafeAgents.EventGameForm.menuAt` -/
def menuAt (e : S.E) (y : X) : List S.A := S.menu e (G.infoAt e y)

/-- copy of `SafeAgents.EventGameForm.labelOf` -/
def labelOf (m : Move S X) : S.Label := G.label m.e m.y

/-- copy of `SafeAgents.EventGameForm.isDecision` -/
def isDecision (who : S.M → Bool) (e : S.E) (y : X) : Bool :=
  who (S.owner e) && decide (S.kind (S.owner e) = Kind.player) &&
    decide (2 ≤ (G.menuAt e y).length)

/-- copy of `SafeAgents.EventGameForm.decisionLabels` -/
def decisionLabels (who : S.M → Bool) (h : List (Move S X)) : List S.Label :=
  (h.filter fun m => G.isDecision who m.e m.y).map G.labelOf

/-- copy of `SafeAgents.EventGameForm.ownRecord` -/
def ownRecord (i : S.M) (h : List (Move S X)) : List (S.Label × S.A) :=
  (h.filter fun m => S.owner m.e = i).map fun m => (G.labelOf m, m.a)

/-! ### Laws -/

/-- terminal: κ has no mass (the finite `isTerminal`: no listed draw) -/
def IsTerminal (x : X) : Prop := G.draw x = 0

/-- the rank law at almost every draw and almost every landing -/
def RankLaw : Prop :=
  ∀ x, ∀ᵐ p ∂(G.pre x), ∀ a ∈ G.menuAt p.1 p.2,
    ∀ᵐ x' ∂(G.land p.1 (p.2, a)), G.rank x' < G.rank x

/-- **Well-formedness of a measurable form.**  The finite clauses about transitions, read at
almost every draw; non-negativity and the well-formedness of the laws of the wait hold by type. -/
structure WF : Prop where
  /-- κ is zero or a probability at every state -/
  draw_law : ∀ x, IsZeroOrProbabilityMeasure (G.draw x)
  /-- the menu is not empty and has no repetitions -/
  menu_ok : ∀ x, ∀ᵐ p ∂(G.pre x), G.menuAt p.1 p.2 ≠ [] ∧ (G.menuAt p.1 p.2).Nodup
  /-- chance has a single action -/
  chance_forced : ∀ x, ∀ᵐ p ∂(G.pre x),
    S.kind (S.owner p.1) = Kind.chance → (G.menuAt p.1 p.2).length = 1
  /-- the landing kernel at an action of the menu is a probability -/
  land_prob : ∀ x, ∀ᵐ p ∂(G.pre x), ∀ a ∈ G.menuAt p.1 p.2,
    IsProbabilityMeasure (G.land p.1 (p.2, a))
  /-- the rank law -/
  rank_lt : G.RankLaw

/-- the data other than the kernels are measurable -/
structure MeasurableData [MeasurableSpace S.B] : Prop where
  info : ∀ i, Measurable (G.info i)
  wp : ∀ e, Measurable (G.wp e)
  rank : Measurable G.rank
  menu : ∀ e l, MeasurableSet {b | S.menu e b = l}

/-! ### The named properties of κ and O (`notes/model-design.md`, Section 2.13) -/

/-- property 2, agreement of the two kernels: O(x; ds × X) = κ(x; (s, ∞) × E × X) ds -/
def OccAgrees : Prop :=
  ∀ x, (G.occ x).map Prod.fst =
    lebesgueNNReal.withDensity fun s => G.draw x (Set.Ioi s ×ˢ Set.univ)

/-- property 3, time consistency for a given family `M s`, the law of the state at time `s` on
the event that no event has come before `s` -/
structure TimeConsistentWith (M : ℝ≥0 → Kernel X X) : Prop where
  /-- O(x; ds, dz) = M_s(x; dz) ds -/
  occ_eq : ∀ x A B, MeasurableSet A → MeasurableSet B →
    G.occ x (A ×ˢ B) = ∫⁻ s in A, M s x B ∂lebesgueNNReal
  /-- M_(s+t) = M_s M_t: first `M s`, then `M t` -/
  semigroup : ∀ s t, M (s + t) = M t ∘ₖ M s
  /-- κ cut at time `s` is κ after `M s` -/
  shift : ∀ s x, ((G.draw x).restrict (Set.Ici s ×ˢ Set.univ)).map (fun q => (q.1 - s, q.2)) =
    (G.draw ∘ₖ M s) x

/-- property 3 in the reading in which `M` is not a datum -/
def TimeConsistent : Prop := ∃ M, G.TimeConsistentWith M

/-- the finite `InstantSubmoves` at almost every draw: a draw that does not end an event has the
wait 0, and the next draw from its landing state has that state as pre-event state -/
def InstantSubmoves : Prop :=
  ∀ x, ∀ᵐ q ∂(G.draw x), G.wp q.2.1 q.2.2 = false →
    q.1 = 0 ∧ ∀ a ∈ G.menuAt q.2.1 q.2.2,
      ∀ᵐ x' ∂(G.land q.2.1 (q.2.2, a)), ∀ᵐ p ∂(G.pre x'), p.2 = x'

/-- the finite `TimeInState` at almost every draw: the time at the pre-event state is the time at
the source plus the wait, and the landing keeps it -/
def TimeInState (t : X → ℝ≥0) : Prop :=
  ∀ x, ∀ᵐ q ∂(G.draw x), t q.2.2 = t x + q.1 ∧
    ∀ a ∈ G.menuAt q.2.1 q.2.2, ∀ᵐ x' ∂(G.land q.2.1 (q.2.2, a)), t x' = t q.2.2

end EventGameForm

end Measurable

/-! ## C. Policies (the core's types at `K := ℝ`) -/

/-- **the new bridge**: a real measure of the reference layer as a Mathlib measure, the sum of
point masses with the weights `ENNReal.ofReal` -/
noncomputable def Meas.toMeasure {α : Type} [MeasurableSpace α] (d : Meas ℝ α) : Measure α :=
  ∑ a ∈ d.support, ENNReal.ofReal (d a) • Measure.dirac a

/-- on probabilities the bridge is Mathlib's measure of the `PMF` -/
theorem Meas.toMeasure_eq_toPMFReal {α : Type} [MeasurableSpace α] (d : Meas ℝ α)
    (h : Meas.IsProb d) : d.toMeasure = (d.toPMFReal h).toMeasure := by
  ext s hs
  rw [PMF.toMeasure_apply _ hs, tsum_eq_sum (s := d.support) fun a ha => by
    simp [Finsupp.notMem_support_iff.1 ha]]
  simp only [Meas.toMeasure, sum_apply, smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ s <;> simp [ha]

/-- composition agrees, for non-negative measures (measurable singletons in `α`: otherwise
Mathlib's `Measure.bind` may be zero, since it is zero for maps that are not almost everywhere
measurable) -/
theorem Meas.toMeasure_bind {α β : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] (d : Meas ℝ α)
    (k : α → Meas ℝ β) (hd : Meas.NonNeg d) (hk : ∀ a, Meas.NonNeg (k a)) :
    (Meas.bind d k).toMeasure = d.toMeasure.bind fun a => (k a).toMeasure := by
  sorry

/-- a weighted list with real weights as a Mathlib measure -/
noncomputable def FinDist.toMeasure {α : Type} [MeasurableSpace α] (d : FinDist ℝ α) :
    Measure α :=
  d.toFinsupp.toMeasure

namespace Measurable

variable {S : GameSig} {X K : Type} [MeasurableSpace X] [MeasurableSpace S.E] [MeasurableSpace S.A]

/-- a state policy is measurable: its law in every event type is measurable in the state -/
def StatePolicy.MeasurableIn (σ : SafeAgents.StatePolicy S X ℝ) : Prop :=
  ∀ e, Measurable fun y => (σ e y).toMeasure

/-- a profile is measurable: its law in every event type is measurable in the information
state -/
def Profile.MeasurableIn [MeasurableSpace S.B] (π : SafeAgents.Profile S ℝ) : Prop :=
  ∀ e, Measurable fun b => (π e b).toMeasure

namespace EventGameForm

variable (G : EventGameForm S X)

/-- copy of `SafeAgents.EventGameForm.lift` -/
def lift (π : SafeAgents.Profile S K) : SafeAgents.StatePolicy S X K :=
  fun e y => π e (G.infoAt e y)

/-- copy of `SafeAgents.EventGameForm.infoTuple` -/
def infoTuple (grp : S.M → Bool) (y : X) : S.M → Option S.B :=
  fun i => if grp i = true then some (G.info i y) else none

/-- copy of `SafeAgents.EventGameForm.liftInfo` -/
def liftInfo (grp : S.M → Bool) (τ : InfoPolicy S K) : SafeAgents.StatePolicy S X K :=
  fun e y => τ e (G.infoTuple grp y)

/-- copy of `SafeAgents.EventGameForm.closeWith` -/
def closeWith (own : S.M → Bool) (π : SafeAgents.Profile S K) (τ : InfoPolicy S K) :
    SafeAgents.StatePolicy S X K := fun e y =>
  if believed S own (S.owner e) = true then G.liftInfo (believed S own) τ e y
  else π e (G.infoAt e y)

/-- copy of `SafeAgents.EventGameForm.AmbiguityObservesState` -/
def AmbiguityObservesState : Prop :=
  ∀ i, S.kind i = Kind.ambiguity → Function.Injective (G.info i)

end EventGameForm

namespace StatePolicy

/-- copy of `SafeAgents.StatePolicy.OnMenu` -/
def OnMenu [Zero K] (σ : SafeAgents.StatePolicy S X K) (G : EventGameForm S X) : Prop :=
  ∀ e y a, (σ e y).Charges a → a ∈ G.menuAt e y

/-- copy of `SafeAgents.StatePolicy.Legal` -/
structure Legal [Semiring K] [PartialOrder K] (σ : SafeAgents.StatePolicy S X K)
    (G : EventGameForm S X) : Prop where
  onMenu : OnMenu σ G
  prob : ∀ e y, G.menuAt e y ≠ [] → (σ e y).IsProb

/-- copy of `SafeAgents.StatePolicy.ReadsInfo` -/
def ReadsInfo (G : EventGameForm S X) (grp : S.M → Bool) (σ : SafeAgents.StatePolicy S X K) :
    Prop :=
  ∀ e, grp (S.owner e) = true → ∀ y y',
    (∀ i, grp i = true → G.info i y = G.info i y') → σ e y = σ e y'

/-- **legal at the draws** of a measurable form: on the menu at every pair, a probability at
almost every draw whose menu is not empty -/
structure LegalAtDraws (σ : SafeAgents.StatePolicy S X ℝ) (G : EventGameForm S X) : Prop where
  onMenu : OnMenu σ G
  prob : ∀ x, ∀ᵐ p ∂(G.pre x), G.menuAt p.1 p.2 ≠ [] → (σ p.1 p.2).IsProb

/-- the law of the action in the event type `e`, as a kernel on the states -/
noncomputable def toKernel (σ : SafeAgents.StatePolicy S X ℝ) (hσ : MeasurableIn σ) (e : S.E) :
    Kernel X S.A :=
  ⟨fun y => (σ e y).toMeasure, hσ e⟩

end StatePolicy

/-- measurable information maps and a measurable profile give a measurable state policy -/
theorem lift_measurableIn [MeasurableSpace S.B] (G : EventGameForm S X)
    {π : SafeAgents.Profile S ℝ} (hi : ∀ i, Measurable (G.info i)) (hπ : Profile.MeasurableIn π) :
    StatePolicy.MeasurableIn (G.lift π) :=
  fun e => (hπ e).comp (hi (S.owner e))

/-! ## D. Closed kernels, path laws, linear values -/

namespace EventGameForm

variable (G : EventGameForm S X)

/-- the terminal states form a measurable set -/
theorem measurableSet_isTerminal : MeasurableSet {x | G.IsTerminal x} := by
  have : {x | G.IsTerminal x} = (fun x => G.draw x Set.univ) ⁻¹' {0} := by
    ext x
    simp [IsTerminal]
  rw [this]
  exact Kernel.measurable_coe _ MeasurableSet.univ (measurableSet_singleton 0)

section Closed

variable [Countable S.E] [DiscreteMeasurableSpace S.E]

/-- the law of the action at a draw (κ's point (τ, e, y)), as a kernel -/
noncomputable def actAt (σ : SafeAgents.StatePolicy S X ℝ) (hσ : StatePolicy.MeasurableIn σ) :
    Kernel (X × (ℝ≥0 × S.E × X)) S.A where
  toFun p := (σ p.2.2.1 p.2.2.2).toMeasure
  measurable' := by
    have : Measurable fun q : S.E × X => (σ q.1 q.2).toMeasure :=
      measurable_from_prod_countable_right fun e => hσ e
    exact this.comp (measurable_snd.comp measurable_snd)

/-- the landing kernel at a draw and an action, as one kernel -/
noncomputable def landAt : Kernel (X × ((ℝ≥0 × S.E × X) × S.A)) X where
  toFun p := G.land p.2.1.2.1 (p.2.1.2.2, p.2.2)
  measurable' := by
    have : Measurable fun q : S.E × (X × S.A) => G.land q.1 q.2 :=
      measurable_from_prod_countable_right fun e => (G.land e).measurable
    exact this.comp ((measurable_fst.comp (measurable_snd.comp (measurable_fst.comp
      measurable_snd))).prodMk ((measurable_snd.comp (measurable_snd.comp (measurable_fst.comp
      measurable_snd))).prodMk (measurable_snd.comp measurable_snd)))

/-- the law of one timed move: the draw, the owner's action from `σ`, the landing; the wait
kept beside the move -/
noncomputable def moveLawT (σ : SafeAgents.StatePolicy S X ℝ) (hσ : StatePolicy.MeasurableIn σ) :
    Kernel X (ℝ≥0 × Move S X) :=
  (Kernel.deterministic id measurable_id ×ₖ ((G.draw ⊗ₖ actAt σ hσ) ⊗ₖ G.landAt)).map
    fun p => (p.2.1.1.1, (⟨p.1, p.2.1.1.2.1, p.2.1.1.2.2, p.2.1.2, p.2.2⟩ : Move S X))

instance (σ : SafeAgents.StatePolicy S X ℝ) (hσ : StatePolicy.MeasurableIn σ) :
    IsSFiniteKernel (G.moveLawT σ hσ) := by
  unfold moveLawT; infer_instance

/-- the law of one move (the wait forgotten) -/
noncomputable def moveLaw (σ : SafeAgents.StatePolicy S X ℝ) (hσ : StatePolicy.MeasurableIn σ) :
    Kernel X (Move S X) :=
  (G.moveLawT σ hσ).map Prod.snd

instance (σ : SafeAgents.StatePolicy S X ℝ) (hσ : StatePolicy.MeasurableIn σ) :
    IsSFiniteKernel (G.moveLaw σ hσ) := by
  unfold moveLaw; infer_instance

/-- the closed one-step kernel -/
noncomputable def step (σ : SafeAgents.StatePolicy S X ℝ) (hσ : StatePolicy.MeasurableIn σ) :
    Kernel X X :=
  (G.moveLaw σ hσ).map Move.dst

/-- the closed one-step kernel with the weight `w` of every move, as a density -/
noncomputable def stepAt (w : Move S X → ℝ) (σ : SafeAgents.StatePolicy S X ℝ)
    (hσ : StatePolicy.MeasurableIn σ) : Kernel X X :=
  ((G.moveLaw σ hσ).withDensity fun _ m => ENNReal.ofReal (w m)).map Move.dst

end Closed

/-- R^ω of plan Section 5.3: κ with the density e^(−ωτ), then the projection to the draw -/
noncomputable def discountedPre [IsSFiniteKernel G.draw] (ω : ℝ) : Kernel X (S.E × X) :=
  (G.draw.withDensity fun _ q => ENNReal.ofReal (Real.exp (-(ω * q.1)))).map Prod.snd

/-- O^ω of plan Section 5.3: O with the density e^(−ωs), then the projection to the state -/
noncomputable def discountedOcc [IsSFiniteKernel G.occ] (ω : ℝ) : Kernel X X :=
  (G.occ.withDensity fun _ q => ENNReal.ofReal (Real.exp (-(ω * q.1)))).map Prod.snd

/-- the per-rate kernel read from κ is R⁰ weighted by the Laplace weight of the law of the wait:
"a metric's discounted kernels are derived" -/
theorem discountedPre_eq [StandardBorelSpace X] [MeasurableSpace.CountablyGenerated S.E]
    [IsFiniteKernel G.draw] {ω : ℝ} (hω : 0 ≤ ω) :
    G.discountedPre ω =
      G.pre.withDensity fun x p =>
        ENNReal.ofReal (laplaceWeight ω ⟨G.holdKernel (x, p), inferInstance⟩) := by
  sorry

section Paths

variable [Countable S.E] [DiscreteMeasurableSpace S.E]

open Classical in
/-- **the path law** with fuel `n`, by the finite recursion: `[]` at terminal states, otherwise a
move followed by the path law from its landing state -/
noncomputable def pathLaw (σ : SafeAgents.StatePolicy S X ℝ) (hσ : StatePolicy.MeasurableIn σ) :
    ℕ → Kernel X (List (Move S X))
  | 0 => Kernel.deterministic (fun _ => []) measurable_const
  | n + 1 =>
    Kernel.piecewise G.measurableSet_isTerminal
      (Kernel.deterministic (fun _ => []) measurable_const)
      ((G.moveLaw σ hσ ⊗ₖ (pathLaw σ hσ n).comap (fun p => p.2.dst)
          (Move.measurable_dst.comp measurable_snd)).map fun p => p.1 :: p.2)

/-- the path law from `x` with the rank of `x` as fuel, as a kernel (for a measurable rank) -/
noncomputable def pathLawFrom (σ : SafeAgents.StatePolicy S X ℝ) (hσ : StatePolicy.MeasurableIn σ)
    (hr : Measurable G.rank) : Kernel X (List (Move S X)) where
  toFun x := G.pathLaw σ hσ (G.rank x) x
  measurable' := by
    have : Measurable fun p : ℕ × X => G.pathLaw σ hσ p.1 p.2 :=
      measurable_from_prod_countable_right fun n => (G.pathLaw σ hσ n).measurable
    exact this.comp (hr.prodMk measurable_id)

/-- the path law of a well-formed form under a policy legal at the draws is a probability -/
theorem pathLaw_isMarkov (hG : G.WF) {σ : SafeAgents.StatePolicy S X ℝ}
    (hσ : StatePolicy.MeasurableIn σ) (hσ' : StatePolicy.LegalAtDraws σ G) (n : ℕ) :
    IsMarkovKernel (G.pathLaw σ hσ n) := by
  sorry

end Paths

end EventGameForm

/-- the points of the chain of a measurable form: the start state, then timed moves -/
abbrev ChainState (S : GameSig) (X : Type) : Type := X ⊕ (ℝ≥0 × Move S X)

/-- the current state of a point of the chain -/
def cur {S : GameSig} {X : Type} : ChainState S X → X := Sum.elim id fun q => q.2.dst

theorem measurable_cur : Measurable (cur : ChainState S X → X) :=
  measurable_id.sumElim (Move.measurable_dst.comp measurable_snd)

/-- the history (list of moves) of a trajectory of the chain -/
def histOf (n : ℕ) (ω : (i : Finset.Iic n) → ChainState S X) : List (Move S X) :=
  (List.finRange (n + 1)).filterMap fun i : Fin (n + 1) =>
    (ω ⟨i, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.isLt)⟩).getRight?.map Prod.snd

/-- the waits along a trajectory of the chain -/
def waitsOf (n : ℕ) (ω : (i : Finset.Iic n) → ChainState S X) : List ℝ≥0 :=
  (List.finRange (n + 1)).filterMap fun i : Fin (n + 1) =>
    (ω ⟨i, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.isLt)⟩).getRight?.map Prod.fst

namespace EventGameForm

variable (G : EventGameForm S X) [Countable S.E] [DiscreteMeasurableSpace S.E]

open Classical in
/-- the chain of the timed moves, absorbed at terminal states -/
noncomputable def chain (σ : SafeAgents.StatePolicy S X ℝ) (hσ : StatePolicy.MeasurableIn σ) :
    Kernel (ChainState S X) (ChainState S X) :=
  Kernel.piecewise (G.measurableSet_isTerminal.preimage measurable_cur)
    (Kernel.deterministic (fun z => Sum.inl (cur z)) (measurable_inl.comp measurable_cur))
    (((G.moveLawT σ hσ).comap cur measurable_cur).map Sum.inr)

/-- the law of the first `n` steps of the chain, by Mathlib's `Kernel.partialTraj` (the route of
plan Section 5.2) -/
noncomputable def pathTraj (σ : SafeAgents.StatePolicy S X ℝ) (hσ : StatePolicy.MeasurableIn σ)
    (n : ℕ) :
    Kernel ((i : Finset.Iic 0) → ChainState S X) ((i : Finset.Iic n) → ChainState S X) :=
  Kernel.partialTraj (X := fun _ => ChainState S X)
    (fun k => (G.chain σ hσ).comap (fun h => h ⟨k, Finset.mem_Iic.2 le_rfl⟩)
      (measurable_pi_apply _)) 0 n

/-- the path law is the image of the law of the trajectories of the chain -/
theorem pathLaw_eq_pathTraj (hG : G.WF) {σ : SafeAgents.StatePolicy S X ℝ}
    (hσ : StatePolicy.MeasurableIn σ) (hσ' : StatePolicy.LegalAtDraws σ G) (n : ℕ) (x : X) :
    G.pathLaw σ hσ n x = (G.pathTraj σ hσ n (fun _ => Sum.inl x)).map (histOf n) := by
  sorry

/-- property 4, no accumulation of events: the probability that the `n`-th event comes before
the time `T` tends to 0 -/
def NoAccumulation (σ : SafeAgents.StatePolicy S X ℝ) (hσ : StatePolicy.MeasurableIn σ) : Prop :=
  ∀ x (T : ℝ≥0), Tendsto (fun n => G.pathTraj σ hσ n (fun _ => Sum.inl x)
    {ω | n ≤ (waitsOf n ω).length ∧ (waitsOf n ω).sum ≤ T}) atTop (𝓝 0)

/-- under the rank law there is no accumulation of events (for a measurable rank) -/
theorem noAccumulation_of_rankLaw (hG : G.WF) (hr : Measurable G.rank)
    {σ : SafeAgents.StatePolicy S X ℝ}
    (hσ : StatePolicy.MeasurableIn σ) (hσ' : StatePolicy.LegalAtDraws σ G) :
    G.NoAccumulation σ hσ := by
  sorry

open Classical in
/-- **a linear metric** by the core's recursion on the rank: the continuation value at terminal
states, plus the integral under the move law of `w m (cm m + κ m · v (m.dst))` -/
noncomputable def linValue (w : Move S X → ℝ) (σ : SafeAgents.StatePolicy S X ℝ)
    (hσ : StatePolicy.MeasurableIn σ) (cm : Move S X → ℝ) (κ : Move S X → ℝ) (cont : X → ℝ) :
    X → ℝ :=
  rankFix G.rank (fun x v => (if G.IsTerminal x then cont x else 0) +
    ∫ m, w m * (cm m + κ m * v m.dst) ∂(G.moveLaw σ hσ x)) 0

open Classical in
/-- the defining equation of a linear metric, under the rank law (for a measurable rank: the sets
of moves that do not lower it are then measurable) -/
theorem linValue_eq (hG : G.RankLaw) (hr : Measurable G.rank) (w : Move S X → ℝ)
    {σ : SafeAgents.StatePolicy S X ℝ}
    (hσ : StatePolicy.MeasurableIn σ) (hσ' : StatePolicy.OnMenu σ G) (cm κ : Move S X → ℝ)
    (cont : X → ℝ) (x : X) :
    G.linValue w σ hσ cm κ cont x = (if G.IsTerminal x then cont x else 0) +
      ∫ m, w m * (cm m + κ m * G.linValue w σ hσ cm κ cont m.dst) ∂(G.moveLaw σ hσ x) := by
  sorry

end EventGameForm

end Measurable

/-! ## E. Agreement (the shape of plan task 7.2) -/

namespace EventGameForm

variable {S : GameSig} {X K D : Type} (G : SafeAgents.EventGameForm S X K D)

/-- the law of the waiting time of every move is a function `h` of its source, event type and
pre-event state -/
def HoldFactors [Zero K] (h : X → S.E → X → D) : Prop :=
  ∀ m, G.IsMove m → G.hold m = h m.src m.e m.y

/-- `DrawOnly` is the existence of such a function -/
theorem drawOnly_iff [Zero K] [Nonempty D] : G.DrawOnly ↔ ∃ h, G.HoldFactors h := by
  classical
  constructor
  · intro hd
    refine ⟨fun x e y => if hm : ∃ m, G.IsMove m ∧ m.src = x ∧ m.e = e ∧ m.y = y
      then G.hold hm.choose else Classical.arbitrary D, fun m hm => ?_⟩
    have hex : ∃ m', G.IsMove m' ∧ m'.src = m.src ∧ m'.e = m.e ∧ m'.y = m.y :=
      ⟨m, hm, rfl, rfl, rfl⟩
    dsimp only
    split_ifs
    obtain ⟨h1, h2, h3, h4⟩ := hex.choose_spec
    exact hd m _ hm h1 h2.symm h3.symm h4.symm
  · rintro ⟨h, hh⟩ m m' hm hm' hs he hy
    rw [hh m hm, hh m' hm', hs, he, hy]

/-- the state does not move during a wait: every charged draw from `x` has the pre-event
state `x` -/
def StillBetweenEvents [Zero K] : Prop := ∀ x p, (G.pre x).Charges p → p.2 = x

end EventGameForm

namespace Measurable

variable {S : GameSig} {X : Type} [MeasurableSpace X] [MeasurableSpace S.E] [MeasurableSpace S.A]

/-- the occupation kernel of a form whose state stays put between events:
O(x; ds, dz) = κ(x; (s, ∞) × E × X) ds δ_x(dz) -/
noncomputable def occStill (κ : Kernel X (ℝ≥0 × S.E × X)) : Kernel X (ℝ≥0 × X) :=
  (Kernel.const X lebesgueNNReal).withDensity (fun x s => κ x (Set.Ioi s ×ˢ Set.univ)) ×ₖ
    Kernel.deterministic id measurable_id

/-- with `occStill` the two kernels agree (property 2) -/
theorem occStill_agrees (G : EventGameForm S X) [IsSFiniteKernel G.draw] :
    ({ G with occ := occStill G.draw } : EventGameForm S X).OccAgrees := by
  sorry

/-- **the measurable form of a finite form over ℝ**, with the discrete σ-algebra on the states:
κ at `x` is the sum over the draws of R⁰ of their weight times the law `μ (h x e y)` of the wait
beside the point mass at the draw (the bind of `(G.pre x).toMeasure`) -/
noncomputable def ofFinite [DiscreteMeasurableSpace X] [Countable S.A] [DiscreteMeasurableSpace S.A]
    {D : Type} (G : SafeAgents.EventGameForm S X ℝ D) (μ : D → Measure ℝ≥0)
    (h : X → S.E → X → D) (occ : Kernel X (ℝ≥0 × X)) : EventGameForm S X where
  info := G.info
  draw := ⟨fun x => ∑ p ∈ (G.pre x).toFinsupp.support,
      ENNReal.ofReal ((G.pre x).toFinsupp p) • (μ (h x p.1 p.2)).map fun t => (t, p),
    Measurable.of_discrete⟩
  occ := occ
  land e := ⟨fun ya => (G.land e ya.1 ya.2).toMeasure,
    measurable_from_prod_countable_left fun _ => Measurable.of_discrete⟩
  wp := G.wp
  rank := G.rank

section Agree

variable [DiscreteMeasurableSpace X] [Countable S.A] [DiscreteMeasurableSpace S.A] {D : Type}

/-- R⁰ of the image is the measure of R⁰ -/
theorem ofFinite_pre (G : SafeAgents.EventGameForm S X ℝ D) (μ : D → Measure ℝ≥0)
    (h : X → S.E → X → D) (occ : Kernel X (ℝ≥0 × X)) (x : X)
    (hμ : ∀ p ∈ (G.pre x).toFinsupp.support, IsProbabilityMeasure (μ (h x p.1 p.2))) :
    (ofFinite G μ h occ).pre x = (G.pre x).toMeasure := by
  ext s hs
  rw [EventGameForm.pre, Kernel.map_apply _ measurable_snd, Measure.map_apply measurable_snd hs]
  simp only [ofFinite, Kernel.coe_mk, FinDist.toMeasure, Meas.toMeasure, sum_apply, smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ hs]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := hμ p hp
  have hm : Measurable fun t : ℝ≥0 => (t, p) := measurable_id.prodMk measurable_const
  rw [Measure.map_apply hm (measurable_snd hs)]
  by_cases hps : p ∈ s
  · have : (fun t : ℝ≥0 => (t, p)) ⁻¹' (Prod.snd ⁻¹' s) = Set.univ := by
      ext t; simp [hps]
    simp [this, hps]
  · have : (fun t : ℝ≥0 => (t, p)) ⁻¹' (Prod.snd ⁻¹' s) = ∅ := by
      ext t; simp [hps]
    simp [this, hps]

variable [Countable S.E] [DiscreteMeasurableSpace S.E]

/-- the image of a well-formed form is well-formed -/
theorem ofFinite_wf [WaitWF D] (G : SafeAgents.EventGameForm S X ℝ D) (hG : G.WF)
    (μ : D → Measure ℝ≥0) (h : X → S.E → X → D) (hh : G.HoldFactors h)
    (hμ : ∀ m, G.IsMove m → IsProbabilityMeasure (μ (G.hold m))) (occ : Kernel X (ℝ≥0 × X)) :
    (ofFinite G μ h occ).WF := by
  sorry

/-- the law of the wait of the image, read by the conditional kernel, is the finite law -/
theorem ofFinite_hold [Countable X] [MeasurableSpace.CountablyGenerated S.E] [WaitWF D]
    (G : SafeAgents.EventGameForm S X ℝ D) (hG : G.WF) (μ : D → Measure ℝ≥0)
    (h : X → S.E → X → D) (hh : G.HoldFactors h)
    (hμ : ∀ m, G.IsMove m → IsProbabilityMeasure (μ (G.hold m))) (occ : Kernel X (ℝ≥0 × X))
    [IsFiniteKernel (ofFinite G μ h occ).draw] (m : Move S X) (hm : G.IsMove m) :
    ((ofFinite G μ h occ).hold m : Measure ℝ≥0) = μ (G.hold m) := by
  sorry

/-- the move law of the image is the measure of the finite move law, for one state policy -/
theorem ofFinite_moveLaw [WaitWF D] (G : SafeAgents.EventGameForm S X ℝ D) (hG : G.WF)
    (μ : D → Measure ℝ≥0) (h : X → S.E → X → D) (hh : G.HoldFactors h)
    (hμ : ∀ m, G.IsMove m → IsProbabilityMeasure (μ (G.hold m))) (occ : Kernel X (ℝ≥0 × X))
    {σ : SafeAgents.StatePolicy S X ℝ} (hσ : σ.LegalAtDraws G) (x : X) :
    (ofFinite G μ h occ).moveLaw σ (fun _ => Measurable.of_discrete) x =
      (G.moveLaw σ x).toMeasure := by
  sorry

/-- the path law of the image is the measure of the finite path law, for one state policy -/
theorem ofFinite_pathLaw [WaitWF D] (G : SafeAgents.EventGameForm S X ℝ D) (hG : G.WF)
    (μ : D → Measure ℝ≥0) (h : X → S.E → X → D) (hh : G.HoldFactors h)
    (hμ : ∀ m, G.IsMove m → IsProbabilityMeasure (μ (G.hold m))) (occ : Kernel X (ℝ≥0 × X))
    {σ : SafeAgents.StatePolicy S X ℝ} (hσ : σ.LegalAtDraws G) (n : ℕ) (x : X) :
    (ofFinite G μ h occ).pathLaw σ (fun _ => Measurable.of_discrete) n x =
      (G.pathLaw σ n x).toMeasure := by
  sorry

/-- the linear metric of the image with the Laplace weight of the derived law of the wait is the
finite linear metric with the Laplace weight of the finite law -/
theorem ofFinite_linValue [Countable X] [MeasurableSpace.CountablyGenerated S.E] [WaitWF D]
    (G : SafeAgents.EventGameForm S X ℝ D) (hG : G.WF) (μ : D → Measure ℝ≥0)
    (hμ : ∀ l, IsProbabilityMeasure (μ l)) (h : X → S.E → X → D) (hh : G.HoldFactors h)
    (occ : Kernel X (ℝ≥0 × X)) [IsFiniteKernel (ofFinite G μ h occ).draw]
    {σ : SafeAgents.StatePolicy S X ℝ} (hσ : σ.LegalAtDraws G) (ω : ℝ) (cm κ : Move S X → ℝ)
    (cont : X → ℝ) (x : X) :
    (ofFinite G μ h occ).linValue ((ofFinite G μ h occ).weight (laplaceWeight ω)) σ
        (fun _ => Measurable.of_discrete) cm κ cont x =
      G.linValue (G.weight fun l => laplaceWeight ω ⟨μ l, hμ l⟩) σ cm κ cont x := by
  sorry

end Agree

end Measurable

/-- the measure of a piece of a waiting time: a fixed duration the point mass, a clock the
exponential law, a cut clock the exponential law conditioned on `[0, d)` -/
noncomputable def WaitPiece.toMeasure : WaitPiece ℝ → Measure ℝ≥0
  | .fixed d => Measure.dirac d.toNNReal
  | .clock Λ => (expMeasure Λ).map Real.toNNReal
  | .cut Λ d _ => (ProbabilityTheory.cond (expMeasure Λ) (Set.Ico 0 d)).map Real.toNNReal

/-- **the measure of a law of the finite family**: a sequence the convolution of its pieces, a
mixture the weighted sum -/
noncomputable def WaitLaw.toMeasure (l : WaitLaw ℝ) : Measure ℝ≥0 :=
  (l.entries.map fun p => ENNReal.ofReal p.2 •
    (p.1.map WaitPiece.toMeasure).foldr Measure.conv (Measure.dirac 0)).sum

/-- a well-formed law gives a probability measure -/
theorem WaitLaw.toMeasure_isProb (l : WaitLaw ℝ) (hl : l.WF) :
    IsProbabilityMeasure l.toMeasure := by
  sorry

/-- every cut piece of a charged sequence has the survival probability of its clock -/
def WaitLaw.ExactSurvival (l : WaitLaw ℝ) : Prop :=
  ∀ ps, l.Charges ps → ∀ Λ d s, WaitPiece.cut Λ d s ∈ ps → s = Real.exp (-(Λ * d))

/-- the Laplace weight of the measure of a law is the standard weight of the law -/
theorem WaitLaw.laplaceWeight_toMeasure (l : WaitLaw ℝ) (hl : l.WF) (he : l.ExactSurvival)
    {ω : ℝ} (hω : 0 ≤ ω) :
    laplaceWeight ω ⟨l.toMeasure, l.toMeasure_isProb hl⟩ = WaitLaw.discount ω (expFactor ω) l := by
  sorry

/-! ## F. The toy model -/

namespace Toy

instance : MeasurableSpace St := ⊤
instance : MeasurableSpace Ev := ⊤
instance : MeasurableSpace Ac := ⊤
instance : DiscreteMeasurableSpace St := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
instance : DiscreteMeasurableSpace Ev := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
instance : DiscreteMeasurableSpace Ac := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

instance : Countable Ac := by
  refine ⟨⟨fun | .a0 => 0 | .a1 => 1 | .L => 2 | .R => 3 | .go => 4, ?_⟩⟩
  intro a b h
  cases a <;> cases b <;> simp_all

/-- the toy's law of the waiting time by event type, over ℝ -/
def waitLaw : Ev → WaitLaw ℝ
  | .eR => WaitLaw.none
  | _ => WaitLaw.fixed 1

/-- the toy's law of the waiting time depends on the event type only -/
theorem holdFactors : (game.mapK (Rat.castHom ℝ)).HoldFactors fun _ e _ => waitLaw e := by
  rintro ⟨src, e, y, a, dst⟩ _
  cases e <;> simp [EventGameForm.mapK, game, waitLaw, WaitLaw.mapK, WaitLaw.none, WaitLaw.fixed,
    FinDist.mapK, FinDist.map, FinDist.pure, WaitPiece.mapK]

/-- every draw of the toy has the source state as pre-event state -/
theorem stillBetweenEvents : (game.mapK (Rat.castHom ℝ)).StillBetweenEvents := by
  rintro x p ⟨w, hp, -⟩
  cases x <;> simp [EventGameForm.mapK, game, FinDist.mapK] at hp <;> simp [hp]

/-- **the toy model's image** in the measurable layer, with the discrete σ-algebra on `St` -/
noncomputable def measurableGame : Measurable.EventGameForm sig St :=
  let G₀ := Measurable.ofFinite (game.mapK (Rat.castHom ℝ)) WaitLaw.toMeasure
    (fun _ e _ => waitLaw e) 0
  { G₀ with occ := Measurable.occStill G₀.draw }

end Toy

end SafeAgents
