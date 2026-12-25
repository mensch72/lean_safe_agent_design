import SafeAgents.Power.Axioms.CountGraph

/-!
# Trial: question B4: REC leaves no choice of the events of a trajectory goal (wave 12)

Question B4 of the plan asks which events enter the sequence of a trajectory goal. Step G1
(`notes/phase-a-g-semimarkov.md`, Section 5.1) shows that the goals as end states break REC on
acyclic graphs for `ζ ≠ 1` (`stateGoalCountFailsREC`). Here is the general form, in the Round
domain with full observation.

* `countGraphOfTree`: a count that is N2 on the trees and meets REC, (CN1), on the acyclic graphs is
  N2 on the acyclic graphs: the count of the paths of the graph, whatever its goals were meant to
  be. So each other choice of goals that gives N2 on trees fails REC on some graph.
* `eventCount_eq_of_rec`: the same for a count that may read a choice of events (`EventCountObject`:
  for each human the rounds `s → c` that enter its sequences). If it is N2 where every round is
  chosen, and meets REC with one rule for all choices (`AxiomRecEvents`), it is N2 for every
  choice: a choice that has an effect breaks REC on the rounds.

What stays open to a chosen subset of events is a recursion that does not go from round to round
but from chosen event to chosen event; no axiom of that form is stated here.

**Status**: every claim is proved in Lean, with the standard axioms only; the definitions of the
second item are for review.
-/

namespace SafeAgents

variable {n : ℕ} {St Ar Ah Γ : Type}

/-! ### Every state of an acyclic graph has the pairs of a state of a tree -/

/-- the leaves of the trees: N2 is realised on 𝒟₀ with no pairs.

* `a`, `ζ`: the discount per step and the exponent (implicit)
* `ha`: `0 < a`
* `hζ`: `0 < ζ`

The result is `CountRecAt (n2Count a ζ) singletonTreeDomain 0 v` for some `v`. -/
theorem n2Count_treeLeaf {a ζ : ℝ} (ha : 0 < a) (hζ : 0 < ζ) :
    ∃ v, CountRecAt (n2Count a ζ) singletonTreeDomain 0 v := by
  obtain ⟨r0, r1, r2, r3, r4, -, -⟩ := n2Count_axioms ha hζ singletonTreeDomain_sub
  have hp : PairsIn (Set.Ici 1) (((1 : ℝ), (1 : ℝ)) ::ₘ 0) := by
    intro p hp
    obtain rfl := Multiset.mem_singleton.1 hp
    exact ⟨zero_le_one, le_rfl, le_refl (1 : ℝ)⟩
  obtain ⟨v, n, St, Ar, Ah, Γ, M, πr, h, s, hA, -, -⟩ :=
    countReal_gen r0 r2 r3 r4.1 r4.2 r1 _ hp (Or.inr ⟨1, le_refl (1 : ℝ), rfl⟩)
  have hM : M.WF := singletonTreeDomain_sub M hA.1
  -- a state of the least rank has no successor
  obtain ⟨x, -, hx⟩ := WellFounded.has_min (measure M.rank).wf Set.univ ⟨s, trivial⟩
  have hch : M.children x = ∅ := Finset.eq_empty_of_forall_notMem fun c hc =>
    hx c trivial (RoundModel.rank_lt_of_isChild hM.form (RoundModel.mem_children.1 hc))
  refine ⟨_, n, St, Ar, Ah, Γ, M, πr, h, x, hA, ?_, rfl⟩
  unfold childPairs
  rw [hch]
  rfl

/-- **every state of an acyclic graph has the pairs of a state of a tree**, for N2: the pairs
`(q(s, c), V(c))` of its successors are realised on 𝒟₀.

* `a`, `ζ`: the discount per step and the exponent (implicit)
* `ha`: `0 < a`
* `hζ`: `0 < ζ`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `hA`: they are admissible for 𝒟₁
* `h`: the human
* `s`: the state

The result is `CountRecAt (n2Count a ζ) 𝒟₀ (childPairs (n2Count a ζ) M πr h s) v` for some `v`. -/
theorem n2Count_pairs_on_tree {a ζ : ℝ} (ha : 0 < a) (hζ : 0 < ζ) {M : RoundModel n St Ar Ah Γ ℝ}
    {πr : St → FinDist ℝ Ar} (hA : Adm singletonDagDomain M πr) (h : Fin n) (s : St) :
    ∃ v, CountRecAt (n2Count a ζ) singletonTreeDomain (childPairs (n2Count a ζ) M πr h s) v := by
  obtain ⟨r0, r1, r2, r3, r4, -, -⟩ := n2Count_axioms ha hζ singletonTreeDomain_sub
  have hM : M.WF := hA.1.1
  by_cases hleaf : ∀ c, ¬ M.IsChild s c
  · have hch : M.children s = ∅ := Finset.eq_empty_of_forall_notMem fun c hc =>
      hleaf c (RoundModel.mem_children.1 hc)
    have h0 : childPairs (n2Count a ζ) M πr h s = 0 := by unfold childPairs; rw [hch]; rfl
    rw [h0]
    exact n2Count_treeLeaf ha hζ
  push Not at hleaf
  obtain ⟨c₀, hc₀⟩ := hleaf
  refine countReal_gen r0 r2 r3 r4.1 r4.2 r1 _ ?_ ?_
  · intro p hp
    unfold childPairs at hp
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hp
    have hcc := RoundModel.mem_children.1 hc
    exact ⟨RoundModel.aimProb_nonneg hM hA.2 hcc, RoundModel.aimProb_le_one hM hA.2 hcc.1,
      one_le_n2Count ζ ha.le hM hA.2 h c⟩
  · by_cases honly : ∀ c, M.IsChild s c → c = c₀
    · right
      have hset : M.children s = {c₀} := Finset.eq_singleton_iff_unique_mem.2
        ⟨RoundModel.mem_children.2 hc₀, fun c hc => honly c (RoundModel.mem_children.1 hc)⟩
      refine ⟨_, one_le_n2Count ζ ha.le hM hA.2 h c₀, ?_⟩
      unfold childPairs
      rw [hset, Finset.singleton_val, Multiset.map_singleton,
        RoundModel.aimProb_only hM hA.1.2.1 hA.2 (h := h) hc₀ honly]
      rfl
    · left
      push Not at honly
      obtain ⟨c₁, hc₁, hne⟩ := honly
      unfold childPairs
      rw [Multiset.card_map, Finset.card_val]
      exact Finset.one_lt_card.2 ⟨c₁, RoundModel.mem_children.2 hc₁, c₀,
        RoundModel.mem_children.2 hc₀, hne⟩

/-! ### Any goals: N2 on trees and REC on graphs give the paths -/

/-- **REC carries N2 from the trees to the acyclic graphs** (question B4, for any goals): a count
that is N2 with `a, ζ > 0` on the trees 𝒟₀ and meets REC, (CN1), on the acyclic graphs 𝒟₁ is N2 on
𝒟₁. N2 counts the paths of a graph; so with other goals (end states, some of the events) a count
that gives N2 on trees meets REC on graphs only if it is this same function.

**Status**: proved in Lean (`countGraphOfTree`).

The result is the proposition. -/
def CountGraphOfTree : Prop :=
  ∀ (V : RoundCountObject ℝ) (a ζ : ℝ), 0 < a → 0 < ζ →
    (∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
      (h : Fin n) (s : St), Adm singletonTreeDomain M πr →
      V.val M πr h s = (n2Count a ζ).val M πr h s) →
    AxiomCN1 V singletonDagDomain →
    ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
      (h : Fin n) (s : St), Adm singletonDagDomain M πr →
      V.val M πr h s = (n2Count a ζ).val M πr h s

/-- `CountGraphOfTree` holds: by induction on the rank the pairs of `V` at a state are those of N2;
they are those of a state of a tree (`n2Count_pairs_on_tree`), where the two counts agree; both
counts meet REC on 𝒟₁, so both have at the state the count of that state of the tree.

The result is `CountGraphOfTree`. -/
theorem countGraphOfTree : CountGraphOfTree := by
  intro V a ζ ha hζ hV0 h1 n St Ar Ah Γ M πr h s hA
  have hW1 := (n2Count_axioms ha hζ singletonDagDomain_sub).2.1
  have s₀ := singletonTreeDomain_sub_dag
  suffices ∀ k s, M.rank s < k → V.val M πr h s = (n2Count a ζ).val M πr h s from
    this _ s (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs
    have hm : childPairs V M πr h s = childPairs (n2Count a ζ) M πr h s := by
      unfold childPairs
      refine Multiset.map_congr rfl fun c hc => ?_
      have := RoundModel.rank_lt_of_isChild hA.1.1.form (RoundModel.mem_children.1 hc)
      rw [ih c (by omega)]
    obtain ⟨v, hv⟩ := n2Count_pairs_on_tree ha hζ hA h s
    have hv' := countRecAt_congr (fun M' πr' h' s' hA' => (hV0 M' πr' h' s' hA').symm) hv
    exact (h1 _ _ _ ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hA, hm, rfl⟩ (countRecAt_mono s₀ hv')).trans
      (hW1 _ _ _ ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hA, rfl, rfl⟩ (countRecAt_mono s₀ hv)).symm

/-! ### A count that reads a choice of events -/

/-- **A count that may read a choice of events**: a function of the model, of the choice (for each
human the rounds `s → c` that enter the sequences of its goals), of the robot's policy, the human
and the state.

* `K`: the scalars

The result is the type of such counts. -/
structure EventCountObject (K : Type) where
  /-- the count of the human at the state, for the choice of events -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type}, RoundModel n St Ar Ah Γ K → (Fin n → St → St → Prop) →
    (St → FinDist K Ar) → Fin n → St → K

/-- **With every round chosen the count is N2** on the acyclic graphs 𝒟₁: the form that G1 forces.

* `V`: the count
* `a`, `ζ`: the discount per step and the exponent

The result is that proposition. -/
def AxiomEventsAll (V : EventCountObject ℝ) (a ζ : ℝ) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (h : Fin n) (s : St), Adm singletonDagDomain M πr →
    V.val M (fun _ _ _ => True) πr h s = (n2Count a ζ).val M πr h s

/-- **REC for a count that reads a choice of events, as far as the situations realise it**: some
admissible model of 𝒟₁ with some choice has at some state the pairs `m` of its successors and the
count `v`.

* `V`: the count
* `m`: the pairs `(q(s, c), V(c))` of the successors
* `v`: the count at the state

The result is that proposition. -/
def EventRecAt (V : EventCountObject ℝ) (m : Multiset (ℝ × ℝ)) (v : ℝ) : Prop :=
  ∃ (n : ℕ) (St Ar Ah Γ : Type) (M : RoundModel n St Ar Ah Γ ℝ) (E : Fin n → St → St → Prop)
    (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), Adm singletonDagDomain M πr ∧
      ((M.children s).val.map fun c => (M.aimProb πr h s c, V.val M E πr h c)) = m ∧
      V.val M E πr h s = v

/-- **REC for a count that reads a choice of events**: the count is a function of the pairs of the
successors, one function for all models and choices.

* `V`: the count

The result is that proposition. -/
def AxiomRecEvents (V : EventCountObject ℝ) : Prop :=
  ∀ (m : Multiset (ℝ × ℝ)) (v v' : ℝ), EventRecAt V m v → EventRecAt V m v' → v = v'

/-- **REC leaves the choice of events no effect** (question B4): a count that is N2 where every
round is chosen and meets REC, is N2 for every choice of events, on the acyclic graphs. So a count
of the sequences of some of the events that differs from N2 on some graph breaks REC on the rounds.

* `V`: the count (implicit)
* `a`, `ζ`: the discount per step and the exponent (implicit)
* `hE`: `AxiomEventsAll V a ζ`
* `hR`: `AxiomRecEvents V`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `hA`: they are admissible for 𝒟₁
* `E`: the choice of events
* `h`: the human
* `s`: the state

The result is `V.val M E πr h s = (n2Count a ζ).val M πr h s`. -/
theorem eventCount_eq_of_rec {V : EventCountObject ℝ} {a ζ : ℝ} (hE : AxiomEventsAll V a ζ)
    (hR : AxiomRecEvents V) {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar}
    (hA : Adm singletonDagDomain M πr) (E : Fin n → St → St → Prop) (h : Fin n) (s : St) :
    V.val M E πr h s = (n2Count a ζ).val M πr h s := by
  suffices ∀ k s, M.rank s < k → V.val M E πr h s = V.val M (fun _ _ _ => True) πr h s from
    (this _ s (Nat.lt_succ_self _)).trans (hE M πr h s hA)
  intro k
  induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs
    refine hR _ _ _ ⟨n, St, Ar, Ah, Γ, M, E, πr, h, s, hA, rfl, rfl⟩
      ⟨n, St, Ar, Ah, Γ, M, fun _ _ _ => True, πr, h, s, hA, ?_, rfl⟩
    refine Multiset.map_congr rfl fun c hc => ?_
    have := RoundModel.rank_lt_of_isChild hA.1.1.form (RoundModel.mem_children.1 hc)
    exact congrArg (Prod.mk (M.aimProb πr h s c)) (ih c (by omega)).symm

end SafeAgents
