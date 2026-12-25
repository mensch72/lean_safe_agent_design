import Trial.Power.RelabelRoundClosure
import SafeAgents.Power.Axioms.CountTree

/-!
# Trial: relabelling on the Round domain, the count (plan task 3.3)

The count `V_h(s)` of the Round domain (`RoundCountObject`) on trees with singleton goals
(the domain 𝒟₀, `singletonTreeDomain`).  The candidate axiom `RoundAxiomRelabelCount` says
that the count is invariant under relabelling; it follows from the axiom (CN1), "the count at
a state is one function of the multiset of the pairs (aim probability, count) of its
successors", by induction on the rank: `roundAxiomRelabelCount_of_axiomCN1`.

* Carried along a relabelling: the successors (`isChild`, `children_eq`), the singleton goals
  (`isSingletonOf`) and the aim probability (`aimProb_eq`).
* `RoundAxiomRelabelCount`: the candidate axiom (a definition, not an axiom of Lean).
* `roundAxiomRelabelCount_of_axiomCN1`: the verdict, on every domain inside 𝒟₀.

## Choices to revisit (for review)

* **The domain is 𝒟₀.**  The aim probability `q_h(s, c)` is defined through the goal label of
  the singleton `{c}`, chosen among the listed goals of `h`; it is carried when that label is
  unique, which the domain 𝒟₀ requires (`RoundModel.SingletonGoals`).  The weighted counts and
  the counts on graphs are not treated here.
-/

namespace SafeAgents

variable {n : ℕ} {St St' Ar Ar' Ah Ah' Γ Γ' : Type}

/-! ### The graph, the singleton goals and the aim probability are carried -/

/-- **a successor is carried to a successor**.

* `n`: the number of humans
* `St`, `St'`, `Ar`, `Ar'`, `Ah`, `Ah'`, `Γ`, `Γ'`: the states, the robot's actions, the humans'
  actions and the goal labels of the two models
* `f`, `ar`, `ah`, `γ`: the bijections of the states, of the robot's actions, of the humans'
  actions and of the goal labels
* `M`, `M'`: the two models
* `hM`: `M'` is `M` relabelled
* `s`, `c`: the state and its successor
* `h`: `c` is a successor of `s` in `M`

The result is `M'.IsChild (f s) (f c)`. -/
theorem RoundModel.RelabelledAlong.isChild {f : St ≃ St'} {ar : Ar ≃ Ar'} {ah : Ah ≃ Ah'}
    {γ : Γ ≃ Γ'} {M : RoundModel n St Ar Ah Γ ℝ} {M' : RoundModel n St' Ar' Ah' Γ' ℝ}
    (hM : M.RelabelledAlong f ar ah γ M') {s c : St} (h : M.IsChild s c) :
    M'.IsChild (f s) (f c) :=
  ⟨by rw [hM.terminal, h.1], hM.step h.2⟩

/-- **the set of the successors is carried**: the successors of the image of a state are the
images of its successors.

* `n`: the number of humans
* `St`, `St'`, `Ar`, `Ar'`, `Ah`, `Ah'`, `Γ`, `Γ'`: the states, the robot's actions, the humans'
  actions and the goal labels of the two models
* `f`, `ar`, `ah`, `γ`: the bijections of the states, of the robot's actions, of the humans'
  actions and of the goal labels
* `M`, `M'`: the two models
* `hM`: `M'` is `M` relabelled
* `s`: the state

The result is `M'.children (f s) = (M.children s).map f.toEmbedding`. -/
theorem RoundModel.RelabelledAlong.children_eq {f : St ≃ St'} {ar : Ar ≃ Ar'} {ah : Ah ≃ Ah'}
    {γ : Γ ≃ Γ'} {M : RoundModel n St Ar Ah Γ ℝ} {M' : RoundModel n St' Ar' Ah' Γ' ℝ}
    (hM : M.RelabelledAlong f ar ah γ M') (s : St) :
    M'.children (f s) = (M.children s).map f.toEmbedding := by
  ext c'
  rw [RoundModel.mem_children, Finset.mem_map]
  constructor
  · intro hc
    have h := hM.symm.isChild hc
    rw [Equiv.symm_apply_apply] at h
    exact ⟨f.symm c', RoundModel.mem_children.2 h, f.apply_symm_apply c'⟩
  · rintro ⟨c, hc, rfl⟩
    exact hM.isChild (RoundModel.mem_children.1 hc)

/-- **a singleton goal is carried to a singleton goal**: if the goal `g` of `M` is the set of
the one state `c`, the goal `γ g` of the relabelled model is the set of the one state `f c`.

* `n`: the number of humans
* `St`, `St'`, `Ar`, `Ar'`, `Ah`, `Ah'`, `Γ`, `Γ'`: the states, the robot's actions, the humans'
  actions and the goal labels of the two models
* `f`, `ar`, `ah`, `γ`: the bijections of the states, of the robot's actions, of the humans'
  actions and of the goal labels
* `M`, `M'`: the two models
* `hM`: `M'` is `M` relabelled
* `g`: the goal label
* `c`: the state
* `h`: the goal `g` of `M` is the singleton of `c`

The result is `M'.IsSingletonOf (γ g) (f c)`. -/
theorem RoundModel.RelabelledAlong.isSingletonOf {f : St ≃ St'} {ar : Ar ≃ Ar'}
    {ah : Ah ≃ Ah'} {γ : Γ ≃ Γ'} {M : RoundModel n St Ar Ah Γ ℝ}
    {M' : RoundModel n St' Ar' Ah' Γ' ℝ} (hM : M.RelabelledAlong f ar ah γ M') {g : Γ} {c : St}
    (h : M.IsSingletonOf g c) : M'.IsSingletonOf (γ g) (f c) := by
  intro s'
  have h1 := hM.target g (f.symm s')
  rw [Equiv.apply_symm_apply] at h1
  rw [h1, h (f.symm s'), Equiv.symm_apply_eq]

/-- **the aim probability is carried**: in models with singleton goals of all states, the
probability with which `h`, aiming at the successor, reaches it is the same in the relabelled
model at the images of the two states.

* `n`: the number of humans
* `St`, `St'`, `Ar`, `Ar'`, `Ah`, `Ah'`, `Γ`, `Γ'`: the states, the robot's actions, the humans'
  actions and the goal labels of the two models
* `f`, `ar`, `ah`, `γ`: the bijections of the states, of the robot's actions, of the humans'
  actions and of the goal labels
* `M`, `M'`: the two models
* `hM`: `M'` is `M` relabelled
* `hS`, `hS'`: the listed goals of each human are the singletons of all states, each once, in
  `M` and in `M'`
* `πr`, `πr'`: the robot's policies
* `hπ`: `πr'` is `πr` with the actions renamed
* `h`: the human
* `s`, `c`: the state and the state aimed at

The result is `M'.aimProb πr' h (f s) (f c) = M.aimProb πr h s c`. -/
theorem RoundModel.RelabelledAlong.aimProb_eq {f : St ≃ St'} {ar : Ar ≃ Ar'} {ah : Ah ≃ Ah'}
    {γ : Γ ≃ Γ'} {M : RoundModel n St Ar Ah Γ ℝ} {M' : RoundModel n St' Ar' Ah' Γ' ℝ}
    (hM : M.RelabelledAlong f ar ah γ M') (hS : M.SingletonGoals) (hS' : M'.SingletonGoals)
    {πr : St → FinDist ℝ Ar} {πr' : St' → FinDist ℝ Ar'} (hπ : ∀ s, πr' (f s) = (πr s).map ar)
    (h : Fin n) (s c : St) : M'.aimProb πr' h (f s) (f c) = M.aimProb πr h s c := by
  obtain ⟨g, ⟨hg, hgc⟩, -⟩ := (hS h).2 c
  have hg' : γ g ∈ M'.goals h := by
    rw [hM.goals]
    exact List.mem_map_of_mem hg
  rw [RoundModel.aimProb_eq hS hg hgc, RoundModel.aimProb_eq hS' hg' (hM.isSingletonOf hgc),
    hM.stepLaw_eq hπ (fun s => hM.cond h g s) s, FinDist.toFinsupp_map]
  exact Finsupp.mapDomain_apply_of_injective f.injective _ _

/-! ### The candidate axiom and its verdict -/

/-- **candidate axiom: the count is invariant under relabelling** (Round domain): on every
relabelled pair of admissible situations, the count of a human at the image of a state is its
count at the state.  It is the count's part of plan task 3.3; the form is that of the
candidate axioms of the levels (`RoundAxiomRelabelI`), since a count has the arguments of an
individual power.

* `V`: the count object on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is a proposition. -/
def RoundAxiomRelabelCount (V : RoundCountObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∀ {n : ℕ} {St St' Ar Ar' Ah Ah' Γ Γ' : Type} (f : St ≃ St') (ar : Ar ≃ Ar') (ah : Ah ≃ Ah')
    (γ : Γ ≃ Γ') (M : RoundModel n St Ar Ah Γ ℝ) (M' : RoundModel n St' Ar' Ah' Γ' ℝ)
    (πr : St → FinDist ℝ Ar) (πr' : St' → FinDist ℝ Ar'),
    RoundRelabelPair 𝒟 f ar ah γ M M' πr πr' → ∀ (h : Fin n) (s : St),
    V.val M' πr' h (f s) = V.val M πr h s

/-- **the recursion over the successors forces invariance under relabelling of the count**: a
count that is one function of the multiset of the pairs (aim probability, count) of the
successors (CN1), on a domain inside the trees with singleton goals, has equal values on
relabelled pairs of admissible situations.  By induction on the rank: the successors and the
aim probabilities are carried, and the counts at the successors are equal by induction.

* `V`: the count object
* `𝒟`: the domain
* `hsub`: `𝒟` lies inside the domain 𝒟₀ of the trees with singleton goals
* `h1`: (CN1) for `V` on `𝒟`

The result is `RoundAxiomRelabelCount V 𝒟`. -/
theorem roundAxiomRelabelCount_of_axiomCN1 {V : RoundCountObject ℝ} {𝒟 : RoundDomain ℝ}
    (hsub : SubDomain 𝒟 singletonTreeDomain) (h1 : AxiomCN1 V 𝒟) :
    RoundAxiomRelabelCount V 𝒟 := by
  intro n St St' Ar Ar' Ah Ah' Γ Γ' f ar ah γ M M' πr πr' hp h
  have hT : M.SingletonTree := hsub M hp.adm.1
  have hT' : M'.SingletonTree := hsub M' hp.adm'.1
  suffices H : ∀ k s, M.rank s < k → V.val M' πr' h (f s) = V.val M πr h s from
    fun s => H _ s (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro s hs; exact absurd hs (Nat.not_lt_zero _)
  | succ k ih =>
    intro s hs
    refine h1 (childPairs V M πr h s) _ _
      ⟨n, St', Ar', Ah', Γ', M', πr', h, f s, hp.adm', ?_, rfl⟩
      ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hp.adm, rfl, rfl⟩
    unfold childPairs
    rw [hp.model.children_eq s, Finset.map_val, Multiset.map_map]
    refine Multiset.map_congr rfl fun c hc => ?_
    have hlt := RoundModel.rank_lt_of_isChild hT.1.form (RoundModel.mem_children.1 hc)
    show (M'.aimProb πr' h (f s) (f c), V.val M' πr' h (f c)) = _
    rw [hp.model.aimProb_eq hT.2.1 hT'.2.1 hp.policy h s c, ih c (by omega)]

end SafeAgents
