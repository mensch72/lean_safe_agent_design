import Trial.Power.RelabelRoundCount
import SafeAgents.Power.Axioms.CountWeightedAx
import SafeAgents.Power.Axioms.CountGraphB4

/-!
# Trial: relabelling on the Round domain, counts on graphs and counts with masses (task 3.3)

`Trial/Power/RelabelRoundCount.lean` decides invariance under relabelling of the count on trees
(the domain 𝒟₀).  Here the same on graphs (𝒟₁) and with the masses of the states (𝒟₂), and for
the counts that the library defines by a formula.

* Carried: the mass of a state (`mass_eq`).
* From an axiom: a count that is one function of the triples (mass, aim probability, count) of
  the successors is invariant, on every domain inside 𝒟₁
  (`roundAxiomRelabelCount_of_countRecW`); so (CW1) gives it on 𝒟₂
  (`roundAxiomRelabelCount_of_axiomCW1`) and (CN1) on every domain inside 𝒟₁
  (`roundAxiomRelabelCount_of_axiomCN1_dag`).
* For a formula: every fold with masses (`wFoldCount_axiomRelabelCount`), in particular N2-w
  (`n2WeightCount_axiomRelabelCount`), and every fold of a rule on the pairs, in particular N2
  (`n2Count_axiomRelabelCount`), on every domain with singleton goals; the count of the goals as
  states on every domain (`stateGoalCount_axiomRelabelCount`).

The candidate axiom is `RoundAxiomRelabelCount`; nothing here is a new meaning-carrying
definition.
-/

namespace SafeAgents

variable {n : ℕ} {St St' Ar Ar' Ah Ah' Γ Γ' : Type}

section Carried

variable {f : St ≃ St'} {ar : Ar ≃ Ar'} {ah : Ah ≃ Ah'} {γ : Γ ≃ Γ'}
  {M : RoundModel n St Ar Ah Γ ℝ} {M' : RoundModel n St' Ar' Ah' Γ' ℝ}

/-- **the mass of a state is carried**.

* `hM`: `RoundModel.RelabelledAlong f ar ah γ M M'`
* `n`: the number of humans
* `St`, `St'`, `Ar`, `Ar'`, `Ah`, `Ah'`, `Γ`, `Γ'`: the states, the robot's actions, the humans'
  actions and the goal labels of the two models
* `f`, `ar`, `ah`, `γ`: the bijections
* `M`, `M'`: the two models, with `hM`: `M'` is `M` relabelled
* `s`: the state

The result is `M'.mass (f s) = M.mass s`. -/
theorem RoundModel.RelabelledAlong.mass_eq (hM : M.RelabelledAlong f ar ah γ M') (s : St) :
    M'.mass (f s) = M.mass s := by
  unfold RoundModel.mass
  rw [hM.weight, FinDist.toFinsupp_map]
  exact Finsupp.mapDomain_apply_of_injective f.injective _ _

/-- **the fold with masses is carried**, for every fuel, in models with singleton goals.

* `k`: a natural number
* `s`: the state
* `hM`, `hπ`: `RoundModel.RelabelledAlong f ar ah γ M M'`; `∀ (s : St), πr' (f s) = FinDist.map
  (⇑ar) (πr s)`
* `n`: the number of humans
* `St`, `St'`, `Ar`, `Ar'`, `Ah`, `Ah'`, `Γ`, `Γ'`: the states, the robot's actions, the humans'
  actions and the goal labels of the two models
* `f`, `ar`, `ah`, `γ`: the bijections
* `M`, `M'`: the two models, with `hM`: `M'` is `M` relabelled
* `hS`, `hS'`: the listed goals of each human are the singletons of all states, in `M` and `M'`
* `πr`, `πr'`: the robot's policies, with `hπ`: `πr'` is `πr` with the actions renamed
* `h`: the human
* `G`: the term of a successor from its mass, aim probability and value
* the two unnamed arguments: the fuel `k` and the state `s`

The result is `M'.wFold πr' h G k (f s) = M.wFold πr h G k s`. -/
theorem RoundModel.RelabelledAlong.wFold_eq (hM : M.RelabelledAlong f ar ah γ M')
    (hS : M.SingletonGoals) (hS' : M'.SingletonGoals) {πr : St → FinDist ℝ Ar}
    {πr' : St' → FinDist ℝ Ar'} (hπ : ∀ s, πr' (f s) = (πr s).map ar) (h : Fin n)
    (G : ℝ → ℝ → ℝ → ℝ) :
    ∀ (k : ℕ) (s : St), M'.wFold πr' h G k (f s) = M.wFold πr h G k s
  | 0, _ => rfl
  | k + 1, s => by
    simp only [RoundModel.wFold]
    rw [hM.children_eq s, Finset.sum_map]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun c _ => ?_)
    show G (M'.mass (f c)) (M'.aimProb πr' h (f s) (f c)) (M'.wFold πr' h G k (f c)) = _
    rw [hM.mass_eq c, hM.aimProb_eq hS hS' hπ h s c, hM.wFold_eq hS hS' hπ h G k c]

/-- **the fold of a rule on the pairs is carried**, for every fuel, in models with singleton
goals.

* `k`: a natural number
* `s`: the state
* `hM`, `hπ`: `RoundModel.RelabelledAlong f ar ah γ M M'`; `∀ (s : St), πr' (f s) = FinDist.map
  (⇑ar) (πr s)`
* `n`: the number of humans
* `St`, `St'`, `Ar`, `Ar'`, `Ah`, `Ah'`, `Γ`, `Γ'`: the states, the robot's actions, the humans'
  actions and the goal labels of the two models
* `f`, `ar`, `ah`, `γ`: the bijections
* `M`, `M'`: the two models, with `hM`: `M'` is `M` relabelled
* `hS`, `hS'`: the listed goals of each human are the singletons of all states, in `M` and `M'`
* `πr`, `πr'`: the robot's policies, with `hπ`: `πr'` is `πr` with the actions renamed
* `h`: the human
* `β`: the values of the fold
* `F`: the rule, a function of the multiset of the pairs (aim probability, value)
* the two unnamed arguments: the fuel `k` and the state `s`

The result is `M'.treeFold πr' h F k (f s) = M.treeFold πr h F k s`. -/
theorem RoundModel.RelabelledAlong.treeFold_eq (hM : M.RelabelledAlong f ar ah γ M')
    (hS : M.SingletonGoals) (hS' : M'.SingletonGoals) {πr : St → FinDist ℝ Ar}
    {πr' : St' → FinDist ℝ Ar'} (hπ : ∀ s, πr' (f s) = (πr s).map ar) (h : Fin n) {β : Type}
    (F : Multiset (ℝ × β) → β) :
    ∀ (k : ℕ) (s : St), M'.treeFold πr' h F k (f s) = M.treeFold πr h F k s
  | 0, _ => rfl
  | k + 1, s => by
    simp only [RoundModel.treeFold]
    rw [hM.children_eq s, Finset.map_val, Multiset.map_map]
    refine congrArg F (Multiset.map_congr rfl fun c _ => ?_)
    show (M'.aimProb πr' h (f s) (f c), M'.treeFold πr' h F k (f c)) = _
    rw [hM.aimProb_eq hS hS' hπ h s c, hM.treeFold_eq hS hS' hπ h F k c]

/-- **the discounted probability of reaching a goal is carried**, for every fuel, in every
model.

* `k`: a natural number
* `s`: the state
* `hM`, `hπ`: `RoundModel.RelabelledAlong f ar ah γ M M'`; `∀ (s : St), πr' (f s) = FinDist.map
  (⇑ar) (πr s)`
* `n`: the number of humans
* `St`, `St'`, `Ar`, `Ar'`, `Ah`, `Ah'`, `Γ`, `Γ'`: the states, the robot's actions, the humans'
  actions and the goal labels of the two models
* `f`, `ar`, `ah`, `γ`: the bijections
* `M`, `M'`: the two models, with `hM`: `M'` is `M` relabelled
* `πr`, `πr'`: the robot's policies, with `hπ`: `πr'` is `πr` with the actions renamed
* `h`: the human
* `a`: the discount per step
* `g`: the goal label
* the two unnamed arguments: the fuel `k` and the state `s`

The result is `goalVal M' πr' h a (γ g) k (f s) = goalVal M πr h a g k s`. -/
theorem RoundModel.RelabelledAlong.goalVal_eq (hM : M.RelabelledAlong f ar ah γ M')
    {πr : St → FinDist ℝ Ar} {πr' : St' → FinDist ℝ Ar'} (hπ : ∀ s, πr' (f s) = (πr s).map ar)
    (h : Fin n) (a : ℝ) (g : Γ) :
    ∀ (k : ℕ) (s : St), goalVal M' πr' h a (γ g) k (f s) = goalVal M πr h a g k s
  | 0, s => by simp only [goalVal, hM.target]
  | k + 1, s => by
    simp only [goalVal]
    rw [hM.target, hM.stepLaw_eq hπ (fun s => hM.cond h g s) s, FinDist.expect_map]
    simp only [hM.goalVal_eq hπ h a g k]

end Carried

/-! ### From an axiom on what the count depends on -/

/-- **a count read from the triples of the successors is invariant under relabelling**: if on a
domain inside 𝒟₁ (acyclic graphs with singleton goals, `singletonDagDomain`) the count at a
state is one function of the multiset of the triples (mass, aim probability, count) of its
successors, it has equal values on relabelled pairs of admissible situations.  By induction on
the rank.

* `hsub`: `SubDomain 𝒟 singletonDagDomain`
* `V`: the count object
* `𝒟`: the domain, with `hsub`: it lies inside 𝒟₁
* `h1`: equal realised multisets of triples give equal counts on `𝒟`

The result is `RoundAxiomRelabelCount V 𝒟`. -/
theorem roundAxiomRelabelCount_of_countRecW {V : RoundCountObject ℝ} {𝒟 : RoundDomain ℝ}
    (hsub : SubDomain 𝒟 singletonDagDomain)
    (h1 : ∀ (m : Multiset (ℝ × ℝ × ℝ)) (v v' : ℝ), CountRecW V 𝒟 m v → CountRecW V 𝒟 m v' →
      v = v') : RoundAxiomRelabelCount V 𝒟 := by
  intro n St St' Ar Ar' Ah Ah' Γ Γ' f ar ah γ M M' πr πr' hp h
  have hT : M.SingletonDag := hsub M hp.adm.1
  have hT' : M'.SingletonDag := hsub M' hp.adm'.1
  suffices H : ∀ k s, M.rank s < k → V.val M' πr' h (f s) = V.val M πr h s from
    fun s => H _ s (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro s hs; exact absurd hs (Nat.not_lt_zero _)
  | succ k ih =>
    intro s hs
    refine h1 (childTriples V M πr h s) _ _
      ⟨n, St', Ar', Ah', Γ', M', πr', h, f s, hp.adm', ?_, rfl⟩
      ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hp.adm, rfl, rfl⟩
    unfold childTriples
    rw [hp.model.children_eq s, Finset.map_val, Multiset.map_map]
    refine Multiset.map_congr rfl fun c hc => ?_
    have hlt := RoundModel.rank_lt_of_isChild hT.1.form (RoundModel.mem_children.1 hc)
    show (M'.mass (f c), M'.aimProb πr' h (f s) (f c), V.val M' πr' h (f c)) = _
    rw [hp.model.mass_eq c, hp.model.aimProb_eq hT.2.1 hT'.2.1 hp.policy h s c, ih c (by omega)]

/-- **(CW1) forces invariance under relabelling of the count with masses**, on the domain 𝒟₂.

* `h1`: `AxiomCW1 V`
* `V`: the count object, with `h1`: (CW1) for `V`

The result is `RoundAxiomRelabelCount V weightedDagDomain`. -/
theorem roundAxiomRelabelCount_of_axiomCW1 {V : RoundCountObject ℝ} (h1 : AxiomCW1 V) :
    RoundAxiomRelabelCount V weightedDagDomain :=
  roundAxiomRelabelCount_of_countRecW weightedDagDomain_sub h1

/-- **(CN1) forces invariance under relabelling of the count on graphs**: the version of
`roundAxiomRelabelCount_of_axiomCN1` for domains inside 𝒟₁, where a state may have several
predecessors.

* `hsub`: `SubDomain 𝒟 singletonDagDomain`
* `V`: the count object
* `𝒟`: the domain, with `hsub`: it lies inside 𝒟₁
* `h1`: (CN1) for `V` on `𝒟`

The result is `RoundAxiomRelabelCount V 𝒟`. -/
theorem roundAxiomRelabelCount_of_axiomCN1_dag {V : RoundCountObject ℝ} {𝒟 : RoundDomain ℝ}
    (hsub : SubDomain 𝒟 singletonDagDomain) (h1 : AxiomCN1 V 𝒟) :
    RoundAxiomRelabelCount V 𝒟 := by
  have key : ∀ (m : Multiset (ℝ × ℝ × ℝ)) (v : ℝ), CountRecW V 𝒟 m v →
      CountRecAt V 𝒟 (m.map Prod.snd) v := by
    rintro m v ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hA, rfl, rfl⟩
    refine ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hA, ?_, rfl⟩
    unfold childPairs childTriples
    rw [Multiset.map_map]
    rfl
  have hrec : ∀ (m : Multiset (ℝ × ℝ × ℝ)) (v v' : ℝ), CountRecW V 𝒟 m v → CountRecW V 𝒟 m v' →
      v = v' := fun m v v' hv hv' => h1 _ v v' (key m v hv) (key m v' hv')
  intro n St St' Ar Ar' Ah Ah' Γ Γ' f ar ah γ M M' πr πr' hp h s
  exact roundAxiomRelabelCount_of_countRecW hsub hrec f ar ah γ M M' πr πr' hp h s

/-! ### For the counts of the library -/

/-- **every count of a fold with masses is invariant under relabelling**, on every domain whose
models have singleton goals.

* `G`: the term of a successor from its mass, aim probability and count
* `𝒟`: the domain
* `hS`: the listed goals of each human are the singletons of all states, in every model of `𝒟`

The result is `RoundAxiomRelabelCount (wFoldCount G) 𝒟`. -/
theorem wFoldCount_axiomRelabelCount (G : ℝ → ℝ → ℝ → ℝ) {𝒟 : RoundDomain ℝ}
    (hS : ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ), 𝒟 M →
      M.SingletonGoals) : RoundAxiomRelabelCount (wFoldCount G) 𝒟 := by
  intro n St St' Ar Ar' Ah Ah' Γ Γ' f ar ah γ M M' πr πr' hp h s
  show M'.wFold πr' h G (M'.rank (f s) + 1) (f s) = M.wFold πr h G (M.rank s + 1) s
  rw [hp.model.rank]
  exact hp.model.wFold_eq (hS M hp.adm.1) (hS M' hp.adm'.1) hp.policy h G _ s

/-- **the count N2-w is invariant under relabelling**, on the domain 𝒟₁, so on 𝒟₂ too.

* `a`: the discount per step
* `ζ`: the exponent
* `p₀`: the precision, the mass of weight 1

The result is `RoundAxiomRelabelCount (n2WeightCount a ζ p₀) singletonDagDomain`. -/
theorem n2WeightCount_axiomRelabelCount (a ζ p₀ : ℝ) :
    RoundAxiomRelabelCount (n2WeightCount a ζ p₀) singletonDagDomain :=
  wFoldCount_axiomRelabelCount (fun p q x => (p / p₀) ^ (1 - ζ) * (a * q) ^ ζ * x)
    fun _ hM => hM.2.1

/-- **the count N2 is invariant under relabelling**, on the domain 𝒟₁, so on 𝒟₀ too.

* `a`: the discount per step
* `ζ`: the exponent

The result is `RoundAxiomRelabelCount (n2Count a ζ) singletonDagDomain`. -/
theorem n2Count_axiomRelabelCount (a ζ : ℝ) :
    RoundAxiomRelabelCount (n2Count a ζ) singletonDagDomain := by
  intro n St St' Ar Ar' Ah Ah' Γ Γ' f ar ah γ M M' πr πr' hp h s
  show M'.treeFold πr' h (n2Rule a ζ) (M'.rank (f s)) (f s)
    = M.treeFold πr h (n2Rule a ζ) (M.rank s) s
  rw [hp.model.rank]
  exact hp.model.treeFold_eq hp.adm.1.2.1 hp.adm'.1.2.1 hp.policy h _ _ s

/-- **the count of the goals as states is invariant under relabelling**, on every domain.

* `a`: the discount per step
* `ζ`: the exponent
* `𝒟`: the domain

The result is `RoundAxiomRelabelCount (stateGoalCount a ζ) 𝒟`. -/
theorem stateGoalCount_axiomRelabelCount (a ζ : ℝ) (𝒟 : RoundDomain ℝ) :
    RoundAxiomRelabelCount (stateGoalCount a ζ) 𝒟 := by
  intro n St St' Ar Ar' Ah Ah' Γ Γ' f ar ah γ M M' πr πr' hp h s
  show ((M'.goals h).map fun g' => goalVal M' πr' h a g' (M'.rank (f s)) (f s) ^ ζ).sum
    = ((M.goals h).map fun g => goalVal M πr h a g (M.rank s) s ^ ζ).sum
  rw [hp.model.goals, hp.model.rank, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun g _ => ?_)
  exact congrArg (· ^ ζ) (hp.model.goalVal_eq hp.policy h a g _ s)

end SafeAgents
