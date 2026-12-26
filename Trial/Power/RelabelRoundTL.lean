import Trial.Power.RelabelRoundClosure
import SafeAgents.Power.Axioms.RestLaw

/-!
# Trial: Relabelling on models in rounds: power along a trajectory and long-term power

The two candidate axioms that `Trial/Power/RelabelRound.lean` states only, decided: invariance
under relabelling of trajectory-specific power (level T) and of long-term power (level L) on
the Round domain.  As at the levels I and P, each follows from invariance one level below and
the axiom "the value depends on the realised quantity of the level below only".

* Carried along a relabelling: a play (`RoundModel.RelabelledAlong.isPlay`, by the step of
  `Trial/Power/RelabelRoundClosure.lean`) and the law of the trajectories, entry by entry
  (`restLawAux_eq`, `restLaw_eq`).
* Level T: from level P and (T1a), `roundAxiomRelabelT_of_axiomT1a`.
* Level L: from level T and (L1a), `roundAxiomRelabelL_of_axiomL1a`, on a domain inside the
  Round domain (the trajectories of positive weight are plays there).
* All five levels at once: `roundAxiomRelabel_chain`, from the form of the first theorem at
  level C and the four dependence axioms (I1a), (P1a), (T1a), (L1a).

Nothing here is a new meaning-carrying definition: the relation and the candidate axioms are
those of `Trial/Power/RelabelRound.lean`.
-/

namespace SafeAgents

variable {n : ℕ} {St St' Ar Ar' Ah Ah' Γ Γ' : Type}

/-! ### Plays and the law of the trajectories are carried -/

/-- **a play is carried to a play**: the images of the states of a possible trajectory of `M`
form a possible trajectory of the relabelled model.

* `s`: the start state
* `rest`: a list of states
* `K`: the scalars
* `[Zero K]`: the scalars have a 0 (a charged state has weight other than 0)
* `n`: the number of humans
* `St`, `St'`, `Ar`, `Ar'`, `Ah`, `Ah'`, `Γ`, `Γ'`: the states, the robot's actions, the humans'
  actions and the goal labels of the two models
* `f`, `ar`, `ah`, `γ`: the bijections of the states, of the robot's actions, of the humans'
  actions and of the goal labels
* `M`, `M'`: the two models
* `hM`: `M'` is `M` relabelled
* the two unnamed arguments: the start state `s` and the list `rest` of the later states; then
  the hypothesis that `s :: rest` is a play of `M`

The result is `M'.IsPlay (f s) (rest.map f)`. -/
theorem RoundModel.RelabelledAlong.isPlay {K : Type} [Zero K] {f : St ≃ St'} {ar : Ar ≃ Ar'}
    {ah : Ah ≃ Ah'} {γ : Γ ≃ Γ'} {M : RoundModel n St Ar Ah Γ K}
    {M' : RoundModel n St' Ar' Ah' Γ' K} (hM : M.RelabelledAlong f ar ah γ M') :
    ∀ (s : St) (rest : List St), M.IsPlay s rest → M'.IsPlay (f s) (rest.map f)
  | s, [], h => by
    have h' : M.terminal s = true := h
    show M'.terminal (f s) = true
    rw [hM.terminal, h']
  | s, s' :: rest, h => by
    obtain ⟨ht, hstep, hrest⟩ := h
    exact ⟨by rw [hM.terminal, ht], hM.step hstep, hM.isPlay s' rest hrest⟩

/-- **the law of the trajectories, cut after `k` steps, is carried entry by entry**: with the
policies renamed, the law of the lists of later states of the relabelled model at the image of
a state is the image of the law of `M` under the renaming of the states of each list.

* `k`: a natural number
* `s`: the start state
* `K`: the scalars
* `[One K]`, `[Mul K]`: a 1 and a product on the scalars
* `n`: the number of humans
* `St`, `St'`, `Ar`, `Ar'`, `Ah`, `Ah'`, `Γ`, `Γ'`: the states, the robot's actions, the humans'
  actions and the goal labels of the two models
* `f`, `ar`, `ah`, `γ`: the bijections of the states, of the robot's actions, of the humans'
  actions and of the goal labels
* `M`, `M'`: the two models
* `hM`: `M'` is `M` relabelled
* `πr`, `πr'`: the robot's policies
* `hπ`: `πr'` is `πr` with the actions renamed
* `ν`, `ν'`: the joint laws of the humans' joint action
* `hν`: `ν'` is `ν` with the actions renamed
* the two unnamed arguments: the cut `k` and the start state `s`

The result is
`M'.restLawAux πr' ν' k (f s) = (M.restLawAux πr ν k s).map (List.map f)`. -/
theorem RoundModel.RelabelledAlong.restLawAux_eq {K : Type} [One K] [Mul K] {f : St ≃ St'}
    {ar : Ar ≃ Ar'} {ah : Ah ≃ Ah'} {γ : Γ ≃ Γ'} {M : RoundModel n St Ar Ah Γ K}
    {M' : RoundModel n St' Ar' Ah' Γ' K} (hM : M.RelabelledAlong f ar ah γ M')
    {πr : St → FinDist K Ar} {πr' : St' → FinDist K Ar'} (hπ : ∀ s, πr' (f s) = (πr s).map ar)
    {ν : St → FinDist K (List Ah)} {ν' : St' → FinDist K (List Ah')}
    (hν : ∀ s, ν' (f s) = (ν s).map (List.map ah)) :
    ∀ (k : ℕ) (s : St),
      M'.restLawAux πr' ν' k (f s) = (M.restLawAux πr ν k s).map (List.map f)
  | 0, s => rfl
  | k + 1, s => by
    cases hterm : M.terminal s
    · have hterm' : M'.terminal (f s) = false := by rw [hM.terminal, hterm]
      simp only [RoundForm.restLawAux, hterm, hterm', Bool.false_eq_true, ↓reduceIte]
      rw [hM.stepLaw_eq hπ hν s, FinDist.bind_map', FinDist.map_bind']
      congr 1
      funext s'
      rw [hM.restLawAux_eq hπ hν k s', FinDist.map_map', FinDist.map_map']
      rfl
    · have hterm' : M'.terminal (f s) = true := by rw [hM.terminal, hterm]
      simp only [RoundForm.restLawAux, hterm, hterm', ↓reduceIte]
      rfl

/-- **the law of the trajectories is carried entry by entry**: `restLawAux_eq` at the rank of
the start state, which the relabelling keeps.

* `K`: the scalars
* `[One K]`, `[Mul K]`: a 1 and a product on the scalars
* `n`: the number of humans
* `St`, `St'`, `Ar`, `Ar'`, `Ah`, `Ah'`, `Γ`, `Γ'`: the states, the robot's actions, the humans'
  actions and the goal labels of the two models
* `f`, `ar`, `ah`, `γ`: the bijections of the states, of the robot's actions, of the humans'
  actions and of the goal labels
* `M`, `M'`: the two models
* `hM`: `M'` is `M` relabelled
* `πr`, `πr'`: the robot's policies
* `hπ`: `πr'` is `πr` with the actions renamed
* `ν`, `ν'`: the joint laws of the humans' joint action
* `hν`: `ν'` is `ν` with the actions renamed
* `s`: the start state

The result is `M'.restLaw πr' ν' (f s) = (M.restLaw πr ν s).map (List.map f)`. -/
theorem RoundModel.RelabelledAlong.restLaw_eq {K : Type} [One K] [Mul K] {f : St ≃ St'}
    {ar : Ar ≃ Ar'} {ah : Ah ≃ Ah'} {γ : Γ ≃ Γ'} {M : RoundModel n St Ar Ah Γ K}
    {M' : RoundModel n St' Ar' Ah' Γ' K} (hM : M.RelabelledAlong f ar ah γ M')
    {πr : St → FinDist K Ar} {πr' : St' → FinDist K Ar'} (hπ : ∀ s, πr' (f s) = (πr s).map ar)
    {ν : St → FinDist K (List Ah)} {ν' : St' → FinDist K (List Ah')}
    (hν : ∀ s, ν' (f s) = (ν s).map (List.map ah)) (s : St) :
    M'.restLaw πr' ν' (f s) = (M.restLaw πr ν s).map (List.map f) := by
  unfold RoundForm.restLaw
  rw [hM.rank]
  exact hM.restLawAux_eq hπ hν _ s

variable {K : Type} [Field K] [LinearOrder K]

/-! ### Verdicts at the levels T and L -/

/-- **the dependence on the sequence of present power carries invariance under relabelling
from level P to level T**: if present aggregate power is invariant under relabelling and
trajectory-specific power depends on the realised sequence of present aggregate power only
(T1a), trajectory-specific power is invariant under relabelling.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `P`: the present aggregate power object
* `T`: the trajectory-specific power object
* `𝒟`: the domain
* `hP`: `P` is invariant under relabelling on `𝒟`
* `hT`: (T1a) for `P`, `T` on `𝒟`

The result is `RoundAxiomRelabelT T 𝒟`. -/
theorem roundAxiomRelabelT_of_axiomT1a {P : RoundPPObject K} {T : RoundTPObject K}
    {𝒟 : RoundDomain K} (hP : RoundAxiomRelabelP P 𝒟) (hT : AxiomT1a P T 𝒟) :
    RoundAxiomRelabelT T 𝒟 := by
  intro n St St' Ar Ar' Ah Ah' Γ Γ' f ar ah γ M M' πr πr' hp who s rest hnd hne hplay
  refine hT (ppSeq P M πr who s rest) _ _
    ⟨n, St', Ar', Ah', Γ', M', πr', who, f s, rest.map f, hp.adm', hnd, hne,
      hp.model.isPlay s rest hplay, ?_, rfl⟩
    ⟨n, St, Ar, Ah, Γ, M, πr, who, s, rest, hp.adm, hnd, hne, hplay, rfl, rfl⟩
  unfold ppSeq
  rw [← List.map_cons, List.map_map]
  exact List.map_congr_left fun s' _ => hP f ar ah γ M M' πr πr' hp who s' hnd hne

/-- **the dependence on the law of trajectory-specific power carries invariance under
relabelling from level T to level L**: if trajectory-specific power is invariant under
relabelling and long-term power depends on the realised law of trajectory-specific power only
(L1a), long-term power is invariant under relabelling, on a domain inside the Round domain.
The law of the trajectories is carried entry by entry, and its trajectories of weight other
than 0 are plays, on which level T speaks.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
* `T`: the trajectory-specific power object
* `L`: the long-term power object
* `𝒟`: the domain
* `hsub`: `𝒟` lies inside the Round domain
* `hT`: `T` is invariant under relabelling on `𝒟`
* `hL`: (L1a) for `T`, `L` on `𝒟`

The result is `RoundAxiomRelabelL L 𝒟`. -/
theorem roundAxiomRelabelL_of_axiomL1a [IsStrictOrderedRing K] {T : RoundTPObject K}
    {L : RoundLPObject K} {𝒟 : RoundDomain K} (hsub : SubDomain 𝒟 (roundDomain K))
    (hT : RoundAxiomRelabelT T 𝒟) (hL : AxiomL1a T L 𝒟) : RoundAxiomRelabelL L 𝒟 := by
  intro n St St' Ar Ar' Ah Ah' Γ Γ' f ar ah γ M M' πr πr' hp who s hnd hne
  refine hL (valueLaw (M.restLaw πr M.joint s) fun rest => T.val M πr who s rest) _ _
    ⟨n, St', Ar', Ah', Γ', M', πr', who, f s, hp.adm', hnd, hne, ?_, rfl⟩
    ⟨n, St, Ar, Ah, Γ, M, πr, who, s, hp.adm, hnd, hne, rfl, rfl⟩
  have hWF : M.WF := hsub M hp.adm.1
  rw [hp.model.restLaw_eq hp.policy hp.model.joint s]
  unfold valueLaw
  rw [FinDist.map_map', FinDist.toFinsupp_map, FinDist.toFinsupp_map]
  refine Finsupp.mapDomain_congr fun rest hrest => ?_
  exact hT f ar ah γ M M' πr πr' hp who s rest hnd hne
    (RoundModel.restLawAux_isPlay hWF hp.adm.2 hWF.joint_joint _ s rest le_rfl
      (FinDist.charges_of_mem_support hrest))

/-- **all five levels are invariant under relabelling on the Round domain**, given the form of
the first theorem at level C and the dependence axiom of each level above it: (I1a), (P1a),
(T1a), (L1a).  The scalars are the real numbers, as in the form at level C.

* `C`, `I`, `P`, `T`, `L`: the objects of the five levels on the Round domain
* `𝒟`: the domain
* `hsub`: `𝒟` lies inside the Round domain
* `hC`: `C` has the form of the first theorem at level C on `𝒟`
* `hI`: (I1a) for `C`, `I` on `𝒟`
* `hP`: (P1a) for `I`, `P` on `𝒟`
* `hT`: (T1a) for `P`, `T` on `𝒟`
* `hL`: (L1a) for `T`, `L` on `𝒟`

The result is the conjunction of the five candidate axioms `RoundAxiomRelabelC C 𝒟`,
`RoundAxiomRelabelI I 𝒟`, `RoundAxiomRelabelP P 𝒟`, `RoundAxiomRelabelT T 𝒟` and
`RoundAxiomRelabelL L 𝒟`. -/
theorem roundAxiomRelabel_chain {C : RoundGACObject ℝ} {I : RoundIPObject ℝ}
    {P : RoundPPObject ℝ} {T : RoundTPObject ℝ} {L : RoundLPObject ℝ} {𝒟 : RoundDomain ℝ}
    (hsub : SubDomain 𝒟 (roundDomain ℝ)) (hC : GACForm C 𝒟) (hI : AxiomI1a C I 𝒟)
    (hP : AxiomP1a I P 𝒟) (hT : AxiomT1a P T 𝒟) (hL : AxiomL1a T L 𝒟) :
    RoundAxiomRelabelC C 𝒟 ∧ RoundAxiomRelabelI I 𝒟 ∧ RoundAxiomRelabelP P 𝒟 ∧
      RoundAxiomRelabelT T 𝒟 ∧ RoundAxiomRelabelL L 𝒟 := by
  have h1 : RoundAxiomRelabelC C 𝒟 := roundAxiomRelabelC_of_gacForm hsub hC
  have h2 : RoundAxiomRelabelI I 𝒟 := roundAxiomRelabelI_of_axiomI1a h1 hI
  have h3 : RoundAxiomRelabelP P 𝒟 := roundAxiomRelabelP_of_axiomP1a h2 hP
  have h4 : RoundAxiomRelabelT T 𝒟 := roundAxiomRelabelT_of_axiomT1a h3 hT
  exact ⟨h1, h2, h3, h4, roundAxiomRelabelL_of_axiomL1a hsub h4 hL⟩

end SafeAgents
