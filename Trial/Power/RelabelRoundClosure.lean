import Trial.Power.RelabelRound

/-!
# Trial: relabelling on the Round domain, closure of the relation (plan task 3.3)

The relation `RoundModel.RelabelledAlong` of `Trial/Power/RelabelRound.lean` is closed under
the identity, the inverse and composition of the bijections; so "is a relabelling of" is an
equivalence relation on the models of the Round domain.  The same for the relabelled pairs of
admissible situations (`RoundRelabelPair`).

* `RoundModel.RelabelledAlong.refl`, `.symm`, `.comp` (composition; the name `trans` is the
  field of the relation for the transition law).
* `RoundRelabelPair.refl`, `.symm`, `.trans`.
* `RoundModel.RelabelledAlong.step`: a step of a play (actions of the menus and a state that
  the transition law charges) is carried to a step of the relabelled model.

With `symm`, each candidate axiom of invariance reads in both directions, and a notion that is
carried forwards along every relabelling is carried backwards too.
-/

namespace SafeAgents

variable {n : ℕ} {St St' St'' Ar Ar' Ar'' Ah Ah' Ah'' Γ Γ' Γ'' : Type}

/-- the image of a finite law under the identity is the law

* `K`, `α`: the scalars, the points (implicit)
* `d`: a law -/
private theorem fdMap_id {K α : Type} (d : FinDist K α) : d.map id = d := by
  cases d
  simp [FinDist.map]

/-- renaming the points of a finite law along a bijection and back gives the law

* `K`, `α`, `β`: the scalars, the points, the points of the second kind (implicit)
* `e`: a bijection
* `d`: a law -/
private theorem fdMap_symm_map {K α β : Type} (e : α ≃ β) (d : FinDist K α) :
    (d.map e).map e.symm = d := by
  rw [FinDist.map_map', Equiv.symm_comp_self, fdMap_id]

/-- renaming the entries of the lists of a finite law along a bijection and back gives the
law

* `K`, `α`, `β`: the scalars, the points, the points of the second kind (implicit)
* `e`: a bijection
* `d`: a law on lists -/
private theorem fdMap_listSymm_map {K α β : Type} (e : α ≃ β) (d : FinDist K (List α)) :
    (d.map (List.map e)).map (List.map e.symm) = d := by
  rw [FinDist.map_map', List.map_comp_map, Equiv.symm_comp_self, List.map_id_fun, fdMap_id]

/-! ### The relation is an equivalence -/

/-- **every model is a relabelling of itself**, along the identities.

* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal
  labels
* `K`: the scalars
* `M`: the model

The result is `M.RelabelledAlong` along the four identities, to `M`. -/
theorem RoundModel.RelabelledAlong.refl {K : Type} (M : RoundModel n St Ar Ah Γ K) :
    M.RelabelledAlong (Equiv.refl St) (Equiv.refl Ar) (Equiv.refl Ah) (Equiv.refl Γ) M where
  terminal _ := rfl
  robotMenu s := by simp
  humanMenu h s := by simp
  trans s a as := by simp [fdMap_id]
  rank _ := rfl
  goals h := by simp
  target _ _ := rfl
  cond h g s := by simp [fdMap_id]
  joint s := by simp [fdMap_id]
  weight := by simp [fdMap_id]

/-- **the inverse of a relabelling is a relabelling**: if `M'` is `M` relabelled along the
bijections, `M` is `M'` relabelled along their inverses.

* `n`: the number of humans
* `St`, `St'`, `Ar`, `Ar'`, `Ah`, `Ah'`, `Γ`, `Γ'`: the states, the robot's actions, the humans'
  actions and the goal labels of the two models
* `K`: the scalars
* `f`, `ar`, `ah`, `γ`: the bijections of the states, of the robot's actions, of the humans'
  actions and of the goal labels
* `M`, `M'`: the two models
* `hM`: `M'` is `M` relabelled

The result is `M'.RelabelledAlong f.symm ar.symm ah.symm γ.symm M`. -/
theorem RoundModel.RelabelledAlong.symm {K : Type} {f : St ≃ St'} {ar : Ar ≃ Ar'}
    {ah : Ah ≃ Ah'} {γ : Γ ≃ Γ'} {M : RoundModel n St Ar Ah Γ K}
    {M' : RoundModel n St' Ar' Ah' Γ' K} (hM : M.RelabelledAlong f ar ah γ M') :
    M'.RelabelledAlong f.symm ar.symm ah.symm γ.symm M where
  terminal s' := by
    have h := hM.terminal (f.symm s')
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  robotMenu s' := by
    have h := hM.robotMenu (f.symm s')
    rw [Equiv.apply_symm_apply] at h
    rw [h, List.map_map, Equiv.symm_comp_self, List.map_id]
  humanMenu h s' := by
    have h' := hM.humanMenu h (f.symm s')
    rw [Equiv.apply_symm_apply] at h'
    rw [h', List.map_map, Equiv.symm_comp_self, List.map_id]
  trans s' a' as' := by
    have h := hM.trans (f.symm s') (ar.symm a') (as'.map ah.symm)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, List.map_map, Equiv.self_comp_symm,
      List.map_id] at h
    rw [h, fdMap_symm_map]
  rank s' := by
    have h := hM.rank (f.symm s')
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  goals h := by
    rw [hM.goals h, List.map_map, Equiv.symm_comp_self, List.map_id]
  target g' s' := by
    have h := hM.target (γ.symm g') (f.symm s')
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h.symm
  cond h g' s' := by
    have h' := hM.cond h (γ.symm g') (f.symm s')
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
    rw [h', fdMap_listSymm_map]
  joint s' := by
    have h := hM.joint (f.symm s')
    rw [Equiv.apply_symm_apply] at h
    rw [h, fdMap_listSymm_map]
  weight := by rw [hM.weight, fdMap_symm_map]

/-- **relabellings compose**: a relabelling of a relabelling of `M` is a relabelling of `M`,
along the composites of the bijections.

* `n`: the number of humans
* `St`, `St'`, `St''`, `Ar`, `Ar'`, `Ar''`, `Ah`, `Ah'`, `Ah''`, `Γ`, `Γ'`, `Γ''`: the states,
  the robot's actions, the humans' actions and the goal labels of the three models
* `K`: the scalars
* `f`, `ar`, `ah`, `γ`: the bijections from the first model to the second
* `f'`, `ar'`, `ah'`, `γ'`: the bijections from the second model to the third
* `M`, `M'`, `M''`: the three models
* `hM`: `M'` is `M` relabelled
* `hM'`: `M''` is `M'` relabelled

The result is `M.RelabelledAlong (f.trans f') (ar.trans ar') (ah.trans ah') (γ.trans γ') M''`. -/
theorem RoundModel.RelabelledAlong.comp {K : Type} {f : St ≃ St'} {ar : Ar ≃ Ar'}
    {ah : Ah ≃ Ah'} {γ : Γ ≃ Γ'} {f' : St' ≃ St''} {ar' : Ar' ≃ Ar''} {ah' : Ah' ≃ Ah''}
    {γ' : Γ' ≃ Γ''} {M : RoundModel n St Ar Ah Γ K} {M' : RoundModel n St' Ar' Ah' Γ' K}
    {M'' : RoundModel n St'' Ar'' Ah'' Γ'' K} (hM : M.RelabelledAlong f ar ah γ M')
    (hM' : M'.RelabelledAlong f' ar' ah' γ' M'') :
    M.RelabelledAlong (f.trans f') (ar.trans ar') (ah.trans ah') (γ.trans γ') M'' where
  terminal s := by
    show M''.terminal (f' (f s)) = M.terminal s
    rw [hM'.terminal, hM.terminal]
  robotMenu s := by
    show M''.robotMenu (f' (f s)) = (M.robotMenu s).map (ar' ∘ ar)
    rw [hM'.robotMenu, hM.robotMenu, List.map_map]
  humanMenu h s := by
    show M''.humanMenu h (f' (f s)) = (M.humanMenu h s).map (ah' ∘ ah)
    rw [hM'.humanMenu, hM.humanMenu, List.map_map]
  trans s a as := by
    show M''.trans (f' (f s)) (ar' (ar a)) (as.map (ah' ∘ ah)) = (M.trans s a as).map (f' ∘ f)
    rw [← List.map_map, hM'.trans, hM.trans, FinDist.map_map']
  rank s := by
    show M''.rank (f' (f s)) = M.rank s
    rw [hM'.rank, hM.rank]
  goals h := by
    show M''.goals h = (M.goals h).map (γ' ∘ γ)
    rw [hM'.goals, hM.goals, List.map_map]
  target g s := by
    show M''.target (γ' (γ g)) (f' (f s)) = M.target g s
    rw [hM'.target, hM.target]
  cond h g s := by
    show M''.cond h (γ' (γ g)) (f' (f s)) = (M.cond h g s).map (List.map (ah' ∘ ah))
    rw [hM'.cond, hM.cond, FinDist.map_map', List.map_comp_map]
  joint s := by
    show M''.joint (f' (f s)) = (M.joint s).map (List.map (ah' ∘ ah))
    rw [hM'.joint, hM.joint, FinDist.map_map', List.map_comp_map]
  weight := by
    show M''.weight = M.weight.map (f' ∘ f)
    rw [hM'.weight, hM.weight, FinDist.map_map']

/-! ### A step of a play is carried -/

/-- **a step of a play is carried**: if some action of the robot's menu and some joint action
of the humans at `s` lead to `c` with a weight other than 0, the same holds in the relabelled
model at the image of `s`, for the image of `c`.

* `n`: the number of humans
* `St`, `St'`, `Ar`, `Ar'`, `Ah`, `Ah'`, `Γ`, `Γ'`: the states, the robot's actions, the humans'
  actions and the goal labels of the two models
* `K`, `[Zero K]`: the scalars, with a 0
* `f`, `ar`, `ah`, `γ`: the bijections of the states, of the robot's actions, of the humans'
  actions and of the goal labels
* `M`, `M'`: the two models
* `hM`: `M'` is `M` relabelled
* `s`, `c`: the state and its successor
* `h`: actions of the menus at `s` under which the transition law charges `c`

The result is such actions of the menus of `M'` at `f s` under which its transition law
charges `f c`. -/
theorem RoundModel.RelabelledAlong.step {K : Type} [Zero K] {f : St ≃ St'} {ar : Ar ≃ Ar'}
    {ah : Ah ≃ Ah'} {γ : Γ ≃ Γ'} {M : RoundModel n St Ar Ah Γ K}
    {M' : RoundModel n St' Ar' Ah' Γ' K} (hM : M.RelabelledAlong f ar ah γ M') {s c : St}
    (h : ∃ a ∈ M.robotMenu s, ∃ as, M.JointAction s as ∧ (M.trans s a as).Charges c) :
    ∃ a' ∈ M'.robotMenu (f s), ∃ as', M'.JointAction (f s) as' ∧
      (M'.trans (f s) a' as').Charges (f c) := by
  obtain ⟨a, ha, as, has, hc⟩ := h
  refine ⟨ar a, ?_, as.map ah, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hM.robotMenu]
    exact List.mem_map_of_mem ha
  · rw [List.length_map]
    exact has.1
  · rw [List.length_map]
    exact has.2.1
  · intro h b hb
    rw [List.getElem?_map] at hb
    obtain ⟨a₀, ha₀, rfl⟩ := Option.map_eq_some_iff.1 hb
    rw [hM.humanMenu]
    exact List.mem_map_of_mem (has.2.2 h a₀ ha₀)
  · rw [hM.trans]
    exact FinDist.charges_map_iff.2 ⟨c, hc, rfl⟩

/-! ### Relabelled pairs of admissible situations -/

variable {K : Type} [Field K] [LinearOrder K]

/-- **an admissible situation is a relabelling of itself**, along the identities.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal
  labels
* `𝒟`: the domain
* `M`: the model
* `πr`: the robot's policy
* `hA`: the situation `(M, πr)` is admissible in `𝒟`

The result is the relabelled pair of `(M, πr)` with itself, along the four identities. -/
theorem RoundRelabelPair.refl {𝒟 : RoundDomain K} {M : RoundModel n St Ar Ah Γ K}
    {πr : St → FinDist K Ar} (hA : Adm 𝒟 M πr) :
    RoundRelabelPair 𝒟 (Equiv.refl St) (Equiv.refl Ar) (Equiv.refl Ah) (Equiv.refl Γ) M M
      πr πr where
  model := RoundModel.RelabelledAlong.refl M
  policy s := by simp [fdMap_id]
  adm := hA
  adm' := hA

/-- **the inverse of a relabelled pair is a relabelled pair**, along the inverse bijections.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `n`: the number of humans
* `St`, `St'`, `Ar`, `Ar'`, `Ah`, `Ah'`, `Γ`, `Γ'`: the states, the robot's actions, the humans'
  actions and the goal labels of the two models
* `𝒟`: the domain
* `f`, `ar`, `ah`, `γ`: the bijections
* `M`, `M'`: the two models
* `πr`, `πr'`: the robot's policies
* `hp`: `(M', πr')` is `(M, πr)` relabelled, both admissible in `𝒟`

The result is `RoundRelabelPair 𝒟 f.symm ar.symm ah.symm γ.symm M' M πr' πr`. -/
theorem RoundRelabelPair.symm {𝒟 : RoundDomain K} {f : St ≃ St'} {ar : Ar ≃ Ar'}
    {ah : Ah ≃ Ah'} {γ : Γ ≃ Γ'} {M : RoundModel n St Ar Ah Γ K}
    {M' : RoundModel n St' Ar' Ah' Γ' K} {πr : St → FinDist K Ar} {πr' : St' → FinDist K Ar'}
    (hp : RoundRelabelPair 𝒟 f ar ah γ M M' πr πr') :
    RoundRelabelPair 𝒟 f.symm ar.symm ah.symm γ.symm M' M πr' πr where
  model := hp.model.symm
  policy s' := by
    have h := hp.policy (f.symm s')
    rw [Equiv.apply_symm_apply] at h
    rw [h, fdMap_symm_map]
  adm := hp.adm'
  adm' := hp.adm

/-- **relabelled pairs compose**, along the composites of the bijections.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `n`: the number of humans
* `St`, `St'`, `St''`, `Ar`, `Ar'`, `Ar''`, `Ah`, `Ah'`, `Ah''`, `Γ`, `Γ'`, `Γ''`: the states,
  the robot's actions, the humans' actions and the goal labels of the three models
* `𝒟`: the domain
* `f`, `ar`, `ah`, `γ`: the bijections from the first situation to the second
* `f'`, `ar'`, `ah'`, `γ'`: the bijections from the second situation to the third
* `M`, `M'`, `M''`: the three models
* `πr`, `πr'`, `πr''`: the robot's policies
* `hp`: `(M', πr')` is `(M, πr)` relabelled, both admissible in `𝒟`
* `hp'`: `(M'', πr'')` is `(M', πr')` relabelled, both admissible in `𝒟`

The result is the relabelled pair of `(M, πr)` and `(M'', πr'')` along the composites. -/
theorem RoundRelabelPair.trans {𝒟 : RoundDomain K} {f : St ≃ St'} {ar : Ar ≃ Ar'}
    {ah : Ah ≃ Ah'} {γ : Γ ≃ Γ'} {f' : St' ≃ St''} {ar' : Ar' ≃ Ar''} {ah' : Ah' ≃ Ah''}
    {γ' : Γ' ≃ Γ''} {M : RoundModel n St Ar Ah Γ K} {M' : RoundModel n St' Ar' Ah' Γ' K}
    {M'' : RoundModel n St'' Ar'' Ah'' Γ'' K} {πr : St → FinDist K Ar}
    {πr' : St' → FinDist K Ar'} {πr'' : St'' → FinDist K Ar''}
    (hp : RoundRelabelPair 𝒟 f ar ah γ M M' πr πr')
    (hp' : RoundRelabelPair 𝒟 f' ar' ah' γ' M' M'' πr' πr'') :
    RoundRelabelPair 𝒟 (f.trans f') (ar.trans ar') (ah.trans ah') (γ.trans γ') M M''
      πr πr'' where
  model := hp.model.comp hp'.model
  policy s := by
    show πr'' (f' (f s)) = (πr s).map (ar' ∘ ar)
    rw [hp'.policy, hp.policy, FinDist.map_map']
  adm := hp.adm
  adm' := hp'.adm'

end SafeAgents
