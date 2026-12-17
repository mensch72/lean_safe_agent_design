import SafeAgents.Power.Axioms.P
import SafeAgents.Power.Axioms.Realise

/-!
# The law of the trajectories: equal step laws, the bystander, plays of positive probability

Steps W2 and W3 of `notes/phase-a-ptl-findings.md`, Section 7 (Section 2 of the note, "The
bystander" and "Plays of positive probability"):

* **Equal step laws** give equal laws of the trajectories (`RoundForm.restLawAux_congr`,
  `RoundForm.restLaw_congr`): two forms on the same states with the same terminal states, whose
  step laws agree (up to denotation) at every state that is not terminal, have the same laws of
  the trajectories from every state of the same rank in both.
* **The bystander** (`RoundModel.addHuman_restLaw`): adding a human whose actions the transition
  kernel does not read keeps the law of the trajectories under a joint law whose image on the old
  humans is the old one; under `KeepsOldBehaviour`, so are the laws under the conditioned joint
  laws of the old humans (`RoundModel.addHuman_restLaw_cond`) and under the joint law without a
  goal (`RoundModel.addHuman_restLaw_joint`).
* **Plays of positive probability** (`RoundModel.isPlay_of_restLaw_pos`): on the Round domain,
  a list of later states that the law of the trajectories charges under a policy on the menus
  and a joint law is a possible trajectory (`IsPlay`).
-/

namespace SafeAgents

/-! ### Equal step laws give equal laws of the trajectories (step W2) -/

namespace RoundForm

variable {K : Type} {n n' : ℕ} {St Ar Ah Ar' Ah' : Type}

/-- **equal step laws give equal laws of the trajectories, cut after any number of steps**: if
two forms on the same states have the same terminal states and their step laws agree (up to
denotation) at every state that is not terminal, then the laws of the following states, cut
after `k` steps, agree from every state.  The forms may differ in the number of humans and in
the actions.

* `K`: the scalars (implicit)
* `n`, `n'`: the numbers of humans of the two forms (implicit)
* `St`: the states, shared by the two forms (implicit)
* `Ar`, `Ah`: the robot's and the humans' actions of the first form (implicit)
* `Ar'`, `Ah'`: those of the second form (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `F`: the first form
* `F'`: the second form
* `πr`: the robot's policy in `F` (implicit)
* `ν`: the joint law of the humans in `F` (implicit)
* `πr'`: the robot's policy in `F'` (implicit)
* `ν'`: the joint law of the humans in `F'` (implicit)
* `hterm`: the two forms have the same terminal states
* `hstep`: at every state that is not terminal, the step laws of `F` under `πr`, `ν` and of
  `F'` under `πr'`, `ν'` have the same denotation
* `k`: the cut, the number of steps after which the laws are cut off
* `s`: the start state

The result is `(F.restLawAux πr ν k s).toFinsupp = (F'.restLawAux πr' ν' k s).toFinsupp`. -/
theorem restLawAux_congr [Semiring K] (F : RoundForm n St Ar Ah K)
    (F' : RoundForm n' St Ar' Ah' K) {πr : St → FinDist K Ar} {ν : St → FinDist K (List Ah)}
    {πr' : St → FinDist K Ar'} {ν' : St → FinDist K (List Ah')}
    (hterm : ∀ s, F.terminal s = F'.terminal s)
    (hstep : ∀ s, F.terminal s = false →
      (F.stepLaw πr ν s).toFinsupp = (F'.stepLaw πr' ν' s).toFinsupp) :
    ∀ k s, (F.restLawAux πr ν k s).toFinsupp = (F'.restLawAux πr' ν' k s).toFinsupp
  | 0, _ => rfl
  | k + 1, s => by
    cases hs : F.terminal s
    · have hs' : F'.terminal s = false := (hterm s).symm.trans hs
      simp only [restLawAux, hs, hs', Bool.false_eq_true, ↓reduceIte]
      rw [FinDist.toFinsupp_bind, FinDist.toFinsupp_bind, hstep s hs]
      congr 1
      funext s'
      rw [FinDist.toFinsupp_map, FinDist.toFinsupp_map, restLawAux_congr F F' hterm hstep k s']
    · have hs' : F'.terminal s = true := (hterm s).symm.trans hs
      simp only [restLawAux, hs, hs', ↓reduceIte]

/-- **equal step laws give equal laws of the trajectories** (`restLaw_congr`, step W2 of
`notes/phase-a-ptl-findings.md`): if two forms on the same states have the same terminal states
and their step laws agree (up to denotation) at every state that is not terminal, then the laws
of the trajectories from a state of the same rank in both agree.

* `K`: the scalars (implicit)
* `n`, `n'`: the numbers of humans of the two forms (implicit)
* `St`: the states, shared by the two forms (implicit)
* `Ar`, `Ah`: the robot's and the humans' actions of the first form (implicit)
* `Ar'`, `Ah'`: those of the second form (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `F`: the first form
* `F'`: the second form
* `πr`: the robot's policy in `F` (implicit)
* `ν`: the joint law of the humans in `F` (implicit)
* `πr'`: the robot's policy in `F'` (implicit)
* `ν'`: the joint law of the humans in `F'` (implicit)
* `hterm`: the two forms have the same terminal states
* `hstep`: at every state that is not terminal, the step laws of `F` under `πr`, `ν` and of
  `F'` under `πr'`, `ν'` have the same denotation
* `s`: the start state (implicit)
* `hrank`: `s` has the same rank in both forms

The result is `(F.restLaw πr ν s).toFinsupp = (F'.restLaw πr' ν' s).toFinsupp`. -/
theorem restLaw_congr [Semiring K] (F : RoundForm n St Ar Ah K)
    (F' : RoundForm n' St Ar' Ah' K) {πr : St → FinDist K Ar} {ν : St → FinDist K (List Ah)}
    {πr' : St → FinDist K Ar'} {ν' : St → FinDist K (List Ah')}
    (hterm : ∀ s, F.terminal s = F'.terminal s)
    (hstep : ∀ s, F.terminal s = false →
      (F.stepLaw πr ν s).toFinsupp = (F'.stepLaw πr' ν' s).toFinsupp)
    {s : St} (hrank : F.rank s = F'.rank s) :
    (F.restLaw πr ν s).toFinsupp = (F'.restLaw πr' ν' s).toFinsupp := by
  unfold restLaw
  rw [hrank]
  exact restLawAux_congr F F' hterm hstep _ s

end RoundForm

/-! ### The bystander (step W2) -/

namespace RoundModel

variable {K : Type} {n : ℕ} {St Ar Ah Γ : Type}

/-- **adding a bystander keeps the law of the trajectories** (`addHuman_restLaw`, step W2 of
`notes/phase-a-ptl-findings.md`): under a joint law `ν'` of the `n + 1` humans whose image on the
first `n` humans is `ν` at every state that is not terminal, the law of the trajectories of the
model with the added human (`addHuman`) is that of the old model under `ν`.  The terminal states
and the ranks are those of `M`, and the step laws agree (`addHuman_stepLaw`).

* `K`: the scalars (implicit)
* `n`: the number of humans of `M` (implicit)
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels of `M`
  (implicit)
* `Γ'`: the goal labels of the new human
* `[Semiring K]`: the arithmetic of the weights
* `M`: the model
* `menu`, `goals'`, `target'`, `cond'`, `joint'`: the data of `addHuman` (the new human's menu,
  goal labels and their targets, the new conditioned joint laws, the new joint law without a
  goal)
* `πr`: the robot's policy
* `ν'`: the joint law of the `n + 1` humans
* `ν`: the joint law of the first `n` humans
* `hν`: at every state that is not terminal, the image of `ν' s` under keeping the first `n`
  actions has the denotation of `ν s`
* `s`: the start state

The result is the equality of the denotations of the laws of the trajectories from `s` of
`M.addHuman menu goals' target' cond' joint'` under `πr`, `ν'` and of `M` under `πr`, `ν`. -/
theorem addHuman_restLaw {Γ' : Type} [Semiring K] (M : RoundModel n St Ar Ah Γ K)
    (menu : St → List Ah) (goals' : List Γ') (target' : Γ' → St → Bool)
    (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist K (List Ah))
    (joint' : St → FinDist K (List Ah)) (πr : St → FinDist K Ar)
    (ν' ν : St → FinDist K (List Ah))
    (hν : ∀ s, M.terminal s = false →
      ((ν' s).map (List.take n)).toFinsupp = (ν s).toFinsupp) (s : St) :
    ((M.addHuman menu goals' target' cond' joint').restLaw πr ν' s).toFinsupp
      = (M.restLaw πr ν s).toFinsupp :=
  RoundForm.restLaw_congr (M.addHuman menu goals' target' cond' joint').toRoundForm
    M.toRoundForm (fun _ => rfl)
    (fun s hs => addHuman_stepLaw M menu goals' target' cond' joint' πr ν' ν s (hν s hs)) rfl

/-- **adding a bystander keeps the laws of the trajectories of the old humans' goals**: under
`KeepsOldBehaviour`, the law of the trajectories of the model with the added human under the
conditioned joint law of an old human `h` and an old goal `g` (label `Sum.inl g`, human
`h.castSucc`) is that of the old model under `M.cond h g`.

* `K`: the scalars (implicit)
* `n`: the number of humans of `M` (implicit)
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels of `M`
  (implicit)
* `Γ'`: the goal labels of the new human
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `M`: the model
* `menu`, `goals'`, `target'`, `cond'`, `joint'`: the data of `addHuman`
* `hK`: the added human keeps the believed behaviour of the old humans (`KeepsOldBehaviour`)
* `πr`: the robot's policy
* `h`: the old human
* `g`: the old goal label (implicit)
* `hg`: `g` is a goal of `h` in `M`
* `s`: the start state

The result is the equality of the denotations of
`(M.addHuman …).restLaw πr (cond' h.castSucc (Sum.inl g)) s` and
`M.restLaw πr (M.cond h g) s`. -/
theorem addHuman_restLaw_cond {Γ' : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (M : RoundModel n St Ar Ah Γ K) (menu : St → List Ah) (goals' : List Γ')
    (target' : Γ' → St → Bool)
    (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist K (List Ah))
    (joint' : St → FinDist K (List Ah)) (hK : M.KeepsOldBehaviour goals' cond' joint')
    (πr : St → FinDist K Ar) (h : Fin n) {g : Γ} (hg : g ∈ M.goals h) (s : St) :
    ((M.addHuman menu goals' target' cond' joint').restLaw πr
        (cond' h.castSucc (Sum.inl g)) s).toFinsupp
      = (M.restLaw πr (M.cond h g) s).toFinsupp :=
  addHuman_restLaw M menu goals' target' cond' joint' πr _ _ (fun s _ => hK.2.1 h g hg s) s

/-- **adding a bystander keeps the law of the trajectories without a goal**: under
`KeepsOldBehaviour`, the law of the trajectories of the model with the added human under its
joint law without a goal is that of the old model under `M.joint`.

* `K`: the scalars (implicit)
* `n`: the number of humans of `M` (implicit)
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels of `M`
  (implicit)
* `Γ'`: the goal labels of the new human
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `M`: the model
* `menu`, `goals'`, `target'`, `cond'`, `joint'`: the data of `addHuman`
* `hK`: the added human keeps the believed behaviour of the old humans (`KeepsOldBehaviour`)
* `πr`: the robot's policy
* `s`: the start state

The result is the equality of the denotations of `(M.addHuman …).restLaw πr joint' s` and
`M.restLaw πr M.joint s`. -/
theorem addHuman_restLaw_joint {Γ' : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (M : RoundModel n St Ar Ah Γ K) (menu : St → List Ah) (goals' : List Γ')
    (target' : Γ' → St → Bool)
    (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist K (List Ah))
    (joint' : St → FinDist K (List Ah)) (hK : M.KeepsOldBehaviour goals' cond' joint')
    (πr : St → FinDist K Ar) (s : St) :
    ((M.addHuman menu goals' target' cond' joint').restLaw πr joint' s).toFinsupp
      = (M.restLaw πr M.joint s).toFinsupp :=
  addHuman_restLaw M menu goals' target' cond' joint' πr _ _ (fun s _ => hK.1 s) s

end RoundModel

/-! ### Plays of positive probability (step W3) -/

namespace RoundModel

variable {K : Type} {n : ℕ} {St Ar Ah Γ : Type}
  [Semiring K] [PartialOrder K] [IsOrderedRing K] [Nontrivial K]
  {M : RoundModel n St Ar Ah Γ K} {π : St → FinDist K Ar} {ν : St → FinDist K (List Ah)}

/-- a list of later states charged by the law of the trajectories, cut after at least the rank,
is a possible trajectory, for a policy on the menus and a joint law.

* `K`: the scalars (implicit)
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels of the model (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered semiring
* `[Nontrivial K]`: `0 ≠ 1` in `K`
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `ν`: the joint law of the humans' joint action at each state (implicit)
* `hM`: `M` satisfies the laws of the Round domain (`WF`)
* `hπ`: `π` is a policy on the robot's menus
* `hν`: `ν` is a joint law (`IsJoint`)
* `k`: the cut
* `s`: the start state
* `rest`: the list of later states; the unnamed hypotheses after it are `M.rank s ≤ k` and that
  `M.restLawAux π ν k s` charges `rest`

The result is `M.IsPlay s rest`. -/
theorem restLawAux_isPlay (hM : M.WF) (hπ : IsPolicy M.robotMenu π)
    (hν : M.toRoundForm.IsJoint ν) :
    ∀ k s rest, M.rank s ≤ k → (M.restLawAux π ν k s).Charges rest → M.IsPlay s rest
  | 0, s, rest, hk, hc => by
    cases hs : M.terminal s
    · exact absurd (trajRank_pos hM hπ hν hs) (by omega)
    · rw [RoundForm.restLawAux_terminal _ _ _ _ hs] at hc
      rw [FinDist.Charges.of_pure hc]
      exact hs
  | k + 1, s, rest, hk, hc => by
    cases hs : M.terminal s
    · simp only [RoundForm.restLawAux, hs, Bool.false_eq_true, ↓reduceIte] at hc
      obtain ⟨y, hy, hc⟩ := FinDist.Charges.of_bind hc
      obtain ⟨rest', hrest', rfl⟩ := FinDist.charges_map_iff.1 hc
      obtain ⟨ar, har, hy₁⟩ := FinDist.Charges.of_bind hy
      obtain ⟨as, has, hy₂⟩ := FinDist.Charges.of_bind hy₁
      have hr := stepLaw_rank_lt hM hπ hν hs hy
      exact ⟨hs, ⟨ar, (hπ s).1 ar har, as, (hν s hs).2 as has, hy₂⟩,
        restLawAux_isPlay hM hπ hν k y rest' (by omega) hrest'⟩
    · rw [RoundForm.restLawAux_terminal _ _ _ _ hs] at hc
      rw [FinDist.Charges.of_pure hc]
      exact hs

/-- **a list of later states of positive probability is a possible trajectory**
(`isPlay_of_restLaw_pos`, step W3 of `notes/phase-a-ptl-findings.md`): on the Round domain,
under a policy on the robot's menus and a joint law of the humans, every list `rest` to which
the law of the trajectories from `s` gives a positive weight is a play from `s` (`IsPlay`).  By
induction on the cut (`restLawAux_isPlay`): a charged `s' :: rest'` comes from a next state
charged by the step law, so from a robot action of the menu, a joint action and a transition
that charges `s'`, and `s'` has a lower rank.

* `K`: the scalars (implicit)
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels of the model (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the weights form an ordered semiring
* `[Nontrivial K]`: `0 ≠ 1` in `K`
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `ν`: the joint law of the humans' joint action at each state (implicit)
* `hM`: `M` satisfies the laws of the Round domain (`WF`)
* `hπ`: `π` is a policy on the robot's menus
* `hν`: `ν` is a joint law (`IsJoint`); for `M.joint` it is `hM.joint_joint`
* `s`: the start state (implicit)
* `rest`: the list of later states (implicit)
* `hpos`: the law of the trajectories `M.restLaw π ν s` gives `rest` a positive weight (as a
  finite measure, `toFinsupp`)

The result is `M.IsPlay s rest`. -/
theorem isPlay_of_restLaw_pos (hM : M.WF) (hπ : IsPolicy M.robotMenu π)
    (hν : M.toRoundForm.IsJoint ν) {s : St} {rest : List St}
    (hpos : 0 < (M.restLaw π ν s).toFinsupp rest) : M.IsPlay s rest :=
  restLawAux_isPlay hM hπ hν _ s rest le_rfl
    (FinDist.charges_of_mem_support (Finsupp.mem_support_iff.2 hpos.ne'))

end RoundModel

end SafeAgents
