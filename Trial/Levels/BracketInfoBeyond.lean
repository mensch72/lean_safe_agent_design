import Trial.Levels.BracketInfo

/-!
# Information policies beyond state separation

`Trial/Levels/BracketInfo.lean` compares state-wise optima (`coarseGamma`, `coarseMu`) with
information-policy optima under the hypothesis `InfoSeparates`, which asks that the open group's
joint information determines the state.  Here the same comparison is stated under the condition
that actually enters the proof: a state policy that attains the state-wise optimum reads the
group's joint information.

* `EventGameForm.isLeast_coarseGamma_infoValues_iff`: the state-wise guaranteed likelihood is the
  least information-policy value exactly if some legal information policy attains it.
* `EventGameForm.isLeast_coarseGamma_infoValues_of_readsInfo`: a state policy that reads the
  group's information and attains the state-wise guarantee gives the same least value.  With
  `EventGameForm.InfoSeparates` every state policy reads the information, so this contains the
  earlier sufficient condition; it also covers groups that own no event.
* For the minimax likelihood, `isLeast_coarseMu_infoGroupMuCaps_of_readsInfo`: hiding the
  minimising group does not raise the cap if an optimal minimising state policy reads the group's
  information; `isLeast_coarseMu_infoOthersMuCaps_of_allReadInfo`: hiding the maximising group
  does not lower the cap if every state policy of the maximisers reads their information; and
  `isLeast_coarseMu_infoCaps_of_readsInfo_allReadInfo` combines the two.
* The predicate `EventGameForm.AllReadInfo` says every state policy reads a group's information;
  `InfoSeparates.allReadInfo` shows it follows from separation, and for a group without events it
  holds without separation.
-/

namespace SafeAgents

variable {S : GameSig} {X K D : Type}

/-! ## Information policies and the state-wise guarantee -/

section Gamma

variable [Semiring K] [LinearOrder K] [IsOrderedRing K] [WaitWF D]
  {G : EventGameForm S X K D} {σ : StatePolicy S X K}

/-- **Attainment characterisation for the guaranteed likelihood**: the state-wise value is the
least information-policy value exactly when some legal information policy attains it. -/
theorem EventGameForm.isLeast_coarseGamma_infoValues_iff
    (hG : G.WF) (hσ : σ.OnMenu G) {R : StepReading S X K} (hm : G.ReadsLE R R)
    (hR : G.StepsReadBelow R) (bad : X → Bool) (who : S.M → Bool) (x : X) :
    IsLeast (G.infoGammaValues σ bad who R x) (G.coarseGamma σ bad who R x) ↔
      ∃ τ : InfoPolicy S K, (σ.updateGroup who (G.liftInfo who τ)).IsPolicyAtDraws G ∧
        G.infoValue σ (fun x => if bad x then 1 else 0) who τ R x =
          G.coarseGamma σ bad who R x := by
  constructor
  · intro h
    obtain ⟨τ, hτ, hEq⟩ := h.1
    exact ⟨τ, hτ, hEq.symm⟩
  · rintro ⟨τ, hτ, hEq⟩
    refine ⟨⟨τ, hτ, hEq.symm⟩, ?_⟩
    exact G.coarseGamma_isLowerBound_infoValues hG hσ hm hR bad who x

/-- **A state policy that attains the state-wise guarantee and reads the group's information
gives an information policy with the same value**.  This is the sufficient condition used in
`isLeast_coarseGamma_infoValues`, with "every state policy reads the information" replaced by
"one optimal state policy does". -/
theorem EventGameForm.isLeast_coarseGamma_infoValues_of_readsInfo
    (hG : G.WF) (hσ : σ.OnMenu G) {R : StepReading S X K} (hm : G.ReadsLE R R)
    (hR : G.StepsReadBelow R) (bad : X → Bool) (who : S.M → Bool) (x : X)
    {ρ : StatePolicy S X K} (hρ : (σ.updateGroup who ρ).IsPolicyAtDraws G)
    (hread : ρ.ReadsInfo G who)
    (hopt : G.optValue (σ.updateGroup who ρ) (fun x => if bad x then 1 else 0)
        (fun _ => false) (fun _ => false) R x = G.coarseGamma σ bad who R x) :
    IsLeast (G.infoGammaValues σ bad who R x) (G.coarseGamma σ bad who R x) := by
  obtain ⟨τ, hτ⟩ := G.updateGroup_eq_liftInfo_of_readsInfo (σ := σ) hread
  refine (G.isLeast_coarseGamma_infoValues_iff hG hσ hm hR bad who x).2 ⟨τ, ?_, ?_⟩
  · rw [← hτ]
    exact hρ
  · unfold EventGameForm.infoValue
    rw [← hτ]
    exact hopt

/-- **A global optimal state policy that reads the group's information**.  In the one-source
setting such a policy exists state by state (`exists_infoValue_eq_coarseGamma_state`); if one
such policy reads the information, the state-wise guarantee is the least information-policy
value at every state. -/
theorem EventGameForm.isLeast_coarseGamma_infoValues_of_optimal_readsInfo
    (hG : G.WF) (hσ : σ.OnMenu G) {R : StepReading S X K} (hm : G.ReadsLE R R)
    (hR : G.StepsReadBelow R) (bad : X → Bool) (who : S.M → Bool) (x : X)
    (h : ∃ ρ : StatePolicy S X K, (σ.updateGroup who ρ).IsPolicyAtDraws G ∧
      ρ.ReadsInfo G who ∧
      ∀ y, G.optValue (σ.updateGroup who ρ) (fun y => if bad y then 1 else 0)
        (fun _ => false) (fun _ => false) R y = G.coarseGamma σ bad who R y) :
    IsLeast (G.infoGammaValues σ bad who R x) (G.coarseGamma σ bad who R x) := by
  obtain ⟨ρ, hρ, hread, hopt⟩ := h
  exact G.isLeast_coarseGamma_infoValues_of_readsInfo hG hσ hm hR bad who x hρ hread (hopt x)

end Gamma

/-! ## Which groups read their information -/

/-- **Every state policy reads the group's information.**  This is implied by `InfoSeparates`
(`InfoSeparates.allReadInfo`); for a group that owns no event it holds even when the information
does not separate states, because `ReadsInfo` is vacuous there. -/
def EventGameForm.AllReadInfo (G : EventGameForm S X K D) (grp : S.M → Bool) : Prop :=
  ∀ σ : StatePolicy S X K, σ.ReadsInfo G grp

/-- Separation of states by the group's information implies that every state policy reads the
group's information. -/
theorem EventGameForm.InfoSeparates.allReadInfo {G : EventGameForm S X K D} {grp : S.M → Bool}
    (h : G.InfoSeparates grp) : G.AllReadInfo grp :=
  fun σ => G.readsInfo_of_infoSeparates h σ

/-! ## Information policies and the minimax cap -/

section Mu

variable [Semiring K] [LinearOrder K] [IsOrderedRing K] [WaitWF D]
  {G : EventGameForm S X K D} {σ : StatePolicy S X K}

/-- **An optimal minimising state policy exists** for the state-wise cap: some legal state policy
of the group holds the cap `coarseMu` against every legal state policy of the others. -/
theorem EventGameForm.exists_isMuCap_coarseMu
    (hG : G.WF) (hone : G.OneSource) (hσ : σ.IsPolicyAtDraws G) {R : StepReading S X K}
    (hm : G.ReadsLE R R) (hR : G.StepsReadBelow R) (bad : X → Bool)
    (group others : S.M → Bool) (x : X) :
    ∃ α : StatePolicy S X K, G.IsMuCap σ (fun x => if bad x then 1 else 0) group others R x α
      (G.coarseMu σ bad group others R x) := by
  obtain ⟨α, hα, hcap⟩ := (isLeast_coarseMu hG hone hσ hm hR bad group others x).1
  exact ⟨α, hα, hcap⟩

/-- **Hiding the minimising group does not raise the cap when an optimal minimising state policy
reads its information**.  Equivalently, `coarseMu` is then both a cap and a lower bound for the
caps of information policies of the minimising group against all state policies of the others. -/
theorem EventGameForm.isLeast_coarseMu_infoGroupMuCaps_of_readsInfo
    (hG : G.WF) (hone : G.OneSource) (hσ : σ.IsPolicyAtDraws G) {R : StepReading S X K}
    (hm : G.ReadsLE R R) (hR : G.StepsReadBelow R) (bad : X → Bool)
    (group others : S.M → Bool) (x : X) {α : StatePolicy S X K}
    (hcap : G.IsMuCap σ (fun x => if bad x then 1 else 0) group others R x α
      (G.coarseMu σ bad group others R x)) (hread : α.ReadsInfo G group) :
    IsLeast (G.infoGroupMuCaps σ bad group others R x) (G.coarseMu σ bad group others R x) := by
  obtain ⟨αi, hαi⟩ := G.updateGroup_eq_liftInfo_of_readsInfo (σ := σ) hread
  constructor
  · refine ⟨αi, ?_⟩
    refine ⟨?_, ?_⟩
    · rw [← hαi]
      exact hcap.1
    · intro τ hτ
      unfold EventGameForm.muValue
      rw [← hαi]
      exact hcap.2 τ (by rwa [← hαi] at hτ)
  · rintro c ⟨αi, hcapc⟩
    refine (isLeast_coarseMu hG hone hσ hm hR bad group others x).2 ?_
    refine ⟨G.liftInfo group αi, hcapc.1, ?_⟩
    intro τ hτ
    exact hcapc.2 τ hτ

/-- **Hiding the maximising group does not lower the cap when every state policy of the
maximisers reads their information**.  Together with `coarseMu_mem_infoOthersMuCaps` this makes
`coarseMu` the least cap over information policies of the maximisers and state policies of the
minimisers. -/
theorem EventGameForm.isLeast_coarseMu_infoOthersMuCaps_of_allReadInfo
    (hG : G.WF) (hone : G.OneSource) (hσ : σ.IsPolicyAtDraws G) {R : StepReading S X K}
    (hm : G.ReadsLE R R) (hR : G.StepsReadBelow R) (bad : X → Bool)
    (group others : S.M → Bool) (x : X) (hread : G.AllReadInfo others) :
    IsLeast (G.infoOthersMuCaps σ bad group others R x) (G.coarseMu σ bad group others R x) := by
  constructor
  · exact G.coarseMu_mem_infoOthersMuCaps hG hone hσ hm hR bad group others x
  · rintro c ⟨α, hcap⟩
    refine (isLeast_coarseMu hG hone hσ hm hR bad group others x).2 ?_
    refine ⟨α, hcap.1, ?_⟩
    intro τ hτ
    obtain ⟨τi, hτi⟩ := (StatePolicy.readsInfo_iff G others τ).1 (hread τ)
    have heq : ((σ.updateGroup group α).updateGroup others τ)
        = ((σ.updateGroup group α).updateGroup others (G.liftInfo others τi)) := by
      funext e
      by_cases ho : others (S.owner e) = true
      · simp only [StatePolicy.updateGroup, ho, ↓reduceIte]
        exact hτi e ho
      · simp only [StatePolicy.updateGroup, ho, Bool.false_eq_true, ↓reduceIte]
    have hτ' : ((σ.updateGroup group α).updateGroup others
        (G.liftInfo others τi)).IsPolicyAtDraws G := by
      rwa [heq] at hτ
    rw [heq]
    exact hcap.2 τi hτ'

/-- **Both sides use information policies**: the least information-policy cap is the state-wise
cap when an optimal minimising state policy reads the minimising group's information and every
state policy of the maximisers reads theirs. -/
theorem EventGameForm.isLeast_coarseMu_infoCaps_of_readsInfo_allReadInfo
    (hG : G.WF) (hone : G.OneSource) (hσ : σ.IsPolicyAtDraws G) {R : StepReading S X K}
    (hm : G.ReadsLE R R) (hR : G.StepsReadBelow R) (bad : X → Bool)
    (group others : S.M → Bool) (x : X) {α : StatePolicy S X K}
    (hcap : G.IsMuCap σ (fun x => if bad x then 1 else 0) group others R x α
      (G.coarseMu σ bad group others R x)) (hread : α.ReadsInfo G group)
    (hreadOthers : G.AllReadInfo others) :
    IsLeast (G.infoMuCaps σ bad group others R x) (G.coarseMu σ bad group others R x) := by
  obtain ⟨αi, hαi⟩ := G.updateGroup_eq_liftInfo_of_readsInfo (σ := σ) hread
  constructor
  · refine ⟨αi, ?_, ?_⟩
    · rw [← hαi]
      exact hcap.1
    · intro τi hτ
      unfold EventGameForm.muValue
      rw [← hαi]
      exact hcap.2 _ (by rwa [← hαi] at hτ)
  · rintro c ⟨αi, hcapc⟩
    refine (isLeast_coarseMu hG hone hσ hm hR bad group others x).2 ?_
    refine ⟨G.liftInfo group αi, hcapc.1, ?_⟩
    intro τ hτ
    obtain ⟨τi, hτi⟩ := (StatePolicy.readsInfo_iff G others τ).1 (hreadOthers τ)
    have heq : ((σ.updateGroup group (G.liftInfo group αi)).updateGroup others τ)
        = ((σ.updateGroup group (G.liftInfo group αi)).updateGroup others
            (G.liftInfo others τi)) := by
      funext e
      by_cases ho : others (S.owner e) = true
      · simp only [StatePolicy.updateGroup, ho, ↓reduceIte]
        exact hτi e ho
      · simp only [StatePolicy.updateGroup, ho, Bool.false_eq_true, ↓reduceIte]
    have hτ' : ((σ.updateGroup group (G.liftInfo group αi)).updateGroup others
        (G.liftInfo others τi)).IsPolicyAtDraws G := by
      rwa [heq] at hτ
    rw [heq]
    exact hcapc.2 τi hτ'

/-- Separation of the maximisers' states is enough for the previous theorem's condition on the
maximisers. -/
theorem EventGameForm.isLeast_coarseMu_infoOthersMuCaps_of_infoSeparates
    (hG : G.WF) (hone : G.OneSource) (hσ : σ.IsPolicyAtDraws G) {R : StepReading S X K}
    (hm : G.ReadsLE R R) (hR : G.StepsReadBelow R) (bad : X → Bool)
    (group others : S.M → Bool) (x : X) (hsep : G.InfoSeparates others) :
    IsLeast (G.infoOthersMuCaps σ bad group others R x) (G.coarseMu σ bad group others R x) :=
  G.isLeast_coarseMu_infoOthersMuCaps_of_allReadInfo hG hone hσ hm hR bad group others x
    hsep.allReadInfo

/-- Separation of the minimisers' states implies that the optimal minimising state policy of
`exists_isMuCap_coarseMu` reads the group's information, so hiding the minimisers does not change
the cap. -/
theorem EventGameForm.isLeast_coarseMu_infoGroupMuCaps_of_infoSeparates
    (hG : G.WF) (hone : G.OneSource) (hσ : σ.IsPolicyAtDraws G) {R : StepReading S X K}
    (hm : G.ReadsLE R R) (hR : G.StepsReadBelow R) (bad : X → Bool)
    (group others : S.M → Bool) (x : X) (hsep : G.InfoSeparates group) :
    IsLeast (G.infoGroupMuCaps σ bad group others R x) (G.coarseMu σ bad group others R x) := by
  obtain ⟨α, hcap⟩ := G.exists_isMuCap_coarseMu hG hone hσ hm hR bad group others x
  exact G.isLeast_coarseMu_infoGroupMuCaps_of_readsInfo hG hone hσ hm hR bad group others x
    hcap (G.readsInfo_of_infoSeparates hsep α)

/-- The full minimax equality under separation of the maximisers and an optimal minimising state
policy that reads the group's information. -/
theorem EventGameForm.isLeast_coarseMu_infoCaps_of_readsInfo_infoSeparatesOthers
    (hG : G.WF) (hone : G.OneSource) (hσ : σ.IsPolicyAtDraws G) {R : StepReading S X K}
    (hm : G.ReadsLE R R) (hR : G.StepsReadBelow R) (bad : X → Bool)
    (group others : S.M → Bool) (x : X) {α : StatePolicy S X K}
    (hcap : G.IsMuCap σ (fun x => if bad x then 1 else 0) group others R x α
      (G.coarseMu σ bad group others R x)) (hread : α.ReadsInfo G group)
    (hsep : G.InfoSeparates others) :
    IsLeast (G.infoMuCaps σ bad group others R x) (G.coarseMu σ bad group others R x) :=
  G.isLeast_coarseMu_infoCaps_of_readsInfo_allReadInfo hG hone hσ hm hR bad group others x
    hcap hread hsep.allReadInfo

end Mu

end SafeAgents
