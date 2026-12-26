import SafeAgents.Levels.HierarchyOptions
import Trial.Levels.HierarchyWeight

/-!
# The fine form with options is an admissible model (plan task 6.2, Stage 6)

Checks of the definitions of `SafeAgents/Levels/HierarchyOptions.lean`.

* `optionForm_wf`: the fine form with options is well-formed when the fine form is.
* `MacroSpec.behaviour_isPolicyAtDraws`: the behaviour that a policy over options induces is a
  policy of it.
* `MacroSpec.behaviour_eq_lift`: if every mover reads its own information only, in the
  refinements and in the choice of the option, and the movers whose policy depends on the option
  know which one runs, then the induced behaviour is a profile: every mover reads its own
  information only.
-/

namespace SafeAgents

section OptionWF

variable {S : GameSig} {X K D Xc C Bc O : Type} [DecidableEq C] [DecidableEq Bc] [DecidableEq O]

/-- a charged draw of the fine form with options where an option is to be chosen: the fine state is
not terminal, and the draw is the choice of an option at the state itself.

* `S`: the fine signature
* `X`: the fine states
* `K`: the scalars
* `D`: the laws of waiting times
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[DecidableEq C]`, `[DecidableEq Bc]`, `[DecidableEq O]`, `[NoWait D]`, `[One K]`: as in
  `optionForm`
* `[Zero K]`: weights are compared with 0
* `G`: the fine form
* `M`: the data of the elimination
* `knows`: the movers who know which option runs
* `x`: the fine state
* `p`: the draw
* `hp`: the pre-event law at `(x, none)` charges `p`

The result is `G.isTerminal x = false ∧ p = (none, (x, none))`. -/
theorem optionForm_pre_none_charges [Zero K] [One K] [NoWait D] (G : EventGameForm S X K D)
    (M : MacroSpec S X K Xc C Bc O) (knows : S.M → Bool) {x : X}
    {p : (optionSig S M.who Bc O M.opts).E × (X × Option (O × C))}
    (hp : ((G.optionForm M knows).pre (x, none)).Charges p) :
    G.isTerminal x = false ∧ p = (none, (x, none)) := by
  simp only [EventGameForm.optionForm] at hp
  split_ifs at hp with ht
  · obtain ⟨v, hv, -⟩ := hp
    simp [FinDist.zero] at hv
  · exact ⟨by simpa using ht, FinDist.Charges.of_pure hp⟩

/-- **the fine form with options is well-formed** when the fine form is, the menu of options is
not empty and has no repetitions, the deciding mover is a player and no wait is a well-formed law.

* `S`: the fine signature
* `X`: the fine states
* `K`: the scalars
* `D`: the laws of waiting times
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[DecidableEq C]`, `[DecidableEq Bc]`, `[DecidableEq O]`, `[NoWait D]`: as in `optionForm`
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the fine form
* `M`: the data of the elimination
* `knows`: the movers who know which option runs
* `hG`: `G` is well formed
* `hopts`: the menu of options is not empty and has no repetitions
* `hwho`: the deciding mover is a player
* `hnone`: no wait is a well-formed law

The result is `(G.optionForm M knows).WF`. -/
theorem optionForm_wf [Semiring K] [PartialOrder K] [IsOrderedRing K] [NoWait D] [WaitWF D]
    (G : EventGameForm S X K D) (M : MacroSpec S X K Xc C Bc O) (knows : S.M → Bool) (hG : G.WF)
    (hopts : M.opts ≠ [] ∧ M.opts.Nodup) (hwho : S.kind M.who = Kind.player)
    (hnone : WaitWF.WF (NoWait.noWait : D)) : (G.optionForm M knows).WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, G.optionForm_rankLaw M knows hG.rank_lt, ?_⟩
  · rintro ⟨x, r⟩
    cases r with
    | none =>
      show (if G.isTerminal x then (FinDist.zero : FinDist K (Option S.E × (X × Option (O × C))))
        else FinDist.pure (none, (x, none))).NonNeg
      split_ifs
      · intro p hp
        simp [FinDist.zero] at hp
      · exact (FinDist.isProb_pure _).1
    | some r => exact (hG.pre_nonneg x).map' _
  · rintro ⟨x, r⟩
    rw [EventGameForm.optionForm_isTerminal]
    cases r with
    | none =>
      by_cases ht : G.isTerminal x = true
      · exact .inl ht
      · refine .inr ?_
        show (if G.isTerminal x then (FinDist.zero : FinDist K (Option S.E × (X × Option (O × C))))
          else FinDist.pure (none, (x, none))).mass = 1
        rw [ite_eq_right ht]
        exact FinDist.mass_pure _
    | some r =>
      refine (hG.pre_mass x).imp id fun h => ?_
      rw [← h]
      simp [EventGameForm.optionForm, FinDist.mass, FinDist.map, Function.comp_def]
  · rintro ⟨x, r⟩ p hp
    cases r with
    | none =>
      rw [(optionForm_pre_none_charges G M knows hp).2]
      exact ⟨fun h => hopts.1 (List.map_eq_nil_iff.1 h), hopts.2.map Sum.inr_injective⟩
    | some r =>
      obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
      have h := hG.menu_ok x q hq
      exact ⟨fun h0 => h.1 (List.map_eq_nil_iff.1 h0), h.2.map Sum.inl_injective⟩
  · rintro ⟨x, r⟩ p hp hk
    cases r with
    | none =>
      rw [(optionForm_pre_none_charges G M knows hp).2] at hk
      cases hwho.symm.trans hk
    | some r =>
      obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
      exact (List.length_map _).trans (hG.chance_forced x q hq hk)
  · rintro ⟨x, r⟩ p hp a ha
    cases r with
    | none =>
      rw [(optionForm_pre_none_charges G M knows hp).2] at ha ⊢
      obtain ⟨o, -, rfl⟩ := List.mem_map.1 ha
      exact FinDist.isProb_pure _
    | some r =>
      obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact (hG.land_prob x q hq b hb).map _
  · intro m hm
    obtain ⟨x, o, -, -, rfl⟩ | ⟨m', r, hm', rfl⟩ := G.optionForm_isMove M knows m hm
    · exact hnone
    · exact hG.hold_wf m' hm'

/-- **the behaviour that a policy over options induces is a policy** of the fine form with options
(at the draws), when the refinements are policies of the fine form at its draws and the policy
over options is a probability on listed options at the coarse images of the states that are not
terminal.

* `S`: the fine signature
* `X`: the fine states
* `K`: the scalars
* `D`: the laws of waiting times
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[DecidableEq C]`, `[DecidableEq Bc]`, `[DecidableEq O]`, `[NoWait D]`: as in `optionForm`
* `[Semiring K]`, `[PartialOrder K]`: an ordered semiring
* `G`: the fine form
* `M`: the data of the elimination
* `knows`: the movers who know which option runs
* `σc`: the policy over options
* `hopt`: the refinement of every option is a policy at the draws of `G`
* `hσc`: `σc` charges listed options only
* `hprob`: `σc` is a probability at the image of every state that is not terminal

The result is `(M.behaviour σc).IsPolicyAtDraws (G.optionForm M knows)`. -/
theorem MacroSpec.behaviour_isPolicyAtDraws [Semiring K] [PartialOrder K] [NoWait D]
    (G : EventGameForm S X K D) (M : MacroSpec S X K Xc C Bc O) (knows : S.M → Bool)
    (σc : StatePolicy (macroSig S M.who Bc O M.opts) Xc K)
    (hopt : ∀ o, (M.refine o).IsPolicyAtDraws G)
    (hσc : ∀ xc o, (σc () xc).Charges o → o ∈ M.opts)
    (hprob : ∀ x, G.isTerminal x = false → (σc () (M.p x)).IsProb) :
    (M.behaviour σc).IsPolicyAtDraws (G.optionForm M knows) := by
  refine ⟨M.behaviour_onMenu G knows σc (fun o => (hopt o).onMenu) hσc, ?_⟩
  rintro ⟨x, r⟩ p hp hne
  cases r with
  | none =>
    obtain ⟨ht, rfl⟩ := optionForm_pre_none_charges G M knows hp
    exact (hprob x ht).map _
  | some r =>
    obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
    refine ((hopt r.1).prob x q hq fun h0 => hne ?_).map _
    exact List.map_eq_nil_iff.2 h0

/-- **the induced behaviour is available to the players**: if the choice of the option reads the
information of the deciding player at the coarse state (`σc` is the lift of a profile `πc` of the
macro form), every refinement is the lift of a profile `π o` of the fine form, and the movers who
do not know which option runs have the same policy `π₀` under every option, then the induced
behaviour is the lift of a profile of the fine form with options: every mover reads its own
information state only.

* `S`: the fine signature
* `X`: the fine states
* `K`: the scalars
* `D`: the laws of waiting times
* `Xc`, `C`, `Bc`, `O`: the coarse states, the cells that end an option, the coarse information
  states and the options
* `[DecidableEq C]`, `[DecidableEq Bc]`, `[DecidableEq O]`, `[NoWait D]`, `[One K]`: as in
  `optionForm`
* `G`: the fine form
* `M`: the data of the elimination
* `knows`: the movers who know which option runs
* `πc`: the policy over options, a law over options for each coarse information state
* `π`: the profile that refines each option
* `π₀`: the common policy of the movers who do not know the option
* `href`: the refinement of `o` is the lift of `π o`
* `hπ₀`: a mover who does not know the option has the policy `π₀` under every option

The result is the equation of the induced behaviour and the lift of an explicit profile. -/
theorem MacroSpec.behaviour_eq_lift [One K] [NoWait D] (G : EventGameForm S X K D)
    (M : MacroSpec S X K Xc C Bc O) (knows : S.M → Bool) (πc : Bc → FinDist K O)
    (π : O → Profile S K) (π₀ : Profile S K) (href : ∀ o, M.refine o = G.lift (π o))
    (hπ₀ : ∀ o e, knows (S.owner e) = false → π o e = π₀ e) :
    M.behaviour (fun _ xc => πc (M.infoC M.who xc))
      = (G.optionForm M knows).lift fun e b =>
          match (show Option S.E from e), (show (S.B × Option O) ⊕ Bc from b) with
          | none, .inr b => (πc b).map .inr
          | some e, .inl (b, some o) => (π o e b).map .inl
          | some e, .inl (b, none) => (π₀ e b).map .inl
          | _, _ => FinDist.zero := by
  funext e ⟨y, r⟩
  cases e with
  | none => cases r <;> rfl
  | some e =>
    cases r with
    | none => rfl
    | some r =>
      show (M.refine r.1 e y).map Sum.inl = _
      rw [href]
      by_cases hk : knows (S.owner e) = true
      · simp [EventGameForm.lift, EventGameForm.infoAt, EventGameForm.optionForm, optionSig, hk]
      · have hk' : knows (S.owner e) = false := by simpa using hk
        simp [EventGameForm.lift, EventGameForm.infoAt, EventGameForm.optionForm, optionSig, hk',
          hπ₀ r.1 e hk']

end OptionWF

end SafeAgents
