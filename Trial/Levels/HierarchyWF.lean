import Trial.Levels.HierarchyWeight

/-!
# A coarse model that is built from a fine one meets the laws of a model

`macroForm_wf` with its proof: the eliminated model is an event game form that meets every
clause of `EventGameForm.WF`, under the hypotheses of the statement (with `hlive`, without which
it fails: `LiveExample.not_wf`).  The statement stood in `SafeAgents/Levels/Hierarchy.lean` without
a proof; it is here unchanged (large-file rule).

* `elimKernelL_isProb`: the first-arrival law from a live state is a probability (the clause
  `land_prob`; induction on the fuel).
* `elimDurL_charges`: every charged entry of the joint first-arrival law carries a concatenation
  of laws of moves (the clause `hold_wf`; relational induction).
* `condHold_wf`: the conditional law of the waits is well formed.
* `macroForm_pre_charges`, `macroForm_wf`.
-/

namespace SafeAgents

section Stretch

variable {X Y K D : Type}

/-- **the first-arrival law from a live state is a probability**, on the list copy: the one-step
law is a probability at every live state, it charges only states of lower rank, and a charged
state that is not retained is live.  For the exit of an option the live states are the fine
states that are not terminal, and every terminal state is retained.  The induction is on the
fuel of the recursion, since an entry of weight 0 may name a state of any rank.

* `X`: the states
* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `rank`: the rank
* `k`: the one-step kernel given by data
* `keep`: the retained states
* `live`: the states from which the stretch goes on
* `hk`: the one-step law of a live state is a probability
* `hlow`: from a live state only states of lower rank are charged
* `hkeep`: a state charged from a live state and not retained is live
* `x`: the state
* `hx`: `x` is live

The result is `(elimKernelL rank k keep x).IsProb`. -/
theorem elimKernelL_isProb [Semiring K] [PartialOrder K] [IsOrderedRing K] (rank : X → ℕ)
    (k : FinKernel K X X) (keep : X → Bool) (live : X → Prop)
    (hk : ∀ x, live x → (k x).IsProb)
    (hlow : ∀ x y, live x → (k x).Charges y → rank y < rank x)
    (hkeep : ∀ x y, live x → (k x).Charges y → keep y = false → live y) (x : X) (hx : live x) :
    (elimKernelL rank k keep x).IsProb := by
  have key : ∀ n x, live x → rank x < n →
      (rankRec (elimStepL k keep) (fun _ => FinDist.zero) n x).IsProb := by
    intro n
    induction n with
    | zero => intro x _ h; exact absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro x hx hn
      show ((k x).bind fun y => if keep y then FinDist.pure y
        else rankRec (elimStepL k keep) (fun _ => FinDist.zero) n y).IsProb
      refine FinDist.IsProb.bind (hk x hx) fun p hp hne => ?_
      have hch : (k x).Charges p.1 := ⟨p.2, hp, hne⟩
      by_cases hp1 : keep p.1 = true
      · rw [ite_eq_left hp1]
        exact FinDist.isProb_pure _
      · rw [ite_eq_right hp1]
        exact ih p.1 (hkeep x p.1 hx hch (by simpa using hp1))
          (by have := hlow x p.1 hx hch; omega)
  exact key (rank x + 1) x hx (Nat.lt_succ_self _)

/-- **every charged entry of the joint first-arrival law carries a law with the property `P`**,
when the laws of the one-step entries have it and concatenation keeps it (relational induction;
no rank law).

* `X`: the states
* `K`: the scalars
* `D`: the laws of waiting times
* `[Semiring K]`, `[WaitSummary K D]`: the arithmetic, and the concatenation of laws
* `rank`: the rank
* `k1`: the one-step law of the landing state and the law of the move, given by data
* `keep`: the retained states
* `P`: the property of laws (for example well-formedness)
* `hk`: every charged one-step entry carries a law with `P`
* `hcat`: concatenation keeps `P`
* `x`: the state
* `q`: the pair (landing state, law)
* `hq`: `elimDurL rank k1 keep x` charges `q`

The result is `P q.2`. -/
theorem elimDurL_charges [Semiring K] [WaitSummary K D] (rank : X → ℕ)
    (k1 : FinKernel K X (X × D)) (keep : X → Bool) (P : D → Prop)
    (hk : ∀ x q, (k1 x).Charges q → P q.2)
    (hcat : ∀ a b, P a → P b → P (WaitSummary.cat (K := K) a b)) (x : X) (q : X × D)
    (hq : (elimDurL rank k1 keep x).Charges q) : P q.2 :=
  rankFix_rel (fun (l : FinDist K (X × D)) (_ : Unit) => ∀ q, l.Charges q → P q.2) rank
    (F' := fun _ _ => ()) (bot' := fun _ => ())
    (fun _ q hq => by
      obtain ⟨w, hw, -⟩ := hq
      simp [FinDist.zero] at hw)
    (fun y v _ hv q hq => by
      obtain ⟨q0, hq0, h2⟩ := FinDist.Charges.of_bind hq
      by_cases hk0 : keep q0.1 = true
      · rw [ite_eq_left hk0] at h2
        have := FinDist.Charges.of_pure h2
        subst this
        exact hk y _ hq0
      · rw [ite_eq_right hk0] at h2
        obtain ⟨r, hr, rfl⟩ := FinDist.charges_map_iff.1 h2
        exact hcat _ _ (hk y q0 hq0) (hv q0.1 r hr)) x q hq

/-- **the conditional law of the waits is well formed**: for a joint law of landing and waits
without negative weights whose charged entries carry well-formed laws, when no wait is well
formed and a mixture with probability weights of well-formed laws is well formed.  Where the
mass that lands at `y` is 0 the law is no wait; elsewhere the conditional weights are a
probability.

* `Y`: the landing states
* `K`: the scalars
* `D`: the laws of waiting times
* `[Field K]`, `[DecidableEq K]`: the division and the test of mass 0, as in `condHold`
* `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[DecidableEq Y]`: the filter of the entries at `y`
* `[NoWait D]`, `[WaitSummary K D]`: the law of no wait and the mixture
* `[WaitWF D]`: the well-formedness of laws
* `hnone`: no wait is a well-formed law
* `hmix`: a mixture with probability weights of well-formed laws is well formed
* `j`: the joint law of landing and waits
* `hj`: `j` has no negative weight
* `hwf`: every charged entry of `j` carries a well-formed law
* `y`: the landing state

The result is `WaitWF.WF (condHold j y)`. -/
theorem condHold_wf [Field K] [DecidableEq K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq Y] [NoWait D] [WaitSummary K D] [WaitWF D]
    (hnone : WaitWF.WF (NoWait.noWait : D))
    (hmix : ∀ d : FinDist K D, d.IsProb → (∀ a, d.Charges a → WaitWF.WF a) →
      WaitWF.WF (WaitSummary.mix d))
    (j : FinDist K (Y × D)) (hj : j.NonNeg) (hwf : ∀ q, j.Charges q → WaitWF.WF q.2) (y : Y) :
    WaitWF.WF (condHold j y) := by
  have hl : ((j.filter fun q => decide (q.1 = y)).map Prod.snd).NonNeg :=
    FinDist.NonNeg.map' (fun q hq => hj q (List.mem_filter.1 hq).1) _
  have hc : ∀ a, ((j.filter fun q => decide (q.1 = y)).map Prod.snd).Charges a →
      WaitWF.WF a := by
    intro a ha
    obtain ⟨q, ⟨w, hw, hne⟩, rfl⟩ := FinDist.charges_map_iff.1 ha
    exact hwf q ⟨w, (List.mem_filter.1 hw).1, hne⟩
  unfold condHold
  generalize (j.filter fun q => decide (q.1 = y)).map Prod.snd = l at hl hc ⊢
  simp only
  split_ifs with h0
  · exact hnone
  · have hm : 0 ≤ l.mass := List.sum_nonneg fun w hw => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
      exact hl p hp
    refine hmix _ ⟨?_, ?_⟩ fun a ha => hc a (FinDist.charges_reweight ha)
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := FinDist.mem_entries_reweight.1 hq
      exact mul_nonneg (hl p hp) (inv_nonneg.2 hm)
    · rw [FinDist.mass_eq_expect, FinDist.expect_reweight]
      simp only [smul_eq_mul]
      rw [FinDist.expect_const_mul, ← FinDist.mass_eq_expect, inv_mul_cancel₀ h0]

end Stretch

section MacroWF

variable {S : GameSig} {X K D Xc C Bc O : Type} [Field K] [LinearOrder K] [DecidableEq C]
  [DecidableEq Xc] [DecidableEq Bc] [DecidableEq O] [NoWait D] [WaitSummary K D] [WaitWF D]
  [DecidablePred (WaitWF.WF : D → Prop)]

omit [WaitWF D] [DecidablePred (WaitWF.WF : D → Prop)] in
/-- a charged draw of the macro form: the coarse state is not terminal and the draw is the
single event type at the state itself.

* `S`: the fine signature
* `X`, `Xc`: the fine and the coarse states
* `K`: the scalars
* `D`: the laws of waiting times
* `C`, `Bc`, `O`: the cells that end an option, the coarse information states and the options
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq C]`, `[DecidableEq Xc]`, `[DecidableEq Bc]`,
  `[DecidableEq O]`, `[NoWait D]`, `[WaitSummary K D]`: as in `macroForm`
* `G`: the fine form
* `M`: the data of the elimination
* `x`: the coarse state
* `p`: the draw
* `h`: the pre-event law of the macro form at `x` charges `p`

The result is `M.termC x = false ∧ p = ((), x)`. -/
theorem macroForm_pre_charges (G : EventGameForm S X K D) (M : MacroSpec S X K Xc C Bc O)
    {x : Xc} {p : (macroSig S M.who Bc O M.opts).E × Xc}
    (h : ((G.macroForm M).pre x).Charges p) : M.termC x = false ∧ p = ((), x) := by
  have h' : (if M.termC x then (FinDist.zero : FinDist K (Unit × Xc))
      else FinDist.pure ((), x)).Charges p := h
  by_cases ht : M.termC x = true
  · rw [ite_eq_left ht] at h'
    obtain ⟨w, hw, -⟩ := h'
    simp [FinDist.zero] at hw
  · rw [ite_eq_right ht] at h'
    exact ⟨by simpa using ht, FinDist.Charges.of_pure h'⟩

set_option linter.unusedSectionVars false in
/-- **the macro form is well-formed** (the general statement of the test of L7; it stood in
`SafeAgents/Levels/Hierarchy.lean` without a proof and is unchanged): the fine form is well-formed,
every refinement is a policy at its draws, every terminal fine state is retained, the cell
weights of the coarse states that are not terminal are probabilities that charge only fine
states that are not terminal, the menu of options is non-empty without repetitions, the deciding
mover is a player, the coarse rank falls along the images of the charged exits, and the laws of
waiting times are closed under concatenation and mixtures.  Without `hlive` the statement fails
(`LiveExample.not_wf`).

* `S`: the fine signature
* `X`: the fine states
* `K`: the scalars
* `D`: the laws of waiting times
* `Xc`: the coarse states
* `C`, `Bc`, `O`: the cells that end an option, the coarse information states and the options
* `[Field K]`: the field of scalars, as in `macroForm`
* `[LinearOrder K]`: the order of the weights
* `[DecidableEq C]`, `[DecidableEq Xc]`, `[DecidableEq Bc]`, `[DecidableEq O]`: as in `macroForm`
* `[NoWait D]`, `[WaitSummary K D]`: the law of no wait, and the concatenation and mixture
* `[WaitWF D]`, `[DecidablePred (WaitWF.WF : D → Prop)]`: the well-formedness of laws, decidable
  (the decidability is in the statement as it was given; the proof does not use it)
* `[IsStrictOrderedRing K]`: with `[LinearOrder K]`, an ordered field
* `G`: the fine form
* `M`: the data of the elimination
* `hG`: `G` is well formed
* `hσ`: every refinement of a listed option is a policy at the draws of `G`
* `hterm`: every terminal fine state ends an option (`M.term`)
* `hμ`: the cell weight of every coarse state that is not terminal is a probability
* `hlive`: those cell weights charge only fine states that are not terminal
* `hopts`: the menu of options is not empty and has no repetitions
* `hwho`: the deciding mover is a player
* `hrank`: the coarse rank falls along the images of the charged exits
* `hnone`: no wait is a well-formed law
* `hcat`: concatenation keeps well-formedness
* `hmix`: a mixture with probability weights of well-formed laws is well formed

The result is `(G.macroForm M).WF`. -/
theorem macroForm_wf [IsStrictOrderedRing K] (G : EventGameForm S X K D)
    (M : MacroSpec S X K Xc C Bc O) (hG : G.WF)
    (hσ : ∀ o ∈ M.opts, (M.refine o).IsPolicyAtDraws G)
    (hterm : ∀ x, G.isTerminal x = true → M.term x = true)
    (hμ : ∀ xc, M.termC xc = false → (M.μ xc).IsProb)
    (hlive : ∀ xc y, M.termC xc = false → (M.μ xc).Charges y → G.isTerminal y = false)
    (hopts : M.opts ≠ [] ∧ M.opts.Nodup) (hwho : S.kind M.who = Kind.player)
    (hrank : ∀ xc o y x', M.termC xc = false → o ∈ M.opts → (M.μ xc).Charges y →
      (exitKernelL G.rank (G.step (M.refine o)) M.cellOf M.term y).Charges x' →
      M.rankC (M.p x') < M.rankC xc)
    (hnone : WaitWF.WF (NoWait.noWait : D))
    (hcat : ∀ a b : D, WaitWF.WF a → WaitWF.WF b → WaitWF.WF (WaitSummary.cat (K := K) a b))
    (hmix : ∀ d : FinDist K D, d.IsProb → (∀ a, d.Charges a → WaitWF.WF a) →
      WaitWF.WF (WaitSummary.mix d)) :
    (G.macroForm M).WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    show (if M.termC x then (FinDist.zero : FinDist K (Unit × Xc))
      else FinDist.pure ((), x)).NonNeg
    split_ifs
    · intro p hp
      simp [FinDist.zero] at hp
    · exact (FinDist.isProb_pure _).1
  · intro x
    by_cases ht : M.termC x = true
    · left
      simp [EventGameForm.isTerminal, EventGameForm.macroForm, ht, FinDist.zero]
    · right
      show (if M.termC x then (FinDist.zero : FinDist K (Unit × Xc))
        else FinDist.pure ((), x)).mass = 1
      rw [ite_eq_right ht]
      exact FinDist.mass_pure _
  · intro x p _
    exact hopts
  · intro x p _ hk
    cases hwho.symm.trans hk
  · intro x p hp a ha
    obtain ⟨ht, rfl⟩ := macroForm_pre_charges G M hp
    show ((M.μ x).bind fun y =>
      (exitKernelL G.rank (G.step (M.refine a)) M.cellOf M.term y).map M.p).IsProb
    refine FinDist.IsProb.bind (hμ x ht) fun q hq hne => FinDist.IsProb.map ?_ _
    refine elimKernelL_isProb G.rank _ _ (fun z => G.isTerminal z = false)
      (fun z hz => G.step_isProb hG (hσ a ha) hz) ?_ ?_ q.1 (hlive x q.1 ht ⟨q.2, hq, hne⟩)
    · intro z y _ hy
      obtain ⟨m, hm, rfl⟩ := FinDist.charges_map_iff.1 hy
      obtain ⟨rfl, hmv, -⟩ := G.moveLaw_charges (hσ a ha).onMenu hm
      exact hG.rank_lt m hmv
    · intro z y _ _ hy
      by_contra hty
      have := hterm y (by simpa using hty)
      simp [exitKeep, this] at hy
  · rintro ⟨src, e, y, a, dst⟩ ⟨hpre, ha, hland⟩
    obtain ⟨ht, heq⟩ := macroForm_pre_charges G M hpre
    have hy : y = src := (Prod.mk.inj heq).2
    subst hy
    obtain ⟨y0, hy0, h2⟩ := FinDist.Charges.of_bind
      (show ((M.μ y).bind fun y0 => (exitKernelL G.rank (G.step (M.refine a)) M.cellOf M.term
        y0).map M.p).Charges dst from hland)
    obtain ⟨x', hx', rfl⟩ := FinDist.charges_map_iff.1 h2
    exact hrank y a y0 x' ht ha hy0 hx'
  · rintro ⟨src, e, y, a, dst⟩ ⟨hpre, ha, -⟩
    obtain ⟨ht, heq⟩ := macroForm_pre_charges G M hpre
    have hy : y = src := (Prod.mk.inj heq).2
    subst hy
    have hpol := hσ a ha
    refine condHold_wf hnone hmix _ ?_ ?_ dst
    · exact FinDist.NonNeg.bind' (hμ y ht).1 fun y0 =>
        (exitDurL_nonNeg _ _ (fun x => (G.moveLaw_isSubProb hG hpol x).1.map' _) _ _ y0).map' _
    · intro q hq
      obtain ⟨y0, -, h2⟩ := FinDist.Charges.of_bind hq
      obtain ⟨r, hr, rfl⟩ := FinDist.charges_map_iff.1 h2
      refine elimDurL_charges G.rank _ _ WaitWF.WF ?_ hcat y0 r hr
      intro x q0 hq0
      obtain ⟨m, hm, rfl⟩ := FinDist.charges_map_iff.1 hq0
      exact hG.hold_wf m (G.moveLaw_charges hpol.onMenu hm).2.1

end MacroWF

end SafeAgents
