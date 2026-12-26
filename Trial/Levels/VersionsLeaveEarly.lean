import SafeAgents.Analyst.MisspecLaws
import Trial.Levels.HierarchyOptionsMem

/-!
# Options that may be broken off early

An option is a way to behave until a cell of states is left.  In the library it runs to its end.
Another version lets the player who chooses the options break an option off at any state and go on
with another one.  This file shows what can be said about all such changes at once.

* `updValue_le_change`: a behaviour with a memory, where each landing writes the next memory.  **If
  at every state the memory is changed only to one with which the state is worth at least as much,
  no state loses value**.
* `optionValue_le_leaveEarly`: the same for options.  At each state the player may change to an
  option that is worth more there, or go on.
* `optionsValue_le_leaveEarly`: so the value of every policy over options is at most its value with
  such changes, at every state.

An example with a strict gain that no policy of the coarse model has is in
`VersionsLeaveEarlyEx.lean`.
-/

namespace SafeAgents

variable {S : GameSig} {X K D Mem : Type}

section Memory

variable [Field K]

/-- **The value of a behaviour with a memory** that each landing writes by a law: the linear value
of the form `EventGameForm.augmentLaw`, where moves have the weights, contributions and factors that
they have in the form without the memory.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Mem`: the contents of the memory
* `[Field K]`: the arithmetic of the scalars
* `G`: the event game form
* `upd`: the law of the next memory, from the memory, the kind of event, the state before, the
  action and the landing state
* `σ`: the behaviour, a policy that reads the state and the memory
* `w`: the weight of each move
* `cm`: what each move brings
* `κ`: the factor of each move
* `cont`: the value of a terminal state

Applied to a state with a memory (the unnamed argument) the result is a scalar. -/
noncomputable def EventGameForm.updValue (G : EventGameForm S X K D)
    (upd : Mem → S.E → X → S.A → X → FinDist K Mem) (σ : StatePolicy S (X × Mem) K)
    (w cm κ : Move S X → K) (cont : X → K) : X × Mem → K :=
  (G.augmentLaw upd).linValue (fun m => w m.forget) σ (fun m => cm m.forget)
    (fun m => κ m.forget) fun z => cont z.1

/-- The value of a behaviour with a memory, one move ahead.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Mem`: the contents of the memory
* `[Field K]`: the arithmetic of the scalars
* `G`: the event game form
* `hG`: the hypothesis that every move lowers the rank
* `upd`: the law of the next memory
* `σ`: the behaviour
* `hσ`: the hypothesis that it chooses from the menus
* `w`, `cm`, `κ`: the weight, the contribution and the factor of each move
* `cont`: the value of a terminal state
* `x`: the state
* `μ`: the memory

The result is the equation of the value at `(x, μ)` with the value of the end, if `x` is terminal,
plus the mean over the first move and the next memory. -/
theorem EventGameForm.updValue_eq (G : EventGameForm S X K D) (hG : G.RankLaw)
    (upd : Mem → S.E → X → S.A → X → FinDist K Mem) (σ : StatePolicy S (X × Mem) K)
    (hσ : ∀ e z a, (σ e z).Charges a → a ∈ G.menuAt e z.1) (w cm κ : Move S X → K)
    (cont : X → K) (x : X) (μ : Mem) :
    G.updValue upd σ w cm κ cont (x, μ) = (if G.isTerminal x then cont x else 0) +
      (G.pre x).expect fun p => (σ p.1 (p.2, μ)).expect fun a =>
        (G.land p.1 p.2 a).expect fun x' => (upd μ p.1 p.2 a x').expect fun μ' =>
          w ⟨x, p.1, p.2, a, x'⟩ * (cm ⟨x, p.1, p.2, a, x'⟩ +
            κ ⟨x, p.1, p.2, a, x'⟩ * G.updValue upd σ w cm κ cont (x', μ')) := by
  have hG' : (G.augmentLaw upd).RankLaw := fun m hm => hG m.forget (G.augmentLaw_isMove upd m hm)
  have hσ' : σ.OnMenu (G.augmentLaw upd) := fun e z a ha => hσ e z a ha
  have ht : (G.augmentLaw upd).isTerminal (x, μ) = G.isTerminal x := by
    simp [EventGameForm.isTerminal, EventGameForm.augmentLaw, FinDist.map]
  unfold EventGameForm.updValue
  rw [(G.augmentLaw upd).linValue_eq hG' _ σ hσ', ht]
  simp only [EventGameForm.moveLawAt, FinDist.expect_reweight, EventGameForm.moveLaw,
    EventGameForm.augmentLaw, FinDist.expect_bind, FinDist.expect_map, Move.forget, smul_eq_mul]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- **Changing the memory only for the better lowers the value of no state.**  After each landing
the memory `μ'` that was written is replaced by `chg x' μ'`.  If with the old behaviour the landing
state is worth at least as much with the new memory as with the old one, the value with these
changes is at least the old value, at every state and with every memory.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Mem`: the contents of the memory
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `hG`: the hypothesis that `G` is well formed
* `upd`: the law of the next memory
* `hu`: the hypothesis that it has no negative weights
* `σ`: the behaviour
* `hσ`: the hypothesis that it chooses from the menus
* `hσ0`: the hypothesis that it has no negative weights
* `w`, `cm`, `κ`: the weight, the contribution and the factor of each move
* `hw`: the hypothesis that weight times factor is at least 0 for each move
* `cont`: the value of a terminal state
* `chg`: the change of the memory, at each state
* `hchg`: the hypothesis that a change lowers the value of no state that a landing can lead to
* `x`: the state
* `μ`: the memory

The result is the inequality of the values without and with the changes. -/
theorem updValue_le_change [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF)
    {upd : Mem → S.E → X → S.A → X → FinDist K Mem} (hu : ∀ μ e y a x', (upd μ e y a x').NonNeg)
    {σ : StatePolicy S (X × Mem) K} (hσ : ∀ e z a, (σ e z).Charges a → a ∈ G.menuAt e z.1)
    (hσ0 : ∀ e z, (σ e z).NonNeg) {w cm κ : Move S X → K}
    (hw : ∀ m, G.IsMove m → 0 ≤ w m * κ m) {cont : X → K} (chg : X → Mem → Mem)
    (hchg : ∀ μ e y a x' μ', (upd μ e y a x').Charges μ' →
      G.updValue upd σ w cm κ cont (x', μ') ≤ G.updValue upd σ w cm κ cont (x', chg x' μ'))
    (x : X) (μ : Mem) :
    G.updValue upd σ w cm κ cont (x, μ)
      ≤ G.updValue (fun μ e y a x' => (upd μ e y a x').map (chg x')) σ w cm κ cont (x, μ) := by
  induction hn : G.rank x using Nat.strong_induction_on generalizing x μ with
  | _ n ih =>
    rw [G.updValue_eq hG.rank_lt upd σ hσ, G.updValue_eq hG.rank_lt _ σ hσ]
    simp only [FinDist.expect_map]
    refine add_le_add le_rfl (FinDist.expect_mono_charges (hG.pre_nonneg x) fun p hp =>
      FinDist.expect_mono_charges (hσ0 _ _) fun a ha => ?_)
    have hon := hσ _ _ a ha
    refine FinDist.expect_mono_charges (hG.land_prob x p hp a hon).1 fun x' hx' =>
      FinDist.expect_mono_charges (hu _ _ _ _ _) fun μ' hμ' => ?_
    have hm : G.IsMove ⟨x, p.1, p.2, a, x'⟩ := ⟨hp, hon, hx'⟩
    have h := mul_le_mul_of_nonneg_left ((hchg _ _ _ _ _ _ hμ').trans
      (ih (G.rank x') (by rw [← hn]; exact hG.rank_lt _ hm) x' (chg x' μ') rfl)) (hw _ hm)
    linarith

end Memory

/-! ### Options -/

section Options

variable {Xc C Bc O : Type} [DecidableEq Bc] [DecidableEq O] [DecidableEq C]

/-- **Going on with options that may be broken off**: as `EventGameForm.optionMemory`, but after
each landing the player may change the option that runs, or that was just chosen, to another one.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Xc`: the coarse states
* `C`: the cells
* `Bc`: what the players see of the coarse states
* `O`: the options
* `[DecidableEq C]`: equality of cells
* `[Semiring K]`: the arithmetic of the scalars
* `G`: the fine form
* `M`: the options, the cells and the coarse states
* `law`: the policy over options, a law for each coarse state
* `better`: the option with which the player goes on, from the state and the option that would run;
  the same one if nothing is to be changed

The result is a form over the signature of `G` whose states carry the running option and the cell.
-/
def EventGameForm.leaveEarly [Semiring K] (G : EventGameForm S X K D)
    (M : MacroSpec S X K Xc C Bc O) (law : Xc → FinDist K O) (better : X → O → O) :
    EventGameForm S (X × (O × C)) K D :=
  G.augmentLaw fun r _ _ _ x' =>
    (M.nextOption law r x').map fun r' => (better x' r'.1, M.cellOf x')

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [DecidableEq Bc] [DecidableEq O] [LinearOrder K] [IsStrictOrderedRing K] in
/-- After a landing the cell in the memory is the cell of the landing state: an option goes on only
while its cell is not left, and a new one is chosen in the cell of the state.

* `S`, `X`, `K`: the signature, the states and the scalars
* `Xc`: the coarse states
* `C`: the cells
* `Bc`: what the players see of the coarse states
* `O`: the options
* `[DecidableEq C]`: equality of cells
* `[Field K]`: the arithmetic of the scalars
* `M`: the options, the cells and the coarse states
* `law`: the policy over options
* `r`: the running option and its cell before the landing
* `x'`: the landing state
* `r'`: the option and its cell after the landing
* `h`: the hypothesis that `r'` has a non-zero weight

The result is `r'.2 = M.cellOf x'`. -/
theorem nextOption_cell (M : MacroSpec S X K Xc C Bc O) (law : Xc → FinDist K O) {r : O × C}
    {x' : X} {r' : O × C} (h : (M.nextOption law r x').Charges r') : r'.2 = M.cellOf x' := by
  unfold MacroSpec.nextOption at h
  split_ifs at h with hz
  · rw [h.of_pure]
    exact hz.1.symm
  · obtain ⟨o, -, rfl⟩ := FinDist.charges_map_iff.1 h
    rfl

omit [DecidableEq Bc] [DecidableEq O] in
/-- **An option that may be left early is worth at least as much.**  Suppose that at every state the
option `better x o` is worth at least as much as the option `o`, both followed to their ends and
then the policy over options.  Then the value with these changes is at least the value without them,
for every state and every option that runs there.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Xc`: the coarse states
* `C`: the cells
* `Bc`: what the players see of the coarse states
* `O`: the options
* `[DecidableEq C]`: equality of cells
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the fine form
* `hG`: the hypothesis that `G` is well formed
* `M`: the options, the cells and the coarse states
* `hopt`: the hypothesis that each option chooses from the menus
* `hopt0`: the hypothesis that the options have no negative weights
* `law`: the policy over options
* `hlaw`: the hypothesis that it has no negative weights
* `w`, `cm`, `κ`: the weight, the contribution and the factor of each move
* `hw`: the hypothesis that weight times factor is at least 0 for each move
* `cont`: the value of a terminal state
* `better`: the option with which the player goes on
* `hb`: the hypothesis that it is worth at least as much at each state
* `x`: the state
* `r`: the running option and its cell

The result is the inequality of the two values. -/
theorem optionValue_le_leaveEarly [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF)
    (M : MacroSpec S X K Xc C Bc O) (hopt : ∀ o, (M.refine o).OnMenu G)
    (hopt0 : ∀ o e y, (M.refine o e y).NonNeg) (law : Xc → FinDist K O)
    (hlaw : ∀ xc, (law xc).NonNeg) {w cm κ : Move S X → K}
    (hw : ∀ m, G.IsMove m → 0 ≤ w m * κ m) {cont : X → K} (better : X → O → O)
    (hb : ∀ x o,
      (G.optionMemory M law).linValue (fun m => w m.forget) M.followOption (fun m => cm m.forget)
          (fun m => κ m.forget) (fun z => cont z.1) (x, (o, M.cellOf x))
        ≤ (G.optionMemory M law).linValue (fun m => w m.forget) M.followOption
          (fun m => cm m.forget) (fun m => κ m.forget) (fun z => cont z.1)
          (x, (better x o, M.cellOf x)))
    (x : X) (r : O × C) :
    (G.optionMemory M law).linValue (fun m => w m.forget) M.followOption (fun m => cm m.forget)
        (fun m => κ m.forget) (fun z => cont z.1) (x, r)
      ≤ (G.leaveEarly M law better).linValue (fun m => w m.forget) M.followOption
        (fun m => cm m.forget) (fun m => κ m.forget) (fun z => cont z.1) (x, r) := by
  refine updValue_le_change hG (upd := fun r _ _ _ x' => M.nextOption law r x')
    (σ := M.followOption) (fun r _ _ _ x' => ?_) (fun e z a ha => hopt z.2.1 e z.1 a ha)
    (fun e z => hopt0 z.2.1 e z.1) hw (fun x r => (better x r.1, M.cellOf x))
    (fun r e y a x' r' hr' => ?_) x r
  · unfold MacroSpec.nextOption
    split_ifs
    · intro p hp
      obtain rfl : p = (r, 1) := by simpa [FinDist.pure] using hp
      exact zero_le_one
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := FinDist.mem_entries_map.1 hp
      exact hlaw _ q hq
  · have h := hb x' r'.1
    rw [← nextOption_cell M law hr'] at h
    rw [← nextOption_cell M law hr']
    exact h

omit [DecidableEq Bc] [DecidableEq O] in
/-- **No state loses value under a policy over options**: where the policy over options chooses, the
value is at most the mean, over the option that it draws, of the value with changes to better
options on the way.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Xc`: the coarse states
* `C`: the cells
* `Bc`: what the players see of the coarse states
* `O`: the options
* `[DecidableEq C]`: equality of cells
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the scalars
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the fine form
* `hG`: the hypothesis that `G` is well formed
* `M`: the options, the cells and the coarse states
* `hopt`: the hypothesis that each option chooses from the menus
* `hopt0`: the hypothesis that the options have no negative weights
* `law`: the policy over options
* `hlaw`: the hypothesis that it draws an option with a probability at each coarse state
* `w`, `cm`, `κ`: the weight, the contribution and the factor of each move
* `hw`: the hypothesis that weight times factor is at least 0 for each move
* `cont`: the value of a terminal state
* `better`: the option with which the player goes on
* `hb`: the hypothesis that it is worth at least as much at each state
* `x`: the state

The result is the inequality; its left side is the value `optionsValue` of the policy over
options. -/
theorem optionsValue_le_leaveEarly [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF)
    (M : MacroSpec S X K Xc C Bc O) (hopt : ∀ o, (M.refine o).OnMenu G)
    (hopt0 : ∀ o e y, (M.refine o e y).NonNeg) (law : Xc → FinDist K O)
    (hlaw : ∀ xc, (law xc).IsProb) {w cm κ : Move S X → K}
    (hw : ∀ m, G.IsMove m → 0 ≤ w m * κ m) {cont : X → K} (better : X → O → O)
    (hb : ∀ x o,
      (G.optionMemory M law).linValue (fun m => w m.forget) M.followOption (fun m => cm m.forget)
          (fun m => κ m.forget) (fun z => cont z.1) (x, (o, M.cellOf x))
        ≤ (G.optionMemory M law).linValue (fun m => w m.forget) M.followOption
          (fun m => cm m.forget) (fun m => κ m.forget) (fun z => cont z.1)
          (x, (better x o, M.cellOf x)))
    (x : X) :
    optionsValue G M w cm κ cont law x ≤ (law (M.p x)).expect fun o =>
      (G.leaveEarly M law better).linValue (fun m => w m.forget) M.followOption
        (fun m => cm m.forget) (fun m => κ m.forget) (fun z => cont z.1) (x, (o, M.cellOf x)) := by
  rw [optionsValue_eq_mean G M hG.rank_lt hopt law (fun xc => (hlaw xc).2) w cm κ cont x]
  refine FinDist.expect_mono_charges (hlaw _).1 fun o _ => ?_
  rw [← linValue_optionMemory G M hG.rank_lt hopt law (fun xc => (hlaw xc).2) w cm κ cont x
    (o, M.cellOf x)]
  exact optionValue_le_leaveEarly hG M hopt hopt0 law (fun xc => (hlaw xc).1) hw better hb x _

end Options

end SafeAgents
