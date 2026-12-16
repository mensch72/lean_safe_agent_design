import Trial.Aspiration.SetValued

/-!
# Trial: the aspiration rule as a decision rule with memory (plan task 2.16)

The specification is `notes/aspiration.md`, Section 5.  Route M: the memory is a state component
of a form augmented by a memory type, written by the model's draw and landing kernels with the
rule's updates (decision 13 as amended; question C26, default); the aspiration is a label with a
meaning map into sets (L6).  Route A: the rule writes memory as part of its action, on a
signature whose actions carry the memory (L3).  The file changes nothing in the core and nothing
in the other trial files.

* **Route M.**  `EventGameForm.augment` (memory written at the draw and at the landing;
  `augment_isMove`, `augment_rankLaw`); `AspRule` with `policy`, `value`, `value_eq`; the
  invariant theorem `AspRule.value_mem` (the value lies in the meaning of the label wherever an
  invariant that implies `Splits` holds; the correctness of the paper's Algorithm 1).
* **L6: pass.**  `AspRule.ofHistory` (the history as the label); `ofHistory_reach` (the labels
  reached are histories from the start state that end at the state); `ReadsOwnRecord`.
* **The guarantee.**  `guarantee` is proved from `feas_eq_values_hist`; statements (`sorry`, task
  9.2): `feas_eq_values_hist`, `exists_rule`.
* **L3: a finding.**  `GameSig.withMemory` makes chance menus `|mems|` long, so a form over it
  with a charged chance draw is well-formed only if `|mems| = 1` (`GameSig.withMemory_not_wf`);
  the variant `GameSig.withMemoryFor` pairs only the free movers' actions (written here, in the
  core since ruling 76 with `withMemoryFor_menu_length` and `Move.forgetMem`); `writeMem`,
  `writeMem_rankLaw`, `MemRule` with `value_eq`.
* **Example.**  `Ex.rule` reaches the aspiration `(3/4, 1/2)` (`Ex.rule_value` by the kernel,
  `Ex.rule_value_mem`, `Ex.rule_value_feas`).
-/

namespace SafeAgents

open Pointwise

variable {S : GameSig} {X K D V : Type}

/-! ### A form augmented by a memory type (route M) -/

/-- the move of the underlying form.

* `S`: the signature of the event game form
* `X`: the states of the underlying form
* `Mem`: the memory type
* `m`: the move of the augmented form, with states `X × Mem`

The result is `m` with every state `(x, μ)` read as `x`, a move of `Move S X`. -/
def Move.forget {Mem : Type} (m : Move S (X × Mem)) : Move S X :=
  ⟨m.src.1, m.e, m.y.1, m.a, m.dst.1⟩

/-- **the form augmented by a memory type**: the memory is written at the draw (`updDraw`, which
reads the source, the event type and the pre-event state) and at the landing (`updLand`, which
reads the event type, the pre-event state, the action and the landing state); information maps,
menus, waiting laws, waypoint flags and rank are those of the underlying state.  The memory is not
in the information states, so a rule on it is a state policy of this form (question D11).
Mathematically the form on `X × Mem` with the draw
`(x, μ) ↦ ∑ G.pre x (e, y) · δ_{(e, (y, updDraw μ x e y))}` and the landing `(e, (y, μ), a) ↦ ∑
G.land e y a x' · δ_{(x', updLand μ e y a x')}`.

* `S`: the signature of the event game form
* `X`: the states of the underlying form
* `K`: the scalars, the weights and probabilities
* `D`: the type of the laws of waiting times
* `G`: the underlying form
* `Mem`: the memory type
* `updDraw`: the memory update at the draw, from the memory, the source, the event type and the
  pre-event state
* `updLand`: the memory update at the landing, from the memory, the event type, the pre-event state,
  the action and the landing state

The result is an event game form over `S` with states `X × Mem`. -/
def EventGameForm.augment (G : EventGameForm S X K D) {Mem : Type}
    (updDraw : Mem → X → S.E → X → Mem) (updLand : Mem → S.E → X → S.A → X → Mem) :
    EventGameForm S (X × Mem) K D where
  info i z := G.info i z.1
  pre z := (G.pre z.1).map fun p => (p.1, (p.2, updDraw z.2 z.1 p.1 p.2))
  land e z a := (G.land e z.1 a).map fun x' => (x', updLand z.2 e z.1 a x')
  hold m := G.hold m.forget
  wp e z := G.wp e z.1
  rank z := G.rank z.1

namespace EventGameForm

variable (G : EventGameForm S X K D) {Mem : Type} (updDraw : Mem → X → S.E → X → Mem)
  (updLand : Mem → S.E → X → S.A → X → Mem)

/-- the menus of the augmented form are those of the underlying state.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `G`: the underlying form
* `Mem`: the memory type
* `updDraw`, `updLand`: the memory updates at the draw and at the landing
* `e`: the event type
* `z`: the pre-event state with its memory

The result is `(G.augment updDraw updLand).menuAt e z = G.menuAt e z.1`. -/
theorem augment_menuAt (e : S.E) (z : X × Mem) :
    (G.augment updDraw updLand).menuAt e z = G.menuAt e z.1 := rfl

/-- a state of the augmented form is terminal iff its underlying state is.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `G`: the underlying form
* `Mem`: the memory type
* `updDraw`, `updLand`: the memory updates at the draw and at the landing
* `z`: the state with its memory

The result is `(G.augment updDraw updLand).isTerminal z = G.isTerminal z.1`. -/
theorem augment_isTerminal (z : X × Mem) :
    (G.augment updDraw updLand).isTerminal z = G.isTerminal z.1 := by
  simp [isTerminal, augment, FinDist.map]

/-- the moves of the augmented form: a move of the underlying form, with the memory written by
the two updates.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `G`: the underlying form
* `Mem`: the memory type
* `updDraw`, `updLand`: the memory updates at the draw and at the landing
* `[Zero K]`: weights are compared with 0
* `m`: the move of the augmented form

The result is: `m` is a move iff `m.forget` is a move of `G`, the memory of `m.y` is
`updDraw m.src.2 m.src.1 m.e m.y.1` and the memory of `m.dst` is
`updLand m.y.2 m.e m.y.1 m.a m.dst.1`. -/
theorem augment_isMove [Zero K] (m : Move S (X × Mem)) :
    (G.augment updDraw updLand).IsMove m ↔
      G.IsMove m.forget ∧ m.y.2 = updDraw m.src.2 m.src.1 m.e m.y.1 ∧
        m.dst.2 = updLand m.y.2 m.e m.y.1 m.a m.dst.1 := by
  obtain ⟨⟨x, μ⟩, e, ⟨y, μ'⟩, a, ⟨x', μ''⟩⟩ := m
  simp only [IsMove, augment, FinDist.charges_map_iff, Move.forget]
  constructor
  · rintro ⟨⟨p, hp, hpe⟩, ha, ⟨x₁, hx₁, hx₁e⟩⟩
    simp only [Prod.mk.injEq] at hpe hx₁e
    obtain ⟨rfl, rfl, rfl⟩ := hpe
    obtain ⟨rfl, rfl⟩ := hx₁e
    exact ⟨⟨hp, ha, hx₁⟩, rfl, rfl⟩
  · rintro ⟨⟨hp, ha, hx⟩, rfl, rfl⟩
    exact ⟨⟨(e, y), hp, rfl⟩, ha, ⟨x', hx, rfl⟩⟩

/-- the rank law carries over to the augmented form.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `G`: the underlying form
* `Mem`: the memory type
* `updDraw`, `updLand`: the memory updates at the draw and at the landing
* `[Zero K]`: weights are compared with 0
* `hG`: the hypothesis that `G` satisfies the rank law

The result is `(G.augment updDraw updLand).RankLaw`. -/
theorem augment_rankLaw [Zero K] (hG : G.RankLaw) : (G.augment updDraw updLand).RankLaw :=
  fun m hm => hG m.forget ((G.augment_isMove updDraw updLand m).1 hm).1

end EventGameForm

namespace Aspiration

open EventGameForm

/-! ### The aspiration rule (route M) -/

/-- **An aspiration rule**: labels `Λ` with a meaning map into sets of vectors (L6), the free
mover's law at a pending move given the label after the draw, and the two memory updates.  The
memory after the draw is the aspiration of the pending move; after the landing, the
state-aspiration of the landing state.  The action-aspiration is not stored: it is a function of
the label and the action (the merged deterministic update; question C26).
Mathematically the data `(⟦·⟧, π, u_draw, u_land)` of the paper's rule with memory, the memory being
a label `ℓ : Λ` whose meaning `⟦ℓ⟧ ⊆ V` is the aspiration.

* `S`: the signature of the event game form
* `X`: the states
* `K`: the scalars, the probabilities of the law
* `V`: the vectors of values; the aspirations are sets in `V`
* `Λ`: the labels, the memory of the rule

The result is the type of such rules. -/
structure AspRule (S : GameSig) (X K V Λ : Type) where
  /-- the meaning of a label: an aspiration set -/
  mean : Λ → Set V
  /-- the free mover's law at a pending move, given the label after the draw -/
  pol : Λ → S.E → X → FinDist K S.A
  /-- the update at the draw (crossing the draw) -/
  updDraw : Λ → X → S.E → X → Λ
  /-- the update at the landing (through the action-aspiration to the state-aspiration) -/
  updLand : Λ → S.E → X → S.A → X → Λ

namespace AspRule

variable {Λ : Type} (r : AspRule S X K V Λ)

/-- the rule charges only actions of the menu.

* `S`, `X`, `K`: the signature, the states and the scalars of the rule
* `D`: the type of the laws of waiting times of `G`
* `V`, `Λ`: the vectors of values and the labels of the rule
* `r`: the rule
* `[Zero K]`: weights are compared with 0
* `G`: the form whose menus are meant

The result is the proposition `∀ ℓ e y a, (r.pol ℓ e y).Charges a → a ∈ G.menuAt e y`. -/
def OnMenu [Zero K] (G : EventGameForm S X K D) : Prop :=
  ∀ ℓ e y a, (r.pol ℓ e y).Charges a → a ∈ G.menuAt e y

/-- the policy of the rule on the augmented form: the rule at the free movers' moves, `σ`
elsewhere.

* `S`, `X`, `K`: the signature, the states and the scalars of the rule
* `V`, `Λ`: the vectors of values and the labels of the rule
* `r`: the rule
* `free`: the free movers, at whose moves the rule acts
* `σ`: the state policy of the other movers

The result is the state policy on `X × Λ` that is `r.pol ℓ e y` at a free mover's move from
`(y, ℓ)` and `σ e y` elsewhere. -/
def policy (free : S.M → Bool) (σ : StatePolicy S X K) : StatePolicy S (X × Λ) K :=
  fun e z => if free (S.owner e) then r.pol z.2 e z.1 else σ e z.1

/-- the augmented form of the rule.

* `S`, `X`, `K`: the signature, the states and the scalars of the rule
* `D`: the type of the laws of waiting times of `G`
* `V`, `Λ`: the vectors of values and the labels of the rule
* `r`: the rule
* `G`: the underlying form

The result is `G.augment r.updDraw r.updLand`, a form on `X × Λ`. -/
def form (G : EventGameForm S X K D) : EventGameForm S (X × Λ) K D := G.augment r.updDraw r.updLand

variable [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]

/-- the linear recursion of the rule on the augmented form, with the contributions and factors of
`P` and the continuation value `contV`.
Mathematically `v(x, ℓ) = ∑_{(e,y)} pre(x)(e, y) ∑_a π(a) ∑_{x'} land(x')(cm(m) + κ(m) v(x', ℓ'))`,
with `contV x` at a terminal state.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`, `Λ`: the vectors of values and the labels of the rule
* `r`: the rule
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the weights
  and of the vectors
* `G`: the underlying form
* `P`: the set-valued specification: the free movers, the policy `σ`, the contributions `cm` and the
  factors `κ` of the moves
* `contV`: the continuation value at terminal states

The result is the linear staged recursion `Staged.linear` on `r.form G` with the policy
`r.policy P.free P.σ`. -/
def lin {G : EventGameForm S X K D} (P : Aspiration.SetSpec G V) (contV : X → V) :
    Staged (r.form G) V V V :=
  Staged.linear (r.form G) (r.policy P.free P.σ) (fun m => P.cm m.forget) (fun m => P.κ m.forget)
    fun z => contV z.1

/-- **the value of the rule** at a state with a label.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`, `Λ`: the vectors of values and the labels of the rule
* `r`: the rule
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the weights
  and of the vectors
* `G`: the underlying form
* `P`: the set-valued specification (free movers, `σ`, `cm`, `κ`)
* `contV`: the continuation value at terminal states

The result is the function `(x, ℓ) ↦ v(x, ℓ)` (its unnamed argument is the pair), the value of
`r.lin P contV` from the stage 0, in `V`. -/
def value {G : EventGameForm S X K D} (P : Aspiration.SetSpec G V) (contV : X → V) : X × Λ → V :=
  (r.lin P contV).value 0

omit [LinearOrder K] [AddCommGroup V] [Module K V] in
/-- the policy of a rule on the menus is on the menus of the augmented form.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`, `Λ`: the vectors of values and the labels of the rule
* `r`: the rule
* `[Field K]`: the arithmetic of the weights
* `G`: the underlying form
* `σ`: the state policy of the other movers
* `free`: the free movers
* `hr`: the hypothesis `r.OnMenu G`
* `hσ`: the hypothesis that `σ` is on the menus of `G`

The result is `(r.policy free σ).OnMenu (r.form G)`. -/
theorem policy_onMenu {G : EventGameForm S X K D} (σ : StatePolicy S X K) (free : S.M → Bool)
    (hr : r.OnMenu G) (hσ : σ.OnMenu G) : (r.policy free σ).OnMenu (r.form G) := by
  intro e z a ha
  simp only [policy] at ha
  split_ifs at ha
  · exact hr _ _ _ a ha
  · exact hσ _ _ a ha

/-- **defining equation** of the value of the rule.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`, `Λ`: the vectors of values and the labels of the rule
* `r`: the rule
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the weights
  and of the vectors
* `G`: the underlying form
* `P`: the set-valued specification
* `contV`: the continuation value at terminal states
* `hG`: the hypothesis that `G` satisfies the rank law
* `hr`: the hypothesis `r.OnMenu G`
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`
* `z`: the state with its label

The result is `r.value P contV z = (r.lin P contV).step z (r.value P contV)`. -/
theorem value_eq {G : EventGameForm S X K D} (P : Aspiration.SetSpec G V) (contV : X → V)
    (hG : G.RankLaw) (hr : r.OnMenu G) (hσ : P.σ.OnMenu G) (z : X × Λ) :
    r.value P contV z = (r.lin P contV).step z (r.value P contV) :=
  Staged.value_eq (G.augment_rankLaw r.updDraw r.updLand hG)
    (Staged.linear_local _ _ (r.policy_onMenu P.σ P.free hr hσ) _ _ _) 0 z

/-- **the splits of the rule** at a state `x` with the label `ℓ`: at a terminal state the
continuation value lies in the aspiration; the draw splits the aspiration over the pending moves;
the move and the landing split the aspiration of the pending move over the actions and landing
states (under the rule at a free mover's move, under `σ` at another mover's move).
Mathematically, with `⟦·⟧ = r.mean`: `contV x ∈ ⟦ℓ⟧` at a terminal state;
`∑_p pre(x)(p) ⟦ℓ_p⟧ ⊆ ⟦ℓ⟧` for the labels `ℓ_p` after the draw; and for every charged draw `p`,
`∑_a π(a) ∑_{x'} land(x') ({cm} + κ ⟦ℓ'⟧) ⊆ ⟦ℓ_p⟧` (Minkowski sums of sets).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`, `Λ`: the vectors of values and the labels of the rule
* `r`: the rule
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the weights
  and of the vectors
* `G`: the underlying form
* `P`: the set-valued specification
* `contV`: the continuation value at terminal states
* `x`: the state
* `ℓ`: the label at `x`

The result is a proposition, the conjunction of its three fields. -/
structure Splits {G : EventGameForm S X K D} (P : Aspiration.SetSpec G V) (contV : X → V) (x : X)
    (ℓ : Λ) : Prop where
  /-- at a terminal state the continuation value lies in the aspiration: `contV x ∈ r.mean ℓ` -/
  term : G.isTerminal x = true → contV x ∈ r.mean ℓ
  /-- at a state that is not terminal the draw splits the aspiration: the weighted sum over the
  draws `p` of the aspirations after the draw is contained in `r.mean ℓ` -/
  draw : G.isTerminal x = false →
    (G.pre x).setSum (fun p => r.mean (r.updDraw ℓ x p.1 p.2)) ⊆ r.mean ℓ
  /-- for every charged draw `p`, the weighted sum over the actions and the landing states of
  `{cm} + κ • (aspiration after the landing)` is contained in the aspiration after the draw -/
  move : ∀ p, (G.pre x).Charges p →
    (r.policy P.free P.σ p.1 (p.2, r.updDraw ℓ x p.1 p.2)).setSum (fun a =>
      (G.land p.1 p.2 a).setSum fun x' =>
        {P.cm ⟨x, p.1, p.2, a, x'⟩} + P.κ ⟨x, p.1, p.2, a, x'⟩ •
          r.mean (r.updLand (r.updDraw ℓ x p.1 p.2) p.1 p.2 a x'))
      ⊆ r.mean (r.updDraw ℓ x p.1 p.2)

/-- **The invariant theorem** (the correctness of the paper's Algorithm 1 with explicit stages:
"Feasibility of aspirations is maintained as an invariant", Section 3): if a predicate on pairs
of a state and a label implies the splits and is kept along every move, the value of the rule lies
in the meaning of the label wherever the predicate holds.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`, `Λ`: the vectors of values and the labels of the rule
* `r`: the rule
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the weights
  and of the vectors
* `G`: the underlying form
* `P`: the set-valued specification
* `contV`: the continuation value at terminal states
* `hG`: the hypothesis that `G` satisfies the rank law
* `hr`: the hypothesis `r.OnMenu G`
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`
* `Inv`: the invariant, a predicate on a state and a label
* `hsplit`: the hypothesis that `Inv x ℓ` implies the splits at `(x, ℓ)`
* `hstep`: the hypothesis that `Inv` is kept along every move: from `Inv x ℓ`, for every charged
  draw, action of the menu and charged landing state `x'`, `Inv` holds at `x'` with the label after
  the landing
* `x`: the state
* `ℓ`: the label at `x`
* `hx`: the hypothesis `Inv x ℓ`

The result is `r.value P contV (x, ℓ) ∈ r.mean ℓ`. -/
theorem value_mem {G : EventGameForm S X K D} (P : Aspiration.SetSpec G V) (contV : X → V)
    (hG : G.RankLaw) (hr : r.OnMenu G) (hσ : P.σ.OnMenu G) (Inv : X → Λ → Prop)
    (hsplit : ∀ x ℓ, Inv x ℓ → r.Splits P contV x ℓ)
    (hstep : ∀ x ℓ, Inv x ℓ → ∀ p, (G.pre x).Charges p → ∀ a ∈ G.menuAt p.1 p.2,
      ∀ x', (G.land p.1 p.2 a).Charges x' →
        Inv x' (r.updLand (r.updDraw ℓ x p.1 p.2) p.1 p.2 a x'))
    (x : X) (ℓ : Λ) (hx : Inv x ℓ) : r.value P contV (x, ℓ) ∈ r.mean ℓ := by
  have hon := r.policy_onMenu P.σ P.free hr hσ
  refine value_induction (G.augment_rankLaw r.updDraw r.updLand hG)
    (Staged.linear_local _ _ hon _ _ _) 0 (fun z u => Inv z.1 z.2 → u ∈ r.mean z.2) ?_ (x, ℓ) hx
  rintro ⟨x, ℓ⟩ v hv hx
  have hs := hsplit x ℓ hx
  simp only [Staged.step, Staged.linear, form, augment_isTerminal]
  simp only [augment, FinDist.expect_map]
  by_cases ht : G.isTerminal x = true
  · have hnil : (G.pre x).entries = [] := by
      simpa [isTerminal] using ht
    simp only [ht, ↓reduceIte, FinDist.expect, hnil, List.map_nil, List.sum_nil, add_zero]
    exact hs.term ht
  · have ht' : G.isTerminal x = false := by simpa using ht
    simp only [ht', Bool.false_eq_true, ↓reduceIte, zero_add]
    refine hs.draw ht' (expect_mem_setSum _ _ _ fun p hp => hs.move p hp ?_)
    refine expect_mem_setSum _ _ _ fun a ha => expect_mem_setSum _ _ _ fun x' hx' => ?_
    have ha' : a ∈ G.menuAt p.1 p.2 := hon _ _ a ha
    refine Set.add_mem_add rfl (Set.smul_mem_smul_set ?_)
    have hmove : (G.augment r.updDraw r.updLand).IsMove
        ⟨(x, ℓ), p.1, (p.2, r.updDraw ℓ x p.1 p.2), a,
          (x', r.updLand (r.updDraw ℓ x p.1 p.2) p.1 p.2 a x')⟩ :=
      (G.augment_isMove r.updDraw r.updLand _).2 ⟨⟨hp, ha', hx'⟩, rfl, rfl⟩
    exact hv _ hmove rfl (hstep x ℓ hx p hp a ha' x' hx')

end AspRule

/-! ### The aspiration as a function of the history, stored as a label (L6) -/

/-- **the rule whose label is the history from `x₀`**: the draw leaves the label unchanged, the
landing appends the move (its source is the end state of the history); the aspiration and the law
are functions of the history.

* `S`: the signature of the event game form
* `X`: the states
* `K`: the scalars, the probabilities of the law
* `V`: the vectors of values
* `x₀`: the start state of the histories
* `asp`: the aspiration as a function of the history
* `pol`: the law of the free mover as a function of the history, the event type and the pre-event
  state

The result is a rule with labels `List (Move S X)`. -/
def AspRule.ofHistory (x₀ : X) (asp : List (Move S X) → Set V)
    (pol : List (Move S X) → S.E → X → FinDist K S.A) : AspRule S X K V (List (Move S X)) where
  mean := asp
  pol := pol
  updDraw h _ _ _ := h
  updLand h e y a x' := h ++ [⟨EventGameForm.endState x₀ h, e, y, a, x'⟩]

/-- the free movers' record of a history: the pre-event and landing states of every move, and the
action where the mover is free.

* `S`: the signature of the event game form
* `X`: the states
* `free`: the free movers
* `h`: the history

The result is the list of the triples `(m.y, m.dst, a?)` over the moves `m` of `h`, with
`a? = some m.a` at a free mover's move and `none` elsewhere. -/
def ownView (free : S.M → Bool) (h : List (Move S X)) : List (X × X × Option S.A) :=
  h.map fun m => (m.y, m.dst, if free (S.owner m.e) then some m.a else none)

/-- the aspiration and the law read only the free movers' record of states and own actions.

* `S`: the signature of the event game form
* `X`: the states
* `K`: the scalars, the probabilities of the law
* `V`: the vectors of values
* `free`: the free movers
* `asp`: the aspiration as a function of the history
* `pol`: the law as a function of the history

The result is the proposition `∀ h h', ownView free h = ownView free h' → asp h = asp h' ∧ pol h
= pol h'`. -/
def ReadsOwnRecord (free : S.M → Bool) (asp : List (Move S X) → Set V)
    (pol : List (Move S X) → S.E → X → FinDist K S.A) : Prop :=
  ∀ h h', ownView free h = ownView free h' → asp h = asp h' ∧ pol h = pol h'

/-- a history extended by a move from its end is a history.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Zero K]`: weights are compared with 0
* `G`: the event game form
* `h`: the history
* `x₀`: its start state
* `m`: the move appended

With the unnamed hypotheses `G.IsHistory x₀ h`, `m.src = endState x₀ h` and `G.IsMove m`, the
result is `G.IsHistory x₀ (h ++ [m])`. -/
theorem isHistory_append_singleton [Zero K] (G : EventGameForm S X K D) :
    ∀ (h : List (Move S X)) (x₀ : X) (m : Move S X), G.IsHistory x₀ h →
      m.src = EventGameForm.endState x₀ h → G.IsMove m → G.IsHistory x₀ (h ++ [m])
  | [], x₀, m, _, hs, hm => ⟨by simpa [EventGameForm.endState] using hs, hm, trivial⟩
  | m₁ :: h, x₀, m, hh, hs, hm => by
    obtain ⟨h1, h2, h3⟩ := hh
    refine ⟨h1, h2, isHistory_append_singleton G h m₁.dst m h3 ?_ hm⟩
    rw [hs]
    cases h with
    | nil => simp [EventGameForm.endState]
    | cons m₂ h => simp [EventGameForm.endState, List.getLast?_cons]

/-- the end of a history extended by a move is the move's landing state.

* `S`: the signature of the event game form
* `X`: the states
* `x₀`: the start state
* `h`: the history
* `m`: the move appended

The result is `endState x₀ (h ++ [m]) = m.dst`. -/
theorem endState_append_singleton (x₀ : X) (h : List (Move S X)) (m : Move S X) :
    EventGameForm.endState x₀ (h ++ [m]) = m.dst := by
  simp [EventGameForm.endState]

/-- **the labels reached from `(x₀, [])` are histories from `x₀` that end at the state**; so they
are finitely many, and an index into them is an equivalent label.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Zero K]`: weights are compared with 0
* `G`: the event game form
* `x₀`: the start state
* `asp`: the aspiration as a function of the history
* `pol`: the law as a function of the history
* `z`: the state with its label, a history
* `hz`: the hypothesis that `z` is reached from `(x₀, [])` in the augmented form

The result is `G.IsHistory x₀ z.2 ∧ endState x₀ z.2 = z.1`. -/
theorem ofHistory_reach [Zero K] (G : EventGameForm S X K D) (x₀ : X)
    (asp : List (Move S X) → Set V) (pol : List (Move S X) → S.E → X → FinDist K S.A)
    (z : X × List (Move S X))
    (hz : Relation.ReflTransGen ((AspRule.ofHistory x₀ asp pol).form G).Succ (x₀, []) z) :
    G.IsHistory x₀ z.2 ∧ EventGameForm.endState x₀ z.2 = z.1 := by
  induction hz with
  | refl => exact ⟨trivial, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨m, hm, hsrc, hdst⟩ := hstep
    rw [AspRule.form, EventGameForm.augment_isMove] at hm
    obtain ⟨hmv, hy, hd⟩ := hm
    subst hsrc hdst
    simp only [AspRule.ofHistory] at hy hd
    rw [hd, hy]
    refine ⟨isHistory_append_singleton G _ x₀ _ ih.1 rfl ?_, endState_append_singleton _ _ _⟩
    rw [ih.2]
    simpa [Move.forget] using hmv

/-! ### The guarantee and the existence of a rule (statements) -/

section Guarantee

variable [Field K] [LinearOrder K] [AddCommGroup V] [Module K V] [IsStrictOrderedRing K]

/-- **completeness with history-dependent policies**: the feasibility set at `x₀` is the set of the
values at `(x₀, [])` of the free movers' history-dependent policies on the menu, for singleton
continuation sets (statement; task 9.2).  No hypothesis like `SourceDetermined` is needed: the
history records the source.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the arithmetic of the vectors
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `hG`: the hypothesis that `G` is well formed
* `P`: the set-valued specification: free movers, `σ`, `cm`, `κ` and continuation sets
* `hσ`: the hypothesis that `P.σ` is a policy at the draws
* `contV`: the continuation value at terminal states
* `hcont`: the hypothesis that the continuation sets are the singletons `{contV x}`
* `x₀`: the start state

The result is the equality of `P.feas x₀` with the set of the values `(AspRule.ofHistory x₀ (fun
_ => Set.univ) pol).value P contV (x₀, [])` over the history-dependent policies `pol` that are
policies at the draws. -/
theorem feas_eq_values_hist [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF)
    (P : SetSpec G V) (hσ : P.σ.IsPolicyAtDraws G) (contV : X → V)
    (hcont : ∀ x, P.cont x = {contV x}) (x₀ : X) :
    P.feas x₀ = {u | ∃ pol : List (Move S X) → StatePolicy S X K, (∀ h, (pol h).IsPolicyAtDraws G) ∧
      u = (AspRule.ofHistory x₀ (fun _ => Set.univ) pol).value P contV (x₀, [])} := by
  sorry

/-- **the guarantee** (plan Section 5.11, test case 2): if the aspiration meets the feasibility set
at `x₀`, some history-dependent policy on the menu of the free movers has its value at `x₀` in the
aspiration.  As an existence statement it needs neither memory nor propagation; it follows from
`feas_eq_values_hist`, and the convexity of the aspiration is not used.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the arithmetic of the vectors
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `hG`: the hypothesis that `G` is well formed
* `P`: the set-valued specification: free movers, `σ`, `cm`, `κ` and continuation sets
* `hσ`: the hypothesis that `P.σ` is a policy at the draws
* `contV`: the continuation value at terminal states
* `hcont`: the hypothesis that the continuation sets are the singletons `{contV x}`
* `x₀`: the start state
* `ℰ₀`: the aspiration at `x₀`
* `hmeet`: the hypothesis that `ℰ₀` meets the feasibility set `P.feas x₀`

The result is a history-dependent policy `pol`, a policy at the draws after every history, whose
value at `(x₀, [])` lies in `ℰ₀`. -/
theorem guarantee [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF) (P : SetSpec G V)
    (hσ : P.σ.IsPolicyAtDraws G) (contV : X → V) (hcont : ∀ x, P.cont x = {contV x}) (x₀ : X)
    (ℰ₀ : Set V) (hmeet : (ℰ₀ ∩ P.feas x₀).Nonempty) :
    ∃ pol : List (Move S X) → StatePolicy S X K, (∀ h, (pol h).IsPolicyAtDraws G) ∧
      (AspRule.ofHistory x₀ (fun _ => Set.univ) pol).value P contV (x₀, []) ∈ ℰ₀ := by
  obtain ⟨u, hu, hf⟩ := hmeet
  rw [feas_eq_values_hist hG P hσ contV hcont x₀] at hf
  obtain ⟨pol, hpol, rfl⟩ := hf
  exact ⟨pol, hpol, hu⟩

/-- **a rule that propagates inside a self-supporting family**: for every non-empty aspiration
inside the family's set at `x₀` there is a rule, with aspiration sets as labels, whose value lies
in the aspiration (statement; from the three existence statements of the splits and
`AspRule.value_mem`; task 9.2).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the arithmetic of the vectors
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `hG`: the hypothesis that `G` is well formed
* `P`: the set-valued specification
* `hσ`: the hypothesis that `P.σ` is a policy at the draws
* `contV`: the continuation value at terminal states
* `hcont`: the hypothesis that the continuation sets are the singletons `{contV x}`
* `F`: the family of sets, at the states, the pending moves and the actions
* `hF`: the hypothesis that `F` is self-supporting for `P`
* `hst`, `hpend`, `hact`: the hypotheses that the sets of `F` are convex
* `x₀`: the start state
* `ℰ`: the aspiration at `x₀`
* `hℰ`: the hypothesis `ℰ ⊆ F.st x₀`
* `hne`: the hypothesis that `ℰ` is not empty

The result is a rule `r` with labels `Set V`, `r.mean = id`, on the menus of `G`, with
`r.value P contV (x₀, ℰ) ∈ ℰ`. -/
theorem exists_rule [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF) (P : SetSpec G V)
    (hσ : P.σ.IsPolicyAtDraws G) (contV : X → V) (hcont : ∀ x, P.cont x = {contV x})
    {F : Family G V} (hF : P.SelfSupporting F) (hst : ∀ x, Convex K (F.st x))
    (hpend : ∀ x e y, Convex K (F.pend x e y)) (hact : ∀ x e y a, Convex K (F.act x e y a))
    (x₀ : X) (ℰ : Set V) (hℰ : ℰ ⊆ F.st x₀) (hne : ℰ.Nonempty) :
    ∃ r : AspRule S X K V (Set V), r.mean = id ∧ r.OnMenu G ∧ r.value P contV (x₀, ℰ) ∈ ℰ := by
  sorry

end Guarantee

end Aspiration

/-! ### Route A: the rule writes memory as part of its action (L3) -/

/-- the menus of `GameSig.withMemory` pair every action of every mover with every memory.

* `S`: the signature
* `Mem`: the memory type
* `[DecidableEq Mem]`: the equality test of memories that `withMemory` needs
* `mems`: the list of the memories
* `e`: the event type
* `b`: the information state

The result is `|(S.withMemory Mem mems).menu e b| = |S.menu e b| · |mems|`. -/
theorem GameSig.withMemory_menu_length (S : GameSig) (Mem : Type) [DecidableEq Mem]
    (mems : List Mem) (e : S.E) (b : S.B) :
    ((S.withMemory Mem mems).menu e b).length = (S.menu e b).length * mems.length :=
  List.length_product _ _

/-- **finding for L3**: a form over `GameSig.withMemory` with a charged draw of a chance move is
well-formed only if the memory list has exactly one element (`WF.chance_forced`).  The variant
`GameSig.withMemoryFor` of the core (ruling 76; it came from this file) keeps the menus of the
movers without memory (`GameSig.withMemoryFor_menu_length`), and the rest of this section uses
it.

* `K`: the scalars
* `D`: the type of the laws of waiting times
* `S`: the signature
* `Mem`: the memory type
* `[DecidableEq Mem]`: the equality test of memories
* `mems`: the list of the memories
* `X'`: the states of the form
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and the order in which `WF` is stated
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G'`: the form over `S.withMemory Mem mems`
* `x`: the state
* `p`: the draw at `x`
* `hp`: the hypothesis that the draw law at `x` charges `p`
* `hch`: the hypothesis that the owner of `p.1` is chance
* `hm`: the hypothesis `mems.length ≠ 1`

The result is `¬ G'.WF`. -/
theorem GameSig.withMemory_not_wf (S : GameSig) (Mem : Type) [DecidableEq Mem] (mems : List Mem)
    {X' : Type} [Semiring K] [PartialOrder K] [WaitWF D]
    (G' : EventGameForm (S.withMemory Mem mems) X' K D) (x : X') (p : S.E × X')
    (hp : (G'.pre x).Charges p) (hch : S.kind (S.owner p.1) = Kind.chance)
    (hm : mems.length ≠ 1) : ¬ G'.WF := by
  intro hG
  have h1 := hG.chance_forced x p hp hch
  have h2 := GameSig.withMemory_menu_length S Mem mems p.1 (G'.infoAt p.1 p.2)
  exact hm (Nat.eq_one_of_mul_eq_one_left (h2.symm.trans h1))

/-- **the form whose actions write memory**: the landing writes the memory carried by the action
of a mover in `who`; after a move of another mover it applies the update `other`, which is part of
the model (for example the identity, or appending the move to a record).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `G`: the underlying form
* `who`: the movers whose actions carry the memory
* `Mem`: the memory type
* `[DecidableEq Mem]`: the equality test of memories
* `mems`: the list of the memories that can be written
* `μ₀`: the default memory of the actions of the other movers
* `other`: the memory update after a move of another mover, from the memory, the event type, the
  pre-event state, the action and the landing state

The result is an event game form over `S.withMemoryFor who Mem mems μ₀` with states `X × Mem`. -/
def EventGameForm.writeMem (G : EventGameForm S X K D) (who : S.M → Bool) {Mem : Type}
    [DecidableEq Mem] (mems : List Mem) (μ₀ : Mem) (other : Mem → S.E → X → S.A → X → Mem) :
    EventGameForm (S.withMemoryFor who Mem mems μ₀) (X × Mem) K D where
  info i z := G.info i z.1
  pre z := (G.pre z.1).map fun p => (p.1, (p.2, z.2))
  land e z a := (G.land e z.1 a.1).map fun x' =>
    (x', if who (S.owner e) then a.2 else other z.2 e z.1 a.1 x')
  hold m := G.hold m.forgetMem
  wp e z := G.wp e z.1
  rank z := G.rank z.1

namespace EventGameForm

variable (G : EventGameForm S X K D) (who : S.M → Bool) {Mem : Type} [DecidableEq Mem]
  (mems : List Mem) (μ₀ : Mem) (other : Mem → S.E → X → S.A → X → Mem)

/-- the moves of the form that writes memory project to moves of the underlying form, when the
actions of the menu project to actions of the menu.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `G`: the underlying form
* `who`: the movers whose actions carry the memory
* `Mem`: the memory type
* `[DecidableEq Mem]`: the equality test of memories
* `mems`: the list of the memories
* `μ₀`: the default memory of the other movers' actions
* `other`: the memory update after a move of another mover
* `[Zero K]`: weights are compared with 0
* `m`: the move of the form that writes memory
* `hm`: the hypothesis that `m` is a move of `G.writeMem who mems μ₀ other`

The result is `G.IsMove m.forgetMem`. -/
theorem writeMem_isMove [Zero K] (m : Move (S.withMemoryFor who Mem mems μ₀) (X × Mem))
    (hm : (G.writeMem who mems μ₀ other).IsMove m) : G.IsMove m.forgetMem := by
  obtain ⟨⟨x, μ⟩, e, ⟨y, μ'⟩, ⟨a, ν⟩, ⟨x', μ''⟩⟩ := m
  obtain ⟨hp, ha, hx⟩ := hm
  simp only [writeMem, FinDist.charges_map_iff, Prod.mk.injEq] at hp hx
  obtain ⟨q, hq, rfl, rfl, rfl⟩ := hp
  obtain ⟨x₁, hx₁, rfl, -⟩ := hx
  refine ⟨hq, ?_, hx₁⟩
  simp only [menuAt, infoAt, writeMem] at ha
  split_ifs at ha
  · exact (List.mem_product.1 ha).1
  · obtain ⟨b, hb, hbe⟩ := List.mem_map.1 ha
    simp only [Prod.mk.injEq] at hbe
    exact hbe.1 ▸ hb

/-- the rank law carries over to the form that writes memory.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `G`: the underlying form
* `who`: the movers whose actions carry the memory
* `Mem`: the memory type
* `[DecidableEq Mem]`: the equality test of memories
* `mems`: the list of the memories
* `μ₀`: the default memory of the other movers' actions
* `other`: the memory update after a move of another mover
* `[Zero K]`: weights are compared with 0
* `hG`: the hypothesis that `G` satisfies the rank law

The result is `(G.writeMem who mems μ₀ other).RankLaw`. -/
theorem writeMem_rankLaw [Zero K] (hG : G.RankLaw) : (G.writeMem who mems μ₀ other).RankLaw :=
  fun m hm => hG m.forgetMem (G.writeMem_isMove who mems μ₀ other m hm)

end EventGameForm

namespace Aspiration

open EventGameForm

/-- **a rule that writes memory as part of its action**: the paper's policy
`π : M × S → Δ(A × M)` (Section 2, "Policy"), a law on pairs of an action and a next memory at the
free movers' moves.

* `S`: the signature of the event game form
* `X`: the states
* `K`: the scalars, the probabilities of the law
* `Mem`: the memory type

The result is the type of such rules. -/
structure MemRule (S : GameSig) (X K Mem : Type) where
  /-- the law on pairs of an action and the memory to be written -/
  pol : Mem → S.E → X → FinDist K (S.A × Mem)

namespace MemRule

variable {Mem : Type} [DecidableEq Mem] (r : MemRule S X K Mem) (who : S.M → Bool)
  (mems : List Mem) (μ₀ : Mem)

/-- the policy on the form that writes memory: the rule at the moves of `who`, and `σ` with the
memory `μ₀` elsewhere.

* `S`, `X`, `K`, `Mem`: the signature, the states, the scalars and the memory type
* `[DecidableEq Mem]`: the equality test of memories
* `r`: the rule
* `who`: the movers at whose moves the rule acts
* `mems`: the list of the memories
* `μ₀`: the memory written by the other movers' actions
* `σ`: the state policy of the other movers

The result is a state policy on the form that writes memory. -/
def policy (σ : StatePolicy S X K) :
    StatePolicy (S.withMemoryFor who Mem mems μ₀) (X × Mem) K :=
  fun e z => if who (S.owner e) then r.pol z.2 e z.1 else (σ e z.1).map fun a => (a, μ₀)

/-- the rule charges only actions of the menu, with memories of the list.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Mem`: the memory type
* `r`: the rule
* `mems`: the list of the memories
* `[Zero K]`: weights are compared with 0
* `G`: the form whose menus are meant

The result is the proposition `∀ μ e y a, (r.pol μ e y).Charges a → a.1 ∈ G.menuAt e y ∧ a.2 ∈
mems`. -/
def OnMenu [Zero K] (G : EventGameForm S X K D) : Prop :=
  ∀ μ e y a, (r.pol μ e y).Charges a → a.1 ∈ G.menuAt e y ∧ a.2 ∈ mems

/-- the policy of a rule on the menus is on the menus of the form that writes memory.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Mem`: the memory type
* `[DecidableEq Mem]`: the equality test of memories
* `r`: the rule
* `who`: the movers at whose moves the rule acts
* `mems`: the list of the memories
* `μ₀`: the memory of the other movers' actions
* `[Zero K]`: weights are compared with 0
* `G`: the underlying form
* `other`: the memory update after a move of another mover
* `σ`: the state policy of the other movers
* `hr`: the hypothesis `r.OnMenu mems G`
* `hσ`: the hypothesis that `σ` is on the menus of `G`

The result is `(r.policy who mems μ₀ σ).OnMenu (G.writeMem who mems μ₀ other)`. -/
theorem policy_onMenu [Zero K] (G : EventGameForm S X K D)
    (other : Mem → S.E → X → S.A → X → Mem) (σ : StatePolicy S X K) (hr : r.OnMenu mems G)
    (hσ : σ.OnMenu G) : (r.policy who mems μ₀ σ).OnMenu (G.writeMem who mems μ₀ other) := by
  intro e z a ha
  simp only [EventGameForm.menuAt, EventGameForm.infoAt, EventGameForm.writeMem]
  simp only [policy] at ha
  split_ifs with hw
  · simp only [hw, ↓reduceIte] at ha
    exact List.mem_product.2 (hr _ _ _ a ha)
  · simp only [hw, Bool.false_eq_true, ↓reduceIte] at ha
    obtain ⟨b, hb, rfl⟩ := FinDist.charges_map_iff.1 ha
    exact List.mem_map.2 ⟨b, hσ _ _ b hb, rfl⟩

variable [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]

/-- **the value of the rule** on the form that writes memory.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `Mem`: the memory type
* `[DecidableEq Mem]`: the equality test of memories
* `r`: the rule
* `who`: the movers at whose moves the rule acts
* `mems`: the list of the memories
* `μ₀`: the memory of the other movers' actions
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the weights
  and of the vectors
* `G`: the underlying form
* `P`: the set-valued specification (`σ`, `cm`, `κ`)
* `other`: the memory update after a move of another mover
* `contV`: the continuation value at terminal states

The result is the function on `X × Mem` (its unnamed argument is the state with its memory), the
value of the linear staged recursion from the stage 0, in `V`. -/
def value {G : EventGameForm S X K D} (P : SetSpec G V) (other : Mem → S.E → X → S.A → X → Mem)
    (contV : X → V) : X × Mem → V :=
  (Staged.linear (G.writeMem who mems μ₀ other) (r.policy who mems μ₀ P.σ)
    (fun m => P.cm m.forgetMem) (fun m => P.κ m.forgetMem) fun z => contV z.1).value 0

/-- **defining equation** of the value of a rule that writes memory.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `Mem`: the memory type
* `[DecidableEq Mem]`: the equality test of memories
* `r`: the rule
* `who`: the movers at whose moves the rule acts
* `mems`: the list of the memories
* `μ₀`: the memory of the other movers' actions
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the weights
  and of the vectors
* `G`: the underlying form
* `P`: the set-valued specification
* `other`: the memory update after a move of another mover
* `contV`: the continuation value at terminal states
* `hG`: the hypothesis that `G` satisfies the rank law
* `hr`: the hypothesis `r.OnMenu mems G`
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`
* `z`: the state with its memory

The result is the equation of `r.value who mems μ₀ P other contV z` with one step of the linear
recursion applied to the value. -/
theorem value_eq {G : EventGameForm S X K D} (P : SetSpec G V)
    (other : Mem → S.E → X → S.A → X → Mem) (contV : X → V) (hG : G.RankLaw)
    (hr : r.OnMenu mems G) (hσ : P.σ.OnMenu G) (z : X × Mem) :
    r.value who mems μ₀ P other contV z
      = (Staged.linear (G.writeMem who mems μ₀ other) (r.policy who mems μ₀ P.σ)
          (fun m => P.cm m.forgetMem) (fun m => P.κ m.forgetMem) fun z => contV z.1).step z
          (r.value who mems μ₀ P other contV) :=
  Staged.value_eq (G.writeMem_rankLaw who mems μ₀ other hG)
    (Staged.linear_local _ _ (r.policy_onMenu who mems μ₀ G other P.σ hr hσ) _ _ _) 0 z

end MemRule

/-! ### The example: a rule that reaches the aspiration (3/4, 1/2) (specification Section 6) -/

namespace Ex

/-- the labels of the example: singleton aspirations.
It has no parameters; the result is the type of the four labels. -/
inductive Lab
  /-- the start label, meaning the aspiration `{(3/4, 1/2)}` -/
  | start
  /-- the label after `l`, meaning `{(1/2, 1/2)}` -/
  | half
  /-- the label after `r`, meaning `{(1, 1/2)}` -/
  | right
  /-- the label at the terminal states, meaning `{0}` -/
  | zero
  deriving DecidableEq, Repr

/-- the rule: at both decisions `l` and `r` with probability 1/2 each; after `l` at `s0` the
aspiration is `(1/2, 1/2)` at `s1`, after `r` it is `(1, 1/2)` at `s2`, and `0` at the terminal
states.
It has no parameters; the result is an aspiration rule on the example's form over ℚ, with values
in `ℚ × ℚ` and labels `Lab`. -/
def rule : AspRule sig St ℚ (ℚ × ℚ) Lab where
  mean := fun
    | .start => {(3 / 4, 1 / 2)}
    | .half => {(1 / 2, 1 / 2)}
    | .right => {(1, 1 / 2)}
    | .zero => {0}
  pol := fun _ e _ =>
    match e with
    | .eA => ⟨[(.l, 1 / 2), (.r, 1 / 2)]⟩
    | .eC => FinDist.pure .go
  updDraw := fun ℓ _ _ _ => ℓ
  updLand := fun _ _ y a _ =>
    match y, a with
    | .s0, .l => .half
    | .s0, .r => .right
    | _, _ => .zero

/-- the value of the rule at `s0` with the label `start`, computed by the kernel on the augmented
form.
It has no parameters. -/
theorem rule_value : rule.value spec (fun _ => 0) (.s0, .start) = (3 / 4, 1 / 2) := by
  decide +kernel

/-- so the value lies in the aspiration of the start label.
It has no parameters. -/
theorem rule_value_mem : rule.value spec (fun _ => 0) (.s0, .start) ∈ rule.mean .start := by
  rw [rule_value]
  rfl

/-- the value lies in the feasibility set at `s0` (`Ex.feas_s0`): it is the combination of the
vertices `(1, 1/2)`, `(1, 0)` and `(0, 1)` with the weights 1/2, 1/4 and 1/4.
It has no parameters. -/
theorem rule_value_feas : rule.value spec (fun _ => 0) (.s0, .start) ∈ spec.feas .s0 := by
  rw [rule_value, feas_s0]
  have hc := convex_convexHull ℚ (gset [((1 : ℚ), (0 : ℚ)), (0, 1), (1, 1 / 2)])
  have h1 : ((1 : ℚ), (0 : ℚ)) ∈ convexHull ℚ (gset [((1 : ℚ), (0 : ℚ)), (0, 1), (1, 1 / 2)]) :=
    subset_convexHull ℚ _ (by simp [gset])
  have h2 : ((0 : ℚ), (1 : ℚ)) ∈ convexHull ℚ (gset [((1 : ℚ), (0 : ℚ)), (0, 1), (1, 1 / 2)]) :=
    subset_convexHull ℚ _ (by simp [gset])
  have h3 : ((1 : ℚ), (1 / 2 : ℚ)) ∈ convexHull ℚ (gset [((1 : ℚ), (0 : ℚ)), (0, 1), (1, 1 / 2)]) :=
    subset_convexHull ℚ _ (by simp [gset])
  have h12 := hc h1 h2 (by norm_num : (0 : ℚ) ≤ 1 / 2) (by norm_num : (0 : ℚ) ≤ 1 / 2)
    (by norm_num)
  have h123 := hc h12 h3 (by norm_num : (0 : ℚ) ≤ 1 / 2) (by norm_num : (0 : ℚ) ≤ 1 / 2)
    (by norm_num)
  convert h123 using 1
  ext <;> norm_num

end Ex

end Aspiration

end SafeAgents
