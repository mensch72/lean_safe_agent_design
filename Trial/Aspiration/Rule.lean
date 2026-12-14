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
  the variant `GameSig.withMemoryFor` pairs only the free movers' actions; `writeMem`,
  `writeMem_rankLaw`, `MemRule` with `value_eq`.
* **Example.**  `Ex.rule` reaches the aspiration `(3/4, 1/2)` (`Ex.rule_value` by the kernel,
  `Ex.rule_value_mem`, `Ex.rule_value_feas`).
-/

namespace SafeAgents

open Pointwise

variable {S : GameSig} {X K D V : Type}

/-! ### A form augmented by a memory type (route M) -/

/-- the move of the underlying form -/
def Move.forget {Mem : Type} (m : Move S (X × Mem)) : Move S X :=
  ⟨m.src.1, m.e, m.y.1, m.a, m.dst.1⟩

/-- **the form augmented by a memory type**: the memory is written at the draw (`updDraw`, which
reads the source, the event type and the pre-event state) and at the landing (`updLand`, which
reads the event type, the pre-event state, the action and the landing state); information maps,
menus, waiting laws, waypoint flags and rank are those of the underlying state.  The memory is not
in the information states, so a rule on it is a state policy of this form (question D11). -/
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

theorem augment_menuAt (e : S.E) (z : X × Mem) :
    (G.augment updDraw updLand).menuAt e z = G.menuAt e z.1 := rfl

theorem augment_isTerminal (z : X × Mem) :
    (G.augment updDraw updLand).isTerminal z = G.isTerminal z.1 := by
  simp [isTerminal, augment, FinDist.map]

/-- the moves of the augmented form: a move of the underlying form, with the memory written by
the two updates -/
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

/-- the rank law carries over to the augmented form -/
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
the label and the action (the merged deterministic update; question C26). -/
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

/-- the rule charges only actions of the menu -/
def OnMenu [Zero K] (G : EventGameForm S X K D) : Prop :=
  ∀ ℓ e y a, (r.pol ℓ e y).Charges a → a ∈ G.menuAt e y

/-- the policy of the rule on the augmented form: the rule at the free movers' moves, `σ`
elsewhere -/
def policy (free : S.M → Bool) (σ : StatePolicy S X K) : StatePolicy S (X × Λ) K :=
  fun e z => if free (S.owner e) then r.pol z.2 e z.1 else σ e z.1

/-- the augmented form of the rule -/
def form (G : EventGameForm S X K D) : EventGameForm S (X × Λ) K D := G.augment r.updDraw r.updLand

variable [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]

/-- the linear recursion of the rule on the augmented form, with the contributions and factors of
`P` and the continuation value `contV` -/
def lin {G : EventGameForm S X K D} (P : Aspiration.SetSpec G V) (contV : X → V) :
    Staged (r.form G) V V V :=
  Staged.linear (r.form G) (r.policy P.free P.σ) (fun m => P.cm m.forget) (fun m => P.κ m.forget)
    fun z => contV z.1

/-- **the value of the rule** at a state with a label -/
def value {G : EventGameForm S X K D} (P : Aspiration.SetSpec G V) (contV : X → V) : X × Λ → V :=
  (r.lin P contV).value 0

omit [LinearOrder K] [AddCommGroup V] [Module K V] in
theorem policy_onMenu {G : EventGameForm S X K D} (σ : StatePolicy S X K) (free : S.M → Bool)
    (hr : r.OnMenu G) (hσ : σ.OnMenu G) : (r.policy free σ).OnMenu (r.form G) := by
  intro e z a ha
  simp only [policy] at ha
  split_ifs at ha
  · exact hr _ _ _ a ha
  · exact hσ _ _ a ha

/-- **defining equation** of the value of the rule -/
theorem value_eq {G : EventGameForm S X K D} (P : Aspiration.SetSpec G V) (contV : X → V)
    (hG : G.RankLaw) (hr : r.OnMenu G) (hσ : P.σ.OnMenu G) (z : X × Λ) :
    r.value P contV z = (r.lin P contV).step z (r.value P contV) :=
  Staged.value_eq (G.augment_rankLaw r.updDraw r.updLand hG)
    (Staged.linear_local _ _ (r.policy_onMenu P.σ P.free hr hσ) _ _ _) 0 z

/-- **the splits of the rule** at a state `x` with the label `ℓ`: at a terminal state the
continuation value lies in the aspiration; the draw splits the aspiration over the pending moves;
the move and the landing split the aspiration of the pending move over the actions and landing
states (under the rule at a free mover's move, under `σ` at another mover's move) -/
structure Splits {G : EventGameForm S X K D} (P : Aspiration.SetSpec G V) (contV : X → V) (x : X)
    (ℓ : Λ) : Prop where
  term : G.isTerminal x = true → contV x ∈ r.mean ℓ
  draw : G.isTerminal x = false →
    (G.pre x).setSum (fun p => r.mean (r.updDraw ℓ x p.1 p.2)) ⊆ r.mean ℓ
  move : ∀ p, (G.pre x).Charges p →
    (r.policy P.free P.σ p.1 (p.2, r.updDraw ℓ x p.1 p.2)).setSum (fun a =>
      (G.land p.1 p.2 a).setSum fun x' =>
        {P.cm ⟨x, p.1, p.2, a, x'⟩} + P.κ ⟨x, p.1, p.2, a, x'⟩ •
          r.mean (r.updLand (r.updDraw ℓ x p.1 p.2) p.1 p.2 a x'))
      ⊆ r.mean (r.updDraw ℓ x p.1 p.2)

/-- **The invariant theorem** (the correctness of the paper's Algorithm 1 with explicit stages:
"Feasibility of aspirations is maintained as an invariant", Section 3): if a predicate on pairs
of a state and a label implies the splits and is kept along every move, the value of the rule lies
in the meaning of the label wherever the predicate holds. -/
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
are functions of the history -/
def AspRule.ofHistory (x₀ : X) (asp : List (Move S X) → Set V)
    (pol : List (Move S X) → S.E → X → FinDist K S.A) : AspRule S X K V (List (Move S X)) where
  mean := asp
  pol := pol
  updDraw h _ _ _ := h
  updLand h e y a x' := h ++ [⟨EventGameForm.endState x₀ h, e, y, a, x'⟩]

/-- the free movers' record of a history: the pre-event and landing states of every move, and the
action where the mover is free -/
def ownView (free : S.M → Bool) (h : List (Move S X)) : List (X × X × Option S.A) :=
  h.map fun m => (m.y, m.dst, if free (S.owner m.e) then some m.a else none)

/-- the aspiration and the law read only the free movers' record of states and own actions -/
def ReadsOwnRecord (free : S.M → Bool) (asp : List (Move S X) → Set V)
    (pol : List (Move S X) → S.E → X → FinDist K S.A) : Prop :=
  ∀ h h', ownView free h = ownView free h' → asp h = asp h' ∧ pol h = pol h'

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

theorem endState_append_singleton (x₀ : X) (h : List (Move S X)) (m : Move S X) :
    EventGameForm.endState x₀ (h ++ [m]) = m.dst := by
  simp [EventGameForm.endState]

/-- **the labels reached from `(x₀, [])` are histories from `x₀` that end at the state**; so they
are finitely many, and an index into them is an equivalent label -/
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
history records the source. -/
theorem feas_eq_values_hist [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF)
    (P : SetSpec G V) (hσ : P.σ.IsPolicyAtDraws G) (contV : X → V)
    (hcont : ∀ x, P.cont x = {contV x}) (x₀ : X) :
    P.feas x₀ = {u | ∃ pol : List (Move S X) → StatePolicy S X K, (∀ h, (pol h).IsPolicyAtDraws G) ∧
      u = (AspRule.ofHistory x₀ (fun _ => Set.univ) pol).value P contV (x₀, [])} := by
  sorry

/-- **the guarantee** (plan Section 5.11, test case 2): if the aspiration meets the feasibility set
at `x₀`, some history-dependent policy on the menu of the free movers has its value at `x₀` in the
aspiration.  As an existence statement it needs neither memory nor propagation; it follows from
`feas_eq_values_hist`, and the convexity of the aspiration is not used. -/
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
`AspRule.value_mem`; task 9.2) -/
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

/-- the menus of `GameSig.withMemory` pair every action of every mover with every memory -/
theorem GameSig.withMemory_menu_length (S : GameSig) (Mem : Type) [DecidableEq Mem]
    (mems : List Mem) (e : S.E) (b : S.B) :
    ((S.withMemory Mem mems).menu e b).length = (S.menu e b).length * mems.length :=
  List.length_product _ _

/-- **finding for L3**: a form over `GameSig.withMemory` with a charged draw of a chance move is
well-formed only if the memory list has exactly one element (`WF.chance_forced`) -/
theorem GameSig.withMemory_not_wf (S : GameSig) (Mem : Type) [DecidableEq Mem] (mems : List Mem)
    {X' : Type} [Semiring K] [PartialOrder K] [WaitWF D]
    (G' : EventGameForm (S.withMemory Mem mems) X' K D) (x : X') (p : S.E × X')
    (hp : (G'.pre x).Charges p) (hch : S.kind (S.owner p.1) = Kind.chance)
    (hm : mems.length ≠ 1) : ¬ G'.WF := by
  intro hG
  have h1 := hG.chance_forced x p hp hch
  have h2 := GameSig.withMemory_menu_length S Mem mems p.1 (G'.infoAt p.1 p.2)
  exact hm (Nat.eq_one_of_mul_eq_one_left (h2.symm.trans h1))

/-- **the variant of the trial**: only the actions of the movers in `who` are paired with the
memories of `mems`; the actions of the other movers carry `μ₀`.  No core change: `GameSig` is a
plain structure. -/
@[reducible] def GameSig.withMemoryFor (S : GameSig) (who : S.M → Bool) (Mem : Type)
    [DecidableEq Mem] (mems : List Mem) (μ₀ : Mem) : GameSig :=
  { S with
    A := S.A × Mem
    decA := inferInstance
    menu := fun e b =>
      if who (S.owner e) then (S.menu e b).product mems else (S.menu e b).map fun a => (a, μ₀) }

/-- in the variant the menus of the other movers keep their length, so chance stays forced -/
theorem GameSig.withMemoryFor_menu_length (S : GameSig) (who : S.M → Bool) (Mem : Type)
    [DecidableEq Mem] (mems : List Mem) (μ₀ : Mem) (e : S.E) (b : S.B)
    (h : who (S.owner e) = false) :
    ((S.withMemoryFor who Mem mems μ₀).menu e b).length = (S.menu e b).length := by
  simp [h]

/-- the move of the underlying form of a form over the variant -/
def Move.forgetMem {who : S.M → Bool} {Mem : Type} [DecidableEq Mem] {mems : List Mem} {μ₀ : Mem}
    (m : Move (S.withMemoryFor who Mem mems μ₀) (X × Mem)) : Move S X :=
  ⟨m.src.1, m.e, m.y.1, m.a.1, m.dst.1⟩

/-- **the form whose actions write memory**: the landing writes the memory carried by the action
of a mover in `who`; after a move of another mover it applies the update `other`, which is part of
the model (for example the identity, or appending the move to a record) -/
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
actions of the menu project to actions of the menu -/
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

/-- the rank law carries over to the form that writes memory -/
theorem writeMem_rankLaw [Zero K] (hG : G.RankLaw) : (G.writeMem who mems μ₀ other).RankLaw :=
  fun m hm => hG m.forgetMem (G.writeMem_isMove who mems μ₀ other m hm)

end EventGameForm

namespace Aspiration

open EventGameForm

/-- **a rule that writes memory as part of its action**: the paper's policy
`π : M × S → Δ(A × M)` (Section 2, "Policy"), a law on pairs of an action and a next memory at the
free movers' moves -/
structure MemRule (S : GameSig) (X K Mem : Type) where
  /-- the law on pairs of an action and the memory to be written -/
  pol : Mem → S.E → X → FinDist K (S.A × Mem)

namespace MemRule

variable {Mem : Type} [DecidableEq Mem] (r : MemRule S X K Mem) (who : S.M → Bool)
  (mems : List Mem) (μ₀ : Mem)

/-- the policy on the form that writes memory: the rule at the moves of `who`, and `σ` with the
memory `μ₀` elsewhere -/
def policy (σ : StatePolicy S X K) :
    StatePolicy (S.withMemoryFor who Mem mems μ₀) (X × Mem) K :=
  fun e z => if who (S.owner e) then r.pol z.2 e z.1 else (σ e z.1).map fun a => (a, μ₀)

/-- the rule charges only actions of the menu, with memories of the list -/
def OnMenu [Zero K] (G : EventGameForm S X K D) : Prop :=
  ∀ μ e y a, (r.pol μ e y).Charges a → a.1 ∈ G.menuAt e y ∧ a.2 ∈ mems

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

/-- **the value of the rule** on the form that writes memory -/
def value {G : EventGameForm S X K D} (P : SetSpec G V) (other : Mem → S.E → X → S.A → X → Mem)
    (contV : X → V) : X × Mem → V :=
  (Staged.linear (G.writeMem who mems μ₀ other) (r.policy who mems μ₀ P.σ)
    (fun m => P.cm m.forgetMem) (fun m => P.κ m.forgetMem) fun z => contV z.1).value 0

/-- **defining equation** of the value of a rule that writes memory -/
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

/-- the labels of the example: singleton aspirations -/
inductive Lab | start | half | right | zero
  deriving DecidableEq, Repr

/-- the rule: at both decisions `l` and `r` with probability 1/2 each; after `l` at `s0` the
aspiration is `(1/2, 1/2)` at `s1`, after `r` it is `(1, 1/2)` at `s2`, and `0` at the terminal
states -/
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
form -/
theorem rule_value : rule.value spec (fun _ => 0) (.s0, .start) = (3 / 4, 1 / 2) := by
  decide +kernel

/-- so the value lies in the aspiration of the start label -/
theorem rule_value_mem : rule.value spec (fun _ => 0) (.s0, .start) ∈ rule.mean .start := by
  rw [rule_value]
  rfl

/-- the value lies in the feasibility set at `s0` (`Ex.feas_s0`): it is the combination of the
vertices `(1, 1/2)`, `(1, 0)` and `(0, 1)` with the weights 1/2, 1/4 and 1/4 -/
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
