import Trial.Resp.ApplyPlay
import Trial.Resp.Recall

/-!
# Trial: complete information of a group, in the model and in the tree view (task 4.2)

Theorems of the library that need complete information of a group ask that every label of the group
occurs at most once in the tree (`T.countLabel y ≤ 1`).  This file derives this from the model:

* `marks_unique`: in a tree without unary nodes an event marks at most one node;
* `CompleteInformationAtDraws`: at the moves of the group the label determines the history before
  the move **and** the pre-event state of the draw; it implies `CompleteInformation` of
  `Trial/Resp/Recall.lean`, which asks for the history only;
* `label_unique_of_completeInformation`: then every label of the group is at one node of the tree
  view at most;
* `not_CompleteInformationCounts`: `CompleteInformation` alone does not give this: in the model
  `TwoDraws` a player cannot tell two draws after the same history apart, and the label is at two
  nodes.
-/

namespace SafeAgents.Resp

/-! ### An event marks one node at most -/

section Tree

variable {K : Type} {Sg : Responsibility.Sig} {O : Type}

/-- every tree has a leaf.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes

For a tree `t` (the unnamed argument), the result is a position `q` of `t` and an outcome `o` with
`q.outcome? = some o`. -/
theorem exists_leaf : ∀ t : Responsibility.GTree Sg O K,
    ∃ (q : Responsibility.Path t) (o : O), q.outcome? = some o
  | .outcome o => ⟨.here, o, rfl⟩
  | .decision y child => by
      obtain ⟨q, o, h⟩ := exists_leaf (child (Sg.act y).default)
      exact ⟨.cons (.dec (Sg.act y).default) q, o, h⟩
  | .ambiguity ι child => by
      obtain ⟨q, o, h⟩ := exists_leaf (child ι.default)
      exact ⟨.cons (.amb ι.default) q, o, h⟩
  | .chance ι w child => by
      obtain ⟨q, o, h⟩ := exists_leaf (child ι.default)
      exact ⟨.cons (.chn ι.default) q, o, h⟩

/-- an index type with at least two elements has an element different from a given one.

* `ι`: the shape of the index type
* `h`: the hypothesis that its enumeration has at least two entries
* `a`: an element

The result is an element `b` with `b ≠ a`. -/
theorem exists_ne_of_two_le {ι : Responsibility.Ix} (h : 2 ≤ ι.elems.length) (a : ι.T) :
    ∃ b, b ≠ a := by
  by_contra hne
  have hall : ∀ b, b = a := fun b => by
    by_contra hb
    exact hne ⟨b, hb⟩
  have h0 : 0 < ι.elems.length := by omega
  have h1 : 1 < ι.elems.length := by omega
  have h2 : ι.elems[0] = ι.elems[1] := (hall _).trans (hall _).symm
  exact absurd ((List.Nodup.getElem_inj_iff (nodup_elems ι)).1 h2) (by omega)

/-- **an event marks one node at most** in a tree without unary nodes.

* `K`, `Sg`, `O`: the scalars, the tree signature and the outcomes
* `P`: the event
* `t`: the tree
* `q`, `q'`: two positions of `t`

With the hypotheses `t.NoUnary`, `Marks P q` and `Marks P q'` (the unnamed arguments), the result
is `q = q'`. -/
theorem marks_unique {P : O → Prop} : ∀ {t : Responsibility.GTree Sg O K}
    (q q' : Responsibility.Path t), t.NoUnary → Marks P q → Marks P q' → q = q'
  | _, .here, .here, _, _, _ => rfl
  | .decision _ child, .here, .cons (.dec a) q', hu, h, h' => by
      obtain ⟨b, hb⟩ := exists_ne_of_two_le hu.1 a
      obtain ⟨p, o, hp⟩ := exists_leaf (child b)
      exact absurd (h.1 (.cons (.dec b) p) o hp) (h'.2.1 b hb p o hp)
  | .ambiguity _ child, .here, .cons (.amb a) q', hu, h, h' => by
      obtain ⟨b, hb⟩ := exists_ne_of_two_le hu.1 a
      obtain ⟨p, o, hp⟩ := exists_leaf (child b)
      exact absurd (h.1 (.cons (.amb b) p) o hp) (h'.2.1 b hb p o hp)
  | .chance _ _ child, .here, .cons (.chn a) q', hu, h, h' => by
      obtain ⟨b, hb⟩ := exists_ne_of_two_le hu.1 a
      obtain ⟨p, o, hp⟩ := exists_leaf (child b)
      exact absurd (h.1 (.cons (.chn b) p) o hp) (h'.2.1 b hb p o hp)
  | .decision _ child, .cons (.dec a) q, .here, hu, h, h' => by
      obtain ⟨b, hb⟩ := exists_ne_of_two_le hu.1 a
      obtain ⟨p, o, hp⟩ := exists_leaf (child b)
      exact absurd (h'.1 (.cons (.dec b) p) o hp) (h.2.1 b hb p o hp)
  | .ambiguity _ child, .cons (.amb a) q, .here, hu, h, h' => by
      obtain ⟨b, hb⟩ := exists_ne_of_two_le hu.1 a
      obtain ⟨p, o, hp⟩ := exists_leaf (child b)
      exact absurd (h'.1 (.cons (.amb b) p) o hp) (h.2.1 b hb p o hp)
  | .chance _ _ child, .cons (.chn a) q, .here, hu, h, h' => by
      obtain ⟨b, hb⟩ := exists_ne_of_two_le hu.1 a
      obtain ⟨p, o, hp⟩ := exists_leaf (child b)
      exact absurd (h'.1 (.cons (.chn b) p) o hp) (h.2.1 b hb p o hp)
  | .decision _ _, .cons (.dec a) q, .cons (.dec b) q', hu, h, h' => by
      by_cases hab : a = b
      · subst hab
        exact congrArg (Responsibility.Path.cons (.dec a))
          (marks_unique q q' (hu.2 a) ⟨h.1, h.2.2⟩ ⟨h'.1, h'.2.2⟩)
      · obtain ⟨p, o, hp⟩ := exists_leaf q.subtree
        exact absurd (h.1 p o hp) (h'.2.1 a hab (q.append p) o ((outcome_append q p).trans hp))
  | .ambiguity _ _, .cons (.amb a) q, .cons (.amb b) q', hu, h, h' => by
      by_cases hab : a = b
      · subst hab
        exact congrArg (Responsibility.Path.cons (.amb a))
          (marks_unique q q' (hu.2 a) ⟨h.1, h.2.2⟩ ⟨h'.1, h'.2.2⟩)
      · obtain ⟨p, o, hp⟩ := exists_leaf q.subtree
        exact absurd (h.1 p o hp) (h'.2.1 a hab (q.append p) o ((outcome_append q p).trans hp))
  | .chance _ _ _, .cons (.chn a) q, .cons (.chn b) q', hu, h, h' => by
      by_cases hab : a = b
      · subst hab
        exact congrArg (Responsibility.Path.cons (.chn a))
          (marks_unique q q' (hu.2 a) ⟨h.1, h.2.2⟩ ⟨h'.1, h'.2.2⟩)
      · obtain ⟨p, o, hp⟩ := exists_leaf q.subtree
        exact absurd (h.1 p o hp) (h'.2.1 a hab (q.append p) o ((outcome_append q p).trans hp))

end Tree

/-! ### Complete information of a group -/

section Model

variable {S : GameSig} {X K : Type}

/-- **Complete information at the draws** of the group `who` from `x₀`: at the moves of its
members the label determines the history before the move and the pre-event state of the draw.  It
is stronger than `CompleteInformation` of `Trial/Resp/Recall.lean`, which asks for the history
only: a mover who knows the history but cannot tell two draws after it apart has the latter and
not the former.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Zero K]`: the weight 0
* `G`: the game form
* `who`: the group of movers
* `x₀`: the start state

The result is the proposition: for histories `h ++ [m]` and `h' ++ [m']` from `x₀` with `m`, `m'`
owned by members of `who` and of equal labels, `h = h'` and `m.y = m'.y`. -/
def CompleteInformationAtDraws [Zero K] (G : EventGameForm S X K) (who : S.M → Bool) (x₀ : X) :
    Prop :=
  ∀ h h' m m', G.IsHistory x₀ (h ++ [m]) → G.IsHistory x₀ (h' ++ [m']) →
    who (S.owner m.e) = true → who (S.owner m'.e) = true → G.labelOf m = G.labelOf m' →
    h = h' ∧ m.y = m'.y

/-- complete information at the draws implies complete information.

* `S`, `X`, `K`, `[Zero K]`, `G`, `who`, `x₀`: as in `CompleteInformationAtDraws`
* `hC`: complete information at the draws

The result is `G.CompleteInformation who x₀`. -/
theorem CompleteInformationAtDraws.completeInformation [Zero K] {G : EventGameForm S X K}
    {who : S.M → Bool} {x₀ : X} (hC : CompleteInformationAtDraws G who x₀) :
    G.CompleteInformation who x₀ :=
  fun h h' m m' hh hh' hm hm' hl => (hC h h' m m' hh hh' hm hm' hl).1

variable [Field K] [LinearOrder K] [DecidableEq K] [DecidableEq X]
  (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X)

/-- **a label of a group with complete information at the draws is at one node of the tree view
at most**.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the
  order of the weights and the equality tests
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `x₀`: the start state
* `hG`: the hypothesis that `G` is well formed
* `hπ`: the hypothesis that `π` is a policy
* `Gr`: the group
* `hC`: complete information of the group at the draws
* `l`, `hl`: a label and the hypothesis that a member of the group owns it
* `p`, `q`, `hp`, `hq`: two positions of the view and the hypotheses that they are decision nodes
  with the label `l`

The result is `p = q`. -/
theorem label_unique_of_completeInformation (hG : G.WF) (hπ : π.IsPolicy)
    (Gr : Responsibility.Group S.M)
    (hC : CompleteInformationAtDraws G (fun i => decide (i ∈ Gr)) x₀)
    (l : (treeSig S (occLabels G opened x₀)).Y)
    (hl : treeOwner S (occLabels G opened x₀) l ∈ Gr)
    (p q : Responsibility.Path (treeView G opened π x₀)) (hp : p.subtree.label? = some l)
    (hq : q.subtree.label? = some l) : p = q := by
  -- a node with the label is marked by the draw of a move on a history from `x₀`
  have key : ∀ r : Responsibility.Path (treeView G opened π x₀), r.subtree.label? = some l →
      ∃ (k : List (Move S X)) (m : Move S X), G.IsHistory x₀ (k ++ [m]) ∧ G.labelOf m = l.1 ∧
        Marks (PartHist.drawn k m.e m.y).IsPrefix r := by
    intro r hr
    obtain ⟨s, hm, hs, -⟩ := nodeProb_treeView G opened π hG hπ x₀ r
    obtain ⟨k, e, y, rfl, -, hle⟩ := hs l hr
    obtain ⟨r', H, hr'⟩ := exists_leaf r.subtree
    obtain ⟨m, ⟨t, ht⟩, rfl, rfl⟩ := hm.1 r' H hr'
    refine ⟨k, m, ?_, hle, hm⟩
    have hH := treeView_leaves G opened π x₀ hπ.1 (r.append r') H ((outcome_append r r').trans hr')
    rw [← ht] at hH
    exact EventGameForm.isHistory_prefix _ _ _ hH
  obtain ⟨k, m, hh, hlm, hm⟩ := key p hp
  obtain ⟨k', m', hh', hlm', hm'⟩ := key q hq
  have hown : ∀ m₁ : Move S X, G.labelOf m₁ = l.1 → decide (S.owner m₁.e ∈ Gr) = true := by
    intro m₁ h₁
    have he : m₁.e = l.1.1 := congrArg Prod.fst h₁
    rw [he]
    exact decide_eq_true hl
  obtain ⟨rfl, hy⟩ := hC k k' m m' hh hh' (hown m hlm) (hown m' hlm') (hlm.trans hlm'.symm)
  have he : m.e = m'.e := (congrArg Prod.fst hlm).trans (congrArg Prod.fst hlm').symm
  rw [he, hy] at hm
  exact marks_unique p q (treeView_noUnary G opened π x₀) hm hm'

end Model

/-! ### Complete information about the history alone is not enough -/

/-- the claim that complete information of `Trial/Resp/Recall.lean` (the label determines the
history before the move) gives the hypothesis of the library: every label of the group occurs at
most once in the tree view.  It is false (`not_CompleteInformationCounts`); the version with
`CompleteInformationAtDraws` is `label_unique_of_completeInformation`.  It has no parameters; the
result is a proposition over ℚ. -/
def CompleteInformationCounts : Prop :=
  ∀ (S : GameSig) (X : Type) [DecidableEq X] (G : EventGameForm S X ℚ) (opened : S.M → Bool)
    (π : Profile S ℚ) (x₀ : X) (Gr : Responsibility.Group S.M), G.WF → π.IsPolicy →
    G.CompleteInformation (fun i => decide (i ∈ Gr)) x₀ →
    ∀ l, treeOwner S (occLabels G opened x₀) l ∈ Gr →
      (treeView G opened π x₀).countLabel l ≤ 1

namespace TwoDraws

/-- the states: the start, the two pre-event states of the draw, and the end.  The result is a
type with four elements. -/
inductive St
  /-- the start -/
  | s0
  /-- the first pre-event state -/
  | l
  /-- the second pre-event state -/
  | r
  /-- the end -/
  | t
  deriving DecidableEq

/-- the list of all states.  The result is the instance `Enum St`. -/
instance : Enum St := ⟨[.s0, .l, .r, .t], fun x => by cases x <;> decide, by decide⟩

/-- the signature: one player, one event type, one information state, two actions.  It has no
parameters; the result is a game signature. -/
@[reducible] def sig : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Bool
  kind := fun _ => .player
  owner := fun _ => ()
  menu := fun _ _ => [true, false]

/-- the model: from the start the pre-event state is `l` or `r`, each with probability 1/2; the
player moves without seeing which, and the model ends.  It has no parameters; the result is a game
form over `ℚ`. -/
def game : EventGameForm sig St ℚ where
  info := fun _ _ => ()
  pre := fun
    | .s0 => ⟨[(((), .l), 1 / 2), (((), .r), 1 / 2)]⟩
    | _ => ⟨[]⟩
  land := fun _ _ _ => ⟨[(.t, 1)]⟩
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun
    | .s0 => 1
    | _ => 0

/-- the model is well formed.  The result is `game.WF`. -/
theorem game_wf : game.WF := game.wfB_iff.1 (by decide +kernel)

/-- the profile that takes the action `true` everywhere (the player is opened, so it is not read).
It has no parameters; the result is a profile over `ℚ`. -/
def prof : Profile sig ℚ := fun _ _ => FinDist.pure true

/-- `prof` is a policy.  The result is `prof.IsPolicy`. -/
theorem prof_isPolicy : prof.IsPolicy where
  onMenu := fun _ _ a _ => by cases a <;> simp
  prob := fun _ _ _ => FinDist.isProb_pure _

/-- the player is opened.

The result is the indicator that is `true` everywhere. -/
def opened : sig.M → Bool := fun _ => true

/-- the player has complete information in the sense of `Trial/Resp/Recall.lean`: every move is
the first one, so the history before it is empty.

* `who`: any group

The result is `game.CompleteInformation who .s0`. -/
theorem completeInformation (who : sig.M → Bool) : game.CompleteInformation who .s0 := by
  have hnil : ∀ (h : List (Move sig St)) (m : Move sig St),
      game.IsHistory .s0 (h ++ [m]) → h = [] := by
    intro h m hh
    cases h with
    | nil => rfl
    | cons m₁ h =>
        obtain ⟨-, ⟨-, -, w, hw, -⟩, h2⟩ := hh
        have hdst : m₁.dst = .t := congrArg Prod.fst (List.mem_singleton.1 hw)
        rw [hdst] at h2
        cases h with
        | nil =>
            obtain ⟨hs, ⟨⟨w', hw', -⟩, -⟩, -⟩ := h2
            rw [hs] at hw'
            exact absurd hw' List.not_mem_nil
        | cons m₂ h =>
            obtain ⟨hs, ⟨⟨w', hw', -⟩, -⟩, -⟩ := h2
            rw [hs] at hw'
            exact absurd hw' List.not_mem_nil
  exact fun h h' m m' hh hh' _ _ _ => (hnil h m hh).trans (hnil h' m' hh').symm

/-- the only label of the tree view: the event type and the information state of the player.  It
has no parameters; the result is a label of the signature of the view. -/
def theLabel : (treeSig sig (occLabels game opened .s0)).Y := ⟨((), ()), by decide +kernel⟩

/-- the label of the player is at two nodes of the tree view: the chance node over the two draws
has a decision node below each branch.  The result is that the number of the positions with this
label is 2. -/
theorem countLabel_eq_two :
    (treeView game opened prof .s0).countLabel theLabel = 2 := by
  decide +kernel

end TwoDraws

/-- **complete information about the history alone does not give the library's complete
information.**  In `TwoDraws` the label determines the history before the move, but not the draw, and
it is at two nodes of the tree view.  The result is `¬ CompleteInformationCounts`. -/
theorem not_CompleteInformationCounts : ¬ CompleteInformationCounts := by
  intro h
  have h1 := h TwoDraws.sig TwoDraws.St TwoDraws.game TwoDraws.opened TwoDraws.prof .s0 {()}
    TwoDraws.game_wf TwoDraws.prof_isPolicy (TwoDraws.completeInformation _)
    TwoDraws.theLabel (Finset.mem_singleton_self _)
  rw [TwoDraws.countLabel_eq_two] at h1
  exact absurd h1 (by decide)

end SafeAgents.Resp
