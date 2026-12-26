import Trial.Resp.EmbedRenaming

/-!
# Trial: A tree turned into a model and back is the same tree up to renaming

The proof of `roundTrip_renaming`, the statement left open at the end of `Trial/Resp/Embed.lean`
(ruling 49; question D7): for a tree without branches of probability zero and without unary
nodes, the unfolding of its image is a renaming of the tree.

* `embed_pre_normal_some`, `embed_pre_normal_none`, `embed_land_pure`, `embed_land_chn`: the
  draws and the landing laws of the image in canonical form;
* `renaming_dec_of`: a decision node of the round trip against the steps of the tree;
* `roundTrip_aux`: the statement for every position of the tree, by recursion on the fuel;
* `roundTrip_renaming`: the theorem.

The library's namespace is not opened at file level (plan Section 8.6, rule 25).
-/

namespace SafeAgents.Resp

open Responsibility (GTree Path Step OwnerMap SigHom)

section RoundTrip

variable {S : Responsibility.Sig} {O K I : Type}
variable [DecidableEq I] [DecidableEq O] [DecidableEq K] [Field K]
variable (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool)

/-- the draw of the image at a node with a move, in canonical form: the one pair of the node's
event type and the node, with weight 1.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `x`: the position
* `e`: the event type of the node's move
* `hn`: the hypothesis `nodeEv x.subtree = some e`

The result is `((embed T ag wp).pre x).normal.entries = [((e, x), 1)]`. -/
theorem embed_pre_normal_some {x : Path T} {e : EEv S.Y} (hn : nodeEv x.subtree = some e) :
    ((embed T ag wp).pre x).normal.entries = [((e, x), 1)] := by
  have : (embed T ag wp).pre x = FinDist.pure (e, x) := by simp only [embed, hn]
  rw [this]
  exact normal_pure_entries _

/-- the draw of the image at an outcome node, in canonical form: the empty list.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `x`: the position
* `hn`: the hypothesis `nodeEv x.subtree = none`

The result is `((embed T ag wp).pre x).normal.entries = []`. -/
theorem embed_pre_normal_none {x : Path T} (hn : nodeEv x.subtree = none) :
    ((embed T ag wp).pre x).normal.entries = [] := by
  have : (embed T ag wp).pre x = ⟨[]⟩ := by simp only [embed, hn]
  rw [this]
  rfl

/-- the landing law of a decision or ambiguity move of the image is the point mass at the
successor chosen by the action.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `x`: the position
* `e`: the event type, not chance (`he`)
* `k`: the action, a position in `Step.all`
* `s`: the step at position `k` (`hk`)
* `he`: `e` is not the chance event
* `hk`: the step number `k` below the position `x` is `s`

The result is `(embed T ag wp).land e x k = pure (x.snoc s)`. -/
theorem embed_land_pure {x : Path T} {e : EEv S.Y} {k : ℕ} {s : Step x.subtree}
    (he : e ≠ .chn) (hk : (Step.all x.subtree)[k]? = some s) :
    (embed T ag wp).land e x k = FinDist.pure (x.snoc s) := by
  cases e with
  | chn => exact absurd rfl he
  | dec y =>
      simp only [embed, landAt, hk]
      rfl
  | amb =>
      simp only [embed, landAt, hk]
      rfl

/-- the landing law of a chance move of the image lists the successors with their
probabilities.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `x`: the position
* `k`: the action (not read)

The result is `(embed T ag wp).land .chn x k = ⟨[(x.snoc s, stepWeight s) | s]⟩`, over the steps
`s` of `Step.all x.subtree`. -/
theorem embed_land_chn (x : Path T) (k : ℕ) :
    (embed T ag wp).land .chn x k =
      ⟨(Step.all x.subtree).map fun s => (x.snoc s, stepWeight s)⟩ := by
  simp only [embed, landAt, FinDist.map, List.map_map]
  rfl

/-- the landing law of a decision or ambiguity move of the image, in canonical form.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `x`: the position
* `e`: the event type, not chance (`he`)
* `k`: the action, a position in `Step.all`
* `s`: the step at position `k` (`hk`)
* `he`: `e` is not the chance event
* `hk`: the step number `k` below the position `x` is `s`

The result is `((embed T ag wp).land e x k).normal.entries = [(x.snoc s, 1)]`. -/
theorem embed_land_normal_pure {x : Path T} {e : EEv S.Y} {k : ℕ} {s : Step x.subtree}
    (he : e ≠ .chn) (hk : (Step.all x.subtree)[k]? = some s) :
    ((embed T ag wp).land e x k).normal.entries = [(x.snoc s, 1)] := by
  rw [embed_land_pure T ag wp he hk]
  exact normal_pure_entries _

/-- the landing law of a chance move of the image, in canonical form, when no step has weight
zero: the successors with their probabilities, in the order of `Step.all`.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `x`: the position
* `k`: the action (not read)
* `hw`: the hypothesis that no step at `x` has weight zero

The result is `((embed T ag wp).land .chn x k).normal.entries = [(x.snoc s, stepWeight s) | s]`. -/
theorem embed_land_normal_chn (x : Path T) (k : ℕ)
    (hw : ∀ s : Step x.subtree, stepWeight s ≠ (0 : K)) :
    ((embed T ag wp).land .chn x k).normal.entries =
      (Step.all x.subtree).map fun s => (x.snoc s, stepWeight s) := by
  rw [embed_land_chn]
  refine normal_entries_of_nodup ?_ ?_
  · rw [List.map_map]
    exact List.Nodup.map (fun s s' h => snoc_injective x s s' h) (stepAll_nodup _)
  · intro p hp
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hp
    exact hw s

/-- a move of the image from its three conditions, at a node with a move.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `x`: the position
* `e`: the event type of the node's move (`hn`)
* `k`: the action, on the menu (`hk`)
* `s`: the step, whose end the landing law charges (`hc`)
* `hn`: `e` is the event of the node at `x`
* `hk`: `k` is on the menu
* `hc`: the landing at the position after `s` has positive weight

The result is `(embed T ag wp).IsMove ⟨x, e, x, k, x.snoc s⟩`. -/
theorem embed_isMove_step {x : Path T} {e : EEv S.Y} {k : ℕ} (s : Step x.subtree)
    (hn : nodeEv x.subtree = some e) (hk : k ∈ (embed T ag wp).menuAt e x)
    (hc : ((embed T ag wp).land e x k).Charges (x.snoc s)) :
    (embed T ag wp).IsMove ⟨x, e, x, k, x.snoc s⟩ := by
  refine ⟨?_, hk, hc⟩
  simp only [embed, hn]
  exact FinDist.charges_pure _

/-- **a decision node of the round trip against the steps of the tree**: a decision node with
the label `(dec y, b)` whose successor at each action is a renaming of the target of the step
at that position is a renaming of a tree `t` whose root is a decision node with label `y`.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `t`: the tree whose root is a decision node
* `y`: its label (`hn : nodeEv t = some (.dec y)`)
* `b`: the information state of the label of the round trip
* `hl`: the hypothesis that the label `(dec y, b)` occurs
* `c`: the successors of the node of the round trip
* `H`: the renamings, `c i` to the target of step `i` of `Step.all t`
* `hn`: the root of `t` is a decision node with the label `y`

The result is a renaming from `.decision ⟨(dec y, b), hl⟩ c` to `t.mapO some`. -/
theorem renaming_dec_of (t : GTree S O K) (y : S.Y) (hn : nodeEv t = some (.dec y))
    (b : EInfo S.Y (Path T))
    (hl : ((.dec y, b) : (embSig T ag).Label) ∈
      occLabels (embed T ag wp) (fun _ => true) .here)
    (c : (treeSig (embSig T ag) (occLabels (embed T ag wp) (fun _ => true) .here)).Act
        ⟨(.dec y, b), hl⟩ →
      GTree (treeSig (embSig T ag) (occLabels (embed T ag wp) (fun _ => true) .here))
        (List (Move (embSig T ag) (Path T))) K)
    (H : ∀ i (s : Step t), (Step.all t)[Fin.val i]? = some s →
      Nonempty (Renaming (rtSigHom T ag wp) (histOutcome T ag) (c i) (s.target.mapO some))) :
    Nonempty (Renaming (rtSigHom T ag wp) (histOutcome T ag) (.decision ⟨(.dec y, b), hl⟩ c)
      (t.mapO some)) := by
  cases t with
  | outcome o => simp [nodeEv] at hn
  | ambiguity ι child => simp [nodeEv] at hn
  | chance ι p child => simp [nodeEv] at hn
  | decision y' child =>
      obtain rfl : y' = y := by simpa [nodeEv] using hn
      exact ⟨Renaming.decision (ψ := rtSigHom T ag wp) ⟨(.dec y', b), hl⟩ fun b' =>
        (H _ (.dec b') (stepAll_dec_idxOf y' child b')).some⟩

omit [DecidableEq K] in
/-- `mkChance` of the empty list is the default tree.

* `Sg`, `O'`, `K`: the tree signature, the outcomes and the scalars
* `d`: the default tree
* `[Field K]`: the arithmetic and the order of the weights, and equality tests

The result is `mkChance d [] = d`. -/
theorem mkChance_nil {Sg : Responsibility.Sig} {O' : Type} (d : GTree Sg O' K) :
    mkChance d [] = d := rfl

omit [DecidableEq K] in
/-- `mkChance` of a list with one entry is the entry's tree (no unary node).

* `Sg`, `O'`, `K`: the tree signature, the outcomes and the scalars
* `d`: the default tree
* `p`: the entry
* `[Field K]`: the arithmetic and the order of the weights, and equality tests

The result is `mkChance d [p] = p.2`. -/
theorem mkChance_one {Sg : Responsibility.Sig} {O' : Type} (d : GTree Sg O' K)
    (p : K × GTree Sg O' K) : mkChance d [p] = p.2 := rfl

/-- an outcome node of the round trip, whose outcome is a history that ends at an outcome node
of the tree, is a renaming of that node.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `h`: the history
* `x`: its end state (`hx`), a position without a move (`hne`)
* `hx`: the history `h` ends at `x`
* `hne`: the node at `x` is a leaf

The result is a renaming from `.outcome h` to `x.subtree.mapO some`. -/
theorem rt_outcome (h : List (Move (embSig T ag) (Path T))) (x : Path T)
    (hx : EventGameForm.endState .here h = x) (hne : nodeEv x.subtree = none) :
    Nonempty (Renaming (rtSigHom T ag wp) (histOutcome T ag)
      (.outcome h : GTree (treeSig (embSig T ag)
        (occLabels (embed T ag wp) (fun _ => true) .here)) _ K) (x.subtree.mapO some)) := by
  have hg : histOutcome T ag h = x.outcome? := by rw [histOutcome, hx]
  revert hg
  unfold Responsibility.Path.outcome?
  generalize x.subtree = t at hne ⊢
  cases t with
  | outcome o =>
      intro hg
      simp only at hg
      simp only [GTree.mapO]
      rw [← hg]
      exact ⟨Renaming.outcome h⟩
  | decision y child => simp [nodeEv] at hne
  | ambiguity ι child => simp [nodeEv] at hne
  | chance ι p child => simp [nodeEv] at hne

/-- **the round trip at every position**: the unfolding of the image from a history `h` that ends
at the position `x`, with enough fuel, is a renaming of the subtree at `x`, if that subtree has
no branch of probability zero and no unary node.  By recursion on the fuel.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the probabilities
* `π`: the profile (never read)
* `n`: the fuel
* `h`: the history so far
* `x`: the position in the tree

Its arguments after `π` are, in order: the fuel `n`; the history `h`; the position `x`; the
hypotheses that `h` is a history from the root, that it ends at `x`, that
`h.length + height x.subtree ≤ height T` (so that the labels occur), that
`height x.subtree ≤ n`, that `posB x.subtree = true` and that `x.subtree.NoUnary`.  The result is
a renaming from `unfold … n h x` to `x.subtree.mapO some`. -/
theorem roundTrip_aux [LinearOrder K] [IsStrictOrderedRing K]
    (π : Profile (embSig T ag) K) :
    ∀ (n : ℕ) (h : List (Move (embSig T ag) (Path T))) (x : Path T),
      (embed T ag wp).IsHistory .here h → EventGameForm.endState .here h = x →
      h.length + height x.subtree ≤ height T → height x.subtree ≤ n →
      posB x.subtree = true → x.subtree.NoUnary →
      Nonempty (Renaming (rtSigHom T ag wp) (histOutcome T ag)
        (unfold (embed T ag wp) (fun _ => true) π
          (occLabels (embed T ag wp) (fun _ => true) .here) n h x) (x.subtree.mapO some))
  | 0, h, x, hh, hx, hlen, hn, hpos, hun => by
      have hne : nodeEv x.subtree = none := by
        cases hne : nodeEv x.subtree with
        | none => rfl
        | some e =>
            have := height_pos_of_nodeEv hne
            omega
      exact rt_outcome T ag wp h x hx hne
  | n + 1, h, x, hh, hx, hlen, hn, hpos, hun => by
      cases hne : nodeEv x.subtree with
      | none =>
          rw [unfold]
          simp only [embed_pre_normal_none T ag wp hne, List.map_nil, mkChance_nil]
          exact rt_outcome T ag wp h x hx hne
      | some e =>
          have step : ∀ (k : ℕ) (s : Step x.subtree), k ∈ (embed T ag wp).menuAt e x →
              ((embed T ag wp).land e x k).Charges (x.snoc s) →
              Nonempty (Renaming (rtSigHom T ag wp) (histOutcome T ag)
                (unfold (embed T ag wp) (fun _ => true) π
                  (occLabels (embed T ag wp) (fun _ => true) .here) n
                  (h ++ [⟨x, e, x, k, x.snoc s⟩]) (x.snoc s)) (s.target.mapO some)) := by
            intro k s hk hc
            have hm := embed_isMove_step T ag wp s hne hk hc
            have ht := height_target_lt s
            have := roundTrip_aux π n (h ++ [⟨x, e, x, k, x.snoc s⟩]) (x.snoc s)
              (isHistory_snoc _ h _ _ hh hx.symm hm) (by simp [EventGameForm.endState])
              (by rw [Path.subtree_snoc]; simp only [List.length_append, List.length_singleton]
                  omega)
              (by rw [Path.subtree_snoc]; omega)
              (by rw [Path.subtree_snoc]; exact posB_target hpos s)
              (by rw [Path.subtree_snoc]; exact noUnary_target hun s)
            rwa [Path.subtree_snoc] at this
          have hw : ∀ s : Step x.subtree, stepWeight s ≠ (0 : K) :=
            stepWeight_ne_zero_of_posB hpos
          have h2 := two_le_stepAll hun hne
          have hmenu := embed_menuAt T ag wp hne
          rw [unfold]
          simp only [embed_pre_normal_some T ag wp hne, List.map_cons, List.map_nil, mkChance_one]
          cases e with
          | dec y =>
              simp only [reduceCtorEq, ite_false] at hmenu
              have hdec : (embed T ag wp).isDecision (fun _ => true) (.dec y) x = true := by
                simp only [EventGameForm.isDecision, hmenu, List.length_range]
                simpa using h2
              obtain ⟨s0, hs0⟩ : ∃ s0, (Step.all x.subtree)[0]? = some s0 :=
                ⟨_, List.getElem?_eq_getElem (by omega)⟩
              have hc0 : ((embed T ag wp).land (.dec y) x 0).Charges (x.snoc s0) := by
                rw [embed_land_pure T ag wp (by simp) hs0]
                exact FinDist.charges_pure _
              have hm0 := embed_isMove_step T ag wp s0 hne
                (by rw [hmenu]; exact List.mem_range.2 (by omega)) hc0
              have hl : (embed T ag wp).label (.dec y) x ∈
                  occLabels (embed T ag wp) (fun _ => true) .here := by
                refine (mem_occLabels _ _ _ _).2 ⟨h ++ [⟨x, .dec y, x, 0, x.snoc s0⟩],
                  isHistory_snoc _ h _ _ hh hx.symm hm0, ?_, ?_⟩
                · have := height_pos_of_nodeEv hne
                  simp only [List.length_append, List.length_singleton]
                  show _ ≤ height T
                  omega
                · simp [EventGameForm.decisionLabels, hdec, EventGameForm.labelOf]
              simp only [hdec, ite_true, hl, dite_true]
              refine renaming_dec_of T ag wp x.subtree y hne
                ((embed T ag wp).infoAt (.dec y) x) hl _ fun i s his => ?_
              have hi : i.val < (Step.all x.subtree).length :=
                (List.getElem?_eq_some_iff.1 his).1
              have hmi : ((embed T ag wp).menuAt (.dec y) x)[i.val]? = some i.val := by
                rw [hmenu]
                simp [hi]
              simp only [hmi, embed_land_normal_pure T ag wp (e := .dec y) (by simp) his,
                List.map_cons,
                List.map_nil, mkChance_one]
              refine step i.val s (by rw [hmenu]; exact List.mem_range.2 hi) ?_
              rw [embed_land_pure T ag wp (by simp) his]
              exact FinDist.charges_pure _
          | amb =>
              simp only [reduceCtorEq, ite_false] at hmenu
              refine renaming_amb_of some _ _ x.subtree hne (by simp [hmenu])
                (by simpa [hmenu] using h2) fun k s u hu hks => ?_
              have hk : k < (Step.all x.subtree).length :=
                (List.getElem?_eq_some_iff.1 hks).1
              rw [hmenu, List.getElem?_map, List.getElem?_range hk] at hu
              obtain rfl := Option.some.inj hu
              simp only [embed_land_normal_pure T ag wp (e := .amb) (by simp) hks, List.map_cons,
                List.map_nil, mkChance_one]
              refine step k s (by rw [hmenu]; exact List.mem_range.2 hk) ?_
              rw [embed_land_pure T ag wp (by simp) hks]
              exact FinDist.charges_pure _
          | chn =>
              simp only [ite_true] at hmenu
              simp only [hmenu, List.take, List.map_cons, List.map_nil, mkAmbiguity,
                embed_land_normal_chn T ag wp x 0 hw, List.map_map]
              refine renaming_chn_of some _ _ x.subtree hne (by simp)
                (by simpa using h2) fun k s u hu hks => ?_
              rw [List.getElem?_map, hks] at hu
              obtain rfl := Option.some.inj hu
              refine ⟨rfl, step 0 s (by rw [hmenu]; exact List.mem_singleton.2 rfl) ?_⟩
              rw [embed_land_chn]
              exact ⟨stepWeight s, List.mem_map.2 ⟨s, List.mem_of_getElem? hks, rfl⟩, hw s⟩

end RoundTrip

/-! ### The theorem -/

section Main

variable {S : Responsibility.Sig} {O K I : Type}
variable [DecidableEq I] [DecidableEq O] [DecidableEq K] [Field K]
variable (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool)

/-- **The round trip gives the tree back up to renaming** (ruling 49; question D7): for a
well-formed tree without branches of probability zero and without unary nodes, and for every
profile, the unfolding of the image is a renaming of the tree, the outcomes compared through
`Option O`.  Proved; `hT` is not used.

* `S`, `O`, `K`, `I`: the tree signature (labels and their actions), the outcomes, the scalars (the
  chance probabilities) and the agents of the tree
* `[DecidableEq I]`, `[DecidableEq O]`, `[DecidableEq K]`: equality tests, as in `embSig`
* `[Field K]`: the arithmetic of the probabilities
* `T`: the tree that is embedded
* `ag`: the owner map, from the labels of `T` to the agents `I`
* `wp`: the waypoint flag at each position of `T`
* `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the probabilities
* `hT`: the hypothesis that `T` is well formed
* `hpos`: the hypothesis that `T` has no branch of probability zero
* `hun`: the hypothesis that `T` has no unary node
* `π`: the profile (never read)

The result is a renaming `Renaming (rtSigHom T ag wp) (histOutcome T ag)` from the round trip to
`T.mapO some`. -/
theorem roundTrip_renaming [LinearOrder K] [IsStrictOrderedRing K] (hT : T.WF)
    (hpos : PosProb T) (hun : T.NoUnary) (π : Profile (embSig T ag) K) :
    Nonempty (Renaming (rtSigHom T ag wp) (histOutcome T ag) (roundTrip T ag wp π)
      (T.mapO some)) := by
  have _ := hT
  exact roundTrip_aux T ag wp π (height T) [] .here trivial rfl (by simp) le_rfl hpos hun

end Main

end SafeAgents.Resp
