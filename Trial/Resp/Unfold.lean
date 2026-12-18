import SafeAgents.Examples.Toy
import Responsibility.Results.Convention

/-!
# Trial: the unfolding into the responsibility library's own trees (task 2.3)

The specification is `notes/responsibility-bridge.md`, Sections 1.1 and 2.  The extensive-form
view of `Trial/CoreSketch/Views.lean` (L16), written against `Responsibility.GTree` instead of the
structural copy `TreeTarget`.  The library is imported module by module and never edited; its
namespace is not opened (plan Section 8.6, rule 25).

* `occLabels`, `treeSig`, `treeOwner`, `mkChance`, `mkAmbiguity`, `unfold`, `treeView`: the
  definitions of `Views.lean`, with the model as an explicit argument.
* the statements `TreeViewWF`, `TreeViewLeaves`, `TreeViewTerminal`, `TreeViewNoUnary`,
  `TreeViewPosProb` and their proofs `treeView_wf` and so on.
* `posB`, `PosProb`, `height`, `allPos`: copies of library declarations that sit in heavy
  modules (question D24; `DECISIONS.md` Section 6, plan rule 28), each with its source.
* the toy model's view, evaluated by the kernel.
-/

namespace SafeAgents.Resp

/-! ### Copies of library declarations (plan rule 28; `DECISIONS.md` Section 6) -/

section Copies

variable {Sg : Responsibility.Sig} {O K : Type}

/-- `true` iff every chance probability is strictly positive.  Copy of `GTree.posB` of
`Responsibility/Results/PContPos.lean` (question D24; that module closes over 78 modules). -/
def posB [Field K] [LinearOrder K] : Responsibility.GTree Sg O K → Bool
  | .outcome _ => true
  | .decision y child => (Sg.act y).elems.all fun a => posB (child a)
  | .ambiguity ι child => ι.elems.all fun i => posB (child i)
  | .chance ι p child =>
      (ι.elems.all fun i => decide (0 < p i)) && ι.elems.all fun i => posB (child i)

/-- all chance probabilities are strictly positive.  Copy of `GTree.PosProb` of
`Responsibility/Results/PContPos.lean` (question D24). -/
def PosProb [Field K] [LinearOrder K] (t : Responsibility.GTree Sg O K) : Prop := posB t = true

/-- the height of a tree: 0 at an outcome, otherwise one more than the highest child.  Local
version of `GTree.height` of `Responsibility/Results/FiniteOrbit.lean` (59 modules, over ℚ
only), for every scalar type. -/
def height : Responsibility.GTree Sg O K → ℕ
  | .outcome _ => 0
  | .decision y child => 1 + ((Sg.act y).elems.map fun a => height (child a)).foldr max 0
  | .ambiguity ι child => 1 + (ι.elems.map fun i => height (child i)).foldr max 0
  | .chance ι _ child => 1 + (ι.elems.map fun i => height (child i)).foldr max 0

/-- all positions of a tree, the root first, then depth first in the order of `Step.all`.
Copy of `Path.all` of `Responsibility/Results/NSR_odrsuw.lean` (45 modules). -/
def allPos : (t : Responsibility.GTree Sg O K) → List (Responsibility.Path t)
  | .outcome _ => [.here]
  | .decision y child =>
      .here :: (Sg.act y).elems.flatMap fun a =>
        (allPos (child a)).map fun q => .cons (t := .decision y child) (.dec a) q
  | .ambiguity ι child =>
      .here :: ι.elems.flatMap fun i =>
        (allPos (child i)).map fun q => .cons (t := .ambiguity ι child) (.amb i) q
  | .chance ι p child =>
      .here :: ι.elems.flatMap fun i =>
        (allPos (child i)).map fun q => .cons (t := .chance ι p child) (.chn i) q

end Copies

/-! ### The unfolding -/

section Unfold

variable {S : GameSig} {X K : Type}

/-- the labels of decision moves (`EventGameForm.isDecision`: an opened player with a real
choice) that occur on histories from `x₀`, each once, in the order of `List.dedup`: the list
`Sig.ys` of the view -/
def occLabels [Zero K] [DecidableEq K] (G : EventGameForm S X K) (opened : S.M → Bool) (x₀ : X) :
    List S.Label :=
  ((G.histories (G.rank x₀) x₀).flatMap fun h => G.decisionLabels opened h).dedup

/-- a label occurs iff it is the label of a decision move of an opened player on a history from
`x₀` of at most `rank x₀` moves -/
theorem mem_occLabels [Semiring K] [DecidableEq K] (G : EventGameForm S X K)
    (opened : S.M → Bool) (x₀ : X) (l : S.Label) :
    l ∈ occLabels G opened x₀ ↔
      ∃ h, G.IsHistory x₀ h ∧ h.length ≤ G.rank x₀ ∧ l ∈ G.decisionLabels opened h := by
  simp only [occLabels, List.mem_dedup, List.mem_flatMap, EventGameForm.mem_histories]
  constructor
  · rintro ⟨h, ⟨hh, hl⟩, hm⟩
    exact ⟨h, hh, hl, hm⟩
  · rintro ⟨h, hh, hl, hm⟩
    exact ⟨h, ⟨hh, hl⟩, hm⟩

/-- the signature of the view: the occurring labels, with the action shape given by the menu -/
def treeSig (S : GameSig) (occ : List S.Label) : Responsibility.Sig where
  Y := {l : S.Label // l ∈ occ}
  ys := occ.attach
  mem_ys := fun y => List.mem_attach occ y
  act := fun l => .fin ((S.menu l.1.1 l.1.2).length - 1)

/-- the owner map of the view: the owner of the label's event type -/
def treeOwner (S : GameSig) (occ : List S.Label) : Responsibility.OwnerMap (treeSig S occ) S.M :=
  fun l => S.owner l.1.1

variable {Sg : Responsibility.Sig} {O : Type}

/-- a chance node from a list of (weight, subtree) pairs: `d` for the empty list, the subtree
itself for one entry (no unary node, question D7) -/
def mkChance [Zero K] (d : Responsibility.GTree Sg O K) :
    List (K × Responsibility.GTree Sg O K) → Responsibility.GTree Sg O K
  | [] => d
  | [p] => p.2
  | p :: q :: l =>
      .chance (.fin (l.length + 1)) (fun i => ((p :: q :: l).getD i.val (0, d)).1)
        fun i => ((p :: q :: l).getD i.val (0, d)).2

/-- an ambiguity node from a list of subtrees, contracted in the same way -/
def mkAmbiguity (d : Responsibility.GTree Sg O K) :
    List (Responsibility.GTree Sg O K) → Responsibility.GTree Sg O K
  | [] => d
  | [t] => t
  | t :: u :: l => .ambiguity (.fin (l.length + 1)) fun i => (t :: u :: l).getD i.val d

/-- **The unfolding** with fuel `n`, from the history `h` at the state `x`.  Outcomes are the
histories.  One move unfolds into: a chance node over the supported draws `(e, y)`; then a
decision node (opened player at a decision move), an ambiguity node (ambiguity agent), a chance
node over the policy (closed player) or nothing (chance, forced move); then a chance node over
the supported landing states.  Nodes with one successor are contracted. -/
def unfold [Field K] [DecidableEq K] [DecidableEq X] (G : EventGameForm S X K)
    (opened : S.M → Bool) (π : Profile S K) (occ : List S.Label) :
    ℕ → List (Move S X) → X → Responsibility.GTree (treeSig S occ) (List (Move S X)) K
  | 0, h, _ => .outcome h
  | n + 1, h, x =>
      mkChance (.outcome h) <| (G.pre x).normal.entries.map fun pw =>
        let e := pw.1.1
        let y := pw.1.2
        let after (a : S.A) : Responsibility.GTree (treeSig S occ) (List (Move S X)) K :=
          mkChance (.outcome h) <| (G.land e y a).normal.entries.map fun xw =>
            (xw.2, unfold G opened π occ n (h ++ [⟨x, e, y, a, xw.1⟩]) xw.1)
        let node : Responsibility.GTree (treeSig S occ) (List (Move S X)) K :=
          match S.kind (S.owner e) with
          | .ambiguity => mkAmbiguity (.outcome h) ((G.menuAt e y).map after)
          | .chance => mkAmbiguity (.outcome h) (((G.menuAt e y).take 1).map after)
          | .player =>
              if G.isDecision opened e y then
                if hl : G.label e y ∈ occ then
                  .decision ⟨G.label e y, hl⟩ fun i =>
                    match (G.menuAt e y)[i.val]? with
                    | some a => after a
                    | none => .outcome h
                else .outcome h
              else if opened (S.owner e) then
                mkAmbiguity (.outcome h) (((G.menuAt e y).take 1).map after)
              else
                mkChance (.outcome h) <|
                  (π e (G.infoAt e y)).normal.entries.map fun aw => (aw.2, after aw.1)
        (pw.2, node)

/-- **The tree view**: a finite model, the opened movers, a profile for the others and a start
state give a tree over the signature of the occurring labels (L16) -/
def treeView [Field K] [DecidableEq K] [DecidableEq X] (G : EventGameForm S X K)
    (opened : S.M → Bool) (π : Profile S K) (x₀ : X) :
    Responsibility.GTree (treeSig S (occLabels G opened x₀)) (List (Move S X)) K :=
  unfold G opened π (occLabels G opened x₀) (G.rank x₀) [] x₀

/-! ### The statements -/

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X]

/-- **Well-formedness of the view**: the model is well formed, the profile is legal, and the
label condition holds for the opened players from `x₀` (question D8); perfect recall is not
needed -/
def TreeViewWF (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X) :
    Prop :=
  G.WF → π.Legal → G.NoAbsentMindedness opened x₀ → (treeView G opened π x₀).WF

/-- **Every leaf is a history** from `x₀`; only the profile's menus are needed -/
def TreeViewLeaves (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X) :
    Prop :=
  π.OnMenu → ∀ (q : Responsibility.Path (treeView G opened π x₀)) (h : List (Move S X)),
    q.outcome? = some h → G.IsHistory x₀ h

/-- **Every leaf is a whole play**: the history ends in a terminal state -/
def TreeViewTerminal (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X) :
    Prop :=
  G.WF → π.Legal → ∀ (q : Responsibility.Path (treeView G opened π x₀)) (h : List (Move S X)),
    q.outcome? = some h → G.isTerminal (EventGameForm.endState x₀ h) = true

/-- **No unary node** (question D7), without hypotheses -/
def TreeViewNoUnary (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X) :
    Prop :=
  (treeView G opened π x₀).NoUnary

/-- **No branch of probability zero** (question D7) -/
def TreeViewPosProb (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X) :
    Prop :=
  G.WF → π.Legal → PosProb (treeView G opened π x₀)

/-! ### Proofs -/

section Lemmas

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
theorem mkChance_noUnary {d : Responsibility.GTree Sg O K} (hd : d.NoUnary) :
    ∀ l : List (K × Responsibility.GTree Sg O K), (∀ p ∈ l, p.2.NoUnary) →
      (mkChance d l).NoUnary
  | [], _ => hd
  | [p], h => h p (by simp)
  | p :: q :: l, h => by
      simp only [mkChance, Responsibility.GTree.NoUnary]
      refine ⟨by simp [Responsibility.Ix.elems], fun i => ?_⟩
      rw [List.getD_eq_getElem?_getD]
      cases hx : (p :: q :: l)[i.val]? with
      | none => exact hd
      | some x => exact h x (List.mem_of_getElem? hx)

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
theorem mkAmbiguity_noUnary {d : Responsibility.GTree Sg O K} (hd : d.NoUnary) :
    ∀ l : List (Responsibility.GTree Sg O K), (∀ t ∈ l, t.NoUnary) → (mkAmbiguity d l).NoUnary
  | [], _ => hd
  | [t], h => h t (by simp)
  | t :: u :: l, h => by
      simp only [mkAmbiguity, Responsibility.GTree.NoUnary]
      refine ⟨by simp [Responsibility.Ix.elems], fun i => ?_⟩
      rw [List.getD_eq_getElem?_getD]
      cases hx : (t :: u :: l)[i.val]? with
      | none => exact hd
      | some x => exact h x (List.mem_of_getElem? hx)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem unfold_noUnary (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K)
    (occ : List S.Label) :
    ∀ n h x, (unfold G opened π occ n h x).NoUnary
  | 0, _, _ => trivial
  | n + 1, h, x => by
      have hafter : ∀ (e : S.E) (y : X) (a : S.A),
          (mkChance (.outcome h) <| (G.land e y a).normal.entries.map fun xw =>
            (xw.2, unfold G opened π occ n (h ++ [⟨x, e, y, a, xw.1⟩]) xw.1)).NoUnary := by
        intro e y a
        refine mkChance_noUnary (d := .outcome h) trivial _ ?_
        intro p hp
        simp only [List.mem_map] at hp
        obtain ⟨xw, -, rfl⟩ := hp
        exact unfold_noUnary G opened π occ n _ _
      simp only [unfold]
      refine mkChance_noUnary (d := .outcome h) trivial _ ?_
      intro p hp
      simp only [List.mem_map] at hp
      obtain ⟨pw, -, rfl⟩ := hp
      dsimp only
      split
      · refine mkAmbiguity_noUnary (d := .outcome h) trivial _ ?_
        intro t ht
        simp only [List.mem_map] at ht
        obtain ⟨a, -, rfl⟩ := ht
        exact hafter _ _ a
      · refine mkAmbiguity_noUnary (d := .outcome h) trivial _ ?_
        intro t ht
        simp only [List.mem_map] at ht
        obtain ⟨a, -, rfl⟩ := ht
        exact hafter _ _ a
      · split
        · rename_i hdec
          split
          · simp only [Responsibility.GTree.NoUnary]
            refine ⟨?_, fun i => ?_⟩
            · simp only [EventGameForm.isDecision, Bool.and_eq_true, decide_eq_true_eq] at hdec
              simp only [treeSig, Responsibility.Ix.elems, List.length_finRange]
              have := hdec.2
              simp only [EventGameForm.menuAt, EventGameForm.label] at this ⊢
              omega
            · split
              · exact hafter _ _ _
              · trivial
          · trivial
        · split
          · refine mkAmbiguity_noUnary (d := .outcome h) trivial _ ?_
            intro t ht
            simp only [List.mem_map] at ht
            obtain ⟨a, -, rfl⟩ := ht
            exact hafter _ _ a
          · refine mkChance_noUnary (d := .outcome h) trivial _ ?_
            intro p hp
            simp only [List.mem_map] at hp
            obtain ⟨aw, -, rfl⟩ := hp
            exact hafter _ _ _

/-! #### Outcomes of a tree and positive chance weights -/

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- every outcome of `t` satisfies `P` -/
def OutcomesSat (P : O → Prop) (t : Responsibility.GTree Sg O K) : Prop :=
  ∀ (q : Responsibility.Path t) (o : O), q.outcome? = some o → P o

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
theorem outcomesSat_of_steps {P : O → Prop} {t : Responsibility.GTree Sg O K}
    (hroot : ∀ o, t = .outcome o → P o)
    (hs : ∀ s : Responsibility.Step t, OutcomesSat P s.target) : OutcomesSat P t := by
  intro q o hq
  cases q with
  | here =>
    cases t with
    | outcome o' =>
      simp only [Responsibility.Path.outcome?, Responsibility.Path.subtree_here,
        Option.some.injEq] at hq
      exact hroot o (by rw [hq])
    | _ => simp [Responsibility.Path.outcome?] at hq
  | cons s q' => exact hs s q' o hq

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
theorem outcomesSat_outcome {P : O → Prop} {o : O} (h : P o) :
    OutcomesSat P (.outcome o : Responsibility.GTree Sg O K) :=
  outcomesSat_of_steps (fun _ ho => by cases ho; exact h) (fun s => by cases s)

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
theorem outcomesSat_decision {P : O → Prop} {y : Sg.Y}
    {child : Sg.Act y → Responsibility.GTree Sg O K} (h : ∀ a, OutcomesSat P (child a)) :
    OutcomesSat P (.decision y child) :=
  outcomesSat_of_steps (fun _ ho => by cases ho) (fun s => by cases s with | dec a => exact h a)

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
theorem getD_mem_of_lt {α : Type} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
theorem outcomesSat_mkChance {P : O → Prop} {d : Responsibility.GTree Sg O K}
    (hd : OutcomesSat P d) :
    ∀ l : List (K × Responsibility.GTree Sg O K), (∀ p ∈ l, OutcomesSat P p.2) →
      OutcomesSat P (mkChance d l)
  | [], _ => hd
  | [p], h => h p (by simp)
  | p :: q :: l, h => by
      refine outcomesSat_of_steps (fun _ ho => by cases ho) (fun s => ?_)
      cases s with
      | chn i =>
        exact h _ (getD_mem_of_lt _ _ _ (by simp only [List.length_cons]; omega))

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
theorem outcomesSat_mkAmbiguity {P : O → Prop} {d : Responsibility.GTree Sg O K}
    (hd : OutcomesSat P d) :
    ∀ l : List (Responsibility.GTree Sg O K), (∀ t ∈ l, OutcomesSat P t) →
      OutcomesSat P (mkAmbiguity d l)
  | [], _ => hd
  | [t], h => h t (by simp)
  | t :: u :: l, h => by
      refine outcomesSat_of_steps (fun _ ho => by cases ho) (fun s => ?_)
      cases s with
      | amb i =>
        exact h _ (getD_mem_of_lt _ _ _ (by simp only [List.length_cons]; omega))

omit [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
theorem posB_mkChance {d : Responsibility.GTree Sg O K} (hd : posB d = true) :
    ∀ l : List (K × Responsibility.GTree Sg O K), (∀ p ∈ l, 0 < p.1 ∧ posB p.2 = true) →
      posB (mkChance d l) = true
  | [], _ => hd
  | [p], h => (h p (by simp)).2
  | p :: q :: l, h => by
      simp only [mkChance, posB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      refine ⟨fun i _ => ?_, fun i _ => ?_⟩
      · exact (h _ (getD_mem_of_lt _ _ _ (by simp only [List.length_cons]; omega))).1
      · exact (h _ (getD_mem_of_lt _ _ _ (by simp only [List.length_cons]; omega))).2

omit [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
theorem posB_mkAmbiguity {d : Responsibility.GTree Sg O K} (hd : posB d = true) :
    ∀ l : List (Responsibility.GTree Sg O K), (∀ t ∈ l, posB t = true) →
      posB (mkAmbiguity d l) = true
  | [], _ => hd
  | [t], h => h t (by simp)
  | t :: u :: l, h => by
      simp only [mkAmbiguity, posB, List.all_eq_true]
      exact fun i _ => h _ (getD_mem_of_lt _ _ _ (by simp only [List.length_cons]; omega))

/-! #### The canonical form `normal` (the core is frozen, so these sit here) -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem mem_normal {α : Type} [DecidableEq α] {d : FinDist K α} {a : α} {w : K}
    (h : (a, w) ∈ d.normal.entries) : d.Charges a ∧ w = d.weight a := by
  simp only [FinDist.normal, List.mem_map, List.mem_dedup] at h
  obtain ⟨a', ha', he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨(FinDist.mem_support_iff d a').1 ha', rfl⟩

omit [DecidableEq X] in
theorem pos_of_mem_normal {α : Type} [DecidableEq α] {d : FinDist K α} (hd : d.NonNeg) {a : α}
    {w : K} (h : (a, w) ∈ d.normal.entries) : 0 < w := by
  obtain ⟨⟨w', hw', hne⟩, rfl⟩ := mem_normal h
  have hpos : 0 < w' := lt_of_le_of_ne (hd _ hw') (Ne.symm hne)
  have hmem : w' ∈ (d.entries.filter fun p => p.1 = a).map Prod.snd :=
    List.mem_map.2 ⟨(a, w'), List.mem_filter.2 ⟨hw', by simp⟩, rfl⟩
  have hnn : ∀ x ∈ (d.entries.filter fun p => p.1 = a).map Prod.snd, 0 ≤ x := fun x hx => by
    simp only [List.mem_map, List.mem_filter] at hx
    obtain ⟨p, ⟨hp, -⟩, rfl⟩ := hx
    exact hd p hp
  exact lt_of_lt_of_le hpos (List.single_le_sum hnn _ hmem)

/-! #### Histories -/

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
theorem isHistory_snoc [Zero K] (G : EventGameForm S X K) :
    ∀ (x₀ : X) (h : List (Move S X)) (m : Move S X), G.IsHistory x₀ h →
      m.src = EventGameForm.endState x₀ h → G.IsMove m → G.IsHistory x₀ (h ++ [m])
  | x₀, [], m, _, hs, hm => by
      simp only [List.nil_append, EventGameForm.IsHistory, and_true]
      exact ⟨by simpa [EventGameForm.endState] using hs, hm⟩
  | x₀, m' :: h, m, ⟨h1, h2, h3⟩, hs, hm =>
      ⟨h1, h2, isHistory_snoc G m'.dst h m h3
        (by rw [hs, EventGameForm.endState_cons]) hm⟩

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
theorem endState_snoc (x₀ : X) (h : List (Move S X)) (m : Move S X) :
    EventGameForm.endState x₀ (h ++ [m]) = m.dst := by
  simp [EventGameForm.endState]

/-! #### Leaves and positive weights of the unfolding -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem unfold_leaves (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K)
    (occ : List S.Label) (hπ : π.OnMenu) (x₀ : X) :
    ∀ n hist x, G.IsHistory x₀ hist → EventGameForm.endState x₀ hist = x →
      OutcomesSat (G.IsHistory x₀) (unfold G opened π occ n hist x)
  | 0, _, _, hh, _ => outcomesSat_outcome hh
  | n + 1, hist, x, hh, hx => by
      have hafter : ∀ (e : S.E) (y : X) (a : S.A), (G.pre x).Charges (e, y) →
          a ∈ G.menuAt e y →
          OutcomesSat (G.IsHistory x₀) (mkChance (.outcome hist) <|
            (G.land e y a).normal.entries.map fun xw =>
              (xw.2, unfold G opened π occ n (hist ++ [⟨x, e, y, a, xw.1⟩]) xw.1)) := by
        intro e y a hc ha
        refine outcomesSat_mkChance (outcomesSat_outcome hh) _ ?_
        intro p hp
        simp only [List.mem_map] at hp
        obtain ⟨xw, hxw, rfl⟩ := hp
        have hm : G.IsMove ⟨x, e, y, a, xw.1⟩ := ⟨hc, ha, (mem_normal hxw).1⟩
        exact unfold_leaves G opened π occ hπ x₀ n _ _
          (isHistory_snoc G x₀ hist _ hh hx.symm hm) (endState_snoc _ _ _)
      simp only [unfold]
      refine outcomesSat_mkChance (outcomesSat_outcome hh) _ ?_
      intro p hp
      simp only [List.mem_map] at hp
      obtain ⟨pw, hpw, rfl⟩ := hp
      have hc : (G.pre x).Charges pw.1 := (mem_normal hpw).1
      dsimp only
      split
      · refine outcomesSat_mkAmbiguity (outcomesSat_outcome hh) _ ?_
        intro t ht
        simp only [List.mem_map] at ht
        obtain ⟨a, ha, rfl⟩ := ht
        exact hafter _ _ a hc ha
      · refine outcomesSat_mkAmbiguity (outcomesSat_outcome hh) _ ?_
        intro t ht
        simp only [List.mem_map] at ht
        obtain ⟨a, ha, rfl⟩ := ht
        exact hafter _ _ a hc (List.mem_of_mem_take ha)
      · split
        · split
          · refine outcomesSat_decision fun i => ?_
            split
            · rename_i a ha
              exact hafter _ _ a hc (List.mem_of_getElem? ha)
            · exact outcomesSat_outcome hh
          · exact outcomesSat_outcome hh
        · split
          · refine outcomesSat_mkAmbiguity (outcomesSat_outcome hh) _ ?_
            intro t ht
            simp only [List.mem_map] at ht
            obtain ⟨a, ha, rfl⟩ := ht
            exact hafter _ _ a hc (List.mem_of_mem_take ha)
          · refine outcomesSat_mkChance (outcomesSat_outcome hh) _ ?_
            intro q hq
            simp only [List.mem_map] at hq
            obtain ⟨aw, haw, rfl⟩ := hq
            exact hafter _ _ aw.1 hc (hπ _ _ _ (mem_normal haw).1)

theorem unfold_posB (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K)
    (occ : List S.Label) (hG : G.WF) (hπ : π.Legal) :
    ∀ n hist x, posB (unfold G opened π occ n hist x) = true
  | 0, _, _ => rfl
  | n + 1, hist, x => by
      have hafter : ∀ (e : S.E) (y : X) (a : S.A), (G.pre x).Charges (e, y) →
          a ∈ G.menuAt e y →
          posB (mkChance (.outcome hist) <|
            (G.land e y a).normal.entries.map fun xw =>
              (xw.2, unfold G opened π occ n (hist ++ [⟨x, e, y, a, xw.1⟩]) xw.1)) = true := by
        intro e y a hc ha
        refine posB_mkChance rfl _ ?_
        intro p hp
        simp only [List.mem_map] at hp
        obtain ⟨xw, hxw, rfl⟩ := hp
        exact ⟨pos_of_mem_normal (hG.land_prob x (e, y) hc a ha).1 hxw,
          unfold_posB G opened π occ hG hπ n _ _⟩
      simp only [unfold]
      refine posB_mkChance rfl _ ?_
      intro p hp
      simp only [List.mem_map] at hp
      obtain ⟨pw, hpw, rfl⟩ := hp
      have hc : (G.pre x).Charges pw.1 := (mem_normal hpw).1
      refine ⟨pos_of_mem_normal (hG.pre_nonneg x) hpw, ?_⟩
      dsimp only
      split
      · refine posB_mkAmbiguity rfl _ ?_
        intro t ht
        simp only [List.mem_map] at ht
        obtain ⟨a, ha, rfl⟩ := ht
        exact hafter _ _ a hc ha
      · refine posB_mkAmbiguity rfl _ ?_
        intro t ht
        simp only [List.mem_map] at ht
        obtain ⟨a, ha, rfl⟩ := ht
        exact hafter _ _ a hc (List.mem_of_mem_take ha)
      · split
        · split
          · simp only [posB, List.all_eq_true]
            intro i _
            split
            · rename_i a ha
              exact hafter _ _ a hc (List.mem_of_getElem? ha)
            · rfl
          · rfl
        · split
          · refine posB_mkAmbiguity rfl _ ?_
            intro t ht
            simp only [List.mem_map] at ht
            obtain ⟨a, ha, rfl⟩ := ht
            exact hafter _ _ a hc (List.mem_of_mem_take ha)
          · refine posB_mkChance rfl _ ?_
            intro q hq
            simp only [List.mem_map] at hq
            obtain ⟨aw, haw, rfl⟩ := hq
            have hmenu : aw.1 ∈ G.menuAt pw.1.1 pw.1.2 := hπ.onMenu _ _ _ (mem_normal haw).1
            have hne : S.menu pw.1.1 (G.infoAt pw.1.1 pw.1.2) ≠ [] :=
              List.ne_nil_of_mem hmenu
            exact ⟨pos_of_mem_normal (hπ.prob _ _ hne).1 haw, hafter _ _ aw.1 hc hmenu⟩

/-! #### Well-formedness of the unfolding -/

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- every label of a decision node of `t` satisfies `P` -/
def DecLabelsSat (P : Sg.Y → Prop) (t : Responsibility.GTree Sg O K) : Prop :=
  ∀ y, Responsibility.positionsWithLabel y t ≠ [] → P y

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
theorem decLabelsSat_outcome {P : Sg.Y → Prop} {o : O} :
    DecLabelsSat P (.outcome o : Responsibility.GTree Sg O K) :=
  fun _ hy => (hy rfl).elim

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
theorem DecLabelsSat.mono {P Q : Sg.Y → Prop} {t : Responsibility.GTree Sg O K}
    (h : DecLabelsSat P t) (hPQ : ∀ y, P y → Q y) : DecLabelsSat Q t :=
  fun y hy => hPQ y (h y hy)

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
theorem decLabelsSat_decision {P : Sg.Y → Prop} {y' : Sg.Y}
    {child : Sg.Act y' → Responsibility.GTree Sg O K} (hP : P y')
    (hc : ∀ a, DecLabelsSat P (child a)) : DecLabelsSat P (.decision y' child) := by
  intro y hy
  by_cases hyy : y' = y
  · exact hyy ▸ hP
  · simp only [Responsibility.positionsWithLabel, hyy, ite_false, List.nil_append, ne_eq,
      List.flatMap_eq_nil_iff, not_forall] at hy
    obtain ⟨a, -, ha⟩ := hy
    exact hc a y fun h => ha (by rw [h]; rfl)

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
theorem decLabelsSat_chance {P : Sg.Y → Prop} {ι : Responsibility.Ix} {p : ι.T → K}
    {child : ι.T → Responsibility.GTree Sg O K} (hc : ∀ i, DecLabelsSat P (child i)) :
    DecLabelsSat P (.chance ι p child) := by
  intro y hy
  simp only [Responsibility.positionsWithLabel, ne_eq, List.flatMap_eq_nil_iff,
    not_forall] at hy
  obtain ⟨i, -, hi⟩ := hy
  exact hc i y fun h => hi (by rw [h]; rfl)

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
theorem decLabelsSat_ambiguity {P : Sg.Y → Prop} {ι : Responsibility.Ix}
    {child : ι.T → Responsibility.GTree Sg O K} (hc : ∀ i, DecLabelsSat P (child i)) :
    DecLabelsSat P (.ambiguity ι child) := by
  intro y hy
  simp only [Responsibility.positionsWithLabel, ne_eq, List.flatMap_eq_nil_iff,
    not_forall] at hy
  obtain ⟨i, -, hi⟩ := hy
  exact hc i y fun h => hi (by rw [h]; rfl)

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
theorem decLabelsSat_mkChance {P : Sg.Y → Prop} {d : Responsibility.GTree Sg O K}
    (hd : DecLabelsSat P d) :
    ∀ l : List (K × Responsibility.GTree Sg O K), (∀ p ∈ l, DecLabelsSat P p.2) →
      DecLabelsSat P (mkChance d l)
  | [], _ => hd
  | [p], h => h p (by simp)
  | p :: q :: l, h => decLabelsSat_chance fun i =>
      h _ (getD_mem_of_lt _ _ _ (by simp only [List.length_cons]; omega))

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
theorem decLabelsSat_mkAmbiguity {P : Sg.Y → Prop} {d : Responsibility.GTree Sg O K}
    (hd : DecLabelsSat P d) :
    ∀ l : List (Responsibility.GTree Sg O K), (∀ t ∈ l, DecLabelsSat P t) →
      DecLabelsSat P (mkAmbiguity d l)
  | [], _ => hd
  | [t], h => h t (by simp)
  | t :: u :: l, h => decLabelsSat_ambiguity fun i =>
      h _ (getD_mem_of_lt _ _ _ (by simp only [List.length_cons]; omega))

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
theorem countLabel_eq_zero {y : Sg.Y} {t : Responsibility.GTree Sg O K}
    (h : DecLabelsSat (fun y' => y' ≠ y) t) : t.countLabel y = 0 := by
  unfold Responsibility.GTree.countLabel
  rw [List.length_eq_zero_iff]
  by_contra hne
  exact h y hne rfl

omit [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
theorem wfB_mkChance {d : Responsibility.GTree Sg O K} (hd : d.wfB = true) :
    ∀ l : List (K × Responsibility.GTree Sg O K), (∀ p ∈ l, 0 ≤ p.1 ∧ p.2.wfB = true) →
      (2 ≤ l.length → (l.map Prod.fst).sum = 1) → (mkChance d l).wfB = true
  | [], _, _ => hd
  | [p], h, _ => (h p (by simp)).2
  | p :: q :: l, h, hs => by
      simp only [mkChance, Responsibility.GTree.wfB, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq]
      have hmem : ∀ i : Fin (l.length + 1 + 1), (p :: q :: l).getD i.val (0, d) ∈ p :: q :: l :=
        fun i => getD_mem_of_lt _ _ _ (by simp only [List.length_cons]; omega)
      refine ⟨⟨fun i _ => (h _ (hmem i)).1, ?_⟩, fun i _ => (h _ (hmem i)).2⟩
      have heq : ((Responsibility.Ix.fin (l.length + 1)).elems.map fun i =>
          ((p :: q :: l).getD i.val (0, d)).1) = (p :: q :: l).map Prod.fst := by
        apply List.ext_getElem
        · simp [Responsibility.Ix.elems]
        · intro k _ h₂
          have hk : k < (p :: q :: l).length := by simpa using h₂
          simp only [Responsibility.Ix.elems, List.getElem_map, List.getElem_finRange,
            Fin.val_cast]
          rw [List.getD_eq_getElem _ _ hk]
      rw [heq]
      exact hs (by simp)

omit [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
theorem wfB_mkAmbiguity {d : Responsibility.GTree Sg O K} (hd : d.wfB = true) :
    ∀ l : List (Responsibility.GTree Sg O K), (∀ t ∈ l, t.wfB = true) →
      (mkAmbiguity d l).wfB = true
  | [], _ => hd
  | [t], h => h t (by simp)
  | t :: u :: l, h => by
      simp only [mkAmbiguity, Responsibility.GTree.wfB, List.all_eq_true]
      exact fun i _ => h _ (getD_mem_of_lt _ _ _ (by simp only [List.length_cons]; omega))

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X] in
theorem normal_sum {α : Type} [DecidableEq α] (d : FinDist K α) :
    (d.normal.entries.map Prod.snd).sum = d.mass := by
  have h1 := FinDist.mass_toFinsupp d.normal
  rw [FinDist.toFinsupp_normal, FinDist.mass_toFinsupp] at h1
  exact h1.symm

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
theorem exists_charges {α : Type} {d : FinDist K α} (h : d.mass ≠ 0) : ∃ a, d.Charges a := by
  by_contra hc
  rw [not_exists] at hc
  apply h
  unfold FinDist.mass
  apply List.sum_eq_zero
  intro w hw
  simp only [List.mem_map] at hw
  obtain ⟨p, hp, rfl⟩ := hw
  by_contra hne
  exact hc p.1 ⟨p.2, hp, hne⟩

omit [DecidableEq K] [DecidableEq X] in
theorem exists_move (G : EventGameForm S X K) (hG : G.WF) {x : X} {e : S.E} {y : X}
    (hc : (G.pre x).Charges (e, y)) : ∃ a x', G.IsMove ⟨x, e, y, a, x'⟩ := by
  obtain ⟨hne, -⟩ := hG.menu_ok x (e, y) hc
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
  have hp := hG.land_prob x (e, y) hc a ha
  obtain ⟨x', hx'⟩ := exists_charges (by rw [hp.2]; exact one_ne_zero)
  exact ⟨a, x', hc, ha, hx'⟩

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
theorem isHistory_append [Zero K] (G : EventGameForm S X K) :
    ∀ (x₀ : X) (h₁ h₂ : List (Move S X)), G.IsHistory x₀ h₁ →
      G.IsHistory (EventGameForm.endState x₀ h₁) h₂ → G.IsHistory x₀ (h₁ ++ h₂)
  | _, [], _, _, h2 => h2
  | _, m :: h₁, h₂, ⟨h1, h2', h3⟩, h4 =>
      ⟨h1, h2', isHistory_append G m.dst h₁ h₂ h3 (by rwa [EventGameForm.endState_cons] at h4)⟩

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
theorem decisionLabels_append [Zero K] (G : EventGameForm S X K) (who : S.M → Bool)
    (h₁ h₂ : List (Move S X)) :
    G.decisionLabels who (h₁ ++ h₂) = G.decisionLabels who h₁ ++ G.decisionLabels who h₂ := by
  simp [EventGameForm.decisionLabels, List.filter_append]

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
theorem decisionLabels_single [Zero K] (G : EventGameForm S X K) (who : S.M → Bool)
    (m : Move S X) (h : G.isDecision who m.e m.y = true) :
    G.decisionLabels who [m] = [G.labelOf m] := by
  simp [EventGameForm.decisionLabels, h]

theorem ne_of_nodup {α : Type} {A B : List α} {a b : α} (h : (A ++ a :: (B ++ [b])).Nodup) :
    a ≠ b := by
  intro hab
  subst hab
  have h2 := (List.nodup_append.1 h).2.1
  simp at h2

/-- the labels of decision nodes below a state `x`: labels of the last decision move of a
history from `x` -/
abbrev LabelBelow (G : EventGameForm S X K) (opened : S.M → Bool) (occ : List S.Label) (x : X)
    (l : (treeSig S occ).Y) : Prop :=
  ∃ (m : Move S X) (h' : List (Move S X)), G.IsHistory x (h' ++ [m]) ∧
    G.isDecision opened m.e m.y = true ∧ l.1 = G.labelOf m

theorem unfold_wf (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K)
    (occ : List S.Label) (hG : G.WF) (hπ : π.Legal) (x₀ : X)
    (hna : G.NoAbsentMindedness opened x₀) :
    ∀ n hist x, G.IsHistory x₀ hist → EventGameForm.endState x₀ hist = x →
      (unfold G opened π occ n hist x).wfB = true ∧
        DecLabelsSat (LabelBelow G opened occ x) (unfold G opened π occ n hist x)
  | 0, _, _, _, _ => ⟨rfl, decLabelsSat_outcome⟩
  | n + 1, hist, x, hh, hx => by
      have hafter : ∀ (e : S.E) (y : X) (a : S.A), (G.pre x).Charges (e, y) →
          a ∈ G.menuAt e y →
          (mkChance (.outcome hist) <| (G.land e y a).normal.entries.map fun xw =>
              (xw.2, unfold G opened π occ n (hist ++ [⟨x, e, y, a, xw.1⟩]) xw.1)).wfB = true ∧
          DecLabelsSat (fun l => LabelBelow G opened occ x l ∧
              (G.isDecision opened e y = true → l.1 ≠ G.label e y))
            (mkChance (.outcome hist) <| (G.land e y a).normal.entries.map fun xw =>
              (xw.2, unfold G opened π occ n (hist ++ [⟨x, e, y, a, xw.1⟩]) xw.1)) := by
        intro e y a hc ha
        have hprob := hG.land_prob x (e, y) hc a ha
        refine ⟨wfB_mkChance rfl _ ?_ ?_, decLabelsSat_mkChance decLabelsSat_outcome _ ?_⟩
        · intro p hp
          simp only [List.mem_map] at hp
          obtain ⟨xw, hxw, rfl⟩ := hp
          have hm : G.IsMove ⟨x, e, y, a, xw.1⟩ := ⟨hc, ha, (mem_normal hxw).1⟩
          exact ⟨le_of_lt (pos_of_mem_normal hprob.1 hxw),
            (unfold_wf G opened π occ hG hπ x₀ hna n _ _
              (isHistory_snoc G x₀ hist _ hh hx.symm hm) (endState_snoc _ _ _)).1⟩
        · intro _
          simp only [List.map_map, Function.comp_def]
          rw [normal_sum]
          exact hprob.2
        · intro p hp
          simp only [List.mem_map] at hp
          obtain ⟨xw, hxw, rfl⟩ := hp
          have hm : G.IsMove ⟨x, e, y, a, xw.1⟩ := ⟨hc, ha, (mem_normal hxw).1⟩
          have hH := isHistory_snoc G x₀ hist _ hh hx.symm hm
          refine (unfold_wf G opened π occ hG hπ x₀ hna n _ _ hH
            (endState_snoc _ _ _)).2.mono ?_
          rintro l ⟨m', h', hh', hd', hl'⟩
          refine ⟨⟨m', ⟨x, e, y, a, xw.1⟩ :: h', ⟨rfl, hm, hh'⟩, hd', hl'⟩, fun hdec heq => ?_⟩
          have hH2 : G.IsHistory x₀ ((hist ++ [⟨x, e, y, a, xw.1⟩]) ++ (h' ++ [m'])) :=
            isHistory_append G x₀ _ _ hH (by rwa [endState_snoc])
          have hnd := hna _ hH2
          rw [decisionLabels_append, decisionLabels_append, decisionLabels_append,
            decisionLabels_single G opened _ hdec, decisionLabels_single G opened _ hd'] at hnd
          simp only [List.append_assoc, List.singleton_append] at hnd
          exact ne_of_nodup hnd (by rw [← hl', heq]; rfl)
      simp only [unfold]
      refine ⟨wfB_mkChance rfl _ ?_ ?_, decLabelsSat_mkChance decLabelsSat_outcome _ ?_⟩
      rotate_left
      · intro hlen
        simp only [List.map_map, Function.comp_def]
        rw [normal_sum]
        rcases hG.pre_mass x with ht | hm
        · exfalso
          simp only [EventGameForm.isTerminal, List.isEmpty_iff] at ht
          simp [FinDist.normal, FinDist.support, ht] at hlen
        · exact hm
      all_goals
        intro p hp
        simp only [List.mem_map] at hp
        obtain ⟨pw, hpw, rfl⟩ := hp
        have hc : (G.pre x).Charges pw.1 := (mem_normal hpw).1
      · -- the labels
        dsimp only
        split
        · refine decLabelsSat_mkAmbiguity decLabelsSat_outcome _ ?_
          intro t ht
          simp only [List.mem_map] at ht
          obtain ⟨a, ha, rfl⟩ := ht
          exact (hafter _ _ a hc ha).2.mono fun _ h => h.1
        · refine decLabelsSat_mkAmbiguity decLabelsSat_outcome _ ?_
          intro t ht
          simp only [List.mem_map] at ht
          obtain ⟨a, ha, rfl⟩ := ht
          exact (hafter _ _ a hc (List.mem_of_mem_take ha)).2.mono fun _ h => h.1
        · split
          · rename_i hdec
            split
            · refine decLabelsSat_decision ?_ fun i => ?_
              · obtain ⟨a, x', hm⟩ := exists_move G hG hc
                exact ⟨⟨x, pw.1.1, pw.1.2, a, x'⟩, [], ⟨rfl, hm, trivial⟩, hdec, rfl⟩
              · split
                · rename_i a ha
                  exact (hafter _ _ a hc (List.mem_of_getElem? ha)).2.mono fun _ h => h.1
                · exact decLabelsSat_outcome
            · exact decLabelsSat_outcome
          · split
            · refine decLabelsSat_mkAmbiguity decLabelsSat_outcome _ ?_
              intro t ht
              simp only [List.mem_map] at ht
              obtain ⟨a, ha, rfl⟩ := ht
              exact (hafter _ _ a hc (List.mem_of_mem_take ha)).2.mono fun _ h => h.1
            · refine decLabelsSat_mkChance decLabelsSat_outcome _ ?_
              intro q hq
              simp only [List.mem_map] at hq
              obtain ⟨aw, haw, rfl⟩ := hq
              exact (hafter _ _ aw.1 hc (hπ.onMenu _ _ _ (mem_normal haw).1)).2.mono
                fun _ h => h.1
      · -- the weights and the subtrees
        refine ⟨le_of_lt (pos_of_mem_normal (hG.pre_nonneg x) hpw), ?_⟩
        dsimp only
        split
        · refine wfB_mkAmbiguity rfl _ ?_
          intro t ht
          simp only [List.mem_map] at ht
          obtain ⟨a, ha, rfl⟩ := ht
          exact (hafter _ _ a hc ha).1
        · refine wfB_mkAmbiguity rfl _ ?_
          intro t ht
          simp only [List.mem_map] at ht
          obtain ⟨a, ha, rfl⟩ := ht
          exact (hafter _ _ a hc (List.mem_of_mem_take ha)).1
        · split
          · rename_i hdec
            split
            · rename_i hl
              simp only [Responsibility.GTree.wfB, Bool.and_eq_true, List.all_eq_true,
                decide_eq_true_eq]
              refine ⟨fun i _ => ?_, fun i _ => ?_⟩
              · split
                · rename_i a ha
                  refine countLabel_eq_zero ((hafter _ _ a hc (List.mem_of_getElem? ha)).2.mono
                    fun l' h heq => ?_)
                  exact h.2 hdec (by rw [heq])
                · rfl
              · split
                · rename_i a ha
                  exact (hafter _ _ a hc (List.mem_of_getElem? ha)).1
                · rfl
            · rfl
          · split
            · refine wfB_mkAmbiguity rfl _ ?_
              intro t ht
              simp only [List.mem_map] at ht
              obtain ⟨a, ha, rfl⟩ := ht
              exact (hafter _ _ a hc (List.mem_of_mem_take ha)).1
            · refine wfB_mkChance rfl _ ?_ ?_
              · intro q hq
                simp only [List.mem_map] at hq
                obtain ⟨aw, haw, rfl⟩ := hq
                have hmenu : aw.1 ∈ G.menuAt pw.1.1 pw.1.2 :=
                  hπ.onMenu _ _ _ (mem_normal haw).1
                exact ⟨le_of_lt (pos_of_mem_normal (hπ.prob _ _ (List.ne_nil_of_mem hmenu)).1 haw),
                  (hafter _ _ aw.1 hc hmenu).1⟩
              · intro hlen
                simp only [List.map_map, Function.comp_def]
                rw [normal_sum]
                obtain ⟨aw, haw⟩ :
                    ∃ aw, aw ∈ (π pw.1.1 (G.infoAt pw.1.1 pw.1.2)).normal.entries := by
                  rcases hE : (π pw.1.1 (G.infoAt pw.1.1 pw.1.2)).normal.entries with _ | ⟨aw, _⟩
                  · simp [hE] at hlen
                  · exact ⟨aw, by simp⟩
                have hmenu : aw.1 ∈ G.menuAt pw.1.1 pw.1.2 :=
                  hπ.onMenu _ _ _ (mem_normal haw).1
                exact (hπ.prob _ _ (List.ne_nil_of_mem hmenu)).2

/-! #### Every leaf is a whole play -/

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- the default of `mkChance` matters only for the empty list -/
theorem outcomesSat_mkChance' {P : O → Prop} {d : Responsibility.GTree Sg O K} :
    ∀ l : List (K × Responsibility.GTree Sg O K), (l = [] → OutcomesSat P d) →
      (∀ p ∈ l, OutcomesSat P p.2) → OutcomesSat P (mkChance d l)
  | [], hd, _ => hd rfl
  | [p], _, h => h p (by simp)
  | p :: q :: l, _, h => by
      refine outcomesSat_of_steps (fun _ ho => by cases ho) (fun s => ?_)
      cases s with
      | chn i =>
        exact h _ (getD_mem_of_lt _ _ _ (by simp only [List.length_cons]; omega))

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] in
/-- the default of `mkAmbiguity` matters only for the empty list -/
theorem outcomesSat_mkAmbiguity' {P : O → Prop} {d : Responsibility.GTree Sg O K} :
    ∀ l : List (Responsibility.GTree Sg O K), (l = [] → OutcomesSat P d) →
      (∀ t ∈ l, OutcomesSat P t) → OutcomesSat P (mkAmbiguity d l)
  | [], hd, _ => hd rfl
  | [t], _, h => h t (by simp)
  | t :: u :: l, _, h => by
      refine outcomesSat_of_steps (fun _ ho => by cases ho) (fun s => ?_)
      cases s with
      | amb i =>
        exact h _ (getD_mem_of_lt _ _ _ (by simp only [List.length_cons]; omega))

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X] in
theorem normal_ne_nil {α : Type} [DecidableEq α] {d : FinDist K α} (h : d.mass = 1) :
    d.normal.entries ≠ [] := by
  intro he
  have := normal_sum d
  rw [he, h] at this
  simp at this

omit [DecidableEq K] [DecidableEq X] in
theorem rank_pos_of_charges (G : EventGameForm S X K) (hG : G.WF) {x : X} {e : S.E} {y : X}
    (hc : (G.pre x).Charges (e, y)) : 0 < G.rank x := by
  obtain ⟨a, x', hm⟩ := exists_move G hG hc
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hG.rank_lt _ hm)

omit [DecidableEq K] [DecidableEq X] in
theorem terminal_of_rank_zero (G : EventGameForm S X K) (hG : G.WF) {x : X}
    (h0 : G.rank x = 0) : G.isTerminal x = true := by
  rcases hG.pre_mass x with ht | hm
  · exact ht
  · obtain ⟨⟨e, y⟩, hp⟩ := exists_charges (d := G.pre x) (by rw [hm]; exact one_ne_zero)
    have := rank_pos_of_charges G hG hp
    omega

omit [IsStrictOrderedRing K] in
theorem terminal_of_normal_nil (G : EventGameForm S X K) (hG : G.WF) {x : X}
    (h : (G.pre x).normal.entries = []) : G.isTerminal x = true := by
  rcases hG.pre_mass x with ht | hm
  · exact ht
  · exact absurd h (normal_ne_nil hm)

theorem unfold_terminal (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K)
    (hG : G.WF) (hπ : π.Legal) (x₀ : X) :
    ∀ n hist x, G.IsHistory x₀ hist → EventGameForm.endState x₀ hist = x → G.rank x ≤ n →
      OutcomesSat (fun h => G.isTerminal (EventGameForm.endState x₀ h) = true)
        (unfold G opened π (occLabels G opened x₀) n hist x)
  | 0, hist, x, _, hx, hr => outcomesSat_outcome (by
      show G.isTerminal (EventGameForm.endState x₀ hist) = true
      rw [hx]
      exact terminal_of_rank_zero G hG (by omega))
  | n + 1, hist, x, hh, hx, hr => by
      have hterm : G.isTerminal x = true →
          OutcomesSat (fun h => G.isTerminal (EventGameForm.endState x₀ h) = true)
            (.outcome hist : Responsibility.GTree (treeSig S (occLabels G opened x₀))
              (List (Move S X)) K) := fun ht => outcomesSat_outcome (by
        show G.isTerminal (EventGameForm.endState x₀ hist) = true
        rw [hx]
        exact ht)
      have hmenu : ∀ (e : S.E) (y : X), (G.pre x).Charges (e, y) → G.menuAt e y ≠ [] :=
        fun e y hc => (hG.menu_ok x (e, y) hc).1
      have hafter : ∀ (e : S.E) (y : X) (a : S.A), (G.pre x).Charges (e, y) →
          a ∈ G.menuAt e y →
          OutcomesSat (fun h => G.isTerminal (EventGameForm.endState x₀ h) = true)
            (mkChance (.outcome hist) <| (G.land e y a).normal.entries.map fun xw =>
              (xw.2, unfold G opened π (occLabels G opened x₀) n
                (hist ++ [⟨x, e, y, a, xw.1⟩]) xw.1)) := by
        intro e y a hc ha
        refine outcomesSat_mkChance' _ (fun hnil => ?_) ?_
        · exact absurd (List.map_eq_nil_iff.1 hnil)
            (normal_ne_nil (hG.land_prob x (e, y) hc a ha).2)
        intro p hp
        simp only [List.mem_map] at hp
        obtain ⟨xw, hxw, rfl⟩ := hp
        have hm : G.IsMove ⟨x, e, y, a, xw.1⟩ := ⟨hc, ha, (mem_normal hxw).1⟩
        have hlt : G.rank xw.1 < G.rank x := hG.rank_lt _ hm
        exact unfold_terminal G opened π hG hπ x₀ n _ _
          (isHistory_snoc G x₀ hist _ hh hx.symm hm) (endState_snoc _ _ _) (by omega)
      simp only [unfold]
      refine outcomesSat_mkChance' _
        (fun hnil => hterm (terminal_of_normal_nil G hG (List.map_eq_nil_iff.1 hnil))) ?_
      intro p hp
      simp only [List.mem_map] at hp
      obtain ⟨pw, hpw, rfl⟩ := hp
      have hc : (G.pre x).Charges pw.1 := (mem_normal hpw).1
      have htake : ∀ f : S.A → Responsibility.GTree (treeSig S (occLabels G opened x₀))
          (List (Move S X)) K, ((G.menuAt pw.1.1 pw.1.2).take 1).map f ≠ [] := by
        intro f hnil
        rw [List.map_eq_nil_iff, List.take_eq_nil_iff] at hnil
        exact hmenu _ _ hc (hnil.resolve_left one_ne_zero)
      dsimp only
      split
      · refine outcomesSat_mkAmbiguity' _
          (fun hnil => absurd (List.map_eq_nil_iff.1 hnil) (hmenu _ _ hc)) ?_
        intro t ht
        simp only [List.mem_map] at ht
        obtain ⟨a, ha, rfl⟩ := ht
        exact hafter _ _ a hc ha
      · refine outcomesSat_mkAmbiguity' _ (fun hnil => absurd hnil (htake _)) ?_
        intro t ht
        simp only [List.mem_map] at ht
        obtain ⟨a, ha, rfl⟩ := ht
        exact hafter _ _ a hc (List.mem_of_mem_take ha)
      · split
        · rename_i hdec
          split
          · refine outcomesSat_decision fun i => ?_
            split
            · rename_i a ha
              exact hafter _ _ a hc (List.mem_of_getElem? ha)
            · rename_i hnone
              exfalso
              have h4 : (G.menuAt pw.1.1 pw.1.2).length ≤ i.val :=
                List.getElem?_eq_none_iff.1 hnone
              have h2 : i.val < (G.menuAt pw.1.1 pw.1.2).length - 1 + 1 := i.isLt
              have h3 : 0 < (G.menuAt pw.1.1 pw.1.2).length :=
                List.length_pos_of_ne_nil (hmenu _ _ hc)
              rw [Nat.sub_add_cancel h3] at h2
              exact absurd h4 (Nat.not_le.2 h2)
          · rename_i hl
            exfalso
            apply hl
            obtain ⟨a, x', hm⟩ := exists_move G hG hc
            have hr0 := G.rank_endState_add_length hG.rank_lt hist x₀ hh
            have hpos := rank_pos_of_charges G hG hc
            rw [hx] at hr0
            rw [mem_occLabels]
            refine ⟨hist ++ [⟨x, pw.1.1, pw.1.2, a, x'⟩],
              isHistory_snoc G x₀ hist _ hh hx.symm hm, ?_, ?_⟩
            · simp only [List.length_append, List.length_singleton]
              omega
            · rw [decisionLabels_append,
                decisionLabels_single G opened ⟨x, pw.1.1, pw.1.2, a, x'⟩ hdec]
              exact List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl))
        · split
          · refine outcomesSat_mkAmbiguity' _ (fun hnil => absurd hnil (htake _)) ?_
            intro t ht
            simp only [List.mem_map] at ht
            obtain ⟨a, ha, rfl⟩ := ht
            exact hafter _ _ a hc (List.mem_of_mem_take ha)
          · refine outcomesSat_mkChance' _ (fun hnil => ?_) ?_
            · exact absurd (List.map_eq_nil_iff.1 hnil)
                (normal_ne_nil (hπ.prob _ _ (hmenu _ _ hc)).2)
            intro q hq
            simp only [List.mem_map] at hq
            obtain ⟨aw, haw, rfl⟩ := hq
            exact hafter _ _ aw.1 hc (hπ.onMenu _ _ _ (mem_normal haw).1)

end Lemmas

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the view has no unary node, for every model, opened set, profile and start state -/
theorem treeView_noUnary (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K)
    (x₀ : X) : TreeViewNoUnary G opened π x₀ :=
  unfold_noUnary G opened π _ _ _ _

/-- **the view is well formed**, under the model's well-formedness, the profile's legality and
the label condition (question D8) -/
theorem treeView_wf (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X) :
    TreeViewWF G opened π x₀ :=
  fun hG hπ hna => (unfold_wf G opened π _ hG hπ x₀ hna _ [] x₀ trivial rfl).1

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- every leaf of the view is a history from `x₀` -/
theorem treeView_leaves (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K)
    (x₀ : X) : TreeViewLeaves G opened π x₀ :=
  fun hπ q h hq => unfold_leaves G opened π _ hπ x₀ _ [] x₀ trivial rfl q h hq

theorem treeView_terminal (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K)
    (x₀ : X) : TreeViewTerminal G opened π x₀ :=
  fun hG hπ q h hq => unfold_terminal G opened π hG hπ x₀ _ [] x₀ trivial rfl le_rfl q h hq

/-- the view has no branch of probability zero -/
theorem treeView_posProb (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K)
    (x₀ : X) : TreeViewPosProb G opened π x₀ :=
  fun hG hπ => unfold_posB G opened π _ hG hπ _ _ _

end Unfold

/-! ### The view of the toy model, evaluated by the kernel -/

namespace Toy

open SafeAgents.Toy

/-- the opened movers: both players (the ambiguity agent always gives ambiguity nodes) -/
def opened : Mv → Bool := fun i => decide (i = Mv.h) || decide (i = Mv.r)

/-- only the human opened; the robot is closed by its policy in `prof` -/
def openedH : Mv → Bool := fun i => decide (i = Mv.h)

/-- the labels of the view: the robot's label at `s1` and the single human label -/
theorem toy_occLabels : occLabels game opened .s0 = [(.eR, .s1), (.eH, .sL)] := by
  decide +kernel

/-- the view of the toy model is well formed in the library's sense (by the kernel) -/
theorem toy_treeView_wf : (treeView game opened prof .s0).WF := by decide +kernel

/-- 18 leaves: two selections of the ambiguity agent times nine histories -/
theorem toy_treeView_leaves :
    ((allPos (treeView game opened prof .s0)).filter fun q =>
      (Responsibility.Path.outcome? q).isSome).length = 18 := by
  decide +kernel

/-- every leaf is a history of the game form (by the kernel, through `mem_histories`) -/
theorem toy_treeView_leaves_hist :
    ∀ q ∈ allPos (treeView game opened prof .s0), ∀ h, q.outcome? = some h →
      game.IsHistory .s0 h := by
  have hb : ((allPos (treeView game opened prof .s0)).all fun q =>
      match q.outcome? with
      | some h => decide (h ∈ game.histories (game.rank .s0) .s0)
      | none => true) = true := by decide +kernel
  intro q hq h hh
  have hq' := List.all_eq_true.1 hb q hq
  rw [hh] at hq'
  exact ((game.mem_histories _ _ h).1 (of_decide_eq_true hq')).1

/-- the view has no unary node and no branch of probability zero (by the kernel) -/
theorem toy_treeView_noUnary_posProb :
    (treeView game opened prof .s0).noUnaryB = true ∧
      posB (treeView game opened prof .s0) = true := by
  decide +kernel

end Toy

end SafeAgents.Resp
