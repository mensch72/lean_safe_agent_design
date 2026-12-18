import Trial.Resp.Unfold

/-!
# Trial: the embedding of the library's trees into event game forms (task 2.3, ruling 49)

The specification is `notes/responsibility-bridge.md`, Sections 1.2 and 3.  A tree
`Responsibility.GTree S O K` with an owner map becomes an event game form whose states are the
positions of the tree (a node is named by its path from the root).  Unfolding the image again
(`treeView` of `Trial/Resp/Unfold.lean`, every agent opened) gives the tree back up to renaming,
for trees without branches of probability zero and without unary nodes (question D7).

* the data: `EMover`, `EEv`, `EInfo`, `embSig`, `embed`; the flag `wp` is an argument
  (question C33, no default); `wpOutcomeChild` is reading (a), used by the examples only.
* the image: `embed_wf`, `embed_noAbsentMindedness`, `embed_treeShaped`,
  `embed_ambiguityObservesState`, `embed_instantSubmoves`, `embed_waypointBeforeEnd_iff`,
  `embed_isDecision_iff`.
* the round trip: `rtSigHom` (labels and actions of the round trip into the tree's), the relation
  `Renaming` (renaming with re-indexing at every node; the library has no such relation),
  `Renaming.toChain`, `roundTrip_renaming`, `roundTrip_needs`.
* the proofs: the image's moves (`embed_isMove`, `snoc_inj`), its decision labels
  (`embed_decLabels_form`), the round trip node by node (`rt_main`), chains through a context
  (`lift_family`).  No statement uses a `sorry`.
-/

namespace SafeAgents.Resp

/-! ### Copies of library declarations (plan rule 28; `DECISIONS.md` Section 6) -/

/-- the enumeration of a shape has no repetitions.  Copy of `Ix.elems_nodup` of
`Responsibility/Results/Prop2.lean` (20 modules). -/
theorem elems_nodup : (a : Responsibility.Ix) → a.elems.Nodup
  | .fin n => List.nodup_finRange _
  | .sum a b => by
      simp only [Responsibility.Ix.elems]
      refine List.Nodup.append ((elems_nodup a).map Sum.inl_injective)
        ((elems_nodup b).map Sum.inr_injective) ?_
      intro x hx hy
      simp only [List.mem_map] at hx hy
      obtain ⟨_, _, rfl⟩ := hx
      obtain ⟨_, _, h⟩ := hy
      cases h
  | .opt a => by
      simp only [Responsibility.Ix.elems]
      refine List.nodup_cons.2 ⟨?_, (elems_nodup a).map (Option.some_injective _)⟩
      simp

/-- two shapes in bijection have enumerations of the same length -/
theorem elems_length_eq {ι ι' : Responsibility.Ix} (e : ι'.T ≃ ι.T) :
    ι'.elems.length = ι.elems.length := by
  have e₁ :=
    List.Nodup.getEquivOfForallMemList _ (elems_nodup ι') (Responsibility.Ix.mem_elems ι')
  have e₂ :=
    List.Nodup.getEquivOfForallMemList _ (elems_nodup ι) (Responsibility.Ix.mem_elems ι)
  simpa using Fintype.card_congr ((e₁.trans e).trans e₂.symm)

/-- a Boolean test on all elements of a shape -/
theorem all_elems_iff {ι : Responsibility.Ix} (f : ι.T → Bool) :
    ι.elems.all f = true ↔ ∀ i, f i = true :=
  ⟨fun h i => List.all_eq_true.1 h i (Responsibility.Ix.mem_elems _ i),
    fun h => List.all_eq_true.2 fun i _ => h i⟩

/-! ### The data of the embedding -/

/-- the movers of an embedded tree: the agents, chance and the ambiguity agent -/
inductive EMover (I : Type) : Type
  | player (i : I)
  | chance
  | amb
  deriving DecidableEq

/-- the event types of an embedded tree: a decision node with label `y`, an ambiguity node, a
chance node -/
inductive EEv (Y : Type) : Type
  | dec (y : Y)
  | amb
  | chn
  deriving DecidableEq

/-- the information states: the dummy value, the label of an information set, a node -/
inductive EInfo (Y P : Type) : Type
  | none
  | label (y : Y)
  | node (p : P)
  deriving DecidableEq

section Embed

open Responsibility (GTree Path Step OwnerMap SigHom)

variable {S : Responsibility.Sig} {O K I : Type}

/-- the weight of a step: 1 at decision and ambiguity nodes, the probability at chance nodes -/
def stepWeight [One K] : {t : GTree S O K} → Step t → K
  | _, .dec _ => 1
  | _, .amb _ => 1
  | _, .chn (p := p) i => p i

/-- the signature of an embedded tree.  Actions are natural numbers: at a decision node the
indices of the label's actions, at an ambiguity node the indices of the children, `0` for
chance. -/
@[reducible] def embSig [DecidableEq I] [DecidableEq O] [DecidableEq K] (T : GTree S O K)
    (ag : OwnerMap S I) : GameSig where
  M := EMover I
  E := EEv S.Y
  B := EInfo S.Y (Path T)
  A := ℕ
  kind := fun
    | .player _ => .player
    | .chance => .chance
    | .amb => .ambiguity
  owner := fun
    | .dec y => .player (ag y)
    | .amb => .amb
    | .chn => .chance
  menu := fun
    | .dec y, _ => List.range (S.act y).elems.length
    | .amb, .node p => List.range (Step.all p.subtree).length
    | .amb, _ => []
    | .chn, _ => [0]

/-- **The embedding** of a tree into an event game form: states are positions, one move per
node, the pre-event state is the node itself; an agent sees the label of its information set
where it moves and the dummy value elsewhere, the ambiguity agent sees the node; no wait; the
waypoint flag is the argument `wp` (question C33); the rank is the height. -/
def embed [DecidableEq I] [DecidableEq O] [Field K] [DecidableEq K] (T : GTree S O K)
    (ag : OwnerMap S I) (wp : Path T → Bool) : EventGameForm (embSig T ag) (Path T) K where
  info := fun i p =>
    match i with
    | .player j =>
        match p.subtree with
        | .decision y _ => if ag y = j then EInfo.label y else EInfo.none
        | _ => EInfo.none
    | .chance => EInfo.none
    | .amb => EInfo.node p
  pre := fun p =>
    match p.subtree with
    | .outcome _ => ⟨[]⟩
    | .decision y _ => FinDist.pure (EEv.dec y, p)
    | .ambiguity _ _ => FinDist.pure (EEv.amb, p)
    | .chance _ _ _ => FinDist.pure (EEv.chn, p)
  land := fun e p k =>
    match e with
    | EEv.chn => ⟨(Step.all p.subtree).map fun s => (p.snoc s, stepWeight s)⟩
    | _ =>
      match (Step.all p.subtree)[k]? with
      | some s => FinDist.pure (p.snoc s)
      | none => ⟨[]⟩
  hold := fun _ => WaitLaw.none
  wp := fun _ p => wp p
  rank := fun p => height p.subtree

/-- reading (a) of question C33: the flag at the nodes with an outcome among their children;
the examples use it to fix `wp`, and nothing depends on it -/
def wpOutcomeChild (T : GTree S O K) : Path T → Bool :=
  fun p => (Step.all p.subtree).any fun s => s.target.isOutcome

variable [DecidableEq I] [DecidableEq O] [Field K] [DecidableEq K]

/-! ### The image -/

omit [Field K] in
/-- the decision moves of the image: exactly the decision nodes with at least two actions -/
theorem embed_isDecision_iff [Field K] (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool)
    (e : EEv S.Y) (p : Path T) :
    (embed T ag wp).isDecision (fun _ => true) e p = true ↔
      ∃ y, e = .dec y ∧ 2 ≤ (S.act y).elems.length := by
  cases e <;> simp [EventGameForm.isDecision, EventGameForm.menuAt]

/-- the ambiguity agent sees the node -/
theorem embed_ambiguityObservesState (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool) :
    (embed T ag wp).AmbiguityObservesState := by
  intro i hi p q hpq
  cases i with
  | player j => simp at hi
  | chance => simp at hi
  | amb => exact EInfo.node.inj hpq

/-- nothing waits, and every draw from a node has that node as its pre-event state -/
theorem embed_instantSubmoves (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool) :
    (embed T ag wp).InstantSubmoves := by
  intro m _ _
  refine ⟨rfl, fun p hp => ?_⟩
  obtain ⟨w, hw, -⟩ := hp
  simp only [embed] at hw
  split at hw <;> simp_all [FinDist.pure]

/-- the occurring labels do not depend on the waypoint flag -/
theorem occLabels_embed_wp (T : GTree S O K) (ag : OwnerMap S I) (wp wp' : Path T → Bool)
    (opened : (embSig T ag).M → Bool) (x₀ : Path T) :
    occLabels (embed T ag wp) opened x₀ = occLabels (embed T ag wp') opened x₀ := by
  have hh : ∀ n x, (embed T ag wp).histories n x = (embed T ag wp').histories n x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; simp only [EventGameForm.histories, ih]; rfl
  simp only [occLabels, hh]
  rfl

/-- the unfolding never reads the waypoint flag (with `occLabels_embed_wp`: the round trip does
not depend on it) -/
theorem unfold_embed_wp (T : GTree S O K) (ag : OwnerMap S I) (wp wp' : Path T → Bool)
    (opened : (embSig T ag).M → Bool) (π : Profile (embSig T ag) K)
    (occ : List (embSig T ag).Label) (n : ℕ) (h : List (Move (embSig T ag) (Path T)))
    (x : Path T) :
    unfold (embed T ag wp) opened π occ n h x = unfold (embed T ag wp') opened π occ n h x := by
  induction n generalizing h x with
  | zero => rfl
  | succ n ih => simp only [unfold, ih]; rfl

/-! #### Facts about the image -/

/-- the event type at the root of a tree -/
def evOf : GTree S O K → Option (EEv S.Y)
  | .outcome _ => none
  | .decision y _ => some (.dec y)
  | .ambiguity _ _ => some .amb
  | .chance _ _ _ => some .chn

theorem embed_pre_charges (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool)
    (p : Path T) (e : EEv S.Y) (y : Path T) :
    ((embed T ag wp).pre p).Charges (e, y) ↔ y = p ∧ evOf p.subtree = some e := by
  simp only [FinDist.Charges, embed]
  split <;> rename_i heq <;> simp [heq, evOf, FinDist.pure] <;> aesop

omit [DecidableEq I] [DecidableEq O] [DecidableEq K] in
theorem waitLaw_none_wf [LinearOrder K] [IsStrictOrderedRing K] :
    WaitWF.WF (WaitLaw.none : WaitLaw K) := by
  refine ⟨⟨fun p hp => ?_, ?_⟩, fun ps hps q hq => ?_⟩
  · simp [WaitLaw.none, FinDist.pure] at hp; simp [hp]
  · simp [WaitLaw.none, FinDist.pure, FinDist.mass]
  · obtain ⟨w, hw, -⟩ := hps
    simp [WaitLaw.none, FinDist.pure] at hw
    simp [hw.1] at hq

theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.1 h with rfl | h
      · exact le_max_left _ _
      · exact le_trans (ih h) (le_max_right _ _)

omit [DecidableEq I] [DecidableEq O] [Field K] [DecidableEq K] in
theorem height_target_lt {t : GTree S O K} (s : Step t) : height s.target < height t := by
  cases s with
  | @dec y child a =>
      simp only [Responsibility.Step.target, height]
      have := le_foldr_max (List.mem_map_of_mem (f := fun a => height (child a))
        (Responsibility.Ix.mem_elems _ a))
      omega
  | @amb ι child i =>
      simp only [Responsibility.Step.target, height]
      have := le_foldr_max (List.mem_map_of_mem (f := fun a => height (child a))
        (Responsibility.Ix.mem_elems _ i))
      omega
  | @chn ι q child i =>
      simp only [Responsibility.Step.target, height]
      have := le_foldr_max (List.mem_map_of_mem (f := fun a => height (child a))
        (Responsibility.Ix.mem_elems _ i))
      omega

theorem embed_land_charges (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool)
    (e : EEv S.Y) (p : Path T) (k : ℕ) (x : Path T)
    (h : ((embed T ag wp).land e p k).Charges x) : ∃ s : Step p.subtree, x = p.snoc s := by
  obtain ⟨w, hw, -⟩ := h
  simp only [embed] at hw
  split at hw
  · simp only [List.mem_map] at hw
    obtain ⟨s, -, hs⟩ := hw
    exact ⟨s, (Prod.mk.inj hs).1.symm⟩
  · split at hw
    · rename_i s _
      simp [FinDist.pure] at hw
      exact ⟨s, hw.1⟩
    · simp at hw

theorem embed_isMove (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool)
    {m : Move (embSig T ag) (Path T)} (h : (embed T ag wp).IsMove m) :
    m.y = m.src ∧ evOf m.src.subtree = some m.e ∧
      ∃ s : Step m.y.subtree, m.dst = m.y.snoc s := by
  obtain ⟨h1, -, h3⟩ := h
  obtain ⟨hy, he⟩ := (embed_pre_charges T ag wp _ _ _).1 h1
  exact ⟨hy, he, embed_land_charges T ag wp _ _ _ _ h3⟩

omit [DecidableEq I] [DecidableEq O] [DecidableEq K] in
theorem wfB_target [LinearOrder K] {t : GTree S O K} (ht : t.wfB = true) (s : Step t) :
    s.target.wfB = true := by
  cases s with
  | @dec y child a =>
      simp only [Responsibility.GTree.wfB, Bool.and_eq_true, all_elems_iff] at ht
      exact ht.2 a
  | @amb ι child i =>
      simp only [Responsibility.GTree.wfB, all_elems_iff] at ht
      exact ht i
  | @chn ι q child i =>
      simp only [Responsibility.GTree.wfB, Bool.and_eq_true, all_elems_iff] at ht
      exact ht.2 i

omit [DecidableEq I] [DecidableEq O] [DecidableEq K] in
theorem wfB_subtree [LinearOrder K] {t : GTree S O K} (ht : t.wfB = true) (p : Path t) :
    p.subtree.wfB = true := by
  induction p with
  | here => exact ht
  | cons s p ih => exact ih (wfB_target ‹_› s)

omit [DecidableEq I] [DecidableEq O] [DecidableEq K] in
theorem isProb_chnLand [LinearOrder K] {α : Type} {t : GTree S O K} (ht : t.wfB = true)
    (hc : evOf t = some .chn) (f : Step t → α) :
    (⟨(Step.all t).map fun s => (f s, stepWeight s)⟩ : FinDist K α).IsProb := by
  cases t with
  | outcome o => simp [evOf] at hc
  | decision y child => simp [evOf] at hc
  | ambiguity ι child => simp [evOf] at hc
  | chance ι q child =>
      simp only [Responsibility.GTree.wfB, Bool.and_eq_true, all_elems_iff,
        decide_eq_true_eq] at ht
      refine ⟨fun e he => ?_, ?_⟩
      · simp only [Responsibility.Step.all, List.map_map, List.mem_map, Function.comp_def] at he
        obtain ⟨i, -, rfl⟩ := he
        exact ht.1.1 i
      · simp only [FinDist.mass, Responsibility.Step.all, List.map_map, Function.comp_def]
        exact ht.1.2

omit [DecidableEq I] [DecidableEq O] [Field K] [DecidableEq K] in
theorem length_all_pos {t : GTree S O K} (h : evOf t ≠ none) : 0 < (Step.all t).length := by
  cases t with
  | outcome o => simp [evOf] at h
  | decision y child =>
      simpa [Responsibility.Step.all] using
        List.length_pos_of_ne_nil (Responsibility.Ix.elems_ne_nil (S.act y))
  | ambiguity ι child =>
      simpa [Responsibility.Step.all] using
        List.length_pos_of_ne_nil (Responsibility.Ix.elems_ne_nil ι)
  | chance ι q child =>
      simpa [Responsibility.Step.all] using
        List.length_pos_of_ne_nil (Responsibility.Ix.elems_ne_nil ι)

omit [DecidableEq I] [DecidableEq O] [Field K] [DecidableEq K] in
theorem evOf_dec {t : GTree S O K} {y : S.Y} (h : evOf t = some (.dec y)) :
    (Step.all t).length = (S.act y).elems.length := by
  cases t with
  | outcome o => simp [evOf] at h
  | decision y' child =>
      simp only [evOf, Option.some.injEq, EEv.dec.injEq] at h
      subst h
      simp [Responsibility.Step.all]
  | ambiguity ι child => simp [evOf] at h
  | chance ι q child => simp [evOf] at h

omit [DecidableEq I] [DecidableEq O] [Field K] [DecidableEq K] in
theorem evOf_dec_inv {t : GTree S O K} {y : S.Y} (h : evOf t = some (.dec y)) :
    ∃ c, t = .decision y c := by
  cases t with
  | outcome o => simp [evOf] at h
  | decision y' c =>
      simp only [evOf, Option.some.injEq, EEv.dec.injEq] at h
      subst h
      exact ⟨c, rfl⟩
  | ambiguity ι c => simp [evOf] at h
  | chance ι q c => simp [evOf] at h

omit [DecidableEq I] [DecidableEq O] [Field K] [DecidableEq K] in
theorem pos_root {t : GTree S O K} {y : S.Y} (h : evOf t = some (.dec y)) :
    Responsibility.positionsWithLabel y t ≠ [] := by
  obtain ⟨c, rfl⟩ := evOf_dec_inv h
  simp [Responsibility.positionsWithLabel]

omit [DecidableEq I] [DecidableEq O] [Field K] [DecidableEq K] in
theorem pos_of_target {t : GTree S O K} {y : S.Y} (s : Step t)
    (h : Responsibility.positionsWithLabel y s.target ≠ []) :
    Responsibility.positionsWithLabel y t ≠ [] := by
  intro hnil
  apply h
  cases s with
  | @dec y' c a =>
      simp only [Responsibility.positionsWithLabel] at hnil
      exact List.map_eq_nil_iff.1 ((List.flatMap_eq_nil_iff.1 (List.append_eq_nil_iff.1 hnil).2) a
        (Responsibility.Ix.mem_elems _ a))
  | @amb ι c i =>
      simp only [Responsibility.positionsWithLabel] at hnil
      exact List.map_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1 hnil i
        (Responsibility.Ix.mem_elems _ i))
  | @chn ι q c i =>
      simp only [Responsibility.positionsWithLabel] at hnil
      exact List.map_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1 hnil i
        (Responsibility.Ix.mem_elems _ i))

omit [DecidableEq I] [DecidableEq O] [DecidableEq K] in
theorem pos_target_nil [LinearOrder K] {t : GTree S O K} {y : S.Y} (ht : t.wfB = true)
    (h : evOf t = some (.dec y)) (s : Step t) :
    Responsibility.positionsWithLabel y s.target = [] := by
  obtain ⟨c, rfl⟩ := evOf_dec_inv h
  cases s with
  | dec a =>
      simp only [Responsibility.GTree.wfB, Bool.and_eq_true, all_elems_iff,
        decide_eq_true_eq] at ht
      exact List.length_eq_zero_iff.1 (ht.1 a)

theorem embed_isDecision_dec (T : GTree S O K) (ag : OwnerMap S I)
    (wp : Path T → Bool) (who : EMover I → Bool) {e : EEv S.Y} {p : Path T}
    (h : (embed T ag wp).isDecision who e p = true) : ∃ y, e = .dec y := by
  cases e with
  | dec y => exact ⟨y, rfl⟩
  | amb => simp [EventGameForm.isDecision] at h
  | chn => simp [EventGameForm.isDecision] at h

theorem embed_labelOf (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool)
    {m : Move (embSig T ag) (Path T)} (hm : (embed T ag wp).IsMove m) {y : S.Y}
    (he : m.e = .dec y) : (embed T ag wp).labelOf m = (.dec y, .label y) := by
  obtain ⟨hy, hev, -⟩ := embed_isMove T ag wp hm
  rw [he, ← hy] at hev
  obtain ⟨c, hc⟩ := evOf_dec_inv hev
  simp only [EventGameForm.labelOf, EventGameForm.label, EventGameForm.infoAt, he, embed, embSig,
    hc]
  simp

theorem embed_decLabels_form (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool)
    (who : EMover I → Bool) :
    ∀ (h : List (Move (embSig T ag) (Path T))) (x : Path T), (embed T ag wp).IsHistory x h →
      ∀ l ∈ (embed T ag wp).decisionLabels who h, ∃ y, l = (.dec y, .label y) ∧
        Responsibility.positionsWithLabel y x.subtree ≠ []
  | [], _, _ => by simp [EventGameForm.decisionLabels]
  | m :: t, x, ⟨hsrc, hm, ht⟩ => by
      obtain ⟨hy, hev, s, hd⟩ := embed_isMove T ag wp hm
      have ih := embed_decLabels_form T ag wp who t m.dst ht
      have happ := decisionLabels_append (embed T ag wp) who [m] t
      simp only [List.singleton_append] at happ
      intro l hl
      rw [happ] at hl
      rcases List.mem_append.1 hl with hl | hl
      · cases hdec : (embed T ag wp).isDecision who m.e m.y with
        | false => simp [EventGameForm.decisionLabels, hdec] at hl
        | true =>
            rw [decisionLabels_single _ _ _ hdec, List.mem_singleton] at hl
            obtain ⟨y, he⟩ := embed_isDecision_dec T ag wp who hdec
            refine ⟨y, hl.trans (embed_labelOf T ag wp hm he), ?_⟩
            rw [← hsrc]
            rw [he] at hev
            exact pos_root hev
      · obtain ⟨y, hl', hpos⟩ := ih l hl
        refine ⟨y, hl', ?_⟩
        rw [hd, Responsibility.Path.subtree_snoc] at hpos
        rw [← hsrc, ← hy]
        exact pos_of_target s hpos

theorem embed_decLabels_nodup [LinearOrder K] (T : GTree S O K) (ag : OwnerMap S I)
    (wp : Path T → Bool) (hT : T.wfB = true) (who : EMover I → Bool) :
    ∀ (h : List (Move (embSig T ag) (Path T))) (x : Path T), (embed T ag wp).IsHistory x h →
      ((embed T ag wp).decisionLabels who h).Nodup
  | [], _, _ => by simp [EventGameForm.decisionLabels]
  | m :: t, x, ⟨hsrc, hm, ht⟩ => by
      obtain ⟨hy, hev, s, hd⟩ := embed_isMove T ag wp hm
      have ih := embed_decLabels_nodup T ag wp hT who t m.dst ht
      have hform := embed_decLabels_form T ag wp who t m.dst ht
      have happ := decisionLabels_append (embed T ag wp) who [m] t
      simp only [List.singleton_append] at happ
      rw [happ]
      cases hdec : (embed T ag wp).isDecision who m.e m.y with
      | false =>
          have h0 : (embed T ag wp).decisionLabels who [m] = [] := by
            simp [EventGameForm.decisionLabels, hdec]
          rw [h0, List.nil_append]
          exact ih
      | true =>
          rw [decisionLabels_single _ _ _ hdec, List.singleton_append]
          obtain ⟨y, he⟩ := embed_isDecision_dec T ag wp who hdec
          refine List.nodup_cons.2 ⟨fun hin => ?_, ih⟩
          obtain ⟨y', heq, hpos⟩ := hform _ hin
          rw [embed_labelOf T ag wp hm he] at heq
          simp only [Prod.mk.injEq, EEv.dec.injEq] at heq
          rw [← heq.1, hd, Responsibility.Path.subtree_snoc] at hpos
          rw [he, ← hy] at hev
          exact hpos (pos_target_nil (wfB_subtree hT m.y) hev s)

omit [DecidableEq I] [DecidableEq O] [Field K] [DecidableEq K] in
/-- the number of steps of a path -/
def plen : {t : GTree S O K} → Path t → ℕ
  | _, .here => 0
  | _, .cons _ p => plen p + 1

omit [DecidableEq I] [DecidableEq O] [Field K] [DecidableEq K] in
theorem plen_snoc : ∀ {t : GTree S O K} (p : Path t) (s : Step p.subtree),
    plen (p.snoc s) = plen p + 1
  | _, .here, _ => rfl
  | _, .cons _ p, s => by
      show plen (p.snoc s) + 1 = plen p + 1 + 1
      rw [plen_snoc p s]

omit [DecidableEq I] [DecidableEq O] [Field K] [DecidableEq K] in
theorem snoc_ne_here {t : GTree S O K} (p : Path t) (s : Step p.subtree) : p.snoc s ≠ .here := by
  cases p <;> simp [Responsibility.Path.snoc]

omit [DecidableEq I] [DecidableEq O] [Field K] [DecidableEq K] in
theorem snoc_inj : ∀ {t : GTree S O K} {p p' : Path t} {s : Step p.subtree}
    {s' : Step p'.subtree}, p.snoc s = p'.snoc s' → p = p' ∧ HEq s s'
  | _, .here, .here, _, _, h => by
      simp only [Responsibility.Path.snoc] at h
      injection h with h0 h1 h2
      exact ⟨rfl, heq_of_eq h1⟩
  | _, .here, .cons s₁ q, s, s', h => by
      simp only [Responsibility.Path.snoc] at h
      injection h with h0 h1 h2
      subst h1
      exact absurd (eq_of_heq h2).symm (snoc_ne_here q s')
  | _, .cons s₁ q, .here, s, s', h => by
      simp only [Responsibility.Path.snoc] at h
      injection h with h0 h1 h2
      subst h1
      exact absurd (eq_of_heq h2) (snoc_ne_here q s)
  | _, .cons s₁ q, .cons s₂ q', s, s', h => by
      simp only [Responsibility.Path.snoc] at h
      injection h with h0 h1 h2
      subst h1
      obtain ⟨rfl, h3⟩ := snoc_inj (eq_of_heq h2)
      exact ⟨rfl, h3⟩

omit [DecidableEq I] [DecidableEq O] [Field K] [DecidableEq K] in
theorem nodup_all (t : GTree S O K) : (Step.all t).Nodup := by
  cases t with
  | outcome o => simp [Responsibility.Step.all]
  | decision y c => exact (elems_nodup _).map fun a b h => by cases h; rfl
  | ambiguity ι c => exact (elems_nodup _).map fun a b h => by cases h; rfl
  | chance ι q c => exact (elems_nodup _).map fun a b h => by cases h; rfl

theorem embed_land_charges_ne (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool)
    {e : EEv S.Y} (he : e ≠ .chn) (p : Path T) (k : ℕ) (x : Path T)
    (h : ((embed T ag wp).land e p k).Charges x) :
    ∃ s, (Step.all p.subtree)[k]? = some s ∧ x = p.snoc s := by
  obtain ⟨w, hw, -⟩ := h
  cases e with
  | chn => exact absurd rfl he
  | dec y =>
      simp only [embed] at hw
      split at hw
      · rename_i s hs
        simp [FinDist.pure] at hw
        exact ⟨s, hs, hw.1⟩
      · simp at hw
  | amb =>
      simp only [embed] at hw
      split at hw
      · rename_i s hs
        simp [FinDist.pure] at hw
        exact ⟨s, hs, hw.1⟩
      · simp at hw

theorem plen_endState (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool) :
    ∀ (h : List (Move (embSig T ag) (Path T))) (x : Path T), (embed T ag wp).IsHistory x h →
      plen (EventGameForm.endState x h) = plen x + h.length
  | [], x, _ => by simp [EventGameForm.endState]
  | m :: t, x, ⟨hsrc, hm, ht⟩ => by
      obtain ⟨hy, -, s, hd⟩ := embed_isMove T ag wp hm
      rw [EventGameForm.endState_cons, plen_endState T ag wp t m.dst ht, hd, plen_snoc, hy, hsrc]
      simp only [List.length_cons]
      omega

theorem embed_isHistory_split (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool) :
    ∀ (x : Path T) (h₁ h₂ : List (Move (embSig T ag) (Path T))),
      (embed T ag wp).IsHistory x (h₁ ++ h₂) →
        (embed T ag wp).IsHistory x h₁ ∧
          (embed T ag wp).IsHistory (EventGameForm.endState x h₁) h₂
  | _, [], _, h => ⟨trivial, h⟩
  | _, m :: h₁, h₂, ⟨hs, hm, h⟩ => by
      obtain ⟨h1, h2⟩ := embed_isHistory_split T ag wp m.dst h₁ h₂ h
      exact ⟨⟨hs, hm, h1⟩, by rw [EventGameForm.endState_cons]; exact h2⟩

/-- two moves of the image from the same state to the same state are equal -/
theorem embed_move_eq (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool)
    {m m' : Move (embSig T ag) (Path T)} (hm : (embed T ag wp).IsMove m)
    (hm' : (embed T ag wp).IsMove m') (hs : m.src = m'.src) (hd : m.dst = m'.dst) : m = m' := by
  obtain ⟨src, e, y, a, dst⟩ := m
  obtain ⟨src', e', y', a', dst'⟩ := m'
  obtain ⟨hy, hev, -⟩ := embed_isMove T ag wp hm
  obtain ⟨hy', hev', -⟩ := embed_isMove T ag wp hm'
  dsimp only at hy hev hy' hev' hs hd
  subst hy hy' hs hd
  have hee : e = e' := Option.some.inj (hev.symm.trans hev')
  subst hee
  obtain ⟨-, ha, hl⟩ := hm
  obtain ⟨-, ha', hl'⟩ := hm'
  dsimp only at ha hl ha' hl'
  by_cases hc : e = .chn
  · subst hc
    simp only [EventGameForm.menuAt, List.mem_singleton] at ha ha'
    rw [ha, ha']
  · obtain ⟨s₁, hs₁, hd₁⟩ := embed_land_charges_ne T ag wp hc _ _ _ hl
    obtain ⟨s₂, hs₂, hd₂⟩ := embed_land_charges_ne T ag wp hc _ _ _ hl'
    have h12 : s₁ = s₂ := eq_of_heq (snoc_inj (hd₁.symm.trans hd₂)).2
    subst h12
    have hlt := (List.getElem?_eq_some_iff.1 hs₁).1
    have haa : a = a' := ((nodup_all _).getElem?_inj hlt).1 (hs₁.trans hs₂.symm)
    rw [haa]

theorem embed_isTerminal (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool)
    (p : Path T) : (embed T ag wp).isTerminal p = p.subtree.isOutcome := by
  simp only [EventGameForm.isTerminal, embed]
  split <;> rename_i heq <;> simp [heq, FinDist.pure, Responsibility.GTree.isOutcome]

omit [DecidableEq I] [DecidableEq O] [DecidableEq K] in
theorem posB_target [LinearOrder K] {t : GTree S O K} (ht : posB t = true) (s : Step t) :
    posB s.target = true := by
  cases s with
  | @dec y c a =>
      simp only [posB, all_elems_iff] at ht
      exact ht a
  | @amb ι c i =>
      simp only [posB, all_elems_iff] at ht
      exact ht i
  | @chn ι q c i =>
      simp only [posB, Bool.and_eq_true, all_elems_iff] at ht
      exact ht.2 i

omit [DecidableEq I] [DecidableEq O] [DecidableEq K] in
theorem posB_subtree [LinearOrder K] {t : GTree S O K} (ht : posB t = true) (p : Path t) :
    posB p.subtree = true := by
  induction p with
  | here => exact ht
  | cons s p ih => exact ih (posB_target ‹_› s)

omit [DecidableEq I] [DecidableEq O] [DecidableEq K] in
theorem stepWeight_ne_zero [LinearOrder K] {t : GTree S O K} (ht : posB t = true) (s : Step t) :
    stepWeight s ≠ 0 := by
  cases s with
  | dec a => exact one_ne_zero
  | amb i => exact one_ne_zero
  | @chn ι q c i =>
      simp only [posB, Bool.and_eq_true, all_elems_iff, decide_eq_true_eq] at ht
      exact (ht.1 i).ne'

omit [DecidableEq I] [DecidableEq O] [Field K] [DecidableEq K] in
theorem evOf_some {t : GTree S O K} (s : Step t) : ∃ e, evOf t = some e := by
  cases s <;> exact ⟨_, rfl⟩

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- **The image is well formed** (statement) -/
def EmbedWF (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool) : Prop :=
  T.WF → (embed T ag wp).WF

theorem embed_wf (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool) :
    EmbedWF T ag wp := by
  intro hT
  refine
    { pre_nonneg := fun x q hq => ?_
      pre_mass := fun x => ?_
      menu_ok := fun x p hc => ?_
      chance_forced := fun x p hc hk => ?_
      land_prob := fun x p hc a ha => ?_
      rank_lt := fun m hm => ?_
      hold_wf := fun _ _ => waitLaw_none_wf }
  · simp only [embed] at hq
    split at hq <;> simp [FinDist.pure] at hq <;> simp [hq]
  · simp only [EventGameForm.isTerminal, embed]
    split <;> simp [FinDist.mass_pure]
  · obtain ⟨e, y⟩ := p
    obtain ⟨rfl, he⟩ := (embed_pre_charges T ag wp _ _ _).1 hc
    cases e with
    | dec y' =>
        simp only [EventGameForm.menuAt, embSig]
        exact ⟨fun h => Responsibility.Ix.elems_ne_nil (S.act y')
          (List.eq_nil_of_length_eq_zero (by simpa using congrArg List.length h)),
          List.nodup_range⟩
    | amb =>
        simp only [EventGameForm.menuAt, EventGameForm.infoAt, embSig, embed]
        have := length_all_pos (t := y.subtree) (by rw [he]; simp)
        exact ⟨fun h => by rw [List.range_eq_nil] at h; omega, List.nodup_range⟩
    | chn => simp [EventGameForm.menuAt]
  · obtain ⟨e, y⟩ := p
    cases e with
    | dec y' => simp at hk
    | amb => simp at hk
    | chn => rfl
  · obtain ⟨e, y⟩ := p
    obtain ⟨rfl, he⟩ := (embed_pre_charges T ag wp _ _ _).1 hc
    cases e with
    | dec y' =>
        simp only [EventGameForm.menuAt, embSig, List.mem_range] at ha
        simp only [embed]
        rw [List.getElem?_eq_getElem (by rw [evOf_dec he]; exact ha)]
        exact FinDist.isProb_pure _
    | amb =>
        simp only [EventGameForm.menuAt, EventGameForm.infoAt, embSig, embed,
          List.mem_range] at ha
        simp only [embed]
        rw [List.getElem?_eq_getElem ha]
        exact FinDist.isProb_pure _
    | chn =>
        simp only [embed]
        exact isProb_chnLand (wfB_subtree hT y) he _
  · obtain ⟨hy, -, s, hd⟩ := embed_isMove T ag wp hm
    show height m.dst.subtree < height m.src.subtree
    rw [hd, Responsibility.Path.subtree_snoc, ← hy]
    exact height_target_lt s

omit [IsStrictOrderedRing K] in
/-- the label condition holds on the image for all agents (question D8) -/
theorem embed_noAbsentMindedness (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool)
    (hT : T.WF) : (embed T ag wp).NoAbsentMindedness (fun _ => true) .here :=
  fun h hh => embed_decLabels_nodup T ag wp hT _ h .here hh

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the image is tree-shaped: a node is reached by one history only -/
theorem embed_treeShaped (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool) :
    (embed T ag wp).TreeShaped .here := by
  have key : ∀ n (h h' : List (Move (embSig T ag) (Path T))), h.length = n →
      (embed T ag wp).IsHistory .here h → (embed T ag wp).IsHistory .here h' →
      EventGameForm.endState .here h = EventGameForm.endState .here h' → h = h' := by
    intro n
    induction n with
    | zero =>
        intro h h' hn hh hh' he
        have l1 := plen_endState T ag wp h .here hh
        have l2 := plen_endState T ag wp h' .here hh'
        rw [he] at l1
        rw [List.length_eq_zero_iff.1 hn] at l1 ⊢
        have : h'.length = 0 := by simp only [List.length_nil] at l1; omega
        rw [List.length_eq_zero_iff.1 this]
    | succ n ih =>
        intro h h' hn hh hh' he
        have l1 := plen_endState T ag wp h .here hh
        have l2 := plen_endState T ag wp h' .here hh'
        rw [he] at l1
        have hn' : h'.length = n + 1 := by omega
        rcases List.eq_nil_or_concat h with rfl | ⟨h₀, m, rfl⟩
        · simp at hn
        rcases List.eq_nil_or_concat h' with rfl | ⟨h₀', m', rfl⟩
        · simp at hn'
        simp only [List.concat_eq_append, List.length_append, List.length_singleton,
          Nat.add_right_cancel_iff] at hn hn' he hh hh' ⊢
        rw [endState_snoc, endState_snoc] at he
        obtain ⟨hh₀, hm₀⟩ := embed_isHistory_split T ag wp _ _ _ hh
        obtain ⟨hh₀', hm₀'⟩ := embed_isHistory_split T ag wp _ _ _ hh'
        obtain ⟨hs, hm, -⟩ := hm₀
        obtain ⟨hs', hm', -⟩ := hm₀'
        obtain ⟨hy, -, s, hd⟩ := embed_isMove T ag wp hm
        obtain ⟨hy', -, s', hd'⟩ := embed_isMove T ag wp hm'
        have hyy : m.y = m'.y := (snoc_inj (hd.symm.trans (he.trans hd'))).1
        have hsrc : m.src = m'.src := hy.symm.trans (hyy.trans hy')
        have h00 : h₀ = h₀' := ih h₀ h₀' hn hh₀ hh₀' (hs.symm.trans (hsrc.trans hs'))
        rw [h00, embed_move_eq T ag wp hm hm' hsrc he]
  exact fun h h' hh hh' he => key _ h h' rfl hh hh' he

/-- every play ends with a waypoint move iff the flag holds at every node with an outcome among
its children (without branches of probability zero) -/
theorem embed_waypointBeforeEnd_iff (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool)
    (hp : PosProb T) :
    (embed T ag wp).WaypointBeforeEnd ↔ ∀ p, wpOutcomeChild T p = true → wp p = true := by
  constructor
  · intro hw p hpo
    simp only [wpOutcomeChild, List.any_eq_true] at hpo
    obtain ⟨s, hs, hso⟩ := hpo
    obtain ⟨e, he⟩ := evOf_some s
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hs
    have hklt := (List.getElem?_eq_some_iff.1 hk).1
    have hmove : ∃ a, (embed T ag wp).IsMove ⟨p, e, p, a, p.snoc s⟩ := by
      cases e with
      | dec y =>
          refine ⟨k, (embed_pre_charges T ag wp _ _ _).2 ⟨rfl, he⟩, ?_, ?_⟩
          · simp only [EventGameForm.menuAt, embSig, List.mem_range]
            rw [← evOf_dec he]
            exact hklt
          · simp only [embed]
            rw [hk]
            exact FinDist.charges_pure _
      | amb =>
          refine ⟨k, (embed_pre_charges T ag wp _ _ _).2 ⟨rfl, he⟩, ?_, ?_⟩
          · simp only [EventGameForm.menuAt, EventGameForm.infoAt, embSig, embed, List.mem_range]
            exact hklt
          · simp only [embed]
            rw [hk]
            exact FinDist.charges_pure _
      | chn =>
          refine ⟨0, (embed_pre_charges T ag wp _ _ _).2 ⟨rfl, he⟩,
            by simp [EventGameForm.menuAt], ?_⟩
          simp only [embed]
          exact ⟨stepWeight s, List.mem_map_of_mem (f := fun s => (p.snoc s, stepWeight s)) hs,
            stepWeight_ne_zero (posB_subtree hp p) s⟩
    obtain ⟨a, hmove⟩ := hmove
    exact hw _ hmove (by rw [embed_isTerminal, Responsibility.Path.subtree_snoc]; exact hso)
  · intro h m hm ht
    obtain ⟨-, -, s, hd⟩ := embed_isMove T ag wp hm
    rw [hd, embed_isTerminal, Responsibility.Path.subtree_snoc] at ht
    show wp m.y = true
    apply h
    simp only [wpOutcomeChild, List.any_eq_true]
    exact ⟨s, Responsibility.Step.mem_all s, ht⟩

/-! ### The round trip -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the occurring labels of an image are labels of decision nodes -/
theorem occLabels_embed_dec (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool)
    (opened : (embSig T ag).M → Bool) (x₀ : Path T) :
    ∀ l ∈ occLabels (embed T ag wp) opened x₀, ∃ y, l.1 = EEv.dec y := by
  intro l hl
  obtain ⟨h, -, -, hm⟩ := (mem_occLabels _ _ _ l).1 hl
  simp only [EventGameForm.decisionLabels, List.mem_map, List.mem_filter] at hm
  obtain ⟨m, ⟨-, hd⟩, rfl⟩ := hm
  simp only [EventGameForm.isDecision, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨-, hk⟩, -⟩ := hd
  show ∃ y, m.e = EEv.dec y
  revert hk
  cases m.e with
  | dec y => intro _; exact ⟨y, rfl⟩
  | amb => intro hk; simp at hk
  | chn => intro hk; simp at hk

omit [DecidableEq I] [DecidableEq O] [Field K] [DecidableEq K] [LinearOrder K]
  [IsStrictOrderedRing K] in
/-- the label of a decision event type -/
def decLabel : (e : EEv S.Y) → (∃ y, e = EEv.dec y) → S.Y
  | .dec y, _ => y
  | .amb, h => False.elim (by obtain ⟨_, h⟩ := h; cases h)
  | .chn, h => False.elim (by obtain ⟨_, h⟩ := h; cases h)

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- the actions of a decision label of the image, sent to the tree's actions by position in the
enumeration of the shape -/
def rtAct (T : GTree S O K) (ag : OwnerMap S I) :
    (e : EEv S.Y) → (b : EInfo S.Y (Path T)) → (h : ∃ y, e = EEv.dec y) →
      Fin (((embSig T ag).menu e b).length - 1 + 1) ≃ S.Act (decLabel e h)
  | .dec y, _, _ =>
      (finCongr (by
        simp only [List.length_range]
        exact Nat.sub_add_cancel
          (List.length_pos_of_ne_nil (Responsibility.Ix.elems_ne_nil (S.act y))))).trans
        (List.Nodup.getEquivOfForallMemList _ (elems_nodup _) (Responsibility.Ix.mem_elems _))
  | .amb, _, h => False.elim (by obtain ⟨_, h⟩ := h; cases h)
  | .chn, _, h => False.elim (by obtain ⟨_, h⟩ := h; cases h)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The renaming map of the round trip**: the label `(dec y, label y)` of the round trip goes
to `y`, its actions to the tree's actions by position in `Ix.elems` -/
def rtSigHom (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool) :
    SigHom (treeSig (embSig T ag) (occLabels (embed T ag wp) (fun _ => true) .here)) S where
  f := fun l => decLabel l.1.1 (occLabels_embed_dec T ag wp _ _ l.1 l.2)
  e := fun l => rtAct T ag l.1.1 l.1.2 (occLabels_embed_dec T ag wp _ _ l.1 l.2)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the label map of the round trip is injective -/
theorem rtSigHom_injective (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool) :
    Function.Injective (rtSigHom T ag wp).f := by
  have hform : ∀ l ∈ occLabels (embed T ag wp) (fun _ => true) .here,
      ∃ y, l = (EEv.dec y, EInfo.label y) := by
    intro l hl
    obtain ⟨h, hh, -, hm⟩ := (mem_occLabels _ _ _ l).1 hl
    obtain ⟨y, hy, -⟩ := embed_decLabels_form T ag wp _ h .here hh l hm
    exact ⟨y, hy⟩
  have hdl : ∀ (e : EEv S.Y) (h : ∃ y, e = EEv.dec y) (y : S.Y), e = .dec y →
      decLabel e h = y := by
    rintro e h y rfl
    rfl
  intro l l' hll'
  obtain ⟨y, hy⟩ := hform l.1 l.2
  obtain ⟨y', hy'⟩ := hform l'.1 l'.2
  change decLabel _ _ = decLabel _ _ at hll'
  rw [hdl _ _ y (by rw [hy]), hdl _ _ y' (by rw [hy'])] at hll'
  apply Subtype.ext
  rw [hy, hy', hll']

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the owner of a label of the round trip is the tree's agent of its image -/
theorem rtOwner_compat (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool)
    (l : (treeSig (embSig T ag) (occLabels (embed T ag wp) (fun _ => true) .here)).Y) :
    treeOwner (embSig T ag) _ l = EMover.player (ag ((rtSigHom T ag wp).f l)) := by
  obtain ⟨⟨e, b⟩, hl⟩ := l
  have hd := occLabels_embed_dec T ag wp _ _ _ hl
  cases e with
  | dec y => rfl
  | amb => exact absurd hd (by rintro ⟨_, h⟩; cases h)
  | chn => exact absurd hd (by rintro ⟨_, h⟩; cases h)

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- the outcome at the end of a history of the image -/
def histOutcome (T : GTree S O K) (ag : OwnerMap S I) (h : List (Move (embSig T ag) (Path T))) :
    Option O :=
  (EventGameForm.endState (S := embSig T ag) Path.here h).outcome?

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- an undesired outcome set of the tree, read on the histories of the image -/
def liftEv (T : GTree S O K) (ag : OwnerMap S I) (ε : O → Prop)
    (h : List (Move (embSig T ag) (Path T))) : Prop :=
  match histOutcome T ag h with
  | some o => ε o
  | none => False

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
instance (T : GTree S O K) (ag : OwnerMap S I) (ε : O → Prop) [DecidablePred ε] :
    DecidablePred (liftEv T ag ε) := fun h => by
  unfold liftEv; split <;> infer_instance

end Embed

/-! ### Chains of steps through a context -/

/-- a chain of steps lifts through one argument of a context, the others fixed -/
theorem lift_one {κ α : Type} [DecidableEq κ] {R : α → α → Prop} (hrefl : ∀ a, R a a)
    (F : (κ → α) → α) (hF : ∀ A B : κ → α, (∀ k, R (A k) (B k)) → R (F A) (F B))
    (C : κ → α) (k₀ : κ) {x y : α} (h : Relation.ReflTransGen R x y) :
    Relation.ReflTransGen R (F (Function.update C k₀ x)) (F (Function.update C k₀ y)) := by
  induction h with
  | refl => exact .refl
  | tail _ hyz ih =>
      refine ih.tail (hF _ _ fun k => ?_)
      by_cases hk : k = k₀
      · subst hk
        simpa using hyz
      · simpa [Function.update, hk] using hrefl (C k)

/-- chains in every argument of a context with finitely many arguments lift to a chain -/
theorem lift_family {κ α : Type} (l : List κ) (hl : ∀ k, k ∈ l) {R : α → α → Prop}
    (hrefl : ∀ a, R a a) (F : (κ → α) → α)
    (hF : ∀ A B : κ → α, (∀ k, R (A k) (B k)) → R (F A) (F B)) (A B : κ → α)
    (h : ∀ k, Relation.ReflTransGen R (A k) (B k)) :
    Relation.ReflTransGen R (F A) (F B) := by
  classical
  have key : ∀ l' : List κ,
      Relation.ReflTransGen R (F A) (F fun k => if k ∈ l' then B k else A k) := by
    intro l'
    induction l' with
    | nil => simpa using (Relation.ReflTransGen.refl : Relation.ReflTransGen R (F A) (F A))
    | cons k₀ l' ih =>
        refine ih.trans ?_
        set M : κ → α := fun k => if k ∈ l' then B k else A k with hM
        have h1 : (fun k => if k ∈ k₀ :: l' then B k else A k) =
            Function.update M k₀ (B k₀) := by
          funext k
          by_cases hk : k = k₀
          · subst hk; simp
          · simp [Function.update, hk, hM]
        have h0 : M = Function.update M k₀ (M k₀) := (Function.update_eq_self k₀ M).symm
        have hc : Relation.ReflTransGen R (M k₀) (B k₀) := by
          by_cases hm : k₀ ∈ l'
          · simp only [hM, hm, ↓reduceIte]
            exact .refl
          · simp only [hM, hm, ↓reduceIte]
            exact h k₀
        rw [h1]
        conv_lhs => rw [h0]
        exact lift_one hrefl F hF M k₀ hc
  have := key l
  simp only [hl, ↓reduceIte] at this
  exact this

/-! ### Renaming with re-indexing -/

section Renaming

open Responsibility (GTree SigHom)

variable {S S' : Responsibility.Sig} {O O' K : Type}

/-- `Renaming ψ g U V`: `V` is `U` with labels renamed along `ψ.f`, actions along `ψ.e`,
outcomes along `g`, and the successors of every ambiguity and chance node re-indexed along a
bijection (the chance probabilities transported).  `Responsibility.TIso` keeps the index shapes,
and `Responsibility.Ctx φ Reindex` re-indexes only at positions that are not nested. -/
inductive Renaming (ψ : SigHom S S') (g : O → O') : GTree S O K → GTree S' O' K → Prop
  | outcome (o : O) : Renaming ψ g (.outcome o) (.outcome (g o))
  | decision (y : S.Y) {child : S.Act y → GTree S O K}
      {child' : S'.Act (ψ.f y) → GTree S' O' K}
      (h : ∀ b, Renaming ψ g (child (ψ.actBack b)) (child' b)) :
      Renaming ψ g (.decision y child) (.decision (ψ.f y) child')
  | ambiguity (ι ι' : Responsibility.Ix) (e : ι'.T ≃ ι.T) {child : ι.T → GTree S O K}
      {child' : ι'.T → GTree S' O' K} (h : ∀ j, Renaming ψ g (child (e j)) (child' j)) :
      Renaming ψ g (.ambiguity ι child) (.ambiguity ι' child')
  | chance (ι ι' : Responsibility.Ix) (e : ι'.T ≃ ι.T) (p : ι.T → K)
      {child : ι.T → GTree S O K}
      {child' : ι'.T → GTree S' O' K} (h : ∀ j, Renaming ψ g (child (e j)) (child' j)) :
      Renaming ψ g (.chance ι p child) (.chance ι' (fun j => p (e j)) child')

/-- a renaming preserves `NoUnary`, in both directions -/
theorem Renaming.noUnary_iff {ψ : SigHom S S'} {g : O → O'} {U : GTree S O K}
    {V : GTree S' O' K} (h : Renaming ψ g U V) : U.NoUnary ↔ V.NoUnary := by
  induction h with
  | outcome o => exact Iff.rfl
  | decision y h ih =>
      simp only [Responsibility.GTree.NoUnary]
      rw [elems_length_eq (ψ.e y)]
      refine and_congr Iff.rfl ⟨fun hc b => (ih b).1 (hc _), fun hc a => ?_⟩
      have := (ih (ψ.act a)).2 (hc _)
      simpa using this
  | ambiguity ι ι' e h ih =>
      simp only [Responsibility.GTree.NoUnary]
      rw [elems_length_eq e]
      refine and_congr Iff.rfl ⟨fun hc j => (ih j).1 (hc _), fun hc i => ?_⟩
      have := (ih (e.symm i)).2 (hc _)
      simpa using this
  | chance ι ι' e p h ih =>
      simp only [Responsibility.GTree.NoUnary]
      rw [elems_length_eq e]
      refine and_congr Iff.rfl ⟨fun hc j => (ih j).1 (hc _), fun hc i => ?_⟩
      have := (ih (e.symm i)).2 (hc _)
      simpa using this

/-- the derivation that changes nothing -/
def ctxRefl (L : GTree S O K → GTree S O K → Type) :
    (t : GTree S O K) → Responsibility.Ctx (SigHom.id S) L t t
  | .outcome o => .outcome o
  | .decision y child => .decision y fun b => ctxRefl L (child b)
  | .ambiguity ι child => .ambiguity ι fun i => ctxRefl L (child i)
  | .chance ι p child => .chance ι p fun i => ctxRefl L (child i)

variable [Field K] [LinearOrder K]

/-- a renaming preserves `PosProb`, in both directions -/
theorem Renaming.posProb_iff {ψ : SigHom S S'} {g : O → O'} {U : GTree S O K}
    {V : GTree S' O' K} (h : Renaming ψ g U V) : PosProb U ↔ PosProb V := by
  unfold PosProb
  induction h with
  | outcome o => exact Iff.rfl
  | decision y h ih =>
      simp only [posB, all_elems_iff]
      exact ⟨fun hc b => (ih b).1 (hc _), fun hc a => by simpa using (ih (ψ.act a)).2 (hc _)⟩
  | ambiguity ι ι' e h ih =>
      simp only [posB, all_elems_iff]
      exact ⟨fun hc j => (ih j).1 (hc _), fun hc i => by simpa using (ih (e.symm i)).2 (hc _)⟩
  | chance ι ι' e p h ih =>
      simp only [posB, Bool.and_eq_true, all_elems_iff, decide_eq_true_eq]
      exact ⟨fun hc => ⟨fun j => hc.1 _, fun j => (ih j).1 (hc.2 _)⟩,
        fun hc => ⟨fun i => by simpa using hc.1 (e.symm i),
          fun i => by simpa using (ih (e.symm i)).2 (hc.2 _)⟩⟩

variable [IsStrictOrderedRing K]

/-- one re-indexing at one position, in the library's terms -/
def ReindexStep (a b : GTree S' O' K) : Prop :=
  Nonempty (Responsibility.Ctx (SigHom.id S') Responsibility.Reindex a b)

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- the empty step: re-indexing at no position -/
theorem reindexStep_refl (t : GTree S' O' K) : ReindexStep t t := ⟨ctxRefl _ t⟩

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- a renaming decomposes into the library's relabelling, the map of outcomes and finitely many
single re-indexings: the form in which (Relabel), (OCon) and (Reindex) apply -/
theorem Renaming.toChain {ψ : SigHom S S'} {g : O → O'} {U : GTree S O K} {V : GTree S' O' K}
    (h : Renaming ψ g U V) : Relation.ReflTransGen ReindexStep ((U.mapO g).relabel ψ) V := by
  induction h with
  | outcome o => exact .refl
  | decision y h ih =>
      exact lift_family (S'.act (ψ.f y)).elems (Responsibility.Ix.mem_elems _) reindexStep_refl
        (fun C => .decision (ψ.f y) C)
        (fun A B hAB => ⟨.decision (ψ.f y) fun b => Classical.choice (hAB b)⟩) _ _ ih
  | ambiguity ι ι' e h ih =>
      refine Relation.ReflTransGen.head ⟨.here (Responsibility.Reindex.amb ι ι' e _)⟩ ?_
      exact lift_family ι'.elems (Responsibility.Ix.mem_elems _) reindexStep_refl
        (fun C => .ambiguity ι' C)
        (fun A B hAB => ⟨.ambiguity ι' fun j => Classical.choice (hAB j)⟩) _ _ ih
  | chance ι ι' e p h ih =>
      refine Relation.ReflTransGen.head ⟨.here (Responsibility.Reindex.chn ι ι' e p _)⟩ ?_
      exact lift_family ι'.elems (Responsibility.Ix.mem_elems _) reindexStep_refl
        (fun C => .chance ι' (fun j => p (e j)) C)
        (fun A B hAB => ⟨.chance ι' _ fun j => Classical.choice (hAB j)⟩) _ _ ih

end Renaming

/-! ### The round trip: lemmas -/

/-- the entries of a list with distinct keys that carry a given key -/
theorem filter_key {α β : Type} [DecidableEq α] :
    ∀ (l : List (α × β)), (l.map Prod.fst).Nodup →
    ∀ e ∈ l, l.filter (fun p => decide (p.1 = e.1)) = [e]
  | [], _, e, he => by simp at he
  | x :: l, hn, e, he => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
      rcases List.mem_cons.1 he with rfl | he
      · rw [List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.2]
        intro y hy
        simp only [decide_eq_true_eq]
        exact fun h => hn.1 ⟨y, hy, h⟩
      · rw [List.filter_cons_of_neg, filter_key l hn.2 e he]
        simp only [decide_eq_true_eq]
        exact fun h => hn.1 ⟨e, he, h.symm⟩

/-- a list with distinct points and non-zero weights is its own canonical form -/
theorem normal_of_nodup {K α : Type} [Field K] [DecidableEq K] [DecidableEq α]
    (l : List (α × K)) (hk : (l.map Prod.fst).Nodup) (hw : ∀ e ∈ l, e.2 ≠ 0) :
    (⟨l⟩ : FinDist K α).normal = ⟨l⟩ := by
  have hs : (⟨l⟩ : FinDist K α).support = l.map Prod.fst := by
    simp only [FinDist.support]
    rw [List.filter_eq_self.2 (fun e he => by simpa using hw e he)]
  simp only [FinDist.normal, hs, List.Nodup.dedup hk, List.map_map]
  congr 1
  conv_rhs => rw [← List.map_id l]
  refine List.map_congr_left fun e he => ?_
  simp only [Function.comp_apply, id, FinDist.weight]
  rw [filter_key l hk e he]
  simp

theorem normal_pure_self {K α : Type} [Field K] [DecidableEq K] [DecidableEq α] (a : α) :
    (FinDist.pure a : FinDist K α).normal = FinDist.pure a :=
  normal_of_nodup _ (by simp) (by simp)

section RoundTripLemmas

open Responsibility (GTree Path Step OwnerMap SigHom)

variable {S : Responsibility.Sig} {O K I : Type}

/-- the contracted ambiguity node of a list with at least two entries -/
theorem mkAmbiguity_of_two_le (d : GTree S O K) :
    ∀ l : List (GTree S O K), 2 ≤ l.length →
      mkAmbiguity d l = .ambiguity (.fin (l.length - 1)) (fun i => l.getD i.val d)
  | [], h => by simp at h
  | [_], h => by simp at h
  | _ :: _ :: _, _ => rfl

/-- the contracted chance node of a list with at least two entries -/
theorem mkChance_of_two_le [Zero K] (d : GTree S O K) :
    ∀ l : List (K × GTree S O K), 2 ≤ l.length →
      mkChance d l = .chance (.fin (l.length - 1)) (fun i => (l.getD i.val (0, d)).1)
        (fun i => (l.getD i.val (0, d)).2)
  | [], h => by simp at h
  | [_], h => by simp at h
  | _ :: _ :: _, _ => rfl

/-- the index bijection of a shape with `Fin`, by position in `Ix.elems` -/
def ixEquiv (ι : Responsibility.Ix) (n : ℕ) (h : ι.elems.length = n + 1) :
    ι.T ≃ Fin (n + 1) :=
  (List.Nodup.getEquivOfForallMemList _ (elems_nodup ι)
    (Responsibility.Ix.mem_elems ι)).symm.trans (finCongr h)

theorem ixEquiv_spec (ι : Responsibility.Ix) (n : ℕ) (h : ι.elems.length = n + 1) (j : ι.T) :
    ι.elems[(ixEquiv ι n h j).val]? = some j := by
  have h1 : (ixEquiv ι n h j).val = ((List.Nodup.getEquivOfForallMemList _ (elems_nodup ι)
      (Responsibility.Ix.mem_elems ι)).symm j).val := rfl
  rw [h1, List.getElem?_eq_getElem (Fin.isLt _)]
  exact congrArg some
    ((List.Nodup.getEquivOfForallMemList _ (elems_nodup ι)
      (Responsibility.Ix.mem_elems ι)).apply_symm_apply j)

/-- the step to a given child of a decision node, by position -/
theorem all_dec {t : GTree S O K} {y : S.Y} {c : S.Act y → GTree S O K}
    (ht : t = .decision y c) (k : ℕ) (b : S.Act y) (hb : (S.act y).elems[k]? = some b) :
    ∃ s : Step t, (Step.all t)[k]? = some s ∧ s.target = c b := by
  subst ht
  exact ⟨.dec b, by simp [Responsibility.Step.all, hb], rfl⟩

theorem all_amb {t : GTree S O K} {ι : Responsibility.Ix} {c : ι.T → GTree S O K}
    (ht : t = .ambiguity ι c) (k : ℕ) (j : ι.T) (hj : ι.elems[k]? = some j) :
    ∃ s : Step t, (Step.all t)[k]? = some s ∧ s.target = c j := by
  subst ht
  exact ⟨.amb j, by simp [Responsibility.Step.all, hj], rfl⟩

theorem all_chn [One K] {t : GTree S O K} {ι : Responsibility.Ix} {q : ι.T → K}
    {c : ι.T → GTree S O K}
    (ht : t = .chance ι q c) (k : ℕ) (j : ι.T) (hj : ι.elems[k]? = some j) :
    ∃ s : Step t, (Step.all t)[k]? = some s ∧ s.target = c j ∧ stepWeight s = q j := by
  subst ht
  exact ⟨.chn j, by simp [Responsibility.Step.all, hj], rfl, rfl⟩

theorem all_length_amb {t : GTree S O K} {ι : Responsibility.Ix} {c : ι.T → GTree S O K}
    (ht : t = .ambiguity ι c) : (Step.all t).length = ι.elems.length := by
  subst ht
  simp [Responsibility.Step.all]

theorem all_length_chn {t : GTree S O K} {ι : Responsibility.Ix} {q : ι.T → K}
    {c : ι.T → GTree S O K} (ht : t = .chance ι q c) :
    (Step.all t).length = ι.elems.length := by
  subst ht
  simp [Responsibility.Step.all]

theorem noUnary_target {t : GTree S O K} (ht : t.NoUnary) (s : Step t) : s.target.NoUnary := by
  cases s with
  | dec a =>
      simp only [Responsibility.GTree.NoUnary] at ht
      exact ht.2 a
  | amb i =>
      simp only [Responsibility.GTree.NoUnary] at ht
      exact ht.2 i
  | chn i =>
      simp only [Responsibility.GTree.NoUnary] at ht
      exact ht.2 i

theorem noUnary_subtree {t : GTree S O K} (ht : t.NoUnary) (p : Path t) : p.subtree.NoUnary := by
  induction p with
  | here => exact ht
  | cons s p ih => exact ih (noUnary_target ‹_› s)

theorem snoc_injective {t : GTree S O K} (p : Path t) : Function.Injective p.snoc :=
  fun _ _ h => eq_of_heq (snoc_inj h).2

theorem mkChance_singleton [Zero K] (d : GTree S O K) (x : K × GTree S O K) :
    mkChance d [x] = x.2 :=
  rfl

theorem mkAmbiguity_singleton (d t : GTree S O K) : mkAmbiguity d [t] = t := rfl

/-- a contracted ambiguity node renames a shape when its entries do, by position -/
theorem renaming_mkAmbiguity {S' : Responsibility.Sig} {O' : Type} {ψ : SigHom S S'}
    {g : O → O'} (d : GTree S O K) (l : List (GTree S O K)) {ι : Responsibility.Ix}
    {child' : ι.T → GTree S' O' K} (hlen : l.length = ι.elems.length) (h2 : 2 ≤ l.length)
    (h : ∀ j (k : ℕ), ι.elems[k]? = some j → ∀ u, l[k]? = some u →
      Renaming ψ g u (child' j)) :
    Renaming ψ g (mkAmbiguity d l) (.ambiguity ι child') := by
  rw [mkAmbiguity_of_two_le d l h2]
  refine Renaming.ambiguity _ _ (ixEquiv ι (l.length - 1) (by omega)) (fun j => ?_)
  have hk := ixEquiv_spec ι (l.length - 1) (by omega) j
  have hkl : (ixEquiv ι (l.length - 1) (by omega) j).val < l.length := by
    have := (List.getElem?_eq_some_iff.1 hk).1
    omega
  exact h j _ hk _ (by rw [List.getD_eq_getElem _ _ hkl, List.getElem?_eq_getElem hkl])

/-- a contracted chance node renames a shape when its entries do, by position, with the
probabilities of the shape -/
theorem renaming_mkChance [Zero K] {S' : Responsibility.Sig} {O' : Type} {ψ : SigHom S S'}
    {g : O → O'} (d : GTree S O K) (l : List (K × GTree S O K)) {ι : Responsibility.Ix}
    {q : ι.T → K} {child' : ι.T → GTree S' O' K} (hlen : l.length = ι.elems.length)
    (h2 : 2 ≤ l.length)
    (h : ∀ j (k : ℕ), ι.elems[k]? = some j → ∀ w u, l[k]? = some (w, u) →
      w = q j ∧ Renaming ψ g u (child' j)) :
    Renaming ψ g (mkChance d l) (.chance ι q child') := by
  rw [mkChance_of_two_le d l h2]
  have key : ∀ j, (l.getD (ixEquiv ι (l.length - 1) (by omega) j).val (0, d)).1 = q j ∧
      Renaming ψ g (l.getD (ixEquiv ι (l.length - 1) (by omega) j).val (0, d)).2 (child' j) := by
    intro j
    have hk := ixEquiv_spec ι (l.length - 1) (by omega) j
    have hkl : (ixEquiv ι (l.length - 1) (by omega) j).val < l.length := by
      have := (List.getElem?_eq_some_iff.1 hk).1
      omega
    exact h j _ hk _ _ (by rw [List.getD_eq_getElem _ _ hkl, List.getElem?_eq_getElem hkl])
  have hq : q = fun j => (l.getD (ixEquiv ι (l.length - 1) (by omega) j).val (0, d)).1 :=
    funext fun j => (key j).1.symm
  subst hq
  refine Renaming.chance (.fin (l.length - 1)) ι (ixEquiv ι (l.length - 1) (by omega)) _
    (fun j => ?_)
  exact (key j).2

end RoundTripLemmas

/-- the label of a decision draw at the end of a history from `x₀` occurs (rank bound) -/
theorem label_mem_occLabels {GS : GameSig} {X K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [DecidableEq K] [DecidableEq X] (G : EventGameForm GS X K)
    (opened : GS.M → Bool) (hG : G.WF) {x₀ x : X} {hist : List (Move GS X)}
    (hh : G.IsHistory x₀ hist) (hx : EventGameForm.endState x₀ hist = x) {e : GS.E} {y : X}
    (hc : (G.pre x).Charges (e, y)) (hdec : G.isDecision opened e y = true) :
    G.label e y ∈ occLabels G opened x₀ := by
  obtain ⟨a, x', hm⟩ := exists_move G hG hc
  have hr0 := G.rank_endState_add_length hG.rank_lt hist x₀ hh
  have hpos := rank_pos_of_charges G hG hc
  rw [hx] at hr0
  rw [mem_occLabels]
  refine ⟨hist ++ [⟨x, e, y, a, x'⟩], isHistory_snoc G x₀ hist _ hh hx.symm hm, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton]
    omega
  · rw [decisionLabels_append, decisionLabels_single G opened ⟨x, e, y, a, x'⟩ hdec]
    exact List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl))

/-! ### The round trip: statements -/

section RoundTrip

open Responsibility (GTree Path Step OwnerMap)

variable {S : Responsibility.Sig} {O K I : Type} [DecidableEq I] [DecidableEq O] [Field K]
  [DecidableEq K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the round trip at a node `p` reached by a history `hist`, with enough fuel -/
theorem rt_main (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool)
    (π : Profile (embSig T ag) K) (hT : T.WF) (hp : PosProb T) (hn : T.NoUnary) :
    ∀ (n : ℕ) (hist : List (Move (embSig T ag) (Path T))) (p : Path T),
      (embed T ag wp).IsHistory .here hist → EventGameForm.endState .here hist = p →
      height p.subtree ≤ n →
      Renaming (rtSigHom T ag wp) (histOutcome T ag)
        (unfold (embed T ag wp) (fun _ => true) π
          (occLabels (embed T ag wp) (fun _ => true) .here) n hist p)
        (p.subtree.mapO some)
  | 0, hist, p, hh, hx, hr => by
      cases hs : p.subtree with
      | outcome o =>
          have ho : histOutcome T ag hist = some o := by
            simp only [histOutcome, hx, Responsibility.Path.outcome?, hs]
          show Renaming _ _ (.outcome hist) (.outcome (some o))
          rw [← ho]
          exact Renaming.outcome hist
      | decision y c => rw [hs] at hr; simp [height] at hr
      | ambiguity ι c => rw [hs] at hr; simp [height] at hr
      | chance ι q c => rw [hs] at hr; simp [height] at hr
  | n + 1, hist, p, hh, hx, hr => by
      have hG := embed_wf T ag wp hT
      have hnu := noUnary_subtree hn p
      -- a move from `p` that lands surely in `p.snoc s`
      have hafter : ∀ (e : EEv S.Y) (k : ℕ) (s : Step p.subtree),
          (embed T ag wp).land e p k = FinDist.pure (p.snoc s) →
          (embed T ag wp).IsMove ⟨p, e, p, k, p.snoc s⟩ →
          Renaming (rtSigHom T ag wp) (histOutcome T ag)
            (mkChance (.outcome hist) (((embed T ag wp).land e p k).normal.entries.map fun xw =>
              (xw.2, unfold (embed T ag wp) (fun _ => true) π
                (occLabels (embed T ag wp) (fun _ => true) .here) n
                (hist ++ [⟨p, e, p, k, xw.1⟩]) xw.1)))
            (s.target.mapO some) := by
        intro e k s hl hm
        rw [hl, normal_pure_self]
        simp only [FinDist.pure, List.map_cons, List.map_nil, mkChance_singleton]
        have ih := rt_main T ag wp π hT hp hn n (hist ++ [⟨p, e, p, k, p.snoc s⟩]) (p.snoc s)
          (isHistory_snoc _ _ _ _ hh hx.symm hm) (endState_snoc _ _ _)
          (by rw [Responsibility.Path.subtree_snoc]; have := height_target_lt s; omega)
        rw [Responsibility.Path.subtree_snoc] at ih
        exact ih
      cases hs : p.subtree with
      | outcome o =>
          have ho : histOutcome T ag hist = some o := by
            simp only [histOutcome, hx, Responsibility.Path.outcome?, hs]
          have hpre : (embed T ag wp).pre p = ⟨[]⟩ := by
            simp only [embed]
            rw [hs]
          have hnorm : (⟨[]⟩ : FinDist K ((embSig T ag).E × Path T)).normal = ⟨[]⟩ := by
            simp [FinDist.normal, FinDist.support]
          simp only [unfold, hpre, hnorm, List.map_nil]
          show Renaming _ _ (.outcome hist) (.outcome (some o))
          rw [← ho]
          exact Renaming.outcome hist
      | decision y c =>
          have hpre : (embed T ag wp).pre p = FinDist.pure (.dec y, p) := by
            simp only [embed]
            rw [hs]
          have hev : evOf p.subtree = some (.dec y) := by rw [hs]; rfl
          have h2 : 2 ≤ (S.act y).elems.length := by
            rw [hs] at hnu
            exact hnu.1
          have hdec : (embed T ag wp).isDecision (fun _ => true) (.dec y) p = true :=
            (embed_isDecision_iff T ag wp _ _).2 ⟨y, rfl, h2⟩
          have hc : ((embed T ag wp).pre p).Charges (.dec y, p) :=
            (embed_pre_charges T ag wp _ _ _).2 ⟨rfl, hev⟩
          have hl := label_mem_occLabels (embed T ag wp) (fun _ => true) hG hh hx hc hdec
          simp only [unfold]
          rw [hpre, normal_pure_self]
          simp only [FinDist.pure, List.map_cons, List.map_nil, mkChance_singleton]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hdec), dite_eq_left_of_eq_true (eq_true hl)]
          simp only [Responsibility.GTree.mapO]
          refine Renaming.decision _ (fun b => ?_)
          have hk : (S.act y).elems[((rtSigHom T ag wp).actBack b).val]? = some b := by
            have hv : ((rtSigHom T ag wp).actBack b).val =
                ((List.Nodup.getEquivOfForallMemList _ (elems_nodup (S.act y))
                  (Responsibility.Ix.mem_elems (S.act y))).symm b).val := rfl
            rw [hv, List.getElem?_eq_getElem (Fin.isLt _)]
            exact congrArg some ((List.Nodup.getEquivOfForallMemList _ (elems_nodup (S.act y))
              (Responsibility.Ix.mem_elems (S.act y))).apply_symm_apply b)
          have hklt := (List.getElem?_eq_some_iff.1 hk).1
          have hmenuk : ∀ k, k < (S.act y).elems.length →
              ((embed T ag wp).menuAt (.dec y) p)[k]? = some k := by
            intro k hk'
            simp only [EventGameForm.menuAt, embSig]
            exact List.getElem?_range hk'
          obtain ⟨s, hsk, hst⟩ := all_dec hs _ b hk
          have hland : ∀ k, (Step.all p.subtree)[k]? = some s →
              (embed T ag wp).land (.dec y) p k = FinDist.pure (p.snoc s) := by
            intro k hk'
            simp only [embed]
            rw [hk']
          have hm : (embed T ag wp).IsMove
              ⟨p, .dec y, p, ((rtSigHom T ag wp).actBack b).val, p.snoc s⟩ :=
            ⟨hc, by simp only [EventGameForm.menuAt, embSig, List.mem_range]; exact hklt,
              by rw [hland _ hsk]; exact FinDist.charges_pure _⟩
          have := hafter _ _ s (hland _ hsk) hm
          rw [hst] at this
          split
          · rename_i a ha
            have haa := Option.some.inj ((hmenuk _ hklt).symm.trans ha)
            subst haa
            exact this
          · rename_i ha
            exact absurd ((hmenuk _ hklt).symm.trans ha) (Option.some_ne_none _)
      | ambiguity ι c =>
          have hpre : (embed T ag wp).pre p = FinDist.pure (.amb, p) := by
            simp only [embed]
            rw [hs]
          have hev : evOf p.subtree = some .amb := by rw [hs]; rfl
          have hlen := all_length_amb hs
          have h2 : 2 ≤ ι.elems.length := by
            rw [hs] at hnu
            exact hnu.1
          have hc : ((embed T ag wp).pre p).Charges (.amb, p) :=
            (embed_pre_charges T ag wp _ _ _).2 ⟨rfl, hev⟩
          have hmenu : (embed T ag wp).menuAt .amb p = List.range ι.elems.length := by
            simp only [EventGameForm.menuAt, EventGameForm.infoAt, embSig, embed]
            rw [hlen]
          simp only [unfold]
          rw [hpre, normal_pure_self]
          simp only [FinDist.pure, List.map_cons, List.map_nil, mkChance_singleton]
          rw [hmenu]
          simp only [Responsibility.GTree.mapO]
          refine renaming_mkAmbiguity _ _ (by simp) (by simp; omega) (fun j k hj u hu => ?_)
          have hkl := (List.getElem?_eq_some_iff.1 hj).1
          rw [List.getElem?_map, List.getElem?_range hkl] at hu
          simp only [Option.map_some, Option.some.injEq] at hu
          subst hu
          obtain ⟨s, hsk, hst⟩ := all_amb hs k j hj
          have hland : (embed T ag wp).land .amb p k = FinDist.pure (p.snoc s) := by
            simp only [embed]
            rw [hsk]
          have hm : (embed T ag wp).IsMove ⟨p, .amb, p, k, p.snoc s⟩ :=
            ⟨hc, by rw [hmenu]; exact List.mem_range.2 hkl,
              by rw [hland]; exact FinDist.charges_pure _⟩
          have := hafter _ _ s hland hm
          rw [hst] at this
          exact this
      | chance ι q c =>
          have hpre : (embed T ag wp).pre p = FinDist.pure (.chn, p) := by
            simp only [embed]
            rw [hs]
          have hev : evOf p.subtree = some .chn := by rw [hs]; rfl
          have hlen := all_length_chn hs
          have h2 : 2 ≤ ι.elems.length := by
            rw [hs] at hnu
            exact hnu.1
          have hc : ((embed T ag wp).pre p).Charges (.chn, p) :=
            (embed_pre_charges T ag wp _ _ _).2 ⟨rfl, hev⟩
          have hpos := posB_subtree hp p
          have hland : (embed T ag wp).land .chn p 0 =
              ⟨(Step.all p.subtree).map fun s => (p.snoc s, stepWeight s)⟩ := rfl
          have hnorm : ((embed T ag wp).land .chn p 0).normal = (embed T ag wp).land .chn p 0 := by
            rw [hland]
            refine normal_of_nodup _ ?_ ?_
            · rw [List.map_map]
              exact (nodup_all _).map (snoc_injective p)
            · intro e he
              simp only [List.mem_map] at he
              obtain ⟨s, -, rfl⟩ := he
              exact stepWeight_ne_zero hpos s
          have hmenu : (embed T ag wp).menuAt .chn p = [0] := rfl
          simp only [unfold]
          rw [hpre, normal_pure_self]
          simp only [FinDist.pure, List.map_cons, List.map_nil, mkChance_singleton]
          rw [hmenu]
          simp only [List.take, List.map_cons, List.map_nil, mkAmbiguity_singleton]
          rw [hnorm, hland]
          simp only [List.map_map, Function.comp_def, Responsibility.GTree.mapO]
          refine renaming_mkChance _ _ (by simp [hlen]) (by simp [hlen]; omega)
            (fun j k hj w u hwu => ?_)
          obtain ⟨s, hsk, hst, hsw⟩ := all_chn hs k j hj
          rw [List.getElem?_map, hsk] at hwu
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hwu
          obtain ⟨rfl, rfl⟩ := hwu
          refine ⟨hsw, ?_⟩
          have hm : (embed T ag wp).IsMove ⟨p, .chn, p, 0, p.snoc s⟩ :=
            ⟨hc, by rw [hmenu]; exact List.mem_singleton_self 0,
              ⟨stepWeight s, by
                rw [hland]
                exact List.mem_map_of_mem (f := fun s => (p.snoc s, stepWeight s))
                  (Responsibility.Step.mem_all s),
                stepWeight_ne_zero hpos s⟩⟩
          have ih := rt_main T ag wp π hT hp hn n (hist ++ [⟨p, .chn, p, 0, p.snoc s⟩])
            (p.snoc s)
            (isHistory_snoc _ _ _ _ hh hx.symm hm) (endState_snoc _ _ _)
            (by rw [Responsibility.Path.subtree_snoc]; have := height_target_lt s; omega)
          rw [Responsibility.Path.subtree_snoc, hst] at ih
          exact ih

/-- **The round trip**: for a tree without branches of probability zero and without unary
nodes, embedding and unfolding from the root with every agent opened gives the tree back up to
renaming, for every profile (none is read) -/
theorem roundTrip_renaming (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool)
    (π : Profile (embSig T ag) K) (hT : T.WF) (hp : PosProb T) (hn : T.NoUnary) :
    Renaming (rtSigHom T ag wp) (histOutcome T ag)
      (treeView (embed T ag wp) (fun _ => true) π .here) (T.mapO some) :=
  rt_main T ag wp π hT hp hn ((embed T ag wp).rank .here) [] .here trivial rfl le_rfl

omit [DecidableEq I] [DecidableEq O] [Field K] [DecidableEq K] [LinearOrder K]
  [IsStrictOrderedRing K] in
theorem noUnary_mapO {O' : Type} (g : O → O') :
    ∀ T : GTree S O K, (T.mapO g).NoUnary ↔ T.NoUnary
  | .outcome _ => Iff.rfl
  | .decision y child => by
      simp only [Responsibility.GTree.mapO, Responsibility.GTree.NoUnary]
      exact and_congr Iff.rfl (forall_congr' fun a => noUnary_mapO g (child a))
  | .ambiguity ι child => by
      simp only [Responsibility.GTree.mapO, Responsibility.GTree.NoUnary]
      exact and_congr Iff.rfl (forall_congr' fun i => noUnary_mapO g (child i))
  | .chance ι p child => by
      simp only [Responsibility.GTree.mapO, Responsibility.GTree.NoUnary]
      exact and_congr Iff.rfl (forall_congr' fun i => noUnary_mapO g (child i))

omit [DecidableEq I] [DecidableEq O] [DecidableEq K] [IsStrictOrderedRing K] in
theorem posProb_mapO {O' : Type} (g : O → O') :
    ∀ T : GTree S O K, PosProb (T.mapO g) ↔ PosProb T := by
  intro T
  unfold PosProb
  induction T with
  | outcome o => exact Iff.rfl
  | decision y child ih =>
      simp only [Responsibility.GTree.mapO, posB, List.all_eq_true]
      exact forall₂_congr fun a _ => ih a
  | ambiguity ι child ih =>
      simp only [Responsibility.GTree.mapO, posB, List.all_eq_true]
      exact forall₂_congr fun i _ => ih i
  | chance ι p child ih =>
      simp only [Responsibility.GTree.mapO, posB, Bool.and_eq_true, List.all_eq_true]
      exact and_congr Iff.rfl (forall₂_congr fun i _ => ih i)

/-- **What fails without the hypotheses**: if the round trip is a renaming of the tree, the tree
has no branch of probability zero and no unary node -/
theorem roundTrip_needs (T : GTree S O K) (ag : OwnerMap S I) (wp : Path T → Bool)
    (π : Profile (embSig T ag) K) (hT : T.WF) (hπ : π.Legal)
    (h : Renaming (rtSigHom T ag wp) (histOutcome T ag)
      (treeView (embed T ag wp) (fun _ => true) π .here) (T.mapO some)) :
    PosProb T ∧ T.NoUnary := by
  refine ⟨(posProb_mapO some T).1 (h.posProb_iff.1 ?_), (noUnary_mapO some T).1 (h.noUnary_iff.1
    (treeView_noUnary _ _ _ _))⟩
  exact treeView_posProb _ _ _ _ (embed_wf T ag wp hT) hπ

end RoundTrip

end SafeAgents.Resp
