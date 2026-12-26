import Trial.Levels.EntityRounds

/-!
# The two trees of a two-level model with rounds (trial, for review)

Plan task 6.6, second round. For the class of `EntityRounds.lean`:

* **`Rounds.treeView_fine`**: the tree of the fine form, in which the two members move, is `carried`
  of the tree of the coarse form, in which their entity moves.

`EntityRoundsUse.lean` draws the conclusions on degrees of responsibility.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents

open Responsibility (GTree)
open Resp

namespace Entity

namespace Rounds

variable {X B B' A K : Type} [DecidableEq X] [DecidableEq B] [DecidableEq B'] [DecidableEq A]
  [Field K] [DecidableEq K] (R : Rounds X B B' A K)

/-! ### Histories -/

omit [DecidableEq X] [DecidableEq B'] [DecidableEq K] in
/-- what a move of the coarse form is.

* `X`, `B`, `B'`, `A`, `K`: the states, what the entity can see, what a member can know, the
  actions, the scalars (implicit)
* `[DecidableEq B]`, `[DecidableEq A]`, `[Field K]`: equality in `B` can be decided; equality in `A`
  can be decided; `K` is a field
* `m`: an element of `Move R.coarseSig X`
* `h`: `R.coarse.IsMove m`
* `R`: the rounds, `m`: the move (implicit), `h`: it is one

The result: a round starts at its source, the event state is the source, the pair is an option, and
the target is drawn with positive or at least not zero weight. -/
theorem coarse_isMove {m : Move R.coarseSig X} (h : R.coarse.IsMove m) :
    R.ended m.src = false ∧ m.y = m.src ∧ m.a ∈ R.joint (R.sees m.y) ∧
      (R.land m.y m.a.1 m.a.2).Charges m.dst := by
  obtain ⟨⟨w, h1, -⟩, h2, h3⟩ := h
  by_cases he : R.ended m.src = true
  · rw [show R.coarse.pre m.src = ⟨[]⟩ from ite_eq_left he] at h1
    cases h1
  · rw [show R.coarse.pre m.src = FinDist.pure ((), m.src) from ite_eq_right he] at h1
    obtain h1 := List.mem_singleton.1 h1
    exact ⟨Bool.eq_false_iff.2 he, congrArg (fun p => p.1.2) h1, h2, h3⟩

omit [DecidableEq X] [DecidableEq K] in
/-- a history of the coarse form gives one of the fine form.

* `X`, `B`, `B'`, `A`, `K`: the states, what the entity can see, what a member can know, the
  actions, the scalars (implicit)
* `[DecidableEq B]`, `[DecidableEq B']`, `[DecidableEq A]`, `[Field K]`: equality in `B` can be
  decided; equality in `B'` can be decided; equality in `A` can be decided; `K` is a field
* `h`: the history so far
* `x`: a state
* `R`: the rounds
* the unnamed arguments: the history, its first state, and that it is one

The result is that the moves of the members are a history. -/
theorem isHistory_fine : ∀ (h : List (Move R.coarseSig X)) (x : X), R.coarse.IsHistory x h →
    R.fine.IsHistory (x, none) (h.flatMap R.back)
  | [], _, _ => trivial
  | m :: h, _, ⟨hs, hm, hh⟩ => by
      obtain ⟨h1, h2, h3, w, h4, h5⟩ := R.coarse_isMove hm
      obtain ⟨h3, h3'⟩ := List.mem_product.1 h3
      rw [← h2] at h1 hs
      refine ⟨Prod.ext hs rfl, ⟨⟨1, ?_, one_ne_zero⟩, h3, 1, List.mem_singleton.2 rfl, one_ne_zero⟩,
        rfl, ⟨⟨1, List.mem_singleton.2 rfl, one_ne_zero⟩, h3', w, ?_, h5⟩,
        isHistory_fine h m.dst hh⟩
      · show _ ∈ (R.fine.pre (m.y, none)).entries
        rw [show R.fine.pre (m.y, none) = FinDist.pure (false, (m.y, none)) from
          ite_eq_right (Bool.eq_false_iff.1 h1)]
        exact List.mem_singleton.2 rfl
      · exact List.mem_map.2 ⟨_, h4, rfl⟩

variable {R}

omit [DecidableEq B] [DecidableEq B'] [DecidableEq A] [DecidableEq X] [DecidableEq K] in
/-- the entity has a real choice.

* `X`, `B`, `B'`, `A`, `K`: the states, what the entity can see, what a member can know, the
  actions, the scalars (implicit)
* `[Field K]`: `K` is a field
* `hp`: `R.Proper`
* `R`: the rounds (implicit), `hp`: proper
* `b`: what the entity sees

The result is the inequality. -/
theorem Proper.two_joint (hp : R.Proper) (b : B) : 2 ≤ (R.joint b).length := by
  have h1 := hp.two false (R.knows false b)
  have h2 := hp.two true (R.knows true b)
  rw [joint, List.length_product]
  nlinarith

omit [DecidableEq X] in
/-- the labels of the members occur in the fine tree if that of the entity does in the coarse one.

* `X`, `B`, `B'`, `A`, `K`: the states, what the entity can see, what a member can know, the
  actions, the scalars (implicit)
* `[DecidableEq B]`, `[DecidableEq B']`, `[DecidableEq A]`, `[Field K]`, `[DecidableEq K]`: equality
  in `B` can be decided; equality in `B'` can be decided; equality in `A` can be decided; `K` is a
  field; equality in `K` can be decided
* `hp`, `h`: `R.Proper`; `((), b) ∈ Resp.occLabels R.coarse (fun x ↦ true) x₀`
* `R`: the rounds (implicit), `hp`: proper
* `x₀`: the first state
* `b`: what the entity sees, with `h`: it occurs
* `i`: the member

The result is that the label of the member occurs. -/
theorem labels_fine (hp : R.Proper) (x₀ : X) (b : B)
    (h : ((), b) ∈ occLabels R.coarse (fun _ => true) x₀) (i : Bool) :
    (i, R.knows i b) ∈ occLabels R.fine (fun _ => true) (x₀, none) := by
  obtain ⟨l, hh, hl, hm⟩ := (mem_occLabels _ _ _ _).1 h
  simp only [EventGameForm.decisionLabels, List.mem_map, List.mem_filter] at hm
  obtain ⟨m, ⟨hm, -⟩, e⟩ := hm
  obtain rfl : R.sees m.y = b := congrArg Prod.snd e
  refine (mem_occLabels _ _ _ _).2 ⟨l.flatMap R.back, R.isHistory_fine l x₀ hh, ?_, ?_⟩
  · have e : (l.flatMap R.back).length = 2 * l.length := by
      simp [List.length_flatMap, back, mul_comm]
    rw [e]
    exact Nat.mul_le_mul_left 2 hl
  · simp only [EventGameForm.decisionLabels, List.mem_map, List.mem_filter]
    cases i with
    | false =>
      exact ⟨⟨(m.y, none), false, (m.y, none), m.a.1, (m.y, some m.a.1)⟩,
        ⟨List.mem_flatMap.2 ⟨m, hm, List.mem_cons_self⟩,
          by simpa [EventGameForm.isDecision, EventGameForm.menuAt, EventGameForm.infoAt, fine]
            using hp.two false _⟩, rfl⟩
    | true =>
      exact ⟨⟨(m.y, some m.a.1), true, (m.y, some m.a.1), m.a.2, (m.dst, none)⟩,
        ⟨List.mem_flatMap.2 ⟨m, hm, List.mem_cons_of_mem _ List.mem_cons_self⟩,
          by simpa [EventGameForm.isDecision, EventGameForm.menuAt, EventGameForm.infoAt, fine]
            using hp.two true _⟩, rfl⟩

/-! ### One step of each unfolding -/

omit [DecidableEq X] [DecidableEq B] [DecidableEq B'] [DecidableEq A] [DecidableEq K] in
/-- a draw of one thing is left out.

* `[Field K]`: `K` is a field
* `p`: an element of `K × Responsibility.GTree Sg O K`
* `Sg`, `O`, `K`: the labels, the outcomes and the scalars (implicit)
* `d`: the tree for the empty list, `p`: the weight and the tree

The result is the equation. -/
theorem mkChance_one {Sg : Responsibility.Sig} {O : Type} (d : GTree Sg O K)
    (p : K × GTree Sg O K) : mkChance d [p] = p.2 := rfl

section Steps

variable (π : Profile R.coarseSig K) (π' : Profile R.fineSig K) (occ : List R.coarseSig.Label)
  (occ' : List R.fineSig.Label) (n : ℕ) (x : X)

/-- where no round follows both trees end.

* `X`, `B`, `B'`, `A`, `K`: the states, what the entity can see, what a member can know, the
  actions, the scalars (implicit)
* `[DecidableEq X]`, `[DecidableEq B]`, `[DecidableEq B']`, `[DecidableEq A]`, `[Field K]`,
  `[DecidableEq K]`: equality in `X` can be decided; equality in `B` can be decided; equality in
  `B'` can be decided; equality in `A` can be decided; `K` is a field; equality in `K` can be
  decided
* `he`: `R.ended x = true`
* `R`: the rounds (implicit)
* `π`, `π'`: the profiles for closed players; there are none
* `occ`, `occ'`: the labels
* `n`: the number of further moves
* `x`: the state, `he`: no round follows
* `h`, `h'`: the histories so far

The result is the pair of the equations. -/
theorem unfold_ended (he : R.ended x = true) (h : List (Move R.coarseSig X))
    (h' : List (Move R.fineSig (X × Option A))) :
    unfold R.coarse (fun _ => true) π occ (n + 1) h x = .outcome h ∧
      unfold R.fine (fun _ => true) π' occ' (n + 1) h' (x, none) = .outcome h' := by
  constructor
  · rw [unfold, show R.coarse.pre x = ⟨[]⟩ from ite_eq_left he]
    rfl
  · rw [unfold, show R.fine.pre (x, none) = ⟨[]⟩ from ite_eq_left he]
    rfl

omit [DecidableEq B'] in
/-- a round in the tree of the coarse form.

* `X`, `B`, `B'`, `A`, `K`: the states, what the entity can see, what a member can know, the
  actions, the scalars (implicit)
* `[DecidableEq X]`, `[DecidableEq B]`, `[DecidableEq A]`, `[Field K]`, `[DecidableEq K]`: equality
  in `X` can be decided; equality in `B` can be decided; equality in `A` can be decided; `K` is a
  field; equality in `K` can be decided
* `he`, `hc`: `R.ended x = false`; `((), R.sees x) ∈ occ`
* `R`, `π`, `occ`, `n`, `x`: as in `unfold_ended`
* `hp`: the rounds are proper, `he`: a round starts at `x`, `hc`: the label is there
* `h`: the history so far

The result is the equation. -/
theorem unfold_coarse (hp : R.Proper) (he : R.ended x = false) (hc : ((), R.sees x) ∈ occ)
    (h : List (Move R.coarseSig X)) :
    unfold R.coarse (fun _ => true) π occ (n + 1) h x =
      .decision (S := treeSig R.coarseSig occ) ⟨((), R.sees x), hc⟩ fun k =>
        match (R.joint (R.sees x))[k.val]? with
        | some a => mkChance (.outcome h) <| (R.land x a.1 a.2).normal.entries.map fun xw =>
            (xw.2, unfold R.coarse (fun _ => true) π occ n (h ++ [⟨x, (), x, a, xw.1⟩]) xw.1)
        | none => .outcome h := by
  have hn : (R.coarse.pre x).normal.entries = [(((), x), 1)] := by
    rw [show R.coarse.pre x = FinDist.pure ((), x) from ite_eq_right (Bool.eq_false_iff.1 he)]
    exact normal_pure_entries _
  have hd : R.coarse.isDecision (fun _ => true) () x = true := by
    simpa [EventGameForm.isDecision, EventGameForm.menuAt, EventGameForm.infoAt, coarse]
      using hp.two_joint (R.sees x)
  rw [unfold, hn]
  simp only [List.map_cons, List.map_nil, mkChance_one]
  rw [ite_eq_left hd, dite_eq_left (show R.coarse.label () x ∈ occ from hc)]
  refine congrArg (GTree.decision (S := treeSig R.coarseSig occ) ⟨((), R.sees x), hc⟩)
    (funext fun k => ?_)
  have hm : (R.coarse.menuAt () x)[k.val]? = (R.joint (R.sees x))[k.val]? := rfl
  rw [hm]
  cases (R.joint (R.sees x))[k.val]? <;> rfl

omit [DecidableEq B] in
/-- the first of the two moves in the tree of the fine form.

* `X`, `B`, `B'`, `A`, `K`: the states, what the entity can see, what a member can know, the
  actions, the scalars (implicit)
* `[DecidableEq X]`, `[DecidableEq B']`, `[DecidableEq A]`, `[Field K]`, `[DecidableEq K]`: equality
  in `X` can be decided; equality in `B'` can be decided; equality in `A` can be decided; `K` is a
  field; equality in `K` can be decided
* `he`, `hc`: `R.ended x = false`; `(false, R.knows false (R.sees x)) ∈ occ'`
* `R`, `π'`, `occ'`, `n`, `x`: as in `unfold_ended`
* `hp`: the rounds are proper, `he`: a round starts at `x`, `hc`: the label is there
* `h'`: the history so far

The result is the equation. -/
theorem unfold_first (hp : R.Proper) (he : R.ended x = false)
    (hc : (false, R.knows false (R.sees x)) ∈ occ') (h' : List (Move R.fineSig (X × Option A))) :
    unfold R.fine (fun _ => true) π' occ' (n + 1) h' (x, none) =
      .decision (S := treeSig R.fineSig occ') ⟨(false, R.knows false (R.sees x)), hc⟩ fun k =>
        match (R.menu false (R.knows false (R.sees x)))[k.val]? with
        | some a => unfold R.fine (fun _ => true) π' occ' n
            (h' ++ [⟨(x, none), false, (x, none), a, (x, some a)⟩]) (x, some a)
        | none => .outcome h' := by
  have hn : (R.fine.pre (x, none)).normal.entries = [((false, (x, none)), 1)] := by
    rw [show R.fine.pre (x, none) = FinDist.pure (false, (x, none)) from
      ite_eq_right (Bool.eq_false_iff.1 he)]
    exact normal_pure_entries _
  have hd : R.fine.isDecision (fun _ => true) false (x, none) = true := by
    simpa [EventGameForm.isDecision, EventGameForm.menuAt, EventGameForm.infoAt, fine]
      using hp.two false _
  have hl : ∀ a, (R.fine.land false (x, none) a).normal.entries = [((x, some a), 1)] := fun a =>
    normal_pure_entries _
  rw [unfold, hn]
  simp only [List.map_cons, List.map_nil, hl, mkChance_one]
  rw [ite_eq_left hd, dite_eq_left (show R.fine.label false (x, none) ∈ occ' from hc)]
  refine congrArg (GTree.decision (S := treeSig R.fineSig occ') ⟨_, hc⟩) (funext fun k => ?_)
  have hm : (R.fine.menuAt false (x, none))[k.val]? =
      (R.menu false (R.knows false (R.sees x)))[k.val]? := rfl
  rw [hm]
  cases (R.menu false (R.knows false (R.sees x)))[k.val]? <;> rfl

omit [DecidableEq B] in
/-- the second of the two moves in the tree of the fine form.

* `X`, `B`, `B'`, `A`, `K`: the states, what the entity can see, what a member can know, the
  actions, the scalars (implicit)
* `[DecidableEq X]`, `[DecidableEq B']`, `[DecidableEq A]`, `[Field K]`, `[DecidableEq K]`: equality
  in `X` can be decided; equality in `B'` can be decided; equality in `A` can be decided; `K` is a
  field; equality in `K` can be decided
* `h'`: the history so far
* `hc`: `(true, R.knows true (R.sees x)) ∈ occ'`
* `R`, `π'`, `occ'`, `n`, `x`: as in `unfold_ended`
* `hp`: the rounds are proper, `hc`: the label is there
* `a`: what the first member has done, `h'`: the history so far

The result is the equation. -/
theorem unfold_second (hp : R.Proper) (hc : (true, R.knows true (R.sees x)) ∈ occ') (a : A)
    (h' : List (Move R.fineSig (X × Option A))) :
    unfold R.fine (fun _ => true) π' occ' (n + 1) h' (x, some a) =
      .decision (S := treeSig R.fineSig occ') ⟨(true, R.knows true (R.sees x)), hc⟩ fun k =>
        match (R.menu true (R.knows true (R.sees x)))[k.val]? with
        | some a' => mkChance (.outcome h') <| (R.land x a a').normal.entries.map fun xw =>
            (xw.2, unfold R.fine (fun _ => true) π' occ' n
              (h' ++ [⟨(x, some a), true, (x, some a), a', (xw.1, none)⟩]) (xw.1, none))
        | none => .outcome h' := by
  have hn : (R.fine.pre (x, some a)).normal.entries = [((true, (x, some a)), 1)] :=
    normal_pure_entries _
  have hd : R.fine.isDecision (fun _ => true) true (x, some a) = true := by
    simpa [EventGameForm.isDecision, EventGameForm.menuAt, EventGameForm.infoAt, fine]
      using hp.two true _
  have hl : ∀ a', (R.fine.land true (x, some a) a').normal.entries =
      (R.land x a a').normal.entries.map fun p => ((p.1, none), p.2) := fun a' =>
    normal_map_entries (f := fun x : X => (x, (none : Option A)))
      (fun _ _ e => congrArg Prod.fst e) _
  rw [unfold, hn]
  simp only [List.map_cons, List.map_nil, hl, List.map_map, mkChance_one]
  rw [ite_eq_left hd, dite_eq_left (show R.fine.label true (x, some a) ∈ occ' from hc)]
  refine congrArg (GTree.decision (S := treeSig R.fineSig occ') ⟨_, hc⟩) (funext fun k => ?_)
  have hm : (R.fine.menuAt true (x, some a))[k.val]? =
      (R.menu true (R.knows true (R.sees x)))[k.val]? := rfl
  rw [hm]
  cases (R.menu true (R.knows true (R.sees x)))[k.val]? <;> rfl

end Steps

/-! ### The two trees -/

/-- **From any state on the two trees belong together**, as long as a bound on the number of moves
is kept.

* `X`, `B`, `B'`, `A`, `K`, `n`: the states, what the entity can see, what a member can know, the
  actions, the scalars, the number of further moves
* `[DecidableEq X]`, `[DecidableEq B]`, `[DecidableEq B']`, `[DecidableEq A]`, `[Field K]`,
  `[DecidableEq K]`: equality in `X` can be decided; equality in `B` can be decided; equality in
  `B'` can be decided; equality in `A` can be decided; `K` is a field; equality in `K` can be
  decided
* `h`: the history so far
* `x`: a state
* `hp`: `R.Proper`
* `R`: the rounds (implicit), `hp`: proper
* `π`, `π'`: the profiles for closed players; there are none
* `x₀`: the first state
* the unnamed arguments: the number of rounds in the trees, the history so far and the state after
  it, that it is one and ends there, and that no more rounds than `rank` are played

The result is the equation: the tree of the fine form is `carried` of that of the coarse form. -/
theorem unfold_fine (hp : R.Proper) (π : Profile R.coarseSig K) (π' : Profile R.fineSig K)
    (x₀ : X) : ∀ (n : ℕ) (h : List (Move R.coarseSig X)) (x : X), R.coarse.IsHistory x₀ h →
      EventGameForm.endState x₀ h = x → h.length + n ≤ R.rank x₀ →
      unfold R.fine (fun _ => true) π' (occLabels R.fine (fun _ => true) (x₀, none)) (2 * n)
          (h.flatMap R.back) (x, none) =
        carried (R.relay _ _ (labels_fine hp x₀)) (List.flatMap R.back)
          (unfold R.coarse (fun _ => true) π (occLabels R.coarse (fun _ => true) x₀) n h x)
  | 0, _, _, _, _, _ => rfl
  | n + 1, h, x, hh, hx, hn => by
      by_cases he : R.ended x = true
      · rw [(unfold_ended π π' _ (occLabels R.fine (fun _ => true) (x₀, none)) n x he h []).1]
        exact (unfold_ended π π' (occLabels R.coarse (fun _ => true) x₀) _ (2 * n + 1) x he h _).2
      have he : R.ended x = false := Bool.eq_false_iff.2 he
      have hm : ∀ a ∈ R.joint (R.sees x), ∀ y, (R.land x a.1 a.2).Charges y →
          R.coarse.IsMove ⟨x, (), x, a, y⟩ := fun a ha y hy => by
        refine ⟨?_, ha, hy⟩
        show (R.coarse.pre x).Charges _
        rw [show R.coarse.pre x = FinDist.pure ((), x) from ite_eq_right (Bool.eq_false_iff.1 he)]
        exact FinDist.charges_pure _
      have hc : ((), R.sees x) ∈ occLabels R.coarse (fun _ => true) x₀ := by
        have h2 := hp.two_joint (R.sees x)
        obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos (l := R.joint (R.sees x)) (by omega)
        obtain ⟨y, hy⟩ := hp.lands x a.1 a.2
        refine (mem_occLabels _ _ _ _).2 ⟨h ++ [⟨x, (), x, a, y⟩],
          isHistory_snoc _ h x₀ _ hh hx.symm (hm a ha y hy), ?_, ?_⟩
        · rw [List.length_append, List.length_singleton]
          show _ ≤ R.rank x₀
          omega
        · simp only [EventGameForm.decisionLabels, List.mem_map, List.mem_filter]
          exact ⟨_, ⟨List.mem_append_right _ (List.mem_singleton.2 rfl),
            by simpa [EventGameForm.isDecision, EventGameForm.menuAt, EventGameForm.infoAt, coarse]
              using h2⟩, rfl⟩
      rw [unfold_coarse π _ n x hp he hc h]
      refine (unfold_first π' _ (2 * n + 1) x hp he (labels_fine hp x₀ _ hc false) _).trans ?_
      refine congrArg (GTree.decision (S := treeSig R.fineSig _) ⟨_, _⟩) (funext fun i => ?_)
      have hi : i.val < (R.menu false (R.knows false (R.sees x))).length - 1 + 1 := i.isLt
      have h1 := hp.two false (R.knows false (R.sees x))
      obtain ⟨a, ha⟩ : ∃ a, (R.menu false (R.knows false (R.sees x)))[i.val]? = some a :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [ha]
      refine (unfold_second π' _ (2 * n) x hp (labels_fine hp x₀ _ hc true) a _).trans ?_
      refine congrArg (GTree.decision (S := treeSig R.fineSig _) ⟨_, _⟩) (funext fun j => ?_)
      have hj : j.val < (R.menu true (R.knows true (R.sees x))).length - 1 + 1 := j.isLt
      have h2 := hp.two true (R.knows true (R.sees x))
      obtain ⟨a', ha'⟩ : ∃ a', (R.menu true (R.knows true (R.sees x)))[j.val]? = some a' :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hk := R.index_spec (R.sees x) ha ha'
      rw [ha']
      show mkChance _ _ = carried _ _
        (match (R.joint (R.sees x))[(R.index (R.sees x) i j).val]? with
          | some a => _
          | none => _)
      rw [hk]
      show mkChance _ _ = carried _ _ (mkChance _ _)
      rw [carried_mkChance]
      refine (mkChance_default _ (.outcome (h.flatMap R.back)) ?_).trans ?_
      · obtain ⟨y, hy⟩ := hp.lands x a a'
        exact fun e => normal_ne_nil_of_charges hy (List.map_eq_nil_iff.1 e)
      · refine congrArg (mkChance _) ?_
        rw [List.map_map]
        refine List.map_congr_left fun xw hxw => Prod.ext rfl ?_
        have hy := charges_of_mem_normal hxw
        have ih := unfold_fine hp π π' x₀ n (h ++ [⟨x, (), x, (a, a'), xw.1⟩]) xw.1
          (isHistory_snoc _ h x₀ _ hh hx.symm (hm (a, a') (List.mem_product.2
            ⟨List.mem_of_getElem? ha, List.mem_of_getElem? ha'⟩) xw.1 hy))
          (by simp [EventGameForm.endState])
          (by rw [List.length_append, List.length_singleton]; omega)
        rw [List.flatMap_append] at ih
        refine Eq.trans ?_ ih
        show unfold _ _ _ _ _ ((_ ++ [_]) ++ [_]) _ = unfold _ _ _ _ _ (_ ++ ([_] ++ [_])) _
        rw [List.append_assoc]

/-- **The tree of the fine form is `carried` of the tree of the coarse form**: in place of each
move of the entity there are the two moves of its members, whose labels are functions of its
label.

* `[DecidableEq X]`, `[DecidableEq B]`, `[DecidableEq B']`, `[DecidableEq A]`, `[Field K]`,
  `[DecidableEq K]`: equality in `X` can be decided; equality in `B` can be decided; equality in
  `B'` can be decided; equality in `A` can be decided; `K` is a field; equality in `K` can be
  decided
* `hp`: `R.Proper`
* `X`, `B`, `B'`, `A`, `K`: the states, what the entity sees and what a member knows, the options
  and the scalars (implicit)
* `R`: the rounds (implicit), `hp`: proper
* `π`, `π'`: the profiles for closed players; there are none
* `x₀`: the first state

The result is the equation of the trees; a history of the coarse form is read as the history of the
members' moves. -/
theorem treeView_fine (hp : R.Proper) (π : Profile R.coarseSig K) (π' : Profile R.fineSig K)
    (x₀ : X) : treeView R.fine (fun _ => true) π' (x₀, none) =
      carried (R.relay _ _ (labels_fine hp x₀)) (List.flatMap R.back)
        (treeView R.coarse (fun _ => true) π x₀) :=
  unfold_fine hp π π' x₀ (R.rank x₀) [] x₀ trivial rfl (by simp)

end Rounds

end Entity

end SafeAgents
