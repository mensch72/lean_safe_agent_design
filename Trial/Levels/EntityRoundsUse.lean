import Trial.Levels.EntityRoundsTree
import Trial.Levels.EntityRelayOne
import Trial.Levels.EntityRelaySure

/-!
# An entity and its members in a two-level model with rounds: their degrees (trial, for review)

Plan task 6.6, second round. For the class of `EntityRounds.lean`: any number of rounds, in each of
which an entity chooses a pair of options in the coarse form and its two members choose one option
each in the fine form, one after the other. The trees are those of the project (`treeView`), the
measures those of the library, on the play of the members that belongs to a play of the entity.

* **`Rounds.degrees`**: the entity has the group degree of its members
  * for variant 0 always, whatever the members know;
  * for variant 1 if each member knows at its move what the entity sees (`Rounds.Told`);
  * for variant 3 it has at most this degree under the same condition.
* The second member need not know what the first has done.
* `Rounds.agree_odquws`: an example, evaluated in the kernel: one round, in which it is undesired
  that the two choices differ. For variant 3 the entity has the degree 0 whenever they agree, and
  its members have the degree 1 on every play.

What is missing for other two-level models: rounds in which other players move and are opened, more
than two members (a longer relay), and the message moves of `CoinExample.fine true`, whose second
member learns something from the first.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definition for
review: `Rounds.Told`; technical: `Rounds.ways`; example `Rounds.agree`.
-/

namespace SafeAgents

open Responsibility (GTree Path)
open Resp

namespace Entity

namespace Rounds

variable {X B B' A K : Type}

/-- **Each member knows at its move what the entity sees**, as far as it matters: two different
things that the entity can see before a move never look the same to a member.

* `[DecidableEq B]`, `[DecidableEq A]`: equality in `B` can be decided; equality in `A` can be
  decided
* `X`, `B`, `B'`, `A`, `K`: as in `Rounds` (implicit)
* `R`: the rounds
* `occ`: the labels of the entity in the tree

The result is a proposition. -/
def Told [DecidableEq B] [DecidableEq A] (R : Rounds X B B' A K)
    (occ : List R.coarseSig.Label) : Prop :=
  ∀ i b b', ((), b) ∈ occ → ((), b') ∈ occ → R.knows i b = R.knows i b' → b = b'

variable [DecidableEq B] [DecidableEq B'] [DecidableEq A]

omit [DecidableEq B] [DecidableEq B'] in
/-- every pair of options is that of two places.

* `X`, `B`, `B'`, `A`, `K`: the states, what the entity can see, what a member can know, the
  actions, the scalars (implicit)
* `[DecidableEq A]`, `[Zero K]`: equality in `A` can be decided; the 0 of `K`
* `k`: an element of `Fin ((R.joint b).length - 1 + 1)`
* `hp`: `R.Proper`
* `R`: the rounds (implicit), `hp`: proper
* `b`: what the entity sees, `k`: the place of the pair

The result is that there are the two places. -/
theorem exists_index [Zero K] {R : Rounds X B B' A K} (hp : R.Proper) (b : B)
    (k : Fin ((R.joint b).length - 1 + 1)) : ∃ i j, R.index b i j = k := by
  have h1 := hp.two false (R.knows false b)
  have h2 := hp.two true (R.knows true b)
  have h3 : 2 ≤ (R.joint b).length := by
    rw [joint, List.length_product]
    nlinarith
  have hk : k.val < (R.joint b).length := by have := k.isLt; omega
  obtain ⟨m1, m2⟩ := List.mem_product.1 (List.getElem_mem hk)
  obtain ⟨i, hi, ei⟩ := List.getElem_of_mem m1
  obtain ⟨j, hj, ej⟩ := List.getElem_of_mem m2
  refine ⟨⟨i, by omega⟩, ⟨j, by omega⟩, Fin.ext ?_⟩
  have e := R.index_spec b (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩)
    ((List.getElem?_eq_getElem hi).trans (congrArg some ei))
    ((List.getElem?_eq_getElem hj).trans (congrArg some ej))
  obtain ⟨hlt, e⟩ := List.getElem?_eq_some_iff.1 e
  exact (List.Nodup.getElem_inj_iff ((hp.nodup _ _).product (hp.nodup _ _))).1 e

/-- a way to carry out every pair of options.

* `X`, `B`, `B'`, `A`, `K`: the states, what the entity can see, what a member can know, the
  actions, the scalars (implicit)
* `[DecidableEq B]`, `[DecidableEq B']`, `[DecidableEq A]`, `[Zero K]`: equality in `B` can be
  decided; equality in `B'` can be decided; equality in `A` can be decided; the 0 of `K`
* `hp`: `R.Proper`
* `R`: the rounds (implicit), `hp`: proper
* `occ`, `occ'`, `hl`: as in `relay`
* `y`, `k`: the move of the entity and the act

The result is the way. -/
noncomputable def ways [Zero K] {R : Rounds X B B' A K} (hp : R.Proper)
    (occ : List R.coarseSig.Label) (occ' : List R.fineSig.Label)
    (hl : ∀ b, ((), b) ∈ occ → ∀ i, (i, R.knows i b) ∈ occ') (y : (treeSig R.coarseSig occ).Y)
    (k : (treeSig R.coarseSig occ).Act y) : (R.relay occ occ' hl y).Way k :=
  have h := exists_index hp y.1.2 k
  h.choose_spec.choose_spec ▸ .move (S := treeSig R.fineSig occ') h.choose
    (.move (S := treeSig R.fineSig occ') h.choose_spec.choose (.done _))

/-- all moves are the entity's and its members'.

* `X`, `B`, `B'`, `A`, `K`: the states, what the entity can see, what a member can know, the
  actions, the scalars (implicit)
* `[DecidableEq B]`, `[DecidableEq B']`, `[DecidableEq A]`: equality in `B` can be decided; equality
  in `B'` can be decided; equality in `A` can be decided
* `R`: the rounds (implicit)
* `occ`, `occ'`, `hl`: as in `relay`

The result is that the owners fit. -/
theorem ownersFit {R : Rounds X B B' A K} (occ : List R.coarseSig.Label)
    (occ' : List R.fineSig.Label) (hl : ∀ b, ((), b) ∈ occ → ∀ i, (i, R.knows i b) ∈ occ') :
    OwnersFit (R.relay occ occ' hl) (treeOwner R.fineSig occ') Finset.univ
      (treeOwner R.coarseSig occ) {()} := fun _ _ _ =>
  iff_of_true (Finset.mem_univ _) (Finset.mem_singleton.2 rfl)

/-- the members cover the plans of the entity if they know what it sees.

* `X`, `B`, `B'`, `A`, `K`, `O`: the states, what the entity can see, what a member can know, the
  actions, the scalars, the outcomes (implicit)
* `[DecidableEq B]`, `[DecidableEq B']`, `[DecidableEq A]`, `[Zero K]`: equality in `B` can be
  decided; equality in `B'` can be decided; equality in `A` can be decided; the 0 of `K`
* `hp`, `ht`: `R.Proper`; `R.Told occ`
* `R`: the rounds (implicit), `hp`: proper
* `occ`, `occ'`, `hl`: as in `relay`, `ht`: each member knows what the entity sees
* `T`: the tree of the entity

The result is `Covers`. The second member need not know what the first has done. -/
theorem covers [Zero K] {R : Rounds X B B' A K} (hp : R.Proper) (occ : List R.coarseSig.Label)
    (occ' : List R.fineSig.Label) (hl : ∀ b, ((), b) ∈ occ → ∀ i, (i, R.knows i b) ∈ occ')
    (ht : R.Told occ) {O : Type} (T : GTree (treeSig R.coarseSig occ) O K) :
    Covers (R.relay occ occ' hl) T := by
  refine covers_of_separate (ways hp occ occ' hl) (fun y _ i => ⟨?_, fun j => ⟨id, trivial⟩⟩)
    fun y y' z _ _ h h' => ?_
  · rintro (h | ⟨_, h⟩)
    · exact absurd (congrArg (fun z => z.1.1) h) Bool.false_ne_true
    · exact h
  · have key : ∀ y : (treeSig R.coarseSig occ).Y, (R.relay occ occ' hl y).Has z →
        z.1.2 = R.knows z.1.1 y.1.2 := by
      rintro y (rfl | ⟨_, rfl | ⟨_, h⟩⟩)
      · rfl
      · rfl
      · exact h.elim
    exact Subtype.ext (Prod.ext rfl (ht z.1.1 _ _ y.2 y'.2 ((key y h).symm.trans (key y' h'))))

/-- **The degrees of an entity and of its members in the two forms of a model with rounds.** On the
trees of the project, for every play of the entity there is the play in which its members do the
same.

* `[DecidableEq B]`, `[DecidableEq B']`, `[DecidableEq A]`, `[DecidableEq X]`, `[Field K]`,
  `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidablePred ε]`: equality in `B` can be decided;
  equality in `B'` can be decided; equality in `A` can be decided; equality in `X` can be decided;
  `K` is a field; `K` is linearly ordered; sums and products in `K` respect the order strictly; it
  can be decided whether `ε` holds
* `hp`: `R.Proper`
* `X`, `B`, `B'`, `A`, `K`: the states, what the entity sees and what a member knows, the options
  and the scalars (implicit)
* `R`: the rounds (implicit), `hp`: proper
* `π`, `π'`: the profiles for closed players; there are none
* `x₀`: the first state
* `ε`: the undesired histories of the fine form, a decidable set
* `q`: a play or another position in the tree of the entity

The result is a position in the tree of the members with the same history, on which the group of the
two members has the degree of the entity for variant 0; if each member knows what the entity sees,
also for variant 1; and if besides the tree of the entity is well formed, the entity has at most
their degree for variant 3. -/
theorem degrees [DecidableEq X] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {R : Rounds X B B' A K} (hp : R.Proper) (π : Profile R.coarseSig K)
    (π' : Profile R.fineSig K) (x₀ : X)
    (ε : Responsibility.Event (List (Move R.fineSig (X × Option A)))) [DecidablePred ε]
    (q : Path (treeView R.coarse (fun _ => true) π x₀)) :
    ∃ q' : Path (treeView R.fine (fun _ => true) π' (x₀, none)),
      q'.outcome? = q.outcome?.map (List.flatMap R.back) ∧
      (Responsibility.clbodm K).Rb _ (treeOwner R.coarseSig _) _ (fun h => ε (h.flatMap R.back))
          {()} q = (Responsibility.clbodm K).Rb _ (treeOwner R.fineSig _) _ ε Finset.univ q' ∧
      (R.Told (occLabels R.coarse (fun _ => true) x₀) →
        (Responsibility.lbods K).Rb _ (treeOwner R.coarseSig _) _ (fun h => ε (h.flatMap R.back))
            {()} q = (Responsibility.lbods K).Rb _ (treeOwner R.fineSig _) _ ε Finset.univ q' ∧
          ((treeView R.coarse (fun _ => true) π x₀).WF →
            (Responsibility.odquws (Responsibility.ownerInfos K)).Rb _ (treeOwner R.coarseSig _) _
                (fun h => ε (h.flatMap R.back)) {()} q ≤
              (Responsibility.odquws (Responsibility.ownerInfos K)).Rb _ (treeOwner R.fineSig _) _
                ε Finset.univ q')) := by
  rw [treeView_fine hp π π' x₀]
  have hf := ownersFit _ _ (labels_fine hp x₀)
  have hw := ways hp _ _ (labels_fine hp x₀)
  refine ⟨play _ _ hw q, ?_, degree_carried_clbodm hf _ ε hw q, fun ht => ?_⟩
  · unfold Path.outcome?
    rw [subtree_play]
    cases q.subtree <;> rfl
  · have hc := covers hp _ _ (labels_fine hp x₀) ht (treeView R.coarse (fun _ => true) π x₀)
    exact ⟨degree_carried_lbods hf _ ε hw hc q, fun hT => degree_carried_le hf _ ε hw hc hT q⟩

/-! ### An example -/

/-- one round: each member has two options, and the next state says whether they agree. It has no
parameters. The result is a model with rounds; the state `none` is the start, and nothing follows
after the others. -/
def agree : Rounds (Option Bool) Unit Unit Bool ℚ where
  sees _ := ()
  knows _ _ := ()
  menu _ _ := [false, true]
  ended x := x.isSome
  land _ a a' := FinDist.pure (some (a == a'))
  rank x := if x.isSome then 0 else 1

/-- the example has the properties that `degrees` asks for. It has no parameters.

The result: the rounds are proper, and the members know what the entity sees. -/
theorem agree_ok : agree.Proper ∧ agree.Told (occLabels agree.coarse (fun _ => true) none) :=
  ⟨⟨fun _ _ => le_rfl, fun _ _ => (by decide : [false, true].Nodup),
      fun _ _ _ => ⟨_, FinDist.charges_pure _⟩⟩,
    fun _ _ _ _ _ _ => rfl⟩

/-- undesired: the two choices differ. Its argument is a history of the fine form. The result is a
proposition. -/
def Differ : Responsibility.Event (List (Move agree.fineSig (Option Bool × Option Bool))) :=
  fun h => h.getLast?.map Move.dst = some (some false, none)

instance : DecidablePred Differ := fun h =>
  inferInstanceAs (Decidable (h.getLast?.map Move.dst = some (some false, none)))

/-- **Variant 3 in the example**, at all positions of the two trees in the order of `allPos`. It has
no parameters.

The result: the entity has the degree 0 before its move and where the choices agree, and 1 where
they differ; the two members have the degree 0 before the second move and 1 after it, on every
play. -/
theorem agree_odquws :
    ((allPos (treeView agree.coarse (fun _ => true) (fun _ _ => ⟨[]⟩) none)).map fun q =>
        (Responsibility.odquws (Responsibility.ownerInfos ℚ)).Rb _ (treeOwner agree.coarseSig _) _
          (fun h => Differ (h.flatMap agree.back)) {()} q) = [0, 0, 1, 1, 0] ∧
      ((allPos (treeView agree.fine (fun _ => true) (fun _ _ => ⟨[]⟩) (none, none))).map fun q =>
        (Responsibility.odquws (Responsibility.ownerInfos ℚ)).Rb _ (treeOwner agree.fineSig _) _
          Differ Finset.univ q) = [0, 0, 1, 1, 0, 1, 1] := by
  constructor <;> decide +kernel

end Rounds

end Entity

end SafeAgents
