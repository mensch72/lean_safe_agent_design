import Trial.Levels.EntityRelay
import Responsibility.Results.AddLabel

/-!
# Trial: A degree of responsibility as the sum of the risks that the group's acts take

Plan task 6.6, second round. Variant 3 of the measures of responsibility adds up, over the acts of
the group on a play, the risk that each act takes: the greatest loss, over all scenarios and all
nodes that the one who moves cannot tell apart, between the least likelihood of the undesired
outcomes that the group could still reach before the act and after it.

* `riskOf ag G ε T x`: this risk as a function of the act alone; `takes`: the loss in one scenario.
* **`degree_eq_sum`**: the degree on a play is the sum of the risks of the group's acts on it. So
  two plays with the same acts of the group have the same degree.
* `takes_le_riskOf`, `exists_takes`: no scenario shows more, and one shows as much.

The file `EntityRelayRisk.lean` compares a player with its members in these terms.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Technical
definitions: `least`, `takes`, `riskOf`, `Under`.
-/

namespace SafeAgents

open Responsibility (GTree Path Res Step like pmin pmax rmax lmax positionsWithLabel)

namespace Entity

/-! ### The risk of an act -/

section Risk

variable {S : Responsibility.Sig} {I O K : Type} [DecidableEq I] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] (ag : Responsibility.OwnerMap S I) (G : Responsibility.Group I)
  (ε : Responsibility.Event O) [DecidablePred ε]

/-- **The least likelihood of the undesired outcomes that the group can reach** in one scenario.

* `[DecidableEq I]`, `[Field K]`, `[LinearOrder K]`, `[DecidablePred ε]`: equality in `I` can be
  decided; `K` is a field; `K` is linearly ordered; it can be decided whether `ε` holds
* `r`: a resolution of the tree
* `S`, `I`, `O`, `K`: the labels, the players, the outcomes and the scalars (implicit)
* `ag`, `G`: the owners of the labels and the group
* `ε`: the undesired outcomes, a decidable set
* `τ`: the plans of the others
* `t`: the tree, `r`: a resolution of what is ambiguous there

The result is a scalar. -/
def least (τ : Responsibility.Profile S) (t : GTree S O K) (r : Res t) : K :=
  pmin fun σ => like ag G ε σ τ t r

/-- the risk that an act takes in one scenario, seen from the root of a tree.

* `[DecidableEq I]`, `[Field K]`, `[LinearOrder K]`, `[DecidablePred ε]`: equality in `I` can be
  decided; `K` is a field; `K` is linearly ordered; it can be decided whether `ε` holds
* `S`, `I`, `O`, `K`, `ag`, `G`, `ε`, `τ`, `t`, `r`: as in `least`
* `x`: the act, with the label of the move

The result is a scalar: how much the least likelihood rises if the group is held to the act. -/
def takes (τ : Responsibility.Profile S) (t : GTree S O K) (r : Res t) (x : Σ y : S.Y, S.Act y) :
    K :=
  (pmin fun σ => like ag G ε (Function.update σ x.1 x.2) τ t r) - least ag G ε τ t r

/-- **The risk of an act in variant 3**: the greatest one, over all scenarios and over all nodes
that carry its label. It is a function of the act alone.

* `[DecidableEq I]`, `[Field K]`, `[LinearOrder K]`, `[DecidablePred ε]`: equality in `I` can be
  decided; `K` is a field; `K` is linearly ordered; it can be decided whether `ε` holds
* `S`, `I`, `O`, `K`, `ag`, `G`, `ε`: as in `least`
* `T`: the whole tree
* `x`: the act, with the label of the move

The result is a scalar. -/
def riskOf (T : GTree S O K) (x : Σ y : S.Y, S.Act y) : K :=
  pmax fun τ => rmax T fun r =>
    lmax (fun q : Path T => takes ag G ε τ q.subtree (r.restrict q) x) (positionsWithLabel x.1 T)

/-- it is the library's risk at every node with this label.

* `[DecidableEq I]`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidablePred ε]`:
  equality in `I` can be decided; `K` is a field; `K` is linearly ordered; sums and products in `K`
  respect the order strictly; it can be decided whether `ε` holds
* `y`: a decision node (implicit)
* `hp`: `p.subtree.label? = some y`
* `S`, `I`, `O`, `K`, `ag`, `G`, `ε`: as in `least`
* `T`: the whole tree (implicit)
* `p`: a node, `y`: a label (implicit), `hp`: it is that of the node
* `a`: the act

The result is the equation. -/
theorem rhoDec_eq {T : GTree S O K} (p : Path T) {y : S.Y} (hp : p.subtree.label? = some y)
    (a : S.Act y) :
    Responsibility.rhoDec Responsibility.ownerInfo ag G ε T p y a = riskOf ag G ε T ⟨y, a⟩ := by
  refine Responsibility.pmax_congr fun τ => Responsibility.rmax_congr fun r => ?_
  have hcls : ∀ q, q ∈ (Responsibility.ownerInfo : Responsibility.InfoModel I S O K).cls T ag G p ↔
      q ∈ positionsWithLabel y T := fun q =>
    (Responsibility.ownerInfo_mem_cls ag G hp q).trans
      (Responsibility.mem_positionsWithLabel y q).symm
  refine le_antisymm (Responsibility.cmax_le _ _ _ fun q hq => ?_)
    (Responsibility.lmax_le _ (List.ne_nil_of_mem
      ((Responsibility.mem_positionsWithLabel y p).2 hp)) fun q hq => ?_)
  · exact Responsibility.le_lmax
      (fun q : Path T => takes ag G ε τ q.subtree (r.restrict q) ⟨y, a⟩) ((hcls q).1 hq)
  · exact Responsibility.le_cmax _ ag G p (fun q : Path T =>
      takes ag G ε τ q.subtree (r.restrict q) ⟨y, a⟩) ((hcls q).2 hq)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- a sum over the group's moves on a play whose terms read the act only.

* `[DecidableEq I]`, `[Field K]`: equality in `I` can be decided; `K` is a field
* `t`: the tree (implicit)
* `p`: a path in the tree
* `S`, `I`, `O`, `K`, `ag`, `G`: as in `least`
* `f`: the term of an act
* the unnamed arguments: a tree (implicit) and a position

The result is the equation of the sum over the nodes on the way and the sum over the list of
acts. -/
theorem sum_prefixes (f : (Σ y : S.Y, S.Act y) → K) : ∀ {t : GTree S O K} (p : Path t),
    (p.prefixes.map fun x => if x.1.subtree.isGdec ag G then x.2.actAt.elim 0 f else 0).sum =
      ((p.gHist ag G).map f).sum
  | .outcome _, .here => rfl
  | .decision _ _, .here => rfl
  | .ambiguity _ _, .here => rfl
  | .chance _ _ _, .here => rfl
  | .decision y t, .cons (.dec a) p => by
      have e := sum_prefixes f p
      simp only [Path.prefixes, List.map_cons, List.map_map, List.sum_cons, Path.gHist,
        List.map_append, List.sum_append]
      refine congrArg₂ (· + ·) ?_ e
      by_cases h : ag y ∈ G
      · simp [GTree.isGdec, Step.actAt, h]
      · simp [GTree.isGdec, h]
  | .ambiguity ι t, .cons (.amb i) p => by
      have e := sum_prefixes f p
      simp only [Path.prefixes, List.map_cons, List.map_map, List.sum_cons]
      refine (congrArg₂ (· + ·) ?_ e).trans (zero_add _)
      simp [GTree.isGdec]
  | .chance ι _ t, .cons (.chn i) p => by
      have e := sum_prefixes f p
      simp only [Path.prefixes, List.map_cons, List.map_map, List.sum_cons]
      refine (congrArg₂ (· + ·) ?_ e).trans (zero_add _)
      simp [GTree.isGdec]

/-- **The degree of variant 3 is the sum of the risks of the group's acts.**

* `[DecidableEq I]`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidablePred ε]`:
  equality in `I` can be decided; `K` is a field; `K` is linearly ordered; sums and products in `K`
  respect the order strictly; it can be decided whether `ε` holds
* `p`: a path in the tree
* `S`, `I`, `O`, `K`, `ag`, `G`, `ε`: as in `least`
* `T`: the tree (implicit), `p`: a position of it

The result is the equation for the backward degree. -/
theorem degree_eq_sum {T : GTree S O K} (p : Path T) :
    (Responsibility.odquws (Responsibility.ownerInfos K)).Rb S ag T ε G p =
      ((p.gHist ag G).map (riskOf ag G ε T)).sum := by
  rw [← sum_prefixes]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  refine congrArg (fun k : K => if x.1.subtree.isGdec ag G then k else 0) ?_
  show Responsibility.rho Responsibility.ownerInfo ag G ε T x.1 x.2 = _
  unfold Responsibility.rho
  split
  · rename_i y a h
    rw [rhoDec_eq ag G ε x.1 (Step.label_of_actAt x.2 h) a, h]
    rfl
  · rename_i h
    rw [h]
    rfl

/-! ### Parts of a tree -/

/-- the first tree is a part of the second: what follows some position of it.

* `S`, `O`, `K`: the labels, the outcomes and the scalars (implicit)
* `s`, `T`: the two trees

The result is a proposition. -/
def Under {S : Responsibility.Sig} {O K : Type} (s T : GTree S O K) : Prop :=
  ∃ q : Path T, q.subtree = s

omit [DecidableEq I] [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- a part of a part is a part.

* `T`: the tree (implicit)
* `q`: a path in the tree
* `S`, `O`, `K`: the labels, the outcomes and the scalars (implicit)
* `s`: a tree (implicit)
* the unnamed arguments: a tree (implicit), a position of it, and that `s` is a part of what
  follows

The result is that `s` is a part of the tree. -/
theorem under_of_path {s : GTree S O K} : ∀ {T : GTree S O K} (q : Path T), Under s q.subtree →
    Under s T
  | _, .here, h => h
  | _, .cons st q, h =>
      let ⟨p, hp⟩ := under_of_path q h
      ⟨.cons st p, hp⟩

omit [DecidableEq I] [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- a part of a part is a part.

* `S`, `O`, `K`: the labels, the outcomes and the scalars (implicit)
* `s`, `t`, `T`: the trees (implicit)
* `h`, `h'`: each is a part of the next

The result is that the first is a part of the last. -/
theorem Under.trans {s t T : GTree S O K} (h : Under s t) (h' : Under t T) : Under s T := by
  obtain ⟨q, rfl⟩ := h'
  exact under_of_path q h

omit [DecidableEq I] [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- a label that occurs in a part occurs in the whole.

* `T`: the tree (implicit)
* `p`: a path in the tree
* `q`: a path in the rest of the tree
* `S`, `O`, `K`: the labels, the outcomes and the scalars (implicit)
* `y`: the label (implicit)
* the unnamed arguments: a tree (implicit), a position of it, a position in what follows, and that
  the label is found there

The result is the occurrence. -/
theorem under_occ {y : S.Y} : ∀ {T : GTree S O K} (p : Path T) (q : Path p.subtree),
    q.subtree.label? = some y → Responsibility.Occ y T
  | _, .here, q, h => ⟨q, h⟩
  | _, .cons st p, q, h =>
      let ⟨q', h'⟩ := under_occ p q h
      ⟨.cons st q', h'⟩

omit [DecidableEq I] [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
/-- a label that occurs in a part occurs in the whole.

* `h`, `hy`: `Entity.Under s T`; `Responsibility.Occ y s`
* `S`, `O`, `K`: the labels, the outcomes and the scalars (implicit)
* `s`, `T`: the part and the whole tree (implicit), with `h`: it is a part
* `y`: the label (implicit), `hy`: it occurs in the part

The result is the occurrence. -/
theorem Under.occ {s T : GTree S O K} (h : Under s T) {y : S.Y} (hy : Responsibility.Occ y s) :
    Responsibility.Occ y T := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨q, hq⟩ := hy
  exact under_occ p q hq

/-- the risk in a scenario reads the plans of the others where they matter.

* `[DecidableEq I]`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidablePred ε]`:
  equality in `I` can be decided; `K` is a field; `K` is linearly ordered; sums and products in `K`
  respect the order strictly; it can be decided whether `ε` holds
* `x`: an element of `(y : S.Y) × S.Act y`
* `h`: `∀ (y : S.Y), Responsibility.Occ y s → τ y = τ' y`
* `S`, `I`, `O`, `K`, `ag`, `G`, `ε`: as in `least`
* `τ`, `τ'`: the plans of the others (implicit)
* `s`: the tree (implicit), `h`: the plans agree at every label that occurs there
* `r`: a resolution, `x`: the act

The result is the equation. -/
theorem takes_congr {τ τ' : Responsibility.Profile S} {s : GTree S O K}
    (h : ∀ y, Responsibility.Occ y s → τ y = τ' y) (r : Res s) (x : Σ y : S.Y, S.Act y) :
    takes ag G ε τ s r x = takes ag G ε τ' s r x :=
  congrArg₂ (· - ·)
    (Responsibility.pmin_congr fun _ =>
      Responsibility.like_congr_labels ag G ε s (fun y hy => ⟨rfl, h y hy⟩) r)
    (Responsibility.pmin_congr fun _ =>
      Responsibility.like_congr_labels ag G ε s (fun y hy => ⟨rfl, h y hy⟩) r)

/-- no scenario and no node shows more than the risk of the act.

* `[DecidableEq I]`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidablePred ε]`:
  equality in `I` can be decided; `K` is a field; `K` is linearly ordered; sums and products in `K`
  respect the order strictly; it can be decided whether `ε` holds
* `h`, `hl`: `Entity.Under s T`; `s.label? = some x.fst`
* `S`, `I`, `O`, `K`, `ag`, `G`, `ε`: as in `least`
* `s`, `T`: a tree and the whole tree (implicit), `h`: the first is a part of the second
* `x`: the act (implicit), `hl`: the part begins with a move of its label
* `τ`, `r`: the scenario

The result is the inequality. -/
theorem takes_le_riskOf {s T : GTree S O K} (h : Under s T) {x : Σ y : S.Y, S.Act y}
    (hl : s.label? = some x.1) (τ : Responsibility.Profile S) (r : Res s) :
    takes ag G ε τ s r x ≤ riskOf ag G ε T x := by
  obtain ⟨q, rfl⟩ := h
  calc takes ag G ε τ q.subtree r x
      = takes ag G ε τ q.subtree (((Res.default T).extend q r).restrict q) x := by
        rw [Res.restrict_extend]
    _ ≤ lmax (fun q' : Path T => takes ag G ε τ q'.subtree
          (((Res.default T).extend q r).restrict q') x) (positionsWithLabel x.1 T) :=
        Responsibility.le_lmax (fun q' : Path T => takes ag G ε τ q'.subtree
          (((Res.default T).extend q r).restrict q') x)
          ((Responsibility.mem_positionsWithLabel _ q).2 hl)
    _ ≤ rmax T fun r => lmax (fun q' : Path T => takes ag G ε τ q'.subtree (r.restrict q') x)
          (positionsWithLabel x.1 T) :=
        Responsibility.le_rmax (fun r => lmax (fun q' : Path T =>
          takes ag G ε τ q'.subtree (r.restrict q') x) (positionsWithLabel x.1 T))
          ((Res.default T).extend q r)
    _ ≤ riskOf ag G ε T x :=
        Responsibility.le_pmax (fun τ => rmax T fun r => lmax (fun q' : Path T =>
          takes ag G ε τ q'.subtree (r.restrict q') x) (positionsWithLabel x.1 T)) τ

/-- some scenario at some node shows the risk of the act.

* `[DecidableEq I]`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidablePred ε]`:
  equality in `I` can be decided; `K` is a field; `K` is linearly ordered; sums and products in `K`
  respect the order strictly; it can be decided whether `ε` holds
* `hx`: `Responsibility.Occ x.fst T`
* `S`, `I`, `O`, `K`, `ag`, `G`, `ε`: as in `least`
* `T`: the whole tree (implicit)
* `x`: the act (implicit), `hx`: its label occurs

The result is such a part of the tree, with the plans of the others and the resolution. -/
theorem exists_takes {T : GTree S O K} {x : Σ y : S.Y, S.Act y} (hx : Responsibility.Occ x.1 T) :
    ∃ s, Under s T ∧ s.label? = some x.1 ∧ ∃ (τ : Responsibility.Profile S) (r : Res s),
      riskOf ag G ε T x = takes ag G ε τ s r x := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨τ, hτ⟩ := Responsibility.exists_pmax_eq fun τ => rmax T fun r => lmax (fun q : Path T =>
    takes ag G ε τ q.subtree (r.restrict q) x) (positionsWithLabel x.1 T)
  obtain ⟨r, hr⟩ := Responsibility.exists_rmax_eq (T := T) fun r => lmax (fun q : Path T =>
    takes ag G ε τ q.subtree (r.restrict q) x) (positionsWithLabel x.1 T)
  obtain ⟨q, hq, he⟩ := Responsibility.exists_lmax_eq (fun q : Path T =>
    takes ag G ε τ q.subtree (r.restrict q) x)
    (List.ne_nil_of_mem ((Responsibility.mem_positionsWithLabel x.1 p).2 hp))
  exact ⟨q.subtree, ⟨q, rfl⟩, (Responsibility.mem_positionsWithLabel _ _).1 hq, τ, r.restrict q,
    hτ.trans (hr.trans he)⟩

/-- a member's act raises the least likelihood by at most its risk in the scenario, and by exactly
this if its label does not come again.

* `[DecidableEq I]`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidablePred ε]`:
  equality in `I` can be decided; `K` is a field; `K` is linearly ordered; sums and products in `K`
  respect the order strictly; it can be decided whether `ε` holds
* `hz`: `ag z ∈ G`
* `S`, `I`, `O`, `K`, `ag`, `G`, `ε`, `τ`: as in `least`
* `z`: the label (implicit), `hz`: it is the group's
* `v`, `r`: what follows each act, and a resolution
* `a`: the act

The result is the pair of the inequality and the equation. -/
theorem least_sub_le_takes {z : S.Y} (hz : ag z ∈ G) (τ : Responsibility.Profile S)
    (v : S.Act z → GTree S O K) (r : Res (GTree.decision z v)) (a : S.Act z) :
    least ag G ε τ (v a) (r a) - least ag G ε τ (.decision z v) r ≤
        takes ag G ε τ (.decision z v) r ⟨z, a⟩ ∧
      (¬ Responsibility.Occ z (v a) → least ag G ε τ (v a) (r a) -
        least ag G ε τ (.decision z v) r = takes ag G ε τ (.decision z v) r ⟨z, a⟩) := by
  have e : ∀ σ, like ag G ε (Function.update σ z a) τ (.decision z v) r =
      like ag G ε (Function.update σ z a) τ (v a) (r a) := fun σ => by
    simp only [like]
    rw [ite_eq_left hz, Function.update_self]
  refine ⟨sub_le_sub_right (Responsibility.le_pmin fun σ =>
    (Responsibility.pmin_le _ (Function.update σ z a)).trans_eq (e σ).symm) _, fun ho => ?_⟩
  refine congrArg (· - _) (Responsibility.pmin_congr fun σ => ?_)
  refine (Responsibility.like_congr_labels ag G ε (v a) (fun y hy => ⟨?_, rfl⟩) (r a)).trans
    (e σ).symm
  exact (Function.update_of_ne (fun h : y = z => ho (h ▸ hy)) _ _).symm

end Risk

end Entity

end SafeAgents
