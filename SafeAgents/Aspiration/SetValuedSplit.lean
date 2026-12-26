import SafeAgents.Aspiration.SetValued

/-!
# The splits of an aspiration exist (plan task 9.2)

Proofs of four statements of `SafeAgents/Aspiration/SetValued.lean` (statements unchanged).

* **Merging.**  `exists_expect_eq_of_mem_setSum`: a point of a weighted Minkowski sum of convex
  sets with non-negative weights is the expectation of one point per charged entry (the points of
  the entries that list the same point are merged by convexity); `setSum_singleton`.
* **The paper's form of (6).**  `convexHull_subset_mix_of_any` needs no hypothesis on the sets: a
  weighted list may list an action several times.  `convexHull_subset_mix` is the stated form.
* **The splits.**  `SetSpec.exists_drawSplit`, `exists_actSplit`, `exists_landSplit`: singleton
  aspirations suffice at each of the three stages.
-/

namespace SafeAgents

namespace Aspiration

open Pointwise EventGameForm

variable {S : GameSig} {X K D V : Type}

/-! ### Merging the entries of one point -/

section Merge

variable {α ι : Type} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]

omit [LinearOrder K] in
/-- auxiliary: a weighted Minkowski sum of singletons over a list is a singleton.

* `K`, `V`, `α`: the weights, the vector space and the points
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `l`: the list of weighted points
* `f`: the point of the set at each point

The result is `∑ w • {f a} = {∑ w • f a}` over `l`. -/
theorem list_sum_singleton (l : List (α × K)) (f : α → V) :
    (l.map fun p => p.2 • ({f p.1} : Set V)).sum = {(l.map fun p => p.2 • f p.1).sum} := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact Set.singleton_zero.symm
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons, ih, Set.smul_set_singleton, Set.singleton_add_singleton,
      List.map_cons, List.sum_cons]

/-- the weighted Minkowski sum of singletons is the singleton of the expectation.

* `K`, `V`, `α`: the weights, the vector space and the points
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `d`: the weighted list
* `f`: the point at each point of the list

The result is `d.setSum (fun a => {f a}) = {d.expect f}`. -/
theorem setSum_singleton (d : FinDist K α) (f : α → V) :
    d.setSum (fun a => ({f a} : Set V)) = {d.expect f} := by
  unfold FinDist.setSum FinDist.expect
  rw [sum_filter_ne_zero]
  exact list_sum_singleton _ f

/-- auxiliary: the total weight in `l` of the entries that list the point `a`.

* `K`, `α`: the weights and the points
* `[Field K]`: the arithmetic of the weights
* `[DecidableEq α]`: equality of points is decided
* `l`: the list of weighted points
* `a`: the point

The result is `∑ w` over the entries `(a, w)` of `l`. -/
def listWeightAt [DecidableEq α] (l : List (α × K)) (a : α) : K :=
  ((l.filter fun q => q.1 = a).map Prod.snd).sum

omit [LinearOrder K] in
/-- auxiliary: changing the point at `a` changes a weighted sum by the total weight of `a` times
the difference.

* `K`, `V`, `α`: the weights, the vector space and the points
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `[DecidableEq α]`: equality of points is decided
* `l`: the list of weighted points
* `f`: the point at each point of the list
* `a`: the point whose value is changed
* `c`: the new value at `a`

The result is `∑ w • (f[a ↦ c]) a' = ∑ w • f a' + listWeightAt l a • (c - f a)` over `l`. -/
theorem list_sum_update [DecidableEq α] (l : List (α × K)) (f : α → V) (a : α) (c : V) :
    (l.map fun q => q.2 • Function.update f a c q.1).sum
      = (l.map fun q => q.2 • f q.1).sum + listWeightAt l a • (c - f a) := by
  induction l with
  | nil => simp [listWeightAt]
  | cons q l ih =>
    by_cases hq : q.1 = a
    · have hw : listWeightAt (q :: l) a = q.2 + listWeightAt l a := by simp [listWeightAt, hq]
      simp only [List.map_cons, List.sum_cons, ih, hw, hq, Function.update_self]
      module
    · have hw : listWeightAt (q :: l) a = listWeightAt l a := by simp [listWeightAt, hq]
      simp only [List.map_cons, List.sum_cons, ih, hw, Function.update_of_ne hq]
      module

/-- auxiliary: the total weight of a point is `≥ 0` for non-negative weights.

* `K`, `α`: the weights and the points
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the weights
* `[DecidableEq α]`: equality of points is decided
* `l`: the list of weighted points
* `h0`: the hypothesis that every weight of `l` is `≥ 0`
* `a`: the point

The result is `0 ≤ listWeightAt l a`. -/
theorem listWeightAt_nonneg [IsStrictOrderedRing K] [DecidableEq α] (l : List (α × K))
    (h0 : ∀ p ∈ l, 0 ≤ p.2) (a : α) : 0 ≤ listWeightAt l a := by
  apply List.sum_nonneg
  intro w hw
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hw
  exact h0 q (List.mem_filter.1 hq).1

/-- auxiliary: a point of total weight `≠ 0` is listed with a weight `≠ 0`.

* `[LinearOrder K]`: `K` is linearly ordered
* `K`, `α`: the weights and the points
* `[Field K]`: the arithmetic of the weights
* `[DecidableEq α]`: equality of points is decided
* `l`: the list of weighted points
* `a`: the point
* `h`: the hypothesis `listWeightAt l a ≠ 0`

The result is an entry `q` of `l` with `q.1 = a` and `q.2 ≠ 0`. -/
theorem exists_of_listWeightAt_ne_zero [DecidableEq α] (l : List (α × K)) (a : α)
    (h : listWeightAt l a ≠ 0) : ∃ q ∈ l, q.1 = a ∧ q.2 ≠ 0 := by
  by_contra hno
  apply h
  apply List.sum_eq_zero
  intro w hw
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hw
  obtain ⟨hq1, hq2⟩ := List.mem_filter.1 hq
  by_contra hne
  exact hno ⟨q, hq1, by simpa using hq2, hne⟩

/-- auxiliary, the merging step on lists: a point of a weighted Minkowski sum of convex sets with
non-negative weights is a weighted sum of one point per listed point.

* `l`: the list of weighted points
* `K`, `V`, `α`: the weights, the vector space and the points
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the vector space of the values
* `F`: the set at each point

With the unnamed hypotheses that every weight of the list `l` is `≥ 0`, that `F a` is convex at
every entry of weight `≠ 0`, and that `u` lies in `∑ w • F a` over the entries of weight `≠ 0`, the
result is a function `f` with `f a ∈ F a` at every entry of weight `≠ 0` and `∑ w • f a = u`. -/
theorem list_merge [IsStrictOrderedRing K] (F : α → Set V) :
    ∀ l : List (α × K), (∀ p ∈ l, 0 ≤ p.2) → (∀ p ∈ l, p.2 ≠ 0 → Convex K (F p.1)) →
      ∀ u ∈ ((l.filter fun p => p.2 ≠ 0).map fun p => p.2 • F p.1).sum,
        ∃ f : α → V, (∀ p ∈ l, p.2 ≠ 0 → f p.1 ∈ F p.1) ∧ (l.map fun p => p.2 • f p.1).sum = u
  | [], _, _, u, hu => by
    refine ⟨fun _ => 0, by simp, ?_⟩
    simpa using hu.symm
  | p :: l, h0, hC, u, hu => by
    classical
    have h0l : ∀ q ∈ l, 0 ≤ q.2 := fun q hq => h0 q (by simp [hq])
    have hCl : ∀ q ∈ l, q.2 ≠ 0 → Convex K (F q.1) := fun q hq => hC q (by simp [hq])
    by_cases hp : p.2 = 0
    · have hu' : u ∈ ((l.filter fun p => p.2 ≠ 0).map fun p => p.2 • F p.1).sum := by
        simpa [hp] using hu
      obtain ⟨f, hf, hsum⟩ := list_merge F l h0l hCl u hu'
      refine ⟨f, ?_, by simp [hp, hsum]⟩
      intro q hq hq0
      rcases List.mem_cons.1 hq with rfl | hq
      · exact absurd hp hq0
      · exact hf q hq hq0
    · have hu' : u ∈ p.2 • F p.1 + ((l.filter fun p => p.2 ≠ 0).map fun p => p.2 • F p.1).sum := by
        simpa [hp] using hu
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1 hu'
      obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.1 ha
      obtain ⟨f', hf', hsum⟩ := list_merge F l h0l hCl b hb
      have hp0 : 0 ≤ p.2 := h0 p (by simp)
      have hW : 0 ≤ listWeightAt l p.1 := listWeightAt_nonneg l h0l p.1
      have hs : 0 < p.2 + listWeightAt l p.1 :=
        add_pos_of_pos_of_nonneg (lt_of_le_of_ne hp0 (Ne.symm hp)) hW
      have hconv : Convex K (F p.1) := hC p (by simp) hp
      set c : V := (p.2 + listWeightAt l p.1)⁻¹ • (p.2 • v + listWeightAt l p.1 • f' p.1) with hc
      have hcs : (p.2 + listWeightAt l p.1) • c = p.2 • v + listWeightAt l p.1 • f' p.1 := by
        rw [hc, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
      have hcF : c ∈ F p.1 := by
        by_cases hW0 : listWeightAt l p.1 = 0
        · rw [hc, hW0, add_zero, zero_smul, add_zero, smul_smul, inv_mul_cancel₀ hp, one_smul]
          exact hv
        · obtain ⟨q, hq, hq1, hq2⟩ := exists_of_listWeightAt_ne_zero l p.1 hW0
          have hfq : f' p.1 ∈ F p.1 := by
            have := hf' q hq hq2
            rwa [hq1] at this
          have := hconv hv hfq (div_nonneg hp0 hs.le) (div_nonneg hW hs.le)
            (by rw [← add_div, div_self hs.ne'])
          rw [hc, smul_add, smul_smul, smul_smul, inv_mul_eq_div, inv_mul_eq_div]
          exact this
      refine ⟨Function.update f' p.1 c, ?_, ?_⟩
      · intro q hq hq0
        by_cases hq1 : q.1 = p.1
        · rw [hq1, Function.update_self]
          exact hcF
        · rw [Function.update_of_ne hq1]
          rcases List.mem_cons.1 hq with rfl | hq
          · exact absurd rfl hq1
          · exact hf' q hq hq0
      · simp only [List.map_cons, List.sum_cons, Function.update_self]
        rw [list_sum_update, hsum]
        have : p.2 • c + (b + listWeightAt l p.1 • (c - f' p.1))
            = (p.2 + listWeightAt l p.1) • c - listWeightAt l p.1 • f' p.1 + b := by module
        rw [this, hcs]
        abel

/-- **merging**: a point of a weighted Minkowski sum of convex sets with non-negative weights is
the expectation of one point per charged point.  A point listed several times contributes one
term per entry to the Minkowski sum; convexity merges the points of these terms.

* `K`, `V`, `α`: the weights, the vector space and the points
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the vector space of the values
* `d`: the weighted list
* `hd`: the hypothesis that the weights of `d` are `≥ 0`
* `F`: the set at each point
* `hF`: the hypothesis that `F a` is convex at every charged point
* `u`: the point of the sum
* `hu`: the hypothesis `u ∈ d.setSum F`

The result is a function `f` with `f a ∈ F a` at every charged point and `d.expect f = u`. -/
theorem exists_expect_eq_of_mem_setSum [IsStrictOrderedRing K] (d : FinDist K α) (hd : d.NonNeg)
    (F : α → Set V) (hF : ∀ a, d.Charges a → Convex K (F a)) {u : V} (hu : u ∈ d.setSum F) :
    ∃ f : α → V, (∀ a, d.Charges a → f a ∈ F a) ∧ d.expect f = u := by
  obtain ⟨f, hf, hsum⟩ := list_merge F d.entries hd (fun p hp hp0 => hF p.1 ⟨p.2, hp, hp0⟩) u hu
  exact ⟨f, fun a ⟨w, hw, hw0⟩ => hf (a, w) hw hw0, hsum⟩

/-- the weighted Minkowski sum of an image law is the sum of the composed sets.

* `K`, `V`, `α`, `ι`: the weights, the vector space, the points and the indices
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `d`: the weighted list on the indices
* `g`: the map from indices to points
* `Q`: the set at each point

The result is `(d.map g).setSum Q = d.setSum (fun i => Q (g i))`. -/
theorem setSum_map (d : FinDist K ι) (g : ι → α) (Q : α → Set V) :
    (d.map g).setSum Q = d.setSum fun i => Q (g i) := by
  simp [FinDist.setSum, FinDist.map, List.filter_map, Function.comp_def]

end Merge

/-! ### The hull of the union lies in the paper's form -/

section Mix

variable [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]

/-- the hull of the union over the menu lies in the paper's form, for any sets: a convex
combination of points of the sets is a law that lists the action of each point with its weight (an
action may be listed several times, so nothing is merged).

* `S`, `K`, `V`: the signature, the scalars and the vectors, as in `mix`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the vector space of the values
* `menu`: the menu of actions
* `Q`: the set at each action

The result is `convexHull K (⋃ a ∈ menu, Q a) ⊆ mix menu Q`. -/
theorem convexHull_subset_mix_of_any [IsStrictOrderedRing K] (menu : List S.A) (Q : S.A → Set V) :
    convexHull K (⋃ a ∈ menu, Q a) ⊆ mix (K := K) menu Q := by
  intro u hu
  rw [convexHull_eq] at hu
  obtain ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩ := hu
  have hex : ∀ i ∈ t, ∃ a, a ∈ menu ∧ z i ∈ Q a := fun i hi => by
    obtain ⟨a, ha, hza⟩ := Set.mem_iUnion₂.1 (hz i hi)
    exact ⟨a, ha, hza⟩
  have hne : t.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hw1
    exact zero_ne_one hw1
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨a₀, -, -⟩ := hex i₀ hi₀
  classical
  have hex' : ∀ i, ∃ a, i ∈ t → a ∈ menu ∧ z i ∈ Q a := fun i => by
    by_cases hi : i ∈ t
    · obtain ⟨a, ha⟩ := hex i hi
      exact ⟨a, fun _ => ha⟩
    · exact ⟨a₀, fun h => absurd h hi⟩
  choose g hg using hex'
  let d : FinDist K ι := ⟨t.toList.map fun i => (i, w i)⟩
  have hch : ∀ i, d.Charges i → i ∈ t := fun i ⟨w', hw', _⟩ => by
    obtain ⟨j, hj, hji⟩ := List.mem_map.1 hw'
    rw [← (Prod.mk.inj hji).1]
    exact Finset.mem_toList.1 hj
  have hprob : (d.map g).IsProb := by
    constructor
    · intro p hp
      simp only [FinDist.map, d, List.map_map, List.mem_map, Finset.mem_toList] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      exact hw0 i hi
    · simp only [FinDist.mass, FinDist.map, d, List.map_map]
      rw [← hw1, ← Finset.sum_map_toList]
      rfl
  have hmenu : ∀ a, (d.map g).Charges a → a ∈ menu := fun a ⟨w', hw', _⟩ => by
    simp only [FinDist.map, d, List.map_map, List.mem_map, Finset.mem_toList] at hw'
    obtain ⟨i, hi, hia⟩ := hw'
    rw [← (Prod.mk.inj hia).1]
    exact (hg i hi).1
  simp only [mix, Set.mem_iUnion]
  refine ⟨d.map g, ⟨hprob, hmenu⟩, ?_⟩
  rw [setSum_map, Finset.centerMass_eq_of_sum_1 _ _ hw1]
  have hexp : ∑ i ∈ t, w i • z i = d.expect z := by
    simp only [FinDist.expect, d, List.map_map]
    rw [← Finset.sum_map_toList]
    rfl
  rw [hexp]
  exact expect_mem_setSum d z _ fun i hi => (hg i (hch i hi)).2

set_option linter.unusedVariables false in
/-- the converse for convex non-empty sets: a convex combination of points of the sets is a law on
the menu with one point per action, after merging the points that belong to the same action
(task 9.2).  The hypothesis `hQ` is not used: see `convexHull_subset_mix_of_any`.

* `S`, `K`, `V`: the signature, the scalars and the vectors, as in `mix`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the vector space of the values
* `menu`: the menu of actions
* `Q`: the set at each action
* `hQ`: the hypothesis that `Q a` is convex and not empty for every `a` of the menu

The result is `convexHull K (⋃ a ∈ menu, Q a) ⊆ mix menu Q`. -/
theorem convexHull_subset_mix [IsStrictOrderedRing K] (menu : List S.A) (Q : S.A → Set V)
    (hQ : ∀ a ∈ menu, Convex K (Q a) ∧ (Q a).Nonempty) :
    convexHull K (⋃ a ∈ menu, Q a) ⊆ mix (K := K) menu Q :=
  convexHull_subset_mix_of_any menu Q

end Mix

/-! ### The three splits -/

namespace SetSpec

variable [Field K] [LinearOrder K] [AddCommGroup V] [Module K V] {G : EventGameForm S X K D}
  (P : SetSpec G V)

/-- a draw split exists for every non-empty aspiration inside the set of a state that is not
terminal (singletons suffice; merging two listed entries of one draw needs convexity).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: the hypothesis that `G` is well formed
* `F`: the family
* `hF`: the hypothesis that `F` is self-supporting for `P`
* `hconv`: the hypothesis that the sets of `F` at pending moves are convex
* `x`: the state
* `ht`: the hypothesis that `x` is not terminal
* `ℰ`: the aspiration
* `hℰ`: the hypothesis `ℰ ⊆ F.st x`
* `hne`: the hypothesis that `ℰ` is not empty

The result is aspirations `ℰ'` with `DrawSplit F x ℰ ℰ'`. -/
theorem exists_drawSplit [IsStrictOrderedRing K] [WaitWF D] (hG : G.WF) {F : Family G V}
    (hF : P.SelfSupporting F) (hconv : ∀ x e y, Convex K (F.pend x e y)) (x : X)
    (ht : G.isTerminal x = false) (ℰ : Set V) (hℰ : ℰ ⊆ F.st x) (hne : ℰ.Nonempty) :
    ∃ ℰ', DrawSplit F x ℰ ℰ' := by
  obtain ⟨u, hu⟩ := hne
  have hu' : u ∈ (G.pre x).setSum fun p => F.pend x p.1 p.2 := by
    have := hF.st x (hℰ hu)
    simpa [stages, ht] using this
  obtain ⟨f, hf, hsum⟩ := exists_expect_eq_of_mem_setSum (G.pre x) (hG.pre_nonneg x) _
    (fun p _ => hconv x p.1 p.2) hu'
  refine ⟨fun e y => {f (e, y)}, fun p hp => ⟨?_, Set.singleton_nonempty _⟩, ?_⟩
  · exact Set.singleton_subset_iff.2 (hf p hp)
  · rw [setSum_singleton (G.pre x) f, hsum]
    exact Set.singleton_subset_iff.2 hu

/-- a split of the move exists for every non-empty aspiration inside the set of a pending move
(at a free mover's move the points of one action are merged by convexity).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: the hypothesis that `G` is well formed
* `hσ`: the hypothesis that `P.σ` is a policy at the draws
* `F`: the family
* `hF`: the hypothesis that `F` is self-supporting for `P`
* `hconv`: the hypothesis that the sets of `F` at actions are convex
* `x`: the source state
* `p`: the draw
* `hp`: the hypothesis that the draw law at `x` charges `p`
* `ℰ`: the aspiration of the pending move
* `hℰ`: the hypothesis `ℰ ⊆ F.pend x p.1 p.2`
* `hne`: the hypothesis that `ℰ` is not empty

The result is a law `q` and aspirations `ℰ'` with `P.ActSplit F x p.1 p.2 ℰ q ℰ'`. -/
theorem exists_actSplit [IsStrictOrderedRing K] [WaitWF D] (hG : G.WF) (hσ : P.σ.IsPolicyAtDraws G)
    {F : Family G V} (hF : P.SelfSupporting F) (hconv : ∀ x e y a, Convex K (F.act x e y a))
    (x : X) (p : S.E × X) (hp : (G.pre x).Charges p) (ℰ : Set V) (hℰ : ℰ ⊆ F.pend x p.1 p.2)
    (hne : ℰ.Nonempty) : ∃ q ℰ', P.ActSplit F x p.1 p.2 ℰ q ℰ' := by
  obtain ⟨u, hu⟩ := hne
  have hu' := hF.pend x p hp (hℰ hu)
  have key : ∀ q : FinDist K S.A, q.NonNeg → u ∈ q.setSum (F.act x p.1 p.2) →
      ∃ ℰ' : S.A → Set V, (∀ a, q.Charges a → ℰ' a ⊆ F.act x p.1 p.2 a ∧ (ℰ' a).Nonempty) ∧
        q.setSum ℰ' ⊆ ℰ := by
    intro q hq huq
    obtain ⟨f, hf, hsum⟩ := exists_expect_eq_of_mem_setSum q hq _
      (fun a _ => hconv x p.1 p.2 a) huq
    refine ⟨fun a => {f a}, fun a ha => ⟨Set.singleton_subset_iff.2 (hf a ha),
      Set.singleton_nonempty _⟩, ?_⟩
    rw [setSum_singleton q f, hsum]
    exact Set.singleton_subset_iff.2 hu
  by_cases hfree : P.free (S.owner p.1) = true
  · have hu2 : u ∈ convexHull K (⋃ a ∈ G.menuAt p.1 p.2, F.act x p.1 p.2 a) := by
      simpa [stages, hfree] using hu'
    have hu3 := convexHull_subset_mix_of_any (K := K) _ _ hu2
    simp only [mix, Set.mem_iUnion] at hu3
    obtain ⟨q, ⟨hq, hqm⟩, huq⟩ := hu3
    obtain ⟨ℰ', h1, h2⟩ := key q hq.1 huq
    exact ⟨q, ℰ', fun _ => ⟨hq, hqm⟩, fun h => (by rw [hfree] at h; cases h), h1, h2⟩
  · have hfree' : P.free (S.owner p.1) = false := by simpa using hfree
    have hu2 : u ∈ (P.σ p.1 p.2).setSum (F.act x p.1 p.2) := by
      simpa [stages, hfree'] using hu'
    obtain ⟨ℰ', h1, h2⟩ := key _ (hσ.prob x p hp (hG.menu_ok x p hp).1).1 hu2
    exact ⟨P.σ p.1 p.2, ℰ', fun h => absurd h hfree, fun _ => rfl, h1, h2⟩

/-- a landing split exists for every non-empty aspiration inside the set of a state–action pair
(the points of the landing states listed several times are merged by convexity).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: the hypothesis that `G` is well formed
* `F`: the family
* `hF`: the hypothesis that `F` is self-supporting for `P`
* `hconv`: the hypothesis that the sets of `F` at states are convex
* `x`: the source state
* `p`: the draw
* `hp`: the hypothesis that the draw law at `x` charges `p`
* `a`: the action
* `ha`: the hypothesis that `a` is on the menu of `p`
* `ℰ`: the aspiration of the action
* `hℰ`: the hypothesis `ℰ ⊆ F.act x p.1 p.2 a`
* `hne`: the hypothesis that `ℰ` is not empty

The result is aspirations `ℰ'` with `P.LandSplit F x p.1 p.2 a ℰ ℰ'`. -/
theorem exists_landSplit [IsStrictOrderedRing K] [WaitWF D] (hG : G.WF) {F : Family G V}
    (hF : P.SelfSupporting F) (hconv : ∀ x, Convex K (F.st x)) (x : X) (p : S.E × X)
    (hp : (G.pre x).Charges p) (a : S.A) (ha : a ∈ G.menuAt p.1 p.2) (ℰ : Set V)
    (hℰ : ℰ ⊆ F.act x p.1 p.2 a) (hne : ℰ.Nonempty) : ∃ ℰ', P.LandSplit F x p.1 p.2 a ℰ ℰ' := by
  obtain ⟨u, hu⟩ := hne
  have hu' : u ∈ (G.land p.1 p.2 a).setSum fun x' =>
      {P.cm ⟨x, p.1, p.2, a, x'⟩} + P.κ ⟨x, p.1, p.2, a, x'⟩ • F.st x' :=
    hF.act x p hp a ha (hℰ hu)
  obtain ⟨f, hf, hsum⟩ := exists_expect_eq_of_mem_setSum (G.land p.1 p.2 a)
    (hG.land_prob x p hp a ha).1 _
    (fun x' _ => (convex_singleton _).add ((hconv x').smul _)) hu'
  have hex : ∀ x', ∃ v, (G.land p.1 p.2 a).Charges x' →
      v ∈ F.st x' ∧ f x' = P.cm ⟨x, p.1, p.2, a, x'⟩ + P.κ ⟨x, p.1, p.2, a, x'⟩ • v := by
    intro x'
    by_cases hc : (G.land p.1 p.2 a).Charges x'
    · obtain ⟨c, hc', w, hw, hcw⟩ := Set.mem_add.1 (hf x' hc)
      obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.1 hw
      rw [Set.mem_singleton_iff] at hc'
      subst hc'
      exact ⟨v, fun _ => ⟨hv, hcw.symm⟩⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose v hv using hex
  refine ⟨fun x' => {v x'}, fun x' hx' => ⟨Set.singleton_subset_iff.2 (hv x' hx').1,
    Set.singleton_nonempty _⟩, ?_⟩
  rw [FinDist.setSum_congr (G.land p.1 p.2 a) _ (fun x' => ({f x'} : Set V)) fun x' hx' => by
    rw [(hv x' hx').2, Set.smul_set_singleton, Set.singleton_add_singleton]]
  rw [setSum_singleton, hsum]
  exact Set.singleton_subset_iff.2 hu

end SetSpec

end Aspiration

end SafeAgents
