import Trial.CoreSketch.Views
import Mathlib.Analysis.Convex.Combination

/-!
# Trial: the set-valued recursion with explicit stages (plan task 2.8)

The specification is `notes/aspiration.md`, Sections 2 to 4 and 6.  Extension point B (plan
Section 5.11): the feasibility sets of an AI player's own choices, as a staged recursion of the
core (L12) with values in `Set V`; self-supporting families (the aspiration paper's conditions (6)
and (7), Dima et al. 2025, Section 3); the three kinds of propagation step.  The file changes
nothing in the core and nothing in the other trial files; it imports `Trial/CoreSketch/Views.lean`
for `FinDist.setSum` and `hullStaged`.

* **The recursion (test of L12): pass.**  `SetSpec.stages` (draw: continuation set plus weighted
  Minkowski sum; act: hull of the union over the menu for free movers, weighted sum under `σ`
  otherwise; land: weighted sum of `{cm m} + κ m • v x′`) is local (`stages_local`); `feas_eq`,
  `feas_unique`; `hullStaged` is a special case (`hullStaged_eq`); `feas_convex`,
  `feas_nonempty`; soundness `linear_mem_feas`.
* **Self-supporting families.**  `SelfSupporting` (the paper's (6) and (7) with explicit stages)
  lies inside the feasibility sets (`subset_feas`, `subset_feasPend`, `subset_feasAct`); the
  feasibility sets and the reference hulls of any finite list of policies are self-supporting
  (`feasFamily_selfSupporting`, `refFamily_selfSupporting`, no nondegeneracy);
  `mix_subset_convexHull`.
* **Statements (`sorry`, task 9.2):** `convexHull_subset_mix`, `SetSpec.feas_eq_convexHull_pure`
  (the paper's Lemma 1), `SetSpec.exists_drawSplit`, `exists_actSplit`, `exists_landSplit`.
* **Lists of generators.**  `SetSpec.gens` computes the feasibility sets as lists of generators;
  `gens_meaning` (proved) says that their hulls are `feas`.  Example `Ex`: `gens_s0` and `gens_s1`
  by the kernel, `feas_s0` (a triangle at `s0`, a segment at `s1`).
-/

namespace SafeAgents

namespace Aspiration

open Pointwise EventGameForm

variable {S : GameSig} {X K D V : Type}

/-! ### Auxiliary lemmas on weighted Minkowski sums -/

section Aux

variable {α ι : Type} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]

/-- auxiliary: a sum of sets is monotone in its terms.

* `V`: the vectors; the sets are sets in `V`
* `ι`: the indices of the terms
* `[AddCommGroup V]`: the addition of vectors, hence the Minkowski sum of sets
* `l`: the list of the indices
* `f`, `g`: the smaller and the larger term at each index
* `h`: the hypothesis `f i ⊆ g i` for every `i ∈ l`

The result is `(l.map f).sum ⊆ (l.map g).sum`. -/
theorem list_sum_mono (l : List ι) (f g : ι → Set V) (h : ∀ i ∈ l, f i ⊆ g i) :
    (l.map f).sum ⊆ (l.map g).sum := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Set.add_subset_add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

/-- the weighted Minkowski sum is monotone in the sets of the charged points.

* `K`: the scalars, the weights
* `V`: the vectors; the sets are sets in `V`
* `α`: the points
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `d`: the weighted list of points
* `f`, `g`: the smaller and the larger set at each point
* `h`: the hypothesis `f a ⊆ g a` at every charged point `a`

The result is `d.setSum f ⊆ d.setSum g`. -/
theorem setSum_mono (d : FinDist K α) (f g : α → Set V) (h : ∀ a, d.Charges a → f a ⊆ g a) :
    d.setSum f ⊆ d.setSum g := by
  unfold FinDist.setSum
  apply list_sum_mono
  intro p hp
  obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
  exact Set.smul_set_mono (h p.1 ⟨p.2, hp1, by simpa using hp2⟩)

/-- auxiliary: the terms of weight zero do not change a weighted sum.

* `K`: the scalars, the weights
* `V`: the vectors; the sets are sets in `V`
* `α`: the points
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `l`: the list of points with weights
* `f`: the vector at each point

The result is the equality of `∑ w • f a` over `l` and over its entries with `w ≠ 0`. -/
theorem sum_filter_ne_zero (l : List (α × K)) (f : α → V) :
    (l.map fun p => p.2 • f p.1).sum
      = ((l.filter fun p => p.2 ≠ 0).map fun p => p.2 • f p.1).sum := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    by_cases hp : p.2 = 0
    · simp [hp, ih]
    · simp [hp, ih]

/-- a weighted sum of points of the sets lies in their weighted Minkowski sum.

* `K`: the scalars, the weights
* `V`: the vectors; the sets are sets in `V`
* `α`: the points
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `d`: the weighted list of points
* `f`: the vector at each point
* `F`: the set at each point
* `h`: the hypothesis `f a ∈ F a` at every charged point `a`

The result is `d.expect f ∈ d.setSum F`: `∑ d(a) f(a) ∈ ∑ d(a) F(a)`. -/
theorem expect_mem_setSum (d : FinDist K α) (f : α → V) (F : α → Set V)
    (h : ∀ a, d.Charges a → f a ∈ F a) : d.expect f ∈ d.setSum F := by
  unfold FinDist.expect FinDist.setSum
  rw [sum_filter_ne_zero]
  apply Set.list_sum_mem_list_sum
  intro p hp
  obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
  exact Set.smul_mem_smul_set (h p.1 ⟨p.2, hp1, by simpa using hp2⟩)

/-- a weighted Minkowski sum of non-empty sets is non-empty.

* `K`: the scalars, the weights
* `V`: the vectors; the sets are sets in `V`
* `α`: the points
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `d`: the weighted list of points
* `F`: the set at each point
* `h`: the hypothesis that `F a` is not empty at every charged point `a`

The result is `(d.setSum F).Nonempty`. -/
theorem setSum_nonempty (d : FinDist K α) (F : α → Set V) (h : ∀ a, d.Charges a → (F a).Nonempty) :
    (d.setSum F).Nonempty := by
  classical
  refine ⟨d.expect fun a => if hc : d.Charges a then (h a hc).some else 0, ?_⟩
  apply expect_mem_setSum
  intro a ha
  simp only [ha, dite_true]
  exact (h a ha).some_mem

/-- a weighted Minkowski sum of convex sets is convex.

* `K`: the scalars, the weights
* `V`: the vectors; the sets are sets in `V`
* `α`: the points
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `[IsStrictOrderedRing K]`: `K` is an ordered field
* `d`: the weighted list of points
* `F`: the set at each point
* `h`: the hypothesis that `F a` is convex at every charged point `a`

The result is `Convex K (d.setSum F)`. -/
theorem setSum_convex [IsStrictOrderedRing K] (d : FinDist K α) (F : α → Set V)
    (h : ∀ a, d.Charges a → Convex K (F a)) : Convex K (d.setSum F) := by
  unfold FinDist.setSum
  apply convex_list_sum
  intro s hs
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
  obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
  exact (h p.1 ⟨p.2, hp1, by simpa using hp2⟩).smul _

variable [IsStrictOrderedRing K]

/-- auxiliary: a weighted sum with non-negative weights of points of a convex non-empty set lies
in the set scaled by the total weight.

* `K`: the scalars, the weights
* `V`: the vectors; the sets are sets in `V`
* `α`: the points
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the convex set
* `hC`: the hypothesis that `C` is convex
* `hne`: the hypothesis that `C` is not empty
* `f`: the vector at each point
* `l`: the list of points with weights

With the unnamed hypotheses that every weight is `≥ 0` and that `f a ∈ C` at every entry of
weight `≠ 0`, the result is `∑ w • f a ∈ (∑ w) • C`. -/
theorem list_wsum_mem (C : Set V) (hC : Convex K C) (hne : C.Nonempty) (f : α → V) :
    ∀ l : List (α × K), (∀ p ∈ l, 0 ≤ p.2) → (∀ p ∈ l, p.2 ≠ 0 → f p.1 ∈ C) →
      (l.map fun p => p.2 • f p.1).sum ∈ (l.map Prod.snd).sum • C
  | [], _, _ => by simp [Set.zero_smul_set hne]
  | p :: l, h0, hC' => by
    simp only [List.map_cons, List.sum_cons]
    have hl0 : 0 ≤ (l.map Prod.snd).sum :=
      List.sum_nonneg fun w hw => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hw
        exact h0 q (by simp [hq])
    rw [hC.add_smul (h0 p (by simp)) hl0]
    refine Set.add_mem_add ?_ (list_wsum_mem C hC hne f l (fun q hq => h0 q (by simp [hq]))
      fun q hq => hC' q (by simp [hq]))
    by_cases hp : p.2 = 0
    · rw [hp, zero_smul, Set.zero_smul_set hne]
      exact Set.zero_mem_zero
    · exact Set.smul_mem_smul_set (hC' p (by simp) hp)

/-- auxiliary: the same for sets.

* `K`: the scalars, the weights
* `V`: the vectors; the sets are sets in `V`
* `α`: the points
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the convex set
* `hC`: the hypothesis that `C` is convex
* `hne`: the hypothesis that `C` is not empty
* `F`: the set at each point
* `l`: the list of points with weights

With the unnamed hypotheses that every weight is `≥ 0` and that `F a ⊆ C` at every entry, the
result is `∑ w • F a ⊆ (∑ w) • C`. -/
theorem list_wsum_subset (C : Set V) (hC : Convex K C) (hne : C.Nonempty) (F : α → Set V) :
    ∀ l : List (α × K), (∀ p ∈ l, 0 ≤ p.2) → (∀ p ∈ l, F p.1 ⊆ C) →
      (l.map fun p => p.2 • F p.1).sum ⊆ (l.map Prod.snd).sum • C
  | [], _, _ => by simp [Set.zero_smul_set hne]
  | p :: l, h0, hC' => by
    simp only [List.map_cons, List.sum_cons]
    have hl0 : 0 ≤ (l.map Prod.snd).sum :=
      List.sum_nonneg fun w hw => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hw
        exact h0 q (by simp [hq])
    rw [hC.add_smul (h0 p (by simp)) hl0]
    exact Set.add_subset_add (Set.smul_set_mono (hC' p (by simp)))
      (list_wsum_subset C hC hne F l (fun q hq => h0 q (by simp [hq]))
        fun q hq => hC' q (by simp [hq]))

/-- auxiliary: a law of mass 1 charges a point.

* `K`: the scalars, the weights
* `α`: the points
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the weights
* `d`: the law
* `h`: the hypothesis `d.mass = 1`

The result is a point `a` with `d.Charges a`. -/
theorem exists_charges_of_mass (d : FinDist K α) (h : d.mass = 1) : ∃ a, d.Charges a := by
  by_contra hno
  simp only [not_exists] at hno
  have : d.mass = 0 := by
    unfold FinDist.mass
    apply List.sum_eq_zero
    intro w hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
    by_contra hne
    exact hno p.1 ⟨p.2, hp, hne⟩
  rw [this] at h
  exact zero_ne_one h

/-- a probability-weighted sum of points of a convex set lies in it.

* `K`: the scalars, the weights
* `V`: the vectors; the sets are sets in `V`
* `α`: the points
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `[IsStrictOrderedRing K]`: `K` is an ordered field
* `d`: the law
* `hd`: the hypothesis that `d` is a probability
* `C`: the set
* `hC`: the hypothesis that `C` is convex
* `f`: the vector at each point
* `h`: the hypothesis `f a ∈ C` at every charged point `a`

The result is `d.expect f ∈ C`. -/
theorem expect_mem_convex (d : FinDist K α) (hd : d.IsProb) (C : Set V) (hC : Convex K C)
    (f : α → V) (h : ∀ a, d.Charges a → f a ∈ C) : d.expect f ∈ C := by
  obtain ⟨a, ha⟩ := exists_charges_of_mass d hd.2
  have key := list_wsum_mem C hC ⟨f a, h a ha⟩ f d.entries hd.1
    fun p hp hp0 => h p.1 ⟨p.2, hp, hp0⟩
  have hm : (d.entries.map Prod.snd).sum = 1 := hd.2
  rw [hm, one_smul] at key
  exact key

/-- a probability-weighted Minkowski sum of subsets of a convex set lies in it.

* `K`: the scalars, the weights
* `V`: the vectors; the sets are sets in `V`
* `α`: the points
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `[IsStrictOrderedRing K]`: `K` is an ordered field
* `d`: the law
* `hd`: the hypothesis that `d` is a probability
* `C`: the set
* `hC`: the hypothesis that `C` is convex
* `F`: the set at each point
* `h`: the hypothesis `F a ⊆ C` at every charged point `a`

The result is `d.setSum F ⊆ C`. -/
theorem setSum_subset_convex (d : FinDist K α) (hd : d.IsProb) (C : Set V) (hC : Convex K C)
    (F : α → Set V) (h : ∀ a, d.Charges a → F a ⊆ C) : d.setSum F ⊆ C := by
  rcases C.eq_empty_or_nonempty with hC0 | hne
  · -- a charged point with an empty set makes the sum empty
    obtain ⟨a, w, hw, hw0⟩ := exists_charges_of_mass d hd.2
    have hFa : F a = ∅ := Set.eq_empty_of_subset (h a ⟨w, hw, hw0⟩) hC0
    intro v hv
    exfalso
    unfold FinDist.setSum at hv
    have hmem : w • F a ∈ ((d.entries.filter fun p => p.2 ≠ 0).map fun p => p.2 • F p.1) :=
      List.mem_map.2 ⟨(a, w), List.mem_filter.2 ⟨hw, by simpa using hw0⟩, rfl⟩
    rw [hFa, Set.smul_set_empty] at hmem
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
    rw [hl, List.sum_append, List.sum_cons, Set.empty_add, Set.add_empty] at hv
    exact hv
  · have key := list_wsum_subset C hC hne F (d.entries.filter fun p => p.2 ≠ 0)
      (fun p hp => hd.1 p (List.mem_filter.1 hp).1)
      fun p hp => h p.1 ⟨p.2, (List.mem_filter.1 hp).1, by simpa using (List.mem_filter.1 hp).2⟩
    have hm : ((d.entries.filter fun p => p.2 ≠ 0).map Prod.snd).sum = 1 := by
      have h1 := sum_filter_ne_zero (V := K) d.entries fun _ => (1 : K)
      simp only [smul_eq_mul, mul_one] at h1
      rw [← h1]
      exact hd.2
    rw [hm, one_smul] at key
    exact key

end Aux

/-! ### Induction on the rank for a staged recursion -/

/-- a property of the values at states that every step passes on from the landing states of the
moves to their source holds for the value of a local staged recursion (rank law only).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Zero K]`: weights are compared with 0
* `G`: the event game form
* `β`, `γ`, `δ`: the types of the values at states, at pending moves and at actions of `T`
* `T`: the staged recursion
* `hG`: the hypothesis that `G` satisfies the rank law
* `hT`: the hypothesis that `T` is local
* `bot`: the value of the recursion from which the stages start
* `Q`: the property of a state and a value
* `h`: the hypothesis that one step of `T` at `x` gives a value with `Q x` from values with `Q` at
  the landing states of the moves from `x`
* `x`: the state

The result is `Q x (T.value bot x)`. -/
theorem value_induction [Zero K] {G : EventGameForm S X K D} {β γ δ : Type} {T : Staged G β γ δ}
    (hG : G.RankLaw) (hT : T.Local) (bot : X → β) (Q : X → β → Prop)
    (h : ∀ x v, (∀ m, G.IsMove m → m.src = x → Q m.dst (v m.dst)) → Q x (T.step x v)) :
    ∀ x, Q x (T.value bot x) := by
  intro x
  induction hn : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [Staged.value_eq hG hT bot x]
    apply h
    intro m hm hsrc
    exact ih (G.rank m.dst) (hn ▸ hsrc ▸ hG m hm) m.dst rfl

/-! ### The set-valued staged recursion (specification Section 3) -/

/-- the data of the set-valued recursion on a form `G`: the free movers (whose choices the sets
range over), the state policy of the other movers, the contribution and the factor of every move,
and the continuation set at terminal states (ruling 16).  The weight of a move enters through
`cm` and `κ`, as for `Staged.linear`.
Mathematically the data `(F, σ, cm, κ, C)` of the recursion
`v(x) = C(x)·[x terminal] + ∑ pre(x)(p) v_p`, with `v_p` the hull over the menu for a free mover and
the `σ`-weighted sum otherwise, of `∑ land(x') ({cm m} + κ m · v(x'))`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Field K]`, `[LinearOrder K]`: the ordered field of the weights
* `G`: the event game form
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[AddCommGroup V]`, `[Module K V]`: `V` is a vector space over `K`

The result is the type of such data. -/
structure SetSpec [Field K] [LinearOrder K] (G : EventGameForm S X K D) (V : Type) [AddCommGroup V]
    [Module K V] where
  /-- the free movers: at their moves the hull of the union over the menu is taken -/
  free : S.M → Bool
  /-- the state policy of the other movers -/
  σ : StatePolicy S X K
  /-- the contribution of a move -/
  cm : Move S X → V
  /-- the factor with which a move passes on the value of its landing state -/
  κ : Move S X → K
  /-- the continuation set at terminal states -/
  cont : X → Set V

namespace SetSpec

variable [Field K] [LinearOrder K] [AddCommGroup V] [Module K V] {G : EventGameForm S X K D}
  (P : SetSpec G V)

/-- **The set-valued staged recursion** (plan Section 5.11; L12): at the draw, the continuation
set at terminal states plus the weighted Minkowski sum over the draws; at a move of a free mover,
the convex hull of the union over the menu, and at other moves the weighted sum under `σ`; at the
landing, the weighted sum of `{cm m} + κ m • v x′`.  The sums run over terms of non-zero weight
(`FinDist.setSum`).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets

The result is the staged recursion on `G` with values `Set V` at states, pending moves and
actions. -/
def stages : Staged G (Set V) (Set V) (Set V) where
  draw x q := (if G.isTerminal x then P.cont x else 0) + (G.pre x).setSum fun p => q p.1 p.2
  act _ e y q :=
    if P.free (S.owner e) then convexHull K (⋃ a ∈ G.menuAt e y, q a)
    else (P.σ e y).setSum q
  land x e y a v := (G.land e y a).setSum fun x' =>
    {P.cm ⟨x, e, y, a, x'⟩} + P.κ ⟨x, e, y, a, x'⟩ • v x'

/-- **locality** of the set-valued recursion, if `σ` charges menu actions only.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`

The result is `P.stages.Local`: each stage reads the next stage only at the charged draws, the
actions of the menu and the charged landing states. -/
theorem stages_local (hσ : P.σ.OnMenu G) : P.stages.Local where
  draw x q q' h := by
    simp only [stages]
    rw [FinDist.setSum_congr _ _ _ fun p hp => h p hp]
  act x e y q q' h := by
    simp only [stages]
    split_ifs
    · congr 1
      exact Set.iUnion₂_congr h
    · exact FinDist.setSum_congr _ _ _ fun a ha => h a (hσ e y a ha)
  land x e y a v v' h := by
    simp only [stages]
    exact FinDist.setSum_congr (G.land e y a)
      (fun x' => {P.cm ⟨x, e, y, a, x'⟩} + P.κ ⟨x, e, y, a, x'⟩ • v x')
      (fun x' => {P.cm ⟨x, e, y, a, x'⟩} + P.κ ⟨x, e, y, a, x'⟩ • v' x') fun x' hx' => by
        rw [h x' hx']

/-- **the feasibility sets**: the value of the set-valued recursion at states.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets

The result is the function `x ↦ 𝒱(x)` (its unnamed argument is the state), the value of
`P.stages` from the empty sets. -/
def feas : X → Set V := P.stages.value fun _ => ∅

/-- the feasible set of a state–action pair (the paper's `𝒬(s, a)`).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `x`: the source state
* `e`: the event type of the pending move
* `y`: its pre-event state
* `a`: the action

The result is the set `P.stages.land x e y a P.feas`. -/
def feasAct (x : X) (e : S.E) (y : X) (a : S.A) : Set V := P.stages.land x e y a P.feas

/-- the feasible set of a pending move, after the draw.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `x`: the source state
* `e`: the event type of the pending move
* `y`: its pre-event state

The result is the set `P.stages.act x e y (P.feasAct x e y)`. -/
def feasPend (x : X) (e : S.E) (y : X) : Set V := P.stages.act x e y (P.feasAct x e y)

/-- **defining equation** at states (the paper's equations (4) and (5) with explicit stages).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `hG`: the hypothesis that `G` satisfies the rank law
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`
* `x`: the state

The result is `P.feas x = P.stages.draw x (P.feasPend x)`. -/
theorem feas_eq (hG : G.RankLaw) (hσ : P.σ.OnMenu G) (x : X) :
    P.feas x = P.stages.draw x (P.feasPend x) :=
  Staged.value_eq hG (P.stages_local hσ) _ x

/-- uniqueness: every solution of the staged equation is the feasibility family.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `hG`: the hypothesis that `G` satisfies the rank law
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`
* `v`: the candidate family of sets at states
* `hv`: the hypothesis that `v` solves the staged equation, `v x = P.stages.step x v`

The result is `v = P.feas`. -/
theorem feas_unique (hG : G.RankLaw) (hσ : P.σ.OnMenu G) (v : X → Set V)
    (hv : ∀ x, v x = P.stages.step x v) : v = P.feas :=
  Staged.value_unique hG (P.stages_local hσ) _ v hv

/-- monotonicity of the draw stage in the sets of the charged draws.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `x`: the state
* `q`, `q'`: the smaller and the larger sets at the pending moves
* `h`: the hypothesis `q p.1 p.2 ⊆ q' p.1 p.2` at every charged draw `p`

The result is `P.stages.draw x q ⊆ P.stages.draw x q'`. -/
theorem draw_mono (x : X) (q q' : S.E → X → Set V)
    (h : ∀ p, (G.pre x).Charges p → q p.1 p.2 ⊆ q' p.1 p.2) :
    P.stages.draw x q ⊆ P.stages.draw x q' :=
  Set.add_subset_add_left (setSum_mono _ _ _ h)

/-- monotonicity of the act stage in the sets of the menu actions.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`
* `x`: the source state
* `e`: the event type
* `y`: the pre-event state
* `q`, `q'`: the smaller and the larger sets at the actions
* `h`: the hypothesis `q a ⊆ q' a` at every action `a` of the menu

The result is `P.stages.act x e y q ⊆ P.stages.act x e y q'`. -/
theorem act_mono (hσ : P.σ.OnMenu G) (x : X) (e : S.E) (y : X) (q q' : S.A → Set V)
    (h : ∀ a ∈ G.menuAt e y, q a ⊆ q' a) : P.stages.act x e y q ⊆ P.stages.act x e y q' := by
  simp only [stages]
  split_ifs
  · exact convexHull_mono (Set.iUnion₂_mono h)
  · exact setSum_mono _ _ _ fun a ha => h a (hσ e y a ha)

/-- monotonicity of the land stage in the sets of the charged landing states.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `x`: the source state
* `e`: the event type
* `y`: the pre-event state
* `a`: the action
* `v`, `v'`: the smaller and the larger sets at the landing states
* `h`: the hypothesis `v x' ⊆ v' x'` at every charged landing state `x'`

The result is `P.stages.land x e y a v ⊆ P.stages.land x e y a v'`. -/
theorem land_mono (x : X) (e : S.E) (y : X) (a : S.A) (v v' : X → Set V)
    (h : ∀ x', (G.land e y a).Charges x' → v x' ⊆ v' x') :
    P.stages.land x e y a v ⊆ P.stages.land x e y a v' :=
  setSum_mono _ _ _ fun x' hx' => Set.add_subset_add_left (Set.smul_set_mono (h x' hx'))

/-- **convexity**: if every continuation set is convex, so is every feasibility set.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `[IsStrictOrderedRing K]`: `K` is an ordered field
* `hG`: the hypothesis that `G` satisfies the rank law
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`
* `hcont`: the hypothesis that every continuation set is convex
* `x`: the state

The result is `Convex K (P.feas x)`. -/
theorem feas_convex [IsStrictOrderedRing K] (hG : G.RankLaw) (hσ : P.σ.OnMenu G)
    (hcont : ∀ x, Convex K (P.cont x)) (x : X) : Convex K (P.feas x) := by
  refine value_induction hG (P.stages_local hσ) _ (fun _ s => Convex K s) ?_ x
  intro x v hv
  simp only [Staged.step, stages]
  refine Convex.add ?_ (setSum_convex _ _ fun p hp => ?_)
  · split_ifs
    · exact hcont x
    · exact convex_zero
  · split_ifs
    · exact convex_convexHull _ _
    · refine setSum_convex _ _ fun a ha => setSum_convex _ _ fun x' hx' => ?_
      exact (convex_singleton _).add ((hv ⟨x, p.1, p.2, a, x'⟩ ⟨hp, hσ _ _ a ha, hx'⟩ rfl).smul _)

/-- **non-emptiness**: if every continuation set is non-empty and the menu of every charged draw
of a free mover is non-empty (a clause of `WF`), every feasibility set is non-empty.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `hG`: the hypothesis that `G` satisfies the rank law
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`
* `hcont`: the hypothesis that every continuation set is not empty
* `hmenu`: the hypothesis that the menu of every charged draw of a free mover is not empty
* `x`: the state

The result is `(P.feas x).Nonempty`. -/
theorem feas_nonempty (hG : G.RankLaw) (hσ : P.σ.OnMenu G) (hcont : ∀ x, (P.cont x).Nonempty)
    (hmenu : ∀ x p, (G.pre x).Charges p → P.free (S.owner p.1) = true → G.menuAt p.1 p.2 ≠ [])
    (x : X) : (P.feas x).Nonempty := by
  refine value_induction hG (P.stages_local hσ) _ (fun _ s => s.Nonempty) ?_ x
  intro x v hv
  have hland : ∀ p, (G.pre x).Charges p → ∀ a ∈ G.menuAt p.1 p.2,
      (P.stages.land x p.1 p.2 a v).Nonempty := fun p hp a ha =>
    setSum_nonempty _ _ fun x' hx' =>
      (Set.singleton_nonempty _).add ((hv ⟨x, p.1, p.2, a, x'⟩ ⟨hp, ha, hx'⟩ rfl).smul_set)
  simp only [Staged.step]
  refine Set.Nonempty.add ?_ (setSum_nonempty _ _ fun p hp => ?_)
  · split_ifs
    · exact hcont x
    · exact Set.zero_nonempty
  · simp only [stages]
    split_ifs with hfree
    · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hmenu x p hp hfree)
      obtain ⟨u, hu⟩ := hland p hp a ha
      exact ⟨u, subset_convexHull K _ (Set.mem_iUnion₂.2 ⟨a, ha, hu⟩)⟩
    · exact setSum_nonempty _ _ fun a ha => hland p hp a (hσ _ _ a ha)

omit [LinearOrder K] [AddCommGroup V] [Module K V] in
/-- auxiliary: an updated policy charges menu actions only.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Field K]`: the arithmetic of the weights
* `G`: the event game form
* `σ`, `τ`: the two state policies
* `g`: the group of movers at whose moves `τ` replaces `σ`
* `hσ`, `hτ`: the hypotheses that `σ` and `τ` are on the menus of `G`

The result is `(σ.updateGroup g τ).OnMenu G`. -/
theorem updateGroup_onMenu {σ τ : StatePolicy S X K} (g : S.M → Bool)
    (hσ : σ.OnMenu G) (hτ : τ.OnMenu G) : (σ.updateGroup g τ).OnMenu G := by
  intro e y a ha
  simp only [StatePolicy.updateGroup] at ha
  split_ifs at ha
  · exact hτ e y a ha
  · exact hσ e y a ha

/-- **Soundness**: the linear value under the policy that plays `τ` at the free movers' moves and
`σ` elsewhere, with a continuation value in the continuation sets, lies in the feasibility set at
every state.  `τ` is a policy at the draws; the menus of the free movers' charged draws are
non-empty (a clause of `WF`).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `[IsStrictOrderedRing K]`: `K` is an ordered field
* `hG`: the hypothesis that `G` satisfies the rank law
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`
* `τ`: the policy of the free movers
* `hτ`: the hypothesis that `τ` is a policy at the draws
* `hmenu`: the hypothesis that the menu of every charged draw of a free mover is not empty
* `contV`: the continuation value at terminal states
* `hcont`: the hypothesis `contV x ∈ P.cont x` for every `x`
* `x`: the state

The result is that the linear value at `x` under `P.σ.updateGroup P.free τ` lies in `P.feas x`. -/
theorem linear_mem_feas [IsStrictOrderedRing K] (hG : G.RankLaw) (hσ : P.σ.OnMenu G)
    (τ : StatePolicy S X K) (hτ : τ.IsPolicyAtDraws G)
    (hmenu : ∀ x p, (G.pre x).Charges p → P.free (S.owner p.1) = true → G.menuAt p.1 p.2 ≠ [])
    (contV : X → V) (hcont : ∀ x, contV x ∈ P.cont x) (x : X) :
    (Staged.linear G (P.σ.updateGroup P.free τ) P.cm P.κ contV).value 0 x ∈ P.feas x := by
  set σ' := P.σ.updateGroup P.free τ
  have hσ' : σ'.OnMenu G := updateGroup_onMenu _ hσ hτ.onMenu
  set L := (Staged.linear G σ' P.cm P.κ contV).value 0
  have hL : ∀ y, L y = (Staged.linear G σ' P.cm P.κ contV).step y L :=
    Staged.value_eq hG (Staged.linear_local G σ' hσ' P.cm P.κ contV) 0
  refine value_induction hG (P.stages_local hσ) _ (fun x s => L x ∈ s) ?_ x
  intro x v hv
  rw [hL x]
  simp only [Staged.step, Staged.linear, stages]
  refine Set.add_mem_add ?_ (expect_mem_setSum _ _ _ fun p hp => ?_)
  · split_ifs
    · exact hcont x
    · exact Set.zero_mem_zero
  · have hland : ∀ a ∈ G.menuAt p.1 p.2,
        ((G.land p.1 p.2 a).expect fun x' =>
          P.cm ⟨x, p.1, p.2, a, x'⟩ + P.κ ⟨x, p.1, p.2, a, x'⟩ • L x')
          ∈ (G.land p.1 p.2 a).setSum fun x' =>
            {P.cm ⟨x, p.1, p.2, a, x'⟩} + P.κ ⟨x, p.1, p.2, a, x'⟩ • v x' := fun a ha =>
      expect_mem_setSum _ _ _ fun x' hx' =>
        Set.add_mem_add rfl (Set.smul_mem_smul_set (hv ⟨x, p.1, p.2, a, x'⟩ ⟨hp, ha, hx'⟩ rfl))
    split_ifs with hfree
    · have hστ : σ' p.1 p.2 = τ p.1 p.2 := by simp [σ', StatePolicy.updateGroup, hfree]
      rw [hστ]
      refine expect_mem_convex _ (hτ.prob x p hp (hmenu x p hp hfree)) _ (convex_convexHull _ _) _
        fun a ha => subset_convexHull K _ (Set.mem_iUnion₂.2 ⟨a, hτ.onMenu _ _ a ha,
          hland a (hτ.onMenu _ _ a ha)⟩)
    · have hστ : σ' p.1 p.2 = P.σ p.1 p.2 := by simp [σ', StatePolicy.updateGroup, hfree]
      rw [hστ]
      exact expect_mem_setSum _ _ _ fun a ha => hland a (hσ _ _ a ha)

/-- **the existing operator is a special case**: `hullStaged` (with a profile, the factor 1 and
the continuation `{0}`) is the set-valued recursion for the lift of the profile.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form, with the default laws of waiting times
* `free`: the free movers
* `π`: the profile of the others
* `cm`: the contribution of a move

The result is the equality of `G.hullStaged free π cm` with the stages of the data
`⟨free, G.lift π, cm, 1, {0}⟩`. -/
theorem hullStaged_eq (G : EventGameForm S X K) (free : S.M → Bool) (π : Profile S K)
    (cm : Move S X → V) :
    G.hullStaged free π cm
      = (⟨free, G.lift π, cm, fun _ => 1, fun _ => {0}⟩ : SetSpec G V).stages := by
  simp only [EventGameForm.hullStaged, stages, one_smul, Set.singleton_zero, ite_self, zero_add]
  rfl

end SetSpec

/-! ### Self-supporting families (specification Section 4) -/

/-- a family of sets at the three stages: states, pending moves, state–action pairs.
Mathematically three maps `x ↦ ℱ(x)`, `(x, e, y) ↦ ℱ(x, e, y)`, `(x, e, y, a) ↦ ℱ(x, e, y, a)` into
sets.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `G`: the event game form whose stages are meant (not read by the fields)
* `V`: the vectors of values

The result is the type of such families. -/
structure Family (G : EventGameForm S X K D) (V : Type) where
  /-- the sets at states -/
  st : X → Set V
  /-- the sets at pending moves, after the draw -/
  pend : X → S.E → X → Set V
  /-- the sets at state–action pairs -/
  act : X → S.E → X → S.A → Set V

namespace SetSpec

variable [Field K] [LinearOrder K] [AddCommGroup V] [Module K V] {G : EventGameForm S X K D}
  (P : SetSpec G V)

/-- **A self-supporting family**: it lies below the three stages of the set-valued recursion, at
the charged draws and the actions of the menu.  These are the aspiration paper's conditions (6)
and (7) (Section 3) with explicit stages, with the hull of the union in (6)
(`mix_subset_convexHull` relates the paper's form).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `F`: the family of sets

The result is a proposition, the conjunction of its three fields. -/
structure SelfSupporting (F : Family G V) : Prop where
  /-- (7) at the draw: the set of a state lies in the sum over its draws -/
  st : ∀ x, F.st x ⊆ P.stages.draw x (F.pend x)
  /-- (6) at the move: the set of a pending move lies in the hull of the union over the menu
  (free movers) or in the sum under the policy (other movers) -/
  pend : ∀ x p, (G.pre x).Charges p → F.pend x p.1 p.2 ⊆ P.stages.act x p.1 p.2 (F.act x p.1 p.2)
  /-- (7) at the landing -/
  act : ∀ x p, (G.pre x).Charges p → ∀ a ∈ G.menuAt p.1 p.2,
    F.act x p.1 p.2 a ⊆ P.stages.land x p.1 p.2 a F.st

/-- the feasibility sets at the three stages.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets

The result is the family `⟨P.feas, P.feasPend, P.feasAct⟩`. -/
def feasFamily : Family G V := ⟨P.feas, P.feasPend, P.feasAct⟩

/-- the feasibility sets form a self-supporting family (with equality at every stage).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `hG`: the hypothesis that `G` satisfies the rank law
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`

The result is `P.SelfSupporting P.feasFamily`. -/
theorem feasFamily_selfSupporting (hG : G.RankLaw) (hσ : P.σ.OnMenu G) :
    P.SelfSupporting P.feasFamily where
  st x := (P.feas_eq hG hσ x).le
  pend _ _ _ := le_rfl
  act _ _ _ _ _ := le_rfl

variable {P}

/-- **a self-supporting family lies inside the feasibility sets** (at states).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `F`: the family
* `hF`: the hypothesis that `F` is self-supporting for `P`
* `hG`: the hypothesis that `G` satisfies the rank law
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`
* `x`: the state

The result is `F.st x ⊆ P.feas x`. -/
theorem SelfSupporting.subset_feas {F : Family G V} (hF : P.SelfSupporting F) (hG : G.RankLaw)
    (hσ : P.σ.OnMenu G) (x : X) : F.st x ⊆ P.feas x := by
  refine value_induction hG (P.stages_local hσ) _ (fun x s => F.st x ⊆ s) ?_ x
  intro x v hv
  refine (hF.st x).trans (P.draw_mono x _ _ fun p hp => (hF.pend x p hp).trans
    (P.act_mono hσ x _ _ _ _ fun a ha => (hF.act x p hp a ha).trans
      (P.land_mono x _ _ a _ _ fun x' hx' => hv ⟨x, p.1, p.2, a, x'⟩ ⟨hp, ha, hx'⟩ rfl)))

/-- the same at state–action pairs.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `F`: the family
* `hF`: the hypothesis that `F` is self-supporting for `P`
* `hG`: the hypothesis that `G` satisfies the rank law
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`
* `x`: the source state
* `p`: the draw
* `hp`: the hypothesis that the draw law at `x` charges `p`
* `a`: the action
* `ha`: the hypothesis that `a` is on the menu of `p`

The result is `F.act x p.1 p.2 a ⊆ P.feasAct x p.1 p.2 a`. -/
theorem SelfSupporting.subset_feasAct {F : Family G V} (hF : P.SelfSupporting F)
    (hG : G.RankLaw) (hσ : P.σ.OnMenu G) (x : X) (p : S.E × X) (hp : (G.pre x).Charges p)
    (a : S.A) (ha : a ∈ G.menuAt p.1 p.2) : F.act x p.1 p.2 a ⊆ P.feasAct x p.1 p.2 a :=
  (hF.act x p hp a ha).trans (P.land_mono x _ _ a _ _ fun x' _ => hF.subset_feas hG hσ x')

/-- the same at pending moves.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `F`: the family
* `hF`: the hypothesis that `F` is self-supporting for `P`
* `hG`: the hypothesis that `G` satisfies the rank law
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`
* `x`: the source state
* `p`: the draw
* `hp`: the hypothesis that the draw law at `x` charges `p`

The result is `F.pend x p.1 p.2 ⊆ P.feasPend x p.1 p.2`. -/
theorem SelfSupporting.subset_feasPend {F : Family G V} (hF : P.SelfSupporting F)
    (hG : G.RankLaw) (hσ : P.σ.OnMenu G) (x : X) (p : S.E × X) (hp : (G.pre x).Charges p) :
    F.pend x p.1 p.2 ⊆ P.feasPend x p.1 p.2 :=
  (hF.pend x p hp).trans
    (P.act_mono hσ x _ _ _ _ fun a ha => hF.subset_feasAct hG hσ x p hp a ha)

variable (P)

/-- the linear recursion of a policy with the contributions and factors of `P`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `π`: the state policy of all movers
* `contV`: the continuation value at terminal states

The result is `Staged.linear G π P.cm P.κ contV`, with values in `V`. -/
def lin (π : StatePolicy S X K) (contV : X → V) : Staged G V V V :=
  Staged.linear G π P.cm P.κ contV

/-- **the reference hulls** of a finite list `R` of state policies: at each stage the convex hull
of the values of the linear recursion under the members of `R` (the paper's reference simplices,
Section 3, for a list of any length; plan Section 4.4, "Reference hull").

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `R`: the list of state policies
* `contV`: the continuation value at terminal states

The result is the family whose set at each stage is the convex hull of the values of the members
of `R` there. -/
def refFamily (R : List (StatePolicy S X K)) (contV : X → V) : Family G V where
  st x := convexHull K {u | ∃ π ∈ R, u = (P.lin π contV).value 0 x}
  pend x e y := convexHull K {u | ∃ π ∈ R,
    u = (P.lin π contV).act x e y fun a => (P.lin π contV).land x e y a ((P.lin π contV).value 0)}
  act x e y a := convexHull K {u | ∃ π ∈ R,
    u = (P.lin π contV).land x e y a ((P.lin π contV).value 0)}

/-- **the reference hulls are self-supporting**, for a list of any length and with no assumption
on their dimension (the paper's "It is immediate" of Section 3; its nondegeneracy assumption of
Section 4.1 is not used).  Each member plays `σ` at the other movers' moves and is a policy at
the draws of the free movers.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `[IsStrictOrderedRing K]`: `K` is an ordered field
* `hG`: the hypothesis that `G` satisfies the rank law
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`
* `R`: the list of state policies
* `hR`: the hypothesis that each member of `R` is `P.σ.updateGroup P.free τ` for a policy at the
  draws `τ`
* `hmenu`: the hypothesis that the menu of every charged draw of a free mover is not empty
* `contV`: the continuation value at terminal states
* `hcont`: the hypothesis `contV x ∈ P.cont x` for every `x`
* `hconv`: the hypothesis that every continuation set is convex

The result is `P.SelfSupporting (P.refFamily R contV)`. -/
theorem refFamily_selfSupporting [IsStrictOrderedRing K] (hG : G.RankLaw) (hσ : P.σ.OnMenu G)
    (R : List (StatePolicy S X K))
    (hR : ∀ π ∈ R, ∃ τ : StatePolicy S X K, π = P.σ.updateGroup P.free τ ∧ τ.IsPolicyAtDraws G)
    (hmenu : ∀ x p, (G.pre x).Charges p → P.free (S.owner p.1) = true → G.menuAt p.1 p.2 ≠ [])
    (contV : X → V) (hcont : ∀ x, contV x ∈ P.cont x) (hconv : ∀ x, Convex K (P.cont x)) :
    P.SelfSupporting (P.refFamily R contV) where
  st x := by
    apply convexHull_min
    · rintro u ⟨π, hπ, rfl⟩
      obtain ⟨τ, rfl, hτ⟩ := hR π hπ
      have hon := updateGroup_onMenu P.free hσ hτ.onMenu
      change (Staged.linear G (P.σ.updateGroup P.free τ) P.cm P.κ contV).value 0 x ∈ _
      rw [Staged.value_eq hG (Staged.linear_local G _ hon P.cm P.κ contV) 0 x]
      simp only [Staged.step, Staged.linear, stages]
      refine Set.add_mem_add ?_ (expect_mem_setSum _ _ _ fun p _ =>
        subset_convexHull K _ ⟨_, hπ, rfl⟩)
      split_ifs
      · exact hcont x
      · exact Set.zero_mem_zero
    · simp only [stages]
      refine Convex.add ?_ (setSum_convex _ _ fun _ _ => convex_convexHull _ _)
      split_ifs
      · exact hconv x
      · exact convex_zero
  pend x p hp := by
    apply convexHull_min
    · rintro u ⟨π, hπ, rfl⟩
      obtain ⟨τ, rfl, hτ⟩ := hR π hπ
      simp only [lin, Staged.linear, stages]
      split_ifs with hfree
      · have hστ : P.σ.updateGroup P.free τ p.1 p.2 = τ p.1 p.2 := by
          simp [StatePolicy.updateGroup, hfree]
        rw [hστ]
        refine expect_mem_convex _ (hτ.prob x p hp (hmenu x p hp hfree)) _
          (convex_convexHull _ _) _ fun a ha => subset_convexHull K _
            (Set.mem_iUnion₂.2 ⟨a, hτ.onMenu _ _ a ha, subset_convexHull K _ ⟨_, hπ, rfl⟩⟩)
      · have hστ : P.σ.updateGroup P.free τ p.1 p.2 = P.σ p.1 p.2 := by
          simp [StatePolicy.updateGroup, hfree]
        rw [hστ]
        exact expect_mem_setSum _ _ _ fun a _ => subset_convexHull K _ ⟨_, hπ, rfl⟩
    · simp only [stages]
      split_ifs
      · exact convex_convexHull _ _
      · exact setSum_convex _ _ fun _ _ => convex_convexHull _ _
  act x p hp a ha := by
    apply convexHull_min
    · rintro u ⟨π, hπ, rfl⟩
      simp only [lin, Staged.linear, stages]
      exact expect_mem_setSum _ _ _ fun x' _ =>
        Set.add_mem_add rfl (Set.smul_mem_smul_set (subset_convexHull K _ ⟨_, hπ, rfl⟩))
    · simp only [stages]
      exact setSum_convex _ _ fun _ _ => (convex_singleton _).add ((convex_convexHull _ _).smul _)

end SetSpec

section Mix

variable [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]

/-- the paper's form of the right side of (5) and (6): the union over the laws on the menu of the
weighted sums.
Mathematically `⋃_{p ∈ Δ(menu)} ∑_a p(a) Q(a)`.

* `S`: the signature (the actions `S.A`)
* `K`: the scalars, the weights of the laws
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `menu`: the menu of actions
* `Q`: the set at each action

The result is the union, over the probability laws `p` on the menu, of `p.setSum Q`. -/
def mix (menu : List S.A) (Q : S.A → Set V) : Set V :=
  ⋃ (p : FinDist K S.A) (_ : p.IsProb ∧ ∀ a, p.Charges a → a ∈ menu), p.setSum Q

/-- the paper's form lies in the hull of the union, so a family that satisfies the paper's (6)
satisfies `SelfSupporting.pend`.

* `S`, `K`, `V`: the signature, the scalars and the vectors, as in `mix`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the vector space of the values
* `menu`: the menu of actions
* `Q`: the set at each action

The result is `mix menu Q ⊆ convexHull K (⋃ a ∈ menu, Q a)`. -/
theorem mix_subset_convexHull [IsStrictOrderedRing K] (menu : List S.A) (Q : S.A → Set V) :
    mix (K := K) menu Q ⊆ convexHull K (⋃ a ∈ menu, Q a) := by
  intro u hu
  simp only [mix, Set.mem_iUnion] at hu
  obtain ⟨p, ⟨hp, hpm⟩, hu⟩ := hu
  exact setSum_subset_convex p hp _ (convex_convexHull _ _) Q (fun a ha v hv =>
    subset_convexHull K _ (Set.mem_iUnion₂.2 ⟨a, hpm a ha, hv⟩)) hu

/-- the converse for convex non-empty sets: a convex combination of points of the sets is a law on
the menu with one point per action, after merging the points that belong to the same action
(statement; task 9.2).

* `S`, `K`, `V`: the signature, the scalars and the vectors, as in `mix`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the vector space of the values
* `menu`: the menu of actions
* `Q`: the set at each action
* `hQ`: the hypothesis that `Q a` is convex and not empty for every `a` of the menu

The result is `convexHull K (⋃ a ∈ menu, Q a) ⊆ mix menu Q`. -/
theorem convexHull_subset_mix [IsStrictOrderedRing K] (menu : List S.A) (Q : S.A → Set V)
    (hQ : ∀ a ∈ menu, Convex K (Q a) ∧ (Q a).Nonempty) :
    convexHull K (⋃ a ∈ menu, Q a) ⊆ mix (K := K) menu Q := by
  sorry

end Mix

/-! ### Lemma 1 of the paper (statement) -/

section Lemma1

variable [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]

/-- the pre-event state of a move determines its source, so that a state policy, which reads the
pre-event state, can make every choice that the set-valued recursion makes.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Field K]`: the arithmetic of the weights
* `G`: the event game form

The result is the proposition `∀ m m', G.IsMove m → G.IsMove m' → m.y = m'.y → m.src = m'.src`. -/
def SourceDetermined (G : EventGameForm S X K D) : Prop :=
  ∀ m m', G.IsMove m → G.IsMove m' → m.y = m'.y → m.src = m'.src

/-- a pure state policy on the menu: a policy, and a single action wherever the menu is not empty.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Field K]`, `[LinearOrder K]`: the ordered field of the probabilities
* `G`: the event game form
* `τ`: the state policy

The result is the proposition that `τ` is a policy of `G` and a point mass wherever the menu is
not empty. -/
def PureOn (G : EventGameForm S X K D) (τ : StatePolicy S X K) : Prop :=
  τ.IsPolicy G ∧ ∀ e y, G.menuAt e y ≠ [] → ∃ a, τ e y = FinDist.pure a

/-- **Lemma 1** of the paper (Section 3): the feasibility set is the convex hull of the values of
the pure Markov policies, for singleton continuation sets, non-negative factors, and pre-event
states that determine the source (statement; task 9.2).  Without `SourceDetermined` two sources
that draw the same pending move must share the law of a state policy there.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the vector space of the values
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `P`: the data of the recursion
* `hG`: the hypothesis that `G` is well formed
* `hσ`: the hypothesis that `P.σ` is a policy at the draws
* `hκ`: the hypothesis that every factor `P.κ m` is `≥ 0`
* `contV`: the continuation value at terminal states
* `hcont`: the hypothesis that the continuation sets are the singletons `{contV x}`
* `hsrc`: the hypothesis that the pre-event state of a move determines its source
* `x`: the state

The result is the equality of `P.feas x` with the convex hull of the linear values at `x` under
`P.σ.updateGroup P.free τ` over the pure state policies `τ` on the menu. -/
theorem SetSpec.feas_eq_convexHull_pure [IsStrictOrderedRing K] [WaitWF D]
    {G : EventGameForm S X K D} (P : SetSpec G V) (hG : G.WF) (hσ : P.σ.IsPolicyAtDraws G)
    (hκ : ∀ m, 0 ≤ P.κ m) (contV : X → V) (hcont : ∀ x, P.cont x = {contV x})
    (hsrc : SourceDetermined G) (x : X) :
    P.feas x = convexHull K {u | ∃ τ, PureOn G τ ∧
      u = (P.lin (P.σ.updateGroup P.free τ) contV).value 0 x} := by
  sorry

end Lemma1

/-! ### Propagation steps: how an aspiration crosses the stages (signatures) -/

namespace SetSpec

variable [Field K] [LinearOrder K] [AddCommGroup V] [Module K V] {G : EventGameForm S X K D}
  (P : SetSpec G V)

/-- **crossing the draw** at a state that is not terminal (also when the next event belongs to
another player): aspirations for the charged pending moves inside the family whose weighted sum
lies in the aspiration `ℰ`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `F`: the family
* `x`: the state
* `ℰ`: the aspiration at `x`
* `ℰ'`: the aspirations at the pending moves

The result is the proposition that `ℰ'` is non-empty and inside `F.pend` at every charged draw,
and that `∑ pre(x)(p) ℰ'(p) ⊆ ℰ`. -/
def DrawSplit (F : Family G V) (x : X) (ℰ : Set V) (ℰ' : S.E → X → Set V) : Prop :=
  (∀ p, (G.pre x).Charges p → ℰ' p.1 p.2 ⊆ F.pend x p.1 p.2 ∧ (ℰ' p.1 p.2).Nonempty) ∧
    (G.pre x).setSum (fun p => ℰ' p.1 p.2) ⊆ ℰ

/-- **the move**: at a free mover's move a chosen law on the menu (the paper's line 2 of Algorithm
1), at another mover's move the law `σ` (crossing the move of another player); aspirations for
the charged actions inside the family whose weighted sum lies in `ℰ`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `F`: the family
* `x`: the source state
* `e`: the event type of the pending move
* `y`: its pre-event state
* `ℰ`: the aspiration of the pending move
* `p`: the law on the actions
* `ℰ'`: the aspirations at the actions

The result is the proposition that `p` is a probability on the menu at a free mover's move and
`P.σ e y` otherwise, that `ℰ'` is non-empty and inside `F.act` at every charged action, and that
`∑ p(a) ℰ'(a) ⊆ ℰ`. -/
def ActSplit (F : Family G V) (x : X) (e : S.E) (y : X) (ℰ : Set V) (p : FinDist K S.A)
    (ℰ' : S.A → Set V) : Prop :=
  (P.free (S.owner e) = true → p.IsProb ∧ ∀ a, p.Charges a → a ∈ G.menuAt e y) ∧
    (P.free (S.owner e) = false → p = P.σ e y) ∧
    (∀ a, p.Charges a → ℰ' a ⊆ F.act x e y a ∧ (ℰ' a).Nonempty) ∧ p.setSum ℰ' ⊆ ℰ

/-- **the landing** (the paper's line 5 of Algorithm 1): aspirations for the charged landing
states inside the family with `Σ L(x′) · ({cm m} + κ m · ℰ' x′) ⊆ ℰ`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `F`: the family
* `x`: the source state
* `e`: the event type
* `y`: the pre-event state
* `a`: the action
* `ℰ`: the aspiration of the action
* `ℰ'`: the aspirations at the landing states

The result is the proposition that `ℰ'` is non-empty and inside `F.st` at every charged landing
state, and that `∑ land(x') ({cm m} + κ m • ℰ'(x')) ⊆ ℰ`. -/
def LandSplit (F : Family G V) (x : X) (e : S.E) (y : X) (a : S.A) (ℰ : Set V)
    (ℰ' : X → Set V) : Prop :=
  (∀ x', (G.land e y a).Charges x' → ℰ' x' ⊆ F.st x' ∧ (ℰ' x').Nonempty) ∧
    (G.land e y a).setSum
      (fun x' => {P.cm ⟨x, e, y, a, x'⟩} + P.κ ⟨x, e, y, a, x'⟩ • ℰ' x') ⊆ ℰ

/-- a draw split exists for every non-empty aspiration inside the set of a state that is not
terminal (statement; singletons suffice; merging two listed entries of one draw needs convexity).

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
  sorry

/-- a split of the move exists for every non-empty aspiration inside the set of a pending move
(statement; at a free mover's move the points of one action are merged by convexity).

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
  sorry

/-- a landing split exists for every non-empty aspiration inside the set of a state–action pair
(statement).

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
  sorry

end SetSpec

/-! ### Lists of generators: a computable version (specification Section 2) -/

section Gens

variable [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]

/-- the set of the listed points; a list of generators means its convex hull.

* `V`: the vectors
* `l`: the list of generators

The result is the set `{u | u ∈ l}`. -/
def gset (l : List V) : Set V := {u | u ∈ l}

/-- the pairwise sums of two lists of generators (their Minkowski sum).

* `V`: the vectors
* `[AddCommGroup V]`: the addition of vectors
* `l`, `l'`: the two lists of generators

The result is the list of the sums `u + u'` for `u ∈ l` and `u' ∈ l'`. -/
def lsum (l l' : List V) : List V := l.flatMap fun u => l'.map (u + ·)

/-- the weighted Minkowski sum on lists of generators, over the points of non-zero weight.
Mathematically, on generators, `∑_{a : d(a) ≠ 0} d(a) · f(a)` with the Minkowski sum `lsum`.

* `K`: the scalars, the weights
* `V`: the vectors
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of weights and
  vectors
* `α`: the points
* `d`: the weighted list of points
* `f`: the list of generators at each point

The result is a list of generators of `V`. -/
def genSum {α : Type} (d : FinDist K α) (f : α → List V) : List V :=
  ((d.entries.filter fun p => p.2 ≠ 0).map fun p => (f p.1).map (p.2 • ·)).foldr lsum [0]

/-- * `V`: the vectors
* `[AddCommGroup V]`: the addition of vectors
* `l`, `l'`: the two lists of generators

The result is `gset (lsum l l') = gset l + gset l'`. -/
theorem gset_lsum (l l' : List V) : gset (lsum l l') = gset l + gset l' := by
  ext u
  simp [gset, lsum, Set.mem_add]

omit [LinearOrder K] in
/-- * `K`: the scalars
* `V`: the vectors
* `[Field K]`, `[AddCommGroup V]`, `[Module K V]`: the vector space
* `c`: the scalar
* `l`: the list of generators

The result is `gset (l.map (c • ·)) = c • gset l`. -/
theorem gset_map_smul (c : K) (l : List V) : gset (l.map (c • ·)) = c • gset l := by
  ext u
  simp [gset, Set.mem_smul_set]

omit [LinearOrder K] in
/-- * `K`: the scalars
* `V`: the vectors
* `[Field K]`, `[AddCommGroup V]`, `[Module K V]`: the vector space
* `c`: the vector added
* `k`: the scalar factor
* `l`: the list of generators

The result is `gset (l.map fun u => c + k • u) = {c} + k • gset l`. -/
theorem gset_map_affine (c : V) (k : K) (l : List V) :
    gset (l.map fun u => c + k • u) = {c} + k • gset l := by
  ext u
  simp only [gset, Set.singleton_add, Set.mem_image, Set.mem_smul_set, Set.mem_ofPred_eq,
    List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨k • a, ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩

omit [AddCommGroup V] in
/-- * `V`: the vectors
* `α`: the indices
* `l`: the list of indices
* `q`: the list of generators at each index

The result is `gset (l.flatMap q) = ⋃ a ∈ l, gset (q a)`. -/
theorem gset_flatMap {α : Type} (l : List α) (q : α → List V) :
    gset (l.flatMap q) = ⋃ a ∈ l, gset (q a) := by
  ext u
  simp [gset]

variable [IsStrictOrderedRing K]

/-- * `K`: the scalars
* `V`: the vectors
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the vector space
* `α`: the points
* `d`: the weighted list of points
* `f`: the list of generators at each point

The result is `convexHull K (gset (genSum d f)) = d.setSum fun a => convexHull K (gset (f a))`. -/
theorem hull_genSum {α : Type} (d : FinDist K α) (f : α → List V) :
    convexHull K (gset (genSum d f)) = d.setSum fun a => convexHull K (gset (f a)) := by
  unfold genSum FinDist.setSum
  induction (d.entries.filter fun p => p.2 ≠ 0) with
  | nil =>
    simp only [List.map_nil, List.foldr_nil, List.sum_nil]
    have : gset [(0 : V)] = {0} := by ext u; simp [gset]
    rw [this, convexHull_singleton, Set.singleton_zero]
  | cons p l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    rw [gset_lsum, convexHull_add, ih, gset_map_smul, convexHull_smul]

omit [IsStrictOrderedRing K] in
/-- * `K`: the scalars
* `V`: the vectors
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space
* `α`: the indices
* `l`: the list of indices
* `s`: the set at each index

The result is `convexHull K (⋃ a ∈ l, convexHull K (s a)) = convexHull K (⋃ a ∈ l, s a)`. -/
theorem hull_iUnion_hull {α : Type} (l : List α) (s : α → Set V) :
    convexHull K (⋃ a ∈ l, convexHull K (s a)) = convexHull K (⋃ a ∈ l, s a) := by
  apply le_antisymm
  · exact convexHull_min (Set.iUnion₂_subset fun a ha =>
      convexHull_mono (Set.subset_iUnion₂ (s := fun a (_ : a ∈ l) => s a) a ha))
      (convex_convexHull _ _)
  · exact convexHull_mono (Set.iUnion₂_mono fun _ _ => subset_convexHull K _)

variable {G : EventGameForm S X K D} (P : SetSpec G V)

/-- the set-valued recursion on lists of generators; the continuation is a list per state.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `cont`: the generators of the continuation set at each state

The result is the staged recursion on lists of generators that mirrors `P.stages`. -/
def SetSpec.gensStaged (cont : X → List V) : Staged G (List V) (List V) (List V) where
  draw x q := lsum (if G.isTerminal x then cont x else [0]) (genSum (G.pre x) fun p => q p.1 p.2)
  act _ e y q := if P.free (S.owner e) then (G.menuAt e y).flatMap q else genSum (P.σ e y) q
  land x e y a v := genSum (G.land e y a) fun x' =>
    (v x').map fun u => P.cm ⟨x, e, y, a, x'⟩ + P.κ ⟨x, e, y, a, x'⟩ • u

omit [IsStrictOrderedRing K] in
/-- * `K`: the scalars
* `V`: the vectors
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of weights and
  vectors
* `α`: the points
* `d`: the weighted list of points
* `f`, `g`: the two lists of generators at each point
* `h`: the hypothesis `f a = g a` at every charged point `a`

The result is `genSum d f = genSum d g`. -/
theorem genSum_congr {α : Type} (d : FinDist K α) (f g : α → List V)
    (h : ∀ a, d.Charges a → f a = g a) : genSum d f = genSum d g := by
  unfold genSum
  congr 1
  apply List.map_congr_left
  intro p hp
  obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
  rw [h p.1 ⟨p.2, hp1, by simpa using hp2⟩]

omit [IsStrictOrderedRing K] in
/-- * `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`
* `cont`: the generators of the continuation sets

The result is `(P.gensStaged cont).Local`. -/
theorem SetSpec.gensStaged_local (hσ : P.σ.OnMenu G) (cont : X → List V) :
    (P.gensStaged cont).Local where
  draw x q q' h := by
    simp only [SetSpec.gensStaged]
    rw [genSum_congr _ _ _ fun p hp => h p hp]
  act x e y q q' h := by
    simp only [SetSpec.gensStaged]
    split_ifs
    · exact List.flatMap_congr h
    · exact genSum_congr _ _ _ fun a ha => h a (hσ e y a ha)
  land x e y a v v' h := by
    simp only [SetSpec.gensStaged]
    exact genSum_congr _ _ _ fun x' hx' => by rw [h x' hx']

/-- the generators of the feasibility sets, computed by backward induction.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `cont`: the generators of the continuation set at each state

The result is the function from the states (its unnamed argument) to lists of generators, the
value of `P.gensStaged cont` from the empty lists. -/
def SetSpec.gens (cont : X → List V) : X → List V := (P.gensStaged cont).value fun _ => []

/-- **the meaning of the list recursion is the set recursion**, when the continuation sets are
the hulls of the continuation lists.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values; the feasibility sets are sets in `V`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion: free movers, `σ`, `cm`, `κ` and continuation sets
* `[IsStrictOrderedRing K]`: `K` is an ordered field
* `hG`: the hypothesis that `G` satisfies the rank law
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`
* `cont`: the generators of the continuation sets
* `hP`: the hypothesis that `P.cont x` is the convex hull of `gset (cont x)` for every `x`
* `x`: the state

The result is `convexHull K (gset (P.gens cont x)) = P.feas x`. -/
theorem SetSpec.gens_meaning (hG : G.RankLaw) (hσ : P.σ.OnMenu G) (cont : X → List V)
    (hP : ∀ x, P.cont x = convexHull K (gset (cont x))) (x : X) :
    convexHull K (gset (P.gens cont x)) = P.feas x := by
  have hland : ∀ x e y a (v : X → List V),
      convexHull K (gset ((P.gensStaged cont).land x e y a v))
        = P.stages.land x e y a fun x' => convexHull K (gset (v x')) := by
    intro x e y a v
    simp only [SetSpec.gensStaged, SetSpec.stages]
    rw [hull_genSum]
    congr 1
    funext x'
    rw [gset_map_affine, convexHull_add, convexHull_singleton, convexHull_smul]
  have hact : ∀ x e y (q : S.A → List V),
      convexHull K (gset ((P.gensStaged cont).act x e y q))
        = P.stages.act x e y fun a => convexHull K (gset (q a)) := by
    intro x e y q
    simp only [SetSpec.gensStaged, SetSpec.stages]
    split_ifs
    · rw [gset_flatMap, hull_iUnion_hull]
    · rw [hull_genSum]
  have hdraw : ∀ x (q : S.E → X → List V),
      convexHull K (gset ((P.gensStaged cont).draw x q))
        = P.stages.draw x fun e y => convexHull K (gset (q e y)) := by
    intro x q
    simp only [SetSpec.gensStaged, SetSpec.stages]
    rw [gset_lsum, convexHull_add, hull_genSum]
    congr 1
    split_ifs
    · exact (hP x).symm
    · have : gset [(0 : V)] = {0} := by ext u; simp [gset]
      rw [this, convexHull_singleton, Set.singleton_zero]
  have key := P.feas_unique hG hσ (fun x => convexHull K (gset (P.gens cont x))) fun x => by
    simp only [SetSpec.gens]
    rw [Staged.value_eq hG (P.gensStaged_local hσ cont) _ x]
    simp only [Staged.step]
    rw [hdraw]
    congr 1
    funext e y
    rw [hact]
    congr 1
    funext a
    rw [hland]
  exact congrFun key x

end Gens

/-! ### The example over ℚ (specification Section 6) -/

namespace Ex

/-- movers: the AI player and chance -/
inductive Mv
  /-- the AI player, the free mover -/
  | ai
  /-- chance -/
  | ch
  deriving DecidableEq, Repr

/-- event types: the AI player's move and chance's move -/
inductive Ev
  /-- the AI player's move -/
  | eA
  /-- chance's move -/
  | eC
  deriving DecidableEq, Repr

/-- states: two decision states, a chance state and three terminal states -/
inductive St
  /-- the first decision state -/
  | s0
  /-- the second decision state, after `l` at `s0` -/
  | s1
  /-- the chance state, after `r` at `s0` -/
  | s2
  /-- the terminal state after `s1` -/
  | t
  /-- the first terminal state after chance -/
  | t1
  /-- the second terminal state after chance -/
  | t2
  deriving DecidableEq, Repr

/-- actions -/
inductive Ac
  /-- the action `l` of the AI player -/
  | l
  /-- the action `r` of the AI player -/
  | r
  /-- chance's single action -/
  | go
  deriving DecidableEq, Repr

/-- the enumeration of the six states.  It has no parameters. -/
instance : Enum St :=
  ⟨[.s0, .s1, .s2, .t, .t1, .t2], fun x => by cases x <;> decide, by decide⟩

/-- the signature; information states are states.
It has no parameters; the result is a signature (`GameSig`). -/
@[reducible] def sig : GameSig where
  M := Mv
  E := Ev
  B := St
  A := Ac
  kind := fun
    | .ai => .player
    | .ch => .chance
  owner := fun
    | .eA => .ai
    | .eC => .ch
  menu := fun
    | .eA, _ => [.l, .r]
    | .eC, _ => [.go]

/-- the two-step form: at `s0` the AI player chooses `l` (to `s1`) or `r` (to the chance state
`s2`); at `s1` it chooses `l` or `r`; at `s2` chance lands at `t1` or `t2` with probability 1/2
each.
It has no parameters; the result is an event game form over `sig` with states `St` and scalars ℚ. -/
def game : EventGameForm sig St ℚ where
  info := fun _ x => x
  pre := fun
    | .s0 => ⟨[((.eA, .s0), 1)]⟩
    | .s1 => ⟨[((.eA, .s1), 1)]⟩
    | .s2 => ⟨[((.eC, .s2), 1)]⟩
    | _ => ⟨[]⟩
  land := fun
    | .eA, .s0, .l => ⟨[(.s1, 1)]⟩
    | .eA, .s0, .r => ⟨[(.s2, 1)]⟩
    | .eA, .s1, _ => ⟨[(.t, 1)]⟩
    | .eC, .s2, _ => ⟨[(.t1, 1 / 2), (.t2, 1 / 2)]⟩
    | _, _, _ => ⟨[]⟩
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun
    | .s0 => 3
    | .s1 => 2
    | .s2 => 1
    | _ => 0

/-- two metrics: `l` and `r` at `s1` contribute `(1, 0)` and `(0, 1)`; chance contributes
`(1, 1)` at `t1` and `(1, 0)` at `t2`.
The move (the unnamed argument) is read by its source, action and landing state; the result is an
element of `ℚ × ℚ`. -/
def cm : Move sig St → ℚ × ℚ := fun m =>
  match m.src, m.a, m.dst with
  | .s1, .l, _ => (1, 0)
  | .s1, .r, _ => (0, 1)
  | .s2, _, .t1 => (1, 1)
  | .s2, _, .t2 => (1, 0)
  | _, _, _ => 0

/-- the policy of the other movers (chance plays `go`; the AI player's part is not read).
It has no parameters; the result is a state policy of `sig` on `St` over ℚ. -/
def pol : StatePolicy sig St ℚ := fun
  | .eA, _ => FinDist.pure .l
  | .eC, _ => FinDist.pure .go

/-- the data of the recursion: the AI player is free, factor 1, continuation `{0}`.
It has no parameters; the result is the data of the recursion on `game` with values `ℚ × ℚ`. -/
def spec : SetSpec game (ℚ × ℚ) where
  free := fun i => decide (i = Mv.ai)
  σ := pol
  cm := cm
  κ := fun _ => 1
  cont := fun _ => {0}

/-- the example's form is well formed, by the kernel (`wfB_iff`).  It has no parameters. -/
theorem game_wf : game.WF := game.wfB_iff.1 (by decide +kernel)

/-- the policy `σ` of `spec` is on the menus of `game`.  It has no parameters. -/
theorem pol_onMenu : spec.σ.OnMenu game := by
  intro e y a ha
  obtain ⟨w, hw, -⟩ := ha
  cases e <;> simp [spec, pol, FinDist.pure] at hw <;> obtain ⟨rfl, -⟩ := hw <;>
    simp [EventGameForm.menuAt]

/-- the generators at `s0`, computed by the kernel: a triangle.
It has no parameters. -/
theorem gens_s0 : spec.gens (fun _ => [0]) .s0 = [(1, 0), (0, 1), (1, 1 / 2)] := by
  decide +kernel

/-- the generators at `s1`: a segment, so the reference hulls there are degenerate.
It has no parameters. -/
theorem gens_s1 : spec.gens (fun _ => [0]) .s1 = [(1, 0), (0, 1)] := by
  decide +kernel

/-- **the feasibility set at `s0`** is the triangle with the vertices `(1, 0)`, `(0, 1)` and
`(1, 1/2)`.
It has no parameters. -/
theorem feas_s0 : spec.feas .s0 = convexHull ℚ (gset [((1 : ℚ), (0 : ℚ)), (0, 1), (1, 1 / 2)]) := by
  rw [← gens_s0, spec.gens_meaning game_wf.rank_lt pol_onMenu _ fun _ => ?_]
  have : gset [((0 : ℚ × ℚ))] = {0} := by ext u; simp [gset]
  rw [this, convexHull_singleton]
  rfl

end Ex

end Aspiration

end SafeAgents
