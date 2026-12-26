import SafeAgents.Core.Fin
import Mathlib.Analysis.Convex.Combination

/-!
# Trial: sums of sets, and a set-valued staged operator (plan task 2.8, extension point B)

Sets of values alternate between states and state-action pairs; the three stages are a weighted
Minkowski sum, a convex hull of a union over the menu (movers in `free`) or a weighted sum over
the policy (other movers), and a weighted sum over landing states.  The sums run over the support
only: a term of weight zero is not neutral for sets (`0 • ∅ = ∅`).

`Trial/Aspiration/SetValued.lean` uses `FinDist.setSum` for its recursion and shows that
`EventGameForm.hullStaged` is a special case of it.  Until batch 73 both stood in the sketch of the
core (`Views.lean`), whose tree view is superseded by `Trial/Resp/Unfold.lean`.

**Status**: proved with the standard axioms only; no `sorry`.  Definitions for review:
`FinDist.setSum`, `EventGameForm.hullStaged`.
-/

namespace SafeAgents


section Hull

open Pointwise

variable {S : GameSig} {X K V α : Type} [Field K] [LinearOrder K] [AddCommGroup V]
  [Module K V]

/-- the weighted Minkowski sum over the listed points of non-zero weight:
`∑_{(a, w) listed, w ≠ 0} w • f(a)`, one term per entry of the list (a set-valued expectation;
the sets are added pointwise, `A + B = {u + v | u ∈ A, v ∈ B}`).

* `K`: the scalars, the weights
* `V`: the vector space in which the sets lie
* `α`: the points of the weighted list
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: `V` is a vector space over
  the field `K` (the order is not read here)
* `d`: the weighted list
* `f`: the set of values of each point

The result is a set in `V`. -/
def FinDist.setSum (d : FinDist K α) (f : α → Set V) : Set V :=
  ((d.entries.filter fun p => p.2 ≠ 0).map fun p => p.2 • f p.1).sum

/-- `setSum` reads `f` on the charged points only: two set functions that agree where `d` has
non-zero weight give the same sum.

* `K`, `V`, `α`: the weights, the vector space and the points, as in `FinDist.setSum`
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: as in `FinDist.setSum`
* `d`: the weighted list
* `f`, `g`: the two set functions
* `h`: `f a = g a` at every point `a` that `d` charges (lists with non-zero weight)

The result is the equation `d.setSum f = d.setSum g`. -/
theorem FinDist.setSum_congr (d : FinDist K α) (f g : α → Set V)
    (h : ∀ a, d.Charges a → f a = g a) : d.setSum f = d.setSum g := by
  unfold FinDist.setSum
  congr 1
  apply List.map_congr_left
  intro p hp
  obtain ⟨hp1, hp2⟩ := List.mem_filter.1 hp
  rw [h p.1 ⟨p.2, hp1, by simpa using hp2⟩]

/-- the set-valued staged recursion with contribution `cm` per move.  The value of a state is a
set of vectors: after the draw the weighted sum over `G.pre x`; at the action the convex hull of
the union over the menu (a mover in `free`), or the weighted sum over the policy `π` (any other
mover); at the landing the weighted sum over `G.land e y a` of `{cm m} + v x′`.

* `S`, `X`, `K`: the signature, the states and the scalars of the game form
* `V`: the vector space of the values
* `[Field K]`, `[LinearOrder K]`: the field of the weights and the order of `convexHull`
* `[AddCommGroup V]`, `[Module K V]`: `V` is a vector space over `K`
* `G`: the game form
* `free`: the movers whose actions are free (convex hull) rather than drawn from `π`
* `π`: the profile of the movers not in `free`
* `cm`: the vector that each move `m = ⟨x, e, y, a, x′⟩` contributes

The result is a `Staged G (Set V) (Set V) (Set V)`, all three stages valued in sets. -/
def EventGameForm.hullStaged (G : EventGameForm S X K) (free : S.M → Bool) (π : Profile S K)
    (cm : Move S X → V) : EventGameForm.Staged G (Set V) (Set V) (Set V) where
  draw x q := (G.pre x).setSum fun p => q p.1 p.2
  act _ e y q :=
    if free (S.owner e) then convexHull K (⋃ a ∈ G.menuAt e y, q a)
    else (π e (G.infoAt e y)).setSum q
  land x e y a v := (G.land e y a).setSum fun x' => {cm ⟨x, e, y, a, x'⟩} + v x'

/-- every stage reads its argument on the support only, if the profile charges menu actions
only; so the defining equation `Staged.value_eq` applies.

* `S`, `X`, `K`, `V`: the signature, the states, the scalars and the vector space of the values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: as in `hullStaged`
* `G`: the game form
* `free`: the movers whose actions are free
* `π`: the profile of the other movers
* `cm`: the contribution of each move
* `hπ`: the profile charges only actions of the menu (`OnMenu`)

The result is `(G.hullStaged free π cm).Local`: each of the three stages reads its argument at
the charged draws, actions and landing states only. -/
theorem EventGameForm.hullStaged_local (G : EventGameForm S X K) (free : S.M → Bool)
    (π : Profile S K) (cm : Move S X → V) (hπ : π.OnMenu) : (G.hullStaged free π cm).Local where
  draw x q q' h := FinDist.setSum_congr _ _ _ fun p hp => h p hp
  act x e y q q' h := by
    simp only [EventGameForm.hullStaged]
    split_ifs
    · congr 1
      exact Set.iUnion₂_congr h
    · exact FinDist.setSum_congr _ _ _ fun a ha => h a (hπ e _ a ha)
  land x e y a v v' h :=
    FinDist.setSum_congr (G.land e y a) (fun x' => {cm ⟨x, e, y, a, x'⟩} + v x')
      (fun x' => {cm ⟨x, e, y, a, x'⟩} + v' x') fun x' hx' => by rw [h x' hx']

end Hull

end SafeAgents
