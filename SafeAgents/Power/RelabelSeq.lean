import SafeAgents.Power.RelabelLinear

/-!
# The capability of a waypoint sequence along maps of models (plan task 3.3)

The second file of the technical layer under the invariance of the metrics under relabelling
(after `SafeAgents/Power/RelabelLinear.lean`): the capability of a waypoint-sequence goal,
`seqCap`, along maps of event types, of actions and of states that carry the laws of one model
to those of another (`seqCap_map`).  The legs of the two sequences correspond one by one: the
law of one move under the policy of a leg is carried, and the cells agree along the map of
states.  The maps need not be bijections.
-/

namespace SafeAgents

section Helpers

variable {K : Type} [Semiring K]

/-- a density on the new points, after an image: `g · (p_* d) = p_* ((g ∘ p) · d)`

* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring
* `α`, `β`: the old and the new points
* `p`: the map of points
* `g`: the density on the new points
* `d`: the measure

The result is
`Meas.reweight g (Meas.map p d) = Meas.map p (Meas.reweight (fun a => g (p a)) d)`. -/
private theorem meas_reweight_map' {α β : Type} (p : α → β) (g : β → K) (d : Meas K α) :
    Meas.reweight g (Meas.map p d) = Meas.map p (Meas.reweight (fun a => g (p a)) d) := by
  unfold Meas.reweight
  rw [show Meas.bind (Meas.map p d) (fun a => Finsupp.single a (g a))
      = Meas.bind d fun a => Finsupp.single (p a) (g (p a)) from Meas.expect_map p d _]
  simp only [Meas.map_eq_bind, Meas.bind_assoc]
  congr 1
  funext a
  rw [← Meas.map_eq_bind]
  exact (Finsupp.mapDomain_single).symm

/-- two lists related entry by entry have, at every index, both no entry or related entries

* `α`, `β`: the entries of the two lists
* `R`: the relation between the entries
* `l`, `l'`: the two lists
* `h`: the lists are related entry by entry
* `j`: the index

The result is: `l[j]?` and `l'[j]?` are both `none`, or `some a` and `some b` with `R a b`. -/
private theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') (j : ℕ) :
    (l[j]? = none ∧ l'[j]? = none) ∨ ∃ a b, l[j]? = some a ∧ l'[j]? = some b ∧ R a b := by
  induction h generalizing j with
  | nil => exact Or.inl ⟨by simp, by simp⟩
  | cons hab _ ih =>
    cases j with
    | zero => exact Or.inr ⟨_, _, by simp, by simp, hab⟩
    | succ j => simpa using ih j

end Helpers

namespace EventGameForm

variable {S S' : GameSig} {X X' K D : Type}

/-- **the capability of a waypoint sequence along maps**: if the terminal flags, the ranks and
the waypoint flags of a second model are carried from the first along maps of event types,
actions and states, the weights and the boundary values agree along them, and the legs
correspond one by one (the law of one move under the policy of the leg is carried, and the cells
agree along the map of states), the two capabilities agree along the map of states.

* `hw`, `hcont`: `∀ (m : Move S X), w' (Move.map E A f m) = w m`; `∀ (x : X) (j : ℕ), cont' (f x) j
  = cont x j`
* `S`, `S'`, `X`, `X'`: the signatures and the states of the two models
* `K`, `D`: the scalars and the laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `G`, `G'`: the two game forms
* `E`, `A`, `f`: the maps of event types, of actions and of states
* `hterm`: `f x` is terminal iff `x` is
* `hrank`: the rank of `f x` is the rank of `x`
* `hwp`: the waypoint flags agree along the maps
* `w`, `w'`: the weights of the moves, with `hw`: equal at a move and its image
* `legs`, `legs'`: the legs of the two sequences (a state policy and a cell each)
* `hlegs`: the legs correspond one by one: the law of one move under the policy of the second
  leg at `f x` denotes the image of the law under the policy of the first at `x`, and the cell of
  the second at `f x` is the cell of the first at `x`
* `cont`, `cont'`: the boundary values, with `hcont`: `cont' (f x) j = cont x j`
* `x`: the state

The result is `G'.seqCap w' legs' cont' (f x) = G.seqCap w legs cont x`. -/
theorem seqCap_map [Semiring K] (G : EventGameForm S X K D) (G' : EventGameForm S' X' K D)
    (E : S.E → S'.E) (A : S.A → S'.A) (f : X → X')
    (hterm : ∀ x, G'.isTerminal (f x) = G.isTerminal x)
    (hrank : ∀ x, G'.rank (f x) = G.rank x) (hwp : ∀ e y, G'.wp (E e) (f y) = G.wp e y)
    {w : Move S X → K} {w' : Move S' X' → K} (hw : ∀ m, w' (m.map E A f) = w m)
    {legs : List (Leg S X K)} {legs' : List (Leg S' X' K)}
    (hlegs : List.Forall₂ (fun l l' =>
      (∀ x, (G'.moveLaw l'.1 (f x)).toFinsupp
        = Meas.map (Move.map E A f) (G.moveLaw l.1 x).toFinsupp) ∧ ∀ x, l'.2 (f x) = l.2 x)
      legs legs')
    {cont : X → ℕ → K} {cont' : X' → ℕ → K} (hcont : ∀ x j, cont' (f x) j = cont x j) (x : X) :
    G'.seqCap w' legs' cont' (f x) = G.seqCap w legs cont x := by
  unfold seqCap
  refine linSolve_map (fun s : X × ℕ => (f s.1, s.2)) (fun s => hrank s.1) (fun s => ?_)
    (fun s => ?_) (x, 0)
  · simp only [seqConst, hlegs.length_eq, hterm, hcont]
  · obtain ⟨x, j⟩ := s
    show (G'.seqKernel w' legs' (f x, j)).toFinsupp
      = Meas.map (fun s : X × ℕ => (f s.1, s.2)) (G.seqKernel w legs (x, j)).toFinsupp
    rcases forall₂_getElem? hlegs j with ⟨hl, hl'⟩ | ⟨l, l', hl, hl', hm, hc⟩
    · simp only [seqKernel, hl, hl', FinDist.toFinsupp_zero]
      exact (Finsupp.mapDomain_zero).symm
    · simp only [seqKernel, hl, hl', moveLawAt, FinDist.toFinsupp_map,
        FinDist.toFinsupp_reweight]
      rw [hm, meas_reweight_map', meas_reweight_map', Meas.map_map, Meas.map_map]
      simp only [Function.comp_def, hw]
      simp only [Move.map, hwp, hc]

end EventGameForm

end SafeAgents
