import Trial.Power.RelabelModels
import SafeAgents.Power.TrajCount
import SafeAgents.Power.RelabelWaypoint

/-!
# The weighted trajectory count is invariant under relabelling (plan task 3.3)

The count of the general layer, `HumanModel.trajCount` of `SafeAgents/Power/TrajCount.lean` (the
solution of `V = 1 + K_h V` for the count kernel at the finest resolution, plan task 3.2 (b)),
has the states as aims.  A relabelling of the model therefore renames the aims along the
bijection of the states itself.  Renamed here: movers, event types, information states, actions,
states (with them the aims) and the goal labels of the record.

* Carried: the states of positive importance (`posStates_map`), the step capability towards one
  state (`aimStep_eq`), the weight of one step of the count kernel (`trajStep_eq`).
* The count: `HumanModel.RelabelledAlong.trajCount_eq`, for every contribution function `κ` and
  every reference mass; the weights of the moves of a rule family invariant under relabelling are
  carried (`RuleFamily.RelabelInvariant.weight_eq`), so the count with the discounting of such a
  family is invariant (`trajCount_rule_eq`).

Nothing here is a new meaning-carrying definition.
-/

namespace SafeAgents

variable {S S' : GameSig} {X X' Γ Γ' K : Type}

/-! ### The states of positive importance -/

/-- the importance of the image of a state is that of the state

* `hW`: `WorldModel.RelabelledAlong ρ f W W'`
* `S`, `S'`, `X`, `X'`, `K`: the signatures, the states and the scalars
* `[Semiring K]`: the scalars form a semiring
* `[DecidableEq X]`, `[DecidableEq X']`: equality of states is decidable
* `ρ`, `f`: the relabelling of the signatures and the bijection of the states
* `W`, `W'`: the two world models, with `hW`: `W'` is `W` relabelled
* `a`: the state

The result is `W'.importance.weight (f a) = W.importance.weight a`. -/
theorem WorldModel.RelabelledAlong.importance_weight [Semiring K] [DecidableEq X]
    [DecidableEq X'] {ρ : S.Relabelling S'} {f : X ≃ X'} {W : WorldModel S X K}
    {W' : WorldModel S' X' K} (hW : W.RelabelledAlong ρ f W') (a : X) :
    W'.importance.weight (f a) = W.importance.weight a := by
  rw [← FinDist.toFinsupp_apply, ← FinDist.toFinsupp_apply, hW.importance,
    FinDist.toFinsupp_map]
  exact Finsupp.mapDomain_apply_of_injective f.injective _ _

/-- **the states of positive importance are carried**, in order.

* `hW`: `WorldModel.RelabelledAlong ρ f W W'`
* `S`, `S'`, `X`, `X'`, `K`: the signatures, the states and the scalars
* `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `[DecidableEq X]`, `[DecidableEq X']`: equality of states is decidable
* `ρ`, `f`: the relabelling of the signatures and the bijection of the states
* `W`, `W'`: the two world models, with `hW`: `W'` is `W` relabelled

The result is `W'.posStates = W.posStates.map f`. -/
theorem WorldModel.RelabelledAlong.posStates_map [Field K] [LinearOrder K] [DecidableEq X]
    [DecidableEq X'] {ρ : S.Relabelling S'} {f : X ≃ X'} {W : WorldModel S X K}
    {W' : WorldModel S' X' K} (hW : W.RelabelledAlong ρ f W') :
    W'.posStates = W.posStates.map f := by
  unfold WorldModel.posStates
  have hp : W'.importance.points = W.importance.points.map f := by
    rw [hW.importance]
    simp [FinDist.points, FinDist.map]
  rw [hp, List.dedup_map_of_injective f.injective, List.filter_map]
  refine congrArg (List.map f) (List.filter_congr fun a _ => ?_)
  show decide (0 < W'.importance.weight (f a)) = decide (0 < W.importance.weight a)
  rw [hW.importance_weight a]

/-! ### The step capability and the count kernel -/

namespace HumanModel.RelabelledAlong

variable {ρ : S.Relabelling S'} {γ : Γ ≃ Γ'} {f : X ≃ X'}
  {H : HumanModel S (GoalSet Γ X X K) X X K} {H' : HumanModel S' (GoalSet Γ' X' X' K) X' X' K}
  {π : Profile S K} {π' : Profile S' K}

/-- **the step capability towards one state is invariant under relabelling**.

* `hH`, `hG`, `hπ`, `hw`: `HumanModel.RelabelledAlong ρ γ f f H H'`; `EventGameForm.RelabelledAlong
  ρ f G G'`; `Profile.RelabelledAlong ρ π π'`; `∀ (m : Move S X), w' (Move.map (⇑ρ.E) (⇑ρ.A) (⇑f) m)
  = w m`
* `S`, `S'`, `X`, `X'`, `Γ`, `Γ'`, `K`: the signatures, the states, the goal labels and the
  scalars
* `[Semiring K]`: the scalars form a semiring
* `ρ`, `γ`, `f`: the relabelling of the signatures and the bijections of the goal labels and of
  the states (which are the aims)
* `H`, `H'`: the two records, with `hH`: `H'` is `H` relabelled
* `G`, `G'`: the two game forms, with `hG`: `G'` is `G` relabelled
* `π`, `π'`: the two profiles, with `hπ`: `π'` is `π` relabelled
* `w`, `w'`: the weights of the moves, with `hw`: equal at a move and its image
* `h`: the human
* `x`, `a`: the start and the target state

The result is `H'.aimStep G' w' π' (ρ.M h) (f x) (f a) = H.aimStep G w π h x a`. -/
theorem aimStep_eq [Semiring K] (hH : H.RelabelledAlong ρ γ f f H') {G : EventGameForm S X K}
    {G' : EventGameForm S' X' K} (hG : G.RelabelledAlong ρ f G') (hπ : π.RelabelledAlong ρ π')
    {w : Move S X → K} {w' : Move S' X' → K} (hw : ∀ m, w' (m.map ρ.E ρ.A f) = w m) (h : S.M)
    (x a : X) : H'.aimStep G' w' π' (ρ.M h) (f x) (f a) = H.aimStep G w π h x a := by
  unfold HumanModel.aimStep
  rw [EventGameForm.nextWaypointAt_map G G' ρ.E ρ.A f
    (hG.moveLaw_eq (hH.aimed_relabelled hG hπ h a)) hG.rank hG.wp hw x]
  exact Finsupp.mapDomain_apply_of_injective f.injective _ _

/-- **the weight of one step of the count kernel is invariant under relabelling**.

* `hH`, `hW`, `hπ`, `hw`: `HumanModel.RelabelledAlong ρ γ f f H H'`; `WorldModel.RelabelledAlong ρ f
  W W'`; `Profile.RelabelledAlong ρ π π'`; `∀ (m : Move S X), w' (Move.map (⇑ρ.E) (⇑ρ.A) (⇑f) m) = w
  m`
* `S`, `S'`, `X`, `X'`, `Γ`, `Γ'`, `K`: the signatures, the states, the goal labels and the
  scalars
* `[Field K]`: the scalars form a field
* `[DecidableEq X]`, `[DecidableEq X']`: equality of states is decidable
* `ρ`, `γ`, `f`: the relabelling of the signatures and the bijections of the goal labels and of
  the states
* `H`, `H'`: the two records, with `hH`: `H'` is `H` relabelled
* `W`, `W'`: the two world models, with `hW`: `W'` is `W` relabelled
* `π`, `π'`: the two profiles, with `hπ`: `π'` is `π` relabelled
* `w`, `w'`: the weights of the moves, with `hw`: equal at a move and its image
* `h`: the human
* `κ`, `p₀`: the contribution function and the reference mass
* `x`, `a`: the start and the target state

The result is
`H'.trajStep W' w' π' (ρ.M h) κ p₀ (f x) (f a) = H.trajStep W w π h κ p₀ x a`. -/
theorem trajStep_eq [Field K] [DecidableEq X] [DecidableEq X']
    (hH : H.RelabelledAlong ρ γ f f H') {W : WorldModel S X K} {W' : WorldModel S' X' K}
    (hW : W.RelabelledAlong ρ f W') (hπ : π.RelabelledAlong ρ π') {w : Move S X → K}
    {w' : Move S' X' → K} (hw : ∀ m, w' (m.map ρ.E ρ.A f) = w m) (h : S.M) (κ : K → K → K)
    (p₀ : K) (x a : X) :
    H'.trajStep W' w' π' (ρ.M h) κ p₀ (f x) (f a) = H.trajStep W w π h κ p₀ x a := by
  unfold HumanModel.trajStep
  rw [hW.importance_weight a, hH.aimStep_eq hW.form hπ hw h x a]

/-- **the weighted trajectory count is invariant under relabelling**: for relabelled world
models, records and profiles, and weights that agree at a move and its image, the count of the
image of a human at the image of a state is the count of the human at the state.

* `hH`, `hW`, `hπ`, `hw`: `HumanModel.RelabelledAlong ρ γ f f H H'`; `WorldModel.RelabelledAlong ρ f
  W W'`; `Profile.RelabelledAlong ρ π π'`; `∀ (m : Move S X), w' (Move.map (⇑ρ.E) (⇑ρ.A) (⇑f) m) = w
  m`
* `S`, `S'`, `X`, `X'`, `Γ`, `Γ'`, `K`: the signatures, the states, the goal labels and the
  scalars
* `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `[DecidableEq X]`, `[DecidableEq X']`: equality of states is decidable
* `ρ`, `γ`, `f`: the relabelling of the signatures and the bijections of the goal labels and of
  the states (which are the aims)
* `H`, `H'`: the two records, with `hH`: `H'` is `H` relabelled
* `W`, `W'`: the two world models, with `hW`: `W'` is `W` relabelled
* `π`, `π'`: the two profiles, with `hπ`: `π'` is `π` relabelled
* `w`, `w'`: the weights of the moves, with `hw`: equal at a move and its image
* `h`: the human
* `κ`, `p₀`: the contribution function and the reference mass
* `x`: the state

The result is
`H'.trajCount W' w' π' (ρ.M h) κ p₀ (f x) = H.trajCount W w π h κ p₀ x`. -/
theorem trajCount_eq [Field K] [LinearOrder K] [DecidableEq X] [DecidableEq X']
    (hH : H.RelabelledAlong ρ γ f f H') {W : WorldModel S X K} {W' : WorldModel S' X' K}
    (hW : W.RelabelledAlong ρ f W') (hπ : π.RelabelledAlong ρ π') {w : Move S X → K}
    {w' : Move S' X' → K} (hw : ∀ m, w' (m.map ρ.E ρ.A f) = w m) (h : S.M) (κ : K → K → K)
    (p₀ : K) (x : X) :
    H'.trajCount W' w' π' (ρ.M h) κ p₀ (f x) = H.trajCount W w π h κ p₀ x := by
  unfold HumanModel.trajCount
  refine linSolve_map f hW.form.rank (fun _ => rfl) (fun x => ?_) x
  show (H'.trajKernel W' w' π' (ρ.M h) κ p₀ (f x)).toFinsupp
    = Meas.map f (H.trajKernel W w π h κ p₀ x).toFinsupp
  rw [← FinDist.toFinsupp_map]
  refine congrArg FinDist.toFinsupp ?_
  unfold HumanModel.trajKernel FinDist.ofFn FinDist.map
  rw [hW.posStates_map, List.map_map, List.map_map]
  refine congrArg FinDist.mk (List.map_congr_left fun a _ => ?_)
  exact congrArg (Prod.mk (f a)) (hH.trajStep_eq hW hπ hw h κ p₀ x a)

end HumanModel.RelabelledAlong

/-! ### With the discounting of a rule family -/

/-- the weight of a move under a rule family invariant under relabelling is that of its image

* `hr`, `hW`: `r.RelabelInvariant`; `WorldModel.RelabelledAlong ρ f W W'`
* `S`, `S'`, `X`, `X'`, `K`: the signatures, the states and the scalars
* `[Field K]`: the scalars form a field
* `r`: the rule family, with `hr`: it is invariant under relabelling
* `ρ`, `f`: the relabelling of the signatures and the bijection of the states
* `W`, `W'`: the two world models, with `hW`: `W'` is `W` relabelled
* `i`: the person (`none` the robot, `some h` the human `h`)
* `m`: the move

The result is the equality of the weight of `m` for `i` in `W` and of its image for the image
of `i` in `W'`. -/
theorem RuleFamily.RelabelInvariant.weight_eq [Field K] {r : RuleFamily K}
    (hr : r.RelabelInvariant) {ρ : S.Relabelling S'} {f : X ≃ X'} {W : WorldModel S X K}
    {W' : WorldModel S' X' K} (hW : W.RelabelledAlong ρ f W') (i : Option S.M) (m : Move S X) :
    (r W').weight W'.toEventGameForm (i.map ρ.M) (m.map ρ.E ρ.A f)
      = (r W).weight W.toEventGameForm i m := by
  have h := hr ρ f W W' hW i m.src
  show WaitLaw.discount ((r W').rate (i.map ρ.M) (f m.src)) ((r W').factor (i.map ρ.M) (f m.src))
      (W'.hold (m.map ρ.E ρ.A f))
    = WaitLaw.discount ((r W).rate i m.src) ((r W).factor i m.src) (W.hold m)
  rw [hW.form.hold m, h.1, h.2]

/-- **the weighted trajectory count with the discounting of a rule family is invariant under
relabelling**, for every rule family that is invariant under relabelling, in particular the
paper's (`RuleFamily.paper_relabelInvariant`): each move weighs the human's discount of its
waiting time.

* `hr`, `hH`, `hW`, `hπ`: `r.RelabelInvariant`; `HumanModel.RelabelledAlong ρ γ f f H H'`;
  `WorldModel.RelabelledAlong ρ f W W'`; `Profile.RelabelledAlong ρ π π'`
* `S`, `S'`, `X`, `X'`, `Γ`, `Γ'`, `K`: the signatures, the states, the goal labels and the
  scalars
* `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `[DecidableEq X]`, `[DecidableEq X']`: equality of states is decidable
* `r`: the rule family, with `hr`: it is invariant under relabelling
* `ρ`, `γ`, `f`: the relabelling of the signatures and the bijections of the goal labels and of
  the states (which are the aims)
* `H`, `H'`: the two records, with `hH`: `H'` is `H` relabelled
* `W`, `W'`: the two world models, with `hW`: `W'` is `W` relabelled
* `π`, `π'`: the two profiles, with `hπ`: `π'` is `π` relabelled
* `h`: the human
* `κ`, `p₀`: the contribution function and the reference mass
* `x`: the state

The result is the equality of the two counts, each with the weights
`(r W).weight W.toEventGameForm (some h)` of its model. -/
theorem HumanModel.RelabelledAlong.trajCount_rule_eq [Field K] [LinearOrder K] [DecidableEq X]
    [DecidableEq X'] {r : RuleFamily K} (hr : r.RelabelInvariant) {ρ : S.Relabelling S'}
    {γ : Γ ≃ Γ'} {f : X ≃ X'} {H : HumanModel S (GoalSet Γ X X K) X X K}
    {H' : HumanModel S' (GoalSet Γ' X' X' K) X' X' K} (hH : H.RelabelledAlong ρ γ f f H')
    {W : WorldModel S X K} {W' : WorldModel S' X' K} (hW : W.RelabelledAlong ρ f W')
    {π : Profile S K} {π' : Profile S' K} (hπ : π.RelabelledAlong ρ π') (h : S.M)
    (κ : K → K → K) (p₀ : K) (x : X) :
    H'.trajCount W' ((r W').weight W'.toEventGameForm (some (ρ.M h))) π' (ρ.M h) κ p₀ (f x)
      = H.trajCount W ((r W).weight W.toEventGameForm (some h)) π h κ p₀ x :=
  hH.trajCount_eq hW hπ (fun m => hr.weight_eq hW (some h) m) h κ p₀ x

end SafeAgents
