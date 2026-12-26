import Trial.Power.TrajCountGraph
import Trial.Power.TrajCountReal

/-!
# Trial: the weighted trajectory count on a tree is the count of the state goals (task 3.2 (b))

The special case of the agreement theorem in the plan's task 3.2 (b) and Section 5.6: "for the goal
set of all trajectories on a tree, under Assumption T and with volume 1", the weighted trajectory
count `V_h` and the EMPO paper's individual power `I_h` agree, as `2^(I_h) = V_h`.  The paper's
goals are sets of states; on a tree a trajectory from the root is known from its last state, so the
goal set of all trajectories is the set of the goals `{s}`, one for each state.

* **Definitions, for review** (plan rule 37): `GoalSet.statePoints` (the goals `{s}`, one for each
  state of positive importance) and `HumanModel.OneTargetAt` (Assumption T for these goals: while
  `h` aims at `{s}`, a step towards `s` is taken as if `h` aimed at the state after this step).
  The tree is `EventGameForm.WaypointTree` (`Trial/Power/TrajCountGraph.lean`).
* **The special case for a contribution function `κ`** (`HumanModel.trajCount_tree_of`): the count
  at a state `x` of the tree is `∑_s κ(Ψ({s})/p₀, C_h({s})(x))`, the sum over the state goals.  The
  forms with an exponent, and `2^(I_h) = V_h`, are in `Trial/Power/TrajCountPower.lean`.

**Status**: every theorem is proved in Lean, with the standard axioms only; the statements stay
in `Trial/` because the definitions are for review.
-/

namespace SafeAgents

variable {S : GameSig} {X K F : Type}

/-- **The state goals at the finest resolution**: the goals `{s}`, one for each state `s` of
positive importance, each with its state as its label and its one aim, and with the volume
`Ψ({s})/p₀` of the cell `{s}`.  These are goals of the EMPO paper's kind (sets of states, attained
at the first visit); with the volume 1 they are unweighted.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Field K]`, `[LinearOrder K]`: the scalars, with the order in which positivity is decided
* `[DecidableEq X]`: equality of states is decidable
* `W`: the world model, read for its importance measure Ψ only
* `p₀`: the reference mass

The result is a listed goal set. -/
def GoalSet.statePoints [Field K] [LinearOrder K] [DecidableEq X] (W : WorldModel S X K) (p₀ : K) :
    GoalSet X X X K :=
  GoalSet.listed W.posStates (fun s y => decide (y = s)) fun s => W.importance.weight s / p₀

/-- the capability for the state goal `{s}` with the boundary values 0, under the closed policy in
which `h` aims at `s` (a device).

* `S`, `X`, `K`, `F`: the signature, the states, the scalars and the goal families of the record
* `[Semiring K]`: the scalars form a semiring
* `[DecidableEq X]`: equality of states is decidable
* `H`: the record, whose aims are the states
* `G`: the event game form
* `w`: the weight of every move
* `π`: the profile of the modeller's own movers
* `h`: the human
* `s`: the state of the goal
* `x`: the start

The result is a scalar. -/
noncomputable def HumanModel.stateCap [Semiring K] [DecidableEq X] (H : HumanModel S F X X K)
    (G : EventGameForm S X K) (w : Move S X → K) (π : Profile S K) (h : S.M) (s x : X) : K :=
  G.gac w (H.aimed G π h s) (fun y => decide (y = s)) (fun _ => 0) x

/-- **Assumption T for the state goals, below `x₀`**: while `h` aims at the state `s`, the weight of
the step from `x` to a next waypoint `a` through which `s` is reached is the step capability
`q_h(a | x)`, the weight of this step while `h` aims at `a`.  So the behaviour on the way to `s`
depends on the next target only and not on the later ones; it is the reading, for the goals `{s}`,
of "one target at a time" (ruling 19), and the general form of `RoundModel.AssumptionT`.

* `S`, `X`, `K`, `F`: the signature, the states, the scalars and the goal families of the record
* `[Semiring K]`: the scalars form a semiring
* `H`: the record, whose aims are the states
* `G`: the event game form
* `w`: the weight of every move
* `π`: the profile of the modeller's own movers
* `h`: the human
* `x₀`: the start; only states reached from it are read

The result is a proposition. -/
def HumanModel.OneTargetAt [Semiring K] (H : HumanModel S F X X K) (G : EventGameForm S X K)
    (w : Move S X → K) (π : Profile S K) (h : S.M) (x₀ : X) : Prop :=
  ∀ x a s, G.WaypointReach x₀ x → G.IsNextWaypoint x a → G.WaypointReach a s →
    G.nextWaypointAt w (H.aimed G π h s) x a = H.aimStep G w π h x a

/-! ## The recursion of the capabilities for the state goals -/

section Steps

variable [Field K] [LinearOrder K] [DecidableEq X] {H : HumanModel S F X X K}
  {W : WorldModel S X K} {w : Move S X → K} {π : Profile S K} {h : S.M} {p₀ : K} {x₀ : X}

omit [LinearOrder K] in
/-- the capability for the goal `{x}` at `x` is 1.

* `[Field K]`, `[DecidableEq X]`: `K` is a field; equality in `X` can be decided
* `S`, `X`, `K`, `F`: the signature, the states, the scalars and the goal families of the record
* `H`, `W`, `w`, `π`, `h`: the record, the world model, the weight of every move, the profile of the
  own movers and the human (implicit)
* `x`: the state

The result is `H.stateCap W.toEventGameForm w π h x x = 1`. -/
theorem HumanModel.stateCap_self (x : X) : H.stateCap W.toEventGameForm w π h x x = 1 := by
  simp [HumanModel.stateCap, EventGameForm.gac]

/-- a state reached from `x₀` has positive importance, if these states have the importance `p₀ > 0`.

* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X]`: `K` is a field; `K` is linearly ordered;
  equality in `X` can be decided
* `S`, `X`, `K`: the signature, the states and the scalars
* `W`, `p₀`, `x₀`: the world model, the reference mass and the start (implicit)
* `hp₀`: `0 < p₀`
* `hvol`: every state reached from `x₀` has the importance `p₀`
* `a`: the state (implicit)
* `ha`: `a` is reached from `x₀`

The result is `a ∈ W.posStates.toFinset`. -/
theorem WorldModel.mem_posStates_of_reach (hp₀ : 0 < p₀)
    (hvol : ∀ a, W.toEventGameForm.WaypointReach x₀ a → W.importance.weight a = p₀) {a : X}
    (ha : W.toEventGameForm.WaypointReach x₀ a) : a ∈ W.posStates.toFinset :=
  List.mem_toFinset.2 (W.mem_posStates.2 (by rw [hvol a ha]; exact hp₀))

/-- **One step of the capability for a state goal**, as a sum over the states of positive
importance: for `x` reached from `x₀` and `s ≠ x`, `C({s})(x) = ∑_a q_s(a | x) C({s})(a)`, with
`q_s` the kernel to the next waypoint while `h` aims at `s`.

* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X]`: `K` is a field; `K` is linearly ordered;
  equality in `X` can be decided
* `S`, `X`, `K`, `F`: the signature, the states, the scalars and the goal families of the record
* `H`, `W`, `w`, `π`, `h`, `p₀`, `x₀`: the record, the world model, the weight of every move, the
  profile of the own movers, the human, the reference mass and the start (implicit)
* `hp₀`: `0 < p₀`
* `hG`: the rank law
* `hσ`: every aimed policy charges menu actions only
* `hvol`: every state reached from `x₀` has the importance `p₀`
* `s`, `x`: the state of the goal and the current state (implicit)
* `hx`: `x` is reached from `x₀`
* `hsx`: `x ≠ s`

The result is that equation. -/
theorem HumanModel.stateCap_step (hp₀ : 0 < p₀) (hG : W.toEventGameForm.RankLaw)
    (hσ : ∀ a, (H.aimed W.toEventGameForm π h a).OnMenu W.toEventGameForm)
    (hvol : ∀ a, W.toEventGameForm.WaypointReach x₀ a → W.importance.weight a = p₀) {s x : X}
    (hx : W.toEventGameForm.WaypointReach x₀ x) (hsx : x ≠ s) :
    H.stateCap W.toEventGameForm w π h s x = ∑ a ∈ W.posStates.toFinset,
      W.toEventGameForm.nextWaypointAt w (H.aimed W.toEventGameForm π h s) x a *
        H.stateCap W.toEventGameForm w π h s a := by
  unfold HumanModel.stateCap
  rw [W.toEventGameForm.gac_zero_eq_nextWaypointAt hG w _ (hσ s) _ (by simpa using hsx)]
  refine Finset.sum_subset (fun a ha => ?_) fun a _ ha => ?_
  · exact WorldModel.mem_posStates_of_reach hp₀ hvol (Relation.ReflTransGen.tail hx
      (W.toEventGameForm.isNextWaypoint_of_ne_zero hG w _ (hσ s) x a
        (Finsupp.mem_support_iff.1 ha)))
  · beta_reduce
    rw [Finsupp.notMem_support_iff.1 ha, zero_smul]

omit [LinearOrder K] in
/-- **At most one term of the step is not 0**, on a tree.

* `[Field K]`, `[DecidableEq X]`: `K` is a field; equality in `X` can be decided
* `S`, `X`, `K`, `F`: the signature, the states, the scalars and the goal families of the record
* `H`, `W`, `w`, `π`, `h`, `x₀`: as in `HumanModel.stateCap_step` (implicit)
* `hG`: the rank law
* `hσ`: every aimed policy charges menu actions only
* `hT`: the waypoints from `x₀` form a tree
* `s`, `x`: the state of the goal and the current state (implicit)
* `hx`: `x` is reached from `x₀`
* `a`, `b`: two states
* `ha`, `hb`: the terms at `a` and at `b` are not 0

The result is `a = b`. -/
theorem HumanModel.stateCap_step_unique (hG : W.toEventGameForm.RankLaw)
    (hσ : ∀ a, (H.aimed W.toEventGameForm π h a).OnMenu W.toEventGameForm)
    (hT : W.toEventGameForm.WaypointTree x₀) {s x : X}
    (hx : W.toEventGameForm.WaypointReach x₀ x) (a b : X)
    (ha : W.toEventGameForm.nextWaypointAt w (H.aimed W.toEventGameForm π h s) x a *
      H.stateCap W.toEventGameForm w π h s a ≠ 0)
    (hb : W.toEventGameForm.nextWaypointAt w (H.aimed W.toEventGameForm π h s) x b *
      H.stateCap W.toEventGameForm w π h s b ≠ 0) : a = b :=
  hT.next_unique hG hx
    (W.toEventGameForm.isNextWaypoint_of_ne_zero hG w _ (hσ s) x a (left_ne_zero_of_mul ha))
    (W.toEventGameForm.isNextWaypoint_of_ne_zero hG w _ (hσ s) x b (left_ne_zero_of_mul hb))
    (W.toEventGameForm.waypointReach_of_gac_ne_zero hG w _ (hσ s) s a (right_ne_zero_of_mul ha))
    (W.toEventGameForm.waypointReach_of_gac_ne_zero hG w _ (hσ s) s b (right_ne_zero_of_mul hb))

/-- the capabilities for the state goals satisfy a predicate that holds at 0, at 1, at products and
at the step capabilities, on a tree under Assumption T.

* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X]`: `K` is a field; `K` is linearly ordered;
  equality in `X` can be decided
* `S`, `X`, `K`, `F`: the signature, the states, the scalars and the goal families of the record
* `H`, `W`, `w`, `π`, `h`, `p₀`, `x₀`: as in `HumanModel.stateCap_step` (implicit)
* `hp₀`, `hG`, `hσ`, `hT`: as in `HumanModel.stateCap_step_unique`, with `0 < p₀`
* `hA`: Assumption T for the state goals below `x₀`
* `hvol`: every state reached from `x₀` has the importance `p₀`
* `Q`: the predicate (implicit)
* `hQ0`, `hQ1`, `hQm`, `hQq`: `Q` holds at 0, at 1, at products and at the step capabilities
* `s`, `x`: the state of the goal and the current state
* `hx`: `x` is reached from `x₀`

The result is `Q (H.stateCap W.toEventGameForm w π h s x)`. -/
theorem HumanModel.stateCap_pred (hp₀ : 0 < p₀) (hG : W.toEventGameForm.RankLaw)
    (hσ : ∀ a, (H.aimed W.toEventGameForm π h a).OnMenu W.toEventGameForm)
    (hT : W.toEventGameForm.WaypointTree x₀) (hA : H.OneTargetAt W.toEventGameForm w π h x₀)
    (hvol : ∀ a, W.toEventGameForm.WaypointReach x₀ a → W.importance.weight a = p₀)
    {Q : K → Prop} (hQ0 : Q 0) (hQ1 : Q 1) (hQm : ∀ a b, Q a → Q b → Q (a * b))
    (hQq : ∀ x a, Q (H.aimStep W.toEventGameForm w π h x a)) (s x : X)
    (hx : W.toEventGameForm.WaypointReach x₀ x) : Q (H.stateCap W.toEventGameForm w π h s x) := by
  obtain ⟨N, hN⟩ : ∃ N, W.rank x = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    by_cases hxs : x = s
    · rw [hxs, HumanModel.stateCap_self]
      exact hQ1
    rw [HumanModel.stateCap_step hp₀ hG hσ hvol hx hxs]
    by_cases hex : ∃ a ∈ W.posStates.toFinset,
        W.toEventGameForm.nextWaypointAt w (H.aimed W.toEventGameForm π h s) x a *
          H.stateCap W.toEventGameForm w π h s a ≠ 0
    · obtain ⟨a, haP, ha⟩ := hex
      rw [Finset.sum_eq_single_of_mem a haP fun b _ hba => by
        by_contra hb
        exact hba (HumanModel.stateCap_step_unique hG hσ hT hx b a hb ha)]
      have hn := W.toEventGameForm.isNextWaypoint_of_ne_zero hG w _ (hσ s) x a
        (left_ne_zero_of_mul ha)
      rw [hA x a s hx hn (W.toEventGameForm.waypointReach_of_gac_ne_zero hG w _ (hσ s) s a
        (right_ne_zero_of_mul ha))]
      exact hQm _ _ (hQq x a) (ih (W.rank a) (by rw [← hN]; exact hn.rank_lt hG) a
        (Relation.ReflTransGen.tail hx hn) rfl)
    · rw [Finset.sum_eq_zero fun a haP => by
        by_contra hne
        exact hex ⟨a, haP, hne⟩]
      exact hQ0

end Steps

/-! ## The special case of the agreement theorem -/

/-- **The count on a tree is the count of the state goals, for a contribution function `κ`**: if the
waypoints from `x₀` form a tree, Assumption T holds for the state goals below `x₀`, and every state
reached from `x₀` has the volume 1 (`Ψ({a}) = p₀`), then at every state `x` reached from `x₀` the
weighted trajectory count is `∑_s κ(Ψ({s})/p₀, C_h({s})(x))` over the states `s` of positive
importance, with the boundary values 0.  `κ` must be 0 at the capability 0, 1 at `(1, 1)`, and
multiplicative in the capability at the volume 1 where `Q` holds.

* `hp₀`, `hQ0`, `hQ1`, `hQm`: `0 < p₀`; `Q 0`; `Q 1`; `∀ (a b : K), Q a → Q b → Q (a * b)`
* `hQq`: `∀ (x a : X), Q (H.aimStep (W.toEventGameForm (WaitLaw K)) w π h x a)`
* `S`, `X`, `K`, `F`: the signature, the states, the scalars and the goal families of the record
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X]`: the scalars with an order, and decidable
  equality of states
* `H`: the record, whose aims are the states
* `W`: the world model
* `w`: the weight of every move (the discounting)
* `π`: the profile of the modeller's own movers
* `h`: the human
* `κ`: the contribution function
* `p₀`: the reference mass (implicit), `hp₀`: `0 < p₀`
* `hG`: the rank law of `W`
* `hσ`: every aimed policy charges menu actions only
* `x₀`: the root (implicit)
* `hT`: the waypoints from `x₀` form a tree
* `hA`: Assumption T for the state goals below `x₀`
* `hvol`: every state reached from `x₀` has the importance `p₀`
* `Q`: a predicate on scalars (implicit) with `hQ0`, `hQ1`, `hQm`, `hQq`: it holds at 0, at 1, at
  products and at the step capabilities
* `hκ0`, `hκ1`, `hκm`: the three conditions on `κ`
* `x`: the state
* `hx`: `x` is reached from `x₀`

The result is the equality of the sum with `H.trajCount W w π h κ p₀ x`. -/
theorem HumanModel.trajCount_tree_of [Field K] [LinearOrder K] [DecidableEq X]
    (H : HumanModel S F X X K) (W : WorldModel S X K) (w : Move S X → K) (π : Profile S K)
    (h : S.M) (κ : K → K → K) {p₀ : K} (hp₀ : 0 < p₀) (hG : W.toEventGameForm.RankLaw)
    (hσ : ∀ a, (H.aimed W.toEventGameForm π h a).OnMenu W.toEventGameForm) {x₀ : X}
    (hT : W.toEventGameForm.WaypointTree x₀) (hA : H.OneTargetAt W.toEventGameForm w π h x₀)
    (hvol : ∀ a, W.toEventGameForm.WaypointReach x₀ a → W.importance.weight a = p₀)
    {Q : K → Prop} (hQ0 : Q 0) (hQ1 : Q 1) (hQm : ∀ a b, Q a → Q b → Q (a * b))
    (hQq : ∀ x a, Q (H.aimStep W.toEventGameForm w π h x a)) (hκ0 : ∀ μ, κ μ 0 = 0)
    (hκ1 : κ 1 1 = 1) (hκm : ∀ a b, Q a → Q b → κ 1 (a * b) = κ 1 a * κ 1 b) (x : X)
    (hx : W.toEventGameForm.WaypointReach x₀ x) :
    (W.posStates.map fun s => κ (W.importance.weight s / p₀)
        (H.stateCap W.toEventGameForm w π h s x)).sum = H.trajCount W w π h κ p₀ x := by
  obtain ⟨N, hN⟩ : ∃ N, W.rank x = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    have hμ : ∀ a, W.toEventGameForm.WaypointReach x₀ a → W.importance.weight a / p₀ = 1 :=
      fun a ha => by rw [hvol a ha, div_self hp₀.ne']
    -- the step capability towards a state that is no next waypoint is 0
    have hq0 : ∀ a, ¬ W.toEventGameForm.IsNextWaypoint x a →
        H.aimStep W.toEventGameForm w π h x a = 0 := fun a ha => by
      by_contra hne
      exact ha (W.toEventGameForm.isNextWaypoint_of_ne_zero hG w _ (hσ a) x a hne)
    -- one term of the step, read through `κ`
    have hterm : ∀ s a, κ (W.importance.weight s / p₀)
        (W.toEventGameForm.nextWaypointAt w (H.aimed W.toEventGameForm π h s) x a *
          H.stateCap W.toEventGameForm w π h s a) =
        κ 1 (H.aimStep W.toEventGameForm w π h x a) *
          κ (W.importance.weight s / p₀) (H.stateCap W.toEventGameForm w π h s a) := by
      intro s a
      by_cases hC : H.stateCap W.toEventGameForm w π h s a = 0
      · rw [hC, mul_zero, hκ0, mul_zero]
      have has := W.toEventGameForm.waypointReach_of_gac_ne_zero hG w _ (hσ s) s a hC
      by_cases hn : W.toEventGameForm.IsNextWaypoint x a
      · have hxa : W.toEventGameForm.WaypointReach x₀ a := Relation.ReflTransGen.tail hx hn
        rw [hA x a s hx hn has, hμ s (Relation.ReflTransGen.trans hxa has)]
        exact hκm _ _ (hQq x a) (HumanModel.stateCap_pred hp₀ hG hσ hT hA hvol hQ0 hQ1 hQm hQq
          s a hxa)
      · have h0 : W.toEventGameForm.nextWaypointAt w (H.aimed W.toEventGameForm π h s) x a = 0 := by
          by_contra hne
          exact hn (W.toEventGameForm.isNextWaypoint_of_ne_zero hG w _ (hσ s) x a hne)
        rw [h0, zero_mul, hκ0, hq0 a hn, hκ0, zero_mul]
    have hxP : x ∈ W.posStates.toFinset := WorldModel.mem_posStates_of_reach hp₀ hvol hx
    rw [H.trajCount_eq W w π h κ p₀ hG hσ hκ0 x, ← List.sum_toFinset _ W.posStates_nodup,
      ← List.sum_toFinset _ W.posStates_nodup, ← Finset.add_sum_erase _ _ hxP,
      HumanModel.stateCap_self, hμ x hx, hκ1]
    congr 1
    have hstep : ∀ s ∈ W.posStates.toFinset.erase x, κ (W.importance.weight s / p₀)
        (H.stateCap W.toEventGameForm w π h s x) = ∑ a ∈ W.posStates.toFinset,
          κ 1 (H.aimStep W.toEventGameForm w π h x a) *
            κ (W.importance.weight s / p₀) (H.stateCap W.toEventGameForm w π h s a) := by
      intro s hs
      rw [HumanModel.stateCap_step hp₀ hG hσ hvol hx (Finset.ne_of_mem_erase hs).symm,
        map_sum_of_atMostOne (κ (W.importance.weight s / p₀)) (hκ0 _) _ _
          fun a _ b _ ha hb => HumanModel.stateCap_step_unique hG hσ hT hx a b ha hb]
      exact Finset.sum_congr rfl fun a _ => hterm s a
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum]
    by_cases hn : W.toEventGameForm.IsNextWaypoint x a
    · have hxa : W.toEventGameForm.WaypointReach x₀ a := Relation.ReflTransGen.tail hx hn
      have hlt := hn.rank_lt hG
      have hxa0 : H.stateCap W.toEventGameForm w π h x a = 0 := by
        by_contra hne
        have := EventGameForm.WaypointReach.rank_le hG
          (W.toEventGameForm.waypointReach_of_gac_ne_zero hG w _ (hσ x) x a hne)
        omega
      rw [← ih (W.rank a) (by rw [← hN]; exact hlt) a hxa rfl,
        ← List.sum_toFinset _ W.posStates_nodup, ← Finset.add_sum_erase _ _ hxP, hxa0, hκ0,
        zero_add]
      show _ = κ (W.importance.weight a / p₀) (H.aimStep W.toEventGameForm w π h x a) * _
      rw [hμ a hxa]
    · show _ = κ (W.importance.weight a / p₀) (H.aimStep W.toEventGameForm w π h x a) * _
      rw [hq0 a hn, hκ0, hκ0, zero_mul, zero_mul]

end SafeAgents
