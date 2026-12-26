import SafeAgents.Power.TrajCountReach

/-!
# Trial: the graph of the waypoints of a game form

The possible next waypoints of a state, read from the form alone and not from a policy; the reading
of "on a tree" in the special case of the weighted trajectory count (plan, task 3.2 (b)).

* **Definitions, for review** (plan rule 37): `EventGameForm.IsNextWaypoint` (`a` can be the landing
  state of the first waypoint move from `x`), `EventGameForm.WaypointReach` (reached by steps of
  this graph), `EventGameForm.WaypointTree` (the part of the graph reached from a state `x₀` is a
  tree: no state has two predecessors).
* `EventGameForm.isNextWaypoint_of_ne_zero`: the kernel to the next waypoint charges only possible
  next waypoints; `EventGameForm.waypointReach_of_gac_ne_zero`: with the boundary values 0 a
  capability other than 0 for the goal `{s}` needs that `s` is reached.
* `EventGameForm.WaypointTree.next_unique`: in a tree at most one next waypoint of a state leads to
  a given state.

**Status**: every theorem is proved in Lean, with the standard axioms only; the statements stay
in `Trial/` because the definitions are for review.
-/

namespace SafeAgents

variable {S : GameSig} {X K D : Type}

/-- **A possible next waypoint**: some run of moves of the form starts at `x`, only its last move
is a waypoint move, and it lands at `a`.  It is the step of a trajectory of waypoints; it reads
the form (draws, menus, landings) and no policy.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Zero K]`: the weight 0
* `G`: the event game form

The result is a relation between states: the start and the next waypoint. -/
inductive EventGameForm.IsNextWaypoint [Zero K] (G : EventGameForm S X K D) : X → X → Prop
  /-- a waypoint move `m` of the form: its landing state is a next waypoint of its source

  * `m`: an element of `Move S X`
  * `hm`, `hw`: `G.IsMove m`; `G.wp m.e m.y = true` -/
  | land (m : Move S X) (hm : G.IsMove m) (hw : G.wp m.e m.y = true) :
      G.IsNextWaypoint m.src m.dst
  /-- a move `m` that is no waypoint move: a next waypoint `a` of its landing state is one of its
  source

  * `m`: an element of `Move S X`
  * `a`: a state
  * `hm`, `hw`, `h`: `G.IsMove m`; `G.wp m.e m.y = false`; `G.IsNextWaypoint m.dst a` -/
  | pass (m : Move S X) (a : X) (hm : G.IsMove m) (hw : G.wp m.e m.y = false)
      (h : G.IsNextWaypoint m.dst a) : G.IsNextWaypoint m.src a

/-- **Reached by waypoints**: some finite sequence of possible next waypoints leads from the first
state to the second (none is needed from a state to itself).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Zero K]`: the weight 0
* `G`: the event game form

The result is a relation between states. -/
def EventGameForm.WaypointReach [Zero K] (G : EventGameForm S X K D) : X → X → Prop :=
  Relation.ReflTransGen G.IsNextWaypoint

/-- **The waypoints from `x₀` form a tree**: a state that can follow two states reached from `x₀`
follows the same state.  Then a trajectory of waypoints from `x₀` is known from its last state, so
the trajectories and the states reached from `x₀` correspond.  It speaks of the landing states of
events only; the states between two waypoints are not asked to be told apart (compare `TreeShaped`,
on all histories).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Zero K]`: the weight 0
* `G`: the event game form
* `x₀`: the start state

The result is a proposition. -/
def EventGameForm.WaypointTree [Zero K] (G : EventGameForm S X K D) (x₀ : X) : Prop :=
  ∀ x x' a, G.WaypointReach x₀ x → G.WaypointReach x₀ x' → G.IsNextWaypoint x a →
    G.IsNextWaypoint x' a → x = x'

/-- a possible next waypoint has a lower rank.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `G`: the event game form (implicit)
* `hG`: the rank law of `G`
* `x`, `a`: the states (implicit)
* `h`: `a` is a possible next waypoint of `x`

The result is `G.rank a < G.rank x`. -/
theorem EventGameForm.IsNextWaypoint.rank_lt [Semiring K] {G : EventGameForm S X K D}
    (hG : G.RankLaw) {x a : X} (h : G.IsNextWaypoint x a) : G.rank a < G.rank x := by
  induction h with
  | land m hm hw => exact hG m hm
  | pass m a hm hw _ ih => exact ih.trans (hG m hm)

/-- a state reached by waypoints has at most the rank of the start.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `G`: the event game form (implicit)
* `hG`: the rank law of `G`
* `x`, `a`: the states (implicit)
* `h`: `a` is reached from `x`

The result is `G.rank a ≤ G.rank x`. -/
theorem EventGameForm.WaypointReach.rank_le [Semiring K] {G : EventGameForm S X K D}
    (hG : G.RankLaw) {x a : X} (h : G.WaypointReach x a) : G.rank a ≤ G.rank x := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact (hbc.rank_lt hG).le.trans ih

/-- **The kernel to the next waypoint charges only possible next waypoints**, for a policy on the
menus.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Semiring K]`: the scalars form a semiring
* `G`: the event game form
* `hG`: the rank law of `G`
* `w`: the weight of each move
* `σ`: the state policy
* `hσ`: `σ` charges only menu actions
* `x`, `a`: the start and the landing state
* `ha`: the kernel gives `a` a weight other than 0

The result is `G.IsNextWaypoint x a`. -/
theorem EventGameForm.isNextWaypoint_of_ne_zero [Semiring K] (G : EventGameForm S X K)
    (hG : G.RankLaw) (w : Move S X → K) (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (x a : X)
    (ha : G.nextWaypointAt w σ x a ≠ 0) : G.IsNextWaypoint x a := by
  obtain ⟨N, hN⟩ : ∃ N, G.rank x = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    by_contra hnot
    apply ha
    rw [G.nextWaypointAt_eq hG w σ hσ x, ← FinDist.expect_toFinsupp, ← Meas.bind_eq_expect,
      Meas.bind_apply]
    have hz : ∀ m ∈ (G.moveLawAt w σ x).toFinsupp.support,
        (if G.wp m.e m.y then Meas.pure m.dst else G.nextWaypointAt w σ m.dst) a = (0 : K) := by
      intro m hm
      obtain ⟨hsrc, hmv, -⟩ := G.moveLawAt_charges hσ (FinDist.charges_of_mem_support hm)
      have hlt := hG m hmv
      rw [hsrc] at hlt
      by_contra hne
      apply hnot
      cases hwp : G.wp m.e m.y with
      | true =>
        rw [hwp] at hne
        have hd : m.dst = a := by
          by_contra hd
          exact hne (by simp [Meas.pure, hd])
        rw [← hd, ← hsrc]
        exact .land m hmv hwp
      | false =>
        rw [hwp] at hne
        rw [← hsrc]
        exact .pass m a hmv hwp
          (ih (G.rank m.dst) (by rw [← hN]; exact hlt) (x := m.dst) (by simpa using hne) rfl)
    refine (Meas.expect_congr (g := fun _ => (0 : K)) hz).trans ?_
    simp [Meas.expect]

/-- **A capability other than 0 for the goal `{s}` needs that `s` is reached**, with the boundary
values 0.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Semiring K]`: the scalars form a semiring
* `[DecidableEq X]`: equality of states is decidable
* `G`: the event game form
* `hG`: the rank law of `G`
* `w`: the weight of each move
* `σ`: the state policy
* `hσ`: `σ` charges only menu actions
* `s`: the state of the goal
* `x`: the start state
* `hne`: the capability at `x` is not 0

The result is `G.WaypointReach x s`. -/
theorem EventGameForm.waypointReach_of_gac_ne_zero [Semiring K] [DecidableEq X]
    (G : EventGameForm S X K) (hG : G.RankLaw) (w : Move S X → K) (σ : StatePolicy S X K)
    (hσ : σ.OnMenu G) (s x : X) (hne : G.gac w σ (fun y => decide (y = s)) (fun _ => 0) x ≠ 0) :
    G.WaypointReach x s := by
  obtain ⟨N, hN⟩ : ∃ N, G.rank x = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    by_cases hxs : x = s
    · rw [hxs]
      exact Relation.ReflTransGen.refl
    · rw [G.gac_zero_eq_nextWaypointAt hG w σ hσ _ (by simpa using hxs)] at hne
      obtain ⟨z, -, hz⟩ : ∃ z ∈ (G.nextWaypointAt w σ x).support, G.nextWaypointAt w σ x z •
          G.gac w σ (fun y => decide (y = s)) (fun _ => 0) z ≠ 0 :=
        Finset.exists_ne_zero_of_sum_ne_zero hne
      have hq : G.nextWaypointAt w σ x z ≠ 0 := fun h0 => hz (by simp [h0])
      have hgz : G.gac w σ (fun y => decide (y = s)) (fun _ => 0) z ≠ 0 :=
        fun h0 => hz (by simp [h0])
      have hn := G.isNextWaypoint_of_ne_zero hG w σ hσ x z hq
      exact Relation.ReflTransGen.head hn
        (ih (G.rank z) (by rw [← hN]; exact hn.rank_lt hG) z hgz rfl)

/-- in a tree, two states reached from the root that both reach `t` are comparable.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Zero K]`: the weight 0
* `G`: the event game form (implicit)
* `x₀`: the root (implicit)
* `hT`: the waypoints from `x₀` form a tree
* `u`, `u'`, `t`: the states (implicit)
* `h₀`, `h₀'`: `u` and `u'` are reached from `x₀`
* `h`, `h'`: `t` is reached from `u` and from `u'`

The result is that one of `u`, `u'` is reached from the other. -/
theorem EventGameForm.WaypointTree.reach_total [Zero K] {G : EventGameForm S X K D} {x₀ : X}
    (hT : G.WaypointTree x₀) {u u' t : X} (h₀ : G.WaypointReach x₀ u)
    (h₀' : G.WaypointReach x₀ u') (h : G.WaypointReach u t) (h' : G.WaypointReach u' t) :
    G.WaypointReach u u' ∨ G.WaypointReach u' u := by
  induction h with
  | refl => exact Or.inr h'
  | @tail b c hub hbc ih =>
    rcases Relation.ReflTransGen.cases_tail h' with rfl | ⟨d, hu'd, hdc⟩
    · exact Or.inl (Relation.ReflTransGen.tail hub hbc)
    · obtain rfl := hT _ _ _ (Relation.ReflTransGen.trans h₀' hu'd)
        (Relation.ReflTransGen.trans h₀ hub) hdc hbc
      exact ih hu'd

/-- **In a tree at most one next waypoint of a state leads to a given state.**

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `G`: the event game form (implicit)
* `hG`: the rank law of `G`
* `x₀`: the root (implicit)
* `hT`: the waypoints from `x₀` form a tree
* `x`, `a`, `a'`, `s`: the states (implicit)
* `h₀`: `x` is reached from `x₀`
* `ha`, `ha'`: `a` and `a'` are possible next waypoints of `x`
* `h`, `h'`: `s` is reached from `a` and from `a'`

The result is `a = a'`. -/
theorem EventGameForm.WaypointTree.next_unique [Semiring K] {G : EventGameForm S X K D}
    (hG : G.RankLaw) {x₀ : X} (hT : G.WaypointTree x₀) {x a a' s : X}
    (h₀ : G.WaypointReach x₀ x) (ha : G.IsNextWaypoint x a) (ha' : G.IsNextWaypoint x a')
    (h : G.WaypointReach a s) (h' : G.WaypointReach a' s) : a = a' := by
  have key : ∀ {b c : X}, G.IsNextWaypoint x b → G.IsNextWaypoint x c → G.WaypointReach b c →
      b = c := by
    intro b c hb hc hbc
    rcases Relation.ReflTransGen.cases_tail hbc with rfl | ⟨d, hbd, hdc⟩
    · rfl
    · obtain rfl := hT _ _ _ (Relation.ReflTransGen.trans (Relation.ReflTransGen.tail h₀ hb) hbd)
        h₀ hdc hc
      have h1 := EventGameForm.WaypointReach.rank_le hG hbd
      have h2 := hb.rank_lt hG
      omega
  rcases hT.reach_total (Relation.ReflTransGen.tail h₀ ha) (Relation.ReflTransGen.tail h₀ ha')
    h h' with hb | hb
  · exact key ha ha' hb
  · exact (key ha' ha hb).symm

end SafeAgents
