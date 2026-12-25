import SafeAgents.Power.TrajCountPaths
import SafeAgents.Models.Waypoints
import SafeAgents.Models.GoalSets

/-!
# Rank facts for the weighted trajectory count

Lemmas for the weighted trajectory count (plan, task 3.2 (b)); they name library objects only.

* `EventGameForm.nextWaypointAt_rank_lt`: a state charged by the kernel to the next waypoint
  has a lower rank than the start.
* `linSolve_one_ofFn_eq`: the defining equation `V(x) = 1 + ∑_{a ∈ L} k x a · V(a)` of the
  solution for a listed kernel that lowers the rank.
* `GoalFamily.HasIntegral.congr`: the integral over a goal family reads the integrand at the
  goals of the carrier only.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- **A charged next waypoint has a lower rank**: if the kernel to the next waypoint from `x`
gives the state `a` a weight other than 0, the rank of `a` is below that of `x`.

* `S`: the signature of the game form
* `X`: the states
* `K`: the scalars
* `G`: the event game form
* `[Semiring K]`: the scalars form a semiring
* `hG`: the rank law of `G` (every move lowers the rank)
* `w`: the weight of every move
* `σ`: the state policy
* `hσ`: `σ` charges menu actions only
* `x`: the start
* `a`: the state whose weight is read
* `ha`: the weight of `a` under `G.nextWaypointAt w σ x` is not 0

The result is `G.rank a < G.rank x`. -/
theorem EventGameForm.nextWaypointAt_rank_lt {S : GameSig} {X K : Type}
    (G : EventGameForm S X K) [Semiring K] (hG : G.RankLaw) (w : Move S X → K)
    (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (x a : X)
    (ha : G.nextWaypointAt w σ x a ≠ 0) : G.rank a < G.rank x := by
  obtain ⟨N, hN⟩ : ∃ N, G.rank x = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    by_contra hlt
    apply ha
    rw [G.nextWaypointAt_eq hG w σ hσ x, ← FinDist.expect_toFinsupp, ← Meas.bind_eq_expect,
      Meas.bind_apply]
    have hz : ∀ m ∈ (G.moveLawAt w σ x).toFinsupp.support,
        (if G.wp m.e m.y then Meas.pure m.dst else G.nextWaypointAt w σ m.dst) a
          = (0 : K) := by
      intro m hm
      have hmove := G.moveLawAt_charges hσ (FinDist.charges_of_mem_support hm)
      have hlt' := hG m hmove.2.1
      rw [hmove.1] at hlt'
      by_contra hne
      apply hlt
      split_ifs at hne with hwp
      · have hd : m.dst = a := by
          by_contra hd
          exact hne (by simp [Meas.pure, hd])
        rw [← hd]
        exact hlt'
      · exact lt_trans (ih (G.rank m.dst) (by rw [← hN]; exact hlt') (x := m.dst) hne rfl) hlt'
    refine (Meas.expect_congr (g := fun _ => (0 : K)) hz).trans ?_
    simp [Meas.expect]

/-- **The defining equation of `V = 1 + K V` for a listed kernel**: for the kernel listed over
`L` with the weights `k x a` that lowers the rank, `V(x) = 1 + ∑_{a ∈ L} k x a · V(a)`.

* `α`: the states
* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring
* `rank`: the rank of each state
* `k`: the kernel, `k x a` the weight of the step from `x` to `a`
* `L`: the list of the states that the kernel may charge
* `hk`: every step of nonzero weight to a state of `L` lowers the rank
* `x`: the state

The result is that equation for `linSolve rank (fun _ => 1)` of the kernel
`x ↦ FinDist.ofFn L (k x)`. -/
theorem linSolve_one_ofFn_eq {α K : Type} [Semiring K] (rank : α → ℕ) (k : α → α → K)
    (L : List α) (hk : ∀ x, ∀ a ∈ L, k x a ≠ 0 → rank a < rank x) (x : α) :
    linSolve rank (fun _ => (1 : K)) (FinKernel.toKern fun x => FinDist.ofFn L (k x)) x
      = 1 + (L.map fun a => k x a * linSolve rank (fun _ => (1 : K))
          (FinKernel.toKern fun x => FinDist.ofFn L (k x)) a).sum := by
  have hrd : RankDecreasingL rank (fun x => FinDist.ofFn L (k x)) := by
    rintro x y ⟨v, hv, hv0⟩
    obtain ⟨a, ha, he⟩ := List.mem_map.1 hv
    cases he
    exact hk x _ ha hv0
  rw [linSolve_eq hrd.toKern]
  congr 1
  show Meas.expect (FinDist.ofFn L (k x)).toFinsupp _ = _
  rw [FinDist.expect_toFinsupp]
  simp [FinDist.expect, FinDist.ofFn, List.map_map, Function.comp_def]

/-- **The integral over a goal family reads the integrand on the carrier only**: two integrands
that agree at every goal of the carrier have the same integral.

* `Γ`, `A`, `M`: the goal labels, the aims and the kind of meaning of the family
* `V`: the values of the integrands
* `[AddCommMonoid V]`: the sums of values
* `𝒢`: the goal family
* `f`, `f'`: the two integrands
* `v`: the value
* `h`: the integral of `f` over `𝒢` has the value `v`
* `hf`: `f` and `f'` agree at every goal of the carrier

The result is that the integral of `f'` over `𝒢` has the value `v`. -/
theorem GoalFamily.HasIntegral.congr {Γ A M V : Type} [AddCommMonoid V]
    {𝒢 : GoalFamily Γ A M} {f f' : Γ → V} {v : V} (h : 𝒢.HasIntegral f v)
    (hf : ∀ g, 𝒢.carrier g → f g = f' g) : 𝒢.HasIntegral f' v := by
  obtain ⟨l, hn, hc, hcomp, hsum⟩ := h
  refine ⟨l, hn, hc, fun g hg hne => hcomp g hg (by rw [hf g hg]; exact hne), ?_⟩
  rw [← hsum]
  exact congrArg List.sum (List.map_congr_left fun g hg => (hf g (hc g hg)).symm)

end SafeAgents
