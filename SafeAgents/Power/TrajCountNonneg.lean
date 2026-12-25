import SafeAgents.Power.TrajCountRank

/-!
# The kernel to the next waypoint is not negative

Lemmas for the agreement theorem of the weighted trajectory count with a real exponent (plan, task
3.2 (b)); they name library objects only.

* `EventGameForm.nextWaypointAt_nonneg`: for a well-formed form, a policy at its draws and weights
  of the moves that are not negative, the kernel to the next waypoint has no negative weight.
* `map_sum_of_atMostOne`: a function that is 0 at 0 passes through a sum with at most one term
  other than 0.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- **The kernel to the next waypoint has no negative weight**, for a well-formed game form, a
policy at its draws and weights of the moves that are not negative: `0 ≤ q_σ(a | x)`.

* `S`: the signature of the game form
* `X`: the states
* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `G`: the event game form (implicit)
* `hG`: the laws of the form
* `σ`: the state policy (implicit)
* `hσ`: `σ` is a policy at the draws of `G`
* `w`: the weight of each move (implicit)
* `hw`: no move of `G` has a negative weight
* `x`: the start state
* `a`: the landing state

The result is `0 ≤ G.nextWaypointAt w σ x a`. -/
theorem EventGameForm.nextWaypointAt_nonneg {S : GameSig} {X K : Type} [Semiring K]
    [PartialOrder K] [IsOrderedRing K] {G : EventGameForm S X K} (hG : G.WF)
    {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G) {w : Move S X → K}
    (hw : ∀ m, G.IsMove m → 0 ≤ w m) (x a : X) : 0 ≤ G.nextWaypointAt w σ x a := by
  suffices h : ∀ N x, G.rank x = N → 0 ≤ G.nextWaypointAt w σ x from h _ x rfl a
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro x hN
    rw [G.nextWaypointAt_eq hG.rank_lt w σ hσ.onMenu x, ← FinDist.expect_toFinsupp]
    refine Meas.expect_nonneg (FinDist.NonNeg.toFinsupp fun q hq => ?_) fun m hm => ?_
    · obtain ⟨p, hp, rfl⟩ := FinDist.mem_entries_reweight.1 hq
      by_cases h0 : p.2 = 0
      · simp [h0]
      · exact mul_nonneg ((G.moveLaw_isSubProb hG hσ x).1 p hp)
          (hw p.1 (G.moveLaw_charges hσ.onMenu ⟨p.2, hp, h0⟩).2.1)
    · have hmove := G.moveLawAt_charges hσ.onMenu (FinDist.charges_of_mem_support hm)
      have hlt := hG.rank_lt m hmove.2.1
      rw [hmove.1, hN] at hlt
      split_ifs
      · exact Finsupp.single_nonneg.2 zero_le_one
      · exact ih _ hlt m.dst rfl

/-- **A function that is 0 at 0 passes through a sum with at most one term other than 0**.

* `ι`: the indices
* `K`: the values of the terms
* `L`: the values of the function
* `[AddCommMonoid K]`, `[AddCommMonoid L]`: the sums
* `φ`: the function
* `h0`: `φ 0 = 0`
* `T`: the finite set of indices
* `t`: the terms
* `h1`: two indices of `T` with terms other than 0 are equal

The result is `φ (∑ a ∈ T, t a) = ∑ a ∈ T, φ (t a)`. -/
theorem map_sum_of_atMostOne {ι K L : Type} [AddCommMonoid K] [AddCommMonoid L] (φ : K → L)
    (h0 : φ 0 = 0) (T : Finset ι) (t : ι → K)
    (h1 : ∀ a ∈ T, ∀ b ∈ T, t a ≠ 0 → t b ≠ 0 → a = b) :
    φ (∑ a ∈ T, t a) = ∑ a ∈ T, φ (t a) := by
  by_cases hex : ∃ a ∈ T, t a ≠ 0
  · obtain ⟨a, ha, hne⟩ := hex
    have hz : ∀ b ∈ T, b ≠ a → t b = 0 := fun b hb hba => by
      by_contra hb0
      exact hba (h1 b hb a ha hb0 hne)
    rw [Finset.sum_eq_single_of_mem a ha hz,
      Finset.sum_eq_single_of_mem a ha fun b hb hba => by rw [hz b hb hba, h0]]
  · have hz : ∀ a ∈ T, t a = 0 := fun a ha => by
      by_contra hne
      exact hex ⟨a, ha, hne⟩
    rw [Finset.sum_eq_zero hz, Finset.sum_eq_zero fun a ha => by rw [hz a ha, h0], h0]

end SafeAgents
