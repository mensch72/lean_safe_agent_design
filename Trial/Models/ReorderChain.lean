import Trial.Models.Reorder

/-!
# Trial: The law of the n-th waypoint depends only on the law of the next waypoint

`Trial/Models/Reorder.lean` compares the next-waypoint kernels of two models at one state.  This
file goes from the kernel to the chain: the law of the `n`-th waypoint (`waypointChain`) and the
joint law of the first `n` waypoints (`waypointPath`).  If two models have the same next-waypoint
kernel at every state of a set that contains the start state and is closed under the kernel
(`WaypointClosed`), both laws agree for every `n` (`waypointChain_congr`, `waypointPath_congr`).

`Trial/Models/ReorderSwap.lean` derives the hypothesis for models that differ by swapped pairs.
-/

namespace SafeAgents

/-- a point charged by a composition is charged by the kernel at a charged first point

* `K`: the scalars
* `α`, `β`: the points of the two draws
* `[Semiring K]`: the scalars form a semiring
* `d`: the measure of the first draw
* `k`: the kernel of the second draw
* `b`: the point
* `h`: `b` is in the support of the composition

The result is a point `a` in the support of `d` with `b` in the support of `k a`. -/
theorem Meas.exists_of_mem_support_bind {K α β : Type} [Semiring K] {d : Meas K α}
    {k : α → Meas K β} {b : β} (h : b ∈ (Meas.bind d k).support) :
    ∃ a ∈ d.support, b ∈ (k a).support := by
  by_contra hne
  push Not at hne
  rw [Finsupp.mem_support_iff, Meas.bind_apply] at h
  apply h
  rw [Meas.expect_congr (g := fun _ => (0 : K))
    fun a ha => by simpa using hne a ha]
  simp [Meas.expect]

namespace EventGameForm

variable {S : GameSig} {X K V : Type}

/-! ### The laws of the waypoint chain -/

section Chain

variable [Semiring K]

/-- **The law of the `n`-th waypoint** from a start state: the `n`-fold composition of the
next-waypoint kernel, `chain 0 x = δ_x`, `chain (n + 1) x = ∑_y chain n x (y) N(y)`.  Plays that
end before the `n`-th waypoint are missing from its mass.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Semiring K]`: the sums and products of weights
* `G`: the event game form
* `w`: the weight of each move
* `σ`: the state policy
* the number `n` of waypoints and the start state are the last two arguments

The result is a finite measure on the states. -/
noncomputable def waypointChain (G : EventGameForm S X K) (w : Move S X → K)
    (σ : StatePolicy S X K) : ℕ → X → Meas K X
  | 0, x => Meas.pure x
  | n + 1, x => Meas.bind (waypointChain G w σ n x) (G.nextWaypointAt w σ)

/-- **The joint law of the first `n` waypoints** from a start state, as a law of lists (the start
state is not listed).  Every quantity that is an expectation over the first `n` waypoints is an
expectation under this law.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Semiring K]`: the sums and products of weights
* `G`: the event game form
* `w`: the weight of each move
* `σ`: the state policy
* the number `n` of waypoints and the start state are the last two arguments

The result is a finite measure on the lists of states. -/
noncomputable def waypointPath (G : EventGameForm S X K) (w : Move S X → K)
    (σ : StatePolicy S X K) : ℕ → X → Meas K (List X)
  | 0, _ => Meas.pure []
  | n + 1, x => Meas.bind (G.nextWaypointAt w σ x) fun z =>
      Meas.map (fun l => z :: l) (waypointPath G w σ n z)

/-- the set `W` contains every next waypoint of its states: a set of states that is closed under
the next-waypoint kernel.  With the start state in `W`, all waypoint states are in `W`.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Semiring K]`: the sums and products of weights
* `G`: the event game form
* `w`: the weight of each move
* `σ`: the state policy
* `W`: the set of states

The result is the proposition: the kernel at a state of `W` charges only states of `W`. -/
def WaypointClosed (G : EventGameForm S X K) (w : Move S X → K) (σ : StatePolicy S X K)
    (W : X → Prop) : Prop :=
  ∀ x, W x → ∀ y ∈ (G.nextWaypointAt w σ x).support, W y

variable {G G' : EventGameForm S X K} {σ σ' : StatePolicy S X K} {w w' : Move S X → K}
  {W : X → Prop}

/-- all waypoint states of a play from a state of a closed set are in the set

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Semiring K]`: the sums and products of weights
* `G`, `w`, `σ`: the event game form, the weight of each move and the state policy
* `W`: the set of states
* `hW`: `W` is closed under the next-waypoint kernel
* `n`: the number of waypoints
* `x`: the start state
* `hx`: the start state is in `W`
* `y`: a state

The result is that the law of the `n`-th waypoint charges only states of `W`. -/
theorem WaypointClosed.support_waypointChain (hW : G.WaypointClosed w σ W) (n : ℕ) {x : X}
    (hx : W x) : ∀ y ∈ (G.waypointChain w σ n x).support, W y := by
  induction n with
  | zero =>
    intro y hy
    have := Finsupp.support_single_subset hy
    rw [Finset.mem_singleton.1 this]
    exact hx
  | succ n ih =>
    intro y hy
    obtain ⟨a, ha, hya⟩ := Meas.exists_of_mem_support_bind hy
    exact hW a (ih a ha) y hya

/-- **the kernel at the waypoint states determines the law of the `n`-th waypoint**: two models on
the same states with the same next-waypoint kernel on a closed set have the same chain there.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Semiring K]`: the sums and products of weights
* `G`, `G'`: the two event game forms
* `w`, `w'`: their weights of moves
* `σ`, `σ'`: their state policies
* `W`: the set of states
* `hW`: `W` is closed under the kernel of `G`
* `h`: the two kernels agree on `W`
* `n`: the number of waypoints
* `x`: the start state
* `hx`: the start state is in `W`

The result is `G.waypointChain w σ n x = G'.waypointChain w' σ' n x`. -/
theorem waypointChain_congr (hW : G.WaypointClosed w σ W)
    (h : ∀ x, W x → G.nextWaypointAt w σ x = G'.nextWaypointAt w' σ' x) (n : ℕ) {x : X}
    (hx : W x) : G.waypointChain w σ n x = G'.waypointChain w' σ' n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [waypointChain]
    rw [← ih]
    exact Meas.expect_congr fun y hy => h y (hW.support_waypointChain n hx y hy)

/-- **the kernel at the waypoint states determines the joint law of the first `n` waypoints**

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Semiring K]`: the sums and products of weights
* `G`, `G'`: the two event game forms
* `w`, `w'`: their weights of moves
* `σ`, `σ'`: their state policies
* `W`: the set of states
* `hW`: `W` is closed under the kernel of `G`
* `h`: the two kernels agree on `W`
* `n`: the number of waypoints
* `x`: the start state
* `hx`: the start state is in `W`

The result is `G.waypointPath w σ n x = G'.waypointPath w' σ' n x`. -/
theorem waypointPath_congr (hW : G.WaypointClosed w σ W)
    (h : ∀ x, W x → G.nextWaypointAt w σ x = G'.nextWaypointAt w' σ' x) (n : ℕ) {x : X}
    (hx : W x) : G.waypointPath w σ n x = G'.waypointPath w' σ' n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [waypointPath]
    rw [← h x hx]
    exact Meas.expect_congr fun y hy => by rw [ih (hW x hx y hy)]

end Chain

end EventGameForm

end SafeAgents
