import Trial.Mind.Belief

/-!
# Trial: the state with the memory is Markov (plan task 5.1)

A form is Markov in its states for behaviour that reads the present state only.  Behaviour that
reads the past through a memory is not of this kind on the form itself; it is on the form with the
memory, `withMind G see upd`.  This file states and proves this.

* `memAfter`: the memory after a past, the update folded over the readings.
* `pathLawHist`: the law of the later moves after a past, for behaviour that depends on the past;
  for behaviour that does not, it is the core's `pathLaw` (`pathLawHist_const`).
* `pathLawHist_withMind`: after any past, the law of the later moves under behaviour that reads the
  past through the memory is the path law of the form with the memory, from the state reached and
  the memory of this past, with the memories forgotten.  `pathLawFrom_withMind`: the same from the
  start.
* `pathLawHist_eq_of_memAfter_eq`: **the Markov property**: two pasts with the same end and the
  same memory leave the same law of the later moves.

All equations hold between the lists of weighted paths, not only between the measures, over any
semiring of weights, without the rank law and without well-formedness.
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D Ω Mem : Type}

/-! ## The memory after a past -/

/-- the memory after a past: the update folded over the readings of the moves, from the start
memory.

* `S`, `X`: the signature and the states of the form
* `Ω`: the readings
* `Mem`: the memories
* `see`: the sensor
* `upd`: the update of the memory
* `μ₀`: the start memory
* `h`: the past, a list of moves

The value is the memory after `h`. -/
def memAfter (see : Sensor S X Ω) (upd : Mem → Ω → Mem) (μ₀ : Mem) (h : List (Move S X)) : Mem :=
  (view see h).foldl upd μ₀

/-- the memory after one more move is the update of the memory at the reading of this move.

* `S`, `X`: the signature and the states of the form
* `Ω`: the readings
* `Mem`: the memories
* `see`: the sensor
* `upd`: the update of the memory
* `μ₀`: the start memory
* `h`: the past
* `m`: the last move

The result is the equation of the memory after `h ++ [m]` and the update of the memory after `h`.
-/
theorem memAfter_append_singleton (see : Sensor S X Ω) (upd : Mem → Ω → Mem) (μ₀ : Mem)
    (h : List (Move S X)) (m : Move S X) :
    memAfter see upd μ₀ (h ++ [m]) = upd (memAfter see upd μ₀ h) (see.ofMove m) := by
  simp [memAfter, view, List.foldl_append]

/-- a move of a form, with the memories added: μ before the move and at the draw, the updated
memory at the landing (the move of `withMind` from `(m.src, μ)` over `m`).

* `S`, `X`: the signature and the states of the form
* `Ω`: the readings
* `Mem`: the memories
* `see`: the sensor
* `upd`: the update of the memory
* `μ`: the memory before the move
* `m`: the move

The value is a move over the states `X × Mem`; `Move.forget` gives `m` back. -/
def rememberMove (see : Sensor S X Ω) (upd : Mem → Ω → Mem) (μ : Mem) (m : Move S X) :
    Move S (X × Mem) :=
  ⟨(m.src, μ), m.e, (m.y, μ), m.a, (m.dst, upd μ (see.ofMove m))⟩

/-- the law of the next move on the form with a memory, for a policy that may read the memory: the
law of the next move of the form under the policy at this memory, with the memories added.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `Mem`: the memories
* `[Semiring K]`: weights are added and multiplied
* `G`: the form
* `σ`: the state policy on the states with a memory
* `see`: the sensor
* `upd`: the update of the memory
* `x`: the state
* `μ`: the memory

The result is the equation of the two laws. -/
theorem moveLaw_withMind [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S (X × Mem) K)
    (see : Sensor S X Ω) (upd : Mem → Ω → Mem) (x : X) (μ : Mem) :
    (withMind G see upd).moveLaw σ (x, μ)
      = (G.moveLaw (fun e y => σ e (y, μ)) x).map (rememberMove see upd μ) := by
  unfold moveLaw
  rw [FD.map_bind]
  show ((G.pre x).map fun p => (p.1, (p.2, μ))).bind _ = _
  rw [FD.bind_map]
  refine FD.bind_congr _ fun p => ?_
  simp only [Function.comp]
  rw [FD.map_bind]
  refine FD.bind_congr _ fun a => ?_
  show ((G.land p.1 p.2 a).map fun x' => (x', upd μ (see p.1 p.2 a x'))).map _ = _
  rw [FD.map_map, FD.map_map]
  rfl

/-! ## Behaviour that depends on the past -/

/-- **the law of the later moves after a past**, for behaviour that depends on the past: at the
past `h` the movers play the state policy `π h`, and the past grows by every move.

The core's `pathLaw` takes one state policy, so its behaviour depends on the present state only.
This is the same recursion with the past as an argument, and `pathLaw` is its case of a constant
`π` (`pathLawHist_const`).  The past is any list of moves; that it is a history that ends in the
present state is not needed.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: weights are added and multiplied
* `G`: the form
* `π`: the state policy at each past
* the first unnamed argument: a bound on the number of later moves
* the second: the past
* the third: the present state

The value is a law on lists of moves, the later moves without the past. -/
def pathLawHist [Semiring K] (G : EventGameForm S X K D)
    (π : List (Move S X) → StatePolicy S X K) :
    ℕ → List (Move S X) → X → FinDist K (List (Move S X))
  | 0, _, _ => FinDist.pure []
  | n + 1, h, x =>
      if G.isTerminal x then FinDist.pure []
      else (G.moveLaw (π h) x).bind fun m => (pathLawHist G π n (h ++ [m]) m.dst).map (m :: ·)

/-- for behaviour that does not depend on the past, the law of the later moves is the core's law of
the paths.

* `n`: a bound on the number of later moves
* `h`: the past
* `x`: the present state
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: weights are added and multiplied
* `G`: the form
* `σ`: the state policy
* the first unnamed argument: a bound on the number of later moves
* the second: the past
* the third: the present state

The result is `pathLawHist G (fun _ => σ) n h x = G.pathLaw σ n x`. -/
theorem pathLawHist_const [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K) :
    ∀ (n : ℕ) (h : List (Move S X)) (x : X), pathLawHist G (fun _ => σ) n h x = G.pathLaw σ n x
  | 0, _, _ => rfl
  | n + 1, h, x => by simp only [pathLawHist, pathLaw, pathLawHist_const G σ n]

/-! ## The Markov property -/

/-- **the form with the memory carries the behaviour that reads the past through the memory** (task
5.1): after any past `h` and from any state `x`, the law of the later moves is the path law of the
form with the memory from `(x, memory of h)`, with the memories forgotten.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `Mem`: the memories
* `[Semiring K]`: weights are added and multiplied
* `G`: the form
* `σ`: the state policy on the states with a memory (for instance `mindPolicy`)
* `see`: the sensor
* `upd`: the update of the memory
* `μ₀`: the start memory
* `n`: a bound on the number of later moves
* `h`: the past
* `x`: the present state

The result is the equation of the two laws, as lists of weighted paths. -/
theorem pathLawHist_withMind [Semiring K] (G : EventGameForm S X K D)
    (σ : StatePolicy S (X × Mem) K) (see : Sensor S X Ω) (upd : Mem → Ω → Mem) (μ₀ : Mem) (n : ℕ) :
    ∀ (h : List (Move S X)) (x : X),
      pathLawHist G (fun h e y => σ e (y, memAfter see upd μ₀ h)) n h x
        = ((withMind G see upd).pathLaw σ n (x, memAfter see upd μ₀ h)).map
            (List.map Move.forget) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro h x
    have ht : (withMind G see upd).isTerminal (x, memAfter see upd μ₀ h) = G.isTerminal x :=
      G.augment_isTerminal _ _ _
    cases hx : G.isTerminal x with
    | true =>
      simp only [pathLawHist, pathLaw, ht, hx, ↓reduceIte]
      rfl
    | false =>
      simp only [pathLawHist, pathLaw, ht, hx, Bool.false_eq_true, ↓reduceIte]
      rw [moveLaw_withMind, FD.bind_map, FD.map_bind]
      refine FD.bind_congr _ fun m => ?_
      rw [ih, memAfter_append_singleton, FD.map_map]
      show _ = FinDist.map _ (FinDist.map _ _)
      rw [FD.map_map]
      rfl

/-- the law of the complete paths of the form with the memory, with the memories forgotten, is the
law of the paths under the behaviour that reads the past through the memory.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `Mem`: the memories
* `[Semiring K]`: weights are added and multiplied
* `G`: the form
* `σ`: the state policy on the states with a memory
* `see`: the sensor
* `upd`: the update of the memory
* `x₀`: the start state
* `μ₀`: the start memory

The result is the equation of the two laws, with the rank of `x₀` as the bound on the moves. -/
theorem pathLawFrom_withMind [Semiring K] (G : EventGameForm S X K D)
    (σ : StatePolicy S (X × Mem) K) (see : Sensor S X Ω) (upd : Mem → Ω → Mem) (x₀ : X)
    (μ₀ : Mem) :
    ((withMind G see upd).pathLawFrom σ (x₀, μ₀)).map (List.map Move.forget)
      = pathLawHist G (fun h e y => σ e (y, memAfter see upd μ₀ h)) (G.rank x₀) [] x₀ :=
  (pathLawHist_withMind G σ see upd μ₀ (G.rank x₀) [] x₀).symm

/-- **the state with the memory is Markov** (task 5.1): under behaviour that reads the past through
the memory, two pasts with the same memory leave, from the same present state, the same law of the
later moves.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `Mem`: the memories
* `[Semiring K]`: weights are added and multiplied
* `G`: the form
* `σ`: the state policy on the states with a memory
* `see`: the sensor
* `upd`: the update of the memory
* `μ₀`: the start memory
* `n`: a bound on the number of later moves
* `h`, `h'`: the two pasts
* `x`: the present state
* `hμ`: the two pasts have the same memory

The result is the equation of the two laws of the later moves. -/
theorem pathLawHist_eq_of_memAfter_eq [Semiring K] (G : EventGameForm S X K D)
    (σ : StatePolicy S (X × Mem) K) (see : Sensor S X Ω) (upd : Mem → Ω → Mem) (μ₀ : Mem) (n : ℕ)
    (h h' : List (Move S X)) (x : X)
    (hμ : memAfter see upd μ₀ h = memAfter see upd μ₀ h') :
    pathLawHist G (fun h e y => σ e (y, memAfter see upd μ₀ h)) n h x
      = pathLawHist G (fun h e y => σ e (y, memAfter see upd μ₀ h)) n h' x := by
  rw [pathLawHist_withMind, pathLawHist_withMind, hμ]

end Mind
end SafeAgents
