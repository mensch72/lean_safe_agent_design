import SafeAgents.Models.Domains.Parallel.Product

/-!
# The parallel product: the Round domain and sampling

The events of two members of the Round domain with equal horizons tie at every round, so every event
of the product is one joint event of a round of each component, and only its end is a waypoint
(ruling 55).

Moved from `Trial/Parallel/Relations.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with names,
statements, proofs and documentation comments unchanged. Specification:
`notes/parallel-evolution.md`, Sections 1.3, 4 and 5.
-/

namespace SafeAgents

namespace EventGameForm

variable {S : GameSig} {X K D : Type}

/-- the landing state of the last waypoint move of a history whose landing time is at most `T`;
the start state if there is none -/
def lastWaypointBy [LE K] [DecidableRel (α := K) (· ≤ ·)] (G : EventGameForm S X K D)
    (t : X → K) (T : K) (x₀ : X) (h : List (Move S X)) : X :=
  ((h.filter fun m => G.wp m.e m.y && decide (t m.dst ≤ T)).getLast?.map Move.dst).getD x₀

/-- **the law of the state at the time `T`** from `x₀` under `σ`, with the time `t` in the
state: the landing state of the last waypoint move at or before `T` -/
def stateAt [Semiring K] [LinearOrder K] (G : EventGameForm S X K D) (t : X → K) (T : K)
    (σ : StatePolicy S X K) (x₀ : X) : FinDist K X :=
  (G.pathLawFrom σ x₀).map (G.lastWaypointBy t T x₀)

/-- **the joint law of the states at the times `Ts`** -/
def statesAt [Semiring K] [LinearOrder K] (G : EventGameForm S X K D) (t : X → K) (Ts : List K)
    (σ : StatePolicy S X K) (x₀ : X) : FinDist K (List X) :=
  (G.pathLawFrom σ x₀).map fun h => Ts.map fun T => G.lastWaypointBy t T x₀ h

end EventGameForm

/-! ### The Round domain with a horizon -/

/-- the time of a member of the Round domain with the horizon `T`: minus the rounds that remain -/
def roundTime {X K : Type} [Ring K] (T : X → ℕ) (x : X) : K := -(T x : K)

/-- the event time of a member of the Round domain: the end of the round -/
def roundEventTime {X K : Type} [Ring K] (T : X → ℕ) (y : X) : K := 1 - (T y : K)

section Round

variable {S : GameSig} {Γ X K : Type} [Ring K] [PartialOrder K] {W : WorldModel S X K}
  {H : HumanModel S (GoalSet Γ Γ X K) Γ X K} {r : S.M} {humans : List S.M} {stage : X → ℕ}
  {T : X → ℕ}

/-- **a member of the Round domain with a horizon has the time in the state** -/
theorem IsRound.timeInState (h : IsRound W H r humans stage)
    (hT : W.toEventGameForm.HasHorizon stage T) :
    W.toEventGameForm.TimeInState WaitLaw.fixed (roundTime T) := by
  intro m hm
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · rw [h.time m hm]
    simp only [hw, ↓reduceIte]
    have hs : (T m.src : K) = (T m.dst : K) + 1 := by
      rw [← hT.step m hm hw, Nat.cast_add, Nat.cast_one]
    show WaitLaw.fixed (1 : K) = WaitLaw.fixed (-(T m.dst : K) - -(T m.src : K))
    rw [hs]
    congr 1
    abel
  · simp only [roundTime, hT.inside m hm hw]

/-- **a member of the Round domain with a horizon has event times**: a round ends one step after
it starts, and its draws do not change the state -/
theorem IsRound.eventTimes [IsOrderedRing K] (h : IsRound W H r humans stage)
    (hT : W.toEventGameForm.HasHorizon stage T) :
    W.toEventGameForm.EventTimes (roundTime T) (roundEventTime T) := by
  refine ⟨fun m hm hw => ?_, fun m hm hw p hp => ?_, fun x p hp => ?_⟩
  · have hy : m.y = m.src := h.draw_same m.src (m.e, m.y) hm.1
    have hs : (T m.src : K) = (T m.dst : K) + 1 := by
      rw [← hT.step m hm hw, Nat.cast_add, Nat.cast_one]
    show -(T m.dst : K) = 1 - (T m.y : K)
    rw [hy, hs]
    abel
  · have hy : m.y = m.src := h.draw_same m.src (m.e, m.y) hm.1
    have hp' : p.2 = m.dst := h.draw_same m.dst p hp
    simp only [roundEventTime, hp', hy, hT.inside m hm hw]
  · have hp' : p.2 = x := h.draw_same x p hp
    show -(T x : K) ≤ 1 - (T p.2 : K)
    rw [hp', sub_eq_neg_add]
    exact le_add_of_nonneg_right zero_le_one

end Round

end SafeAgents
