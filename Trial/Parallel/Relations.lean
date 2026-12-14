import Trial.Parallel.Clocks
import Trial.Models.Discount

/-!
# The parallel product: the Round domain, sampling, and (I7) on `parA` (task 2.19 (c), (d))

Specification: `notes/parallel-evolution.md`, Sections 1.3, 4 and 5, with ties by ruling 55: the
events of two members of the Round domain with equal horizons tie at every round, so every event
of the product is one joint event of a round of each component, and only its end is a waypoint.

## Definitions

* `EventGameForm.lastWaypointBy`, `stateAt`, `statesAt`: the state at a time, and the joint law of
  the states at finitely many times (events at the time are read).
* `roundTime`, `roundEventTime`: the time and the event time of a member of the Round domain with a
  horizon.

## Statements

* Proved: `IsRound.timeInState`, `IsRound.eventTimes` (a member of the Round domain with a horizon
  has the time in the state and event times).
* Stated, without proof: `parA_sync_round` ((c1): one event of the product is one round of the
  synchronous product), `parA_sync_gac` ((c1′): the capabilities of pairs of reach goals agree),
  `parA_stateAt_prod`, `parA_statesAt_prod` ((c2), (c2′): the law at common times under product
  policies is the product of the components' laws), `parA_gac_pair_ge` ((PE1) on `parA`, over ℝ),
  `parA_gac_decided` ((PE2) on `parA`).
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

/-! ### (c1): the Round domain and the synchronous product -/

section Round

variable {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂] {W₁ : WorldModel S₁ X₁ K}
  {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
  {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K} {r₁ : S₁.M} {r₂ : S₂.M}
  {humans₁ : List S₁.M} {humans₂ : List S₂.M} {stage₁ : X₁ → ℕ} {stage₂ : X₂ → ℕ}
  {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M} {T₁ : X₁ → ℕ} {T₂ : X₂ → ℕ}

/-- **(c1) one event of the product is one round of the synchronous product**: on two members of
the Round domain with equal horizons, under product policies and a weight under which no wait
weighs 1, the law of the next waypoint of the product from a pair of round states is that of the
synchronous product (ruling 55: the two rounds form one joint event) -/
theorem parA_sync_round (h₁ : IsRound W₁ H₁ r₁ humans₁ stage₁)
    (h₂ : IsRound W₂ H₂ r₂ humans₂ stage₂) (hn : humans₁.length = humans₂.length)
    (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (ho : W₁.toEventGameForm.OwnersMatch W₂.toEventGameForm μ stage₁ stage₂)
    (hm : EventGameForm.ParMatched W₂.toEventGameForm μ κ)
    (hT₁ : W₁.toEventGameForm.HasHorizon stage₁ T₁)
    (hT₂ : W₂.toEventGameForm.HasHorizon stage₂ T₂) {π₁ : Profile S₁ K} {π₂ : Profile S₂ K}
    (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) {x₁ : X₁} {x₂ : X₂} (hx₁ : stage₁ x₁ = 0)
    (hx₂ : stage₂ x₂ = 0) (hT : T₁ x₁ = T₂ x₂) (δ : WaitLaw K → K) (hδ : δ WaitLaw.none = 1) :
    (W₁.toEventGameForm.parA W₂.toEventGameForm μ κ WaitLaw.fixed (roundTime T₁)
        (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)).nextWaypointAt
        ((W₁.toEventGameForm.parA W₂.toEventGameForm μ κ WaitLaw.fixed (roundTime T₁)
          (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)).weight δ)
        ((W₁.toEventGameForm.parA W₂.toEventGameForm μ κ WaitLaw.fixed (roundTime T₁)
          (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)).lift
          (Profile.par S₁ S₂ κ π₁ π₂))
        (x₁, x₂, .fresh)
      = Meas.map (fun z => (z.1, z.2, .fresh))
          ((W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).nextWaypointAt
            ((W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).weight δ)
            ((W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).lift
              (π₁.prod π₂))
            (x₁, x₂)) := by
  sorry

/-- **(c1′) the capabilities of pairs of reach goals agree** with those of the synchronous
product at pairs of round states, under the hypotheses of (c1) (no persistence is needed: inside
a joint event nothing is a waypoint) -/
theorem parA_sync_gac (h₁ : IsRound W₁ H₁ r₁ humans₁ stage₁)
    (h₂ : IsRound W₂ H₂ r₂ humans₂ stage₂) (hn : humans₁.length = humans₂.length)
    (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (ho : W₁.toEventGameForm.OwnersMatch W₂.toEventGameForm μ stage₁ stage₂)
    (hm : EventGameForm.ParMatched W₂.toEventGameForm μ κ)
    (hT₁ : W₁.toEventGameForm.HasHorizon stage₁ T₁)
    (hT₂ : W₂.toEventGameForm.HasHorizon stage₂ T₂) {π₁ : Profile S₁ K} {π₂ : Profile S₂ K}
    (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) {x₁ : X₁} {x₂ : X₂} (hx₁ : stage₁ x₁ = 0)
    (hx₂ : stage₂ x₂ = 0) (hT : T₁ x₁ = T₂ x₂) (δ : WaitLaw K → K) (hδ : δ WaitLaw.none = 1)
    (g₁ : X₁ → Bool) (g₂ : X₂ → Bool) :
    (W₁.toEventGameForm.parA W₂.toEventGameForm μ κ WaitLaw.fixed (roundTime T₁)
        (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)).gac
        ((W₁.toEventGameForm.parA W₂.toEventGameForm μ κ WaitLaw.fixed (roundTime T₁)
          (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)).weight δ)
        ((W₁.toEventGameForm.parA W₂.toEventGameForm μ κ WaitLaw.fixed (roundTime T₁)
          (roundEventTime T₁) (roundTime T₂) (roundEventTime T₂)).lift
          (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, x₂, .fresh)
      = (W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).gac
          ((W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).weight δ)
          ((W₁.toEventGameForm.syncProd W₂.toEventGameForm μ stage₁ stage₂).lift
            (π₁.prod π₂))
          (fun x => g₁ x.1 && g₂ x.2) (fun _ => 0) (x₁, x₂) := by
  sorry

end Round

/-! ### (c2): sampling at common times, and (d) on `parA` -/

section Sampling

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] {G₁ : EventGameForm S₁ X₁ K D}
  {G₂ : EventGameForm S₂ X₂ K D} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M} {fixed : K → D}
  {t₁ τ₁ : X₁ → K} {t₂ τ₂ : X₂ → K}

/-- **(c2) the law at a common time is the product of the components' laws**, under product
policies, from a start pair with equal times -/
theorem parA_stateAt_prod (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : EventGameForm.ParMatched G₂ μ κ) (hG₁ : G₁.WF) (hG₂ : G₂.WF)
    (ht₁ : G₁.TimeInState fixed t₁) (ht₂ : G₂.TimeInState fixed t₂)
    (he₁ : G₁.EventTimes t₁ τ₁) (he₂ : G₂.EventTimes t₂ τ₂) {π₁ : Profile S₁ K}
    {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) {x₁ : X₁} {x₂ : X₂}
    (hx : t₁ x₁ = t₂ x₂) (T : K) :
    (((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).stateAt (parTime t₁ t₂) T
        ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (x₁, x₂, .fresh)).map fun x => (x.1, x.2.1)).toFinsupp
      = ((G₁.stateAt t₁ T (G₁.lift π₁) x₁).prod (G₂.stateAt t₂ T (G₂.lift π₂) x₂)).toFinsupp := by
  sorry

/-- **(c2′) the joint law at finitely many common times is the product** of the components'
joint laws -/
theorem parA_statesAt_prod (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : EventGameForm.ParMatched G₂ μ κ) (hG₁ : G₁.WF) (hG₂ : G₂.WF)
    (ht₁ : G₁.TimeInState fixed t₁) (ht₂ : G₂.TimeInState fixed t₂)
    (he₁ : G₁.EventTimes t₁ τ₁) (he₂ : G₂.EventTimes t₂ τ₂) {π₁ : Profile S₁ K}
    {π₂ : Profile S₂ K} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) {x₁ : X₁} {x₂ : X₂}
    (hx : t₁ x₁ = t₂ x₂) (Ts : List K) :
    (((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).statesAt (parTime t₁ t₂) Ts
        ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (x₁, x₂, .fresh)).map fun l => l.map fun x => (x.1, x.2.1)).toFinsupp
      = (((G₁.statesAt t₁ Ts (G₁.lift π₁) x₁).prod (G₂.statesAt t₂ Ts (G₂.lift π₂) x₂)).map
          fun p => p.1.zip p.2).toFinsupp := by
  sorry

end Sampling

section Capabilities

variable {S₁ S₂ : GameSig} {X₁ X₂ : Type} [DecidableEq X₁] [DecidableEq X₂]
  {G₁ : EventGameForm S₁ X₁ ℝ} {G₂ : EventGameForm S₂ X₂ ℝ} {μ : S₁.M → S₂.M}
  {κ : S₂.M → S₁.M} {t₁ τ₁ : X₁ → ℝ} {t₂ τ₂ : X₂ → ℝ}

/-- **(PE1) on the product with pending draws**, over ℝ with the exponential factors: for
persistent goals and product policies the capability of the pair is at least the product -/
theorem parA_gac_pair_ge (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : EventGameForm.ParMatched G₂ μ κ) (hG₁ : G₁.WF) (hG₂ : G₂.WF)
    (ht₁ : G₁.TimeInState WaitLaw.fixed t₁) (ht₂ : G₂.TimeInState WaitLaw.fixed t₂)
    (he₁ : G₁.EventTimes t₁ τ₁) (he₂ : G₂.EventTimes t₂ τ₂) {π₁ : Profile S₁ ℝ}
    {π₂ : Profile S₂ ℝ} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) {g₁ : X₁ → Bool} {g₂ : X₂ → Bool}
    (hp₁ : G₁.Persistent g₁) (hp₂ : G₂.Persistent g₂) {ω : ℝ} (hω : 0 ≤ ω) {x₁ : X₁}
    {x₂ : X₂} (hx : t₁ x₁ = t₂ x₂) :
    G₁.gac (G₁.weight (WaitLaw.discount ω (expFactor ω))) (G₁.lift π₁) g₁ (fun _ => 0) x₁ *
        G₂.gac (G₂.weight (WaitLaw.discount ω (expFactor ω))) (G₂.lift π₂) g₂ (fun _ => 0) x₂
      ≤ (G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).gac
        ((G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).weight (WaitLaw.discount ω (expFactor ω)))
        ((G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, x₂, .fresh) := by
  sorry

/-- **(PE2) on the product with pending draws**: if component 2 is decided at once at `r` (its
draws there have duration 0) and component 1 has no event at the time of the start, the
capabilities multiply -/
theorem parA_gac_decided (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : EventGameForm.ParMatched G₂ μ κ) (hG₁ : G₁.WF) (hG₂ : G₂.WF)
    (ht₁ : G₁.TimeInState WaitLaw.fixed t₁) (ht₂ : G₂.TimeInState WaitLaw.fixed t₂)
    (he₁ : G₁.EventTimes t₁ τ₁) (he₂ : G₂.EventTimes t₂ τ₂) {π₁ : Profile S₁ ℝ}
    {π₂ : Profile S₂ ℝ} (hπ₁ : π₁.IsPolicy) (hπ₂ : π₂.IsPolicy) (g₁ : X₁ → Bool) {g₂ : X₂ → Bool}
    {r : X₂} (hr : G₂.DecidedAtOnce (fun x => decide (x = r)) g₂ r)
    (hr0 : ∀ p, (G₂.pre r).Charges p → τ₂ p.2 = t₂ r) {x₁ : X₁} (hx : t₁ x₁ = t₂ r)
    (hx₁ : ∀ p, (G₁.pre x₁).Charges p → t₁ x₁ < τ₁ p.2) (ω : ℝ) :
    (G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).gac
        ((G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).weight (WaitLaw.discount ω (expFactor ω)))
        ((G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, r, .fresh)
      = G₁.gac (G₁.weight (WaitLaw.discount ω (expFactor ω))) (G₁.lift π₁) g₁ (fun _ => 0) x₁ *
        G₂.gac (G₂.weight (WaitLaw.discount ω (expFactor ω))) (G₂.lift π₂) g₂ (fun _ => 0) r := by
  sorry

end Capabilities

end SafeAgents
