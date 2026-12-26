import SafeAgents.Analyst.Interp
import SafeAgents.Analyst.MisspecLaws

/-!
# A bound for misspecified models (plan task 8.2; `plan.md`, Section 5.10)

If the interpretation map of an AI player's model fails to commute with the dynamics of reality,
its values are wrong by an amount that the size of the failure bounds.

* **The size of the failure, as a number per state and move**: `InterpMap.misPre` (per state: the
  total variation distance between the image of the law of the draws and the model's law of the
  draws) and `InterpMap.misLand` (per event type, state and action: the same for the landing
  states).  They add up to a tolerance for the law of one move (`InterpMap.near_moveLaw`).
* **The exact error of a linear metric** (`linSolve_error`): the model's value minus the value of
  reality solves reality's own linear system, with the one-step failure on the model's own values
  as its constant.  This is the second variant of the number, the difference in the integrand at
  hand.
* **The bound for a capability** (`InterpMap.Comparable.gac_error_le`): with a tolerance `ε` per
  event and weights of at most `q`, the error at a state with at most `n` further events is at
  most `errBound q ε n`.

`SafeAgents/Analyst/MisspecCount.lean` has the forms with a horizon and with discounting, the bound
for the power count and the variant for the integrand at hand; `SafeAgents/Analyst/MisspecEx.lean`
shows that the bounds are attained.  `K` always names the scalars,
a linearly ordered field.
-/

namespace SafeAgents

/-- **the exact error of a linear metric in a misspecified model**: along any map of states the
model's value minus the value of reality is the solution of reality's linear system whose constant
is the one-step failure at `x`: what one step of the model gives for the model's own values, minus
what one step of reality gives for them.  If the failure vanishes at every state, this is the
lumping lemma `linSolve_lump`.

* `[Field K]`: `K` is a field
* `hk`, `hk'`: `RankDecreasing rank k`; `RankDecreasing rank' k'`
* `K`: the scalars, a field
* `X`, `Y`: the states of reality and of the model
* `p`: the map from the states of reality to those of the model; nothing is asked of it
* `rank`, `rank'`: the ranks of the two systems
* `k`, `k'`: the two kernels, with `hk`, `hk'`: each lowers its rank
* `c`, `c'`: the two constants
* `x`: the state of reality

The result is an equation in `K`. -/
theorem linSolve_error {K X Y : Type} [Field K] (p : X → Y) {rank : X → ℕ} {rank' : Y → ℕ}
    {k : Kern K X X} {k' : Kern K Y Y} (hk : RankDecreasing rank k)
    (hk' : RankDecreasing rank' k') (c : X → K) (c' : Y → K) (x : X) :
    linSolve rank' c' k' (p x) - linSolve rank c k x
      = linSolve rank (fun x => (c' (p x) + Meas.expect (k' (p x)) (linSolve rank' c' k'))
          - (c x + Meas.expect (k x) fun y => linSolve rank' c' k' (p y))) k x := by
  refine congrFun (linSolve_unique hk _
    (fun x => linSolve rank' c' k' (p x) - linSolve rank c k x) fun x => ?_) x
  have h1 := linSolve_eq hk' c' (p x)
  have h2 := linSolve_eq hk c x
  have h3 : Meas.expect (k x) (fun y => linSolve rank' c' k' (p y) - linSolve rank c k y)
      = Meas.expect (k x) (fun y => linSolve rank' c' k' (p y))
        - Meas.expect (k x) (linSolve rank c k) := by
    simp [Meas.expect, Finsupp.sum, mul_sub, Finset.sum_sub_distrib]
  rw [h3]
  linear_combination h1 - h2

variable {S S' : GameSig} {X X' K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- an expectation under a probability law stays in the range of the integrand

* `α`: the points (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `hd`, `h`: `d.IsProb`; `∀ (a : α), d.Charges a → 0 ≤ f a ∧ f a ≤ R`
* `K`: the scalars; `α`: the points
* `d`: the law, with `hd`: it is a probability law
* `f`: the integrand
* `R`: the upper bound, with `h`: `f` lies in `[0, R]` at the charged points

The result is `0 ≤ d.expect f ∧ d.expect f ≤ R`. -/
theorem FinDist.expect_mem_range {α : Type} {d : FinDist K α} (hd : d.IsProb) {f : α → K} {R : K}
    (h : ∀ a, d.Charges a → 0 ≤ f a ∧ f a ≤ R) : 0 ≤ d.expect f ∧ d.expect f ≤ R := by
  have h0 : d.expect (fun _ : α => (0 : K)) = 0 := by simp [FinDist.expect]
  constructor
  · rw [← h0]
    exact FinDist.expect_mono_charges hd.1 fun a ha => (h a ha).1
  · calc d.expect f ≤ d.expect fun _ => 0 + R :=
          FinDist.expect_mono_charges hd.1 fun a ha => by linarith [(h a ha).2]
      _ = R := by rw [FinDist.expect_add_const hd.2 (fun _ => 0) R, h0, zero_add]

/-- two integrands that differ by at most `c` at the charged points have expectations that differ
by at most `c`

* `α`: the points (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `hd`, `h`: `d.IsProb`; `∀ (a : α), d.Charges a → |f a - g a| ≤ c`
* `K`: the scalars; `α`: the points
* `d`: the law, with `hd`: it is a probability law
* `f`, `g`: the integrands
* `c`: the bound, with `h`: `|f a - g a| ≤ c` at the charged points

The result is `|d.expect f - d.expect g| ≤ c`. -/
theorem FinDist.abs_expect_sub_le {α : Type} {d : FinDist K α} (hd : d.IsProb) {f g : α → K}
    {c : K} (h : ∀ a, d.Charges a → |f a - g a| ≤ c) : |d.expect f - d.expect g| ≤ c := by
  have h1 : d.expect f ≤ d.expect g + c := by
    rw [← FinDist.expect_add_const hd.2]
    exact FinDist.expect_mono_charges hd.1 fun a ha => by linarith [(abs_le.1 (h a ha)).2]
  have h2 : d.expect g ≤ d.expect f + c := by
    rw [← FinDist.expect_add_const hd.2]
    exact FinDist.expect_mono_charges hd.1 fun a ha => by linarith [(abs_le.1 (h a ha)).1]
  exact abs_le.2 ⟨by linarith, by linarith⟩

namespace InterpMap

/-- **the misspecification of the draws, per state**: the total variation distance between the
image of the law of the next event and its pre-event state in reality and the law of the model.

* `[Field K]`, `[LinearOrder K]`: `K` is a field; `K` is linearly ordered
* `S`, `S'`, `X`, `X'`: the signatures and the states of reality and of the model
* `K`, `D`: the scalars and the laws of waiting times
* `[DecidableEq X']`: the states of the model are compared
* `φ`, `G`, `G'`: the interpretation map, reality and the model
* `x`: the state of reality

The result is a scalar, 0 if the draws commute with the map. -/
def misPre [DecidableEq X'] (φ : InterpMap S S' X X') (G : EventGameForm S X K D)
    (G' : EventGameForm S' X' K D) (x : X) : K :=
  ((G.pre x).map (Prod.map φ.E φ.st)).tv (G'.pre (φ.st x))

/-- **the misspecification of a move, per event type, state and action**: the total variation
distance between the image of the law of the landing state in reality and the law of the model.

* `[Field K]`, `[LinearOrder K]`: `K` is a field; `K` is linearly ordered
* `S`, `S'`, `X`, `X'`: the signatures and the states of reality and of the model
* `K`, `D`: the scalars and the laws of waiting times
* `[DecidableEq X']`: the states of the model are compared
* `φ`, `G`, `G'`: the interpretation map, reality and the model
* `e`, `y`, `a`: the event type, the pre-event state and the action, in reality

The result is a scalar, 0 if this landing commutes with the map. -/
def misLand [DecidableEq X'] (φ : InterpMap S S' X X') (G : EventGameForm S X K D)
    (G' : EventGameForm S' X' K D) (e : S.E) (y : X) (a : S.A) : K :=
  ((G.land e y a).map φ.st).tv (G'.land (φ.E e) (φ.st y) (φ.A a))

/-- **reality and a model that can be compared along an interpretation map**: both are well
formed, the policies are policies, the terminal flags, the waypoint flags and the weights of the
moves agree along the map, and the weights lie in `[0, q]` with `q ≤ 1`.  Nothing is asked of the
draws and landings: how far these fail to commute is what the bounds below measure.

* `[Field K]`, `[LinearOrder K]`, `[WaitWF D]`: `K` is a field; `K` is linearly ordered; the laws of
  waits of `D`
* `S`, `S'`, `X`, `X'`: the signatures and the states of reality and of the model
* `K`, `D`: the scalars and the laws of waiting times; `[WaitWF D]`: the well-formed ones
* `φ`: the interpretation map
* `G`, `σ`, `w`: reality, the policy in force and the weights of its moves
* `G'`, `σ'`, `w'`: the model, the believed policy and the weights of its moves
* `q`: the bound on the weights (the discount factor of one event; 1 without discounting)

The result is a proposition, the conjunction of the fields below, each of which has the
parameters of the structure. -/
structure Comparable [WaitWF D] (φ : InterpMap S S' X X') (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (w : Move S X → K) (G' : EventGameForm S' X' K D)
    (σ' : StatePolicy S' X' K) (w' : Move S' X' → K) (q : K) : Prop where
  /-- reality is well formed (parameters: those of `Comparable`) -/
  wf : G.WF
  /-- the model is well formed (parameters: those of `Comparable`) -/
  wf' : G'.WF
  /-- the policy in force is a policy of reality (parameters: those of `Comparable`) -/
  pol : σ.IsPolicyAtDraws G
  /-- the believed policy is a policy of the model (parameters: those of `Comparable`) -/
  pol' : σ'.IsPolicyAtDraws G'
  /-- the terminal flags agree; `x`: the state of reality -/
  term : ∀ x, G'.isTerminal (φ.st x) = G.isTerminal x
  /-- the waypoint flags agree; `e`, `y`: the event type and the state of reality -/
  wp : ∀ e y, G'.wp (φ.E e) (φ.st y) = G.wp e y
  /-- the weights agree; `m`: the move of reality -/
  weight : ∀ m, w' (φ.move m) = w m
  /-- the weights of reality lie in `[0, q]`; `m`: the move of reality -/
  range : ∀ m, G.IsMove m → 0 ≤ w m ∧ w m ≤ q
  /-- the weights of the model lie in `[0, q]`; `m`: the move of the model -/
  range' : ∀ m, G'.IsMove m → 0 ≤ w' m ∧ w' m ≤ q
  /-- the bound is non-negative (parameters: those of `Comparable`) -/
  q_nonneg : 0 ≤ q
  /-- the bound is at most one (parameters: those of `Comparable`) -/
  q_le_one : q ≤ 1

namespace Comparable

variable [WaitWF D] {φ : InterpMap S S' X X'} {G : EventGameForm S X K D}
  {σ : StatePolicy S X K} {w : Move S X → K} {G' : EventGameForm S' X' K D}
  {σ' : StatePolicy S' X' K} {w' : Move S' X' → K} {q : K}

/-- **from the numbers per draw and per move to the law of one move**: if the image of the law of
the draws at `x` is `ε₁`-near the model's, the image of every landing law that can occur is
`ε₂`-near the model's, and the believed policy is the image of the policy in force, then the image
of the law of one move is `(ε₁ + ε₂)`-near the model's.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: `K` is a field; `K` is
  linearly ordered; sums and products in `K` respect the order strictly; the laws of waits of `D`
* `φ`: the interpretation map (implicit)
* `G`: the game form (implicit)
* `σ`: the policy (implicit)
* `w`: a number for each move (implicit)
* `G'`: the second game form (implicit)
* `σ'`: the policy in the second game form (implicit)
* `w'`: a number for each move of the second game form (implicit)
* `q`: the bound on the weights (the discount factor of one event; 1 without discounting) (implicit)
* `ht`: `G.isTerminal x = false`
* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, states, scalars and laws of waiting times
* `h`: reality and the model can be compared (`Comparable`, with its parameters)
* `hσ`: at the images, the believed policy denotes the image of the policy in force
* `x`: the state of reality, with `ht`: it is not terminal
* `ε₁`, `h1`: the tolerance of the draws at `x`, and that it holds
* `ε₂`, `h2`: the tolerance of the landings, and that it holds at every draw and action charged

The result is `FinDist.Near (ε₁ + ε₂)` between the image of `G.moveLaw σ x` and
`G'.moveLaw σ' (φ.st x)`. -/
theorem near_moveLaw (h : φ.Comparable G σ w G' σ' w' q)
    (hσ : ∀ e y, (σ' (φ.E e) (φ.st y)).toFinsupp = Meas.map φ.A (σ e y).toFinsupp) {x : X}
    (ht : G.isTerminal x = false) {ε₁ ε₂ : K}
    (h1 : FinDist.Near ε₁ ((G.pre x).map (Prod.map φ.E φ.st)) (G'.pre (φ.st x)))
    (h2 : ∀ p a, (G.pre x).Charges p → (σ p.1 p.2).Charges a →
      FinDist.Near ε₂ ((G.land p.1 p.2 a).map φ.st)
        (G'.land (φ.E p.1) (φ.st p.2) (φ.A a))) :
    FinDist.Near (ε₁ + ε₂) ((G.moveLaw σ x).map φ.move) (G'.moveLaw σ' (φ.st x)) := by
  intro R f hR hf
  let H' : S'.E × X' → K := fun p => (σ' p.1 p.2).expect fun a =>
    (G'.land p.1 p.2 a).expect fun z => f ⟨φ.st x, p.1, p.2, a, z⟩
  let H : S.E × X → K := fun p => (σ p.1 p.2).expect fun a =>
    (G.land p.1 p.2 a).expect fun z => f ⟨φ.st x, φ.E p.1, φ.st p.2, φ.A a, φ.st z⟩
  have e1 : ((G.moveLaw σ x).map φ.move).expect f = (G.pre x).expect H := by
    simp only [EventGameForm.moveLaw, FinDist.expect_map, FinDist.expect_bind]
    rfl
  have e2 : (G'.moveLaw σ' (φ.st x)).expect f = (G'.pre (φ.st x)).expect H' := by
    simp only [EventGameForm.moveLaw, FinDist.expect_map, FinDist.expect_bind]
    rfl
  have hpre : (G.pre x).IsProb :=
    ⟨h.wf.pre_nonneg x, (h.wf.pre_mass x).resolve_left (by simp [ht])⟩
  have hH' : ∀ p, (G'.pre (φ.st x)).Charges p → 0 ≤ H' p ∧ H' p ≤ R := fun p hp =>
    FinDist.expect_mem_range (h.pol'.prob _ p hp (h.wf'.menu_ok _ p hp).1) fun a ha =>
      FinDist.expect_mem_range (h.wf'.land_prob _ p hp a (h.pol'.onMenu _ _ a ha)) fun _ _ => hf _
  have hH : ∀ p, (G.pre x).Charges p → 0 ≤ H p ∧ H p ≤ R := fun p hp =>
    FinDist.expect_mem_range (h.pol.prob _ p hp (h.wf.menu_ok _ p hp).1) fun a ha =>
      FinDist.expect_mem_range (h.wf.land_prob _ p hp a (h.pol.onMenu _ _ a ha)) fun _ _ => hf _
  -- the model's inner expectation, cut off at 0 and `R` where the model says nothing
  have hc : ∀ p, 0 ≤ max 0 (min (H' p) R) ∧ max 0 (min (H' p) R) ≤ R := fun p =>
    ⟨le_max_left _ _, max_le hR (min_le_right _ _)⟩
  have e3 : (G'.pre (φ.st x)).expect H'
      = (G'.pre (φ.st x)).expect fun p => max 0 (min (H' p) R) := by
    have hq : ∀ p, (G'.pre (φ.st x)).Charges p → H' p = max 0 (min (H' p) R) := fun p hp => by
      rw [min_eq_left (hH' p hp).2, max_eq_right (hH' p hp).1]
    exact le_antisymm
      (FinDist.expect_mono_charges (h.wf'.pre_nonneg _) fun p hp => (hq p hp).le)
      (FinDist.expect_mono_charges (h.wf'.pre_nonneg _) fun p hp => (hq p hp).ge)
  have hstep : |(G.pre x).expect H
      - (G.pre x).expect fun p => max 0 (min (H' (Prod.map φ.E φ.st p)) R)| ≤ ε₂ * R := by
    refine FinDist.abs_expect_sub_le hpre fun p hp => ?_
    have e4 : H' (Prod.map φ.E φ.st p) = (σ p.1 p.2).expect fun a =>
        (G'.land (φ.E p.1) (φ.st p.2) (φ.A a)).expect fun z =>
          f ⟨φ.st x, φ.E p.1, φ.st p.2, φ.A a, z⟩ := by
      show (σ' (φ.E p.1) (φ.st p.2)).expect _ = _
      rw [← FinDist.expect_toFinsupp, hσ, Meas.expect_map, FinDist.expect_toFinsupp]
      rfl
    have h3 : |H p - H' (Prod.map φ.E φ.st p)| ≤ ε₂ * R := by
      rw [e4]
      refine FinDist.abs_expect_sub_le (h.pol.prob _ p hp (h.wf.menu_ok _ p hp).1) fun a ha => ?_
      have := h2 p a hp ha R (fun z => f ⟨φ.st x, φ.E p.1, φ.st p.2, φ.A a, z⟩) hR fun _ => hf _
      rwa [FinDist.expect_map] at this
    have h4 := abs_le.1 h3
    have h5 := hH p hp
    refine abs_le.2 ⟨?_, ?_⟩
    · have : max 0 (min (H' (Prod.map φ.E φ.st p)) R) ≤ H p + ε₂ * R :=
        max_le (by linarith [(abs_nonneg _).trans h3]) ((min_le_left _ _).trans (by linarith))
      linarith
    · rcases le_total (H' (Prod.map φ.E φ.st p)) R with h' | h'
      · rw [min_eq_left h']
        linarith [le_max_right 0 (H' (Prod.map φ.E φ.st p))]
      · rw [min_eq_right h', max_eq_right hR]
        linarith [(abs_nonneg _).trans h3]
  have hdraw := h1 R _ hR hc
  rw [FinDist.expect_map] at hdraw
  rw [e1, e2, e3, add_mul]
  exact (abs_sub_le _ _ _).trans (by linarith)

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- the capability below the goal is the boundary value at a terminal state

* `[Field K]`: `K` is a field
* `hG`, `hσ`, `ht`: `G.RankLaw`; `σ.OnMenu G`; `G.isTerminal x = true`
* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form, with `hG`: its rank law
* `σ`: the policy, with `hσ`: it chooses from the menus
* `w`, `g`, `cont`: the weights of the moves, the goal and the boundary values
* `x`: the state, with `ht`: it is terminal

The result is `G.gacBelow w σ g cont x = cont x`. -/
theorem _root_.SafeAgents.EventGameForm.gacBelow_of_terminal (G : EventGameForm S X K D)
    (hG : G.RankLaw) (hσ : σ.OnMenu G) (w : Move S X → K) (g : X → Bool) (cont : X → K) {x : X}
    (ht : G.isTerminal x = true) : G.gacBelow w σ g cont x = cont x := by
  have h0 : (G.pre x).entries = [] := List.isEmpty_iff.1 ht
  rw [G.gacBelow_eq hG w σ hσ]
  simp [ht, EventGameForm.moveLawAt, EventGameForm.moveLaw, FinDist.reweight, FinDist.bind,
    FinDist.expect, h0]

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- the capability below the goal at a state that is not terminal, as one expectation

* `[Field K]`: `K` is a field
* `hG`, `hσ`, `ht`: `G.RankLaw`; `σ.OnMenu G`; `G.isTerminal x = false`
* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form, with `hG`: its rank law
* `σ`: the policy, with `hσ`: it chooses from the menus
* `w`, `g`, `cont`: the weights of the moves, the goal and the boundary values
* `x`: the state, with `ht`: it is not terminal

The result is the expectation, under the law of one move, of the weight times 1 (if the move hits
the goal) or the capability at the landing state. -/
theorem _root_.SafeAgents.EventGameForm.gacBelow_of_not_terminal (G : EventGameForm S X K D)
    (hG : G.RankLaw) (hσ : σ.OnMenu G) (w : Move S X → K) (g : X → Bool) (cont : X → K) {x : X}
    (ht : G.isTerminal x = false) :
    G.gacBelow w σ g cont x = (G.moveLaw σ x).expect fun m =>
      w m * if G.hit g m then 1 else G.gacBelow w σ g cont m.dst := by
  rw [G.gacBelow_eq hG w σ hσ, ht, EventGameForm.moveLawAt, FinDist.expect_reweight]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, smul_eq_mul]

/-- the capability below the goal lies in `[0, 1]`, for boundary values in `[0, 1]`

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: `K` is a field; `K` is
  linearly ordered; sums and products in `K` respect the order strictly; the laws of waits of `D`
* `hG`, `hσ`, `hw`, `hcont`: `G.WF`; `σ.IsPolicyAtDraws G`; `G.UnitWeight w`; `∀ (x : X), 0 ≤ cont x
  ∧ cont x ≤ 1`
* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form, with `hG`: it is well formed
* `σ`: the policy, with `hσ`: it is a policy at the draws
* `w`: the weights of the moves, with `hw`: they lie in `[0, 1]`
* `g`: the goal
* `cont`: the boundary values, with `hcont`: they lie in `[0, 1]`
* `n`: a bound on the rank of the state
* `x`: the state

The result is `0 ≤ G.gacBelow w σ g cont x ∧ G.gacBelow w σ g cont x ≤ 1`. -/
theorem _root_.SafeAgents.EventGameForm.gacBelow_mem_unit (G : EventGameForm S X K D) (hG : G.WF)
    (hσ : σ.IsPolicyAtDraws G) (hw : G.UnitWeight w) (g : X → Bool) {cont : X → K}
    (hcont : ∀ x, 0 ≤ cont x ∧ cont x ≤ 1) (n : ℕ) :
    ∀ x, G.rank x < n → 0 ≤ G.gacBelow w σ g cont x ∧ G.gacBelow w σ g cont x ≤ 1 := by
  induction n with
  | zero => exact fun x hx => absurd hx (Nat.not_lt_zero _)
  | succ n ih =>
    intro x hx
    rcases Bool.eq_false_or_eq_true (G.isTerminal x) with ht | ht
    · rw [G.gacBelow_of_terminal hG.rank_lt hσ.onMenu w g cont ht]
      exact hcont x
    · rw [G.gacBelow_of_not_terminal hG.rank_lt hσ.onMenu w g cont ht]
      refine FinDist.expect_mem_range (G.moveLaw_isProb hG hσ ht) fun m hm => ?_
      obtain ⟨hsrc, hmv, -⟩ := G.moveLaw_charges hσ.onMenu hm
      have hlt := hG.rank_lt m hmv
      have h1 : 0 ≤ (if G.hit g m then 1 else G.gacBelow w σ g cont m.dst)
          ∧ (if G.hit g m then 1 else G.gacBelow w σ g cont m.dst) ≤ 1 := by
        split_ifs
        · exact ⟨zero_le_one, le_rfl⟩
        · exact ih m.dst (by rw [hsrc] at hlt; omega)
      exact ⟨mul_nonneg (hw m hmv).1 h1.1,
        (mul_le_of_le_one_left h1.1 (hw m hmv).2).trans h1.2⟩

/-- **the error below the goal, after at most `n` events**

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: `K` is a field; `K` is
  linearly ordered; sums and products in `K` respect the order strictly; the laws of waits of `D`
* `φ`: the interpretation map (implicit)
* `G`: the game form (implicit)
* `σ`: the policy (implicit)
* `w`: a number for each move (implicit)
* `G'`: the second game form (implicit)
* `σ'`: the policy in the second game form (implicit)
* `w'`: a number for each move of the second game form (implicit)
* `q`: the bound on the weights (the discount factor of one event; 1 without discounting) (implicit)
* `hε0`, `hε1`, `hcont`: `0 ≤ ε`; `ε ≤ 1`; `∀ (x : X'), 0 ≤ cont x ∧ cont x ≤ 1`
* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, states, scalars and laws of waiting times
* `h`: reality and the model can be compared (`Comparable`, with its parameters)
* `ε`: the tolerance per event, with `hε0`, `hε1`: it lies in `[0, 1]`
* `hnear`: at every state that is not terminal, the image of the law of one move is `ε`-near the
  model's
* `g`: the goal, a set of states of the model
* `cont`: the boundary values at the states of the model, with `hcont`: they lie in `[0, 1]`
* `n`: a bound on the number of further events
* `x`: the state of reality, with `hx`: its rank is at most `n`

The result is that the two capabilities below the goal differ by at most `errBound q ε n`. -/
theorem gacBelow_error_le (h : φ.Comparable G σ w G' σ' w' q) {ε : K} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hnear : ∀ x, G.isTerminal x = false →
      FinDist.Near ε ((G.moveLaw σ x).map φ.move) (G'.moveLaw σ' (φ.st x)))
    (g : X' → Bool) {cont : X' → K} (hcont : ∀ x, 0 ≤ cont x ∧ cont x ≤ 1) (n : ℕ) :
    ∀ x, G.rank x ≤ n → |G'.gacBelow w' σ' g cont (φ.st x)
      - G.gacBelow w σ (g ∘ φ.st) (cont ∘ φ.st) x| ≤ errBound q ε n := by
  have hhit : ∀ m, G'.hit g (φ.move m) = G.hit (g ∘ φ.st) m :=
    G.hit_map G' φ.E φ.A φ.st h.wp fun _ => rfl
  have hu1 : G.UnitWeight w := fun m hm => ⟨(h.range m hm).1, (h.range m hm).2.trans h.q_le_one⟩
  have hu1' : G'.UnitWeight w' :=
    fun m hm => ⟨(h.range' m hm).1, (h.range' m hm).2.trans h.q_le_one⟩
  have hb := errBound_mem h.q_nonneg h.q_le_one hε0 hε1
  -- one factor in `[0, q]` times a number in `[0, 1]`
  have hprod : ∀ {a b : K}, 0 ≤ a ∧ a ≤ q → 0 ≤ b ∧ b ≤ 1 → 0 ≤ a * b ∧ a * b ≤ q :=
    fun ha hb => ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩
  induction n with
  | zero =>
    intro x hx
    rcases Bool.eq_false_or_eq_true (G.isTerminal x) with ht | ht
    · rw [G.gacBelow_of_terminal h.wf.rank_lt h.pol.onMenu _ _ _ ht,
        G'.gacBelow_of_terminal h.wf'.rank_lt h.pol'.onMenu _ _ _ ((h.term x).trans ht)]
      simp [errBound]
    · obtain ⟨m, hm, rfl⟩ := G.exists_move h.wf h.pol ht
      have := h.wf.rank_lt m hm
      omega
  | succ n ih =>
    intro x hx
    rcases Bool.eq_false_or_eq_true (G.isTerminal x) with ht | ht
    · rw [G.gacBelow_of_terminal h.wf.rank_lt h.pol.onMenu _ _ _ ht,
        G'.gacBelow_of_terminal h.wf'.rank_lt h.pol'.onMenu _ _ _ ((h.term x).trans ht)]
      simpa using (hb (n + 1)).1
    · have ht' : G'.isTerminal (φ.st x) = false := (h.term x).trans ht
      rw [G.gacBelow_of_not_terminal h.wf.rank_lt h.pol.onMenu _ _ _ ht,
        G'.gacBelow_of_not_terminal h.wf'.rank_lt h.pol'.onMenu _ _ _ ht']
      have key := near_step φ.move (G.moveLaw_isProb h.wf h.pol ht)
        (G'.moveLaw_isProb h.wf' h.pol' ht') (hnear x ht)
        (mul_le_of_le_one_right h.q_nonneg (hb n).2)
        (u := fun m => w m * if G.hit (g ∘ φ.st) m then 1
          else G.gacBelow w σ (g ∘ φ.st) (cont ∘ φ.st) m.dst)
        (u' := fun m => w' m * if G'.hit g m then 1 else G'.gacBelow w' σ' g cont m.dst)
        (fun m hm => by
          obtain ⟨-, hmv, -⟩ := G.moveLaw_charges h.pol.onMenu hm
          refine hprod (h.range m hmv) ?_
          split_ifs
          · exact ⟨zero_le_one, le_rfl⟩
          · exact G.gacBelow_mem_unit h.wf h.pol hu1 _ (fun _ => hcont _) _ _ (Nat.lt_succ_self _))
        (fun m hm => by
          obtain ⟨-, hmv, -⟩ := G'.moveLaw_charges h.pol'.onMenu hm
          refine hprod (h.range' m hmv) ?_
          split_ifs
          · exact ⟨zero_le_one, le_rfl⟩
          · exact G'.gacBelow_mem_unit h.wf' h.pol' hu1' _ hcont _ _ (Nat.lt_succ_self _))
        (fun m hm => by
          obtain ⟨hsrc, hmv, -⟩ := G.moveLaw_charges h.pol.onMenu hm
          have hlt := h.wf.rank_lt m hmv
          rw [h.weight, hhit, ← mul_sub, abs_mul, abs_of_nonneg (h.range m hmv).1]
          refine mul_le_mul (h.range m hmv).2 ?_ (abs_nonneg _) h.q_nonneg
          split_ifs
          · simpa using (hb n).1
          · exact ih m.dst (by rw [hsrc] at hlt; omega))
      refine key.trans (le_of_eq ?_)
      rw [errBound]
      ring

/-- **a misspecification bound for a capability**: with a tolerance `ε` per event and weights of
at most `q`, the capability of a goal in the model differs from the capability in reality, for the
goal and boundary values pulled back along the map, by at most
`errBound q ε n = q ε ∑_{i<n} (q (1 - ε))^i`, where `n` is the rank of the state, a bound on the
number of further events.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: `K` is a field; `K` is
  linearly ordered; sums and products in `K` respect the order strictly; the laws of waits of `D`
* `φ`: the interpretation map (implicit)
* `G`: the game form (implicit)
* `σ`: the policy (implicit)
* `w`: a number for each move (implicit)
* `G'`: the second game form (implicit)
* `σ'`: the policy in the second game form (implicit)
* `w'`: a number for each move of the second game form (implicit)
* `q`: the bound on the weights (the discount factor of one event; 1 without discounting) (implicit)
* `hε0`, `hε1`, `hcont`: `0 ≤ ε`; `ε ≤ 1`; `∀ (x : X'), 0 ≤ cont x ∧ cont x ≤ 1`
* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, states, scalars and laws of waiting times
* `h`: reality and the model can be compared (`Comparable`, with its parameters)
* `ε`: the tolerance per event, with `hε0`, `hε1`: it lies in `[0, 1]`
* `hnear`: at every state that is not terminal, the image of the law of one move is `ε`-near the
  model's (sufficient: the numbers per draw and per move, `near_moveLaw`)
* `g`: the goal, a set of states of the model
* `cont`: the boundary values at the states of the model, with `hcont`: they lie in `[0, 1]`
* `x`: the state of reality

The result is a bound for the absolute value of the difference. -/
theorem gac_error_le (h : φ.Comparable G σ w G' σ' w' q) {ε : K} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hnear : ∀ x, G.isTerminal x = false →
      FinDist.Near ε ((G.moveLaw σ x).map φ.move) (G'.moveLaw σ' (φ.st x)))
    (g : X' → Bool) {cont : X' → K} (hcont : ∀ x, 0 ≤ cont x ∧ cont x ≤ 1) (x : X) :
    |G'.gac w' σ' g cont (φ.st x) - G.gac w σ (g ∘ φ.st) (cont ∘ φ.st) x|
      ≤ errBound q ε (G.rank x) := by
  unfold EventGameForm.gac
  rw [Function.comp_apply]
  split_ifs
  · simpa using (errBound_mem h.q_nonneg h.q_le_one hε0 hε1 _).1
  · exact h.gacBelow_error_le hε0 hε1 hnear g hcont _ x le_rfl

end Comparable

end InterpMap

end SafeAgents
