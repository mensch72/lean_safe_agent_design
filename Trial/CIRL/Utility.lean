import Trial.Mind.Belief
import SafeAgents.Bridges.Mathlib
import Trial.Models.Discount

/-!
# Trial: utility goals, the label, the prior and the values of an assistance game (plan task 2.4)

The specification is `notes/assistance-games.md`, Sections 1, 3 and 6.2, with the answers of
ruling 86 (Section 10 there).  Nothing here changes the core or another trial file.  The names are
in the namespace `SafeAgents.CIRL`, the name of the planned strand library.

* **Utility goals** (Section 1.2).  `UtilMeaning` (reward at the landing, stopping factor, final
  value, the human's own discount as a weight on laws of waits), `UtilFamily`,
  `UtilFamily.ofMeanings`, `UtilMeaning.ofReach`, `UtilMeaning.pull`, `UtilFamily.pull`.
* **The human's own discount** (Section 3.2; ruling 86 (a)): any weight on laws; exponential is a
  named property, `ExpAt` and `LaplaceAt`, asked by `utilWeight_unitWeight` and
  `utilWeight_unitWeight_laplace` only.
* **The prior** (Section 1.3).  `Assist` with `Assist.WF`, `Assist.closed`.
* **The values** (Section 3).  `utilValue` with `utilValue_eq` and `utilValue_ofReach` (a reach
  goal is GAC, by `rfl`); `histSum` and `utilValue_eq_pathLaw` (proved for commutative scalars,
  task 5.2);
  `Assist.value`, `meanValue` (the value from a state under a belief).
* **The label** (Section 1.1).  `withLabel`, `withLabel_hypFixed`, `withLabel_wf`, `byLabel`,
  `labelValue`, `labelValue_withLabel`, `value_atPrior`.
* **For the kernel.**  `linValue_eq_table`, `linValue_eq_tableReach`, `linValue_eq_tableT`: a
  linear metric is its table on a list that passes `closedB`, for instance the reachable states,
  also on the trie with a key (`tableValueT`).

Deviation from Section 6.2: `UtilMeaning.ofReach` takes the form, since a hit reads the waypoint
flag of the move (`EventGameForm.hit`).
-/

namespace SafeAgents
namespace CIRL

open EventGameForm

variable {S : GameSig} {X K D Γ : Type}

/-! ### Section 1.2: utility goals and their meaning -/

/-- **the meaning of a utility goal in a model**: the arguments of a linear metric and the
human's own discount (ruling 21: the discount sits inside the goal).  Mathematically a tuple
`u = (r, κ, F, δ)`: a move `m` pays `r(m)` at its landing and passes on the value of its landing
state with the factor `κ(m)`, a terminal state `x` is worth `F(x)`, and a move whose wait has the
law `ℓ` is weighted by `δ(ℓ)`; the value is `V(x) = [x terminal] F(x) + E_m[δ(hold m) (r(m) +
κ(m) V(m.dst))]` (`utilValue_eq`).

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states
* `K`: the scalars, the type of the rewards, factors and values
* `D`: the laws of waiting times, the arguments of the discount

The result is the type of such meanings; `UtilMeaning.mk` makes one from its four fields. -/
structure UtilMeaning (S : GameSig) (X K D : Type) where
  /-- the reward `r(m)`, received at the landing of the move `m` -/
  reward : Move S X → K
  /-- the stopping factor `κ(m)` of the move `m`: 1 continues the sum; 0 ends it -/
  factor : Move S X → K
  /-- the final value `F(x)` at a terminal state `x` -/
  final : X → K
  /-- the human's own discount `δ`: a weight `δ(ℓ)` for every law `ℓ` of a wait -/
  disc : D → K

/-- **utility goals**: a goal family whose meanings are utility meanings; no volume, no prior.
The labels serve as their own aims (`GoalFamily Γ Γ _`).

* `S`: the signature of the game form
* `X`: the states
* `K`: the scalars
* `D`: the laws of waiting times
* `Γ`: the labels of the utility goals, also the type of the aims

The result is the type `GoalFamily Γ Γ (UtilMeaning S X K D)`: a carrier on the labels, a
utility meaning for each label and a list of aims for each label. -/
abbrev UtilFamily (S : GameSig) (X K D Γ : Type) : Type := GoalFamily Γ Γ (UtilMeaning S X K D)

/-- the utility family of a list of meanings: every label aims at itself

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `carrier`: which labels are goals of the family
* `meaning`: the utility meaning of each label

The result is the family `⟨carrier, meaning, θ ↦ [θ]⟩`. -/
def UtilFamily.ofMeanings (carrier : Γ → Prop) (meaning : Γ → UtilMeaning S X K D) :
    UtilFamily S X K D Γ := ⟨carrier, meaning, fun θ => [θ]⟩

/-- **a reach goal as a utility**: reward 1 and factor 0 at a hit, reward 0 and factor 1
elsewhere, the continuation value `cont` at terminal states (a hit reads the form's waypoint
flag, so the form is an argument)

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Zero K]`, `[One K]`: the rewards and factors 0 and 1
* `G`: the event game form whose waypoint flag a hit reads (`EventGameForm.hit`)
* `g`: the goal states, as a Boolean test
* `δ`: the discount, the weight of each law of a wait
* `cont`: the continuation value at terminal states

The result is the utility meaning with `r = [hit]`, `κ = 1 − [hit]`, `F = cont`, discount `δ`. -/
def UtilMeaning.ofReach [Zero K] [One K] (G : EventGameForm S X K D) (g : X → Bool) (δ : D → K)
    (cont : X → K) : UtilMeaning S X K D where
  reward m := if G.hit g m then 1 else 0
  factor m := if G.hit g m then 0 else 1
  final := cont
  disc := δ

/-- a meaning pulled back to a form with a component, along `Move.forget`

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Mem`: the added component of the states (a memory, a label)
* `u`: the meaning on the states `X`

The result is the meaning on the states `X × Mem` that reads every move and state through its
`X` part: `r(m) = u.reward (m.forget)`, likewise the factor, `F(x, μ) = u.final x`, the same
discount. -/
def UtilMeaning.pull {Mem : Type} (u : UtilMeaning S X K D) : UtilMeaning S (X × Mem) K D where
  reward m := u.reward m.forget
  factor m := u.factor m.forget
  final z := u.final z.1
  disc := u.disc

/-- the family of the pulled meanings

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `Mem`: the added component of the states
* `𝒰`: the family on the states `X`

The result is the family on the states `X × Mem` with the same carrier and aims, and the meaning
of each label pulled back (`UtilMeaning.pull`). -/
def UtilFamily.pull {Mem : Type} (𝒰 : UtilFamily S X K D Γ) : UtilFamily S (X × Mem) K D Γ :=
  ⟨𝒰.carrier, fun θ => (𝒰.meaning θ).pull, 𝒰.aims⟩

/-! ### Section 3.2: exponential discounting, a named property (ruling 86 (a)) -/

/-- the human's own discount is exponential at the rate `ω`, on the finite family

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Field K]`: the division in the standard weight of a clock
* `u`: the meaning, with the finite laws of waits `WaitLaw K`
* `ω`: the discount rate
* `χ`: the factor of a fixed duration (for example `d ↦ e^{−ω d}`)

The result is the proposition `u.disc = WaitLaw.discount ω χ`. -/
def ExpAt [Field K] (u : UtilMeaning S X K (WaitLaw K)) (ω : K) (χ : K → K) : Prop :=
  u.disc = WaitLaw.discount ω χ

/-- the human's own discount is exponential at the rate `ω`, on Mathlib's laws on `[0, ∞)`

* `S`, `X`: the signature and the states
* `u`: the meaning, real-valued, with Mathlib's probability measures on `ℝ≥0` as laws of waits
* `ω`: the discount rate

The result is the proposition `u.disc = laplaceWeight ω`: the discount of a law `μ` is its
Laplace transform `∫ e^{−ω t} dμ(t)`. -/
def LaplaceAt (u : UtilMeaning S X ℝ (MeasureTheory.ProbabilityMeasure NNReal)) (ω : ℝ) : Prop :=
  u.disc = laplaceWeight ω

/-! ### Section 1.3: the prior -/

/-- **the data of an assistance game**: the principal, and the prior over its labels

* `S`: the signature of the game (its movers)
* `K`: the scalars, the type of the prior's weights
* `Γ`: the labels of the principal's utility goals

The result is the type of such data; `Assist.mk` makes one from its two fields. -/
structure Assist (S : GameSig) (K Γ : Type) where
  /-- the human whose label is unknown -/
  principal : S.M
  /-- the AI player's prior over the labels, a weighted list on `Γ` -/
  prior : FinDist K Γ

/-- the laws of an assistance game for a record: the prior is a probability that charges only
goals of the principal's family, and the principal is a believed player

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and the order in which a probability is
  stated
* `A`: the assistance game
* `H`: the record, with utility families over the labels `Γ` as the humans' goal families

The result is a proposition: the conjunction of its three fields. -/
structure Assist.WF [Semiring K] [PartialOrder K] (A : Assist S K Γ)
    (H : HumanModel S (UtilFamily S X K D Γ) Γ X K) : Prop where
  /-- the prior is a probability distribution (weights `≥ 0`, total mass 1) -/
  prior_prob : A.prior.IsProb
  /-- every label `θ` that the prior charges is a goal of the principal's family in the record -/
  prior_carrier : ∀ θ, A.prior.Charges θ → (H.goals A.principal).carrier θ
  /-- the principal is a believed player of the record, not one of the modeller's own movers -/
  principal_believed : H.believed A.principal = true

/-- **the standard behaviour given a label**: the model closed with the AI player's profile and
the record's believed behaviour while the principal has the utility `θ`

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `A`: the assistance game, read for its principal
* `H`: the record, read for the believed behaviour while the principal aims at `θ`
* `G`: the event game form
* `π`: the AI player's profile (of the own movers, chance and the ambiguity agent)
* `θ`: the label of the principal

The result is the state policy `H.aimed G π A.principal θ` of `G`. -/
def Assist.closed (A : Assist S K Γ) (H : HumanModel S (UtilFamily S X K D Γ) Γ X K)
    (G : EventGameForm S X K D) (π : Profile S K) (θ : Γ) : StatePolicy S X K :=
  H.aimed G π A.principal θ

/-! ### Section 3.1: the value of a meaning -/

/-- **the value of a meaning** under the state policy `σ`: the linear metric with the weight of
every move given by the human's own discount, the reward as contribution, the stopping factor,
and the final value at terminal states.  Mathematically the solution `V` of
`V(x) = [x terminal] F(x) + E_m[δ(hold m) (r(m) + κ(m) V(m.dst))]` (`utilValue_eq`).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Semiring K]`: the sums and products of the linear metric
* `G`: the event game form
* `u`: the meaning `(r, κ, F, δ)`
* `σ`: the state policy under which the moves are drawn

The result is the value function, from the states to `K`. -/
noncomputable def utilValue [Semiring K] (G : EventGameForm S X K D) (u : UtilMeaning S X K D)
    (σ : StatePolicy S X K) : X → K :=
  G.linValue (G.weight u.disc) σ u.reward u.factor u.final

/-- **the defining equation**: the final value at a terminal state, plus the mean over the move
law, every move weighted by the discount of its wait, of the reward plus the factor times the
value at the landing state

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Semiring K]`: the sums and products of the linear metric
* `G`: the event game form
* `hG`: the rank law of `G` (`RankLaw`): every move lowers the rank
* `u`: the meaning
* `σ`: the state policy
* `hσ`: `σ` charges only menu actions of `G`
* `x`: the state at which the equation is read

The result is the equation
`V(x) = [x terminal] F(x) + E_{m ∼ moveLawAt (weight δ) σ x}[r(m) + κ(m) V(m.dst)]`. -/
theorem utilValue_eq [Semiring K] (G : EventGameForm S X K D) (hG : G.RankLaw)
    (u : UtilMeaning S X K D) (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (x : X) :
    utilValue G u σ x = (if G.isTerminal x then u.final x else 0)
      + (G.moveLawAt (G.weight u.disc) σ x).expect fun m =>
          u.reward m + u.factor m * utilValue G u σ m.dst :=
  G.linValue_eq hG _ σ hσ _ _ _ x

/-- **a reach goal is the special case**: its value is GAC below the start state

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Semiring K]`: the sums and products of the linear metric
* `G`: the event game form
* `g`: the goal states, as a Boolean test
* `δ`: the discount, the weight of each law of a wait
* `cont`: the continuation value at terminal states
* `σ`: the state policy

The result is the equation `utilValue G (ofReach G g δ cont) σ = G.gacBelow (G.weight δ) σ g
cont`, by `rfl`. -/
theorem utilValue_ofReach [Semiring K] (G : EventGameForm S X K D) (g : X → Bool) (δ : D → K)
    (cont : X → K) (σ : StatePolicy S X K) :
    utilValue G (UtilMeaning.ofReach G g δ cont) σ = G.gacBelow (G.weight δ) σ g cont :=
  rfl

/-! ### Section 3.2: the weights of a meaning are unit weights where the discount is
exponential -/

/-- a product of numbers in `[0, 1]` is at most 1

* `K`: the scalars
* `[CommSemiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered commutative semiring
* `l`: the list of numbers

The result is the implication: if every entry of `l` is `≥ 0` and `≤ 1`, then `∏ l ≤ 1`. -/
theorem prod_le_one_of [CommSemiring K] [PartialOrder K] [IsOrderedRing K] :
    ∀ l : List K, (∀ x ∈ l, 0 ≤ x) → (∀ x ∈ l, x ≤ 1) → l.prod ≤ 1
  | [], _, _ => le_refl _
  | a :: l, h0, h1 => by
    rw [List.prod_cons]
    calc a * l.prod ≤ 1 * 1 :=
          mul_le_mul (h1 a List.mem_cons_self)
            (prod_le_one_of l (fun x hx => h0 x (List.mem_cons_of_mem a hx))
              (fun x hx => h1 x (List.mem_cons_of_mem a hx)))
            (List.prod_nonneg fun x hx => h0 x (List.mem_cons_of_mem a hx)) zero_le_one
      _ = 1 := one_mul 1

/-- the multiplicative weight of a probability whose charged pieces have weights in `[0, 1]` is
at most 1

* `K`: the scalars
* `[CommSemiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered commutative semiring
* `w`: the weight of each piece of a wait
* `l`: the law of a wait, a weighted list of sequences of pieces
* `hl`: `l` is a probability
* `h0`: every piece of every charged sequence has a weight `≥ 0`
* `h1`: every piece of every charged sequence has a weight `≤ 1`

The result is `WaitLaw.weightOf w l = E_{ps ∼ l}[∏_{p ∈ ps} w(p)] ≤ 1`. -/
theorem weightOf_le_one [CommSemiring K] [PartialOrder K] [IsOrderedRing K]
    {w : WaitPiece K → K} {l : WaitLaw K} (hl : l.IsProb)
    (h0 : ∀ ps, l.Charges ps → ∀ p ∈ ps, 0 ≤ w p)
    (h1 : ∀ ps, l.Charges ps → ∀ p ∈ ps, w p ≤ 1) : WaitLaw.weightOf w l ≤ 1 := by
  unfold WaitLaw.weightOf FinDist.expect
  rw [← hl.2]
  unfold FinDist.mass
  refine List.sum_le_sum fun q hq => ?_
  simp only [smul_eq_mul]
  by_cases hw : q.2 = 0
  · simp [hw]
  · have hc : l.Charges q.1 := ⟨q.2, hq, hw⟩
    calc q.2 * (q.1.map w).prod ≤ q.2 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (hl.1 q hq)
          refine prod_le_one_of _ (fun x hx => ?_) (fun x hx => ?_)
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
            exact h0 _ hc p hp
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
            exact h1 _ hc p hp
      _ = q.2 := mul_one _

/-- **the weights of a meaning are unit weights** where its discount is exponential at a rate
`ω ≥ 0` with factors in `[0, 1]`, on a well-formed form whose charged pieces have weights at
most 1 (fixed durations and clocks have, `WaitPiece.discount_fixed_le_one` and
`WaitPiece.discount_clock_le_one`; a cut clock under the link of
`WaitPiece.discount_cut_le_one_iff`)

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `G`: the event game form, with the finite laws of waits
* `hG`: `G` is well formed
* `u`: the meaning
* `ω`: the discount rate
* `χ`: the factor of a fixed duration
* `hu`: the discount of `u` is exponential at the rate `ω` with the factor `χ` (`ExpAt`)
* `hω`: the rate is `≥ 0`
* `hχ0`: `χ d ≥ 0` for every duration `d ≥ 0`
* `hχ1`: `χ d ≤ 1` for every duration `d ≥ 0`
* `hp`: every piece charged in the law of the wait of a move of `G` has a standard weight
  `≤ 1`

The result is `G.UnitWeight (G.weight u.disc)`: every move of `G` has a weight in `[0, 1]`. -/
theorem utilWeight_unitWeight [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {G : EventGameForm S X K} (hG : G.WF) {u : UtilMeaning S X K (WaitLaw K)} {ω : K}
    {χ : K → K} (hu : ExpAt u ω χ) (hω : 0 ≤ ω) (hχ0 : ∀ d, 0 ≤ d → 0 ≤ χ d)
    (hχ1 : ∀ d, 0 ≤ d → χ d ≤ 1)
    (hp : ∀ m, G.IsMove m → ∀ ps, (G.hold m).Charges ps → ∀ p ∈ ps, p.discount ω χ ≤ 1) :
    G.UnitWeight (G.weight u.disc) := by
  intro m hm
  have hl : (G.hold m).WF := hG.hold_wf m hm
  show 0 ≤ u.disc (G.hold m) ∧ u.disc (G.hold m) ≤ 1
  rw [show u.disc = WaitLaw.discount ω χ from hu]
  refine ⟨WaitLaw.discount_nonneg hω hχ0 hχ1 hl, weightOf_le_one hl.1 ?_ (hp m hm)⟩
  exact fun ps hps p hpp => WaitPiece.discount_nonneg hω hχ0 hχ1 (hl.2 ps hps p hpp)

/-- the same on Mathlib's laws, where the discount is the Laplace weight at a rate `ω ≥ 0`

* `S`, `X`: the signature and the states
* `G`: the real event game form whose laws of waits are probability measures on `ℝ≥0`
* `u`: the meaning
* `ω`: the discount rate
* `hu`: the discount of `u` is the Laplace weight at `ω` (`LaplaceAt`)
* `hω`: the rate is `≥ 0`

The result is `G.UnitWeight (G.weight u.disc)`: every move of `G` has a weight in `[0, 1]`. -/
theorem utilWeight_unitWeight_laplace
    {G : EventGameForm S X ℝ (MeasureTheory.ProbabilityMeasure NNReal)}
    {u : UtilMeaning S X ℝ (MeasureTheory.ProbabilityMeasure NNReal)} {ω : ℝ} (hu : LaplaceAt u ω)
    (hω : 0 ≤ ω) : G.UnitWeight (G.weight u.disc) := by
  rw [show u.disc = laplaceWeight ω from hu]
  exact G.laplaceWeight_unitWeight hω

/-! ### Section 3.2: the value as an expected discounted sum -/

/-- the discounted sum of the meaning along a history from `x`: every reward weighted by the
weights and factors of the moves up to it, and the final value at the end if it is terminal.
Mathematically, for the history `m₁ … mₙ` from `x` ending in `xₙ`,
`∑_{t ≤ n} (∏_{s < t} w(m_s) κ(m_s)) w(m_t) r(m_t) + (∏_{s ≤ n} w(m_s) κ(m_s)) [xₙ terminal]
F(xₙ)`, with `w = G.weight u.disc`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Semiring K]`: the sums and products
* `G`: the event game form, read for the laws of the waits and the terminal states
* `u`: the meaning

The result is the function that takes the start state `x` and the history (a list of moves) to
the sum, an element of `K`. -/
def histSum [Semiring K] (G : EventGameForm S X K D) (u : UtilMeaning S X K D) :
    X → List (Move S X) → K
  | x, [] => if G.isTerminal x then u.final x else 0
  | _, m :: h => G.weight u.disc m * (u.reward m + u.factor m * histSum G u m.dst h)

/-- **A constant factor leaves a finite expectation** over a commutative semiring.

* `α`, `K`: the points and the scalars
* `[CommSemiring K]`: commutative multiplication for moving the factor through the weights
* `d`: the finite distribution
* `c`: the constant factor
* `f`: the integrand

The result is `d.expect (fun a => c * f a) = c * d.expect f`. -/
private theorem expect_mul_left [CommSemiring K] {α : Type} (d : FinDist K α) (c : K)
    (f : α → K) : d.expect (fun a => c * f a) = c * d.expect f := by
  simp only [FinDist.expect, smul_eq_mul]
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  ring

/-- **The expectation of a constant is the constant times the mass.**

* `α`, `K`: the points and the scalars
* `[CommSemiring K]`: commutative multiplication for the expectation algebra
* `d`: the finite distribution
* `c`: the constant

The result is `d.expect (fun _ => c) = c * d.mass`. -/
private theorem expect_const [CommSemiring K] {α : Type} (d : FinDist K α) (c : K) :
    d.expect (fun _ => c) = c * d.mass := by
  rw [FinDist.mass_eq_expect, ← expect_mul_left, mul_one]

/-- **There is no charged move from a terminal state**, so every expectation under its move law
is zero.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the arithmetic of the move weights
* `G`: the event game form
* `σ`: the state policy
* `x`: the state
* `hx`: `x` is terminal
* `f`: the integrand

The result is `(G.moveLaw σ x).expect f = 0`. -/
private theorem expect_moveLaw_terminal [Semiring K] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) {x : X} (hx : G.isTerminal x = true) (f : Move S X → K) :
    (G.moveLaw σ x).expect f = 0 := by
  have h : (G.pre x).entries = [] := by simpa [EventGameForm.isTerminal] using hx
  rw [EventGameForm.moveLaw, FinDist.expect_bind]
  simp [FinDist.expect, h]

/-- **The utility value at a terminal state is its final value.**

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Semiring K]`: the arithmetic of the utility values
* `G`: the event game form
* `hG`: `G` obeys the rank law
* `u`: the utility meaning
* `σ`: the state policy
* `hσ`: `σ` charges only menu actions
* `x`: the state
* `hx`: `x` is terminal

The result is `utilValue G u σ x = u.final x`. -/
private theorem utilValue_terminal [Semiring K] (G : EventGameForm S X K D) (hG : G.RankLaw)
    (u : UtilMeaning S X K D) (σ : StatePolicy S X K) (hσ : σ.OnMenu G) {x : X}
    (hx : G.isTerminal x = true) : utilValue G u σ x = u.final x := by
  rw [utilValue_eq G hG u σ hσ x]
  simp only [hx, ↓reduceIte]
  rw [EventGameForm.moveLawAt, FinDist.expect_reweight, expect_moveLaw_terminal G σ hx,
    add_zero]

/-- **The path-law expectation computes the utility value with any fuel at least the rank.**

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[CommSemiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`, `[Nontrivial K]`: the ordered
  nontrivial commutative scalars
* `[WaitWF D]`: well-formed waiting laws
* `G`: the event game form
* `hG`: `G` is well formed
* `u`: the utility meaning
* `σ`: the state policy
* `hσ`: `σ` is a policy at the draws
* `n`: the available fuel
* `x`: the start state

The premise is `G.rank x ≤ n`. The result is
`utilValue G u σ x = (G.pathLaw σ n x).expect (histSum G u x)`. -/
private theorem utilValue_eq_pathLaw_of_rank_le [CommSemiring K] [PartialOrder K]
    [IsOrderedRing K] [Nontrivial K] [WaitWF D] (G : EventGameForm S X K D) (hG : G.WF)
    (u : UtilMeaning S X K D) (σ : StatePolicy S X K) (hσ : σ.IsPolicyAtDraws G) :
    ∀ (n : ℕ) (x : X), G.rank x ≤ n →
      utilValue G u σ x = (G.pathLaw σ n x).expect (histSum G u x) := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have hzero : G.rank x = 0 := Nat.eq_zero_of_le_zero hx
    by_cases ht : G.isTerminal x = true
    · rw [utilValue_terminal G hG.rank_lt u σ hσ.onMenu ht]
      simp [EventGameForm.pathLaw, histSum, ht]
    · obtain ⟨m, hm, hsrc⟩ := G.exists_move hG hσ (Bool.eq_false_of_not_eq_true ht)
      have hlt := hG.rank_lt m hm
      rw [hsrc, hzero] at hlt
      omega
  | succ n ih =>
    intro x hx
    by_cases ht : G.isTerminal x = true
    · rw [utilValue_terminal G hG.rank_lt u σ hσ.onMenu ht]
      simp [EventGameForm.pathLaw, histSum, ht]
    · have hnt : G.isTerminal x = false := Bool.eq_false_of_not_eq_true ht
      rw [utilValue_eq G hG.rank_lt u σ hσ.onMenu x]
      simp only [hnt, Bool.false_eq_true, ↓reduceIte, zero_add, EventGameForm.pathLaw,
        FinDist.expect_bind, FinDist.expect_map, EventGameForm.moveLawAt,
        FinDist.expect_reweight, smul_eq_mul]
      apply FinDist.expect_congr
      rintro ⟨m, w⟩ hm hw
      have hmc : (G.moveLaw σ x).Charges m := ⟨w, hm, hw⟩
      obtain ⟨hsrc, hmv, -⟩ := G.moveLaw_charges hσ.onMenu hmc
      have hbound : G.rank m.dst ≤ n := by
        have hlt := hG.rank_lt m hmv
        rw [hsrc] at hlt
        omega
      change G.weight u.disc m * (u.reward m + u.factor m * utilValue G u σ m.dst) =
        (G.pathLaw σ n m.dst).expect (fun h =>
          G.weight u.disc m * (u.reward m + u.factor m * histSum G u m.dst h))
      rw [ih m.dst hbound]
      have hmass : (G.pathLaw σ n m.dst).mass = 1 := (G.pathLaw_isProb hG σ hσ n m.dst).2
      calc
        G.weight u.disc m * (u.reward m + u.factor m *
            (G.pathLaw σ n m.dst).expect (histSum G u m.dst)) =
            (G.weight u.disc m * u.reward m) * (G.pathLaw σ n m.dst).mass +
              (G.weight u.disc m * u.factor m) *
                (G.pathLaw σ n m.dst).expect (histSum G u m.dst) := by
            rw [hmass]
            ring
        _ = (G.pathLaw σ n m.dst).expect (fun _ => G.weight u.disc m * u.reward m) +
              (G.pathLaw σ n m.dst).expect (fun h =>
                (G.weight u.disc m * u.factor m) * histSum G u m.dst h) := by
            rw [expect_const, expect_mul_left]
        _ = (G.pathLaw σ n m.dst).expect (fun h =>
              G.weight u.disc m * u.reward m +
                (G.weight u.disc m * u.factor m) * histSum G u m.dst h) :=
            (FinDist.expect_add_fun _ _ _).symm
        _ = (G.pathLaw σ n m.dst).expect (fun h =>
              G.weight u.disc m * (u.reward m + u.factor m * histSum G u m.dst h)) := by
            congr 1
            funext h
            ring

/-- **The value of a meaning is the mean of its discounted sum under the path law** (task 5.2;
step (2) of Section 3.2). Commutativity is needed to move the utility discounts through the
path-law probabilities; the trivial semiring is handled separately.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[CommSemiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered commutative semiring
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `hG`: `G` is well formed
* `u`: the meaning
* `σ`: the state policy
* `hσ`: `σ` is a policy at the draws of `G` (`IsPolicyAtDraws`)
* `x`: the start state

The result is `utilValue G u σ x = E_{h ∼ pathLawFrom σ x}[histSum G u x h]`. -/
theorem utilValue_eq_pathLaw [CommSemiring K] [PartialOrder K] [IsOrderedRing K] [WaitWF D]
    (G : EventGameForm S X K D) (hG : G.WF) (u : UtilMeaning S X K D) (σ : StatePolicy S X K)
    (hσ : σ.IsPolicyAtDraws G) (x : X) :
    utilValue G u σ x = (G.pathLawFrom σ x).expect (histSum G u x) := by
  cases subsingleton_or_nontrivial K
  · exact Subsingleton.elim _ _
  · exact utilValue_eq_pathLaw_of_rank_le G hG u σ hσ (G.rank x) x le_rfl

/-! ### Section 3.3: the value of an assistance game -/

/-- **the value from the state `z` under the belief `b`**: the mean over `b` of the value of
each label's meaning under the state policy of that label, `∑_θ b(θ) V_θ(z)`

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Semiring K]`: the sums and products
* `𝒰`: the utility family, read for the meaning of each label
* `G`: the event game form
* `σ`: the state policy under each label
* `b`: the belief, a weighted list on the labels
* `z`: the state

The result is the mean value, an element of `K`. -/
noncomputable def meanValue [Semiring K] (𝒰 : UtilFamily S X K D Γ) (G : EventGameForm S X K D)
    (σ : Γ → StatePolicy S X K) (b : FinDist K Γ) (z : X) : K :=
  b.expect fun θ => utilValue G (𝒰.meaning θ) (σ θ) z

/-- **the value of an assistance game**: the mean over the prior of the value of each label's
meaning, under the state policy of that label, `∑_θ prior(θ) V_θ(x₀)`

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Semiring K]`: the sums and products
* `A`: the assistance game, read for its prior
* `𝒰`: the utility family, read for the meaning of each label
* `G`: the event game form
* `σ`: the state policy under each label
* `x₀`: the start state

The result is the value, an element of `K`. -/
noncomputable def Assist.value [Semiring K] (A : Assist S K Γ) (𝒰 : UtilFamily S X K D Γ)
    (G : EventGameForm S X K D) (σ : Γ → StatePolicy S X K) (x₀ : X) : K :=
  A.prior.expect fun θ => utilValue G (𝒰.meaning θ) (σ θ) x₀

/-- the value of an assistance game is the mean value at the prior

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Semiring K]`: the sums and products
* `A`: the assistance game
* `𝒰`: the utility family
* `G`: the event game form
* `σ`: the state policy under each label
* `x₀`: the start state

The result is `A.value 𝒰 G σ x₀ = meanValue 𝒰 G σ A.prior x₀`, by `rfl`. -/
theorem Assist.value_eq_meanValue [Semiring K] (A : Assist S K Γ) (𝒰 : UtilFamily S X K D Γ)
    (G : EventGameForm S X K D) (σ : Γ → StatePolicy S X K) (x₀ : X) :
    A.value 𝒰 G σ x₀ = meanValue 𝒰 G σ A.prior x₀ := rfl

/-! ### Section 1.1: the label as a state component -/

/-- **the label as a component** that no move changes and no information map shows

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `G`: the event game form on the states `X`
* `Γ`: the labels, the added component

The result is the form on the states `X × Γ` (by `EventGameForm.augment`) whose moves are those
of `G` with the label carried along unchanged. -/
def withLabel (G : EventGameForm S X K D) (Γ : Type) : EventGameForm S (X × Γ) K D :=
  G.augment (fun θ _ _ _ => θ) (fun θ _ _ _ _ => θ)

/-- no move changes the label

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Zero K]`: the zero weight, in which a move is stated
* `G`: the event game form

The result is `Mind.HypFixed (withLabel G Γ) Prod.snd`: every move of the labelled form has the
same label at its source, pre-event and landing states. -/
theorem withLabel_hypFixed [Zero K] (G : EventGameForm S X K D) :
    Mind.HypFixed (withLabel G Γ) Prod.snd := by
  intro m hm
  obtain ⟨-, h1, h2⟩ := (G.augment_isMove _ _ m).1 hm
  exact ⟨h2.trans h1, h1⟩

/-- the form with the label is well formed if the form is

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Semiring K]`, `[PartialOrder K]`, `[WaitWF D]`: the setting of `EventGameForm.WF`
* `G`: the event game form
* `hG`: `G` is well formed

The result is `(withLabel G Γ).WF`. -/
theorem withLabel_wf [Semiring K] [PartialOrder K] [WaitWF D] (G : EventGameForm S X K D)
    (hG : G.WF) : (withLabel G Γ).WF :=
  Mind.augment_wf G _ _ hG

/-- **the policy of the label of the state**

* `S`, `X`, `K`: the signature, the states and the scalars
* `Γ`: the labels
* `σ`: the state policy under each label

The result is the state policy on `X × Γ` that plays `σ θ` at the states with the label `θ`. -/
def byLabel (σ : Γ → StatePolicy S X K) : StatePolicy S (X × Γ) K := fun e z => σ z.2 e z.1

/-- the policy of the label charges only menu actions if every policy of a label does

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Zero K]`: the zero weight, in which charging is stated
* `G`: the event game form
* `σ`: the state policy under each label
* `hσ`: each `σ θ` charges only menu actions of `G`

The result is `(byLabel σ).OnMenu (withLabel G Γ)`. -/
theorem byLabel_onMenu [Zero K] (G : EventGameForm S X K D) {σ : Γ → StatePolicy S X K}
    (hσ : ∀ θ, (σ θ).OnMenu G) : (byLabel σ).OnMenu (withLabel G Γ) :=
  fun e z a ha => hσ z.2 e z.1 a ha

/-- **the value with the label in the state**: the meaning of the label at the source of each
move gives its weight, reward and factor, the label of a terminal state its final value

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[Semiring K]`: the sums and products of the linear metric
* `G`: the event game form (in use, the form with the label)
* `𝒰`: the utility family, read for the meaning of each label
* `labelOf`: the label of a state
* `σ`: the state policy

The result is the value function, from the states to `K`. -/
noncomputable def labelValue [Semiring K] (G : EventGameForm S X K D)
    (𝒰 : UtilFamily S X K D Γ) (labelOf : X → Γ) (σ : StatePolicy S X K) : X → K :=
  G.linValue (fun m => (𝒰.meaning (labelOf m.src)).disc (G.hold m)) σ
    (fun m => (𝒰.meaning (labelOf m.src)).reward m) (fun m => (𝒰.meaning (labelOf m.src)).factor m)
    (fun x => (𝒰.meaning (labelOf x)).final x)

/-- **the two forms of the model have the same value**: on `withLabel`, under the policy of the
label, the value at `(x, θ)` is the value of `θ`'s meaning under `σ θ` at `x`

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[CommSemiring K]`: the sums and products, commutative
* `G`: the event game form
* `hG`: the rank law of `G`
* `𝒰`: the utility family
* `σ`: the state policy under each label
* `hσ`: each `σ θ` charges only menu actions of `G`
* `x`: the world state
* `θ`: the label

The result is the equation `labelValue (withLabel G Γ) 𝒰.pull Prod.snd (byLabel σ) (x, θ) =
utilValue G (𝒰.meaning θ) (σ θ) x`. -/
theorem labelValue_withLabel [CommSemiring K] (G : EventGameForm S X K D) (hG : G.RankLaw)
    (𝒰 : UtilFamily S X K D Γ) (σ : Γ → StatePolicy S X K) (hσ : ∀ θ, (σ θ).OnMenu G) (x : X)
    (θ : Γ) :
    labelValue (withLabel G Γ) 𝒰.pull Prod.snd (byLabel σ) (x, θ)
      = utilValue G (𝒰.meaning θ) (σ θ) x := by
  set T' := Staged.linear (withLabel G Γ) (byLabel σ)
    (fun m => (𝒰.pull.meaning m.src.2).disc ((withLabel G Γ).hold m) •
      (𝒰.pull.meaning m.src.2).reward m)
    (fun m => (𝒰.pull.meaning m.src.2).disc ((withLabel G Γ).hold m) *
      (𝒰.pull.meaning m.src.2).factor m)
    (fun z => (𝒰.pull.meaning z.2).final z) with hT'
  let T : Γ → Staged G K K K := fun θ => Staged.linear G (σ θ)
    (fun m => G.weight (𝒰.meaning θ).disc m • (𝒰.meaning θ).reward m)
    (fun m => G.weight (𝒰.meaning θ).disc m * (𝒰.meaning θ).factor m) (𝒰.meaning θ).final
  have hl' : T'.Local := Staged.linear_local _ _ (byLabel_onMenu G hσ) _ _ _
  have hl : ∀ θ, (T θ).Local := fun θ => Staged.linear_local _ _ (hσ θ) _ _ _
  have hv : (fun z : X × Γ => (T z.2).value 0 z.1) = T'.value 0 := by
    refine Staged.value_unique (G.augment_rankLaw _ _ hG) hl' 0 _ fun z => ?_
    obtain ⟨x, θ⟩ := z
    rw [Staged.value_eq hG (hl θ) 0 x]
    simp only [T, T', Staged.step, Staged.linear, withLabel, augment_isTerminal]
    simp only [EventGameForm.augment, FinDist.expect_map, byLabel, UtilFamily.pull,
      UtilMeaning.pull, Move.forget, EventGameForm.weight]
  have h1 : labelValue (withLabel G Γ) 𝒰.pull Prod.snd (byLabel σ) = T'.value 0 :=
    (Staged.linear_value _ _ _ _ _ _).symm
  have h2 : utilValue G (𝒰.meaning θ) (σ θ) = (T θ).value 0 :=
    (Staged.linear_value _ _ _ _ _ _).symm
  rw [h1, h2, ← hv]

/-- **the value at the prior** (the analyst's law of the label equal to the AI player's prior):
the mean of the label route over the prior is the value of the assistance game

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`: the labels
* `[CommSemiring K]`: the sums and products, commutative
* `G`: the event game form
* `hG`: the rank law of `G`
* `𝒰`: the utility family
* `σ`: the state policy under each label
* `hσ`: each `σ θ` charges only menu actions of `G`
* `A`: the assistance game, read for its prior
* `x₀`: the start state

The result is the equation: the mean of the labelled value over the law of `(x₀, θ)` with
`θ ∼ A.prior` is `A.value 𝒰 G σ x₀`. -/
theorem value_atPrior [CommSemiring K] (G : EventGameForm S X K D) (hG : G.RankLaw)
    (𝒰 : UtilFamily S X K D Γ) (σ : Γ → StatePolicy S X K) (hσ : ∀ θ, (σ θ).OnMenu G)
    (A : Assist S K Γ) (x₀ : X) :
    atBelief (A.prior.map fun θ => (x₀, θ)) (labelValue (withLabel G Γ) 𝒰.pull Prod.snd (byLabel σ))
      = A.value 𝒰 G σ x₀ := by
  unfold atBelief Assist.value
  rw [FinDist.expect_map]
  congr 1
  funext θ
  exact labelValue_withLabel G hG 𝒰 σ hσ x₀ θ

/-! ### For the kernel: a linear metric is its table -/

/-- a linear metric is the table of its staged recursion on a list that passes `closedB`

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[CommSemiring K]`: the sums and products, commutative
* `[DecidableEq K]`, `[DecidableEq X]`: weights and states are compared, for the check
* `G`: the event game form
* `w`: the weight of each move
* `σ`: the state policy
* `hσ`: `σ` charges only menu actions of `G`
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value at terminal states
* `xs`: the listed states
* `h`: `xs` passes the Boolean check `closedB` (every move from a listed state lands on a later
  listed state of lower rank)
* `x`: the state at which the value is read
* `hx`: `x` is listed

The result is the equation: `G.linValue w σ cm κ cont x` is the value of `x` read by
`tableValue` from the table of the one-step operator on `xs`. -/
theorem linValue_eq_table [CommSemiring K] [DecidableEq K] [DecidableEq X]
    (G : EventGameForm S X K D) (w : Move S X → K) (σ : StatePolicy S X K) (hσ : σ.OnMenu G)
    (cm κ : Move S X → K) (cont : X → K) (xs : List X) (h : G.closedB xs = true) (x : X)
    (hx : x ∈ xs) :
    G.linValue w σ cm κ cont x
      = tableValue (Staged.linear G σ (fun m => w m • cm m) (fun m => w m * κ m) cont).step 0
          xs x := by
  rw [← Staged.linear_value]
  exact (Staged.table_eq (Staged.linear_local _ _ hσ _ _ _) 0 xs h x hx).symm

/-- the same on the reachable states, at the start state

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[CommSemiring K]`: the sums and products, commutative
* `[DecidableEq K]`, `[DecidableEq X]`: weights and states are compared
* `G`: the event game form
* `hG`: the rank law of `G`
* `w`: the weight of each move
* `σ`: the state policy
* `hσ`: `σ` charges only menu actions of `G`
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value at terminal states
* `x₀`: the start state

The result is the equation: the value at `x₀` is read by `tableValue` from the table on
`G.reachableStates x₀`. -/
theorem linValue_eq_tableReach [CommSemiring K] [DecidableEq K] [DecidableEq X]
    (G : EventGameForm S X K D) (hG : G.RankLaw) (w : Move S X → K) (σ : StatePolicy S X K)
    (hσ : σ.OnMenu G) (cm κ : Move S X → K) (cont : X → K) (x₀ : X) :
    G.linValue w σ cm κ cont x₀
      = tableValue (Staged.linear G σ (fun m => w m • cm m) (fun m => w m * κ m) cont).step 0
          (G.reachableStates x₀) x₀ :=
  linValue_eq_table G w σ hσ cm κ cont _ (closedB_reachableStates hG x₀) x₀
    ((mem_reachableStates hG x₀ x₀).2 Relation.ReflTransGen.refl)

/-- the same with the table on a trie and the reachable states listed with a key

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[CommSemiring K]`: the sums and products, commutative
* `[DecidableEq K]`, `[DecidableEq X]`: weights and states are compared
* `G`: the event game form
* `hG`: the rank law of `G`
* `w`: the weight of each move
* `σ`: the state policy
* `hσ`: `σ` charges only menu actions of `G`
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value at terminal states
* `key`: the key of each state, for the trie
* `d`: the number of bits of the key read
* `x₀`: the start state

The result is the equation: the value at `x₀` is read by `tableValueT` from the trie of
`G.reachableStates x₀ key d`. -/
theorem linValue_eq_tableT [CommSemiring K] [DecidableEq K] [DecidableEq X]
    (G : EventGameForm S X K D) (hG : G.RankLaw) (w : Move S X → K) (σ : StatePolicy S X K)
    (hσ : σ.OnMenu G) (cm κ : Move S X → K) (cont : X → K) (key : X → ℕ) (d : ℕ) (x₀ : X) :
    G.linValue w σ cm κ cont x₀
      = tableValueT (Staged.linear G σ (fun m => w m • cm m) (fun m => w m * κ m) cont).step 0
          key d (G.reachableStates x₀ key d) x₀ := by
  rw [tableValueT_eq]
  exact linValue_eq_table G w σ hσ cm κ cont _ (closedB_reachableStates hG x₀) x₀
    ((mem_reachableStates hG x₀ x₀).2 Relation.ReflTransGen.refl)

end CIRL
end SafeAgents
