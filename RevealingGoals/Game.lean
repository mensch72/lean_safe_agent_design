import RevealingGoals.Rollout

/-!
# The interaction model: definitions

The Markov game of Section 2 with the robot folded into the induced channel `κ`
(`rollW3_sum_robot` justifies the folding), a goal prior, and a goal-conditioned,
history-dependent human policy. Defines directed information, empowerment, certificate
times, capability and the behaviour class.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RevealingGoals

variable {S Ah 𝒢 : Type*} [Fintype S] [Fintype Ah] [Fintype 𝒢] {T : ℕ}

/-- Massey's directed information `I(A → ξ) = ∑_t I(A_{≤t}; S_t | ξ_{<t})`
(Equation empowerment, second line), for action and state sequences on any finite
probability space. -/
def dirInfo {Ω : Type*} [Fintype Ω] (μ : FinProb Ω) (A : Ω → Fin T → Ah) (X : Ω → Fin T → S) : ℝ :=
  ∑ t : Fin T, μ.condMI (fun ω => mask (t.val + 1) (A ω)) (fun ω => X ω t)
    (fun ω => mask t.val (X ω))

/-- Directed information conditional on a further variable `G`,
`I(A → ξ | G) = ∑_t I(A_{≤t}; S_t | ξ_{<t}, G)`. -/
def dirInfoGiven {Ω γ : Type*} [Fintype Ω] [Fintype γ] (μ : FinProb Ω) (A : Ω → Fin T → Ah)
    (X : Ω → Fin T → S) (G : Ω → γ) : ℝ :=
  ∑ t : Fin T, μ.condMI (fun ω => mask (t.val + 1) (A ω)) (fun ω => X ω t)
    (fun ω => (mask t.val (X ω), G ω))

/-- Empowerment (Equation empowerment): the supremum of directed information over all
causally conditioned input distributions, against the channel `κ` from `s₀`. The paper
writes a maximum; attainment is not needed for any inequality and is not formalised. -/
def empow (κ : S → Ah → FinProb S) (s₀ : S) (T : ℕ) : ℝ :=
  ⨆ q : Policy S Ah T, dirInfo (roll κ s₀ q) Prod.fst Prod.snd

/-- The interaction at a state: induced channel, initial state, goal prior, and the
goal-conditioned human policy. -/
structure Game (S Ah 𝒢 : Type*) [Fintype S] [Fintype Ah] [Fintype 𝒢] (T : ℕ) where
  κ : S → Ah → FinProb S
  s₀ : S
  prior : FinProb 𝒢
  πh : 𝒢 → Policy S Ah T

namespace Game

variable (G : Game S Ah 𝒢 T)

/-- The joint law of (goal, actions, states). -/
def μ : FinProb (𝒢 × ((Fin T → Ah) × (Fin T → S))) :=
  joint G.prior (fun g => roll G.κ G.s₀ (G.πh g))

/-- The goal random variable. -/
def goalRV : 𝒢 × ((Fin T → Ah) × (Fin T → S)) → 𝒢 := fun ω => ω.1
/-- The human's action sequence. -/
def actsRV : 𝒢 × ((Fin T → Ah) × (Fin T → S)) → (Fin T → Ah) := fun ω => ω.2.1
/-- The state sequence after the initial state. -/
def stsRV : 𝒢 × ((Fin T → Ah) × (Fin T → S)) → (Fin T → S) := fun ω => ω.2.2

/-- The trajectory `ξ = (s₀, x 0, …, x (T-1))` as an element of `S^{T+1}`. -/
def trajOf (s₀ : S) (x : Fin T → S) : Fin (T + 1) → S := Fin.cons s₀ x

/-- The goal-conditioned trajectory law `p(ξ | G = g, s)`. -/
def trajLaw (g : 𝒢) : FinProb (Fin (T + 1) → S) :=
  (roll G.κ G.s₀ (G.πh g)).map (fun ax => trajOf G.s₀ ax.2)

/-- Goal revelation of the game, `I(G; ξ | s)`. -/
def rev : ℝ := Rev G.prior G.trajLaw

/-- Realised influence-information `I(A_h → ξ | s)` of the goal-marginalised behaviour. -/
def dirInfo : ℝ := RevealingGoals.dirInfo G.μ actsRV stsRV

/-- Goal-blind influence `I(A_h → ξ | G, s)`. -/
def dirInfoGivenGoal : ℝ := RevealingGoals.dirInfoGiven G.μ actsRV stsRV goalRV

/-- Empowerment at the game's initial state. -/
def empow : ℝ := RevealingGoals.empow G.κ G.s₀ T

end Game

/-! ### Trajectory goals, certificate times, capability (Definition 1) -/

/-- `certified Ξg ξ t`: the prefix `ξ_{0:t}` alone guarantees satisfaction, i.e. every
trajectory sharing it lies in the satisfaction set. -/
def certified (Ξg : Finset (Fin (T + 1) → S)) (ξ : Fin (T + 1) → S) (t : ℕ) : Prop :=
  ∀ ξ' : Fin (T + 1) → S, (∀ i : Fin (T + 1), i.val ≤ t → ξ' i = ξ i) → ξ' ∈ Ξg

/-- The discounted certificate `γ^{τ_g(ξ)} 1(ξ ∈ Ξ_g)`, with `γ^∞ = 0`, where the
certificate time `τ_g(ξ)` is the least `t` with `certified Ξg ξ t`. -/
def discCert (γ : ℝ) (Ξg : Finset (Fin (T + 1) → S)) (ξ : Fin (T + 1) → S) : ℝ :=
  (if h : ∃ t, certified Ξg ξ t then γ ^ Nat.find h else 0) * (if ξ ∈ Ξg then 1 else 0)

namespace Game

variable (G : Game S Ah 𝒢 T)

/-- Capability (Equation capability-def): `C_h(s, g) = E[γ^{τ_g(ξ)} 1(ξ ∈ Ξ_g) | G = g]`. -/
def capability (sat : 𝒢 → Finset (Fin (T + 1) → S)) (γ : ℝ) (g : 𝒢) : ℝ :=
  capW G.trajLaw (fun g ξ => discCert γ (sat g) ξ) g

/-- A history `(a_{<t}, x_{<t})` is reachable if it has positive probability under some goal. -/
def reachable (t : Fin T) (ma : Fin T → Option Ah) (mx : Fin T → Option S) : Prop :=
  ∃ g, 0 < (roll G.κ G.s₀ (G.πh g)).prob (fun ax => mask t.val ax.1 = ma ∧ mask t.val ax.2 = mx)

/-- Two goals are behaviourally equivalent if their policies agree on every reachable
history (Definition 3). -/
def behEquiv (g g' : 𝒢) : Prop :=
  ∀ t ma mx, G.reachable t ma mx → G.πh g t ma mx = G.πh g' t ma mx

/-- Behavioural equivalence as a setoid. -/
def behSetoid : Setoid 𝒢 where
  r := G.behEquiv
  iseqv :=
    ⟨fun _ _ _ _ _ => rfl, fun h t ma mx hr => (h t ma mx hr).symm,
      fun h₁ h₂ t ma mx hr => (h₁ t ma mx hr).trans (h₂ t ma mx hr)⟩

/-- The type of behaviour classes. -/
abbrev BehClass : Type _ := Quotient G.behSetoid

/-- The behaviour class `Z = [G]` of a goal. -/
def classOf (g : 𝒢) : G.BehClass := Quotient.mk G.behSetoid g

end Game

end RevealingGoals
