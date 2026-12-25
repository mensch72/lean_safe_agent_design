import SafeAgents.Power.Axioms.Common

/-!
# Trial: the count-level quantities of the EMPO chain on a model of the Round domain

Definitions for review (plan rule 37), written for the worked example
`Trial/Examples/PowerRound.lean` (Checkpoint 3).  They are the quantities of plan Section 3.3
("count-level quantity") taken without logarithms, with natural exponents, over any field:

* `countPower`: `X_h(s) = Σ_{g ∈ 𝒢_h} C_h^g(s)^ζ`, the count-level individual power;
* `countAggregate`: `Y(s) = Σ_{h ∈ who} X_h(s)^(−a)`, the count-level aggregate of the level P
  (the paper's label of `a` is `ξ`);
* `countLongTerm`: `W(s) = E Σ_u γ^u Y(s_u)^b` along the trajectories from `s = s₀` under the
  robot's policy and the joint law `π⁰_H` of the humans: the positive sum of the level L for
  `ρ = 1` (the paper's label of `b` is `η`; the paper's form is `−2^(−L) = −W` up to scale).

The capability is a parameter `C`, so that the same definitions read the library's reference
capability, a table of its values, or the quantity a later file defines.  The trajectories and
the discounted sum are the library's (`RoundForm.restLaw`, `discSum`).  The logarithmic scales
over `ℝ` are not touched here (question B1).  All statements are proved; no `sorry`.
-/

namespace SafeAgents.PowerCount

open SafeAgents

variable {n : ℕ} {St Ar Ah Γ K : Type}

/-- **Count-level individual power** `X_h(s) = Σ_{g ∈ 𝒢_h} C_h^g(s)^ζ`: the sum over the listed
goals of the human `h` of the `ζ`-th powers of the capabilities.  Why this form: it is the
quantity inside the logarithm of the paper's `I_h`, and it stays in the field for natural `ζ`.
It is the same sum as `RoundGACObject.powerCount` / `listPowSum` of
`Trial/Power/IPPointwise.lean` (the bridging lemma is written there).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[Semiring K]`: the arithmetic of the sum of powers
* `M`: the model of the Round domain, read for its goal lists
* `C`: the capability, `C h g s` for the human `h`, the goal `g` and the state `s`
* `ζ`: the exponent on the capabilities
* `h`: the human
* `s`: the state

The result is the scalar `X_h(s)`. -/
def countPower [Semiring K] (M : RoundModel n St Ar Ah Γ K) (C : Fin n → Γ → St → K) (ζ : ℕ)
    (h : Fin n) (s : St) : K :=
  ((M.goals h).map fun g => C h g s ^ ζ).sum

/-- **Count-level aggregate of the level P** `Y(s) = Σ_{h ∈ who} X_h(s)^(−a)`, with
`X_h = countPower M C ζ h`.  Why this form: it is the quantity inside the logarithm of the
paper's `P` (a sum over the humans of the `(−ξ)`-th powers of `2^{I_h}`), with `a` the
count-level exponent; smaller is better for the humans.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `countPower` (implicit)
* `[DivisionRing K]`: the arithmetic, with the inverse of a power
* `M`: the model of the Round domain
* `C`: the capability
* `ζ`: the exponent on the capabilities
* `a`: the exponent on the individual powers
* `who`: the humans whose power counts
* `s`: the state

The result is the scalar `Y(s)`. -/
def countAggregate [DivisionRing K] (M : RoundModel n St Ar Ah Γ K) (C : Fin n → Γ → St → K)
    (ζ a : ℕ) (who : List (Fin n)) (s : St) : K :=
  (who.map fun h => (countPower M C ζ h s ^ a)⁻¹).sum

/-- **Count-level long-term aggregate for `ρ = 1`** (the positive sum of the level L):
`W(s) = E Σ_u γ^u Y(s_u)^b`, the expectation over the trajectories `s = s₀, s₁, …` up to a
terminal state, under the robot's policy `πr` and the joint law `M.joint` of the humans, of the
discounted sum of the `b`-th powers of `Y = countAggregate M C ζ a who`.  Why this form: it is
the positive quantity of the linear core (register S3-11), whose Bellman equation is
`W(s) = Y(s)^b + γ E W(s′)`; the humans follow `π⁰_H` because no goal is conditioned on.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `countPower` (implicit)
* `[Field K]`: the arithmetic
* `M`: the model of the Round domain
* `πr`: the robot's policy, a finite law of its action at each state
* `C`: the capability
* `ζ`: the exponent on the capabilities
* `a`: the exponent on the individual powers
* `b`: the exponent on the aggregate
* `who`: the humans whose power counts
* `γ`: the robot's discount factor per round
* `s`: the start state

The result is the scalar `W(s)`. -/
def countLongTerm [Field K] (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (C : Fin n → Γ → St → K) (ζ a b : ℕ) (who : List (Fin n)) (γ : K) (s : St) : K :=
  (M.toRoundForm.restLaw πr M.joint s).expect fun rest =>
    discSum γ ((s :: rest).map fun s' => countAggregate M C ζ a who s' ^ b)

/-- The count-level individual power reads the capability at the listed goals only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `countPower` (implicit)
* `[Semiring K]`: the arithmetic
* `M`: the model
* `C`, `C'`: two capabilities (implicit)
* `hC`: the hypothesis that they agree at every listed goal of every human, at every state
* `ζ`: the exponent on the capabilities

The result is `countPower M C ζ = countPower M C' ζ`. -/
theorem countPower_congr [Semiring K] (M : RoundModel n St Ar Ah Γ K)
    {C C' : Fin n → Γ → St → K} (hC : ∀ h, ∀ g ∈ M.goals h, ∀ s, C h g s = C' h g s) (ζ : ℕ) :
    countPower M C ζ = countPower M C' ζ := by
  funext h s
  unfold countPower
  rw [List.map_congr_left fun g hg => by rw [hC h g hg s]]

/-- The count-level aggregate reads the capability at the listed goals only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `countPower` (implicit)
* `[DivisionRing K]`: the arithmetic
* `M`: the model
* `C`, `C'`: two capabilities (implicit)
* `hC`: the hypothesis that they agree at every listed goal of every human, at every state
* `ζ`, `a`: the exponents

The result is `countAggregate M C ζ a = countAggregate M C' ζ a`. -/
theorem countAggregate_congr [DivisionRing K] (M : RoundModel n St Ar Ah Γ K)
    {C C' : Fin n → Γ → St → K} (hC : ∀ h, ∀ g ∈ M.goals h, ∀ s, C h g s = C' h g s)
    (ζ a : ℕ) : countAggregate M C ζ a = countAggregate M C' ζ a := by
  funext who s
  unfold countAggregate
  rw [countPower_congr M hC ζ]

/-- The count-level long-term aggregate reads the capability at the listed goals only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `countPower` (implicit)
* `[Field K]`: the arithmetic
* `M`: the model
* `πr`: the robot's policy
* `C`, `C'`: two capabilities (implicit)
* `hC`: the hypothesis that they agree at every listed goal of every human, at every state
* `ζ`, `a`, `b`: the exponents

The result is `countLongTerm M πr C ζ a b = countLongTerm M πr C' ζ a b`. -/
theorem countLongTerm_congr [Field K] (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    {C C' : Fin n → Γ → St → K} (hC : ∀ h, ∀ g ∈ M.goals h, ∀ s, C h g s = C' h g s)
    (ζ a b : ℕ) : countLongTerm M πr C ζ a b = countLongTerm M πr C' ζ a b := by
  funext who γ s
  unfold countLongTerm
  rw [countAggregate_congr M hC ζ a]

end SafeAgents.PowerCount
