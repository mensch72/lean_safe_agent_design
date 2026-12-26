import Trial.Examples.PowerRound

/-!
# Trial: The worked example in rounds, read in the quantities of the paper, without logarithms

The paper's levels are logarithms of the count-level quantities of
`Trial/Examples/PowerCount.lean`.  With the paper's labels `ξ = a`, `η = b` and `ρ = 1`:

* `2^(I_h(s)) = X_h(s)` (`countPower`), equation (2);
* `2^(−P(s)) = Y(s)` (`countAggregate`), equation (3);
* `2^(−L(s)) = W(s)` (`countLongTerm`), equation (4), and the paper's `−2^(−L(s)) = −W(s)`;
* `2^(−Q_r(s, a_r)) = E_{s′ ∼ s, a_r, π⁰_H} 2^(−L(s′))` (`countAction`, new here);
* the power-law policy `π_r(s)(a_r) ∝ (2^(−Q_r(s, a_r)))^(−β_r)`, equation (5)
  (`powerLawWeight`, new here, for natural `β_r`).

So the tables of `Trial/Examples/PowerRound.lean` are the values of `2^(I_h)`, `2^(−P)` and
`2^(−L)` of the example.  This file adds, for `ζ = ξ = η = 1`: the paper's Bellman equation (7)
at all states (`paper_eq7`), the robot's action values at `s0` (`countAction_s0`) and the
power-law policy at `s0` (`powerLawWeight_s0`), which is the even mixture that `πr` plays there:
in this model the robot's action does not change the law of the next state while the humans
follow `π⁰_H`.  The paper assumes `ζ > 1`, so these three statements lie outside its range of
parameters; `Trial/Examples/PowerPolicy.lean` has their counterparts at `ζ = 2`, on a model in
which the robot's action matters.  The values of `I_h`, `P`, `L` themselves are logarithms of
rationals and are not stated.  The proofs are by kernel evaluation (`decide +kernel`); no `sorry`.
-/

namespace SafeAgents.PowerCount

open SafeAgents

variable {n : ℕ} {St Ar Ah Γ K : Type}

/-- **Count-level action value of the robot** `2^(−Q_r(s, a_r)) = E 2^(−L(s′))`: the
expectation of `W = countLongTerm M πr C ζ a b who γ` at the next state `s′`, drawn by the
transition kernel at the robot's action `ar` and the joint law `M.joint` of the humans.  Why
this form: it is the quantity inside the logarithm of the paper's `Q_r`, for `ρ = 1`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `countPower` (implicit)
* `[Field K]`: the arithmetic
* `M`: the model of the Round domain
* `πr`: the robot's policy at the later states
* `C`: the capability
* `ζ`, `a`, `b`: the exponents of `countLongTerm`
* `who`: the humans whose power counts
* `γ`: the robot's discount factor per round
* `s`: the state
* `ar`: the robot's action at `s`

The result is the scalar `2^(−Q_r(s, a_r))`. -/
def countAction [Field K] (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (C : Fin n → Γ → St → K) (ζ a b : ℕ) (who : List (Fin n)) (γ : K) (s : St) (ar : Ar) : K :=
  ((M.joint s).bind fun as => M.trans s ar as).expect (countLongTerm M πr C ζ a b who γ)

/-- **The weight of an action under the paper's power-law policy**, equation (5):
`q(a_r)^(−β) / Σ_{a′} q(a′)^(−β)` with `q = countAction … s` and the sum over the robot's menu
at `s`.  Why this form: `π_r(s)(a_r) ∝ (E 2^(−L(s′)))^(−β_r)`, normalised over the menu, for a
natural `β_r`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `countPower` (implicit)
* `[Field K]`: the arithmetic
* `M`, `πr`, `C`, `ζ`, `a`, `b`, `who`, `γ`: as in `countAction`
* `β`: the exponent `β_r` of the policy
* `s`: the state
* `ar`: the robot's action

The result is the probability of `ar` at `s`, a scalar. -/
def powerLawWeight [Field K] (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (C : Fin n → Γ → St → K) (ζ a b : ℕ) (who : List (Fin n)) (γ : K) (β : ℕ) (s : St)
    (ar : Ar) : K :=
  (countAction M πr C ζ a b who γ s ar ^ β)⁻¹ /
    ((M.robotMenu s).map fun ar' => (countAction M πr C ζ a b who γ s ar' ^ β)⁻¹).sum

/-- The count-level action value reads the capability at the listed goals only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `countPower` (implicit)
* `[Field K]`: the arithmetic
* `M`: the model
* `πr`: the robot's policy
* `C`, `C'`: two capabilities (implicit)
* `hC`: the hypothesis that they agree at every listed goal of every human, at every state
* `ζ`, `a`, `b`: the exponents

The result is `countAction M πr C ζ a b = countAction M πr C' ζ a b`. -/
theorem countAction_congr [Field K] (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    {C C' : Fin n → Γ → St → K} (hC : ∀ h, ∀ g ∈ M.goals h, ∀ s, C h g s = C' h g s)
    (ζ a b : ℕ) : countAction M πr C ζ a b = countAction M πr C' ζ a b := by
  funext who γ s ar
  unfold countAction
  rw [countLongTerm_congr M πr hC ζ a b]

end SafeAgents.PowerCount

namespace SafeAgents.PowerRound

open SafeAgents PowerCount

/-- **The paper's Bellman equation (7) on the example**, for `ζ = ξ = η = 1`, `γ_r = 9/10`, at
every state: `−2^(−L(s)) = −2^(−ηP(s)) + 1(s ∉ 𝒮^⊤) γ_r E(−2^(−L(s′)))`, with `2^(−L) = W`
(`countLongTerm`), `2^(−P) = Y` (`countAggregate`) and `s′` drawn by the step law under `πr` and
the joint law of the humans.

* `s`: the state

The result is that equation at `s`.  `ζ = 1` lies outside the paper's range `ζ > 1`. -/
theorem paper_eq7 (s : St) :
    -countLongTerm model πr cap 1 1 1 [0, 1] (9 / 10) s =
      -countAggregate model cap 1 1 [0, 1] s ^ 1 +
        (if model.terminal s then 0 else
          9 / 10 * (model.toRoundForm.stepLaw πr model.joint s).expect fun s' =>
            -countLongTerm model πr cap 1 1 1 [0, 1] (9 / 10) s') := by
  rw [countLongTerm_congr model πr cap_val' 1 1 1, countAggregate_congr model cap_val' 1 1]
  cases s <;> decide +kernel

/-- **The robot's count-level action values at `s0`**, `2^(−Q_r(s0, a_r))` for
`ζ = ξ = η = 1`: the same for both actions, because the humans' even mixture makes the robot's
help irrelevant for the law of the next state.  `ζ = 1` lies outside the paper's range `ζ > 1`. -/
theorem countAction_s0 :
    [Ar.L, Ar.R].map (countAction model πr cap 1 1 1 [0, 1] (9 / 10) .s0) =
      [803320486711163 / 221416139862400, 803320486711163 / 221416139862400] := by
  rw [countAction_congr model πr cap_val' 1 1 1]
  decide +kernel

/-- **The paper's power-law policy at `s0`** (equation (5), `β_r = 1`, `ζ = ξ = η = 1`) is the
even mixture, which is what `πr` plays at `s0`.  `ζ = 1` lies outside the paper's range `ζ > 1`. -/
theorem powerLawWeight_s0 :
    [Ar.L, Ar.R].map (powerLawWeight model πr cap 1 1 1 [0, 1] (9 / 10) 1 .s0) =
      [1 / 2, 1 / 2] := by
  unfold powerLawWeight
  rw [countAction_congr model πr cap_val' 1 1 1]
  decide +kernel

end SafeAgents.PowerRound
