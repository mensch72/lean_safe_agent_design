import SafeAgents.Power.LPBellman
import Trial.Power.Axioms.Paper

/-!
# The Bellman equation of long-term power for `ρ = 1`: names and the paper's objects (trial)

Task 3.2 of the plan (Phase B).  `SafeAgents/Power/LPBellman.lean` proves the recursion for the
expected discounted sum of a cost of the states and, as a corollary, for objects of the third
forms with scale factors.  This file adds, for review (plan rule 37):

* names for the two count-level quantities of `notes/normalisation.md` (Section 2.2):
  `RoundModel.longCost`, the positive sum `W(s) = E ∑_u γ^u c(s_u)`, and
  `RoundModel.actionCost`, the robot's action cost `q(s, a_r) = E_{s'} W(s')`; with them the
  recursion reads `W(s) = c(s) + 1[s not terminal] γ E_{a_r ∼ π(s)} q(s, a_r)`
  (`RoundModel.longCost_eq`, `RoundModel.stepLaw_expect_longCost`); and
  `RoundModel.longCostPow`, the sum with a natural exponent `ρ` on it, as a definition only
  (ruling 41; `RoundModel.longCostPow_one`);
* the instance for the trial objects of the EMPO paper: `paperT` and `paperL` have the third
  forms with the scale factors `1` (`paperT_tpOfSeq`, `paperL_lpOfLaw`), hence equation (7) of
  the paper holds for `paperL (paperT P γr η) 1` (`paperL_bellman`), in particular for the
  paper's long-term power `paperLP` with `ρ = 1` (`paperLP_bellman`).

The robot's decision rule is not fixed (ruling 71); no rule is defined here.  The note is
`notes/phase-b-ip-lp.md`.
-/

namespace SafeAgents

/-! ### Names for the positive sum and the action cost -/

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

/-- **The long-term cost**: `W(s) = E ∑_u γ^u c(s_u)`, the expected discounted sum of the costs
of the states of the trajectory from `s` (`s₀ = s`).  With the step cost `c = 2^(−η P)` it is
the positive quantity `2^(−L)` of the EMPO paper's long-term power at `ρ = 1`: small where
long-term power is large.  It is defined without logarithms, over every semiring, and is the
quantity that the exact layer computes.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars of the model (implicit)
* `[Semiring K]`: the arithmetic of the scalars
* `M`: the model
* `π`: the robot's policy
* `ν`: the joint law of the humans' joint action at each state
* `γ`: the robot's discount factor
* `c`: the step cost of each state
* `s`: the start state

The result is that expectation under `M.restLaw π ν s`, a scalar. -/
def longCost [Semiring K] (M : RoundModel n St Ar Ah Γ K) (π : St → FinDist K Ar)
    (ν : St → FinDist K (List Ah)) (γ : K) (c : St → K) (s : St) : K :=
  (M.restLaw π ν s).expect fun rest => discSum γ ((s :: rest).map c)

/-- **The robot's action cost**: `q(s, a_r) = E_{s'} W(s')`, the expected long-term cost of the
next state when the robot takes the action `a_r` at `s` and the humans act by `ν`.  On the
paper's scale `−ld q` is the robot's action value `Q_r(s, a_r) = −ld E 2^(−L(s'))`; the
candidates for the robot's decision rule read `q` (ruling 71).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `longCost` (implicit)
* `[Semiring K]`: the arithmetic of the scalars
* `M`: the model
* `π`: the robot's policy, read at the later states
* `ν`: the joint law of the humans' joint action at each state
* `γ`: the robot's discount factor
* `c`: the step cost of each state
* `s`: the state
* `a`: the robot's action at `s`

The result is the expectation of `M.longCost π ν γ c` under the law of the next state given
`a`, a scalar. -/
def actionCost [Semiring K] (M : RoundModel n St Ar Ah Γ K) (π : St → FinDist K Ar)
    (ν : St → FinDist K (List Ah)) (γ : K) (c : St → K) (s : St) (a : Ar) : K :=
  ((ν s).bind fun as => M.trans s a as).expect fun s' => M.longCost π ν γ c s'

/-- **The Bellman equation of the long-term cost**:
`W(s) = c(s) + 1[s not terminal] γ E_{s'} W(s')` (`lpBellman_restLaw` with the name).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `longCost` (implicit)
* `[CommSemiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered commutative semiring
* `[Nontrivial K]`: `0 ≠ 1` in `K`
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `ν`: the joint law of the humans' joint action at each state (implicit)
* `hM`: `M` satisfies the laws of the Round domain (`WF`)
* `hπ`: `π` is a policy on the robot's menus
* `hν`: `ν` is a joint law (`IsJoint`)
* `γ`: the discount factor
* `c`: the step cost of each state
* `s`: the start state

The result is that equation, with `0` in place of the second term at a terminal state. -/
theorem longCost_eq [CommSemiring K] [PartialOrder K] [IsOrderedRing K] [Nontrivial K]
    {M : RoundModel n St Ar Ah Γ K} {π : St → FinDist K Ar} {ν : St → FinDist K (List Ah)}
    (hM : M.WF) (hπ : IsPolicy M.robotMenu π) (hν : M.toRoundForm.IsJoint ν) (γ : K)
    (c : St → K) (s : St) :
    M.longCost π ν γ c s = c s + (if M.terminal s then 0 else
      γ * (M.stepLaw π ν s).expect fun s' => M.longCost π ν γ c s') :=
  lpBellman_restLaw hM hπ hν γ c s

/-- **The expected long-term cost of the next state is the expected action cost**:
`E_{s'} W(s') = E_{a_r ∼ π(s)} q(s, a_r)`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `longCost` (implicit)
* `[Semiring K]`: the arithmetic of the scalars
* `M`: the model
* `π`: the robot's policy
* `ν`: the joint law of the humans' joint action at each state
* `γ`: the discount factor
* `c`: the step cost of each state
* `s`: the state

The result is that equation, the left side under `M.stepLaw π ν s`. -/
theorem stepLaw_expect_longCost [Semiring K] (M : RoundModel n St Ar Ah Γ K)
    (π : St → FinDist K Ar) (ν : St → FinDist K (List Ah)) (γ : K) (c : St → K) (s : St) :
    ((M.stepLaw π ν s).expect fun s' => M.longCost π ν γ c s') =
      (π s).expect fun a => M.actionCost π ν γ c s a :=
  FinDist.expect_bind _ _ _

/-- **The long-term cost with a natural exponent**: `E (∑_u γ^u c(s_u))^r`, the count-level
quantity of the EMPO paper's long-term power with the exponent `ρ = r` on the sum (`2^(−L)` for
`c = 2^(−η P)`).  It is a definition only, for the Round domain, where the rounds are
synchronous and have a fixed duration: for `r ≠ 1` it is not linear in the sum, no one-step
recursion is claimed for it, and ruling 41 keeps it as a candidate that is known to fail the
truncation axiom.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `longCost` (implicit)
* `[Semiring K]`: the arithmetic of the scalars
* `M`: the model
* `π`: the robot's policy
* `ν`: the joint law of the humans' joint action at each state
* `γ`: the robot's discount factor
* `c`: the step cost of each state
* `r`: the exponent `ρ`, a natural number
* `s`: the start state

The result is that expectation under `M.restLaw π ν s`, a scalar. -/
def longCostPow [Semiring K] (M : RoundModel n St Ar Ah Γ K) (π : St → FinDist K Ar)
    (ν : St → FinDist K (List Ah)) (γ : K) (c : St → K) (r : ℕ) (s : St) : K :=
  (M.restLaw π ν s).expect fun rest => discSum γ ((s :: rest).map c) ^ r

/-- For the exponent `1` the long-term cost with an exponent is the long-term cost.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `longCost` (implicit)
* `[Semiring K]`: the arithmetic of the scalars
* `M`: the model
* `π`: the robot's policy
* `ν`: the joint law of the humans' joint action at each state
* `γ`: the discount factor
* `c`: the step cost of each state
* `s`: the start state

The result is `M.longCostPow π ν γ c 1 s = M.longCost π ν γ c s`. -/
theorem longCostPow_one [Semiring K] (M : RoundModel n St Ar Ah Γ K) (π : St → FinDist K Ar)
    (ν : St → FinDist K (List Ah)) (γ : K) (c : St → K) (s : St) :
    M.longCostPow π ν γ c 1 s = M.longCost π ν γ c s := by
  unfold longCostPow longCost
  simp only [pow_one]

end RoundModel

/-! ### The paper's objects -/

/-- **The paper's trajectory-specific power has the third form of Proposition 5 with the scale
factor `1`**, on every domain.

* `P`: present aggregate power
* `γr`: the robot's discount factor
* `η`: the exponent on `P`
* `𝒟`: the domain

The result is `TPOfSeq` for `paperT P γr η` and the function
`xs ↦ −(1 · ld ∑_u γr^u 2^(−η x_u))`. -/
theorem paperT_tpOfSeq (P : RoundPPObject ℝ) (γr η : ℝ) (𝒟 : RoundDomain ℝ) :
    TPOfSeq P (paperT P γr η) 𝒟 fun xs =>
      -(1 * Real.logb 2 (discSum γr (xs.map fun x => (2 : ℝ) ^ (-(η * x))))) := by
  rintro xs v ⟨n, St, Ar, Ah, Γ, M, πr, who, s, rest, -, -, -, -, rfl, rfl⟩
  simp only [paperT, one_mul]

/-- **The paper's long-term power has the third form of Proposition 6 with the scale factor
`1`**, on every domain.

* `T`: trajectory-specific power
* `ρ`: the exponent on `T`
* `𝒟`: the domain

The result is `LPOfLaw` for `paperL T ρ` and the function `ℓ ↦ −(1 · ld E_ℓ 2^(−ρ x))`. -/
theorem paperL_lpOfLaw (T : RoundTPObject ℝ) (ρ : ℝ) (𝒟 : RoundDomain ℝ) :
    LPOfLaw T (paperL T ρ) 𝒟 fun ℓ =>
      -(1 * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))) := by
  rintro ℓ v ⟨n, St, Ar, Ah, Γ, M, πr, who, s, -, -, -, rfl, rfl⟩
  have h : ((valueLaw (M.restLaw πr M.joint s) fun rest => T.val M πr who s rest).sum
      fun x w => w * (2 : ℝ) ^ (-(ρ * x))) =
      (M.restLaw πr M.joint s).expect fun rest => (2 : ℝ) ^ (-(ρ * T.val M πr who s rest)) := by
    have h' := FinDist.expect_toFinsupp ((M.restLaw πr M.joint s).map fun rest =>
      T.val M πr who s rest) fun x => (2 : ℝ) ^ (-(ρ * x))
    rw [FinDist.expect_map] at h'
    exact h'
  simp only [paperL, one_mul, h]

/-- **Equation (7) of the EMPO paper for the paper's long-term power with `ρ = 1`**, built on
any present aggregate power `P`:
`−2^(−L(s)) = −2^(−η P(s)) + 1[s ∉ 𝒮^⊤] γ_r E(−2^(−L(s')))`.

* `𝒟`: the domain (implicit)
* `h𝒟`: `𝒟` is a part of the Round domain
* `P`: present aggregate power
* `γr`: the robot's discount factor (implicit)
* `hγ`: `0 ≤ γr`
* `η`: the exponent on `P`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions and the goal labels of the model (implicit)
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `hadm`: `(M, πr)` is admissible
* `who`: the list of counted humans (implicit)
* `hwho`: `who` has no repetitions
* `hne`: `who` is not empty
* `s`: the state

The result is that equation for `L = paperL (paperT P γr η) 1`, the next state `s'` drawn from
`M.stepLaw πr M.joint s`. -/
theorem paperL_bellman {𝒟 : RoundDomain ℝ} (h𝒟 : SubDomain 𝒟 (roundDomain ℝ))
    (P : RoundPPObject ℝ) {γr : ℝ} (hγ : 0 ≤ γr) (η : ℝ) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar} (hadm : Adm 𝒟 M πr)
    {who : List (Fin n)} (hwho : who.Nodup) (hne : who ≠ []) (s : St) :
    -((2 : ℝ) ^ (-((paperL (paperT P γr η) 1).val M πr who s))) =
      -((2 : ℝ) ^ (-(η * P.val M πr who s))) + (if M.terminal s then 0 else
        γr * (M.stepLaw πr M.joint s).expect fun s' =>
          -((2 : ℝ) ^ (-((paperL (paperT P γr η) 1).val M πr who s')))) := by
  have h := RoundModel.lpBellman_paper_signed h𝒟 hγ (one_mul 1) (one_mul 1)
    (paperT_tpOfSeq P γr η 𝒟) (paperL_lpOfLaw (paperT P γr η) 1 𝒟) hadm hwho hne s
  simpa only [one_mul] using h

/-- **Equation (7) of the EMPO paper for the paper's long-term power `paperLP` with `ρ = 1`**
and the paper's present aggregate power `paperPP`.

* `𝒟`: the domain (implicit)
* `h𝒟`: `𝒟` is a part of the Round domain
* `γh`, `ζ`, `ξ`: the parameters of present aggregate power
* `γr`: the robot's discount factor (implicit)
* `hγ`: `0 ≤ γr`
* `η`: the exponent on `P`
* `n`, `St`, `Ar`, `Ah`, `Γ`, `M`, `πr`, `who`: as in `paperL_bellman` (implicit)
* `hadm`: `(M, πr)` is admissible
* `hwho`: `who` has no repetitions
* `hne`: `who` is not empty
* `s`: the state

The result is the equation of `paperL_bellman` for `L = paperLP γh ζ ξ γr η 1` and
`P = paperPP γh ζ ξ`. -/
theorem paperLP_bellman {𝒟 : RoundDomain ℝ} (h𝒟 : SubDomain 𝒟 (roundDomain ℝ))
    (γh ζ ξ : ℝ) {γr : ℝ} (hγ : 0 ≤ γr) (η : ℝ) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar} (hadm : Adm 𝒟 M πr)
    {who : List (Fin n)} (hwho : who.Nodup) (hne : who ≠ []) (s : St) :
    -((2 : ℝ) ^ (-((paperLP γh ζ ξ γr η 1).val M πr who s))) =
      -((2 : ℝ) ^ (-(η * (paperPP γh ζ ξ).val M πr who s))) + (if M.terminal s then 0 else
        γr * (M.stepLaw πr M.joint s).expect fun s' =>
          -((2 : ℝ) ^ (-((paperLP γh ζ ξ γr η 1).val M πr who s')))) :=
  paperL_bellman h𝒟 (paperPP γh ζ ξ) hγ η hadm hwho hne s

end SafeAgents
