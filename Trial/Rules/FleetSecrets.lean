import Trial.Rules.HierTeamReal
import Trial.Rules.RoughSharp
import Trial.Rules.RoughTables
import SafeAgents.GoalFree.Regularised

/-!
# What robots keep secret costs people power

Robots often know something that the people around them do not know: the goal of their principal,
what another robot told them, which of several plans they follow. All that they do may depend on it.
People see the situations, but not this secret. So they can rely less on what will happen, and that
costs them power, even if no robot ever exceeds a limit.

Here `w` is the secret, one of finitely many values, and `μ` says how likely a person holds each of
them at the start. `OpenHier.realV` is the number `V_w` behind the person's power if the person
knows `w` from the start. **`OpenHier.secretV`** is the same number if the person knows only `μ` and
learns from what happens: the chance to reach a goal is then the mean over `w`.

* **`OpenHier.secretV_ge`, `OpenHier.secretV_le`**: for `ζ ≥ 1`,
  `∑_w μ(w)^ζ V_w ≤ V ≤ ∑_w μ(w) V_w`. A secret never helps, and what it costs is bounded.
* **`OpenHier.bits_secretV_ge`**: in bits, the power `P` is at least the mean of the `P_w` minus
  `(1 − 1/ζ) H(μ)`, where `H(μ)` is the entropy of the secret. So each secret bit costs at most
  `1 − 1/ζ` bits of power, and nothing if `ζ = 1`. **`SecretDoors.entropy_is_needed`**: no smaller
  bound holds, whatever `μ` is.
* **`OpenHier.bits_secretV_ge_known`**: compared with the `P_w` of any single `w` the person loses
  at most `log₂(1/μ(w))` bits.
* **`OpenHier.secretV_told`**: to be told something about the secret at the start never lowers the
  mean of `V`.
* **`Team.Affords.secret_ge`, `Team.Affords.secret_bits_ge`, `Team.Affords.secretP_ge`**: if the
  robots of a fleet keep the accounts of `Trial/Rules/HierTeamReal.lean` for each `w`, each person
  keeps at least `|Ω|^(1−ζ) (1 − A)` times the number `V` under the plan, if the accounts hold `A`.
  In bits, `(1 − 1/ζ) H(μ)` comes on top of what the accounts allow, for each person and for the
  power of all.
* **`SecretDoors.accounts_do_not_see_it`**: this is a real gap. In an example each robot takes
  nothing from the person for any `w`, so that empty accounts are enough, but the person loses
  nearly `(1 − 1/ζ) log₂ k` bits by a secret with `k` values.

`Trial/Rules/FleetSecretsPaid.lean` has two ways to close the gap.

What is counted is how far people can rely on what happens. If they would also do something else if
they knew more, the secret can cost more than here. Long-term power is not covered.

Definitions: `BetweenSumAndMean`, `OpenHier.wayChance`, `OpenHier.secretStep`, `OpenHier.secretV`,
`OpenHier.secretP`, `SecretDoors.doors`.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

/-! ### Numbers between a sum and a mean -/

/-- **A number for weights on the values of a secret, as `V` is one**: if all weights are multiplied
by `c`, it is multiplied by `c^ζ`; for two kinds of weights together it is at least the sum of the
two numbers; and for a mean of weights it is at most the mean of the numbers.

* `Ω`: the values of the secret (implicit)
* `ζ`: the exponent
* `F`: the number for given weights; only weights that are not negative matter

The result is a structure of propositions. -/
structure BetweenSumAndMean {Ω : Type} (ζ : ℝ) (F : (Ω → ℝ) → ℝ) : Prop where
  /-- all weights times `c` -/
  scale : ∀ c, 0 ≤ c → ∀ ν, 0 ≤ ν → F (fun w => c * ν w) = c ^ ζ * F ν
  /-- two kinds of weights together -/
  add_le : ∀ ν ν', 0 ≤ ν → 0 ≤ ν' → F ν + F ν' ≤ F (ν + ν')
  /-- a mean of weights -/
  convex : ConvexOn ℝ (Set.Ici 0) F

namespace BetweenSumAndMean

variable {Ω : Type} {ζ : ℝ} {F G : (Ω → ℝ) → ℝ}

/-- The sum of all weights to the power `ζ` is such a number if `ζ ≥ 1`.

* `Ω`: the values of the secret (implicit)
* `[Fintype Ω]`: there are finitely many
* `ζ`: the exponent (implicit)
* `hζ`: it is at least 1

The result says that this is such a number. -/
theorem total [Fintype Ω] (hζ : 1 ≤ ζ) :
    BetweenSumAndMean ζ fun ν : Ω → ℝ => (∑ w, ν w) ^ ζ where
  scale c hc ν hν := by
    rw [← Finset.mul_sum, Real.mul_rpow hc (Finset.sum_nonneg fun w _ => hν w)]
  add_le ν ν' hν hν' := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact Real.add_rpow_le_rpow_add (Finset.sum_nonneg fun w _ => hν w)
      (Finset.sum_nonneg fun w _ => hν' w) hζ
  convex := ⟨convex_Ici 0, fun ν hν ν' hν' a b ha hb hab => by
    have h1 : ∑ w, (a • ν + b • ν') w = a • ∑ w, ν w + b • ∑ w, ν' w := by
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, Finset.smul_sum]
    show (∑ w, (a • ν + b • ν') w) ^ ζ ≤ _
    rw [h1]
    exact (convexOn_rpow hζ).2 (Finset.sum_nonneg fun w _ => hν w)
      (Finset.sum_nonneg fun w _ => hν' w) ha hb hab⟩

/-- Zero is such a number.

* `Ω`, `ζ`: the values of the secret, and the exponent (implicit)

The result says that this is such a number. -/
theorem zero : BetweenSumAndMean ζ fun _ : Ω → ℝ => 0 where
  scale _ _ _ _ := (mul_zero _).symm
  add_le _ _ _ _ := (add_zero _).le
  convex := convexOn_const 0 (convex_Ici 0)

/-- A multiple of such a number is one.

* `Ω`, `ζ`, `F`: as in `BetweenSumAndMean` (implicit)
* `h`: `F` is such a number
* `c`, `hc`: a factor that is not negative

The result says that this is such a number. -/
theorem smul (h : BetweenSumAndMean ζ F) {c : ℝ} (hc : 0 ≤ c) :
    BetweenSumAndMean ζ fun ν => c * F ν where
  scale k hk ν hν := by rw [h.scale k hk ν hν, mul_left_comm]
  add_le ν ν' hν hν' := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h.add_le ν ν' hν hν') hc
  convex := h.convex.smul hc

/-- The sum of two such numbers is one.

* `Ω`, `ζ`, `F`, `G`: as in `BetweenSumAndMean` (implicit)
* `h`, `h'`: both are such numbers

The result says that this is such a number. -/
theorem add (h : BetweenSumAndMean ζ F) (h' : BetweenSumAndMean ζ G) :
    BetweenSumAndMean ζ fun ν => F ν + G ν where
  scale k hk ν hν := by rw [h.scale k hk ν hν, h'.scale k hk ν hν, mul_add]
  add_le ν ν' hν hν' := by linarith [h.add_le ν ν' hν hν', h'.add_le ν ν' hν hν']
  convex := h.convex.add h'.convex

/-- The sum of several such numbers is one.

* `Ω`, `ζ`: the values of the secret, and the exponent (implicit)
* `κ`, `t`: names for the numbers, and finitely many of them
* `F`, `h`: each of them is such a number

The result says that this is such a number. -/
theorem sum {κ : Type} (t : Finset κ) {F : κ → (Ω → ℝ) → ℝ}
    (h : ∀ i ∈ t, BetweenSumAndMean ζ (F i)) :
    BetweenSumAndMean ζ fun ν => ∑ i ∈ t, F i ν := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The mean of such numbers is one.

* `Ω`, `ζ`: the values of the secret, and the exponent (implicit)
* `X`, `μ`, `hμ`: a law of chances over what can happen; no chance is negative
* `F`, `h`: what can happen has such a number each

The result says that this is such a number. -/
theorem expect {X : Type} {μ : Meas ℝ X} (hμ : Meas.NonNeg μ) {F : X → (Ω → ℝ) → ℝ}
    (h : ∀ x ∈ μ.support, BetweenSumAndMean ζ (F x)) :
    BetweenSumAndMean ζ fun ν => Meas.expect μ fun x => F x ν :=
  sum μ.support fun x hx => (h x hx).smul (hμ x)

/-- It stays such a number if each weight is first multiplied by a factor of its own.

* `Ω`, `ζ`, `F`: as in `BetweenSumAndMean` (implicit)
* `h`: `F` is such a number
* `c`, `hc`: a factor for each value of the secret; none is negative

The result says that this is such a number. -/
theorem weigh (h : BetweenSumAndMean ζ F) {c : Ω → ℝ} (hc : ∀ w, 0 ≤ c w) :
    BetweenSumAndMean ζ fun ν => F fun w => ν w * c w where
  scale k hk ν hν := by
    have h1 : (fun w => k * ν w * c w) = fun w => k * (ν w * c w) :=
      funext fun w => mul_assoc _ _ _
    rw [h1, h.scale k hk _ fun w => mul_nonneg (hν w) (hc w)]
  add_le ν ν' hν hν' := by
    have h1 : (fun w => (ν + ν') w * c w) = (fun w => ν w * c w) + fun w => ν' w * c w :=
      funext fun w => add_mul _ _ _
    rw [h1]
    exact h.add_le _ _ (fun w => mul_nonneg (hν w) (hc w)) fun w => mul_nonneg (hν' w) (hc w)
  convex := ⟨convex_Ici 0, fun ν hν ν' hν' a b ha hb hab => by
    have h1 : (fun w => (a • ν + b • ν') w * c w) =
        a • (fun w => ν w * c w) + b • fun w => ν' w * c w := by
      funext w
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    show F (fun w => (a • ν + b • ν') w * c w) ≤ _
    rw [h1]
    exact h.convex.2 (fun w => mul_nonneg (hν w) (hc w)) (fun w => mul_nonneg (hν' w) (hc w))
      ha hb hab⟩

/-- Without any weight it is 0.

* `Ω`, `ζ`, `F`: as in `BetweenSumAndMean` (implicit)
* `h`: `F` is such a number
* `hζ`: the exponent is not 0

The result is an equation. -/
theorem at_zero (h : BetweenSumAndMean ζ F) (hζ : ζ ≠ 0) : F 0 = 0 := by
  have h1 := h.scale 0 le_rfl 0 le_rfl
  rw [Real.zero_rpow hζ, zero_mul] at h1
  rwa [show (fun w : Ω => (0 : ℝ) * (0 : Ω → ℝ) w) = 0 from funext fun w => zero_mul _] at h1

/-- For several kinds of weights together it is at least the sum.

* `Ω`, `ζ`, `F`: as in `BetweenSumAndMean` (implicit)
* `h`: `F` is such a number
* `hζ`: the exponent is not 0
* `τ`, `t`: names for the kinds of weights, and finitely many of them
* `ν`, `hν`: the weights of each kind; none is negative

The result is an inequality. -/
theorem sum_le (h : BetweenSumAndMean ζ F) (hζ : ζ ≠ 0) {τ : Type} (t : Finset τ)
    {ν : τ → Ω → ℝ} (hν : ∀ i ∈ t, 0 ≤ ν i) : ∑ i ∈ t, F (ν i) ≤ F (∑ i ∈ t, ν i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [h.at_zero hζ]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have h1 := ih fun j hj => hν j (Finset.mem_insert_of_mem hj)
    have h2 := h.add_le (ν i) (∑ j ∈ t, ν j) (hν i (Finset.mem_insert_self i t))
      (Finset.sum_nonneg fun j hj => hν j (Finset.mem_insert_of_mem hj))
    linarith

/-- For a mean of several kinds of weights it is at most the mean.

* `Ω`, `ζ`, `F`: as in `BetweenSumAndMean` (implicit)
* `h`: `F` is such a number
* `τ`, `t`: names for the kinds of weights, and finitely many of them
* `l`, `hl`, `h1`: how much each kind counts; none counts negatively, and the sum is 1
* `ν`, `hν`: the weights of each kind; none is negative

The result is an inequality. -/
theorem le_mean (h : BetweenSumAndMean ζ F) {τ : Type} (t : Finset τ) {l : τ → ℝ}
    (hl : ∀ i ∈ t, 0 ≤ l i) (h1 : ∑ i ∈ t, l i = 1) {ν : τ → Ω → ℝ} (hν : ∀ i ∈ t, 0 ≤ ν i) :
    F (∑ i ∈ t, l i • ν i) ≤ ∑ i ∈ t, l i * F (ν i) :=
  h.convex.map_sum_le hl h1 hν

variable [Fintype Ω] [DecidableEq Ω]

/-- Weights are a sum of weights on single values.

* `Ω`: the values of the secret (implicit)
* `[Fintype Ω]`, `[DecidableEq Ω]`: there are finitely many, and it is decided if two are equal
* `μ`: the weights

The result is an equation. -/
theorem single_eq (μ : Ω → ℝ) : μ = ∑ w, μ w • (Pi.single w 1 : Ω → ℝ) := by
  conv_lhs => rw [← Finset.univ_sum_single μ]
  refine Finset.sum_congr rfl fun w _ => funext fun w' => ?_
  by_cases hw : w' = w
  · subst hw; simp
  · simp [Pi.single_eq_of_ne hw]

/-- It is at least the sum over the values of the secret, each with its weight to the power `ζ`.

* `Ω`, `ζ`, `F`: as in `BetweenSumAndMean` (implicit)
* `[Fintype Ω]`, `[DecidableEq Ω]`: as in `single_eq`
* `h`: `F` is such a number
* `hζ`: the exponent is not 0
* `μ`, `hμ`: the weights; none is negative

The result is an inequality. -/
theorem ge_known (h : BetweenSumAndMean ζ F) (hζ : ζ ≠ 0) {μ : Ω → ℝ} (hμ : 0 ≤ μ) :
    ∑ w, μ w ^ ζ * F (Pi.single w 1) ≤ F μ := by
  have h0 : ∀ w, (0 : Ω → ℝ) ≤ Pi.single w 1 := fun w => Pi.single_nonneg.2 zero_le_one
  have h1 := h.sum_le hζ Finset.univ (ν := fun w => μ w • (Pi.single w 1 : Ω → ℝ))
    fun w _ => smul_nonneg (hμ w) (h0 w)
  rw [← single_eq μ] at h1
  refine (le_of_eq (Finset.sum_congr rfl fun w _ => ?_)).trans h1
  exact (h.scale (μ w) (hμ w) _ (h0 w)).symm

/-- It is at most the mean over the values of the secret.

* `Ω`, `ζ`, `F`: as in `BetweenSumAndMean` (implicit)
* `[Fintype Ω]`, `[DecidableEq Ω]`: as in `single_eq`
* `h`: `F` is such a number
* `μ`, `hμ`, `h1`: the weights; none is negative, and the sum is 1

The result is an inequality. -/
theorem le_known (h : BetweenSumAndMean ζ F) {μ : Ω → ℝ} (hμ : 0 ≤ μ) (h1 : ∑ w, μ w = 1) :
    F μ ≤ ∑ w, μ w * F (Pi.single w 1) := by
  have h2 := h.le_mean Finset.univ (l := μ) (fun w _ => hμ w) h1
    (ν := fun w => (Pi.single w 1 : Ω → ℝ)) fun w _ => Pi.single_nonneg.2 zero_le_one
  rwa [← single_eq μ] at h2

end BetweenSumAndMean

/-- **The entropy of the weights bounds what the exponent takes**: the logarithm of
`∑_w μ(w)^ζ v_w` is at least the mean of the logarithms of the `v_w` minus `(ζ − 1) H(μ)`.

* `Ω`: the values of the secret (implicit)
* `[Fintype Ω]`: there are finitely many
* `μ`, `hμ`: their chances, a law
* `v`, `hv`: a positive number for each value
* `ζ`, `hζ`: the exponent; it is not 0

The result is an inequality, in bits. -/
theorem sum_logb_le {Ω : Type} [Fintype Ω] {μ v : Ω → ℝ} {ζ : ℝ} (hζ : ζ ≠ 0) (hμ : IsLaw μ)
    (hv : ∀ w, 0 < v w) :
    ∑ w, μ w * Real.logb 2 (v w) - (ζ - 1) * GoalFree.bitsEntropy μ ≤
      Real.logb 2 (∑ w, μ w ^ ζ * v w) := by
  have h2 := Real.geom_mean_le_arith_mean_weighted Finset.univ μ (fun w => μ w ^ (ζ - 1) * v w)
    (fun w _ => hμ.1 w) hμ.2 fun w _ => mul_nonneg (Real.rpow_nonneg (hμ.1 w) _) (hv w).le
  have h3 : ∀ w, μ w * (μ w ^ (ζ - 1) * v w) = μ w ^ ζ * v w := fun w => by
    rcases (hμ.1 w).eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow hζ, zero_mul, zero_mul]
    · rw [← mul_assoc]
      congr 1
      nth_rewrite 1 [← Real.rpow_one (μ w)]
      rw [← Real.rpow_add h0]
      congr 1; ring
  rw [Finset.sum_congr rfl fun w _ => h3 w] at h2
  have h4 : ∀ w, 0 < (μ w ^ (ζ - 1) * v w) ^ μ w := fun w => by
    rcases (hμ.1 w).eq_or_lt with h0 | h0
    · rw [← h0, Real.rpow_zero]; exact one_pos
    · exact Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos h0 _) (hv w)) _
  have h5 := Real.logb_le_logb_of_le one_lt_two (Finset.prod_pos fun w _ => h4 w) h2
  refine (le_of_eq ?_).trans h5
  rw [Real.logb_prod _ _ fun w _ => (h4 w).ne', GoalFree.bitsEntropy, mul_neg, sub_neg_eq_add,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rcases (hμ.1 w).eq_or_lt with h0 | h0
  · simp [← h0]
  · rw [Real.logb_rpow_eq_mul_logb_of_pos (mul_pos (Real.rpow_pos_of_pos h0 _) (hv w)),
      Real.logb_mul (Real.rpow_pos_of_pos h0 _).ne' (hv w).ne',
      Real.logb_rpow_eq_mul_logb_of_pos h0]
    ring

/-- A law has a value with a positive chance.

* `Ω`: the values (implicit)
* `[Fintype Ω]`: there are finitely many
* `μ`, `hμ`: their chances, a law

The result is that there is such a value. -/
theorem exists_pos_of_law {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsLaw μ) : ∃ w, 0 < μ w := by
  by_contra hc
  push Not at hc
  have h1 := Finset.sum_nonpos fun w (_ : w ∈ Finset.univ) => hc w
  rw [hμ.2] at h1
  exact absurd h1 (by norm_num)

namespace OpenHier

/-! ### A person's power if the robots have a secret -/

section Def

variable {H A Ar ι M Ω : Type} {St : ι → Type} (N : OpenHier H A Ar ι St)

/-- **The chance to reach a waypoint by aiming at it**, discounted for the time it takes, if the
robot draws its action from the lottery `p`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the data
* `p`: the lottery of the robot
* `h`: the person
* `ix`: the present model with its state
* `y`: the waypoint

The result is a number. -/
noncomputable def wayChance (p : Ar → ℝ) (h : H) (ix : Σ i, St i) (y : Option A × St ix.1) : ℝ :=
  ∑ a ∈ (N.base.model ix.1).robotMenu ix.2,
    p a * Meas.expect (N.aimOf ix.1 h ix.2 y a) (expFactor N.par.ωH)

variable [Fintype Ω]

/-- **One step of the person's number `V` if the robots have a secret**: the weight of all its
values to the power `ζ`, plus, for each waypoint, its volume to the power `1 − ζ` times the later
number. The weight of each value is multiplied by the chance to reach the waypoint with this value.

* `H`, `A`, `Ar`, `ι`, `Ω`, `St`: the players, their actions, the robot's actions, the names of the
  models, the values of the secret, the states of each model (implicit)
* `N`: the data
* `[Fintype Ω]`: the secret has finitely many values
* `h`: the person
* `p`: the lottery of the robot for each value of the secret
* `ν`: the weight of each value
* `v`: the later number for given weights
* the last argument: the situation

The result is a number. -/
noncomputable def secretStep (h : H) (p : Ω → Ar → ℝ) (ν : Ω → ℝ) (v : (Ω → ℝ) → Sit ι St → ℝ) :
    Sit ι St → ℝ
  | [] => 0
  | ix :: up => (∑ w, ν w) ^ N.par.ζ + ∑ y ∈ (N.base.model ix.1).ways h ix.2,
      ((N.base.model ix.1).wayW h y / N.par.p₀) ^ (1 - N.par.ζ) *
        v (fun w => ν w * N.wayChance (p w) h ix y) ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)

/-- **The number `V` behind a person's power if the robots have a secret** that the person does not
know. Compared with `realV` there is a memory and a behaviour for each value of the secret, and the
person has a weight for each value. With the chances `μ` at the start the weights tell later how
likely each value is after what has happened, times the chance that it happened.

If the secret is a fact about the world, it can be made a part of what the robot does.

* `H`, `A`, `Ar`, `ι`, `M`, `Ω`, `St`: the players, their actions, the robot's actions, the names of
  the models, what the memory can hold, the values of the secret, the states of each model
  (implicit)
* `N`: the data
* `[Fintype Ω]`: the secret has finitely many values
* `up`: how the memory changes after a situation, for each value of the secret
* `q`: the robot's behaviour for each value of the secret and each content of its memory
* `h`: the person

The result is a number for each situation, each content of the memory for each value of the secret,
and each kind of weights. -/
noncomputable def secretV (up : Ω → M → Sit ι St → M) (q : Ω → M → Sit ι St → Ar → ℝ) (h : H) :
    Sit ι St → (Ω → M) → (Ω → ℝ) → ℝ :=
  rankFix N.base.rank (fun s v m ν => match N.base.hand s with
    | some μ => Meas.expect μ fun s' => if N.base.rank s' < N.base.rank s then v s' m ν else 0
    | none => if N.base.atEdge s then (∑ w, ν w) ^ N.par.ζ * N.edgeV h s
      else N.secretStep h (fun w => q w (m w) s) ν (fun ν' s' =>
        if N.base.rank s' < N.base.rank s then v s' (fun w => up w (m w) s) ν' else 0) s)
    fun _ _ _ => 0

/-- **The power of all people if the robots have a secret.** Each person may know something else
about it at the start.

* `H`, `A`, `Ar`, `ι`, `M`, `Ω`, `St`: as in `secretV` (implicit)
* `N`, `[Fintype Ω]`, `up`, `q`: as in `secretV`
* `[Fintype H]`: finitely many players
* `s`: the situation
* `m`: the memory for each value of the secret
* `μ`: how likely each person holds each value of the secret

The result is a number of bits. -/
noncomputable def secretP [Fintype H] (up : Ω → M → Sit ι St → M) (q : Ω → M → Sit ι St → Ar → ℝ)
    (s : Sit ι St) (m : Ω → M) (μ : H → Ω → ℝ) : ℝ :=
  levelP N.par.ξ N.base.humans fun h => levelI N.par.ζ (N.secretV up q h s m (μ h))

end Def

variable {H A Ar ι M Ω : Type} {St : ι → Type} {N : OpenHier H A Ar ι St}

/-- A chance to reach a waypoint is not negative.

* `H`, `A`, `Ar`, `ι`, `St`: as in `wayChance` (implicit)
* `N`: the data (implicit)
* `hS`: its laws are laws of chances
* `p`, `hp`: the lottery of the robot; no chance is negative
* `h`, `ix`, `y`: as in `wayChance`

The result is an inequality. -/
theorem wayChance_nonneg (hS : N.Sound) {p : Ar → ℝ} (hp : ∀ a, 0 ≤ p a) (h : H) (ix : Σ i, St i)
    (y : Option A × St ix.1) : 0 ≤ N.wayChance p h ix y :=
  Finset.sum_nonneg fun a _ => mul_nonneg (hp a)
    (Meas.expect_nonneg (hS.aim _ _ _ _ _) fun _ _ => (expFactor_pos _ _).le)

/-- A volume to the power `1 − ζ` is not negative.

* `H`, `A`, `Ar`, `ι`, `St`: as in `wayChance` (implicit)
* `N`: the data (implicit)
* `hS`: its laws are laws of chances
* `h`, `ix`, `y`: as in `wayChance`

The result is an inequality. -/
theorem volume_pow_nonneg (hS : N.Sound) (h : H) (ix : Σ i, St i) (y : Option A × St ix.1) :
    0 ≤ ((N.base.model ix.1).wayW h y / N.par.p₀) ^ (1 - N.par.ζ) :=
  Real.rpow_nonneg (Rough.volume_nonneg hS ix.1 h y) _

variable [Fintype Ω] {up : Ω → M → Sit ι St → M} {q : Ω → M → Sit ι St → Ar → ℝ} {h : H}

/-- The equation by which the number is defined.

* `H`, `A`, `Ar`, `ι`, `M`, `Ω`, `St`: as in `secretV` (implicit)
* `N`, `[Fintype Ω]`, `up`, `q`, `h`: as in `secretV` (implicit)
* `s`, `m`, `ν`: the situation, the memory for each value of the secret, the weights

The result is an equation. -/
theorem secretV_eq (s : Sit ι St) (m : Ω → M) (ν : Ω → ℝ) :
    N.secretV up q h s m ν = match N.base.hand s with
    | some μ => Meas.expect μ fun s' =>
        if N.base.rank s' < N.base.rank s then N.secretV up q h s' m ν else 0
    | none => if N.base.atEdge s then (∑ w, ν w) ^ N.par.ζ * N.edgeV h s
      else N.secretStep h (fun w => q w (m w) s) ν (fun ν' s' =>
        if N.base.rank s' < N.base.rank s then
          N.secretV up q h s' (fun w => up w (m w) s) ν' else 0) s := by
  refine congrFun (congrFun (rankFix_eq (fun s v v' hv => funext fun m => funext fun ν => ?_)
    _ s) m) ν
  have h1 : ∀ (m' : Ω → M) (ν' : Ω → ℝ) s',
      (if N.base.rank s' < N.base.rank s then v s' m' ν' else 0) =
        if N.base.rank s' < N.base.rank s then v' s' m' ν' else 0 := fun m' ν' s' => by
    split_ifs with hs'
    · rw [hv s' hs']
    · rfl
  simp only [h1]

/-- At the edge of the hierarchy.

* `H`, `A`, `Ar`, `ι`, `M`, `Ω`, `St`: as in `secretV` (implicit)
* `N`, `[Fintype Ω]`, `up`, `q`, `h`: as in `secretV` (implicit)
* `s`, `hs`, `he`: a situation at the edge
* `m`, `ν`: the memory for each value of the secret, the weights

The result is an equation. -/
theorem secretV_edge {s : Sit ι St} (hs : N.base.hand s = none) (he : N.base.atEdge s = true)
    (m : Ω → M) (ν : Ω → ℝ) :
    N.secretV up q h s m ν = (∑ w, ν w) ^ N.par.ζ * N.edgeV h s := by
  rw [secretV_eq, hs]
  simp only [he, ite_true]

/-- At a hand-over it is the mean of what follows.

* `H`, `A`, `Ar`, `ι`, `M`, `Ω`, `St`: as in `secretV` (implicit)
* `N`, `[Fintype Ω]`, `up`, `q`, `h`: as in `secretV` (implicit)
* `hN`: the hierarchy is lawful
* `s`, `μ`, `hμ`: a situation with a hand-over, and the law of what follows
* `m`, `ν`: the memory for each value of the secret, the weights

The result is an equation. -/
theorem secretV_hand (hN : N.Ok) {s : Sit ι St} {μ : Meas ℝ (Sit ι St)}
    (hμ : N.base.hand s = some μ) (m : Ω → M) (ν : Ω → ℝ) :
    N.secretV up q h s m ν = Meas.expect μ fun s' => N.secretV up q h s' m ν := by
  rw [secretV_eq, hμ]
  exact Meas.expect_congr fun s' hs' => ite_eq_left (hN.hand s μ hμ s' hs')

/-- At a move of the robot.

* `H`, `A`, `Ar`, `ι`, `M`, `Ω`, `St`: as in `secretV` (implicit)
* `N`, `[Fintype Ω]`, `up`, `q`, `h`: as in `secretV` (implicit)
* `hN`: the hierarchy is lawful
* `ix`, `rest`, `hs`: a situation in which the robot moves
* `m`, `ν`: the memory for each value of the secret, the weights

The result is an equation. -/
theorem secretV_move (hN : N.Ok) {ix : Σ i, St i} {rest : Sit ι St}
    (hs : N.Moves (ix :: rest)) (m : Ω → M) (ν : Ω → ℝ) :
    N.secretV up q h (ix :: rest) m ν = (∑ w, ν w) ^ N.par.ζ +
      ∑ y ∈ (N.base.model ix.1).ways h ix.2,
        ((N.base.model ix.1).wayW h y / N.par.p₀) ^ (1 - N.par.ζ) *
          N.secretV up q h ((⟨ix.1, y.2⟩ : Σ i, St i) :: rest)
            (fun w => up w (m w) (ix :: rest))
            fun w => ν w * N.wayChance (q w (m w) (ix :: rest)) h ix y := by
  rw [secretV_eq, hs.1]
  simp only [hs.2, Bool.false_eq_true, ite_false, secretStep]
  refine congrArg _ (Finset.sum_congr rfl fun y hy => congrArg _ ?_)
  exact ite_eq_left (hN.way ix.1 ix.2 rest hs.1 hs.2 h y hy)

/-- **The person's number depends on the weights as `BetweenSumAndMean` says.**

* `H`, `A`, `Ar`, `ι`, `M`, `Ω`, `St`: as in `secretV` (implicit)
* `N`, `[Fintype Ω]`, `up`, `q`: as in `secretV` (implicit)
* `hN`: the hierarchy is lawful
* `hS`: its laws are laws of chances
* `hζ`: the exponent of the chances is at least 1
* `hq`: for no value of the secret the robot has negative chances
* `h`, `s`: the person, and the situation

The result says this for each content of the memories. -/
theorem secretV_between (hN : N.Ok) (hS : N.Sound) (hζ : 1 ≤ N.par.ζ)
    (hq : ∀ w m s, N.Moves s → ∀ a, 0 ≤ q w m s a) (h : H) (s : Sit ι St) :
    ∀ m, BetweenSumAndMean N.par.ζ (N.secretV up q h s m) := by
  refine hier_induction hN (T := fun s => ∀ m,
      BetweenSumAndMean N.par.ζ (N.secretV up q h s m))
    (fun s μ hμ ih m => ?_) (fun s hs he m => ?_) (fun s hs ih m => ?_) s
  · rw [show N.secretV up q h s m = fun ν => Meas.expect μ fun s' => N.secretV up q h s' m ν from
      funext fun ν => secretV_hand hN hμ m ν]
    exact .expect (hS.handed s μ hμ).1 fun s' hs' => ih s' hs' m
  · rw [show N.secretV up q h s m = fun ν => N.edgeV h s * (∑ w, ν w) ^ N.par.ζ from
      funext fun ν => (secretV_edge hs he m ν).trans (mul_comm _ _)]
    exact (BetweenSumAndMean.total hζ).smul (zero_le_one.trans (hS.one_le_edge h s))
  · match s, hs, ih with
    | [], hs, _ => exact absurd hs.2 (by simp [atEdge])
    | ix :: rest, hs, ih =>
      rw [show N.secretV up q h (ix :: rest) m = _ from funext fun ν => secretV_move hN hs m ν]
      exact (BetweenSumAndMean.total hζ).add (.sum _ fun y hy =>
        ((ih _ (hN.way ix.1 ix.2 rest hs.1 hs.2 h y hy) _).weigh fun w =>
          wayChance_nonneg hS (hq w _ _ hs) h ix y).smul (volume_pow_nonneg hS h ix y))

/-- **A person who knows the secret** has the number `realV` for its value.

* `H`, `A`, `Ar`, `ι`, `M`, `Ω`, `St`: as in `secretV` (implicit)
* `N`, `[Fintype Ω]`, `up`, `q`: as in `secretV` (implicit)
* `[DecidableEq Ω]`: it is decided if two values of the secret are equal
* `hN`, `hS`, `hζ`, `hq`, `h`, `s`: as in `secretV_between`
* `w`: the value of the secret

The result is an equation for each content of the memories. -/
theorem secretV_known [DecidableEq Ω] (hN : N.Ok) (hS : N.Sound) (hζ : 1 ≤ N.par.ζ)
    (hq : ∀ w m s, N.Moves s → ∀ a, 0 ≤ q w m s a) (h : H) (w : Ω) (s : Sit ι St) :
    ∀ m : Ω → M, N.secretV up q h s m (Pi.single w 1) = N.realV (up w) (q w) h s (m w) := by
  have h1 : ∑ w', (Pi.single w 1 : Ω → ℝ) w' = 1 := by simp
  refine hier_induction hN (T := fun s => ∀ m : Ω → M,
      N.secretV up q h s m (Pi.single w 1) = N.realV (up w) (q w) h s (m w))
    (fun s μ hμ ih m => ?_) (fun s hs he m => ?_) (fun s hs ih m => ?_) s
  · rw [secretV_hand hN hμ, realV, along_hand hN hμ]
    exact Meas.expect_congr fun s' hs' => ih s' hs' m
  · rw [secretV_edge hs he, realV, along_edge hs he, h1, Real.one_rpow, one_mul]
  · match s, hs, ih with
    | [], hs, _ => exact absurd hs.2 (by simp [atEdge])
    | ix :: rest, hs, ih =>
      rw [secretV_move hN hs, realV, along_move (personStep_later hN h) hs, h1, Real.one_rpow]
      refine congrArg (1 + ·) (Finset.sum_congr rfl fun y hy => ?_)
      have h2 : (fun w' => (Pi.single w 1 : Ω → ℝ) w' *
            N.wayChance (q w' (m w') (ix :: rest)) h ix y) =
          fun w' => N.wayChance (q w (m w) (ix :: rest)) h ix y * (Pi.single w 1 : Ω → ℝ) w' :=
        funext fun w' => by
          by_cases hw : w' = w
          · subst hw; exact mul_comm _ _
          · simp [Pi.single_eq_of_ne hw]
      rw [h2, (secretV_between hN hS hζ hq h _ _).scale _
          (wayChance_nonneg hS (hq w _ _ hs) h ix y) _ (Pi.single_nonneg.2 zero_le_one),
        ih _ (hN.way ix.1 ix.2 rest hs.1 hs.2 h y hy), ← mul_assoc]
      rfl

/-! ### What a secret can cost -/

/-- **What a secret costs is bounded**: the person's number is at least the sum over the values of
the secret of the number with this value known, each times its chance to the power `ζ`.

* `H`, `A`, `Ar`, `ι`, `M`, `Ω`, `St`: as in `secretV` (implicit)
* `N`, `[Fintype Ω]`, `up`, `q`: as in `secretV` (implicit)
* `hN`, `hS`, `hζ`, `hq`, `h`, `s`: as in `secretV_between`
* `m`: the memory for each value of the secret
* `μ`, `hμ`: the weights; none is negative

The result is an inequality. -/
theorem secretV_ge (hN : N.Ok) (hS : N.Sound) (hζ : 1 ≤ N.par.ζ)
    (hq : ∀ w m s, N.Moves s → ∀ a, 0 ≤ q w m s a) (h : H) (s : Sit ι St) (m : Ω → M)
    {μ : Ω → ℝ} (hμ : ∀ w, 0 ≤ μ w) :
    ∑ w, μ w ^ N.par.ζ * N.realV (up w) (q w) h s (m w) ≤ N.secretV up q h s m μ := by
  classical
  refine (le_of_eq (Finset.sum_congr rfl fun w _ => ?_)).trans
    ((secretV_between hN hS hζ hq h s m).ge_known (zero_lt_one.trans_le hζ).ne' hμ)
  rw [secretV_known hN hS hζ hq h w s m]

/-- **A secret never helps**: the person's number is at most the mean over the values of the secret
of the number with this value known.

* `H`, `A`, `Ar`, `ι`, `M`, `Ω`, `St`: as in `secretV` (implicit)
* `N`, `[Fintype Ω]`, `up`, `q`: as in `secretV` (implicit)
* `hN`, `hS`, `hζ`, `hq`, `h`, `s`: as in `secretV_between`
* `m`: the memory for each value of the secret
* `μ`, `hμ`: how likely the person holds each value, a law

The result is an inequality. -/
theorem secretV_le (hN : N.Ok) (hS : N.Sound) (hζ : 1 ≤ N.par.ζ)
    (hq : ∀ w m s, N.Moves s → ∀ a, 0 ≤ q w m s a) (h : H) (s : Sit ι St) (m : Ω → M)
    {μ : Ω → ℝ} (hμ : IsLaw μ) :
    N.secretV up q h s m μ ≤ ∑ w, μ w * N.realV (up w) (q w) h s (m w) := by
  classical
  refine ((secretV_between hN hS hζ hq h s m).le_known hμ.1 hμ.2).trans
    (le_of_eq (Finset.sum_congr rfl fun w _ => ?_))
  rw [secretV_known hN hS hζ hq h w s m]

/-- **To be told something about the secret at the start never costs on average.** What the person
is told is one of finitely many messages; after the message `t` the person holds each value as
likely as `ν t` says.

* `H`, `A`, `Ar`, `ι`, `M`, `Ω`, `St`: as in `secretV` (implicit)
* `N`, `[Fintype Ω]`, `up`, `q`: as in `secretV` (implicit)
* `hN`, `hS`, `hζ`, `hq`, `h`, `s`: as in `secretV_between`
* `m`: the memory for each value of the secret
* `τ`, `[Fintype τ]`: the messages, finitely many
* `l`, `hl`: how likely each message is, a law
* `ν`, `hν`: how likely each value of the secret is after each message; no number is negative

The result is an inequality: at the left stands the number without a message, at the right the mean
of the numbers after the message. -/
theorem secretV_told (hN : N.Ok) (hS : N.Sound) (hζ : 1 ≤ N.par.ζ)
    (hq : ∀ w m s, N.Moves s → ∀ a, 0 ≤ q w m s a) (h : H) (s : Sit ι St) (m : Ω → M)
    {τ : Type} [Fintype τ] {l : τ → ℝ} (hl : IsLaw l) {ν : τ → Ω → ℝ} (hν : ∀ t w, 0 ≤ ν t w) :
    N.secretV up q h s m (fun w => ∑ t, l t * ν t w) ≤ ∑ t, l t * N.secretV up q h s m (ν t) := by
  have h2 := (secretV_between (up := up) hN hS hζ hq h s m).le_mean Finset.univ
    (fun t _ => hl.1 t) hl.2 (ν := ν) fun t _ w => hν t w
  rwa [show ∑ t, l t • ν t = fun w => ∑ t, l t * ν t w from
    funext fun w => by simp [Finset.sum_apply]] at h2

omit [Fintype Ω] in
/-- The number beside a robot with a memory is at least 1. Here the robot only has to have no
negative chances.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the data (implicit)
* `hN`, `hS`: the hierarchy is lawful, and its laws are laws of chances
* `up`, `q`, `hq`: how the memory changes, and the behaviour; no chance is negative
* `h`, `s`: the person, and the situation

The result is an inequality for each content of the memory. -/
theorem realV_ge_one (hN : N.Ok) (hS : N.Sound) {up : M → Sit ι St → M}
    {q : M → Sit ι St → Ar → ℝ} (hq : ∀ m s, N.Moves s → ∀ a, 0 ≤ q m s a) (h : H)
    (s : Sit ι St) : ∀ m, 1 ≤ N.realV up q h s m := by
  refine hier_induction hN (T := fun s => ∀ m, 1 ≤ N.realV up q h s m)
    (fun s μ hμ ih m => ?_) (fun s hs he m => ?_) (fun s hs ih m => ?_) s
  · have hpr := hS.handed s μ hμ
    rw [realV, along_hand hN hμ, ← hpr.2, Meas.mass_eq_expect]
    exact Meas.expect_mono hpr.1 fun s' hs' => ih s' hs' m
  · rw [realV, along_edge hs he]; exact hS.one_le_edge h s
  · match s, hs, ih with
    | [], hs, _ => exact absurd hs.2 (by simp [atEdge])
    | ix :: rest, hs, ih =>
      rw [realV, along_move (personStep_later hN h) hs]
      refine le_add_of_nonneg_right (Finset.sum_nonneg fun y hy => mul_nonneg ?_ ?_)
      · exact mul_nonneg (volume_pow_nonneg hS h ix y)
          (Real.rpow_nonneg (wayChance_nonneg hS (hq m _ hs) h ix y) _)
      · exact zero_le_one.trans (ih _ (hN.way ix.1 ix.2 rest hs.1 hs.2 h y hy) _)

/-- The number with a secret is positive.

* `H`, `A`, `Ar`, `ι`, `M`, `Ω`, `St`: as in `secretV` (implicit)
* `N`, `[Fintype Ω]`, `up`, `q`: as in `secretV` (implicit)
* `hN`, `hS`, `hζ`, `hq`, `h`, `s`: as in `secretV_between`
* `m`: the memory for each value of the secret
* `μ`, `hμ`: how likely the person holds each value, a law

The result is an inequality. -/
theorem secretV_pos (hN : N.Ok) (hS : N.Sound) (hζ : 1 ≤ N.par.ζ)
    (hq : ∀ w m s, N.Moves s → ∀ a, 0 ≤ q w m s a) (h : H) (s : Sit ι St) (m : Ω → M)
    {μ : Ω → ℝ} (hμ : IsLaw μ) : 0 < N.secretV up q h s m μ := by
  have hv : ∀ w, 0 < N.realV (up w) (q w) h s (m w) := fun w =>
    zero_lt_one.trans_le (realV_ge_one hN hS (hq w) h s (m w))
  obtain ⟨w, hw⟩ := exists_pos_of_law hμ
  exact (Finset.sum_pos' (fun w _ => mul_nonneg (Real.rpow_nonneg (hμ.1 w) _) (hv w).le)
    ⟨w, Finset.mem_univ w, mul_pos (Real.rpow_pos_of_pos hw _) (hv w)⟩).trans_le
      (secretV_ge hN hS hζ hq h s m hμ.1)

/-- **Each secret bit costs at most `1 − 1/ζ` bits of power**: a person's power is at least the
mean of the powers with the secret known, minus `1 − 1/ζ` times the entropy of the secret.

* `H`, `A`, `Ar`, `ι`, `M`, `Ω`, `St`: as in `secretV` (implicit)
* `N`, `[Fintype Ω]`, `up`, `q`: as in `secretV` (implicit)
* `hN`, `hS`, `hζ`, `hq`, `h`, `s`: as in `secretV_between`
* `m`: the memory for each value of the secret
* `μ`, `hμ`: how likely the person holds each value, a law

The result is an inequality, in bits. -/
theorem bits_secretV_ge (hN : N.Ok) (hS : N.Sound) (hζ : 1 ≤ N.par.ζ)
    (hq : ∀ w m s, N.Moves s → ∀ a, 0 ≤ q w m s a) (h : H) (s : Sit ι St) (m : Ω → M)
    {μ : Ω → ℝ} (hμ : IsLaw μ) :
    ∑ w, μ w * levelI N.par.ζ (N.realV (up w) (q w) h s (m w)) -
        (1 - 1 / N.par.ζ) * GoalFree.bitsEntropy μ ≤
      levelI N.par.ζ (N.secretV up q h s m μ) := by
  have hζ0 : 0 < N.par.ζ := zero_lt_one.trans_le hζ
  have hv : ∀ w, 0 < N.realV (up w) (q w) h s (m w) := fun w =>
    zero_lt_one.trans_le (realV_ge_one hN hS (hq w) h s (m w))
  have h1 := sum_logb_le hζ0.ne' hμ hv
  have h2 : 0 < ∑ w, μ w ^ N.par.ζ * N.realV (up w) (q w) h s (m w) := by
    obtain ⟨w, hw⟩ := exists_pos_of_law hμ
    exact Finset.sum_pos' (fun w _ => mul_nonneg (Real.rpow_nonneg (hμ.1 w) _) (hv w).le)
      ⟨w, Finset.mem_univ w, mul_pos (Real.rpow_pos_of_pos hw _) (hv w)⟩
  have h3 := Real.logb_le_logb_of_le one_lt_two h2
    (secretV_ge (up := up) hN hS hζ hq h s m hμ.1)
  have h4 := mul_le_mul_of_nonneg_left (h1.trans h3) (one_div_nonneg.2 hζ0.le)
  refine (le_of_eq ?_).trans h4
  rw [mul_sub, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun w _ => mul_left_comm _ _ _
  · rw [← mul_assoc, mul_sub, mul_one, one_div_mul_cancel hζ0.ne']

/-- **Compared with the power for any single value of the secret** the person loses at most
`log₂(1/μ(w))` bits, if he or she holds this value as likely as `μ(w)`.

* `H`, `A`, `Ar`, `ι`, `M`, `Ω`, `St`: as in `secretV` (implicit)
* `N`, `[Fintype Ω]`, `up`, `q`: as in `secretV` (implicit)
* `hN`, `hS`, `hζ`, `hq`, `h`, `s`: as in `secretV_between`
* `m`: the memory for each value of the secret
* `μ`, `hμ`: how likely the person holds each value; no number is negative
* `w`, `hw`: a value that the person holds possible

The result is an inequality, in bits. -/
theorem bits_secretV_ge_known (hN : N.Ok) (hS : N.Sound) (hζ : 1 ≤ N.par.ζ)
    (hq : ∀ w m s, N.Moves s → ∀ a, 0 ≤ q w m s a) (h : H) (s : Sit ι St) (m : Ω → M)
    {μ : Ω → ℝ} (hμ : ∀ w, 0 ≤ μ w) {w : Ω} (hw : 0 < μ w) :
    levelI N.par.ζ (N.realV (up w) (q w) h s (m w)) + Real.logb 2 (μ w) ≤
      levelI N.par.ζ (N.secretV up q h s m μ) := by
  have hζ0 : 0 < N.par.ζ := zero_lt_one.trans_le hζ
  have hv : ∀ w, 0 < N.realV (up w) (q w) h s (m w) := fun w =>
    zero_lt_one.trans_le (realV_ge_one hN hS (hq w) h s (m w))
  have h1 : μ w ^ N.par.ζ * N.realV (up w) (q w) h s (m w) ≤ N.secretV up q h s m μ :=
    (Finset.single_le_sum (f := fun w => μ w ^ N.par.ζ * N.realV (up w) (q w) h s (m w))
      (fun w _ => mul_nonneg (Real.rpow_nonneg (hμ w) _) (hv w).le) (Finset.mem_univ w)).trans
      (secretV_ge hN hS hζ hq h s m hμ)
  have h2 := Real.logb_le_logb_of_le one_lt_two (mul_pos (Real.rpow_pos_of_pos hw _) (hv w)) h1
  rw [Real.logb_mul (Real.rpow_pos_of_pos hw _).ne' (hv w).ne',
    Real.logb_rpow_eq_mul_logb_of_pos hw] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (one_div_nonneg.2 hζ0.le)
  refine (le_of_eq ?_).trans h3
  rw [mul_add, ← mul_assoc, one_div_mul_cancel hζ0.ne', one_mul, add_comm]
  rfl

/-- **If the person has at least the number `v` for each value of the secret**, he or she has at
least `|Ω|^(1−ζ) v` without knowing it, where `|Ω|` is the number of values.

* `H`, `A`, `Ar`, `ι`, `M`, `Ω`, `St`: as in `secretV` (implicit)
* `N`, `[Fintype Ω]`, `up`, `q`: as in `secretV` (implicit)
* `hN`, `hS`, `hζ`, `hq`, `h`, `s`: as in `secretV_between`
* `m`: the memory for each value of the secret
* `μ`, `hμ`: how likely the person holds each value, a law
* `v`, `hv0`, `hv`: a number, not negative, and at most the number of the person for each value

The result is an inequality. -/
theorem secretV_ge_least (hN : N.Ok) (hS : N.Sound) (hζ : 1 ≤ N.par.ζ)
    (hq : ∀ w m s, N.Moves s → ∀ a, 0 ≤ q w m s a) (h : H) (s : Sit ι St) (m : Ω → M)
    {μ : Ω → ℝ} (hμ : IsLaw μ) {v : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ w, v ≤ N.realV (up w) (q w) h s (m w)) :
    (Fintype.card Ω : ℝ) ^ (1 - N.par.ζ) * v ≤ N.secretV up q h s m μ := by
  refine le_trans ?_ (secretV_ge (up := up) hN hS hζ hq h s m hμ.1)
  refine le_trans ?_ (Finset.sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left (hv w) (Real.rpow_nonneg (hμ.1 w) _))
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hv0
  have hn : (0 : ℝ) < Fintype.card Ω := by
    obtain ⟨w, _⟩ := exists_pos_of_law hμ
    have : Nonempty Ω := ⟨w⟩
    exact_mod_cast Fintype.card_pos
  have h1 := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ hζ fun w _ => hμ.1 w
  rw [hμ.2, Real.one_rpow, Finset.card_univ] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hn.le (1 - N.par.ζ))
  rwa [mul_one, ← mul_assoc, ← Real.rpow_add hn, show 1 - N.par.ζ + (N.par.ζ - 1) = 0 by ring,
    Real.rpow_zero, one_mul] at h2

/-- **If a promise holds for each value of the secret**, it holds without knowing the secret up to
`(1 − 1/ζ) H(μ)` bits.

* `H`, `A`, `Ar`, `ι`, `M`, `Ω`, `St`: as in `secretV` (implicit)
* `N`, `[Fintype Ω]`, `up`, `q`: as in `secretV` (implicit)
* `hN`, `hS`, `hζ`, `hq`, `h`, `s`: as in `secretV_between`
* `m`: the memory for each value of the secret
* `μ`, `hμ`: how likely the person holds each value, a law
* `b`, `hb`: the promise, in bits: a lower bound for the person's power for each value

The result is an inequality, in bits. -/
theorem bits_secretV_ge_least (hN : N.Ok) (hS : N.Sound) (hζ : 1 ≤ N.par.ζ)
    (hq : ∀ w m s, N.Moves s → ∀ a, 0 ≤ q w m s a) (h : H) (s : Sit ι St) (m : Ω → M)
    {μ : Ω → ℝ} (hμ : IsLaw μ) {b : ℝ}
    (hb : ∀ w, b ≤ levelI N.par.ζ (N.realV (up w) (q w) h s (m w))) :
    b - (1 - 1 / N.par.ζ) * GoalFree.bitsEntropy μ ≤ levelI N.par.ζ (N.secretV up q h s m μ) := by
  refine le_trans (sub_le_sub_right ?_ _) (bits_secretV_ge hN hS hζ hq h s m hμ)
  calc b = ∑ w, μ w * b := by rw [← Finset.sum_mul, hμ.2, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hb w) (hμ.1 w)

omit [Fintype Ω] in
/-- What a lottery takes from a person depends continuously on it.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the data (implicit)
* `hS`: its laws are laws of chances
* `d`: the default plan
* `h`: the person
* `s`, `hs`: a situation in which the robot moves

The result is that the cost is continuous. -/
theorem personLoss_cont (hS : N.Sound) (d : Sit ι St → Ar) (h : H) {s : Sit ι St}
    (hs : N.Moves s) : Continuous (N.personLoss d h s) := by
  refine continuous_const.max (continuous_const.sub (Continuous.div_const ?_ _))
  match s, hs with
  | [], hs => exact absurd hs.2 (by simp [atEdge])
  | ix :: up, hs =>
    refine continuous_const.add (continuous_finsetSum _ fun y _ => Continuous.mul
      (continuous_const.mul ((Real.continuous_rpow_const hS.zeta.le).comp ?_)) continuous_const)
    exact continuous_finsetSum _ fun a _ => (continuous_apply a).mul continuous_const

end OpenHier

/-! ### A fleet that keeps its accounts for each value of the secret -/

namespace Team

open OpenHier

variable {H A Rb Act B Γ Θ ι J Ω : Type} {St : ι → Type} {T : Team H A Rb Act B Γ Θ ι St}

variable [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] {d : Sit ι St → Rb → Act}
  {u : Rb → J → ℝ} {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ}

/-- What the robots promise together to one person, if he or she knows all that they know.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the types of the team, as in `Team`; `J` are
  the names of the accounts (implicit)
* `T`: the team (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `[DecidableEq Act]`: equality of a robot's actions is decided
* `d`: the default plan of the team (implicit)
* `u`: what one unit of each account of each robot is worth (implicit)
* `y`: what each robot pays for its lottery in each account (implicit)
* `f`: the behaviour: for what all accounts hold and each situation, a lottery and a payment of each
  robot (implicit)
* `hf`: each robot can afford what it does
* `hT`: the laws of the team
* `hS`: its chances are probabilities, and the signs of the metric
* `hd`: the plan is on the menu
* `hu`: no unit has a negative worth
* `h`: the person (implicit)
* `j`, `hy`: the account for this person; in it each robot pays at least its charge
* `s`: the situation
* `m`: what the accounts hold
* `a`, `ha`, `hm`: a number, at most 1, that is at least what all robots together may still take

The result is an inequality. -/
theorem Affords.person_ge {f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}
    (hf : T.Affords u y f) (hT : T.Ok) (hS : T.hier.Sound)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (hu : ∀ i j, 0 ≤ u i j) {h : H} {j : J}
    (hy : ∀ s, T.hier.Moves s → ∀ i, ∀ r ∈ lawsOn (T.menu s i).toList,
      lotCharge (T.menu s) (T.hier.personLoss d h s) (d s) i r ≤ y j s i r)
    (s : Sit ι St) {m : Rb → J → ℕ} {a : ℝ} (ha : a ≤ 1) (hm : ∑ i, u i j * m i j ≤ a) :
    (1 - a) * T.hier.V (keepTo d) h s ≤ T.hier.realV (spent f) (lots f) h s m := by
  have h1 : T.hier.KeepsLot (spent f) (lots f) (fun m' => ∀ i j, m' i j ≤ m i j)
      (T.hier.personLoss d h) fun m' => ∑ i, u i j * m' i j :=
    hf.keeps hT hu (fun s hs _ hq => cost_le_sum hT hs (hd s hs) (personLoss_cont hS d h hs)
      (personLoss_plan hT.hier hS hd h hs).le (hy s hs) hq) m
  have h2 := h1.person_ge hT.hier hS hd (fun m' hm' =>
    ((sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hm' i j))
      (hu i j)).trans hm).trans ha) s m fun _ _ => le_rfl
  have h3 : 0 < T.hier.V (keepTo d) h s :=
    zero_lt_one.trans_le (one_le_V hT.hier hS (keepTo_laws hd) h s)
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hm 1) h3.le).trans h2

variable [Fintype Ω] {f : Ω → (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}

/-- **What the robots promise together to a person who does not know their secret.** For each value
of the secret they keep their accounts. Then the person has at least `|Ω|^(1−ζ) (1 − a)` times the
number `V` under the plan, where `a` is what the accounts hold at most, and `|Ω|` is the number of
values of the secret.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `Ω`, `St`: the types of the team, as in `Team`;
  `J` are the names of the accounts, and `Ω` the values of the secret (implicit)
* `T`: the team (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `[DecidableEq Act]`: equality of a robot's actions is decided
* `[Fintype Ω]`: the secret has finitely many values
* `d`, `u`, `y`, `hT`, `hS`, `hd`, `hu`, `h`, `j`, `hy`, `s`: as in `Affords.person_ge`
* `f`, `hf`: the behaviour for each value of the secret; each robot can afford what it does
* `hζ`: the exponent of the chances is at least 1
* `m`, `a`, `ha`, `hm`: what the accounts hold for each value of the secret, and a number, at most
  1, that is at least what all robots together may still take, whatever the value is
* `μ`, `hμ`: how likely the person holds each value, a law

The result is an inequality. -/
theorem Affords.secret_ge (hf : ∀ w, T.Affords u y (f w)) (hT : T.Ok) (hS : T.hier.Sound)
    (hζ : 1 ≤ T.hier.par.ζ) (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s)
    (hu : ∀ i j, 0 ≤ u i j) {h : H} {j : J}
    (hy : ∀ s, T.hier.Moves s → ∀ i, ∀ r ∈ lawsOn (T.menu s i).toList,
      lotCharge (T.menu s) (T.hier.personLoss d h s) (d s) i r ≤ y j s i r)
    (s : Sit ι St) {m : Ω → Rb → J → ℕ} {a : ℝ} (ha : a ≤ 1)
    (hm : ∀ w, ∑ i, u i j * m w i j ≤ a) {μ : Ω → ℝ} (hμ : IsLaw μ) :
    (Fintype.card Ω : ℝ) ^ (1 - T.hier.par.ζ) * ((1 - a) * T.hier.V (keepTo d) h s) ≤
      T.hier.secretV (fun w => spent (f w)) (fun w => lots (f w)) h s m μ :=
  secretV_ge_least hT.hier hS hζ
    (fun w m _ hs => (hT.laws hs fun i => (hf w m _ hs i).1).1) h s m hμ
    (mul_nonneg (sub_nonneg.2 ha) (zero_le_one.trans (one_le_V hT.hier hS (keepTo_laws hd) h s)))
    fun w => (hf w).person_ge hT hS hd hu hy s ha (hm w)

/-- **The same in bits**: without knowing the secret the person's power is at most
`log₂(1/(1 − a))/ζ + (1 − 1/ζ) H(μ)` bits lower than under the plan, where `H(μ)` is the entropy of
the secret.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `Ω`, `St`, `T`, `[Fintype Rb]`,
  `[DecidableEq Rb]`, `[DecidableEq Act]`, `[Fintype Ω]`: as in `Affords.secret_ge`
* `d`, `u`, `y`, `f`, `hf`, `hT`, `hS`, `hζ`, `hd`, `hu`, `h`, `j`, `hy`, `s`, `m`, `hm`, `μ`, `hμ`:
  as in `Affords.secret_ge`
* `a`, `ha`: what the accounts hold at most, less than 1

The result is an inequality, in bits. -/
theorem Affords.secret_bits_ge (hf : ∀ w, T.Affords u y (f w)) (hT : T.Ok) (hS : T.hier.Sound)
    (hζ : 1 ≤ T.hier.par.ζ) (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s)
    (hu : ∀ i j, 0 ≤ u i j) {h : H} {j : J}
    (hy : ∀ s, T.hier.Moves s → ∀ i, ∀ r ∈ lawsOn (T.menu s i).toList,
      lotCharge (T.menu s) (T.hier.personLoss d h s) (d s) i r ≤ y j s i r)
    (s : Sit ι St) {m : Ω → Rb → J → ℕ} {a : ℝ} (ha : a < 1)
    (hm : ∀ w, ∑ i, u i j * m w i j ≤ a) {μ : Ω → ℝ} (hμ : IsLaw μ) :
    levelI T.hier.par.ζ (T.hier.V (keepTo d) h s) - Rough.bitsLost a / T.hier.par.ζ -
        (1 - 1 / T.hier.par.ζ) * GoalFree.bitsEntropy μ ≤
      levelI T.hier.par.ζ
        (T.hier.secretV (fun w => spent (f w)) (fun w => lots (f w)) h s m μ) := by
  have h1 : 0 < T.hier.V (keepTo d) h s :=
    zero_lt_one.trans_le (one_le_V hT.hier hS (keepTo_laws hd) h s)
  have ha' : 0 < 1 - a := sub_pos.2 ha
  refine bits_secretV_ge_least hT.hier hS hζ
    (fun w m _ hs => (hT.laws hs fun i => (hf w m _ hs i).1).1) h s m hμ fun w => ?_
  have h2 := Real.logb_le_logb_of_le one_lt_two (mul_pos ha' h1)
    ((hf w).person_ge hT hS hd hu hy s ha.le (hm w))
  rw [Real.logb_mul ha'.ne' h1.ne'] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (one_div_nonneg.2 hS.zeta.le)
  unfold levelI Rough.bitsLost
  refine (le_of_eq ?_).trans h3
  ring

/-- **The same for the power of all people**, each of whom may know something else about the secret.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `Ω`, `St`, `T`, `[Fintype Rb]`,
  `[DecidableEq Rb]`, `[DecidableEq Act]`, `[Fintype Ω]`: as in `Affords.secret_ge`
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `d`, `u`, `y`, `f`, `hf`, `hT`, `hS`, `hζ`, `hd`, `hu`, `s`, `m`: as in `Affords.secret_ge`
* `hξ`: the exponent for inequality between persons is positive
* `acc`, `hy`: the account for each person; in it each robot pays at least its charge
* `a`, `ha`, `hm`: what the accounts of each person hold at most, less than 1
* `μ`, `hμ`: how likely each person holds each value of the secret, a law for each
* `E`, `hE`: a bound for the entropy of each of these laws

The result is an inequality, in bits. -/
theorem Affords.secretP_ge [Fintype H] [Nonempty H] (hf : ∀ w, T.Affords u y (f w)) (hT : T.Ok)
    (hS : T.hier.Sound) (hζ : 1 ≤ T.hier.par.ζ) (hξ : 0 < T.hier.par.ξ)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s)
    (hu : ∀ i j, 0 ≤ u i j) {acc : H → J}
    (hy : ∀ h s, T.hier.Moves s → ∀ i, ∀ r ∈ lawsOn (T.menu s i).toList,
      lotCharge (T.menu s) (T.hier.personLoss d h s) (d s) i r ≤ y (acc h) s i r)
    (s : Sit ι St) {m : Ω → Rb → J → ℕ} {a : ℝ} (ha : a < 1)
    (hm : ∀ h w, ∑ i, u i (acc h) * m w i (acc h) ≤ a) {μ : H → Ω → ℝ} (hμ : ∀ h, IsLaw (μ h))
    {E : ℝ} (hE : ∀ h, GoalFree.bitsEntropy (μ h) ≤ E) :
    T.hier.P (keepTo d) s - Rough.bitsLost a / T.hier.par.ζ - (1 - 1 / T.hier.par.ζ) * E ≤
      T.hier.secretP (fun w => spent (f w)) (fun w => lots (f w)) s m μ := by
  have h0 : 0 ≤ 1 - 1 / T.hier.par.ζ :=
    sub_nonneg.2 ((div_le_one (zero_lt_one.trans_le hζ)).2 hζ)
  have h1 : ∀ h, -(Rough.bitsLost a / T.hier.par.ζ + (1 - 1 / T.hier.par.ζ) * E) +
      levelI T.hier.par.ζ (T.hier.V (keepTo d) h s) ≤ levelI T.hier.par.ζ
        (T.hier.secretV (fun w => spent (f w)) (fun w => lots (f w)) h s m (μ h)) := fun h => by
    have h2 := Affords.secret_bits_ge hf hT hS hζ hd hu (hy h) s ha (hm h) (hμ h)
    have h3 := mul_le_mul_of_nonneg_left (hE h) h0
    linarith
  have h4 := Rough.levelP_le_of_le hξ hS.humans h1
  rw [Rough.levelP_add hξ.ne' hS.humans] at h4
  rw [P_eq, secretP]
  linarith

end Team

/-! ### An example: one door for each value of the secret -/

namespace SecretDoors

open OpenHier

open Pile (One)

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- **A robot opens one door, and nobody knows which.** There is a door for each value of the
secret. The state `none` is the start, the state `some w` is behind the door `w`. The person can aim
at going through any door, and gets there if the robot opens it.

* `Ω`: the values of the secret, which are also the names of the doors (implicit)
* `[Fintype Ω]`, `[DecidableEq Ω]`: there are finitely many, and it is decided if two are equal
* `ζ`: the exponent of the chances
* `vol`: how much is behind each door, as a volume

The result is a hierarchy. -/
noncomputable def doors (ζ : ℝ) (vol : Ω → ℝ) : OpenHier Unit Unit Ω Unit (One (Option Ω)) where
  base :=
    { model := fun _ =>
        { terminal := fun x => x.isSome
          stateW := fun x => x.elim 1 vol
          actW := fun _ _ => 1
          ways := fun _ _ => univ.map ⟨fun w => (none, some w), fun _ _ h => by simpa using h⟩
          aimLaw := fun _ _ _ => 0
          moveLaw := fun _ => 0
          robotMenu := fun _ => univ
          moveLawOf := fun _ a => Meas.pure ((1 : ℝ), some a)
          rank := fun x => x.elim 1 fun _ => 0 }
      humans := fun _ => 1
      root := ()
      parent := fun _ => ()
      depth := fun _ => 0
      enter := fun _ _ => none
      exit := fun _ x => Meas.pure x
      rank := fun s => match s with
        | [] => 0
        | ix :: up => (Option.elim ix.2 1 fun _ => 0) +
            (up.map fun ix => (Option.elim ix.2 1 fun _ => 0) + 1).sum }
  aimOf _ _ _ y a := if y.2 = some a then Meas.pure 1 else 0
  par := ⟨ζ, 1, 1, 1, 1, 0, 1⟩
  edgeV _ _ := 1
  edgeVL _ := 1

/-- The situation at the start.

* `Ω`: the values of the secret (implicit)

The result is a situation. -/
def start : Sit Unit (One (Option Ω)) := [⟨(), none⟩]

/-- The robot with the secret `w` opens the door `w`.

* `Ω`: the values of the secret (implicit)
* `[DecidableEq Ω]`: it is decided if two values are equal

The result is its behaviour for each value of the secret; there is nothing in its memory. -/
def opens (w : Ω) (_ : Unit) (_ : Sit Unit (One (Option Ω))) (a : Ω) : ℝ := if a = w then 1 else 0

/-- Nothing is ever put into the memory.

* `Ω`: the values of the secret (implicit)

The result is how the memory changes: not at all. -/
def nothing (_ : Ω) (_ : Unit) (_ : Sit Unit (One (Option Ω))) : Unit := ()

variable {ζ : ℝ} {vol : Ω → ℝ}

/-- Behind a door the model is left.

* `Ω`, `[Fintype Ω]`, `[DecidableEq Ω]`, `ζ`, `vol`: as in `doors`
* `w`, `j`, `up`: the door, and the states of the chain above, at least one

The result is an equation. -/
theorem hand_over (w : Ω) (j : Σ i, One (Option Ω) i) (up : Sit Unit (One (Option Ω))) :
    (doors ζ vol).base.hand ((⟨(), some w⟩ : Σ i, One (Option Ω) i) :: j :: up) =
      some (Meas.pure ((⟨(), some w⟩ : Σ i, One (Option Ω) i) :: up)) := by
  simp [hand, exitStep, doors, Meas.map, Meas.pure]

/-- At the start nothing is handed over.

* `Ω`, `[Fintype Ω]`, `[DecidableEq Ω]`, `ζ`, `vol`: as in `doors`
* `up`: the chain above

The result is an equation. -/
theorem hand_none (up : Sit Unit (One (Option Ω))) :
    (doors ζ vol).base.hand ((⟨(), none⟩ : Σ i, One (Option Ω) i) :: up) = none := by
  cases up <;> simp [hand, enterStep, doors]

/-- Behind a door, with no chain above, nothing is handed over.

* `Ω`, `[Fintype Ω]`, `[DecidableEq Ω]`, `ζ`, `vol`: as in `doors`
* `w`: the door

The result is an equation. -/
theorem hand_last (w : Ω) :
    (doors ζ vol).base.hand [(⟨(), some w⟩ : Σ i, One (Option Ω) i)] = none := by
  simp [hand, exitStep, doors]

/-- The robot moves at the start.

* `Ω`, `[Fintype Ω]`, `[DecidableEq Ω]`, `ζ`, `vol`: as in `doors`
* `up`: the chain above

The result says that the robot moves there. -/
theorem moves (up : Sit Unit (One (Option Ω))) :
    (doors ζ vol).Moves ((⟨(), none⟩ : Σ i, One (Option Ω) i) :: up) :=
  ⟨hand_none up, by simp [atEdge, doors]⟩

/-- The robot moves nowhere else.

* `Ω`, `[Fintype Ω]`, `[DecidableEq Ω]`, `ζ`, `vol`: as in `doors`
* `s`, `h`: a situation in which the robot moves

The result is what such a situation looks like. -/
theorem of_moves {s : Sit Unit (One (Option Ω))} (h : (doors ζ vol).Moves s) :
    ∃ up, s = (⟨(), none⟩ : Σ i, One (Option Ω) i) :: up := by
  match s with
  | [] => exact absurd h.2 (by simp [atEdge])
  | ⟨_, some w⟩ :: up => exact absurd h.2 (by simp [atEdge, doors])
  | ⟨_, none⟩ :: up => exact ⟨up, rfl⟩

/-- The hierarchy is lawful.

* `Ω`, `[Fintype Ω]`, `[DecidableEq Ω]`, `ζ`, `vol`: as in `doors`
* `[Nonempty Ω]`: there is a door

The result says that the example is well formed. -/
theorem doors_ok [Nonempty Ω] : (doors ζ vol).Ok where
  hand s μ hμ s' hs' := by
    match s with
    | [] => exact absurd hμ (by simp [hand])
    | ⟨_, some w⟩ :: [] => exact absurd ((hand_last w).symm.trans hμ) (by simp)
    | ⟨_, none⟩ :: up => exact absurd ((hand_none up).symm.trans hμ) (by simp)
    | ⟨_, some w⟩ :: j :: up =>
      obtain rfl := Option.some.inj ((hand_over w j up).symm.trans hμ)
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hs')
      simp only [doors, List.map_cons, List.sum_cons, Option.elim_some]
      omega
  way i x up hh ht _ y hy := by
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hy
    match x with
    | none => simp [doors]; rfl
    | some w' => exact absurd ht (by simp [doors])
  act i x up hh ht a _ m hm := by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    match x with
    | none => simp [doors]
    | some w' => exact absurd ht (by simp [doors])
  menu s hs he := by
    obtain ⟨up, rfl⟩ := of_moves ⟨hs, he⟩
    exact Finset.univ_nonempty

/-- Its laws are laws of chances.

* `Ω`, `[Fintype Ω]`, `[DecidableEq Ω]`, `ζ`, `vol`: as in `doors`
* `hζ`: the exponent is positive
* `hv`: no volume is negative

The result says that the example is well formed. -/
theorem doors_sound (hζ : 0 < ζ) (hv : ∀ w, 0 ≤ vol w) : (doors ζ vol).Sound where
  stateW _ x := by
    match x with
    | none => exact zero_le_one
    | some w => exact hv w
  actW _ _ _ := zero_le_one
  unit := zero_le_one
  zeta := hζ
  humans _ := zero_lt_one
  aim _ _ _ y a := by
    show Meas.NonNeg (if y.2 = some a then Meas.pure (1 : ℝ) else 0)
    split_ifs
    · exact (Meas.isProb_pure _).1
    · exact fun _ => le_rfl
  move _ _ _ _ _ := Meas.isProb_pure _
  dur _ _ _ _ _ m hm := by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    exact zero_le_one
  handed s μ hμ := by
    match s with
    | [] => exact absurd hμ (by simp [hand])
    | ⟨_, some w⟩ :: [] => exact absurd ((hand_last w).symm.trans hμ) (by simp)
    | ⟨_, none⟩ :: up => exact absurd ((hand_none up).symm.trans hμ) (by simp)
    | ⟨_, some w⟩ :: j :: up =>
      obtain rfl := Option.some.inj ((hand_over w j up).symm.trans hμ)
      exact Meas.isProb_pure _
  rate := zero_lt_one
  one_le_edge _ _ := le_rfl
  edge_pos _ := zero_lt_one

/-- The chance to get through a door is the chance that the robot opens it.

* `Ω`, `[Fintype Ω]`, `[DecidableEq Ω]`, `ζ`, `vol`: as in `doors`
* `p`: the lottery of the robot
* `x`: the state
* `w`: the door

The result is an equation. -/
theorem wayChance_eq (p : Ω → ℝ) (x : Option Ω) (w : Ω) :
    (doors ζ vol).wayChance p () ⟨(), x⟩ (none, some w) = p w := by
  have h1 : ∀ a : Ω, Meas.expect (if (some w : Option Ω) = some a then (Meas.pure 1 : Meas ℝ ℝ)
      else 0) (expFactor 0) = if a = w then (1 : ℝ) else 0 := fun a => by
    by_cases ha : a = w
    · subst ha; simp [expFactor, Meas.expect_pure]
    · rw [ite_eq_right fun h => ha (Option.some.inj h).symm, ite_eq_right ha]
      simp [Meas.expect]
  show ∑ a, p a * Meas.expect (if (some w : Option Ω) = some a then (Meas.pure 1 : Meas ℝ ℝ)
      else 0) (expFactor 0) = p w
  simp only [h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Behind a door the number with a secret is the weight of all values to the power `ζ`.

* `Ω`, `[Fintype Ω]`, `[DecidableEq Ω]`, `ζ`, `vol`: as in `doors`
* `w`: the door
* `m`, `ν`: the memories, and the weights of the values of the secret

The result is an equation. -/
theorem secretV_done (w : Ω) (m : Ω → Unit) (ν : Ω → ℝ) :
    (doors ζ vol).secretV nothing opens () [⟨(), some w⟩] m ν = (∑ w, ν w) ^ ζ := by
  rw [secretV_edge (hand_last w) (by simp [atEdge, doors])]
  exact mul_one _

/-- **The number of a person who does not know which door opens**: 1 plus the sum over all doors of
the volume to the power `1 − ζ` times the chance of the door to the power `ζ`. For weights that do
not sum to 1 the 1 is their sum to the power `ζ`.

* `Ω`, `[Fintype Ω]`, `[DecidableEq Ω]`, `ζ`, `vol`: as in `doors`
* `[Nonempty Ω]`: there is a door
* `m`, `ν`: the memories, and the weights of the values of the secret

The result is an equation. -/
theorem secretV_start [Nonempty Ω] (m : Ω → Unit) (ν : Ω → ℝ) :
    (doors ζ vol).secretV nothing opens () start m ν =
      (∑ w, ν w) ^ ζ + ∑ w, vol w ^ (1 - ζ) * ν w ^ ζ := by
  rw [start, secretV_move doors_ok (moves [])]
  show (∑ w, ν w) ^ ζ + ∑ y ∈ univ.map _, _ = _
  rw [Finset.sum_map]
  refine congrArg _ (Finset.sum_congr rfl fun w _ => ?_)
  have h1 : ∀ w', (doors ζ vol).wayChance (opens w' (m w') [⟨(), none⟩]) () ⟨(), none⟩
      (none, some w) = if w = w' then 1 else 0 := fun w' => wayChance_eq _ _ w
  show (1 * vol w / 1) ^ (1 - ζ) * (doors ζ vol).secretV nothing opens () [⟨(), some w⟩] _
    (fun w' => ν w' * (doors ζ vol).wayChance (opens w' (m w') [⟨(), none⟩]) () ⟨(), none⟩
      (none, some w)) = _
  rw [secretV_done]
  simp only [h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, one_mul,
    div_one]

/-- The chances of the robot with a secret are not negative.

* `Ω`, `[Fintype Ω]`, `[DecidableEq Ω]`, `ζ`, `vol`: as in `doors`

The result is an inequality for each value of the secret, each content of the memory, each
situation and each door. -/
theorem opens_nonneg : ∀ (w : Ω) (m : Unit) (s : Sit Unit (One (Option Ω))),
    (doors ζ vol).Moves s → ∀ a, 0 ≤ opens w m s a := fun w _ _ _ a => by
  unfold opens; split_ifs <;> norm_num

/-- **The number of a person who knows which door opens.**

* `Ω`, `[Fintype Ω]`, `[DecidableEq Ω]`, `ζ`, `vol`: as in `doors`
* `[Nonempty Ω]`: there is a door
* `hζ`: the exponent is at least 1
* `hv`: no volume is negative
* `w`, `m`: the door, and the content of the memory

The result is an equation. -/
theorem realV_start [Nonempty Ω] (hζ : 1 ≤ ζ) (hv : ∀ w, 0 ≤ vol w) (w : Ω) (m : Unit) :
    (doors ζ vol).realV (nothing w) (opens w) () start m = 1 + vol w ^ (1 - ζ) := by
  have hζ0 : ζ ≠ 0 := (zero_lt_one.trans_le hζ).ne'
  have h1 := secretV_known (up := nothing) doors_ok (doors_sound (zero_lt_one.trans_le hζ) hv)
    hζ opens_nonneg () w start fun _ => m
  have h2 : ∑ w', vol w' ^ (1 - ζ) * (Pi.single w 1 : Ω → ℝ) w' ^ ζ = vol w ^ (1 - ζ) := by
    rw [Finset.sum_eq_single w (fun w' _ hw' => by
      rw [Pi.single_eq_of_ne hw', Real.zero_rpow hζ0, mul_zero])
      fun h => absurd (Finset.mem_univ w) h]
    simp
  rw [← h1, secretV_start, h2]
  simp

/-- **The entropy of the secret is needed**: for every law `μ` of the secret and every `ζ > 1` there
are volumes for which the person loses `(1 − 1/ζ) H(μ)` bits, up to any small `ε`, compared with the
mean of the powers if he or she knew the secret.

* `Ω`, `[Fintype Ω]`, `[DecidableEq Ω]`, `ζ`: as in `doors`
* `hζ`: the exponent is greater than 1
* `μ`, `hμ`: how likely each value of the secret is, a law
* `ε`, `hε`: a positive number of bits

The result is that there are such volumes. -/
theorem entropy_is_needed (hζ : 1 < ζ) {μ : Ω → ℝ} (hμ : IsLaw μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ levelI ζ ((doors ζ fun w => c * μ w).secretV nothing opens () start
        (fun _ => ()) μ) ≤
      ∑ w, μ w * levelI ζ ((doors ζ fun w => c * μ w).realV (nothing w) (opens w) () start ()) -
        (1 - 1 / ζ) * GoalFree.bitsEntropy μ + ε := by
  have hζ0 : 0 < ζ := zero_lt_one.trans hζ
  have h1ζ : 1 - ζ ≠ 0 := (sub_neg.2 hζ).ne
  obtain ⟨w₀, hw₀⟩ := exists_pos_of_law hμ
  have : Nonempty Ω := ⟨w₀⟩
  -- `n` is how much each door counts
  have ht : 1 < (2 : ℝ) ^ (ζ * ε) := Real.one_lt_rpow one_lt_two (mul_pos hζ0 hε)
  obtain ⟨n, hn0, hn⟩ : ∃ n : ℝ, 0 < n ∧ 1 + n = n * 2 ^ (ζ * ε) := by
    have h2 : 0 < (2 : ℝ) ^ (ζ * ε) - 1 := sub_pos.2 ht
    refine ⟨((2 : ℝ) ^ (ζ * ε) - 1)⁻¹, inv_pos.2 h2, ?_⟩
    field_simp
    ring
  have hc0 : 0 < n ^ (1 / (1 - ζ)) := Real.rpow_pos_of_pos hn0 _
  have hv : ∀ w, 0 ≤ n ^ (1 / (1 - ζ)) * μ w := fun w => mul_nonneg hc0.le (hμ.1 w)
  have hvol : ∀ w, (n ^ (1 / (1 - ζ)) * μ w) ^ (1 - ζ) = n * μ w ^ (1 - ζ) := fun w => by
    rw [Real.mul_rpow hc0.le (hμ.1 w), ← Real.rpow_mul hn0.le, one_div_mul_cancel h1ζ,
      Real.rpow_one]
  refine ⟨n ^ (1 / (1 - ζ)), hc0, ?_⟩
  -- the person who does not know the secret
  have h3 : (doors ζ fun w => n ^ (1 / (1 - ζ)) * μ w).secretV nothing opens () start
      (fun _ => ()) μ = n * 2 ^ (ζ * ε) := by
    rw [secretV_start, hμ.2, Real.one_rpow, ← hn]
    refine congrArg _ ?_
    calc ∑ w, (n ^ (1 / (1 - ζ)) * μ w) ^ (1 - ζ) * μ w ^ ζ = ∑ w, n * μ w := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [hvol]
          rcases (hμ.1 w).eq_or_lt with h0 | h0
          · rw [← h0, Real.zero_rpow hζ0.ne', mul_zero, mul_zero]
          · rw [mul_assoc, ← Real.rpow_add h0, show 1 - ζ + ζ = 1 by ring, Real.rpow_one]
      _ = n := by rw [← Finset.mul_sum, hμ.2, mul_one]
  have h4 : levelI ζ ((doors ζ fun w => n ^ (1 / (1 - ζ)) * μ w).secretV nothing opens () start
      (fun _ => ()) μ) = 1 / ζ * Real.logb 2 n + ε := by
    rw [h3, levelI, Real.logb_mul hn0.ne' (zero_lt_one.trans ht).ne',
      Real.logb_rpow two_pos one_lt_two.ne', mul_add, ← mul_assoc, one_div_mul_cancel hζ0.ne',
      one_mul]
  -- the person who knows it
  have h5 : ∀ w, μ w * (1 / ζ * (Real.logb 2 n + (1 - ζ) * Real.logb 2 (μ w))) ≤
      μ w * levelI ζ ((doors ζ fun w => n ^ (1 / (1 - ζ)) * μ w).realV (nothing w) (opens w) ()
        start ()) := fun w => by
    rcases (hμ.1 w).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.2 hζ0.le)) h0.le
      have h6 : 0 < μ w ^ (1 - ζ) := Real.rpow_pos_of_pos h0 _
      rw [realV_start hζ.le hv, hvol, ← Real.logb_rpow_eq_mul_logb_of_pos h0,
        ← Real.logb_mul hn0.ne' h6.ne']
      exact Real.logb_le_logb_of_le one_lt_two (mul_pos hn0 h6) (le_add_of_nonneg_left zero_le_one)
  have h7 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => h5 w
  have h8 : ∑ w, μ w * (1 / ζ * (Real.logb 2 n + (1 - ζ) * Real.logb 2 (μ w))) =
      1 / ζ * Real.logb 2 n + (1 - 1 / ζ) * GoalFree.bitsEntropy μ := by
    have h9 : ∀ w, μ w * (1 / ζ * (Real.logb 2 n + (1 - ζ) * Real.logb 2 (μ w))) =
        μ w * (1 / ζ * Real.logb 2 n) + (1 / ζ * (1 - ζ)) * (μ w * Real.logb 2 (μ w)) :=
      fun w => by ring
    rw [Finset.sum_congr rfl fun w _ => h9 w, Finset.sum_add_distrib, ← Finset.sum_mul, hμ.2,
      ← Finset.mul_sum, GoalFree.bitsEntropy]
    field_simp
    ring
  rw [h4]
  linarith

/-- Behind a door a person has the number 1, whatever the chain above is.

* `Ω`, `[Fintype Ω]`, `[DecidableEq Ω]`, `ζ`, `vol`: as in `doors`
* `[Nonempty Ω]`: there is a door
* `p`: the behaviour of the robot
* `w`: the door
* `up`: the chain above

The result is an equation. -/
theorem V_done [Nonempty Ω] (p : Sit Unit (One (Option Ω)) → Ω → ℝ) (w : Ω) :
    ∀ up : Sit Unit (One (Option Ω)),
      (doors ζ vol).V p () ((⟨(), some w⟩ : Σ i, One (Option Ω) i) :: up) = 1
  | [] => V_edge p () (hand_last w) (by simp [atEdge, doors])
  | j :: up => by
    rw [V_hand doors_ok p () (hand_over w j up), Meas.expect_pure]
    exact V_done p w up

/-- One step of the person's number.

* `Ω`, `[Fintype Ω]`, `[DecidableEq Ω]`, `ζ`, `vol`: as in `doors`
* `p`: the lottery of the robot
* `up`: the chain above
* `v`, `hv`: the later number; it is 1 behind each door

The result is an equation. -/
theorem personStep_eq (p : Ω → ℝ) (up : Sit Unit (One (Option Ω)))
    {v : Sit Unit (One (Option Ω)) → ℝ}
    (hv : ∀ w, v ((⟨(), some w⟩ : Σ i, One (Option Ω) i) :: up) = 1) :
    (doors ζ vol).personStep () p ((⟨(), none⟩ : Σ i, One (Option Ω) i) :: up) v =
      1 + ∑ w, vol w ^ (1 - ζ) * p w ^ ζ := by
  show 1 + ∑ y ∈ univ.map _, _ = _
  rw [Finset.sum_map]
  refine congrArg _ (Finset.sum_congr rfl fun w _ => ?_)
  show (1 * vol w / 1) ^ (1 - ζ) * ((doors ζ vol).wayChance p () ⟨(), none⟩ (none, some w)) ^ ζ *
    v ((⟨(), some w⟩ : Σ i, One (Option Ω) i) :: up) = _
  rw [wayChance_eq, hv, mul_one, one_mul, div_one]

/-- **The accounts do not see what the secret costs.** All doors have the same volume, and the plan
is that always the door `w₀` opens. For each value of the secret the person has exactly what the
plan gives, so that the robot can keep an account in which there is nothing at all. But if all
values are equally likely, the person loses `(1 − 1/ζ) log₂ |Ω|` bits, up to any small `ε`, by not
knowing which door opens.

* `Ω`, `[Fintype Ω]`, `[DecidableEq Ω]`, `ζ`: as in `doors`
* `hζ`: the exponent is greater than 1
* `w₀`: the door of the plan
* `ε`, `hε`: a positive number of bits

The result is that there is a volume for which the three claims hold. -/
theorem accounts_do_not_see_it (hζ : 1 < ζ) (w₀ : Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      (∀ w, (doors ζ fun _ : Ω => c).KeepsLot (nothing w) (opens w) (fun _ => True)
        ((doors ζ fun _ : Ω => c).personLoss (fun _ => w₀) ()) fun _ => 0) ∧
      levelI ζ ((doors ζ fun _ : Ω => c).secretV nothing opens () start (fun _ => ())
          fun _ => 1 / (Fintype.card Ω : ℝ)) ≤
        levelI ζ ((doors ζ fun _ : Ω => c).V (keepTo fun _ => w₀) () start) -
          (1 - 1 / ζ) * Real.logb 2 (Fintype.card Ω) + ε := by
  have : Nonempty Ω := ⟨w₀⟩
  have hζ0 : 0 < ζ := zero_lt_one.trans hζ
  have hk : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hμ : IsLaw fun _ : Ω => 1 / (Fintype.card Ω : ℝ) :=
    ⟨fun _ => (one_div_pos.2 hk).le, by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hk.ne']⟩
  obtain ⟨c, hc, h1⟩ := entropy_is_needed hζ hμ hε
  have hc' : 0 < c * (1 / (Fintype.card Ω : ℝ)) := mul_pos hc (one_div_pos.2 hk)
  refine ⟨c * (1 / (Fintype.card Ω : ℝ)), hc', fun w => ?_, ?_⟩
  · have hplan : ∀ w' : Ω, opens w' () = keepTo fun _ : Sit Unit (One (Option Ω)) => w' :=
      fun w' => funext fun s => funext fun a => by unfold opens keepTo; congr
    have h2 : ∀ (w' : Ω) (up : Sit Unit (One (Option Ω))),
        (doors ζ fun _ : Ω => c * (1 / (Fintype.card Ω : ℝ))).personStep ()
          (opens w' () ((⟨(), none⟩ : Σ i, One (Option Ω) i) :: up))
          ((⟨(), none⟩ : Σ i, One (Option Ω) i) :: up)
          ((doors ζ fun _ : Ω => c * (1 / (Fintype.card Ω : ℝ))).V (keepTo fun _ => w₀) ()) =
        1 + (c * (1 / (Fintype.card Ω : ℝ))) ^ (1 - ζ) := fun w' up => by
      rw [personStep_eq _ _ fun w => V_done _ w up]
      simp [opens, Real.zero_rpow hζ0.ne', ite_pow]
    have h3 : ∀ up : Sit Unit (One (Option Ω)),
        (doors ζ fun _ : Ω => c * (1 / (Fintype.card Ω : ℝ))).V (keepTo fun _ => w₀) ()
          ((⟨(), none⟩ : Σ i, One (Option Ω) i) :: up) =
        1 + (c * (1 / (Fintype.card Ω : ℝ))) ^ (1 - ζ) := fun up => by
      rw [V_personStep doors_ok _ _ (moves up), ← hplan w₀]
      have := h2 w₀ up
      rwa [← hplan w₀] at this
    refine ⟨fun m s _ hs => ?_, fun _ _ _ _ => trivial, fun _ _ => le_rfl, fun m s _ hs => ?_⟩
    · rw [show opens w m s = keepTo (fun _ => w) s from congrFun (hplan w) s]
      exact keepTo_laws (fun s hs => by
        obtain ⟨up, rfl⟩ := of_moves hs
        exact Finset.mem_univ w) s hs
    · obtain ⟨up, rfl⟩ := of_moves hs
      have h4 : 0 < 1 + (c * (1 / (Fintype.card Ω : ℝ))) ^ (1 - ζ) :=
        add_pos zero_lt_one (Real.rpow_pos_of_pos hc' _)
      rw [add_zero, personLoss, h3, show opens w m = opens w () from rfl, h2, div_self h4.ne',
        sub_self, max_self]
  · have h5 : ∀ w, (doors ζ fun _ : Ω => c * (1 / (Fintype.card Ω : ℝ))).realV (nothing w)
        (opens w) () start () = 1 + (c * (1 / (Fintype.card Ω : ℝ))) ^ (1 - ζ) := fun w =>
      realV_start hζ.le (fun _ => hc'.le) w ()
    have h6 : (doors ζ fun _ : Ω => c * (1 / (Fintype.card Ω : ℝ))).V (keepTo fun _ => w₀) ()
        start = 1 + (c * (1 / (Fintype.card Ω : ℝ))) ^ (1 - ζ) := by
      rw [← h5 w₀, ← realV_plain (up := nothing w₀) doors_ok _ () start ()]
      refine congrArg (fun q => (doors ζ fun _ : Ω => c * (1 / (Fintype.card Ω : ℝ))).realV
        (nothing w₀) q () start ()) (funext fun m => funext fun s => funext fun a => ?_)
      unfold opens keepTo; congr
    have h7 : GoalFree.bitsEntropy (fun _ : Ω => 1 / (Fintype.card Ω : ℝ)) =
        Real.logb 2 (Fintype.card Ω) := by
      rw [GoalFree.bitsEntropy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        mul_one_div_cancel hk.ne', one_mul, one_div, Real.logb_inv, neg_neg]
    rw [h7] at h1
    simp only [h5] at h1
    rw [← Finset.sum_mul, hμ.2, one_mul, ← h6] at h1
    exact h1

end SecretDoors

end SafeAgents
