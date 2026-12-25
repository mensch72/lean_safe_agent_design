import Trial.Power.DecisionFormsCost

/-!
# The forms (a), (b), (c) of question B2 as rules on laws of `L` (trial; plan task 3.2)

Question B2 (`notes/normalisation.md`, Section 2.7) names three forms of the robot's policy once
`L` is rescaled. With `s′` the random successor of the action `a` and `κ = ηρ`:

* (a) `π(a) ∝ (E 2^(−L(s′)))^(−β)`, the paper's formula applied literally to the rescaled `L`;
* (b) `π(a) ∝ (E 2^(−κ L(s′)))^(−β/κ)`, that is `2^(β Q(a))` with `Q` rescaled like `L`;
* (c) `π(a) ∝ (E 2^(−κ L(s′)))^(−β)`, the paper's policy at the count level.

Form (a) reads another expectation than the count-level cost, so all three are stated as rules
that read, for each action, the law of `L` at its successors (`DataRule (FinDist ℝ ℝ) A`).

* **Definitions** (for review): `succLaws`, `countCost κ` (the cost `E 2^(−κL)` of a law),
  `ruleOnLaws` (a rule on costs, read as a rule on laws), `policyFormA`, `policyFormB`,
  `policyFormC`; the axioms on laws `AxiomD5Law` (a shift of `L`), `AxiomD7Det` (a rescaling of
  `L` together with `β`, for actions with one successor), and a change of the unit of `L` in two
  readings: `AxiomD7Unit` (`κ` and `β` are measured in it) and `AxiomD7Unitless` (`κ` is measured
  in it, `β` is a number).
* **(T2) on laws** `lawForm_iff`: for at least three actions, the rules on laws that meet (D2) to
  (D5) and (D6) for the cost `E 2^(−κL)` are exactly the forms (c), hence (b), with `β ≥ 0`.
  (D1) for that cost follows. With `κ = 1` the same theorem characterises form (a): the axioms
  that lead to (a) differ from those that lead to (b) and (c) only in the cost that is read.
* **What tells (b) from (c)**: a family of such rules, one for each `κ` and `β`, with `AxiomD7Det`
  is form (b) with `k β` in place of `β` under `AxiomD7Unit` (`policyFormB_family`), and form (c)
  with `k β` under `AxiomD7Unitless` (`policyFormC_family`), for one constant `k ≥ 0`. For a fixed
  `κ` the two are the same family (`policyForm_family`).

The verdicts on the three forms are in `Trial/Power/DecisionVerdictsLaw.lean`.

**Status**: every theorem is proved in Lean, with the standard axioms only; no `sorry`.
-/

namespace SafeAgents

variable {A : Type}

/-! ### Laws of `L` and their costs -/

/-- The **admissible laws** of `L` at the successors of an action: the finite probabilities on
the reals. -/
abbrev succLaws : Set (FinDist ℝ ℝ) := {d | d.IsProb}

/-- The **count-level cost** of a law of `L`: `E 2^(−κ L)`. With `κ = ηρ` it is the paper's
quantity `E 2^(−L)` on the paper's own scale, written with the rescaled `L`.

* `κ`: the exponent
* `d`: the law of `L` at the successors

The result is a real number, positive for a probability (`countCost_pos`). -/
noncomputable def countCost (κ : ℝ) (d : FinDist ℝ ℝ) : ℝ :=
  d.expect fun x => (2 : ℝ) ^ (-(κ * x))

/-- **A rule on costs, read as a rule on laws**: each action gets the cost `E 2^(−κ L)` of its
law, and the rule on costs decides. By `axiomD1_iff_factor` these are the rules on laws with (D1)
for that cost.

* `A`: the actions
* `κ`: the exponent of the cost
* `r`: the rule on costs

The result is the rule on laws. -/
noncomputable def ruleOnLaws (κ : ℝ) (r : DecisionRule ℝ A) : DataRule (FinDist ℝ ℝ) A :=
  fun l d => r l fun a => countCost κ (d a)

/-- **Form (a)** of question B2: the paper's equation (5) applied literally to the rescaled `L`,
`π(a) ∝ (E 2^(−L(s′)))^(−β)`.

* `A`: the actions
* `β`: the parameter `β_r`

The result is the rule on laws. -/
noncomputable def policyFormA (β : ℝ) : DataRule (FinDist ℝ ℝ) A := fun l d =>
  powerLaw β l fun a => (d a).expect fun x => (2 : ℝ) ^ (-x)

/-- **Form (b)** of question B2: `Q_r` rescaled like `L`,
`π(a) ∝ (E 2^(−κ L(s′)))^(−β/κ) = 2^(β Q(a))` with `Q(a) = −(1/κ) log₂ E 2^(−κ L(s′))`.

* `A`: the actions
* `κ`: the exponent `ηρ`
* `β`: the parameter `β_r`

The result is the rule on laws. -/
noncomputable def policyFormB (κ β : ℝ) : DataRule (FinDist ℝ ℝ) A :=
  ruleOnLaws κ (powerLaw (β / κ))

/-- **Form (c)** of question B2: the paper's policy unchanged, at the count level,
`π(a) ∝ (E 2^(−κ L(s′)))^(−β)`.

* `A`: the actions
* `κ`: the exponent `ηρ`
* `β`: the parameter `β_r`

The result is the rule on laws. -/
noncomputable def policyFormC (κ β : ℝ) : DataRule (FinDist ℝ ℝ) A := ruleOnLaws κ (powerLaw β)

/-! ### The axioms on laws -/

/-- **(D5) on laws**: a common shift of `L`, by `δ` at every successor of every action, changes
nothing.

* `A`: the actions
* `R`: the rule on laws

The result is that proposition. -/
def AxiomD5Law (R : DataRule (FinDist ℝ ℝ) A) : Prop :=
  ∀ δ : ℝ, InvariantUnder succLaws (fun d => d.map fun x => x + δ) R

/-- **(D7) on laws, a change of the unit of `L`**: for a family of rules with the parameters `κ`
and `β`, both measured in the inverse unit of `L`. If `L` is multiplied by `t`, and `κ` and `β`
are divided by `t`, nothing changes. The exponent `κ = ηρ` stands for how `L` itself weighs an
uncertain future; it belongs to the unit of `L` as `β` does.

* `A`: the actions
* `R`: the family of rules on laws, one for each `κ` and `β`

The result is that proposition. -/
def AxiomD7Unit (R : ℝ → ℝ → DataRule (FinDist ℝ ℝ) A) : Prop :=
  ∀ κ β t : ℝ, 0 < κ → 0 < β → 0 < t → ∀ l d, IsMenu succLaws l d →
    ∀ a ∈ l, actProb (R (κ / t) (β / t)) l (fun b => (d b).map fun x => t * x) a =
      actProb (R κ β) l d a

/-- **(D7) on laws, a change of the unit of `L` where `β` is a number**: as `AxiomD7Unit`, but
`β` has no unit and stays as it is. If `L` is multiplied by `t` and `κ` is divided by `t`, nothing
changes.

* `A`: the actions
* `R`: the family of rules on laws, one for each `κ` and `β`

The result is that proposition. -/
def AxiomD7Unitless (R : ℝ → ℝ → DataRule (FinDist ℝ ℝ) A) : Prop :=
  ∀ κ β t : ℝ, 0 < κ → 0 < β → 0 < t → ∀ l d, IsMenu succLaws l d →
    ∀ a ∈ l, actProb (R (κ / t) β) l (fun b => (d b).map fun x => t * x) a =
      actProb (R κ β) l d a

/-- **(D7) on laws, for actions with one successor**: rescaling `L` together with `β` alone
changes nothing, where every action leads to one state. This is the example of ruling 71,
"invariance of the chosen policy under a rescaling of L together with its parameter", where `L`
is not aggregated over an uncertain successor.

* `A`: the actions
* `R`: the family of rules on laws, one for each `β`

The result is that proposition; `x a` is the value of `L` after the action `a`. -/
def AxiomD7Det (R : ℝ → DataRule (FinDist ℝ ℝ) A) : Prop :=
  ∀ β t : ℝ, 0 < β → 0 < t → ∀ (l : List A) (x : A → ℝ), l ≠ [] → l.Nodup →
    ∀ a ∈ l, actProb (R (β / t)) l (fun b => FinDist.pure (t * x b)) a =
      actProb (R β) l (fun b => FinDist.pure (x b)) a

/-! ### Costs of laws -/

/-- The cost of a law is positive.

* `κ`: the exponent
* `d`: the law
* `hd`: `d` is a probability

The result is `0 < countCost κ d`. -/
theorem countCost_pos (κ : ℝ) {d : FinDist ℝ ℝ} (hd : d.IsProb) : 0 < countCost κ d := by
  obtain ⟨p, hp, hp0⟩ : ∃ p ∈ d.entries, 0 < p.2 := by
    by_contra h
    have h0 : d.mass = 0 := List.sum_eq_zero fun w hw => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
      exact le_antisymm (not_lt.1 fun hlt => h ⟨p, hp, hlt⟩) (hd.1 p hp)
    rw [hd.2] at h0
    exact one_ne_zero h0
  refine lt_of_lt_of_le (mul_pos hp0 (Real.rpow_pos_of_pos two_pos (-(κ * p.1))))
    (List.single_le_sum (fun w hw => ?_) _
      (List.mem_map_of_mem (f := fun p : ℝ × ℝ => p.2 • (2 : ℝ) ^ (-(κ * p.1))) hp))
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hw
  exact mul_nonneg (hd.1 q hq) (Real.rpow_nonneg two_pos.le _)

/-- The cost of a law with one point.

* `κ`: the exponent
* `x`: the point

The result is `countCost κ (pure x) = 2 ^ (−(κ x))`. -/
theorem countCost_pure (κ x : ℝ) : countCost κ (FinDist.pure x) = (2 : ℝ) ^ (-(κ * x)) :=
  FinDist.expect_pure x _

/-- A shift of `L` multiplies the cost by a factor.

* `κ`: the exponent
* `δ`: the shift
* `d`: the law

The result is `countCost κ (d.map (· + δ)) = 2 ^ (−(κ δ)) * countCost κ d`. -/
theorem countCost_shift (κ δ : ℝ) (d : FinDist ℝ ℝ) :
    countCost κ (d.map fun x => x + δ) = (2 : ℝ) ^ (-(κ * δ)) * countCost κ d := by
  rw [countCost, FinDist.expect_map, countCost, ← FinDist.expect_const_mul]
  congr 1
  funext x
  rw [← Real.rpow_add two_pos]
  congr 1
  ring

/-- A change of the unit of `L`, with the exponent, leaves the cost as it is.

* `κ`: the exponent
* `t`: the factor of the change
* `ht`: `t` is not 0
* `d`: the law

The result is `countCost (κ / t) (d.map (t * ·)) = countCost κ d`. -/
theorem countCost_unit (κ : ℝ) {t : ℝ} (ht : t ≠ 0) (d : FinDist ℝ ℝ) :
    countCost (κ / t) (d.map fun x => t * x) = countCost κ d := by
  rw [countCost, FinDist.expect_map, countCost]
  congr 1
  funext x
  congr 1
  field_simp

/-- Every positive cost is the cost of a law with one point.

* `κ`: the exponent
* `hκ`: `κ` is positive
* `c`: the cost
* `hc`: `c` is positive

The result is `countCost κ (pure (−(log₂ c / κ))) = c`. -/
theorem countCost_pure_logb {κ : ℝ} (hκ : 0 < κ) {c : ℝ} (hc : 0 < c) :
    countCost κ (FinDist.pure (-(Real.logb 2 c / κ))) = c := by
  rw [countCost_pure]
  have e : -(κ * -(Real.logb 2 c / κ)) = Real.logb 2 c := by field_simp
  rw [e, Real.rpow_logb two_pos (by norm_num) hc]

/-- Form (a) is the power law read on the cost `E 2^(−L)`, the case `κ = 1`.

* `A`: the actions
* `β`: the parameter

The result is `policyFormA β = ruleOnLaws 1 (powerLaw β)`. -/
theorem policyFormA_eq (β : ℝ) :
    (policyFormA β : DataRule (FinDist ℝ ℝ) A) = ruleOnLaws 1 (powerLaw β) := by
  funext l d
  refine congrArg (powerLaw β l) (funext fun a => ?_)
  simp only [countCost, one_mul]

/-! ### The power law on laws, and (T2) on laws -/

/-- The power law read on the cost of laws meets (D2), (D3), (D4) and (D5) on laws, and, for
`β ≥ 0`, (D6) for that cost.

* `A`: the actions
* `κ`: the exponent of the cost
* `β`: the exponent of the power law

The result is the conjunction; for (D6) under the hypothesis `0 ≤ β`. -/
theorem ruleOnLaws_powerLaw_axioms (κ β : ℝ) :
    AxiomD2 succLaws (ruleOnLaws κ (powerLaw β) : DataRule (FinDist ℝ ℝ) A) ∧
      AxiomD3 succLaws (ruleOnLaws κ (powerLaw β) : DataRule (FinDist ℝ ℝ) A) ∧
        AxiomD4 succLaws (ruleOnLaws κ (powerLaw β) : DataRule (FinDist ℝ ℝ) A) ∧
          AxiomD5Law (ruleOnLaws κ (powerLaw β) : DataRule (FinDist ℝ ℝ) A) ∧
            (0 ≤ β → AxiomD6 succLaws (countCost κ)
              (ruleOnLaws κ (powerLaw β) : DataRule (FinDist ℝ ℝ) A)) := by
  refine ⟨luceRule_axiomD2 succLaws fun d => powerWeight β (countCost κ d),
    luceRule_axiomD3 (v := fun d => powerWeight β (countCost κ d)) fun d _ => powerWeight_pos β _,
    luceRule_axiomD4 succLaws fun d => powerWeight β (countCost κ d), fun δ => ?_, fun hβ => ?_⟩
  · have hpos : 0 < (2 : ℝ) ^ (-(κ * δ)) := Real.rpow_pos_of_pos two_pos _
    refine luceRule_invariant_of_mul (v := fun d => powerWeight β (countCost κ d))
      (k := ((2 : ℝ) ^ (-(κ * δ))) ^ (-β)) (Real.rpow_pos_of_pos hpos _).ne' fun d hd hd' => ?_
    rw [powerWeight_of_pos β (countCost_pos κ hd'), powerWeight_of_pos β (countCost_pos κ hd),
      countCost_shift, Real.mul_rpow hpos.le (countCost_pos κ hd).le]
  · refine luceRule_axiomD6 (v := fun d => powerWeight β (countCost κ d))
      (fun d _ => powerWeight_pos β _) fun d hd e he hde => ?_
    show powerWeight β (countCost κ e) ≤ powerWeight β (countCost κ d)
    rw [powerWeight_of_pos β (countCost_pos κ hd), powerWeight_of_pos β (countCost_pos κ he)]
    exact Real.rpow_le_rpow_of_nonpos (countCost_pos κ hd) hde (neg_nonpos.2 hβ)

/-- **(T2) on laws of `L`**: with at least three actions, the rules on laws that meet (D2), (D3),
(D4), the invariance under a shift of `L`, and (D6) for the cost `E 2^(−κL)`, are exactly the
forms (c), `π(a) ∝ (E 2^(−κL))^(−β)` with `β ≥ 0`, and so exactly the forms (b). (D1) for that
cost need not be asked: (D6) gives equal weights to laws of equal cost.

* `A`: the actions
* `hA`: there are three different actions
* `κ`: the exponent of the cost, `ηρ` for (b) and (c), 1 for (a)
* `hκ`: `κ` is positive
* `R`: the rule on laws
* `hR`: `R` obeys the laws of a rule on the admissible laws

The result is the equivalence. -/
theorem lawForm_iff (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {κ : ℝ} (hκ : 0 < κ)
    {R : DataRule (FinDist ℝ ℝ) A} (hR : R.IsRuleOn succLaws) :
    (AxiomD2 succLaws R ∧ AxiomD3 succLaws R ∧ AxiomD4 succLaws R ∧ AxiomD5Law R ∧
        AxiomD6 succLaws (countCost κ) R) ↔
      ∃ β : ℝ, 0 ≤ β ∧ SameOn succLaws R (policyFormC κ β) := by
  constructor
  · rintro ⟨h2, h3, h4, h5, h6⟩
    obtain ⟨v, hv, hs⟩ := luceForm_of_axioms hA hR h2 h3 h4
    obtain ⟨a, b, -, hab, -, -⟩ := hA
    have h6' := hs.axiomD6 h6
    have hp : ∀ x : ℝ, (FinDist.pure x : FinDist ℝ ℝ) ∈ succLaws := fun x =>
      FinDist.isProb_pure x
    -- the weight of a law depends on its cost only
    have heq : ∀ d ∈ succLaws, v d = v (FinDist.pure (-(Real.logb 2 (countCost κ d) / κ))) := by
      intro d hd
      have e := countCost_pure_logb hκ (countCost_pos κ hd)
      exact le_antisymm (luceRule_weight_le ⟨a, b, hab⟩ hv h6' (hp _) hd e.le)
        (luceRule_weight_le ⟨a, b, hab⟩ hv h6' hd (hp _) e.ge)
    obtain ⟨β, k, hβ, hk, h⟩ := scaleRatio_rpow
      (v := fun c => v (FinDist.pure (-(Real.logb 2 c / κ)))) (fun c _ => hv _ (hp _))
      (fun x y hx hxy => luceRule_weight_le ⟨a, b, hab⟩ hv h6' (hp _) (hp _) (by
        rw [countCost_pure_logb hκ hx, countCost_pure_logb hκ (lt_of_lt_of_le hx hxy)]
        exact hxy))
      (fun x y k hx hy hk => by
        have hT : ∀ z : ℝ, 0 < z →
            v ((FinDist.pure (-(Real.logb 2 z / κ)) : FinDist ℝ ℝ).map
              fun w => w + -(Real.logb 2 k / κ)) = v (FinDist.pure (-(Real.logb 2 (k * z) / κ))) :=
          fun z hz => by
            rw [heq _ ((hp _).map _), countCost_shift, countCost_pure_logb hκ hz,
              ← countCost_pure, countCost_pure_logb hκ hk]
        have r := luceRule_ratio_of_invariant ⟨a, b, hab⟩ hv
          (hs.invariantUnder (h5 (-(Real.logb 2 k / κ)))) (hp (-(Real.logb 2 x / κ)))
          (hp (-(Real.logb 2 y / κ))) ((hp _).map _) ((hp _).map _)
        rw [hT x hx, hT y hy] at r
        exact r)
    exact ⟨β, hβ, hs.trans (luceRule_sameOn_of_mul
      (v' := fun d => powerWeight β (countCost κ d)) hk.ne' fun d hd => by
        rw [heq d hd, powerWeight_of_pos β (countCost_pos κ hd)]
        exact h _ (countCost_pos κ hd))⟩
  · rintro ⟨β, hβ, hs⟩
    obtain ⟨h2, h3, h4, h5, h6⟩ := ruleOnLaws_powerLaw_axioms (A := A) κ β
    exact ⟨hs.symm.axiomD2 h2, hs.symm.axiomD3 h3, hs.symm.axiomD4 h4,
      fun δ => hs.symm.invariantUnder (h5 δ), hs.symm.axiomD6 (h6 hβ)⟩

/-! ### Actions with one successor, and what selects form (b) -/

/-- **The power law on laws with one point**: if every action leads to one state, with the value
`x a` of `L`, then `π(a) ∝ 2^(κ β L)`, the Boltzmann rule on `L`.

* `A`: the actions
* `κ`: the exponent of the cost
* `β`: the exponent of the power law
* `l`: the available actions
* `hl`: `l` is not empty
* `hn`: `l` lists no action twice
* `x`: the value of `L` after each action
* `a`: an action
* `ha`: `a` is available

The result is `2^(κ β x(a)) / Σ_{b ∈ l} 2^(κ β x(b))`. -/
theorem actProb_ruleOnLaws_pure (κ β : ℝ) {l : List A} (hl : l ≠ []) (hn : l.Nodup) (x : A → ℝ)
    {a : A} (ha : a ∈ l) :
    actProb (ruleOnLaws κ (powerLaw β)) l (fun b => FinDist.pure (x b)) a =
      (2 : ℝ) ^ (κ * β * x a) / (l.map fun b => (2 : ℝ) ^ (κ * β * x b)).sum := by
  have hm : IsMenu costs l fun b => countCost κ (FinDist.pure (x b)) :=
    ⟨hl, hn, fun b _ => countCost_pos κ (FinDist.isProb_pure _)⟩
  have hp : ∀ b ∈ l, countCost κ (FinDist.pure (x b)) ^ (-β) = (2 : ℝ) ^ (κ * β * x b) :=
    fun b _ => by
      rw [countCost_pure, ← Real.rpow_mul two_pos.le]
      congr 1
      ring
  have h := actProb_powerLaw β hm ha
  rw [hp a ha, List.map_congr_left hp] at h
  exact h

/-- The probability `2^m / (2^m + 1)` of the first of two actions determines `m`.

* `m`, `n`: two reals
* `h`: `2^m / (2^m + 1) = 2^n / (2^n + 1)`

The result is `m = n`. -/
theorem two_rpow_ratio_inj {m n : ℝ}
    (h : (2 : ℝ) ^ m / ((2 : ℝ) ^ m + 1) = (2 : ℝ) ^ n / ((2 : ℝ) ^ n + 1)) : m = n := by
  have hm : 0 < (2 : ℝ) ^ m := Real.rpow_pos_of_pos two_pos m
  have hn : 0 < (2 : ℝ) ^ n := Real.rpow_pos_of_pos two_pos n
  rw [div_eq_div_iff (add_pos hm one_pos).ne' (add_pos hn one_pos).ne'] at h
  exact (Real.rpow_right_inj two_pos (by norm_num)).1 (by linarith)

/-- A change of the unit of `L`, with the exponent `κ`, leaves form (c) as it is.

* `A`: the actions
* `κ`: the exponent of the cost
* `n`: the exponent of the power law
* `t`: the factor of the change
* `ht`: `t` is not 0
* `l`: the available actions
* `d`: the laws

The result is the equation of the two weighted lists. -/
theorem policyFormC_unit (κ n : ℝ) {t : ℝ} (ht : t ≠ 0) (l : List A) (d : A → FinDist ℝ ℝ) :
    policyFormC (κ / t) n l (fun b => (d b).map fun x => t * x) = policyFormC κ n l d :=
  congrArg (powerLaw n l) (funext fun b => countCost_unit κ ht (d b))

/-- **Families with the parameter `β`, at a fixed `κ`**: with at least three actions, if every
rule of the family meets (D2) to (D5) and (D6) for the cost `E 2^(−κL)`, and rescaling `L` with
`β` changes nothing for actions with one successor (`AxiomD7Det`), then the family is form (c)
with `k β` in place of `β`, for one constant `k ≥ 0`. So (D7) leaves one constant for each `κ`:
`k = 1` is form (c), `k = 1/κ` is form (b), and with `κ = 1` the family is form (a).

* `A`: the actions
* `hA`: there are three different actions
* `κ`: the exponent of the cost
* `hκ`: `κ` is positive
* `R`: the family of rules on laws
* `hR`: its rules obey the laws of a rule
* `hax`: they meet (D2), (D3), (D4), (D5) and (D6)
* `hdet`: `AxiomD7Det`

The result is the constant `k` with the forms for all positive `β`. -/
theorem policyForm_family (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {κ : ℝ} (hκ : 0 < κ)
    {R : ℝ → DataRule (FinDist ℝ ℝ) A} (hR : ∀ β, 0 < β → (R β).IsRuleOn succLaws)
    (hax : ∀ β, 0 < β → AxiomD2 succLaws (R β) ∧ AxiomD3 succLaws (R β) ∧
      AxiomD4 succLaws (R β) ∧ AxiomD5Law (R β) ∧ AxiomD6 succLaws (countCost κ) (R β))
    (hdet : AxiomD7Det R) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ β, 0 < β → SameOn succLaws (R β) (policyFormC κ (k * β)) := by
  have h1 : ∀ β, 0 < β → ∃ n : ℝ, 0 ≤ n ∧ SameOn succLaws (R β) (policyFormC κ n) :=
    fun β hβ => (lawForm_iff hA hκ (hR β hβ)).1 (hax β hβ)
  obtain ⟨k, hk, hsk⟩ := h1 1 one_pos
  refine ⟨k, hk, fun β hβ => ?_⟩
  obtain ⟨n, -, hsn⟩ := h1 β hβ
  have hkn : k * β = n := by
    obtain ⟨a, b, -, hab, -, -⟩ := hA
    obtain ⟨x, xa, xb⟩ := exists_pair_data hab (1 : ℝ) 0
    have hl : [a, b] ≠ [] := List.cons_ne_nil _ _
    have hnd : [a, b].Nodup := by simp [hab]
    have ha : a ∈ [a, b] := by simp
    have e := hdet β β hβ hβ [a, b] x hl hnd a ha
    rw [div_self hβ.ne',
      hsk [a, b] _ ⟨hl, hnd, fun c _ => FinDist.isProb_pure (β * x c)⟩ a ha,
      hsn [a, b] _ ⟨hl, hnd, fun c _ => FinDist.isProb_pure (x c)⟩ a ha] at e
    have e' := ((actProb_ruleOnLaws_pure κ k hl hnd (fun c => β * x c) ha).symm.trans e).trans
      (actProb_ruleOnLaws_pure κ n hl hnd x ha)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, xa, xb, mul_zero,
      Real.rpow_zero, add_zero, mul_one] at e'
    have e2 := two_rpow_ratio_inj e'
    rw [mul_assoc] at e2
    exact mul_left_cancel₀ hκ.ne' e2
  rw [hkn]
  exact hsn

/-- **What selects form (b)**: with at least three actions, let `R κ β` be a family of rules on
laws, whose members at `κ = 1` meet the hypotheses of `policyForm_family`. If a change of the unit
of `L` changes nothing when `κ` **and `β`** are measured in it (`AxiomD7Unit`), then `R κ β` is
form (b) with `k β` in place of `β`, for one constant `k ≥ 0`. The constant is the unit in which
`β` is counted: `k = 1` if `β` is the log-odds, in bits, per unit of `L`.

* `A`: the actions
* `hA`: there are three different actions
* `R`: the family of rules on laws
* `hR`: the rules at `κ = 1` obey the laws of a rule
* `hax`: they meet (D2), (D3), (D4), (D5) and (D6)
* `hdet`: `AxiomD7Det` at `κ = 1`
* `hunit`: `AxiomD7Unit`

The result is the constant `k` with the forms for all positive `κ` and `β`. -/
theorem policyFormB_family (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z)
    {R : ℝ → ℝ → DataRule (FinDist ℝ ℝ) A} (hR : ∀ β, 0 < β → (R 1 β).IsRuleOn succLaws)
    (hax : ∀ β, 0 < β → AxiomD2 succLaws (R 1 β) ∧ AxiomD3 succLaws (R 1 β) ∧
      AxiomD4 succLaws (R 1 β) ∧ AxiomD5Law (R 1 β) ∧ AxiomD6 succLaws (countCost 1) (R 1 β))
    (hdet : AxiomD7Det (R 1)) (hunit : AxiomD7Unit R) :
    ∃ k : ℝ, 0 ≤ k ∧
      ∀ κ β, 0 < κ → 0 < β → SameOn succLaws (R κ β) (policyFormB κ (k * β)) := by
  obtain ⟨k, hk, h⟩ := policyForm_family hA one_pos hR hax hdet
  refine ⟨k, hk, fun κ β hκ hβ l d hm a ha => ?_⟩
  have e := hunit κ β κ hκ hβ hκ l d hm a ha
  have hc := policyFormC_unit κ (k * (β / κ)) hκ.ne' l d
  rw [div_self hκ.ne'] at e hc
  rw [h (β / κ) (div_pos hβ hκ) l _ ⟨hm.ne_nil, hm.nodup, fun b hb => (hm.mem b hb).map _⟩ a ha,
    actProb, hc, ← mul_div_assoc] at e
  exact e.symm

/-- **What selects form (c)**: as `policyFormB_family`, but a change of the unit of `L` changes
nothing when `κ` is measured in it and **`β` is a number** (`AxiomD7Unitless`). Then `R κ β` is
form (c) with `k β` in place of `β`, for one constant `k ≥ 0`. So the choice between (b) and (c)
is whether the parameter `β` carries the unit of `L`.

* `A`: the actions
* `hA`: there are three different actions
* `R`: the family of rules on laws
* `hR`: the rules at `κ = 1` obey the laws of a rule
* `hax`: they meet (D2), (D3), (D4), (D5) and (D6)
* `hdet`: `AxiomD7Det` at `κ = 1`
* `hunit`: `AxiomD7Unitless`

The result is the constant `k` with the forms for all positive `κ` and `β`. -/
theorem policyFormC_family (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z)
    {R : ℝ → ℝ → DataRule (FinDist ℝ ℝ) A} (hR : ∀ β, 0 < β → (R 1 β).IsRuleOn succLaws)
    (hax : ∀ β, 0 < β → AxiomD2 succLaws (R 1 β) ∧ AxiomD3 succLaws (R 1 β) ∧
      AxiomD4 succLaws (R 1 β) ∧ AxiomD5Law (R 1 β) ∧ AxiomD6 succLaws (countCost 1) (R 1 β))
    (hdet : AxiomD7Det (R 1)) (hunit : AxiomD7Unitless R) :
    ∃ k : ℝ, 0 ≤ k ∧
      ∀ κ β, 0 < κ → 0 < β → SameOn succLaws (R κ β) (policyFormC κ (k * β)) := by
  obtain ⟨k, hk, h⟩ := policyForm_family hA one_pos hR hax hdet
  refine ⟨k, hk, fun κ β hκ hβ l d hm a ha => ?_⟩
  have e := hunit κ β κ hκ hβ hκ l d hm a ha
  have hc := policyFormC_unit κ (k * β) hκ.ne' l d
  rw [div_self hκ.ne'] at e hc
  rw [h β hβ l _ ⟨hm.ne_nil, hm.nodup, fun b hb => (hm.mem b hb).map _⟩ a ha, actProb, hc] at e
  exact e.symm

end SafeAgents
