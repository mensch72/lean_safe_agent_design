import Trial.Power.CertEquiv

/-!
# Decision rules that read laws of `L` through a certainty equivalent (trial; task 3.2, B2)

A rule on laws of `L` (`Trial/Power/DecisionFormsLaw.lean`) decides in two steps: each law is
summed up by a certainty equivalent (`Trial/Power/CertEquiv.lean`), and the numbers are compared.
This file puts the axioms on both steps together; no cost is given beforehand.

* **Axioms** (for review): `AxiomD1Cert`, an action enters only through a certainty equivalent of
  the law of `L` at its successors, whichever; `SureAxioms`, the axioms (D2), (D3), (D4), (D5) as
  a shift of `L`, and (D6), asked at sure values only (`onSure`).
* **The forms** `certRule lam β`: `π(a) ∝ 2^(β m_λ(a))`, with two parameters. For `λ ≠ 0` this is
  `π(a) ∝ (E 2^(−λL))^(−β/λ)`, for `λ = 0` it is `π(a) ∝ 2^(β E L)`.
* **Results**: `sureForm_iff` (sure values: the Boltzmann rule on `L`), `certRule_iff` (for at
  least three actions the axioms hold exactly for the forms with `β ≥ 0`), `certRule_unique`
  (both parameters are determined, `λ` for `β ≠ 0`).
* **The forms of question B2** are members of the family: (a) is `λ = 1`
  (`policyFormA_sameOn_certRule`), (b) is `λ = κ` with the same `β`
  (`policyFormB_sameOn_certRule`), (c) is `λ = κ` with `κ β` in place of `β`
  (`policyFormC_sameOn_certRule`), where `κ = ηρ`. So (a) and (b) are one rule only for `κ = 1`
  (`policyFormA_sameOn_policyFormB_iff`).

Which `λ` agrees with the long-term power metric itself is the subject of
`Trial/Power/CertEquivConsistent.lean`.

**Status**: every theorem is proved in Lean, with the standard axioms only; no `sorry`.
-/

namespace SafeAgents

open Set

variable {A : Type}

/-! ### The forms and the axioms -/

/-- **The rule with the parameters `λ` and `β`**: the probability of an action is proportional to
`2^(β m)`, with `m` the certainty equivalent `certEquiv lam` of the law of `L` at its successors.

* `A`: the actions
* `lam`: the parameter `λ`, how an uncertain successor is summed up
* `β`: the log-odds, in bits, per unit of the certainty equivalent

The result is a rule on laws of `L`. -/
noncomputable def certRule (lam β : ℝ) : DataRule (FinDist ℝ ℝ) A :=
  luceRule fun d => (2 : ℝ) ^ (β * certEquiv lam d.toFinsupp)

/-- **A rule on laws, at sure values**: the rule that reads one value of `L` for each action, as
if every action had one successor.

* `A`: the actions
* `R`: the rule on laws

The result is a rule on values of `L`. -/
def onSure (R : DataRule (FinDist ℝ ℝ) A) : DataRule ℝ A := fun l x =>
  R l fun a => FinDist.pure (x a)

/-- **(D1) for some certainty equivalent**: an action enters only through the certainty equivalent
of the law of `L` at its successors, for one certainty equivalent in the sense of (M1) to (M4).
Which one is not said.

* `A`: the actions
* `R`: the rule on laws

The result is that proposition. -/
def AxiomD1Cert (R : DataRule (FinDist ℝ ℝ) A) : Prop :=
  ∃ m : Meas ℝ ℝ → ℝ, IsCertEquiv m ∧ AxiomD1 succLaws (fun d => m d.toFinsupp) R

/-- **The axioms at sure values**: (D2) to (D6) for a rule that reads one value of `L` per action.

* `A`: the actions
* `R`: the rule on values of `L`

The result is the conjunction. -/
structure SureAxioms (R : DataRule ℝ A) : Prop where
  /-- (D2): neither the names nor the order of the actions matter. -/
  relabel : AxiomD2 univ R
  /-- (D3): every available action has a positive probability. -/
  pos : AxiomD3 univ R
  /-- (D4): Luce's choice axiom. -/
  luce : AxiomD4 univ R
  /-- (D5): a common shift of `L` changes nothing. -/
  shift : ∀ t : ℝ, InvariantUnder univ (fun x => x + t) R
  /-- (D6): a higher `L` never gets a lower probability. -/
  mono : AxiomD6 univ (fun x => -x) R

/-! ### Sure values -/

/-- The Boltzmann rule on `L` meets the axioms at sure values.

* `A`: the actions
* `β`: the parameter
* `hβ`: `0 ≤ β`

The result is `SureAxioms` for `π(a) ∝ 2^(β L_a)`. -/
theorem boltzmann_sureAxioms {β : ℝ} (hβ : 0 ≤ β) :
    SureAxioms (luceRule fun x => (2 : ℝ) ^ (β * x) : DataRule ℝ A) where
  relabel := luceRule_axiomD2 univ _
  pos := luceRule_axiomD3 fun x _ => Real.rpow_pos_of_pos two_pos _
  luce := luceRule_axiomD4 univ _
  shift t := luceRule_invariant_of_mul (k := (2 : ℝ) ^ (β * t))
    (Real.rpow_pos_of_pos two_pos _).ne' fun x _ _ => by
      rw [← Real.rpow_add two_pos]
      congr 1
      ring
  mono := luceRule_axiomD6 (fun x _ => Real.rpow_pos_of_pos two_pos _) fun x _ y _ hxy =>
    Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_left (neg_le_neg_iff.1 hxy) hβ)

/-- **Sure values of `L`**: with at least three actions, the axioms at sure values hold exactly
for the Boltzmann rules `π(a) ∝ 2^(β L_a)` with `β ≥ 0`. This is (T2) on the scale of `L`.

* `A`: the actions
* `hA`: there are three different actions
* `R`: the rule on values of `L`
* `hR`: `R` obeys the laws of a rule

The result is the equivalence. -/
theorem sureForm_iff (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {R : DataRule ℝ A}
    (hR : R.IsRuleOn univ) :
    SureAxioms R ↔ ∃ β : ℝ, 0 ≤ β ∧ SameOn univ R (luceRule fun x => (2 : ℝ) ^ (β * x)) := by
  constructor
  · intro h
    obtain ⟨v, hv, hs⟩ := luceForm_of_axioms hA hR h.relabel h.pos h.luce
    obtain ⟨a, b, -, hab, -, -⟩ := hA
    obtain ⟨c, k, hc, hk, hvk⟩ := shiftRatio_exp (D := univ) (fun _ _ _ _ => trivial)
      (v := fun x => v (-x)) (fun x _ => hv _ trivial)
      (fun x _ y _ hxy => luceRule_weight_le ⟨a, b, hab⟩ hv (hs.axiomD6 h.mono) trivial trivial
        (by simpa using hxy))
      (fun x _ y _ t _ => by
        have r := luceRule_ratio_of_invariant ⟨a, b, hab⟩ hv (hs.invariantUnder (h.shift (-t)))
          (y := -x) (z := -y) trivial trivial trivial trivial
        rwa [← neg_add, ← neg_add] at r)
      (x₀ := 0) trivial
    have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine ⟨c / Real.log 2, div_nonneg hc hl.le, hs.trans (luceRule_sameOn_of_mul hk.ne'
      fun x _ => ?_)⟩
    have e := hvk (-x) trivial
    rw [neg_neg] at e
    rw [e, Real.rpow_def_of_pos two_pos]
    congr 2
    field_simp
  · rintro ⟨β, hβ, hs⟩
    have h := boltzmann_sureAxioms (A := A) hβ
    exact ⟨hs.symm.axiomD2 h.relabel, hs.symm.axiomD3 h.pos, hs.symm.axiomD4 h.luce,
      fun t => hs.symm.invariantUnder (h.shift t), hs.symm.axiomD6 h.mono⟩

/-! ### Both steps together -/

/-- The certainty equivalent of a sure value, read on weighted lists.

* `lam`: the parameter
* `x`: the value

The result is `certEquiv lam (pure x).toFinsupp = x`. -/
theorem certEquiv_toFinsupp_pure (lam x : ℝ) :
    certEquiv lam (FinDist.pure x : FinDist ℝ ℝ).toFinsupp = x := by
  rw [FinDist.toFinsupp_pure]
  exact (certEquiv_isCertEquiv lam).sure x

/-- A rule with (D1) for a certainty equivalent is decided by its values at sure values.

* `A`: the actions
* `R`: the rule on laws
* `lam`: the parameter of the certainty equivalent
* `h`: (D1) for `certEquiv lam`
* `l`, `d`: a menu
* `hm`: it is a menu
* `a`: an action
* `ha`: `a` is available

The result: `R` at the laws `d` is `onSure R` at their certainty equivalents. -/
theorem actProb_eq_onSure {R : DataRule (FinDist ℝ ℝ) A} {lam : ℝ}
    (h : AxiomD1 succLaws (fun d => certEquiv lam d.toFinsupp) R) {l : List A}
    {d : A → FinDist ℝ ℝ} (hm : IsMenu succLaws l d) {a : A} (ha : a ∈ l) :
    actProb R l d a = actProb (onSure R) l (fun b => certEquiv lam (d b).toFinsupp) a :=
  h l d (fun b => FinDist.pure (certEquiv lam (d b).toFinsupp)) hm
    ⟨hm.ne_nil, hm.nodup, fun _ _ => FinDist.isProb_pure _⟩
    (fun _ _ => (certEquiv_toFinsupp_pure lam _).symm) a ha

/-- **The decision rules on laws of `L`**: with at least three actions, a rule reads each law
through some certainty equivalent and meets (D2) to (D6) at sure values exactly if it has the form
`π(a) ∝ 2^(β m_λ(a))` for some `λ` and some `β ≥ 0`.

* `A`: the actions
* `hA`: there are three different actions
* `R`: the rule on laws
* `hR`: `R` obeys the laws of a rule on the admissible laws

The result is the equivalence. -/
theorem certRule_iff (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {R : DataRule (FinDist ℝ ℝ) A}
    (hR : R.IsRuleOn succLaws) :
    (AxiomD1Cert R ∧ SureAxioms (onSure R)) ↔
      ∃ lam β : ℝ, 0 ≤ β ∧ SameOn succLaws R (certRule lam β) := by
  have hpure : ∀ (l : List A) (x : A → ℝ), IsMenu univ l x →
      IsMenu succLaws l fun a => FinDist.pure (x a) := fun l x hm =>
    ⟨hm.ne_nil, hm.nodup, fun _ _ => FinDist.isProb_pure _⟩
  have hR' : (onSure R).IsRuleOn univ :=
    ⟨fun l x a hm hc => hR.onList l _ a (hpure l x hm) hc,
      fun l x x' hm hx => hR.reads l _ _ (hpure l x hm) fun a ha => by rw [hx a ha],
      fun l x hm => hR.prob l _ (hpure l x hm)⟩
  constructor
  · rintro ⟨⟨m, hm, h1⟩, hs⟩
    obtain ⟨lam, hlam⟩ := (certEquiv_iff m).1 hm
    obtain ⟨β, hβ, hB⟩ := (sureForm_iff hA hR').1 hs
    have h1' : AxiomD1 succLaws (fun d => certEquiv lam d.toFinsupp) R :=
      fun l d d' hd hd' e => h1 l d d' hd hd' fun b hb => by
        have hp : ∀ d : FinDist ℝ ℝ, d ∈ succLaws → m d.toFinsupp = certEquiv lam d.toFinsupp :=
          fun d hd => hlam _ (FinDist.IsProb.toFinsupp hd)
        exact (hp _ (hd.mem b hb)).trans ((e b hb).trans (hp _ (hd'.mem b hb)).symm)
    refine ⟨lam, β, hβ, fun l d hd a ha => ?_⟩
    rw [actProb_eq_onSure h1' hd ha]
    exact hB l _ ⟨hd.ne_nil, hd.nodup, fun _ _ => trivial⟩ a ha
  · rintro ⟨lam, β, hβ, hs⟩
    refine ⟨⟨certEquiv lam, certEquiv_isCertEquiv lam, (axiomD1_iff_factor _ _ _).2
      ⟨luceRule fun x => (2 : ℝ) ^ (β * x), fun l y y' h => luceRule_reads _ h, hs⟩⟩,
      (sureForm_iff hA hR').2 ⟨β, hβ, fun l x hm a ha => ?_⟩⟩
    refine (hs l _ (hpure l x hm) a ha).trans ?_
    show actProb (luceRule fun x => (2 : ℝ) ^ (β * x)) l
      (fun b => certEquiv lam (FinDist.pure (x b) : FinDist ℝ ℝ).toFinsupp) a = _
    simp only [certEquiv_toFinsupp_pure]

/-! ### The parameters are determined -/

/-- Every finitely supported probability on the reals is the law of a weighted list.

* `ℓ`: the law
* `hℓ`: it is a probability

The result is a weighted list with that law, a probability. -/
theorem exists_toFinsupp_eq {ℓ : Meas ℝ ℝ} (hℓ : ℓ.IsProb) :
    ∃ d ∈ succLaws, d.toFinsupp = ℓ := by
  have e : (⟨ℓ.support.toList.map fun x => (x, ℓ x)⟩ : FinDist ℝ ℝ).toFinsupp = ℓ := by
    show ((ℓ.support.toList.map fun x => (x, ℓ x)).map fun p =>
      p.2 • Finsupp.single p.1 (1 : ℝ)).sum = ℓ
    rw [List.map_map]
    refine (congrArg List.sum (List.map_congr_left fun x _ => ?_)).trans
      ((Finset.sum_map_toList ℓ.support fun x => Finsupp.single x (ℓ x)).trans
        (Finsupp.sum_single ℓ))
    simp only [Function.comp_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨_, ⟨fun p hp => ?_, ?_⟩, e⟩
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
    exact hℓ.1 x
  · rw [← FinDist.mass_toFinsupp, e]
    exact hℓ.2

/-- **The parameters are determined** by the rule, for at least two actions: `β` always, and `λ`
unless the rule is the uniform one (`β = 0`).

* `A`: the actions
* `hA`: there are two different actions
* `lam`, `β`, `lam'`, `β'`: two pairs of parameters
* `h`: the two rules have the same probabilities

The result: the parameters agree. -/
theorem certRule_unique (hA : ∃ a b : A, a ≠ b) {lam lam' β β' : ℝ}
    (h : SameOn succLaws (certRule lam β : DataRule (FinDist ℝ ℝ) A) (certRule lam' β')) :
    β = β' ∧ (β ≠ 0 → lam = lam') := by
  obtain ⟨k, -, hv⟩ := luceRule_unique hA (fun d _ => Real.rpow_pos_of_pos two_pos _)
    (fun d _ => Real.rpow_pos_of_pos two_pos _) h
  have hsure : ∀ x : ℝ, (2 : ℝ) ^ (β' * x) = k * (2 : ℝ) ^ (β * x) := fun x => by
    simpa only [certEquiv_toFinsupp_pure] using hv (FinDist.pure x) (FinDist.isProb_pure x)
  have hk : k = 1 := by
    have h0 := hsure 0
    simp only [mul_zero, Real.rpow_zero, mul_one] at h0
    exact h0.symm
  have hβ : β = β' := by
    have h1 := hsure 1
    rw [hk, one_mul, mul_one, mul_one] at h1
    exact ((Real.rpow_right_inj two_pos (by norm_num)).1 h1).symm
  refine ⟨hβ, fun hne => certEquiv_unique fun ℓ hℓ => ?_⟩
  obtain ⟨d, hd, rfl⟩ := exists_toFinsupp_eq hℓ
  have h1 := hv d hd
  rw [hk, one_mul, ← hβ] at h1
  exact (mul_left_cancel₀ hne ((Real.rpow_right_inj two_pos (by norm_num)).1 h1)).symm

/-! ### The forms of question B2 are members -/

/-- The power law on the cost `E 2^(−κL)` as a member of the family.

* `A`: the actions
* `κ`: the exponent of the cost
* `hκ`: `κ` is not 0
* `n`: the exponent of the power law

The result: `π(a) ∝ (E 2^(−κL))^(−n)` is the rule with `λ = κ` and `β = κ n`. -/
theorem ruleOnLaws_powerLaw_sameOn {κ : ℝ} (hκ : κ ≠ 0) (n : ℝ) :
    SameOn succLaws (ruleOnLaws κ (powerLaw n) : DataRule (FinDist ℝ ℝ) A)
      (certRule κ (κ * n)) :=
  luceRule_sameOn_of_mul (v := fun d => powerWeight n (countCost κ d)) (k := 1) one_ne_zero
    fun d hd => by
      have e : countCost κ d = (2 : ℝ) ^ (-(κ * certEquiv κ d.toFinsupp)) := by
        rw [two_rpow_certEquiv hκ (FinDist.IsProb.toFinsupp hd), FinDist.expect_toFinsupp]
        rfl
      rw [one_mul, powerWeight_of_pos n (countCost_pos κ hd), e, ← Real.rpow_mul two_pos.le]
      congr 1
      ring

/-- **Form (a)** is the member with `λ = 1`.

* `A`: the actions
* `β`: the parameter

The result: form (a) and `certRule 1 β` have the same probabilities. -/
theorem policyFormA_sameOn_certRule (β : ℝ) :
    SameOn succLaws (policyFormA β : DataRule (FinDist ℝ ℝ) A) (certRule 1 β) := by
  have h := ruleOnLaws_powerLaw_sameOn (A := A) one_ne_zero β
  rwa [one_mul, ← policyFormA_eq] at h

/-- **Form (b)** is the member with `λ = κ` and the same `β`.

* `A`: the actions
* `κ`: the exponent `ηρ`
* `hκ`: `κ` is not 0
* `β`: the parameter

The result: form (b) and `certRule κ β` have the same probabilities. -/
theorem policyFormB_sameOn_certRule {κ : ℝ} (hκ : κ ≠ 0) (β : ℝ) :
    SameOn succLaws (policyFormB κ β : DataRule (FinDist ℝ ℝ) A) (certRule κ β) := by
  have h := ruleOnLaws_powerLaw_sameOn (A := A) hκ (β / κ)
  rwa [mul_div_cancel₀ β hκ] at h

/-- **Form (c)** is the member with `λ = κ` and `κ β` in place of `β`.

* `A`: the actions
* `κ`: the exponent `ηρ`
* `hκ`: `κ` is not 0
* `β`: the parameter

The result: form (c) and `certRule κ (κ * β)` have the same probabilities. -/
theorem policyFormC_sameOn_certRule {κ : ℝ} (hκ : κ ≠ 0) (β : ℝ) :
    SameOn succLaws (policyFormC κ β : DataRule (FinDist ℝ ℝ) A) (certRule κ (κ * β)) :=
  ruleOnLaws_powerLaw_sameOn hκ β

/-- **Forms (a) and (b) are one rule only for `κ = 1`**, for at least two actions and `β ≠ 0`.

* `A`: the actions
* `hA`: there are two different actions
* `κ`: the exponent `ηρ`
* `hκ`: `κ` is not 0
* `β`: the parameter
* `hβ`: `β` is not 0

The result is the equivalence. -/
theorem policyFormA_sameOn_policyFormB_iff (hA : ∃ a b : A, a ≠ b) {κ β : ℝ} (hκ : κ ≠ 0)
    (hβ : β ≠ 0) :
    SameOn succLaws (policyFormA β : DataRule (FinDist ℝ ℝ) A) (policyFormB κ β) ↔ κ = 1 := by
  constructor
  · intro h
    exact ((certRule_unique hA ((policyFormA_sameOn_certRule β).symm.trans
      (h.trans (policyFormB_sameOn_certRule hκ β)))).2 hβ).symm
  · rintro rfl
    rw [(policyForms_one β).1]
    exact fun _ _ _ _ _ => rfl

end SafeAgents
