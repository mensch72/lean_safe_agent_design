import SafeAgents.Power.Axioms.LimitI
import Trial.Power.Axioms.Paper

/-!
# Trial: limit statements for the composition axiom (I7) (plan task 3.11, (a) to (c))

Plan task 3.11, parts (a) to (c), for the EMPO paper's individual power `paperIP γ_h ζ`
(`Trial/Power/Axioms/Paper.lean`), on the product of two models of the Round domain in which a
component that has ended stays at its last state (`RoundModel.prodStay`); `limitIDefect` is the
defect `Δ_I` of (I7). They name the paper's formula, so they stay in the trial (plan rule 37); the
statements on models that they use are in `SafeAgents/Power/Axioms/LimitI.lean`. Where the paper
has `ld 0 = −∞` (no goal reached), Lean has `Real.logb 2 0 = 0`: the statements that need it ask
the sums to be positive. The height of a state is read as a bound on the lengths of its plays.

* **(a)**: under (G1) with absorbing goals, `0 ≤ Δ_I ≤ ld(1 + ζ (1 − γ_h) N min(H₁, H₂))`
  (`limitI_persistent_bound`), so `Δ_I = 0` at `γ_h = 1` and `Δ_I → 0` as `γ_h → 1` from below
  (`limitI_persistent_limit`); not uniformly: fans of `k` sure branches have
  `2^Δ_I ≥ (1 + k γ_h^ζ)/4` (`limitI_fan`). Without (G1) the bound fails in the chain `s → t` with
  the one goal `{t}`, which attains the second bound (`limitI_chain_noG1`). The second bound, with
  or without (G1): `0 ≤ Δ_I ≤ ζ min(H₁, H₂) ld(1/γ_h)` (`limitI_persistent_height`).
* **(b)**: for goals that are sets of terminal states and plays of the lengths `T_i`,
  `2^I(s¹, s²) γ_h^(ζ min(T₁, T₂)) = 2^I(s¹) 2^I(s²)` and `Δ_I = ζ min(T₁, T₂) ld(1/γ_h)`
  (`limitI_terminal_real`). On a tree a complete play is its leaf, so complete plays of one
  length are goals of this kind.
* **(c)**: prefix events (`limitI_prefix_limit`, by (a)); the chain `s → t` with the goals `{s}`
  and `{t}`: `Δ_I = −ld(1 + γ_h^ζ) → −1` (`limitI_chain_singletons`). The statements at
  `γ_h = 1` on singleton goals are in the library file.

`paperIP_val_eq`: the paper's `I` is `ld ∑_g C(g)^ζ` with the library's `limitICap`.

It has no `sorry`.

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

variable {n : ℕ} {St Ar Ah Γ St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}

/-- The paper's `I` on the Round domain is `ld ∑_g C(g)^ζ` with the capability `limitICap`, by
definition.

* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions and the goal labels
  (implicit)
* `M`: the model
* `π`: the robot's policy
* `h`: the human
* `s`: the start state
* `γ`: the discount factor `γ_h`
* `ζ`: the exponent `ζ`

The result is `(paperIP γ ζ).val M π h s = ld ∑_g (limitICap γ M π h g s)^ζ`. -/
theorem paperIP_val_eq {M : RoundModel n St Ar Ah Γ ℝ} (π : St → FinDist ℝ Ar) (h : Fin n)
    (s : St) (γ ζ : ℝ) :
    (paperIP γ ζ).val M π h s
      = Real.logb 2 (((M.goals h).map fun g => limitICap γ M π h g s ^ ζ).sum) := rfl

/-- **Plan task 3.11 (b) over ℝ**: for goals that are sets of terminal states and every play from
`sⁱ` of length `T_i`, `2^I(s¹, s²) γ_h^(ζ min(T₁, T₂)) = 2^I(s¹) 2^I(s²)`, so
`Δ_I = ζ min(T₁, T₂) ld(1/γ_h)`. The positivity of the two sums replaces the paper's `ld 0 = −∞`.

* `n`: the number of humans
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: those of the first model (implicit)
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: those of the second model (implicit)
* `M₁`: the first model (implicit)
* `M₂`: the second model (implicit)
* `π₁`: the first model's robot policy (implicit)
* `π₂`: the second model's robot policy (implicit)
* `h`: the human (implicit)
* `hA₁`: `M₁.FormAdm π₁ h`
* `hA₂`: `M₂.FormAdm π₂ h`
* `hT₁`: `M₁.GoalsTerminal`
* `hT₂`: `M₂.GoalsTerminal`
* `s₁`: the first model's start state (implicit)
* `s₂`: the second model's start state (implicit)
* `T₁`: the length of the plays from `s₁` (implicit)
* `T₂`: the length of the plays from `s₂` (implicit)
* `hL₁`: `∀ (r : List St₁), M₁.IsPlay s₁ r → r.length = T₁`
* `hL₂`: `∀ (r : List St₂), M₂.IsPlay s₂ r → r.length = T₂`
* `γ`: the discount factor `γ_h` (implicit)
* `hγ`: `0 < γ`
* `ζ`: the exponent `ζ`
* `hS₁`: `0 < (List.map (fun g => (paperC γ).val M₁ π₁ h g s₁ ^ ζ) (M₁.goals h)).sum`
* `hS₂`: `0 < (List.map (fun g => (paperC γ).val M₂ π₂ h g s₂ ^ ζ) (M₂.goals h)).sum`

The result is the conjunction of the two equations. -/
theorem limitI_terminal_real {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ}
    {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ} {π₁ : St₁ → FinDist ℝ Ar₁} {π₂ : St₂ → FinDist ℝ Ar₂}
    {h : Fin n} (hA₁ : M₁.FormAdm π₁ h) (hA₂ : M₂.FormAdm π₂ h) (hT₁ : M₁.GoalsTerminal)
    (hT₂ : M₂.GoalsTerminal) {s₁ : St₁} {s₂ : St₂} {T₁ T₂ : ℕ}
    (hL₁ : ∀ r, M₁.IsPlay s₁ r → r.length = T₁) (hL₂ : ∀ r, M₂.IsPlay s₂ r → r.length = T₂)
    {γ : ℝ} (hγ : 0 < γ) (ζ : ℝ)
    (hS₁ : 0 < ((M₁.goals h).map fun g => (paperC γ).val M₁ π₁ h g s₁ ^ ζ).sum)
    (hS₂ : 0 < ((M₂.goals h).map fun g => (paperC γ).val M₂ π₂ h g s₂ ^ ζ).sum) :
    (2 : ℝ) ^ (paperIP γ ζ).val (M₁.prodStay M₂) (RoundModel.prodStayPolicy M₁ M₂ π₁ π₂) h
        (s₁, s₂) * γ ^ (ζ * (min T₁ T₂ : ℕ))
      = (2 : ℝ) ^ (paperIP γ ζ).val M₁ π₁ h s₁ * (2 : ℝ) ^ (paperIP γ ζ).val M₂ π₂ h s₂ ∧
    (paperIP γ ζ).val (M₁.prodStay M₂) (RoundModel.prodStayPolicy M₁ M₂ π₁ π₂) h (s₁, s₂)
        - (paperIP γ ζ).val M₁ π₁ h s₁ - (paperIP γ ζ).val M₂ π₂ h s₂
      = ζ * (min T₁ T₂ : ℕ) * Real.logb 2 (1 / γ) := by
  set S₁ := ((M₁.goals h).map fun g => (paperC γ).val M₁ π₁ h g s₁ ^ ζ).sum with hS₁def
  set S₂ := ((M₂.goals h).map fun g => (paperC γ).val M₂ π₂ h g s₂ ^ ζ).sum with hS₂def
  set S := (((M₁.prodStay M₂).goals h).map fun G => (paperC γ).val (M₁.prodStay M₂)
    (RoundModel.prodStayPolicy M₁ M₂ π₁ π₂) h G (s₁, s₂) ^ ζ).sum with hSdef
  set m : ℕ := min T₁ T₂
  have hc : 0 < γ ^ (ζ * (m : ℝ)) := Real.rpow_pos_of_pos hγ _
  have key : S * γ ^ (ζ * (m : ℝ)) = S₁ * S₂ := by
    rw [hSdef, hS₁def, hS₂def, ← limitI_sum_product, ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun G hG => ?_)
    obtain ⟨hg₁, hg₂⟩ := List.mem_product.1 hG
    have e := limitICap_prodStay_terminal hA₁ hA₂ hT₁ hT₂ hL₁ hL₂ hg₁ hg₂ γ
    have h0 : 0 ≤ limitICap γ (M₁.prodStay M₂) (RoundModel.prodStayPolicy M₁ M₂ π₁ π₂) h G
        (s₁, s₂) := by
      show 0 ≤ limitICap γ _ _ h (G.1, G.2) (s₁, s₂)
      rw [limitICap_prodStay hA₁ hA₂ hg₁ hg₂]
      exact limitI_expect_nonneg
        (RoundModel.limitI_restLawAux_isProb hA₁.1 hA₁.2.1 (hA₁.2.2 _ hg₁) _ s₁).1 fun _ =>
          limitI_expect_nonneg
            (RoundModel.limitI_restLawAux_isProb hA₂.1 hA₂.2.1 (hA₂.2.2 _ hg₂) _ s₂).1 fun _ =>
              limitIHit_nonneg hγ.le _ _
    show limitICap γ _ _ h G (s₁, s₂) ^ ζ * γ ^ (ζ * (m : ℝ))
      = limitICap γ M₁ π₁ h G.1 s₁ ^ ζ * limitICap γ M₂ π₂ h G.2 s₂ ^ ζ
    rw [mul_comm ζ, Real.rpow_mul hγ.le, Real.rpow_natCast, ← Real.mul_rpow h0 (pow_nonneg hγ.le _),
      e, Real.mul_rpow (limitICap_nonneg hA₁ hg₁ hγ.le s₁) (limitICap_nonneg hA₂ hg₂ hγ.le s₂)]
  have hS : 0 < S := by
    have := mul_pos hS₁ hS₂
    rw [← key] at this
    exact pos_of_mul_pos_left this hc.le
  refine ⟨?_, ?_⟩
  · show (2 : ℝ) ^ Real.logb 2 S * _ = (2 : ℝ) ^ Real.logb 2 S₁ * (2 : ℝ) ^ Real.logb 2 S₂
    rw [Real.rpow_logb (by norm_num) (by norm_num) hS,
      Real.rpow_logb (by norm_num) (by norm_num) hS₁,
      Real.rpow_logb (by norm_num) (by norm_num) hS₂, key]
  · show Real.logb 2 S - Real.logb 2 S₁ - Real.logb 2 S₂ = _
    have hl := congrArg (Real.logb 2) key
    rw [Real.logb_mul hS.ne' hc.ne', Real.logb_mul hS₁.ne' hS₂.ne',
      Real.logb_rpow_eq_mul_logb_of_pos hγ] at hl
    rw [one_div, Real.logb_inv]
    linarith

/-- **Plan task 3.11 (a), the first bound**: for absorbing goals under (G1) and plays of lengths at
most `H₁`, `H₂`, `0 ≤ Δ_I ≤ ld(1 + ζ (1 − γ_h) N min(H₁, H₂))` with `N` the number of pairs of
goals.

* `n`: the number of humans
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: those of the first model (implicit)
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: those of the second model (implicit)
* `M₁`: the first model (implicit)
* `M₂`: the second model (implicit)
* `π₁`: the first model's robot policy (implicit)
* `π₂`: the second model's robot policy (implicit)
* `hM₁`: `Adm (roundDomain ℝ) M₁ π₁`
* `hM₂`: `Adm (roundDomain ℝ) M₂ π₂`
* `hP₁`: `M₁.GoalsAbsorbing`
* `hP₂`: `M₂.GoalsAbsorbing`
* `h`: the human
* `s₁`: the first model's start state (implicit)
* `s₂`: the second model's start state (implicit)
* `H₁`: a bound on the lengths of the plays from `s₁` (implicit)
* `H₂`: a bound on the lengths of the plays from `s₂` (implicit)
* `hH₁`: `∀ (r : List St₁), M₁.IsPlay s₁ r → r.length ≤ H₁`
* `hH₂`: `∀ (r : List St₂), M₂.IsPlay s₂ r → r.length ≤ H₂`
* `γ`: the discount factor `γ_h` (implicit)
* `hγ0`: `0 < γ`
* `hγ1`: `γ ≤ 1`
* `ζ`: the exponent `ζ` (implicit)
* `hζ`: `1 ≤ ζ`

The result is the conjunction of the two bounds. -/
theorem limitI_persistent_bound {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ}
    {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ} {π₁ : St₁ → FinDist ℝ Ar₁} {π₂ : St₂ → FinDist ℝ Ar₂}
    (hM₁ : Adm (roundDomain ℝ) M₁ π₁) (hM₂ : Adm (roundDomain ℝ) M₂ π₂)
    (hP₁ : M₁.GoalsAbsorbing) (hP₂ : M₂.GoalsAbsorbing) (h : Fin n) {s₁ : St₁} {s₂ : St₂}
    {H₁ H₂ : ℕ} (hH₁ : ∀ r, M₁.IsPlay s₁ r → r.length ≤ H₁)
    (hH₂ : ∀ r, M₂.IsPlay s₂ r → r.length ≤ H₂) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {ζ : ℝ} (hζ : 1 ≤ ζ) :
    0 ≤ limitIDefect (paperIP γ ζ) M₁ π₁ M₂ π₂ h s₁ s₂ ∧
    limitIDefect (paperIP γ ζ) M₁ π₁ M₂ π₂ h s₁ s₂
      ≤ Real.logb 2 (1 + ζ * (1 - γ) * ((M₁.goals h).length * (M₂.goals h).length : ℕ)
        * (min H₁ H₂ : ℕ)) := by
  have hA₁ : M₁.FormAdm π₁ h := ⟨hM₁.1.form, hM₁.2, fun g hg => hM₁.1.cond_joint h g hg⟩
  have hA₂ : M₂.FormAdm π₂ h := ⟨hM₂.1.form, hM₂.2, fun g hg => hM₂.1.cond_joint h g hg⟩
  set S₁ := ((M₁.goals h).map fun g => limitICap γ M₁ π₁ h g s₁ ^ ζ).sum with hS₁
  set S₂ := ((M₂.goals h).map fun g => limitICap γ M₂ π₂ h g s₂ ^ ζ).sum with hS₂
  set S := (((M₁.prodStay M₂).goals h).map fun G => limitICap γ (M₁.prodStay M₂)
    (RoundModel.prodStayPolicy M₁ M₂ π₁ π₂) h G (s₁, s₂) ^ ζ).sum with hS
  set X : ℝ := ζ * (1 - γ) * ((M₁.goals h).length * (M₂.goals h).length : ℕ) * (min H₁ H₂ : ℕ)
    with hX
  have hX0 : 0 ≤ X := by
    have : 0 ≤ 1 - γ := by linarith
    positivity
  have h1₁ : 1 ≤ S₁ := by
    obtain ⟨g, hg, ht⟩ := hM₁.1.coverage h s₁
    exact limitI_count_ge_one hA₁ hg ht hγ0.le ζ
  have h1₂ : 1 ≤ S₂ := by
    obtain ⟨g, hg, ht⟩ := hM₂.1.coverage h s₂
    exact limitI_count_ge_one hA₂ hg ht hγ0.le ζ
  have hlow := (limitI_count_lower hA₁ hA₂ hP₁ hP₂ hH₁ hH₂ hγ0.le hγ1 (ζ := ζ)
    (by linarith)).1
  have hup : S ≤ S₁ * S₂ + X := by
    have e : S₁ * S₂ + X = (((M₁.goals h).product (M₂.goals h)).map fun G =>
        limitICap γ M₁ π₁ h G.1 s₁ ^ ζ * limitICap γ M₂ π₂ h G.2 s₂ ^ ζ
          + ζ * ((1 - γ) * (min H₁ H₂ : ℕ))).sum := by
      have hlen : ((M₁.goals h).product (M₂.goals h)).length
          = (M₁.goals h).length * (M₂.goals h).length := List.length_product _ _
      rw [List.sum_map_add, limitI_sum_const, hlen, hS₁, hS₂, ← limitI_sum_product, hX]
      push_cast
      ring
    rw [e]
    refine List.sum_le_sum fun G hG => ?_
    obtain ⟨hg₁, hg₂⟩ := List.mem_product.1 hG
    have b := (limitICap_prodStay_persistent hA₁ hA₂ hP₁ hP₂ hH₁ hH₂ hg₁ hg₂ hγ0.le hγ1).2.1
    have c₁0 := limitICap_nonneg hA₁ hg₁ hγ0.le s₁
    have c₂0 := limitICap_nonneg hA₂ hg₂ hγ0.le s₂
    have lo := (limitICap_prodStay_persistent hA₁ hA₂ hP₁ hP₂ hH₁ hH₂ hg₁ hg₂ hγ0.le hγ1).1
    have one := limitICap_prodStay_le_one hA₁ hA₂ hg₁ hg₂ hγ0.le hγ1 s₁ s₂
    have key := limitI_rpow_sub_le (mul_nonneg c₁0 c₂0) lo one hζ
    show limitICap γ _ _ h (G.1, G.2) (s₁, s₂) ^ ζ ≤ _
    rw [Real.mul_rpow c₁0 c₂0] at key
    have hζ0 : 0 ≤ ζ := by linarith
    have : ζ * (limitICap γ (M₁.prodStay M₂) (RoundModel.prodStayPolicy M₁ M₂ π₁ π₂) h (G.1, G.2)
        (s₁, s₂) - limitICap γ M₁ π₁ h G.1 s₁ * limitICap γ M₂ π₂ h G.2 s₂)
        ≤ ζ * ((1 - γ) * (min H₁ H₂ : ℕ)) := mul_le_mul_of_nonneg_left (by linarith) hζ0
    linarith
  have hP : 0 < S₁ * S₂ := by positivity
  have hSpos : 0 < S := lt_of_lt_of_le hP hlow
  have hΔ : limitIDefect (paperIP γ ζ) M₁ π₁ M₂ π₂ h s₁ s₂ = Real.logb 2 (S / (S₁ * S₂)) := by
    show Real.logb 2 S - Real.logb 2 S₁ - Real.logb 2 S₂ = _
    rw [Real.logb_div hSpos.ne' hP.ne', Real.logb_mul (by positivity) (by positivity)]
    ring
  rw [hΔ]
  refine ⟨Real.logb_nonneg one_lt_two ((one_le_div hP).2 hlow), ?_⟩
  refine Real.logb_le_logb_of_le one_lt_two (div_pos hSpos hP) ?_
  rw [div_le_iff₀ hP]
  have : X ≤ X * (S₁ * S₂) := le_mul_of_one_le_right hX0 (one_le_mul_of_one_le_of_one_le h1₁ h1₂)
  nlinarith

/-- **Plan task 3.11 (a), the second bound**, with or without (G1):
`0 ≤ Δ_I ≤ ζ min(H₁, H₂) ld(1/γ_h)`. The positivity of the two sums replaces the paper's
`ld 0 = −∞`.

* `n`: the number of humans
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: those of the first model (implicit)
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: those of the second model (implicit)
* `M₁`: the first model (implicit)
* `M₂`: the second model (implicit)
* `π₁`: the first model's robot policy (implicit)
* `π₂`: the second model's robot policy (implicit)
* `h`: the human (implicit)
* `hA₁`: `M₁.FormAdm π₁ h`
* `hA₂`: `M₂.FormAdm π₂ h`
* `hP₁`: `M₁.GoalsAbsorbing`
* `hP₂`: `M₂.GoalsAbsorbing`
* `s₁`: the first model's start state (implicit)
* `s₂`: the second model's start state (implicit)
* `H₁`: a bound on the lengths of the plays from `s₁` (implicit)
* `H₂`: a bound on the lengths of the plays from `s₂` (implicit)
* `hH₁`: `∀ (r : List St₁), M₁.IsPlay s₁ r → r.length ≤ H₁`
* `hH₂`: `∀ (r : List St₂), M₂.IsPlay s₂ r → r.length ≤ H₂`
* `γ`: the discount factor `γ_h` (implicit)
* `hγ0`: `0 < γ`
* `hγ1`: `γ ≤ 1`
* `ζ`: the exponent `ζ` (implicit)
* `hζ`: `1 ≤ ζ`
* `hS₁`: `0 < (List.map (fun g => (paperC γ).val M₁ π₁ h g s₁ ^ ζ) (M₁.goals h)).sum`
* `hS₂`: `0 < (List.map (fun g => (paperC γ).val M₂ π₂ h g s₂ ^ ζ) (M₂.goals h)).sum`

The result is the conjunction of the two bounds. -/
theorem limitI_persistent_height {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ}
    {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ} {π₁ : St₁ → FinDist ℝ Ar₁} {π₂ : St₂ → FinDist ℝ Ar₂}
    {h : Fin n} (hA₁ : M₁.FormAdm π₁ h) (hA₂ : M₂.FormAdm π₂ h)
    (hP₁ : M₁.GoalsAbsorbing) (hP₂ : M₂.GoalsAbsorbing) {s₁ : St₁} {s₂ : St₂}
    {H₁ H₂ : ℕ} (hH₁ : ∀ r, M₁.IsPlay s₁ r → r.length ≤ H₁)
    (hH₂ : ∀ r, M₂.IsPlay s₂ r → r.length ≤ H₂) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {ζ : ℝ} (hζ : 1 ≤ ζ)
    (hS₁ : 0 < ((M₁.goals h).map fun g => (paperC γ).val M₁ π₁ h g s₁ ^ ζ).sum)
    (hS₂ : 0 < ((M₂.goals h).map fun g => (paperC γ).val M₂ π₂ h g s₂ ^ ζ).sum) :
    0 ≤ limitIDefect (paperIP γ ζ) M₁ π₁ M₂ π₂ h s₁ s₂ ∧
    limitIDefect (paperIP γ ζ) M₁ π₁ M₂ π₂ h s₁ s₂
      ≤ ζ * (min H₁ H₂ : ℕ) * Real.logb 2 (1 / γ) := by
  obtain ⟨hlow, hup⟩ := limitI_count_lower hA₁ hA₂ hP₁ hP₂ hH₁ hH₂ hγ0.le hγ1 (ζ := ζ)
    (by linarith)
  set S₁ := ((M₁.goals h).map fun g => limitICap γ M₁ π₁ h g s₁ ^ ζ).sum
  set S₂ := ((M₂.goals h).map fun g => limitICap γ M₂ π₂ h g s₂ ^ ζ).sum
  set S := (((M₁.prodStay M₂).goals h).map fun G => limitICap γ (M₁.prodStay M₂)
    (RoundModel.prodStayPolicy M₁ M₂ π₁ π₂) h G (s₁, s₂) ^ ζ).sum
  have hS₁' : 0 < S₁ := hS₁
  have hS₂' : 0 < S₂ := hS₂
  have hP : 0 < S₁ * S₂ := mul_pos hS₁' hS₂'
  have hSpos : 0 < S := lt_of_lt_of_le hP hlow
  have hc : 0 < γ ^ (ζ * ((min H₁ H₂ : ℕ) : ℝ)) := Real.rpow_pos_of_pos hγ0 _
  have hΔ : limitIDefect (paperIP γ ζ) M₁ π₁ M₂ π₂ h s₁ s₂ = Real.logb 2 (S / (S₁ * S₂)) := by
    show Real.logb 2 S - Real.logb 2 S₁ - Real.logb 2 S₂ = _
    rw [Real.logb_div hSpos.ne' hP.ne', Real.logb_mul hS₁'.ne' hS₂'.ne']
    ring
  rw [hΔ]
  refine ⟨Real.logb_nonneg one_lt_two ((one_le_div hP).2 hlow), ?_⟩
  have hl := Real.logb_le_logb_of_le one_lt_two (mul_pos hSpos hc) hup
  rw [Real.logb_mul hSpos.ne' hc.ne', Real.logb_rpow_eq_mul_logb_of_pos hγ0] at hl
  rw [Real.logb_div hSpos.ne' hP.ne', one_div, Real.logb_inv]
  linarith

/-- **Plan task 3.11 (a) without (G1)**: the chain `s → t` with the one goal `{t}` has absorbing
goals, fails (G1), has plays of length at most 1, attains the second bound `Δ_I = ζ ld(1/γ_h)`, and
exceeds the first bound, for `0 < γ_h < 1` and `ζ ≥ 1`.

* `γ`: the discount factor `γ_h` (implicit)
* `hγ0`: `0 < γ`
* `hγ1`: `γ < 1`
* `ζ`: the exponent `ζ` (implicit)
* `hζ`: `1 ≤ ζ`

The result is the conjunction of the five facts. -/
theorem limitI_chain_noG1 {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {ζ : ℝ} (hζ : 1 ≤ ζ) :
    (twoStateModel ℝ [.tOnly]).GoalsAbsorbing ∧ ¬ (twoStateModel ℝ [.tOnly]).WF ∧
    (∀ r, (twoStateModel ℝ [.tOnly]).IsPlay .s r → r.length ≤ 1) ∧
    limitIDefect (paperIP γ ζ) (twoStateModel ℝ [.tOnly]) unitPolicy
        (twoStateModel ℝ [.tOnly]) unitPolicy 0 .s .s
      = ζ * ((min 1 1 : ℕ) : ℝ) * Real.logb 2 (1 / γ) ∧
    Real.logb 2 (1 + ζ * (1 - γ) * (((([TwoStateGoal.tOnly]).length * [TwoStateGoal.tOnly].length
        : ℕ)) : ℝ) * ((min 1 1 : ℕ) : ℝ))
      < limitIDefect (paperIP γ ζ) (twoStateModel ℝ [.tOnly]) unitPolicy
        (twoStateModel ℝ [.tOnly]) unitPolicy 0 .s .s := by
  have hΔ : limitIDefect (paperIP γ ζ) (twoStateModel ℝ [.tOnly]) unitPolicy
      (twoStateModel ℝ [.tOnly]) unitPolicy 0 .s .s = ζ * Real.logb 2 (1 / γ) := by
    show Real.logb 2 (([TwoStateGoal.tOnly].product [TwoStateGoal.tOnly]).map fun G =>
        limitICap γ _ _ 0 G (TwoStateSt.s, TwoStateSt.s) ^ ζ).sum
      - Real.logb 2 (([TwoStateGoal.tOnly].map fun g =>
        limitICap γ (twoStateModel ℝ [.tOnly]) unitPolicy 0 g .s ^ ζ).sum)
      - Real.logb 2 (([TwoStateGoal.tOnly].map fun g =>
        limitICap γ (twoStateModel ℝ [.tOnly]) unitPolicy 0 g .s ^ ζ).sum) = _
    have e1 : ([TwoStateGoal.tOnly].product [TwoStateGoal.tOnly]) = [(.tOnly, .tOnly)] := rfl
    rw [e1]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show ((TwoStateGoal.tOnly, TwoStateGoal.tOnly) : TwoStateGoal × TwoStateGoal)
      = (TwoStateGoal.tOnly, TwoStateGoal.tOnly) from rfl,
      limitI_twoState_capPair _ _ 0 (List.mem_singleton_self _) (List.mem_singleton_self _),
      limitI_twoState_cap]
    have h1 : limitIHit γ (limitIPairT (twoStateTarget .tOnly) (twoStateTarget .tOnly))
        [(TwoStateSt.s, TwoStateSt.s), (.t, .t)] = γ := by
      simp [limitIHit, limitIPairT, twoStateTarget, List.findIdx?_cons]
    have h2 : limitIHit γ (twoStateTarget .tOnly) [TwoStateSt.s, .t] = γ := by
      simp [limitIHit, twoStateTarget, List.findIdx?_cons]
    rw [h1, h2, Real.logb_rpow_eq_mul_logb_of_pos hγ0, one_div, Real.logb_inv]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h g hg x hx hxt
    cases x <;> simp_all [twoStateModel, twoStateTarget]
  · intro hW
    obtain ⟨g, hg, hgs⟩ := hW.coverage 0 .s
    simp only [twoStateModel, List.mem_singleton] at hg
    subst hg
    exact absurd hgs (by decide)
  · intro r hr
    rcases r with _ | ⟨x, r⟩
    · simp
    · obtain ⟨_, ⟨_, _, _, _, hx⟩, hr⟩ := hr
      obtain rfl := FinDist.Charges.of_pure hx
      rcases r with _ | ⟨y, r⟩
      · simp
      · exact absurd hr.1 (by simp [twoStateModel])
  · rw [hΔ]
    simp
  · rw [hΔ]
    simp only [List.length_singleton, mul_one, Nat.cast_one, min_self]
    have hlt : 1 + ζ * (1 - γ) < (1 / γ) ^ ζ := by
      have hs : -1 ≤ 1 / γ - 1 := by
        have : 0 < 1 / γ := by positivity
        linarith
      have key := one_add_mul_self_le_rpow_one_add hs hζ
      rw [add_sub_cancel] at key
      have : 1 - γ < 1 / γ - 1 := by
        rw [div_sub_one hγ0.ne', lt_div_iff₀ hγ0]
        nlinarith
      have hζ0 : 0 < ζ := by linarith
      nlinarith
    have hpos : 0 < 1 + ζ * (1 - γ) := by
      have : 0 < 1 - γ := by linarith
      positivity
    calc Real.logb 2 (1 + ζ * (1 - γ)) < Real.logb 2 ((1 / γ) ^ ζ) :=
          Real.logb_lt_logb one_lt_two hpos hlt
      _ = ζ * Real.logb 2 (1 / γ) := Real.logb_rpow_eq_mul_logb_of_pos (by positivity)

open Filter Topology in
/-- **Plan task 3.11 (a), the limit**: under the hypotheses of the first bound, `Δ_I = 0` at
`γ_h = 1` and `Δ_I → 0` as `γ_h → 1` from below.

* `n`: the number of humans
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: those of the first model (implicit)
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: those of the second model (implicit)
* `M₁`: the first model (implicit)
* `M₂`: the second model (implicit)
* `π₁`: the first model's robot policy (implicit)
* `π₂`: the second model's robot policy (implicit)
* `hM₁`: `Adm (roundDomain ℝ) M₁ π₁`
* `hM₂`: `Adm (roundDomain ℝ) M₂ π₂`
* `hP₁`: `M₁.GoalsAbsorbing`
* `hP₂`: `M₂.GoalsAbsorbing`
* `h`: the human
* `s₁`: the first model's start state (implicit)
* `s₂`: the second model's start state (implicit)
* `H₁`: a bound on the lengths of the plays from `s₁` (implicit)
* `H₂`: a bound on the lengths of the plays from `s₂` (implicit)
* `hH₁`: `∀ (r : List St₁), M₁.IsPlay s₁ r → r.length ≤ H₁`
* `hH₂`: `∀ (r : List St₂), M₂.IsPlay s₂ r → r.length ≤ H₂`
* `ζ`: the exponent `ζ` (implicit)
* `hζ`: `1 ≤ ζ`

The result is the conjunction of the value and the limit. -/
theorem limitI_persistent_limit {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ}
    {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ} {π₁ : St₁ → FinDist ℝ Ar₁} {π₂ : St₂ → FinDist ℝ Ar₂}
    (hM₁ : Adm (roundDomain ℝ) M₁ π₁) (hM₂ : Adm (roundDomain ℝ) M₂ π₂)
    (hP₁ : M₁.GoalsAbsorbing) (hP₂ : M₂.GoalsAbsorbing) (h : Fin n) {s₁ : St₁} {s₂ : St₂}
    {H₁ H₂ : ℕ} (hH₁ : ∀ r, M₁.IsPlay s₁ r → r.length ≤ H₁)
    (hH₂ : ∀ r, M₂.IsPlay s₂ r → r.length ≤ H₂) {ζ : ℝ} (hζ : 1 ≤ ζ) :
    limitIDefect (paperIP 1 ζ) M₁ π₁ M₂ π₂ h s₁ s₂ = 0 ∧
    Tendsto (fun γ => limitIDefect (paperIP γ ζ) M₁ π₁ M₂ π₂ h s₁ s₂) (𝓝[<] 1) (𝓝 0) := by
  set c : ℝ := ζ * ((M₁.goals h).length * (M₂.goals h).length : ℕ) * (min H₁ H₂ : ℕ)
  have hb : ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
      0 ≤ limitIDefect (paperIP γ ζ) M₁ π₁ M₂ π₂ h s₁ s₂ ∧
      limitIDefect (paperIP γ ζ) M₁ π₁ M₂ π₂ h s₁ s₂ ≤ Real.logb 2 (1 + c * (1 - γ)) := by
    intro γ hγ0 hγ1
    obtain ⟨b1, b2⟩ := limitI_persistent_bound hM₁ hM₂ hP₁ hP₂ h hH₁ hH₂ hγ0 hγ1 hζ
    refine ⟨b1, b2.trans_eq ?_⟩
    congr 1
    ring
  refine ⟨?_, ?_⟩
  · obtain ⟨b1, b2⟩ := hb 1 one_pos le_rfl
    simp only [sub_self, mul_zero, add_zero, Real.logb_one] at b2
    exact le_antisymm b2 b1
  · have hg : Tendsto (fun γ : ℝ => Real.logb 2 (1 + c * (1 - γ))) (𝓝[<] 1) (𝓝 0) := by
      have hc : ContinuousAt (fun γ : ℝ => Real.logb 2 (1 + c * (1 - γ))) 1 := by
        unfold Real.logb
        have h1 : ContinuousAt (fun γ : ℝ => 1 + c * (1 - γ)) 1 := by fun_prop
        exact (h1.log (by norm_num)).div_const _
      have := hc.tendsto
      simp only [sub_self, mul_zero, add_zero, Real.logb_one] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    have hev : ∀ᶠ γ in 𝓝[<] (1 : ℝ), 0 < γ ∧ γ ≤ 1 := by
      have h1 : ∀ᶠ γ in 𝓝[<] (1 : ℝ), γ < 1 := self_mem_nhdsWithin
      have h2 : ∀ᶠ γ in 𝓝[<] (1 : ℝ), 0 < γ :=
        eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds one_pos)
      filter_upwards [h1, h2] with γ hγ1 hγ0 using ⟨hγ0, hγ1.le⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
    · filter_upwards [hev] with γ hγ using (hb γ hγ.1 hγ.2).1
    · filter_upwards [hev] with γ hγ using (hb γ hγ.1 hγ.2).2

open Filter Topology in
/-- **Plan task 3.11 (c), the chain with singleton goals**: in the chain `s → t` with the goals
`{s}` and `{t}` (the model `B`), `Δ_I = −ld(1 + γ_h^ζ)` for `γ_h > 0`, which tends to `−1` as
`γ_h → 1` from below.

* `ζ`: the exponent `ζ` (implicit)
* `hζ`: `0 < ζ`

The result is the conjunction of the value and the limit. -/
theorem limitI_chain_singletons {ζ : ℝ} (hζ : 0 < ζ) :
    (∀ γ : ℝ, 0 < γ → limitIDefect (paperIP γ ζ) (twoStateB ℝ) unitPolicy (twoStateB ℝ)
      unitPolicy 0 .s .s = -Real.logb 2 (1 + γ ^ ζ)) ∧
    Tendsto (fun γ => limitIDefect (paperIP γ ζ) (twoStateB ℝ) unitPolicy (twoStateB ℝ)
      unitPolicy 0 .s .s) (𝓝[<] 1) (𝓝 (-1)) := by
  have hΔ : ∀ γ : ℝ, 0 < γ → limitIDefect (paperIP γ ζ) (twoStateB ℝ) unitPolicy (twoStateB ℝ)
      unitPolicy 0 .s .s = -Real.logb 2 (1 + γ ^ ζ) := by
    intro γ hγ0
    show Real.logb 2 (([TwoStateGoal.sOnly, .tOnly].product [TwoStateGoal.sOnly, .tOnly]).map
        fun G => limitICap γ _ _ 0 G (TwoStateSt.s, TwoStateSt.s) ^ ζ).sum
      - Real.logb 2 (([TwoStateGoal.sOnly, .tOnly].map fun g =>
        limitICap γ (twoStateB ℝ) unitPolicy 0 g .s ^ ζ).sum)
      - Real.logb 2 (([TwoStateGoal.sOnly, .tOnly].map fun g =>
        limitICap γ (twoStateB ℝ) unitPolicy 0 g .s ^ ζ).sum) = _
    have e1 : ([TwoStateGoal.sOnly, .tOnly].product [TwoStateGoal.sOnly, .tOnly])
        = [(.sOnly, .sOnly), (.sOnly, .tOnly), (.tOnly, .sOnly), (.tOnly, .tOnly)] := rfl
    rw [e1]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [limitI_twoState_capPair _ _ 0 (by simp) (by simp),
      limitI_twoState_capPair _ _ 0 (by simp) (by simp),
      limitI_twoState_capPair _ _ 0 (by simp) (by simp),
      limitI_twoState_capPair _ _ 0 (by simp) (by simp),
      limitI_twoState_cap, limitI_twoState_cap]
    simp only [limitIHit, limitIPairT, twoStateTarget, List.findIdx?_cons, List.findIdx?_nil]
    simp [Real.zero_rpow hζ.ne']
  refine ⟨hΔ, ?_⟩
  have hc : ContinuousAt (fun γ : ℝ => -Real.logb 2 (1 + γ ^ ζ)) 1 := by
    unfold Real.logb
    have h1 : ContinuousAt (fun γ : ℝ => 1 + γ ^ ζ) 1 :=
      continuousAt_const.add (Real.continuousAt_rpow_const 1 ζ (Or.inl one_ne_zero))
    exact ((h1.log (by norm_num)).div_const _).neg
  have ht := hc.tendsto
  have e : -Real.logb 2 (1 + (1 : ℝ) ^ ζ) = -1 := by
    rw [Real.one_rpow]
    norm_num
  rw [e] at ht
  refine (tendsto_nhdsWithin_of_tendsto_nhds ht).congr' ?_
  have h2 : ∀ᶠ γ in 𝓝[<] (1 : ℝ), 0 < γ :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds one_pos)
  filter_upwards [h2] with γ hγ using (hΔ γ hγ).symm

/-- **Plan task 3.11 (a), the limit is not uniform**: for `0 < γ_h < 1`, `ζ ≥ 1` and `k ≥ 1` there
is a fan of `k` sure branches in the Round domain with absorbing goals whose product with itself has
`2^Δ_I ≥ (1 + k γ_h^ζ)/4` at the pair of roots (the proof takes for `m` the least with
`k γ_h^(ζ (m + 1)) ≤ 1`).

* `γ`: the discount factor `γ_h` (implicit)
* `hγ0`: `0 < γ`
* `hγ1`: `γ < 1`
* `ζ`: the exponent `ζ` (implicit)
* `hζ`: `1 ≤ ζ`
* `k`: the number of branches (implicit)
* `hk`: `1 ≤ k`

The result is the existence of `m`. -/
theorem limitI_fan {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {ζ : ℝ} (hζ : 1 ≤ ζ) {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ m : ℕ, (limitIFan ℝ k m).WF ∧ (limitIFan ℝ k m).GoalsAbsorbing ∧
      (1 + k * γ ^ ζ) / 4 ≤ (2 : ℝ) ^ limitIDefect (paperIP γ ζ) (limitIFan ℝ k m) unitPolicy
        (limitIFan ℝ k m) unitPolicy 0 .root .root := by
  set y : ℝ := γ ^ ζ with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hγ0 ζ
  have hy1 : y < 1 := Real.rpow_lt_one hγ0.le hγ1 (by linarith)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hex : ∃ m : ℕ, (k : ℝ) * y ^ (m + 1) ≤ 1 := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / k) hy1
    refine ⟨m, ?_⟩
    have : y ^ (m + 1) ≤ y ^ m := pow_le_pow_of_le_one hy0.le hy1.le (by omega)
    have h2 : (k : ℝ) * y ^ m < 1 := by
      rw [lt_div_iff₀ (by positivity)] at hm
      linarith
    nlinarith
  classical
  set m := Nat.find hex with hm
  have hm1 : (k : ℝ) * y ^ (m + 1) ≤ 1 := Nat.find_spec hex
  have hm2 : 1 ≤ (k : ℝ) * y ^ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0]; simpa using hk'
    · have := Nat.find_min hex (show m - 1 < m by omega)
      rw [show m - 1 + 1 = m by omega] at this
      linarith
  refine ⟨m, limitIFan_wf hk m, limitIFan_absorbing k m, ?_⟩
  set c : ℝ := y ^ (m + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  have hcap : ∀ g : Option ℕ, (if g = none then (1 : ℝ) else γ ^ (m + 1)) ^ ζ
      = c + (1 - c) * (if g = none then 1 else 0) := by
    intro g
    have e : ((γ ^ (m + 1) : ℝ)) ^ ζ = c := by
      rw [hc, hy, ← Real.rpow_natCast, ← Real.rpow_mul hγ0.le, mul_comm,
        Real.rpow_mul hγ0.le, Real.rpow_natCast]
    split_ifs <;> simp [e]
  have hpair : ∀ g₁ g₂ : Option ℕ,
      (if g₁ = none ∧ g₂ = none then (1 : ℝ) else γ ^ (m + 1)) ^ ζ
        = c + (1 - c) * ((if g₁ = none then 1 else 0) * (if g₂ = none then 1 else 0)) := by
    intro g₁ g₂
    have e : ((γ ^ (m + 1) : ℝ)) ^ ζ = c := by
      rw [hc, hy, ← Real.rpow_natCast, ← Real.rpow_mul hγ0.le, mul_comm,
        Real.rpow_mul hγ0.le, Real.rpow_natCast]
    by_cases h1 : g₁ = none <;> by_cases h2 : g₂ = none <;> simp [h1, h2, e]
  set l : List (Option ℕ) := none :: (List.range k).map some with hl
  have hδ : (l.map fun g => if g = none then (1 : ℝ) else 0).sum = 1 := by
    have e : ((fun g : Option ℕ => if g = none then (1 : ℝ) else 0) ∘ some) = fun _ => 0 := by
      funext x
      simp
    simp only [hl, List.map_cons, List.sum_cons, List.map_map, e]
    simp
  have hlen : (l.length : ℝ) = k + 1 := by simp [hl]
  have hS : ((limitIFan ℝ k m).goals 0).map (fun g =>
      limitICap γ (limitIFan ℝ k m) unitPolicy 0 g .root ^ ζ) = l.map fun g =>
        c + (1 - c) * (if g = none then 1 else 0) := by
    refine List.map_congr_left fun g _ => ?_
    rw [limitIFan_cap, hcap]
  have hSv : (((limitIFan ℝ k m).goals 0).map (fun g =>
      limitICap γ (limitIFan ℝ k m) unitPolicy 0 g .root ^ ζ)).sum = 1 + k * c := by
    rw [hS, List.sum_map_add, limitI_sum_const, List.sum_map_mul_left, hδ, hlen]
    ring
  have hP : (((limitIFan ℝ k m).prodStay (limitIFan ℝ k m)).goals 0).map (fun G =>
      limitICap γ ((limitIFan ℝ k m).prodStay (limitIFan ℝ k m))
        (RoundModel.prodStayPolicy (limitIFan ℝ k m) (limitIFan ℝ k m) unitPolicy unitPolicy)
        0 G (.root, .root) ^ ζ) = (l.product l).map fun G =>
          c + (1 - c) * ((if G.1 = none then 1 else 0) * (if G.2 = none then 1 else 0)) := by
    refine List.map_congr_left fun G hG => ?_
    obtain ⟨hg₁, hg₂⟩ := List.mem_product.1 hG
    show limitICap γ _ _ 0 (G.1, G.2) _ ^ ζ = _
    rw [limitIFan_capPair hk m 0 hg₁ hg₂, hpair]
  have hPv : ((((limitIFan ℝ k m).prodStay (limitIFan ℝ k m)).goals 0).map (fun G =>
      limitICap γ ((limitIFan ℝ k m).prodStay (limitIFan ℝ k m))
        (RoundModel.prodStayPolicy (limitIFan ℝ k m) (limitIFan ℝ k m) unitPolicy unitPolicy)
        0 G (.root, .root) ^ ζ)).sum = c * (k + 1) ^ 2 + (1 - c) := by
    rw [hP, List.sum_map_add, limitI_sum_const, List.sum_map_mul_left,
      limitI_sum_product l l (fun g => if g = none then (1 : ℝ) else 0)
        (fun g => if g = none then (1 : ℝ) else 0), hδ]
    have hpl : (l.product l).length = l.length * l.length := List.length_product _ _
    rw [hpl]
    push_cast
    rw [hlen]
    ring
  have hS0 : 0 < 1 + (k : ℝ) * c := by positivity
  have hc1 : c ≤ 1 := by nlinarith
  have hP0 : 0 < c * ((k : ℝ) + 1) ^ 2 + (1 - c) := by
    have : c ≤ c * ((k : ℝ) + 1) ^ 2 := le_mul_of_one_le_right hc0 (by nlinarith)
    linarith
  have hD : (2 : ℝ) ^ limitIDefect (paperIP γ ζ) (limitIFan ℝ k m) unitPolicy
      (limitIFan ℝ k m) unitPolicy 0 .root .root
        = (c * (k + 1) ^ 2 + (1 - c)) / ((1 + k * c) * (1 + k * c)) := by
    unfold limitIDefect
    rw [paperIP_val_eq, paperIP_val_eq, hSv, hPv, Real.rpow_sub two_pos, Real.rpow_sub two_pos,
      Real.rpow_logb two_pos (by norm_num) hP0, Real.rpow_logb two_pos (by norm_num) hS0,
      div_div]
  rw [hD, le_div_iff₀ (by positivity)]
  have hu1 : (k : ℝ) * c ≤ 1 := hm1
  have hu0 : y ≤ (k : ℝ) * c := by
    rw [hc, pow_succ]
    nlinarith
  have hsq : (1 + k * c) * (1 + k * c) ≤ 4 := by nlinarith
  have hnum : 1 + k * y ≤ c * (k + 1) ^ 2 + (1 - c) := by nlinarith
  have hky : 0 ≤ 1 + (k : ℝ) * y := by positivity
  calc (1 + k * y) / 4 * ((1 + k * c) * (1 + k * c)) ≤ (1 + k * y) / 4 * 4 := by
        gcongr
    _ = 1 + k * y := by ring
    _ ≤ _ := hnum

open Filter Topology in
/-- **Plan task 3.11 (c), prefix events**: if every goal is the set of states reachable from some
state (on a tree, the plays that pass through it), (a) applies: `Δ_I = 0` at `γ_h = 1` and `Δ_I → 0`
as `γ_h → 1` from below.

* `n`: the number of humans
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`: those of the first model (implicit)
* `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: those of the second model (implicit)
* `M₁`: the first model (implicit)
* `M₂`: the second model (implicit)
* `π₁`: the first model's robot policy (implicit)
* `π₂`: the second model's robot policy (implicit)
* `hM₁`: `Adm (roundDomain ℝ) M₁ π₁`
* `hM₂`: `Adm (roundDomain ℝ) M₂ π₂`
* `hX₁`: every listed goal of the first model is the set of the states reachable from some state
* `hX₂`: every listed goal of the second model is the set of the states reachable from some state
* `h`: the human
* `s₁`: the first model's start state (implicit)
* `s₂`: the second model's start state (implicit)
* `H₁`: a bound on the lengths of the plays from `s₁` (implicit)
* `H₂`: a bound on the lengths of the plays from `s₂` (implicit)
* `hH₁`: `∀ (r : List St₁), M₁.IsPlay s₁ r → r.length ≤ H₁`
* `hH₂`: `∀ (r : List St₂), M₂.IsPlay s₂ r → r.length ≤ H₂`
* `ζ`: the exponent `ζ` (implicit)
* `hζ`: `1 ≤ ζ`

The result is the conjunction of the value and the limit. -/
theorem limitI_prefix_limit {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ}
    {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ} {π₁ : St₁ → FinDist ℝ Ar₁} {π₂ : St₂ → FinDist ℝ Ar₂}
    (hM₁ : Adm (roundDomain ℝ) M₁ π₁) (hM₂ : Adm (roundDomain ℝ) M₂ π₂)
    (hX₁ : ∀ h, ∀ g ∈ M₁.goals h, ∃ x, ∀ s, M₁.target g s = true ↔ M₁.Reaches x s)
    (hX₂ : ∀ h, ∀ g ∈ M₂.goals h, ∃ x, ∀ s, M₂.target g s = true ↔ M₂.Reaches x s)
    (h : Fin n) {s₁ : St₁} {s₂ : St₂} {H₁ H₂ : ℕ}
    (hH₁ : ∀ r, M₁.IsPlay s₁ r → r.length ≤ H₁) (hH₂ : ∀ r, M₂.IsPlay s₂ r → r.length ≤ H₂)
    {ζ : ℝ} (hζ : 1 ≤ ζ) :
    limitIDefect (paperIP 1 ζ) M₁ π₁ M₂ π₂ h s₁ s₂ = 0 ∧
    Tendsto (fun γ => limitIDefect (paperIP γ ζ) M₁ π₁ M₂ π₂ h s₁ s₂) (𝓝[<] 1) (𝓝 0) :=
  limitI_persistent_limit hM₁ hM₂ (M₁.limitI_reaches_absorbing hX₁)
    (M₂.limitI_reaches_absorbing hX₂) h hH₁ hH₂ hζ

end SafeAgents
