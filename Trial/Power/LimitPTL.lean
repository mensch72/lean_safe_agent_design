import SafeAgents.Power.Axioms.LimitPTL
import Trial.Power.Axioms.PaperP

/-!
# Trial: limit statements for the composition axioms of the levels P, T and L (task 3.11 (d), (e))

Plan task 3.11, parts (d) and (e), for the EMPO paper's present aggregate power, its
trajectory-specific power and its long-term power (`paperP`, `paperPP`, `paperT`, `paperTP`,
`paperLP` of `Trial/Power/Axioms/Paper.lean`), on the product `RoundModel.prod` of two models of
the Round domain. They name the paper's formulas, so they stay in the trial (plan rule 37); the
statements on sequences that they use are in `SafeAgents/Power/Axioms/LimitPTL.lean`. Where a
statement needs parts (a) or (b) of the task (the level I), it takes their conclusion as a
hypothesis: that `P` adds exactly at the pairs of states of the two plays.

**(d), the level P.**
* With one counted human `P = ξ I` (`limitPTL_paperP_one`), so the defects of (P8) and (I7) are
  `Δ_P = ξ Δ_I` (`limitPTL_defectP`), and bounds and limits of `Δ_I` in `γ_h` carry over
  (`limitPTL_defectP_carry`). In the chain `B` (`s → t`, goals `{s}` and `{t}`; part (c)),
  `Δ_P = −ξ ld(1 + γ_h^ζ) → −ξ` as `γ_h → 1` (`limitPTL_chainB_defectP`).
* With two or more counted humans equation (3) does not add even where every `I_h` adds
  exactly: `P(s₁, s₂) > P(s₁) + P(s₂)` (`limitPTL_paperP_several`). The plan's example
  (`limitPTL_paperP_static_example`): two static models with two humans, `2^I_h` equal to
  `(1, 2)` and `(2, 1)`, `ξ = 1`; `I` adds, `P` is `−ld(3/2)`, `−ld(3/2)` and `0`, so
  `Δ_P = 2 ld(3/2)`.

**(e), the levels T and L.**
* The chain `A` (`s → t`, the one goal `{s, t}`): for every `γ_h`, `ζ`, `ξ`, `P = 0` at `s`, `t`,
  `(s, s)`, `(t, t)` (`limitPTL_chainA_pp`), `Δ_T = ld(1 + γ_r)` and `Δ_L = ρ ld(1 + γ_r)`
  (`limitPTL_chainA_defect`); so (T8a) and (L5a) fail for every `γ_h`, and the limit
  `γ_h → 1` of `Δ_T` is `ld(1 + γ_r) ≠ 0` (`limitPTL_chainA_not_T8a_L5a`).
* Where `P` adds exactly along two plays of one length, `Δ_T` is the defect of the sequences
  (`limitPTL_paperT_defect`): with values of `P` in `[0, M]`, `Δ_T − ld ∑_u γ_r^u` is `O(η²)`
  uniformly (`limitPTL_paperT_defect_sq`), `Δ_T` is `O(γ_r)` (`limitPTL_paperT_defect_gamma`),
  and `(T + ld ∑_u γ_r^u) / η` tends to the normalised first form `∑_u γ_r^u P(s_u) / ∑_u γ_r^u`
  as `η → 0` (`limitPTL_paperT_tendsto`).

It has no `sorry`.

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Set Filter Topology

/-! ### (d) The level P with one counted human -/

section One

/-- **with one counted human the paper's `P` is `ξ I`**: `−ld 2^(−ξ I) = ξ I`.

* `I`: the object of individual power
* `ξ`: the weight of individual power
* `n`, `St`, `Ar`, `Ah`, `Γ`: the parameters of the model (implicit)
* `M`: the model
* `πr`: the robot's policy
* `h`: the counted human
* `s`: the state

The result is `(paperP I ξ).val M πr [h] s = ξ I_h(s)`. -/
theorem limitPTL_paperP_one (I : RoundIPObject ℝ) (ξ : ℝ) {n : ℕ} {St Ar Ah Γ : Type}
    (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St) :
    (paperP I ξ).val M πr [h] s = ξ * I.val M πr h s := by
  show -Real.logb 2 _ = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [Real.logb_rpow two_pos (by norm_num), neg_neg]

/-- **(d): the defect of (P8) is `ξ` times the defect of (I7)** with one counted human `h`, for
the product of two models at a pair of states.

* `I`: the object of individual power
* `ξ`: the weight of individual power
* `n`: the number of humans (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the parameters of the two models
  (implicit)
* `M₁`, `π₁`: the first model and the robot's policy in it
* `M₂`, `π₂`: the second model and the robot's policy in it
* `h`: the counted human
* `s₁`, `s₂`: the pair of states

The result is `Δ_P = ξ Δ_I`, `Δ = value at (s₁, s₂) − value at s₁ − value at s₂`. -/
theorem limitPTL_defectP (I : RoundIPObject ℝ) (ξ : ℝ) {n : ℕ}
    {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ) (π₁ : St₁ → FinDist ℝ Ar₁)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ) (π₂ : St₂ → FinDist ℝ Ar₂) (h : Fin n)
    (s₁ : St₁) (s₂ : St₂) :
    (paperP I ξ).val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) [h] (s₁, s₂) -
        (paperP I ξ).val M₁ π₁ [h] s₁ - (paperP I ξ).val M₂ π₂ [h] s₂ =
      ξ * (I.val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) h (s₁, s₂) - I.val M₁ π₁ h s₁ -
        I.val M₂ π₂ h s₂) := by
  simp only [limitPTL_paperP_one]
  ring

/-- **(d): bounds and limits of `Δ_I` in `γ_h` carry over to `Δ_P`** for the paper's formulas
with one counted human: if `l(γ_h) ≤ Δ_I ≤ r(γ_h)` on a set of `γ_h` and `ξ ≥ 0`, then
`ξ l ≤ Δ_P ≤ ξ r` there; if `Δ_I → c` along a filter of `γ_h` (for (a), `γ_h → 1` with
`c = 0`), then `Δ_P → ξ c`.

* `ζ`, `ξ`: the exponent of the capability and the weight of individual power
* `n`: the number of humans (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the parameters of the two models
  (implicit)
* `M₁`, `π₁`: the first model and the robot's policy in it
* `M₂`, `π₂`: the second model and the robot's policy in it
* `h`: the counted human
* `s₁`, `s₂`: the pair of states
* `S`: the set of `γ_h`
* `l`, `r`: the bounds, functions of `γ_h`
* `F`: the filter of `γ_h`
* `c`: the limit of `Δ_I`

The result is the pair: the bounds of `Δ_P` on `S`, and its limit along `F`. -/
theorem limitPTL_defectP_carry (ζ ξ : ℝ) {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ) (π₁ : St₁ → FinDist ℝ Ar₁)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ) (π₂ : St₂ → FinDist ℝ Ar₂) (h : Fin n)
    (s₁ : St₁) (s₂ : St₂) (S : Set ℝ) (l r : ℝ → ℝ) (F : Filter ℝ) (c : ℝ) :
    ((0 ≤ ξ → (∀ γh ∈ S, l γh ≤
        (paperIP γh ζ).val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) h (s₁, s₂) -
          (paperIP γh ζ).val M₁ π₁ h s₁ - (paperIP γh ζ).val M₂ π₂ h s₂ ∧
        (paperIP γh ζ).val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) h (s₁, s₂) -
          (paperIP γh ζ).val M₁ π₁ h s₁ - (paperIP γh ζ).val M₂ π₂ h s₂ ≤ r γh) →
      ∀ γh ∈ S, ξ * l γh ≤
        (paperPP γh ζ ξ).val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) [h] (s₁, s₂) -
          (paperPP γh ζ ξ).val M₁ π₁ [h] s₁ - (paperPP γh ζ ξ).val M₂ π₂ [h] s₂ ∧
        (paperPP γh ζ ξ).val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) [h] (s₁, s₂) -
          (paperPP γh ζ ξ).val M₁ π₁ [h] s₁ - (paperPP γh ζ ξ).val M₂ π₂ [h] s₂ ≤ ξ * r γh)) ∧
    (Tendsto (fun γh => (paperIP γh ζ).val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) h (s₁, s₂) -
          (paperIP γh ζ).val M₁ π₁ h s₁ - (paperIP γh ζ).val M₂ π₂ h s₂) F (𝓝 c) →
      Tendsto (fun γh =>
        (paperPP γh ζ ξ).val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) [h] (s₁, s₂) -
          (paperPP γh ζ ξ).val M₁ π₁ [h] s₁ - (paperPP γh ζ ξ).val M₂ π₂ [h] s₂) F
        (𝓝 (ξ * c))) := by
  have e : ∀ γh, (paperPP γh ζ ξ).val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) [h] (s₁, s₂) -
        (paperPP γh ζ ξ).val M₁ π₁ [h] s₁ - (paperPP γh ζ ξ).val M₂ π₂ [h] s₂ =
      ξ * ((paperIP γh ζ).val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) h (s₁, s₂) -
        (paperIP γh ζ).val M₁ π₁ h s₁ - (paperIP γh ζ).val M₂ π₂ h s₂) :=
    fun γh => limitPTL_defectP (paperIP γh ζ) ξ M₁ π₁ M₂ π₂ h s₁ s₂
  refine ⟨fun hξ hb γh hγ => ?_, fun ht => ?_⟩
  · rw [e]
    exact ⟨mul_le_mul_of_nonneg_left (hb γh hγ).1 hξ, mul_le_mul_of_nonneg_left (hb γh hγ).2 hξ⟩
  · simp only [e]
    exact ht.const_mul ξ

/-- **(d) with part (c): the chain `B`** (`s → t`, the goals `{s}` and `{t}`): in `B × B` at
`(s, s)`, with one counted human, `Δ_P = −ξ ld(1 + γ_h^ζ)` for every `γ_h` and `ζ ≠ 0`
(`paperP_twoStateB`, `paperP_twoStateB_prod`), and it tends to `−ξ` as `γ_h → 1`.

* `ζ`: the exponent of the capability
* `ξ`: the weight of individual power
* `hζ`: `ζ ≠ 0`

The result is the value of `Δ_P` for every `γ_h`, and its limit as `γ_h → 1`. -/
theorem limitPTL_chainB_defectP (ζ ξ : ℝ) (hζ : ζ ≠ 0) :
    (∀ γh : ℝ, (paperPP γh ζ ξ).val ((twoStateB ℝ).prod (twoStateB ℝ))
          (RoundModel.prodPolicy unitPolicy unitPolicy) [0] (.s, .s) -
        (paperPP γh ζ ξ).val (twoStateB ℝ) unitPolicy [0] .s -
        (paperPP γh ζ ξ).val (twoStateB ℝ) unitPolicy [0] .s = -(ξ * Real.logb 2 (1 + γh ^ ζ))) ∧
    Tendsto (fun γh : ℝ => (paperPP γh ζ ξ).val ((twoStateB ℝ).prod (twoStateB ℝ))
          (RoundModel.prodPolicy unitPolicy unitPolicy) [0] (.s, .s) -
        (paperPP γh ζ ξ).val (twoStateB ℝ) unitPolicy [0] .s -
        (paperPP γh ζ ξ).val (twoStateB ℝ) unitPolicy [0] .s) (𝓝 1) (𝓝 (-ξ)) := by
  have e : ∀ γh : ℝ, (paperPP γh ζ ξ).val ((twoStateB ℝ).prod (twoStateB ℝ))
          (RoundModel.prodPolicy unitPolicy unitPolicy) [0] (.s, .s) -
        (paperPP γh ζ ξ).val (twoStateB ℝ) unitPolicy [0] .s -
        (paperPP γh ζ ξ).val (twoStateB ℝ) unitPolicy [0] .s = -(ξ * Real.logb 2 (1 + γh ^ ζ)) :=
    fun γh => by
      rw [paperP_twoStateB_prod γh ζ ξ hζ, paperP_twoStateB γh ζ ξ]
      ring
  refine ⟨e, ?_⟩
  simp only [e]
  have hc : Tendsto (fun γh : ℝ => 1 + γh ^ ζ) (𝓝 1) (𝓝 (1 + (1 : ℝ) ^ ζ)) :=
    ((Real.continuousAt_rpow_const 1 ζ (Or.inl one_ne_zero)).tendsto).const_add 1
  rw [Real.one_rpow] at hc
  have hl := (hc.log (by norm_num : (1 + 1 : ℝ) ≠ 0)).div_const (Real.log 2)
  have hv : -(ξ * (Real.log (1 + 1) / Real.log 2)) = -ξ := by
    rw [one_add_one_eq_two, div_self (Real.log_pos one_lt_two).ne', mul_one]
  rw [← hv]
  exact (hl.const_mul ξ).neg

end One

/-! ### (d) Several counted humans -/

section Several

/-- **(d): with two or more counted humans equation (3) does not add, even where every `I_h`
adds exactly**: if at the pair `(s₁, s₂)` the individual power of every counted human is the sum
of its two components' and at least two humans are counted, then
`P(s₁) + P(s₂) < P(s₁, s₂)` for the paper's `P` with every `ξ` (`limitPTL_logSum_superadd`).

* `I`: the object of individual power
* `ξ`: the weight of individual power
* `n`: the number of humans (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the parameters of the two models
  (implicit)
* `M₁`, `π₁`: the first model and the robot's policy in it
* `M₂`, `π₂`: the second model and the robot's policy in it
* `who`: the counted humans
* `s₁`, `s₂`: the pair of states
* `hwho`: at least two humans are counted
* `hadd`: `I` adds at `(s₁, s₂)` for every counted human

The result is that strict inequality. -/
theorem limitPTL_paperP_several (I : RoundIPObject ℝ) (ξ : ℝ) {n : ℕ}
    {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ) (π₁ : St₁ → FinDist ℝ Ar₁)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ) (π₂ : St₂ → FinDist ℝ Ar₂) (who : List (Fin n))
    (s₁ : St₁) (s₂ : St₂) (hwho : 2 ≤ who.length)
    (hadd : ∀ h ∈ who, I.val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) h (s₁, s₂) =
      I.val M₁ π₁ h s₁ + I.val M₂ π₂ h s₂) :
    (paperP I ξ).val M₁ π₁ who s₁ + (paperP I ξ).val M₂ π₂ who s₂ <
      (paperP I ξ).val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) who (s₁, s₂) := by
  have key := limitPTL_logSum_superadd ξ (who.map fun h => (I.val M₁ π₁ h s₁, I.val M₂ π₂ h s₂))
    (by rw [List.length_map]; exact hwho)
  simp only [List.map_map, Function.comp_def] at key
  have e : (who.map fun h =>
      (2 : ℝ) ^ (-(ξ * I.val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) h (s₁, s₂)))) =
      who.map fun h => (2 : ℝ) ^ (-(ξ * (I.val M₁ π₁ h s₁ + I.val M₂ π₂ h s₂))) :=
    List.map_congr_left fun h hh => by rw [hadd h hh]
  show -Real.logb 2 _ + -Real.logb 2 _ < -Real.logb 2 _
  rw [e]
  exact key

/-- the product of the robot's policies is a policy on the robot's menus of the product of two
static models with given goal counts (each menu is `[()]`).

* `n`: the number of humans (implicit)
* `ks₁`, `ks₂`: the goal counts of the two models

The result is `IsPolicy` for `prodPolicy unitPolicy unitPolicy` on the product's menus. -/
private theorem limitPTL_static_isPolicy {n : ℕ} (ks₁ ks₂ : Fin n → ℕ) :
    IsPolicy ((staticCountsModel ℝ ks₁).prod (staticCountsModel ℝ ks₂)).robotMenu
      (RoundModel.prodPolicy (unitPolicy (K := ℝ)) (unitPolicy (K := ℝ))) := by
  intro x
  refine ⟨fun a _ => ?_, fun _ => (FinDist.isProb_pure _).prod (FinDist.isProb_pure _)⟩
  obtain ⟨⟨⟩, ⟨⟩⟩ := a
  exact List.pair_mem_product.2 ⟨List.mem_singleton.2 rfl, List.mem_singleton.2 rfl⟩

/-- **the paper's individual power on the product of two static models with given goal
counts**: every pair goal contains the pair state and has the capability 1, so
`I_h = ld (k₁ k₂)`.

* `γh`, `ζ`: the parameters of individual power
* `n`: the number of humans (implicit)
* `ks₁`, `ks₂`: the goal counts (implicit)
* `hk₁`, `hk₂`: every human has a goal in each model
* `h`: the human

The result is `I_h((), ()) = ld (ks₁ h · ks₂ h)` in the product. -/
theorem limitPTL_paperIP_static_prod (γh ζ : ℝ) {n : ℕ} {ks₁ ks₂ : Fin n → ℕ}
    (hk₁ : ∀ h, 0 < ks₁ h) (hk₂ : ∀ h, 0 < ks₂ h) (h : Fin n) :
    (paperIP γh ζ).val ((staticCountsModel ℝ ks₁).prod (staticCountsModel ℝ ks₂))
        (RoundModel.prodPolicy unitPolicy unitPolicy) h ((), ()) =
      Real.logb 2 ((ks₁ h : ℝ) * ks₂ h) := by
  have hM : Adm (roundDomain ℝ) ((staticCountsModel ℝ ks₁).prod (staticCountsModel ℝ ks₂))
      (RoundModel.prodPolicy unitPolicy unitPolicy) :=
    ⟨RoundModel.prod_wf _ _ (staticCountsModel_wf hk₁) (staticCountsModel_wf hk₂),
      limitPTL_static_isPolicy ks₁ ks₂⟩
  show Real.logb 2 _ = _
  congr 1
  have e : (((staticCountsModel ℝ ks₁).prod (staticCountsModel ℝ ks₂)).goals h).map (fun g =>
      (paperC γh).val ((staticCountsModel ℝ ks₁).prod (staticCountsModel ℝ ks₂))
        (RoundModel.prodPolicy unitPolicy unitPolicy) h g ((), ()) ^ ζ) =
      (((staticCountsModel ℝ ks₁).prod (staticCountsModel ℝ ks₂)).goals h).map
        fun _ => (1 : ℝ) :=
    List.map_congr_left fun g hg => by rw [paperC_target hM hg rfl, Real.one_rpow]
  rw [e, List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one]
  simp only [RoundModel.prod, staticCountsModel]
  rw [show ((List.range (ks₁ h)).product (List.range (ks₂ h))).length =
    (List.range (ks₁ h) ×ˢ List.range (ks₂ h)).length from rfl, List.length_product,
    List.length_range, List.length_range, Nat.cast_mul]

/-- **(d): the plan's example with two humans**: the static models `M₁` and `M₂` with the goal
counts `(1, 2)` and `(2, 1)` (so `2^I_h` is `(1, 2)` and `(2, 1)`), both humans counted, the
paper's `P` with `ξ = 1`: `I_h` adds at the pair state for both humans, `P(M₁) = P(M₂) =
−ld(3/2)`, `P(M₁ × M₂) = 0`, so `Δ_P = 2 ld(3/2) ≠ 0`.

* `γh`, `ζ`: the parameters of individual power

The result is the conjunction of these values. -/
theorem limitPTL_paperP_static_example (γh ζ : ℝ) :
    (∀ h : Fin 2, (paperIP γh ζ).val ((staticCountsModel ℝ ![1, 2]).prod
          (staticCountsModel ℝ ![2, 1])) (RoundModel.prodPolicy unitPolicy unitPolicy) h ((), ()) =
        (paperIP γh ζ).val (staticCountsModel ℝ ![1, 2]) unitPolicy h () +
          (paperIP γh ζ).val (staticCountsModel ℝ ![2, 1]) unitPolicy h ()) ∧
    (paperPP γh ζ 1).val (staticCountsModel ℝ ![1, 2]) unitPolicy [0, 1] () =
      -Real.logb 2 (3 / 2) ∧
    (paperPP γh ζ 1).val (staticCountsModel ℝ ![2, 1]) unitPolicy [0, 1] () =
      -Real.logb 2 (3 / 2) ∧
    (paperPP γh ζ 1).val ((staticCountsModel ℝ ![1, 2]).prod (staticCountsModel ℝ ![2, 1]))
        (RoundModel.prodPolicy unitPolicy unitPolicy) [0, 1] ((), ()) = 0 ∧
    (paperPP γh ζ 1).val ((staticCountsModel ℝ ![1, 2]).prod (staticCountsModel ℝ ![2, 1]))
        (RoundModel.prodPolicy unitPolicy unitPolicy) [0, 1] ((), ()) -
      (paperPP γh ζ 1).val (staticCountsModel ℝ ![1, 2]) unitPolicy [0, 1] () -
      (paperPP γh ζ 1).val (staticCountsModel ℝ ![2, 1]) unitPolicy [0, 1] () =
      2 * Real.logb 2 (3 / 2) := by
  have hk₁ : ∀ h : Fin 2, 0 < (![1, 2] : Fin 2 → ℕ) h := by decide
  have hk₂ : ∀ h : Fin 2, 0 < (![2, 1] : Fin 2 → ℕ) h := by decide
  have i₁ := paperP_paperIP_staticCounts γh ζ hk₁
  have i₂ := paperP_paperIP_staticCounts γh ζ hk₂
  have i₁₂ := limitPTL_paperIP_static_prod γh ζ hk₁ hk₂
  have l2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one one_lt_two
  have hP : ∀ {St Ar Ah Γ : Type} (M : RoundModel 2 St Ar Ah Γ ℝ) (π : St → FinDist ℝ Ar)
      (x : St), (paperPP γh ζ 1).val M π [0, 1] x =
        -Real.logb 2 ((2 : ℝ) ^ (-(1 * (paperIP γh ζ).val M π 0 x)) +
          (2 : ℝ) ^ (-(1 * (paperIP γh ζ).val M π 1 x))) := by
    intro St Ar Ah Γ M π x
    show -Real.logb 2 _ = _
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have v₁ : (paperPP γh ζ 1).val (staticCountsModel ℝ ![1, 2]) unitPolicy [0, 1] () =
      -Real.logb 2 (3 / 2) := by
    rw [hP, i₁, i₁]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, Nat.cast_ofNat,
      Real.logb_one, l2]
    norm_num
  have v₂ : (paperPP γh ζ 1).val (staticCountsModel ℝ ![2, 1]) unitPolicy [0, 1] () =
      -Real.logb 2 (3 / 2) := by
    rw [hP, i₂, i₂]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, Nat.cast_ofNat,
      Real.logb_one, l2]
    norm_num
  have v₁₂ : (paperPP γh ζ 1).val ((staticCountsModel ℝ ![1, 2]).prod
      (staticCountsModel ℝ ![2, 1])) (RoundModel.prodPolicy unitPolicy unitPolicy) [0, 1]
      ((), ()) = 0 := by
    rw [hP, i₁₂, i₁₂]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, Nat.cast_ofNat,
      one_mul, mul_one, l2]
    norm_num
  refine ⟨fun h => ?_, v₁, v₂, v₁₂, ?_⟩
  · rw [i₁₂, i₁, i₂, Real.logb_mul (by have := hk₁ h; positivity)
      (by have := hk₂ h; positivity)]
  · rw [v₁, v₂, v₁₂]
    ring

end Several

/-! ### (e) The chain `A`: the levels T and L have no limit in `γ_h` -/

section ChainA

/-- the paper's `P` is 0 at a state that lies in the one goal of the one human: the capability
is 1, `I = ld 1^ζ = 0`, `P = ξ I = 0`.

* `St`, `Ar`, `Ah`, `Γ`: the parameters of the model (implicit)
* `M`: the model, with one human
* `π`: the robot's policy
* `hM`: `(M, π)` is admissible
* `g`: the one goal (implicit)
* `hg`: the human's goals are `[g]`
* `x`: the state (implicit)
* `hx`: `x` lies in `g`
* `γh`, `ζ`, `ξ`: the parameters of `P`

The result is `(paperPP γh ζ ξ).val M π [0] x = 0`. -/
private theorem limitPTL_pp_zero {St Ar Ah Γ : Type} (M : RoundModel 1 St Ar Ah Γ ℝ)
    (π : St → FinDist ℝ Ar) (hM : Adm (roundDomain ℝ) M π) {g : Γ} (hg : M.goals 0 = [g])
    {x : St} (hx : M.target g x = true) (γh ζ ξ : ℝ) : (paperPP γh ζ ξ).val M π [0] x = 0 := by
  show (paperP (paperIP γh ζ) ξ).val M π [0] x = 0
  rw [limitPTL_paperP_one]
  show ξ * Real.logb 2 (((M.goals 0).map fun g => (paperC γh).val M π 0 g x ^ ζ).sum) = 0
  rw [hg]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [paperC_target hM (by rw [hg]; exact List.mem_singleton_self g) hx, Real.one_rpow,
    Real.logb_one, mul_zero]

/-- **(e): `P = 0` at every state of the chain `A` and of `A × A`**, for every `γ_h`, `ζ`, `ξ`
(the goal `{s, t}` holds at every state, so every capability is 1).

* `γh`, `ζ`, `ξ`: the parameters of `P`

The result is that `P` is 0 at `s`, `t` of `A` and at `(s, s)`, `(t, t)` of `A × A`. -/
theorem limitPTL_chainA_pp (γh ζ ξ : ℝ) :
    (paperPP γh ζ ξ).val (twoStateA ℝ) unitPolicy [0] .s = 0 ∧
      (paperPP γh ζ ξ).val (twoStateA ℝ) unitPolicy [0] .t = 0 ∧
      (paperPP γh ζ ξ).val ((twoStateA ℝ).prod (twoStateA ℝ))
        (RoundModel.prodPolicy unitPolicy unitPolicy) [0] (.s, .s) = 0 ∧
      (paperPP γh ζ ξ).val ((twoStateA ℝ).prod (twoStateA ℝ))
        (RoundModel.prodPolicy unitPolicy unitPolicy) [0] (.t, .t) = 0 := by
  have hA := twoStateA_adm ℝ
  have hAA := twoStateModel_prod_adm (twoStateA_wf ℝ) (twoStateA_wf ℝ)
  exact ⟨limitPTL_pp_zero _ _ hA (g := .both) rfl rfl γh ζ ξ,
    limitPTL_pp_zero _ _ hA (g := .both) rfl rfl γh ζ ξ,
    limitPTL_pp_zero _ _ hAA (g := (.both, .both)) rfl rfl γh ζ ξ,
    limitPTL_pp_zero _ _ hAA (g := (.both, .both)) rfl rfl γh ζ ξ⟩

/-- **(e): the defects of (T8) and (L5) in the chain `A`**: for every `γ_h`, `ζ`, `ξ`, `γ_r`,
`η` and `ρ`, `T = −ld(1 + γ_r)` on the play `s, [t]` of `A` and on `(s, s), [(t, t)]` of
`A × A`, so `Δ_T = ld(1 + γ_r)`; `L = −ρ ld(1 + γ_r)` at `s` and at `(s, s)`, so
`Δ_L = ρ ld(1 + γ_r)`.

* `γh`, `ζ`, `ξ`, `γr`, `η`, `ρ`: the parameters of the paper's formulas

The result is the two defects. -/
theorem limitPTL_chainA_defect (γh ζ ξ γr η ρ : ℝ) :
    (paperTP γh ζ ξ γr η).val ((twoStateA ℝ).prod (twoStateA ℝ))
          (RoundModel.prodPolicy unitPolicy unitPolicy) [0] (.s, .s) [(.t, .t)] -
        (paperTP γh ζ ξ γr η).val (twoStateA ℝ) unitPolicy [0] .s [.t] -
        (paperTP γh ζ ξ γr η).val (twoStateA ℝ) unitPolicy [0] .s [.t] =
      Real.logb 2 (1 + γr) ∧
    (paperLP γh ζ ξ γr η ρ).val ((twoStateA ℝ).prod (twoStateA ℝ))
          (RoundModel.prodPolicy unitPolicy unitPolicy) [0] (.s, .s) -
        (paperLP γh ζ ξ γr η ρ).val (twoStateA ℝ) unitPolicy [0] .s -
        (paperLP γh ζ ξ γr η ρ).val (twoStateA ℝ) unitPolicy [0] .s =
      ρ * Real.logb 2 (1 + γr) := by
  obtain ⟨p1, p2, p3, p4⟩ := limitPTL_chainA_pp γh ζ ξ
  have tA : (paperTP γh ζ ξ γr η).val (twoStateA ℝ) unitPolicy [0] .s [.t] =
      -Real.logb 2 (1 + γr) := by
    show -Real.logb 2 (discSum γr ((ppSeq (paperPP γh ζ ξ) (twoStateA ℝ) unitPolicy [0] .s
      [.t]).map fun x => (2 : ℝ) ^ (-(η * x)))) = _
    simp only [ppSeq, List.map_cons, List.map_nil, p1, p2, mul_zero, neg_zero, Real.rpow_zero,
      discSum_cons, discSum_nil, add_zero, mul_one]
  have tAA : (paperTP γh ζ ξ γr η).val ((twoStateA ℝ).prod (twoStateA ℝ))
      (RoundModel.prodPolicy unitPolicy unitPolicy) [0] (.s, .s) [(.t, .t)] =
      -Real.logb 2 (1 + γr) := by
    show -Real.logb 2 (discSum γr ((ppSeq (paperPP γh ζ ξ) ((twoStateA ℝ).prod (twoStateA ℝ))
      (RoundModel.prodPolicy unitPolicy unitPolicy) [0] (.s, .s) [(.t, .t)]).map
        fun x => (2 : ℝ) ^ (-(η * x)))) = _
    simp only [ppSeq, List.map_cons, List.map_nil, p3, p4, mul_zero, neg_zero, Real.rpow_zero,
      discSum_cons, discSum_nil, add_zero, mul_one]
  have hl : ∀ τ : ℝ, -Real.logb 2 ((2 : ℝ) ^ (-(ρ * τ))) = ρ * τ := fun τ => by
    rw [Real.logb_rpow two_pos (by norm_num), neg_neg]
  have lA : (paperLP γh ζ ξ γr η ρ).val (twoStateA ℝ) unitPolicy [0] .s =
      ρ * -Real.logb 2 (1 + γr) := by
    show -Real.logb 2 (((twoStateA ℝ).restLaw unitPolicy (twoStateA ℝ).joint .s).expect
      fun rest => (2 : ℝ) ^ (-(ρ * (paperTP γh ζ ξ γr η).val (twoStateA ℝ) unitPolicy [0] .s
        rest))) = _
    rw [twoStateModel_restLaw_joint, FinDist.expect_pure, tA, hl]
  have lAA : (paperLP γh ζ ξ γr η ρ).val ((twoStateA ℝ).prod (twoStateA ℝ))
      (RoundModel.prodPolicy unitPolicy unitPolicy) [0] (.s, .s) =
      ρ * -Real.logb 2 (1 + γr) := by
    show -Real.logb 2 ((((twoStateA ℝ).prod (twoStateA ℝ)).restLaw
      (RoundModel.prodPolicy unitPolicy unitPolicy) ((twoStateA ℝ).prod (twoStateA ℝ)).joint
        (.s, .s)).expect fun rest => (2 : ℝ) ^ (-(ρ * (paperTP γh ζ ξ γr η).val
          ((twoStateA ℝ).prod (twoStateA ℝ)) (RoundModel.prodPolicy unitPolicy unitPolicy) [0]
          (.s, .s) rest))) = _
    rw [twoStateModel_prod_restLaw_joint, FinDist.expect_pure, tAA, hl]
  refine ⟨?_, ?_⟩
  · rw [tA, tAA]; ring
  · rw [lA, lAA]; ring

/-- **(e): (T8) and (L5) fail in the limit `γ_h → 1`, even with persistent goals**: for
`γ_r > 0` the paper's `T` fails (T8a) and, for `ρ ≠ 0`, its `L` fails (L5a), for every `γ_h`,
`ζ`, `ξ`, `η` (the chain `A`, whose goal `{s, t}` is closed under successors); the defect `Δ_T`
of `A × A` does not depend on `γ_h`, so its limit as `γ_h → 1` is `ld(1 + γ_r) ≠ 0`.

* `γh`, `ζ`, `ξ`, `γr`, `η`, `ρ`: the parameters of the paper's formulas
* `hr`: `0 < γ_r`
* `hρ`: `ρ ≠ 0`

The result is `¬ (T8a)`, `¬ (L5a)` and the limit. -/
theorem limitPTL_chainA_not_T8a_L5a (γh ζ ξ γr η ρ : ℝ) (hr : 0 < γr) (hρ : ρ ≠ 0) :
    ¬ AxiomT8a (paperTP γh ζ ξ γr η) (roundDomain ℝ) ∧
      ¬ AxiomL5a (paperLP γh ζ ξ γr η ρ) (roundDomain ℝ) ∧
      Tendsto (fun γ : ℝ => (paperTP γ ζ ξ γr η).val ((twoStateA ℝ).prod (twoStateA ℝ))
          (RoundModel.prodPolicy unitPolicy unitPolicy) [0] (.s, .s) [(.t, .t)] -
        (paperTP γ ζ ξ γr η).val (twoStateA ℝ) unitPolicy [0] .s [.t] -
        (paperTP γ ζ ξ γr η).val (twoStateA ℝ) unitPolicy [0] .s [.t]) (𝓝 1)
        (𝓝 (Real.logb 2 (1 + γr))) := by
  have hpos : 0 < Real.logb 2 (1 + γr) := Real.logb_pos one_lt_two (by linarith)
  have hA := twoStateA_adm ℝ
  have hAA := twoStateModel_prod_adm (twoStateA_wf ℝ) (twoStateA_wf ℝ)
  obtain ⟨dT, dL⟩ := limitPTL_chainA_defect γh ζ ξ γr η ρ
  refine ⟨fun hT8 => ?_, fun hL5 => ?_, ?_⟩
  · have hsum := hT8 _ _ _ _ _ _ _ _ hA hA hAA.1 (twoStateModel_oneShotAt _)
      (twoStateModel_oneShotAt _) (twoStateModel_isPlay _) (twoStateModel_isPlay _)
    have hz : [TwoStateSt.t].zip [TwoStateSt.t] = [(TwoStateSt.t, TwoStateSt.t)] := rfl
    rw [hz] at hsum
    rw [hsum] at dT
    linarith
  · have hsum := hL5 _ _ _ _ _ _ hA hA hAA.1 (twoStateModel_oneShotAt _)
      (twoStateModel_oneShotAt _)
    rw [hsum] at dL
    have : ρ * Real.logb 2 (1 + γr) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact hρ h
    · exact hpos.ne' h
  · exact tendsto_const_nhds.congr fun γ => (limitPTL_chainA_defect γ ζ ξ γr η ρ).1.symm

end ChainA

/-! ### (e) Where `P` adds exactly: the covariance term -/

section Covariance

variable {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}

/-- **(e): where `P` adds exactly along two plays of one length, the defect of the paper's `T`
is the defect of the sequences**: if `rest₁` and `rest₂` have one length and at every pair
`x` of states of the zipped play `P(x) = P(x.1) + P(x.2)` (the conclusion of task 3.11 (a) or
(b), carried over to `P` by (d)), then `Δ_T = limitPTLDefect γ_r η ps`, with `ps` the pairs of
values of `P` of the two components along the play.

* `n`: the number of humans (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the parameters of the two models
  (implicit)
* `P`: the object of present aggregate power
* `γr`, `η`: the parameters of the paper's `T`
* `M₁`, `π₁`: the first model and the robot's policy in it
* `M₂`, `π₂`: the second model and the robot's policy in it
* `who`: the counted humans
* `s₁`, `s₂`: the first states
* `rest₁`, `rest₂`: the later states of the two plays
* `hlen`: `rest₁` and `rest₂` have the same length
* `hadd`: `P` adds at every pair of states of the zipped play

The result is that equation. -/
theorem limitPTL_paperT_defect (P : RoundPPObject ℝ) (γr η : ℝ)
    (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ) (π₁ : St₁ → FinDist ℝ Ar₁)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ) (π₂ : St₂ → FinDist ℝ Ar₂) (who : List (Fin n))
    (s₁ : St₁) (s₂ : St₂) (rest₁ : List St₁) (rest₂ : List St₂)
    (hlen : rest₁.length = rest₂.length)
    (hadd : ∀ x ∈ (s₁, s₂) :: rest₁.zip rest₂,
      P.val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) who x =
        P.val M₁ π₁ who x.1 + P.val M₂ π₂ who x.2) :
    (paperT P γr η).val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) who (s₁, s₂)
          (rest₁.zip rest₂) - (paperT P γr η).val M₁ π₁ who s₁ rest₁ -
        (paperT P γr η).val M₂ π₂ who s₂ rest₂ =
      limitPTLDefect γr η (((s₁, s₂) :: rest₁.zip rest₂).map fun x =>
        (P.val M₁ π₁ who x.1, P.val M₂ π₂ who x.2)) := by
  have e0 : ppSeq P (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) who (s₁, s₂) (rest₁.zip rest₂) =
      (((s₁, s₂) :: rest₁.zip rest₂).map fun x =>
        (P.val M₁ π₁ who x.1, P.val M₂ π₂ who x.2)).map fun x => x.1 + x.2 := by
    rw [List.map_map, ppSeq]
    exact List.map_congr_left fun x hx => hadd x hx
  have e1 : ppSeq P M₁ π₁ who s₁ rest₁ = (((s₁, s₂) :: rest₁.zip rest₂).map fun x =>
      (P.val M₁ π₁ who x.1, P.val M₂ π₂ who x.2)).map Prod.fst := by
    rw [List.map_map, ppSeq, List.map_cons, List.map_cons]
    congr 1
    have e : (Prod.fst ∘ fun x : St₁ × St₂ => (P.val M₁ π₁ who x.1, P.val M₂ π₂ who x.2)) =
        (fun s' => P.val M₁ π₁ who s') ∘ Prod.fst := rfl
    rw [e, ← List.map_map, List.map_fst_zip hlen.le]
  have e2 : ppSeq P M₂ π₂ who s₂ rest₂ = (((s₁, s₂) :: rest₁.zip rest₂).map fun x =>
      (P.val M₁ π₁ who x.1, P.val M₂ π₂ who x.2)).map Prod.snd := by
    rw [List.map_map, ppSeq, List.map_cons, List.map_cons]
    congr 1
    have e : (Prod.snd ∘ fun x : St₁ × St₂ => (P.val M₁ π₁ who x.1, P.val M₂ π₂ who x.2)) =
        (fun s' => P.val M₂ π₂ who s') ∘ Prod.snd := rfl
    rw [e, ← List.map_map, List.map_snd_zip hlen.ge]
  show -Real.logb 2 (firstTW γr η (ppSeq P (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) who
      (s₁, s₂) (rest₁.zip rest₂))) - -Real.logb 2 (firstTW γr η (ppSeq P M₁ π₁ who s₁ rest₁)) -
    -Real.logb 2 (firstTW γr η (ppSeq P M₂ π₂ who s₂ rest₂)) = _
  rw [e0, e1, e2, limitPTLDefect]
  ring

/-- **(e): the corrected defect of the paper's `T` is `O(η²)`, uniformly**: under the
hypotheses of `limitPTL_paperT_defect`, with the values of `P` of both components in `[0, M]`
along the plays, `γ_r ≥ 0` and `|η| ≤ 1`,
`|Δ_T − ld ∑_{u ≤ k} γ_r^u| ≤ 2 M² ln 2 · (2^M)⁴ · η²`, `k` the length of `rest₁`
(`limitPTL_defect_sq`).

* `n`: the number of humans (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the parameters of the two models
  (implicit)
* `P`: the object of present aggregate power
* `γr`, `η`: the parameters of the paper's `T`
* `M₁`, `π₁`: the first model and the robot's policy in it
* `M₂`, `π₂`: the second model and the robot's policy in it
* `who`: the counted humans
* `s₁`, `s₂`: the first states
* `rest₁`, `rest₂`: the later states of the two plays
* `hlen`: `rest₁` and `rest₂` have the same length
* `hadd`: `P` adds at every pair of states of the zipped play
* `M`: the bound of the values of `P`
* `hM`: `0 ≤ M`
* `hγ`: `0 ≤ γ_r`
* `hη`: `|η| ≤ 1`
* `h₁`, `h₂`: the values of `P` along the two plays lie in `[0, M]`

The result is that bound. -/
theorem limitPTL_paperT_defect_sq (P : RoundPPObject ℝ) (γr η : ℝ)
    (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ) (π₁ : St₁ → FinDist ℝ Ar₁)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ) (π₂ : St₂ → FinDist ℝ Ar₂) (who : List (Fin n))
    (s₁ : St₁) (s₂ : St₂) (rest₁ : List St₁) (rest₂ : List St₂)
    (hlen : rest₁.length = rest₂.length)
    (hadd : ∀ x ∈ (s₁, s₂) :: rest₁.zip rest₂,
      P.val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) who x =
        P.val M₁ π₁ who x.1 + P.val M₂ π₂ who x.2)
    (M : ℝ) (hM : 0 ≤ M) (hγ : 0 ≤ γr) (hη : |η| ≤ 1)
    (h₁ : ∀ x ∈ s₁ :: rest₁, P.val M₁ π₁ who x ∈ Icc 0 M)
    (h₂ : ∀ x ∈ s₂ :: rest₂, P.val M₂ π₂ who x ∈ Icc 0 M) :
    |(paperT P γr η).val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) who (s₁, s₂)
          (rest₁.zip rest₂) - (paperT P γr η).val M₁ π₁ who s₁ rest₁ -
        (paperT P γr η).val M₂ π₂ who s₂ rest₂ - limitPTLLen γr (rest₁.length + 1)| ≤
      2 * M ^ 2 * Real.log 2 * ((2 : ℝ) ^ M) ^ 4 * η ^ 2 := by
  rw [limitPTL_paperT_defect P γr η M₁ π₁ M₂ π₂ who s₁ s₂ rest₁ rest₂ hlen hadd]
  have hl : (((s₁, s₂) :: rest₁.zip rest₂).map fun x =>
      (P.val M₁ π₁ who x.1, P.val M₂ π₂ who x.2)).length = rest₁.length + 1 := by
    simp [List.length_zip, hlen]
  rw [← hl]
  refine limitPTL_defect_sq hM hγ (by simp) (fun x hx => ?_) hη
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  rcases List.mem_cons.1 hy with rfl | hy
  · exact ⟨h₁ _ (List.mem_cons_self ..), h₂ _ (List.mem_cons_self ..)⟩
  · exact ⟨h₁ _ (List.mem_cons_of_mem _ (List.of_mem_zip hy).1),
      h₂ _ (List.mem_cons_of_mem _ (List.of_mem_zip hy).2)⟩

/-- **(e): the uncorrected defect of the paper's `T` is `O(γ_r)`**: under the hypotheses of
`limitPTL_paperT_defect` (for every `γ_r`), there is `K` with `|Δ_T| ≤ K γ_r` for
`γ_r ∈ [0, 1]` (`limitPTL_defect_gamma`).

* `n`: the number of humans (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the parameters of the two models
  (implicit)
* `P`: the object of present aggregate power
* `η`: the weight of `P` in the paper's `T`
* `M₁`, `π₁`: the first model and the robot's policy in it
* `M₂`, `π₂`: the second model and the robot's policy in it
* `who`: the counted humans
* `s₁`, `s₂`: the first states
* `rest₁`, `rest₂`: the later states of the two plays
* `hlen`: `rest₁` and `rest₂` have the same length
* `hadd`: `P` adds at every pair of states of the zipped play

The result is `∃ K, ∀ γ_r ∈ [0, 1], |Δ_T(γ_r)| ≤ K γ_r`. -/
theorem limitPTL_paperT_defect_gamma (P : RoundPPObject ℝ) (η : ℝ)
    (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ) (π₁ : St₁ → FinDist ℝ Ar₁)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ) (π₂ : St₂ → FinDist ℝ Ar₂) (who : List (Fin n))
    (s₁ : St₁) (s₂ : St₂) (rest₁ : List St₁) (rest₂ : List St₂)
    (hlen : rest₁.length = rest₂.length)
    (hadd : ∀ x ∈ (s₁, s₂) :: rest₁.zip rest₂,
      P.val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) who x =
        P.val M₁ π₁ who x.1 + P.val M₂ π₂ who x.2) :
    ∃ K : ℝ, ∀ γr ∈ Icc (0 : ℝ) 1,
      |(paperT P γr η).val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) who (s₁, s₂)
          (rest₁.zip rest₂) - (paperT P γr η).val M₁ π₁ who s₁ rest₁ -
        (paperT P γr η).val M₂ π₂ who s₂ rest₂| ≤ K * γr := by
  obtain ⟨K, hK⟩ := limitPTL_defect_gamma η (ps := ((s₁, s₂) :: rest₁.zip rest₂).map fun x =>
    (P.val M₁ π₁ who x.1, P.val M₂ π₂ who x.2)) (by simp)
  refine ⟨K, fun γr hγ => ?_⟩
  rw [limitPTL_paperT_defect P γr η M₁ π₁ M₂ π₂ who s₁ s₂ rest₁ rest₂ hlen hadd]
  exact hK γr hγ

/-- **(e): the paper's `T`, rescaled, tends to the normalised first form as `η → 0`**: on a
play `s, rest` of a model, `(T + ld ∑_u γ_r^u) / η → ∑_u γ_r^u P(s_u) / ∑_u γ_r^u` as `η → 0`,
`η ≠ 0` (`limitPTL_tendsto_mean`).

* `n`: the number of humans (implicit)
* `P`: the object of present aggregate power
* `γr`: the robot's discount factor (implicit)
* `hγ`: `0 ≤ γ_r`
* `St`, `Ar`, `Ah`, `Γ`: the parameters of the model (implicit)
* `M`: the model
* `πr`: the robot's policy
* `who`: the counted humans
* `s`: the first state
* `rest`: the later states

The result is that limit, with `xs = ppSeq P M πr who s rest` the values of `P` along the
play. -/
theorem limitPTL_paperT_tendsto (P : RoundPPObject ℝ) {γr : ℝ} (hγ : 0 ≤ γr) {St Ar Ah Γ : Type}
    (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar) (who : List (Fin n)) (s : St)
    (rest : List St) :
    Tendsto (fun η => ((paperT P γr η).val M πr who s rest +
        limitPTLLen γr (rest.length + 1)) / η) (𝓝[≠] 0)
      (𝓝 (discSum γr (ppSeq P M πr who s rest) /
        discSum γr (List.replicate (rest.length + 1) 1))) := by
  have hl : (ppSeq P M πr who s rest).length = rest.length + 1 := by simp [ppSeq]
  have := limitPTL_tendsto_mean hγ (xs := ppSeq P M πr who s rest) (by simp [ppSeq])
  rw [hl] at this
  exact this

end Covariance

end SafeAgents
