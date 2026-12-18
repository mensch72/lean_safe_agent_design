import SafeAgents.Power.Axioms.CountTreeCompat
import SafeAgents.Power.Axioms.CountTreeExamples

/-!
# The consequences of the compatibility of the count with the levels C and I on 𝒟₀

Step J6 of `notes/phase-a-g-semimarkov.md`, Section 6: the consequences (a) and (b) of the
theorem of the note's Section 4.4 (`CountCompatRound`) on the domain `singletonTreeDomain`.

* **The local rule** (`countOfIP_localRule`): with the two identities of `CountCompatRound` the
  count `2^(I/λ)` has the local rule `μ(q) + (α q)^ζ (x − 1)`, `μ(q) = φ(ψ_q(1))`, and any rule
  that agrees with it on `[0, 1]`.
* `CountCompatCN5` (`countCompatCN5`): with (CN1) and (CN5) the count `2^(I/λ)` is `V_θ`; the
  rule is extended continuously and strictly increasing beyond `[0, 1]`, and
  `firstTheoremCountTree` applies.
* `CountCompatTheta` (`countCompatTheta`): if the count is `V_θ` with `(a, ζ′, θ)`, then `a = α`,
  `ζ′ = ζ` and `θ = c′ (f 1 − f 0)^ζ`; two-level tree models compare the two local rules.

Both claims are moved verbatim from `Trial/Power/CountTree.lean`.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- the domain 𝒟₀ of the bridge G0 (`singletonTreeDomain`). -/
local notation "𝒟₀" => singletonTreeDomain

/-- **the local rule of the count read from C and I** under the two identities: the count
`2^(I/λ)` has the local rule `G` on 𝒟₀ for every `G` that is `μ(q) + (α q)^ζ (x − 1)` for `q` in
`[0, 1]`, `μ(q) = φ(ψ_q(1))` (`compat_goalSum`, `countOfIP_val`).

* `C`: the capability (implicit)
* `I`: individual power (implicit)
* `f`, `F`: the functions of the form of `C` (implicit)
* `φ`: the function of the form of `I` (implicit)
* `lam`: the scale (implicit)
* `hC`: `GACFormWith C 𝒟₀ f F`
* `hlam`: `0 < lam`
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hIP`: `IPSumForm C I 𝒟₀ φ (fun y => lam * Real.logb 2 y)`
* `ζ`, `α`, `c'`: the constants (implicit)
* `hα`: `0 < α`
* `h₁`: the first identity
* `h₂`: the second identity
* `G`: the rule (implicit)
* `hG`: `G q x = μ(q) + (α q)^ζ (x − 1)` for `q ∈ [0, 1]`

The result is `CountLocalRule (countOfIP I lam) 𝒟₀ G`. -/
theorem countOfIP_localRule {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {f F φ : ℝ → ℝ}
    {lam : ℝ} (hC : GACFormWith C 𝒟₀ f F) (hlam : 0 < lam) (hφm : StrictMonoOn φ (Set.Icc 0 1))
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1) (hIP : IPSumForm C I 𝒟₀ φ (fun y => lam * Real.logb 2 y))
    {ζ α c' : ℝ} (hα : 0 < α) (h₁ : ∀ x ∈ Set.Icc 0 (F (f 1)), φ x = c' * (f x - f 0) ^ ζ)
    (h₂ : ∀ t ∈ Set.Icc 0 (f (F (f 1)) - f 0), f (F (f 0 + t)) = f 0 + α * t)
    {G : ℝ → ℝ → ℝ}
    (hG : ∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ x, G q x = φ (gacStep f F q 1) + (α * q) ^ ζ * (x - 1)) :
    CountLocalRule (countOfIP I lam) 𝒟₀ G := by
  rintro m v ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hA, rfl, rfl⟩
  have hM : M.WF := hA.1.1
  have hV := fun x => countOfIP_val hC hlam hφm.monotoneOn hφ0 hφ1 hIP hA h x
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hp
    have hcc := RoundModel.mem_children.1 hc
    exact ⟨RoundModel.aimProb_nonneg hM hA.2 hcc, by rw [(hV c).1]; exact (hV c).2⟩
  · rw [(hV s).1, gac_goalSum hC hA hφ0, hφ1, childPairs, Multiset.map_map,
      Finset.sum_eq_multiset_sum]
    congr 2
    refine Multiset.map_congr rfl fun c hc => ?_
    have hcc := RoundModel.mem_children.1 hc
    have hq : M.aimProb πr h s c ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨RoundModel.aimProb_nonneg hM hA.2 hcc, RoundModel.aimProb_le_one hM hA.2 hcc.1⟩
    simp only [Function.comp_apply]
    rw [hG _ hq, compat_goalSum hC hφ1 hα h₁ h₂ hA h hq c, (hV c).1]

/-- **Consequence (a) of the compatibility** (the note's Section 4.4): with (CN5) as well, the
count `2^(I/λ)` is `V_θ` on the admissible pairs of `singletonTreeDomain`.

**Status**: proved in Lean (`countCompatCN5`).

The result is the proposition. -/
def CountCompatCN5 : Prop :=
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (f F φ : ℝ → ℝ) (lam : ℝ),
    GACFormWith C singletonTreeDomain f F → 0 < lam → ContinuousOn φ (Set.Icc 0 1) →
    StrictMonoOn φ (Set.Icc 0 1) → φ 0 = 0 → φ 1 = 1 →
    IPSumForm C I singletonTreeDomain φ (fun y => lam * Real.logb 2 y) →
    AxiomCN1 (countOfIP I lam) singletonTreeDomain →
    AxiomCN5 (countOfIP I lam) singletonTreeDomain →
    ∃ a ζ θ : ℝ, 0 < a ∧ 0 < ζ ∧ 0 < θ ∧
      ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
        (h : Fin n) (s : St), Adm singletonTreeDomain M πr →
        (countOfIP I lam).val M πr h s = (n2CountTheta a ζ θ).val M πr h s

/-- `CountCompatCN5` holds: `forms_of_compat` gives the two identities, `countOfIP_localRule`
the local rule with `μ(q)` replaced by `μ(min(max q 0) 1) + (q − min(max q 0) 1)` beyond
`[0, 1]` (continuous, strictly increasing in `q ≥ 0`, increasing in `x` for `q > 0`, and 0 at
`q = 0`), hence (CN0), (CN2), (CN3), (CN4) (`axiomCN0_of_localRule` to `axiomCN4_of_localRule`),
and `firstTheoremCountTree` gives `V_θ`.

The result is `CountCompatCN5`. -/
theorem countCompatCN5 : CountCompatCN5 := by
  intro C I f F φ lam hC hlam hφc hφm hφ0 hφ1 hIP h1 h5
  obtain ⟨ζ, α, c', hζ, hα, -, -, h₁, h₂⟩ := forms_of_compat hC hlam hφc hφm hφ0 hφ1 hIP h1
  obtain ⟨-, hfm, hFc, hFm, hF0, hF1, -⟩ := id hC
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1' : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hf01 : f 0 < f 1 := hfm h0 h1' zero_lt_one
  have hcl_mem : ∀ q : ℝ, max 0 (min 1 q) ∈ Set.Icc (0 : ℝ) 1 :=
    fun q => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcl_id : ∀ q ∈ Set.Icc (0 : ℝ) 1, max 0 (min 1 q) = q := fun q hq => by
    rw [min_eq_right hq.2, max_eq_right hq.1]
  have hcl_cont : Continuous fun q : ℝ => max 0 (min 1 q) :=
    continuous_const.max (continuous_const.min continuous_id)
  have haff : Set.MapsTo (fun q : ℝ => f 0 + q * (f 1 - f 0)) (Set.Icc 0 1)
      (Set.Icc (f 0) (f 1)) := fun q hq => ⟨by nlinarith [hq.1], by nlinarith [hq.2]⟩
  have hFmem : Set.MapsTo (fun q : ℝ => F (f 0 + q * (f 1 - f 0))) (Set.Icc 0 1)
      (Set.Icc 0 1) := fun q hq => ⟨(gacStep_mem hC hq h1').1, (gacStep_mem hC hq h1').2.trans
        hF1.le⟩
  have hμs : StrictMonoOn (fun q => φ (gacStep f F q 1)) (Set.Icc 0 1) := by
    intro q hq q' hq' hlt
    apply hφm (hFmem hq) (hFmem hq')
    apply hFm (haff hq) (haff hq')
    show f 0 + q * (f 1 - f 0) < f 0 + q' * (f 1 - f 0)
    nlinarith
  have hμc : ContinuousOn (fun q => φ (gacStep f F q 1)) (Set.Icc 0 1) :=
    hφc.comp (hFc.comp (by fun_prop) haff) hFmem
  have hμ0 : φ (gacStep f F 0 1) = 0 := by rw [gacStep_zero_left hF0, hφ0]
  set G' : ℝ → ℝ → ℝ := fun q x => φ (gacStep f F (max 0 (min 1 q)) 1) +
    (q - max 0 (min 1 q)) + (α * q) ^ ζ * (x - 1) with hG'
  have hR := countOfIP_localRule hC hlam hφm hφ0 hφ1 hIP hα h₁ h₂ (G := G') fun q hq x => by
    simp only [hG', hcl_id q hq, sub_self, add_zero]
  have hG0 : ∀ x, G' 0 x = 0 := fun x => by
    simp only [hG', hcl_id 0 h0, hμ0, sub_self, mul_zero, Real.zero_rpow hζ.ne', zero_mul,
      add_zero]
  have hc : Continuous fun p : ℝ × ℝ => G' p.1 p.2 :=
    (((hμc.comp_continuous hcl_cont hcl_mem).comp continuous_fst).add
      (continuous_fst.sub (hcl_cont.comp continuous_fst))).add
      (((continuous_const.mul continuous_fst).rpow_const fun _ => Or.inr hζ.le).mul
        (continuous_snd.sub continuous_const))
  have hA : ∀ q q' : ℝ, 0 ≤ q → q < q' →
      φ (gacStep f F (max 0 (min 1 q)) 1) + (q - max 0 (min 1 q)) <
        φ (gacStep f F (max 0 (min 1 q')) 1) + (q' - max 0 (min 1 q')) := by
    intro q q' hq hlt
    by_cases hq' : q' ≤ 1
    · rw [hcl_id q ⟨hq, by linarith⟩, hcl_id q' ⟨by linarith, hq'⟩]
      linarith [hμs ⟨hq, by linarith⟩ ⟨by linarith, hq'⟩ hlt]
    · push Not at hq'
      have e' : max 0 (min 1 q') = 1 := by rw [min_eq_left hq'.le, max_eq_right zero_le_one]
      rw [e']
      by_cases hq1 : q ≤ 1
      · rw [hcl_id q ⟨hq, hq1⟩]
        linarith [hμs.monotoneOn ⟨hq, hq1⟩ h1' hq1]
      · push Not at hq1
        rw [min_eq_left hq1.le, max_eq_right zero_le_one]
        linarith
  have hq : ∀ q q' x, 0 ≤ q → q < q' → 1 ≤ x → G' q x < G' q' x := by
    intro q q' x hq hlt hx
    have hB : (α * q) ^ ζ * (x - 1) ≤ (α * q') ^ ζ * (x - 1) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (by nlinarith) hζ.le)
        (by linarith)
    simp only [hG']
    linarith [hA q q' hq hlt]
  have hx : ∀ q x x', 0 < q → 1 ≤ x → x < x' → G' q x < G' q x' := by
    intro q x x' hq _ hlt
    have hp : 0 < (α * q) ^ ζ := Real.rpow_pos_of_pos (mul_pos hα hq) ζ
    simp only [hG']
    nlinarith
  exact firstTheoremCountTree _ (axiomCN0_of_localRule hR) h1 (axiomCN2_of_localRule hR)
    (axiomCN3_of_localRule hR hG0) (axiomCN4_of_localRule hR hc hq hx) h5

/-- **Consequence (b) of the compatibility** (the note's Section 4.4): if the count `2^(I/λ)` is
`V_θ` with `(a, ζ′, θ)` and the identities of `CountCompatRound` hold with `(ζ, α, c′)`, then
`a = α`, `ζ′ = ζ` and `θ = c′ (f 1 − f 0)^ζ`; so `θ = 1` iff the power `c′ (f − f 0)^ζ` is
`φ(1) = 1` at 1.

**Status**: proved in Lean (`countCompatTheta`).

The result is the proposition. -/
def CountCompatTheta : Prop :=
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (f F φ : ℝ → ℝ) (lam : ℝ),
    GACFormWith C singletonTreeDomain f F → 0 < lam → ContinuousOn φ (Set.Icc 0 1) →
    StrictMonoOn φ (Set.Icc 0 1) → φ 0 = 0 → φ 1 = 1 →
    IPSumForm C I singletonTreeDomain φ (fun y => lam * Real.logb 2 y) →
    ∀ ζ α c' : ℝ, 0 < ζ → 0 < α → α < 1 → 0 < c' →
      (∀ x ∈ Set.Icc 0 (F (f 1)), φ x = c' * (f x - f 0) ^ ζ) →
      (∀ t ∈ Set.Icc 0 (f (F (f 1)) - f 0), f (F (f 0 + t)) = f 0 + α * t) →
      ∀ a ζ' θ : ℝ, 0 < a → 0 < ζ' → 0 < θ →
        (∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ)
          (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), Adm singletonTreeDomain M πr →
          (countOfIP I lam).val M πr h s = (n2CountTheta a ζ' θ).val M πr h s) →
        a = α ∧ ζ' = ζ ∧ θ = c' * (f 1 - f 0) ^ ζ

/-- `CountCompatTheta` holds: in the two-level tree models with two children of aim
probability `q`, each with two leaves of aim probability `r`, the local rules of the two counts
(`countOfIP_localRule`, `n2CountTheta_localRule`) give `μ(q) = θ (a q)^ζ′` (at `r = 0`) and
`(α q)^ζ = (a q)^ζ′` (at `r = 1`); `q = 1` and `q = 1/2` give `ζ′ = ζ` and `a = α`, and
`q = (f γ_C − f 0)/(f 1 − f 0)` with the two identities gives `θ = c′ (f 1 − f 0)^ζ`.

The result is `CountCompatTheta`. -/
theorem countCompatTheta : CountCompatTheta := by
  intro C I f F φ lam hC hlam hφc hφm hφ0 hφ1 hIP ζ α c' hζ hα hα1 hc' h₁ h₂ a ζ' θ ha hζ' hθ hV
  obtain ⟨-, hfm, -, hFm, hF0, hF1, -⟩ := id hC
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1' : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hf01 : f 0 < f 1 := hfm h0 h1' zero_lt_one
  have hR := countOfIP_localRule hC hlam hφm hφ0 hφ1 hIP hα h₁ h₂
    (G := fun q x => φ (gacStep f F q 1) + (α * q) ^ ζ * (x - 1)) fun _ _ _ => rfl
  have hR2 := n2CountTheta_localRule ζ' ha.le hθ.le singletonTreeDomain_sub
  have E : ∀ q r : ℝ, q ∈ Set.Icc (0 : ℝ) 1 → r ∈ Set.Icc (0 : ℝ) 1 →
      φ (gacStep f F q 1) + (α * q) ^ ζ * (2 * φ (gacStep f F r 1)) =
        (a * q) ^ ζ' * (θ + 2 * ((a * r) ^ ζ' * θ)) := by
    intro q r hq hr
    have e := hV (twoModel Bool Bool (fun _ => q) fun _ _ => r) unitPolicy 0 none
      (twoModel_adm (fun _ => hq) fun _ _ => hr)
    rw [twoModel_val_localRule hR (fun _ => hq) (fun _ _ => hr),
      twoModel_val_localRule hR2 (fun _ => hq) (fun _ _ => hr)] at e
    simp only [Fintype.sum_bool] at e
    linear_combination (1 / 2 : ℝ) * e
  have hμ0 : φ (gacStep f F 0 1) = 0 := by rw [gacStep_zero_left hF0, hφ0]
  have key1 : ∀ q ∈ Set.Icc (0 : ℝ) 1, φ (gacStep f F q 1) = (a * q) ^ ζ' * θ := by
    intro q hq
    have e := E q 0 hq h0
    simp only [hμ0, mul_zero, Real.zero_rpow hζ'.ne', zero_mul, add_zero] at e
    linarith
  have key2 : ∀ q ∈ Set.Icc (0 : ℝ) 1, (α * q) ^ ζ = (a * q) ^ ζ' := by
    intro q hq
    have e := E q 1 hq h1'
    rw [key1 q hq, key1 1 h1', mul_one] at e
    have hpos : 0 < a ^ ζ' * θ := by positivity
    have e' : ((α * q) ^ ζ - (a * q) ^ ζ') * (2 * (a ^ ζ' * θ)) = 0 := by
      linear_combination e
    rcases mul_eq_zero.1 e' with e'' | e''
    · linarith
    · linarith
  have k1 := key2 1 h1'
  rw [mul_one, mul_one] at k1
  have k2 := key2 (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [Real.mul_rpow hα.le (by norm_num), Real.mul_rpow ha.le (by norm_num), k1] at k2
  have k3 : ((1 : ℝ) / 2) ^ ζ = (1 / 2) ^ ζ' := mul_left_cancel₀ (by positivity) k2
  have k4 := congrArg Real.log k3
  rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at k4
  have hl : Real.log ((1 : ℝ) / 2) ≠ 0 := (Real.log_neg (by norm_num) (by norm_num)).ne
  have hζeq : ζ = ζ' := mul_right_cancel₀ hl k4
  rw [← hζeq] at k1
  have haeq : α = a := (Real.rpow_left_inj hα.le ha.le hζ.ne').1 k1
  refine ⟨haeq.symm, hζeq.symm, ?_⟩
  have hγ0 : 0 < F (f 1) := by
    rw [← hF0]
    exact hFm ⟨le_rfl, hf01.le⟩ ⟨hf01.le, le_rfl⟩ hf01
  have hγI : F (f 1) ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ0.le, hF1.le⟩
  have ht0 : f 0 < f (F (f 1)) := hfm h0 hγI hγ0
  have ht1 : f (F (f 1)) ≤ f 1 := hfm.monotoneOn hγI h1' hF1.le
  have hne : f 1 - f 0 ≠ 0 := (sub_pos.2 hf01).ne'
  set q₀ := (f (F (f 1)) - f 0) / (f 1 - f 0) with hq₀def
  have hq₀pos : 0 < q₀ := div_pos (by linarith) (by linarith)
  have hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hq₀pos.le, (div_le_one (by linarith)).2 (by linarith)⟩
  have hstep : gacStep f F q₀ 1 = F (f 0 + (f (F (f 1)) - f 0)) := by
    unfold gacStep
    congr 1
    rw [hq₀def]
    field_simp
  have hv : φ (gacStep f F q₀ 1) = c' * (α * (f (F (f 1)) - f 0)) ^ ζ := by
    rw [h₁ _ (gacStep_mem hC hq₀ h1'), hstep, h₂ _ ⟨by linarith, le_rfl⟩, add_sub_cancel_left]
  have hdecomp : α * (f (F (f 1)) - f 0) = (α * q₀) * (f 1 - f 0) := by
    rw [hq₀def]
    field_simp
  rw [hdecomp, Real.mul_rpow (by positivity) (by linarith)] at hv
  have e := key1 q₀ hq₀
  rw [hv, ← haeq, ← hζeq] at e
  have hpos : 0 < (α * q₀) ^ ζ := Real.rpow_pos_of_pos (mul_pos hα hq₀pos) ζ
  apply mul_left_cancel₀ hpos.ne'
  linarith

end SafeAgents
