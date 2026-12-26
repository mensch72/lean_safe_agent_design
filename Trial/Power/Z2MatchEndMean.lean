import Trial.Power.Z2MatchEnd

/-!
# Trial: With whole time steps, formula (2) for individual power forces the capability's power form

On the Tick domain the axioms (C1c), (C2a), (C3-t), (C4-t), (C5a) (the last two on the steps read at
the end of the event) give the capability `C = G(E a^τ)` with `G` continuous and strictly increasing
on `[0, 1]`, `G 0 = 0` and `G 1 = 1` (`Z2Gadget.exists_mean_of_axioms`).  With (CD-t) in place of
(CD-tr) the function `G` need not be a power (`not_tickFirstTheoremGACPowEnd`).  Results of this
file, on the Tick domain (wave 12, second round of task S3TI):

* `tickGACPowForm_of_paperForm`: formula (2) for `I` and (I7-Zm) make `G` multiplicative, so that
  `C` has the power form.  No (CD-t), no (I5a) and no named hypothesis is used.
* `tickIPPaperForm_iff_tickGACPowForm`: so, under the hypotheses of `TickZ2CDtEndMatch` without
  (CD-t), its conclusion holds if and only if `C` has the power form.
* `linear_of_axiomP8ZMatch_mean`: with formula (2) for `I` and `P = Ψ(I)`, `Ψ` continuous, (P8-Zm)
  alone gives `Ψ y = μ y`; (I7-Zm) and the power form are not used.
* `tickP8ZCDtEndMatch`: so the claim `TickP8ZCDtEndMatch` holds.
-/

namespace SafeAgents

open Set

namespace Z2Gadget

/-! ### The form of the capability -/

/-- **The capability is a function of the mean discount of the hitting time, and 1 at a sure hit
now**, under the axioms of the level C with the steps read at the end of the event: the form
`MeanForm` with `G 1 = 1`, by (C3-t).

* `C`: the capability object (implicit)
* `h1`: (C1c) on the Tick domain
* `h2`: (C2a) on the Tick domain
* `h3`: (C3-t) on the Tick domain
* `h4`: (C4-t) with the steps read at the end of the event
* `h5`: (C5a) with the steps read at the end of the event

The result is the existence of `G` and `a ∈ (0, 1)`, with `G` continuous and strictly increasing on
`[0, 1]`, `G 0 = 0`, `G 1 = 1`, and `C = G(E a^τ)` at the start states of the admissible
situations, for the goals of the counted humans. -/
theorem exists_mean_of_axioms {C : GACObject ℝ} (h1 : AxiomC1cTick C) (h2 : AxiomC2aTick C)
    (h3 : AxiomC3t C) (h4 : AxiomC4tEnd C) (h5 : AxiomC5aTickEnd C) :
    ∃ (G : ℝ → ℝ) (a : ℝ), 0 < a ∧ a < 1 ∧ ContinuousOn G (Icc 0 1) ∧ StrictMonoOn G (Icc 0 1) ∧
      G 0 = 0 ∧ G 1 = 1 ∧ ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm →
        σ.IsGoal h g → σ.start x = true → σ.capv C h g x = G (LevelCEndPow.tickDisc a σ h g x) := by
  obtain ⟨a, ha, ha1, hc⟩ := LevelCEndPow.tick_capv_eq h1 h2 h3 h4 h5
  exact ⟨_, a, ha, ha1, TickFirstGAC.lawCap_continuousOn h1 h2 h3 h5,
    fun _ hq _ hq' hlt => TickFirstGAC.lawCap_lt h1 h2 h3 h5 0 hq hq' hlt,
    TickFirstGAC.lawCap_zero h1 h2 0, TickFirstGAC.lawCap_one_zero h1 h3,
    fun σ h g x hA hg hx => (hc σ h g x hA hg hx).2⟩

variable {C : GACObject ℝ} {I : IPObject ℝ} {G : ℝ → ℝ} {a lam ζ : ℝ}

/-- **Formula (2) with (I7-Z) at the products of the gadgets makes `G` multiplicative**: at the pair
with the mean discounts `1`, `a u` and `1`, `v` the equation reads
`1 + G(v)^ζ + G(a u)^ζ + G(a u v)^ζ = (1 + G(a u)^ζ) (1 + G(v)^ζ)`, so `G(a u v) = G(a u) G(v)`; the
factor `a` cancels.

* `x`: a number
* `C`, `I`: the capability and the individual power (implicit)
* `G`, `a`: the capability is `G` of the mean of `a^τ` (implicit)
* `lam`, `ζ`: the parameters of formula (2) (implicit)
* `ha`, `ha1`: `0 < a < 1`
* `hform`: the form of the capability
* `hGm`: `G` is strictly increasing on `[0, 1]`
* `hG0`, `hG1`: `G 0 = 0` and `G 1 = 1`
* `hlam`, `hζ`: `0 < lam` and `0 < ζ`
* `hI`: formula (2) on every realised list of capabilities
* `h7`: the individual powers add at the products of the gadgets

The result is `G (x * y) = G x * G y` for all `x, y ∈ [0, 1]`. -/
theorem mul_of_addsAtPairs (ha : 0 < a) (ha1 : a < 1)
    (hform : ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm →
      σ.IsGoal h g → σ.start x = true → σ.capv C h g x = G (LevelCEndPow.tickDisc a σ h g x))
    (hGm : StrictMonoOn G (Icc 0 1)) (hG0 : G 0 = 0) (hG1 : G 1 = 1) (hlam : 0 < lam) (hζ : 0 < ζ)
    (hI : ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum) (h7 : AddsAtPairs I) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, G (x * y) = G x * G y := by
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ham : a ∈ Icc (0 : ℝ) 1 := ⟨ha.le, ha1.le⟩
  have hmem : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → x * y ∈ Icc (0 : ℝ) 1 :=
    fun hx hy => ⟨mul_nonneg hx.1 hy.1,
      (mul_le_mul hx.2 hy.2 hy.1 zero_le_one).trans_eq (one_mul 1)⟩
  have hnn : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → 0 ≤ G x := fun hx =>
    hG0 ▸ hGm.monotoneOn h0m hx hx.1
  have key : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, G (a * u * v) = G (a * u) * G v := by
    intro u hu v hv
    have nu := hnn (hmem ham hu)
    have e := pair_equation (f := fun c => c ^ ζ) (F := fun S => lam * Real.logb 2 S) ha hform hI
      hG0 (Real.zero_rpow hζ.ne') h7 1 1 1 true u v le_rfl hu hv (Or.inl rfl)
    simp only [Nat.cast_one, one_mul, ↓reduceIte, hG1, Real.one_rpow] at e
    have q1 := Real.rpow_nonneg nu ζ
    have q2 := Real.rpow_nonneg (hnn hv) ζ
    have q3 := Real.rpow_nonneg (hnn (hmem (hmem ham hu) hv)) ζ
    have p1 : 0 < 1 + G (a * u) ^ ζ := by linarith
    have p2 : 0 < 1 + G v ^ ζ := by linarith
    rw [← mul_add, ← Real.logb_mul p1.ne' p2.ne'] at e
    have e' := Real.logb_injOn_pos one_lt_two (mem_Ioi.2 (by linarith))
      (mem_Ioi.2 (mul_pos p1 p2)) (mul_left_cancel₀ hlam.ne' e)
    refine (Real.rpow_left_inj (hnn (hmem (hmem ham hu) hv)) (mul_nonneg nu (hnn hv)) hζ.ne').1 ?_
    rw [Real.mul_rpow nu (hnn hv)]
    linear_combination e'
  intro x hx y hy
  have hGa : 0 < G a := hG0 ▸ hGm h0m ham ha
  have e1 := key x hx y hy
  have e2 := key 1 h1m x hx
  have e3 := key 1 h1m (x * y) (hmem hx hy)
  rw [mul_one] at e2 e3
  refine mul_left_cancel₀ hGa.ne' ?_
  rw [← e3, ← mul_assoc, e1, e2, mul_assoc]

/-! ### The aggregate -/

/-- **The aggregate is linear in the individual power, without the power form of the capability**:
for `C = G(E a^τ)`, formula (2) for the individual power, and `P = Ψ(I)` at the start states of the
situations with one counted human, with `Ψ` continuous, (P8-Z) at the products of the gadgets makes
`Ψ` linear.

The first component has `k` goals that hold everywhere, the second any sum `S > 0`; the product has
the sum `k S`, so `Ψ (y + λ ld k) = Ψ y + Ψ (λ ld k)` for all `y`.  The numbers `t` with
`Ψ (y + t) = Ψ y + Ψ t` for all `y` are a closed subgroup of ℝ, and `λ ld ((n + 1) / n)` is in it
and tends to 0; so it is ℝ.

* `C`, `I`: the capability and the individual power (implicit)
* `G`, `a`: the capability is `G` of the mean of `a^τ` (implicit)
* `lam`, `ζ`: the parameters of formula (2) (implicit)
* `P`: the aggregate (implicit)
* `Ψ`: the function of the individual power (implicit)
* `ha`: `0 < a`
* `hform`: the form of the capability
* `hGc`: `G` is continuous on `[0, 1]`
* `hG0`, `hG1`: `G 0 = 0` and `G 1 = 1`
* `hlam`, `hζ`: `0 < lam` and `0 < ζ`
* `hI`: formula (2) on every realised list of capabilities
* `hP`: `P = Ψ(I)` at the start states of the admissible situations with one counted human
* `hΨ`: `Ψ` is continuous
* `h8`: the aggregates add at the products of the gadgets

The result is `Ψ y = μ * y` for some `μ`. -/
theorem linear_of_pAddsAtPairs_mean {P : PPObject ℝ} {Ψ : ℝ → ℝ} (ha : 0 < a)
    (hform : ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm →
      σ.IsGoal h g → σ.start x = true → σ.capv C h g x = G (LevelCEndPow.tickDisc a σ h g x))
    (hGc : ContinuousOn G (Icc 0 1)) (hG0 : G 0 = 0) (hG1 : G 1 = 1) (hlam : 0 < lam) (hζ : 0 < ζ)
    (hI : ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum)
    (hP : ∀ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.humans = [h] → σ.start x = true →
      σ.ppv P x = Ψ (σ.ipv I h x)) (hΨ : Continuous Ψ) (h8 : PAddsAtPairs P) :
    ∃ μ : ℝ, ∀ y, Ψ y = μ * y := by
  have key : ∀ k : ℕ, 1 ≤ k → ∀ y : ℝ,
      Ψ (y + lam * Real.logb 2 k) = Ψ y + Ψ (lam * Real.logb 2 k) := by
    intro k hk y
    obtain ⟨n, v, hn, hv, hS⟩ := exists_nat_mul_eq (g := fun q => G q ^ ζ)
      (hGc.rpow_const fun _ _ => Or.inr hζ.le) (by simp only [hG0, Real.zero_rpow hζ.ne'])
      (by simp only [hG1, Real.one_rpow, one_pos]) (Real.rpow_pos_of_pos two_pos (y / lam))
    have hy : lam * Real.logb 2 (2 ^ (y / lam)) = y := by
      rw [Real.logb_rpow two_pos (by norm_num)]
      field_simp
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hk)
    obtain ⟨⟨hA₁, hA₂, hA⟩, e1, e2, e3⟩ := pair_values (f := fun c => c ^ ζ)
      (F := fun S => lam * Real.logb 2 S) ha hform hI hG0 (Real.zero_rpow hζ.ne') k 0 n false 1 v
      hk ⟨zero_le_one, le_rfl⟩ ⟨hv.1.le, hv.2⟩ (Or.inr ⟨hn, hv.1⟩)
    simp only [Nat.cast_zero, zero_mul, add_zero, hG1, Real.one_rpow, mul_one] at e1
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add, hS, hy] at e2
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_mul, zero_add, add_zero, hS,
      Real.logb_mul hk0 (Real.rpow_pos_of_pos two_pos (y / lam)).ne', mul_add, hy] at e3
    have h := h8 _ _ _ _ hA₁ hA₂ hA (famT_kept false 1 n)
    rw [hP _ Mv.human St.start hA₁ rfl rfl, hP _ Mv.human St.start hA₂ rfl rfl, e1, e2] at h
    rw [add_comm y, add_comm (Ψ y), ← h, ← e3]
    exact (hP (par true (famT true k 0) (famP k 0 1) (famT false 1 n) (famP 1 n v)) Mv.human
      (St.start, St.start, .fresh) hA rfl rfl).symm
  have h0 : Ψ 0 = 0 := by simpa using key 1 le_rfl 0
  let A : AddSubgroup ℝ :=
    { carrier := {t | ∀ y, Ψ (y + t) = Ψ y + Ψ t}
      zero_mem' := fun y => by rw [add_zero, h0, add_zero]
      add_mem' := fun {s t} hs ht y => by rw [← add_assoc, ht, hs, ht s, add_assoc]
      neg_mem' := fun {t} ht y => by
        have e1 := ht (y + -t)
        have e2 := ht (-t)
        rw [neg_add_cancel_right] at e1
        rw [neg_add_cancel, h0] at e2
        linarith }
  have hmem : ∀ k : ℕ, 1 ≤ k → lam * Real.logb 2 k ∈ A := key
  have hcl : IsClosed (A : Set ℝ) := by
    have : (A : Set ℝ) = ⋂ y, {t | Ψ (y + t) = Ψ y + Ψ t} := by
      ext t
      rw [mem_iInter]
      exact Iff.rfl
    rw [this]
    exact isClosed_iInter fun y =>
      isClosed_eq (hΨ.comp (continuous_const.add continuous_id)) (continuous_const.add hΨ)
  have hde : Dense (A : Set ℝ) := by
    refine A.dense_of_not_isolated_zero fun ε hε => ?_
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    obtain ⟨n, hn⟩ := exists_nat_gt (lam / (ε * Real.log 2))
    have hn0 : (0 : ℝ) < n := (div_pos hlam (mul_pos hε hl2)).trans hn
    have hn1 : 1 ≤ n := by exact_mod_cast hn0
    have hq : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) / n := by
      rw [one_lt_div hn0]
      push_cast
      linarith
    refine ⟨_, A.sub_mem (hmem (n + 1) (Nat.le_add_left 1 n)) (hmem n hn1), ?_, ?_⟩
    · rw [← mul_sub, ← Real.logb_div (by positivity) hn0.ne']
      exact mul_pos hlam (Real.logb_pos one_lt_two hq)
    · rw [← mul_sub, ← Real.logb_div (by positivity) hn0.ne', Real.logb, ← mul_div_assoc,
        div_lt_iff₀ hl2]
      have hlog := Real.log_le_sub_one_of_pos (one_pos.trans hq)
      have hs : ((n + 1 : ℕ) : ℝ) / n - 1 = 1 / n := by
        push_cast
        field_simp
        ring
      rw [hs] at hlog
      rw [div_lt_iff₀ (mul_pos hε hl2)] at hn
      calc lam * Real.log (((n + 1 : ℕ) : ℝ) / n) ≤ lam * (1 / n) :=
            mul_le_mul_of_nonneg_left hlog hlam.le
        _ < ε * Real.log 2 := by
            rw [mul_one_div, div_lt_iff₀ hn0]
            linarith
  have hall : ∀ t : ℝ, t ∈ (A : Set ℝ) := fun t => by
    rw [← hcl.closure_eq, hde.closure_eq]
    exact mem_univ t
  exact linear_of_halfAdditive hΨ fun y z _ => hall z y

end Z2Gadget

open Z2Gadget

/-! ### The results on the axioms -/

/-- **Formula (2) with (I7-Zm) gives the power form of the capability** on the Tick domain [proved]:
`C = G(E a^τ)` by the axioms of the level C, `G` is multiplicative (`Z2Gadget.mul_of_addsAtPairs`),
and a continuous increasing multiplicative map of `[0, 1]` is a power (`LevelCEndPow.pow_of_mul`).

* `C`, `I`: the capability and the individual power (implicit)
* `h1`, `h2`, `h3`: (C1c), (C2a), (C3-t) on the Tick domain
* `h4`, `h5`: (C4-t), (C5a) with the steps read at the end of the event
* `hI`: formula (2) for the individual power
* `h7`: (I7-Zm)

The result is the power form of `C`. -/
theorem tickGACPowForm_of_paperForm {C : GACObject ℝ} {I : IPObject ℝ} (h1 : AxiomC1cTick C)
    (h2 : AxiomC2aTick C) (h3 : AxiomC3t C) (h4 : AxiomC4tEnd C) (h5 : AxiomC5aTickEnd C)
    (hI : TickIPPaperForm C I) (h7 : AxiomI7ZMatch I) : TickGACPowForm C := by
  obtain ⟨G, a, ha, ha1, hGc, hGm, hG0, hG1, hform⟩ := exists_mean_of_axioms h1 h2 h3 h4 h5
  obtain ⟨lam, ζ, hlam, hζ, hI⟩ := hI
  obtain ⟨s, hs, hG⟩ := LevelCEndPow.pow_of_mul hGc hGm hG0 hG1
    (mul_of_addsAtPairs ha ha1 hform hGm hG0 hG1 hlam (one_pos.trans hζ) hI
      (addsAtPairs_of_match h7))
  exact ⟨s, a, hs, ha, ha1, fun σ h g x hA hg hx =>
    (hform σ h g x hA hg hx).trans (hG _ (tickDisc_mem ha ha1.le hA hg x))⟩

/-- **Under the hypotheses of `TickZ2CDtEndMatch` its conclusion holds if and only if the capability
has the power form** [proved]: one direction is `tickGACPowForm_of_paperForm`, the other
`tickZ2MatchNonneg`.  (CD-t) is not used.

* `C`, `I`, `f`, `F`: the capability, the individual power and the two functions of the sum form
  (implicit)
* `hA`: the named hypothesis Q3 (`AdditiveOuter`)
* `h1`, `h2`, `h3`: (C1c), (C2a), (C3-t) on the Tick domain
* `h4`, `h5`: (C4-t), (C5a) with the steps read at the end of the event
* `hI`: the sum form of `I` with `f` and `F`
* `hnn`: `f ≥ 0` on `[0, 1]`
* `hp`: the sum form at the pairs
* `h7`: (I7-Zm)
* `h5a`: (I5a)

The result is the equivalence of formula (2) (`TickIPPaperForm`) and the power form of `C`. -/
theorem tickIPPaperForm_iff_tickGACPowForm {C : GACObject ℝ} {I : IPObject ℝ} {f F : ℝ → ℝ}
    (hA : AdditiveOuter) (h1 : AxiomC1cTick C) (h2 : AxiomC2aTick C) (h3 : AxiomC3t C)
    (h4 : AxiomC4tEnd C) (h5 : AxiomC5aTickEnd C) (hI : TickIPSumForm C I f F)
    (hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) (hp : TickIPSumFormPar C I f F) (h7 : AxiomI7ZMatch I)
    (h5a : AxiomI5aTick C I) : TickIPPaperForm C I ↔ TickGACPowForm C :=
  ⟨fun h => tickGACPowForm_of_paperForm h1 h2 h3 h4 h5 h h7,
    fun h => tickZ2MatchNonneg hA C I f F h hI hnn hp h7 h5a⟩

/-- **(P8-Zm) with formula (2) makes the aggregate `μ I`, without the power form of the capability
and without (I7-Zm)** [proved]: `Z2Gadget.linear_of_pAddsAtPairs_mean` for the capability
`C = G(E a^τ)` of the axioms of the level C.

* `C`, `I`: the capability and the individual power (implicit)
* `P`: the aggregate (implicit)
* `Ψ`: the function of the individual power (implicit)
* `h1`, `h2`, `h3`: (C1c), (C2a), (C3-t) on the Tick domain
* `h4`, `h5`: (C4-t), (C5a) with the steps read at the end of the event
* `hI`: formula (2) for the individual power
* `hP`: `P = Ψ(I)` at the start states of the admissible situations with one counted human
* `hΨ`: `Ψ` is continuous
* `h8`: (P8-Zm)

The result is `Ψ y = μ * y` for some `μ`. -/
theorem linear_of_axiomP8ZMatch_mean {C : GACObject ℝ} {I : IPObject ℝ} {P : PPObject ℝ}
    {Ψ : ℝ → ℝ} (h1 : AxiomC1cTick C) (h2 : AxiomC2aTick C) (h3 : AxiomC3t C)
    (h4 : AxiomC4tEnd C) (h5 : AxiomC5aTickEnd C) (hI : TickIPPaperForm C I)
    (hP : ∀ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.humans = [h] → σ.start x = true →
      σ.ppv P x = Ψ (σ.ipv I h x)) (hΨ : Continuous Ψ) (h8 : AxiomP8ZMatch P) :
    ∃ μ : ℝ, ∀ y, Ψ y = μ * y := by
  obtain ⟨G, a, ha, -, hGc, -, hG0, hG1, hform⟩ := exists_mean_of_axioms h1 h2 h3 h4 h5
  obtain ⟨lam, ζ, hlam, hζ, hI⟩ := hI
  exact linear_of_pAddsAtPairs_mean ha hform hGc hG0 hG1 hlam (one_pos.trans hζ) hI hP hΨ
    (pAddsAtPairs_of_match h8)

/-- **`TickP8ZCDtEndMatch` holds** [proved]: by `linear_of_axiomP8ZMatch_mean`.  Neither (CD-t) nor
(I7-Zm) nor the named hypothesis Q1 is used.

It has no parameters; the result is the claim `TickP8ZCDtEndMatch`. -/
theorem tickP8ZCDtEndMatch : TickP8ZCDtEndMatch := by
  intro _ C I P Ψ h1 h2 h3 h4 h5 _ hI hP _ _ h8 hΨ
  obtain ⟨μ, hμ⟩ := linear_of_axiomP8ZMatch_mean h1 h2 h3 h4 h5 hI hP
    (continuousOn_univ.1 hΨ) h8
  exact ⟨μ, fun σ h x hA hh hx => (hP σ h x hA hh hx).trans (hμ _)⟩

end SafeAgents
