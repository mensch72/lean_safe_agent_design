import Trial.Power.Z2MatchEndMap

/-!
# What holds under the hypotheses of `TickZ2CDtEndMatch`: formula (2) for a changed capability

`TickZ2CDtEndMatch` is false (`Trial/Power/Z2MatchEndNot.lean`): with (CD-t) on the Tick domain the
capability is `C = G(E a^τ)` with a `G` that need not be a power, and formula (2) for `C` would make
it one.  Under the same hypotheses formula (2) holds for a changed capability `H(C)`
(`exists_rescaled_paperForm`; wave 12, second round of task S3TI): there is `H`, continuous and
strictly increasing on `[0, 1]` with `H 0 = 0` and `H 1 = 1`, such that

* `H(C)` has the power form, `H(C) = (E a^τ)^s`;
* a sure wait multiplies `H(C)` by the same factor as `C`;
* `I = λ ld ∑ H(C)^ζ` with `λ > 0` and `ζ > 1`.

The function is `H = (G⁻¹)^s`, where `a^s` is the factor of a wait of one unit.  The proof of
`ζ > 1`: by (CD-t) the inner function `f` meets `f (φ c) = r f c` with `φ = a^s` and
`r = a^(s ζ)`, and (I5a) makes `f` strictly superadditive; if `r ≥ φ`, then `f c / c` has a least
value on `(0, 1]`, which the superadditivity excludes (`Z2Gadget.ratio_lt_of_super`).  (CD-t) is
used for the factors and for `ζ > 1` only: for `H = G⁻¹`, that is `H(C) = E a^τ`, the exponent is
`s ζ`, which is positive and need not be above 1 [by hand].
-/

namespace SafeAgents

open Set Z2Gadget

/-- **`φ` gives the factors of the sure waits for `C`** on the Tick domain: the condition of (CD-t)
for a given `φ`; (CD-t) says that some `φ` exists (`axiomCDtTick_iff_waitFactors`).

* `C`: the capability object
* `φ`: the factor of a sure wait, as a function of its duration

The result is the proposition that `C(x₀) = φ(d) C(x)` whenever `x₀` is a sure wait of the duration
`d` before `x`, for a goal of a counted human in an admissible situation of the Tick domain. -/
def TickWaitFactors (C : GACObject ℝ) (φ : ℤ → ℝ) : Prop :=
  ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x₀ x : σ.X) (d : ℤ), σ.Adm → σ.IsGoal h g →
    σ.SureWait h g x₀ x d → σ.capv C h g x₀ = φ d * σ.capv C h g x

/-- (CD-t) on the Tick domain says that the factors of the sure waits exist.

* `C`: the capability object (implicit)

The result is the equivalence. -/
theorem axiomCDtTick_iff_waitFactors {C : GACObject ℝ} :
    AxiomCDtTick C ↔ ∃ φ, TickWaitFactors C φ := Iff.rfl

namespace Z2Gadget

/-! ### The exponent -/

/-- **A strictly superadditive function with a scaling law shrinks faster than its argument**: if
`f (φ x) = r f x` on `[0, 1]` with `0 < φ < 1`, then `r < φ`.  If `r ≥ φ`, the least value `m` of
`f c / c` on `[φ, 1]` is a lower bound on `(0, 1]`; at the point `c₀` where it is taken,
`f (c₀ / 3) + f (2 c₀ / 3) ≥ m c₀ = f c₀`, against the superadditivity.

* `f`: the function (implicit)
* `φ`, `r`: the two factors (implicit)
* `hφ`, `hφ1`: `0 < φ < 1`
* `hc`: `f` is continuous on `[0, 1]`
* `hnn`: `f ≥ 0` on `[0, 1]`
* `hs`: `f (φ x) = r f x` on `[0, 1]`
* `hsup`: `f x + f y < f (x + y)` for `0 < x < y` with `x + y ≤ 1`

The result is `r < φ`. -/
theorem ratio_lt_of_super {f : ℝ → ℝ} {φ r : ℝ} (hφ : 0 < φ) (hφ1 : φ < 1)
    (hc : ContinuousOn f (Icc 0 1)) (hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    (hs : ∀ x ∈ Icc (0 : ℝ) 1, f (φ * x) = r * f x)
    (hsup : ∀ x y : ℝ, 0 < x → x < y → x + y ≤ 1 → f x + f y < f (x + y)) : r < φ := by
  by_contra hr
  have hr := not_lt.1 hr
  have hsub : Icc φ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hφ.le
  obtain ⟨c₀, hc₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hφ1.le)
    ((hc.mono hsub).div continuousOn_id fun x hx => (hφ.trans_le hx.1).ne')
  have h0 : 0 < c₀ := hφ.trans_le hc₀.1
  obtain ⟨m, hm⟩ : ∃ m, m = f c₀ / c₀ := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := hm ▸ div_nonneg (hnn _ (hsub hc₀)) h0.le
  have hbase : ∀ c, φ ≤ c → c ≤ 1 → m * c ≤ f c := fun c h1 h2 =>
    (le_div_iff₀ (hφ.trans_le h1)).1 (hm ▸ hmin ⟨h1, h2⟩)
  have key : ∀ n : ℕ, ∀ c, φ ^ (n + 1) ≤ c → c ≤ 1 → m * c ≤ f c := by
    intro n
    induction n with
    | zero => exact fun c h1 h2 => hbase c (by rwa [zero_add, pow_one] at h1) h2
    | succ n ih =>
      intro c h1 h2
      have hcp : 0 < c := (pow_pos hφ _).trans_le h1
      rcases le_total φ c with h | h
      · exact hbase c h h2
      · have hq : φ * (c / φ) = c := mul_div_cancel₀ c hφ.ne'
        have k1 : c / φ ≤ 1 := (div_le_one hφ).2 h
        have k2 : φ ^ (n + 1) ≤ c / φ := by
          rw [le_div_iff₀ hφ, ← pow_succ]
          exact h1
        have k3 := ih _ k2 k1
        have k0 : 0 ≤ c / φ := (div_pos hcp hφ).le
        rw [← hq, hs _ ⟨k0, k1⟩]
        calc m * (φ * (c / φ)) = φ * (m * (c / φ)) := by ring
          _ ≤ r * (m * (c / φ)) := mul_le_mul_of_nonneg_right hr (mul_nonneg hm0 k0)
          _ ≤ r * f (c / φ) := mul_le_mul_of_nonneg_left k3 (hφ.le.trans hr)
  have hall : ∀ c, 0 < c → c ≤ 1 → m * c ≤ f c := fun c h1 h2 => by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h1 hφ1
    exact key n c ((pow_le_pow_of_le_one hφ.le hφ1.le (Nat.le_succ n)).trans hn.le) h2
  have e1 := hsup (c₀ / 3) (2 * c₀ / 3) (by linarith) (by linarith) (by linarith [hc₀.2])
  have e2 := hall (c₀ / 3) (by linarith) (by linarith [hc₀.2])
  have e3 := hall (2 * c₀ / 3) (by linarith) (by linarith [hc₀.2])
  have e4 : f c₀ = m * c₀ := by rw [hm, div_mul_cancel₀ _ h0.ne']
  rw [show c₀ / 3 + 2 * c₀ / 3 = c₀ by ring, e4] at e1
  linarith

/-! ### The waits -/

variable {C : GACObject ℝ} {G : ℝ → ℝ} {a : ℝ}

/-- **The factor of a sure wait of one unit as an equation for `G`**: at the states `node () 1` and
`node () 0` of the gadget `TickFirstGAC.one q` the mean discounts are `a q` and `q`.

* `q`: a number
* `C`: the capability object (implicit)
* `G`, `a`: the capability is `G` of the mean of `a^τ` (implicit)
* `φ`: the factors of the sure waits (implicit)
* `hform`: the form of the capability
* `hφ`: `φ` gives the factors of the sure waits for `C`

The result is `G (a q) = φ(1) G q` for `q ∈ [0, 1]`. -/
theorem wait_equation {φ : ℤ → ℝ}
    (hform : ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm →
      σ.IsGoal h g → σ.start x = true → σ.capv C h g x = G (LevelCEndPow.tickDisc a σ h g x))
    (hφ : TickWaitFactors C φ) : ∀ q ∈ Icc (0 : ℝ) 1, G (a * q) = φ 1 * G q := by
  intro q hq
  have hs := TickFirstGAC.one_wf hq
  have hA := TickGadget.sit_adm hs
  have hg := TickGadget.isGoal (TickFirstGAC.one q)
  have ht : ∀ n : ℕ, LevelCEndPow.tickDisc a (TickGadget.sit (TickFirstGAC.one q)) SMGadget.Mv.human
      SMGadget.Gl.main (TickGadget.St.node () n) = q * a ^ n := fun n =>
    LevelCEndPow.tickDisc_of_mixLaw a (TickGadget.hitTimeLaw_node (TickFirstGAC.one q) _ () n)
  have e := hφ _ _ _ (TickGadget.St.node () 1) (TickGadget.St.node () 0) 1 hA hg
    ⟨rfl, rfl, rfl, rfl, TickGadget.eventDuration_node_succ _ () 0,
      LevelCEndPow.tick_nextLaw_node_succ hs () 0⟩
  rwa [hform _ _ _ _ hA hg rfl, hform _ _ _ _ hA hg rfl, ht, ht, pow_one, pow_zero, mul_one,
    mul_comm q a] at e

/-- **The equation for one unit gives that for every duration**: `G (a^d y) = ρ^d G y` for an
integer `d`, if `y` and `a^d y` lie in `[0, 1]`.

* `G`, `a`: the function and the discount per unit (implicit)
* `ρ`: the factor of one unit (implicit)
* `ha`, `ha1`: `0 < a ≤ 1`
* `hρ`: `0 < ρ`
* `hG`: `G (a q) = ρ G q` for `q ∈ [0, 1]`
* `d`: the duration
* `y`: the point (implicit)
* `hy`, `hy'`: `y` and `a^d y` lie in `[0, 1]`

The result is the equation for `d`. -/
theorem wait_zpow {ρ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hρ : 0 < ρ)
    (hG : ∀ q ∈ Icc (0 : ℝ) 1, G (a * q) = ρ * G q) (d : ℤ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hy' : a ^ d * y ∈ Icc (0 : ℝ) 1) : G (a ^ d * y) = ρ ^ d * G y := by
  have hn : ∀ n : ℕ, ∀ q ∈ Icc (0 : ℝ) 1, G (a ^ n * q) = ρ ^ n * G q := by
    intro n
    induction n with
    | zero => exact fun q _ => by simp only [pow_zero, one_mul]
    | succ n ih =>
      intro q hq
      have h : a ^ n * q ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg (pow_nonneg ha.le n) hq.1,
        (mul_le_mul (pow_le_one₀ ha.le ha1) hq.2 hq.1 zero_le_one).trans_eq (one_mul 1)⟩
      rw [pow_succ', mul_assoc, hG _ h, ih q hq, pow_succ', mul_assoc]
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · rw [zpow_natCast, zpow_natCast]
    exact hn n y hy
  · rw [zpow_neg, zpow_natCast] at hy' ⊢
    have h := hn n _ hy'
    rw [mul_inv_cancel_left₀ (pow_pos ha n).ne'] at h
    rw [h, zpow_neg, zpow_natCast, inv_mul_cancel_left₀ (pow_pos hρ n).ne']

end Z2Gadget

/-! ### Formula (2) for the changed capability -/

/-- **Under the hypotheses of `TickZ2CDtEndMatch` formula (2) holds for a changed capability**
[proved]: `I = λ ld ∑ H(C)^ζ` with `λ > 0` and `ζ > 1`, where `H(C)` has the power form and the same
factors of the sure waits as `C`.  The hypotheses hold together, for a `C` with the power form
(`endMatch_tickZ2_hypotheses`) and for one without it (`levelCEndLogPerGAC_z2_hypotheses`).

* `C`, `I`, `f`, `F`: the capability, the individual power and the two functions of the sum form
  (implicit)
* `hAO`: the named hypothesis Q3 (`AdditiveOuter`)
* `h1`, `h2`, `h3`: (C1c), (C2a), (C3-t) on the Tick domain
* `h4`, `h5`: (C4-t), (C5a) with the steps read at the end of the event
* `hD`: (CD-t) on the Tick domain
* `hI`: the sum form of `I` with `f` and `F`
* `hnn`: `f ≥ 0` on `[0, 1]`
* `h7`: (I7-Zm)
* `h5a`: (I5a)

The result is the existence of `H` and `φ`: `H` is continuous and strictly increasing on `[0, 1]`
with `H 0 = 0` and `H 1 = 1`; `mapGAC H C`, the capability `H(C)`, has the power form; `φ` gives the
factors of the sure waits for `C` and for `H(C)`; and formula (2) holds for `H(C)` and `I`. -/
theorem exists_rescaled_paperForm {C : GACObject ℝ} {I : IPObject ℝ} {f F : ℝ → ℝ}
    (hAO : AdditiveOuter) (h1 : AxiomC1cTick C) (h2 : AxiomC2aTick C) (h3 : AxiomC3t C)
    (h4 : AxiomC4tEnd C) (h5 : AxiomC5aTickEnd C) (hD : AxiomCDtTick C) (hI : TickIPSumForm C I f F)
    (hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) (h7 : AxiomI7ZMatch I) (h5a : AxiomI5aTick C I) :
    ∃ (H : ℝ → ℝ) (φ : ℤ → ℝ), ContinuousOn H (Icc 0 1) ∧ StrictMonoOn H (Icc 0 1) ∧ H 0 = 0 ∧
      H 1 = 1 ∧ TickGACPowForm (mapGAC H C) ∧
      (TickWaitFactors C φ ∧ TickWaitFactors (mapGAC H C) φ) ∧ TickIPPaperForm (mapGAC H C) I := by
  obtain ⟨G, a, ha, ha1, hGc, hGm, hG0, hG1, hform⟩ := exists_mean_of_axioms h1 h2 h3 h4 h5
  obtain ⟨e, hec, hem, he0, he1, hge, heg⟩ := SMFirstGAC.exists_inv_Icc hGc hGm hG0 hG1
  obtain ⟨φ, hφ⟩ := axiomCDtTick_iff_waitFactors.1 hD
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ham : a ∈ Icc (0 : ℝ) 1 := ⟨ha.le, ha1.le⟩
  -- the factor of one unit, and the exponent `s` with `a ^ s` that factor
  have hw := wait_equation hform hφ
  have hφa : G a = φ 1 := by
    have h := hw 1 h1m
    rwa [mul_one, hG1, mul_one] at h
  have hρ : 0 < φ 1 := by
    rw [← hφa, ← hG0]
    exact hGm h0m ham ha
  have hρ1 : φ 1 < 1 := by
    rw [← hφa]
    exact (hGm ham h1m ha1).trans_eq hG1
  have hs : 0 < Real.logb a (φ 1) := Real.logb_pos_of_base_lt_one ha ha1 hρ hρ1
  have has : a ^ Real.logb a (φ 1) = φ 1 := Real.rpow_logb ha ha1.ne hρ
  generalize Real.logb a (φ 1) = s at hs has
  -- the power form of the changed capability
  have hval : ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv (mapGAC (fun c => e c ^ s) C) h g x =
        LevelCEndPow.tickDisc a σ h g x ^ s := fun σ h g x hA hg hx => by
    rw [capv_mapGAC, hform σ h g x hA hg hx, heg _ (tickDisc_mem ha ha1.le hA hg x)]
  have hpow : TickGACPowForm (mapGAC (fun c => e c ^ s) C) := ⟨s, a, hs, ha, ha1, hval⟩
  -- the inner function is a power of the mean discount
  obtain ⟨hf1, lam, η, hlam, -, hfG, hF⟩ := power_of_addsAtPairs hAO ha ha1 hform hGc hGm hG0
    hG1.le hI hnn h5a (addsAtPairs_of_match h7)
  rw [hG1] at hf1 hfG hF
  have hfe : ∀ c ∈ Icc (0 : ℝ) 1, f c = f 1 * e c ^ η := fun c hc => by
    rw [← hfG _ (hge c hc).1, (hge c hc).2]
  -- its exponent
  have hη : s < η := by
    have hr : a ^ η < φ 1 := by
      refine ratio_lt_of_super hρ hρ1 hI.1 hnn (fun c hc => ?_) ?_
      · have hy := (hge c hc).1
        have hay : a * e c ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ha.le hy.1,
          (mul_le_mul ha1.le hy.2 hy.1 zero_le_one).trans_eq (one_mul 1)⟩
        have h := hw _ hy
        rw [(hge c hc).2] at h
        rw [← h, hfG _ hay, hfe c hc, Real.mul_rpow ha.le hy.1]
        ring
      · have h := super_of_axiomI5aTick ha hform hI.2.2.2.2 hGc hG0 (one_pos.trans_eq hG1.symm)
          hI.2.1
          (hG1.symm ▸ hnn) hI.2.2.2.1 h5a
        rwa [hG1] at h
    rw [← has] at hr
    exact (Real.rpow_lt_rpow_left_iff_of_base_lt_one ha ha1).1 hr
  refine ⟨fun c => e c ^ s, φ, hec.rpow_const fun _ _ => Or.inr hs.le, fun x hx y hy hxy =>
    Real.rpow_lt_rpow (hge x hx).1.1 (hem hx hy hxy) hs, by simp only [he0, Real.zero_rpow hs.ne'],
    by simp only [he1, Real.one_rpow], hpow, ⟨hφ, ?_⟩, lam, η / s, hlam, (one_lt_div hs).2 hη, ?_⟩
  · -- the factors of the sure waits
    intro σ h g x₀ x d hA hg hx
    have hy := tickDisc_mem ha ha1.le hA hg x
    have hy₀ := tickDisc_mem ha ha1.le hA hg x₀
    have hd := LevelCEndPow.tickDisc_sureWait a ha σ hA hg hx.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2
    have hc := hφ σ h g x₀ x d hA hg hx
    rw [hform σ h g x₀ hA hg hx.1, hform σ h g x hA hg hx.2.1] at hc
    rw [hval σ h g x₀ hA hg hx.1, hval σ h g x hA hg hx.2.1]
    rw [hd] at hy₀ hc ⊢
    generalize LevelCEndPow.tickDisc a σ h g x = y at hy hy₀ hc ⊢
    rcases hy.1.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, Real.zero_rpow hs.ne', mul_zero]
    · have hGy : 0 < G y := hG0 ▸ hGm h0m hy h0
      rw [wait_zpow ha ha1.le hρ hw d hy hy₀] at hc
      rw [← mul_right_cancel₀ hGy.ne' hc, Real.mul_rpow (zpow_nonneg ha.le d) hy.1,
        ← Real.rpow_intCast a d, ← Real.rpow_mul ha.le, mul_comm (d : ℝ) s, Real.rpow_mul ha.le,
        has, Real.rpow_intCast]
  · -- formula (2)
    intro m v hm
    obtain ⟨hm1, hm2⟩ := entries_of_powForm hpow hm
    obtain ⟨m₀, hm₀, rfl⟩ := tickIPAt_mapGAC.1 hm
    have hmem : ∀ c ∈ m₀, c ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨σ, h, x, goals, tg, vol, hA, hh, hL, -, hx, rfl, -⟩ := hm₀
      intro c hc
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hc)
      have hg' : σ.IsGoal h g := ⟨hh, by rw [hL]; exact hg⟩
      have hy := tickDisc_mem ha ha1.le hA hg' x
      show σ.capv C h g x ∈ Icc (0 : ℝ) 1
      rw [hform σ h g x hA hg' hx]
      exact ⟨hG0 ▸ hGm.monotoneOn h0m hy hy.1, hG1 ▸ hGm.monotoneOn hy h1m hy.2⟩
    have hinner : m₀.map f = (m₀.map fun c => e c ^ s).map fun y => f 1 * y ^ (η / s) := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun c hc => ?_
      rw [hfe c (hmem c hc), Function.comp_apply, ← Real.rpow_mul (hge c (hmem c hc)).1.1,
        mul_div_cancel₀ _ hs.ne']
    rw [hI.2.2.2.2 m₀ v hm₀, hinner]
    refine value_of_power (f := fun y => f 1 * y ^ (η / s)) ?_ (fun x _ => ?_) (fun S hS => ?_)
      hm1 hm2
    · simpa only [Real.one_rpow, mul_one] using hf1
    · simp only [Real.one_rpow, mul_one]
    · simp only [Real.one_rpow, mul_one]
      exact hF S hS

end SafeAgents
