import SafeAgents.Axiomatics.ClassicalProofsLottery
import Trial.Power.Z2MatchEndMap

/-!
# Trial: With whole time steps one claim on formula (2) fails: a capability without the power form

On the Tick domain (CD-t), a factor per duration of a sure wait, does not give the power form of the
capability: the log-periodic `C = ψ(E e^(−τ))`, `ψ = selCLogPer 1` (`levelCEndLogPerGAC`), meets the
axioms of the level C and (CD-t) and has no power form (`not_tickFirstTheoremGACPowEnd`).  This file
gives an individual power for it that meets the other hypotheses of `TickZ2CDtEndMatch`:
`I = ld ∑ (E e^(−τ))^8`, which is `F (∑ f(C))` with `f c = (ψ⁻¹ c)^8` and `F = ld` (wave 12, second
round of task S3TI).

* (I7-Zm) and the sum form are those of the power for the capability `E e^(−τ)`; they do not depend
  on the function `ψ`.
* (I5a) speaks of sums of capabilities, and so needs `f` strictly convex
  (`LevelCEndLP.lpInv_pow_strictConvexOn`).  The derivative of `f` at `ψ u` is `8 u^7 / ψ'(u)`;
  `ψ'` grows by at most `π ln (v / u)` from `u` to `v` and is at least `1/2`, so `u^7 / ψ'(u)` is
  strictly increasing.  A small exponent does not do: with the exponent 2 the function `f` is not
  convex [by hand].
* Formula (2) for `C` and (I7-Zm) would give the power form of `C` (`tickGACPowForm_of_paperForm`).

So `not_tickZ2CDtEndMatch`.  What does hold under the hypotheses of the claim is formula (2) for a
changed capability (`Trial/Power/Z2MatchEndRescale.lean`).
-/

namespace SafeAgents

open Set Z2Gadget

namespace LevelCEndLP

/-! ### The derivative of the log-periodic function -/

/-- **the derivative of `ψ = selCLogPer 1`** away from 0 (`lp_hasDerivAt` with `ω = 1`):
`1 + ε sin θ + 2π ε cos θ` with `θ = 2π ln v` and `ε = 1 / (2 (1 + 2π))`.

* `v`: the point

The result is a real number. -/
noncomputable def lpDeriv (v : ℝ) : ℝ :=
  (1 + 1 / (2 * (1 + 2 * Real.pi)) * Real.sin (2 * Real.pi * Real.log v / 1)) +
    1 / (2 * (1 + 2 * Real.pi)) * Real.cos (2 * Real.pi * Real.log v / 1) * (2 * Real.pi / 1)

/-- `lpDeriv` is at least `1/2` (`selCLogPer_deriv_ge`).

* `v`: the point

The result is `1 / 2 ≤ lpDeriv v`. -/
theorem half_le_lpDeriv (v : ℝ) : 1 / 2 ≤ lpDeriv v := selCLogPer_deriv_ge 1 one_pos v

/-- **The derivative of `ψ` grows by at most `π` times the growth of the logarithm**: sine and
cosine have the Lipschitz constant 1, and `ε (1 + 2π) = 1/2`.

* `u`, `v`: the two points (implicit)
* `hu`: `0 < u`
* `huv`: `u < v`

The result is `lpDeriv v ≤ lpDeriv u + π (ln v − ln u)`. -/
theorem lpDeriv_le_add {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    lpDeriv v ≤ lpDeriv u + Real.pi * (Real.log v - Real.log u) := by
  have hpi := Real.pi_pos
  have ht0 : 0 < Real.log v - Real.log u := sub_pos.2 (Real.log_lt_log hu huv)
  have h3 : |2 * Real.pi * Real.log v / 1 - 2 * Real.pi * Real.log u / 1| =
      2 * Real.pi * (Real.log v - Real.log u) := by
    rw [show 2 * Real.pi * Real.log v / 1 - 2 * Real.pi * Real.log u / 1 =
      2 * Real.pi * (Real.log v - Real.log u) by ring]
    exact abs_of_pos (by positivity)
  have h1 := (abs_le.1 (Real.abs_sin_sub_sin_le (2 * Real.pi * Real.log v / 1)
    (2 * Real.pi * Real.log u / 1))).2
  have h2 := (abs_le.1 (Real.abs_cos_sub_cos_le (2 * Real.pi * Real.log v / 1)
    (2 * Real.pi * Real.log u / 1))).2
  rw [h3] at h1 h2
  have hε : 0 < 1 / (2 * (1 + 2 * Real.pi)) := by positivity
  have e : 1 / (2 * (1 + 2 * Real.pi)) * (1 + 2 * Real.pi) = 1 / 2 := by
    field_simp
  have a1 := mul_le_mul_of_nonneg_left h1 hε.le
  have a2 := mul_le_mul_of_nonneg_left h2
    (mul_nonneg hε.le (show 0 ≤ 2 * Real.pi by positivity))
  unfold lpDeriv
  generalize 1 / (2 * (1 + 2 * Real.pi)) = ε at *
  generalize Real.sin (2 * Real.pi * Real.log v / 1) = sv at *
  generalize Real.sin (2 * Real.pi * Real.log u / 1) = su at *
  generalize Real.cos (2 * Real.pi * Real.log v / 1) = cv at *
  generalize Real.cos (2 * Real.pi * Real.log u / 1) = cu at *
  generalize Real.log v - Real.log u = t at *
  have e' : ε * (2 * Real.pi * t) + ε * (2 * Real.pi) * (2 * Real.pi * t) = Real.pi * t := by
    linear_combination (2 * Real.pi * t) * e
  rw [div_one]
  linarith

/-- **`u^7 / ψ'(u)` is strictly increasing** on the positive numbers: from `u` to `v` the seventh
power grows by the factor `e^(7 t) ≥ 1 + 7 t`, `t = ln v − ln u`, and `ψ'` by the factor
`1 + 2π t` at most.

* `u`, `v`: the two points (implicit)
* `hu`: `0 < u`
* `huv`: `u < v`

The result is `u^7 ψ'(v) < v^7 ψ'(u)`. -/
theorem pow_mul_lpDeriv_lt {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    u ^ 7 * lpDeriv v < v ^ 7 * lpDeriv u := by
  have hv : 0 < v := hu.trans huv
  have ht0 : 0 < Real.log v - Real.log u := sub_pos.2 (Real.log_lt_log hu huv)
  have hle := lpDeriv_le_add hu huv
  have hD := half_le_lpDeriv u
  have hpi2 := Real.pi_lt_d2
  have hvu : v = u * Real.exp (Real.log v - Real.log u) := by
    rw [Real.exp_sub, Real.exp_log hv, Real.exp_log hu]
    field_simp
  have hv7 : v ^ 7 = u ^ 7 * Real.exp (7 * (Real.log v - Real.log u)) := by
    conv_lhs => rw [hvu, mul_pow, ← Real.exp_nat_mul]
    norm_num
  rw [hv7, mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ (pow_pos hu 7)
  have hexp := Real.add_one_le_exp (7 * (Real.log v - Real.log u))
  generalize Real.log v - Real.log u = t at *
  calc lpDeriv v ≤ lpDeriv u + Real.pi * t := hle
    _ < (7 * t + 1) * lpDeriv u := by
        nlinarith [mul_pos ht0 (sub_pos.2 hpi2), mul_le_mul_of_nonneg_left hD ht0.le]
    _ ≤ Real.exp (7 * t) * lpDeriv u :=
        mul_le_mul_of_nonneg_right hexp (by linarith)

/-! ### The inner function -/

/-- `lpInv 0 = 0`, since `selCLogPer 1 0 = 0`.

It has no parameters; the result is that equality. -/
theorem lpInv_zero : lpInv 0 = 0 := by
  have h := lp_inv_apply 0
  rwa [selCLogPer_zero] at h

/-- `lpInv` is positive on the positive numbers.

* `c`: the point (implicit)
* `hc`: `0 < c`

The result is `0 < lpInv c`. -/
theorem lpInv_pos {c : ℝ} (hc : 0 < c) : 0 < lpInv c := by
  rw [← lpInv_zero]
  exact lpInv_strictMono hc

/-- `lpInv` is continuous: it is strictly increasing and onto the line.

It has no parameters; the result is the continuity. -/
theorem lpInv_continuous : Continuous lpInv :=
  lpInv_strictMono.monotone.continuous_of_surjective fun x => ⟨selCLogPer 1 x, lp_inv_apply x⟩

/-- **The derivative of `c ↦ (ψ⁻¹ c)^8`** at a positive point `c = ψ u` is `8 u^7 / ψ'(u)`.

* `c`: the point (implicit)
* `hc`: `0 < c`

The result is the derivative, with `u = lpInv c`. -/
theorem lpInv_pow_hasDerivAt {c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun c => lpInv c ^ 8) (8 * lpInv c ^ 7 / lpDeriv (lpInv c)) c := by
  have hne : lpDeriv (lpInv c) ≠ 0 := by linarith [half_le_lpDeriv (lpInv c)]
  have h : HasDerivAt lpInv (lpDeriv (lpInv c))⁻¹ c :=
    HasDerivAt.of_local_left_inverse lpInv_continuous.continuousAt
      (lp_hasDerivAt 1 (lpInv_pos hc).ne') hne (Filter.Eventually.of_forall lp_apply_inv)
  refine (h.pow 8).congr_deriv ?_
  norm_num
  ring

/-- **The function `c ↦ (ψ⁻¹ c)^8` is strictly convex** on `[0, ∞)`: its derivative is strictly
increasing on the positive numbers (`pow_mul_lpDeriv_lt`).

It has no parameters; the result is the strict convexity. -/
theorem lpInv_pow_strictConvexOn : StrictConvexOn ℝ (Ici 0) fun c => lpInv c ^ 8 := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0)
    (lpInv_continuous.pow 8).continuousOn ?_
  rw [interior_Ici]
  intro x hx y hy hxy
  have hx' := lpInv_pos (mem_Ioi.1 hx)
  have h := pow_mul_lpDeriv_lt hx' (lpInv_strictMono hxy)
  have h1 := half_le_lpDeriv (lpInv x)
  have h2 := half_le_lpDeriv (lpInv y)
  rw [(lpInv_pow_hasDerivAt (mem_Ioi.1 hx)).deriv, (lpInv_pow_hasDerivAt (mem_Ioi.1 hy)).deriv,
    div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

end LevelCEndLP

open LevelCEndLP

/-! ### The counter-model -/

/-- **The hypotheses of `TickZ2CDtEndMatch` hold for a capability without the power form** [proved]:
`C = ψ(E e^(−τ))` with the log-periodic `ψ = selCLogPer 1` (`levelCEndLogPerGAC`),
`I = ld ∑ (E e^(−τ))^8`, `f c = (ψ⁻¹ c)^8` and `F S = ld S`.

It has no parameters; the result is three parts: the axioms of the level C with (CD-t) at the end;
the hypotheses on the individual power in the order of the claim; that `C` has no power form. -/
theorem levelCEndLogPerGAC_z2_hypotheses :
    let C := levelCEndLogPerGAC
    let I := powIP (levelCEndGAC 1) 1 8
    let f : ℝ → ℝ := fun c => lpInv c ^ (8 : ℝ)
    let F : ℝ → ℝ := fun S => 1 * Real.logb 2 S
    (AxiomC1cTick C ∧ AxiomC2aTick C ∧ AxiomC3t C ∧ AxiomC4tEnd C ∧ AxiomC5aTickEnd C ∧
      AxiomCDtTick C) ∧
    (TickIPSumForm C I f F ∧ (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) ∧ TickIPSumFormPar C I f F ∧
      AxiomI7ZMatch I ∧ AxiomI5aTick C I) ∧ ¬ TickGACPowForm C := by
  have hf8 : (fun c => lpInv c ^ (8 : ℝ)) = fun c => lpInv c ^ 8 :=
    funext fun c => Real.rpow_ofNat _ 8
  have hψ : ∀ c, (fun c => lpInv c ^ (8 : ℝ)) (selCLogPer 1 c) = c ^ (8 : ℝ) := fun c => by
    simp only [lp_inv_apply]
  have hI₀ := tickIPSumForm_of_SM
    (smIPSumForm_powIP (ω := 1) zero_le_one (lam := 1) (ζ := 8) one_pos (by norm_num))
  have hI : TickIPSumForm levelCEndLogPerGAC (powIP (levelCEndGAC 1) 1 8)
      (fun c => lpInv c ^ (8 : ℝ)) (fun S => 1 * Real.logb 2 S) :=
    tickIPSumForm_mapGAC (ψ := selCLogPer 1)
      (by rw [hf8]; exact (lpInv_continuous.pow 8).continuousOn)
      (by simp only [lpInv_zero]; exact Real.zero_rpow (by norm_num)) hψ hI₀
  refine ⟨⟨levelCEndLogPerGAC_axiomC1cTick, levelCEndLogPerGAC_axiomC2aTick,
    levelCEndLogPerGAC_axiomC3t, levelCEndLogPerGAC_axiomC4tEnd, levelCEndLogPerGAC_axiomC5aTickEnd,
    levelCEndLogPerGAC_axiomCDtTick⟩, ⟨hI, fun x hx => ?_, ?_, ?_, ?_⟩,
    levelCEndLogPerGAC_not_tickGACPowForm⟩
  · refine Real.rpow_nonneg ?_ _
    rw [← lpInv_zero]
    exact lpInv_strictMono.monotone hx.1
  · exact tickIPSumFormPar_mapGAC (ψ := selCLogPer 1) hψ
      (tickIPSumFormPar_of_SM (smIPSumFormPar_powIP (levelCEndGAC 1) 1 8))
  · exact axiomI7ZMatch_of_SM (axiomI7ZSMMatch_powIP zero_le_one 1 8)
  · refine axiomI5aTick_of_strictConvexOn hI (by rw [hf8]; exact lpInv_pow_strictConvexOn)
      fun m v hm => ?_
    obtain ⟨m₀, hm₀, rfl⟩ := (tickIPAt_mapGAC (ψ := selCLogPer 1)).1 hm
    obtain ⟨n₀, p₀, -⟩ := value_powIP zero_le_one 1 8 (smIPAt_of_tick hm₀)
    refine ⟨fun c hc => ?_, ?_⟩
    · obtain ⟨c₀, hc₀, rfl⟩ := Multiset.mem_map.1 hc
      rw [← selCLogPer_zero 1]
      exact (lp_strictMono 1 one_pos).monotone (n₀ c₀ hc₀)
    · rw [Multiset.map_map]
      exact p₀.trans_eq (congrArg Multiset.sum (Multiset.map_congr rfl fun c _ => (hψ c).symm))

/-- **`TickZ2CDtEndMatch` is false** [proved]: with the objects of
`levelCEndLogPerGAC_z2_hypotheses` its conclusion, formula (2) for `C`, would give the power form
of `C` by (I7-Zm) (`tickGACPowForm_of_paperForm`), which `C` has not.  The two named hypotheses Q1
and Q3 are theorems.

It has no parameters; the result is the negation of the claim. -/
theorem not_tickZ2CDtEndMatch : ¬ TickZ2CDtEndMatch := by
  intro hc
  obtain ⟨⟨h1, h2, h3, h4, h5, hD⟩, ⟨hI, hnn, hp, h7, h5a⟩, hn⟩ := levelCEndLogPerGAC_z2_hypotheses
  exact hn (tickGACPowForm_of_paperForm h1 h2 h3 h4 h5 (hc quasiArithRepLottery_holds
    additiveOuter_holds _ _ _ _ h1 h2 h3 h4 h5 hD hI hnn hp h7 h5a) h7)

end SafeAgents
