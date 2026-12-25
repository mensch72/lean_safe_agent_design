import SafeAgents.Power.Axioms.SMInstTAgg
import SafeAgents.Power.Axioms.SMMultiRace

/-!
# Level T, instant reading: the axioms leave T free where P is negative

`notes/phase-a-g-semimarkov.md`, Section 3.6. Under the axioms of the levels C, I and P only
plays of the duration 0 have an instant path (`smInstZero_of_axioms`), and there each of the four
instant forms says `T = κ P(end state)` (`smTPInstForms_iff`). The axioms (T1) to (T7) and (T4a)
of the instant reading then say only that T is a strictly increasing continuous function of
P(end state), and the composition (T8-S) speaks of one counted human, whose P is not negative at
the end of a play. So T may have another factor where P is negative:

* `bend`: the function `y` for `y ≥ 0` and `2 y` for `y < 0`.
* `bend_axiomT8S`: (T8-S) holds for `T = bend (innerPP basePP (end state))`; the aggregate
  `innerPP basePP` and its values are in `SafeAgents/Power/Axioms/SMInstTAgg.lean`.
* `exists_axiomsTInst_not_linear`: `T = bend (innerPP basePP (end state))` meets every hypothesis
  of the first theorem of the level T under the instant reading, (T4a) included, and T is not
  `κ P(end state)`: P is 1 for one human with two goals and −1 for two humans with one goal each.
-/

namespace SafeAgents

namespace SMInstT

/-! ### The bend -/

/-- **the bend**: `y` for `y ≥ 0` and `2 y` for `y < 0`.

* `y`: the number

The result is a real number. -/
noncomputable def bend (y : ℝ) : ℝ := min y (2 * y)

/-- The bend of a number that is not negative is the number.

* `y`: the number (implicit)
* `hy`: `0 ≤ y`

The result is `bend y = y`. -/
theorem bend_of_nonneg {y : ℝ} (hy : 0 ≤ y) : bend y = y := min_eq_left (by linarith)

/-- The bend increases strictly.

It has no parameters; the result is `StrictMono bend`. -/
theorem bend_strictMono : StrictMono bend := fun a b hab => by
  unfold bend
  exact lt_min (lt_of_le_of_lt (min_le_left _ _) hab)
    (lt_of_le_of_lt (min_le_right _ _) (by linarith))

/-- The bend is continuous.

It has no parameters; the result is `Continuous bend`. -/
theorem bend_continuous : Continuous bend :=
  continuous_id.min (continuous_const.mul continuous_id)

/-- **(T8-S) for the bent object**: with one counted human both parts of the sum are not negative
(`innerPP_par_end`), and there the bend is the identity.

It has no parameters; the result is `AxiomT8SEv (endTP (innerPP basePP) bend)`. -/
theorem bend_axiomT8S : AxiomT8SEv (endTP (innerPP basePP) bend) := by
  intro σ₁ σ₂ μ κm h x₁ x₂ hist hP hU₁ hU₂ hh _ hp
  obtain ⟨l, hl, rfl⟩ := σ₁.par_isPlay_static σ₂ μ κm hP.2.2.2.1 hP.2.2.2.2.1 hp
  rw [SMEvChain.parHist₁_parLiftHist]
  obtain ⟨h₁, h₂, e⟩ := innerPP_par_end hP hU₁ hU₂ hh hl
  refine (congrArg bend e).trans ?_
  rw [bend_of_nonneg (add_nonneg h₁ h₂)]
  exact congrArg₂ (· + ·) (bend_of_nonneg h₁).symm (bend_of_nonneg h₂).symm

/-! ### Two values -/

/-- **The aggregate for `N` humans that lie in `k` goals each** is `ld k − ld N`, in the static
situation `SMMulti.statN N k`.

* `N`: the number of humans (implicit)
* `k`: the number of goals of each (implicit)
* `hN`, `hk`: both are positive

The result is that value. -/
theorem ppv_basePP_statN {N k : ℕ} (hN : 0 < N) (hk : 0 < k) :
    (SMMulti.statN N k).ppv basePP () = Real.logb 2 k - Real.logb 2 N := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hA := SMMulti.statN_adm (N := N) hk
  have hterm : ∀ h ∈ (SMMulti.statN N k).humans, (SMMulti.statN N k).H.weight h *
      (2 : ℝ) ^ (-(1 * (SMMulti.statN N k).ipv (smLdSumIP (levelCEndGAC 1) 1) h ()))
      = (k : ℝ)⁻¹ := fun h hh => by
    have hw : (SMMulti.statN N k).H.weight h = 1 := rfl
    rw [hw, smLdSumIP_static_count hA (SMMulti.statN_static N k) rfl
      (SMMulti.statN_goalCount N k) hh, one_mul, one_mul, one_mul, Real.rpow_neg zero_le_two,
      Real.rpow_logb two_pos (by norm_num) hk']
  have hlen : (SMMulti.statN N k).humans.length = N := by
    show ((List.finRange N).map _).length = N
    rw [List.length_map, List.length_finRange]
  rw [SemiMarkovSit.ppv_smWLogSumPP, hA.1.1.relevant_eq (), List.map_congr_left hterm,
    List.map_const', List.sum_replicate, hlen, nsmul_eq_mul, Real.logb_mul hN'.ne'
    (inv_ne_zero hk'.ne'), Real.logb_inv]
  ring

/-- **The static situation as a play of the duration 0.**

* `N`: the number of humans (implicit)
* `k`: the number of goals of each (implicit)
* `hN`, `hk`: both are positive

The result is that `(y, bend y)` is realised at `y = ld k − ld N` (`SMTPAtEndZero`). -/
theorem atEndZero_statN {N k : ℕ} (hN : 0 < N) (hk : 0 < k) :
    SMTPAtEndZero (innerPP basePP) (endTP (innerPP basePP) bend)
      (Real.logb 2 k - Real.logb 2 N) (bend (Real.logb 2 k - Real.logb 2 N)) := by
  have hA := SMMulti.statN_adm (N := N) hk
  have e : (SMMulti.statN N k).ppv (innerPP basePP) () = Real.logb 2 k - Real.logb 2 N :=
    (ppv_innerPP_of_start basePP _ hA.1.1.starts (x := ()) rfl).trans (ppv_basePP_statN hN hk)
  refine ⟨SMMulti.statN N k, (), [], hA, fun _ _ _ => rfl, ?_, ⟨rfl, trivial, rfl⟩, sub_self _,
    e, congrArg bend e⟩
  show (List.finRange N).map _ ≠ []
  rw [Ne, List.map_eq_nil_iff, List.finRange_eq_nil_iff]
  exact hN.ne'

/-! ### The counter-model -/

/-- **The hypotheses of the first theorem of the level T under the instant reading do not fix
T.** The objects are `C = levelCEndGAC 1`, `I = smLdSumIP C 1`, `P = innerPP basePP` and
`T = bend (P(end state))`.

It has no parameters; the result is the existence of `C`, `I`, `P` and `T` that meet the axioms of
the levels C, I and P in the claims `SMFirstTheoremTInst` and `SMFirstTheoremTInstEnd`, the
instant readings of (T1), (T2), (T3), (T5), (T6), (T7) and (T4a), and (T8-S), such that only plays
of the duration 0 have an instant path and T is not `κ P(end state)` on them. -/
theorem exists_axiomsTInst_not_linear : ∃ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ)
    (T : TPObject ℝ),
    AxiomC1cSM C ∧ AxiomC2aSM C ∧ AxiomC3tSM C ∧ AxiomC4tSMEnd C ∧ AxiomC5aSMEnd C ∧
    AxiomI1aSM C I ∧ AxiomI2aSM C I ∧ AxiomI3aSM C I ∧ AxiomI4bSM C I ∧ AxiomI7SSM I ∧
    AxiomP1aSM I P ∧ AxiomP2aSM I P ∧ AxiomP8SSM P ∧ AxiomP3aSM I P ∧ AxiomP4aSM I P ∧
    AxiomP5SCSM P ∧
    AxiomT1Inst P T ∧ AxiomT2Inst P T ∧ AxiomT3Inst P T ∧ AxiomT5Inst P T ∧ AxiomT6Inst P T ∧
    AxiomT7Inst P T ∧ AxiomT8SEv T ∧ AxiomT4aInst P T ∧
    SMInstZero P T ∧ ¬ SMTPLinearAtEnd P T := by
  obtain ⟨i1, i2, i3, i4, -⟩ := smLdSumIP_axiomsI (ω := 1) (lam := 1) zero_le_one one_pos
  obtain ⟨p1, p2, p3, -⟩ :=
    smWLogSumPP_axiomsP (I := smLdSumIP (levelCEndGAC 1) 1) (κ := 1) (ξ := 1) one_pos one_pos
  have i7 : AxiomI7SSM (smLdSumIP (levelCEndGAC 1) 1) := smLdSumIP_axiomI7S zero_le_one
  obtain ⟨q1, q2, q8, q3, q4, q5⟩ := innerPP_axioms p1 p2 (smWLogSumPP_axiomP8S i7) p3
    (smWLogSumPP_axiomP4aSM one_pos) (smWLogSumPP_axiomP5SC zero_le_one)
  have hC2 := levelCEndGAC_axiomC2aSM (ω := 1) zero_le_one
  have hC3 := levelCEndGAC_axiomC3tSM (ω := 1) one_pos
  have hZ : SMInstZero (innerPP basePP) (endTP (innerPP basePP) bend) :=
    smInstZero_of_axioms hC2 hC3 i2 q2 _
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := endTP_instAxioms hZ bend_strictMono bend_continuous
  refine ⟨levelCEndGAC 1, smLdSumIP (levelCEndGAC 1) 1, innerPP basePP,
    endTP (innerPP basePP) bend, levelCEndGAC_axiomC1cSM 1, hC2, hC3,
    levelCEndGAC_axiomC4tSMEnd zero_le_one, levelCEndGAC_axiomC5aSMEnd zero_le_one, i1, i2, i3,
    i4, i7, q1, q2, q8, q3, q4, q5, t1, t2, t3, t5, t6, t7, bend_axiomT8S, t4, hZ, ?_⟩
  rintro ⟨κ, -, H⟩
  have h2 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_ofNat]
    exact Real.logb_self_eq_one one_lt_two
  have a := H _ _ (atEndZero_statN (N := 1) (k := 2) one_pos two_pos)
  have b := H _ _ (atEndZero_statN (N := 2) (k := 1) two_pos one_pos)
  rw [h2, Nat.cast_one, Real.logb_one] at a b
  unfold bend at a b
  norm_num at a b
  linarith

end SMInstT

end SafeAgents
