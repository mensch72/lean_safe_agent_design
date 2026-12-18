import SafeAgents.Power.Axioms.SMStaticLaw
import SafeAgents.Power.Axioms.SMFirstTEvClaim
import SafeAgents.Power.Axioms.FirstLCore

/-!
# The realised laws of T per event on the SemiMarkov domain

Under the hypotheses of `SMFirstTheoremTEv` and (T4a) per event, every lottery on the real line is
the law of T over the plays of an admissible timed situation (`SMLGadget.realise`), and the race
products with the static situations `SMIPC01.stat k` shift a sure law by `c ld k` with
`c = λ_T η κ λ` (`SMLGadget.realise_race`). With (L1a) and (L5-S) per event the value `Ψ` of the
laws therefore has `Ψ δ_0 = 0` and the shift equation of the static components
(`SMLGadget.lHyp`), which with `LCore.forms_pos` give the first theorem of the level L.

* The forms of the objects below L (`SMLGadget.Forms`, from the axioms by `SMLGadget.forms`): the
  form `SMGACForm` of C with `f` and `a`, the logarithmic form of I with `λ` and `φ`
  (`SMIPC01.logForm_filled`), `P = κ I` (`SMIPC01.one_linear`) and the third form of T with
  `λ_T`, `γ`, `η` (`smFirstTheoremTEv`).
* The gadget: `SMIPC01.sit` with the probabilities `w j` of the branches, the duration 0 at
  `root`, the duration `log_a f(c j)` at `mid j`, the goal surely, and `N` goals that hold at the
  leaves (`SMLGadget.spec`, `SMLGadget.tgt`). At `mid j` every goal has the capability `c j`
  (`SMLGadget.capv_mid`), at `goal j` the capability 1, so that T along the branch `j` is
  `Forms.tv N (c j)` (`SMLGadget.tpv_sit`). Its values fill `(−∞, λ_T η κ λ ld N]`
  (`SMLGadget.Forms.tv_ivt`).
* The race product with `SMIPC01.stat k` has `N k` goals (`SMLGadget.tpv_race`), and
  `Forms.tv (N k) c = Forms.tv N c + λ_T η κ λ ld k` (`SMLGadget.Forms.tv_mul`).
-/

namespace SafeAgents

namespace SMLGadget

open SMGadget Set

/-! ### The forms of the objects below L -/

/-- **the forms of the objects below L**: the form `SMGACForm` of the capability object with `f`
and `a`, its values in `[0, 1]`, the logarithmic form of the individual power object with `λ` and
`φ` on the filled profiles, the aggregate `κ` times the power of one counted human, and the third
form of Proposition 5 per event for T with `λ_T`, `γ`, `η`.

* `C`, `I`, `P`, `T`: the capability object, the individual power object, the aggregate and the
  trajectory-specific object over ℝ

The result is the type of such data; its fields are below. -/
structure Forms (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (T : TPObject ℝ) : Type where
  /-- the function of the form of C -/
  f : ℝ → ℝ
  /-- the base of the form of C -/
  a : ℝ
  /-- the constant of the logarithmic form of I -/
  lam : ℝ
  /-- the generator of the logarithmic form of I -/
  φ : ℝ → ℝ
  /-- the factor of P -/
  κ : ℝ
  /-- the constant of the third form of T -/
  lamT : ℝ
  /-- the discount factor of the third form of T -/
  γ : ℝ
  /-- the exponent of the third form of T -/
  η : ℝ
  /-- `f` is continuous on `[0, 1]` -/
  hfc : ContinuousOn f (Icc 0 1)
  /-- `f` is strictly increasing on `[0, 1]` -/
  hfm : StrictMonoOn f (Icc 0 1)
  /-- `f 0 = 0` -/
  hf0 : f 0 = 0
  /-- `f 1 = 1` -/
  hf1 : f 1 = 1
  /-- `0 < a` -/
  ha0 : 0 < a
  /-- `a < 1` -/
  ha1 : a < 1
  /-- the equation of the form of C -/
  hform : ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
    σ.start x = true →
    f (σ.capv C h g x) = (σ.hitTimeLaw h g x).expect fun o => match o with
      | some k => Real.rpow a k
      | none => 0
  /-- C lies in `[0, 1]` at the start states of the admissible timed situations -/
  hmem : ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
    σ.start x = true → σ.capv C h g x ∈ Icc (0 : ℝ) 1
  /-- `0 < λ` -/
  hlam : 0 < lam
  /-- `φ` is continuous on `[0, 1]` -/
  hφc : ContinuousOn φ (Icc 0 1)
  /-- `φ` is strictly increasing on `[0, 1]` -/
  hφm : StrictMonoOn φ (Icc 0 1)
  /-- `φ 0 = 0` -/
  hφ0 : φ 0 = 0
  /-- `φ 1 = 1` -/
  hφ1 : φ 1 = 1
  /-- the logarithmic form of I on the filled profiles -/
  hv : ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v → SMIPC01.Fill m →
    v = lam * Real.logb 2 (m.map φ).sum
  /-- `0 < κ` -/
  hκ : 0 < κ
  /-- P is `κ` times the power of one counted human -/
  hlin : ∀ x v : ℝ, SMPPAt I P {x} v → v = κ * x
  /-- `0 < λ_T` -/
  hlamT : 0 < lamT
  /-- `0 < γ` -/
  hγ0 : 0 < γ
  /-- `γ < 1` -/
  hγ1 : γ < 1
  /-- `0 < η` -/
  hη : 0 < η
  /-- the third form of T on the realised pairs -/
  hT : SMTPOfPairs P T fun ps =>
    -(lamT * Real.logb 2 (evDiscSum γ (ps.map fun p => ((2 : ℝ) ^ (-(η * p.1)), p.2))))

variable {C : GACObject ℝ} {I : IPObject ℝ} {P : PPObject ℝ} {T : TPObject ℝ}

/-- **The objects of the hypotheses of `SMFirstTheoremTEv` with (T4a) have the forms**: C by
`smFirstTheoremGACEnd` and `SMLeak.capv_mem_Icc_of_axioms`, I by `SMIPC01.logForm_filled`, P by
`SMIPC01.one_linear`, T by `smFirstTheoremTEv`.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `hQ1`, `hQL`, `hAO`: Q1 for sequences and for lotteries, Q3
* `h1`, `h2`, `h3`, `h4`, `h5`: (C1c), (C2a), (C3-t), (C4-t) and (C5a), read at the end of the
  event
* `hI1`, `hI2`, `hI3`, `hI4`, `hI7`: (I1a), (I2a), (I3a), (I4b) and (I7-S)
* `hP1`, `hP2`, `hP8`, `hP3`, `hP4`, `hP5`: (P1a), (P2a), (P8-S), (P3a), (P4a) and (P5-SC)
* `hT1`, `hT0`, `hTM`, `hT2`, `hT3`, `hT5`, `hT6`, `hT7`, `hT8`: (T1-w), (T0-w), the merge, (T2-w),
  (T3-w), (T5-w), (T6-w), (T7-w) and (T8-S) per event
* `hT4`: (T4a) per event

The result is `Nonempty (Forms C I P T)`. -/
theorem forms (hQ1 : QuasiArithRepSeq) (hQL : QuasiArithRepLottery) (hAO : AdditiveOuter)
    (h1 : AxiomC1cSM C) (h2 : AxiomC2aSM C) (h3 : AxiomC3tSM C) (h4 : AxiomC4tSMEnd C)
    (h5 : AxiomC5aSMEnd C) (hI1 : AxiomI1aSM C I) (hI2 : AxiomI2aSM C I) (hI3 : AxiomI3aSM C I)
    (hI4 : AxiomI4bSM C I) (hI7 : AxiomI7SSM I) (hP1 : AxiomP1aSM I P) (hP2 : AxiomP2aSM I P)
    (hP8 : AxiomP8SSM P) (hP3 : AxiomP3aSM I P) (hP4 : AxiomP4aSM I P) (hP5 : AxiomP5SCSM P)
    (hT1 : AxiomT1wEv P T) (hT0 : AxiomT0wEv P T) (hTM : AxiomTMergeEv P T)
    (hT2 : AxiomT2wEv P T) (hT3 : AxiomT3wEv P T) (hT5 : AxiomT5wEv P T) (hT6 : AxiomT6wEv P T)
    (hT7 : AxiomT7wEv P T) (hT8 : AxiomT8SEv T) (hT4 : AxiomT4aEv P T) :
    Nonempty (Forms C I P T) := by
  obtain ⟨f, a, hfc, hfm, hf0, hf1, ha0, ha1, hform⟩ :=
    smFirstTheoremGACEnd hQL hAO C h1 h2 h3 h4 h5
  obtain ⟨lam, φ, hlam, hφc, hφm, hφ0, hφ1, hv⟩ :=
    SMIPC01.logForm_filled hQ1 hQL hAO h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7
  obtain ⟨κ, hκ, hlin⟩ :=
    SMIPC01.one_linear hQ1 hQL hAO h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8
  obtain ⟨lamT, γ, η, hlamT, hγ0, hγ1, hη, hT⟩ :=
    (smFirstTheoremTEv hQ1 hQL hAO C I P T h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3 hP4
      hP5 hT1 hT0 hTM hT2 hT3 hT5 hT6 hT7 hT8).2 hT4
  exact ⟨⟨f, a, lam, φ, κ, lamT, γ, η, hfc, hfm, hf0, hf1, ha0, ha1, hform,
    SMLeak.capv_mem_Icc_of_axioms h1 h2 h3 h4 h5, hlam, hφc, hφm, hφ0, hφ1, hv, hκ, hlin, hlamT,
    hγ0, hγ1, hη, hT⟩⟩

namespace Forms

variable (F : Forms C I P T)

/-- **The form `SMGACForm` of C** from the forms.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms

The result is `SMGACForm C`. -/
theorem gacForm (F : Forms C I P T) : SMGACForm C :=
  ⟨F.f, F.a, F.hfc, F.hfm, F.hf0, F.hf1, F.ha0, F.ha1, F.hform⟩

/-- **the value of T along a branch of the gadget**: the third form of T for the pairs
`(κ λ ld (N φ(c)), log_a f(c))` at `mid` and `(κ λ ld N, 1)` at `goal`; the pair at `root` has
the duration 0.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `N`: the number of goals
* `c`: the capability at `mid`

The result is that value, a real number. -/
noncomputable def tv (N : ℕ) (c : ℝ) : ℝ :=
  -(F.lamT * Real.logb 2 (evDiscSum F.γ
    [((2 : ℝ) ^ (-(F.η * (F.κ * (F.lam * Real.logb 2 (N * F.φ c))))), Real.logb F.a (F.f c)),
     ((2 : ℝ) ^ (-(F.η * (F.κ * (F.lam * Real.logb 2 N)))), 1)]))

/-- **the coefficient of the shifts by the static components**: `λ_T η κ λ`.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms

The result is that coefficient, a real number. -/
noncomputable def cc : ℝ := F.lamT * F.η * F.κ * F.lam

/-- The coefficient of the shifts is positive.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms

The result is `0 < F.cc`. -/
theorem cc_pos : 0 < F.cc := by
  have := F.hlamT; have := F.hη; have := F.hκ; have := F.hlam
  unfold cc
  positivity

end Forms

/-! ### The values along a branch -/

/-- **The discounted sum of two pairs per event**, the second of the duration 1: `[d] A + γ^d B`.

* `γ`: the discount factor (implicit)
* `hγ`: `γ ≠ 1`
* `A`, `d`: the first pair
* `B`: the value of the second pair

The result is `evDiscSum γ [(A, d), (B, 1)] = (1 − γ^d)/(1 − γ) A + γ^d B`. -/
theorem evDiscSum_two {γ : ℝ} (hγ : γ ≠ 1) (A d B : ℝ) :
    evDiscSum γ [(A, d), (B, 1)] = (1 - γ ^ d) / (1 - γ) * A + γ ^ d * B := by
  have h1 : (1 : ℝ) - γ ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  simp [evDiscSum, Real.rpow_one, div_self h1]

namespace Forms

variable (F : Forms C I P T)

/-- **At the capability 1 the branch is worth `λ_T η κ λ ld N`**: the duration at `mid` is 0.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `N`: the number of goals

The result is `F.tv N 1 = F.cc * ld N`. -/
theorem tv_one (N : ℕ) : F.tv N 1 = F.cc * Real.logb 2 N := by
  simp only [tv, evDiscSum_two F.hγ1.ne, F.hf1, F.hφ1, Real.logb_one, Real.rpow_zero, sub_self,
    zero_div, zero_mul, zero_add, one_mul, mul_one]
  rw [Real.logb_rpow two_pos (by norm_num)]
  unfold cc
  ring

/-- The sum in `tv` is positive, for a duration that is not negative.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `N`: the number of goals
* `c`: the capability
* `hD`: `0 ≤ log_a f(c)`

The result is the positivity of the argument of the logarithm in `F.tv N c`. -/
theorem tv_arg_pos (N : ℕ) (c : ℝ) (hD : 0 ≤ Real.logb F.a (F.f c)) :
    0 < (1 - F.γ ^ Real.logb F.a (F.f c)) / (1 - F.γ) *
        (2 : ℝ) ^ (-(F.η * (F.κ * (F.lam * Real.logb 2 (N * F.φ c))))) +
      F.γ ^ Real.logb F.a (F.f c) * (2 : ℝ) ^ (-(F.η * (F.κ * (F.lam * Real.logb 2 N)))) := by
  have hγD : F.γ ^ Real.logb F.a (F.f c) ≤ 1 := Real.rpow_le_one F.hγ0.le F.hγ1.le hD
  have h1 : 0 ≤ (1 - F.γ ^ Real.logb F.a (F.f c)) / (1 - F.γ) :=
    div_nonneg (by linarith) (by linarith [F.hγ1])
  exact add_pos_of_nonneg_of_pos (mul_nonneg h1 (Real.rpow_pos_of_pos two_pos _).le)
    (mul_pos (Real.rpow_pos_of_pos F.hγ0 _) (Real.rpow_pos_of_pos two_pos _))

/-- **`N k` goals shift the value of a branch by `λ_T η κ λ ld k`**.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `N`, `k`: the numbers of goals (implicit)
* `hN`, `hk`: `1 ≤ N`, `1 ≤ k`
* `c`: the capability (implicit)
* `hφ`: `0 < φ c`
* `hD`: `0 ≤ log_a f(c)`

The result is `F.tv (N k) c = F.tv N c + F.cc * ld k`. -/
theorem tv_mul {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) {c : ℝ} (hφ : 0 < F.φ c)
    (hD : 0 ≤ Real.logb F.a (F.f c)) :
    F.tv (N * k) c = F.tv N c + F.cc * Real.logb 2 k := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have e1 : Real.logb 2 (((N * k : ℕ) : ℝ) * F.φ c) = Real.logb 2 k + Real.logb 2 (N * F.φ c) := by
    rw [show ((N * k : ℕ) : ℝ) * F.φ c = k * (N * F.φ c) by push_cast; ring]
    exact Real.logb_mul hkr.ne' (mul_pos hNr hφ).ne'
  have e2 : Real.logb 2 ((N * k : ℕ) : ℝ) = Real.logb 2 k + Real.logb 2 N := by
    rw [show ((N * k : ℕ) : ℝ) = k * N by push_cast; ring]
    exact Real.logb_mul hkr.ne' hNr.ne'
  set u : ℝ := (2 : ℝ) ^ (-(F.η * (F.κ * (F.lam * Real.logb 2 k)))) with hu_def
  have hu : 0 < u := Real.rpow_pos_of_pos two_pos _
  have r1 : (2 : ℝ) ^ (-(F.η * (F.κ * (F.lam * Real.logb 2 (((N * k : ℕ) : ℝ) * F.φ c))))) =
      u * (2 : ℝ) ^ (-(F.η * (F.κ * (F.lam * Real.logb 2 (N * F.φ c))))) := by
    rw [e1, hu_def, ← Real.rpow_add two_pos]
    congr 1
    ring
  have r2 : (2 : ℝ) ^ (-(F.η * (F.κ * (F.lam * Real.logb 2 ((N * k : ℕ) : ℝ))))) =
      u * (2 : ℝ) ^ (-(F.η * (F.κ * (F.lam * Real.logb 2 N)))) := by
    rw [e2, hu_def, ← Real.rpow_add two_pos]
    congr 1
    ring
  have hpos := F.tv_arg_pos N c hD
  simp only [tv, evDiscSum_two F.hγ1.ne]
  rw [r1, r2]
  rw [show ∀ A B : ℝ, (1 - F.γ ^ Real.logb F.a (F.f c)) / (1 - F.γ) * (u * A) +
      F.γ ^ Real.logb F.a (F.f c) * (u * B) =
      u * ((1 - F.γ ^ Real.logb F.a (F.f c)) / (1 - F.γ) * A +
        F.γ ^ Real.logb F.a (F.f c) * B) from fun A B => by ring]
  rw [Real.logb_mul hu.ne' hpos.ne', hu_def, Real.logb_rpow two_pos (by norm_num)]
  unfold cc
  ring

/-- **The number of goals can make the top value as large as wanted**: for every `B` some `N ≥ 1`
has `B ≤ λ_T η κ λ ld N`.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `B`: the bound

The result is the existence of such `N`. -/
theorem exists_top (B : ℝ) : ∃ N : ℕ, 1 ≤ N ∧ B ≤ F.cc * Real.logb 2 N := by
  obtain ⟨M, hM⟩ := exists_nat_ge ((2 : ℝ) ^ (B / F.cc))
  refine ⟨M + 1, Nat.le_add_left 1 M, ?_⟩
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (B / F.cc) := Real.rpow_pos_of_pos two_pos _
  have hle : (2 : ℝ) ^ (B / F.cc) ≤ ((M + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have h := Real.logb_le_logb_of_le (b := 2) one_lt_two hpos hle
  rw [Real.logb_rpow two_pos (by norm_num), div_le_iff₀ F.cc_pos] at h
  linarith

/-- **The values of a branch fill `(−∞, λ_T η κ λ ld N]`** (the intermediate value theorem on
`[c₀, 1]`, where `c₀` has `f c₀ ≤ a` and `N φ(c₀)` small, from `SMEvChain.exists_params`).

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `N`: the number of goals (implicit)
* `hN`: `1 ≤ N`
* `z`: the value (implicit)
* `hz`: `z ≤ λ_T η κ λ ld N`

The result is the existence of `c ∈ (0, 1]` with `F.tv N c = z`. -/
theorem tv_ivt {N : ℕ} (hN : 1 ≤ N) {z : ℝ} (hz : z ≤ F.cc * Real.logb 2 N) :
    ∃ c ∈ Ioc (0 : ℝ) 1, F.tv N c = z := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hcc := F.cc_pos
  have h0S : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set Y : ℝ := (2 : ℝ) ^ (z / F.cc) / N with hY
  have hYpos : 0 < Y := div_pos (Real.rpow_pos_of_pos two_pos _) hNr
  obtain ⟨N₀, c', D', hN₀, hD', hcs⟩ := SMEvChain.exists_params F.hfc F.hfm F.hf0 F.hf1 F.ha0
    F.ha1 F.hφc F.hφm F.hφ0 0 (fun _ => 1) (fun _ => Y) (fun _ => zero_le_one)
    (fun _ => hYpos)
  obtain ⟨hc₀, hNφ, hfc₀⟩ := hcs 0 le_rfl
  set c₀ := c' 0 with hc₀def
  have hc₀S : c₀ ∈ Icc (0 : ℝ) 1 := ⟨hc₀.1.le, hc₀.2⟩
  have hφpos : ∀ c ∈ Icc c₀ 1, 0 < F.φ c := fun c hc =>
    F.hφ0 ▸ F.hφm h0S ⟨hc₀.1.le.trans hc.1, hc.2⟩ (hc₀.1.trans_le hc.1)
  have hfpos : ∀ c ∈ Icc c₀ 1, 0 < F.f c := fun c hc =>
    F.hf0 ▸ F.hfm h0S ⟨hc₀.1.le.trans hc.1, hc.2⟩ (hc₀.1.trans_le hc.1)
  have hfle : ∀ c ∈ Icc c₀ 1, F.f c ≤ 1 := fun c hc => F.hf1 ▸
    F.hfm.monotoneOn ⟨hc₀.1.le.trans hc.1, hc.2⟩ ⟨zero_le_one, le_rfl⟩ hc.2
  have hDnn : ∀ c ∈ Icc c₀ 1, 0 ≤ Real.logb F.a (F.f c) := fun c hc =>
    Real.logb_nonneg_of_base_lt_one F.ha0 F.ha1 (hfpos c hc) (hfle c hc)
  -- the value at `c₀` is at most `z`
  have hlow : F.tv N c₀ ≤ z := by
    have hφ₀ : F.φ c₀ ≤ Y := by
      have h := le_mul_of_one_le_left (hφpos c₀ ⟨le_rfl, hc₀.2⟩).le
        (show (1 : ℝ) ≤ N₀ by exact_mod_cast hN₀)
      rw [hNφ] at h
      exact h
    have hfa : F.f c₀ ≤ F.a := by
      rw [hfc₀]
      calc F.a ^ ((1 : ℝ) + D' 0) ≤ F.a ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge F.ha0 F.ha1.le (by linarith [hD' 0])
        _ = F.a := Real.rpow_one _
    have hD1 : 1 ≤ Real.logb F.a (F.f c₀) := by
      have h := (Real.logb_le_logb_of_base_lt_one F.ha0 F.ha1 F.ha0
        (hfpos c₀ ⟨le_rfl, hc₀.2⟩)).2 hfa
      rwa [Real.logb_self_eq_one_iff.2 ⟨F.ha0.ne', F.ha1.ne, by linarith [F.ha0]⟩] at h
    set D₀ := Real.logb F.a (F.f c₀) with hD₀
    have hγD : F.γ ^ D₀ ≤ F.γ := by
      calc F.γ ^ D₀ ≤ F.γ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge F.hγ0 F.hγ1.le hD1
        _ = F.γ := Real.rpow_one _
    have hbr : 1 ≤ (1 - F.γ ^ D₀) / (1 - F.γ) := by
      rw [le_div_iff₀ (by linarith [F.hγ1])]
      linarith
    set A₀ : ℝ := (2 : ℝ) ^ (-(F.η * (F.κ * (F.lam * Real.logb 2 (N * F.φ c₀))))) with hA₀
    have hA₀pos : 0 < A₀ := Real.rpow_pos_of_pos two_pos _
    set B₀ : ℝ := (2 : ℝ) ^ (-(F.η * (F.κ * (F.lam * Real.logb 2 N)))) with hB₀
    have hB₀pos : 0 < B₀ := Real.rpow_pos_of_pos two_pos _
    have hge : A₀ ≤ (1 - F.γ ^ D₀) / (1 - F.γ) * A₀ + F.γ ^ D₀ * B₀ := by
      have := mul_le_mul_of_nonneg_right hbr hA₀pos.le
      have : 0 ≤ F.γ ^ D₀ * B₀ := mul_nonneg (Real.rpow_pos_of_pos F.hγ0 _).le hB₀pos.le
      nlinarith
    have hld : Real.logb 2 A₀ ≤ Real.logb 2 ((1 - F.γ ^ D₀) / (1 - F.γ) * A₀ + F.γ ^ D₀ * B₀) :=
      Real.logb_le_logb_of_le one_lt_two hA₀pos hge
    have hNφY : Real.logb 2 (N * F.φ c₀) ≤ z / F.cc := by
      have h1 : (N : ℝ) * F.φ c₀ ≤ (2 : ℝ) ^ (z / F.cc) := by
        calc (N : ℝ) * F.φ c₀ ≤ N * Y := mul_le_mul_of_nonneg_left hφ₀ hNr.le
          _ = (2 : ℝ) ^ (z / F.cc) := by rw [hY]; field_simp
      have h2 := Real.logb_le_logb_of_le one_lt_two
        (mul_pos hNr (hφpos c₀ ⟨le_rfl, hc₀.2⟩)) h1
      rwa [Real.logb_rpow two_pos (by norm_num)] at h2
    rw [hA₀, Real.logb_rpow two_pos (by norm_num)] at hld
    have hk : F.η * (F.κ * F.lam) * Real.logb 2 (N * F.φ c₀) ≤ z / F.lamT := by
      have hβ : 0 < F.η * (F.κ * F.lam) := by
        have := F.hη; have := F.hκ; have := F.hlam; positivity
      have := mul_le_mul_of_nonneg_left hNφY hβ.le
      calc F.η * (F.κ * F.lam) * Real.logb 2 (N * F.φ c₀)
          ≤ F.η * (F.κ * F.lam) * (z / F.cc) := this
        _ = z / F.lamT := by
            unfold Forms.cc
            have := F.hlamT.ne'; have := F.hη.ne'; have := F.hκ.ne'; have := F.hlam.ne'
            field_simp
    have hmain : -(z / F.lamT) ≤ Real.logb 2 ((1 - F.γ ^ D₀) / (1 - F.γ) * A₀ + F.γ ^ D₀ * B₀) := by
      nlinarith
    show -(F.lamT * Real.logb 2 (evDiscSum F.γ [(A₀, D₀), (B₀, 1)])) ≤ z
    rw [evDiscSum_two F.hγ1.ne]
    have h3 := mul_le_mul_of_nonneg_left hmain F.hlamT.le
    have e : F.lamT * (z / F.lamT) = z := by field_simp [F.hlamT.ne']
    rw [mul_neg, e] at h3
    linarith
  -- the value at 1
  have hhigh : z ≤ F.tv N 1 := by rw [F.tv_one]; exact hz
  -- continuity on `[c₀, 1]`
  have hS : Icc c₀ 1 ⊆ Icc 0 1 := Icc_subset_Icc hc₀.1.le le_rfl
  have hcont : ContinuousOn (fun c => F.tv N c) (Icc c₀ 1) := by
    have hD : ContinuousOn (fun c => Real.logb F.a (F.f c)) (Icc c₀ 1) :=
      (F.hfc.mono hS).logb fun c hc => (hfpos c hc).ne'
    have hγD : ContinuousOn (fun c => F.γ ^ Real.logb F.a (F.f c)) (Icc c₀ 1) :=
      continuousOn_const.rpow hD fun _ _ => Or.inl F.hγ0.ne'
    have hL : ContinuousOn (fun c => Real.logb 2 (N * F.φ c)) (Icc c₀ 1) :=
      (continuousOn_const.mul (F.hφc.mono hS)).logb fun c hc => (mul_pos hNr (hφpos c hc)).ne'
    have hA : ContinuousOn
        (fun c => (2 : ℝ) ^ (-(F.η * (F.κ * (F.lam * Real.logb 2 (N * F.φ c)))))) (Icc c₀ 1) :=
      continuousOn_const.rpow (continuousOn_const.mul (continuousOn_const.mul
        (continuousOn_const.mul hL))).neg fun _ _ => Or.inl two_ne_zero
    have hG : ContinuousOn (fun c => (1 - F.γ ^ Real.logb F.a (F.f c)) / (1 - F.γ) *
        (2 : ℝ) ^ (-(F.η * (F.κ * (F.lam * Real.logb 2 (N * F.φ c))))) +
        F.γ ^ Real.logb F.a (F.f c) * (2 : ℝ) ^ (-(F.η * (F.κ * (F.lam * Real.logb 2 N)))))
        (Icc c₀ 1) :=
      (((continuousOn_const.sub hγD).div_const _).mul hA).add (hγD.mul continuousOn_const)
    have hfin : ContinuousOn (fun c => -(F.lamT * Real.logb 2
        ((1 - F.γ ^ Real.logb F.a (F.f c)) / (1 - F.γ) *
          (2 : ℝ) ^ (-(F.η * (F.κ * (F.lam * Real.logb 2 (N * F.φ c))))) +
        F.γ ^ Real.logb F.a (F.f c) * (2 : ℝ) ^ (-(F.η * (F.κ * (F.lam * Real.logb 2 N)))))))
        (Icc c₀ 1) :=
      (continuousOn_const.mul (hG.logb (b := 2) fun c hc =>
        (F.tv_arg_pos N c (hDnn c hc)).ne')).neg
    refine hfin.congr fun c _ => ?_
    simp only [tv, evDiscSum_two F.hγ1.ne]
  obtain ⟨c, hcS, hcz⟩ := intermediate_value_Icc hc₀.2 hcont ⟨hlow, hhigh⟩
  exact ⟨c, ⟨hc₀.1.trans_le hcS.1, hcS.2⟩, hcz⟩

end Forms

/-! ### The gadget -/

section Spec

variable {ι : Type}

/-- **the specification of the gadget**: the duration 0 at `root`, the probability `w j` of the
branch `j`, the duration `D j` at `mid j`, and the goal surely at its end.

* `ι`: the type of the branches (implicit)
* `w`: the probabilities of the branches
* `D`: the durations at the states `mid j`

The result is the specification. -/
noncomputable def spec (w D : ι → ℝ) : Spec ι := ⟨0, w, D, fun _ => 1⟩

/-- **the targets of the gadget**: every goal holds exactly at the leaves `goal j` and `dead j`.

* `ι`: the type of the branches (implicit)
* `N`: the number of goals
* `g`: the goal (each has the same target)
* `x`: the state

The result is whether `x` is a leaf. -/
def tgt (N : ℕ) (_ : Fin N) : St ι → Bool
  | .goal _ => true
  | .dead _ => true
  | _ => false

/-- The specification meets its laws, for probabilities of the branches and durations that are
not negative.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `w`, `D`: the probabilities and the durations (implicit)
* `hw`: `0 ≤ w j`
* `hs`: `∑ j, w j = 1`
* `hD`: `0 ≤ D j`

The result is `(spec w D).WF`. -/
theorem spec_wf [Fintype ι] {w D : ι → ℝ} (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (hD : ∀ j, 0 ≤ D j) : (spec w D).WF :=
  ⟨le_rfl, hw, hs, hD, fun _ => zero_le_one, fun _ => le_rfl⟩

end Spec

section Gadget

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The gadget is admissible**, for a specification that meets its laws and at least one goal.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `w`, `D`: the probabilities and the durations (implicit)
* `hs`: the laws of `spec w D`
* `N`: the number of goals (implicit)
* `hN`: `0 < N`

The result is `(SMIPC01.sit (spec w D) N (tgt N)).Adm`. -/
theorem adm {w D : ι → ℝ} (hs : (spec w D).WF) {N : ℕ} (hN : 0 < N) :
    (SMIPC01.sit (spec w D) N (tgt N)).Adm :=
  SMIPC01.sit_adm hs ⟨0, hN⟩ fun _ => ⟨rfl, rfl⟩

/-- **The hitting time of a goal at `mid j`** is `D j`, surely.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `w`, `D`: the probabilities and the durations
* `N`: the number of goals
* `g`: the goal
* `j`: the branch
* `F`: the integrand on the hitting times

The result is the expectation of `F` under the law of the hitting time, `F (some (D j))`. -/
theorem expect_hitTimeLaw_mid (w D : ι → ℝ) (N : ℕ) (g : Fin N) (j : ι)
    (F : Option ℝ → ℝ) :
    ((SMIPC01.sit (spec w D) N (tgt N)).hitTimeLaw Mv.human g (St.mid j)).expect F =
      F (some (D j)) := by
  rw [TimedSit.hitTimeLaw, FinDist.expect_map]
  show ((world (spec w D)).pathLawFrom pol (St.mid j)).expect _ = _
  rw [expect_pathLaw_mid]
  have hq : (spec w D).q j = 1 := rfl
  have htg : (SMIPC01.sit (spec w D) N (tgt N)).target Mv.human g = tgt N g := rfl
  simp only [hq, htg, sub_self, zero_smul, add_zero, one_smul]
  simp [EventGameForm.hitTimeIn, EventGameForm.startSeq, mGoal, world, tgt, Spec.time, spec]

/-- **Every goal has the capability `c` at `mid j`**, for the duration `D j = log_a f(c)`.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `w`, `D`: the probabilities and the durations (implicit)
* `hs`: the laws of `spec w D`
* `N`: the number of goals (implicit)
* `hN`: `0 < N`
* `g`: the goal
* `j`: the branch (implicit)
* `c`: the capability (implicit)
* `hc`: `c ∈ (0, 1]`
* `hD`: `D j = log_a f(c)`

The result is `(SMIPC01.sit (spec w D) N (tgt N)).capv C Mv.human g (St.mid j) = c`. -/
theorem capv_mid (F : Forms C I P T) {w D : ι → ℝ} (hs : (spec w D).WF) {N : ℕ} (hN : 0 < N)
    (g : Fin N) {j : ι} {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1) (hD : D j = Real.logb F.a (F.f c)) :
    (SMIPC01.sit (spec w D) N (tgt N)).capv C Mv.human g (St.mid j) = c := by
  have hA := adm hs hN
  have hg : (SMIPC01.sit (spec w D) N (tgt N)).IsGoal Mv.human g :=
    ⟨List.mem_singleton_self _, List.mem_finRange g⟩
  have he := F.hform _ Mv.human g (St.mid j) hA hg rfl
  rw [expect_hitTimeLaw_mid] at he
  have hfc : 0 < F.f c := F.hf0 ▸ F.hfm ⟨le_rfl, zero_le_one⟩ ⟨hc.1.le, hc.2⟩ hc.1
  have h1 : F.f ((SMIPC01.sit (spec w D) N (tgt N)).capv C Mv.human g (St.mid j)) = F.f c := by
    rw [he]
    show F.a ^ D j = F.f c
    rw [hD]
    exact Real.rpow_logb F.ha0 F.ha1.ne hfc
  exact F.hfm.injOn (F.hmem _ _ _ _ hA hg rfl) ⟨hc.1.le, hc.2⟩ h1

/-- **Every goal has the capability 1 at `goal j`**: the state is terminal and in the target.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `w`, `D`: the probabilities and the durations (implicit)
* `hs`: the laws of `spec w D`
* `N`: the number of goals (implicit)
* `hN`: `0 < N`
* `g`: the goal
* `j`: the branch

The result is `(SMIPC01.sit (spec w D) N (tgt N)).capv C Mv.human g (St.goal j) = 1`. -/
theorem capv_goal (F : Forms C I P T) {w D : ι → ℝ} (hs : (spec w D).WF) {N : ℕ} (hN : 0 < N)
    (g : Fin N) (j : ι) :
    (SMIPC01.sit (spec w D) N (tgt N)).capv C Mv.human g (St.goal j) = 1 := by
  have hg : (SMIPC01.sit (spec w D) N (tgt N)).IsGoal Mv.human g :=
    ⟨List.mem_singleton_self _, List.mem_finRange g⟩
  rw [TimedSit.capv_terminal F.gacForm F.hmem _ _ _ _ (adm hs hN) hg rfl rfl]
  rfl

end Gadget

/-! ### The values of I, P and T from the forms -/

namespace Forms

variable (F : Forms C I P T)

/-- **I on a profile of `n` copies of `c`**: `λ ld (n φ(c))`, by the logarithmic form.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `σ`: the timed situation
* `h`: the human
* `x`: the state
* `goals`, `tg`, `vol`: the listed goals of `h`, their targets and volumes
* `hA`: `σ` is admissible
* `hh`: `h` is a counted human
* `hL`: the goals of `h` are listed
* `hnd`: without repetitions
* `hx`: `x` is a start state
* `c`: the capability (implicit)
* `hc`: `c ∈ (0, 1]`
* `hcap`: every listed goal has the capability `c` at `x`
* `n`: the number of the goals (implicit)
* `hn`: `n` goals are listed
* `hn1`: `1 ≤ n`

The result is `σ.ipv I h x = λ ld (n φ(c))`. -/
theorem ipv_eq (σ : TimedSit ℝ) (h : σ.S.M) (x : σ.X) (goals : List σ.Γ)
    (tg : σ.Γ → σ.X → Bool) (vol : σ.Γ → ℝ) (hA : σ.Adm) (hh : h ∈ σ.humans)
    (hL : σ.H.goals h = GoalSet.listed goals tg vol) (hnd : goals.Nodup) (hx : σ.start x = true)
    {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1) (hcap : ∀ g ∈ goals, σ.capv C h g x = c)
    {n : ℕ} (hn : goals.length = n) (hn1 : 1 ≤ n) :
    σ.ipv I h x = F.lam * Real.logb 2 (n * F.φ c) := by
  subst hn
  have hprof : ((goals.map fun g => σ.capv C h g x : List ℝ) : Multiset ℝ) =
      Multiset.replicate goals.length c := by
    rw [List.map_congr_left hcap, List.map_const', Multiset.coe_replicate]
  have e := F.hv _ _ ⟨σ.toSemiMarkovSit, h, x, goals, tg, vol, hA.1, hh, hL, hnd, hx, hprof, rfl⟩
    (SMIPC01.fill_replicate hn1 hc.1 hc.2)
  rw [e, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]

/-- **P with one counted human is `κ` times its power**.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `σ`: the timed situation
* `x`: the state
* `h`: the counted human
* `hA`: `σ` is admissible
* `hU`: `σ` has unit weights
* `hh`: `h` is the only counted human
* `hx`: `x` is a start state

The result is `σ.ppv P x = κ σ.ipv I h x`. -/
theorem ppv_eq (σ : TimedSit ℝ) (x : σ.X) (h : σ.S.M) (hA : σ.Adm) (hU : σ.Unit)
    (hh : σ.humans = [h]) (hx : σ.start x = true) : σ.ppv P x = F.κ * σ.ipv I h x :=
  F.hlin _ _ ⟨σ.toSemiMarkovSit, x, hA.1, hU, by rw [hh]; exact List.cons_ne_nil _ _, hx,
    by rw [hh]; rfl, rfl⟩

/-- **T along a play is the third form of its event pairs**.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `σ`: the timed situation
* `x`: the start state
* `hist`: the play
* `hA`: `σ` is admissible
* `hU`: `σ` has unit weights
* `hne`: `σ` has a counted human
* `hP`: `hist` is a play from `x`

The result is `σ.tpv T x hist` equal to the third form of its event pairs. -/
theorem tpv_eq (σ : TimedSit ℝ) (x : σ.X) (hist : List (Move σ.S σ.X)) (hA : σ.Adm)
    (hU : σ.Unit) (hne : σ.humans ≠ []) (hP : σ.IsPlay x hist) :
    σ.tpv T x hist = -(F.lamT * Real.logb 2 (evDiscSum F.γ
      ((eventPairs (σ.ppv P) σ.t (σ.W.startSeq x hist)).map fun p =>
        ((2 : ℝ) ^ (-(F.η * p.1)), p.2)))) :=
  F.hT _ _ ⟨σ, x, hist, hA, hU, hne, hP, rfl, rfl⟩

/-- **The third form on the pairs of a branch**: a first pair of the duration 0, then
`(κ λ ld (N φ(c)), log_a f(c))` and `(κ λ ld N, 1)`, give `F.tv N c`.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `N`: the number of goals
* `c`: the capability at `mid`
* `p₀`, `d₀`, `d₁`: the value at `root` and the two durations
* `h0`: `d₀ = 0`
* `h1`: `d₁ = log_a f(c)`

The result is the equality of the third form on these pairs with `F.tv N c`. -/
theorem three (N : ℕ) (c p₀ d₀ d₁ : ℝ) (h0 : d₀ = 0) (h1 : d₁ = Real.logb F.a (F.f c)) :
    -(F.lamT * Real.logb 2 (evDiscSum F.γ
      ([(p₀, d₀), (F.κ * (F.lam * Real.logb 2 (N * F.φ c)), d₁),
        (F.κ * (F.lam * Real.logb 2 N), 1)].map fun p => ((2 : ℝ) ^ (-(F.η * p.1)), p.2)))) =
      F.tv N c := by
  subst h0 h1
  simp only [tv, List.map_cons, List.map_nil, evDiscSum, Real.rpow_zero, sub_self, zero_div,
    zero_mul, zero_add, one_mul]

end Forms

/-! ### The plays of the gadget and the law of T -/

section Plays

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The move from `root` to `mid j` is a move, for a branch of a positive probability.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `w`, `D`: the probabilities and the durations
* `j`: the branch (implicit)
* `hw`: `w j ≠ 0`

The result is `(world (spec w D)).IsMove (mRoot j)`. -/
theorem isMove_mRoot (w D : ι → ℝ) {j : ι} (hw : w j ≠ 0) : (world (spec w D)).IsMove (mRoot j) :=
  ⟨FinDist.charges_pure _, List.mem_singleton_self _, w j,
    List.mem_map.2 ⟨j, Finset.mem_toList.2 (Finset.mem_univ j), rfl⟩, hw⟩

omit [DecidableEq ι] in
/-- The move from `mid j` to `goal j` is a move.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `w`, `D`: the probabilities and the durations
* `j`: the branch

The result is `(world (spec w D)).IsMove (mGoal j)`. -/
theorem isMove_mGoal (w D : ι → ℝ) (j : ι) : (world (spec w D)).IsMove (mGoal j) :=
  ⟨FinDist.charges_pure _, List.mem_singleton_self _, 1, List.mem_cons_self, one_ne_zero⟩

/-- **The branch `j` is a play from `root`**, for a branch of a positive probability.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `w`, `D`: the probabilities and the durations
* `N`: the number of goals
* `j`: the branch (implicit)
* `hw`: `w j ≠ 0`

The result is `(SMIPC01.sit (spec w D) N (tgt N)).IsPlay St.root [mRoot j, mGoal j]`. -/
theorem isPlay_sit (w D : ι → ℝ) (N : ℕ) {j : ι} (hw : w j ≠ 0) :
    (SMIPC01.sit (spec w D) N (tgt N)).IsPlay St.root [mRoot j, mGoal j] :=
  ⟨rfl, ⟨rfl, isMove_mRoot w D hw, rfl, isMove_mGoal w D j, trivial⟩, rfl⟩

/-- The gadget has unit weights.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `w`, `D`: the probabilities and the durations
* `N`: the number of goals

The result is `(SMIPC01.sit (spec w D) N (tgt N)).Unit`. -/
theorem sit_unit (w D : ι → ℝ) (N : ℕ) : (SMIPC01.sit (spec w D) N (tgt N)).Unit :=
  fun _ _ _ => rfl

/-- **T along the branch `j` is `F.tv N c`**, for `D j = log_a f(c)`.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `w`, `D`: the probabilities and the durations (implicit)
* `hs`: the laws of `spec w D`
* `N`: the number of goals (implicit)
* `hN`: `0 < N`
* `j`: the branch (implicit)
* `hw`: `w j ≠ 0`
* `c`: the capability at `mid j` (implicit)
* `hc`: `c ∈ (0, 1]`
* `hD`: `D j = log_a f(c)`

The result is `(SMIPC01.sit (spec w D) N (tgt N)).tpv T St.root [mRoot j, mGoal j] = F.tv N c`.
-/
theorem tpv_sit (F : Forms C I P T) {w D : ι → ℝ} (hs : (spec w D).WF) {N : ℕ} (hN : 0 < N)
    {j : ι} (hw : w j ≠ 0) {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1) (hD : D j = Real.logb F.a (F.f c)) :
    (SMIPC01.sit (spec w D) N (tgt N)).tpv T St.root [mRoot j, mGoal j] = F.tv N c := by
  have hA := adm hs hN
  have hU := sit_unit w D N
  rw [F.tpv_eq _ _ _ hA hU (List.cons_ne_nil _ _) (isPlay_sit w D N hw)]
  have hss : (SMIPC01.sit (spec w D) N (tgt N)).W.startSeq St.root [mRoot j, mGoal j] =
      [St.root, St.mid j, St.goal j] := rfl
  have hm : (SMIPC01.sit (spec w D) N (tgt N)).ppv P (St.mid j) =
      F.κ * (F.lam * Real.logb 2 (N * F.φ c)) := by
    rw [F.ppv_eq _ _ Mv.human hA hU rfl rfl, F.ipv_eq _ Mv.human (St.mid j) (List.finRange N)
      (tgt N) (fun _ => 1) hA (List.mem_singleton_self _) rfl (List.nodup_finRange N) rfl hc
      (fun g _ => capv_mid F hs hN g hc hD) (List.length_finRange) hN]
  have hg : (SMIPC01.sit (spec w D) N (tgt N)).ppv P (St.goal j) =
      F.κ * (F.lam * Real.logb 2 N) := by
    rw [F.ppv_eq _ _ Mv.human hA hU rfl rfl, F.ipv_eq _ Mv.human (St.goal j) (List.finRange N)
      (tgt N) (fun _ => 1) hA (List.mem_singleton_self _) rfl (List.nodup_finRange N) rfl
      ⟨one_pos, le_rfl⟩ (fun g _ => capv_goal F hs hN g j) (List.length_finRange) hN, F.hφ1,
      mul_one]
  rw [hss]
  simp only [eventPairs]
  rw [hm, hg]
  exact F.three N c _ _ _ (by show (0 : ℝ) - 0 = 0; ring)
    (by show (0 + D j) - 0 = _; rw [hD]; ring)

/-- **The law of T at `root`**: the branch `j` with the probability `w j` and the value
`F.tv N (c j)`, for the durations `D j = log_a f(c j)`.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `w`, `D`: the probabilities and the durations (implicit)
* `hs`: the laws of `spec w D`
* `N`: the number of goals (implicit)
* `hN`: `0 < N`
* `c`: the capabilities at the states `mid j` (implicit)
* `hc`: `c j ∈ (0, 1]`
* `hD`: `D j = log_a f(c j)`

The result is `valueLaw` of the plain law and of T at `root` equal to `∑ j, w j δ_{F.tv N (c j)}`.
-/
theorem valueLaw_sit (F : Forms C I P T) {w D : ι → ℝ} (hs : (spec w D).WF) {N : ℕ}
    (hN : 0 < N) {c : ι → ℝ} (hc : ∀ j, c j ∈ Ioc (0 : ℝ) 1)
    (hD : ∀ j, D j = Real.logb F.a (F.f (c j))) :
    valueLaw ((SMIPC01.sit (spec w D) N (tgt N)).plainLaw St.root)
        ((SMIPC01.sit (spec w D) N (tgt N)).tpv T St.root) =
      ∑ j, Finsupp.single (F.tv N (c j)) (w j) := by
  rw [valueLaw_eq_expect]
  show ((world (spec w D)).pathLawFrom pol St.root).expect _ = _
  rw [expect_pathLaw_root]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp : (spec w D).p j = w j := rfl
  have hq : (spec w D).q j = 1 := rfl
  rw [hp, hq, sub_self, zero_smul, add_zero, one_smul]
  by_cases hw : w j = 0
  · rw [hw, zero_smul, Finsupp.single_zero]
  · rw [tpv_sit F hs hN hw (hc j) (hD j), Finsupp.smul_single, smul_eq_mul, mul_one]

end Plays

/-! ### The static situations and the race products -/

/-- **T in the static situation with `k` goals is `λ_T η κ λ ld k`**: the one pair is
`(κ λ ld k, 1)`.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `k`: the number of goals (implicit)
* `hk`: `0 < k`

The result is `(SMIPC01.stat k).tpv T () [] = F.cc * ld k`. -/
theorem tpv_stat (F : Forms C I P T) {k : ℕ} (hk : 0 < k) :
    (SMIPC01.stat k).tpv T () [] = F.cc * Real.logb 2 k := by
  have hA := SMIPC01.stat_adm hk
  have hU : (SMIPC01.stat k).Unit := fun _ _ _ => rfl
  rw [F.tpv_eq (SMIPC01.stat k) () [] hA hU (List.cons_ne_nil _ _) ⟨rfl, trivial, rfl⟩]
  have hp : (SMIPC01.stat k).ppv P () = F.κ * (F.lam * Real.logb 2 k) := by
    rw [F.ppv_eq _ _ Mv.human hA hU rfl rfl, F.ipv_eq _ Mv.human () (List.finRange k)
      (fun _ _ => true) (fun _ => 1) hA (List.mem_singleton_self _) rfl (List.nodup_finRange k)
      rfl ⟨one_pos, le_rfl⟩ (fun i _ => SMIPC01.stat_capv F.gacForm F.hmem hk i)
      (List.length_finRange) hk, F.hφ1, mul_one]
  have hss : (SMIPC01.stat k).W.startSeq () [] = [()] := rfl
  rw [hss]
  simp only [eventPairs, List.map_cons, List.map_nil, evDiscSum, Real.rpow_one, mul_zero,
    add_zero, div_self (sub_ne_zero.2 (Ne.symm F.hγ1.ne)), one_mul, hp]
  rw [Real.logb_rpow two_pos (by norm_num)]
  unfold Forms.cc
  ring

/-- **The law of T in the static situation**: the point mass at `λ_T η κ λ ld k`.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `k`: the number of goals (implicit)
* `hk`: `0 < k`

The result is `valueLaw` of the plain law and of T at `()` equal to `δ_{F.cc ld k}`. -/
theorem valueLaw_stat (F : Forms C I P T) {k : ℕ} (hk : 0 < k) :
    valueLaw ((SMIPC01.stat k).plainLaw ()) ((SMIPC01.stat k).tpv T ()) =
      Finsupp.single (F.cc * Real.logb 2 k) 1 := by
  rw [valueLaw_eq_expect]
  have hl : (SMIPC01.stat k).plainLaw () = FinDist.pure [] := rfl
  rw [hl, FinDist.expect_pure, tpv_stat F hk]

section Race

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The race product of the gadget and the static situation, with the fresh pairs of start
states, is admissible.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `w`, `D`: the probabilities and the durations (implicit)
* `hs`: the laws of `spec w D`
* `N`: the number of goals (implicit)
* `hN`: `0 < N`
* `k`: the number of goals of the static situation (implicit)
* `hk`: `0 < k`

The result is `(SMIPC01.raceFresh (spec w D) N (tgt N) k).Adm`. -/
theorem race_adm {w D : ι → ℝ} (hs : (spec w D).WF) {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : 0 < k) :
    (SMIPC01.raceFresh (spec w D) N (tgt N) k).Adm :=
  SMIPC01.raceFresh_adm hs ⟨0, hN⟩ (fun _ => ⟨rfl, rfl⟩) hk

/-- The race product has unit weights.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `w`, `D`: the probabilities and the durations
* `N`, `k`: the numbers of goals

The result is `(SMIPC01.raceFresh (spec w D) N (tgt N) k).Unit`. -/
theorem race_unit (w D : ι → ℝ) (N k : ℕ) : (SMIPC01.raceFresh (spec w D) N (tgt N) k).Unit :=
  fun _ _ _ => rfl

/-- **Every goal of the race product has the capability `c` at `(mid j, (), fresh)`**: the
capability of the gadget (`TimedSit.par_capv_static` at the static pair `(mid j, ())`).

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `w`, `D`: the probabilities and the durations (implicit)
* `hs`: the laws of `spec w D`
* `N`: the number of goals (implicit)
* `hN`: `0 < N`
* `k`: the number of goals of the static situation (implicit)
* `hk`: `0 < k`
* `g`: the goal
* `j`: the branch (implicit)
* `c`: the capability (implicit)
* `hc`: `c ∈ (0, 1]`
* `hD`: `D j = log_a f(c)`

The result is `(SMIPC01.raceFresh (spec w D) N (tgt N) k).capv C Mv.human g (mid j, (), fresh)`
equal to `c`. -/
theorem race_capv_mid (F : Forms C I P T) {w D : ι → ℝ} (hs : (spec w D).WF) {N : ℕ}
    (hN : 0 < N) {k : ℕ} (hk : 0 < k) (g : Fin N × Fin k) {j : ι} {c : ℝ}
    (hc : c ∈ Ioc (0 : ℝ) 1) (hD : D j = Real.logb F.a (F.f c)) :
    (SMIPC01.raceFresh (spec w D) N (tgt N) k).capv C Mv.human g (St.mid j, (), .fresh) = c := by
  have hA' := race_adm hs hN hk
  have hA₁ := adm hs hN
  have hg' : (SMIPC01.raceFresh (spec w D) N (tgt N) k).IsGoal Mv.human g :=
    ⟨List.mem_singleton_self _, List.mem_finRange g.1, List.mem_finRange g.2⟩
  have hg₁ : (SMIPC01.sit (spec w D) N (tgt N)).IsGoal Mv.human g.1 :=
    ⟨List.mem_singleton_self _, List.mem_finRange g.1⟩
  have hx' : (SMIPC01.raceFresh (spec w D) N (tgt N) k).start (St.mid j, (), .fresh) = true := rfl
  have e₁ := SMIPC01.form_eq_levelCEnd F.f F.a F.ha0 F.hform _ _ _ _ hA' hg' hx'
  have e₂ := SMIPC01.form_eq_levelCEnd F.f F.a F.ha0 F.hform _ _ _ (St.mid j) hA₁ hg₁ rfl
  have hP : StaticPairSM (SMIPC01.sit (spec w D) N (tgt N)) (SMIPC01.stat k) id id (St.mid j) () :=
    ⟨hA₁, SMIPC01.stat_adm hk, SMIPC01.race_parAdm hs ⟨0, hN⟩ (fun _ => ⟨rfl, rfl⟩) hk,
      SMIPC01.stat_static k, rfl, rfl, rfl, rfl⟩
  have e₃ := TimedSit.par_capv_static (SMIPC01.sit (spec w D) N (tgt N)) (SMIPC01.stat k) id id
    (-Real.log F.a) hP (h := Mv.human) (List.mem_singleton_self _) (gs₁ := List.finRange N)
    (tg₁ := tgt N) (vol₁ := fun _ => 1) rfl (gs₂ := List.finRange k) (tg₂ := fun _ _ => true)
    (vol₂ := fun _ => 1) rfl (List.mem_finRange g.1) (List.mem_finRange g.2)
  have h : F.f ((SMIPC01.raceFresh (spec w D) N (tgt N) k).capv C Mv.human g
      (St.mid j, (), .fresh)) = F.f ((SMIPC01.sit (spec w D) N (tgt N)).capv C Mv.human g.1
        (St.mid j)) := by
    rw [e₁, e₂]
    exact e₃.trans (by simp)
  rw [F.hfm.injOn (F.hmem _ _ _ _ hA' hg' hx') (F.hmem _ _ _ _ hA₁ hg₁ rfl) h]
  exact capv_mid F hs hN g.1 hc hD

/-- **Every goal of the race product has the capability 1 at `(goal j, (), fresh)`**: the state
is terminal (`SMEvChain.par_isTerminal_static`) and in the target.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `w`, `D`: the probabilities and the durations (implicit)
* `hs`: the laws of `spec w D`
* `N`: the number of goals (implicit)
* `hN`: `0 < N`
* `k`: the number of goals of the static situation (implicit)
* `hk`: `0 < k`
* `g`: the goal
* `j`: the branch

The result is `(SMIPC01.raceFresh (spec w D) N (tgt N) k).capv C Mv.human g (goal j, (), fresh)`
equal to 1. -/
theorem race_capv_goal (F : Forms C I P T) {w D : ι → ℝ} (hs : (spec w D).WF) {N : ℕ}
    (hN : 0 < N) {k : ℕ} (hk : 0 < k) (g : Fin N × Fin k) (j : ι) :
    (SMIPC01.raceFresh (spec w D) N (tgt N) k).capv C Mv.human g (St.goal j, (), .fresh) = 1 := by
  have hg' : (SMIPC01.raceFresh (spec w D) N (tgt N) k).IsGoal Mv.human g :=
    ⟨List.mem_singleton_self _, List.mem_finRange g.1, List.mem_finRange g.2⟩
  have ht : (SMIPC01.raceFresh (spec w D) N (tgt N) k).W.isTerminal (St.goal j, (), .fresh) =
      true :=
    (SMEvChain.par_isTerminal_static (SMIPC01.sit (spec w D) N (tgt N)) (SMIPC01.stat k) id id
      (SMIPC01.stat_static k) (St.goal j) () .fresh (Or.inl rfl)).trans rfl
  rw [TimedSit.capv_terminal F.gacForm F.hmem _ _ _ _ (race_adm hs hN hk) hg' rfl ht]
  rfl

/-- **The lift of the branch `j` is a play of the race product** from `(root, (), fresh)`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `w`, `D`: the probabilities and the durations
* `N`, `k`: the numbers of goals
* `j`: the branch (implicit)
* `hw`: `w j ≠ 0`

The result is that the lift of `[mRoot j, mGoal j]` is a play of the race product. -/
theorem race_isPlay (w D : ι → ℝ) (N k : ℕ) {j : ι} (hw : w j ≠ 0) :
    (SMIPC01.raceFresh (spec w D) N (tgt N) k).IsPlay (St.root, (), .fresh)
      (SMEvChain.parLiftHist (SMIPC01.sit (spec w D) N (tgt N)) (SMIPC01.stat k) id id ()
        .fresh [mRoot j, mGoal j]) := by
  have hP := isPlay_sit w D N hw
  refine ⟨rfl, SMEvChain.isHistory_parLiftHist (SMIPC01.sit (spec w D) N (tgt N))
    (SMIPC01.stat k) id id (SMIPC01.stat_static k) () _ St.root .fresh (Or.inl rfl) hP.2.1, ?_⟩
  obtain ⟨φ', hφ', he⟩ := SMEvChain.endState_parLiftHist (SMIPC01.sit (spec w D) N (tgt N))
    (SMIPC01.stat k) id id () [mRoot j, mGoal j] St.root .fresh (Or.inl rfl)
  have ht := (SMEvChain.par_isTerminal_static (SMIPC01.sit (spec w D) N (tgt N))
    (SMIPC01.stat k) id id (SMIPC01.stat_static k) _ () φ' hφ').trans hP.2.2
  rw [← he] at ht
  exact ht

/-- **T along the lift of the branch `j` is `F.tv (N k) c`**: the race product has `N k` goals
(`SMIPC01.race_goals`), with the capabilities of the gadget.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `w`, `D`: the probabilities and the durations (implicit)
* `hs`: the laws of `spec w D`
* `N`: the number of goals (implicit)
* `hN`: `0 < N`
* `k`: the number of goals of the static situation (implicit)
* `hk`: `0 < k`
* `j`: the branch (implicit)
* `hw`: `w j ≠ 0`
* `c`: the capability at `mid j` (implicit)
* `hc`: `c ∈ (0, 1]`
* `hD`: `D j = log_a f(c)`

The result is T of the race product along the lift equal to `F.tv (N * k) c`. -/
theorem tpv_race (F : Forms C I P T) {w D : ι → ℝ} (hs : (spec w D).WF) {N : ℕ} (hN : 0 < N)
    {k : ℕ} (hk : 0 < k) {j : ι} (hw : w j ≠ 0) {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1)
    (hD : D j = Real.logb F.a (F.f c)) :
    (SMIPC01.raceFresh (spec w D) N (tgt N) k).tpv T (St.root, (), .fresh)
      (SMEvChain.parLiftHist (SMIPC01.sit (spec w D) N (tgt N)) (SMIPC01.stat k) id id ()
        .fresh [mRoot j, mGoal j]) = F.tv (N * k) c := by
  have hA := race_adm hs hN hk
  have hU := race_unit w D N k
  rw [F.tpv_eq _ _ _ hA hU (List.cons_ne_nil _ _) (race_isPlay w D N k hw)]
  have hss : (SMIPC01.raceFresh (spec w D) N (tgt N) k).W.startSeq (St.root, (), .fresh)
      (SMEvChain.parLiftHist (SMIPC01.sit (spec w D) N (tgt N)) (SMIPC01.stat k) id id ()
        .fresh [mRoot j, mGoal j]) =
      [(St.root, (), .fresh), (St.mid j, (), .fresh), (St.goal j, (), .fresh)] :=
    (SMEvChain.startSeq_parLiftHist (SMIPC01.sit (spec w D) N (tgt N)) (SMIPC01.stat k) id id ()
      St.root [mRoot j, mGoal j]).trans rfl
  have hlen : (List.finRange N ×ˢ List.finRange k).length = N * k := by
    rw [List.length_product, List.length_finRange, List.length_finRange]
  have hlen1 : 1 ≤ N * k := Nat.mul_pos hN hk
  have hm : (SMIPC01.raceFresh (spec w D) N (tgt N) k).ppv P (St.mid j, (), .fresh) =
      F.κ * (F.lam * Real.logb 2 ((N * k : ℕ) * F.φ c)) := by
    rw [F.ppv_eq (SMIPC01.raceFresh (spec w D) N (tgt N) k) (St.mid j, (), .fresh) Mv.human hA
      hU rfl rfl, F.ipv_eq (SMIPC01.raceFresh (spec w D) N (tgt N) k) Mv.human
      (St.mid j, (), .fresh) _ _ _ hA (List.mem_singleton_self _) (SMIPC01.race_goals _ _ _ _ _)
      ((List.nodup_finRange _).product (List.nodup_finRange _)) rfl hc
      (fun g _ => race_capv_mid F hs hN hk g hc hD) hlen hlen1]
  have hg : (SMIPC01.raceFresh (spec w D) N (tgt N) k).ppv P (St.goal j, (), .fresh) =
      F.κ * (F.lam * Real.logb 2 (N * k : ℕ)) := by
    rw [F.ppv_eq (SMIPC01.raceFresh (spec w D) N (tgt N) k) (St.goal j, (), .fresh) Mv.human
      hA hU rfl rfl, F.ipv_eq (SMIPC01.raceFresh (spec w D) N (tgt N) k) Mv.human
      (St.goal j, (), .fresh) _ _ _ hA (List.mem_singleton_self _)
      (SMIPC01.race_goals _ _ _ _ _) ((List.nodup_finRange _).product (List.nodup_finRange _))
      rfl ⟨one_pos, le_rfl⟩ (fun g _ => race_capv_goal F hs hN hk g j) hlen hlen1, F.hφ1,
      mul_one]
  rw [hss]
  simp only [eventPairs]
  rw [hm, hg]
  have hd : (0 : ℝ) ≤ 0 + D j := by rw [zero_add]; exact hs.d_nonneg j
  exact F.three (N * k) c _ _ _ (by show max (0 : ℝ) 0 - max 0 0 = 0; simp)
    (by show max (0 + D j) 0 - max 0 0 = _; rw [max_eq_left hd, max_self, hD]; ring)

/-- **The law of T of the race product at `(root, (), fresh)`**: the branch `j` with the
probability `w j` and the value `F.tv (N k) (c j)` (`TimedSit.par_expect_plainLaw_static`).

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `w`, `D`: the probabilities and the durations (implicit)
* `hs`: the laws of `spec w D`
* `N`: the number of goals (implicit)
* `hN`: `0 < N`
* `k`: the number of goals of the static situation (implicit)
* `hk`: `0 < k`
* `c`: the capabilities at the states `mid j` (implicit)
* `hc`: `c j ∈ (0, 1]`
* `hD`: `D j = log_a f(c j)`

The result is `valueLaw` of the plain law and of T of the race product at `(root, (), fresh)`
equal to `∑ j, w j δ_{F.tv (N k) (c j)}`. -/
theorem valueLaw_race (F : Forms C I P T) {w D : ι → ℝ} (hs : (spec w D).WF) {N : ℕ}
    (hN : 0 < N) {k : ℕ} (hk : 0 < k) {c : ι → ℝ} (hc : ∀ j, c j ∈ Ioc (0 : ℝ) 1)
    (hD : ∀ j, D j = Real.logb F.a (F.f (c j))) :
    valueLaw ((SMIPC01.raceFresh (spec w D) N (tgt N) k).plainLaw (St.root, (), .fresh))
        ((SMIPC01.raceFresh (spec w D) N (tgt N) k).tpv T (St.root, (), .fresh)) =
      ∑ j, Finsupp.single (F.tv (N * k) (c j)) (w j) := by
  rw [valueLaw_eq_expect]
  have hown : ∀ i, ((SMIPC01.sit (spec w D) N (tgt N)).H.own i &&
      (SMIPC01.stat k).H.own (id i)) = (SMIPC01.sit (spec w D) N (tgt N)).H.own i := by
    intro i
    cases i <;> rfl
  refine (TimedSit.par_expect_plainLaw_static (SMIPC01.sit (spec w D) N (tgt N))
    (SMIPC01.stat k) id id (SMIPC01.stat_static k) hown () rfl St.root _).trans ?_
  show ((world (spec w D)).pathLawFrom pol St.root).expect _ = _
  rw [expect_pathLaw_root]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp : (spec w D).p j = w j := rfl
  have hq : (spec w D).q j = 1 := rfl
  rw [hp, hq, sub_self, zero_smul, add_zero, one_smul]
  by_cases hw : w j = 0
  · rw [hw, zero_smul, Finsupp.single_zero]
  · rw [tpv_race F hs hN hk hw (hc j) (hD j), Finsupp.smul_single, smul_eq_mul, mul_one]

/-- **Weak coverage of the race product at the start states of its plays from
`(root, (), fresh)`**: they are fresh pairs of start states (`SMEvChain.start_of_mem_startSeq`),
where weak coverage holds (`SMIPC01.race_weakCoverage`).

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `w`, `D`: the probabilities and the durations (implicit)
* `hs`: the laws of `spec w D`
* `N`: the number of goals (implicit)
* `hN`: `0 < N`
* `k`: the number of goals of the static situation (implicit)
* `hk`: `0 < k`

The result is `WeakCoverage` of the race product at its `playStarts (root, (), fresh)`. -/
theorem race_weakCoverage_playStarts {w D : ι → ℝ} (hs : (spec w D).WF) {N : ℕ} (hN : 0 < N)
    {k : ℕ} (hk : 0 < k) :
    WeakCoverage ((SMIPC01.sit (spec w D) N (tgt N)).par (SMIPC01.stat k) id id).W
      ((SMIPC01.sit (spec w D) N (tgt N)).par (SMIPC01.stat k) id id).H
      ((SMIPC01.sit (spec w D) N (tgt N)).par (SMIPC01.stat k) id id).π
      (SMIPC01.sit (spec w D) N (tgt N)).humans
      (((SMIPC01.sit (spec w D) N (tgt N)).par (SMIPC01.stat k) id id).playStarts
        (St.root, (), .fresh)) := by
  intro h hh y hy
  simp only [SemiMarkovSit.playStarts, decide_eq_true_eq] at hy
  obtain ⟨hist, hP, hmem⟩ := hy
  have hfs : parFreshStart (SMIPC01.sit (spec w D) N (tgt N)).start (SMIPC01.stat k).start y =
      true :=
    SMEvChain.start_of_mem_startSeq (race_adm hs hN hk).1.1.starts hP.2.1 rfl hmem
  exact SMIPC01.race_weakCoverage hs ⟨0, hN⟩ (fun _ => ⟨rfl, rfl⟩) hk h hh y hfs

end Race

/-! ### The realised laws and the shifts -/

namespace Forms

variable (F : Forms C I P T)

/-- `f c ∈ (0, 1]` for `c ∈ (0, 1]`.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `c`: the capability (implicit)
* `hc`: `c ∈ (0, 1]`

The result is `0 < f c ∧ f c ≤ 1`. -/
theorem f_mem {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1) : 0 < F.f c ∧ F.f c ≤ 1 :=
  ⟨F.hf0 ▸ F.hfm ⟨le_rfl, zero_le_one⟩ ⟨hc.1.le, hc.2⟩ hc.1,
    F.hf1 ▸ F.hfm.monotoneOn ⟨hc.1.le, hc.2⟩ ⟨zero_le_one, le_rfl⟩ hc.2⟩

/-- The duration `log_a f(c)` is not negative for `c ∈ (0, 1]`.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `c`: the capability (implicit)
* `hc`: `c ∈ (0, 1]`

The result is `0 ≤ log_a f(c)`. -/
theorem logb_nonneg {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1) : 0 ≤ Real.logb F.a (F.f c) :=
  Real.logb_nonneg_of_base_lt_one F.ha0 F.ha1 (F.f_mem hc).1 (F.f_mem hc).2

/-- `φ c > 0` for `c ∈ (0, 1]`.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `c`: the capability (implicit)
* `hc`: `c ∈ (0, 1]`

The result is `0 < φ c`. -/
theorem φ_pos {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1) : 0 < F.φ c :=
  F.hφ0 ▸ F.hφm ⟨le_rfl, zero_le_one⟩ ⟨hc.1.le, hc.2⟩ hc.1

end Forms

variable {L : LPObject ℝ}

/-- **Every lottery on the real line is a realised law of T per event**: the gadget with the
branches the atoms `x` of `ℓ`, of the probabilities `ℓ x`, and `N` goals with `x ≤ λ_T η κ λ ld N`
(`Forms.exists_top`); at `mid x` the capability `c` with `F.tv N c = x` (`Forms.tv_ivt`).

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `L`: the long-term object (implicit)
* `ℓ`: the lottery (implicit)
* `hℓ`: `ℓ` is a lottery on ℝ

The result is the existence of `v` with `SMLPAtEv T L ℓ v`. -/
theorem realise (F : Forms C I P T) {ℓ : Meas ℝ ℝ} (hℓ : ℓ ∈ finLotteries univ) :
    ∃ v, SMLPAtEv T L ℓ v := by
  obtain ⟨hnn, hsum, -⟩ := hℓ
  obtain ⟨N, hN1, hNB⟩ := F.exists_top (∑ x ∈ ℓ.support, |x|)
  have hle : ∀ j : ℓ.support, (j : ℝ) ≤ F.cc * Real.logb 2 N := fun j =>
    (le_abs_self _).trans ((Finset.single_le_sum (fun x _ => abs_nonneg x) j.2).trans hNB)
  choose c hc hcv using fun j : ℓ.support => F.tv_ivt hN1 (hle j)
  have hs : (spec (fun j : ℓ.support => ℓ j.1) fun j => Real.logb F.a (F.f (c j))).WF :=
    spec_wf (fun j => hnn j.1) (by rw [Finset.sum_coe_sort ℓ.support ℓ]; exact hsum)
      (fun j => F.logb_nonneg (hc j))
  refine ⟨_, SMIPC01.sit (spec (fun j : ℓ.support => ℓ j.1) fun j => Real.logb F.a (F.f (c j))) N
    (tgt N), St.root, adm hs hN1, sit_unit _ _ N, List.cons_ne_nil _ _, rfl, ?_, rfl⟩
  rw [valueLaw_sit F hs hN1 hc (fun j => rfl)]
  simp only [hcv]
  rw [Finset.sum_coe_sort ℓ.support (fun x => Finsupp.single x (ℓ x))]
  exact Finsupp.sum_single ℓ

/-- The sure gadget of one branch with the capability `c` at `mid`.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `c`: the capability

The result is the specification `spec 1 (log_a f(c))` over one branch. -/
noncomputable def sureSpec (F : Forms C I P T) (c : ℝ) : Spec Unit :=
  spec (fun _ => 1) fun _ => Real.logb F.a (F.f c)

/-- The sure gadget meets its laws.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `c`: the capability (implicit)
* `hc`: `c ∈ (0, 1]`

The result is `(sureSpec F c).WF`. -/
theorem sureSpec_wf (F : Forms C I P T) {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1) : (sureSpec F c).WF :=
  spec_wf (fun _ => zero_le_one) (by simp) fun _ => F.logb_nonneg hc

/-- **The sure gadget realises `δ_{F.tv N c}`** with L at `root`.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `L`: the long-term object (implicit)
* `N`: the number of goals (implicit)
* `hN`: `0 < N`
* `c`: the capability (implicit)
* `hc`: `c ∈ (0, 1]`

The result is `SMLPAtEv T L δ_{F.tv N c}` with the value of L at `root`. -/
theorem realise_sure (F : Forms C I P T) {N : ℕ} (hN : 0 < N) {c : ℝ}
    (hc : c ∈ Ioc (0 : ℝ) 1) :
    SMLPAtEv T L (Finsupp.single (F.tv N c) 1)
      ((SMIPC01.sit (sureSpec F c) N (tgt N)).lpv L St.root) := by
  have hs : (spec (fun _ : Unit => (1 : ℝ)) fun _ => Real.logb F.a (F.f c)).WF :=
    sureSpec_wf F hc
  refine ⟨SMIPC01.sit (sureSpec F c) N (tgt N), St.root, adm hs hN, sit_unit _ _ N,
    List.cons_ne_nil _ _, rfl,
    (valueLaw_sit F hs hN (c := fun _ => c) (fun _ => hc) (fun _ => rfl)).trans ?_, rfl⟩
  simp

/-- **The race product of the sure gadget with `SMIPC01.stat k` realises `δ_{F.tv (N k) c}`**
with L at `(root, (), fresh)`.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `L`: the long-term object (implicit)
* `N`, `k`: the numbers of goals (implicit)
* `hN`, `hk`: `0 < N`, `0 < k`
* `c`: the capability (implicit)
* `hc`: `c ∈ (0, 1]`

The result is `SMLPAtEv T L δ_{F.tv (N k) c}` with the value of L of the race product. -/
theorem realise_race (F : Forms C I P T) {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : 0 < k) {c : ℝ}
    (hc : c ∈ Ioc (0 : ℝ) 1) :
    SMLPAtEv T L (Finsupp.single (F.tv (N * k) c) 1)
      (((SMIPC01.sit (sureSpec F c) N (tgt N)).par (SMIPC01.stat k) id id).lpv L
        (St.root, (), .fresh)) := by
  have hs : (spec (fun _ : Unit => (1 : ℝ)) fun _ => Real.logb F.a (F.f c)).WF :=
    sureSpec_wf F hc
  refine ⟨SMIPC01.raceFresh (sureSpec F c) N (tgt N) k, (St.root, (), .fresh), race_adm hs hN hk,
    race_unit _ _ N k, List.cons_ne_nil _ _, rfl,
    (valueLaw_race F hs hN hk (c := fun _ => c) (fun _ => hc) (fun _ => rfl)).trans ?_, rfl⟩
  simp

/-- **The static situation realises `δ_{λ_T η κ λ ld k}`** with L at `()`.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `L`: the long-term object (implicit)
* `k`: the number of goals (implicit)
* `hk`: `0 < k`

The result is `SMLPAtEv T L δ_{F.cc ld k}` with the value of L at `()`. -/
theorem realise_stat (F : Forms C I P T) {k : ℕ} (hk : 0 < k) :
    SMLPAtEv T L (Finsupp.single (F.cc * Real.logb 2 k) 1) ((SMIPC01.stat k).lpv L ()) :=
  ⟨SMIPC01.stat k, (), SMIPC01.stat_adm hk, fun _ _ _ => rfl, List.cons_ne_nil _ _, rfl,
    valueLaw_stat F hk, rfl⟩

/-- **(L5-S) on the race product of the gadget and the static situation**: L at
`(root, (), fresh)` is L at `root` plus L at `()`.

* `L`: the long-term object (implicit)
* `hL5`: (L5-S) per event
* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `w`, `D`: the probabilities and the durations (implicit)
* `hs`: the laws of `spec w D`
* `N`, `k`: the numbers of goals (implicit)
* `hN`, `hk`: `0 < N`, `0 < k`

The result is the equation of (L5-S) at `(root, (), fresh)`. -/
theorem lpv_race (hL5 : AxiomL5SEv L) {ι : Type} [Fintype ι] [DecidableEq ι] {w D : ι → ℝ}
    (hs : (spec w D).WF) {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : 0 < k) :
    ((SMIPC01.sit (spec w D) N (tgt N)).par (SMIPC01.stat k) id id).lpv L (St.root, (), .fresh) =
      (SMIPC01.sit (spec w D) N (tgt N)).lpv L St.root + (SMIPC01.stat k).lpv L () :=
  hL5 (SMIPC01.sit (spec w D) N (tgt N)) (SMIPC01.stat k) id id Mv.human St.root ()
    (SMIPC01.race_staticPair hs ⟨0, hN⟩ (fun _ => ⟨rfl, rfl⟩) hk)
    (sit_unit _ _ N) (fun _ _ _ => rfl) rfl (race_weakCoverage_playStarts hs hN hk)

/-- **The hypotheses of `LCore.forms_pos` for the realised laws of T per event**: every lottery
is realised (`realise`); with (L1a) and (L5-S) the value `Ψ` of the laws has `Ψ δ_0 = 0` and
the shifts `Ψ δ_(x + c ld k) − Ψ δ_x = Ψ δ_(c ld k) − Ψ δ_0` with `c = λ_T η κ λ`, from the sure
gadgets, their race products with `SMIPC01.stat k` and `Forms.tv_mul`.

* `C`, `I`, `P`, `T`: the objects (implicit)
* `F`: the forms
* `L`: the long-term object (implicit)
* `hL1`: (L1a) per event
* `hL5`: (L5-S) per event

The result is the conjunction of the three hypotheses. -/
theorem lHyp (F : Forms C I P T) (hL1 : AxiomL1aEv T L) (hL5 : AxiomL5SEv L) :
    (∀ ℓ ∈ finLotteries univ, ∃ v, SMLPAtEv T L ℓ v) ∧
    LCore.psi (SMLPAtEv T L) (Finsupp.single 0 1) = 0 ∧
    ∃ c : ℝ, 0 < c ∧ ∀ (x : ℝ) (k : ℕ), 1 ≤ k →
      LCore.psi (SMLPAtEv T L) (Finsupp.single (x + c * Real.logb 2 k) 1) -
          LCore.psi (SMLPAtEv T L) (Finsupp.single x 1) =
        LCore.psi (SMLPAtEv T L) (Finsupp.single (c * Real.logb 2 k) 1) -
          LCore.psi (SMLPAtEv T L) (Finsupp.single 0 1) := by
  have hadd : ∀ {N : ℕ}, 0 < N → ∀ {k : ℕ}, 0 < k → ∀ {c : ℝ}, c ∈ Ioc (0 : ℝ) 1 →
      LCore.psi (SMLPAtEv T L) (Finsupp.single (F.tv (N * k) c) 1) =
        LCore.psi (SMLPAtEv T L) (Finsupp.single (F.tv N c) 1) +
          LCore.psi (SMLPAtEv T L) (Finsupp.single (F.cc * Real.logb 2 k) 1) := by
    intro N hN k hk c hc
    rw [LCore.psi_eq (R := SMLPAtEv T L) hL1 (realise_race F hN hk hc),
      LCore.psi_eq (R := SMLPAtEv T L) hL1 (realise_sure F hN hc),
      LCore.psi_eq (R := SMLPAtEv T L) hL1 (realise_stat F hk)]
    exact lpv_race hL5 (sureSpec_wf F hc) hN hk
  have hK0 : LCore.psi (SMLPAtEv T L) (Finsupp.single 0 1) = 0 := by
    have h := hadd one_pos one_pos (⟨one_pos, le_rfl⟩ : (1 : ℝ) ∈ Ioc (0 : ℝ) 1)
    rw [Nat.mul_one, Nat.cast_one, Real.logb_one, mul_zero] at h
    linarith
  refine ⟨fun ℓ hℓ => realise F hℓ, hK0, F.cc, F.cc_pos, fun x k hk => ?_⟩
  obtain ⟨N, hN1, hxN⟩ := F.exists_top x
  obtain ⟨c, hc, hcx⟩ := F.tv_ivt hN1 hxN
  have h := hadd hN1 hk hc
  rw [F.tv_mul hN1 hk (F.φ_pos hc) (F.logb_nonneg hc), hcx] at h
  rw [h, hK0]
  ring

end SMLGadget

end SafeAgents
