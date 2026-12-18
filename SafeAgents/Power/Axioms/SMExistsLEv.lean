import SafeAgents.Power.Axioms.SMExistsTPar
import SafeAgents.Power.Axioms.SMLawNear
import SafeAgents.Power.Axioms.SMStaticLaw
import SafeAgents.Power.Axioms.FirstLCore
import SafeAgents.Power.Axioms.LevelCRt

/-!
# An object of the level L per event that meets the hypotheses of the level L

The long-term object of the third form of Proposition 6 per event, `L = −λ ld E 2^(−ρT)`, the
expectation under the law of T over the plays (`smEvLP`); on a realised law it is the function
`smThirdΨ` of the law, and the law is a lottery (`smEvLP_lpAt`).

* **The axioms on the laws** (`LThird`): for every relation between laws and values that is
  `smThirdΨ` on lotteries, with `λ > 0` and `ρ > 0`: (L1a), (L2a) (the raising part, and the
  continuity on bounded laws through `smLawNear_expect`), (L3c), (L4a), (L-RA) and (L-T4).
* **The compositions with a static component** (`smEvLP_axiomL5S`, `smEvLP_axiomL4SC`): with `T`
  the object `smEvTP` of `SafeAgents/Power/Axioms/SMExistsTPar.lean`, the law of T at the pair of
  start states is the law at `x₁` moved by `λ_T η κ ξ c` (`TimedSit.valueLaw_par_lift`: the plain
  law of the product is the lift of that of `σ₁`, `par_expect_pathLaw_static`, for every rank of
  the static state, `EventGameForm.levelCRt_pathLaw_fuel`), and `smThirdΨ` moves by `λ ρ` times
  the shift.
-/

namespace SafeAgents

open Set

/-! ### The object and its realised laws -/

/-- **the third form of Proposition 6**: `−λ ld E_ℓ 2^(−ρ x)`.

* `lam`: the factor `λ`
* `ρ`: the rate
* `ℓ`: the law

The result is a real number. -/
noncomputable def smThirdΨ (lam ρ : ℝ) (ℓ : Meas ℝ ℝ) : ℝ :=
  -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))))

/-- **the long-term object of the third form per event**: `smThirdΨ` of the law of `T` over the
paths of the plain law of the second profile. The rule is that of `T`.

* `T`: the trajectory-specific object over ℝ
* `lam`: the factor `λ`
* `ρ`: the rate

The result is a long-term object over ℝ. -/
noncomputable def smEvLP (T : TPObject ℝ) (lam ρ : ℝ) : LPObject ℝ where
  rule := T.rule
  val := fun {_ _ _ _} W H π π' who x =>
    smThirdΨ lam ρ (valueLaw (W.pathLawFrom (H.plain W.toEventGameForm π') x) (T.val W H π who x))

/-- **The realised laws of the object**: the value is `smThirdΨ` of the law, and the law is a
lottery (`smLPAtEv_mem`).

* `T`: the trajectory-specific object over ℝ (implicit)
* `lam`, `ρ`: the parameters of the form (implicit)
* `ℓ`: the law (implicit)
* `v`: the value (implicit)
* `h`: `SMLPAtEv T (smEvLP T λ ρ) ℓ v`

The result is `v = smThirdΨ λ ρ ℓ ∧ ℓ ∈ finLotteries univ`. -/
theorem smEvLP_lpAt {T : TPObject ℝ} {lam ρ : ℝ} {ℓ : Meas ℝ ℝ} {v : ℝ}
    (h : SMLPAtEv T (smEvLP T lam ρ) ℓ v) : v = smThirdΨ lam ρ ℓ ∧ ℓ ∈ finLotteries univ := by
  refine ⟨?_, smLPAtEv_mem h⟩
  obtain ⟨σ, x, -, -, -, -, rfl, rfl⟩ := h
  rfl

/-! ### The function of the law -/

/-- **A lottery is not the zero measure.**

* `ℓ`: the law (implicit)
* `hℓ`: `ℓ` is a lottery on the real line

The result is `ℓ ≠ 0`. -/
theorem ne_zero_of_mem_finLotteries {ℓ : Meas ℝ ℝ} (hℓ : ℓ ∈ finLotteries univ) : ℓ ≠ 0 := by
  rintro rfl
  have := hℓ.2.1
  simp at this

/-- **The sum of `2^(−ρ x)` under a lottery is positive.**

* `ρ`: the rate
* `ℓ`: the law (implicit)
* `hℓ`: `ℓ` is a lottery on the real line

The result is `0 < E_ℓ 2^(−ρ x)`. -/
theorem smLawSum_pos (ρ : ℝ) {ℓ : Meas ℝ ℝ} (hℓ : ℓ ∈ finLotteries univ) :
    0 < ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)) :=
  lsel_sum_pos hℓ.1 (ne_zero_of_mem_finLotteries hℓ) (lsel_exp_pos ρ)

/-- **The order of the form is the reverse order of the sums**, for `λ > 0` and positive sums.

* `lam`, `ρ`: the parameters of the form (implicit)
* `hl`: `0 < λ`
* `ℓ`, `ℓ'`: the two laws (implicit)
* `h`, `h'`: their sums are positive

The result is `smThirdΨ λ ρ ℓ < smThirdΨ λ ρ ℓ' ↔ E_ℓ' 2^(−ρx) < E_ℓ 2^(−ρx)`. -/
theorem smThirdΨ_lt_iff {lam ρ : ℝ} (hl : 0 < lam) {ℓ ℓ' : Meas ℝ ℝ}
    (h : 0 < ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))
    (h' : 0 < ℓ'.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))) :
    smThirdΨ lam ρ ℓ < smThirdΨ lam ρ ℓ' ↔
      (ℓ'.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))) < ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)) := by
  unfold smThirdΨ
  rw [neg_lt_neg_iff, mul_lt_mul_iff_of_pos_left hl, Real.logb_lt_logb_iff one_lt_two h' h]

/-- **Shifting the law by `δ` adds `λ ρ δ` to the form**, at a law with a positive sum.

* `lam`, `ρ`: the parameters of the form
* `ℓ`: the law (implicit)
* `hℓ`: its sum is positive
* `δ`: the shift

The result is `smThirdΨ λ ρ (ℓ moved by δ) = smThirdΨ λ ρ ℓ + λ ρ δ`. -/
theorem smThirdΨ_shift (lam ρ : ℝ) {ℓ : Meas ℝ ℝ}
    (hℓ : 0 < ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))) (δ : ℝ) :
    smThirdΨ lam ρ (Finsupp.mapDomain (fun x => x + δ) ℓ) = smThirdΨ lam ρ ℓ + lam * ρ * δ := by
  have e : ((Finsupp.mapDomain (fun x => x + δ) ℓ).sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))
      = (2 : ℝ) ^ (-(ρ * δ)) * ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)) := by
    rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Finsupp.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    rw [show -(ρ * (x + δ)) = -(ρ * δ) + -(ρ * x) by ring, Real.rpow_add two_pos]
    ring
  unfold smThirdΨ
  rw [e, Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne' hℓ.ne',
    Real.logb_rpow two_pos (by norm_num)]
  ring

/-- **The form at a sure law** is `λ ρ y`.

* `lam`, `ρ`: the parameters of the form
* `y`: the value

The result is `smThirdΨ λ ρ δ_y = λ ρ y`. -/
theorem smThirdΨ_single (lam ρ y : ℝ) : smThirdΨ lam ρ (Finsupp.single y 1) = lam * ρ * y := by
  unfold smThirdΨ
  rw [lsel_sum_single, one_mul, Real.logb_rpow two_pos (by norm_num)]
  ring

/-! ### The axioms on the laws -/

namespace LThird

variable {R : Meas ℝ ℝ → ℝ → Prop} {lam ρ : ℝ}

/-- **(L1a)** for a relation that is `smThirdΨ` on lotteries.

* `R`: the relation (implicit)
* `lam`, `ρ`: the parameters of the form (implicit)
* `hR`: `R ℓ v` gives `v = smThirdΨ λ ρ ℓ` and that `ℓ` is a lottery

The result is `LCore.L1 R`. -/
theorem l1 (hR : ∀ ℓ v, R ℓ v → v = smThirdΨ lam ρ ℓ ∧ ℓ ∈ finLotteries univ) : LCore.L1 R :=
  fun _ _ _ h h' => (hR _ _ h).1.trans (hR _ _ h').1.symm

/-- **the raising part of (L2a)** for a relation that is `smThirdΨ` on lotteries, `λ, ρ > 0`.

* `R`: the relation (implicit)
* `lam`, `ρ`: the parameters of the form (implicit)
* `hl`: `0 < λ`
* `hρ`: `0 < ρ`
* `hR`: `R ℓ v` gives `v = smThirdΨ λ ρ ℓ` and that `ℓ` is a lottery

The result is `LCore.Raises R`. -/
theorem raises (hl : 0 < lam) (hρ : 0 < ρ)
    (hR : ∀ ℓ v, R ℓ v → v = smThirdΨ lam ρ ℓ ∧ ℓ ∈ finLotteries univ) : LCore.Raises R := by
  rintro ℓ ℓ' v v' hv hv' ⟨μ, p, x, y, hp, hxy, rfl, rfl⟩
  obtain ⟨rfl, hℓ⟩ := hR _ _ hv
  obtain ⟨rfl, hℓ'⟩ := hR _ _ hv'
  refine (smThirdΨ_lt_iff hl (smLawSum_pos ρ hℓ) (smLawSum_pos ρ hℓ')).2 ?_
  rw [lsel_sum_add, lsel_sum_add, lsel_sum_single, lsel_sum_single]
  have : (2 : ℝ) ^ (-(ρ * y)) < (2 : ℝ) ^ (-(ρ * x)) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by nlinarith)
  nlinarith

/-- **the continuous part of (L2a)** for a relation that is `smThirdΨ` on lotteries, `λ, ρ > 0`:
`E 2^(−ρ x) = E exp(k x)`, `k = −ρ ln 2 ≤ 0`, is continuous on bounded lotteries
(`smLawNear_expect`), and `ld` is continuous at a positive sum.

* `R`: the relation (implicit)
* `lam`, `ρ`: the parameters of the form (implicit)
* `hl`: `0 < λ`
* `hρ`: `0 < ρ`
* `hR`: `R ℓ v` gives `v = smThirdΨ λ ρ ℓ` and that `ℓ` is a lottery

The result is `LCore.ContBounded R`. -/
theorem contBounded (hl : 0 < lam) (hρ : 0 < ρ)
    (hR : ∀ ℓ v, R ℓ v → v = smThirdΨ lam ρ ℓ ∧ ℓ ∈ finLotteries univ) :
    LCore.ContBounded R := by
  intro ℓ v hv B ε hε
  obtain ⟨rfl, hℓ⟩ := hR _ _ hv
  have hS := smLawSum_pos ρ hℓ
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.continuousAt_iff.1
    (Real.continuousAt_logb (b := 2) hS.ne') (ε / lam) (div_pos hε hl)
  set k := -(ρ * Real.log 2) with hk
  have hk0 : k ≤ 0 := by
    rw [hk, neg_nonpos]; exact (mul_pos hρ (Real.log_pos one_lt_two)).le
  have he : ∀ t : ℝ, (2 : ℝ) ^ (-(ρ * t)) = Real.exp (k * t) := fun t => by
    rw [Real.rpow_def_of_pos two_pos, hk]; ring_nf
  have hsum : ∀ μ : Meas ℝ ℝ, (μ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))
      = ∑ x ∈ μ.support, μ x * Real.exp (k * x) := fun μ =>
    Finset.sum_congr rfl fun x _ => by dsimp only; rw [he]
  obtain ⟨δ, hδ, h₂⟩ := smLawNear_expect (g := fun t => Real.exp (k * t))
    (g' := fun t => Real.exp (k * t) * k)
    (fun t => by simpa using ((hasDerivAt_id t).const_mul k).exp)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const)
    (Or.inr fun t => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hk0) hℓ B ε₁ hε₁
  refine ⟨δ, hδ, fun ℓ' v' hv' hb hn => ?_⟩
  obtain ⟨rfl, hℓ'⟩ := hR _ _ hv'
  have := h₁ (x := ℓ'.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))
    (by rw [Real.dist_eq, hsum, hsum]; exact h₂ ℓ' hℓ' hb hn)
  rw [Real.dist_eq, lt_div_iff₀ hl] at this
  unfold smThirdΨ
  rw [show ∀ a b : ℝ, -(lam * a) - -(lam * b) = -(lam * (a - b)) from fun a b => by ring,
    abs_neg, abs_mul, abs_of_pos hl]
  linarith

/-- **(L3c)** for a relation that is `smThirdΨ` on lotteries, `λ > 0`: the sum of a sum of
measures is the sum of the sums.

* `R`: the relation (implicit)
* `lam`, `ρ`: the parameters of the form (implicit)
* `hl`: `0 < λ`
* `hR`: `R ℓ v` gives `v = smThirdΨ λ ρ ℓ` and that `ℓ` is a lottery

The result is `LCore.L3c R`. -/
theorem l3c (hl : 0 < lam) (hR : ∀ ℓ v, R ℓ v → v = smThirdΨ lam ρ ℓ ∧ ℓ ∈ finLotteries univ) :
    LCore.L3c R := by
  intro μ₁ μ₂ ν ν' v₁ v₂ v₁' v₂' _ _ _ h1 h2 h3 h4
  obtain ⟨rfl, k1⟩ := hR _ _ h1
  obtain ⟨rfl, k2⟩ := hR _ _ h2
  obtain ⟨rfl, k3⟩ := hR _ _ h3
  obtain ⟨rfl, k4⟩ := hR _ _ h4
  rw [smThirdΨ_lt_iff hl (smLawSum_pos ρ k1) (smLawSum_pos ρ k2),
    smThirdΨ_lt_iff hl (smLawSum_pos ρ k3) (smLawSum_pos ρ k4), lsel_sum_add, lsel_sum_add,
    lsel_sum_add, lsel_sum_add, add_lt_add_iff_right, add_lt_add_iff_right]

/-- **(L4a)** for a relation that is `smThirdΨ` on lotteries: a shift by `δ` adds `λ ρ δ`.

* `R`: the relation (implicit)
* `lam`, `ρ`: the parameters of the form (implicit)
* `hR`: `R ℓ v` gives `v = smThirdΨ λ ρ ℓ` and that `ℓ` is a lottery

The result is `LCore.L4a R`. -/
theorem l4a (hR : ∀ ℓ v, R ℓ v → v = smThirdΨ lam ρ ℓ ∧ ℓ ∈ finLotteries univ) :
    LCore.L4a R := by
  intro ℓ ℓ' δ a b a' b' _ ha hb ha' hb' hab
  obtain ⟨rfl, k1⟩ := hR _ _ ha
  obtain ⟨rfl, k2⟩ := hR _ _ hb
  rw [(hR _ _ ha').1, (hR _ _ hb').1, smThirdΨ_shift lam ρ (smLawSum_pos ρ k1),
    smThirdΨ_shift lam ρ (smLawSum_pos ρ k2)]
  linarith

/-- **(L-RA)** for a relation that is `smThirdΨ` on lotteries, `λ, ρ > 0`: a spread raises
`E 2^(−ρ x)` (`lsel_spread_values`).

* `R`: the relation (implicit)
* `lam`, `ρ`: the parameters of the form (implicit)
* `hl`: `0 < λ`
* `hρ`: `0 < ρ`
* `hR`: `R ℓ v` gives `v = smThirdΨ λ ρ ℓ` and that `ℓ` is a lottery

The result is `LCore.RA R`. -/
theorem ra (hl : 0 < lam) (hρ : 0 < ρ)
    (hR : ∀ ℓ v, R ℓ v → v = smThirdΨ lam ρ ℓ ∧ ℓ ∈ finLotteries univ) : LCore.RA R := by
  intro ℓ ℓ' v v' hv hv' hs
  obtain ⟨rfl, -⟩ := hR _ _ hv
  obtain ⟨rfl, -⟩ := hR _ _ hv'
  obtain ⟨h0, h1⟩ := (lsel_spread_values hs).2 ρ hρ.ne'
  exact (smThirdΨ_lt_iff hl (h0.trans h1) h0).2 h1

/-- **(L-T4)** for a relation that is `smThirdΨ` on lotteries, `λ, ρ > 0`, as
`FindingLT4Third`: the other branches have a positive sum `A`, and for `y ≥ y₀` the argument lies
between `A` and `A + p 2^(−ρ y₀)`.

* `R`: the relation (implicit)
* `lam`, `ρ`: the parameters of the form (implicit)
* `hρ`: `0 < ρ`
* `hR`: `R ℓ v` gives `v = smThirdΨ λ ρ ℓ` and that `ℓ` is a lottery

The result is `LCore.T4 R`. -/
theorem t4 (hρ : 0 < ρ) (hR : ∀ ℓ v, R ℓ v → v = smThirdΨ lam ρ ℓ ∧ ℓ ∈ finLotteries univ) :
    LCore.T4 R := by
  intro μ p y₀ v₀ hμ hp hp1 hv₀
  obtain ⟨rfl, hℓ₀⟩ := hR _ _ hv₀
  have hne : μ ≠ 0 := by
    rintro rfl
    have := hℓ₀.2.1
    rw [zero_add, Finsupp.sum_single_index rfl] at this
    linarith
  have hA : 0 < μ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)) :=
    lsel_sum_pos hμ hne (lsel_exp_pos ρ)
  set A := μ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)) with hAdef
  have hval : ∀ y, smThirdΨ lam ρ (μ + Finsupp.single y p)
      = -(lam * Real.logb 2 (A + p * (2 : ℝ) ^ (-(ρ * y)))) := fun y => by
    unfold smThirdΨ
    rw [lsel_sum_add, lsel_sum_single]
  refine ⟨|lam| * (Real.logb 2 (A + p * (2 : ℝ) ^ (-(ρ * y₀))) - Real.logb 2 A),
    fun y v hy hv => ?_⟩
  rw [(hR _ _ hv).1, hval, hval]
  have hfy := lsel_exp_pos ρ y
  have hfle : (2 : ℝ) ^ (-(ρ * y)) ≤ (2 : ℝ) ^ (-(ρ * y₀)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two
      (neg_le_neg (mul_le_mul_of_nonneg_left hy hρ.le))
  have h1 : Real.logb 2 A < Real.logb 2 (A + p * (2 : ℝ) ^ (-(ρ * y))) :=
    Real.logb_lt_logb one_lt_two hA (by nlinarith [mul_pos hp hfy])
  have h2 : Real.logb 2 (A + p * (2 : ℝ) ^ (-(ρ * y))) ≤
      Real.logb 2 (A + p * (2 : ℝ) ^ (-(ρ * y₀))) :=
    Real.logb_le_logb_of_le one_lt_two (by nlinarith [mul_pos hp hfy])
      (by nlinarith [mul_le_mul_of_nonneg_left hfle hp.le])
  rw [show ∀ a b : ℝ, -(lam * a) - -(lam * b) = lam * (b - a) from fun a b => by ring, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_of_nonneg (by linarith)]
  linarith

end LThird

/-- **The object meets the hypotheses on the laws per event**: (L1a), (L2a), (L3c), (L4a),
(L-RA) and (L-T4), for every `T` and `λ, ρ > 0`.

* `T`: the trajectory-specific object over ℝ (implicit)
* `lam`, `ρ`: the parameters of the form (implicit)
* `hl`: `0 < λ`
* `hρ`: `0 < ρ`

The result is the conjunction of those six hypotheses for `smEvLP T λ ρ`. -/
theorem smEvLP_axioms {T : TPObject ℝ} {lam ρ : ℝ} (hl : 0 < lam) (hρ : 0 < ρ) :
    AxiomL1aEv T (smEvLP T lam ρ) ∧ AxiomL2aEv T (smEvLP T lam ρ) ∧
      AxiomL3cEv T (smEvLP T lam ρ) ∧ AxiomL4aEv T (smEvLP T lam ρ) ∧
      AxiomLRAEv T (smEvLP T lam ρ) ∧ AxiomLT4Ev T (smEvLP T lam ρ) :=
  ⟨LThird.l1 fun _ _ => smEvLP_lpAt, ⟨LThird.raises hl hρ fun _ _ => smEvLP_lpAt,
    LThird.contBounded hl hρ fun _ _ => smEvLP_lpAt⟩, LThird.l3c hl fun _ _ => smEvLP_lpAt,
    LThird.l4a fun _ _ => smEvLP_lpAt, LThird.ra hl hρ fun _ _ => smEvLP_lpAt,
    LThird.t4 hρ fun _ _ => smEvLP_lpAt⟩

/-- **The object has the third form of Proposition 6 per event**, for `λ > 0`, `ρ > 0`.

* `T`: the trajectory-specific object over ℝ (implicit)
* `lam`, `ρ`: the parameters of the form (implicit)
* `hl`: `0 < λ`
* `hρ`: `0 < ρ`

The result is `SMLPThirdFormEv T (smEvLP T λ ρ)`. -/
theorem smEvLP_thirdForm {T : TPObject ℝ} {lam ρ : ℝ} (hl : 0 < lam) (hρ : 0 < ρ) :
    SMLPThirdFormEv T (smEvLP T lam ρ) :=
  ⟨lam, ρ, hl.ne', hρ, fun _ _ h => (smEvLP_lpAt h).1⟩

/-! ### The law of T in a composition with a static component -/

/-- **A moved law is an expectation of moved sure laws.**

* `α`: the points (implicit)
* `d`: the finite law
* `f`: the value at each point
* `c`: the shift

The result is `valueLaw d f` moved by `c` equal to `E_d δ_(f + c)`. -/
theorem valueLaw_shift {α : Type} (d : FinDist ℝ α) (f : α → ℝ) (c : ℝ) :
    Finsupp.mapDomain (fun x => x + c) (valueLaw d f)
      = d.expect fun a => Finsupp.single (f a + c) (1 : ℝ) := by
  rw [show Finsupp.mapDomain (fun x => x + c) (valueLaw d f) = valueLaw (d.map f) (· + c) from
    (FinDist.toFinsupp_map _ _).symm, valueLaw_eq_expect, FinDist.expect_map]

/-- **The plain law at a terminal state** is the sure empty history.

* `σ`: the timed situation over ℝ
* `x`: the state
* `hx`: `x` is terminal

The result is `σ.plainLaw x = FinDist.pure []`. -/
theorem TimedSit.plainLaw_terminal (σ : TimedSit ℝ) (x : σ.X) (hx : σ.W.isTerminal x = true) :
    σ.plainLaw x = FinDist.pure [] := by
  unfold SemiMarkovSit.plainLaw EventGameForm.pathLawFrom
  cases σ.W.toEventGameForm.rank x with
  | zero => rfl
  | succ n => simp only [EventGameForm.pathLaw, hx, ↓reduceIte]

/-- **The aggregate with one counted human of unit weight** is `κ ξ I`.

* `σ`: the situation over ℝ
* `I`: the individual power object
* `κ`, `ξ`: the factors of the aggregate
* `x`: the state
* `h`: the human
* `hrel`: the humans counted at `x` are `[h]`
* `hw`: `h` has the weight 1

The result is `σ.ppv (smWLogSumPP I κ ξ) x = κ ξ σ.ipv I h x`. -/
theorem SemiMarkovSit.ppv_smWLogSumPP_single (σ : SemiMarkovSit ℝ) (I : IPObject ℝ) (κ ξ : ℝ)
    (x : σ.X) (h : σ.S.M) (hrel : σ.H.relevant x = [h]) (hw : σ.H.weight h = 1) :
    σ.ppv (smWLogSumPP I κ ξ) x = κ * ξ * σ.ipv I h x := by
  rw [σ.ppv_smWLogSumPP, hrel]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hw, one_mul]
  rw [firstP_negLogb_exp]

namespace TimedSit

/-- **The law of T at the pair of start states is the law at `x₁` moved**: the plain law of the
product is the lift of that of `σ₁` (`par_expect_pathLaw_static`, for every fuel, and the fuel
does not matter beyond the rank, `EventGameForm.levelCRt_pathLaw_fuel`), and T along a lift is
moved by `λ_T η κ ξ c` (`tpv_par_lift`).

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κm`: the matching of movers and its way back
* `ω`, `lamI`, `κ`, `ξ`: the parameters of the aggregate (implicit)
* `lamT`, `γ`, `η`: the parameters of T
* `hω`: `0 ≤ ω`
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `x₁`, `x₂`: the start states (implicit)
* `hP`: `StaticPairSM σ₁ σ₂ μ κm x₁ x₂`
* `hU`: `σ₁` has unit weights
* `hne`: `σ₁` has counted humans
* `c`: the power at `x₂`
* `hc`: every counted human `h` of `σ₁` has the power `c` as `μ h` at `x₂` in `σ₂`

The result is the law of T over the plain law of the product at `(x₁, x₂, fresh)` equal to that
of `σ₁` at `x₁` moved by `λ_T η κ ξ c`. -/
theorem valueLaw_par_lift (σ₁ σ₂ : TimedSit ℝ) (μ : σ₁.S.M → σ₂.S.M) (κm : σ₂.S.M → σ₁.S.M)
    {ω lamI κ ξ : ℝ} (lamT γ η : ℝ) (hω : 0 ≤ ω) (hγ : 0 < γ) (hγ1 : γ < 1) {x₁ : σ₁.X}
    {x₂ : σ₂.X} (hP : StaticPairSM σ₁ σ₂ μ κm x₁ x₂) (hU : σ₁.Unit) (hne : σ₁.humans ≠ [])
    (c : ℝ) (hc : ∀ h ∈ σ₁.humans, σ₂.ipv (smLdSumIP (levelCEndGAC ω) lamI) (μ h) x₂ = c) :
    valueLaw ((σ₁.par σ₂ μ κm).plainLaw (x₁, x₂, .fresh))
        ((σ₁.par σ₂ μ κm).tpv
          (smEvTP (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lamI) κ ξ) lamT γ η) (x₁, x₂, .fresh))
      = Finsupp.mapDomain (fun x => x + lamT * η * (κ * ξ * c))
          (valueLaw (σ₁.plainLaw x₁)
            (σ₁.tpv (smEvTP (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lamI) κ ξ) lamT γ η) x₁)) := by
  have hown := par_own_eq σ₁ σ₂ μ κm hP
  have hA₁ := hP.1
  have hσ := HumanModel.plain_isPolicy hA₁.1.1.dataWF.1 hA₁.1.2.1
  rw [valueLaw_shift, valueLaw_eq_expect]
  unfold SemiMarkovSit.plainLaw EventGameForm.pathLawFrom
  refine (par_expect_pathLaw_static σ₁ σ₂ μ κm hP.2.2.2.1 _ _ x₂
    (fun e y => par_closeWith_inl σ₁ σ₂ μ κm hown σ₁.H.joint σ₂.H.joint e (y, x₂, .in₁ none))
    _ x₁ .fresh (Or.inl rfl) _).trans ?_
  refine (FinDist.expect_congr _ _ (fun l => Finsupp.single (σ₁.tpv
    (smEvTP (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lamI) κ ξ) lamT γ η) x₁ l
      + lamT * η * (κ * ξ * c)) (1 : ℝ)) fun p hp hp0 => ?_).trans ?_
  · have hl := (σ₁.W.toEventGameForm.pathLaw_sound hσ.onMenu _ x₁ p.1 ⟨p.2, hp, hp0⟩).1
    exact congrArg (Finsupp.single · (1 : ℝ))
      (tpv_par_lift σ₁ σ₂ μ κm lamT γ η hω hγ hγ1 hP.le hU hne c hc hl)
  · have key : ∀ F : List (Move σ₁.S σ₁.X) → Meas ℝ ℝ,
        (σ₁.W.toEventGameForm.pathLaw (σ₁.H.plain σ₁.W.toEventGameForm σ₁.π)
          (σ₁.W.rank x₁ + σ₂.W.rank x₂) x₁).expect F
        = (σ₁.W.toEventGameForm.pathLaw (σ₁.H.plain σ₁.W.toEventGameForm σ₁.π)
          (σ₁.W.rank x₁) x₁).expect F := fun F => by
      rw [← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp,
        σ₁.W.toEventGameForm.levelCRt_pathLaw_fuel hA₁.1.1.gameWF hσ _ _ x₁
          (show σ₁.W.rank x₁ ≤ σ₁.W.rank x₁ + σ₂.W.rank x₂ by omega) le_rfl]
    exact key _

end TimedSit

/-! ### (L5-S) and (L4-SC) -/

section Compositions

variable {ω lamI κ ξ lamT γ η lam ρ : ℝ}

/-- **L of a state of a static situation** is `λ ρ λ_T η P(x)`: the plain law is the sure empty
history, and T of it is `λ_T η P(x)`.

* `ω`, `lamI`, `κ`, `ξ`, `lamT`, `γ`, `η`, `lam`, `ρ`: the parameters of the objects (implicit)
* `hγ1`: `γ < 1`
* `σ`: the timed situation over ℝ
* `hA`: `σ` is admissible
* `hst`: `σ` is static
* `x`: the state

The result is `σ.lpv L x = λ ρ (λ_T η σ.ppv P x)`. -/
theorem TimedSit.lpv_smEvLP_static (hγ1 : γ < 1) (σ : TimedSit ℝ) (hA : σ.Adm)
    (hst : σ.IsStatic) (x : σ.X) :
    σ.lpv (smEvLP (smEvTP (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lamI) κ ξ) lamT γ η) lam ρ) x
      = lam * ρ * (lamT * η * σ.ppv (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lamI) κ ξ) x) := by
  show smThirdΨ lam ρ (valueLaw (σ.plainLaw x) (σ.tpv _ x)) = _
  rw [σ.plainLaw_terminal x (hst x), valueLaw_eq_expect, FinDist.expect_pure, smThirdΨ_single,
    σ.tpv_smEvTP_nil hγ1 hA x]

/-- **L at the pair of start states** is L at `x₁` plus `λ ρ λ_T η κ ξ c`
(`TimedSit.valueLaw_par_lift`, `smThirdΨ_shift`).

* `ω`, `lamI`, `κ`, `ξ`, `lamT`, `γ`, `η`, `lam`, `ρ`: the parameters of the objects (implicit)
* `hω`: `0 ≤ ω`
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `σ₁`, `σ₂`: the two timed situations over ℝ (implicit)
* `μ`, `κm`: the matching of movers and its way back (implicit)
* `x₁`, `x₂`: the start states (implicit)
* `hP`: `StaticPairSM σ₁ σ₂ μ κm x₁ x₂`
* `hU`: `σ₁` has unit weights
* `hne`: `σ₁` has counted humans
* `c`: the power at `x₂`
* `hc`: every counted human `h` of `σ₁` has the power `c` as `μ h` at `x₂` in `σ₂`

The result is `L(x₁, x₂, fresh) = L(x₁) + λ ρ λ_T η κ ξ c`. -/
theorem TimedSit.lpv_par_smEvLP (hω : 0 ≤ ω) (hγ : 0 < γ) (hγ1 : γ < 1) {σ₁ σ₂ : TimedSit ℝ}
    {μ : σ₁.S.M → σ₂.S.M} {κm : σ₂.S.M → σ₁.S.M} {x₁ : σ₁.X} {x₂ : σ₂.X}
    (hP : StaticPairSM σ₁ σ₂ μ κm x₁ x₂) (hU : σ₁.Unit) (hne : σ₁.humans ≠ []) (c : ℝ)
    (hc : ∀ h ∈ σ₁.humans, σ₂.ipv (smLdSumIP (levelCEndGAC ω) lamI) (μ h) x₂ = c) :
    (σ₁.par σ₂ μ κm).lpv
        (smEvLP (smEvTP (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lamI) κ ξ) lamT γ η) lam ρ)
        (x₁, x₂, .fresh)
      = σ₁.lpv
          (smEvLP (smEvTP (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lamI) κ ξ) lamT γ η) lam ρ) x₁
        + lam * ρ * (lamT * η * (κ * ξ * c)) := by
  have hmem := smLPAtEv_mem (T := smEvTP (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lamI) κ ξ)
    lamT γ η) (L := smEvLP (smEvTP (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lamI) κ ξ)
      lamT γ η) lam ρ) ⟨σ₁, x₁, hP.1, hU, hne, hP.2.2.2.2.1, rfl, rfl⟩
  have e := congrArg (smThirdΨ lam ρ)
    (σ₁.valueLaw_par_lift σ₂ μ κm (κ := κ) (ξ := ξ) lamT γ η hω hγ hγ1 hP hU hne c hc)
  rw [smThirdΨ_shift lam ρ (smLawSum_pos ρ hmem)] at e
  exact e

/-- **(L5-S) per event** for the object with `T = smEvTP P λ_T γ η` and the aggregate of
`exists_axiomsPSum`: L at the pair is L at `x₁` plus `λ ρ λ_T η κ ξ I_{μ h}(x₂)`, which is
`L(x₂) = λ ρ λ_T η P(x₂)`.

* `ω`, `lamI`, `κ`, `ξ`, `lamT`, `γ`, `η`, `lam`, `ρ`: the parameters of the objects (implicit)
* `hω`: `0 ≤ ω`
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`

The result is (L5-S) per event for the object. -/
theorem smEvLP_axiomL5S (hω : 0 ≤ ω) (hγ : 0 < γ) (hγ1 : γ < 1) :
    AxiomL5SEv
      (smEvLP (smEvTP (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lamI) κ ξ) lamT γ η) lam ρ) := by
  intro σ₁ σ₂ μ κm h x₁ x₂ hP hU₁ hU₂ hh _
  have hrel₂ : σ₂.H.relevant x₂ = [μ h] := by
    rw [hP.2.1.1.1.relevant_eq x₂, hP.2.2.2.2.2.2.2, hh]
    rfl
  have hw₂ : σ₂.H.weight (μ h) = 1 :=
    hU₂ x₂ (μ h) (by rw [hrel₂]; exact List.mem_singleton_self _)
  rw [TimedSit.lpv_par_smEvLP hω hγ hγ1 hP hU₁ (by rw [hh]; simp)
      (σ₂.ipv (smLdSumIP (levelCEndGAC ω) lamI) (μ h) x₂)
      (fun h' hh' => by rw [hh, List.mem_singleton] at hh'; rw [hh']),
    TimedSit.lpv_smEvLP_static hγ1 σ₂ hP.2.1 hP.2.2.2.1 x₂,
    SemiMarkovSit.ppv_smWLogSumPP_single σ₂.toSemiMarkovSit _ κ ξ x₂ (μ h) hrel₂ hw₂]

/-- **(L4-SC) per event** for the object with `T = smEvTP P λ_T γ η` and the aggregate of
`exists_axiomsPSum`: in both compositions every counted human has the power `λ_I ld k` at the
static state (`smLdSumIP_static_count`), so L moves by `λ ρ λ_T η κ ξ λ_I ld k` in both.

* `ω`, `lamI`, `κ`, `ξ`, `lamT`, `γ`, `η`, `lam`, `ρ`: the parameters of the objects (implicit)
* `hω`: `0 ≤ ω`
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`

The result is (L4-SC) per event for the object. -/
theorem smEvLP_axiomL4SC (hω : 0 ≤ ω) (hγ : 0 < γ) (hγ1 : γ < 1) :
    AxiomL4SCEv
      (smEvLP (smEvTP (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lamI) κ ξ) lamT γ η) lam ρ) := by
  intro σ₁ σ₂ μ κm x₁ x₂ σ₁' σ₂' μ' κm' x₁' x₂' k hP hU₁ _ hne _ hP' hU₁' _ hne' _ _ hk hk'
  rw [TimedSit.lpv_par_smEvLP hω hγ hγ1 hP hU₁ hne (lamI * Real.logb 2 k)
      (fun h hh => smLdSumIP_static_count hP.2.1 hP.2.2.2.1 hP.2.2.2.2.2.1 hk
        (by rw [hP.2.2.2.2.2.2.2]; exact List.mem_map_of_mem hh)),
    TimedSit.lpv_par_smEvLP hω hγ hγ1 hP' hU₁' hne' (lamI * Real.logb 2 k)
      (fun h hh => smLdSumIP_static_count hP'.2.1 hP'.2.2.2.1 hP'.2.2.2.2.2.1 hk'
        (by rw [hP'.2.2.2.2.2.2.2]; exact List.mem_map_of_mem hh))]
  ring

end Compositions

end SafeAgents
