import Trial.Power.Axioms.FirstIPVerdictZProof

/-!
# Trial: The EMPO paper's formula (2) for individual power on general models, from axioms

* `IPZGadget.order_wait`: (I6-Dr) keeps the order of the sums `f x + f y` under every factor
  `e^(−ω d₀)`;
* `outer_of_multiples`, `inner_of_product`: the outer function is `λ log₂ (· / f 1)` on
  `[f 1, ∞)`, the inner function is `f 1 · x^ζ` on `[0, 1]`;
* `ipPaperFormGenRel_of_exact`: the last step, formula (2) on `coverageExactDomain`;
* `firstTheoremIPZFaithful`: the claim.
-/

namespace SafeAgents

open Set

namespace IPZGadget

/-! ### The wait -/

/-- the target states of the goals of the wait: `none` is the state `wait` alone, `some none` every
other state, `some (some b)` is `hit`.

* The arguments are the goal and the state, by cases.

The result is whether the state lies in the goal. -/
def waitTarget : Option (Option Bool) → St → Bool
  | none, x => decide (x = .wait)
  | some none, x => decide (x ≠ .wait)
  | some (some _), x => decide (x = .hit)

/-- the probabilities of the goals of the wait: `x` for `some (some false)`, `y` for
`some (some true)`.

* `x`, `y`: the two probabilities
* The last argument is the aim, by cases.

The result is the probability of the choice `true`. -/
def waitProbs (x y : ℝ) : Option (Option Bool) → ℝ
  | some (some b) => if b then y else x
  | _ => 0

/-- the goals of the wait.

It has no parameters; the result is the list of the four goals. -/
def waitGoals : List (Option (Option Bool)) :=
  [none, some none, some (some false), some (some true)]

section Wait

variable {dr : Discount ℝ} {ω : ℝ} {I : IPObject ℝ} {f F : ℝ → ℝ}

/-- The gadget with a wait lies in `coverageExactDomain`, with the human relevant at every state.

* `d₀`: the duration of the wait (implicit)
* `h₀`: `0 ≤ d₀`
* `x`, `y`: the two probabilities (implicit)
* `hx`, `hy`: they lie in `[0, 1]`

The result is its membership. -/
theorem mem_wait {d₀ : ℝ} (h₀ : 0 ≤ d₀) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    coverageExactDomain (world d₀ 0) (record true waitGoals waitTarget (waitProbs x y)) prof :=
  mem (world_wf h₀ le_rfl) (world_exact d₀ 0) true _ _ _ (by simp [waitGoals])
    (fun a _ => by
      rcases a with _ | _ | _ | _
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨le_rfl, zero_le_one⟩
      · exact hx
      · exact hy)
    fun _ x => by
      by_cases h : x = .wait
      · exact ⟨none, by simp [waitGoals], decide_eq_true h⟩
      · exact ⟨some none, by simp [waitGoals], decide_eq_true h⟩

/-- **The power of the human at `root` and at `wait`** in the gadget with a wait `d₀`, for the goal
`wait`, the goal of every other state, and two goals `hit` of the probabilities `x`, `y`:
`F (f 1 + (f x + f y))` at `root` and `F (f 1 + (f c + (f (c x) + f (c y))))` at `wait`, with
`c = e^(−ω d₀)`.

* `dr`, `ω`, `I`, `f`, `F`: the data of the sum form (implicit)
* `hsum`: the sum form of `I` on `coverageExactDomain`
* `hf0`: `f 0 = 0`
* `d₀`: the duration of the wait (implicit)
* `h₀`: `0 ≤ d₀`
* `x`, `y`: the two probabilities (implicit)
* `hx`, `hy`: they lie in `[0, 1]`

The result is the conjunction of the two values. -/
theorem power_wait (hsum : IPSumFormGen (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))) I
    coverageExactDomain f F) (hf0 : f 0 = 0) {d₀ : ℝ} (h₀ : 0 ≤ d₀) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    I.val (world d₀ 0) (record true waitGoals waitTarget (waitProbs x y)) prof false .root
        = F (f 1 + (f x + f y)) ∧
      I.val (world d₀ 0) (record true waitGoals waitTarget (waitProbs x y)) prof false .wait
        = F (f 1 + (f (expFactor ω d₀)
            + (f (expFactor ω d₀ * x) + f (expFactor ω d₀ * y)))) := by
  have hr0 : (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val (world d₀ 0)
      (record true waitGoals waitTarget (waitProbs x y)) prof false none .root = 0 := by
    refine (cap_root h₀ le_rfl dr ω true _ waitTarget (waitProbs x y) false none (by
      simp [waitTarget])).trans ?_
    simp [waitTarget]
  have hr1 : (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val (world d₀ 0)
      (record true waitGoals waitTarget (waitProbs x y)) prof false (some none) .root = 1 :=
    cap_one _ _ _ _ _ _ _ _ _ (by simp [waitTarget])
  have hr2 : ∀ b, (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val (world d₀ 0)
      (record true waitGoals waitTarget (waitProbs x y)) prof false (some (some b)) .root
      = if b then y else x := by
    intro b
    refine (cap_root h₀ le_rfl dr ω true _ waitTarget (waitProbs x y) false (some (some b)) (by
      simp [waitTarget])).trans ?_
    rw [expFactor_zero, one_mul]
    simp [waitTarget, waitProbs]
  have hw : ∀ b, (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val (world d₀ 0)
      (record true waitGoals waitTarget (waitProbs x y)) prof false (some b) .wait
      = expFactor ω d₀ * (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val (world d₀ 0)
        (record true waitGoals waitTarget (waitProbs x y)) prof false (some b) .root := fun b =>
    cap_wait h₀ le_rfl dr ω true _ waitTarget (waitProbs x y) false (some b) (by
      cases b <;> simp [waitTarget])
  have h1 : (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val (world d₀ 0)
      (record true waitGoals waitTarget (waitProbs x y)) prof false none .wait = 1 :=
    cap_one _ _ _ _ _ _ _ _ _ (by simp [waitTarget])
  have hn : waitGoals.Nodup := by simp [waitGoals]
  constructor
  · refine (hsum (world d₀ 0) _ prof false .root waitGoals (mem_wait h₀ hx hy) hn
      fun _ => Iff.rfl).trans (congrArg F ?_)
    simp only [waitGoals, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    refine (congrArg₂ (· + ·) (congrArg f hr0) (congrArg₂ (· + ·) (congrArg f hr1)
      (congrArg₂ (· + ·) (congrArg f (hr2 false)) (congrArg f (hr2 true))))).trans ?_
    simp [hf0]
  · refine (hsum (world d₀ 0) _ prof false .wait waitGoals (mem_wait h₀ hx hy) hn
      fun _ => Iff.rfl).trans (congrArg F ?_)
    simp only [waitGoals, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    refine (congrArg₂ (· + ·) (congrArg f h1) (congrArg₂ (· + ·)
      (congrArg f ((hw none).trans (congrArg _ hr1))) (congrArg₂ (· + ·)
      (congrArg f ((hw (some false)).trans (congrArg _ (hr2 false))))
      (congrArg f ((hw (some true)).trans (congrArg _ (hr2 true))))))).trans ?_
    simp

/-- **(I6-Dr) keeps the order of the sums under every factor** `c = e^(−ω d₀)`: if
`f x + f y < f x' + f y'` for two pairs in `[0, 1]`, then `f (c x) + f (c y) < f (c x') + f (c y')`.

* `dr`, `ω`, `I`, `f`, `F`: the data of the sum form (implicit)
* `hsum`: the sum form of `I` on `coverageExactDomain`
* `hf0`: `f 0 = 0`
* `hnn`: `f` is not negative on `[0, 1]`
* `hF`: `F` is strictly increasing on the positive reals
* `hf1`: `0 < f 1`
* `hD`: (I6-Dr) for `I` on `coverageExactDomain`
* `hω`: `0 < ω`
* `d₀`: the duration of the wait (implicit)
* `h₀`: `0 ≤ d₀`
* `x`, `y`, `x'`, `y'`: the two pairs (implicit)
* `hx`, `hy`, `hx'`, `hy'`: they lie in `[0, 1]`
* `hlt`: `f x + f y < f x' + f y'`

The result is the order of the scaled sums. -/
theorem order_wait (hsum : IPSumFormGen (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))) I
    coverageExactDomain f F) (hf0 : f 0 = 0) (hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    (hF : StrictMonoOn F (Ioi 0)) (hf1 : 0 < f 1) (hD : AxiomI6DGenRel I coverageExactDomain)
    (hω : 0 < ω) {d₀ : ℝ} (h₀ : 0 ≤ d₀) {x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1)
    (hlt : f x + f y < f x' + f y') :
    f (expFactor ω d₀ * x) + f (expFactor ω d₀ * y)
      < f (expFactor ω d₀ * x') + f (expFactor ω d₀ * y') := by
  obtain ⟨r, w⟩ := power_wait hsum hf0 h₀ hx hy
  obtain ⟨r', w'⟩ := power_wait hsum hf0 h₀ hx' hy'
  have hown : ∀ u v, (record true waitGoals waitTarget (waitProbs u v)).OwnGoalAt false St.wait :=
    fun u v => ⟨none, by simp [record, GoalSet.listed, waitGoals], rfl, fun g _ hne => by
      rcases g with _ | _ | b
      · exact absurd rfl hne
      · exact ⟨_, rfl, by simp [waitTarget]⟩
      · exact ⟨_, rfl, by simp [waitTarget]⟩⟩
  have hs : 0 < f 1 + (f x + f y) := by linarith [hnn x hx, hnn y hy]
  have hs' : f 1 + (f x + f y) < f 1 + (f x' + f y') := by linarith
  have h := hD (world d₀ 0) (record true waitGoals waitTarget (waitProbs x y)) prof false .wait
    .root (world d₀ 0) (record true waitGoals waitTarget (waitProbs x' y')) prof false .wait .root
    d₀ (mem_wait h₀ hx hy) (mem_wait h₀ hx' hy') (List.mem_singleton.2 rfl)
    (List.mem_singleton.2 rfl) (List.mem_singleton.2 rfl) (List.mem_singleton.2 rfl) h₀
    (waitsThen d₀ 0) (waitsThen d₀ 0) (hown x y) (hown x' y')
    (by
      rw [r, r']
      exact hF hs (mem_Ioi.2 (hs.trans hs')) hs')
  rw [w, w'] at h
  have hc1 : expFactor ω d₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨(expFactor_pos _ _).le, expFactor_le_one hω.le h₀⟩
  have hc : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ f (expFactor ω d₀ * u) := fun u hu =>
    hnn _ (unitInterval.mul_mem hc1 hu)
  have hp : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, 0 < f 1 + (f (expFactor ω d₀)
      + (f (expFactor ω d₀ * u) + f (expFactor ω d₀ * v))) := fun u hu v hv => by
    linarith [hc u hu, hc v hv, hnn _ hc1]
  by_contra hn
  have hle : f 1 + (f (expFactor ω d₀) + (f (expFactor ω d₀ * x') + f (expFactor ω d₀ * y')))
      ≤ f 1 + (f (expFactor ω d₀) + (f (expFactor ω d₀ * x) + f (expFactor ω d₀ * y))) := by
    linarith [not_lt.1 hn]
  exact absurd h (not_lt.2 (hF.monotoneOn (hp x' hx' y' hy') (hp x hx y hy) hle))

end Wait

end IPZGadget

/-! ### The two functions -/

section Functions

variable {f F : ℝ → ℝ}

/-- An increasing `f` with `f 0 = 0` has `f 1 > 0`.

* `f`: the function (implicit)
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hf0`: `f 0 = 0`

The result is `0 < f 1`. -/
theorem inner_one_pos (hfm : StrictMonoOn f (Icc 0 1)) (hf0 : f 0 = 0) : 0 < f 1 := by
  have := hfm ⟨le_refl (0 : ℝ), zero_le_one⟩ ⟨zero_le_one, le_refl (1 : ℝ)⟩ zero_lt_one
  rwa [hf0] at this

/-- **The outer function from the multiples**: if
`F (m (f y + k f 1)) = F (f y + k f 1) + F (m f 1)` for `k, m ≥ 1` and `y ∈ [0, 1)`, then
`F X = λ log₂ (X / f 1)` for `X ≥ f 1`, for some `λ > 0`.
Every `X ≥ f 1` is `f y + k f 1` for `k = ⌊X / f 1⌋` and some `y ∈ [0, 1)`.

* `f`, `F`: the inner and the outer function (implicit)
* `hfc`, `hfm`, `hf0`: `f` is continuous and strictly increasing on `[0, 1]`, with `f 0 = 0`
* `hFc`, `hFm`: `F` is continuous and strictly increasing on the positive reals
* `h`: the equation

The result is the existence of `λ > 0` (`lam`) with that form. -/
theorem outer_of_multiples (hfc : ContinuousOn f (Icc 0 1)) (hfm : StrictMonoOn f (Icc 0 1))
    (hf0 : f 0 = 0) (hFc : ContinuousOn F (Ioi 0)) (hFm : StrictMonoOn F (Ioi 0))
    (h : ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → ∀ y ∈ Ico (0 : ℝ) 1,
      F (m * (f y + k * f 1)) = F (f y + k * f 1) + F (m * f 1)) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ X : ℝ, f 1 ≤ X → F X = lam * Real.logb 2 (X / f 1) := by
  have hα := inner_one_pos hfm hf0
  have hsub : Ici (f 1) ⊆ Ioi 0 := fun X hX => hα.trans_le hX
  refine logOuter_of_multipliers additiveOuter_holds hα (hFc.mono hsub) (hFm.mono hsub)
    fun m hm X hX => ?_
  have hX0 : 0 ≤ X / f 1 := div_nonneg (hα.le.trans hX) hα.le
  have hk : 1 ≤ ⌊X / f 1⌋₊ := by
    rw [Nat.one_le_floor_iff]
    rwa [one_le_div hα]
  have h1 : (⌊X / f 1⌋₊ : ℝ) * f 1 ≤ X := by
    have := Nat.floor_le hX0
    rwa [le_div_iff₀ hα] at this
  have h2 : X < (⌊X / f 1⌋₊ + 1 : ℝ) * f 1 := by
    have := Nat.lt_floor_add_one (X / f 1)
    rwa [div_lt_iff₀ hα] at this
  obtain ⟨y, hy, hfy⟩ : X - ⌊X / f 1⌋₊ * f 1 ∈ f '' Icc 0 1 :=
    intermediate_value_Icc zero_le_one hfc ⟨by rw [hf0]; linarith, by linarith⟩
  have hy1 : y ≠ 1 := by
    rintro rfl
    linarith
  have hXy : X = f y + ⌊X / f 1⌋₊ * f 1 := by rw [hfy]; ring
  have := h _ m hk hm y ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩
  rwa [← hXy] at this

/-- **The inner function from the pairs**: if `F` is `λ log₂ (· / f 1)` on `[f 1, ∞)` and
`F ((f (y q) + f y) + (f q + f 1)) = F (f y + f 1) + F (f q + f 1)` for `y ∈ [0, 1)` and
`q ∈ [0, 1]`, then `f x = α x^ζ` on `[0, 1]` for some `α` and `ζ > 0`.

* `f`, `F`: the inner and the outer function (implicit)
* `hfc`, `hfm`, `hf0`: `f` is continuous and strictly increasing on `[0, 1]`, with `f 0 = 0`
* `lam`: the factor `λ` (implicit)
* `hlam`: `0 < λ`
* `hF`: the form of `F`
* `h`: the equation

The result is the existence of `α` and `ζ`. -/
theorem inner_of_product (hfc : ContinuousOn f (Icc 0 1)) (hfm : StrictMonoOn f (Icc 0 1))
    (hf0 : f 0 = 0) {lam : ℝ} (hlam : 0 < lam)
    (hF : ∀ X : ℝ, f 1 ≤ X → F X = lam * Real.logb 2 (X / f 1))
    (h : ∀ y ∈ Ico (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
      F ((f (y * q) + f y) + (f q + f 1)) = F (f y + f 1) + F (f q + f 1)) :
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Icc (0 : ℝ) 1, f x = α * x ^ ζ := by
  have hα := inner_one_pos hfm hf0
  have hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x := fun x hx => by
    rw [← hf0]
    exact hfm.monotoneOn ⟨le_rfl, zero_le_one⟩ hx hx.1
  have key : ∀ y ∈ Ico (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1, f 1 * f (y * q) = f y * f q := by
    intro y hy q hq
    have h1 := hnn y ⟨hy.1, hy.2.le⟩
    have h2 := hnn q hq
    have h3 := hnn (y * q) (unitInterval.mul_mem ⟨hy.1, hy.2.le⟩ hq)
    have e := h y hy q hq
    rw [hF _ (by linarith), hF _ (by linarith), hF _ (by linarith), ← mul_add,
      ← Real.logb_mul (by positivity) (by positivity)] at e
    have e' := Real.logb_injOn_pos (b := 2) one_lt_two (mem_Ioi.2 (by positivity))
      (mem_Ioi.2 (by positivity)) (mul_left_cancel₀ hlam.ne' e)
    field_simp at e'
    nlinarith
  refine SMPowMono.power_of_mul hfc hfm hf0 fun c hc0 hc1 => ⟨f c / f 1, fun x hx => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hα.ne', mul_comm]
  exact key c ⟨hc0.le, hc1⟩ x hx

end Functions

/-- Every factor in `(0, 1]` is `e^(−ω d)` for a duration `d ≥ 0`, positive for a factor below 1.

* `ω`: the rate (implicit)
* `hω`: `0 < ω`
* `c`: the factor (implicit)
* `h0`: `0 < c`
* `h1`: `c < 1`

The result is some `d > 0` with `e^(−ω d) = c`. -/
theorem exists_wait {ω : ℝ} (hω : 0 < ω) {c : ℝ} (h0 : 0 < c) (h1 : c < 1) :
    ∃ d : ℝ, 0 < d ∧ expFactor ω d = c := by
  refine ⟨-Real.log c / ω, div_pos (neg_pos.2 (Real.log_neg h0 h1)) hω, ?_⟩
  unfold expFactor
  rw [mul_div_cancel₀ _ hω.ne', neg_neg, Real.exp_log h0]

/-! ### The last step and the theorem -/

/-- **Formula (2) on `coverageExactDomain` from the two functions**, for relevant humans: their
capabilities lie in `[0, 1]` (`paperGAC_mem_Icc`), and the powers `C^ζ` add up to at least 1
(`one_le_sum_paperGAC`).

* `dr`: the discount of the robot (implicit)
* `ω`: the rate of the humans (implicit)
* `hω`: `0 ≤ ω`
* `I`: the individual power (implicit)
* `f`, `F`: the inner and the outer function (implicit)
* `lam`, `ζ`: the factor `λ` and the exponent (implicit)
* `hlam`, `hζ`, `hα`: `0 < λ`, `0 < ζ`, `0 < f 1`
* `hsum`: the sum form of `I` on `coverageExactDomain`
* `hf`: `f x = f 1 · x^ζ` on `[0, 1]`
* `hF`: `F X = λ log₂ (X / f 1)` for `X ≥ f 1`

The result is `IPPaperFormGenRel` for the paper's capability on `coverageExactDomain`. -/
theorem ipPaperFormGenRel_of_exact {dr : Discount ℝ} {ω : ℝ} (hω : 0 ≤ ω) {I : IPObject ℝ}
    {f F : ℝ → ℝ} {lam ζ : ℝ} (hlam : 0 < lam) (hζ : 0 < ζ) (hα : 0 < f 1)
    (hsum : IPSumFormGen (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))) I
      coverageExactDomain f F)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x = f 1 * x ^ ζ)
    (hF : ∀ X : ℝ, f 1 ≤ X → F X = lam * Real.logb 2 (X / f 1)) :
    IPPaperFormGenRel (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))) I
      coverageExactDomain 0 := by
  refine ⟨lam, ζ, hlam, hζ, fun W H π h x gl hD hrel hnd hgl => ?_⟩
  have hw := hD.2.unitWeight hD.1.1.1.form hω
  have e : (gl.map fun g => f ((paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val W H π h g
      x)).sum = f 1 * (gl.map fun g =>
        (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val W H π h g x ^ ζ).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left fun g hg =>
      hf _ (paperGAC_mem_Icc dr hw hD.1.1 hD.1.2 hrel ((hgl g).2 hg) x)
  rw [hsum W H π h x gl hD hnd hgl, e, hF _ (le_mul_of_one_le_right hα.le
    (one_le_sum_paperGAC dr hw hD.1.1 hD.1.2 hrel hgl ζ)), mul_div_cancel_left₀ _ hα.ne']

/-- **`FirstTheoremIPZFaithful` holds** [proved]: on the coverage domain with the laws of the record
and exact waits, (a) the separable form and (I7-Zf), or (b) the separable form, (I7-Sf) and
(I6-Dr), give the EMPO paper's formula (2) with `λ, ζ > 0` for relevant humans.

It has no parameters; the result is the claim. -/
theorem firstTheoremIPZFaithful : FirstTheoremIPZFaithful := by
  intro I ω dr hω
  -- every value in `[0, 1)` is a capability after a positive duration
  have hreal : ∀ y ∈ Ico (0 : ℝ) 1, ∃ d p : ℝ, 0 < d ∧ p ∈ Icc (0 : ℝ) 1 ∧
      expFactor ω d * p = y := by
    intro y hy
    rcases hy.1.eq_or_lt with rfl | h0
    · exact ⟨1, 0, one_pos, ⟨le_rfl, zero_le_one⟩, mul_zero _⟩
    · obtain ⟨d, hd, he⟩ := exists_wait hω h0 hy.2
      exact ⟨d, 1, hd, ⟨zero_le_one, le_rfl⟩, by rw [he, mul_one]⟩
  -- `f x = α x^ζ` with `α = f 1`
  have hone : ∀ {f : ℝ → ℝ} {α ζ : ℝ}, (∀ x ∈ Icc (0 : ℝ) 1, f x = α * x ^ ζ) →
      ∀ x ∈ Icc (0 : ℝ) 1, f x = f 1 * x ^ ζ := by
    intro f α ζ h x hx
    have : f 1 = α := by rw [h 1 ⟨zero_le_one, le_rfl⟩, Real.one_rpow, mul_one]
    rw [this]
    exact h x hx
  constructor
  · rintro ⟨f, F, hfc, hfm, hf0, hFc, hFm, hsum⟩ hZ
    have hα := inner_one_pos hfm hf0
    have hE : ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → ∀ y ∈ Ico (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1,
        F ((f (y * q) + m * f y) + k * (f q + m * f 1))
          = F (f y + k * f 1) + F (f q + m * f 1) := by
      intro k m hk hm y hy q hq
      obtain ⟨d, p, hd, hp, rfl⟩ := hreal y hy
      exact IPZGadget.eq_decided hsum hZ k m hk hm hd hp hq
    obtain ⟨lam, hlam, hF⟩ := outer_of_multiples hfc hfm hf0 hFc hFm fun k m hk hm y hy => by
      have := hE k m hk hm y hy 0 ⟨le_rfl, zero_le_one⟩
      rw [mul_zero, hf0, zero_add, zero_add] at this
      rw [← this]
      congr 1
      ring
    obtain ⟨α, ζ, hζ, hf⟩ := inner_of_product hfc hfm hf0 hlam hF fun y hy q hq => by
      have := hE 1 1 le_rfl le_rfl y hy q hq
      simpa using this
    exact ipPaperFormGenRel_of_exact hω.le hlam hζ hα hsum (hone hf) hF
  · rintro ⟨f, F, hfc, hfm, hf0, hFc, hFm, hsum⟩ hS hD
    have hα := inner_one_pos hfm hf0
    have hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x := fun x hx => by
      rw [← hf0]
      exact hfm.monotoneOn ⟨le_rfl, zero_le_one⟩ hx hx.1
    obtain ⟨lam, hlam, hF⟩ := outer_of_multiples hfc hfm hf0 hFc hFm fun k m hk hm y hy => by
      obtain ⟨d, p, hd, hp, rfl⟩ := hreal y hy
      exact IPZGadget.eq_static hsum hS k m hk hm hd.le hp
    obtain ⟨α, ζ, hζ, hf⟩ := SMPowMono.power_of_scale hfc hfm hf0 fun c hc0 hc1 x y x' y' h h'
        hlt => by
      obtain ⟨d, hd, rfl⟩ := exists_wait hω hc0 hc1
      have hx : x ∈ Icc (0 : ℝ) 1 := ⟨h.1, h.2.1.trans h.2.2.2⟩
      have hy : y ∈ Icc (0 : ℝ) 1 := ⟨h.2.2.1.le, h.2.2.2⟩
      exact IPZGadget.order_wait hsum hf0 hnn hFm hα hD hω hd.le hx hy
        ⟨h'.1, h'.2.1.trans h'.2.2.2⟩ ⟨h'.2.2.1.le, h'.2.2.2⟩ hlt
    exact ipPaperFormGenRel_of_exact hω.le hlam hζ hα hsum (hone hf) hF

end SafeAgents
